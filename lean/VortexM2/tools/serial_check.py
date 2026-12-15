"""Isolated, single-process Lean checks. Reuse pinned package and project oleans by default.
Pass module names in dependency order. --from-source checks their entire project closure.
No lake update, native compilation, or project cache mutation. Requires psutil.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

import psutil

ROOT = Path(__file__).resolve().parents[1]
MIB = 1024**2


def module_path(name):
    if not re.fullmatch(r"(?:VortexM2|evidence|bench)(?:\.[A-Za-z0-9_]+)*", name):
        raise ValueError(f"Invalid module: {name}")
    return Path(*name.split("."))


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def source(name, out=None):
    path = module_path(name).with_suffix(".lean")
    if name.startswith("bench.") and out and (out/path).is_file():
        return out/path
    return path


def dependencies(name, out=None):
    src = source(name, out).read_text(encoding="utf-8-sig")
    return re.findall(r"^import\s+((?:VortexM2|bench|evidence)(?:\.\w+)*)\s*$", src, re.M)


def closure(roots, out=None):
    seen = set()
    def visit(n):
        if n not in seen:
            seen.add(n)
            for d in dependencies(n, out):
                yield from visit(d)
            yield n
    for n in roots:
        yield from visit(n)


def run(args):
    os.chdir(ROOT)
    tag = Path("lean-toolchain").read_text().strip()
    home = Path(os.environ.get("ELAN_HOME", Path.home()/".elan"))
    binary = home/"toolchains"/tag.replace("/", "--").replace(":", "---")/"bin"/(
        "lean.exe" if os.name == "nt" else "lean")
    if not binary.exists():
        binary = Path(shutil.which("lean") or "lean")
    version = subprocess.check_output([binary, "--version"], text=True).strip()
    if tag.split(":v")[-1]+"," not in version:
        raise RuntimeError(version)
    manifest = json.loads(Path("lake-manifest.json").read_text())
    packages = [Path(manifest["packagesDir"])/p["name"]/".lake/build/lib/lean"
                for p in reversed(manifest["packages"])]
    if not re.fullmatch(r"[A-Za-z0-9_-]+", args.label):
        raise ValueError(args.label)
    out = Path(".lake")/"serial"/args.label
    if args.from_source and ((out/"lib").exists() or (out/"runs.jsonl").exists()):
        raise RuntimeError("Choose a fresh --label for --from-source")
    out.mkdir(parents=True, exist_ok=True)
    project = Path(".lake/build/lib/lean")
    lib = out/"lib"
    lib.mkdir(exist_ok=True)
    # Lean resolves the top-level package directory first. Link existing modules into
    # the overlay and replace only the link when installing a newly checked object.
    if not args.from_source:
        for old in project.rglob("*.olean"):
            linked = lib/old.relative_to(project)
            linked.parent.mkdir(parents=True, exist_ok=True)
            if not linked.exists():
                os.link(old, linked)
    paths = [lib] + packages
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, paths)))
    names = list(closure(args.modules, out)) if args.from_source or args.missing else args.modules
    print(version, out, flush=True)
    for name in names:
        src = source(name, out)
        obj = module_path(name).with_suffix(".olean")
        if args.missing and name not in args.modules and any((p/obj).exists() for p in [lib,project]):
            continue
        available = psutil.virtual_memory().available // MIB
        if available < args.reserve + 768:
            raise SystemExit(f"Not enough headroom ({available} MiB free)")
        dest = lib/obj
        dest.parent.mkdir(exist_ok=True, parents=True)
        tmp = dest.with_suffix(".pending")
        log = out/(name+".log")
        # Lean 4.19 Windows rejects -M as an unknown 'max_memory' option.
        # Enforce the budget externally even on kernels without memory tracking.
        root = str(out) if src.is_relative_to(out) else "."
        cmd = [str(binary), "-j1", "-DElab.async=false", "-R", root,
               "-o", str(tmp), str(src)]
        if not args.allow_warnings:
            cmd.insert(1,"-DwarningAsError=true")
        start = time.monotonic()
        rss = private = 0
        abort = ""
        digest = sha(src)
        print("checking", name, flush=True)
        with log.open("wb") as f:
            proc = psutil.Popen(cmd, stdout=f, stderr=subprocess.STDOUT, env=env)
            try:
                while proc.poll() is None:
                    try:
                        mi = proc.memory_info()
                        rss = max(rss, getattr(mi, "peak_wset", mi.rss))
                        private = max(private, getattr(mi, "private", mi.rss))
                        available = min(available, psutil.virtual_memory().available // MIB)
                        if available < args.reserve:
                            abort = "free RAM reserve"
                        elif private > args.memory*MIB:
                            abort = "private memory limit"
                        elif time.monotonic()-start > args.timeout:
                            abort = "timeout"
                        if abort:
                            proc.kill()
                            break
                    except psutil.NoSuchProcess:
                        break
                    time.sleep(.075)
                code = proc.wait()
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
        if sha(src)!=digest:
            abort = "source changed"
        ok = not abort and code==0 and tmp.exists()
        if ok:
            tmp.replace(dest)
        else:
            tmp.unlink(missing_ok=True)
        msg = log.read_text(encoding="utf8", errors="replace")
        audit = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", msg))
        audit = {k:v.split(", ") for k,v in ((k," ".join(v.split())) for k,v in audit.items())}
        audit.update({k:[] for k in re.findall(r"'([^']+)' does not depend on any axioms",msg)})
        result = dict(module=name, sha256=digest, ok=ok, seconds=round(time.monotonic()-start,3),
                      peak_ws_mib=round(rss/MIB,2), sampled_private_mib=round(private/MIB,2),
                      min_free_mib=available, olean_bytes=dest.stat().st_size if ok else None,
                      exit=code, abort=abort, warnings_as_errors=not args.allow_warnings,
                      axioms=audit, version=version)
        print(json.dumps({k:v for k,v in result.items() if k not in ("version","sha256","axioms")}),
              flush=True)
        with (out/"runs.jsonl").open("a",encoding="utf8") as f:
            f.write(json.dumps(result,ensure_ascii=False)+"\n")
        if not ok:
            print(msg[:4500])
            return 1
    return 0


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("modules", nargs="+")
    ap.add_argument("--label", default="round1")
    ap.add_argument("--memory", type=int, default=3072, help="MiB")
    ap.add_argument("--reserve", type=int, default=3072, help="system headroom in MiB")
    ap.add_argument("--timeout", type=int, default=300, help="seconds per file")
    ap.add_argument("--allow-warnings", action="store_true")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--missing", action="store_true")
    mode.add_argument("--from-source", action="store_true")
    sys.exit(run(ap.parse_args()))
