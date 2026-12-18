# Right-Angle Corners in Uniformly Rotating Euler Vortex Patches for Every Symmetry Order m ≥ 2

**Xiuzhi Yang**

## Result

For every integer symmetry order \(m\ge2\), the manuscript establishes the existence of a uniformly rotating planar Euler vortex patch with exactly \(m\) right-angle corners and exact rotational symmetry order \(m\). It treats \(m=2,\ldots,11\) by computer-assisted constructions and uses [Huang, Tong and Zheng, Theorem 1.1 and Remark 1.2](https://arxiv.org/html/2608.13134v2) for \(m\ge12\). It does not claim uniqueness, stability, or a prescribed bifurcation branch.

- [Main manuscript (Chinese)](lowm_remaining/vortex_corners_global_proof_zh.md)
- [Endpoint gradient supplement (Chinese)](lowm_analytic/endpoint_gradient_completion_zh.md)
- [Global audit summary](lowm_remaining/global_certificate_summary.json): a summary of the original verification run, not a standalone certificate.
- [Exact-rational scalar barriers](vortex_corners_m9_extension/scalar_barrier_certificate.md) and [checker](vortex_corners_m9_extension/certify_scalar_barriers.py).

## Reproduce the included checks

Use a working copy: the checkers can write their output JSON alongside the scripts.

```sh
python -m pip install -r requirements-replay.txt
python vortex_corners_m9_extension/certify_scalar_barriers.py
python lowm_remaining/theory/certify_sharp_wedge_bounds_safe.py 2048 128
```

For the wedge run, check that both `moment_below_5_6` and `near_boundary_above_minus_2_3` are true. The script's default mesh is too coarse to establish these two strict bounds, even when it exits successfully.

## Full verification archive

The [full reproducibility bundle](https://github.com/HandsomeSteven666/rotating-euler-vortex-patches-right-angle-corners/releases/tag/evidence-v1.0.0) includes the frozen interval data, verification scripts, and dependency hashes for symmetry orders 2–11. Download the named `vortex-evidence-portable.zip` asset, not GitHub's automatic source ZIP. Run the two commands in the archive's `README.txt` from its extracted root. The global verifier checks the archived evidence; it does not rerun each underlying adaptive integration.

## Lean formalization log

**2026-12-18 · Stage 155.** The [Lean entry](lean/VortexM2/VortexM2/Stage155.lean) retains the [unconditional result for all orders at least four](lean/VortexM2/VortexM2/Stage26.lean). The [all-orders theorem](lean/VortexM2/VortexM2/Stage147.lean) still takes four explicit hypotheses. For each of orders two and three, it needs the [short-range integral bounds for windows 0–5](lean/VortexM2/VortexM2/AzaleaWindow.lean) and an [operator row estimate](lean/VortexM2/VortexM2/OffsetOperators.lean).

Windows 6–9 are complete for both orders. For windows 3–5, the [near contribution](lean/VortexM2/VortexM2/CornusBranch.lean) and [far correction](lean/VortexM2/VortexM2/DaphnePanels.lean) have verified error bounds. Comparing their sum with the target table remains open. The certificate coverage check passed for all 352 parameter points and 1,960 fixed integration panels.

The [incremental audit](lean/VortexM2/evidence/daphne155/audit.txt) covers 3,690 modules, 101,753 theorems and 17,444 other safe declarations. Their transitive axioms are limited to `propext`, `Classical.choice` and `Quot.sound`. See the [audit source](lean/VortexM2/evidence/Full155Audit.lean), [theorem signatures](lean/VortexM2/evidence/daphne155/active.txt) and [snapshot manifest](lean/VortexM2/evidence/daphne155/checks.json). This snapshot reused 3,663 compiled modules. A clean rebuild remains pending.

**2026-12-16 · Stage 87.** The [audited Lean entry](lean/VortexM2/VortexM2/Stage87.lean) proves `strict_ge_four` for every integer order at least four, including the strict angular velocity bound for orders at least five. Both certificate sets are complete, covering 352 parameter points and 1,960 fixed integration panels. The all-orders theorem `strict_all_of_tangent` still requires a residual estimate and an operator row estimate for each of orders two and three.

The [incremental audit](lean/VortexM2/evidence/tangent87/audit.txt) covers 2,521 project modules and 89,833 theorem declarations. The only transitive axioms of safe declarations are `propext`, `Classical.choice`, and `Quot.sound`. The [audit source](lean/VortexM2/evidence/Full87Audit.lean) is included. The [Stage 88 experiments](https://github.com/HandsomeSteven666/rotating-euler-vortex-patches-right-angle-corners/tree/2be83251f1e9f3c386cb01d6d658785676bf7c30/lean/VortexM2/experimental) remain outside the audited entry.

**2026-12-11 · Source snapshot · Work in progress.** The [Lean project](lean/VortexM2) contains the source and pinned build configuration, not build caches or compiled outputs. This upload is **not** a completed Lean build or an unconditional machine-checked proof of the manuscript. The [all-orders interface](lean/VortexM2/VortexM2/AllMGe2StrictAlignment.lean) packages the conclusion under explicit certificate and profile hypotheses. The current priority is to discharge the tight residual bound `hRes_tight` for `m = 2`: certify the required quadrature panels and assemble their error bounds into a uniform residual bound.

- **Analytic reduction.** Reduce the rotating-patch problem to a one-dimensional boundary equation on a fundamental sector. The [weak Euler bridge](lean/VortexM2/VortexM2/MfoldWeakEuler.lean) turns suitable profile and boundary hypotheses into the two-dimensional weak Euler formulation.
- **Verified numerics.** [Biased fixed-point intervals](lean/VortexM2/VortexM2/FastBiasedInterval.lean) encode endpoints as natural numbers at scale `2^80`, with outward rounding, avoiding repeated rational reduction. [Soundness lemmas](lean/VortexM2/VortexM2/FastBiasedSound.lean) connect the computed enclosures to real arithmetic. The numerical code uses range reduction, Horner evaluation, Chebyshev recurrences and [32-point Gauss–Legendre quadrature](lean/VortexM2/VortexM2/FastBiasedGauss32.lean). Selected finite checks, such as the [32-evaluation smoke test](lean/VortexM2/VortexM2/FastBiasedElem.lean), use `decide +kernel`. These checks do not certify the full domain.

### Lean 形式化记录

**2026-12-18 · 第 155 阶段。** [当前入口](lean/VortexM2/VortexM2/Stage155.lean) 保留了[四阶及以上的无条件证明](lean/VortexM2/VortexM2/Stage26.lean)。[全阶定理](lean/VortexM2/VortexM2/Stage147.lean) 仍有四个显式前提。二阶和三阶各需一项[第 0 至 5 窗的短程积分界](lean/VortexM2/VortexM2/AzaleaWindow.lean)和一项[算子行估计](lean/VortexM2/VortexM2/OffsetOperators.lean)。

两阶的第 6 至 9 窗均已闭合。第 3 至 5 窗已分别证明[近区贡献](lean/VortexM2/VortexM2/CornusBranch.lean)与[远区修正量](lean/VortexM2/VortexM2/DaphnePanels.lean)的误差界，还需将两者之和与目标表作全区间比较。352 个参数点和 1,960 个固定积分面板已全部通过覆盖检查。

[增量审计](lean/VortexM2/evidence/daphne155/audit.txt) 覆盖 3,690 个模块、101,753 条定理及 17,444 条其他安全声明。安全声明的传递依赖仅含 `propext`、`Classical.choice` 和 `Quot.sound`。仓库保留了[审计源码](lean/VortexM2/evidence/Full155Audit.lean)、[定理签名](lean/VortexM2/evidence/daphne155/active.txt)和[快照清单](lean/VortexM2/evidence/daphne155/checks.json)。本次复用 3,663 个编译模块，尚未执行无缓存全量重建。

**2026-12-16 · 第 87 阶段。** [已审计入口](lean/VortexM2/VortexM2/Stage87.lean) 已证明四阶及以上的存在性和五阶及以上的严格角速度下界。352 个平面参数点和 1960 个固定积分面板均已核验。全阶定理 `strict_all_of_tangent` 仍需要二阶、三阶各自的中段残差估计和算子行估计。

[增量审计](lean/VortexM2/evidence/tangent87/audit.txt) 覆盖 2521 个模块、89833 条定理，安全声明的传递依赖仅含 `propext`、`Classical.choice` 和 `Quot.sound`。本次保留了[审计源码](lean/VortexM2/evidence/Full87Audit.lean)。[第 88 阶段实验](https://github.com/HandsomeSteven666/rotating-euler-vortex-patches-right-angle-corners/tree/2be83251f1e9f3c386cb01d6d658785676bf7c30/lean/VortexM2/experimental) 单独存放，未接入已审计入口。

**2026-12-11 · 源码快照 · 尚未完成。** [Lean 工程](lean/VortexM2)仅包含源码与固定版本的构建配置，不含缓存或编译产物。本次上传**不代表整库已构建通过，也不代表手稿已有无条件的 Lean 证明**。[覆盖各对称阶的入口](lean/VortexM2/VortexM2/AllMGe2StrictAlignment.lean)仍显式依赖证书和轮廓存在性前提。当前优先补齐二重对称情形的紧残差界 `hRes_tight`：逐段认证求积，再汇总误差得到一致残差上界。

- **解析归约：** 在基本扇区上把旋转涡斑问题化为一维边界方程，并在满足相应轮廓与边界条件时，推出二维弱 Euler 方程。
- **可验证计算：** 用带偏置的自然数定点区间（缩放因子 `2^80`）做向外舍入，避免反复约分；用正确性引理把区间计算对应到实数表达式。计算采用缩小自变量范围、Horner 多项式求值、Chebyshev 递推及 32 点 Gauss–Legendre 求积。部分有限检查通过 `decide +kernel` 在 Lean 内核中求值，其通过并不等于全区间认证完成。

## Disclosure

ChatGPT assisted with the derivations. The manuscript has not been peer reviewed.
