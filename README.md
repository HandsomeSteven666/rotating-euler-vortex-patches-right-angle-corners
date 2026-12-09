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

## Disclosure

ChatGPT assisted with the derivations. The manuscript has not been peer reviewed.
