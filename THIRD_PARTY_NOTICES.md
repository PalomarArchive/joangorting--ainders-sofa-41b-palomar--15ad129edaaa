# Third-Party Notices

This repository is licensed under the Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International License (CC-BY-NC-SA-4.0), as described in `LICENSE`, in compliance with the ShareAlike terms of the upstream formalization from which the problem statement and base rigid-motion utilities are adapted.

## Upstream Lean Formalization Adapted Here

- **Source:** `math-optimization-problems/c41b-ambidextrous-sofa`, commit `91ce06d2a370809956263a954c2dfef7c3e738d5` (`PALOMAR-2026-12-19-000269 v1`)
- **Pinned URI:** `https://github.com/math-optimization-problems/c41b-ambidextrous-sofa/tree/91ce06d2a370809956263a954c2dfef7c3e738d5/upper-bound-lean`
- **Author / Copyright Holder:** G. Du (2026)
- **License:** CC-BY-NC-SA-4.0
- **Files adapted or reused (within `repo/` and outer verification scripts):**
  - `Challenge.lean`: All ten definitions in namespace `C41b` (`rot2`, `rigidMotion`, `sqDist`, `EntryArm`, `MidArm`, `ExitArm`, `ZCorridor`, `IsAmbidextrousSofa`, `area`, `C_41b`) are preserved verbatim (upstream `Challenge.lean` SHA-256 `d444adb6abeef7c107afc74a982197c357052d67e7ca83edb4235ecf08523367`). The upper bound is tightened from `2 * √2 - 1` to `178 / 100` (with strict corollary `< 2 * √2 - 1`).
  - `C41b/Defs.lean`: Verbatim copy of the ten definitions from `Challenge.lean`.
  - `C41b/MeasureTools.lean`: Reused byte-for-byte verbatim (SHA-256 `593e85f8cbb914ec02882e95fe58ea3356f3c40aa36da4d2d5a06154c0793d55`) for planar rigid-motion and reflection Haar-measure invariance and rotated strip bounds.
  - `C41b/MotionReduction5D.lean`: Adapted from `C41b/MotionReduction.lean` (extending the IVT angle reduction from the single angle `π/4` to the three angles `π/4`, `arcsin(104/185)`, and `arcsin(153/185)` using `185/104 < 178/100`, and reusing `unit_square_isAmbidextrousSofa` and `area_unit_square`).
  - `../scripts/Fidelity.lean` (outer verification package): Reproduces the ten upstream definitions inside namespace `RefDu2026` solely to check local definitional equality (`rfl`) against `C41b`.

## Mathematical Background & Prior Work

- **T. Tao**, *Optimization Problems — Constant 41b (Ambidextrous moving sofa constant)*: `https://teorth.github.io/optimizationproblems/constants/41b.html`.
- **D. Romik**, *Differential equations and exact solutions in the moving sofa problem*, arXiv:1606.08111 (explicit ambidextrous sofa of area `≈ 1.64495521`).
- **J. Baek**, *Optimality of Gerver's Sofa*, arXiv:2411.19826 (`A_Gerver ≈ 2.2195`; gives `C_41b <= C_41a = A_Gerver` for the classical connected moving-sofa model).
- **V. Patankar**, *The ambidextrous moving sofa has area at most 2*sqrt(2)-1* (`vidigoat/optimization-records`).
- **W. Kirschenman**, *A certified upper bound C_41b <= 433/250 = 1.732 for the ambidextrous moving sofa constant* (`willk30/optimization-certificates`; external C++/Python interval certificate using unrestricted diagonal-slice reduction).
- **A. Houlberg**, *A Certified Upper Bound C_41b <= 1.715 for the Ambidextrous Moving Sofa Constant* (Zenodo DOI `10.5281/zenodo.25387144`, floating-point / C++ interval-arithmetic bound under a 9D connected-sofa relaxation).
- **A. Uyar**, *An Unrestricted Machine-Checked Upper Bound of 413/250 = 1.652 for the Ambidextrous Moving Sofa Constant* (external Lean 4.34.0 formalization under compact connected sets).
