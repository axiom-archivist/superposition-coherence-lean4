# Cross-Polytope Minimizer Classification for a Restricted Squared-Overlap Objective at m = 2n and Planar Quartic Separation (Motivated by MAIS-04)

MAIS-04 (Lionel Levine, arXiv:2609.15289) is motivation only: the quoted source problem involves expected loss, unconstrained columns and biases, and a strict comparison between the coherence of regularized and unregularized minimizers, whereas the Lean statements classify minimizers for the restricted one-sparse, zero-bias, unit-column squared-overlap objective at m = 2n (and give the planar quartic separation in R^2). Theorem 3 heading: Cross-Polytope Minimizer Classification for the Restricted One-Sparse Zero-Bias Unit-Column Squared-Overlap Objective at m = 2n (Motivated by MAIS-04). The two regularized-loss results (the restricted squared-overlap minimizer classification at m = 2n and the planar quartic separation) were derived in this project for restricted one-sparse, zero-bias, unit-column objectives motivated by MAIS-04; their novelty in the prior literature is unknown (no literature search is documented here).

- **Completed UTC:** `2026-12-08T17:09:20Z`
- **Toolchain:** `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` + Mathlib `v4.35.0` (module system)
- **Hardware:** `8` CPU cores, `51.0 GB` RAM, `225.7 GB` free disk (0 GPU)
- **Dual Verifiers (`C++17 -Werror` + `Python Fraction`):** `drift == 0`
- **Lean 4 Build Time:** `2.9s` | **Real `leanprover/comparator`:** `PASS`

## Verified Theorems (`comparator.json`)
- `SuperpositionCoherence.welch_frame_potential_floor` — axioms: `['propext', 'Classical.choice', 'Quot.sound']`
- `SuperpositionCoherence.rankin_obtuse_impossibility` — axioms: `['propext', 'Classical.choice', 'Quot.sound']`
- `SuperpositionCoherence.rankin_cross_polytope_rigidity` — axioms: `['propext', 'Classical.choice', 'Quot.sound']`
- `SuperpositionCoherence.mais04_l2_penalty_universal_refutation` — axioms: `['propext']`
- `SuperpositionCoherence.mais04_l4_strict_improvement_2d` — axioms: `['propext', 'Classical.choice', 'Quot.sound']`

## External Checker Telemetry
- `real_comparator`: `PASS`
- `lean_trust0_replay`: `PASS`
- `leanchecker`: `PASS`
- `leanchecker_paranoid`: `PASS`
