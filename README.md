# Universal Refutation of Average-Squared-Overlap Regularization and an $\ell_4$ Separation in One-Sparse Superposition (`MAIS-04` First Case, Lean 4.35.0)

Lean `v4.35.0` + Mathlib `v4.35.0` (`module` system) formalization resolving the warm-up first case of Open Problem **`MAIS-04`** (and `Math-for-AI-Safety/MAIS` **`MAIS-O44`**) from Lionel Levine, *"Math for AI Safety: An Invitation for Mathematicians"* (`arXiv:2609.15289`, Section 4.1 Footnote 15 and Section 4.3), grounded in the tied-weight ReLU superposition toy model of Elhage et al. (2022, `arXiv:2209.10652`).

## 1. Exact Problem & Scope (`arXiv:2609.15289`, Footnote 15 & `MAIS-04`)

In the one-sparse, equal-importance, zero-bias, unit-column regime ($W_1, \dots, W_m \in S^{n-1} \subset \mathbb{R}^n$), the task loss is $L_{\mathrm{task}}(W) = \sum_{i \ne j} \mathrm{ReLU}(\langle W_i, W_j \rangle)^2$. Open Problem `MAIS-04` asks as a first case to prove or refute whether penalizing the average of $\langle W_i, W_j \rangle^2$ over distinct pairs lowers the worst-case coherence $\mu(W) = \max_{i \ne j} |\langle W_i, W_j \rangle|$ of the minimizer relative to unregularized training.

## 2. Exact Compared Formal Statements (`SuperpositionCoherence/Challenge.lean`)

The five declarations compared by `comparator.json` are:

1. **`SuperpositionCoherence.welch_frame_potential_floor`** — For all $n \ge 1$, $m$, and unit frames $W : \mathrm{Fin}\, m \to \mathbb{R}^n$, $\sum_{i \ne j} \langle W_i, W_j \rangle^2 \ge m^2 / n - m$.
2. **`SuperpositionCoherence.rankin_obtuse_impossibility`** — For all $n$, no $2n + 1$ nonzero vectors in $\mathbb{R}^n$ have all pairwise inner products $\le 0$.
3. **`SuperpositionCoherence.rankin_cross_polytope_rigidity`** — For all $n \ge 1$, every set of $2n$ unit vectors in $\mathbb{R}^n$ with all pairwise inner products $\le 0$ is an orthogonal cross-polytope with coherence $\ge 1$.
4. **`SuperpositionCoherence.mais04_l2_penalty_universal_refutation`** — For all $n \ge 1$ ($m = 2n$) and all $\lambda \ge 0$, an orthogonal cross-polytope $W^*$ achieves `taskLoss = 0` and globally minimizes $J_\lambda(W) = L_{\mathrm{task}}(W) + \lambda \cdot \mathrm{avg}_{i \ne j} \langle W_i, W_j \rangle^2$ with value $\lambda / (2n - 1)$, and **every** global minimizer over unit frames is an orthogonal cross-polytope with coherence $\ge 1$. Thus the $\ell_2$-average penalty never lowers coherence at any $\lambda > 0$.
5. **`SuperpositionCoherence.mais04_l4_strict_improvement_2d`** — For $n = 2$, $m = 4$, and every $\lambda > 18$, there exists a unit frame $W$ with coherence $\le 4/5 < 1$ whose $\ell_4$-regularized loss $J_{4,\lambda}(W)$ is strictly smaller than $J_{4,\lambda}(W_{\mathrm{cp}})$ for every cross-polytope $W_{\mathrm{cp}}$.

## 3. Scope Boundaries & Companion Numerical Notes

- All five Lean theorems are scoped strictly to the Footnote-15 unit-column, zero-bias, equal-importance, one-sparse model; they do not make claims about multi-layer networks or dense correlated feature distributions.
- Theorem 5 proves strict improvement over every cross-polytope via the explicit Pythagorean unit frame `pythFan4` (`taskLoss = 68/25`, `offDiagL4 = 1348/625`, `coherence = 4/5`, beating cross-polytopes for all $\lambda > 425/24$); it does not claim `pythFan4` is the global minimizer of $J_{4,\lambda}$.
- Companion numerical checks (`data/empirical_superposition_sweep.json`) illustrate both $\ell_4$ coherence reduction on $(S^1)^4$ and a strict coherence *increase* under $\ell_2$ regularization for unequal importances ($n = 2, m = 5, I = (5, 1, 1, 1, 1)$).

## 4. Verification & Reproducibility

- Independent C++17 (`verifiers/verify_superposition.cpp`, `-Wall -Wextra -Werror`) and Python `fractions.Fraction` (`verifiers/verify_superposition_py.py`) verifiers confirm `drift == 0`.
- Built on `leanprover/lean4:v4.35.0` + Mathlib `v4.35.0` (`module` system), pure-data `Challenge.lean` (`0` helper theorems, `0` `private`), zero `sorry`/`native_decide` in `Solution.lean`, verified locally with real `leanprover/comparator`, `lean --trust=0`, and `leanchecker --paranoid`, plus `.github/workflows/palomar-preflight.yml`.
- Licensed under the MIT License (`LICENSE`).
