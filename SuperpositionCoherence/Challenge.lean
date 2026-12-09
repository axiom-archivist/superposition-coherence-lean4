/-
  SuperpositionCoherence/Challenge.lean
  Cross-Polytope Minimizer Classification for a Restricted
  Squared-Overlap Objective at m = 2n and Planar Quartic Separation
  (Motivated by MAIS-04): formal specification motivated by Open Problem
  MAIS-04 / MAIS-O44 (Lionel Levine, "Math for AI Safety",
  arXiv:2609.15289, Section 4.1 Footnote 15 and Section 4.3).
  MAIS-04 is motivation only: the quoted source problem involves
  expected loss, unconstrained columns and biases, and a strict
  comparison between the coherence of regularized and unregularized
  minimizers, whereas the Lean statements classify minimizers for the
  restricted one-sparse, zero-bias, unit-column squared-overlap
  objective at m = 2n (and give the planar quartic separation in R^2).
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace SuperpositionCoherence

/-- An `n`-dimensional real feature direction vector. -/
abbrev Vec (n : Nat) := Fin n → ℝ

/-- Standard Euclidean inner product on `ℝ^n`. -/
noncomputable def dot {n : Nat} (u v : Vec n) : ℝ :=
  ∑ a : Fin n, u a * v a

/-- Squared Euclidean norm `‖u‖² = ⟨u, u⟩`. -/
noncomputable def normSq {n : Nat} (u : Vec n) : ℝ :=
  dot u u

/-- Every feature column `W_i` has unit Euclidean norm (`W_i ∈ S^{n-1}`). -/
def IsUnitFrame {n m : Nat} (W : Fin m → Vec n) : Prop :=
  ∀ i : Fin m, normSq (W i) = 1

/-- Rectified Linear Unit `ReLU(x) = max(0, x)`. -/
noncomputable def relu (x : ℝ) : ℝ :=
  max 0 x

/-- One-sparse, equal-importance, zero-bias Elhage-Levine superposition task loss
    (arXiv:2609.15289, Section 4.1 Footnote 15):
    `L_task(W) = ∑_{i ≠ j} ReLU(⟨W_i, W_j⟩)²`. -/
noncomputable def taskLoss {n m : Nat} (W : Fin m → Vec n) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else (relu (dot (W i) (W j))) ^ 2

/-- Off-diagonal `ℓ₂` squared-overlap sum `∑_{i ≠ j} ⟨W_i, W_j⟩²`. -/
noncomputable def offDiagL2 {n m : Nat} (W : Fin m → Vec n) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else (dot (W i) (W j)) ^ 2

/-- Off-diagonal `ℓ₄` overlap sum `∑_{i ≠ j} ⟨W_i, W_j⟩⁴`. -/
noncomputable def offDiagL4 {n m : Nat} (W : Fin m → Vec n) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else (dot (W i) (W j)) ^ 4

/-- `ℓ₂`-coherence-regularized training objective (motivated by MAIS-04):
    `J_λ(W) = L_task(W) + λ · avg_{i ≠ j} ⟨W_i, W_j⟩²`. -/
noncomputable def regLossL2 {n m : Nat} (lam : ℝ) (W : Fin m → Vec n) : ℝ :=
  taskLoss W + lam * (offDiagL2 W / ((m * (m - 1) : Nat) : ℝ))

/-- `ℓ₄`-coherence-regularized training objective:
    `J_{4,λ}(W) = L_task(W) + λ · avg_{i ≠ j} ⟨W_i, W_j⟩⁴`. -/
noncomputable def regLossL4 {n m : Nat} (lam : ℝ) (W : Fin m → Vec n) : ℝ :=
  taskLoss W + lam * (offDiagL4 W / ((m * (m - 1) : Nat) : ℝ))

/-- Coherence lower bound: some distinct pair `(i, j)` satisfies `|⟨W_i, W_j⟩| ≥ c`. -/
def HasCoherenceAtLeast {n m : Nat} (W : Fin m → Vec n) (c : ℝ) : Prop :=
  ∃ i j : Fin m, i ≠ j ∧ c ≤ |dot (W i) (W j)|

/-- Coherence upper bound: every distinct pair `(i, j)` satisfies `|⟨W_i, W_j⟩| ≤ c`. -/
def HasCoherenceAtMost {n m : Nat} (W : Fin m → Vec n) (c : ℝ) : Prop :=
  ∀ i j : Fin m, i ≠ j → |dot (W i) (W j)| ≤ c

/-- Orthogonal cross-polytope structure: a unit frame in which every vector `W_i`
    has a unique antipodal partner `W_j = -W_i` and is orthogonal to all other vectors. -/
def IsCrossPolytope {n m : Nat} (W : Fin m → Vec n) : Prop :=
  IsUnitFrame W ∧
  ∀ i : Fin m, ∃ j : Fin m, j ≠ i ∧
    (∀ a : Fin n, W j a = -W i a) ∧
    (∀ k : Fin m, k ≠ i → k ≠ j → dot (W i) (W k) = 0)

/-- Theorem 1 (Welch / Frame-Potential Floor):
    For any `n ≥ 1` and any `m` unit vectors `W_1, ..., W_m ∈ S^{n-1}`,
    the off-diagonal squared-overlap sum satisfies `∑_{i ≠ j} ⟨W_i, W_j⟩² ≥ m² / n - m`. -/
theorem welch_frame_potential_floor {n m : Nat} (hn : 0 < n) (W : Fin m → Vec n)
    (hU : IsUnitFrame W) :
    ((m : ℝ) ^ 2) / (n : ℝ) - (m : ℝ) ≤ offDiagL2 W := by
  sorry

/-- Theorem 2a (Rankin's Non-Acute Sphere-Cap Bound):
    No `2n + 1` nonzero vectors in `ℝ^n` can have all pairwise inner products `≤ 0`. -/
theorem rankin_obtuse_impossibility (n : Nat) (v : Fin (2 * n + 1) → Vec n)
    (hnz : ∀ i : Fin (2 * n + 1), ∃ a : Fin n, v i a ≠ 0)
    (hnonpos : ∀ i j : Fin (2 * n + 1), i ≠ j → dot (v i) (v j) ≤ 0) :
    False := by
  sorry

/-- Theorem 2b (Rankin Cross-Polytope Rigidity):
    For any `n ≥ 1`, every set of `2n` unit vectors in `ℝ^n` with all pairwise inner
    products `≤ 0` is an orthogonal cross-polytope and has coherence `≥ 1`. -/
theorem rankin_cross_polytope_rigidity {n : Nat} (hn : 0 < n) (W : Fin (2 * n) → Vec n)
    (hU : IsUnitFrame W)
    (hnonpos : ∀ i j : Fin (2 * n), i ≠ j → dot (W i) (W j) ≤ 0) :
    IsCrossPolytope W ∧ HasCoherenceAtLeast W 1 := by
  sorry

/-- Theorem 3 (Cross-Polytope Minimizer Classification for the Restricted
    One-Sparse Zero-Bias Unit-Column Squared-Overlap Objective at `m = 2n`
    (Motivated by MAIS-04)):
    MAIS-04 (Lionel Levine, arXiv:2609.15289) is motivation only: the quoted
    source problem involves expected loss, unconstrained columns and biases,
    and a strict comparison between the coherence of regularized and
    unregularized minimizers, whereas this Lean statement classifies
    minimizers for the restricted one-sparse, zero-bias, unit-column
    squared-overlap objective at `m = 2n`.
    For every dimension `n ≥ 1` (with `m = 2n` unit-norm features) and every `ℓ₂`
    penalty weight `λ ≥ 0`:
    (1) there exists a cross-polytope unit frame `W*` with `taskLoss W* = 0` and
        `regLossL2 λ W* = λ / (2n - 1)`;
    (2) `W*` globally minimizes `regLossL2 λ` over all unit frames; and
    (3) every global minimizer `W` of `regLossL2 λ` over unit frames is an orthogonal
        cross-polytope with coherence `≥ 1` (never strictly lowered below `1`). -/
theorem mais04_l2_penalty_universal_refutation {n : Nat} (hn : 0 < n) (lam : ℝ)
    (hlam : 0 ≤ lam) :
    ∃ Wstar : Fin (2 * n) → Vec n,
      IsCrossPolytope Wstar ∧
      taskLoss Wstar = 0 ∧
      regLossL2 lam Wstar = lam / (2 * (n : ℝ) - 1) ∧
      (∀ W : Fin (2 * n) → Vec n, IsUnitFrame W → regLossL2 lam Wstar ≤ regLossL2 lam W) ∧
      (∀ W : Fin (2 * n) → Vec n, IsUnitFrame W →
        (∀ W' : Fin (2 * n) → Vec n, IsUnitFrame W' → regLossL2 lam W ≤ regLossL2 lam W') →
        IsCrossPolytope W ∧ HasCoherenceAtLeast W 1) := by
  sorry

/-- Theorem 4 (`ℓ₄` Repair on `(S¹)⁴`):
    For `n = 2`, `m = 4`, and every `λ > 18`, there exists a unit frame `W` with strictly
    lower coherence `|⟨W_i, W_j⟩| ≤ 4/5 < 1` whose `ℓ₄`-regularized loss `regLossL4 λ W`
    is strictly smaller than `regLossL4 λ W_cp` for every cross-polytope `W_cp`. -/
theorem mais04_l4_strict_improvement_2d (lam : ℝ) (hlam : 18 < lam) :
    ∃ W : Fin 4 → Vec 2,
      IsUnitFrame W ∧
      HasCoherenceAtMost W ((4 : ℝ) / 5) ∧
      ∀ Wcp : Fin 4 → Vec 2, IsCrossPolytope Wcp → regLossL4 lam W < regLossL4 lam Wcp := by
  sorry

end SuperpositionCoherence
