/-
  SuperpositionCoherence/Solution.lean
  Complete Mathlib v4.35.0 kernel proofs of all five theorems in
  SuperpositionCoherence/Challenge.lean.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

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

-- ============================================================================
-- Helper Lemmas: Euclidean Dot Product, Norm, Cross-Polytope Evaluation
-- ============================================================================

private theorem dot_comm {n : Nat} (u v : Vec n) : dot u v = dot v u := by
  unfold dot
  refine Finset.sum_congr rfl (fun a _ => mul_comm (u a) (v a))

private theorem normSq_nonneg {n : Nat} (u : Vec n) : 0 ≤ normSq u := by
  unfold normSq dot
  exact Finset.sum_nonneg (fun a _ => mul_self_nonneg (u a))

private theorem normSq_pos_of_ne_zero {n : Nat} {u : Vec n} (h : ∃ a : Fin n, u a ≠ 0) :
    0 < normSq u := by
  rcases h with ⟨a, ha⟩
  have hpos : 0 < u a * u a := mul_self_pos.mpr ha
  have hle : u a * u a ≤ normSq u := by
    unfold normSq dot
    exact Finset.single_le_sum (fun b _ => mul_self_nonneg (u b)) (Finset.mem_univ a)
  linarith

private theorem eq_zero_of_normSq_eq_zero {n : Nat} {u : Vec n} (h : normSq u = 0) :
    ∀ a : Fin n, u a = 0 := by
  unfold normSq dot at h
  intro a
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_self_nonneg (u b))).mp h a (Finset.mem_univ a)
  exact mul_self_eq_zero.mp hzero

private theorem dot_neg_left {n : Nat} (u v : Vec n) :
    dot (fun a => -u a) v = -dot u v := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ => by ring)

private theorem dot_neg_right {n : Nat} (u v : Vec n) :
    dot u (fun a => -v a) = -dot u v := by
  rw [dot_comm, dot_neg_left, dot_comm]

private theorem taskLoss_nonneg {n m : Nat} (W : Fin m → Vec n) : 0 ≤ taskLoss W := by
  unfold taskLoss
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

private theorem taskLoss_eq_zero_of_nonpos {n m : Nat} (W : Fin m → Vec n)
    (hnonpos : ∀ i j : Fin m, i ≠ j → dot (W i) (W j) ≤ 0) :
    taskLoss W = 0 := by
  unfold taskLoss
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
  split_ifs with hij
  · rfl
  · have hle : dot (W i) (W j) ≤ 0 := hnonpos i j hij
    have hrelu : relu (dot (W i) (W j)) = 0 := max_eq_left hle
    rw [hrelu]
    ring

private theorem nonpos_of_taskLoss_eq_zero {n m : Nat} (W : Fin m → Vec n)
    (h0 : taskLoss W = 0) :
    ∀ i j : Fin m, i ≠ j → dot (W i) (W j) ≤ 0 := by
  have houter : ∀ i : Fin m, (∑ j : Fin m, if i = j then (0 : ℝ) else (relu (dot (W i) (W j))) ^ 2) = 0 := by
    intro i
    have hnn : ∀ i' ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ ∑ j : Fin m, if i' = j then (0 : ℝ) else (relu (dot (W i') (W j))) ^ 2 := by
      intro i' _
      refine Finset.sum_nonneg (fun j _ => ?_)
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 i (Finset.mem_univ i)
  intro i j hij
  have hnn_j : ∀ j' ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ (if i = j' then (0 : ℝ) else (relu (dot (W i) (W j'))) ^ 2) := by
    intro j' _
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn_j).mp (houter i) j (Finset.mem_univ j)
  rw [if_neg hij] at hterm
  have hrelu0 : relu (dot (W i) (W j)) = 0 := sq_eq_zero_iff.mp hterm
  have hle : dot (W i) (W j) ≤ relu (dot (W i) (W j)) := le_max_right 0 _
  linarith

private theorem crossPolytope_eval {n m : Nat} (W : Fin m → Vec n) (hcp : IsCrossPolytope W) :
    taskLoss W = 0 ∧ offDiagL2 W = (m : ℝ) ∧ offDiagL4 W = (m : ℝ) := by
  rcases hcp with ⟨hU, hpart⟩
  have hnonpos : ∀ i j : Fin m, i ≠ j → dot (W i) (W j) ≤ 0 := by
    intro i j hij
    rcases hpart i with ⟨p, hpi, hneg, horth⟩
    by_cases hjp : j = p
    · subst hjp
      have hdot : dot (W i) (W j) = -1 := by
        have h1 : dot (W i) (W j) = dot (W i) (fun a => -W i a) := by
          unfold dot; refine Finset.sum_congr rfl (fun a _ => by rw [hneg a])
        rw [h1, dot_neg_right, show dot (W i) (W i) = 1 from hU i]
      linarith
    · rw [horth j (Ne.symm hij) hjp]
  refine ⟨taskLoss_eq_zero_of_nonpos W hnonpos, ?_, ?_⟩
  · unfold offDiagL2
    have hrow : ∀ i : Fin m,
        (∑ j : Fin m, if i = j then (0 : ℝ) else (dot (W i) (W j)) ^ 2) = 1 := by
      intro i
      rcases hpart i with ⟨p, hpi, hneg, horth⟩
      have hterm : ∀ j : Fin m,
          (if i = j then (0 : ℝ) else (dot (W i) (W j)) ^ 2) =
          (if j = p then (1 : ℝ) else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, if_neg (Ne.symm hpi)]
        · rw [if_neg hij]
          by_cases hjp : j = p
          · subst hjp
            rw [if_pos rfl]
            have h1 : dot (W i) (W j) = dot (W i) (fun a => -W i a) := by
              unfold dot; refine Finset.sum_congr rfl (fun a _ => by rw [hneg a])
            rw [h1, dot_neg_right, show dot (W i) (W i) = 1 from hU i]
            norm_num
          · rw [if_neg hjp, horth j (Ne.symm hij) hjp]
            norm_num
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      simp
    rw [Finset.sum_congr rfl (fun i _ => hrow i)]
    simp
  · unfold offDiagL4
    have hrow : ∀ i : Fin m,
        (∑ j : Fin m, if i = j then (0 : ℝ) else (dot (W i) (W j)) ^ 4) = 1 := by
      intro i
      rcases hpart i with ⟨p, hpi, hneg, horth⟩
      have hterm : ∀ j : Fin m,
          (if i = j then (0 : ℝ) else (dot (W i) (W j)) ^ 4) =
          (if j = p then (1 : ℝ) else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, if_neg (Ne.symm hpi)]
        · rw [if_neg hij]
          by_cases hjp : j = p
          · subst hjp
            rw [if_pos rfl]
            have h1 : dot (W i) (W j) = dot (W i) (fun a => -W i a) := by
              unfold dot; refine Finset.sum_congr rfl (fun a _ => by rw [hneg a])
            rw [h1, dot_neg_right, show dot (W i) (W i) = 1 from hU i]
            norm_num
          · rw [if_neg hjp, horth j (Ne.symm hij) hjp]
            norm_num
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      simp
    rw [Finset.sum_congr rfl (fun i _ => hrow i)]
    simp

-- ============================================================================
-- Theorem 1 Proof: Eigenvalue-Free Welch / Frame-Potential Floor
-- ============================================================================

theorem welch_frame_potential_floor {n m : Nat} (hn : 0 < n) (W : Fin m → Vec n)
    (hU : IsUnitFrame W) :
    ((m : ℝ) ^ 2) / (n : ℝ) - (m : ℝ) ≤ offDiagL2 W := by
  let S : Fin n → Fin n → ℝ := fun a b => ∑ i : Fin m, W i a * W i b
  have hdiag : ∀ i : Fin m,
      ∑ j : Fin m, (dot (W i) (W j)) ^ 2 =
      (∑ j : Fin m, if i = j then (0 : ℝ) else (dot (W i) (W j)) ^ 2) + 1 := by
    intro i
    have h1 : ∀ j : Fin m, (dot (W i) (W j)) ^ 2 =
        (if i = j then (0 : ℝ) else (dot (W i) (W j)) ^ 2) + (if i = j then 1 else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij; simp [show dot (W i) (W i) = 1 from hU i]
      · simp [hij]
    calc ∑ j : Fin m, (dot (W i) (W j)) ^ 2
        = ∑ j : Fin m, ((if i = j then (0 : ℝ) else (dot (W i) (W j)) ^ 2) + (if i = j then 1 else 0)) :=
          Finset.sum_congr rfl (fun j _ => h1 j)
      _ = (∑ j : Fin m, if i = j then (0 : ℝ) else (dot (W i) (W j)) ^ 2) +
          (∑ j : Fin m, if i = j then (1 : ℝ) else 0) := Finset.sum_add_distrib
      _ = (∑ j : Fin m, if i = j then (0 : ℝ) else (dot (W i) (W j)) ^ 2) + 1 := by simp
  have hfull_eq : ∑ i : Fin m, ∑ j : Fin m, (dot (W i) (W j)) ^ 2 = offDiagL2 W + (m : ℝ) := by
    calc ∑ i : Fin m, ∑ j : Fin m, (dot (W i) (W j)) ^ 2
        = ∑ i : Fin m, ((∑ j : Fin m, if i = j then (0 : ℝ) else (dot (W i) (W j)) ^ 2) + 1) :=
          Finset.sum_congr rfl (fun i _ => hdiag i)
      _ = offDiagL2 W + ∑ _i : Fin m, (1 : ℝ) := Finset.sum_add_distrib
      _ = offDiagL2 W + (m : ℝ) := by simp
  have hgram_eq_frame :
      ∑ i : Fin m, ∑ j : Fin m, (dot (W i) (W j)) ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n, (S a b) ^ 2 := by
    have hL : ∀ i j : Fin m, (dot (W i) (W j)) ^ 2 =
        ∑ a : Fin n, ∑ b : Fin n, (W i a * W i b) * (W j a * W j b) := by
      intro i j
      rw [sq, dot, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    have hR : ∀ a b : Fin n, (S a b) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (W i a * W i b) * (W j a * W j b) := by
      intro a b
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    calc ∑ i : Fin m, ∑ j : Fin m, (dot (W i) (W j)) ^ 2
        = ∑ i : Fin m, ∑ j : Fin m, ∑ a : Fin n, ∑ b : Fin n, (W i a * W i b) * (W j a * W j b) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hL i j))
      _ = ∑ i : Fin m, ∑ a : Fin n, ∑ j : Fin m, ∑ b : Fin n, (W i a * W i b) * (W j a * W j b) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ a : Fin n, ∑ i : Fin m, ∑ j : Fin m, ∑ b : Fin n, (W i a * W i b) * (W j a * W j b) :=
          Finset.sum_comm
      _ = ∑ a : Fin n, ∑ i : Fin m, ∑ b : Fin n, ∑ j : Fin m, (W i a * W i b) * (W j a * W j b) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin m, ∑ j : Fin m, (W i a * W i b) * (W j a * W j b) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ a : Fin n, ∑ b : Fin n, (S a b) ^ 2 :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => (hR a b).symm))
  have hdiag_le : ∑ a : Fin n, (S a a) ^ 2 ≤ ∑ a : Fin n, ∑ b : Fin n, (S a b) ^ 2 := by
    refine Finset.sum_le_sum (fun a _ => ?_)
    exact Finset.single_le_sum (fun b _ => sq_nonneg (S a b)) (Finset.mem_univ a)
  have htr : ∑ a : Fin n, S a a = (m : ℝ) := by
    calc ∑ a : Fin n, S a a
        = ∑ a : Fin n, ∑ i : Fin m, W i a * W i a := rfl
      _ = ∑ i : Fin m, ∑ a : Fin n, W i a * W i a := Finset.sum_comm
      _ = ∑ i : Fin m, (1 : ℝ) := Finset.sum_congr rfl (fun i _ => hU i)
      _ = (m : ℝ) := by simp
  have hcs_nonneg : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, (S a a - S b b) ^ 2 :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _))
  have hA : ∑ a : Fin n, ∑ _b : Fin n, (S a a) ^ 2 = (n : ℝ) * ∑ a : Fin n, (S a a) ^ 2 := by
    have h1 : ∀ a : Fin n, ∑ _b : Fin n, (S a a) ^ 2 = (n : ℝ) * (S a a) ^ 2 := by
      intro a; simp [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun a _ => h1 a), ← Finset.mul_sum]
  have hB : ∑ _a : Fin n, ∑ b : Fin n, (S b b) ^ 2 = (n : ℝ) * ∑ b : Fin n, (S b b) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hC : ∑ a : Fin n, ∑ b : Fin n, 2 * (S a a * S b b) = 2 * (∑ a : Fin n, S a a) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
  have hcs_expand :
      ∑ a : Fin n, ∑ b : Fin n, (S a a - S b b) ^ 2 =
      2 * (n : ℝ) * (∑ a : Fin n, (S a a) ^ 2) - 2 * (∑ a : Fin n, S a a) ^ 2 := by
    have hexp : ∀ a b : Fin n, (S a a - S b b) ^ 2 = (S a a) ^ 2 - 2 * (S a a * S b b) + (S b b) ^ 2 :=
      fun a b => by ring
    calc ∑ a : Fin n, ∑ b : Fin n, (S a a - S b b) ^ 2
        = ∑ a : Fin n, ∑ b : Fin n, ((S a a) ^ 2 - 2 * (S a a * S b b) + (S b b) ^ 2) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hexp a b))
      _ = ∑ a : Fin n, ((∑ b : Fin n, ((S a a) ^ 2 - 2 * (S a a * S b b))) + ∑ b : Fin n, (S b b) ^ 2) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_add_distrib)
      _ = (∑ a : Fin n, ∑ b : Fin n, ((S a a) ^ 2 - 2 * (S a a * S b b))) +
          (∑ _a : Fin n, ∑ b : Fin n, (S b b) ^ 2) := Finset.sum_add_distrib
      _ = ((∑ a : Fin n, ∑ _b : Fin n, (S a a) ^ 2) - (∑ a : Fin n, ∑ b : Fin n, 2 * (S a a * S b b))) +
          (∑ _a : Fin n, ∑ b : Fin n, (S b b) ^ 2) := by
          congr 1
          calc ∑ a : Fin n, ∑ b : Fin n, ((S a a) ^ 2 - 2 * (S a a * S b b))
              = ∑ a : Fin n, ((∑ _b : Fin n, (S a a) ^ 2) - ∑ b : Fin n, 2 * (S a a * S b b)) :=
                Finset.sum_congr rfl (fun a _ => Finset.sum_sub_distrib _ _)
            _ = (∑ a : Fin n, ∑ _b : Fin n, (S a a) ^ 2) - ∑ a : Fin n, ∑ b : Fin n, 2 * (S a a * S b b) :=
                Finset.sum_sub_distrib _ _
      _ = 2 * (n : ℝ) * (∑ a : Fin n, (S a a) ^ 2) - 2 * (∑ a : Fin n, S a a) ^ 2 := by
          rw [hA, hB, hC]; ring
  rw [htr] at hcs_expand
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv : ((m : ℝ) ^ 2) / (n : ℝ) ≤ ∑ a : Fin n, (S a a) ^ 2 :=
    (div_le_iff₀ hn_pos).mpr (by linarith)
  linarith

-- ============================================================================
-- Theorem 2 Proofs: Square-Root-Free Rankin Span Induction & Rigidity
-- ============================================================================

private def inSpan {N d : Nat} (B : Fin d → Vec N) (v : Vec N) : Prop :=
  ∃ c : Fin d → ℝ, ∀ a : Fin N, v a = ∑ r : Fin d, c r * B r a

private noncomputable def orthProj {N : Nat} (v x : Vec N) : Vec N :=
  fun a => normSq v * x a - dot x v * v a

private theorem dot_orthProj {N : Nat} (v x y : Vec N) :
    dot (orthProj v x) (orthProj v y) =
    normSq v * (normSq v * dot x y - dot x v * dot y v) := by
  have hexp : ∀ a : Fin N,
      orthProj v x a * orthProj v y a =
      ((normSq v * normSq v * (x a * y a) - normSq v * dot y v * (x a * v a)) -
       normSq v * dot x v * (y a * v a)) + dot x v * dot y v * (v a * v a) := by
    intro a; unfold orthProj; ring
  have h1 : dot (orthProj v x) (orthProj v y) =
      ∑ a : Fin N,
        (((normSq v * normSq v * (x a * y a) - normSq v * dot y v * (x a * v a)) -
          normSq v * dot x v * (y a * v a)) + dot x v * dot y v * (v a * v a)) :=
    Finset.sum_congr rfl (fun a _ => hexp a)
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  change normSq v * normSq v * dot x y - normSq v * dot y v * dot x v -
         normSq v * dot x v * dot y v + dot x v * dot y v * normSq v =
         normSq v * (normSq v * dot x y - dot x v * dot y v)
  ring

private theorem orthProj_inSpan_drop {N d : Nat} (B : Fin (d + 1) → Vec N)
    (v : Vec N) (β : Fin (d + 1) → ℝ) (hv : ∀ a : Fin N, v a = ∑ r : Fin (d + 1), β r * B r a)
    (r0 : Fin (d + 1)) (hβ : β r0 ≠ 0) (w : Vec N) (hw : inSpan B w) :
    inSpan (fun r : Fin d => orthProj v (B (r0.succAbove r))) (orthProj v w) := by
  rcases hw with ⟨c, hc⟩
  let γ : ℝ := c r0 / β r0
  let δ : Fin d → ℝ := fun r => c (r0.succAbove r) - γ * β (r0.succAbove r)
  have hw_decomp : ∀ a : Fin N,
      w a = γ * v a + ∑ r : Fin d, δ r * B (r0.succAbove r) a := by
    intro a
    have hv_a : v a = β r0 * B r0 a + ∑ r : Fin d, β (r0.succAbove r) * B (r0.succAbove r) a := by
      rw [hv a, Fin.sum_univ_succAbove _ r0]
    have hw_a : w a = c r0 * B r0 a + ∑ r : Fin d, c (r0.succAbove r) * B (r0.succAbove r) a := by
      rw [hc a, Fin.sum_univ_succAbove _ r0]
    have hsum_δ : ∑ r : Fin d, δ r * B (r0.succAbove r) a =
        (∑ r : Fin d, c (r0.succAbove r) * B (r0.succAbove r) a) -
        γ * (∑ r : Fin d, β (r0.succAbove r) * B (r0.succAbove r) a) := by
      have hterm : ∀ r : Fin d, δ r * B (r0.succAbove r) a =
          c (r0.succAbove r) * B (r0.succAbove r) a - γ * (β (r0.succAbove r) * B (r0.succAbove r) a) := by
        intro r; dsimp only [δ]; ring
      rw [Finset.sum_congr rfl (fun r _ => hterm r), Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hw_a, hv_a, hsum_δ]
    have hγβ : γ * β r0 = c r0 := div_mul_cancel₀ (c r0) hβ
    linear_combination -B r0 a * hγβ
  have hdot_w : dot w v = γ * normSq v + ∑ r : Fin d, δ r * dot (B (r0.succAbove r)) v := by
    have h1 : dot w v = ∑ a : Fin N, (γ * (v a * v a) + ∑ r : Fin d, δ r * (B (r0.succAbove r) a * v a)) := by
      unfold dot
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hw_decomp a, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl (fun r _ => by ring)
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← Finset.mul_sum]; rfl
  refine ⟨δ, fun a => ?_⟩
  have hrhs : ∑ r : Fin d, δ r * orthProj v (B (r0.succAbove r)) a =
      normSq v * (∑ r : Fin d, δ r * B (r0.succAbove r) a) -
      (∑ r : Fin d, δ r * dot (B (r0.succAbove r)) v) * v a := by
    have hterm : ∀ r : Fin d, δ r * orthProj v (B (r0.succAbove r)) a =
        normSq v * (δ r * B (r0.succAbove r) a) - (δ r * dot (B (r0.succAbove r)) v) * v a := by
      intro r; unfold orthProj; ring
    rw [Finset.sum_congr rfl (fun r _ => hterm r), Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hrhs]
  unfold orthProj
  rw [hw_decomp a, hdot_w]
  ring

private theorem rankin_span (N : Nat) :
    ∀ (d : Nat) (B : Fin d → Vec N) (v : Fin (2 * d + 1) → Vec N),
      (∀ i : Fin (2 * d + 1), inSpan B (v i)) →
      (∀ i : Fin (2 * d + 1), ∃ a : Fin N, v i a ≠ 0) →
      (∀ i j : Fin (2 * d + 1), i ≠ j → dot (v i) (v j) ≤ 0) →
      False
  | 0, B, v, hspan, hnz, _ => by
    rcases hspan ⟨0, by omega⟩ with ⟨c, hc⟩
    rcases hnz ⟨0, by omega⟩ with ⟨a, ha⟩
    have h0 : v ⟨0, by omega⟩ a = 0 := by rw [hc a]; simp
    exact ha h0
  | d + 1, B, v, hspan, hnz, hnonpos => by
    let idxLast : Fin (2 * (d + 1) + 1) := Fin.last (2 * d + 2)
    let vLast : Vec N := v idxLast
    have hnv : 0 < normSq vLast := normSq_pos_of_ne_zero (hnz idxLast)
    rcases hspan idxLast with ⟨β, hβ_eq⟩
    have hβ_nz : ∃ r0 : Fin (d + 1), β r0 ≠ 0 := by
      by_contra hall
      push_neg at hall
      rcases hnz idxLast with ⟨a, ha⟩
      have h0 : vLast a = 0 := by
        dsimp only [vLast]
        rw [hβ_eq a]
        exact Finset.sum_eq_zero (fun r _ => by rw [hall r]; ring)
      exact ha h0
    rcases hβ_nz with ⟨r0, hr0⟩
    let B' : Fin d → Vec N := fun r => orthProj vLast (B (r0.succAbove r))
    let u : Fin (2 * d + 2) → Vec N := fun i => orthProj vLast (v i.castSucc)
    have hu_unique_zero : ∀ i1 i2 : Fin (2 * d + 2), i1 ≠ i2 →
        (∀ a : Fin N, u i1 a = 0) → (∀ a : Fin N, u i2 a = 0) → False := by
      intro i1 i2 hne hz1 hz2
      have heq1 : ∀ a : Fin N, normSq vLast * v i1.castSucc a = dot (v i1.castSucc) vLast * vLast a := by
        intro a; have := hz1 a; unfold u orthProj at this; linarith
      have heq2 : ∀ a : Fin N, normSq vLast * v i2.castSucc a = dot (v i2.castSucc) vLast * vLast a := by
        intro a; have := hz2 a; unfold u orthProj at this; linarith
      have hd1_neg : dot (v i1.castSucc) vLast < 0 := by
        have hle : dot (v i1.castSucc) vLast ≤ 0 :=
          hnonpos i1.castSucc idxLast (Fin.castSucc_lt_last i1).ne
        have hne0 : dot (v i1.castSucc) vLast ≠ 0 := by
          intro h0
          rcases hnz i1.castSucc with ⟨a, ha⟩
          have h1 := heq1 a
          rw [h0, zero_mul] at h1
          have hnv0 : normSq vLast ≠ 0 := ne_of_gt hnv
          exact ha ((mul_eq_zero.mp h1).resolve_left hnv0)
        exact lt_of_le_of_ne hle hne0
      have hd2_neg : dot (v i2.castSucc) vLast < 0 := by
        have hle : dot (v i2.castSucc) vLast ≤ 0 :=
          hnonpos i2.castSucc idxLast (Fin.castSucc_lt_last i2).ne
        have hne0 : dot (v i2.castSucc) vLast ≠ 0 := by
          intro h0
          rcases hnz i2.castSucc with ⟨a, ha⟩
          have h2 := heq2 a
          rw [h0, zero_mul] at h2
          have hnv0 : normSq vLast ≠ 0 := ne_of_gt hnv
          exact ha ((mul_eq_zero.mp h2).resolve_left hnv0)
        exact lt_of_le_of_ne hle hne0
      have hprod_eq : normSq vLast ^ 2 * dot (v i1.castSucc) (v i2.castSucc) =
          dot (v i1.castSucc) vLast * dot (v i2.castSucc) vLast * normSq vLast := by
        calc normSq vLast ^ 2 * dot (v i1.castSucc) (v i2.castSucc)
            = ∑ a : Fin N, (normSq vLast * v i1.castSucc a) * (normSq vLast * v i2.castSucc a) := by
              unfold dot; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun a _ => by ring)
          _ = ∑ a : Fin N, (dot (v i1.castSucc) vLast * vLast a) * (dot (v i2.castSucc) vLast * vLast a) :=
              Finset.sum_congr rfl (fun a _ => by rw [heq1 a, heq2 a])
          _ = dot (v i1.castSucc) vLast * dot (v i2.castSucc) vLast * normSq vLast := by
              unfold normSq dot; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun a _ => by ring)
      have h12_le : dot (v i1.castSucc) (v i2.castSucc) ≤ 0 :=
        hnonpos i1.castSucc i2.castSucc (fun h => hne (Fin.castSucc_injective _ h))
      have hpos_rhs : 0 < dot (v i1.castSucc) vLast * dot (v i2.castSucc) vLast * normSq vLast :=
        mul_pos (mul_pos_of_neg_of_neg hd1_neg hd2_neg) hnv
      have hle_lhs : normSq vLast ^ 2 * dot (v i1.castSucc) (v i2.castSucc) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h12_le
      linarith
    have hk0_exists : ∃ k0 : Fin (2 * d + 2),
        ∀ i : Fin (2 * d + 1), ∃ a : Fin N, u (k0.succAbove i) a ≠ 0 := by
      by_cases hex : ∃ k0 : Fin (2 * d + 2), ∀ a : Fin N, u k0 a = 0
      · rcases hex with ⟨k0, hk0⟩
        refine ⟨k0, fun i => ?_⟩
        by_contra hall
        push_neg at hall
        exact hu_unique_zero k0 (k0.succAbove i) (Fin.succAbove_ne k0 i).symm hk0 hall
      · push_neg at hex
        exact ⟨Fin.last (2 * d + 1), fun i => hex (Fin.succAbove (Fin.last (2 * d + 1)) i)⟩
    rcases hk0_exists with ⟨k0, hk0_nz⟩
    let u' : Fin (2 * d + 1) → Vec N := fun i => u (k0.succAbove i)
    have hu'_span : ∀ i : Fin (2 * d + 1), inSpan B' (u' i) :=
      fun i => orthProj_inSpan_drop B vLast β hβ_eq r0 hr0 (v (k0.succAbove i).castSucc) (hspan _)
    have hu'_nonpos : ∀ i j : Fin (2 * d + 1), i ≠ j → dot (u' i) (u' j) ≤ 0 := by
      intro i j hij
      dsimp only [u', u]
      rw [dot_orthProj]
      have hne_cast : (k0.succAbove i).castSucc ≠ (k0.succAbove j).castSucc := by
        intro h
        exact hij (Fin.succAbove_right_injective (Fin.castSucc_injective _ h))
      have h1 : dot (v (k0.succAbove i).castSucc) (v (k0.succAbove j).castSucc) ≤ 0 :=
        hnonpos _ _ hne_cast
      have h2 : dot (v (k0.succAbove i).castSucc) vLast ≤ 0 :=
        hnonpos _ idxLast (Fin.castSucc_lt_last _).ne
      have h3 : dot (v (k0.succAbove j).castSucc) vLast ≤ 0 :=
        hnonpos _ idxLast (Fin.castSucc_lt_last _).ne
      have hinner : normSq vLast * dot (v (k0.succAbove i).castSucc) (v (k0.succAbove j).castSucc) -
          dot (v (k0.succAbove i).castSucc) vLast * dot (v (k0.succAbove j).castSucc) vLast ≤ 0 := by
        nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hnv) hinner
    exact rankin_span N d B' u' hu'_span hk0_nz hu'_nonpos

private noncomputable def stdBasis (n : Nat) : Fin n → Vec n :=
  fun r a => if r = a then 1 else 0

private theorem inSpan_stdBasis {n : Nat} (v : Vec n) : inSpan (stdBasis n) v := by
  refine ⟨v, fun a => ?_⟩
  unfold stdBasis
  have hterm : ∀ r : Fin n, v r * (if r = a then (1 : ℝ) else 0) = if r = a then v a else 0 := by
    intro r
    by_cases hra : r = a
    · subst hra; simp
    · simp [hra]
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  simp

theorem rankin_obtuse_impossibility (n : Nat) (v : Fin (2 * n + 1) → Vec n)
    (hnz : ∀ i : Fin (2 * n + 1), ∃ a : Fin n, v i a ≠ 0)
    (hnonpos : ∀ i j : Fin (2 * n + 1), i ≠ j → dot (v i) (v j) ≤ 0) :
    False :=
  rankin_span n n (stdBasis n) v (fun i => inSpan_stdBasis (v i)) hnz hnonpos

theorem rankin_cross_polytope_rigidity {n : Nat} (hn : 0 < n) (W : Fin (2 * n) → Vec n)
    (hU : IsUnitFrame W)
    (hnonpos : ∀ i j : Fin (2 * n), i ≠ j → dot (W i) (W j) ≤ 0) :
    IsCrossPolytope W ∧ HasCoherenceAtLeast W 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hpart : ∀ i : Fin (2 * (d + 1)), ∃ j : Fin (2 * (d + 1)), j ≠ i ∧
      (∀ a : Fin (d + 1), W j a = -W i a) ∧
      (∀ k : Fin (2 * (d + 1)), k ≠ i → k ≠ j → dot (W i) (W k) = 0) := by
    intro i
    let vi : Vec (d + 1) := W i
    have hvi_norm : normSq vi = 1 := hU i
    have hvi_nz : ∃ r0 : Fin (d + 1), vi r0 ≠ 0 := by
      by_contra hall
      push_neg at hall
      have h0 : normSq vi = 0 := by unfold normSq dot; exact Finset.sum_eq_zero (fun a _ => by rw [hall a]; ring)
      linarith
    rcases hvi_nz with ⟨r0, hr0⟩
    have hantip : ∃ j : Fin (2 * (d + 1)), j ≠ i ∧ ∀ a : Fin (d + 1), W j a = -vi a := by
      by_contra hno
      push_neg at hno
      rcases inSpan_stdBasis vi with ⟨β, hβ_eq⟩
      have hβ_r0 : β r0 ≠ 0 := by
        have hval : vi r0 = β r0 := by
          rw [hβ_eq r0]; unfold stdBasis
          have ht : ∀ r : Fin (d + 1), β r * (if r = r0 then (1 : ℝ) else 0) = if r = r0 then β r0 else 0 := by
            intro r; by_cases h : r = r0 <;> simp [h]
          rw [Finset.sum_congr rfl (fun r _ => ht r)]; simp
        rw [← hval]; exact hr0
      let B' : Fin d → Vec (d + 1) := fun r => orthProj vi (stdBasis (d + 1) (r0.succAbove r))
      let u : Fin (2 * d + 1) → Vec (d + 1) := fun k => orthProj vi (W (i.succAbove k))
      have hu_span : ∀ k : Fin (2 * d + 1), inSpan B' (u k) :=
        fun k => orthProj_inSpan_drop (stdBasis (d + 1)) vi β hβ_eq r0 hβ_r0 (W (i.succAbove k)) (inSpan_stdBasis _)
      have hu_nz : ∀ k : Fin (2 * d + 1), ∃ a : Fin (d + 1), u k a ≠ 0 := by
        intro k
        by_contra hzero
        push_neg at hzero
        have hns : normSq (u k) = 0 := by unfold normSq dot; exact Finset.sum_eq_zero (fun a _ => by rw [hzero a]; ring)
        have hns_eq : normSq (u k) = 1 - (dot (W (i.succAbove k)) vi) ^ 2 := by
          dsimp only [u]; unfold normSq; rw [dot_orthProj, hvi_norm, show dot (W (i.succAbove k)) (W (i.succAbove k)) = 1 from hU _]
          ring
        have hdot_le : dot (W (i.succAbove k)) vi ≤ 0 :=
          hnonpos (i.succAbove k) i (Fin.succAbove_ne i k)
        have hdot_neg1 : dot (W (i.succAbove k)) vi = -1 := by
          have hsq1 : (dot (W (i.succAbove k)) vi) ^ 2 = 1 := by linarith
          nlinarith
        have hsum_norm : normSq (fun a => W (i.succAbove k) a + vi a) = 0 := by
          unfold normSq dot
          have hexp : ∀ a : Fin (d + 1),
              (W (i.succAbove k) a + vi a) * (W (i.succAbove k) a + vi a) =
              W (i.succAbove k) a * W (i.succAbove k) a + 2 * (W (i.succAbove k) a * vi a) + vi a * vi a :=
            fun a => by ring
          rw [Finset.sum_congr rfl (fun a _ => hexp a), Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          change normSq (W (i.succAbove k)) + 2 * dot (W (i.succAbove k)) vi + normSq vi = 0
          rw [hU _, hvi_norm, hdot_neg1]; ring
        have hsum_z := eq_zero_of_normSq_eq_zero hsum_norm
        rcases hno (i.succAbove k) (Fin.succAbove_ne i k) with ⟨a, ha⟩
        have := hsum_z a
        exact ha (by linarith)
      have hu_nonpos : ∀ k1 k2 : Fin (2 * d + 1), k1 ≠ k2 → dot (u k1) (u k2) ≤ 0 := by
        intro k1 k2 hne
        dsimp only [u]
        rw [dot_orthProj, hvi_norm]
        have h1 : dot (W (i.succAbove k1)) (W (i.succAbove k2)) ≤ 0 :=
          hnonpos _ _ (fun h => hne (Fin.succAbove_right_injective h))
        have h2 : dot (W (i.succAbove k1)) vi ≤ 0 := hnonpos _ i (Fin.succAbove_ne i k1)
        have h3 : dot (W (i.succAbove k2)) vi ≤ 0 := hnonpos _ i (Fin.succAbove_ne i k2)
        nlinarith
      exact rankin_span (d + 1) d B' u hu_span hu_nz hu_nonpos
    rcases hantip with ⟨j, hji, hneg⟩
    refine ⟨j, hji, hneg, fun k hki hkj => ?_⟩
    have h1 : dot (W i) (W k) ≤ 0 := hnonpos i k (Ne.symm hki)
    have h2 : dot (W j) (W k) ≤ 0 := hnonpos j k (Ne.symm hkj)
    have hjk : dot (W j) (W k) = -dot (W i) (W k) := by
      have heq : dot (W j) (W k) = dot (fun a => -W i a) (W k) := by
        unfold dot; refine Finset.sum_congr rfl (fun a _ => by rw [hneg a])
      rw [heq, dot_neg_left]
    linarith
  refine ⟨⟨hU, hpart⟩, ?_⟩
  let i0 : Fin (2 * (d + 1)) := ⟨0, by omega⟩
  rcases hpart i0 with ⟨j0, hj0_ne, hj0_neg, _⟩
  refine ⟨i0, j0, Ne.symm hj0_ne, ?_⟩
  have hdot : dot (W i0) (W j0) = -1 := by
    have heq : dot (W i0) (W j0) = dot (W i0) (fun a => -W i0 a) := by
      unfold dot; refine Finset.sum_congr rfl (fun a _ => by rw [hj0_neg a])
    rw [heq, dot_neg_right, show dot (W i0) (W i0) = 1 from hU i0]
  rw [hdot]; norm_num

-- ============================================================================
-- Theorem 3 Proof: Cross-Polytope Minimizer Classification for the Restricted
-- One-Sparse Zero-Bias Unit-Column Squared-Overlap Objective at m = 2n (Motivated by MAIS-04)
-- ============================================================================

private noncomputable def crossPolytope (n : Nat) : Fin (2 * n) → Vec n :=
  fun k a =>
    if k.val < n then
      if k.val = a.val then 1 else 0
    else
      if k.val - n = a.val then -1 else 0

private theorem crossPolytope_isCrossPolytope {n : Nat} (hn : 0 < n) :
    IsCrossPolytope (crossPolytope n) := by
  have _ := hn
  constructor
  · intro k
    unfold normSq dot crossPolytope
    by_cases hk : k.val < n
    · simp only [hk, ↓reduceIte]
      have hterm : ∀ a : Fin n,
          (if k.val = a.val then (1 : ℝ) else 0) * (if k.val = a.val then 1 else 0) =
          if a = ⟨k.val, hk⟩ then 1 else 0 := by
        intro a
        by_cases ha : a = ⟨k.val, hk⟩
        · subst ha; simp
        · have hne : k.val ≠ a.val := fun h => ha (Fin.ext h.symm)
          simp [ha, hne]
      rw [Finset.sum_congr rfl (fun a _ => hterm a)]; simp
    · simp only [hk, ↓reduceIte]
      have hlt : k.val - n < n := by omega
      have hterm : ∀ a : Fin n,
          (if k.val - n = a.val then (-1 : ℝ) else 0) * (if k.val - n = a.val then -1 else 0) =
          if a = ⟨k.val - n, hlt⟩ then 1 else 0 := by
        intro a
        by_cases ha : a = ⟨k.val - n, hlt⟩
        · subst ha; simp
        · have hne : k.val - n ≠ a.val := fun h => ha (Fin.ext h.symm)
          simp [ha, hne]
      rw [Finset.sum_congr rfl (fun a _ => hterm a)]; simp
  · intro i
    by_cases hi : i.val < n
    · let j : Fin (2 * n) := ⟨i.val + n, by omega⟩
      have hji : j ≠ i := fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega
      have hj_not_lt : ¬ j.val < n := by dsimp [j]; omega
      have hj_sub : j.val - n = i.val := by dsimp [j]; omega
      refine ⟨j, hji, ?_, ?_⟩
      · intro a; unfold crossPolytope
        simp only [hi, hj_not_lt, hj_sub, ↓reduceIte]
        split_ifs <;> norm_num
      · intro k hki hkj
        unfold dot crossPolytope
        refine Finset.sum_eq_zero (fun a _ => ?_)
        simp only [hi, ↓reduceIte]
        by_cases hk : k.val < n
        · simp only [hk, ↓reduceIte]
          by_cases hia : i.val = a.val
          · have hne : k.val ≠ a.val := fun h => hki (Fin.ext (by omega))
            simp [hia, hne]
          · simp [hia]
        · simp only [hk, ↓reduceIte]
          by_cases hia : i.val = a.val
          · have hne : k.val - n ≠ a.val := fun h => hkj (Fin.ext (by dsimp [j]; omega))
            simp [hia, hne]
          · simp [hia]
    · let j : Fin (2 * n) := ⟨i.val - n, by omega⟩
      have hji : j ≠ i := fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega
      have hj_lt : j.val < n := by dsimp [j]; omega
      refine ⟨j, hji, ?_, ?_⟩
      · intro a; unfold crossPolytope
        simp only [hi, hj_lt, ↓reduceIte]
        change (if i.val - n = a.val then (1 : ℝ) else 0) = -(if i.val - n = a.val then (-1 : ℝ) else 0)
        split_ifs <;> norm_num
      · intro k hki hkj
        unfold dot crossPolytope
        refine Finset.sum_eq_zero (fun a _ => ?_)
        simp only [hi, ↓reduceIte]
        by_cases hk : k.val < n
        · simp only [hk, ↓reduceIte]
          by_cases hia : i.val - n = a.val
          · have hne : k.val ≠ a.val := fun h => hkj (Fin.ext (by dsimp [j]; omega))
            simp [hia, hne]
          · simp [hia]
        · simp only [hk, ↓reduceIte]
          by_cases hia : i.val - n = a.val
          · have hne : k.val - n ≠ a.val := fun h => hki (Fin.ext (by omega))
            simp [hia, hne]
          · simp [hia]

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
  let Wstar := crossPolytope n
  have hcp : IsCrossPolytope Wstar := crossPolytope_isCrossPolytope hn
  rcases crossPolytope_eval Wstar hcp with ⟨htask_star, hl2_star, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden_cast : ((2 * n * (2 * n - 1) : Nat) : ℝ) = (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hden_pos : (0 : ℝ) < ((2 * n * (2 * n - 1) : Nat) : ℝ) := by
    rw [hden_cast]; positivity
  have h2n_eq : ((2 * n : Nat) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
  have hreg_star : regLossL2 lam Wstar = lam / (2 * (n : ℝ) - 1) := by
    unfold regLossL2
    rw [htask_star, hl2_star, h2n_eq, hden_cast]
    have h2n_ne : (2 : ℝ) * (n : ℝ) ≠ 0 := by linarith
    have h2n1_ne : 2 * (n : ℝ) - 1 ≠ 0 := ne_of_gt h2n1_pos
    field_simp
    ring
  have hwelch_2n : ∀ W : Fin (2 * n) → Vec n, IsUnitFrame W → 2 * (n : ℝ) ≤ offDiagL2 W := by
    intro W hU
    have hw := welch_frame_potential_floor hn W hU
    rw [h2n_eq] at hw
    have hsimp : (2 * (n : ℝ)) ^ 2 / (n : ℝ) - 2 * (n : ℝ) = 2 * (n : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp; ring
    linarith
  have hmin : ∀ W : Fin (2 * n) → Vec n, IsUnitFrame W → regLossL2 lam Wstar ≤ regLossL2 lam W := by
    intro W hU
    have htl : 0 ≤ taskLoss W := taskLoss_nonneg W
    have hl2 : 2 * (n : ℝ) ≤ offDiagL2 W := hwelch_2n W hU
    have hdiv_le : (2 * (n : ℝ)) / ((2 * n * (2 * n - 1) : Nat) : ℝ) ≤
                   offDiagL2 W / ((2 * n * (2 * n - 1) : Nat) : ℝ) :=
      div_le_div_of_nonneg_right hl2 (le_of_lt hden_pos)
    have hpen_le : lam * ((2 * (n : ℝ)) / ((2 * n * (2 * n - 1) : Nat) : ℝ)) ≤
                   lam * (offDiagL2 W / ((2 * n * (2 * n - 1) : Nat) : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiv_le hlam
    unfold regLossL2
    rw [htask_star, hl2_star, h2n_eq]
    linarith
  refine ⟨Wstar, hcp, htask_star, hreg_star, hmin, ?_⟩
  intro W hU hglob
  have hle_star : regLossL2 lam W ≤ regLossL2 lam Wstar := hglob Wstar hcp.1
  have htl_nonneg : 0 ≤ taskLoss W := taskLoss_nonneg W
  have hl2 : 2 * (n : ℝ) ≤ offDiagL2 W := hwelch_2n W hU
  have hpen_le : lam * ((2 * (n : ℝ)) / ((2 * n * (2 * n - 1) : Nat) : ℝ)) ≤
                 lam * (offDiagL2 W / ((2 * n * (2 * n - 1) : Nat) : ℝ)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl2 (le_of_lt hden_pos)) hlam
  have htask_zero : taskLoss W = 0 := by
    unfold regLossL2 at hle_star
    rw [htask_star, hl2_star, h2n_eq] at hle_star
    linarith
  exact rankin_cross_polytope_rigidity hn W hU (nonpos_of_taskLoss_eq_zero W htask_zero)

-- ============================================================================
-- Theorem 4 Proof: Explicit Pythagorean Unit Frame Repair Under ℓ₄ Penalty
-- ============================================================================

private noncomputable def pythFan4 : Fin 4 → Vec 2
  | ⟨0, _⟩ => fun a => if a.val = 0 then 1 else 0
  | ⟨1, _⟩ => fun a => if a.val = 0 then (3 : ℝ) / 5 else (4 : ℝ) / 5
  | ⟨2, _⟩ => fun a => if a.val = 0 then 0 else 1
  | ⟨3, _⟩ => fun a => if a.val = 0 then -(4 : ℝ) / 5 else (3 : ℝ) / 5

private theorem pythFan4_unit : IsUnitFrame pythFan4 := by
  intro i
  fin_cases i <;> simp [normSq, dot, Fin.sum_univ_two, pythFan4] <;> norm_num

private theorem pythFan4_coh : HasCoherenceAtMost pythFan4 ((4 : ℝ) / 5) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp [dot, Fin.sum_univ_two, pythFan4]; norm_num)

private theorem pythFan4_task : taskLoss pythFan4 = (68 : ℝ) / 25 := by
  unfold taskLoss
  simp only [Fin.sum_univ_four]
  simp [dot, relu, Fin.sum_univ_two, pythFan4]
  norm_num

private theorem pythFan4_l4 : offDiagL4 pythFan4 = (1348 : ℝ) / 625 := by
  unfold offDiagL4
  simp only [Fin.sum_univ_four]
  simp [dot, Fin.sum_univ_two, pythFan4]
  norm_num

theorem mais04_l4_strict_improvement_2d (lam : ℝ) (hlam : 18 < lam) :
    ∃ W : Fin 4 → Vec 2,
      IsUnitFrame W ∧
      HasCoherenceAtMost W ((4 : ℝ) / 5) ∧
      ∀ Wcp : Fin 4 → Vec 2, IsCrossPolytope Wcp → regLossL4 lam W < regLossL4 lam Wcp := by
  refine ⟨pythFan4, pythFan4_unit, pythFan4_coh, ?_⟩
  intro Wcp hcp
  rcases crossPolytope_eval Wcp hcp with ⟨htl_cp, _, hl4_cp⟩
  unfold regLossL4
  rw [pythFan4_task, pythFan4_l4, htl_cp, hl4_cp]
  norm_num
  linarith

end SuperpositionCoherence
