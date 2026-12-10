import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Normed.Module.Completion

open Filter Topology
open scoped InnerProductSpace

namespace TransitiveContractions

noncomputable section

/-- A bounded linear operator `A : H →L[ℂ] H` is a contraction if `‖A‖ ≤ 1`. -/
def IsContraction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) : Prop :=
  ‖A‖ ≤ 1

/-- A bounded linear operator `A : H →L[ℂ] H` is transitive if its only closed
`A`-invariant subspaces are `⊥` and `⊤`. -/
def IsTransitive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) : Prop :=
  ∀ M : Submodule ℂ H, IsClosed (M : Set H) → (∀ x ∈ M, A x ∈ M) → M = ⊥ ∨ M = ⊤

/-- A contraction `A : H →L[ℂ] H` is of class `C₀₀` if both `A^n` and `(A^*)^n`
converge strongly to `0`. -/
def IsC00 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) : Prop :=
  IsContraction A ∧
    (∀ x : H, Tendsto (fun n : ℕ => (A ^ n) x) atTop (𝓝 0)) ∧
    (∀ x : H, Tendsto (fun n : ℕ => ((ContinuousLinearMap.adjoint A) ^ n) x) atTop (𝓝 0))

/-- Polynomial Lipschitz constant `C_R(p) = ∑_{k ≥ 1} k |c_k| R^{k-1}`. -/
def polyLipschitzConst (R : ℝ) (p : Polynomial ℂ) : ℝ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), if k = 0 then 0 else (k : ℝ) * ‖p.coeff k‖ * R ^ (k - 1)

theorem polyLipschitzConst_nonneg {R : ℝ} (hR : 0 ≤ R) (p : Polynomial ℂ) :
    0 ≤ polyLipschitzConst R p := by
  unfold polyLipschitzConst
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact le_rfl
  · positivity

/-- Polynomial evaluation on a Banach algebra satisfies `‖p(X) - p(Y)‖ ≤ C_R(p) ‖X - Y‖`
whenever `‖X‖, ‖Y‖ ≤ R` and `1 ≤ R`. -/
theorem norm_aeval_sub_aeval_le {𝒜 : Type*} [NormedRing 𝒜] [NormOneClass 𝒜] [NormedAlgebra ℂ 𝒜]
    {R : ℝ} (hR : 1 ≤ R) {X Y : 𝒜} (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) (p : Polynomial ℂ) :
    ‖Polynomial.aeval X p - Polynomial.aeval Y p‖ ≤ polyLipschitzConst R p * ‖X - Y‖ := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hpow : ∀ k : ℕ, ‖X ^ k - Y ^ k‖ ≤
      (if k = 0 then (0 : ℝ) else (k : ℝ) * R ^ (k - 1)) * ‖X - Y‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h_id : X ^ (k + 1) - Y ^ (k + 1) = X ^ k * (X - Y) + (X ^ k - Y ^ k) * Y := by
        rw [pow_succ, pow_succ]; noncomm_ring
      rw [h_id]
      have hXk : ‖X ^ k‖ ≤ R ^ k := by
        cases k with
        | zero => simp
        | succ k => exact (norm_pow_le' X (Nat.succ_pos k)).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)
      have h1 : ‖X ^ k * (X - Y)‖ ≤ R ^ k * ‖X - Y‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hXk (norm_nonneg _))
      have h2 : ‖(X ^ k - Y ^ k) * Y‖ ≤
          ((if k = 0 then (0 : ℝ) else (k : ℝ) * R ^ (k - 1)) * ‖X - Y‖) * R :=
        (norm_mul_le _ _).trans (mul_le_mul ih hY (norm_nonneg _)
          (mul_nonneg (by split_ifs <;> positivity) (norm_nonneg _)))
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        push_cast
        ring_nf
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k • X ^ k - p.coeff k • Y ^ k‖
      = ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ * ‖X ^ k - Y ^ k‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← smul_sub, norm_smul]
    _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1),
          (if k = 0 then 0 else (k : ℝ) * ‖p.coeff k‖ * R ^ (k - 1)) * ‖X - Y‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk := mul_le_mul_of_nonneg_left (hpow k) (norm_nonneg (p.coeff k))
          refine hk.trans_eq ?_
          split_ifs <;> ring
    _ = polyLipschitzConst R p * ‖X - Y‖ := by
          rw [← Finset.sum_mul]
          rfl

end

end TransitiveContractions
