import SpectraTransitive.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 7: Transitivity from the Two Marked Copies

This module formalizes Section 7 (Proposition 7.1, *Separation along the marked copies*) of
*Spectra of Transitive Contractions and Halmos's Third Problem*:
- `MarkedTowerData`: the tower of finite-dimensional subspaces `E j` with two orthogonal marked
  copies `J_minus j, J_plus j : E j →ₗᵢ[ℂ] E (j + 1)`, Reach, Split, summable error budget, and
  polynomial transfer.
- `gamma_sum_of_geom_bound` and `gamma_sum_of_tsum_le`: helper lemmas deriving the finite partial
  sum hypothesis `γ_sum` from a geometric decay bound or a `tsum` bound.
- `MarkedTowerData.separation`: Proposition 7.1 (polynomial norm `≤ 1` and real pairing `≥ μ n / 8`).
- `MarkedTowerData.isTransitive`: transitivity of the limit operator `A`.
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace
open Filter Metric Set Polynomial ContinuousLinearMap

namespace SpectraTransitive

section GammaHelpers

/-- Helper lemma: a geometric decay bound `γ (j + 1) ≤ 2^(-j - 3) * μ n` for `j ≥ n` implies
the finite partial sum bound `∑ j ∈ Finset.Ico n (m + 1), γ (j + 1) ≤ μ n / 8` for `n ≥ 1`. -/
lemma gamma_sum_of_geom_bound {γ μ : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hμ : 0 ≤ μ n)
    (hγ : ∀ j, n ≤ j → γ (j + 1) ≤ (2 : ℝ) ^ (-(j : ℤ) - 3) * μ n) :
    ∀ m ≥ n, (∑ j ∈ Finset.Ico n (m + 1), γ (j + 1)) ≤ μ n / 8 := by
  intro m hm
  have hle : ∑ j ∈ Finset.Ico n (m + 1), γ (j + 1) ≤
      ∑ j ∈ Finset.Ico n (m + 1), (2 : ℝ) ^ (-(j : ℤ) - 3) * μ n := by
    apply Finset.sum_le_sum
    intro j hj
    exact hγ j (Finset.mem_Ico.mp hj).1
  have hgeom : ∑ j ∈ Finset.Ico n (m + 1), (2 : ℝ) ^ (-(j : ℤ) - 3) ≤ 1 / 8 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hshift : ∑ j ∈ Finset.Ico n (n + k + 1), (2 : ℝ) ^ (-(j : ℤ) - 3) =
        (2 : ℝ) ^ (-(n : ℤ) - 3) * ∑ i ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - n) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_Ico] at hj₁ hj₂
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨n + i, ?_, by omega⟩
        rw [Finset.mem_Ico]
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hsub : -(j : ℤ) - 3 = (-(n : ℤ) - 3) + (-(j - n : ℕ) : ℤ) := by
          omega
        rw [hsub, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast,
          one_div, inv_pow]
    rw [hshift]
    have hsum_le : ∑ i ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ i) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have heq : ((1 / 2 : ℝ) ^ (k + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (k + 1) := by
        ring
      linarith
    have hpow_le : (2 : ℝ) ^ (-(n : ℤ) - 3) ≤ 1 / 16 := by
      have hexp : -(n : ℤ) - 3 ≤ (-4 : ℤ) := by omega
      calc (2 : ℝ) ^ (-(n : ℤ) - 3)
          ≤ (2 : ℝ) ^ (-4 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hexp
        _ = 1 / 16 := by norm_num
    have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℤ) - 3) := by positivity
    calc (2 : ℝ) ^ (-(n : ℤ) - 3) * ∑ i ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ i)
        ≤ (2 : ℝ) ^ (-(n : ℤ) - 3) * 2 := mul_le_mul_of_nonneg_left hsum_le hpow_nonneg
      _ ≤ (1 / 16) * 2 := mul_le_mul_of_nonneg_right hpow_le (by norm_num)
      _ = 1 / 8 := by norm_num
  calc ∑ j ∈ Finset.Ico n (m + 1), γ (j + 1)
      ≤ ∑ j ∈ Finset.Ico n (m + 1), (2 : ℝ) ^ (-(j : ℤ) - 3) * μ n := hle
    _ = (∑ j ∈ Finset.Ico n (m + 1), (2 : ℝ) ^ (-(j : ℤ) - 3)) * μ n := (Finset.sum_mul ..).symm
    _ ≤ (1 / 8) * μ n := mul_le_mul_of_nonneg_right hgeom hμ
    _ = μ n / 8 := by ring

/-- Helper lemma: a `tsum` tail bound `∑' i, γ (n + i + 1) ≤ μ n / 8` for a nonnegative summable
sequence `γ` implies the finite partial sum bound `∑ j ∈ Finset.Ico n (m + 1), γ (j + 1) ≤ μ n / 8`. -/
lemma gamma_sum_of_tsum_le {γ μ : ℕ → ℝ} {n : ℕ}
    (hγ_nonneg : ∀ j, 0 ≤ γ j)
    (hsum : Summable (fun i : ℕ => γ (n + i + 1)))
    (htail : (∑' i : ℕ, γ (n + i + 1)) ≤ μ n / 8) :
    ∀ m ≥ n, (∑ j ∈ Finset.Ico n (m + 1), γ (j + 1)) ≤ μ n / 8 := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hshift : ∑ j ∈ Finset.Ico n (n + k + 1), γ (j + 1) =
      ∑ i ∈ Finset.range (k + 1), γ (n + i + 1) := by
    refine Finset.sum_bij (fun j _ => j - n) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨n + i, ?_, by omega⟩
      rw [Finset.mem_Ico]
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      congr 1
      omega
  rw [hshift]
  exact (hsum.sum_le_tsum (Finset.range (k + 1)) (fun i _ => hγ_nonneg _)).trans htail

end GammaHelpers

section BinaryPaths

/-- Binary paths of length `k`, indexing the random choices of marked copies from level `n + k`
down to level `n`. -/
inductive BinaryPath : ℕ → Type
  | nil : BinaryPath 0
  | cons {k : ℕ} : Bool → BinaryPath k → BinaryPath (k + 1)

/-- Sum of a function over all binary paths of length `k`. -/
def pathSum {M : Type*} [AddCommMonoid M] : ∀ {k : ℕ}, (BinaryPath k → M) → M
  | 0, f => f .nil
  | _ + 1, f => pathSum (fun ω => f (.cons false ω)) + pathSum (fun ω => f (.cons true ω))

lemma pathSum_add {M : Type*} [AddCommMonoid M] :
    ∀ {k : ℕ} (f g : BinaryPath k → M),
      pathSum (fun ω => f ω + g ω) = pathSum f + pathSum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [pathSum, pathSum_add]
    abel

lemma pathSum_const_real :
    ∀ {k : ℕ} (c : ℝ), pathSum (k := k) (fun _ => c) = (2 : ℝ) ^ k * c
  | 0, c => by simp [pathSum]
  | k + 1, c => by
    simp only [pathSum, pathSum_const_real]
    ring

lemma pathSum_mul_left :
    ∀ {k : ℕ} (c : ℝ) (f : BinaryPath k → ℝ),
      pathSum (fun ω => c * f ω) = c * pathSum f
  | 0, _, _ => rfl
  | _ + 1, c, f => by
    simp only [pathSum, pathSum_mul_left]
    ring

lemma pathSum_le_pathSum :
    ∀ {k : ℕ} {f g : BinaryPath k → ℝ},
      (∀ ω, f ω ≤ g ω) → pathSum f ≤ pathSum g
  | 0, _, _, h => h .nil
  | _ + 1, _, _, h =>
    add_le_add (pathSum_le_pathSum (fun ω => h (.cons false ω)))
      (pathSum_le_pathSum (fun ω => h (.cons true ω)))

end BinaryPaths

/-- The hypotheses of Proposition 7.1 (*Separation along the marked copies*) on a complex
Hilbert space `H`. Note that `J_minus j, J_plus j : E j →ₗᵢ[ℂ] E (j + 1)` correspond to
`J_{j+1,-}, J_{j+1,+}` in the paper. -/
structure MarkedTowerData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  E : ℕ → Submodule ℂ H
  E_fin : ∀ j, FiniteDimensional ℂ (E j)
  E_mono : ∀ j, E j ≤ E (j + 1)
  E_dense : (⨆ j, E j).topologicalClosure = ⊤
  t : ∀ j, E j →L[ℂ] E j
  J_minus : ∀ j, E j →ₗᵢ[ℂ] E (j + 1)
  J_plus : ∀ j, E j →ₗᵢ[ℂ] E (j + 1)
  J_orth : ∀ j (x y : E j), inner ℂ (J_minus j x) (J_plus j y) = 0
  J_incl : ∀ j (x : E j),
    ((1 / Real.sqrt 2 : ℂ) • (J_minus j x + J_plus j x) : E (j + 1)).1 = x.1
  μ : ℕ → ℝ
  μ_pos : ∀ j, 0 < μ j
  γ : ℕ → ℝ
  γ_nonneg : ∀ j, 0 ≤ γ j
  reach : ∀ j (v w : E (j + 1)),
    haveI := E_fin j
    haveI := E_fin (j + 1)
    ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
    (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • (ContinuousLinearMap.adjoint (J_minus j).toContinuousLinearMap v)‖ →
    (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • (ContinuousLinearMap.adjoint (J_plus j).toContinuousLinearMap w)‖ →
    ∃ U ∈ nilpBall (t (j + 1)), μ (j + 1) ≤ (inner ℂ (U v) w).re
  split : ∀ j, ∀ U_minus ∈ nilpBall (t j), ∀ U_plus ∈ nilpBall (t j),
    haveI := E_fin j
    haveI := E_fin (j + 1)
    ∃ U ∈ nilpBall (t (j + 1)),
      ‖U - ((J_minus j).toContinuousLinearMap.comp
          (U_minus.comp (ContinuousLinearMap.adjoint (J_minus j).toContinuousLinearMap)) +
        (J_plus j).toContinuousLinearMap.comp
          (U_plus.comp (ContinuousLinearMap.adjoint (J_plus j).toContinuousLinearMap)))‖ ≤ γ (j + 1)
  γ_sum : ∀ n ≥ 1, ∀ m ≥ n, (∑ j ∈ Finset.Ico n (m + 1), γ (j + 1)) ≤ μ n / 8
  A : H →L[ℂ] H
  R : ℕ → (H →L[ℂ] H)
  transfer : ∀ m, ∀ U ∈ nilpBall (t m), ∃ q : Polynomial ℂ,
    (∀ x : E m, Polynomial.aeval (R m) q x.1 = (U x).1) ∧
    ‖Polynomial.aeval (R m) q‖ ≤ 1 ∧
    ‖Polynomial.aeval A q - Polynomial.aeval (R m) q‖ ≤ min 1 (γ (m + 1))

namespace MarkedTowerData

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance instFiniteDimensionalE (data : MarkedTowerData H) (j : ℕ) :
    FiniteDimensional ℂ (data.E j) :=
  data.E_fin j

/-- Monotonicity of the tower `E_a ≤ E_b` for `a ≤ b`. -/
lemma E_mono_le (data : MarkedTowerData H) {a b : ℕ} (h : a ≤ b) :
    data.E a ≤ data.E b :=
  monotone_nat_of_le_succ data.E_mono h

/-- Isometric inclusion `E_a →ₗᵢ[ℂ] E_b` for `a ≤ b`. -/
def inclLe (data : MarkedTowerData H) {a b : ℕ} (h : a ≤ b) :
    data.E a →ₗᵢ[ℂ] data.E b where
  toLinearMap := Submodule.inclusion (data.E_mono_le h)
  norm_map' _ := rfl

/-- One-step isometric inclusion `E_j →ₗᵢ[ℂ] E_{j+1}`. -/
def incl (data : MarkedTowerData H) (j : ℕ) : data.E j →ₗᵢ[ℂ] data.E (j + 1) :=
  data.inclLe (Nat.le_succ j)

@[simp] lemma inclLe_coe (data : MarkedTowerData H) {a b : ℕ} (h : a ≤ b) (x : data.E a) :
    (data.inclLe h x : H) = (x : H) := rfl

@[simp] lemma incl_coe (data : MarkedTowerData H) (j : ℕ) (x : data.E j) :
    (data.incl j x : H) = (x : H) := rfl

lemma incl_eq_smul_add (data : MarkedTowerData H) (j : ℕ) (x : data.E j) :
    data.incl j x = (1 / Real.sqrt 2 : ℂ) • (data.J_minus j x + data.J_plus j x) := by
  apply Subtype.ext
  exact (data.J_incl j x).symm

/-- Adjoint of `J_minus j`. -/
def J_minus_adj (data : MarkedTowerData H) (j : ℕ) : data.E (j + 1) →L[ℂ] data.E j :=
  ContinuousLinearMap.adjoint (data.J_minus j).toContinuousLinearMap

/-- Adjoint of `J_plus j`. -/
def J_plus_adj (data : MarkedTowerData H) (j : ℕ) : data.E (j + 1) →L[ℂ] data.E j :=
  ContinuousLinearMap.adjoint (data.J_plus j).toContinuousLinearMap

lemma J_minus_adj_J_minus (data : MarkedTowerData H) (j : ℕ) (x : data.E j) :
    data.J_minus_adj j (data.J_minus j x) = x := by
  apply ext_inner_right ℂ
  intro y
  rw [J_minus_adj, ContinuousLinearMap.adjoint_inner_left]
  exact (data.J_minus j).inner_map_map x y

lemma J_plus_adj_J_plus (data : MarkedTowerData H) (j : ℕ) (x : data.E j) :
    data.J_plus_adj j (data.J_plus j x) = x := by
  apply ext_inner_right ℂ
  intro y
  rw [J_plus_adj, ContinuousLinearMap.adjoint_inner_left]
  exact (data.J_plus j).inner_map_map x y

lemma J_minus_adj_J_plus (data : MarkedTowerData H) (j : ℕ) (x : data.E j) :
    data.J_minus_adj j (data.J_plus j x) = 0 := by
  apply ext_inner_right ℂ
  intro y
  rw [J_minus_adj, ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  change inner ℂ (data.J_plus j x) (data.J_minus j y) = 0
  rw [← inner_conj_symm, data.J_orth j y x, map_zero]

lemma J_plus_adj_J_minus (data : MarkedTowerData H) (j : ℕ) (x : data.E j) :
    data.J_plus_adj j (data.J_minus j x) = 0 := by
  apply ext_inner_right ℂ
  intro y
  rw [J_plus_adj, ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  exact data.J_orth j x y

lemma norm_J_minus_adj_le (data : MarkedTowerData H) (j : ℕ) (z : data.E (j + 1)) :
    ‖data.J_minus_adj j z‖ ≤ ‖z‖ := by
  have h1 : ‖data.J_minus_adj j‖ = ‖(data.J_minus j).toContinuousLinearMap‖ :=
    ContinuousLinearMap.adjoint.norm_map _
  have h2 : ‖(data.J_minus j).toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp
  calc ‖data.J_minus_adj j z‖
      ≤ ‖data.J_minus_adj j‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (h1 ▸ h2) (norm_nonneg _)
    _ = ‖z‖ := one_mul _

lemma norm_J_plus_adj_le (data : MarkedTowerData H) (j : ℕ) (z : data.E (j + 1)) :
    ‖data.J_plus_adj j z‖ ≤ ‖z‖ := by
  have h1 : ‖data.J_plus_adj j‖ = ‖(data.J_plus j).toContinuousLinearMap‖ :=
    ContinuousLinearMap.adjoint.norm_map _
  have h2 : ‖(data.J_plus j).toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp
  calc ‖data.J_plus_adj j z‖
      ≤ ‖data.J_plus_adj j‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (h1 ▸ h2) (norm_nonneg _)
    _ = ‖z‖ := one_mul _

/-- Pythagorean identity in a complex inner product space. -/
private lemma norm_add_sq_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (h : inner ℂ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [@norm_add_sq ℂ, h]
  simp

/-- Orthogonality of the two marked copies implies `‖J_-^* z‖² + ‖J_+^* z‖² ≤ ‖z‖²`. -/
lemma norm_J_minus_adj_sq_add_norm_J_plus_adj_sq_le (data : MarkedTowerData H)
    (j : ℕ) (z : data.E (j + 1)) :
    ‖data.J_minus_adj j z‖ ^ 2 + ‖data.J_plus_adj j z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  set u := data.J_minus j (data.J_minus_adj j z)
  set v := data.J_plus j (data.J_plus_adj j z)
  set r := z - (u + v)
  have huv : inner ℂ u v = 0 := data.J_orth j _ _
  have hur : inner ℂ u r = 0 := by
    simp only [r, inner_sub_right, inner_add_right, huv, add_zero]
    have h1 : inner ℂ u z = inner ℂ (data.J_minus_adj j z) (data.J_minus_adj j z) := by
      exact (ContinuousLinearMap.adjoint_inner_right (data.J_minus j).toContinuousLinearMap
        (data.J_minus_adj j z) z).symm
    have h2 : inner ℂ u u = inner ℂ (data.J_minus_adj j z) (data.J_minus_adj j z) :=
      (data.J_minus j).inner_map_map _ _
    rw [h1, h2, sub_self]
  have hvr : inner ℂ v r = 0 := by
    simp only [r, inner_sub_right, inner_add_right]
    have hvu : inner ℂ v u = 0 := by
      rw [← inner_conj_symm, huv, map_zero]
    rw [hvu, zero_add]
    have h1 : inner ℂ v z = inner ℂ (data.J_plus_adj j z) (data.J_plus_adj j z) := by
      exact (ContinuousLinearMap.adjoint_inner_right (data.J_plus j).toContinuousLinearMap
        (data.J_plus_adj j z) z).symm
    have h2 : inner ℂ v v = inner ℂ (data.J_plus_adj j z) (data.J_plus_adj j z) :=
      (data.J_plus j).inner_map_map _ _
    rw [h1, h2, sub_self]
  have huvr : inner ℂ (u + v) r = 0 := by
    rw [inner_add_left, hur, hvr, add_zero]
  have hz : z = (u + v) + r := by simp [r]
  have hnorm_z : ‖z‖ ^ 2 = ‖u + v‖ ^ 2 + ‖r‖ ^ 2 := by
    conv_lhs => rw [hz]
    exact norm_add_sq_of_inner_eq_zero huvr
  have hnorm_uv : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 :=
    norm_add_sq_of_inner_eq_zero huv
  have hu_norm : ‖u‖ = ‖data.J_minus_adj j z‖ := (data.J_minus j).norm_map _
  have hv_norm : ‖v‖ = ‖data.J_plus_adj j z‖ := (data.J_plus j).norm_map _
  rw [hnorm_z, hnorm_uv, hu_norm, hv_norm]
  nlinarith [sq_nonneg ‖r‖]

/-- Orthogonal-block norm bound: `‖J_- U_- J_-^* + J_+ U_+ J_+^*‖ ≤ max ‖U_-‖ ‖U_+‖`. -/
lemma norm_block_sum_le (data : MarkedTowerData H) (j : ℕ)
    (U_minus U_plus : data.E j →L[ℂ] data.E j) :
    ‖(data.J_minus j).toContinuousLinearMap.comp (U_minus.comp (data.J_minus_adj j)) +
     (data.J_plus j).toContinuousLinearMap.comp (U_plus.comp (data.J_plus_adj j))‖ ≤
      max ‖U_minus‖ ‖U_plus‖ := by
  set M := max ‖U_minus‖ ‖U_plus‖
  have hM : 0 ≤ M := le_trans (norm_nonneg U_minus) (le_max_left ‖U_minus‖ ‖U_plus‖)
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro z
  set a := data.J_minus j (U_minus (data.J_minus_adj j z))
  set b := data.J_plus j (U_plus (data.J_plus_adj j z))
  change ‖a + b‖ ≤ M * ‖z‖
  have hab : inner ℂ a b = 0 := data.J_orth j _ _
  have hsq : ‖a + b‖ ^ 2 ≤ (M * ‖z‖) ^ 2 := by
    rw [norm_add_sq_of_inner_eq_zero hab]
    have ha : ‖a‖ ≤ M * ‖data.J_minus_adj j z‖ := by
      calc ‖a‖ = ‖U_minus (data.J_minus_adj j z)‖ := (data.J_minus j).norm_map _
        _ ≤ ‖U_minus‖ * ‖data.J_minus_adj j z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖data.J_minus_adj j z‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hb : ‖b‖ ≤ M * ‖data.J_plus_adj j z‖ := by
      calc ‖b‖ = ‖U_plus (data.J_plus_adj j z)‖ := (data.J_plus j).norm_map _
        _ ≤ ‖U_plus‖ * ‖data.J_plus_adj j z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖data.J_plus_adj j z‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    have ha2 : ‖a‖ ^ 2 ≤ (M * ‖data.J_minus_adj j z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ha 2
    have hb2 : ‖b‖ ^ 2 ≤ (M * ‖data.J_plus_adj j z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hparseval := data.norm_J_minus_adj_sq_add_norm_J_plus_adj_sq_le j z
    calc ‖a‖ ^ 2 + ‖b‖ ^ 2
        ≤ (M * ‖data.J_minus_adj j z‖) ^ 2 + (M * ‖data.J_plus_adj j z‖) ^ 2 :=
          add_le_add ha2 hb2
      _ = M ^ 2 * (‖data.J_minus_adj j z‖ ^ 2 + ‖data.J_plus_adj j z‖ ^ 2) := by ring
      _ ≤ M ^ 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hparseval (sq_nonneg M)
      _ = (M * ‖z‖) ^ 2 := by ring
  nlinarith [norm_nonneg (a + b), mul_nonneg hM (norm_nonneg z)]

/-- Normalized one-step coordinate maps `√2 J_{j,-}^*` (`false`) and `√2 J_{j,+}^*` (`true`). -/
def coord (data : MarkedTowerData H) (j : ℕ) : Bool → (data.E (j + 1) →L[ℂ] data.E j)
  | false => (Real.sqrt 2 : ℂ) • data.J_minus_adj j
  | true => (Real.sqrt 2 : ℂ) • data.J_plus_adj j

/-- Exact recovery: both normalized coordinate maps recover every vector embedded from `E_j`. -/
lemma coord_incl (data : MarkedTowerData H) (j : ℕ) (b : Bool) (x : data.E j) :
    data.coord j b (data.incl j x) = x := by
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [data.incl_eq_smul_add j x]
  cases b with
  | false =>
    simp only [coord, smul_apply, map_smul, map_add,
      data.J_minus_adj_J_minus, data.J_minus_adj_J_plus, smul_zero, add_zero, smul_smul]
    rw [one_div_mul_cancel hsqrt, one_smul]
  | true =>
    simp only [coord, smul_apply, map_smul, map_add,
      data.J_plus_adj_J_minus, data.J_plus_adj_J_plus, smul_zero, zero_add, smul_smul]
    rw [one_div_mul_cancel hsqrt, one_smul]

lemma norm_coord_le (data : MarkedTowerData H) (j : ℕ) (b : Bool) (z : data.E (j + 1)) :
    ‖data.coord j b z‖ ≤ Real.sqrt 2 * ‖z‖ := by
  have hsqrt : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  cases b with
  | false =>
    simp only [coord, smul_apply, norm_smul, hsqrt]
    exact mul_le_mul_of_nonneg_left (data.norm_J_minus_adj_le j z) (Real.sqrt_nonneg 2)
  | true =>
    simp only [coord, smul_apply, norm_smul, hsqrt]
    exact mul_le_mul_of_nonneg_left (data.norm_J_plus_adj_le j z) (Real.sqrt_nonneg 2)

/-- One-step mean-square contraction (line 740 of the paper). -/
lemma coord_mean_sq_le (data : MarkedTowerData H) (j : ℕ) (z : data.E (j + 1)) :
    (1 / 2 : ℝ) * ‖data.coord j false z‖ ^ 2 + (1 / 2 : ℝ) * ‖data.coord j true z‖ ^ 2 ≤
      ‖z‖ ^ 2 := by
  have hsqrt : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hf : (1 / 2 : ℝ) * ‖data.coord j false z‖ ^ 2 = ‖data.J_minus_adj j z‖ ^ 2 := by
    simp only [coord, smul_apply, norm_smul, hsqrt, mul_pow, hsq2]
    ring
  have ht : (1 / 2 : ℝ) * ‖data.coord j true z‖ ^ 2 = ‖data.J_plus_adj j z‖ ^ 2 := by
    simp only [coord, smul_apply, norm_smul, hsqrt, mul_pow, hsq2]
    ring
  rw [hf, ht]
  exact data.norm_J_minus_adj_sq_add_norm_J_plus_adj_sq_le j z

/-- Iterated normalized coordinate map `V_ω : E_{n+k} →L[ℂ] E_n` along a binary path `ω`. -/
def pathMap (data : MarkedTowerData H) (n : ℕ) :
    ∀ (k : ℕ), BinaryPath k → (data.E (n + k) →L[ℂ] data.E n)
  | 0, .nil => ContinuousLinearMap.id ℂ (data.E n)
  | k + 1, .cons b ω => (data.pathMap n k ω).comp (data.coord (n + k) b)

/-- Exact recovery along any binary path `ω`: `V_ω` fixes every vector embedded from `E_n`. -/
lemma pathMap_inclLe (data : MarkedTowerData H) (n : ℕ) :
    ∀ (k : ℕ) (ω : BinaryPath k) (z : data.E n),
      data.pathMap n k ω (data.inclLe (Nat.le_add_right n k) z) = z
  | 0, .nil, z => by
    simp only [pathMap]
    apply Subtype.ext
    rfl
  | k + 1, .cons b ω, z => by
    simp only [pathMap, ContinuousLinearMap.comp_apply]
    have hcomp : data.inclLe (Nat.le_add_right n (k + 1)) z =
        data.incl (n + k) (data.inclLe (Nat.le_add_right n k) z) := by
      apply Subtype.ext
      rfl
    rw [hcomp, data.coord_incl (n + k) b]
    exact data.pathMap_inclLe n k ω z

/-- Mean-square contraction along all binary paths of length `k`:
`∑_ω ‖V_ω u‖² ≤ 2^k ‖u‖²`. -/
lemma pathMap_sum_norm_sq_le (data : MarkedTowerData H) (n : ℕ) :
    ∀ (k : ℕ) (u : data.E (n + k)),
      pathSum (fun ω => ‖data.pathMap n k ω u‖ ^ 2) ≤ (2 : ℝ) ^ k * ‖u‖ ^ 2
  | 0, u => by
    simp [pathSum, pathMap]
  | k + 1, u => by
    simp only [pathSum, pathMap, ContinuousLinearMap.comp_apply]
    have h1 := data.pathMap_sum_norm_sq_le n k (data.coord (n + k) false u)
    have h2 := data.pathMap_sum_norm_sq_le n k (data.coord (n + k) true u)
    have h3 := data.coord_mean_sq_le (n + k) u
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    calc pathSum (fun ω => ‖data.pathMap n k ω (data.coord (n + k) false u)‖ ^ 2) +
          pathSum (fun ω => ‖data.pathMap n k ω (data.coord (n + k) true u)‖ ^ 2)
        ≤ (2 : ℝ) ^ k * ‖data.coord (n + k) false u‖ ^ 2 +
          (2 : ℝ) ^ k * ‖data.coord (n + k) true u‖ ^ 2 := add_le_add h1 h2
      _ = (2 : ℝ) ^ (k + 1) *
          ((1 / 2 : ℝ) * ‖data.coord (n + k) false u‖ ^ 2 +
           (1 / 2 : ℝ) * ‖data.coord (n + k) true u‖ ^ 2) := by ring
      _ ≤ (2 : ℝ) ^ (k + 1) * ‖u‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left h3
          positivity

/-- The averaged operator `X_{n+k} = 𝔼_ω V_ω^* U_ω V_ω`, defined recursively via the
orthogonal-block decomposition `X_{j+1} = J_- X_{j,-} J_-^* + J_+ X_{j,+} J_+^*`. -/
def avgOp (data : MarkedTowerData H) (n : ℕ) :
    ∀ (k : ℕ), (BinaryPath k → (data.E n →L[ℂ] data.E n)) →
      (data.E (n + k) →L[ℂ] data.E (n + k))
  | 0, U => U .nil
  | k + 1, U =>
    (data.J_minus (n + k)).toContinuousLinearMap.comp
      ((data.avgOp n k (fun ω => U (.cons false ω))).comp (data.J_minus_adj (n + k))) +
    (data.J_plus (n + k)).toContinuousLinearMap.comp
      ((data.avgOp n k (fun ω => U (.cons true ω))).comp (data.J_plus_adj (n + k)))

/-- Pairing identity:
`Re ⟨avgOp n k U v, w⟩ = 2^{-k} ∑_ω Re ⟨U ω (V_ω v), V_ω w⟩`. -/
lemma avgOp_inner_re (data : MarkedTowerData H) (n : ℕ) :
    ∀ (k : ℕ) (U : BinaryPath k → (data.E n →L[ℂ] data.E n))
      (v w : data.E (n + k)),
      (inner ℂ (data.avgOp n k U v) w).re =
        (1 / (2 : ℝ) ^ k) *
          pathSum (fun ω => (inner ℂ (U ω (data.pathMap n k ω v)) (data.pathMap n k ω w)).re)
  | 0, U, v, w => by
    simp [avgOp, pathSum, pathMap]
  | k + 1, U, v, w => by
    have hre_scale : ∀ (a b : data.E (n + k)) (X : data.E (n + k) →L[ℂ] data.E (n + k)),
        (inner ℂ (X ((Real.sqrt 2 : ℂ) • a)) ((Real.sqrt 2 : ℂ) • b)).re =
          2 * (inner ℂ (X a) b).re := by
      intro a b X
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = (2 : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      calc ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * inner ℂ (X a) b)).re
          = (((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * inner ℂ (X a) b).re := by ring_nf
        _ = ((2 : ℂ) * inner ℂ (X a) b).re := by rw [hsq]
        _ = 2 * (inner ℂ (X a) b).re := by simp
    simp only [avgOp, add_apply, ContinuousLinearMap.comp_apply,
      inner_add_left, Complex.add_re]
    have hminus : (inner ℂ ((data.J_minus (n + k)).toContinuousLinearMap
        (data.avgOp n k (fun ω => U (.cons false ω)) (data.J_minus_adj (n + k) v))) w).re =
        (1 / 2 : ℝ) * (inner ℂ
          (data.avgOp n k (fun ω => U (.cons false ω)) (data.coord (n + k) false v))
          (data.coord (n + k) false w)).re := by
      have hadj : inner ℂ ((data.J_minus (n + k)).toContinuousLinearMap
          (data.avgOp n k (fun ω => U (.cons false ω)) (data.J_minus_adj (n + k) v))) w =
          inner ℂ (data.avgOp n k (fun ω => U (.cons false ω)) (data.J_minus_adj (n + k) v))
            (data.J_minus_adj (n + k) w) :=
        (ContinuousLinearMap.adjoint_inner_right
          (data.J_minus (n + k)).toContinuousLinearMap _ w).symm
      rw [hadj]
      simp only [coord, smul_apply]
      rw [hre_scale]
      ring
    have hplus : (inner ℂ ((data.J_plus (n + k)).toContinuousLinearMap
        (data.avgOp n k (fun ω => U (.cons true ω)) (data.J_plus_adj (n + k) v))) w).re =
        (1 / 2 : ℝ) * (inner ℂ
          (data.avgOp n k (fun ω => U (.cons true ω)) (data.coord (n + k) true v))
          (data.coord (n + k) true w)).re := by
      have hadj : inner ℂ ((data.J_plus (n + k)).toContinuousLinearMap
          (data.avgOp n k (fun ω => U (.cons true ω)) (data.J_plus_adj (n + k) v))) w =
          inner ℂ (data.avgOp n k (fun ω => U (.cons true ω)) (data.J_plus_adj (n + k) v))
            (data.J_plus_adj (n + k) w) :=
        (ContinuousLinearMap.adjoint_inner_right
          (data.J_plus (n + k)).toContinuousLinearMap _ w).symm
      rw [hadj]
      simp only [coord, smul_apply]
      rw [hre_scale]
      ring
    rw [hminus, hplus,
      data.avgOp_inner_re n k (fun ω => U (.cons false ω)),
      data.avgOp_inner_re n k (fun ω => U (.cons true ω))]
    simp only [pathSum, pathMap, ContinuousLinearMap.comp_apply]
    ring

/-- Inductive splitting approximation: `avgOp n k U` can be approximated by an element of
`nilpBall (t (n + k))` within error `∑_{j=n}^{n+k-1} γ_{j+1}`. -/
lemma exists_nilpBall_approx_avgOp (data : MarkedTowerData H) (n : ℕ) :
    ∀ (k : ℕ) (U : BinaryPath k → (data.E n →L[ℂ] data.E n)),
      (∀ ω, U ω ∈ nilpBall (data.t n)) →
      ∃ W ∈ nilpBall (data.t (n + k)),
        ‖W - data.avgOp n k U‖ ≤ ∑ j ∈ Finset.Ico n (n + k), data.γ (j + 1)
  | 0, U, hU => by
    refine ⟨U .nil, hU .nil, ?_⟩
    simp [avgOp]
  | k + 1, U, hU => by
    obtain ⟨W_minus, hW_minus, hdist_minus⟩ :=
      data.exists_nilpBall_approx_avgOp n k (fun ω => U (.cons false ω))
        (fun ω => hU (.cons false ω))
    obtain ⟨W_plus, hW_plus, hdist_plus⟩ :=
      data.exists_nilpBall_approx_avgOp n k (fun ω => U (.cons true ω))
        (fun ω => hU (.cons true ω))
    obtain ⟨W, hW, hsplit⟩ := data.split (n + k) W_minus hW_minus W_plus hW_plus
    refine ⟨W, hW, ?_⟩
    set X_minus := data.avgOp n k (fun ω => U (.cons false ω))
    set X_plus := data.avgOp n k (fun ω => U (.cons true ω))
    set blockW :=
      (data.J_minus (n + k)).toContinuousLinearMap.comp (W_minus.comp (data.J_minus_adj (n + k))) +
      (data.J_plus (n + k)).toContinuousLinearMap.comp (W_plus.comp (data.J_plus_adj (n + k)))
    have hdiff : blockW - data.avgOp n (k + 1) U =
        (data.J_minus (n + k)).toContinuousLinearMap.comp
          ((W_minus - X_minus).comp (data.J_minus_adj (n + k))) +
        (data.J_plus (n + k)).toContinuousLinearMap.comp
          ((W_plus - X_plus).comp (data.J_plus_adj (n + k))) := by
      ext z
      simp [blockW, avgOp, X_minus, X_plus]
      abel
    have hblock_err : ‖blockW - data.avgOp n (k + 1) U‖ ≤
        ∑ j ∈ Finset.Ico n (n + k), data.γ (j + 1) := by
      rw [hdiff]
      exact (data.norm_block_sum_le (n + k) (W_minus - X_minus) (W_plus - X_plus)).trans
        (max_le hdist_minus hdist_plus)
    have hsplit' : ‖W - blockW‖ ≤ data.γ (n + k + 1) := hsplit
    have htri : ‖W - data.avgOp n (k + 1) U‖ ≤
        ‖W - blockW‖ + ‖blockW - data.avgOp n (k + 1) U‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (W - blockW) (blockW - data.avgOp n (k + 1) U)
    have hsum : ∑ j ∈ Finset.Ico n (n + (k + 1)), data.γ (j + 1) =
        (∑ j ∈ Finset.Ico n (n + k), data.γ (j + 1)) + data.γ (n + k + 1) := by
      rw [show n + (k + 1) = (n + k) + 1 by omega]
      exact Finset.sum_Ico_succ_top (Nat.le_add_right n k) (fun j => data.γ (j + 1))
    rw [hsum]
    linarith

omit [CompleteSpace H] in
/-- Orthogonal projection minimizes distance to a submodule. -/
private lemma norm_sub_starProjection_le_of_mem {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {x u : H} (hu : u ∈ K) :
    ‖x - K.starProjection x‖ ≤ ‖x - u‖ := by
  have horth : inner ℂ (x - K.starProjection x) (K.starProjection x - u) = 0 := by
    have hmem : K.starProjection x - u ∈ K := K.sub_mem (K.orthogonalProjectionOnto x).2 hu
    have hperp := K.sub_starProjection_mem_orthogonal x
    rw [Submodule.mem_orthogonal] at hperp
    rw [← inner_conj_symm, hperp _ hmem, map_zero]
  have hdecomp : x - u = (x - K.starProjection x) + (K.starProjection x - u) := by abel
  have hsq : ‖x - u‖ ^ 2 = ‖x - K.starProjection x‖ ^ 2 + ‖K.starProjection x - u‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    exact norm_add_sq_of_inner_eq_zero horth
  nlinarith [norm_nonneg (x - K.starProjection x), norm_nonneg (x - u),
    sq_nonneg ‖K.starProjection x - u‖]

/-- Density of `⋃_j E_j` yields arbitrarily small projection errors for any pair `x, y ∈ H`. -/
lemma exists_stage_proj_lt (data : MarkedTowerData H) (x y : H) {ε : ℝ} (hε : 0 < ε) (n₀ : ℕ) :
    ∃ m ≥ n₀,
      ‖x - (data.E m).starProjection x‖ < ε ∧ ‖y - (data.E m).starProjection y‖ < ε := by
  have hdir : Directed (· ≤ ·) data.E := fun i j =>
    ⟨max i j, data.E_mono_le (le_max_left i j), data.E_mono_le (le_max_right i j)⟩
  have hx_cl : x ∈ closure ((⨆ j, data.E j : Submodule ℂ H) : Set H) := by
    have : x ∈ (⨆ j, data.E j).topologicalClosure := by rw [data.E_dense]; trivial
    exact this
  have hy_cl : y ∈ closure ((⨆ j, data.E j : Submodule ℂ H) : Set H) := by
    have : y ∈ (⨆ j, data.E j).topologicalClosure := by rw [data.E_dense]; trivial
    exact this
  obtain ⟨u, hu_mem, hxu⟩ := Metric.mem_closure_iff.mp hx_cl ε hε
  obtain ⟨v, hv_mem, hyv⟩ := Metric.mem_closure_iff.mp hy_cl ε hε
  obtain ⟨m₁, hm₁⟩ := (Submodule.mem_iSup_of_directed data.E hdir).mp hu_mem
  obtain ⟨m₂, hm₂⟩ := (Submodule.mem_iSup_of_directed data.E hdir).mp hv_mem
  refine ⟨max n₀ (max m₁ m₂), le_max_left _ _, ?_, ?_⟩
  · have hu_m : u ∈ data.E (max n₀ (max m₁ m₂)) :=
      data.E_mono_le ((le_max_left m₁ m₂).trans (le_max_right n₀ _)) hm₁
    calc ‖x - (data.E (max n₀ (max m₁ m₂))).starProjection x‖
        ≤ ‖x - u‖ := norm_sub_starProjection_le_of_mem hu_m
      _ = dist x u := (dist_eq_norm x u).symm
      _ < ε := hxu
  · have hv_m : v ∈ data.E (max n₀ (max m₁ m₂)) :=
      data.E_mono_le ((le_max_right m₁ m₂).trans (le_max_right n₀ _)) hm₂
    calc ‖y - (data.E (max n₀ (max m₁ m₂))).starProjection y‖
        ≤ ‖y - v‖ := norm_sub_starProjection_le_of_mem hv_m
      _ = dist y v := (dist_eq_norm y v).symm
      _ < ε := hyv

/-- **Proposition 7.1 (Separation along the marked copies)**:
If `n ≥ 1` and unit vectors `x, y ∈ H` are within `1/8` of `E_{n-1}`, then there is a polynomial
`q` with `‖q(A)‖ ≤ 1` and `Re ⟨q(A) x, y⟩ ≥ μ_n / 8`. -/
theorem separation (data : MarkedTowerData H)
    {n : ℕ} (hn : 1 ≤ n) {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hx_proj : ‖x - ((data.E (n - 1)).orthogonalProjectionOnto x : H)‖ ≤ 1 / 8)
    (hy_proj : ‖y - ((data.E (n - 1)).orthogonalProjectionOnto y : H)‖ ≤ 1 / 8) :
    ∃ q : Polynomial ℂ,
      ‖Polynomial.aeval data.A q‖ ≤ 1 ∧
      data.μ n / 8 ≤ (inner ℂ (Polynomial.aeval data.A q x) y).re := by
  classical
  -- Write n = r + 1 so n - 1 = r.
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 1 := ⟨n - 1, by omega⟩
  change ‖x - ((data.E r).orthogonalProjectionOnto x : H)‖ ≤ 1 / 8 at hx_proj
  change ‖y - ((data.E r).orthogonalProjectionOnto y : H)‖ ≤ 1 / 8 at hy_proj
  have hμ_pos : 0 < data.μ (r + 1) := data.μ_pos (r + 1)
  -- Choose m ≥ r + 1 so that both projection errors at level m are < μ (r + 1) / 16.
  obtain ⟨m, hm_ge, hxm_proj, hym_proj⟩ :=
    data.exists_stage_proj_lt x y (ε := data.μ (r + 1) / 16) (by positivity) (r + 1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm_ge
  -- Set projected vectors at levels r, r + 1, and (r + 1) + k.
  set v : data.E (r + 1 + k) := (data.E (r + 1 + k)).orthogonalProjectionOnto x
  set w : data.E (r + 1 + k) := (data.E (r + 1 + k)).orthogonalProjectionOnto y
  set x0 : data.E r := (data.E r).orthogonalProjectionOnto x
  set y0 : data.E r := (data.E r).orthogonalProjectionOnto y
  set x0_n : data.E (r + 1) := data.incl r x0
  set y0_n : data.E (r + 1) := data.incl r y0
  set x0_m : data.E (r + 1 + k) := data.inclLe (Nat.le_add_right (r + 1) k) x0_n
  set y0_m : data.E (r + 1 + k) := data.inclLe (Nat.le_add_right (r + 1) k) y0_n
  -- Deviation bounds at level m = r + 1 + k: ‖v - x0_m‖ ≤ 1/8, ‖w - y0_m‖ ≤ 1/8.
  have hv_dev : ‖v - x0_m‖ ≤ 1 / 8 := by
    have hmem : (x0 : H) ∈ data.E (r + 1 + k) :=
      data.E_mono_le (by omega : r ≤ r + 1 + k) x0.2
    have hfix : (data.E (r + 1 + k)).starProjection (x0 : H) = (x0 : H) :=
      (Submodule.starProjection_eq_self_iff (K := data.E (r + 1 + k))).mpr hmem
    have hcoe : ((v - x0_m : data.E (r + 1 + k)) : H) =
        (data.E (r + 1 + k)).starProjection (x - (x0 : H)) := by
      rw [map_sub, hfix]
      rfl
    calc ‖v - x0_m‖ = ‖((v - x0_m : data.E (r + 1 + k)) : H)‖ := rfl
      _ = ‖(data.E (r + 1 + k)).starProjection (x - (x0 : H))‖ := by rw [hcoe]
      _ ≤ ‖x - (x0 : H)‖ := Submodule.norm_starProjection_apply_le _ _
      _ ≤ 1 / 8 := hx_proj
  have hw_dev : ‖w - y0_m‖ ≤ 1 / 8 := by
    have hmem : (y0 : H) ∈ data.E (r + 1 + k) :=
      data.E_mono_le (by omega : r ≤ r + 1 + k) y0.2
    have hfix : (data.E (r + 1 + k)).starProjection (y0 : H) = (y0 : H) :=
      (Submodule.starProjection_eq_self_iff (K := data.E (r + 1 + k))).mpr hmem
    have hcoe : ((w - y0_m : data.E (r + 1 + k)) : H) =
        (data.E (r + 1 + k)).starProjection (y - (y0 : H)) := by
      rw [map_sub, hfix]
      rfl
    calc ‖w - y0_m‖ = ‖((w - y0_m : data.E (r + 1 + k)) : H)‖ := rfl
      _ = ‖(data.E (r + 1 + k)).starProjection (y - (y0 : H))‖ := by rw [hcoe]
      _ ≤ ‖y - (y0 : H)‖ := Submodule.norm_starProjection_apply_le _ _
      _ ≤ 1 / 8 := hy_proj
  -- Mean-square deviation bounds along paths ω.
  have hv_msq : pathSum (fun ω => ‖data.pathMap (r + 1) k ω v - x0_n‖ ^ 2) ≤
      (2 : ℝ) ^ k / 64 := by
    have heq : (fun ω => ‖data.pathMap (r + 1) k ω v - x0_n‖ ^ 2) =
        (fun ω => ‖data.pathMap (r + 1) k ω (v - x0_m)‖ ^ 2) := by
      ext ω
      rw [map_sub, data.pathMap_inclLe (r + 1) k ω x0_n]
    rw [heq]
    have h1 := data.pathMap_sum_norm_sq_le (r + 1) k (v - x0_m)
    have h2 : ‖v - x0_m‖ ^ 2 ≤ 1 / 64 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hv_dev 2
      linarith
    calc pathSum (fun ω => ‖data.pathMap (r + 1) k ω (v - x0_m)‖ ^ 2)
        ≤ (2 : ℝ) ^ k * ‖v - x0_m‖ ^ 2 := h1
      _ ≤ (2 : ℝ) ^ k * (1 / 64) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 : ℝ) ^ k / 64 := by ring
  have hw_msq : pathSum (fun ω => ‖data.pathMap (r + 1) k ω w - y0_n‖ ^ 2) ≤
      (2 : ℝ) ^ k / 64 := by
    have heq : (fun ω => ‖data.pathMap (r + 1) k ω w - y0_n‖ ^ 2) =
        (fun ω => ‖data.pathMap (r + 1) k ω (w - y0_m)‖ ^ 2) := by
      ext ω
      rw [map_sub, data.pathMap_inclLe (r + 1) k ω y0_n]
    rw [heq]
    have h1 := data.pathMap_sum_norm_sq_le (r + 1) k (w - y0_m)
    have h2 : ‖w - y0_m‖ ^ 2 ≤ 1 / 64 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hw_dev 2
      linarith
    calc pathSum (fun ω => ‖data.pathMap (r + 1) k ω (w - y0_m)‖ ^ 2)
        ≤ (2 : ℝ) ^ k * ‖w - y0_m‖ ^ 2 := h1
      _ ≤ (2 : ℝ) ^ k * (1 / 64) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 : ℝ) ^ k / 64 := by ring
  -- Good paths: both deviations ≤ 1/4.
  let good : BinaryPath k → Prop := fun ω =>
    ‖data.pathMap (r + 1) k ω v - x0_n‖ ≤ 1 / 4 ∧
    ‖data.pathMap (r + 1) k ω w - y0_n‖ ≤ 1 / 4
  -- Markov + union bound: at least half the paths are good.
  have hgood_count : (2 : ℝ) ^ k / 2 ≤ pathSum (fun ω => if good ω then (1 : ℝ) else 0) := by
    have hpt : ∀ ω : BinaryPath k,
        (1 : ℝ) ≤ (if good ω then (1 : ℝ) else 0) +
          16 * ‖data.pathMap (r + 1) k ω v - x0_n‖ ^ 2 +
          16 * ‖data.pathMap (r + 1) k ω w - y0_n‖ ^ 2 := by
      intro ω
      by_cases hg : good ω
      · simp only [hg, ↓reduceIte]
        nlinarith [sq_nonneg ‖data.pathMap (r + 1) k ω v - x0_n‖,
          sq_nonneg ‖data.pathMap (r + 1) k ω w - y0_n‖]
      · simp only [hg, ↓reduceIte, zero_add]
        simp only [good, not_and_or, not_le] at hg
        rcases hg with hlt | hlt
        · have h1 : (1 / 16 : ℝ) ≤ ‖data.pathMap (r + 1) k ω v - x0_n‖ ^ 2 := by
            nlinarith [norm_nonneg (data.pathMap (r + 1) k ω v - x0_n)]
          nlinarith [sq_nonneg ‖data.pathMap (r + 1) k ω w - y0_n‖]
        · have h2 : (1 / 16 : ℝ) ≤ ‖data.pathMap (r + 1) k ω w - y0_n‖ ^ 2 := by
            nlinarith [norm_nonneg (data.pathMap (r + 1) k ω w - y0_n)]
          nlinarith [sq_nonneg ‖data.pathMap (r + 1) k ω v - x0_n‖]
    have hsum_pt := pathSum_le_pathSum hpt
    rw [pathSum_const_real, mul_one, pathSum_add, pathSum_add,
      pathSum_mul_left, pathSum_mul_left] at hsum_pt
    linarith
  -- Norm estimates for x0, y0.
  have hx0_le : ‖x0‖ ≤ 1 := by
    calc ‖x0‖ ≤ ‖x‖ := Submodule.norm_orthogonalProjectionOnto_apply_le _ _
      _ = 1 := hx
  have hy0_le : ‖y0‖ ≤ 1 := by
    calc ‖y0‖ ≤ ‖y‖ := Submodule.norm_orthogonalProjectionOnto_apply_le _ _
      _ = 1 := hy
  have hx0_ge : 7 / 8 ≤ ‖x0‖ := by
    have htri : ‖x‖ ≤ ‖x - (x0 : H)‖ + ‖(x0 : H)‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - (x0 : H)) (x0 : H)
    have : ‖(x0 : H)‖ = ‖x0‖ := rfl
    linarith
  have hy0_ge : 7 / 8 ≤ ‖y0‖ := by
    have htri : ‖y‖ ≤ ‖y - (y0 : H)‖ + ‖(y0 : H)‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - (y0 : H)) (y0 : H)
    have : ‖(y0 : H)‖ = ‖y0‖ := rfl
    linarith
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  -- Every good path satisfies the Reach hypotheses at stage r + 1.
  have hreach_good : ∀ ω : BinaryPath k, good ω →
      ∃ U ∈ nilpBall (data.t (r + 1)),
        data.μ (r + 1) ≤ (inner ℂ (U (data.pathMap (r + 1) k ω v))
          (data.pathMap (r + 1) k ω w)).re := by
    intro ω ⟨hvω, hwω⟩
    set vω := data.pathMap (r + 1) k ω v
    set wω := data.pathMap (r + 1) k ω w
    have hvω_norm : ‖vω‖ ≤ 2 := by
      have htri : ‖vω‖ ≤ ‖vω - x0_n‖ + ‖x0_n‖ := by
        simpa [sub_add_cancel] using norm_add_le (vω - x0_n) x0_n
      have hx0n : ‖x0_n‖ = ‖x0‖ := (data.incl r).norm_map x0
      linarith
    have hwω_norm : ‖wω‖ ≤ 2 := by
      have htri : ‖wω‖ ≤ ‖wω - y0_n‖ + ‖y0_n‖ := by
        simpa [sub_add_cancel] using norm_add_le (wω - y0_n) y0_n
      have hy0n : ‖y0_n‖ = ‖y0‖ := (data.incl r).norm_map y0
      linarith
    have hvω_coord : (1 / 2 : ℝ) ≤
        ‖(Real.sqrt 2 : ℂ) • (ContinuousLinearMap.adjoint
          (data.J_minus r).toContinuousLinearMap vω)‖ := by
      change (1 / 2 : ℝ) ≤ ‖data.coord r false vω‖
      have hsub : x0 - data.coord r false vω = data.coord r false (x0_n - vω) := by
        rw [map_sub, data.coord_incl r false x0]
      have herr : ‖x0 - data.coord r false vω‖ ≤ Real.sqrt 2 * (1 / 4) := by
        rw [hsub]
        calc ‖data.coord r false (x0_n - vω)‖
            ≤ Real.sqrt 2 * ‖x0_n - vω‖ := data.norm_coord_le r false _
          _ = Real.sqrt 2 * ‖vω - x0_n‖ := by rw [norm_sub_rev]
          _ ≤ Real.sqrt 2 * (1 / 4) := mul_le_mul_of_nonneg_left hvω (Real.sqrt_nonneg 2)
      have htri : ‖x0‖ ≤ ‖x0 - data.coord r false vω‖ + ‖data.coord r false vω‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (x0 - data.coord r false vω) (data.coord r false vω)
      linarith
    have hwω_coord : (1 / 2 : ℝ) ≤
        ‖(Real.sqrt 2 : ℂ) • (ContinuousLinearMap.adjoint
          (data.J_plus r).toContinuousLinearMap wω)‖ := by
      change (1 / 2 : ℝ) ≤ ‖data.coord r true wω‖
      have hsub : y0 - data.coord r true wω = data.coord r true (y0_n - wω) := by
        rw [map_sub, data.coord_incl r true y0]
      have herr : ‖y0 - data.coord r true wω‖ ≤ Real.sqrt 2 * (1 / 4) := by
        rw [hsub]
        calc ‖data.coord r true (y0_n - wω)‖
            ≤ Real.sqrt 2 * ‖y0_n - wω‖ := data.norm_coord_le r true _
          _ = Real.sqrt 2 * ‖wω - y0_n‖ := by rw [norm_sub_rev]
          _ ≤ Real.sqrt 2 * (1 / 4) := mul_le_mul_of_nonneg_left hwω (Real.sqrt_nonneg 2)
      have htri : ‖y0‖ ≤ ‖y0 - data.coord r true wω‖ + ‖data.coord r true wω‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (y0 - data.coord r true wω) (data.coord r true wω)
      linarith
    exact data.reach r vω wω hvω_norm hwω_norm hvω_coord hwω_coord
  -- Choose leaf operators U_ω ∈ nilpBall (t (r + 1)) on good paths and 0 on bad paths.
  let U : BinaryPath k → (data.E (r + 1) →L[ℂ] data.E (r + 1)) := fun ω =>
    if hg : good ω then (hreach_good ω hg).choose else 0
  have hU_mem : ∀ ω, U ω ∈ nilpBall (data.t (r + 1)) := by
    intro ω
    dsimp only [U]
    split_ifs with hg
    · exact (hreach_good ω hg).choose_spec.1
    · exact zero_mem_nilpBall _
  have hU_pair : ∀ ω, (if good ω then (1 : ℝ) else 0) * data.μ (r + 1) ≤
      (inner ℂ (U ω (data.pathMap (r + 1) k ω v)) (data.pathMap (r + 1) k ω w)).re := by
    intro ω
    dsimp only [U]
    split_ifs with hg
    · rw [one_mul]
      exact (hreach_good ω hg).choose_spec.2
    · simp
  -- Average operator X_m = avgOp (r + 1) k U satisfies Re ⟨X_m v, w⟩ ≥ μ (r + 1) / 2.
  set X_m := data.avgOp (r + 1) k U
  have hXm_pair : data.μ (r + 1) / 2 ≤ (inner ℂ (X_m v) w).re := by
    rw [data.avgOp_inner_re (r + 1) k U v w]
    have hsum_ge : pathSum (fun ω => if good ω then (1 : ℝ) else 0) * data.μ (r + 1) ≤
        pathSum (fun ω => (inner ℂ (U ω (data.pathMap (r + 1) k ω v))
          (data.pathMap (r + 1) k ω w)).re) := by
      have hcomm : pathSum (fun ω => if good ω then (1 : ℝ) else 0) * data.μ (r + 1) =
          pathSum (fun ω => (if good ω then (1 : ℝ) else 0) * data.μ (r + 1)) := by
        rw [mul_comm, ← pathSum_mul_left]
        congr 1; ext ω; ring
      rw [hcomm]
      exact pathSum_le_pathSum hU_pair
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc data.μ (r + 1) / 2
        = (1 / (2 : ℝ) ^ k) * ((2 : ℝ) ^ k / 2 * data.μ (r + 1)) := by
            field_simp [hpow_pos.ne']
      _ ≤ (1 / (2 : ℝ) ^ k) *
            (pathSum (fun ω => if good ω then (1 : ℝ) else 0) * data.μ (r + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hgood_count hμ_pos.le
      _ ≤ (1 / (2 : ℝ) ^ k) *
            pathSum (fun ω => (inner ℂ (U ω (data.pathMap (r + 1) k ω v))
              (data.pathMap (r + 1) k ω w)).re) :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  -- Approximate X_m by U_m ∈ nilpBall (t (r + 1 + k)).
  obtain ⟨U_m, hU_m, hU_m_dist⟩ := data.exists_nilpBall_approx_avgOp (r + 1) k U hU_mem
  have hv_le : ‖v‖ ≤ 1 := by
    calc ‖v‖ ≤ ‖x‖ := Submodule.norm_orthogonalProjectionOnto_apply_le _ _
      _ = 1 := hx
  have hw_le : ‖w‖ ≤ 1 := by
    calc ‖w‖ ≤ ‖y‖ := Submodule.norm_orthogonalProjectionOnto_apply_le _ _
      _ = 1 := hy
  have hUm_pair : data.μ (r + 1) / 2 - ∑ j ∈ Finset.Ico (r + 1) (r + 1 + k), data.γ (j + 1) ≤
      (inner ℂ (U_m v) w).re := by
    have hdiff_bound : |(inner ℂ ((U_m - X_m) v) w).re| ≤
        ∑ j ∈ Finset.Ico (r + 1) (r + 1 + k), data.γ (j + 1) := by
      calc |(inner ℂ ((U_m - X_m) v) w).re|
          ≤ ‖inner ℂ ((U_m - X_m) v) w‖ := Complex.abs_re_le_norm _
        _ ≤ ‖(U_m - X_m) v‖ * ‖w‖ := norm_inner_le_norm _ _
        _ ≤ (‖U_m - X_m‖ * ‖v‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (‖U_m - X_m‖ * 1) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)) hw_le
              (norm_nonneg _) (by positivity)
        _ = ‖U_m - X_m‖ := by ring
        _ ≤ ∑ j ∈ Finset.Ico (r + 1) (r + 1 + k), data.γ (j + 1) := hU_m_dist
    have hsplit_re : (inner ℂ (U_m v) w).re =
        (inner ℂ (X_m v) w).re + (inner ℂ ((U_m - X_m) v) w).re := by
      have hsub : U_m v = X_m v + (U_m - X_m) v := by simp
      conv_lhs => rw [hsub, inner_add_left, Complex.add_re]
    have hneg : -(∑ j ∈ Finset.Ico (r + 1) (r + 1 + k), data.γ (j + 1)) ≤
        (inner ℂ ((U_m - X_m) v) w).re :=
      (abs_le.mp hdiff_bound).1
    linarith
  -- Transfer U_m to a polynomial q₀ on A via R_m.
  obtain ⟨q₀, hq₀_eq, hq₀_norm, hq₀_diff⟩ := data.transfer (r + 1 + k) U_m hU_m
  set S := Polynomial.aeval (data.R (r + 1 + k)) q₀
  set T := Polynomial.aeval data.A q₀
  have hT_norm : ‖T‖ ≤ 2 := by
    have htri : ‖T‖ ≤ ‖T - S‖ + ‖S‖ := by
      simpa [sub_add_cancel] using norm_add_le (T - S) S
    have h1 : ‖T - S‖ ≤ 1 := hq₀_diff.trans (min_le_left _ _)
    linarith
  -- Relate Re ⟨T x, y⟩ to Re ⟨U_m v, w⟩.
  have hinner_eq : inner ℂ (S (v : H)) (w : H) = inner ℂ (U_m v) w := by
    rw [hq₀_eq v]
    rfl
  have hdecomp : inner ℂ (T x) y - inner ℂ (S (v : H)) (w : H) =
      inner ℂ ((T - S) x) y + inner ℂ (S (x - (v : H))) y +
      inner ℂ (S (v : H)) (y - (w : H)) := by
    simp only [sub_apply, map_sub, inner_sub_left, inner_sub_right]
    ring
  have herr1 : |(inner ℂ ((T - S) x) y).re| ≤ data.γ (r + 1 + k + 1) := by
    calc |(inner ℂ ((T - S) x) y).re|
        ≤ ‖inner ℂ ((T - S) x) y‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(T - S) x‖ * ‖y‖ := norm_inner_le_norm _ _
      _ ≤ (‖T - S‖ * ‖x‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖T - S‖ := by rw [hx, hy]; ring
      _ ≤ data.γ (r + 1 + k + 1) := hq₀_diff.trans (min_le_right _ _)
  have herr2 : |(inner ℂ (S (x - (v : H))) y).re| ≤ ‖x - (v : H)‖ := by
    calc |(inner ℂ (S (x - (v : H))) y).re|
        ≤ ‖inner ℂ (S (x - (v : H))) y‖ := Complex.abs_re_le_norm _
      _ ≤ ‖S (x - (v : H))‖ * ‖y‖ := norm_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖x - (v : H)‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (1 * ‖x - (v : H)‖) * 1 := by
          rw [hy]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hq₀_norm (norm_nonneg (x - (v : H)))) zero_le_one
      _ = ‖x - (v : H)‖ := by ring
  have herr3 : |(inner ℂ (S (v : H)) (y - (w : H))).re| ≤ ‖y - (w : H)‖ := by
    have hv_coe_le : ‖(v : H)‖ ≤ 1 := hv_le
    calc |(inner ℂ (S (v : H)) (y - (w : H))).re|
        ≤ ‖inner ℂ (S (v : H)) (y - (w : H))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖S (v : H)‖ * ‖y - (w : H)‖ := norm_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖(v : H)‖) * ‖y - (w : H)‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * ‖y - (w : H)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hq₀_norm hv_coe_le (norm_nonneg (v : H)) zero_le_one) (norm_nonneg _)
      _ = ‖y - (w : H)‖ := by ring
  have hre_diff : (inner ℂ (T x) y).re - (inner ℂ (U_m v) w).re =
      (inner ℂ ((T - S) x) y).re + (inner ℂ (S (x - (v : H))) y).re +
      (inner ℂ (S (v : H)) (y - (w : H))).re := by
    rw [← hinner_eq, ← Complex.sub_re, hdecomp]
    simp [Complex.add_re]
  have hγ_total : (∑ j ∈ Finset.Ico (r + 1) (r + 1 + k), data.γ (j + 1)) +
      data.γ (r + 1 + k + 1) ≤ data.μ (r + 1) / 8 := by
    rw [← Finset.sum_Ico_succ_top (Nat.le_add_right (r + 1) k) (fun j => data.γ (j + 1))]
    exact data.γ_sum (r + 1) (by omega) (r + 1 + k) (Nat.le_add_right (r + 1) k)
  have hT_pair : data.μ (r + 1) / 4 ≤ (inner ℂ (T x) y).re := by
    have h1 := (abs_le.mp herr1).1
    have h2 := (abs_le.mp herr2).1
    have h3 := (abs_le.mp herr3).1
    have hxm : ‖x - (v : H)‖ < data.μ (r + 1) / 16 := hxm_proj
    have hym : ‖y - (w : H)‖ < data.μ (r + 1) / 16 := hym_proj
    linarith
  -- Rescale q = (1/2) • q₀.
  refine ⟨(1 / 2 : ℂ) • q₀, ?_, ?_⟩
  · rw [map_smul]
    change ‖(1 / 2 : ℂ) • T‖ ≤ 1
    rw [norm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    linarith
  · rw [map_smul]
    change data.μ (r + 1) / 8 ≤ (inner ℂ (((1 / 2 : ℂ) • T) x) y).re
    rw [smul_apply, inner_smul_left]
    have hconj : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simpa using Complex.conj_ofReal (1 / 2 : ℝ)
    rw [hconj]
    have hre : ((1 / 2 : ℂ) * inner ℂ (T x) y).re = (1 / 2 : ℝ) * (inner ℂ (T x) y).re := by
      have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.re_ofReal_mul]
    rw [hre]
    linarith

omit [CompleteSpace H] in
/-- Helper: an `A`-invariant submodule is invariant under `Polynomial.aeval A q` for every
polynomial `q`. -/
private lemma aeval_mem_of_invariant {A : H →L[ℂ] H} {M : Submodule ℂ H}
    (hinv : ∀ x ∈ M, A x ∈ M) (q : Polynomial ℂ) {x : H} (hx : x ∈ M) :
    Polynomial.aeval A q x ∈ M := by
  have hpow : ∀ k : ℕ, (A ^ k) x ∈ M := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ']
      exact hinv _ ih
  rw [Polynomial.aeval_eq_sum_range]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]
  exact M.sum_mem fun k _ => M.smul_mem _ (hpow k)

/-- **Transitivity from Proposition 7.1**: the limit operator `A` of any `MarkedTowerData` is
transitive (`Lat(A) = {⊥, ⊤}`). -/
theorem isTransitive (data : MarkedTowerData H) : IsTransitive data.A := by
  intro M hM
  by_contra h
  push Not at h
  obtain ⟨hbot, htop⟩ := h
  -- Pick a unit vector x ∈ M.
  obtain ⟨x', hx'M, hx'ne⟩ : ∃ x' ∈ M, x' ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hbot
    exact le_antisymm (fun z hz => (Submodule.mem_bot ℂ).mpr (hall z hz)) bot_le
  set x : H := ((‖x'‖⁻¹ : ℝ) : ℂ) • x'
  have hxM : x ∈ M := M.smul_mem _ hx'M
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx'ne)]
  -- Pick a unit vector y ∈ Mᗮ.
  have hMorth_ne : Mᗮ ≠ ⊥ := by
    intro hMorth_bot
    apply htop
    have : CompleteSpace M := hM.1.completeSpace_coe
    have h2 : Mᗮᗮ = (⊥ : Submodule ℂ H)ᗮ := congrArg (fun S : Submodule ℂ H => Sᗮ) hMorth_bot
    simpa [Submodule.orthogonal_orthogonal] using h2
  obtain ⟨y', hy'M, hy'ne⟩ : ∃ y' ∈ Mᗮ, y' ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hMorth_ne
    exact le_antisymm (fun z hz => (Submodule.mem_bot ℂ).mpr (hall z hz)) bot_le
  set y : H := ((‖y'‖⁻¹ : ℝ) : ℂ) • y'
  have hyM : y ∈ Mᗮ := Mᗮ.smul_mem _ hy'M
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy'ne)]
  -- By density of ⋃_j E_j, choose r with projection errors ≤ 1/8.
  obtain ⟨r, _, hxr, hyr⟩ := data.exists_stage_proj_lt x y (ε := 1 / 8) (by norm_num) 0
  -- Apply Proposition 7.1 at stage n = r + 1.
  obtain ⟨q, _, hpair⟩ := data.separation (n := r + 1) (by omega) hx_norm hy_norm
    (by simpa [Submodule.coe_orthogonalProjectionOnto_apply] using hxr.le)
    (by simpa [Submodule.coe_orthogonalProjectionOnto_apply] using hyr.le)
  -- Contradiction: q(A) x ∈ M and y ∈ Mᗮ implies ⟨q(A) x, y⟩ = 0.
  have hqAx : Polynomial.aeval data.A q x ∈ M := aeval_mem_of_invariant hM.2 q hxM
  have hzero : inner ℂ (Polynomial.aeval data.A q x) y = 0 :=
    (Submodule.mem_orthogonal M y).mp hyM _ hqAx
  rw [hzero, Complex.zero_re] at hpair
  linarith [data.μ_pos (r + 1)]

end MarkedTowerData

end SpectraTransitive
