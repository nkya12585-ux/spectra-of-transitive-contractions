import SpectraTransitive.Defs
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.Order.Chebyshev

/-!
# Section 9: Limitations of Homogeneous Ampliations

This module formalizes Section 9 of *Spectra of Transitive Contractions and Halmos's Third Problem*:
- **Proposition 9.1** (`prop_homogeneous_spectrum`): Every homogeneous tower starting at `t₀ = 0`
  and satisfying Claude's perturbation schedule has `σ(Q) = {0}` (i.e. `Q` is quasinilpotent).
- **Proposition 9.2** (`prop_homogeneous_metric`): For `f` holomorphic near `0` (given by a
  power series with positive radius of convergence) with `f(Q)` nonscalar, no bounded similarity
  makes `f(Q)` normaloid.
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace ENNReal NNReal
open Filter Metric Set Polynomial ContinuousLinearMap

namespace SpectraTransitive

section HomogeneousSpectrum

/-- Data of a homogeneous tower of cyclic nilpotents satisfying the perturbation schedule of
Claude [§4], as stated in Section 9 (Proposition 9.1). -/
structure HomogeneousTowerData (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Dimensions `d_n` of the level-`n` blocks. -/
  d : ℕ → ℕ
  /-- `d_0 = 1`, `d_n ≥ 3` for `n ≥ 1`, and `d_n → ∞`. -/
  d_zero : d 0 = 1
  d_ge_three : ∀ n ≥ 1, 3 ≤ d n
  d_tendsto : Tendsto d atTop atTop
  /-- Perturbation tolerances `τ_n > 0`. -/
  τ : ℕ → ℝ
  τ_pos : ∀ n ≥ 1, 0 < τ n
  τ_half : ∀ n ≥ 1, τ (n + 1) ≤ τ n / 2
  /-- Split Lipschitz constants `L_n ≥ 1` (representing `L(t_n)`). -/
  L : ℕ → ℝ
  L_ge_one : ∀ n, 1 ≤ L n
  /-- Schedule bound `24 L(t_n) τ_{n+1} ≤ 2^{-n-3}`. -/
  schedule : ∀ n, 24 * L n * τ (n + 1) ≤ (2 : ℝ) ^ (-(n : ℤ) - 3)
  /-- Homogeneous ampliations `t̂_n ∈ B(H)` and their norm limit `Q`. -/
  tHat : ℕ → (H →L[ℂ] H)
  Q : H →L[ℂ] H
  tHat_zero : tHat 0 = 0
  tHat_nilp : ∀ n, (tHat n) ^ (d n) = 0
  /-- The top power `t_n^{d_n - 1}` is nonzero for `n ≥ 1` and its norm `b_n = ‖t̂_n^{d_n - 1}‖`
  satisfies `L(t_n) ≥ (d_n - 2) / b_n` (obtained by applying the definition of `L(t_n)` to
  `t_n^{d_n - 1} / b_n ∈ ℐ(t_n)`). -/
  tHat_top_ne_zero : ∀ n ≥ 1, ‖(tHat n) ^ (d n - 1)‖ > 0
  L_lower : ∀ n ≥ 1, ((d n - 2 : ℕ) : ℝ) / ‖(tHat n) ^ (d n - 1)‖ ≤ L n
  /-- Increment norm bound `‖t̂_{n+1} - t̂_n‖ ≤ τ_{n+1}`. -/
  step_bound : ∀ n, ‖tHat (n + 1) - tHat n‖ ≤ τ (n + 1)
  /-- `t̂_n → Q` in operator norm. -/
  tendsto_Q : Tendsto tHat atTop (nhds Q)

lemma HomogeneousTowerData.τ_le_geom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : HomogeneousTowerData H)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    T.τ (n + k) ≤ (1 / 2 : ℝ) ^ k * T.τ n := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : T.τ (n + m + 1) ≤ T.τ (n + m) / 2 := T.τ_half (n + m) (by omega)
    calc T.τ (n + (m + 1)) = T.τ (n + m + 1) := by ring_nf
      _ ≤ T.τ (n + m) / 2 := h1
      _ ≤ ((1 / 2 : ℝ) ^ m * T.τ n) / 2 := by linarith
      _ = (1 / 2 : ℝ) ^ (m + 1) * T.τ n := by ring

lemma HomogeneousTowerData.norm_tHat_sub_tHat_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : HomogeneousTowerData H)
    (n k : ℕ) :
    ‖T.tHat (n + k) - T.tHat n‖ ≤ 2 * T.τ (n + 1) := by
  have hsum : T.tHat (n + k) - T.tHat n =
      ∑ j ∈ Finset.range k, (T.tHat (n + j + 1) - T.tHat (n + j)) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have : n + (m + 1) = n + m + 1 := by omega
      rw [this]
      abel
  rw [hsum]
  calc ‖∑ j ∈ Finset.range k, (T.tHat (n + j + 1) - T.tHat (n + j))‖
      ≤ ∑ j ∈ Finset.range k, ‖T.tHat (n + j + 1) - T.tHat (n + j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range k, T.τ (n + j + 1) :=
        Finset.sum_le_sum fun j _ => T.step_bound (n + j)
    _ ≤ ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j * T.τ (n + 1) := by
        apply Finset.sum_le_sum
        intro j _
        have h := T.τ_le_geom (n := n + 1) (by omega) j
        have heq : n + 1 + j = n + j + 1 := by omega
        rwa [heq] at h
    _ = (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) * T.τ (n + 1) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * T.τ (n + 1) := by
        have hgeom : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hpos : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
          have heq : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ k := by ring
          linarith
        exact mul_le_mul_of_nonneg_right hgeom (le_of_lt (T.τ_pos (n + 1) (by omega)))

lemma HomogeneousTowerData.norm_Q_sub_tHat_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : HomogeneousTowerData H) (n : ℕ) :
    ‖T.Q - T.tHat n‖ ≤ 2 * T.τ (n + 1) := by
  have htend : Tendsto (fun k : ℕ => ‖T.tHat (n + k) - T.tHat n‖) atTop
      (nhds ‖T.Q - T.tHat n‖) := by
    have hshift : Tendsto (fun k : ℕ => T.tHat (n + k)) atTop (nhds T.Q) := by
      have h1 : Tendsto (fun k : ℕ => T.tHat (k + n)) atTop (nhds T.Q) :=
        T.tendsto_Q.comp (tendsto_add_atTop_nat n)
      simpa only [add_comm] using h1
    exact (hshift.sub tendsto_const_nhds).norm
  exact le_of_tendsto htend (Eventually.of_forall fun k => T.norm_tHat_sub_tHat_le n k)

lemma HomogeneousTowerData.τ_one_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : HomogeneousTowerData H) :
    T.τ 1 ≤ 1 / 192 := by
  have hsched := T.schedule 0
  have hL := T.L_ge_one 0
  have hτ := T.τ_pos 1 (by omega)
  have hpow : (2 : ℝ) ^ (-((0 : ℕ) : ℤ) - 3) = 1 / 8 := by norm_num
  rw [hpow] at hsched
  nlinarith

lemma HomogeneousTowerData.norm_tHat_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : HomogeneousTowerData H) (n : ℕ) :
    ‖T.tHat n‖ ≤ 1 / 96 := by
  have h := T.norm_tHat_sub_tHat_le 0 n
  rw [zero_add, T.tHat_zero, sub_zero] at h
  linarith [T.τ_one_le]

lemma HomogeneousTowerData.norm_Q_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : HomogeneousTowerData H) :
    ‖T.Q‖ ≤ 1 / 96 := by
  have h := T.norm_Q_sub_tHat_le 0
  rw [T.tHat_zero, sub_zero] at h
  linarith [T.τ_one_le]

lemma HomogeneousTowerData.norm_pow_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : HomogeneousTowerData H) {n : ℕ} (hn : 1 ≤ n) :
    ‖T.Q ^ (T.d n)‖ ≤ (1 / 96 : ℝ) ^ (T.d n - 1) * ‖T.Q ^ (T.d n - 1)‖ := by
  set s : ℝ := 1 / 96
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < 1 := by norm_num [s]
  set d := T.d n
  have hd3 : 3 ≤ d := T.d_ge_three n hn
  set b := ‖(T.tHat n) ^ (d - 1)‖
  have hb_pos : 0 < b := T.tHat_top_ne_zero n hn
  set c : ℝ := (2 : ℝ) ^ (-(n : ℤ) - 2) / 24
  have hc_pos : 0 < c := by positivity
  have hc_le : c ≤ 1 / 192 := by
    have hpow : (2 : ℝ) ^ (-(n : ℤ) - 2) ≤ (2 : ℝ) ^ (-3 : ℤ) := by
      apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      omega
    have hval : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 := by norm_num
    rw [hval] at hpow
    dsimp only [c]
    linarith
  set Δ := ‖T.Q - T.tHat n‖
  have hΔ_bound : Δ ≤ c * b / ((d - 2 : ℕ) : ℝ) := by
    have hΔ1 : Δ ≤ 2 * T.τ (n + 1) := T.norm_Q_sub_tHat_le n
    have hsched := T.schedule n
    have hL_pos : 0 < T.L n := lt_of_lt_of_le zero_lt_one (T.L_ge_one n)
    have hL_low := T.L_lower n hn
    have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 2)
    have h2τ : 2 * T.τ (n + 1) ≤ c / T.L n := by
      rw [le_div_iff₀ hL_pos]
      have hpow2 : (2 : ℝ) ^ (-(n : ℤ) - 2) = 2 * (2 : ℝ) ^ (-(n : ℤ) - 3) := by
        rw [show -(n : ℤ) - 2 = (-(n : ℤ) - 3) + 1 by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          zpow_one, mul_comm]
      dsimp only [c]
      rw [hpow2]
      linarith
    have hdiv : c / T.L n ≤ c * b / ((d - 2 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hL_pos hd2_pos]
      have h1 : ((d - 2 : ℕ) : ℝ) ≤ T.L n * b := (div_le_iff₀ hb_pos).mp hL_low
      calc c * ((d - 2 : ℕ) : ℝ) ≤ c * (T.L n * b) := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_pos)
        _ = c * b * T.L n := by ring
    exact hΔ1.trans (h2τ.trans hdiv)
  have hQd1 : b / 2 ≤ ‖T.Q ^ (d - 1)‖ := by
    have hdiff : ‖(T.tHat n) ^ (d - 1) - T.Q ^ (d - 1)‖ ≤
        ((d - 1 : ℕ) : ℝ) * s ^ (d - 1 - 1) * Δ := by
      have h := norm_pow_sub_pow_le (T.norm_tHat_le n) T.norm_Q_le (d - 1)
      rwa [norm_sub_rev (T.tHat n) T.Q] at h
    have htri : b - ‖(T.tHat n) ^ (d - 1) - T.Q ^ (d - 1)‖ ≤ ‖T.Q ^ (d - 1)‖ := by
      have h2 : b ≤ ‖(T.tHat n) ^ (d - 1) - T.Q ^ (d - 1)‖ + ‖T.Q ^ (d - 1)‖ := by
        simpa [b] using norm_le_norm_sub_add ((T.tHat n) ^ (d - 1)) (T.Q ^ (d - 1))
      linarith
    have hsmall : ((d - 1 : ℕ) : ℝ) * s ^ (d - 1 - 1) * Δ ≤ b / 2 := by
      have hs_pow : s ^ (d - 1 - 1) ≤ 1 :=
        pow_le_one₀ (le_of_lt hs_pos) (le_of_lt hs_lt)
      have hd_ratio : ((d - 1 : ℕ) : ℝ) / ((d - 2 : ℕ) : ℝ) ≤ 2 := by
        have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 2)
        rw [div_le_iff₀ hd2_pos]
        have : (d - 1 : ℕ) ≤ 2 * (d - 2) := by omega
        exact_mod_cast this
      calc ((d - 1 : ℕ) : ℝ) * s ^ (d - 1 - 1) * Δ
          ≤ ((d - 1 : ℕ) : ℝ) * 1 * (c * b / ((d - 2 : ℕ) : ℝ)) := by
            have h1 : ((d - 1 : ℕ) : ℝ) * s ^ (d - 1 - 1) ≤ ((d - 1 : ℕ) : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hs_pow (by positivity)
            calc ((d - 1 : ℕ) : ℝ) * s ^ (d - 1 - 1) * Δ
                ≤ ((d - 1 : ℕ) : ℝ) * 1 * Δ :=
                  mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              _ ≤ ((d - 1 : ℕ) : ℝ) * 1 * (c * b / ((d - 2 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hΔ_bound (by positivity)
        _ = (((d - 1 : ℕ) : ℝ) / ((d - 2 : ℕ) : ℝ)) * c * b := by ring
        _ ≤ 2 * (1 / 192) * b := by
            have h1 : (((d - 1 : ℕ) : ℝ) / ((d - 2 : ℕ) : ℝ)) * c ≤ 2 * (1 / 192) :=
              mul_le_mul hd_ratio hc_le (le_of_lt hc_pos) (by norm_num)
            exact mul_le_mul_of_nonneg_right h1 (le_of_lt hb_pos)
        _ ≤ b / 2 := by linarith
    linarith
  have hQd : ‖T.Q ^ d‖ ≤ (d : ℝ) * s ^ (d - 1) * Δ := by
    have hdiff := norm_pow_sub_pow_le T.norm_Q_le (T.norm_tHat_le n) d
    rw [T.tHat_nilp n, sub_zero] at hdiff
    exact hdiff
  have hd_ratio3 : (d : ℝ) / ((d - 2 : ℕ) : ℝ) ≤ 3 := by
    have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 2)
    rw [div_le_iff₀ hd2_pos]
    have : d ≤ 3 * (d - 2) := by omega
    exact_mod_cast this
  calc ‖T.Q ^ d‖
      ≤ (d : ℝ) * s ^ (d - 1) * Δ := hQd
    _ ≤ (d : ℝ) * s ^ (d - 1) * (c * b / ((d - 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hΔ_bound (by positivity)
    _ = ((d : ℝ) / ((d - 2 : ℕ) : ℝ)) * c * s ^ (d - 1) * b := by ring
    _ ≤ 3 * (1 / 192) * s ^ (d - 1) * (2 * ‖T.Q ^ (d - 1)‖) := by
        have h1 : ((d : ℝ) / ((d - 2 : ℕ) : ℝ)) * c ≤ 3 * (1 / 192) :=
          mul_le_mul hd_ratio3 hc_le (le_of_lt hc_pos) (by norm_num)
        have h2 : ((d : ℝ) / ((d - 2 : ℕ) : ℝ)) * c * s ^ (d - 1) ≤
            3 * (1 / 192) * s ^ (d - 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        exact mul_le_mul h2 (by linarith) (le_of_lt hb_pos) (by positivity)
    _ ≤ s ^ (d - 1) * ‖T.Q ^ (d - 1)‖ := by
        have hnn : 0 ≤ s ^ (d - 1) * ‖T.Q ^ (d - 1)‖ := by positivity
        linarith

/-- **Proposition 9.1**: Every homogeneous tower starting at `t₀ = 0` and satisfying
Claude's perturbation schedule has `σ(Q) = {0}`. -/
theorem prop_homogeneous_spectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (T : HomogeneousTowerData H) :
    spectrum ℂ T.Q = {0} := by
  set s : ℝ := 1 / 96
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < 1 := by norm_num [s]
  have hstep : ∀ n ≥ 1, ‖T.Q ^ (T.d n)‖ ≤ s ^ (T.d n - 1) * ‖T.Q ^ (T.d n - 1)‖ :=
    fun _ hn => T.norm_pow_step hn
  -- Apply Gelfand's spectral radius formula along `d n → ∞`.
  set r : ℝ := gelfandRadius T.Q
  have hr_nonneg : 0 ≤ r := gelfandRadius_nonneg T.Q
  have htend_all : Tendsto (fun k : ℕ => ‖T.Q ^ k‖ ^ (k : ℝ)⁻¹) atTop (nhds r) :=
    tendsto_gelfandRadius T.Q
  have htend_lhs : Tendsto (fun n : ℕ => ‖T.Q ^ (T.d n)‖ ^ (T.d n : ℝ)⁻¹) atTop (nhds r) :=
    htend_all.comp T.d_tendsto
  have hd_sub_tendsto : Tendsto (fun n : ℕ => T.d n - 1) atTop atTop := by
    have hdt := tendsto_atTop_atTop.mp T.d_tendsto
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := hdt (b + 1)
    exact ⟨N, fun n hn => by have := hN n hn; omega⟩
  have hratio_tendsto : Tendsto (fun n : ℕ => ((T.d n - 1 : ℕ) : ℝ) / (T.d n : ℝ))
      atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (T.d n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp T.d_tendsto)
    have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (T.d n : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hd3 : 3 ≤ T.d n := T.d_ge_three n hn
    have hd_pos : (T.d n : ℝ) ≠ 0 := by exact_mod_cast (by omega : T.d n ≠ 0)
    rw [Nat.cast_sub (by omega : 1 ≤ T.d n), Nat.cast_one, sub_div, div_self hd_pos]
  have hs_tendsto : Tendsto (fun n : ℕ => s ^ (((T.d n - 1 : ℕ) : ℝ) / (T.d n : ℝ)))
      atTop (nhds s) := by
    have h1 := tendsto_const_nhds.rpow hratio_tendsto (Or.inl (ne_of_gt hs_pos))
    simpa only [Real.rpow_one] using h1
  have hbase_tendsto : Tendsto
      (fun n : ℕ => ‖T.Q ^ (T.d n - 1)‖ ^ ((T.d n - 1 : ℕ) : ℝ)⁻¹) atTop (nhds r) :=
    htend_all.comp hd_sub_tendsto
  have hr_pow_tendsto : Tendsto
      (fun n : ℕ => (‖T.Q ^ (T.d n - 1)‖ ^ ((T.d n - 1 : ℕ) : ℝ)⁻¹) ^
        (((T.d n - 1 : ℕ) : ℝ) / (T.d n : ℝ))) atTop (nhds r) := by
    have h1 := hbase_tendsto.rpow hratio_tendsto (Or.inr zero_lt_one)
    simpa only [Real.rpow_one] using h1
  have hrhs_tendsto : Tendsto
      (fun n : ℕ => s ^ (((T.d n - 1 : ℕ) : ℝ) / (T.d n : ℝ)) *
        (‖T.Q ^ (T.d n - 1)‖ ^ ((T.d n - 1 : ℕ) : ℝ)⁻¹) ^
          (((T.d n - 1 : ℕ) : ℝ) / (T.d n : ℝ)))
      atTop (nhds (s * r)) :=
    hs_tendsto.mul hr_pow_tendsto
  have hineq_ev : ∀ᶠ n in atTop,
      ‖T.Q ^ (T.d n)‖ ^ (T.d n : ℝ)⁻¹ ≤
      s ^ (((T.d n - 1 : ℕ) : ℝ) / (T.d n : ℝ)) *
        (‖T.Q ^ (T.d n - 1)‖ ^ ((T.d n - 1 : ℕ) : ℝ)⁻¹) ^
          (((T.d n - 1 : ℕ) : ℝ) / (T.d n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hd3 : 3 ≤ T.d n := T.d_ge_three n hn
    have hd_pos : (0 : ℝ) < (T.d n : ℝ) := by exact_mod_cast (by omega : 0 < T.d n)
    have hd1_pos : (0 : ℝ) < ((T.d n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < T.d n - 1)
    have hstep_n := hstep n hn
    have h1 := Real.rpow_le_rpow (norm_nonneg _) hstep_n (by positivity : (0 : ℝ) ≤ (T.d n : ℝ)⁻¹)
    rw [Real.mul_rpow (by positivity) (norm_nonneg _)] at h1
    rw [← Real.rpow_natCast s (T.d n - 1), ← Real.rpow_mul (le_of_lt hs_pos)] at h1
    have hexp1 : ((T.d n - 1 : ℕ) : ℝ) * (T.d n : ℝ)⁻¹ =
        ((T.d n - 1 : ℕ) : ℝ) / (T.d n : ℝ) := by rw [div_eq_mul_inv]
    rw [hexp1] at h1
    rw [← Real.rpow_mul (norm_nonneg _)]
    have hexp2 : ((T.d n - 1 : ℕ) : ℝ)⁻¹ * (((T.d n - 1 : ℕ) : ℝ) / (T.d n : ℝ)) =
        (T.d n : ℝ)⁻¹ := by
      have hne1 : ((T.d n - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hd1_pos
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hne1, one_mul]
    rw [hexp2]
    exact h1
  have hr_le : r ≤ s * r := le_of_tendsto_of_tendsto htend_lhs hrhs_tendsto hineq_ev
  have hr_zero : r = 0 := by nlinarith
  have hsr_zero : spectralRadius ℂ T.Q = 0 := by
    rw [spectrum.spectralRadius_eq_gelfandRadius]
    change ENNReal.ofReal r = 0
    rw [hr_zero, ENNReal.ofReal_zero]
  have hspec_eq_zero : ∀ z ∈ spectrum ℂ T.Q, z = 0 := by
    intro z hz
    have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T.Q := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k _ => (‖k‖₊ : ℝ≥0∞)) z hz
    rw [hsr_zero, nonpos_iff_eq_zero] at hle
    have hnn : ‖z‖₊ = 0 := ENNReal.coe_eq_zero.mp hle
    exact nnNorm_eq_zero.mp hnn
  ext z
  simp only [Set.mem_singleton_iff]
  constructor
  · exact hspec_eq_zero z
  · rintro rfl
    obtain ⟨w, hw⟩ := spectrum.nonempty T.Q
    rwa [← hspec_eq_zero w hw]

end HomogeneousSpectrum

section HomogeneousMetric

/-- Normalized trace on a finite-dimensional nontrivial complex Hilbert space:
`tr_E(T) = (1 / dim E) * Tr(T)`. -/
def normalizedTrace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →L[ℂ] E) : ℂ :=
  ((Module.finrank ℂ E : ℂ)⁻¹) * LinearMap.trace ℂ E T.toLinearMap

lemma normalizedTrace_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] :
    normalizedTrace (1 : E →L[ℂ] E) = 1 := by
  have hpos : 0 < Module.finrank ℂ E := Module.finrank_pos
  have hne : (Module.finrank ℂ E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
  simp [normalizedTrace, inv_mul_cancel₀ hne]

lemma normalizedTrace_mul_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) :
    normalizedTrace (A * B) = normalizedTrace (B * A) := by
  simp only [normalizedTrace]
  congr 1
  exact LinearMap.trace_mul_comm ℂ A.toLinearMap B.toLinearMap

lemma normalizedTrace_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) :
    normalizedTrace (A + B) = normalizedTrace A + normalizedTrace B := by
  simp only [normalizedTrace, ContinuousLinearMap.toLinearMap_add, map_add, mul_add]

lemma normalizedTrace_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) :
    normalizedTrace (A - B) = normalizedTrace A - normalizedTrace B := by
  simp only [normalizedTrace, ContinuousLinearMap.toLinearMap_sub, map_sub, mul_sub]

lemma normalizedTrace_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (c : ℂ) (A : E →L[ℂ] E) :
    normalizedTrace (c • A) = c * normalizedTrace A := by
  simp only [normalizedTrace, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
  ring

/-- Trace in terms of an orthonormal basis: `Tr(T) = ∑ i, ⟪b i, T (b i)⟫`. -/
lemma trace_eq_sum_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E)
    (T : E →L[ℂ] E) :
    LinearMap.trace ℂ E T.toLinearMap = ∑ i, inner ℂ (b i) (T (b i)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis T.toLinearMap, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
    b.repr_apply_apply]
  rfl

lemma normalizedTrace_adjoint_re_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : E →L[ℂ] E) :
    0 ≤ (normalizedTrace (ContinuousLinearMap.adjoint T * T)).re := by
  let b := stdOrthonormalBasis ℂ E
  have hpos : (0 : ℝ) < (Module.finrank ℂ E : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := E))
  rw [normalizedTrace, trace_eq_sum_inner b]
  have hsum : ∀ i, inner ℂ (b i) ((ContinuousLinearMap.adjoint T * T) (b i)) =
      ((‖T (b i)‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    change inner ℂ (b i) ((ContinuousLinearMap.adjoint T) (T (b i))) = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp
  simp_rw [hsum, ← Complex.ofReal_sum]
  rw [show ((Module.finrank ℂ E : ℂ)⁻¹) = (((Module.finrank ℂ E : ℝ)⁻¹ : ℝ) : ℂ) by simp,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

lemma normalizedTrace_le_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : E →L[ℂ] E) :
    (normalizedTrace (ContinuousLinearMap.adjoint T * T)).re ≤ ‖T‖ ^ 2 := by
  let b := stdOrthonormalBasis ℂ E
  have hpos : (0 : ℝ) < (Module.finrank ℂ E : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := E))
  rw [normalizedTrace, trace_eq_sum_inner b]
  have hsum : ∀ i, inner ℂ (b i) ((ContinuousLinearMap.adjoint T * T) (b i)) =
      ((‖T (b i)‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    change inner ℂ (b i) ((ContinuousLinearMap.adjoint T) (T (b i))) = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp
  simp_rw [hsum, ← Complex.ofReal_sum]
  rw [show ((Module.finrank ℂ E : ℂ)⁻¹) = (((Module.finrank ℂ E : ℝ)⁻¹ : ℝ) : ℂ) by simp,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  have hle : ∑ i : Fin (Module.finrank ℂ E), ‖T (b i)‖ ^ 2 ≤
      ∑ _i : Fin (Module.finrank ℂ E), ‖T‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    have h1 : ‖T (b i)‖ ≤ ‖T‖ := by simpa [hbi] using T.le_opNorm (b i)
    exact sq_le_sq' (by linarith [norm_nonneg (T (b i)), norm_nonneg T]) h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  calc (Module.finrank ℂ E : ℝ)⁻¹ * ∑ i : Fin (Module.finrank ℂ E), ‖T (b i)‖ ^ 2
      ≤ (Module.finrank ℂ E : ℝ)⁻¹ * ((Module.finrank ℂ E : ℝ) * ‖T‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ‖T‖ ^ 2 := by field_simp [ne_of_gt hpos]

/-- Positive operator ordering inequality for the normalized trace:
if `∀ v, c * ‖v‖^2 ≤ Re ⟪v, S v⟫` and `S` is self-adjoint (or just `0 ≤ c` and
`∀ v, c * ‖A v‖^2 ≤ Re ⟪A v, S (A v)⟫`), then `c * tr(A* A) ≤ Re tr(A* S A)`. -/
lemma normalizedTrace_mul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (A S : E →L[ℂ] E) {c : ℝ}
    (hS : ∀ v : E, c * ‖v‖ ^ 2 ≤ (inner ℂ v (S v)).re) :
    c * (normalizedTrace (ContinuousLinearMap.adjoint A * A)).re ≤
    (normalizedTrace (ContinuousLinearMap.adjoint A * S * A)).re := by
  let b := stdOrthonormalBasis ℂ E
  have hpos : (0 : ℝ) < (Module.finrank ℂ E : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := E))
  have h1 : (normalizedTrace (ContinuousLinearMap.adjoint A * A)).re =
      (Module.finrank ℂ E : ℝ)⁻¹ * ∑ i : Fin (Module.finrank ℂ E), ‖A (b i)‖ ^ 2 := by
    rw [normalizedTrace, trace_eq_sum_inner b]
    have hsum : ∀ i, inner ℂ (b i) ((ContinuousLinearMap.adjoint A * A) (b i)) =
        ((‖A (b i)‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      change inner ℂ (b i) ((ContinuousLinearMap.adjoint A) (A (b i))) = _
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp
    simp_rw [hsum, ← Complex.ofReal_sum]
    rw [show ((Module.finrank ℂ E : ℂ)⁻¹) = (((Module.finrank ℂ E : ℝ)⁻¹ : ℝ) : ℂ) by simp,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have h2 : (normalizedTrace (ContinuousLinearMap.adjoint A * S * A)).re =
      (Module.finrank ℂ E : ℝ)⁻¹ *
        ∑ i : Fin (Module.finrank ℂ E), (inner ℂ (A (b i)) (S (A (b i)))).re := by
    rw [normalizedTrace, trace_eq_sum_inner b]
    rw [show ((Module.finrank ℂ E : ℂ)⁻¹) = (((Module.finrank ℂ E : ℝ)⁻¹ : ℝ) : ℂ) by simp]
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (inner ℂ (b i) ((ContinuousLinearMap.adjoint A) (S (A (b i))))).re = _
    rw [ContinuousLinearMap.adjoint_inner_right]
  rw [h1, h2, ← mul_assoc, mul_comm c _, mul_assoc, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun i _ => hS (A (b i))

/-- Finite-dimensional positive self-adjoint square root and inverse square root,
built directly via the spectral theorem (`LinearMap.IsSymmetric.eigenvectorBasis`). -/
lemma exists_pos_sqrt_and_inv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {G : E →L[ℂ] E} {m M : ℝ}
    (hm : 0 < m) (hGsa : IsSelfAdjoint G)
    (hG_lo : ∀ v : E, m * ‖v‖ ^ 2 ≤ (inner ℂ v (G v)).re)
    (hG_hi : ∀ v : E, (inner ℂ v (G v)).re ≤ M * ‖v‖ ^ 2) :
    ∃ (R Rinv : E →L[ℂ] E),
      IsSelfAdjoint R ∧ IsSelfAdjoint Rinv ∧
      R * R = G ∧ R * Rinv = 1 ∧ Rinv * R = 1 ∧
      (∀ v : E, (1 / M) * ‖v‖ ^ 2 ≤ (inner ℂ v ((Rinv * Rinv) v)).re) ∧
      (∀ v : E, m * ‖Rinv v‖ ^ 2 ≤ ‖v‖ ^ 2) := by
  have hsym : G.toLinearMap.IsSymmetric := by
    intro x y
    have h := ContinuousLinearMap.adjoint_inner_left G y x
    have hGeq : ContinuousLinearMap.adjoint G = G := by
      simpa [ContinuousLinearMap.isSelfAdjoint_iff'] using hGsa
    rw [hGeq] at h
    exact h
  let d := Module.finrank ℂ E
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ E = d)
  let ev := hsym.eigenvalues (rfl : Module.finrank ℂ E = d)
  have hev_ge : ∀ i : Fin d, m ≤ ev i := by
    intro i
    have hbi := hG_lo (b i)
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hGbi : G (b i) = (ev i : ℂ) • b i := by
      have h1 : G.toLinearMap (b i) = (ev i : ℝ) • b i :=
        hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ E = d) i
      simpa [Complex.coe_smul] using h1
    rw [hGbi, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm] at hbi
    simpa using hbi
  have hev_le : ∀ i : Fin d, ev i ≤ M := by
    intro i
    have hbi := hG_hi (b i)
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hGbi : G (b i) = (ev i : ℂ) • b i := by
      have h1 : G.toLinearMap (b i) = (ev i : ℝ) • b i :=
        hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ E = d) i
      simpa [Complex.coe_smul] using h1
    rw [hGbi, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm] at hbi
    simpa using hbi
  by_cases hd0 : d = 0
  · have : Subsingleton E := (Module.finrank_zero_iff (R := ℂ)).mp hd0
    refine ⟨0, 0, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · ext x; exact Subsingleton.elim _ _
    · ext x; exact Subsingleton.elim _ _
    · ext x; exact Subsingleton.elim _ _
    · intro v; rw [Subsingleton.elim v 0]; simp
    · intro v; rw [Subsingleton.elim v 0]; simp
  · have hM_pos' : 0 < M :=
      lt_of_lt_of_le hm ((hev_ge ⟨0, Nat.pos_of_ne_zero hd0⟩).trans (hev_le ⟨0, Nat.pos_of_ne_zero hd0⟩))
    let diagOp (f : Fin d → ℝ) : E →L[ℂ] E :=
      ∑ i : Fin d, (f i : ℂ) • ContinuousLinearMap.smulRight (innerSL ℂ (b i)) (b i)
    have hbo_ite : ∀ i j : Fin d, inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 :=
      orthonormal_iff_ite.mp b.orthonormal
    have hdiag_apply : ∀ f (i : Fin d), diagOp f (b i) = (f i : ℂ) • b i := by
      intro f i
      simp only [diagOp, sum_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hbo_ite]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hdiag_ext : ∀ (A B : E →L[ℂ] E), (∀ i : Fin d, A (b i) = B (b i)) → A = B := by
      intro A B hAB
      ext x
      rw [← b.sum_repr x]
      simp only [map_sum, map_smul, hAB]
    have hdiag_sa : ∀ f, IsSelfAdjoint (diagOp f) := by
      intro f
      rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      rw [← b.sum_repr x, ← b.sum_repr y]
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        hdiag_apply, hbo_ite]
      apply Finset.sum_congr rfl; intro i _
      congr 1
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hdiag_mul : ∀ f g, diagOp f * diagOp g = diagOp (fun i => f i * g i) := by
      intro f g
      apply hdiag_ext
      intro i
      change diagOp f (diagOp g (b i)) = diagOp (fun i => f i * g i) (b i)
      rw [hdiag_apply, map_smul, hdiag_apply, hdiag_apply, smul_smul]
      congr 1; push_cast; ring
    have hdiag_one : diagOp (fun _ => 1) = 1 := by
      apply hdiag_ext
      intro i
      change diagOp (fun _ => 1) (b i) = b i
      rw [hdiag_apply]; simp
    have hdiag_G : diagOp ev = G := by
      apply hdiag_ext
      intro i
      rw [hdiag_apply]
      have h1 : G.toLinearMap (b i) = (ev i : ℝ) • b i :=
        hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ E = d) i
      simpa [Complex.coe_smul] using h1.symm
    have hdiag_inner : ∀ f (v : E),
        (inner ℂ v (diagOp f v)).re = ∑ i : Fin d, f i * ‖b.repr v i‖ ^ 2 := by
      intro f v
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        hdiag_apply, hbo_ite]
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, mul_one]
        rw [show (b.repr v).ofLp i * ((f i : ℂ) * (conj ((b.repr v).ofLp i))) =
            (f i : ℂ) * ((b.repr v).ofLp i * conj ((b.repr v).ofLp i)) by ring]
        rw [Complex.mul_conj', Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    let R := diagOp (fun i => Real.sqrt (ev i))
    let Rinv := diagOp (fun i => (Real.sqrt (ev i))⁻¹)
    refine ⟨R, Rinv, hdiag_sa _, hdiag_sa _, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdiag_mul]
      convert hdiag_G using 2
      ext i; exact Real.mul_self_sqrt (le_of_lt (lt_of_lt_of_le hm (hev_ge i)))
    · rw [hdiag_mul]
      convert hdiag_one using 2
      ext i
      have hpos_i : Real.sqrt (ev i) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hm (hev_ge i)))
      exact mul_inv_cancel₀ hpos_i
    · rw [hdiag_mul]
      convert hdiag_one using 2
      ext i
      have hpos_i : Real.sqrt (ev i) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hm (hev_ge i)))
      exact inv_mul_cancel₀ hpos_i
    · intro v
      rw [hdiag_mul, hdiag_inner]
      have hnorm : ‖v‖ ^ 2 = ∑ i : Fin d, ‖b.repr v i‖ ^ 2 := by
        rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
      rw [hnorm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hpos_i : 0 < ev i := lt_of_lt_of_le hm (hev_ge i)
      have hsq : (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i))⁻¹ = (ev i)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hpos_i)]
      rw [hsq, one_div]
      exact inv_anti₀ hpos_i (hev_le i)
    · intro v
      have hRv : ‖Rinv v‖ ^ 2 = (inner ℂ v ((Rinv * Rinv) v)).re := by
        have h1 : ‖Rinv v‖ ^ 2 = (inner ℂ (Rinv v) (Rinv v)).re :=
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (Rinv v)
        rw [h1]
        have hsa_eq : ContinuousLinearMap.adjoint Rinv = Rinv := by
          simpa [ContinuousLinearMap.isSelfAdjoint_iff'] using hdiag_sa (fun i => (Real.sqrt (ev i))⁻¹)
        congr 1
        calc inner ℂ (Rinv v) (Rinv v)
            = inner ℂ v ((ContinuousLinearMap.adjoint Rinv) (Rinv v)) :=
              (ContinuousLinearMap.adjoint_inner_right Rinv v (Rinv v)).symm
          _ = inner ℂ v ((Rinv * Rinv) v) := by rw [hsa_eq]; rfl
      rw [hRv, hdiag_mul, hdiag_inner]
      have hnorm : ‖v‖ ^ 2 = ∑ i : Fin d, ‖b.repr v i‖ ^ 2 := by
        rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
      rw [hnorm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_assoc]
      have hpos_i : 0 < ev i := lt_of_lt_of_le hm (hev_ge i)
      have hsq : (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i))⁻¹ = (ev i)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hpos_i)]
      rw [hsq]
      have hle1 : m * (ev i)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ hpos_i, one_mul]; exact hev_ge i
      calc m * (ev i)⁻¹ * ‖b.repr v i‖ ^ 2 ≤ 1 * ‖b.repr v i‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
        _ = ‖b.repr v i‖ ^ 2 := one_mul _

/-- Core trace obstruction inequality in Proposition 9.2:
Suppose `X ∈ B(H)` is approximated in norm by homogeneous ampliations `X̂_n` of
finite-dimensional operators `X_n ∈ B(E_n)` with `tr_n(X_n) = 1` (e.g., `X_n = f(t_n)`
with `f(0) = 1` and `t_n` nilpotent), where `E_n` reduces `X̂_n` to `X_n`, and
`liminf tr_n((X_n - I)* (X_n - I)) > 0` (which follows from faithfulness of the limit trace
and `X ≠ I`). Then there is NO positive invertible operator `G` (`0 < m I ≤ G ≤ M I`)
satisfying `X* G X ≤ G` (i.e., no bounded similarity makes `X` a contraction). -/
theorem prop_homogeneous_metric_core
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ℕ → Submodule ℂ H)
    [∀ n, FiniteDimensional ℂ (E n)] [∀ n, Nontrivial (E n)]
    (X : H →L[ℂ] H)
    (XHat : ℕ → (H →L[ℂ] H))
    (Xn : ∀ n, E n →L[ℂ] E n)
    (hred : ∀ n (v : E n), XHat n v.1 = (Xn n v).1)
    (hconv : Tendsto XHat atTop (nhds X))
    (htr_one : ∀ n, normalizedTrace (Xn n) = 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfaithful : ∀ᶠ n in atTop,
      c₀ ≤ (normalizedTrace (ContinuousLinearMap.adjoint (Xn n - 1) * (Xn n - 1))).re) :
    ¬ ∃ (G : H →L[ℂ] H) (m M : ℝ),
        0 < m ∧ IsSelfAdjoint G ∧
        (∀ v : H, m * ‖v‖ ^ 2 ≤ (inner ℂ v (G v)).re) ∧
        (∀ v : H, (inner ℂ v (G v)).re ≤ M * ‖v‖ ^ 2) ∧
        (∀ v : H, (inner ℂ (X v) (G (X v))).re ≤ (inner ℂ v (G v)).re) := by
  rintro ⟨G, m, M, hm, hGsa, hGlo, hGhi, hXcontract⟩
  have hM_pos : 0 < M := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E 0)
    have hv_ne : (v : H) ≠ 0 := by intro h; exact hv (Subtype.ext h)
    have h1 := hGlo v.1
    have h2 := hGhi v.1
    have hnorm : 0 < ‖(v : H)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    nlinarith
  have hε_tendsto : Tendsto (fun n : ℕ => ‖G‖ * (‖X‖ + ‖XHat n‖) * ‖X - XHat n‖) atTop (nhds 0) := by
    have hdiff : Tendsto (fun n : ℕ => ‖X - XHat n‖) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => X - XHat n) atTop (nhds (X - X)) :=
        tendsto_const_nhds.sub hconv
      simpa using h1.norm
    have hsum : Tendsto (fun n : ℕ => ‖G‖ * (‖X‖ + ‖XHat n‖)) atTop (nhds (‖G‖ * (‖X‖ + ‖X‖))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hconv.norm)
    simpa using hsum.mul hdiff
  have hlt_ev : ∀ᶠ n in atTop,
      ‖G‖ * (‖X‖ + ‖XHat n‖) * ‖X - XHat n‖ / m < (m / M) * c₀ := by
    have hpos : 0 < (m / M) * c₀ := by positivity
    have hdiv : Tendsto (fun n : ℕ => ‖G‖ * (‖X‖ + ‖XHat n‖) * ‖X - XHat n‖ / m) atTop (nhds 0) := by
      simpa using hε_tendsto.div_const m
    exact hdiv.eventually (gt_mem_nhds hpos)
  obtain ⟨n, hfaith_n, hlt_n⟩ := (hfaithful.and hlt_ev).exists
  -- Compress `G` to `E n` via orthogonal projection `P_n`.
  have : CompleteSpace (E n) := FiniteDimensional.completeSpace ℂ (E n)
  let Pn : H →L[ℂ] E n := (E n).orthogonalProjectionOnto
  let inc : E n →L[ℂ] H := (E n).subtypeL
  let Gn : E n →L[ℂ] E n := Pn.comp (G.comp inc)
  have hGn_inner : ∀ u v : E n, inner ℂ u (Gn v) = inner ℂ u.1 (G v.1) := by
    intro u v
    change inner ℂ u ((E n).orthogonalProjectionOnto (G v.1)) = inner ℂ u.1 (G v.1)
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u (G v.1)
  have hGn_sa : IsSelfAdjoint Gn := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    rw [hGn_inner, ← inner_conj_symm (Gn u) v, hGn_inner]
    have hGeq : ContinuousLinearMap.adjoint G = G := by
      simpa [ContinuousLinearMap.isSelfAdjoint_iff'] using hGsa
    have h := ContinuousLinearMap.adjoint_inner_left G v.1 u.1
    rw [hGeq] at h
    rw [inner_conj_symm, h]
  have hGn_lo : ∀ v : E n, m * ‖v‖ ^ 2 ≤ (inner ℂ v (Gn v)).re := by
    intro v; rw [hGn_inner]; exact hGlo v.1
  have hGn_hi : ∀ v : E n, (inner ℂ v (Gn v)).re ≤ M * ‖v‖ ^ 2 := by
    intro v; rw [hGn_inner]; exact hGhi v.1
  set ε : ℝ := ‖G‖ * (‖X‖ + ‖XHat n‖) * ‖X - XHat n‖
  have hGn_contract : ∀ v : E n,
      (inner ℂ (Xn n v) (Gn (Xn n v))).re ≤ (inner ℂ v (Gn v)).re + ε * ‖v‖ ^ 2 := by
    intro v
    rw [hGn_inner, hGn_inner, ← hred n v]
    have h1 := hXcontract v.1
    -- Bound `Re ⟪XHat n v, G (XHat n v)⟫ - Re ⟪X v, G (X v)⟫`
    have hdiff_id :
        inner ℂ (XHat n v.1) (G (XHat n v.1)) - inner ℂ (X v.1) (G (X v.1)) =
        inner ℂ (XHat n v.1 - X v.1) (G (XHat n v.1)) +
        inner ℂ (X v.1) (G (XHat n v.1 - X v.1)) := by
      rw [inner_sub_left, map_sub, inner_sub_right]
      ring
    have hbound : (inner ℂ (XHat n v.1) (G (XHat n v.1))).re - (inner ℂ (X v.1) (G (X v.1))).re ≤
        ε * ‖v‖ ^ 2 := by
      rw [← Complex.sub_re, hdiff_id]
      calc (inner ℂ (XHat n v.1 - X v.1) (G (XHat n v.1)) +
              inner ℂ (X v.1) (G (XHat n v.1 - X v.1))).re
          ≤ ‖inner ℂ (XHat n v.1 - X v.1) (G (XHat n v.1)) +
              inner ℂ (X v.1) (G (XHat n v.1 - X v.1))‖ := Complex.re_le_norm _
        _ ≤ ‖inner ℂ (XHat n v.1 - X v.1) (G (XHat n v.1))‖ +
            ‖inner ℂ (X v.1) (G (XHat n v.1 - X v.1))‖ := norm_add_le _ _
        _ ≤ ‖XHat n v.1 - X v.1‖ * ‖G (XHat n v.1)‖ +
            ‖X v.1‖ * ‖G (XHat n v.1 - X v.1)‖ :=
            add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ ≤ (‖X - XHat n‖ * ‖v‖) * (‖G‖ * (‖XHat n‖ * ‖v‖)) +
            (‖X‖ * ‖v‖) * (‖G‖ * (‖X - XHat n‖ * ‖v‖)) := by
            have hv_diff : ‖XHat n v.1 - X v.1‖ ≤ ‖X - XHat n‖ * ‖v‖ := by
              rw [norm_sub_rev]
              exact (X - XHat n).le_opNorm v.1
            have h1' : ‖G (XHat n v.1)‖ ≤ ‖G‖ * (‖XHat n‖ * ‖v‖) :=
              (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((XHat n).le_opNorm v.1) (norm_nonneg _))
            have h2' : ‖G (XHat n v.1 - X v.1)‖ ≤ ‖G‖ * (‖X - XHat n‖ * ‖v‖) :=
              (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv_diff (norm_nonneg _))
            exact add_le_add
              (mul_le_mul hv_diff h1' (norm_nonneg _) (by positivity))
              (mul_le_mul (X.le_opNorm v.1) h2' (norm_nonneg _) (by positivity))
        _ = ε * ‖v‖ ^ 2 := by dsimp only [ε]; ring
    linarith
  obtain ⟨R, Rinv, hRsa, hRinvsa, hRR, hRRinv, hRinvR, hRinv_lo, hRinv_hi⟩ :=
    exists_pos_sqrt_and_inv hm hGn_sa hGn_lo hGn_hi
  have hReq : ContinuousLinearMap.adjoint R = R := by
    simpa [ContinuousLinearMap.isSelfAdjoint_iff'] using hRsa
  have hRinveq : ContinuousLinearMap.adjoint Rinv = Rinv := by
    simpa [ContinuousLinearMap.isSelfAdjoint_iff'] using hRinvsa
  let Yn : E n →L[ℂ] E n := R * Xn n * Rinv
  -- Upper bound `‖Yn‖^2 ≤ 1 + ε / m`
  have hYn_norm_sq : ‖Yn‖ ^ 2 ≤ 1 + ε / m := by
    have hYn_vec : ∀ w : E n, ‖Yn w‖ ^ 2 ≤ (1 + ε / m) * ‖w‖ ^ 2 := by
      intro w
      set v : E n := Rinv w
      have hRv : R v = w := by
        change (R * Rinv) w = w; rw [hRRinv]; rfl
      have hYn_sq : ‖Yn w‖ ^ 2 = (inner ℂ (Xn n v) (Gn (Xn n v))).re := by
        have h1 : ‖Yn w‖ ^ 2 = (inner ℂ (R (Xn n v)) (R (Xn n v))).re := by
          have hYnw : Yn w = R (Xn n v) := rfl
          rw [hYnw]
          exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (R (Xn n v))
        rw [h1]
        have h2 : inner ℂ (R (Xn n v)) (R (Xn n v)) = inner ℂ (Xn n v) (Gn (Xn n v)) := by
          rw [← hRR]
          calc inner ℂ (R (Xn n v)) (R (Xn n v))
              = inner ℂ (Xn n v) ((ContinuousLinearMap.adjoint R) (R (Xn n v))) :=
                (ContinuousLinearMap.adjoint_inner_right R (Xn n v) (R (Xn n v))).symm
            _ = inner ℂ (Xn n v) ((R * R) (Xn n v)) := by rw [hReq]; rfl
        rw [h2]
      have hGv : (inner ℂ v (Gn v)).re = ‖w‖ ^ 2 := by
        rw [← hRR]
        have h2 : inner ℂ v ((R * R) v) = inner ℂ (R v) (R v) := by
          calc inner ℂ v ((R * R) v)
              = inner ℂ v ((ContinuousLinearMap.adjoint R) (R v)) := by rw [hReq]; rfl
            _ = inner ℂ (R v) (R v) := ContinuousLinearMap.adjoint_inner_right R v (R v)
        rw [h2, hRv]
        exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
      have hεv : ε * ‖v‖ ^ 2 ≤ (ε / m) * ‖w‖ ^ 2 := by
        have hv_le : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 / m := by
          rw [le_div_iff₀ hm, mul_comm]; exact hRinv_hi w
        have hε_nn : 0 ≤ ε := by positivity
        calc ε * ‖v‖ ^ 2 ≤ ε * (‖w‖ ^ 2 / m) := mul_le_mul_of_nonneg_left hv_le hε_nn
          _ = (ε / m) * ‖w‖ ^ 2 := by ring
      calc ‖Yn w‖ ^ 2 = (inner ℂ (Xn n v) (Gn (Xn n v))).re := hYn_sq
        _ ≤ (inner ℂ v (Gn v)).re + ε * ‖v‖ ^ 2 := hGn_contract v
        _ = ‖w‖ ^ 2 + ε * ‖v‖ ^ 2 := by rw [hGv]
        _ ≤ ‖w‖ ^ 2 + (ε / m) * ‖w‖ ^ 2 := by linarith
        _ = (1 + ε / m) * ‖w‖ ^ 2 := by ring
    have hnonneg : 0 ≤ 1 + ε / m := by positivity
    have hnorm_le : ‖Yn‖ ≤ Real.sqrt (1 + ε / m) := by
      apply ContinuousLinearMap.opNorm_le_bound Yn (Real.sqrt_nonneg _)
      intro w
      have h := hYn_vec w
      have hsq : ‖Yn w‖ ^ 2 ≤ (Real.sqrt (1 + ε / m) * ‖w‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnonneg]; exact h
      have hnn : 0 ≤ Real.sqrt (1 + ε / m) * ‖w‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg w)
      nlinarith [norm_nonneg (Yn w), hnn]
    calc ‖Yn‖ ^ 2 ≤ (Real.sqrt (1 + ε / m)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg Yn, Real.sqrt_nonneg (1 + ε / m)]) hnorm_le
      _ = 1 + ε / m := Real.sq_sqrt hnonneg
  -- Lower bound `‖Yn‖^2 ≥ 1 + (m / M) * tr_n((Xn - I)* (Xn - I))`
  have htr_Yn : normalizedTrace Yn = 1 := by
    calc normalizedTrace Yn = normalizedTrace ((R * Xn n) * Rinv) := rfl
      _ = normalizedTrace (Rinv * (R * Xn n)) := normalizedTrace_mul_comm _ _
      _ = normalizedTrace ((Rinv * R) * Xn n) := by rw [mul_assoc]
      _ = normalizedTrace (Xn n) := by rw [hRinvR, one_mul]
      _ = 1 := htr_one n
  have htr_diff : normalizedTrace (Yn - 1) = 0 := by
    rw [normalizedTrace_sub, htr_Yn, normalizedTrace_id, sub_self]
  have htr_adj_diff : normalizedTrace (ContinuousLinearMap.adjoint (Yn - 1)) = 0 := by
    -- `tr(A*) = conj (tr(A))`
    let b := stdOrthonormalBasis ℂ (E n)
    have htr_adj : ∀ T : E n →L[ℂ] E n,
        normalizedTrace (ContinuousLinearMap.adjoint T) = conj (normalizedTrace T) := by
      intro T
      rw [normalizedTrace, normalizedTrace, trace_eq_sum_inner b, trace_eq_sum_inner b, map_mul,
        map_sum]
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro i _
        rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
    rw [htr_adj, htr_diff, map_zero]
  have hpyth : (normalizedTrace (ContinuousLinearMap.adjoint Yn * Yn)).re =
      1 + (normalizedTrace (ContinuousLinearMap.adjoint (Yn - 1) * (Yn - 1))).re := by
    have hY_eq : Yn = 1 + (Yn - 1) := by abel
    have hprod : ContinuousLinearMap.adjoint Yn * Yn =
        1 + ContinuousLinearMap.adjoint (Yn - 1) + (Yn - 1) +
        ContinuousLinearMap.adjoint (Yn - 1) * (Yn - 1) := by
      conv_lhs => rw [hY_eq]
      rw [map_add, ContinuousLinearMap.adjoint_one]
      noncomm_ring
    rw [hprod, normalizedTrace_add, normalizedTrace_add, normalizedTrace_add,
      normalizedTrace_id, htr_adj_diff, htr_diff]
    simp
  have hsim_diff : Yn - 1 = R * (Xn n - 1) * Rinv := by
    dsimp only [Yn]
    rw [mul_sub, sub_mul, mul_one, mul_assoc, hRRinv]
  have hhs_lower : (m / M) * (normalizedTrace (ContinuousLinearMap.adjoint (Xn n - 1) * (Xn n - 1))).re ≤
      (normalizedTrace (ContinuousLinearMap.adjoint (Yn - 1) * (Yn - 1))).re := by
    have hstep1 : m * (normalizedTrace (ContinuousLinearMap.adjoint ((Xn n - 1) * Rinv) *
          ((Xn n - 1) * Rinv))).re ≤
        (normalizedTrace (ContinuousLinearMap.adjoint (Yn - 1) * (Yn - 1))).re := by
      have hrew : ContinuousLinearMap.adjoint (Yn - 1) * (Yn - 1) =
          ContinuousLinearMap.adjoint ((Xn n - 1) * Rinv) * Gn * ((Xn n - 1) * Rinv) := by
        have hadj_mul : ∀ A B : E n →L[ℂ] E n,
            ContinuousLinearMap.adjoint (A * B) =
            ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A := by
          intro A B
          rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
            ← ContinuousLinearMap.star_eq_adjoint, star_mul]
        rw [hsim_diff, mul_assoc R (Xn n - 1) Rinv, hadj_mul, hReq, ← hRR]
        simp only [mul_assoc]
      rw [hrew]
      exact normalizedTrace_mul_le ((Xn n - 1) * Rinv) Gn hGn_lo
    have hstep2 : (1 / M) * (normalizedTrace (ContinuousLinearMap.adjoint (Xn n - 1) * (Xn n - 1))).re ≤
        (normalizedTrace (ContinuousLinearMap.adjoint ((Xn n - 1) * Rinv) *
          ((Xn n - 1) * Rinv))).re := by
      have hadj_mul : ∀ A B : E n →L[ℂ] E n,
          ContinuousLinearMap.adjoint (A * B) =
          ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A := by
        intro A B
        rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
          ← ContinuousLinearMap.star_eq_adjoint, star_mul]
      have hcyc1 : normalizedTrace (ContinuousLinearMap.adjoint ((Xn n - 1) * Rinv) *
            ((Xn n - 1) * Rinv)) =
          normalizedTrace (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint (Xn n - 1)) *
            (Rinv * Rinv) * ContinuousLinearMap.adjoint (Xn n - 1)) := by
        rw [ContinuousLinearMap.adjoint_adjoint, hadj_mul, hRinveq]
        calc normalizedTrace ((Rinv * ContinuousLinearMap.adjoint (Xn n - 1)) * ((Xn n - 1) * Rinv))
            = normalizedTrace (((Xn n - 1) * Rinv) * (Rinv * ContinuousLinearMap.adjoint (Xn n - 1))) :=
              normalizedTrace_mul_comm _ _
          _ = normalizedTrace ((Xn n - 1) * (Rinv * Rinv) * ContinuousLinearMap.adjoint (Xn n - 1)) := by
              simp only [mul_assoc]
      have hcyc2 : normalizedTrace (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint (Xn n - 1)) *
            ContinuousLinearMap.adjoint (Xn n - 1)) =
          normalizedTrace (ContinuousLinearMap.adjoint (Xn n - 1) * (Xn n - 1)) := by
        rw [ContinuousLinearMap.adjoint_adjoint]
        exact normalizedTrace_mul_comm _ _
      rw [hcyc1, ← hcyc2]
      exact normalizedTrace_mul_le (ContinuousLinearMap.adjoint (Xn n - 1)) (Rinv * Rinv) hRinv_lo
    calc (m / M) * (normalizedTrace (ContinuousLinearMap.adjoint (Xn n - 1) * (Xn n - 1))).re
        = m * ((1 / M) * (normalizedTrace (ContinuousLinearMap.adjoint (Xn n - 1) * (Xn n - 1))).re) := by ring
      _ ≤ m * (normalizedTrace (ContinuousLinearMap.adjoint ((Xn n - 1) * Rinv) *
            ((Xn n - 1) * Rinv))).re := mul_le_mul_of_nonneg_left hstep2 (le_of_lt hm)
      _ ≤ (normalizedTrace (ContinuousLinearMap.adjoint (Yn - 1) * (Yn - 1))).re := hstep1
  have htr_le := normalizedTrace_le_norm_sq Yn
  have hc0_le : (m / M) * c₀ ≤
      (normalizedTrace (ContinuousLinearMap.adjoint (Yn - 1) * (Yn - 1))).re :=
    (mul_le_mul_of_nonneg_left hfaith_n (by positivity)).trans hhs_lower
  linarith

/-- **Proposition 9.2 (Contraction obstruction from trace-approximation data)**:
An operator `X` satisfying the trace-approximation hypotheses of `prop_homogeneous_metric_core`
cannot be made a contraction by any bounded similarity `S : H ≃L[ℂ] H`. -/
theorem prop_homogeneous_metric_contraction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ℕ → Submodule ℂ H)
    [∀ n, FiniteDimensional ℂ (E n)] [∀ n, Nontrivial (E n)]
    (X : H →L[ℂ] H)
    (XHat : ℕ → (H →L[ℂ] H))
    (Xn : ∀ n, E n →L[ℂ] E n)
    (hred : ∀ n (v : E n), XHat n v.1 = (Xn n v).1)
    (hconv : Tendsto XHat atTop (nhds X))
    (htr_one : ∀ n, normalizedTrace (Xn n) = 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfaithful : ∀ᶠ n in atTop,
      c₀ ≤ (normalizedTrace (ContinuousLinearMap.adjoint (Xn n - 1) * (Xn n - 1))).re) :
    ¬ ∃ (S : H ≃L[ℂ] H), ‖S.toContinuousLinearMap * X * S.symm.toContinuousLinearMap‖ ≤ 1 := by
  rintro ⟨S, hnorm⟩
  let Sc : H →L[ℂ] H := S.toContinuousLinearMap
  let G : H →L[ℂ] H := ContinuousLinearMap.adjoint Sc * Sc
  have hGsa : IsSelfAdjoint G := by
    rw [IsSelfAdjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
  have hG_inner : ∀ v : H, (inner ℂ v (G v)).re = ‖Sc v‖ ^ 2 := by
    intro v
    change (inner ℂ v ((ContinuousLinearMap.adjoint Sc) (Sc v))).re = ‖Sc v‖ ^ 2
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (Sc v)).symm
  have hSinv_pos : 0 < ‖S.symm.toContinuousLinearMap‖ := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E 0)
    have hv_ne : (v : H) ≠ 0 := fun h => hv (Subtype.ext h)
    have hne : S.symm.toContinuousLinearMap ≠ 0 := by
      intro h0
      have h1 : S.symm.toContinuousLinearMap (S v.1) = 0 := by rw [h0]; rfl
      have h2 : S.symm (S v.1) = 0 := h1
      rw [S.symm_apply_apply] at h2
      exact hv_ne h2
    exact norm_pos_iff.mpr hne
  let m : ℝ := (‖S.symm.toContinuousLinearMap‖ ^ 2)⁻¹
  let M : ℝ := ‖Sc‖ ^ 2
  have hm : 0 < m := by positivity
  refine prop_homogeneous_metric_core E X XHat Xn hred hconv htr_one hc₀ hfaithful
    ⟨G, m, M, hm, hGsa, ?_, ?_, ?_⟩
  · intro v
    rw [hG_inner]
    have h1 : ‖v‖ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖Sc v‖ := by
      have hv_eq : S.symm.toContinuousLinearMap (Sc v) = v := S.symm_apply_apply v
      calc ‖v‖ = ‖S.symm.toContinuousLinearMap (Sc v)‖ := by rw [hv_eq]
        _ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖Sc v‖ := S.symm.toContinuousLinearMap.le_opNorm _
    have hsq : ‖v‖ ^ 2 ≤ ‖S.symm.toContinuousLinearMap‖ ^ 2 * ‖Sc v‖ ^ 2 := by
      rw [← mul_pow]
      exact sq_le_sq' (by nlinarith [norm_nonneg v, norm_nonneg (S.symm.toContinuousLinearMap), norm_nonneg (Sc v)]) h1
    dsimp only [m]
    rw [inv_mul_le_iff₀ (sq_pos_of_pos hSinv_pos)]
    exact hsq
  · intro v
    rw [hG_inner]
    dsimp only [M]
    rw [← mul_pow]
    exact sq_le_sq' (by nlinarith [norm_nonneg (Sc v), norm_nonneg Sc, norm_nonneg v]) (Sc.le_opNorm v)
  · intro v
    rw [hG_inner, hG_inner]
    have h1 : Sc (X v) = (Sc * X * S.symm.toContinuousLinearMap) (Sc v) := by
      change Sc (X v) = Sc (X (S.symm (S v)))
      rw [S.symm_apply_apply]
    rw [h1]
    have hle : ‖(Sc * X * S.symm.toContinuousLinearMap) (Sc v)‖ ≤ ‖Sc v‖ := by
      calc ‖(Sc * X * S.symm.toContinuousLinearMap) (Sc v)‖
          ≤ ‖Sc * X * S.symm.toContinuousLinearMap‖ * ‖Sc v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖Sc v‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ = ‖Sc v‖ := one_mul _
    exact sq_le_sq' (by linarith [norm_nonneg ((Sc * X * S.symm.toContinuousLinearMap) (Sc v)), norm_nonneg (Sc v)]) hle

/-! ### Power Series Functional Calculus on Quasinilpotents & Faithful Homogeneous Trace -/

/-- Evaluate a power series `f(z) = ∑_{k=0}^∞ a_k z^k` on a bounded operator `T`. -/
def evalSeries {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a : ℕ → ℂ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑' k : ℕ, a k • T ^ k

lemma norm_pow_le_of_gelfandRadius_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Q : H →L[ℂ] H}
    (hQ : gelfandRadius Q = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖Q ^ k‖ ≤ C * ρ ^ k := by
  have htend : Tendsto (fun k : ℕ => ‖Q ^ k‖ ^ (k : ℝ)⁻¹) atTop (nhds 0) := by
    simpa [hQ] using tendsto_gelfandRadius Q
  have hev : ∀ᶠ k : ℕ in atTop, ‖Q ^ k‖ ^ (k : ℝ)⁻¹ < ρ :=
    htend.eventually (gt_mem_nhds hρ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let N := max N₀ 1
  let C : ℝ := 1 + ∑ k ∈ Finset.range N, ‖Q ^ k‖ / ρ ^ k
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖Q ^ k‖ / ρ ^ k :=
      Finset.sum_nonneg fun k _ => div_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)
    linarith
  refine ⟨C, hC_pos, fun k => ?_⟩
  by_cases hk : k < N
  · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr hk
    have hterm : ‖Q ^ k‖ / ρ ^ k ≤ ∑ j ∈ Finset.range N, ‖Q ^ j‖ / ρ ^ j :=
      Finset.single_le_sum (f := fun j => ‖Q ^ j‖ / ρ ^ j)
        (fun j _ => div_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)) hmem
    have hleC : ‖Q ^ k‖ / ρ ^ k ≤ C := by linarith
    exact (div_le_iff₀ (pow_pos hρ k)).mp hleC
  · have hk_ge : N₀ ≤ k := le_trans (le_max_left _ _) (not_lt.mp hk)
    have hk_pos : 0 < k := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)) (not_lt.mp hk)
    have hlt := hN₀ k hk_ge
    have hrpow : (‖Q ^ k‖ ^ (k : ℝ)⁻¹) ^ (k : ℝ) ≤ ρ ^ (k : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt.le (by positivity)
    rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk_pos.ne'),
      Real.rpow_one, Real.rpow_natCast] at hrpow
    have hC1 : 1 ≤ C := by
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖Q ^ j‖ / ρ ^ j :=
        Finset.sum_nonneg fun j _ => div_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)
      linarith
    calc ‖Q ^ k‖ ≤ 1 * ρ ^ k := by simpa using hrpow
      _ ≤ C * ρ ^ k := mul_le_mul_of_nonneg_right hC1 (pow_nonneg hρ.le _)

lemma norm_pow_le_of_step_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    {m : ℕ} (hm : 0 < m) {ρ B : ℝ} (hρ : 0 < ρ) (hB : 1 ≤ B)
    (hAm : ‖A ^ m‖ ≤ ρ ^ m) (hA : ‖A‖ ≤ B) :
    ∀ k : ℕ, ‖A ^ k‖ ≤ max 1 (B ^ m / min 1 (ρ ^ m)) * ρ ^ k := by
  intro k
  let M₀ : ℝ := max 1 (B ^ m / min 1 (ρ ^ m))
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  let q := k / m
  let j := k % m
  have hkj : k = m * q + j := (Nat.div_add_mod k m).symm
  have hj_lt : j < m := Nat.mod_lt k hm
  have hpow_q : ‖(A ^ m) ^ q‖ ≤ (ρ ^ m) ^ q := by
    cases q with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
    | succ q' =>
      calc ‖(A ^ m) ^ (q' + 1)‖ ≤ ‖A ^ m‖ ^ (q' + 1) := norm_pow_le' (A ^ m) (Nat.succ_pos q')
        _ ≤ (ρ ^ m) ^ (q' + 1) := pow_le_pow_left₀ (norm_nonneg _) hAm _
  have hpow_j : ‖A ^ j‖ ≤ B ^ m := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
    · rw [hj0, pow_zero]
      calc ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        _ ≤ B ^ m := one_le_pow₀ hB
    · calc ‖A ^ j‖ ≤ ‖A‖ ^ j := norm_pow_le' A hj_pos
        _ ≤ B ^ j := pow_le_pow_left₀ (norm_nonneg _) hA _
        _ ≤ B ^ m := pow_le_pow_right₀ hB hj_lt.le
  have hρj_ge : min 1 (ρ ^ m) ≤ ρ ^ j := by
    by_cases hρ1 : ρ ≤ 1
    · exact le_trans (min_le_right _ _) (pow_le_pow_of_le_one hρ.le hρ1 hj_lt.le)
    · push Not at hρ1
      exact le_trans (min_le_left _ _) (one_le_pow₀ hρ1.le)
  have hmin_pos : 0 < min 1 (ρ ^ m) := lt_min zero_lt_one (pow_pos hρ m)
  have hratio_le : B ^ m / ρ ^ j ≤ M₀ := by
    calc B ^ m / ρ ^ j ≤ B ^ m / min 1 (ρ ^ m) :=
          div_le_div_of_nonneg_left (pow_nonneg (by linarith) m) hmin_pos hρj_ge
      _ ≤ M₀ := le_max_right _ _
  have hmul : A ^ k = (A ^ m) ^ q * A ^ j := by
    rw [hkj, pow_add, pow_mul]
  calc ‖A ^ k‖ = ‖(A ^ m) ^ q * A ^ j‖ := by rw [hmul]
    _ ≤ ‖(A ^ m) ^ q‖ * ‖A ^ j‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (ρ ^ m) ^ q * B ^ m := mul_le_mul hpow_q hpow_j (norm_nonneg _) (pow_nonneg (pow_nonneg hρ.le m) q)
    _ = (B ^ m / ρ ^ j) * ρ ^ k := by
        rw [hkj, pow_add, pow_mul]
        field_simp [(pow_pos hρ j).ne']
    _ ≤ M₀ * ρ ^ k := mul_le_mul_of_nonneg_right hratio_le (pow_nonneg hρ.le k)

lemma uniform_pow_bound_of_tendsto_quasinilpotent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : ℕ → (H →L[ℂ] H)} {Q : H →L[ℂ] H}
    (hconv : Tendsto T atTop (nhds Q)) (hQ : gelfandRadius Q = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ k : ℕ, ‖(T n) ^ k‖ ≤ C * ρ ^ k := by
  have htend : Tendsto (fun k : ℕ => ‖Q ^ k‖ ^ (k : ℝ)⁻¹) atTop (nhds 0) := by
    simpa [hQ] using tendsto_gelfandRadius Q
  have hev : ∀ᶠ k : ℕ in atTop, ‖Q ^ k‖ ^ (k : ℝ)⁻¹ < ρ / 2 :=
    htend.eventually (gt_mem_nhds (half_pos hρ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let m := max N₀ 1
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hQm_lt : ‖Q ^ m‖ < ρ ^ m := by
    have hlt := hN₀ m (le_max_left _ _)
    have h1 : (‖Q ^ m‖ ^ (m : ℝ)⁻¹) ^ (m : ℝ) ≤ (ρ / 2) ^ (m : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt.le (by positivity)
    rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),
      Real.rpow_one, Real.rpow_natCast] at h1
    have h2 : (ρ / 2) ^ m < ρ ^ m := pow_lt_pow_left₀ (half_lt_self hρ) (half_pos hρ).le hm.ne'
    linarith
  have hTm_ev : ∀ᶠ n in atTop, ‖(T n) ^ m‖ ≤ ρ ^ m := by
    have ht : Tendsto (fun n => ‖(T n) ^ m‖) atTop (nhds ‖Q ^ m‖) :=
      ((continuous_pow m).continuousAt.tendsto.comp hconv).norm
    exact (ht.eventually (gt_mem_nhds hQm_lt)).mono fun _ h => h.le
  let B : ℝ := max (‖Q‖ + 1) 1
  have hB : 1 ≤ B := le_max_right _ _
  have hTn_ev : ∀ᶠ n in atTop, ‖T n‖ ≤ B := by
    have ht : Tendsto (fun n => ‖T n‖) atTop (nhds ‖Q‖) := hconv.norm
    have hlt : ‖Q‖ < B := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    exact (ht.eventually (gt_mem_nhds hlt)).mono fun _ h => h.le
  refine ⟨max 1 (B ^ m / min 1 (ρ ^ m)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [hTm_ev, hTn_ev] with n hTm hTn
  exact norm_pow_le_of_step_bound hm hρ hB hTm hTn

lemma summable_evalSeries_of_quasinilpotent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {a : ℕ → ℂ} {Q : H →L[ℂ] H}
    (hQ : gelfandRadius Q = 0) {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun k : ℕ => ‖a k‖ * r ^ k)) :
    Summable (fun k : ℕ => a k • Q ^ k) := by
  obtain ⟨C, _, hC⟩ := norm_pow_le_of_gelfandRadius_zero hQ hr
  refine Summable.of_norm_bounded (g := fun k => C * (‖a k‖ * r ^ k)) (hsum.mul_left C) ?_
  intro k
  rw [norm_smul]
  calc ‖a k‖ * ‖Q ^ k‖ ≤ ‖a k‖ * (C * r ^ k) := mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)
    _ = C * (‖a k‖ * r ^ k) := by ring

lemma tendsto_evalSeries_of_quasinilpotent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {a : ℕ → ℂ}
    {T : ℕ → (H →L[ℂ] H)} {Q : H →L[ℂ] H}
    (hconv : Tendsto T atTop (nhds Q)) (hQ : gelfandRadius Q = 0)
    {r : ℝ} (hr : 0 < r) (hsum : Summable (fun k : ℕ => ‖a k‖ * r ^ k)) :
    Tendsto (fun n => evalSeries a (T n)) atTop (nhds (evalSeries a Q)) := by
  obtain ⟨C, _, hC⟩ := uniform_pow_bound_of_tendsto_quasinilpotent hconv hQ hr
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => C * (‖a k‖ * r ^ k))
    (hsum.mul_left C) ?_ ?_
  · intro k
    exact tendsto_const_nhds.smul ((continuous_pow k).continuousAt.tendsto.comp hconv)
  · filter_upwards [hC] with n hn k
    rw [norm_smul]
    calc ‖a k‖ * ‖(T n) ^ k‖ ≤ ‖a k‖ * (C * r ^ k) :=
          mul_le_mul_of_nonneg_left (hn k) (norm_nonneg _)
      _ = C * (‖a k‖ * r ^ k) := by ring

lemma gelfandRadius_mul_comm_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Q G : H →L[ℂ] H}
    (hQ : gelfandRadius Q = 0) (hcomm : Commute Q G) :
    gelfandRadius (Q * G) = 0 := by
  have htend_lhs : Tendsto (fun m : ℕ => ‖(Q * G) ^ m‖ ^ (m : ℝ)⁻¹) atTop
      (nhds (gelfandRadius (Q * G))) := tendsto_gelfandRadius (Q * G)
  have htend_rhs : Tendsto (fun m : ℕ => ‖Q ^ m‖ ^ (m : ℝ)⁻¹ * ‖G‖) atTop (nhds (0 * ‖G‖)) := by
    have h := tendsto_gelfandRadius Q
    rw [hQ] at h
    exact h.mul tendsto_const_nhds
  rw [zero_mul] at htend_rhs
  have hineq : ∀ᶠ m : ℕ in atTop, ‖(Q * G) ^ m‖ ^ (m : ℝ)⁻¹ ≤ ‖Q ^ m‖ ^ (m : ℝ)⁻¹ * ‖G‖ := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hpow : ‖(Q * G) ^ m‖ ≤ ‖Q ^ m‖ * ‖G‖ ^ m := by
      rw [hcomm.mul_pow]
      calc ‖Q ^ m * G ^ m‖ ≤ ‖Q ^ m‖ * ‖G ^ m‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Q ^ m‖ * ‖G‖ ^ m :=
            mul_le_mul_of_nonneg_left (norm_pow_le' G hm) (norm_nonneg _)
    have h1 := Real.rpow_le_rpow (norm_nonneg _) hpow (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
    rw [Real.mul_rpow (norm_nonneg _) (pow_nonneg (norm_nonneg _) m),
      ← Real.rpow_natCast ‖G‖ m, ← Real.rpow_mul (norm_nonneg _),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at h1
    exact h1
  have hle := le_of_tendsto_of_tendsto htend_lhs htend_rhs hineq
  exact le_antisymm hle (gelfandRadius_nonneg _)

lemma gelfandRadius_smul_one_add_quasinilpotent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (c : ℂ) {N : H →L[ℂ] H} (hN : gelfandRadius N = 0) :
    gelfandRadius (c • (1 : H →L[ℂ] H) + N) = ‖c‖ := by
  by_cases hc : c = 0
  · subst hc; simp [hN]
  apply le_antisymm
  · -- Upper bound: for every ε > 0, gelfandRadius (c • 1 + N) ≤ ‖c‖ + ε.
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨C, hC_pos, hC⟩ := norm_pow_le_of_gelfandRadius_zero hN hε
    let C' := max C 1
    have hC'_ge1 : 1 ≤ C' := le_max_right _ _
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one hC'_ge1
    have hC' : ∀ j : ℕ, ‖N ^ j‖ ≤ C' * ε ^ j := fun j =>
      (hC j).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hε.le j))
    have hcomm : Commute (c • (1 : H →L[ℂ] H)) N := by
      simp [Commute, SemiconjBy]
    have hpow_le : ∀ m : ℕ, 1 ≤ m → ‖(c • (1 : H →L[ℂ] H) + N) ^ m‖ ≤ C' * (‖c‖ + ε) ^ m := by
      intro m _
      rw [hcomm.add_pow]
      calc ‖∑ j ∈ Finset.range (m + 1), (c • (1 : H →L[ℂ] H)) ^ j * N ^ (m - j) * (m.choose j : H →L[ℂ] H)‖
          ≤ ∑ j ∈ Finset.range (m + 1), ‖(c • (1 : H →L[ℂ] H)) ^ j * N ^ (m - j) * (m.choose j : H →L[ℂ] H)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (m + 1), ‖c‖ ^ j * (C' * ε ^ (m - j)) * (m.choose j : ℝ) := by
            apply Finset.sum_le_sum
            intro j _
            have h1 : (c • (1 : H →L[ℂ] H)) ^ j = c ^ j • (1 : H →L[ℂ] H) := by
              rw [smul_pow, one_pow]
            have hnat : (m.choose j : H →L[ℂ] H) = (m.choose j : ℂ) • (1 : H →L[ℂ] H) := by
              rw [← Algebra.algebraMap_eq_smul_one, map_natCast]
            have h2 : (c • (1 : H →L[ℂ] H)) ^ j * N ^ (m - j) * (m.choose j : H →L[ℂ] H) =
                (c ^ j * (m.choose j : ℂ)) • N ^ (m - j) := by
              rw [h1, hnat, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, mul_comm]
            rw [h2, norm_smul, norm_mul, norm_pow, Complex.norm_natCast]
            calc ‖c‖ ^ j * (m.choose j : ℝ) * ‖N ^ (m - j)‖
                ≤ ‖c‖ ^ j * (m.choose j : ℝ) * (C' * ε ^ (m - j)) :=
                  mul_le_mul_of_nonneg_left (hC' (m - j)) (by positivity)
              _ = ‖c‖ ^ j * (C' * ε ^ (m - j)) * (m.choose j : ℝ) := by ring
        _ = C' * ∑ j ∈ Finset.range (m + 1), ‖c‖ ^ j * ε ^ (m - j) * (m.choose j : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = C' * (‖c‖ + ε) ^ m := by rw [add_pow]
    have htend_lhs := tendsto_gelfandRadius (c • (1 : H →L[ℂ] H) + N)
    have hinv_zero : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have htend_C : Tendsto (fun m : ℕ => C' ^ (m : ℝ)⁻¹) atTop (nhds 1) := by
      have h := tendsto_const_nhds.rpow hinv_zero (Or.inl hC'_pos.ne')
      simpa only [Real.rpow_zero] using h
    have htend_rhs : Tendsto (fun m : ℕ => C' ^ (m : ℝ)⁻¹ * (‖c‖ + ε)) atTop (nhds (‖c‖ + ε)) := by
      simpa using htend_C.mul tendsto_const_nhds
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have h1 := Real.rpow_le_rpow (norm_nonneg _) (hpow_le m hm) (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
    rw [Real.mul_rpow hC'_pos.le (pow_nonneg (by positivity) m),
      ← Real.rpow_natCast (‖c‖ + ε) m, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at h1
    exact h1
  · -- Lower bound: `c ∈ σ(c • 1 + N)`, hence `‖c‖ ≤ gelfandRadius (c • 1 + N)`.
    have hc_mem : c ∈ spectrum ℂ (c • (1 : H →L[ℂ] H) + N) := by
      rw [spectrum.mem_iff]
      intro hunit
      have hrew : algebraMap ℂ (H →L[ℂ] H) c - (c • (1 : H →L[ℂ] H) + N) = -N := by
        rw [Algebra.algebraMap_eq_smul_one]; abel
      rw [hrew] at hunit
      have hNunit : IsUnit N := by simpa using hunit.neg
      obtain ⟨u, hu⟩ := hNunit
      have h1 : ∀ m : ℕ, 1 ≤ m → (1 : ℝ) ≤ ‖N ^ m‖ ^ (m : ℝ)⁻¹ * ‖(u⁻¹ : (H →L[ℂ] H)ˣ).val‖ := by
        intro m hm
        have hmul : (1 : H →L[ℂ] H) = N ^ m * (u⁻¹ : (H →L[ℂ] H)ˣ).val ^ m := by
          have hcomm_u : Commute u u⁻¹ := by
            change u * u⁻¹ = u⁻¹ * u; rw [mul_inv_cancel, inv_mul_cancel]
          rw [← hu, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
            ← hcomm_u.mul_pow, mul_inv_cancel, one_pow, Units.val_one]
        have hnorm1 : (1 : ℝ) ≤ ‖N ^ m‖ * ‖(u⁻¹ : (H →L[ℂ] H)ˣ).val‖ ^ m := by
          calc (1 : ℝ) = ‖(1 : H →L[ℂ] H)‖ := (ContinuousLinearMap.norm_id (𝕜 := ℂ) (E := H)).symm
            _ = ‖N ^ m * (u⁻¹ : (H →L[ℂ] H)ˣ).val ^ m‖ := by rw [hmul]
            _ ≤ ‖N ^ m‖ * ‖(u⁻¹ : (H →L[ℂ] H)ˣ).val ^ m‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖N ^ m‖ * ‖(u⁻¹ : (H →L[ℂ] H)ˣ).val‖ ^ m :=
                mul_le_mul_of_nonneg_left (norm_pow_le' _ hm) (norm_nonneg _)
        have hrpow := Real.rpow_le_rpow zero_le_one hnorm1 (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
        rw [Real.one_rpow, Real.mul_rpow (norm_nonneg _) (pow_nonneg (norm_nonneg _) m),
          ← Real.rpow_natCast _ m, ← Real.rpow_mul (norm_nonneg _),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at hrpow
        exact hrpow
      have htend_rhs : Tendsto (fun m : ℕ => ‖N ^ m‖ ^ (m : ℝ)⁻¹ * ‖(u⁻¹ : (H →L[ℂ] H)ˣ).val‖)
          atTop (nhds 0) := by
        have h := tendsto_gelfandRadius N
        rw [hN] at h
        simpa using h.mul tendsto_const_nhds
      have hle0 : (1 : ℝ) ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs
          (eventually_ge_atTop 1 |>.mono fun m hm => h1 m hm)
      linarith
    have hsr : (‖c‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (c • (1 : H →L[ℂ] H) + N) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k _ => (‖k‖₊ : ℝ≥0∞)) c hc_mem
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hsr
    have hcoe : (‖c‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖c‖ := by simp [ENNReal.ofReal]
    rw [hcoe] at hsr
    exact (ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg _)).mp hsr

lemma gelfandRadius_evalSeries_of_quasinilpotent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {a : ℕ → ℂ} {Q : H →L[ℂ] H} (hQ : gelfandRadius Q = 0)
    {r : ℝ} (hr : 0 < r) (hsum : Summable (fun k : ℕ => ‖a k‖ * r ^ k)) :
    gelfandRadius (evalSeries a Q) = ‖a 0‖ := by
  have hsumm : Summable (fun k : ℕ => a k • Q ^ k) :=
    summable_evalSeries_of_quasinilpotent hQ hr hsum
  have hsum_shift : Summable (fun k : ℕ => ‖a (k + 1)‖ * r ^ k) := by
    have h1 : Summable (fun k : ℕ => ‖a (k + 1)‖ * r ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr hsum
    have h2 : Summable (fun k : ℕ => r⁻¹ * (‖a (k + 1)‖ * r ^ (k + 1))) := h1.mul_left r⁻¹
    refine h2.congr fun k => ?_
    rw [pow_succ]; field_simp [hr.ne']
  have hsumm_G : Summable (fun k : ℕ => a (k + 1) • Q ^ k) :=
    summable_evalSeries_of_quasinilpotent hQ hr hsum_shift
  let G : H →L[ℂ] H := ∑' k : ℕ, a (k + 1) • Q ^ k
  have hsplit : evalSeries a Q = a 0 • (1 : H →L[ℂ] H) + Q * G := by
    rw [evalSeries, hsumm.tsum_eq_zero_add, pow_zero]
    congr 1
    have hmul : Q * G = ∑' k : ℕ, Q * (a (k + 1) • Q ^ k) := by
      exact (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) Q).map_tsum hsumm_G
    rw [hmul]
    congr 1; ext k
    rw [mul_smul_comm, ← pow_succ']
  have hcomm : Commute Q G := by
    change Q * G = G * Q
    have hL : Q * G = ∑' k : ℕ, Q * (a (k + 1) • Q ^ k) :=
      (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) Q).map_tsum hsumm_G
    have hR : G * Q = ∑' k : ℕ, (a (k + 1) • Q ^ k) * Q :=
      ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip Q).map_tsum hsumm_G
    rw [hL, hR]
    congr 1; ext k
    rw [mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]
  have hQG : gelfandRadius (Q * G) = 0 := gelfandRadius_mul_comm_eq_zero hQ hcomm
  rw [hsplit]
  exact gelfandRadius_smul_one_add_quasinilpotent (a 0) hQG

lemma gelfandRadius_sim {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : H ≃L[ℂ] H) (A : H →L[ℂ] H) :
    gelfandRadius (S.toContinuousLinearMap * A * S.symm.toContinuousLinearMap) =
      gelfandRadius A := by
  have hspec : spectrum ℂ (S.toContinuousLinearMap * A * S.symm.toContinuousLinearMap) =
      spectrum ℂ A := by
    let Sc := S.toContinuousLinearMap
    let Si := S.symm.toContinuousLinearMap
    have hScSi : Sc * Si = 1 := by ext x; exact S.apply_symm_apply x
    have hSiSc : Si * Sc = 1 := by ext x; exact S.symm_apply_apply x
    ext z
    simp only [spectrum.mem_iff]
    have heq : algebraMap ℂ (H →L[ℂ] H) z - Sc * A * Si =
        Sc * (algebraMap ℂ (H →L[ℂ] H) z - A) * Si := by
      rw [Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        mul_one, hScSi]
    rw [heq]
    have hiff : IsUnit (Sc * (algebraMap ℂ (H →L[ℂ] H) z - A) * Si) ↔
        IsUnit (algebraMap ℂ (H →L[ℂ] H) z - A) := by
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨⟨Si * (u : H →L[ℂ] H) * Sc, Si * (u⁻¹ : (H →L[ℂ] H)ˣ) * Sc, ?_, ?_⟩, ?_⟩
        · calc Si * u * Sc * (Si * u⁻¹ * Sc)
              = Si * u * (Sc * Si) * u⁻¹ * Sc := by simp only [mul_assoc]
            _ = Si * (u * u⁻¹) * Sc := by rw [hScSi, mul_one]; simp only [mul_assoc]
            _ = 1 := by rw [Units.mul_inv, mul_one, hSiSc]
        · calc Si * u⁻¹ * Sc * (Si * u * Sc)
              = Si * u⁻¹ * (Sc * Si) * u * Sc := by simp only [mul_assoc]
            _ = Si * (u⁻¹ * u) * Sc := by rw [hScSi, mul_one]; simp only [mul_assoc]
            _ = 1 := by rw [Units.inv_mul, mul_one, hSiSc]
        · dsimp
          rw [hu]
          calc Si * (Sc * (algebraMap ℂ (H →L[ℂ] H) z - A) * Si) * Sc
              = (Si * Sc) * (algebraMap ℂ (H →L[ℂ] H) z - A) * (Si * Sc) := by simp only [mul_assoc]
            _ = algebraMap ℂ (H →L[ℂ] H) z - A := by rw [hSiSc, one_mul, mul_one]
      · rintro ⟨u, hu⟩
        refine ⟨⟨Sc * (u : H →L[ℂ] H) * Si, Sc * (u⁻¹ : (H →L[ℂ] H)ˣ) * Si, ?_, ?_⟩, ?_⟩
        · calc Sc * u * Si * (Sc * u⁻¹ * Si)
              = Sc * u * (Si * Sc) * u⁻¹ * Si := by simp only [mul_assoc]
            _ = Sc * (u * u⁻¹) * Si := by rw [hSiSc, mul_one]; simp only [mul_assoc]
            _ = 1 := by rw [Units.mul_inv, mul_one, hScSi]
        · calc Sc * u⁻¹ * Si * (Sc * u * Si)
              = Sc * u⁻¹ * (Si * Sc) * u * Si := by simp only [mul_assoc]
            _ = Sc * (u⁻¹ * u) * Si := by rw [hSiSc, mul_one]; simp only [mul_assoc]
            _ = 1 := by rw [Units.inv_mul, mul_one, hScSi]
        · dsimp; rw [hu]
    rw [hiff]
  have hsr : spectralRadius ℂ (S.toContinuousLinearMap * A * S.symm.toContinuousLinearMap) =
      spectralRadius ℂ A := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]
  rw [spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius] at hsr
  exact (ENNReal.ofReal_eq_ofReal_iff (gelfandRadius_nonneg _) (gelfandRadius_nonneg _)).mp hsr

lemma normalizedTrace_nilpotent_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {t : E →L[ℂ] E} {d k : ℕ} (ht : t ^ d = 0) (hk : 1 ≤ k) :
    normalizedTrace (t ^ k) = 0 := by
  have hnilp : IsNilpotent (t ^ k).toLinearMap := by
    refine ⟨d, ?_⟩
    have hcoe : ((t ^ k).toLinearMap) ^ d = ((t ^ k) ^ d).toLinearMap := by
      clear ht; induction d with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ, pow_succ, ih]; rfl
    rw [hcoe, ← pow_mul, mul_comm, pow_mul, ht, zero_pow (by omega : k ≠ 0)]
    rfl
  have htr : LinearMap.trace ℂ E (t ^ k).toLinearMap = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hnilp).eq_zero
  rw [normalizedTrace, htr, mul_zero]

lemma evalSeries_eq_finset_sum_of_nilpotent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (a : ℕ → ℂ) {t : E →L[ℂ] E} {d : ℕ}
    (ht : t ^ d = 0) :
    evalSeries a t = ∑ k ∈ Finset.range d, a k • t ^ k := by
  rw [evalSeries]
  refine tsum_eq_sum fun k hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  have h0 : t ^ k = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, ht, zero_mul]
  rw [h0, smul_zero]

lemma normalizedTrace_evalSeries_of_nilpotent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (a : ℕ → ℂ) {t : E →L[ℂ] E} {d : ℕ} (ht : t ^ d = 0) :
    normalizedTrace (evalSeries a t) = a 0 := by
  have hd : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, pow_zero] at ht
    exact one_ne_zero ht
  rw [evalSeries_eq_finset_sum_of_nilpotent a ht]
  have hrange : Finset.range d = insert 0 ((Finset.range d).erase 0) :=
    (Finset.insert_erase (Finset.mem_range.mpr hd)).symm
  have hsum_tr : ∀ (s : Finset ℕ) (f : ℕ → (E →L[ℂ] E)),
      normalizedTrace (∑ k ∈ s, f k) = ∑ k ∈ s, normalizedTrace (f k) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [normalizedTrace]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, normalizedTrace_add, ih]
  rw [hsum_tr, hrange, Finset.sum_insert (Finset.notMem_erase 0 _)]
  have hrest : ∑ k ∈ (Finset.range d).erase 0, normalizedTrace (a k • t ^ k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hk)
    rw [normalizedTrace_smul, normalizedTrace_nilpotent_pow ht hk1, mul_zero]
  rw [hrest, add_zero, pow_zero, normalizedTrace_smul, normalizedTrace_id, mul_one]

/-- A tower of homogeneous matrix ampliations `amp n : B(E_n) → B(H)` with compatible
orthogonal block decompositions `E_m ≅ ⨁_{i : Fin (mult h)} E_n` for `n ≤ m`. -/
structure HomogeneousAmpliationTower (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Level subspaces `E_n ⊆ H`, finite-dimensional and nontrivial. -/
  E : ℕ → Submodule ℂ H
  instFin : ∀ n, FiniteDimensional ℂ (E n)
  instNontriv : ∀ n, Nontrivial (E n)
  /-- Homogeneous ampliation map `amp n : B(E_n) → B(H)` (`A ↦ A ⊗ I`). -/
  amp : ∀ n, (E n →L[ℂ] E n) → (H →L[ℂ] H)
  amp_add : ∀ n A B, amp n (A + B) = amp n A + amp n B
  amp_smul : ∀ n (c : ℂ) A, amp n (c • A) = c • amp n A
  amp_mul : ∀ n A B, amp n (A * B) = amp n A * amp n B
  amp_one : ∀ n, amp n 1 = 1
  amp_norm : ∀ n A, ‖amp n A‖ = ‖A‖
  /-- `E_n` reduces `amp n A` to `A`. -/
  amp_reduces : ∀ n A (v : E n), amp n A v.1 = (A v).1
  /-- Multiplicity `k_{n,m} ≥ 1` and isometric block embeddings `V_{n,m,i} : E_n →ₗᵢ E_m`
  for `n ≤ m`, partitioning `E_m` into `k_{n,m}` orthogonal copies of `E_n`. -/
  mult : ∀ {n m : ℕ}, n ≤ m → ℕ
  mult_pos : ∀ {n m : ℕ} (h : n ≤ m), 0 < mult h
  blockEmb : ∀ {n m : ℕ} (h : n ≤ m), Fin (mult h) → (E n →ₗᵢ[ℂ] E m)
  blockEmb_orth : ∀ {n m : ℕ} (h : n ≤ m) {i j : Fin (mult h)}, i ≠ j →
    ∀ (x y : E n), inner ℂ (blockEmb h i x) (blockEmb h j y) = 0
  blockEmb_complete : ∀ {n m : ℕ} (h : n ≤ m) (w : E m),
    ∑ i : Fin (mult h),
      blockEmb h i ((ContinuousLinearMap.adjoint (blockEmb h i).toContinuousLinearMap) w) = w
  /-- Compatibility: amplifying `A ∈ B(E_n)` directly to `H` agrees with first amplifying
  `A` diagonally across the `k_{n,m}` blocks in `E_m` and then amplifying to `H`. -/
  amp_compat : ∀ {n m : ℕ} (h : n ≤ m) (A : E n →L[ℂ] E n),
    amp n A = amp m (∑ i : Fin (mult h),
      (blockEmb h i).toContinuousLinearMap.comp
        (A.comp (ContinuousLinearMap.adjoint (blockEmb h i).toContinuousLinearMap)))

attribute [instance] HomogeneousAmpliationTower.instFin HomogeneousAmpliationTower.instNontriv

namespace HomogeneousAmpliationTower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : HomogeneousAmpliationTower H)

lemma amp_sub (n : ℕ) (A B : T.E n →L[ℂ] T.E n) :
    T.amp n (A - B) = T.amp n A - T.amp n B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B, T.amp_add, T.amp_smul, neg_one_smul, ← sub_eq_add_neg]

lemma amp_zero (n : ℕ) : T.amp n 0 = 0 :=
  norm_eq_zero.mp (by rw [T.amp_norm, ContinuousLinearMap.opNorm_zero])

lemma amp_pow (n : ℕ) (A : T.E n →L[ℂ] T.E n) (k : ℕ) :
    T.amp n (A ^ k) = (T.amp n A) ^ k := by
  induction k with
  | zero => exact T.amp_one n
  | succ m ih => rw [pow_succ, pow_succ, T.amp_mul, ih]

lemma amp_finset_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → (T.E n →L[ℂ] T.E n)) :
    T.amp n (∑ i ∈ s, f i) = ∑ i ∈ s, T.amp n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T.amp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, T.amp_add, ih]

/-- Diagonal block embedding `j_{n,m}(A) = ∑_i V_i A V_i^* : B(E_n) → B(E_m)`. -/
def diagEmb {n m : ℕ} (h : n ≤ m) (A : T.E n →L[ℂ] T.E n) : T.E m →L[ℂ] T.E m :=
  ∑ i : Fin (T.mult h),
    (T.blockEmb h i).toContinuousLinearMap.comp
      (A.comp (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap))

/-- Partial normalized trace (conditional expectation) `Φ_{n,m} : B(E_m) → B(E_n)`:
`Φ_{n,m}(B) = (1 / k_{n,m}) ∑_i V_i^* B V_i`. -/
def partialTrace {n m : ℕ} (h : n ≤ m) (B : T.E m →L[ℂ] T.E m) : T.E n →L[ℂ] T.E n :=
  ((T.mult h : ℂ)⁻¹) • ∑ i : Fin (T.mult h),
    (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap).comp
      (B.comp (T.blockEmb h i).toContinuousLinearMap)

lemma blockEmb_adj_comp {n m : ℕ} (h : n ≤ m) (i j : Fin (T.mult h)) :
    (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap).comp
      (T.blockEmb h j).toContinuousLinearMap = if i = j then 1 else 0 := by
  ext x
  apply Subtype.ext_iff.mp
  apply ext_inner_left ℂ
  intro y
  change inner ℂ y ((ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap)
    (T.blockEmb h j x)) = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    exact (T.blockEmb h i).inner_map_map y x
  · simp only [hij, ite_false, zero_apply, inner_zero_right]
    exact T.blockEmb_orth h hij y x

lemma partialTrace_diagEmb {n m : ℕ} (h : n ≤ m) (A : T.E n →L[ℂ] T.E n) :
    T.partialTrace h (T.diagEmb h A) = A := by
  have hk_ne : (T.mult h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (T.mult_pos h).ne'
  ext x
  apply Subtype.ext_iff.mp
  simp only [partialTrace, diagEmb, smul_apply, FunLike.coe_sum, Finset.sum_apply, comp_apply]
  have hterm : ∀ i : Fin (T.mult h),
      (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap)
        (∑ j : Fin (T.mult h),
          T.blockEmb h j (A ((ContinuousLinearMap.adjoint (T.blockEmb h j).toContinuousLinearMap)
            (T.blockEmb h i x)))) = A x := by
    intro i
    rw [map_sum, Finset.sum_eq_single i]
    · have h1 : (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap)
          (T.blockEmb h i x) = x := by
        have h' := congrArg (fun f => f x) (T.blockEmb_adj_comp h i i)
        simpa only [comp_apply, ite_true, one_apply_eq_self,
          LinearIsometry.coe_toContinuousLinearMap] using h'
      have h2 : (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap)
          (T.blockEmb h i (A x)) = A x := by
        have h' := congrArg (fun f => f (A x)) (T.blockEmb_adj_comp h i i)
        simpa only [comp_apply, ite_true, one_apply_eq_self,
          LinearIsometry.coe_toContinuousLinearMap] using h'
      rw [h1, h2]
    · intro j _ hji
      have h0 : (ContinuousLinearMap.adjoint (T.blockEmb h j).toContinuousLinearMap)
          (T.blockEmb h i x) = 0 := by
        have h' := congrArg (fun f => f x) (T.blockEmb_adj_comp h j i)
        simpa only [comp_apply, hji, ite_false, zero_apply,
          LinearIsometry.coe_toContinuousLinearMap] using h'
      rw [h0, map_zero, map_zero, map_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_eq : ∑ i : Fin (T.mult h),
      (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap)
        (∑ j : Fin (T.mult h),
          (T.blockEmb h j).toContinuousLinearMap
            (A ((ContinuousLinearMap.adjoint (T.blockEmb h j).toContinuousLinearMap)
              ((T.blockEmb h i).toContinuousLinearMap x)))) =
      (T.mult h : ℂ) • A x := by
    have h1 : ∀ i : Fin (T.mult h),
        (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap)
          (∑ j : Fin (T.mult h),
            (T.blockEmb h j).toContinuousLinearMap
              (A ((ContinuousLinearMap.adjoint (T.blockEmb h j).toContinuousLinearMap)
                ((T.blockEmb h i).toContinuousLinearMap x)))) = A x := fun i => hterm i
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [hsum_eq, smul_smul, inv_mul_cancel₀ hk_ne, one_smul]

lemma partialTrace_sub {n m : ℕ} (h : n ≤ m) (B₁ B₂ : T.E m →L[ℂ] T.E m) :
    T.partialTrace h (B₁ - B₂) = T.partialTrace h B₁ - T.partialTrace h B₂ := by
  ext x
  simp [partialTrace, Finset.sum_sub_distrib, smul_sub]

lemma norm_partialTrace_le {n m : ℕ} (h : n ≤ m) (B : T.E m →L[ℂ] T.E m) :
    ‖T.partialTrace h B‖ ≤ ‖B‖ := by
  have hk_pos : (0 : ℝ) < (T.mult h : ℝ) := by exact_mod_cast T.mult_pos h
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
  intro x
  simp only [partialTrace, smul_apply, FunLike.coe_sum, Finset.sum_apply, comp_apply]
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc (T.mult h : ℝ)⁻¹ * ‖∑ i : Fin (T.mult h),
        (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap)
          (B (T.blockEmb h i x))‖
      ≤ (T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h),
          ‖(ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap)
            (B (T.blockEmb h i x))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (T.mult h : ℝ)⁻¹ * ∑ _i : Fin (T.mult h), (‖B‖ * ‖x‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro i _
        have hVi_adj : ‖ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap‖ ≤ 1 := by
          rw [ContinuousLinearMap.adjoint.norm_map]
          apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
          intro v; simp
        calc ‖(ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap)
                (B (T.blockEmb h i x))‖
            ≤ ‖ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap‖ *
                ‖B (T.blockEmb h i x)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (‖B‖ * ‖T.blockEmb h i x‖) :=
              mul_le_mul hVi_adj (B.le_opNorm _) (norm_nonneg _) zero_le_one
          _ = ‖B‖ * ‖x‖ := by rw [one_mul, (T.blockEmb h i).norm_map]
    _ = ‖B‖ * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hk_pos.ne']

lemma trace_partialTrace_eq {n m : ℕ} (h : n ≤ m) (B : T.E m →L[ℂ] T.E m) :
    LinearMap.trace ℂ (T.E n) (T.partialTrace h B).toLinearMap =
      ((T.mult h : ℂ)⁻¹) * LinearMap.trace ℂ (T.E m) B.toLinearMap := by
  have hsum_tr : ∀ (s : Finset (Fin (T.mult h))) (f : Fin (T.mult h) → (T.E n →L[ℂ] T.E n)),
      LinearMap.trace ℂ (T.E n) (∑ i ∈ s, f i).toLinearMap =
        ∑ i ∈ s, LinearMap.trace ℂ (T.E n) (f i).toLinearMap := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change LinearMap.trace ℂ (T.E n) ((f a).toLinearMap + (∑ i ∈ s, f i).toLinearMap) = _
      rw [map_add, ih]
  change LinearMap.trace ℂ (T.E n)
      (((T.mult h : ℂ)⁻¹) • (∑ i : Fin (T.mult h),
        (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap).comp
          (B.comp (T.blockEmb h i).toContinuousLinearMap)).toLinearMap) = _
  rw [map_smul, smul_eq_mul, hsum_tr]
  congr 1
  have hcyc : ∀ i : Fin (T.mult h),
      LinearMap.trace ℂ (T.E n)
        ((ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap).comp
          (B.comp (T.blockEmb h i).toContinuousLinearMap)).toLinearMap =
      LinearMap.trace ℂ (T.E m)
        (B.comp ((T.blockEmb h i).toContinuousLinearMap.comp
          (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap))).toLinearMap := by
    intro i
    have h1 := LinearMap.trace_comp_comm'
      (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap).toLinearMap
      (B.comp (T.blockEmb h i).toContinuousLinearMap).toLinearMap
    have h2 : (B.comp (T.blockEmb h i).toContinuousLinearMap).toLinearMap.comp
        (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap).toLinearMap =
        (B.comp ((T.blockEmb h i).toContinuousLinearMap.comp
          (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap))).toLinearMap := by
      ext w; rfl
    rw [← h2]
    exact h1.symm
  simp_rw [hcyc]
  have hsum_m : ∑ i : Fin (T.mult h),
      LinearMap.trace ℂ (T.E m)
        (B.comp ((T.blockEmb h i).toContinuousLinearMap.comp
          (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap))).toLinearMap =
      LinearMap.trace ℂ (T.E m)
        (∑ i : Fin (T.mult h),
          (B.comp ((T.blockEmb h i).toContinuousLinearMap.comp
            (ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap))).toLinearMap) := by
    rw [map_sum]
  rw [hsum_m]
  congr 1
  ext w
  apply Subtype.ext_iff.mp
  simp only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe, comp_apply]
  rw [← map_sum]
  congr 1
  exact T.blockEmb_complete h w

lemma finrank_eq_mult_mul {n m : ℕ} (h : n ≤ m) :
    Module.finrank ℂ (T.E m) = T.mult h * Module.finrank ℂ (T.E n) := by
  have h1 := T.trace_partialTrace_eq h (1 : T.E m →L[ℂ] T.E m)
  have hpt1 : T.partialTrace h (1 : T.E m →L[ℂ] T.E m) = 1 := by
    have hdiag1 : T.diagEmb h (1 : T.E n →L[ℂ] T.E n) = 1 := by
      ext w
      apply Subtype.ext_iff.mp
      simp only [diagEmb, FunLike.coe_sum, Finset.sum_apply, comp_apply]
      exact T.blockEmb_complete h w
    rw [← hdiag1]
    exact T.partialTrace_diagEmb h 1
  rw [hpt1] at h1
  have htr_n : LinearMap.trace ℂ (T.E n) (1 : T.E n →L[ℂ] T.E n).toLinearMap =
      (Module.finrank ℂ (T.E n) : ℂ) := LinearMap.trace_id ℂ (T.E n)
  have htr_m : LinearMap.trace ℂ (T.E m) (1 : T.E m →L[ℂ] T.E m).toLinearMap =
      (Module.finrank ℂ (T.E m) : ℂ) := LinearMap.trace_id ℂ (T.E m)
  rw [htr_n, htr_m] at h1
  have hk_ne : (T.mult h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (T.mult_pos h).ne'
  have hC : (Module.finrank ℂ (T.E m) : ℂ) = (T.mult h : ℂ) * (Module.finrank ℂ (T.E n) : ℂ) := by
    have h2 : (T.mult h : ℂ) * (Module.finrank ℂ (T.E n) : ℂ) =
        (T.mult h : ℂ) * (((T.mult h : ℂ)⁻¹) * (Module.finrank ℂ (T.E m) : ℂ)) :=
      congrArg ((T.mult h : ℂ) * ·) h1
    rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul] at h2
    exact h2.symm
  exact_mod_cast hC

lemma normalizedTrace_partialTrace {n m : ℕ} (h : n ≤ m) (B : T.E m →L[ℂ] T.E m) :
    normalizedTrace (T.partialTrace h B) = normalizedTrace B := by
  rw [normalizedTrace, normalizedTrace, T.trace_partialTrace_eq h B, T.finrank_eq_mult_mul h]
  push_cast
  rw [mul_inv]
  ring

lemma norm_partialTrace_sq_le_finrank_mul_normalizedTrace {n m : ℕ} (h : n ≤ m)
    (B : T.E m →L[ℂ] T.E m) :
    ‖T.partialTrace h B‖ ^ 2 ≤
      (Module.finrank ℂ (T.E n) : ℝ) *
        (normalizedTrace (ContinuousLinearMap.adjoint B * B)).re := by
  let b := stdOrthonormalBasis ℂ (T.E n)
  have hdn_pos : (0 : ℝ) < (Module.finrank ℂ (T.E n) : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℂ) (M := T.E n)
  have hk_pos : (0 : ℝ) < (T.mult h : ℝ) := by exact_mod_cast T.mult_pos h
  have htr_eq : (Module.finrank ℂ (T.E n) : ℝ) *
      (normalizedTrace (ContinuousLinearMap.adjoint B * B)).re =
      (T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h),
        ∑ j : Fin (Module.finrank ℂ (T.E n)), ‖B (T.blockEmb h i (b j))‖ ^ 2 := by
    rw [← T.normalizedTrace_partialTrace h (ContinuousLinearMap.adjoint B * B)]
    rw [normalizedTrace, trace_eq_sum_inner b]
    have hinv_re : ((Module.finrank ℂ (T.E n) : ℂ)⁻¹) =
        (((Module.finrank ℂ (T.E n) : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hinv_re, Complex.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hdn_pos.ne', one_mul]
    rw [Complex.re_sum]
    have hinner : ∀ j : Fin (Module.finrank ℂ (T.E n)),
        (inner ℂ (b j) (T.partialTrace h (ContinuousLinearMap.adjoint B * B) (b j))).re =
        (T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h), ‖B (T.blockEmb h i (b j))‖ ^ 2 := by
      intro j
      simp only [partialTrace, smul_apply, FunLike.coe_sum, Finset.sum_apply,
        comp_apply, inner_smul_right, inner_sum]
      have hk_inv : ((T.mult h : ℂ)⁻¹) = (((T.mult h : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      rw [hk_inv, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [ContinuousLinearMap.adjoint_inner_right]
      change (inner ℂ (T.blockEmb h i (b j))
          ((ContinuousLinearMap.adjoint B) (B (T.blockEmb h i (b j))))).re = _
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (B (T.blockEmb h i (b j)))).symm
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [htr_eq]
  have hRHS_nn : 0 ≤ (T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h),
      ∑ j : Fin (Module.finrank ℂ (T.E n)), ‖B (T.blockEmb h i (b j))‖ ^ 2 := by
    positivity
  have hvec : ∀ v : T.E n,
      ‖T.partialTrace h B v‖ ^ 2 ≤
        ((T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h),
          ∑ j : Fin (Module.finrank ℂ (T.E n)), ‖B (T.blockEmb h i (b j))‖ ^ 2) * ‖v‖ ^ 2 := by
    intro v
    have h1 : ‖T.partialTrace h B v‖ ≤
        (T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h), ‖B (T.blockEmb h i v)‖ := by
      simp only [partialTrace, smul_apply, FunLike.coe_sum, Finset.sum_apply,
        comp_apply]
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hVi_adj : ‖ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap‖ ≤ 1 := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro x; simp
      calc ‖(ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap)
              (B (T.blockEmb h i v))‖
          ≤ ‖ContinuousLinearMap.adjoint (T.blockEmb h i).toContinuousLinearMap‖ *
              ‖B (T.blockEmb h i v)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖B (T.blockEmb h i v)‖ :=
            mul_le_mul_of_nonneg_right hVi_adj (norm_nonneg _)
        _ = ‖B (T.blockEmb h i v)‖ := one_mul _
    have hsq1 : ‖T.partialTrace h B v‖ ^ 2 ≤
        (T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h), ‖B (T.blockEmb h i v)‖ ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (T.mult h))))
        (f := fun i => ‖B (T.blockEmb h i v)‖)
      simp only [Finset.card_univ, Fintype.card_fin] at hcs
      have h2 : ‖T.partialTrace h B v‖ ^ 2 ≤
          ((T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h), ‖B (T.blockEmb h i v)‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (T.partialTrace h B v),
          show 0 ≤ (T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h), ‖B (T.blockEmb h i v)‖ by positivity]) h1
      calc ‖T.partialTrace h B v‖ ^ 2
          ≤ ((T.mult h : ℝ)⁻¹) ^ 2 * (∑ i : Fin (T.mult h), ‖B (T.blockEmb h i v)‖) ^ 2 := by
            simpa [mul_pow] using h2
        _ ≤ ((T.mult h : ℝ)⁻¹) ^ 2 *
              ((T.mult h : ℝ) * ∑ i : Fin (T.mult h), ‖B (T.blockEmb h i v)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h), ‖B (T.blockEmb h i v)‖ ^ 2 := by
            field_simp [hk_pos.ne']
    have hbi_cs : ∀ i : Fin (T.mult h),
        ‖B (T.blockEmb h i v)‖ ^ 2 ≤
          (∑ j : Fin (Module.finrank ℂ (T.E n)), ‖B (T.blockEmb h i (b j))‖ ^ 2) * ‖v‖ ^ 2 := by
      intro i
      have hv_repr : v = ∑ j : Fin (Module.finrank ℂ (T.E n)), (b.repr v j) • b j :=
        (b.sum_repr v).symm
      have hnorm_v : ∑ j : Fin (Module.finrank ℂ (T.E n)), ‖b.repr v j‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
      have htri : ‖B (T.blockEmb h i v)‖ ≤
          ∑ j : Fin (Module.finrank ℂ (T.E n)), ‖b.repr v j‖ * ‖B (T.blockEmb h i (b j))‖ := by
        conv_lhs => rw [hv_repr]
        simp only [map_sum, map_smul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul]
      have hsum_nn : 0 ≤ ∑ j : Fin (Module.finrank ℂ (T.E n)),
          ‖b.repr v j‖ * ‖B (T.blockEmb h i (b j))‖ := by positivity
      have hsq_tri : ‖B (T.blockEmb h i v)‖ ^ 2 ≤
          (∑ j : Fin (Module.finrank ℂ (T.E n)), ‖b.repr v j‖ * ‖B (T.blockEmb h i (b j))‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (B (T.blockEmb h i v)), hsum_nn]) htri
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq
        (s := (Finset.univ : Finset (Fin (Module.finrank ℂ (T.E n)))))
        (f := fun j => ‖b.repr v j‖)
        (g := fun j => ‖B (T.blockEmb h i (b j))‖)
      calc ‖B (T.blockEmb h i v)‖ ^ 2
          ≤ (∑ j, ‖b.repr v j‖ ^ 2) * (∑ j, ‖B (T.blockEmb h i (b j))‖ ^ 2) := hsq_tri.trans hcs
        _ = (∑ j, ‖B (T.blockEmb h i (b j))‖ ^ 2) * ‖v‖ ^ 2 := by rw [hnorm_v, mul_comm]
    calc ‖T.partialTrace h B v‖ ^ 2
        ≤ (T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h),
            ((∑ j, ‖B (T.blockEmb h i (b j))‖ ^ 2) * ‖v‖ ^ 2) :=
          hsq1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hbi_cs i) (by positivity))
      _ = ((T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h),
            ∑ j, ‖B (T.blockEmb h i (b j))‖ ^ 2) * ‖v‖ ^ 2 := by
          rw [← Finset.sum_mul, mul_assoc]
  have hop : ‖T.partialTrace h B‖ ≤ Real.sqrt ((T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h),
      ∑ j : Fin (Module.finrank ℂ (T.E n)), ‖B (T.blockEmb h i (b j))‖ ^ 2) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    have hsq : ‖T.partialTrace h B v‖ ^ 2 ≤
        (Real.sqrt ((T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h),
          ∑ j : Fin (Module.finrank ℂ (T.E n)), ‖B (T.blockEmb h i (b j))‖ ^ 2) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hRHS_nn]
      exact hvec v
    nlinarith [norm_nonneg (T.partialTrace h B v),
      mul_nonneg (Real.sqrt_nonneg ((T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h),
        ∑ j : Fin (Module.finrank ℂ (T.E n)), ‖B (T.blockEmb h i (b j))‖ ^ 2)) (norm_nonneg v)]
  calc ‖T.partialTrace h B‖ ^ 2
      ≤ (Real.sqrt ((T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h),
          ∑ j : Fin (Module.finrank ℂ (T.E n)), ‖B (T.blockEmb h i (b j))‖ ^ 2)) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (T.partialTrace h B), Real.sqrt_nonneg ((T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h),
          ∑ j : Fin (Module.finrank ℂ (T.E n)), ‖B (T.blockEmb h i (b j))‖ ^ 2)]) hop
    _ = (T.mult h : ℝ)⁻¹ * ∑ i : Fin (T.mult h),
          ∑ j : Fin (Module.finrank ℂ (T.E n)), ‖B (T.blockEmb h i (b j))‖ ^ 2 :=
        Real.sq_sqrt hRHS_nn

/-- **Faithfulness of the limit trace on the homogeneous ampliation algebra**:
If `amp m (Y_m) → Y` in norm with `Y ≠ 0`, then `tr_m(Y_m^* Y_m)` is eventually bounded below
by a strictly positive constant `c₀ > 0`. -/
theorem homogeneous_trace_faithful {Y : H →L[ℂ] H} (hY : Y ≠ 0)
    (Yn : ∀ n, T.E n →L[ℂ] T.E n)
    (hconv : Tendsto (fun n => T.amp n (Yn n)) atTop (nhds Y)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ m in atTop,
      c₀ ≤ (normalizedTrace (ContinuousLinearMap.adjoint (Yn m) * Yn m)).re := by
  have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  have hev : ∀ᶠ m in atTop, ‖T.amp m (Yn m) - Y‖ < ‖Y‖ / 4 := by
    have ht : Tendsto (fun m => ‖T.amp m (Yn m) - Y‖) atTop (nhds 0) := by
      simpa using (hconv.sub (tendsto_const_nhds (x := Y))).norm
    exact ht.eventually (gt_mem_nhds (by positivity))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hYN_norm : 3 * ‖Y‖ / 4 < ‖Yn N‖ := by
    have h1 : ‖Y‖ - ‖T.amp N (Yn N)‖ ≤ ‖T.amp N (Yn N) - Y‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le Y (T.amp N (Yn N))
    rw [T.amp_norm N (Yn N)] at h1
    linarith [hN N le_rfl]
  have hdn_pos : (0 : ℝ) < (Module.finrank ℂ (T.E N) : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℂ) (M := T.E N)
  let c₀ : ℝ := (‖Y‖ / 4) ^ 2 / (Module.finrank ℂ (T.E N) : ℝ)
  refine ⟨c₀, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm
  have hdiff : ‖Yn m - T.diagEmb hm (Yn N)‖ < ‖Y‖ / 2 := by
    have hamp_eq : T.amp m (Yn m - T.diagEmb hm (Yn N)) = T.amp m (Yn m) - T.amp N (Yn N) := by
      rw [T.amp_sub, HomogeneousAmpliationTower.diagEmb, ← T.amp_compat hm (Yn N)]
    rw [← T.amp_norm m (Yn m - T.diagEmb hm (Yn N)), hamp_eq]
    calc ‖T.amp m (Yn m) - T.amp N (Yn N)‖
        = ‖(T.amp m (Yn m) - Y) - (T.amp N (Yn N) - Y)‖ := by congr 1; abel
      _ ≤ ‖T.amp m (Yn m) - Y‖ + ‖T.amp N (Yn N) - Y‖ := norm_sub_le _ _
      _ < ‖Y‖ / 4 + ‖Y‖ / 4 := add_lt_add (hN m hm) (hN N le_rfl)
      _ = ‖Y‖ / 2 := by ring
  have hpt_close : ‖T.partialTrace hm (Yn m) - Yn N‖ < ‖Y‖ / 2 := by
    have heq : T.partialTrace hm (Yn m) - Yn N = T.partialTrace hm (Yn m - T.diagEmb hm (Yn N)) := by
      rw [T.partialTrace_sub, T.partialTrace_diagEmb]
    rw [heq]
    exact lt_of_le_of_lt (T.norm_partialTrace_le hm _) hdiff
  have hpt_lo : ‖Y‖ / 4 ≤ ‖T.partialTrace hm (Yn m)‖ := by
    have h1 : ‖Yn N‖ - ‖T.partialTrace hm (Yn m)‖ ≤ ‖T.partialTrace hm (Yn m) - Yn N‖ := by
      rw [norm_sub_rev (T.partialTrace hm (Yn m)) (Yn N)]
      exact norm_sub_norm_le (Yn N) (T.partialTrace hm (Yn m))
    linarith
  have hsq_lo : (‖Y‖ / 4) ^ 2 ≤ ‖T.partialTrace hm (Yn m)‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (T.partialTrace hm (Yn m))]) hpt_lo
  have hbound := T.norm_partialTrace_sq_le_finrank_mul_normalizedTrace hm (Yn m)
  dsimp only [c₀]
  rw [div_le_iff₀ hdn_pos, mul_comm]
  exact hsq_lo.trans hbound

end HomogeneousAmpliationTower

/-- **Proposition 9.2 (Full normaloid similarity obstruction)**:
Given a homogeneous ampliation tower `T`, a sequence of finite-dimensional nilpotents `t_n`
whose homogeneous ampliations converge in norm to a quasinilpotent limit `Q` (as ensured by
Proposition 9.1), and any function `f(z) = ∑_{k=0}^∞ a_k z^k` holomorphic near `0` (positive
radius of convergence) such that `f(Q)` is nonscalar, NO bounded similarity `S : H ≃L[ℂ] H`
makes `f(Q)` normaloid (`‖S f(Q) S⁻¹‖ = r(S f(Q) S⁻¹)`). -/
theorem prop_homogeneous_metric
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : HomogeneousAmpliationTower H)
    (t : ∀ n, T.E n →L[ℂ] T.E n)
    (ht_nilp : ∀ n, ∃ d : ℕ, (t n) ^ d = 0)
    (Q : H →L[ℂ] H)
    (hQ_quasi : gelfandRadius Q = 0)
    (hconv : Tendsto (fun n => T.amp n (t n)) atTop (nhds Q))
    (a : ℕ → ℂ)
    (hholo : ∃ r : ℝ, 0 < r ∧ Summable (fun k : ℕ => ‖a k‖ * r ^ k))
    (hnonscalar : ∀ c : ℂ, evalSeries a Q ≠ c • (1 : H →L[ℂ] H)) :
    ¬ ∃ (S : H ≃L[ℂ] H),
        ‖S.toContinuousLinearMap * evalSeries a Q * S.symm.toContinuousLinearMap‖ =
          gelfandRadius (S.toContinuousLinearMap * evalSeries a Q * S.symm.toContinuousLinearMap) := by
  have : Nontrivial H := by
    obtain ⟨v, hv⟩ := exists_ne (0 : T.E 0)
    exact ⟨⟨v.1, 0, fun h => hv (Subtype.ext h)⟩⟩
  obtain ⟨r, hr, hsum⟩ := hholo
  rintro ⟨S, hnormaloid⟩
  have hrad : gelfandRadius (S.toContinuousLinearMap * evalSeries a Q * S.symm.toContinuousLinearMap) =
      ‖a 0‖ := by
    rw [gelfandRadius_sim, gelfandRadius_evalSeries_of_quasinilpotent hQ_quasi hr hsum]
  rw [hrad] at hnormaloid
  -- Case 1: `f(0) = 0`.
  by_cases ha0 : a 0 = 0
  · rw [ha0, norm_zero, norm_eq_zero] at hnormaloid
    have hfQ0 : evalSeries a Q = 0 := by
      have h1 : S.symm.toContinuousLinearMap *
          (S.toContinuousLinearMap * evalSeries a Q * S.symm.toContinuousLinearMap) *
          S.toContinuousLinearMap = 0 := by
        rw [hnormaloid, mul_zero, zero_mul]
      have hSiSc : S.symm.toContinuousLinearMap * S.toContinuousLinearMap = 1 := by
        ext x; exact S.symm_apply_apply x
      calc evalSeries a Q = (S.symm.toContinuousLinearMap * S.toContinuousLinearMap) *
              evalSeries a Q * (S.symm.toContinuousLinearMap * S.toContinuousLinearMap) := by
            rw [hSiSc, one_mul, mul_one]
        _ = S.symm.toContinuousLinearMap *
              (S.toContinuousLinearMap * evalSeries a Q * S.symm.toContinuousLinearMap) *
              S.toContinuousLinearMap := by simp only [mul_assoc]
        _ = 0 := h1
    exact hnonscalar 0 (by simpa using hfQ0)
  -- Case 2: `f(0) ≠ 0`. Normalize by `b_k = a_0⁻¹ * a_k` so `b_0 = 1`.
  let b : ℕ → ℂ := fun k => (a 0)⁻¹ * a k
  have hb0 : b 0 = 1 := inv_mul_cancel₀ ha0
  have hb_sum : Summable (fun k : ℕ => ‖b k‖ * r ^ k) := by
    have h1 := hsum.mul_left ‖(a 0)⁻¹‖
    refine h1.congr fun k => ?_
    simp [b, mul_assoc]
  have heval_scale : evalSeries b Q = (a 0)⁻¹ • evalSeries a Q := by
    rw [evalSeries, evalSeries, ← tsum_const_smul'' (f := fun k => a k • Q ^ k) (a 0)⁻¹]
    congr 1; ext k; simp [b, smul_smul]
  let X : H →L[ℂ] H := evalSeries b Q
  let Xn : ∀ n, T.E n →L[ℂ] T.E n := fun n => evalSeries b (t n)
  let XHat : ℕ → (H →L[ℂ] H) := fun n => T.amp n (Xn n)
  have hXHat_eq : ∀ n, XHat n = evalSeries b (T.amp n (t n)) := by
    intro n
    obtain ⟨d, hd⟩ := ht_nilp n
    have hamp_nilp : (T.amp n (t n)) ^ d = 0 := by
      rw [← T.amp_pow, hd, T.amp_zero]
    dsimp only [XHat, Xn]
    rw [evalSeries_eq_finset_sum_of_nilpotent b hd,
      evalSeries_eq_finset_sum_of_nilpotent b hamp_nilp, T.amp_finset_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [T.amp_smul, T.amp_pow]
  have hXHat_conv : Tendsto XHat atTop (nhds X) := by
    have ht := tendsto_evalSeries_of_quasinilpotent hconv hQ_quasi hr hb_sum
    exact ht.congr fun n => (hXHat_eq n).symm
  have htr_one : ∀ n, normalizedTrace (Xn n) = 1 := by
    intro n
    obtain ⟨d, hd⟩ := ht_nilp n
    rw [normalizedTrace_evalSeries_of_nilpotent b hd, hb0]
  have hX_ne_one : X - 1 ≠ 0 := by
    intro h0
    have hX1 : X = 1 := sub_eq_zero.mp h0
    have hfQ : evalSeries a Q = a 0 • (1 : H →L[ℂ] H) := by
      calc evalSeries a Q = a 0 • ((a 0)⁻¹ • evalSeries a Q) := by
            rw [smul_smul, mul_inv_cancel₀ ha0, one_smul]
        _ = a 0 • X := by rw [← heval_scale]
        _ = a 0 • 1 := by rw [hX1]
    exact hnonscalar (a 0) hfQ
  have hdiff_conv : Tendsto (fun n => T.amp n (Xn n - 1)) atTop (nhds (X - 1)) := by
    have h1 : Tendsto (fun n => XHat n - 1) atTop (nhds (X - 1)) :=
      hXHat_conv.sub tendsto_const_nhds
    exact h1.congr fun n => by rw [T.amp_sub, T.amp_one]
  obtain ⟨c₀, hc₀, hfaithful⟩ := T.homogeneous_trace_faithful hX_ne_one (fun n => Xn n - 1) hdiff_conv
  have hnorm_X : ‖S.toContinuousLinearMap * X * S.symm.toContinuousLinearMap‖ ≤ 1 := by
    have hmul : S.toContinuousLinearMap * X * S.symm.toContinuousLinearMap =
        (a 0)⁻¹ • (S.toContinuousLinearMap * evalSeries a Q * S.symm.toContinuousLinearMap) := by
      dsimp only [X]
      rw [heval_scale, mul_smul_comm, smul_mul_assoc]
    rw [hmul, norm_smul, norm_inv, hnormaloid, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0)]
  exact prop_homogeneous_metric_contraction T.E X XHat Xn
    (fun n v => T.amp_reduces n (Xn n) v) hXHat_conv htr_one hc₀ hfaithful ⟨S, hnorm_X⟩

end HomogeneousMetric

end SpectraTransitive
