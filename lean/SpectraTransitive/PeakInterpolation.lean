import SpectraTransitive.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Section 4: Peak Points and Polynomial Interpolation

This module formalizes Section 4 of *Spectra of Transitive Contractions and Halmos's Third Problem*:
- `HasPathToOutside`: continuous path from a pole `b` to the exterior of `L` in `ℂ \ L`
- `pole_pushing_approx`: elementary pole-pushing approximation of `(z - b)⁻¹ ^ M` by polynomials
  on a compact set `L` (eliminating Runge's theorem cleanly)
- `GeometryData` and `exists_geometryData`: geometric data `(a_m, L_m, b_m)` and connected
  approximants `P_m` in both Case 1 (`K ∩ 𝔻 ≠ ∅`) and Case 2 (`K ⊆ 𝕋`)
- `polynomial_interpolation`: Lemma 4.1 (uniform polynomial interpolation on `nilpBall t` with
  double zero at `c` and uniform sup-norm bound on `L`)
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace
open Filter Metric Set Polynomial ContinuousLinearMap

namespace SpectraTransitive

/-! ## Elementary Pole Pushing -/

/-- A point `b ∈ ℂ` has a continuous path to the outside of `L` inside `ℂ \ L`,
ending at a point strictly farther from the origin than every point of `L`. -/
def HasPathToOutside (L : Set ℂ) (b : ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = b ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ L) ∧ ∀ z ∈ L, ‖z‖ < ‖γ 1‖

section PolePushing

private lemma inv_one_sub_sub_geom_sum (w : ℂ) (hw : 1 - w ≠ 0) (N : ℕ) :
    (1 - w)⁻¹ - ∑ n ∈ Finset.range N, w ^ n = w ^ N * (1 - w)⁻¹ := by
  have hgeom : (∑ n ∈ Finset.range N, w ^ n) * (1 - w) = 1 - w ^ N := by
    linear_combination -geom_sum_mul w N
  apply mul_right_cancel₀ hw
  rw [sub_mul, inv_mul_cancel₀ hw, hgeom, mul_assoc, inv_mul_cancel₀ hw, mul_one]
  ring

/-- One-step pole shift for `(z - p)⁻¹` in terms of a polynomial in `(z - q)⁻¹`. -/
private lemma one_step_pole_shift {L : Set ℂ} {p q : ℂ} {r : ℝ}
    (hr : 0 < r) (hq : ∀ z ∈ L, r ≤ ‖z - q‖) (hpq : ‖p - q‖ < r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Polynomial ℂ, ∀ z ∈ L, ‖(z - p)⁻¹ - Q.eval ((z - q)⁻¹)‖ ≤ δ := by
  set θ : ℝ := ‖p - q‖ / r
  have hθ0 : 0 ≤ θ := div_nonneg (norm_nonneg _) hr.le
  have hθ1 : θ < 1 := (div_lt_one hr).mpr hpq
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
  have htend : Tendsto (fun N : ℕ => r⁻¹ * θ ^ N * (1 - θ)⁻¹) atTop (nhds 0) := by
    have hpow : Tendsto (fun N : ℕ => θ ^ N) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
    simpa using (hpow.const_mul r⁻¹).mul_const (1 - θ)⁻¹
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) δ hδ
  refine ⟨∑ n ∈ Finset.range N, Polynomial.C ((p - q) ^ n) * Polynomial.X ^ (n + 1), ?_⟩
  intro z hz
  have hzq_ge : r ≤ ‖z - q‖ := hq z hz
  have hzq_pos : 0 < ‖z - q‖ := lt_of_lt_of_le hr hzq_ge
  have hzq_ne : z - q ≠ 0 := norm_pos_iff.mp hzq_pos
  set w : ℂ := (p - q) / (z - q)
  have hw_norm : ‖w‖ ≤ θ := by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hr hzq_ge
  have hw_lt : ‖w‖ < 1 := lt_of_le_of_lt hw_norm hθ1
  have h1mw_ge : 1 - θ ≤ ‖1 - w‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖w‖ ≤ ‖1 - w‖ := norm_sub_norm_le 1 w
    rw [norm_one] at h1
    linarith
  have h1mw_pos : 0 < ‖1 - w‖ := lt_of_lt_of_le h1mθ h1mw_ge
  have h1mw_ne : 1 - w ≠ 0 := norm_pos_iff.mp h1mw_pos
  have hzp_eq : z - p = (z - q) * (1 - w) := by
    dsimp [w]
    field_simp [hzq_ne]
    ring
  have heval :
      (∑ n ∈ Finset.range N, Polynomial.C ((p - q) ^ n) * Polynomial.X ^ (n + 1)).eval ((z - q)⁻¹) =
      (z - q)⁻¹ * ∑ n ∈ Finset.range N, w ^ n := by
    change (Polynomial.evalRingHom (z - q)⁻¹) _ = _
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    change (Polynomial.C ((p - q) ^ n) * Polynomial.X ^ (n + 1)).eval (z - q)⁻¹ = _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, w,
      div_eq_mul_inv, mul_pow, pow_succ']
    ring
  have hdiff : (z - p)⁻¹ -
      (∑ n ∈ Finset.range N, Polynomial.C ((p - q) ^ n) * Polynomial.X ^ (n + 1)).eval ((z - q)⁻¹) =
      (z - q)⁻¹ * (w ^ N * (1 - w)⁻¹) := by
    rw [heval, hzp_eq, mul_inv, ← mul_sub, inv_one_sub_sub_geom_sum w h1mw_ne N]
  rw [hdiff, norm_mul, norm_mul, norm_inv, norm_pow, norm_inv]
  have hinv_zq : ‖z - q‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hzq_ge
  have hinv_1mw : ‖1 - w‖⁻¹ ≤ (1 - θ)⁻¹ := inv_anti₀ h1mθ h1mw_ge
  have hpow_le : ‖w‖ ^ N ≤ θ ^ N := pow_le_pow_left₀ (norm_nonneg w) hw_norm N
  have hbound : ‖z - q‖⁻¹ * (‖w‖ ^ N * ‖1 - w‖⁻¹) ≤ r⁻¹ * θ ^ N * (1 - θ)⁻¹ := by
    calc ‖z - q‖⁻¹ * (‖w‖ ^ N * ‖1 - w‖⁻¹)
        ≤ r⁻¹ * (θ ^ N * (1 - θ)⁻¹) := by
          apply mul_le_mul hinv_zq
          · exact mul_le_mul hpow_le hinv_1mw (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg hθ0 N)
          · positivity
          · positivity
      _ = r⁻¹ * θ ^ N * (1 - θ)⁻¹ := by ring
  have hN' : r⁻¹ * θ ^ N * (1 - θ)⁻¹ < δ := by
    have h0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
    exact h0
  exact hbound.trans hN'.le

/-- Lift one-step pole shift to any polynomial in `(z - p)⁻¹`. -/
private lemma one_step_pole_shift_poly {L : Set ℂ} {p q : ℂ} {r : ℝ}
    (hr : 0 < r) (hq : ∀ z ∈ L, r ≤ ‖z - q‖) (hpq : ‖p - q‖ < r)
    (P : Polynomial ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Polynomial ℂ, ∀ z ∈ L, ‖P.eval ((z - p)⁻¹) - Q.eval ((z - q)⁻¹)‖ ≤ ε := by
  have hrp : 0 < r - ‖p - q‖ := sub_pos.mpr hpq
  set Rp : ℝ := (r - ‖p - q‖)⁻¹ + 1
  have hRp_nonneg : 0 ≤ Rp := by positivity
  set C : ℝ := polyLipConst Rp P + 1
  have hC_pos : 0 < C := by
    have := polyLipConst_nonneg hRp_nonneg P
    linarith
  set δ : ℝ := min 1 (ε / C)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hC_pos)
  obtain ⟨Q₀, hQ₀⟩ := one_step_pole_shift hr hq hpq hδ_pos
  refine ⟨P.comp Q₀, ?_⟩
  intro z hz
  rw [Polynomial.eval_comp]
  have hzp_ge : r - ‖p - q‖ ≤ ‖z - p‖ := by
    have htri : ‖z - q‖ ≤ ‖z - p‖ + ‖p - q‖ := by
      have : z - q = (z - p) + (p - q) := by ring
      rw [this]
      exact norm_add_le _ _
    linarith [hq z hz]
  have hinv_le : ‖(z - p)⁻¹‖ ≤ (r - ‖p - q‖)⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hrp hzp_ge
  have h1 : ‖(z - p)⁻¹‖ ≤ Rp := by
    dsimp [Rp]; linarith
  have h2 : ‖Q₀.eval ((z - q)⁻¹)‖ ≤ Rp := by
    have hd : ‖(z - p)⁻¹ - Q₀.eval ((z - q)⁻¹)‖ ≤ δ := hQ₀ z hz
    have hsub : ‖Q₀.eval ((z - q)⁻¹)‖ - ‖(z - p)⁻¹‖ ≤ ‖(z - p)⁻¹ - Q₀.eval ((z - q)⁻¹)‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    have hδ1 : δ ≤ 1 := min_le_left _ _
    dsimp [Rp]; linarith
  have hlip := poly_lipschitz_complex h1 h2 P
  have hδ2 : δ ≤ ε / C := min_le_right _ _
  calc ‖P.eval ((z - p)⁻¹) - P.eval (Q₀.eval ((z - q)⁻¹))‖
      ≤ polyLipConst Rp P * ‖(z - p)⁻¹ - Q₀.eval ((z - q)⁻¹)‖ := hlip
    _ ≤ polyLipConst Rp P * δ :=
        mul_le_mul_of_nonneg_left (hQ₀ z hz) (polyLipConst_nonneg hRp_nonneg P)
    _ ≤ C * (ε / C) := by
        apply mul_le_mul (by dsimp [C]; linarith) hδ2 hδ_pos.le hC_pos.le
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Approximate `(z - p)⁻¹` by a polynomial in `z` when `‖z‖ ≤ R < ‖p‖` on `L`. -/
private lemma outside_pole_approx {L : Set ℂ} {p : ℂ} {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ z ∈ L, ‖z‖ ≤ R) (hRp : R < ‖p‖)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Polynomial ℂ, ∀ z ∈ L, ‖(z - p)⁻¹ - Q.eval z‖ ≤ δ := by
  have hp_pos : 0 < ‖p‖ := lt_of_le_of_lt hR0 hRp
  have hp_ne : p ≠ 0 := norm_pos_iff.mp hp_pos
  set θ : ℝ := R / ‖p‖
  have hθ0 : 0 ≤ θ := div_nonneg hR0 hp_pos.le
  have hθ1 : θ < 1 := (div_lt_one hp_pos).mpr hRp
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
  have htend : Tendsto (fun N : ℕ => ‖p‖⁻¹ * θ ^ N * (1 - θ)⁻¹) atTop (nhds 0) := by
    have hpow : Tendsto (fun N : ℕ => θ ^ N) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
    simpa using (hpow.const_mul ‖p‖⁻¹).mul_const (1 - θ)⁻¹
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) δ hδ
  refine ⟨∑ n ∈ Finset.range N, Polynomial.C (-p⁻¹ ^ (n + 1)) * Polynomial.X ^ n, ?_⟩
  intro z hz
  set w : ℂ := z / p
  have hw_norm : ‖w‖ ≤ θ := by
    rw [norm_div]
    exact div_le_div_of_nonneg_right (hR z hz) hp_pos.le
  have h1mw_ge : 1 - θ ≤ ‖1 - w‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖w‖ ≤ ‖1 - w‖ := norm_sub_norm_le 1 w
    rw [norm_one] at h1
    linarith
  have h1mw_ne : 1 - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le h1mθ h1mw_ge)
  have hzp_eq : z - p = (-p) * (1 - w) := by
    dsimp [w]
    field_simp [hp_ne]
    ring
  have heval :
      (∑ n ∈ Finset.range N, Polynomial.C (-p⁻¹ ^ (n + 1)) * Polynomial.X ^ n).eval z =
      (-p)⁻¹ * ∑ n ∈ Finset.range N, w ^ n := by
    change (Polynomial.evalRingHom z) _ = _
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    change (Polynomial.C (-p⁻¹ ^ (n + 1)) * Polynomial.X ^ n).eval z = _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, w,
      div_eq_mul_inv, mul_pow, pow_succ', inv_neg]
    ring
  have hdiff : (z - p)⁻¹ -
      (∑ n ∈ Finset.range N, Polynomial.C (-p⁻¹ ^ (n + 1)) * Polynomial.X ^ n).eval z =
      (-p)⁻¹ * (w ^ N * (1 - w)⁻¹) := by
    rw [heval, hzp_eq, mul_inv, ← mul_sub, inv_one_sub_sub_geom_sum w h1mw_ne N]
  rw [hdiff, norm_mul, norm_mul, norm_inv, norm_neg, norm_pow, norm_inv]
  have hinv_1mw : ‖1 - w‖⁻¹ ≤ (1 - θ)⁻¹ := inv_anti₀ h1mθ h1mw_ge
  have hpow_le : ‖w‖ ^ N ≤ θ ^ N := pow_le_pow_left₀ (norm_nonneg w) hw_norm N
  have hbound : ‖p‖⁻¹ * (‖w‖ ^ N * ‖1 - w‖⁻¹) ≤ ‖p‖⁻¹ * θ ^ N * (1 - θ)⁻¹ := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp_pos.le)
    exact mul_le_mul hpow_le hinv_1mw (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg hθ0 N)
  have hN' : ‖p‖⁻¹ * θ ^ N * (1 - θ)⁻¹ < δ := by
    have h0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
    exact h0
  exact hbound.trans hN'.le

/-- Lift outside-pole approximation to any polynomial in `(z - p)⁻¹`. -/
private lemma outside_pole_approx_poly {L : Set ℂ} {p : ℂ} {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ z ∈ L, ‖z‖ ≤ R) (hRp : R < ‖p‖)
    (P : Polynomial ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Polynomial ℂ, ∀ z ∈ L, ‖P.eval ((z - p)⁻¹) - v.eval z‖ ≤ ε := by
  have hrp : 0 < ‖p‖ - R := sub_pos.mpr hRp
  set Rp : ℝ := (‖p‖ - R)⁻¹ + 1
  have hRp_nonneg : 0 ≤ Rp := by positivity
  set C : ℝ := polyLipConst Rp P + 1
  have hC_pos : 0 < C := by
    have := polyLipConst_nonneg hRp_nonneg P
    linarith
  set δ : ℝ := min 1 (ε / C)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hC_pos)
  obtain ⟨Q₀, hQ₀⟩ := outside_pole_approx hR0 hR hRp hδ_pos
  refine ⟨P.comp Q₀, ?_⟩
  intro z hz
  rw [Polynomial.eval_comp]
  have hzp_ge : ‖p‖ - R ≤ ‖z - p‖ := by
    have h1 : ‖p‖ - ‖z‖ ≤ ‖z - p‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le p z
    linarith [hR z hz]
  have hinv_le : ‖(z - p)⁻¹‖ ≤ (‖p‖ - R)⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hrp hzp_ge
  have h1 : ‖(z - p)⁻¹‖ ≤ Rp := by
    dsimp [Rp]; linarith
  have h2 : ‖Q₀.eval z‖ ≤ Rp := by
    have hd : ‖(z - p)⁻¹ - Q₀.eval z‖ ≤ δ := hQ₀ z hz
    have hsub : ‖Q₀.eval z‖ - ‖(z - p)⁻¹‖ ≤ ‖(z - p)⁻¹ - Q₀.eval z‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    have hδ1 : δ ≤ 1 := min_le_left _ _
    dsimp [Rp]; linarith
  have hlip := poly_lipschitz_complex h1 h2 P
  have hδ2 : δ ≤ ε / C := min_le_right _ _
  calc ‖P.eval ((z - p)⁻¹) - P.eval (Q₀.eval z)‖
      ≤ polyLipConst Rp P * ‖(z - p)⁻¹ - Q₀.eval z‖ := hlip
    _ ≤ polyLipConst Rp P * δ :=
        mul_le_mul_of_nonneg_left (hQ₀ z hz) (polyLipConst_nonneg hRp_nonneg P)
    _ ≤ C * (ε / C) :=
        mul_le_mul (by dsimp [C]; linarith) hδ2 hδ_pos.le hC_pos.le
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Elementary pole-pushing approximation: if `b` has a continuous path in `ℂ \ L` to a point
strictly outside `L`, then `(z - b)⁻¹ ^ M` can be uniformly approximated on compact `L` by
polynomials in `z`. -/
theorem pole_pushing_approx {L : Set ℂ} (hL : IsCompact L) {b : ℂ}
    (hb : HasPathToOutside L b) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Polynomial ℂ, ∀ z ∈ L, ‖(z - b)⁻¹ ^ M - v.eval z‖ ≤ ε := by
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · exact ⟨0, by simp⟩
  rcases hb with ⟨γ, hγ_cont, hγ0, hγ_out, hγ1⟩
  -- Step 1: Uniform positive lower bound `δ > 0` on `‖z - γ t‖` for `t ∈ [0, 1]`, `z ∈ L`.
  have hprod_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ L) := isCompact_Icc.prod hL
  have hprod_ne : (Set.Icc (0 : ℝ) 1 ×ˢ L).Nonempty :=
    ⟨(0, hLne.some), ⟨left_mem_Icc.mpr zero_le_one, hLne.some_mem⟩⟩
  have hdist_cont : ContinuousOn (fun p : ℝ × ℂ => ‖p.2 - γ p.1‖) (Set.Icc (0 : ℝ) 1 ×ˢ L) := by
    have h1 : ContinuousOn (fun p : ℝ × ℂ => p.2) (Set.Icc (0 : ℝ) 1 ×ˢ L) :=
      continuous_snd.continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℂ => γ p.1) (Set.Icc (0 : ℝ) 1 ×ˢ L) :=
      hγ_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have h3 : ContinuousOn (fun p : ℝ × ℂ => p.2 - γ p.1) (Set.Icc (0 : ℝ) 1 ×ˢ L) :=
      h1.sub h2
    have h4 : Continuous (fun z : ℂ => ‖z‖) := continuous_norm
    exact h4.comp_continuousOn h3
  obtain ⟨p₀, hp₀, hmin⟩ := hprod_comp.exists_isMinOn hprod_ne hdist_cont
  set δ : ℝ := ‖p₀.2 - γ p₀.1‖
  have hδ_pos : 0 < δ := by
    have hne : p₀.2 - γ p₀.1 ≠ 0 := by
      intro h
      have heq : γ p₀.1 = p₀.2 := (sub_eq_zero.mp h).symm
      exact hγ_out p₀.1 hp₀.1 (heq ▸ hp₀.2)
    exact norm_pos_iff.mpr hne
  have hδ_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ L, δ ≤ ‖z - γ t‖ := fun t ht z hz =>
    hmin (Set.mk_mem_prod ht hz)
  -- Step 2: Uniform upper bound `R < ‖γ 1‖` on `‖z‖` for `z ∈ L`.
  have hnorm_cont : Continuous (fun z : ℂ => ‖z‖) := continuous_norm
  obtain ⟨z_max, hz_max, hmax⟩ := hL.exists_isMaxOn hLne hnorm_cont.continuousOn
  set R : ℝ := ‖z_max‖
  have hR0 : 0 ≤ R := norm_nonneg _
  have hR_le : ∀ z ∈ L, ‖z‖ ≤ R := fun z hz => hmax hz
  have hR_lt : R < ‖γ 1‖ := hγ1 z_max hz_max
  -- Step 3: Uniform continuity of `γ` on `[0, 1]` yields a finite chain of poles.
  have huc : UniformContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc δ hδ_pos
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / η)
  have hK_pos : 0 < K := by
    by_contra h
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK
    linarith [div_pos zero_lt_one hη_pos]
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hstep_lt : (1 : ℝ) / (K : ℝ) < η := by
    rw [div_lt_iff₀ hK_real]
    have h1 := (div_lt_iff₀ hη_pos).mp hK
    linarith
  let pt : ℕ → ℂ := fun i => γ ((i : ℝ) / (K : ℝ))
  have ht_mem : ∀ i ≤ K, (i : ℝ) / (K : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hi
    refine ⟨div_nonneg (Nat.cast_nonneg i) hK_real.le, (div_le_one hK_real).mpr (Nat.cast_le.mpr hi)⟩
  -- Step 4: Induction from `K` down to `0` (`j = K - i`).
  have hchain : ∀ j ≤ K, ∀ P : Polynomial ℂ, ∀ ε' > 0,
      ∃ v : Polynomial ℂ, ∀ z ∈ L, ‖P.eval ((z - pt (K - j))⁻¹) - v.eval z‖ ≤ ε' := by
    intro j
    induction j with
    | zero =>
      intro _ P ε' hε'
      have hptK : pt (K - 0) = γ 1 := by
        simp [pt, div_self hK_real.ne']
      rw [hptK]
      exact outside_pole_approx_poly hR0 hR_le hR_lt P hε'
    | succ m ih =>
      intro hm P ε' hε'
      have hm_le : m ≤ K := Nat.le_of_succ_le hm
      have hidx_succ : K - (m + 1) + 1 = K - m := by omega
      have hp_dist : ‖pt (K - (m + 1)) - pt (K - m)‖ < δ := by
        have ht1 := ht_mem (K - (m + 1)) (by omega)
        have ht2 := ht_mem (K - m) (by omega)
        have htdist : dist ((K - (m + 1) : ℕ) / (K : ℝ)) ((K - m : ℕ) / (K : ℝ)) < η := by
          rw [Real.dist_eq]
          have hsub : ((K - (m + 1) : ℕ) : ℝ) / (K : ℝ) - ((K - m : ℕ) : ℝ) / (K : ℝ) =
              -(1 / (K : ℝ)) := by
            have hcast : ((K - m : ℕ) : ℝ) = ((K - (m + 1) : ℕ) : ℝ) + 1 := by
              exact_mod_cast hidx_succ.symm
            rw [hcast]
            ring
          rw [hsub, abs_neg, abs_of_pos (div_pos zero_lt_one hK_real)]
          exact hstep_lt
        simpa [pt, dist_eq_norm] using hη _ ht1 _ ht2 htdist
      have hq_ge : ∀ z ∈ L, δ ≤ ‖z - pt (K - m)‖ :=
        hδ_le _ (ht_mem (K - m) (by omega))
      obtain ⟨Q, hQ⟩ := one_step_pole_shift_poly hδ_pos hq_ge hp_dist P (half_pos hε')
      obtain ⟨v, hv⟩ := ih hm_le Q (ε' / 2) (half_pos hε')
      refine ⟨v, fun z hz => ?_⟩
      calc ‖P.eval ((z - pt (K - (m + 1)))⁻¹) - v.eval z‖
          = ‖(P.eval ((z - pt (K - (m + 1)))⁻¹) - Q.eval ((z - pt (K - m))⁻¹)) +
              (Q.eval ((z - pt (K - m))⁻¹) - v.eval z)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖P.eval ((z - pt (K - (m + 1)))⁻¹) - Q.eval ((z - pt (K - m))⁻¹)‖ +
              ‖Q.eval ((z - pt (K - m))⁻¹) - v.eval z‖ := norm_add_le _ _
        _ ≤ ε' / 2 + ε' / 2 := add_le_add (hQ z hz) (hv z hz)
        _ = ε' := add_halves ε'
  obtain ⟨v, hv⟩ := hchain K le_rfl (Polynomial.X ^ M) ε hε
  refine ⟨v, fun z hz => ?_⟩
  have hpt0 : pt (K - K) = b := by
    simp [pt, hγ0]
  have hspec := hv z hz
  rw [hpt0] at hspec
  simpa [Polynomial.eval_pow, Polynomial.eval_X] using hspec

end PolePushing

/-! ## Geometric Data (Cases 1 and 2) -/

/-- Geometric data `(a_m, L_m, b_m)` for a compact connected `K ⊆ 𝔻̄` not containing `𝕋`,
together with compact connected approximants `P_m ⊆ 𝔻`. -/
structure GeometryData (K : Set ℂ) where
  a : ℕ → ℂ
  L : ℕ → Set ℂ
  b : ℕ → ℂ
  a_mem_disc : ∀ m, a m ∈ unitDisc
  L_compact : ∀ m, IsCompact (L m)
  L_antitone : ∀ m, L (m + 1) ⊆ L m
  K_subset_L : ∀ m, K ⊆ L m
  a_mem_L : ∀ m, a m ∈ L m
  b_path : ∀ m, HasPathToOutside (L m) (b m)
  peak : ∀ m, ∀ z ∈ L m, z ≠ a m → ‖(a m - b m) / (z - b m)‖ < 1
  dist_a_K : ∀ m, ∃ z ∈ K, ‖a m - z‖ < (2 : ℝ) ^ (-(m : ℤ) - 4)
  exists_Pm : ∀ m : ℕ, ∀ δ > 0, ∃ P : Set ℂ,
    IsCompact P ∧ IsConnected P ∧ P ⊆ unitDisc ∧
    a m ∈ P ∧ a (m + 1) ∈ P ∧
    (∀ z ∈ P, ∃ w ∈ L m, ‖z - w‖ < δ) ∧
    (∀ z ∈ P, ∃ w ∈ K, ‖z - w‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 3)) ∧
    (∀ z ∈ K, ∃ w ∈ P, ‖z - w‖ < (2 : ℝ) ^ (-(m : ℤ) - 4))

section GeometryConstruction

/-- Case 1: `K ∩ 𝔻 ≠ ∅`. -/
private theorem exists_geometryData_case1 {K : Set ℂ}
    (hKcomp : IsCompact K) (hKconn : IsConnected K)
    (hKdisc : K ⊆ closedUnitDisc)
    {ζ : ℂ} (hζ_circ : ζ ∈ unitCircle) (hζ_not : ζ ∉ K)
    {z₀ : ℂ} (hz₀_K : z₀ ∈ K) (hz₀_disc : z₀ ∈ unitDisc) :
    Nonempty (GeometryData K) := by
  have hζ_norm : ‖ζ‖ = 1 := mem_unitCircle.mp hζ_circ
  have hz₀_norm : ‖z₀‖ < 1 := mem_unitDisc.mp hz₀_disc
  -- Line segment from `ζ` to `z₀`.
  let σ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * ζ + (t : ℂ) * z₀
  have hσ_cont : Continuous σ := by fun_prop
  have hσ0 : σ 0 = ζ := by simp [σ]
  have hσ1 : σ 1 = z₀ := by simp [σ]
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | σ t ∈ K}
  have hS_ne : S.Nonempty := ⟨1, right_mem_Icc.mpr zero_le_one, hσ1.symm ▸ hz₀_K⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (hKcomp.isClosed.preimage hσ_cont)
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ht₀_mem.1
  have hσt₀_K : σ t₀ ∈ K := ht₀_mem.2
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_Icc.1 with h0 | hpos
    · exfalso
      have : σ 0 ∈ K := h0 ▸ hσt₀_K
      exact hζ_not (hσ0 ▸ this)
    · exact hpos
  have hσ_before : ∀ t ∈ Set.Icc (0 : ℝ) 1, t < t₀ → σ t ∉ K := by
    intro t ht hlt hK
    have : t₀ ≤ t := csInf_le hS_bdd ⟨ht, hK⟩
    linarith
  -- First contact point `p₀ = σ t₀` lies in `𝔻`.
  set p₀ : ℂ := σ t₀
  have hp₀_norm : ‖p₀‖ < 1 := by
    dsimp [p₀, σ]
    calc ‖((1 - t₀ : ℝ) : ℂ) * ζ + (t₀ : ℂ) * z₀‖
        ≤ ‖((1 - t₀ : ℝ) : ℂ) * ζ‖ + ‖(t₀ : ℂ) * z₀‖ := norm_add_le _ _
      _ = |1 - t₀| * ‖ζ‖ + |t₀| * ‖z₀‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ = (1 - t₀) * 1 + t₀ * ‖z₀‖ := by
          rw [abs_of_nonneg (sub_nonneg.mpr ht₀_Icc.2), abs_of_pos ht₀_pos, hζ_norm]
      _ < (1 - t₀) * 1 + t₀ * 1 := by nlinarith
      _ = 1 := by ring
  set r_disc : ℝ := 1 - ‖p₀‖
  have hr_disc_pos : 0 < r_disc := sub_pos.mpr hp₀_norm
  have hζ_ne_z₀ : ‖ζ - z₀‖ > 0 := by
    have : ζ - z₀ ≠ 0 := by
      intro h
      have heq : ζ = z₀ := sub_eq_zero.mp h
      rw [heq] at hζ_norm
      linarith
    exact norm_pos_iff.mpr this
  -- Choose `t ∈ (0, t₀)` close enough to `t₀` so that `‖σ t - p₀‖ < r_disc / 2`.
  set ε_t : ℝ := min (t₀ / 2) (r_disc / (4 * ‖ζ - z₀‖))
  have hε_t_pos : 0 < ε_t := lt_min (half_pos ht₀_pos) (div_pos hr_disc_pos (by positivity))
  set t₁ : ℝ := t₀ - ε_t
  have ht₁_pos : 0 < t₁ := by
    have : ε_t ≤ t₀ / 2 := min_le_left _ _
    dsimp [t₁]; linarith
  have ht₁_lt : t₁ < t₀ := by dsimp [t₁]; linarith
  have ht₁_le1 : t₁ ≤ 1 := le_trans ht₁_lt.le ht₀_Icc.2
  set w : ℂ := σ t₁
  have hw_dist_p₀ : ‖w - p₀‖ < r_disc / 2 := by
    have hsub : w - p₀ = (ε_t : ℂ) * (ζ - z₀) := by
      dsimp [w, p₀, σ, t₁]
      push_cast
      ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_t_pos]
    have h1 : ε_t ≤ r_disc / (4 * ‖ζ - z₀‖) := min_le_right _ _
    calc ε_t * ‖ζ - z₀‖ ≤ (r_disc / (4 * ‖ζ - z₀‖)) * ‖ζ - z₀‖ :=
          mul_le_mul_of_nonneg_right h1 hζ_ne_z₀.le
      _ = r_disc / 4 := by field_simp [hζ_ne_z₀.ne']
      _ < r_disc / 2 := by linarith
  have hw_not_K : w ∉ K := hσ_before t₁ ⟨ht₁_pos.le, ht₁_le1⟩ ht₁_lt
  -- Nearest point `a ∈ K` to `w`.
  obtain ⟨a, ha_K, ha_min⟩ :=
    hKcomp.exists_isMinOn ⟨z₀, hz₀_K⟩ (continuous_id.sub continuous_const).norm.continuousOn
  have ha_le : ∀ z ∈ K, ‖a - w‖ ≤ ‖z - w‖ := fun z hz => ha_min hz
  have ha_ne_w : a ≠ w := fun h => hw_not_K (h ▸ ha_K)
  have haw_pos : 0 < ‖a - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha_ne_w)
  have ha_disc : a ∈ unitDisc := by
    rw [mem_unitDisc]
    have h1 : ‖a - w‖ ≤ ‖p₀ - w‖ := ha_le p₀ hσt₀_K
    have h2 : ‖p₀ - w‖ < r_disc / 2 := by rwa [norm_sub_rev]
    have h3 : ‖a - p₀‖ ≤ ‖a - w‖ + ‖w - p₀‖ := by
      have : a - p₀ = (a - w) + (w - p₀) := by ring
      rw [this]
      exact norm_add_le _ _
    have h4 : ‖a‖ ≤ ‖a - p₀‖ + ‖p₀‖ := by
      simpa using norm_add_le (a - p₀) p₀
    dsimp [r_disc] at h2 hw_dist_p₀
    linarith
  -- Midpoint `b = (w + a) / 2`.
  set b : ℂ := ((1 / 2 : ℝ) : ℂ) * (w + a)
  have hpeak : ∀ z ∈ K, z ≠ a → ‖(a - b) / (z - b)‖ < 1 := by
    intro z hz hza
    set u : ℂ := z - b
    set v : ℂ := a - b
    have hbw : b - w = v := by
      dsimp [b, v]; push_cast; ring
    have huv_add : u + v = z - w := by
      rw [← hbw]; dsimp [u]; ring
    have huv_sub : u - v = z - a := by
      dsimp [u, v]; ring
    have h2v : a - w = (2 : ℂ) * v := by
      dsimp [b, v]; push_cast; ring
    have hv_pos : 0 < ‖v‖ := by
      have : ‖a - w‖ = 2 * ‖v‖ := by
        rw [h2v, norm_mul, Complex.norm_ofNat]
      linarith
    have hadd_ge : 2 * ‖v‖ ≤ ‖u + v‖ := by
      rw [huv_add]
      have : ‖a - w‖ = 2 * ‖v‖ := by
        rw [h2v, norm_mul, Complex.norm_ofNat]
      linarith [ha_le z hz]
    have hsub_pos : 0 < ‖u - v‖ := by
      rw [huv_sub]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hza)
    have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im]
      ring
    have hsq : ‖v‖ ^ 2 < ‖u‖ ^ 2 := by
      have h1 : (2 * ‖v‖) ^ 2 ≤ ‖u + v‖ ^ 2 := by nlinarith
      have h2 : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos hsub_pos
      nlinarith
    have hlt : ‖v‖ < ‖u‖ := by nlinarith [norm_nonneg u, norm_nonneg v]
    have hu_pos : 0 < ‖u‖ := lt_trans hv_pos hlt
    rw [norm_div, div_lt_one hu_pos]
    exact hlt
  -- Continuous path from `b` to `2 • ζ` in `ℂ \ K`.
  have hb_path : HasPathToOutside K b := by
    let γ : ℝ → ℂ := fun s =>
      if s ≤ (1 / 3 : ℝ) then
        ((1 - 3 * s : ℝ) : ℂ) * b + ((3 * s : ℝ) : ℂ) * w
      else if s ≤ (2 / 3 : ℝ) then
        σ ((2 - 3 * s) * t₁)
      else
        ((3 * s - 1 : ℝ) : ℂ) * ζ
    refine ⟨γ, ?_, ?_, ?_, ?_⟩
    · -- Continuity on `[0, 1]`
      have hcont_full : Continuous γ := by
        apply Continuous.if_le (by fun_prop)
        · apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
          intro x hx
          have hx' : x = 2 / 3 := hx
          subst hx'
          have h1 : (2 - 3 * (2 / 3 : ℝ)) * t₁ = 0 := by ring
          have h2 : (3 * (2 / 3 : ℝ) - 1 : ℝ) = 1 := by ring
          rw [h1, hσ0, h2, Complex.ofReal_one, one_mul]
        · exact continuous_id
        · exact continuous_const
        · intro x hx
          have hx' : x = 1 / 3 := hx
          subst hx'
          have hle : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
          simp only [hle, ↓reduceIte]
          norm_num
          simp [w]
      exact hcont_full.continuousOn
    · -- `γ 0 = b`
      simp [γ]
    · -- `γ s ∉ K` for `s ∈ [0, 1]`
      intro s hs
      dsimp [γ]
      split_ifs with h1 h2
      · -- Piece 1: segment `[b, w]`
        intro hmem
        have hle := ha_le _ hmem
        have hdiff : (((1 - 3 * s : ℝ) : ℂ) * b + ((3 * s : ℝ) : ℂ) * w) - w =
            ((1 - 3 * s : ℝ) : ℂ) * (b - w) := by
          push_cast; ring
        have hbw_norm : ‖b - w‖ = ‖a - w‖ / 2 := by
          have hbw : b - w = ((1 / 2 : ℝ) : ℂ) * (a - w) := by
            dsimp [b]; push_cast; ring
          rw [hbw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          ring
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), hbw_norm] at hle
        have h13 : 1 - 3 * s ≤ 1 := by linarith [hs.1]
        nlinarith
      · -- Piece 2: segment from `w = σ t₁` to `ζ = σ 0`
        have harg_ge : 0 ≤ (2 - 3 * s) * t₁ := by nlinarith [ht₁_pos]
        have harg_le : (2 - 3 * s) * t₁ ≤ t₁ := by nlinarith [ht₁_pos]
        exact hσ_before _ ⟨harg_ge, le_trans harg_le ht₁_le1⟩ (lt_of_le_of_lt harg_le ht₁_lt)
      · -- Piece 3: outward ray from `ζ` to `2 • ζ`
        intro hmem
        have hnorm_le : ‖((3 * s - 1 : ℝ) : ℂ) * ζ‖ ≤ 1 := mem_closedUnitDisc.mp (hKdisc hmem)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hζ_norm, mul_one]
          at hnorm_le
        linarith
    · -- `‖z‖ < ‖γ 1‖` for all `z ∈ K`
      intro z hz
      have hz_le : ‖z‖ ≤ 1 := mem_closedUnitDisc.mp (hKdisc hz)
      have hγ1 : γ 1 = (2 : ℂ) * ζ := by
        have h1 : ¬ ((1 : ℝ) ≤ 1 / 3) := by norm_num
        have h2 : ¬ ((1 : ℝ) ≤ 2 / 3) := by norm_num
        simp only [γ, h1, h2, ↓reduceIte]
        norm_num
      rw [hγ1, norm_mul, Complex.norm_ofNat, hζ_norm, mul_one]
      linarith
  -- Assemble `GeometryData K`.
  refine ⟨{
    a := fun _ => a
    L := fun _ => K
    b := fun _ => b
    a_mem_disc := fun _ => ha_disc
    L_compact := fun _ => hKcomp
    L_antitone := fun _ => Subset.rfl
    K_subset_L := fun _ => Subset.rfl
    a_mem_L := fun _ => ha_K
    b_path := fun _ => hb_path
    peak := fun _ => hpeak
    dist_a_K := fun m => ⟨a, ha_K, by simp; positivity⟩
    exists_Pm := ?_
  }⟩
  intro m δ hδ
  set s : ℝ := min (1 / 2) (min (δ / 4) ((2 : ℝ) ^ (-(m : ℤ) - 6)))
  have hs_pos : 0 < s := by
    refine lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let f : ℂ → ℂ := fun z => a + ((1 - s : ℝ) : ℂ) * (z - a)
  have hf_cont : Continuous f := by fun_prop
  refine ⟨f '' K, hKcomp.image hf_cont, hKconn.image f hf_cont.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `P ⊆ unitDisc`
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_unitDisc]
    have hf_eq : f z = (s : ℂ) * a + ((1 - s : ℝ) : ℂ) * z := by
      dsimp [f]; push_cast; ring
    rw [hf_eq]
    have ha_n : ‖a‖ < 1 := mem_unitDisc.mp ha_disc
    have hz_n : ‖z‖ ≤ 1 := mem_closedUnitDisc.mp (hKdisc hz)
    calc ‖(s : ℂ) * a + ((1 - s : ℝ) : ℂ) * z‖
        ≤ ‖(s : ℂ) * a‖ + ‖((1 - s : ℝ) : ℂ) * z‖ := norm_add_le _ _
      _ = s * ‖a‖ + (1 - s) * ‖z‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hs_pos, abs_of_pos (sub_pos.mpr hs_lt1)]
      _ < s * 1 + (1 - s) * 1 := by nlinarith
      _ = 1 := by ring
  · exact ⟨a, ha_K, by simp [f]⟩
  · exact ⟨a, ha_K, by simp [f]⟩
  · -- Distance from `P` to `L m = K` is `< δ`
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, hz, ?_⟩
    have hdiff : f z - z = -((s : ℂ) * (z - a)) := by
      dsimp [f]; push_cast; ring
    rw [hdiff, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    have hza : ‖z - a‖ ≤ 2 := by
      calc ‖z - a‖ ≤ ‖z‖ + ‖a‖ := norm_sub_le z a
        _ ≤ 1 + 1 := add_le_add (mem_closedUnitDisc.mp (hKdisc hz)) (mem_unitDisc.mp ha_disc).le
        _ = 2 := by norm_num
    have hs_δ : s ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith
  · -- Distance from `P` to `K` is `≤ 2^(-m-3)`
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, hz, ?_⟩
    have hdiff : f z - z = -((s : ℂ) * (z - a)) := by
      dsimp [f]; push_cast; ring
    rw [hdiff, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    have hza : ‖z - a‖ ≤ 2 := by
      calc ‖z - a‖ ≤ ‖z‖ + ‖a‖ := norm_sub_le z a
        _ ≤ 1 + 1 := add_le_add (mem_closedUnitDisc.mp (hKdisc hz)) (mem_unitDisc.mp ha_disc).le
        _ = 2 := by norm_num
    have hs_pow : s ≤ (2 : ℝ) ^ (-(m : ℤ) - 6) := (min_le_right _ _).trans (min_le_right _ _)
    have hpow_le : (2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ) - 6) ≤ (2 : ℝ) ^ (-(m : ℤ) - 3) := by
      have h1 : (2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ) - 6) = (2 : ℝ) ^ (-(m : ℤ) - 5) := by
        rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      rw [h1]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    calc s * ‖z - a‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 6) * 2 :=
          mul_le_mul hs_pow hza (norm_nonneg _) (by positivity)
      _ = 2 * (2 : ℝ) ^ (-(m : ℤ) - 6) := mul_comm _ _
      _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 3) := hpow_le
  · -- Distance from `K` to `P` is `< 2^(-m-4)`
    intro z hz
    refine ⟨f z, ⟨z, hz, rfl⟩, ?_⟩
    have hdiff : z - f z = (s : ℂ) * (z - a) := by
      dsimp [f]; push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    have hza : ‖z - a‖ ≤ 2 := by
      calc ‖z - a‖ ≤ ‖z‖ + ‖a‖ := norm_sub_le z a
        _ ≤ 1 + 1 := add_le_add (mem_closedUnitDisc.mp (hKdisc hz)) (mem_unitDisc.mp ha_disc).le
        _ = 2 := by norm_num
    have hs_pow : s ≤ (2 : ℝ) ^ (-(m : ℤ) - 6) := (min_le_right _ _).trans (min_le_right _ _)
    have hpow_lt : (2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ) - 6) < (2 : ℝ) ^ (-(m : ℤ) - 4) := by
      have h1 : (2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ) - 6) = (2 : ℝ) ^ (-(m : ℤ) - 5) := by
        rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      rw [h1]
      exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    calc s * ‖z - a‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 6) * 2 :=
          mul_le_mul hs_pow hza (norm_nonneg _) (by positivity)
      _ = 2 * (2 : ℝ) ^ (-(m : ℤ) - 6) := mul_comm _ _
      _ < (2 : ℝ) ^ (-(m : ℤ) - 4) := hpow_lt

/-- Case 2: `K ⊆ 𝕋`. -/
private theorem exists_geometryData_case2 {K : Set ℂ}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconn : IsConnected K)
    (hKsubT : K ⊆ unitCircle)
    {ζ : ℂ} (hζ_circ : ζ ∈ unitCircle) (hζ_not : ζ ∉ K) :
    Nonempty (GeometryData K) := by
  obtain ⟨u, hu_K⟩ := hKne
  have hu_norm : ‖u‖ = 1 := mem_unitCircle.mp (hKsubT hu_K)
  have hζ_norm : ‖ζ‖ = 1 := mem_unitCircle.mp hζ_circ
  have hu_ne_ζ : u ≠ ζ := fun h => hζ_not (h ▸ hu_K)
  let r : ℕ → ℝ := fun m => 1 - (2 : ℝ) ^ (-(m : ℤ) - 5)
  have hr_pos : ∀ m, 0 < r m := by
    intro m
    dsimp [r]
    have h1 : (2 : ℝ) ^ (-(m : ℤ) - 5) ≤ (2 : ℝ) ^ (-5 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have h2 : (2 : ℝ) ^ (-5 : ℤ) < 1 := by norm_num
    linarith
  have hr_lt1 : ∀ m, r m < 1 := by
    intro m
    dsimp [r]
    have : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ) - 5) := by positivity
    linarith
  have hr_strict : ∀ m, r m < r (m + 1) := by
    intro m
    dsimp [r]
    have hlt : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - 5) < (2 : ℝ) ^ (-(m : ℤ) - 5) :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    push_cast at hlt ⊢
    linarith
  let seg : ℝ → ℝ → Set ℂ := fun α β => (fun t : ℝ => (t : ℂ) * u) '' Set.Icc α β
  have hseg_cont : Continuous (fun t : ℝ => (t : ℂ) * u) := by fun_prop
  refine ⟨{
    a := fun m => (r m : ℂ) * u
    L := fun m => K ∪ seg (r m) 1
    b := fun m => ((r m / 2 : ℝ) : ℂ) * u
    a_mem_disc := fun m => by
      rw [mem_unitDisc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos m),
        hu_norm, mul_one]
      exact hr_lt1 m
    L_compact := fun m => hKcomp.union (isCompact_Icc.image hseg_cont)
    L_antitone := fun m => Set.union_subset_union_right K (Set.image_mono (Set.Icc_subset_Icc_left (hr_strict m).le))
    K_subset_L := fun m => Set.subset_union_left
    a_mem_L := fun m => Set.mem_union_right K ⟨r m, ⟨le_rfl, (hr_lt1 m).le⟩, rfl⟩
    b_path := ?_
    peak := ?_
    dist_a_K := ?_
    exists_Pm := ?_
  }⟩
  · -- `b_path`
    intro m
    set ρ : ℝ := r m / 2
    have hρ_pos : 0 < ρ := half_pos (hr_pos m)
    have hρ_lt : ρ < r m := half_lt_self (hr_pos m)
    set θ₁ : ℝ := Complex.arg u
    set θ₂ : ℝ := Complex.arg ζ
    have hu_exp : Complex.exp ((θ₁ : ℂ) * Complex.I) = u := by
      have h := Complex.norm_mul_exp_arg_mul_I u
      rw [hu_norm, Complex.ofReal_one, one_mul] at h
      exact h
    have hζ_exp : Complex.exp ((θ₂ : ℂ) * Complex.I) = ζ := by
      have h := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ_norm, Complex.ofReal_one, one_mul] at h
      exact h
    let γ : ℝ → ℂ := fun s =>
      if s ≤ (1 / 2 : ℝ) then
        (ρ : ℂ) * Complex.exp ((((1 - 2 * s) * θ₁ + (2 * s) * θ₂ : ℝ) : ℂ) * Complex.I)
      else
        ((ρ + (2 * s - 1) * (2 - ρ) : ℝ) : ℂ) * ζ
    refine ⟨γ, ?_, ?_, ?_, ?_⟩
    · -- Continuity on `[0, 1]`
      have hcont : Continuous γ := by
        apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        intro x hx
        have hx' : x = 1 / 2 := hx
        subst hx'
        have h1 : (1 - 2 * (1 / 2 : ℝ)) * θ₁ + 2 * (1 / 2 : ℝ) * θ₂ = θ₂ := by ring
        have h2 : ρ + (2 * (1 / 2 : ℝ) - 1) * (2 - ρ) = ρ := by ring
        rw [h1, h2, hζ_exp]
      exact hcont.continuousOn
    · -- `γ 0 = b m`
      have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      simp only [γ, h0, ↓reduceIte]
      have h1 : (1 - 2 * (0 : ℝ)) * θ₁ + 2 * (0 : ℝ) * θ₂ = θ₁ := by ring
      rw [h1, hu_exp]
    · -- `γ s ∉ L m`
      intro s hs
      dsimp [γ]
      split_ifs with hle
      · -- Piece 1: circle of radius `ρ < r m`
        have hnorm : ‖(ρ : ℂ) * Complex.exp ((((1 - 2 * s) * θ₁ + (2 * s) * θ₂ : ℝ) : ℂ) * Complex.I)‖ = ρ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rintro (hK | ⟨t, ht, heq⟩)
        · have h1 := mem_unitCircle.mp (hKsubT hK)
          rw [hnorm] at h1
          linarith [hr_lt1 m]
        · dsimp only at heq
          have h1 : ‖(t : ℂ) * u‖ = ρ := by rw [heq, hnorm]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (lt_of_lt_of_le (hr_pos m) ht.1), hu_norm, mul_one] at h1
          linarith [ht.1]
      · -- Piece 2: radial ray in direction `ζ`
        set sval : ℝ := ρ + (2 * s - 1) * (2 - ρ)
        have hsval_pos : 0 < sval := by
          have h2mρ : 0 < 2 - ρ := by linarith [hr_lt1 m]
          dsimp [sval]; nlinarith
        rintro (hK | ⟨t, ht, heq⟩)
        · have h1 := mem_unitCircle.mp (hKsubT hK)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsval_pos,
            hζ_norm, mul_one] at h1
          have : (sval : ℂ) * ζ = ζ := by rw [h1, Complex.ofReal_one, one_mul]
          exact hζ_not (this ▸ hK)
        · have hnorm_eq : ‖(t : ℂ) * u‖ = ‖(sval : ℂ) * ζ‖ := congrArg norm heq
          have ht_pos : 0 < t := lt_of_lt_of_le (hr_pos m) ht.1
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos ht_pos, abs_of_pos hsval_pos, hu_norm, hζ_norm,
            mul_one, mul_one] at hnorm_eq
          rw [← hnorm_eq] at heq
          have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
          exact hu_ne_ζ (mul_left_cancel₀ ht_ne heq)
    · -- `‖z‖ < ‖γ 1‖`
      intro z hz
      have hγ1 : γ 1 = (2 : ℂ) * ζ := by
        have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
        simp only [γ, h1, ↓reduceIte]
        have : ρ + (2 * (1 : ℝ) - 1) * (2 - ρ) = 2 := by ring
        rw [this]
        norm_num
      rw [hγ1, norm_mul, Complex.norm_ofNat, hζ_norm, mul_one]
      rcases hz with hK | ⟨t, ht, rfl⟩
      · rw [mem_unitCircle.mp (hKsubT hK)]; norm_num
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le (hr_pos m) ht.1), hu_norm, mul_one]
        linarith [ht.2]
  · -- `peak`
    intro m z hz hza
    have hnum : ‖(r m : ℂ) * u - ((r m / 2 : ℝ) : ℂ) * u‖ = r m / 2 := by
      have hsub : (r m : ℂ) * u - ((r m / 2 : ℝ) : ℂ) * u = ((r m / 2 : ℝ) : ℂ) * u := by
        push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos (hr_pos m)),
        hu_norm, mul_one]
    have hden_gt : r m / 2 < ‖z - ((r m / 2 : ℝ) : ℂ) * u‖ := by
      rcases hz with hK | ⟨t, ht, rfl⟩
      · have h1 : ‖z‖ - ‖((r m / 2 : ℝ) : ℂ) * u‖ ≤ ‖z - ((r m / 2 : ℝ) : ℂ) * u‖ :=
          norm_sub_norm_le _ _
        rw [mem_unitCircle.mp (hKsubT hK), norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos (hr_pos m)), hu_norm, mul_one] at h1
        linarith [hr_lt1 m]
      · have ht_ne : t ≠ r m := fun h => hza (by rw [h])
        have ht_gt : r m < t := lt_of_le_of_ne ht.1 ht_ne.symm
        have hsub : (t : ℂ) * u - ((r m / 2 : ℝ) : ℂ) * u = ((t - r m / 2 : ℝ) : ℂ) * u := by
          push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [hr_pos m]), hu_norm, mul_one]
        linarith
    have hden_pos : 0 < ‖z - ((r m / 2 : ℝ) : ℂ) * u‖ := lt_trans (half_pos (hr_pos m)) hden_gt
    rw [norm_div, hnum, div_lt_one hden_pos]
    exact hden_gt
  · -- `dist_a_K`
    intro m
    refine ⟨u, hu_K, ?_⟩
    have hsub : (r m : ℂ) * u - u = -(((1 - r m : ℝ) : ℂ) * u) := by
      push_cast; ring
    rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr (hr_lt1 m)), hu_norm, mul_one]
    have h1 : 1 - r m = (2 : ℝ) ^ (-(m : ℤ) - 5) := by dsimp [r]; ring
    rw [h1]
    exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  · -- `exists_Pm`
    intro m δ hδ
    set ε' : ℝ := min (δ / 2) ((1 - r (m + 1)) / 2)
    have hε'_pos : 0 < ε' := lt_min (half_pos hδ) (half_pos (sub_pos.mpr (hr_lt1 (m + 1))))
    set r' : ℝ := 1 - ε'
    have hr'_lt1 : r' < 1 := by dsimp [r']; linarith
    have hr'_gt : r (m + 1) < r' := by
      have : ε' ≤ (1 - r (m + 1)) / 2 := min_le_right _ _
      dsimp [r']; linarith [hr_lt1 (m + 1)]
    have hr_m_lt_r' : r m < r' := lt_trans (hr_strict m) hr'_gt
    have hr'_pos : 0 < r' := lt_trans (hr_pos m) hr_m_lt_r'
    have h1mr'_lt_δ : 1 - r' < δ := by
      have : ε' ≤ δ / 2 := min_le_left _ _
      dsimp [r']; linarith
    have h1mr'_lt_pow : 1 - r' < (2 : ℝ) ^ (-(m : ℤ) - 4) := by
      have h1 : 1 - r' = ε' := by dsimp [r']; ring
      have h2 : ε' ≤ (1 - r (m + 1)) / 2 := min_le_right _ _
      have h3 : 1 - r (m + 1) = (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - 5) := by dsimp [r]; ring
      have h4 : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - 5) < (2 : ℝ) ^ (-(m : ℤ) - 4) :=
        zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      linarith [hr_lt1 (m + 1)]
    let P₁ : Set ℂ := (fun z : ℂ => (r' : ℂ) * z) '' K
    let P₂ : Set ℂ := seg (r m) r'
    have hmul_cont : Continuous (fun z : ℂ => (r' : ℂ) * z) := by fun_prop
    have hP₁_comp : IsCompact P₁ := hKcomp.image hmul_cont
    have hP₂_comp : IsCompact P₂ := isCompact_Icc.image hseg_cont
    have hP₁_conn : IsConnected P₁ := hKconn.image _ hmul_cont.continuousOn
    have hP₂_conn : IsConnected P₂ :=
      (isConnected_Icc hr_m_lt_r'.le).image _ hseg_cont.continuousOn
    have hinter : (P₁ ∩ P₂).Nonempty :=
      ⟨(r' : ℂ) * u, ⟨u, hu_K, rfl⟩, ⟨r', ⟨hr_m_lt_r'.le, le_rfl⟩, rfl⟩⟩
    refine ⟨P₁ ∪ P₂, hP₁_comp.union hP₂_comp,
      ⟨hP₁_conn.1.mono Set.subset_union_left, hP₁_conn.2.union' hinter hP₂_conn.2⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `P ⊆ unitDisc`
      rintro z (⟨w, hw, rfl⟩ | ⟨t, ht, rfl⟩)
      · rw [mem_unitDisc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos,
          mem_unitCircle.mp (hKsubT hw), mul_one]
        exact hr'_lt1
      · rw [mem_unitDisc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le (hr_pos m) ht.1), hu_norm, mul_one]
        exact lt_of_le_of_lt ht.2 hr'_lt1
    · -- `a m ∈ P`
      exact Set.mem_union_right P₁ ⟨r m, ⟨le_rfl, hr_m_lt_r'.le⟩, rfl⟩
    · -- `a (m + 1) ∈ P`
      exact Set.mem_union_right P₁ ⟨r (m + 1), ⟨(hr_strict m).le, hr'_gt.le⟩, rfl⟩
    · -- Distance from `P` to `L m` is `< δ`
      rintro z (⟨w, hw, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨w, Set.mem_union_left _ hw, ?_⟩
        have hsub : (r' : ℂ) * w - w = -(((1 - r' : ℝ) : ℂ) * w) := by push_cast; ring
        rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (sub_pos.mpr hr'_lt1), mem_unitCircle.mp (hKsubT hw), mul_one]
        exact h1mr'_lt_δ
      · refine ⟨(t : ℂ) * u, Set.mem_union_right K ⟨t, ⟨ht.1, le_trans ht.2 hr'_lt1.le⟩, rfl⟩, ?_⟩
        simpa using hδ
    · -- Distance from `P` to `K` is `≤ 2^(-m-3)`
      have h1mr_le : 1 - r m ≤ (2 : ℝ) ^ (-(m : ℤ) - 3) := by
        have h1 : 1 - r m = (2 : ℝ) ^ (-(m : ℤ) - 5) := by dsimp [r]; ring
        rw [h1]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      rintro z (⟨w, hw, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨w, hw, ?_⟩
        have hsub : (r' : ℂ) * w - w = -(((1 - r' : ℝ) : ℂ) * w) := by push_cast; ring
        rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (sub_pos.mpr hr'_lt1), mem_unitCircle.mp (hKsubT hw), mul_one]
        linarith
      · refine ⟨u, hu_K, ?_⟩
        have hsub : (t : ℂ) * u - u = -(((1 - t : ℝ) : ℂ) * u) := by push_cast; ring
        rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [ht.2, hr'_lt1]), hu_norm, mul_one]
        linarith [ht.1]
    · -- Distance from `K` to `P` is `< 2^(-m-4)`
      intro z hz
      refine ⟨(r' : ℂ) * z, Set.mem_union_left P₂ ⟨z, hz, rfl⟩, ?_⟩
      have hsub : z - (r' : ℂ) * z = ((1 - r' : ℝ) : ℂ) * z := by push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hr'_lt1), mem_unitCircle.mp (hKsubT hz), mul_one]
      exact h1mr'_lt_pow

/-- Every nonempty compact connected `K ⊆ 𝔻̄` not containing `𝕋` admits geometric data
`(a_m, L_m, b_m)` and connected approximants `P_m`. -/
theorem exists_geometryData {K : Set ℂ}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconn : IsConnected K)
    (hKdisc : K ⊆ closedUnitDisc) (hKcirc : ¬ unitCircle ⊆ K) :
    Nonempty (GeometryData K) := by
  have hnot : ∃ ζ ∈ unitCircle, ζ ∉ K := by
    by_contra h
    push Not at h
    exact hKcirc h
  obtain ⟨ζ, hζ_circ, hζ_not⟩ := hnot
  by_cases hmeet : (K ∩ unitDisc).Nonempty
  · obtain ⟨z₀, hz₀_K, hz₀_disc⟩ := hmeet
    exact exists_geometryData_case1 hKcomp hKconn hKdisc hζ_circ hζ_not hz₀_K hz₀_disc
  · have hKsubT : K ⊆ unitCircle := by
      intro z hz
      rw [mem_unitCircle]
      have hle : ‖z‖ ≤ 1 := mem_closedUnitDisc.mp (hKdisc hz)
      have hnlt : ¬ ‖z‖ < 1 := fun hlt => hmeet ⟨z, hz, mem_unitDisc.mpr hlt⟩
      linarith
    exact exists_geometryData_case2 hKne hKcomp hKconn hKsubT hζ_circ hζ_not

end GeometryConstruction

/-! ## Lemma 4.1: Polynomial Interpolation -/

section PolynomialInterpolation

/-- Steps 2–4 of Lemma 4.1: build a single basis polynomial `q_k` with
`q_k(aI + t) = t^k`, `(X - C c)^2 ∣ q_k`, and `sup_L |q_k| ≤ ε'`. -/
private lemma exists_basis_poly_lift
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : E →L[ℂ] E) {d k : ℕ} (hd : t ^ d = 0) (hk2 : 2 ≤ k)
    {L : Set ℂ} (hL : IsCompact L)
    {a c b : ℂ} (ha : a ∈ L) (hb : HasPathToOutside L b)
    (hpeak : ∀ z ∈ L, z ≠ a → ‖(a - b) / (z - b)‖ < 1)
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ q : Polynomial ℂ,
      Polynomial.aeval (a • (1 : E →L[ℂ] E) + t) q = t ^ k ∧
      ((Polynomial.X - Polynomial.C c) ^ 2 ∣ q) ∧
      (∀ z ∈ L, ‖q.eval z‖ ≤ ε') := by
  -- Note `b ∉ L`, hence `a ≠ b` and `z - b ≠ 0` for all `z ∈ L`.
  have hb_not_L : b ∉ L := by
    rcases hb with ⟨γ, _, hγ0, hγ_out, _⟩
    exact hγ0 ▸ hγ_out 0 (left_mem_Icc.mpr zero_le_one)
  have hab : a ≠ b := fun h => hb_not_L (h ▸ ha)
  have hzb_ne : ∀ z ∈ L, z - b ≠ 0 := fun z hz h => hb_not_L ((sub_eq_zero.mp h) ▸ hz)
  -- Step 2: construct `ℓ, s : Polynomial ℂ` with `(X - C a)^d ∣ (ℓ * s - (X - C a)^k)`,
  -- `(ℓ * s).eval a = 0`, and `(X - C c)^2 ∣ ℓ * s`.
  set p : Polynomial ℂ := (Polynomial.X - Polynomial.C a) ^ k
  have hex_ls : ∃ ℓ s : Polynomial ℂ,
      ((Polynomial.X - Polynomial.C a) ^ d ∣ ℓ * s - p) ∧
      (ℓ * s).eval a = 0 ∧
      ((Polynomial.X - Polynomial.C c) ^ 2 ∣ ℓ * s) := by
    by_cases hca : c = a
    · refine ⟨1, p, ?_, ?_, ?_⟩
      · simp
      · simp [p, zero_pow (by omega : k ≠ 0)]
      · rw [one_mul, hca]
        exact pow_dvd_pow (Polynomial.X - Polynomial.C a) hk2
    · set ℓ : Polynomial ℂ := (Polynomial.X - Polynomial.C c) ^ 2
      have hcop1 : IsCoprime (Polynomial.X - Polynomial.C c) (Polynomial.X - Polynomial.C a) := by
        have hne : c - a ≠ 0 := sub_ne_zero.mpr hca
        refine ⟨Polynomial.C (-(c - a)⁻¹), Polynomial.C (c - a)⁻¹, ?_⟩
        calc Polynomial.C (-(c - a)⁻¹) * (Polynomial.X - Polynomial.C c) +
              Polynomial.C (c - a)⁻¹ * (Polynomial.X - Polynomial.C a)
            = Polynomial.C ((c - a)⁻¹ * (c - a)) := by
              simp only [map_mul, map_sub, map_neg]
              ring
          _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
      have hcop : IsCoprime ℓ ((Polynomial.X - Polynomial.C a) ^ d) :=
        (hcop1.pow_left).pow_right
      rcases hcop with ⟨r, r', hrr'⟩
      refine ⟨ℓ, p * r, ?_, ?_, dvd_mul_right ℓ (p * r)⟩
      · refine ⟨-(p * r'), ?_⟩
        have h1 : ℓ * r - 1 = -(r' * (Polynomial.X - Polynomial.C a) ^ d) := by
          linear_combination hrr'
        calc ℓ * (p * r) - p = p * (ℓ * r - 1) := by ring
          _ = p * (-(r' * (Polynomial.X - Polynomial.C a) ^ d)) := by rw [h1]
          _ = (Polynomial.X - Polynomial.C a) ^ d * -(p * r') := by ring
      · simp only [Polynomial.eval_mul, p, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega : k ≠ 0),
          zero_mul, mul_zero]
  obtain ⟨ℓ, s, hls_dvd, hls_a, hls_c⟩ := hex_ls
  -- Step 3: peak sequence `H_N(z) = 1 - (1 - h(z)^N)^d`.
  let h : ℂ → ℂ := fun z => (a - b) / (z - b)
  let H : ℕ → ℂ → ℂ := fun N z => 1 - (1 - (h z) ^ N) ^ d
  have hh_le1 : ∀ z ∈ L, ‖h z‖ ≤ 1 := by
    intro z hz
    by_cases hza : z = a
    · rw [hza]
      dsimp [h]
      rw [div_self (sub_ne_zero.mpr hab), norm_one]
    · exact (hpeak z hz hza).le
  have hH_bd : ∀ N, ∀ z ∈ L, ‖H N z‖ ≤ 1 + (2 : ℝ) ^ d := by
    intro N z hz
    dsimp [H]
    have h1 : ‖1 - (h z) ^ N‖ ≤ 2 := by
      calc ‖1 - (h z) ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖(h z) ^ N‖ := norm_sub_le _ _
        _ = 1 + ‖h z‖ ^ N := by rw [norm_one, norm_pow]
        _ ≤ 1 + 1 ^ N := by
            have := pow_le_pow_left₀ (norm_nonneg (h z)) (hh_le1 z hz) N
            linarith
        _ = 2 := by norm_num
    calc ‖1 - (1 - (h z) ^ N) ^ d‖
        ≤ ‖(1 : ℂ)‖ + ‖(1 - (h z) ^ N) ^ d‖ := norm_sub_le _ _
      _ = 1 + ‖1 - (h z) ^ N‖ ^ d := by rw [norm_one, norm_pow]
      _ ≤ 1 + (2 : ℝ) ^ d := by
          linarith [pow_le_pow_left₀ (norm_nonneg _) h1 d]
  have hη_pos : 0 < ε' / 2 := half_pos hε'
  have hls_cont : Continuous (fun z : ℂ => (ℓ * s).eval z) := (ℓ * s).continuous
  have hden_pos : 0 < (1 + (2 : ℝ) ^ d) := by positivity
  obtain ⟨ρ, hρ_pos, hρ⟩ :=
    Metric.continuousAt_iff.mp hls_cont.continuousAt ((ε' / 2) / (1 + (2 : ℝ) ^ d))
      (div_pos hη_pos hden_pos)
  have hstep3 : ∃ N : ℕ, ∀ z ∈ L, ‖(ℓ * s).eval z * H N z‖ ≤ ε' / 2 := by
    set L' : Set ℂ := L ∩ {z : ℂ | ρ ≤ ‖z - a‖}
    have hL'_comp : IsCompact L' :=
      hL.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    rcases L'.eq_empty_or_nonempty with hL'_empty | hL'_ne
    · refine ⟨1, fun z hz => ?_⟩
      have hlt : ‖z - a‖ < ρ := by
        by_contra hge
        push Not at hge
        have : z ∈ L' := ⟨hz, hge⟩
        rw [hL'_empty] at this
        exact this
      have h1 : ‖(ℓ * s).eval z‖ < (ε' / 2) / (1 + (2 : ℝ) ^ d) := by
        have := hρ (by rwa [dist_eq_norm] : dist z a < ρ)
        simpa [dist_eq_norm, hls_a] using this
      rw [norm_mul]
      calc ‖(ℓ * s).eval z‖ * ‖H 1 z‖
          ≤ ((ε' / 2) / (1 + (2 : ℝ) ^ d)) * (1 + (2 : ℝ) ^ d) :=
            mul_le_mul h1.le (hH_bd 1 z hz) (norm_nonneg _) (div_nonneg hη_pos.le hden_pos.le)
        _ = ε' / 2 := div_mul_cancel₀ _ hden_pos.ne'
    · have hh_cont : ContinuousOn (fun z : ℂ => ‖h z‖) L' := by
        dsimp only [h]
        fun_prop (disch := intro z hz; exact hzb_ne z hz.1)
      obtain ⟨z₀, hz₀, hz₀_max⟩ := hL'_comp.exists_isMaxOn hL'_ne hh_cont
      set θ : ℝ := ‖h z₀‖
      have hθ0 : 0 ≤ θ := norm_nonneg _
      have hz₀_ne_a : z₀ ≠ a := by
        intro heq
        have h1 : ρ ≤ ‖z₀ - a‖ := hz₀.2
        rw [heq, sub_self, norm_zero] at h1
        linarith
      have hθ1 : θ < 1 := hpeak z₀ hz₀.1 hz₀_ne_a
      obtain ⟨z₁, _, hz₁_max⟩ := hL'_comp.exists_isMaxOn hL'_ne hls_cont.norm.continuousOn
      set M_ls : ℝ := ‖(ℓ * s).eval z₁‖
      have hM_ls_nonneg : 0 ≤ M_ls := norm_nonneg _
      set K_d : ℝ := M_ls * ((d : ℝ) * (2 : ℝ) ^ (d - 1))
      have hKd_nonneg : 0 ≤ K_d := by positivity
      have htend : Tendsto (fun N : ℕ => K_d * θ ^ N) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul K_d
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (ε' / 2) hη_pos
      refine ⟨N, fun z hz => ?_⟩
      by_cases hlt : ‖z - a‖ < ρ
      · have h1 : ‖(ℓ * s).eval z‖ < (ε' / 2) / (1 + (2 : ℝ) ^ d) := by
          have := hρ (by rwa [dist_eq_norm] : dist z a < ρ)
          simpa [dist_eq_norm, hls_a] using this
        rw [norm_mul]
        calc ‖(ℓ * s).eval z‖ * ‖H N z‖
            ≤ ((ε' / 2) / (1 + (2 : ℝ) ^ d)) * (1 + (2 : ℝ) ^ d) :=
              mul_le_mul h1.le (hH_bd N z hz) (norm_nonneg _) (div_nonneg hη_pos.le hden_pos.le)
          _ = ε' / 2 := div_mul_cancel₀ _ hden_pos.ne'
      · push Not at hlt
        have hzL' : z ∈ L' := ⟨hz, hlt⟩
        have hls_le : ‖(ℓ * s).eval z‖ ≤ M_ls := hz₁_max hzL'
        have hh_le_θ : ‖h z‖ ≤ θ := hz₀_max hzL'
        have hH_le : ‖H N z‖ ≤ (d : ℝ) * (2 : ℝ) ^ (d - 1) * θ ^ N := by
          have h1 : ‖(1 : ℂ)‖ ≤ 2 := by norm_num
          have h2 : ‖1 - (h z) ^ N‖ ≤ 2 := by
            calc ‖1 - (h z) ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖(h z) ^ N‖ := norm_sub_le _ _
              _ = 1 + ‖h z‖ ^ N := by rw [norm_one, norm_pow]
              _ ≤ 1 + 1 ^ N := by
                  linarith [pow_le_pow_left₀ (norm_nonneg (h z)) (hh_le1 z hz) N]
              _ = 2 := by norm_num
          have hpow := norm_pow_sub_pow_le h1 h2 d
          have hHeq : H N z = (1 : ℂ) ^ d - (1 - (h z) ^ N) ^ d := by
            simp [H]
          rw [hHeq]
          have hdiff : ‖(1 : ℂ) - (1 - (h z) ^ N)‖ = ‖h z‖ ^ N := by
            simp [norm_pow]
          rw [hdiff] at hpow
          calc ‖(1 : ℂ) ^ d - (1 - (h z) ^ N) ^ d‖
              ≤ (d : ℝ) * (2 : ℝ) ^ (d - 1) * ‖h z‖ ^ N := hpow
            _ ≤ (d : ℝ) * (2 : ℝ) ^ (d - 1) * θ ^ N :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg (h z)) hh_le_θ N) (by positivity)
        have hN' : K_d * θ ^ N < ε' / 2 := by
          have h0 := hN N le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
          exact h0
        rw [norm_mul]
        calc ‖(ℓ * s).eval z‖ * ‖H N z‖
            ≤ M_ls * ((d : ℝ) * (2 : ℝ) ^ (d - 1) * θ ^ N) :=
              mul_le_mul hls_le hH_le (norm_nonneg _) hM_ls_nonneg
          _ = K_d * θ ^ N := by dsimp [K_d]; ring
          _ ≤ ε' / 2 := hN'.le
  obtain ⟨N, hN_step3⟩ := hstep3
  -- Step 4: algebraic factorization `1 + (z - a)^d * (P_N(z) * (z - b)⁻¹^(N*d)) = H_N(z)`
  -- and uniform polynomial approximation via `pole_pushing_approx`.
  set Q_N : Polynomial ℂ :=
    ∑ j ∈ Finset.range N, (Polynomial.X - Polynomial.C b) ^ j * (Polynomial.C (a - b)) ^ (N - 1 - j)
  have hQN_id : (Polynomial.X - Polynomial.C a) * Q_N =
      (Polynomial.X - Polynomial.C b) ^ N - (Polynomial.C (a - b)) ^ N := by
    have hX : Polynomial.X - Polynomial.C a =
        (Polynomial.X - Polynomial.C b) - Polynomial.C (a - b) := by
      simp only [map_sub]; ring
    rw [hX]
    dsimp [Q_N]
    rw [mul_comm]
    exact geom_sum₂_mul (Polynomial.X - Polynomial.C b) (Polynomial.C (a - b)) N
  set P_N : Polynomial ℂ := -(Q_N ^ d)
  let G_N : ℂ → ℂ := fun z => P_N.eval z * (z - b)⁻¹ ^ (N * d)
  have hGN_id : ∀ z ∈ L, 1 + (z - a) ^ d * G_N z = H N z := by
    intro z hz
    have hzb := hzb_ne z hz
    have heval := congrArg (Polynomial.eval z) hQN_id
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at heval
    have hinner : ((z - a) * Q_N.eval z) * (z - b)⁻¹ ^ N = 1 - (h z) ^ N := by
      rw [heval, sub_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero N hzb)]
      dsimp [h]
      rw [div_pow, div_eq_mul_inv]
    have hpow : ((z - a) * Q_N.eval z * (z - b)⁻¹ ^ N) ^ d = (1 - (h z) ^ N) ^ d :=
      congrArg (· ^ d) hinner
    dsimp [G_N, P_N, H]
    simp only [Polynomial.eval_neg, Polynomial.eval_pow]
    have hmul_eq : (z - a) ^ d * (-(Q_N.eval z ^ d) * (z - b)⁻¹ ^ (N * d)) =
        -(((z - a) * Q_N.eval z * (z - b)⁻¹ ^ N) ^ d) := by
      rw [mul_pow, mul_pow, pow_mul]
      ring
    rw [hmul_eq, hpow]
    ring
  -- Bound `‖(ℓ * s * (X - C a)^d).eval z‖` and `‖P_N.eval z‖` on compact nonempty `L`.
  have hLne : L.Nonempty := ⟨a, ha⟩
  set R_poly : Polynomial ℂ := ℓ * s * (Polynomial.X - Polynomial.C a) ^ d
  obtain ⟨z₁, _, hz₁_max⟩ := hL.exists_isMaxOn hLne R_poly.continuous.norm.continuousOn
  obtain ⟨z₂, _, hz₂_max⟩ := hL.exists_isMaxOn hLne P_N.continuous.norm.continuousOn
  set M₁ : ℝ := ‖R_poly.eval z₁‖
  set M₂ : ℝ := ‖P_N.eval z₂‖
  have hM₁_nonneg : 0 ≤ M₁ := norm_nonneg _
  have hM₂_nonneg : 0 ≤ M₂ := norm_nonneg _
  have hM_pos : 0 < (M₁ + 1) * (M₂ + 1) := by positivity
  set δ_v : ℝ := (ε' / 2) / ((M₁ + 1) * (M₂ + 1))
  have hδ_v_pos : 0 < δ_v := div_pos hη_pos hM_pos
  obtain ⟨w, hw⟩ := pole_pushing_approx hL hb (N * d) hδ_v_pos
  set v : Polynomial ℂ := P_N * w
  set q : Polynomial ℂ := ℓ * s * (1 + (Polynomial.X - Polynomial.C a) ^ d * v)
  refine ⟨q, ?_, ?_, ?_⟩
  · -- `aeval (a • 1 + t) q = t ^ k`
    have haeval_Xa : Polynomial.aeval (a • (1 : E →L[ℂ] E) + t) (Polynomial.X - Polynomial.C a) = t := by
      simp [Algebra.algebraMap_eq_smul_one]
    have haeval_d :
        Polynomial.aeval (a • (1 : E →L[ℂ] E) + t) ((Polynomial.X - Polynomial.C a) ^ d) = 0 := by
      rw [map_pow, haeval_Xa, hd]
    have haeval_p : Polynomial.aeval (a • (1 : E →L[ℂ] E) + t) p = t ^ k := by
      dsimp [p]
      rw [map_pow, haeval_Xa]
    rcases hls_dvd with ⟨u_poly, hu_poly⟩
    have hq_sub_p : q - p = (Polynomial.X - Polynomial.C a) ^ d * (u_poly + ℓ * s * v) := by
      dsimp [q]
      linear_combination hu_poly
    have hdiff_zero : Polynomial.aeval (a • (1 : E →L[ℂ] E) + t) (q - p) = 0 := by
      rw [hq_sub_p, map_mul, haeval_d, zero_mul]
    rw [map_sub, sub_eq_zero] at hdiff_zero
    rw [hdiff_zero, haeval_p]
  · -- `(X - C c) ^ 2 ∣ q`
    exact dvd_mul_of_dvd_left hls_c _
  · -- `∀ z ∈ L, ‖q.eval z‖ ≤ ε'`
    intro z hz
    have hdecomp : q.eval z =
        (ℓ * s).eval z * H N z + R_poly.eval z * (v.eval z - G_N z) := by
      rw [← hGN_id z hz]
      dsimp [q, R_poly]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
    have hvG : ‖v.eval z - G_N z‖ ≤ M₂ * δ_v := by
      have h1 : v.eval z - G_N z = P_N.eval z * (w.eval z - (z - b)⁻¹ ^ (N * d)) := by
        dsimp [v, G_N]
        rw [Polynomial.eval_mul]
        ring
      rw [h1, norm_mul, norm_sub_rev]
      exact mul_le_mul (hz₂_max hz) (hw z hz) (norm_nonneg _) hM₂_nonneg
    rw [hdecomp]
    calc ‖(ℓ * s).eval z * H N z + R_poly.eval z * (v.eval z - G_N z)‖
        ≤ ‖(ℓ * s).eval z * H N z‖ + ‖R_poly.eval z * (v.eval z - G_N z)‖ := norm_add_le _ _
      _ = ‖(ℓ * s).eval z * H N z‖ + ‖R_poly.eval z‖ * ‖v.eval z - G_N z‖ := by
          rw [norm_mul (R_poly.eval z)]
      _ ≤ ε' / 2 + M₁ * (M₂ * δ_v) := by
          apply add_le_add (hN_step3 z hz)
          exact mul_le_mul (hz₁_max hz) hvG (norm_nonneg _) hM₁_nonneg
      _ ≤ ε' / 2 + (M₁ + 1) * (M₂ + 1) * δ_v := by
          have : M₁ * (M₂ * δ_v) ≤ (M₁ + 1) * (M₂ + 1) * δ_v := by nlinarith
          linarith
      _ = ε' / 2 + ε' / 2 := by
          dsimp [δ_v]
          rw [mul_div_cancel₀ _ hM_pos.ne']
      _ = ε' := add_halves ε'

/-- Lemma 4.1 (Polynomial interpolation): for any nilpotent operator `t` on a finite-dimensional
complex Hilbert space `E`, any compact `L ⊆ ℂ` with peak point `a ∈ L` via pole `b` having a path
to the outside, any `c : ℂ`, and any `ε > 0`, there exists a family of polynomials `q U`
(`U ∈ nilpBall t`) with uniformly bounded degrees and coefficients such that `q U (aI + t) = U`,
`(X - C c)^2 ∣ q U`, and `sup_L |q U| ≤ ε`. -/
theorem polynomial_interpolation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (t : E →L[ℂ] E) (hnilp : ∃ n : ℕ, t ^ n = 0)
    {L : Set ℂ} (hL : IsCompact L)
    {a c b : ℂ} (ha : a ∈ L) (hb : HasPathToOutside L b)
    (hpeak : ∀ z ∈ L, z ≠ a → ‖(a - b) / (z - b)‖ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (D_deg : ℕ) (M_coeff : ℝ) (q : (E →L[ℂ] E) → Polynomial ℂ),
      0 ≤ M_coeff ∧
      ∀ U ∈ nilpBall t,
        (q U).natDegree ≤ D_deg ∧
        (∀ j, ‖(q U).coeff j‖ ≤ M_coeff) ∧
        Polynomial.aeval (a • (1 : E →L[ℂ] E) + t) (q U) = U ∧
        ((Polynomial.X - Polynomial.C c) ^ 2 ∣ q U) ∧
        (∀ z ∈ L, ‖(q U).eval z‖ ≤ ε) := by
  -- Degenerate case `t^2 = 0`: `nilpBall t = {0}`.
  by_cases ht2 : t ^ 2 = 0
  · refine ⟨0, 0, fun _ => 0, le_rfl, ?_⟩
    intro U hU
    rcases hU with ⟨⟨p, rfl⟩, _⟩
    rw [ht2, zero_mul]
    exact ⟨by simp, by simp, by simp, dvd_zero _, fun z _ => by simp [hε.le]⟩
  -- Non-degenerate case: let `d` be the minimal nilpotency index; then `3 ≤ d`.
  classical
  set d : ℕ := Nat.find hnilp
  have htd : t ^ d = 0 := Nat.find_spec hnilp
  have ht_min : ∀ m < d, t ^ m ≠ 0 := fun m hm => Nat.find_min hnilp hm
  have hd3 : 3 ≤ d := by
    by_contra hlt
    have hd_le2 : d ≤ 2 := by omega
    have : t ^ 2 = 0 := by
      have h2 : (2 : ℕ) = d + (2 - d) := by omega
      rw [h2, pow_add, htd, zero_mul]
    exact ht2 this
  -- Step 1: linear independence of `t^2, ..., t^{d-1}`.
  let basisVec : Fin (d - 2) → (E →L[ℂ] E) := fun i => t ^ (i.1 + 2)
  have hli : LinearIndependent ℂ basisVec := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    by_contra hne
    push Not at hne
    have hex : ∃ n : ℕ, ∃ hn : n < d - 2, f ⟨n, hn⟩ ≠ 0 := by
      rcases hne with ⟨i, hi⟩
      exact ⟨i.1, i.2, hi⟩
    set m : ℕ := Nat.find hex
    have hm_spec : ∃ hm : m < d - 2, f ⟨m, hm⟩ ≠ 0 := Nat.find_spec hex
    obtain ⟨hm_lt, hfm_ne⟩ := hm_spec
    have hm_min : ∀ j < m, ∀ hj : j < d - 2, f ⟨j, hj⟩ = 0 := by
      intro j hj hjd
      by_contra hfj
      exact Nat.find_min hex hj ⟨hjd, hfj⟩
    set e : ℕ := d - 1 - (m + 2)
    have hmul0 : (∑ i : Fin (d - 2), f i • basisVec i) * t ^ e = 0 := by
      rw [hf, zero_mul]
    rw [Finset.sum_mul] at hmul0
    have hterm : ∀ i : Fin (d - 2),
        (f i • basisVec i) * t ^ e =
        if i = ⟨m, hm_lt⟩ then f ⟨m, hm_lt⟩ • t ^ (d - 1) else 0 := by
      intro i
      split_ifs with hi
      · subst hi
        dsimp [basisVec]
        rw [smul_mul_assoc, ← pow_add]
        have : m + 2 + e = d - 1 := by omega
        rw [this]
      · rcases lt_or_gt_of_ne (fun h : i.1 = m => hi (Fin.ext h)) with hlt | hgt
        · rw [hm_min i.1 hlt i.2, zero_smul, zero_mul]
        · dsimp [basisVec]
          rw [smul_mul_assoc, ← pow_add]
          have hge : d ≤ i.1 + 2 + e := by omega
          have hpow : t ^ (i.1 + 2 + e) = 0 := by
            have hsum : i.1 + 2 + e = d + (i.1 + 2 + e - d) := by omega
            rw [hsum, pow_add, htd, zero_mul]
          rw [hpow, smul_zero]
    simp_rw [hterm] at hmul0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hmul0
    have htdm1 : t ^ (d - 1) = 0 := (smul_eq_zero.mp hmul0).resolve_left hfm_ne
    exact ht_min (d - 1) (by omega) htdm1
  -- Subspace `W = span {t^2, ..., t^{d-1}}` with basis `B`.
  let W : Submodule ℂ (E →L[ℂ] E) := Submodule.span ℂ (Set.range basisVec)
  let B : Module.Basis (Fin (d - 2)) ℂ W := Module.Basis.span hli
  have hW_fd : FiniteDimensional ℂ W := Module.Finite.of_basis B
  -- Every `U ∈ nilpBall t` lies in `W`.
  have hnilp_mem_W : ∀ U ∈ nilpBall t, U ∈ W := by
    intro U hU
    rcases hU with ⟨⟨p, rfl⟩, _⟩
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    apply Submodule.sum_mem
    intro j _
    rw [mul_smul_comm, ← pow_add]
    by_cases hj : 2 + j < d
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨⟨j, by omega⟩, ?_⟩
      dsimp [basisVec]
      rw [Nat.add_comm]
    · have hpow : t ^ (2 + j) = 0 := by
        have hsum : 2 + j = d + (2 + j - d) := by omega
        rw [hsum, pow_add, htd, zero_mul]
      rw [hpow, smul_zero]
      exact W.zero_mem
  -- Bound on coordinate functionals `B.coord i : W →ₗ[ℂ] ℂ`.
  have hcoord_bd : ∀ i : Fin (d - 2), ∃ C : ℝ, 0 < C ∧ ∀ u : W, ‖B.repr u i‖ ≤ C * ‖u‖ := by
    intro i
    have hf_cont : Continuous (B.coord i) := (B.coord i).continuous_of_finiteDimensional
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := (0 : W))) 1 zero_lt_one
    refine ⟨2 / δ, by positivity, fun u => ?_⟩
    by_cases hu0 : u = 0
    · subst hu0
      have h0 : B.repr 0 i = 0 := by
        rw [← Module.Basis.coord_apply]
        exact LinearMap.map_zero (B.coord i)
      rw [h0, norm_zero]
      positivity
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      set r : ℝ := δ / (2 * ‖u‖)
      have hr_pos : 0 < r := by positivity
      set s_vec : W := (r : ℂ) • u
      have hs_dist : dist s_vec 0 < δ := by
        rw [dist_zero_right]
        change ‖(r : ℂ) • (u : E →L[ℂ] E)‖ < δ
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        change r * ‖u‖ < δ
        have heq : δ / (2 * ‖u‖) * ‖u‖ = δ / 2 := by field_simp [hu_pos.ne']
        change δ / (2 * ‖u‖) * ‖u‖ < δ
        rw [heq]
        linarith
      have h1 : dist (B.coord i s_vec) (B.coord i 0) < 1 := hδ hs_dist
      rw [map_zero, dist_zero_right] at h1
      have h2 : B.coord i s_vec = (r : ℂ) * B.repr u i := by
        dsimp [s_vec]
        rw [map_smul, smul_eq_mul, Module.Basis.coord_apply]
      rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] at h1
      have h3 : ‖B.repr u i‖ < (2 / δ) * ‖u‖ := by
        have hmul := (lt_div_iff₀' hr_pos).mpr h1
        have heq : 1 / r = (2 / δ) * ‖u‖ := by
          dsimp [r]
          field_simp [hδ_pos.ne', hu_pos.ne']
        linarith
      exact h3.le
  choose C_coord hC_coord_pos hC_coord_le using hcoord_bd
  set C₀ : ℝ := 1 + ∑ i : Fin (d - 2), C_coord i
  have hC₀_ge1 : 1 ≤ C₀ := by
    have hsum : 0 ≤ ∑ i : Fin (d - 2), C_coord i :=
      Finset.sum_nonneg (fun i _ => (hC_coord_pos i).le)
    linarith
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀_ge1
  have hcoord_le : ∀ (u : W), ‖(u : E →L[ℂ] E)‖ ≤ 1 → ∀ i : Fin (d - 2), ‖B.repr u i‖ ≤ C₀ := by
    intro u hu i
    have h1 : ‖B.repr u i‖ ≤ C_coord i * ‖u‖ := hC_coord_le i u
    have hnorm_u : ‖u‖ ≤ 1 := hu
    have h2 : C_coord i ≤ C₀ := by
      have hle : C_coord i ≤ ∑ j : Fin (d - 2), C_coord j :=
        Finset.single_le_sum (fun j _ => (hC_coord_pos j).le) (Finset.mem_univ i)
      linarith
    calc ‖B.repr u i‖ ≤ C_coord i * ‖u‖ := h1
      _ ≤ C_coord i * 1 := mul_le_mul_of_nonneg_left hnorm_u (hC_coord_pos i).le
      _ = C_coord i := mul_one _
      _ ≤ C₀ := h2
  -- Build basis polynomials `q_i` via `exists_basis_poly_lift`.
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set ε' : ℝ := ε / ((d : ℝ) * C₀)
  have hε'_pos : 0 < ε' := div_pos hε (mul_pos hd_pos hC₀_pos)
  have hbasis_lift : ∀ i : Fin (d - 2), ∃ qi : Polynomial ℂ,
      Polynomial.aeval (a • (1 : E →L[ℂ] E) + t) qi = basisVec i ∧
      ((Polynomial.X - Polynomial.C c) ^ 2 ∣ qi) ∧
      (∀ z ∈ L, ‖qi.eval z‖ ≤ ε') := by
    intro i
    exact exists_basis_poly_lift t htd (by omega : 2 ≤ i.1 + 2) hL ha hb hpeak hε'_pos
  choose q_basis hq_aeval hq_dvd hq_sup using hbasis_lift
  -- Define `D_deg`, `M_coeff`, and `q U`.
  set D_deg : ℕ := Finset.univ.sup (fun i : Fin (d - 2) => (q_basis i).natDegree)
  set M_coeff : ℝ := C₀ * ∑ i : Fin (d - 2), ∑ m ∈ (q_basis i).support, ‖(q_basis i).coeff m‖
  let q : (E →L[ℂ] E) → Polynomial ℂ := fun U =>
    if h : U ∈ W then ∑ i : Fin (d - 2), (B.repr ⟨U, h⟩ i) • q_basis i else 0
  have hM_nonneg : 0 ≤ M_coeff := by
    apply mul_nonneg hC₀_pos.le
    apply Finset.sum_nonneg
    intro i _
    exact Finset.sum_nonneg (fun m _ => norm_nonneg _)
  refine ⟨D_deg, M_coeff, q, hM_nonneg, ?_⟩
  intro U hU
  have hUW : U ∈ W := hnilp_mem_W U hU
  have hU_norm : ‖U‖ ≤ 1 := hU.2
  set u : W := ⟨U, hUW⟩
  have hqU : q U = ∑ i : Fin (d - 2), (B.repr u i) • q_basis i := by
    simp only [q, hUW, ↓reduceDIte, u]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Degree bound
    rw [hqU]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    exact (Polynomial.natDegree_smul_le _ _).trans
      (Finset.le_sup (f := fun i : Fin (d - 2) => (q_basis i).natDegree) (Finset.mem_univ i))
  · -- Coefficient bound
    intro j
    rw [hqU]
    have hcoeff : (∑ i : Fin (d - 2), (B.repr u i) • q_basis i).coeff j =
        ∑ i : Fin (d - 2), ((B.repr u i) • q_basis i).coeff j := by
      change (Polynomial.lcoeff ℂ j) _ = _
      exact map_sum (Polynomial.lcoeff ℂ j) _ _
    rw [hcoeff]
    calc ‖∑ i : Fin (d - 2), ((B.repr u i) • q_basis i).coeff j‖
        ≤ ∑ i : Fin (d - 2), ‖((B.repr u i) • q_basis i).coeff j‖ := norm_sum_le _ _
      _ = ∑ i : Fin (d - 2), ‖B.repr u i‖ * ‖(q_basis i).coeff j‖ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, norm_mul]
      _ ≤ ∑ i : Fin (d - 2), C₀ * ∑ m ∈ (q_basis i).support, ‖(q_basis i).coeff m‖ := by
          apply Finset.sum_le_sum
          intro i _
          have hcj_le : ‖(q_basis i).coeff j‖ ≤ ∑ m ∈ (q_basis i).support, ‖(q_basis i).coeff m‖ := by
            by_cases hj : j ∈ (q_basis i).support
            · exact Finset.single_le_sum (fun m _ => norm_nonneg _) hj
            · rw [Polynomial.notMem_support_iff.mp hj, norm_zero]
              exact Finset.sum_nonneg (fun m _ => norm_nonneg _)
          exact mul_le_mul (hcoord_le u hU_norm i) hcj_le (norm_nonneg _) hC₀_pos.le
      _ = M_coeff := by rw [← Finset.mul_sum]
  · -- `aeval (a • 1 + t) (q U) = U`
    rw [hqU, map_sum]
    have hsum : ∑ i : Fin (d - 2), Polynomial.aeval (a • (1 : E →L[ℂ] E) + t)
        ((B.repr u i) • q_basis i) = ∑ i : Fin (d - 2), (B.repr u i) • basisVec i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hq_aeval i]
    rw [hsum]
    have hrepr := B.sum_repr u
    have hcoe := congrArg W.subtype hrepr
    rw [map_sum] at hcoe
    simp only [Submodule.coe_subtype, SetLike.val_smul] at hcoe
    have hBi : ∀ i : Fin (d - 2), (B i : E →L[ℂ] E) = basisVec i := fun i =>
      congrArg Subtype.val (Module.Basis.span_apply hli i)
    simp_rw [hBi] at hcoe
    exact hcoe
  · -- `(X - C c) ^ 2 ∣ q U`
    rw [hqU]
    apply Finset.dvd_sum
    intro i _
    rw [Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (hq_dvd i) _
  · -- `∀ z ∈ L, ‖(q U).eval z‖ ≤ ε`
    intro z hz
    rw [hqU]
    have hev : (∑ i : Fin (d - 2), (B.repr u i) • q_basis i).eval z =
        ∑ i : Fin (d - 2), ((B.repr u i) • q_basis i).eval z := by
      change (Polynomial.evalRingHom z) _ = _
      exact map_sum (Polynomial.evalRingHom z) _ _
    rw [hev]
    calc ‖∑ i : Fin (d - 2), ((B.repr u i) • q_basis i).eval z‖
        ≤ ∑ i : Fin (d - 2), ‖((B.repr u i) • q_basis i).eval z‖ := norm_sum_le _ _
      _ = ∑ i : Fin (d - 2), ‖B.repr u i‖ * ‖(q_basis i).eval z‖ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Polynomial.eval_smul, smul_eq_mul, norm_mul]
      _ ≤ ∑ _i : Fin (d - 2), C₀ * ε' := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul (hcoord_le u hU_norm i) (hq_sup i z hz) (norm_nonneg _) hC₀_pos.le
      _ = ((d - 2 : ℕ) : ℝ) * (C₀ * ε') := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (d : ℝ) * (C₀ * ε') := by
          apply mul_le_mul_of_nonneg_right
          · exact Nat.cast_le.mpr (Nat.sub_le d 2)
          · positivity
      _ = ε := by
          dsimp [ε']
          field_simp [hd_pos.ne', hC₀_pos.ne']

end PolynomialInterpolation

end SpectraTransitive
