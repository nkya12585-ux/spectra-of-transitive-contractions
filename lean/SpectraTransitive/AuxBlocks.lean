import SpectraTransitive.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3, Lemma 3.2: Auxiliary Blocks for the Interval `[0, 1]`

This module formalizes Section 3 (Lemma 3.2) of *Spectra of Transitive Contractions
and Halmos's Third Problem*:
- The strip thickness `stripThickness` (`b(α) = 2^α - 1 + 2^α sin(πα/2)`)
- Fractional binomial coefficients `fracBinomCoeff` and the analytic function
  `fAlpha α z = 1 - (1 - z)^α = ∑_{k ≥ 1} a_k z^k` on `𝔻̄`
- Strip distance estimate (Eq. 3.3): `dist(r f_α(z), [0, 1]) ≤ b(α)` for `0 ≤ r ≤ 1, ‖z‖ ≤ 1`
- The finite-dimensional forward shift `forwardShift` (`J_ℓ`) and Toeplitz compressions
  `toeplitzOp` on `EuclideanSpace ℂ (Fin ℓ)` with operator norm, self-adjointness,
  positivity, and disc-algebra multiplicativity bounds
- Existence of auxiliary blocks `auxBlock_exists` (including the resolvent estimate for
  Appendix B) and Lemma 3.2 `lemma_aux_blocks`.
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace BigOperators
open Filter Metric Set Polynomial ContinuousLinearMap

namespace SpectraTransitive

/-! ### Section 1: Strip thickness `b(α)` -/

/-- The strip thickness `b(α) = 2^α - 1 + 2^α sin(π α / 2)`. -/
def stripThickness (α : ℝ) : ℝ :=
  (2 : ℝ) ^ α - 1 + (2 : ℝ) ^ α * Real.sin (Real.pi * α / 2)

/-- For `α ∈ (0, 1)`, `b(α) > 0`. -/
theorem stripThickness_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < stripThickness α := by
  unfold stripThickness
  have h1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα.1
  have h2 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hsin : 0 < Real.sin (Real.pi * α / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity [Real.pi_pos, hα.1]
    · have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith [hα.2]
  have hmul : 0 < (2 : ℝ) ^ α * Real.sin (Real.pi * α / 2) := mul_pos h2 hsin
  linarith

/-- As `α → 0⁺`, `b(α) → 0`. -/
theorem tendsto_stripThickness_zero :
    Tendsto stripThickness (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : Continuous stripThickness := by
    unfold stripThickness
    fun_prop
  have h0 : stripThickness 0 = 0 := by
    simp [stripThickness]
  have hlim : Tendsto stripThickness (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  exact hlim.mono_left nhdsWithin_le_nhds

/-! ### Section 2: Fractional binomial coefficients and tail estimates -/

/-- Helper: product monotonicity on `ℝ` for nonnegative factors. -/
private lemma real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hps (hfa.trans hfga)

/-- The product `∏_{j=1}^n (1 - α / j)` representing the tail `∑_{k > n} a_k`. -/
def prodTerm (α : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n, (1 - α / (j : ℝ))

/-- The fractional binomial coefficients `a_k` of `f_α(z) = 1 - (1 - z)^α = ∑_{k ≥ 1} a_k z^k`. -/
def fracBinomCoeff (α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else prodTerm α (k - 1) - prodTerm α k

@[simp] lemma prodTerm_zero (α : ℝ) : prodTerm α 0 = 1 := by
  simp [prodTerm]

lemma prodTerm_succ (α : ℝ) (n : ℕ) :
    prodTerm α (n + 1) = prodTerm α n * (1 - α / ((n + 1 : ℕ) : ℝ)) := by
  unfold prodTerm
  have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h, Finset.prod_insert]
  · ring
  · simp

lemma prodTerm_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    0 < prodTerm α n := by
  unfold prodTerm
  apply Finset.prod_pos
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
  have hdiv : α / (j : ℝ) < 1 := by
    rw [div_lt_one hjpos]
    linarith [hα.2]
  linarith

lemma prodTerm_le_one {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    prodTerm α n ≤ 1 := by
  unfold prodTerm
  calc ∏ j ∈ Finset.Icc 1 n, (1 - α / (j : ℝ))
      ≤ ∏ _j ∈ Finset.Icc 1 n, (1 : ℝ) := by
        apply real_prod_le_prod
        · intro j hj
          rw [Finset.mem_Icc] at hj
          have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
          have hdiv : α / (j : ℝ) ≤ 1 := by
            rw [div_le_one hjpos]
            linarith [hα.2]
          linarith
        · intro j hj
          rw [Finset.mem_Icc] at hj
          have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
          have hdiv : 0 ≤ α / (j : ℝ) := div_nonneg hα.1.le hjpos.le
          linarith
    _ = 1 := by simp

@[simp] lemma fracBinomCoeff_zero (α : ℝ) : fracBinomCoeff α 0 = 0 := by
  simp [fracBinomCoeff]

lemma fracBinomCoeff_succ (α : ℝ) (n : ℕ) :
    fracBinomCoeff α (n + 1) = prodTerm α n * (α / ((n + 1 : ℕ) : ℝ)) := by
  simp only [fracBinomCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [prodTerm_succ]
  ring

@[simp] lemma fracBinomCoeff_one (α : ℝ) : fracBinomCoeff α 1 = α := by
  simpa using fracBinomCoeff_succ α 0

lemma fracBinomCoeff_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < fracBinomCoeff α k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [fracBinomCoeff_succ]
  have hp := prodTerm_pos hα n
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  exact mul_pos hp (div_pos hα.1 hn)

lemma fracBinomCoeff_nonneg {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    0 ≤ fracBinomCoeff α k := by
  cases k with
  | zero => simp
  | succ n => exact (fracBinomCoeff_pos hα (Nat.succ_pos n)).le

lemma fracBinomCoeff_le_one {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    fracBinomCoeff α k ≤ 1 := by
  cases k with
  | zero => simp
  | succ n =>
    simp only [fracBinomCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := prodTerm_le_one hα n
    have h2 := prodTerm_pos hα (n + 1)
    linarith

/-- Telescoping partial sum: `∑_{k=0}^{N} a_k = 1 - prodTerm α N`. -/
lemma sum_range_fracBinomCoeff (α : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), fracBinomCoeff α k = 1 - prodTerm α N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [fracBinomCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

lemma sum_Icc_fracBinomCoeff (α : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, fracBinomCoeff α k = 1 - prodTerm α N := by
  have h1 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h := sum_range_fracBinomCoeff α N
  rw [h1, Finset.sum_insert (by simp), fracBinomCoeff_zero, zero_add] at h
  exact h

/-- Recurrence: `(k + 1) * a_{k+1} = (k - α) * a_k` for `k ≥ 1`. -/
lemma fracBinomCoeff_recurrence (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) * fracBinomCoeff α (k + 1) = ((k : ℝ) - α) * fracBinomCoeff α k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [fracBinomCoeff_succ, fracBinomCoeff_succ, prodTerm_succ]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hm1, hm2]

/-- Harmonic sum lower bound: `log (N + 1) ≤ ∑_{j=1}^N 1/j`. -/
lemma log_add_one_le_harmonic (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hratio : 0 < (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) := div_pos hn2 hn1
    have hlog_step : Real.log (((n + 1 : ℕ) : ℝ) + 1) - Real.log ((n : ℝ) + 1) ≤
        (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hn2.ne' hn1.ne']
      calc Real.log ((((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1))
          ≤ (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) - 1 := Real.log_le_sub_one_of_pos hratio
        _ = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            push_cast
            field_simp [hn1.ne']
            ring
    linarith

/-- Tail estimate: `prodTerm α N ≤ (N + 1)^(-α)` for `α ∈ (0, 1)`. -/
lemma prodTerm_le_rpow {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    prodTerm α N ≤ ((N : ℝ) + 1) ^ (-α) := by
  have h1 : prodTerm α N ≤ ∏ j ∈ Finset.Icc 1 N, Real.exp (-α / (j : ℝ)) := by
    unfold prodTerm
    apply real_prod_le_prod
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have hdiv : α / (j : ℝ) ≤ 1 := by
        rw [div_le_one hjpos]
        linarith [hα.2]
      linarith
    · intro j _
      calc 1 - α / (j : ℝ) = -α / (j : ℝ) + 1 := by ring
        _ ≤ Real.exp (-α / (j : ℝ)) := Real.add_one_le_exp _
  have h2 : ∏ j ∈ Finset.Icc 1 N, Real.exp (-α / (j : ℝ)) =
      Real.exp (-α * ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ)) := by
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h3 : -α * ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) ≤ Real.log ((N : ℝ) + 1) * (-α) := by
    have hlog := log_add_one_le_harmonic N
    nlinarith [hα.1]
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  calc prodTerm α N
      ≤ Real.exp (-α * ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ)) := h2 ▸ h1
    _ ≤ Real.exp (Real.log ((N : ℝ) + 1) * (-α)) := Real.exp_le_exp.mpr h3
    _ = ((N : ℝ) + 1) ^ (-α) := (Real.rpow_def_of_pos hpos (-α)).symm

/-- `prodTerm α N → 0` as `N → ∞`. -/
lemma tendsto_prodTerm_zero {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (prodTerm α) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (-α)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-α)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hα.1
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    exact h1.comp h2
  exact squeeze_zero (fun N => (prodTerm_pos hα N).le) (prodTerm_le_rpow hα) hrpow

/-- The coefficients `fracBinomCoeff α` have sum `1`. -/
lemma hasSum_fracBinomCoeff {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fracBinomCoeff α) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fracBinomCoeff_nonneg hα)]
  have hshift : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), fracBinomCoeff α k) atTop (𝓝 1) := by
    simp_rw [sum_range_fracBinomCoeff]
    simpa using tendsto_const_nhds.sub (tendsto_prodTerm_zero hα)
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

lemma summable_fracBinomCoeff {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fracBinomCoeff α) :=
  (hasSum_fracBinomCoeff hα).summable

lemma tsum_fracBinomCoeff {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' k : ℕ, fracBinomCoeff α k = 1 :=
  (hasSum_fracBinomCoeff hα).tsum_eq

/-! ### Section 3: The function `fAlpha` and the strip distance estimate (Eq. 3.3) -/

/-- The analytic function `f_α(z) = ∑_{k=1}^∞ a_k z^k = 1 - (1 - z)^α` on `𝔻̄`. -/
def fAlpha (α : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (fracBinomCoeff α k : ℂ) * z ^ k

lemma summable_fAlpha_terms {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun k : ℕ => (fracBinomCoeff α k : ℂ) * z ^ k) := by
  apply Summable.of_norm_bounded (g := fracBinomCoeff α) (summable_fracBinomCoeff hα)
  intro k
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fracBinomCoeff_nonneg hα k), norm_pow]
  have hpow : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  nlinarith [fracBinomCoeff_nonneg hα k]

lemma tendstoUniformlyOn_fAlpha_partialSums {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    TendstoUniformlyOn
      (fun n z => ∑ k ∈ Finset.range n, (fracBinomCoeff α k : ℂ) * z ^ k)
      (fAlpha α) atTop (Metric.closedBall (0 : ℂ) 1) := by
  have h := tendstoUniformlyOn_tsum (summable_fracBinomCoeff hα)
    (f := fun k (z : ℂ) => (fracBinomCoeff α k : ℂ) * z ^ k)
    (s := Metric.closedBall (0 : ℂ) 1) (by
      intro k z hz
      rw [mem_closedBall_zero_iff] at hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fracBinomCoeff_nonneg hα k), norm_pow]
      have hpow : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
      nlinarith [fracBinomCoeff_nonneg hα k])
  intro u hu
  exact Filter.tendsto_finset_range.eventually (h u hu)

/-- `fAlpha α` is continuous on the closed unit disc `𝔻̄`. -/
theorem fAlpha_continuousOn {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fAlpha α) (Metric.closedBall (0 : ℂ) 1) := by
  apply (tendstoUniformlyOn_fAlpha_partialSums hα).continuousOn
  apply Eventually.frequently
  filter_upwards with n
  apply Continuous.continuousOn
  fun_prop

lemma fAlpha_zero (α : ℝ) : fAlpha α 0 = 0 := by
  unfold fAlpha
  have : (fun k : ℕ => (fracBinomCoeff α k : ℂ) * (0 : ℂ) ^ k) = fun _ => 0 := by
    ext k
    cases k with
    | zero => simp
    | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  rw [this, tsum_zero]

lemma norm_fAlpha_le_one {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖fAlpha α z‖ ≤ 1 := by
  unfold fAlpha
  calc ‖∑' k : ℕ, (fracBinomCoeff α k : ℂ) * z ^ k‖
      ≤ ∑' k : ℕ, ‖(fracBinomCoeff α k : ℂ) * z ^ k‖ :=
        norm_tsum_le_tsum_norm (summable_fAlpha_terms hα hz).norm
    _ ≤ ∑' k : ℕ, fracBinomCoeff α k := by
        apply Summable.tsum_le_tsum _ (summable_fAlpha_terms hα hz).norm (summable_fracBinomCoeff hα)
        intro k
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fracBinomCoeff_nonneg hα k), norm_pow]
        have hpow : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
        nlinarith [fracBinomCoeff_nonneg hα k]
    _ = 1 := tsum_fracBinomCoeff hα

/-- Helper: `∑ (k + 1) r^k` is summable for `0 ≤ r < 1`. -/
private lemma summable_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ k) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h1 : Summable (fun k : ℕ => (k : ℝ) * r ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h2 : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
  convert h1.add h2 using 1
  ext k
  push_cast
  ring

/-- Termwise derivative of `fAlpha α` on the open unit disc `𝔻`. -/
lemma hasDerivAt_fAlpha {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fAlpha α)
      (∑' k : ℕ, (fracBinomCoeff α (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) * z ^ k) z := by
  let f : ℕ → ℂ → ℂ := fun n w => ∑ k ∈ Finset.range n, (fracBinomCoeff α k : ℂ) * w ^ k
  let f' : ℕ → ℂ → ℂ := fun n w =>
    ∑ k ∈ Finset.range n, (fracBinomCoeff α k : ℂ) * (k : ℂ) * w ^ (k - 1)
  let g' : ℂ → ℂ := fun w =>
    ∑' k : ℕ, (fracBinomCoeff α k : ℂ) * (k : ℂ) * w ^ (k - 1)
  have hg'_eq : g' z = ∑' k : ℕ, (fracBinomCoeff α (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) * z ^ k := by
    have hsum : Summable (fun k : ℕ => (fracBinomCoeff α k : ℂ) * (k : ℂ) * z ^ (k - 1)) := by
      have hgeom : Summable (fun k : ℕ => (k : ℝ) * ‖z‖ ^ (k - 1)) := by
        rw [← summable_nat_add_iff 1]
        simpa using summable_succ_mul_pow (norm_nonneg z) hz
      apply Summable.of_norm_bounded hgeom
      intro k
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (fracBinomCoeff_nonneg hα k),
        Complex.norm_natCast, norm_pow]
      have hle : fracBinomCoeff α k ≤ 1 := fracBinomCoeff_le_one hα k
      have hnn : 0 ≤ (k : ℝ) * ‖z‖ ^ (k - 1) := by positivity
      calc fracBinomCoeff α k * (k : ℝ) * ‖z‖ ^ (k - 1)
          = fracBinomCoeff α k * ((k : ℝ) * ‖z‖ ^ (k - 1)) := by ring
        _ ≤ 1 * ((k : ℝ) * ‖z‖ ^ (k - 1)) := mul_le_mul_of_nonneg_right hle hnn
        _ = (k : ℝ) * ‖z‖ ^ (k - 1) := one_mul _
    rw [show g' z = ∑' k : ℕ, (fracBinomCoeff α k : ℂ) * (k : ℂ) * z ^ (k - 1) from rfl]
    rw [hsum.tsum_eq_zero_add]
    simp
  rw [← hg'_eq]
  apply hasDerivAt_of_tendstoLocallyUniformlyOn (l := atTop) (f := f) (f' := f')
    (s := Metric.ball (0 : ℂ) 1) isOpen_ball
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_comp
    obtain ⟨R, hR_pos, hR_lt, hK_ball⟩ : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ K ⊆ Metric.closedBall 0 R := by
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨1 / 2, by norm_num, by norm_num, empty_subset _⟩
      · obtain ⟨w₀, hw₀K, hw₀max⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
        have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hK_sub hw₀K)
        refine ⟨(‖w₀‖ + 1) / 2, by linarith [norm_nonneg w₀], by linarith, ?_⟩
        intro w hw
        rw [mem_closedBall_zero_iff]
        have : ‖w‖ ≤ ‖w₀‖ := hw₀max hw
        linarith
    have hgeom : Summable (fun k : ℕ => (k : ℝ) * R ^ (k - 1)) := by
      rw [← summable_nat_add_iff 1]
      simpa using summable_succ_mul_pow hR_pos.le hR_lt
    have hunif := tendstoUniformlyOn_tsum hgeom
      (f := fun k (w : ℂ) => (fracBinomCoeff α k : ℂ) * (k : ℂ) * w ^ (k - 1))
      (s := K) (by
        intro k w hw
        have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp (hK_ball hw)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (fracBinomCoeff_nonneg hα k),
          Complex.norm_natCast, norm_pow]
        have hle : fracBinomCoeff α k ≤ 1 := fracBinomCoeff_le_one hα k
        have hpow : ‖w‖ ^ (k - 1) ≤ R ^ (k - 1) := pow_le_pow_left₀ (norm_nonneg w) hwR (k - 1)
        calc fracBinomCoeff α k * (k : ℝ) * ‖w‖ ^ (k - 1)
            ≤ 1 * (k : ℝ) * R ^ (k - 1) := by
              have h1 : fracBinomCoeff α k * (k : ℝ) ≤ 1 * (k : ℝ) :=
                mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg k)
              exact mul_le_mul h1 hpow (pow_nonneg (norm_nonneg w) _) (by positivity)
          _ = (k : ℝ) * R ^ (k - 1) := by ring)
    intro u hu
    exact Filter.tendsto_finset_range.eventually (hunif u hu)
  · filter_upwards with n w _
    change HasDerivAt (fun x => ∑ k ∈ Finset.range n, (fracBinomCoeff α k : ℂ) * x ^ k)
      (∑ k ∈ Finset.range n, (fracBinomCoeff α k : ℂ) * (k : ℂ) * w ^ (k - 1)) w
    apply HasDerivAt.fun_sum
    intro k _
    have hpow : HasDerivAt (fun x : ℂ => x ^ k) ((k : ℂ) * w ^ (k - 1)) w := hasDerivAt_pow k w
    simpa [mul_assoc] using hpow.const_mul (fracBinomCoeff α k : ℂ)
  · intro w hw
    have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
    exact (summable_fAlpha_terms hα hw1).hasSum.tendsto_sum_nat
  · exact mem_ball_zero_iff.mpr hz

/-- Differential equation `(1 - z) * f_α'(z) = α * (1 - f_α(z))` on `𝔻`. -/
lemma fAlpha_ode {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z) * (∑' k : ℕ, (fracBinomCoeff α (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) * z ^ k) =
      (α : ℂ) * (1 - fAlpha α z) := by
  have hsum_d : Summable (fun k : ℕ =>
      (fracBinomCoeff α (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) * z ^ k) := by
    apply Summable.of_norm_bounded (summable_succ_mul_pow (norm_nonneg z) hz)
    intro k
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (fracBinomCoeff_nonneg hα (k + 1)),
      Complex.norm_natCast, norm_pow]
    have hle := fracBinomCoeff_le_one hα (k + 1)
    have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * ‖z‖ ^ k := by positivity
    calc fracBinomCoeff α (k + 1) * ((k + 1 : ℕ) : ℝ) * ‖z‖ ^ k
        = fracBinomCoeff α (k + 1) * (((k + 1 : ℕ) : ℝ) * ‖z‖ ^ k) := by ring
      _ ≤ 1 * (((k + 1 : ℕ) : ℝ) * ‖z‖ ^ k) := mul_le_mul_of_nonneg_right hle hnn
      _ = ((k + 1 : ℕ) : ℝ) * ‖z‖ ^ k := one_mul _
  have hsum_zd : Summable (fun k : ℕ => (fracBinomCoeff α k : ℂ) * (k : ℂ) * z ^ k) := by
    rw [← summable_nat_add_iff 1]
    have := hsum_d.mul_left z
    convert this using 1
    ext k
    simp only [pow_succ']
    ring
  have hmul_z : z * (∑' k : ℕ, (fracBinomCoeff α (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) * z ^ k) =
      ∑' k : ℕ, (fracBinomCoeff α k : ℂ) * (k : ℂ) * z ^ k := by
    rw [← hsum_d.tsum_mul_left, hsum_zd.tsum_eq_zero_add]
    simp only [fracBinomCoeff_zero, Complex.ofReal_zero, Nat.cast_zero, mul_zero, zero_mul,
      zero_add]
    apply tsum_congr
    intro k
    rw [pow_succ']
    ring
  have hdiff : (1 - z) * (∑' k : ℕ, (fracBinomCoeff α (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) * z ^ k) =
      ∑' k : ℕ, ((fracBinomCoeff α (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) -
        (fracBinomCoeff α k : ℂ) * (k : ℂ)) * z ^ k := by
    rw [sub_mul, one_mul, hmul_z, ← hsum_d.tsum_sub hsum_zd]
    apply tsum_congr
    intro k
    ring
  rw [hdiff]
  have hsum_sub : Summable (fun k : ℕ =>
      ((fracBinomCoeff α (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) -
        (fracBinomCoeff α k : ℂ) * (k : ℂ)) * z ^ k) := by
    convert hsum_d.sub hsum_zd using 1
    ext k; ring
  rw [hsum_sub.tsum_eq_zero_add]
  have hterm : ∀ k : ℕ,
      ((fracBinomCoeff α (k + 2) : ℂ) * ((k + 2 : ℕ) : ℂ) -
        (fracBinomCoeff α (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ)) * z ^ (k + 1) =
      -(α : ℂ) * ((fracBinomCoeff α (k + 1) : ℂ) * z ^ (k + 1)) := by
    intro k
    have hrec := fracBinomCoeff_recurrence α (k := k + 1) (Nat.succ_pos k)
    have hrecC : ((k + 2 : ℕ) : ℂ) * (fracBinomCoeff α (k + 2) : ℂ) =
        (((k + 1 : ℕ) : ℂ) - (α : ℂ)) * (fracBinomCoeff α (k + 1) : ℂ) := by
      exact_mod_cast hrec
    linear_combination hrecC * z ^ (k + 1)
  simp_rw [hterm]
  have htail : ∑' k : ℕ, -(α : ℂ) * ((fracBinomCoeff α (k + 1) : ℂ) * z ^ (k + 1)) =
      -(α : ℂ) * fAlpha α z := by
    rw [tsum_mul_left]
    congr 1
    unfold fAlpha
    rw [(summable_fAlpha_terms hα hz.le).tsum_eq_zero_add]
    simp
  rw [htail]
  simp only [Nat.zero_add, fracBinomCoeff_one, Nat.cast_one, mul_one, fracBinomCoeff_zero,
    Complex.ofReal_zero, Nat.cast_zero, mul_zero, sub_zero, pow_zero]
  ring

/-- Modulus of a real power of a complex number: `‖z ^ (α : ℂ)‖ = ‖z‖ ^ α` for `α > 0`. -/
lemma norm_cpow_ofReal {z : ℂ} {α : ℝ} (hα : 0 < α) :
    ‖z ^ (α : ℂ)‖ = ‖z‖ ^ α := by
  by_cases hz : z = 0
  · subst hz
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    rw [Complex.zero_cpow hαC, norm_zero, Real.zero_rpow hα.ne']
  · rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
    have hre : (Complex.log z * (α : ℂ)).re = Real.log ‖z‖ * α := by
      simp [Complex.mul_re, Complex.log_re]
    rw [hre, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

/-- Helper: if `‖z‖ ≤ 1` and `z ≠ 1`, then `(1 - z).re > 0`. -/
private lemma one_sub_re_pos_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    0 < (1 - z).re := by
  simp only [Complex.sub_re, Complex.one_re]
  by_contra hle
  push Not at hle
  have hre1 : z.re = 1 := le_antisymm ((Complex.re_le_norm z).trans hz) (by linarith)
  have him0 : z.im = 0 := by
    have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have := sq_le_sq' (by linarith [norm_nonneg z]) hz
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      nlinarith
    rw [hre1] at hsq
    nlinarith [sq_nonneg z.im]
  exact hz1 (Complex.ext hre1 him0)

/-- On `𝔻̄`, `z ↦ 1 - (1 - z)^α` is continuous for `α > 0`. -/
lemma continuousOn_one_sub_cpow {α : ℝ} (hα : 0 < α) :
    ContinuousOn (fun z : ℂ => (1 : ℂ) - (1 - z) ^ (α : ℂ)) (Metric.closedBall (0 : ℂ) 1) := by
  apply continuousOn_const.sub
  intro z hz
  by_cases hz1 : z = 1
  · subst hz1
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε ^ (1 / α), Real.rpow_pos_of_pos hε _, ?_⟩
    intro w _ hw
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    simp only [sub_self, Complex.zero_cpow hαC, dist_zero_right]
    rw [norm_cpow_ofReal hα]
    have hdist : ‖1 - w‖ < ε ^ (1 / α) := by
      simpa [dist_eq_norm, norm_sub_rev] using hw
    calc ‖1 - w‖ ^ α < (ε ^ (1 / α)) ^ α := Real.rpow_lt_rpow (norm_nonneg _) hdist hα
      _ = ε ^ ((1 / α) * α) := (Real.rpow_mul hε.le _ _).symm
      _ = ε := by rw [one_div_mul_cancel hα.ne', Real.rpow_one]
  · have hre := one_sub_re_pos_of_norm_le_one (mem_closedBall_zero_iff.mp hz) hz1
    have hslit : (1 - z) ∈ Complex.slitPlane := Or.inl hre
    have hcont : ContinuousAt (fun w : ℂ => w ^ (α : ℂ)) (1 - z) :=
      (Complex.hasStrictDerivAt_cpow_const hslit).hasDerivAt.continuousAt
    have hcomp : ContinuousAt (fun w : ℂ => (1 - w) ^ (α : ℂ)) z :=
      hcont.comp (continuousAt_const.sub continuousAt_id)
    exact hcomp.continuousWithinAt

/-- Closed form `f_α(z) = 1 - (1 - z)^α` on the open unit disc `𝔻`. -/
lemma fAlpha_eq_one_sub_cpow_ball {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    fAlpha α z = 1 - (1 - z) ^ (α : ℂ) := by
  let g : ℂ → ℂ := fun w => (1 - w) ^ (-(α : ℂ)) * (1 - fAlpha α w)
  have hg_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g 0 w := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hre : 0 < (1 - w).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm w]
    have hslit : (1 - w) ∈ Complex.slitPlane := Or.inl hre
    have hne : (1 - w) ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    have h1 : HasDerivAt (fun x : ℂ => 1 - x) (-1) w := by
      simpa using (hasDerivAt_const w (1 : ℂ)).fun_sub (hasDerivAt_id w)
    have hpow : HasDerivAt (fun x : ℂ => (1 - x) ^ (-(α : ℂ)))
        ((-(α : ℂ)) * (1 - w) ^ (-(α : ℂ) - 1) * (-1)) w :=
      h1.cpow_const hslit
    have hf : HasDerivAt (fun x : ℂ => 1 - fAlpha α x)
        (-(∑' k : ℕ, (fracBinomCoeff α (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) * w ^ k)) w := by
      simpa using (hasDerivAt_const w (1 : ℂ)).fun_sub (hasDerivAt_fAlpha hα hw1)
    have hprod := hpow.fun_mul hf
    have hzero :
        (-(α : ℂ)) * (1 - w) ^ (-(α : ℂ) - 1) * (-1) * (1 - fAlpha α w) +
        (1 - w) ^ (-(α : ℂ)) *
          (-(∑' k : ℕ, (fracBinomCoeff α (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) * w ^ k)) = 0 := by
      have hcpow : (1 - w) ^ (-(α : ℂ)) = (1 - w) ^ (-(α : ℂ) - 1) * (1 - w) := by
        calc (1 - w) ^ (-(α : ℂ))
            = (1 - w) ^ ((-(α : ℂ) - 1) + 1) := by ring_nf
          _ = (1 - w) ^ (-(α : ℂ) - 1) * (1 - w) ^ (1 : ℂ) := Complex.cpow_add _ _ hne
          _ = (1 - w) ^ (-(α : ℂ) - 1) * (1 - w) := by rw [Complex.cpow_one]
      have hode := fAlpha_ode hα hw1
      rw [hcpow]
      linear_combination -(1 - w) ^ (-(α : ℂ) - 1) * hode
    convert hprod using 1
    exact hzero.symm
  have hconst : g z = g 0 := by
    apply Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (convex_ball (0 : ℂ) 1)
    · intro w hw
      exact (hg_deriv w hw).differentiableAt.differentiableWithinAt
    · intro w hw
      rw [(hg_deriv w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffOn w hw)]
      simp
    · exact mem_ball_zero_iff.mpr hz
    · exact mem_ball_self zero_lt_one
  have hg0 : g 0 = 1 := by
    simp [g, fAlpha_zero]
  rw [hg0] at hconst
  have hne : (1 - z) ≠ 0 := by
    intro h0
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [hz1, norm_one] at hz
    exact lt_irrefl 1 hz
  have hmul : (1 - z) ^ (α : ℂ) * g z = 1 - fAlpha α z := by
    dsimp only [g]
    rw [← mul_assoc, ← Complex.cpow_add _ _ hne, add_neg_cancel, Complex.cpow_zero, one_mul]
  rw [hconst, mul_one] at hmul
  linear_combination hmul

/-- Closed form `f_α(z) = 1 - (1 - z)^α` on the entire closed unit disc `𝔻̄`. -/
theorem fAlpha_eq_one_sub_cpow {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    fAlpha α z = 1 - (1 - z) ^ (α : ℂ) := by
  let t : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  let seq : ℕ → ℂ := fun n => (t n : ℂ) * z
  have ht_tendsto : Tendsto t atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hnat
    simpa [t] using tendsto_const_nhds.sub hdiv
  have hseq_tendsto : Tendsto seq atTop (𝓝 z) := by
    have h1 : Tendsto (fun n : ℕ => (t n : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp ht_tendsto
    have h2 : Tendsto (fun n : ℕ => (t n : ℂ) * z) atTop (𝓝 ((1 : ℂ) * z)) :=
      h1.mul tendsto_const_nhds
    simpa [seq] using h2
  have hseq_ball : ∀ n : ℕ, ‖seq n‖ < 1 := by
    intro n
    dsimp only [seq, t]
    rw [norm_mul, Complex.norm_real]
    have hpos : 0 ≤ (1 : ℝ) - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hlt : (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    rw [Real.norm_of_nonneg hpos]
    calc ((1 : ℝ) - 1 / ((n : ℝ) + 2)) * ‖z‖
        ≤ ((1 : ℝ) - 1 / ((n : ℝ) + 2)) * 1 := mul_le_mul_of_nonneg_left hz hpos
      _ < 1 := by linarith
  have hseq_mem : ∀ n : ℕ, seq n ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun n => mem_closedBall_zero_iff.mpr (hseq_ball n).le
  have hseq_nhds : Tendsto seq atTop (𝓝[Metric.closedBall (0 : ℂ) 1] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
      (Eventually.of_forall hseq_mem)
  have hL : Tendsto (fun n => fAlpha α (seq n)) atTop (𝓝 (fAlpha α z)) :=
    (fAlpha_continuousOn hα z (mem_closedBall_zero_iff.mpr hz)).tendsto.comp hseq_nhds
  have hR : Tendsto (fun n => (1 : ℂ) - (1 - seq n) ^ (α : ℂ)) atTop
      (𝓝 ((1 : ℂ) - (1 - z) ^ (α : ℂ))) :=
    (continuousOn_one_sub_cpow hα.1 z (mem_closedBall_zero_iff.mpr hz)).tendsto.comp hseq_nhds
  have heq : (fun n => fAlpha α (seq n)) = (fun n => (1 : ℂ) - (1 - seq n) ^ (α : ℂ)) := by
    ext n
    exact fAlpha_eq_one_sub_cpow_ball hα (hseq_ball n)
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

/-- Equation (3.3): For `α ∈ (0, 1)`, `0 ≤ r ≤ 1`, and `‖z‖ ≤ 1`,
`dist(r f_α(z), [0, 1]) ≤ b(α)`. -/
theorem dist_r_fAlpha_Icc_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ‖(r : ℂ) * fAlpha α z - (x : ℂ)‖ ≤ stripThickness α := by
  rw [fAlpha_eq_one_sub_cpow hα hz]
  by_cases hz1 : z = 1
  · subst hz1
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.1.ne'
    refine ⟨r, hr, ?_⟩
    simp only [sub_self, Complex.zero_cpow hαC, sub_zero, mul_one, norm_zero]
    exact (stripThickness_pos hα).le
  · have hre_pos := one_sub_re_pos_of_norm_le_one hz hz1
    have hne : (1 - z) ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hre_pos
      exact lt_irrefl 0 hre_pos
    have hnorm_le : ‖1 - z‖ ≤ 2 := by
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    have hnorm_rpow : ‖1 - z‖ ^ α ≤ (2 : ℝ) ^ α :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm_le hα.1.le
    set w : ℂ := (1 - z) ^ (α : ℂ)
    set θ : ℝ := (1 - z).arg
    have harg : |θ| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    have hw_exp : w = Complex.exp (↑(Real.log ‖1 - z‖ * α) + ↑(θ * α) * Complex.I) := by
      dsimp only [w, θ]
      rw [Complex.cpow_def_of_ne_zero hne]
      congr 1
      apply Complex.ext
      · simp [Complex.log_re]
      · simp [Complex.log_im]
    have hw_re : w.re = ‖1 - z‖ ^ α * Real.cos (θ * α) := by
      rw [hw_exp, Complex.exp_add, Complex.exp_mul_I]
      simp only [Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, zero_mul, add_zero, mul_one, Complex.sin_ofReal_im]
      rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hne)]
    have hw_im : w.im = ‖1 - z‖ ^ α * Real.sin (θ * α) := by
      rw [hw_exp, Complex.exp_add, Complex.exp_mul_I]
      simp only [Complex.mul_im, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, add_zero, zero_add, zero_mul, mul_one, Complex.sin_ofReal_re]
      rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hne)]
    have hθa_abs : |θ * α| ≤ Real.pi * α / 2 := by
      rw [abs_mul, abs_of_pos hα.1]
      nlinarith [harg, hα.1]
    have hθa_pi2 : Real.pi * α / 2 ≤ Real.pi / 2 := by
      nlinarith [Real.pi_pos, hα.2]
    have hcos_nonneg : 0 ≤ Real.cos (θ * α) := by
      apply Real.cos_nonneg_of_mem_Icc
      have hle : |θ * α| ≤ Real.pi / 2 := hθa_abs.trans hθa_pi2
      exact abs_le.mp hle
    have hw_re_nonneg : 0 ≤ w.re := by
      rw [hw_re]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hcos_nonneg
    have hw_re_le : w.re ≤ (2 : ℝ) ^ α := by
      rw [hw_re]
      calc ‖1 - z‖ ^ α * Real.cos (θ * α)
          ≤ ‖1 - z‖ ^ α * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _)
            (Real.rpow_nonneg (norm_nonneg _) _)
        _ = ‖1 - z‖ ^ α := mul_one _
        _ ≤ (2 : ℝ) ^ α := hnorm_rpow
    have hw_im_abs : |w.im| ≤ (2 : ℝ) ^ α * Real.sin (Real.pi * α / 2) := by
      rw [hw_im, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hsin_abs : |Real.sin (θ * α)| ≤ Real.sin (Real.pi * α / 2) := by
        have h1 : |Real.sin (θ * α)| = Real.sin |θ * α| := by
          rcases le_total 0 (θ * α) with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg]
            exact Real.sin_nonneg_of_nonneg_of_le_pi h
              (by linarith [abs_of_nonneg h ▸ hθa_abs.trans hθa_pi2, Real.pi_pos])
          · have hpos : 0 ≤ -(θ * α) := by linarith
            have hle : -(θ * α) ≤ Real.pi / 2 := by
              simpa [abs_of_nonpos h] using hθa_abs.trans hθa_pi2
            have hsin_nn : 0 ≤ Real.sin (-(θ * α)) :=
              Real.sin_nonneg_of_nonneg_of_le_pi hpos (by linarith [Real.pi_pos])
            have hsin_np : Real.sin (θ * α) ≤ 0 := by
              rw [Real.sin_neg] at hsin_nn
              linarith
            rw [abs_of_nonpos h, abs_of_nonpos hsin_np, Real.sin_neg]
        rw [h1]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [abs_nonneg (θ * α), Real.pi_pos]) hθa_pi2 hθa_abs
      exact mul_le_mul hnorm_rpow hsin_abs (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    let uRe : ℝ := r * (1 - w.re)
    let x : ℝ := max 0 uRe
    have huRe_le_one : uRe ≤ 1 := by
      dsimp only [uRe]
      have : 1 - w.re ≤ 1 := by linarith
      nlinarith [hr.1, hr.2]
    have huRe_ge : -(2 ^ α - 1) ≤ uRe := by
      dsimp only [uRe]
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ α := (Real.one_lt_rpow (by norm_num) hα.1).le
      nlinarith [hr.1, hr.2, hw_re_le]
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left 0 uRe, max_le zero_le_one huRe_le_one⟩
    refine ⟨x, hx_mem, ?_⟩
    have hre_diff : |((r : ℂ) * (1 - w) - (x : ℂ)).re| ≤ (2 : ℝ) ^ α - 1 := by
      have hEq : ((r : ℂ) * (1 - w) - (x : ℂ)).re = uRe - x := by
        simp [uRe]
      rw [hEq]
      rcases le_total 0 uRe with h0 | h0
      · have hx_eq : x = uRe := max_eq_right h0
        rw [hx_eq, sub_self, abs_zero]
        linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα.1]
      · have hx_eq : x = 0 := max_eq_left h0
        rw [hx_eq, sub_zero, abs_of_nonpos h0]
        linarith
    have him_diff : |((r : ℂ) * (1 - w) - (x : ℂ)).im| ≤ (2 : ℝ) ^ α * Real.sin (Real.pi * α / 2) := by
      have hEq : ((r : ℂ) * (1 - w) - (x : ℂ)).im = -r * w.im := by
        simp
      rw [hEq, abs_mul, abs_neg, abs_of_nonneg hr.1]
      calc r * |w.im| ≤ 1 * |w.im| := mul_le_mul_of_nonneg_right hr.2 (abs_nonneg _)
        _ = |w.im| := one_mul _
        _ ≤ (2 : ℝ) ^ α * Real.sin (Real.pi * α / 2) := hw_im_abs
    calc ‖(r : ℂ) * (1 - w) - (x : ℂ)‖
        ≤ |((r : ℂ) * (1 - w) - (x : ℂ)).re| + |((r : ℂ) * (1 - w) - (x : ℂ)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ ((2 : ℝ) ^ α - 1) + (2 : ℝ) ^ α * Real.sin (Real.pi * α / 2) :=
          add_le_add hre_diff him_diff
      _ = stripThickness α := rfl

/-! ### Section 4: Forward shift `J_ℓ` and witness vector `u` -/

/-- The forward shift `J_ℓ` on `ℂ^ℓ` sending coordinate `j` to `j + 1` (and `ℓ - 1` to `0`). -/
def forwardShift (ℓ : ℕ) : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin ℓ =>
        if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0)
      map_add' := fun v w => by
        ext i
        dsimp
        split_ifs <;> simp
      map_smul' := fun c v => by
        ext i
        dsimp
        split_ifs <;> simp }

@[simp] lemma forwardShift_apply (ℓ : ℕ) (v : EuclideanSpace ℂ (Fin ℓ)) (i : Fin ℓ) :
    forwardShift ℓ v i = if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0 := rfl

lemma forwardShift_pow_apply (ℓ : ℕ) (k : ℕ) (v : EuclideanSpace ℂ (Fin ℓ)) (i : Fin ℓ) :
    ((forwardShift ℓ ^ k) v) i = if h : k ≤ i.1 then v ⟨i.1 - k, by omega⟩ else 0 := by
  induction k generalizing v i with
  | zero =>
    simp
  | succ m ih =>
    have hstep : ((forwardShift ℓ ^ (m + 1)) v) i = forwardShift ℓ ((forwardShift ℓ ^ m) v) i := by
      rw [pow_succ']
      rfl
    rw [hstep, forwardShift_apply]
    split_ifs with h1 h2 h3
    · rw [ih]
      have hm : m ≤ i.1 - 1 := by omega
      simp only [hm, ↓reduceDIte]
      have hfin : (⟨i.1 - 1 - m, by omega⟩ : Fin ℓ) = ⟨i.1 - (m + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]
    · rw [ih]
      have hm : ¬ m ≤ i.1 - 1 := by omega
      simp only [hm, ↓reduceDIte]
    · omega
    · rfl

lemma forwardShift_pow_eq_zero (ℓ : ℕ) {k : ℕ} (hk : ℓ ≤ k) :
    forwardShift ℓ ^ k = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  change ((forwardShift ℓ ^ k) v) i = 0
  rw [forwardShift_pow_apply]
  have hnot : ¬ k ≤ i.1 := by omega
  simp [hnot]

lemma norm_forwardShift_le_one (ℓ : ℕ) : ‖forwardShift ℓ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  have hsq : ‖forwardShift ℓ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hterm : ∑ i : Fin ℓ, ‖(forwardShift ℓ v).ofLp i‖ ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => 0 < i.1),
          ‖v.ofLp ⟨i.1 - 1, by omega⟩‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin ℓ => 0 < i.1)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => ¬ 0 < i.1),
          ‖(forwardShift ℓ v).ofLp i‖ ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_filter] at hi
        change ‖forwardShift ℓ v i‖ ^ 2 = 0
        rw [forwardShift_apply, dite_eq_right_iff.mpr (fun h => absurd h hi.2), norm_zero,
          zero_pow two_ne_zero]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_filter] at hi
      simp [forwardShift_apply, hi.2]
    rw [hterm]
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => 0 < i.1),
          ‖v.ofLp ⟨i.1 - 1, by omega⟩‖ ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 + 1 < ℓ), ‖v.ofLp j‖ ^ 2 := by
      refine Finset.sum_nbij'
        (fun i => ⟨i.1 - 1, by omega⟩)
        (fun j => if hj : j.1 + 1 < ℓ then ⟨j.1 + 1, hj⟩ else j) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only; omega
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simp [hj.2]
      · intro i hi
        rw [Finset.mem_filter] at hi
        have hlt : i.1 - 1 + 1 < ℓ := by omega
        ext; simp [hlt]; omega
      · intro j hj
        rw [Finset.mem_filter] at hj
        ext; simp [hj.2]
      · intro i _
        rfl
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  nlinarith [norm_nonneg (forwardShift ℓ v), norm_nonneg v]

/-- The uniform unit witness vector `u = ℓ^{-1/2} ∑_{j=0}^{ℓ-1} e_j` on `ℂ^ℓ`. -/
def witnessVec (ℓ : ℕ) : EuclideanSpace ℂ (Fin ℓ) :=
  WithLp.toLp 2 (fun _ : Fin ℓ => (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ))

lemma norm_witnessVec {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ‖witnessVec ℓ‖ = 1 := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hsq : ‖witnessVec ℓ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin ℓ, ‖(witnessVec ℓ).ofLp i‖ ^ 2 = ((ℓ : ℝ))⁻¹ := by
      intro i
      change ‖(((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        inv_pow, Real.sq_sqrt hℓpos.le]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hℓpos.ne']
  nlinarith [norm_nonneg (witnessVec ℓ)]

lemma norm_one_sub_forwardShift_pow_witnessVec_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    ‖((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - forwardShift ℓ ^ k)
        (witnessVec ℓ)‖ ≤ Real.sqrt ((min k ℓ : ℝ) / (ℓ : ℝ)) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hsq :
      ‖((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - forwardShift ℓ ^ k)
          (witnessVec ℓ)‖ ^ 2 = (min k ℓ : ℝ) / (ℓ : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin ℓ,
        ‖(((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - forwardShift ℓ ^ k)
            (witnessVec ℓ)).ofLp i‖ ^ 2 =
        if i.1 < k then ((ℓ : ℝ))⁻¹ else 0 := by
      intro i
      change ‖witnessVec ℓ i - ((forwardShift ℓ ^ k) (witnessVec ℓ)) i‖ ^ 2 = _
      rw [forwardShift_pow_apply]
      by_cases hi : i.1 < k
      · have hnot : ¬ k ≤ i.1 := by omega
        simp only [hnot, ↓reduceDIte, hi, ↓reduceIte, sub_zero]
        change ‖(((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = _
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          inv_pow, Real.sq_sqrt hℓpos.le]
      · have hle : k ≤ i.1 := by omega
        simp only [hle, ↓reduceDIte, hi, ↓reduceIte]
        change ‖(((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) - (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = 0
        simp
    simp_rw [hcoord, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun i : Fin ℓ => i.1 < k)).card = min k ℓ := by
      have hbij : (Finset.univ.filter (fun i : Fin ℓ => i.1 < k)).card =
          (Finset.range (min k ℓ)).card := by
        apply Finset.card_bij (fun i _ => i.1)
        · intro i hi
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_range]
          exact lt_min hi.2 i.2
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro n hn
          rw [Finset.mem_range] at hn
          refine ⟨⟨n, lt_of_lt_of_le hn (min_le_right k ℓ)⟩, ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, lt_of_lt_of_le hn (min_le_left k ℓ)⟩
      rw [hbij, Finset.card_range]
    rw [hcard, div_eq_mul_inv]
    norm_cast
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-! ### Section 5: Toeplitz compressions on `ℂ^ℓ` -/

/-- Helper: interval integral of a finite sum of continuous functions. -/
private lemma intervalIntegral_finset_sum_cont {ι : Type*} {s : Finset ι}
    {f : ι → ℝ → ℂ} {a b : ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ θ in a..b, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  have hmain : Continuous (fun θ => ∑ i ∈ s, f i θ) ∧
      ∫ θ in a..b, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨by simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ))), by simp⟩
    | insert x s hx ih =>
      have hfx : Continuous (f x) := hf x (Finset.mem_insert_self x s)
      have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have h1 : (fun θ : ℝ => ∑ i ∈ insert x s, f i θ) = fun θ => f x θ + ∑ i ∈ s, f i θ := by
        ext θ; exact Finset.sum_insert hx
      rw [h1]
      refine ⟨hfx.add hih.1, ?_⟩
      rw [intervalIntegral.integral_add (hfx.intervalIntegrable a b) (hih.1.intervalIntegrable a b),
        Finset.sum_insert hx, hih.2]
  exact hmain.2

/-- Orthogonality of trigonometric exponentials on `[0, 2π]`. -/
lemma integral_exp_int_mul (n : ℤ) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
    if n = 0 then 1 else 0 := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
  split_ifs with hn
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    push_cast
    field_simp [h2pi]
  · have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hnC
    let F : ℝ → ℂ := fun θ => (Complex.I * (n : ℂ))⁻¹ * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ => Complex.I * (n : ℂ) * (t : ℂ))
          (Complex.I * (n : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (n : ℂ))
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))
          (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (Complex.I * (n : ℂ))) θ :=
        hlin.cexp
      have hF := hexp.const_mul (Complex.I * (n : ℂ))⁻¹
      convert hF using 1
      field_simp [hc]
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi_exp : Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have hrew : Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hrew, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    dsimp only [F]
    rw [h2pi_exp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, mul_zero]

/-- The finite-dimensional Toeplitz compression of a continuous symbol `φ : ℝ → ℂ`
on `H_ℓ = span{1, e^{iθ}, …, e^{i(ℓ-1)θ}} ≅ ℂ^ℓ`.
Matrix entry `(i, j)` is `(2π)⁻¹ ∫₀^{2π} φ(θ) e^{i(j - i)θ} dθ`. -/
def toeplitzOp (ℓ : ℕ) (φ : ℝ → ℂ) (_hφ : Continuous φ) :
    EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin ℓ =>
        ∑ j : Fin ℓ,
          ((1 / (2 * Real.pi : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              φ θ * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) * v j)
      map_add' := fun v w => by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }

lemma toeplitzOp_apply (ℓ : ℕ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    (v : EuclideanSpace ℂ (Fin ℓ)) (i : Fin ℓ) :
    toeplitzOp ℓ φ hφ v i =
      ∑ j : Fin ℓ,
        ((1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            φ θ * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) * v j :=
  rfl

lemma toeplitzOp_congr (ℓ : ℕ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), φ θ = ψ θ) :
    toeplitzOp ℓ φ hφ = toeplitzOp ℓ ψ hψ := by
  ext v i
  simp only [toeplitzOp_apply]
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  apply intervalIntegral.integral_congr
  intro θ hθ
  have hθ' : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    rwa [Set.uIcc_of_le (by positivity)] at hθ
  dsimp only
  rw [h θ hθ']

/-- The trigonometric polynomial `P_v(θ) = ∑_{j=0}^{ℓ-1} v_j e^{i j θ}`. -/
def trigEval {ℓ : ℕ} (v : EuclideanSpace ℂ (Fin ℓ)) (θ : ℝ) : ℂ :=
  ∑ j : Fin ℓ, v j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))

@[fun_prop]
lemma continuous_trigEval {ℓ : ℕ} (v : EuclideanSpace ℂ (Fin ℓ)) :
    Continuous (trigEval v) := by
  unfold trigEval
  fun_prop

/-- Inner product representation of `toeplitzOp`:
`⟪w, T_φ v⟫ = (2π)⁻¹ ∫₀^{2π} φ(θ) P_v(θ) conj(P_w(θ)) dθ`. -/
lemma inner_toeplitzOp (ℓ : ℕ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    (v w : EuclideanSpace ℂ (Fin ℓ)) :
    inner ℂ w (toeplitzOp ℓ φ hφ v) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ * trigEval v θ * conj (trigEval w θ) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, toeplitzOp_apply]
  have hsum_int :
      ∑ i : Fin ℓ,
        (∑ j : Fin ℓ,
          ((1 / (2 * Real.pi : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              φ θ * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) * v j) *
        conj (w i) =
      (1 / (2 * Real.pi : ℂ)) *
        ∑ i : Fin ℓ, ∑ j : Fin ℓ,
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            φ θ * (v j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))) *
              (conj (w i) * conj (Complex.exp (Complex.I * (i.1 : ℂ) * (θ : ℂ)))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hfactor : ∀ θ : ℝ,
        φ θ * (v j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))) *
          (conj (w i) * conj (Complex.exp (Complex.I * (i.1 : ℂ) * (θ : ℂ)))) =
        (v j * conj (w i)) *
          (φ θ * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) := by
      intro θ
      rw [← Complex.exp_conj]
      have hconj : conj (Complex.I * (i.1 : ℂ) * (θ : ℂ)) = -(Complex.I * (i.1 : ℂ) * (θ : ℂ)) := by
        simp [map_mul]
      rw [hconj]
      have hexp : Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ)) *
          Complex.exp (-(Complex.I * (i.1 : ℂ) * (θ : ℂ))) =
          Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc φ θ * (v j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))) *
            (conj (w i) * Complex.exp (-(Complex.I * (i.1 : ℂ) * (θ : ℂ))))
          = (v j * conj (w i)) * (φ θ * (Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ)) *
              Complex.exp (-(Complex.I * (i.1 : ℂ) * (θ : ℂ))))) := by ring
        _ = (v j * conj (w i)) *
              (φ θ * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) := by
            rw [hexp]
    simp_rw [hfactor, intervalIntegral.integral_const_mul]
    ring
  rw [hsum_int]
  congr 1
  have hpull : ∀ i : Fin ℓ,
      ∑ j : Fin ℓ,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          φ θ * (v j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))) *
            (conj (w i) * conj (Complex.exp (Complex.I * (i.1 : ℂ) * (θ : ℂ)))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ j : Fin ℓ,
          φ θ * (v j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))) *
            (conj (w i) * conj (Complex.exp (Complex.I * (i.1 : ℂ) * (θ : ℂ)))) := by
    intro i
    exact (intervalIntegral_finset_sum_cont (fun j _ => by fun_prop)).symm
  simp_rw [hpull]
  rw [← intervalIntegral_finset_sum_cont (fun i _ => by fun_prop)]
  congr 1
  ext θ
  unfold trigEval
  rw [map_sum]
  simp_rw [map_mul, Finset.mul_sum, Finset.sum_mul]

/-- Parseval identity for finite trigonometric polynomials on `[0, 2π]`. -/
lemma parseval_trigEval {ℓ : ℕ} (v : EuclideanSpace ℂ (Fin ℓ)) :
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval v θ‖ ^ 2 = ‖v‖ ^ 2 := by
  have hT1 : toeplitzOp ℓ (fun _ => (1 : ℂ)) continuous_const = 1 := by
    ext u i
    rw [toeplitzOp_apply]
    have hcoeff : ∀ j : Fin ℓ,
        (1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (1 : ℂ) * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
        if j = i then 1 else 0 := by
      intro j
      simp_rw [one_mul]
      rw [integral_exp_int_mul ((j.1 : ℤ) - (i.1 : ℤ))]
      by_cases hij : j = i
      · subst hij; simp
      · have hne : ((j.1 : ℤ) - (i.1 : ℤ)) ≠ 0 := by
          intro h0
          apply hij
          exact Fin.ext (by omega)
        simp [hij, hne]
    simp_rw [hcoeff]
    simp
  have hinner := inner_toeplitzOp ℓ (fun _ => (1 : ℂ)) continuous_const v v
  rw [hT1] at hinner
  have hre := congrArg Complex.re hinner
  have hLHS : (inner ℂ v ((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) v)).re =
      ‖v‖ ^ 2 := by
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hRHS : ((1 / (2 * Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℂ) * trigEval v θ * conj (trigEval v θ)).re =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval v θ‖ ^ 2 := by
    have hintegrand : ∀ θ : ℝ,
        (1 : ℂ) * trigEval v θ * conj (trigEval v θ) = ((‖trigEval v θ‖ ^ 2 : ℝ) : ℂ) := by
      intro θ
      rw [one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hintegrand, intervalIntegral.integral_ofReal]
    have hreal : (1 / (2 * Real.pi : ℂ)) = (((1 / (2 * Real.pi)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hLHS, hRHS] at hre
  exact hre.symm

/-- Elementary Cauchy-Schwarz inequality for continuous functions on `[a, b]`. -/
lemma integral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ θ in a..b, f θ * g θ ≤
      Real.sqrt (∫ θ in a..b, f θ ^ 2) * Real.sqrt (∫ θ in a..b, g θ ^ 2) := by
  set A := ∫ θ in a..b, f θ ^ 2
  set B := ∫ θ in a..b, f θ * g θ
  set C := ∫ θ in a..b, g θ ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun θ _ => sq_nonneg (f θ))
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab (fun θ _ => sq_nonneg (g θ))
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ θ in a..b, (t * f θ - g θ) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun θ _ => sq_nonneg _)
    have hexpand : ∫ θ in a..b, (t * f θ - g θ) ^ 2 = t ^ 2 * A - 2 * t * B + C := by
      have hpoint : (fun θ => (t * f θ - g θ) ^ 2) =
          fun θ => t ^ 2 * f θ ^ 2 - 2 * t * (f θ * g θ) + g θ ^ 2 := by
        ext θ; ring
      rw [hpoint, intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · exact Continuous.intervalIntegrable (by fun_prop) a b
      · exact Continuous.intervalIntegrable (by fun_prop) a b
      · exact Continuous.intervalIntegrable (by fun_prop) a b
      · exact Continuous.intervalIntegrable (by fun_prop) a b
    linarith
  have hdisc : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · by_contra hgt
      push Not at hgt
      rw [hA0, zero_mul] at hgt
      have hBne : B ≠ 0 := by intro h0; rw [h0] at hgt; linarith
      have hspec := hquad ((C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub] at hspec
      have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hspec := hquad (B / A)
      have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hApos.ne']
        ring
      rw [hsimp] at hspec
      have hnum : 0 ≤ A * C - B ^ 2 := (div_nonneg_iff.mp hspec).resolve_right
        (fun ⟨_, hle⟩ => by linarith) |>.1
      linarith
  have hsq : B ≤ Real.sqrt (A * C) := by
    rcases le_total B 0 with hB | hB
    · exact hB.trans (Real.sqrt_nonneg _)
    · rw [← Real.sqrt_sq hB]
      exact Real.sqrt_le_sqrt hdisc
  rwa [Real.sqrt_mul hA] at hsq

/-- Operator norm bound for Toeplitz compressions: if `‖φ(θ)‖ ≤ M` on `[0, 2π]`, then `‖T_φ‖ ≤ M`. -/
theorem norm_toeplitzOp_le (ℓ : ℕ) (φ : ℝ → ℂ) (hφ : Continuous φ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖φ θ‖ ≤ M) :
    ‖toeplitzOp ℓ φ hφ‖ ≤ M := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hinner_le : ∀ v w : EuclideanSpace ℂ (Fin ℓ),
      ‖inner ℂ w (toeplitzOp ℓ φ hφ v)‖ ≤ M * ‖v‖ * ‖w‖ := by
    intro v w
    rw [inner_toeplitzOp, norm_mul]
    have hcoeff : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      have : (1 / (2 * Real.pi : ℂ)) = (((1 / (2 * Real.pi)) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hcoeff]
    have hint1 : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ * trigEval v θ * conj (trigEval w θ)‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖φ θ * trigEval v θ * conj (trigEval w θ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm h2pi_pos.le
    have hint2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖φ θ * trigEval v θ * conj (trigEval w θ)‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), M * (‖trigEval v θ‖ * ‖trigEval w θ‖) := by
      apply intervalIntegral.integral_mono_on h2pi_pos.le
      · exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
      · exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
      · intro θ hθ
        rw [norm_mul, norm_mul, Complex.norm_conj]
        have hnn : 0 ≤ ‖trigEval v θ‖ * ‖trigEval w θ‖ := by positivity
        calc ‖φ θ‖ * ‖trigEval v θ‖ * ‖trigEval w θ‖
            = ‖φ θ‖ * (‖trigEval v θ‖ * ‖trigEval w θ‖) := by ring
          _ ≤ M * (‖trigEval v θ‖ * ‖trigEval w θ‖) := mul_le_mul_of_nonneg_right (hbound θ hθ) hnn
    have hcs : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval v θ‖ * ‖trigEval w θ‖ ≤
        Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval v θ‖ ^ 2) *
          Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval w θ‖ ^ 2) :=
      integral_mul_le_sqrt_mul_sqrt h2pi_pos.le
        (continuous_norm.comp (continuous_trigEval v))
        (continuous_norm.comp (continuous_trigEval w))
    have hPv : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval v θ‖ ^ 2 = (2 * Real.pi) * ‖v‖ ^ 2 := by
      have hp := parseval_trigEval v
      field_simp [h2pi_pos.ne'] at hp
      linarith
    have hPw : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval w θ‖ ^ 2 = (2 * Real.pi) * ‖w‖ ^ 2 := by
      have hp := parseval_trigEval w
      field_simp [h2pi_pos.ne'] at hp
      linarith
    have hcs_eval :
        Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval v θ‖ ^ 2) *
          Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval w θ‖ ^ 2) =
        (2 * Real.pi) * ‖v‖ * ‖w‖ := by
      rw [hPv, hPw, Real.sqrt_mul h2pi_pos.le, Real.sqrt_mul h2pi_pos.le,
        Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (norm_nonneg w)]
      have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt h2pi_pos.le
      calc Real.sqrt (2 * Real.pi) * ‖v‖ * (Real.sqrt (2 * Real.pi) * ‖w‖)
          = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * ‖v‖ * ‖w‖ := by ring
        _ = (2 * Real.pi) * ‖v‖ * ‖w‖ := by rw [hsq]
    calc (1 / (2 * Real.pi)) *
          ‖∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ * trigEval v θ * conj (trigEval w θ)‖
        ≤ (1 / (2 * Real.pi)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), M * (‖trigEval v θ‖ * ‖trigEval w θ‖) :=
          mul_le_mul_of_nonneg_left (hint1.trans hint2) (by positivity)
      _ = (1 / (2 * Real.pi)) * (M * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigEval v θ‖ * ‖trigEval w θ‖) := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ (1 / (2 * Real.pi)) * (M * ((2 * Real.pi) * ‖v‖ * ‖w‖)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ hM
          exact hcs.trans_eq hcs_eval
      _ = M * ‖v‖ * ‖w‖ := by field_simp [h2pi_pos.ne']
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro v
  set Tv := toeplitzOp ℓ φ hφ v
  by_cases hTv : ‖Tv‖ = 0
  · rw [hTv]; exact mul_nonneg hM (norm_nonneg v)
  · have hpos : 0 < ‖Tv‖ := lt_of_le_of_ne (norm_nonneg Tv) (Ne.symm hTv)
    have hsq := hinner_le v Tv
    have hself : ‖inner ℂ Tv Tv‖ = ‖Tv‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [norm_pow]
    rw [hself] at hsq
    nlinarith

/-- Linearity: subtraction of Toeplitz operators. -/
theorem toeplitzOp_sub (ℓ : ℕ) (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ) :
    toeplitzOp ℓ (fun θ => φ θ - ψ θ) (hφ.sub hψ) =
      toeplitzOp ℓ φ hφ - toeplitzOp ℓ ψ hψ := by
  ext v i
  simp only [toeplitzOp_apply, sub_apply, PiLp.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hsub : (fun θ : ℝ =>
      (φ θ - ψ θ) * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
    fun θ =>
      φ θ * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) -
      ψ θ * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    ext θ; ring
  rw [hsub, intervalIntegral.integral_sub]
  · ring
  · exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  · exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)

lemma toeplitzOp_add (ℓ : ℕ) (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ) :
    toeplitzOp ℓ (fun θ => φ θ + ψ θ) (hφ.add hψ) =
      toeplitzOp ℓ φ hφ + toeplitzOp ℓ ψ hψ := by
  ext v i
  simp only [toeplitzOp_apply, add_apply, PiLp.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hadd : (fun θ : ℝ =>
      (φ θ + ψ θ) * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
    fun θ =>
      φ θ * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) +
      ψ θ * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    ext θ; ring
  rw [hadd, intervalIntegral.integral_add]
  · ring
  · exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  · exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)

lemma toeplitzOp_smul (ℓ : ℕ) (c : ℂ) (φ : ℝ → ℂ) (hφ : Continuous φ) :
    toeplitzOp ℓ (fun θ => c * φ θ) (continuous_const.mul hφ) =
      c • toeplitzOp ℓ φ hφ := by
  ext v i
  simp only [toeplitzOp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hmul : (fun θ : ℝ =>
      c * φ θ * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
    fun θ =>
      c * (φ θ * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) := by
    ext θ; ring
  rw [hmul, intervalIntegral.integral_const_mul]
  ring

lemma toeplitzOp_const (ℓ : ℕ) (c : ℂ) :
    toeplitzOp ℓ (fun _ => c) continuous_const =
      c • (1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) := by
  ext v i
  simp only [toeplitzOp_apply, smul_apply, one_apply_eq_self, PiLp.smul_apply, smul_eq_mul]
  have hcoeff : ∀ j : Fin ℓ,
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          c * Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
      if j = i then c else 0 := by
    intro j
    rw [intervalIntegral.integral_const_mul]
    have hrew : (1 / (2 * Real.pi : ℂ)) *
        (c * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
        c * ((1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) := by ring
    rw [hrew, integral_exp_int_mul ((j.1 : ℤ) - (i.1 : ℤ))]
    by_cases hij : j = i
    · subst hij; simp
    · have hne : ((j.1 : ℤ) - (i.1 : ℤ)) ≠ 0 := by
        intro h0; exact hij (Fin.ext (by omega))
      simp [hij, hne]
  simp_rw [hcoeff]
  simp

/-- A real-valued symbol on `[0, 2π]` produces a self-adjoint Toeplitz operator. -/
theorem toeplitzOp_isSelfAdjoint_of_real (ℓ : ℕ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    (hreal : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), (φ θ).im = 0) :
    IsSelfAdjoint (toeplitzOp ℓ φ hφ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  change inner ℂ (toeplitzOp ℓ φ hφ v) w = inner ℂ v (toeplitzOp ℓ φ hφ w)
  rw [← inner_conj_symm, inner_toeplitzOp, inner_toeplitzOp]
  rw [map_mul]
  have h1 : conj (1 / (2 * Real.pi : ℂ)) = 1 / (2 * Real.pi : ℂ) := by
    have : (1 / (2 * Real.pi : ℂ)) = (((1 / (2 * Real.pi)) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.conj_ofReal]
  rw [h1]
  congr 1
  have hcont_int : Continuous (fun θ : ℝ => φ θ * trigEval v θ * conj (trigEval w θ)) := by
    fun_prop
  have hconj_int :
      conj (∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ * trigEval v θ * conj (trigEval w θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), conj (φ θ * trigEval v θ * conj (trigEval w θ)) := by
    exact (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (hcont_int.intervalIntegrable 0 (2 * Real.pi))).symm
  rw [hconj_int]
  apply intervalIntegral.integral_congr
  intro θ hθ
  have hθ' : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    rwa [Set.uIcc_of_le (by positivity)] at hθ
  have hφc : conj (φ θ) = φ θ := Complex.conj_eq_iff_im.mpr (hreal θ hθ')
  simp only [map_mul, Complex.conj_conj, hφc]
  ring

/-- A real-valued nonnegative symbol on `[0, 2π]` produces a positive Toeplitz operator. -/
theorem toeplitzOp_nonneg_of_nonneg (ℓ : ℕ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    (_hreal : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), (φ θ).im = 0)
    (hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ (φ θ).re)
    (v : EuclideanSpace ℂ (Fin ℓ)) :
    0 ≤ (inner ℂ v (toeplitzOp ℓ φ hφ v)).re := by
  rw [inner_toeplitzOp]
  have hreal_c : (1 / (2 * Real.pi : ℂ)) = (((1 / (2 * Real.pi)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hreal_c, Complex.re_ofReal_mul]
  apply mul_nonneg (by positivity)
  have hcont_int : Continuous (fun θ : ℝ => φ θ * trigEval v θ * conj (trigEval v θ)) := by
    fun_prop
  have hre_int :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ * trigEval v θ * conj (trigEval v θ)).re =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (φ θ * trigEval v θ * conj (trigEval v θ)).re := by
    exact (Complex.reCLM.intervalIntegral_comp_comm
      (hcont_int.intervalIntegrable 0 (2 * Real.pi))).symm
  rw [hre_int]
  apply intervalIntegral.integral_nonneg (by positivity)
  intro θ hθ
  have hprod : trigEval v θ * conj (trigEval v θ) = ((‖trigEval v θ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_assoc, hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (hnonneg θ hθ) (sq_nonneg _)

/-- For `k : ℕ`, the Toeplitz operator with symbol `e^{ikθ}` is `J_ℓ^k`. -/
lemma toeplitzOp_exp_nat (ℓ : ℕ) (k : ℕ) :
    toeplitzOp ℓ (fun θ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) (by fun_prop) =
      forwardShift ℓ ^ k := by
  ext v i
  rw [toeplitzOp_apply, forwardShift_pow_apply]
  have hcoeff : ∀ j : Fin ℓ,
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
      if (k : ℤ) + (j.1 : ℤ) - (i.1 : ℤ) = 0 then 1 else 0 := by
    intro j
    have hmul : ∀ θ : ℝ,
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (((k : ℤ) + (j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro θ
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hmul]
    exact integral_exp_int_mul ((k : ℤ) + (j.1 : ℤ) - (i.1 : ℤ))
  simp_rw [hcoeff]
  split_ifs with hk
  · let j₀ : Fin ℓ := ⟨i.1 - k, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · have h0 : (k : ℤ) + (j₀.1 : ℤ) - (i.1 : ℤ) = 0 := by dsimp [j₀]; omega
      simp [h0, j₀]
    · intro j _ hj
      have hne : (k : ℤ) + (j.1 : ℤ) - (i.1 : ℤ) ≠ 0 := by
        intro h0
        apply hj
        exact Fin.ext (by dsimp [j₀]; omega)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · apply Finset.sum_eq_zero
    intro j _
    have hne : (k : ℤ) + (j.1 : ℤ) - (i.1 : ℤ) ≠ 0 := by omega
    simp [hne]

/-- Toeplitz operator of an analytic trigonometric polynomial `∑_{k < m} c_k e^{ikθ}`. -/
lemma toeplitzOp_trigPoly (ℓ m : ℕ) (c : ℕ → ℂ) :
    toeplitzOp ℓ (fun θ => ∑ k ∈ Finset.range m, c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
        (by fun_prop) =
      ∑ k ∈ Finset.range m, c k • forwardShift ℓ ^ k := by
  induction m with
  | zero =>
    have h0 : toeplitzOp ℓ (fun _ => (0 : ℂ)) continuous_const = 0 := by
      rw [toeplitzOp_const]
      ext v i
      simp
    simpa using h0
  | succ n ih =>
    have h1 : Continuous (fun θ : ℝ =>
        ∑ k ∈ Finset.range n, c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by fun_prop
    have h2 : Continuous (fun θ : ℝ =>
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) := by fun_prop
    have h2c : Continuous (fun θ : ℝ =>
        c n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) := continuous_const.mul h2
    have hcongr :
        toeplitzOp ℓ (fun θ => ∑ k ∈ Finset.range (n + 1), c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
          (by fun_prop) =
        toeplitzOp ℓ (fun θ =>
          (∑ k ∈ Finset.range n, c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) +
          c n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) (h1.add h2c) :=
      toeplitzOp_congr ℓ _ _ (fun θ _ => Finset.sum_range_succ _ n)
    rw [hcongr, toeplitzOp_add ℓ _ _ h1 h2c, ih,
      toeplitzOp_smul ℓ (c n) _ h2, toeplitzOp_exp_nat, Finset.sum_range_succ]

/-! ### Section 6: Disc algebra symbols and multiplicativity of `toeplitzOp` -/

/-- A continuous function `φ : ℝ → ℂ` belongs to the disc algebra on `[0, 2π]` if it can be
uniformly approximated on `[0, 2π]` by analytic trigonometric polynomials `∑_{k < m} c_k e^{ikθ}`. -/
def IsDiscAlgebra (φ : ℝ → ℂ) : Prop :=
  Continuous φ ∧
  ∀ ε > 0, ∃ (m : ℕ) (c : ℕ → ℂ),
    ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖φ θ - ∑ k ∈ Finset.range m, c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ < ε

lemma isDiscAlgebra_const (a : ℂ) : IsDiscAlgebra (fun _ => a) := by
  refine ⟨continuous_const, fun ε hε => ⟨1, fun _ => a, ?_⟩⟩
  intro θ _
  simpa using hε

lemma isDiscAlgebra_add {φ ψ : ℝ → ℂ} (hφ : IsDiscAlgebra φ) (hψ : IsDiscAlgebra ψ) :
    IsDiscAlgebra (fun θ => φ θ + ψ θ) := by
  refine ⟨hφ.1.add hψ.1, fun ε hε => ?_⟩
  obtain ⟨m₁, c₁, hc₁⟩ := hφ.2 (ε / 2) (half_pos hε)
  obtain ⟨m₂, c₂, hc₂⟩ := hψ.2 (ε / 2) (half_pos hε)
  let m := max m₁ m₂
  let c : ℕ → ℂ := fun k => (if k < m₁ then c₁ k else 0) + (if k < m₂ then c₂ k else 0)
  refine ⟨m, c, fun θ hθ => ?_⟩
  have h1 : ∑ k ∈ Finset.range m, (if k < m₁ then c₁ k else 0) *
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      ∑ k ∈ Finset.range m₁, c₁ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_left m₁ m₂))]
    · apply Finset.sum_congr rfl
      intro k hk
      simp [Finset.mem_range.mp hk]
    · intro k _ hk
      have hnot : ¬ k < m₁ := by simpa [Finset.mem_range] using hk
      simp [hnot]
  have h2 : ∑ k ∈ Finset.range m, (if k < m₂ then c₂ k else 0) *
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      ∑ k ∈ Finset.range m₂, c₂ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_right m₁ m₂))]
    · apply Finset.sum_congr rfl
      intro k hk
      simp [Finset.mem_range.mp hk]
    · intro k _ hk
      have hnot : ¬ k < m₂ := by simpa [Finset.mem_range] using hk
      simp [hnot]
  have hsum : ∑ k ∈ Finset.range m, c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      (∑ k ∈ Finset.range m₁, c₁ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) +
      (∑ k ∈ Finset.range m₂, c₂ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by
    dsimp only [c]
    simp_rw [add_mul, Finset.sum_add_distrib, h1, h2]
  rw [hsum]
  calc ‖φ θ + ψ θ -
        ((∑ k ∈ Finset.range m₁, c₁ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) +
         (∑ k ∈ Finset.range m₂, c₂ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))))‖
      = ‖(φ θ - ∑ k ∈ Finset.range m₁, c₁ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) +
         (ψ θ - ∑ k ∈ Finset.range m₂, c₂ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))‖ := by
        congr 1; ring
    _ ≤ ‖φ θ - ∑ k ∈ Finset.range m₁, c₁ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ +
        ‖ψ θ - ∑ k ∈ Finset.range m₂, c₂ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hc₁ θ hθ) (hc₂ θ hθ)
    _ = ε := add_halves ε

lemma isDiscAlgebra_smul (a : ℂ) {φ : ℝ → ℂ} (hφ : IsDiscAlgebra φ) :
    IsDiscAlgebra (fun θ => a * φ θ) := by
  refine ⟨continuous_const.mul hφ.1, fun ε hε => ?_⟩
  by_cases ha : a = 0
  · subst ha
    refine ⟨0, fun _ => 0, fun θ _ => ?_⟩
    simpa using hε
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    obtain ⟨m, c, hc⟩ := hφ.2 (ε / ‖a‖) (div_pos hε hpos)
    refine ⟨m, fun k => a * c k, fun θ hθ => ?_⟩
    have hfactor : a * φ θ - ∑ k ∈ Finset.range m, a * c k *
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        a * (φ θ - ∑ k ∈ Finset.range m, c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [hfactor, norm_mul]
    calc ‖a‖ * ‖φ θ - ∑ k ∈ Finset.range m, c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖
        < ‖a‖ * (ε / ‖a‖) := mul_lt_mul_of_pos_left (hc θ hθ) hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'

lemma isDiscAlgebra_sub {φ ψ : ℝ → ℂ} (hφ : IsDiscAlgebra φ) (hψ : IsDiscAlgebra ψ) :
    IsDiscAlgebra (fun θ => φ θ - ψ θ) := by
  have h := isDiscAlgebra_add hφ (isDiscAlgebra_smul (-1) hψ)
  convert h using 1
  ext θ; ring

/-- Product of two analytic trigonometric polynomials is an analytic trigonometric polynomial,
and `toeplitzOp` is multiplicative on them. -/
lemma trigPoly_mul_eq (m₁ m₂ : ℕ) (c₁ c₂ : ℕ → ℂ) :
    ∃ (m : ℕ) (c : ℕ → ℂ),
      (∀ θ : ℝ,
        (∑ j ∈ Finset.range m₁, c₁ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))) *
        (∑ k ∈ Finset.range m₂, c₂ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
        ∑ n ∈ Finset.range m, c n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) ∧
      (∀ ℓ : ℕ,
        (∑ j ∈ Finset.range m₁, c₁ j • forwardShift ℓ ^ j) *
        (∑ k ∈ Finset.range m₂, c₂ k • forwardShift ℓ ^ k) =
        ∑ n ∈ Finset.range m, c n • forwardShift ℓ ^ n) := by
  let m := m₁ + m₂
  let c : ℕ → ℂ := fun n =>
    ∑ j ∈ Finset.range m₁, ∑ k ∈ Finset.range m₂, if j + k = n then c₁ j * c₂ k else 0
  refine ⟨m, c, ?_, ?_⟩
  · intro θ
    rw [Finset.sum_mul_sum]
    have hterm : ∀ j ∈ Finset.range m₁, ∀ k ∈ Finset.range m₂,
        c₁ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) *
          (c₂ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
        ∑ n ∈ Finset.range m,
          (if j + k = n then c₁ j * c₂ k else 0) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
      intro j hj k hk
      have hjk : j + k ∈ Finset.range m := by
        rw [Finset.mem_range] at hj hk ⊢; omega
      rw [Finset.sum_eq_single (j + k)]
      · simp only [↓reduceIte]
        have hexp : Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
            Complex.exp (Complex.I * ((j + k : ℕ) : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc c₁ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) *
              (c₂ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
            = (c₁ j * c₂ k) * (Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) *
                Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by ring
          _ = (c₁ j * c₂ k) * Complex.exp (Complex.I * ((j + k : ℕ) : ℂ) * (θ : ℂ)) := by rw [hexp]
      · intro n _ hn
        simp [Ne.symm hn]
      · intro h; exact absurd hjk h
    calc ∑ j ∈ Finset.range m₁, ∑ k ∈ Finset.range m₂,
          c₁ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) *
            (c₂ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
        = ∑ j ∈ Finset.range m₁, ∑ k ∈ Finset.range m₂, ∑ n ∈ Finset.range m,
            (if j + k = n then c₁ j * c₂ k else 0) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
          apply Finset.sum_congr rfl; intro j hj
          apply Finset.sum_congr rfl; intro k hk
          exact hterm j hj k hk
      _ = ∑ j ∈ Finset.range m₁, ∑ n ∈ Finset.range m, ∑ k ∈ Finset.range m₂,
            (if j + k = n then c₁ j * c₂ k else 0) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
          apply Finset.sum_congr rfl; intro j _
          exact Finset.sum_comm
      _ = ∑ n ∈ Finset.range m, ∑ j ∈ Finset.range m₁, ∑ k ∈ Finset.range m₂,
            (if j + k = n then c₁ j * c₂ k else 0) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) :=
          Finset.sum_comm
      _ = ∑ n ∈ Finset.range m, c n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
          dsimp only [c]
          apply Finset.sum_congr rfl; intro n _
          simp_rw [Finset.sum_mul]
  · intro ℓ
    rw [Finset.sum_mul_sum]
    have hterm : ∀ j ∈ Finset.range m₁, ∀ k ∈ Finset.range m₂,
        (c₁ j • forwardShift ℓ ^ j) * (c₂ k • forwardShift ℓ ^ k) =
        ∑ n ∈ Finset.range m,
          (if j + k = n then c₁ j * c₂ k else 0) • forwardShift ℓ ^ n := by
      intro j hj k hk
      have hjk : j + k ∈ Finset.range m := by
        rw [Finset.mem_range] at hj hk ⊢; omega
      rw [Finset.sum_eq_single (j + k)]
      · simp only [↓reduceIte]
        ext v i
        change (c₁ j • (forwardShift ℓ ^ j)) ((c₂ k • (forwardShift ℓ ^ k)) v) i =
          ((c₁ j * c₂ k) • ((forwardShift ℓ ^ (j + k)) v)) i
        rw [pow_add]
        simp only [smul_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
        change c₂ k * (c₁ j * ((forwardShift ℓ ^ j) ((forwardShift ℓ ^ k) v)) i) =
          c₁ j * c₂ k * ((forwardShift ℓ ^ j) ((forwardShift ℓ ^ k) v)) i
        ring
      · intro n _ hn
        have hne : ¬ j + k = n := Ne.symm hn
        simp only [hne, ↓reduceIte]
        ext v i
        simp
      · intro h; exact absurd hjk h
    calc ∑ j ∈ Finset.range m₁, ∑ k ∈ Finset.range m₂,
          (c₁ j • forwardShift ℓ ^ j) * (c₂ k • forwardShift ℓ ^ k)
        = ∑ j ∈ Finset.range m₁, ∑ k ∈ Finset.range m₂, ∑ n ∈ Finset.range m,
            (if j + k = n then c₁ j * c₂ k else 0) • forwardShift ℓ ^ n := by
          apply Finset.sum_congr rfl; intro j hj
          apply Finset.sum_congr rfl; intro k hk
          exact hterm j hj k hk
      _ = ∑ j ∈ Finset.range m₁, ∑ n ∈ Finset.range m, ∑ k ∈ Finset.range m₂,
            (if j + k = n then c₁ j * c₂ k else 0) • forwardShift ℓ ^ n := by
          apply Finset.sum_congr rfl; intro j _
          exact Finset.sum_comm
      _ = ∑ n ∈ Finset.range m, ∑ j ∈ Finset.range m₁, ∑ k ∈ Finset.range m₂,
            (if j + k = n then c₁ j * c₂ k else 0) • forwardShift ℓ ^ n :=
          Finset.sum_comm
      _ = ∑ n ∈ Finset.range m, c n • forwardShift ℓ ^ n := by
          dsimp only [c]
          apply Finset.sum_congr rfl; intro n _
          ext v i
          simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, smul_apply,
            PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]

/-- Continuous functions on `[0, 2π]` are bounded. -/
lemma continuous_bounded_Icc_two_pi {φ : ℝ → ℂ} (hφ : Continuous φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖φ θ‖ ≤ M := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, left_mem_Icc.mpr (by positivity)⟩
  obtain ⟨θ₀, _, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_norm.comp hφ).continuousOn
  exact ⟨‖φ θ₀‖, norm_nonneg _, fun θ hθ => hmax hθ⟩

lemma isDiscAlgebra_mul {φ ψ : ℝ → ℂ} (hφ : IsDiscAlgebra φ) (hψ : IsDiscAlgebra ψ) :
    IsDiscAlgebra (fun θ => φ θ * ψ θ) := by
  refine ⟨hφ.1.mul hψ.1, fun ε hε => ?_⟩
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := continuous_bounded_Icc_two_pi hφ.1
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := continuous_bounded_Icc_two_pi hψ.1
  let δ₁ := ε / (2 * (M₂ + 1))
  have hδ₁ : 0 < δ₁ := by positivity
  obtain ⟨m₁, c₁, hc₁⟩ := hφ.2 δ₁ hδ₁
  let M₁' := M₁ + δ₁
  let δ₂ := ε / (2 * (M₁' + 1))
  have hδ₂ : 0 < δ₂ := by positivity
  obtain ⟨m₂, c₂, hc₂⟩ := hψ.2 δ₂ hδ₂
  obtain ⟨m, c, hcmul, _⟩ := trigPoly_mul_eq m₁ m₂ c₁ c₂
  refine ⟨m, c, fun θ hθ => ?_⟩
  rw [← hcmul θ]
  set P₁ := ∑ j ∈ Finset.range m₁, c₁ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))
  set P₂ := ∑ k ∈ Finset.range m₂, c₂ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
  have hP₁_bound : ‖P₁‖ ≤ M₁' := by
    have h1 := hc₁ θ hθ
    have h2 := hM₁ θ hθ
    calc ‖P₁‖ = ‖φ θ - (φ θ - P₁)‖ := by ring_nf
      _ ≤ ‖φ θ‖ + ‖φ θ - P₁‖ := norm_sub_le _ _
      _ ≤ M₁ + δ₁ := by linarith
  calc ‖φ θ * ψ θ - P₁ * P₂‖
      = ‖(φ θ - P₁) * ψ θ + P₁ * (ψ θ - P₂)‖ := by congr 1; ring
    _ ≤ ‖(φ θ - P₁) * ψ θ‖ + ‖P₁ * (ψ θ - P₂)‖ := norm_add_le _ _
    _ = ‖φ θ - P₁‖ * ‖ψ θ‖ + ‖P₁‖ * ‖ψ θ - P₂‖ := by rw [norm_mul, norm_mul]
    _ < δ₁ * (M₂ + 1) + (M₁' + 1) * δ₂ := by
        have ht1 : ‖φ θ - P₁‖ * ‖ψ θ‖ < δ₁ * (M₂ + 1) := by
          calc ‖φ θ - P₁‖ * ‖ψ θ‖ ≤ ‖φ θ - P₁‖ * M₂ :=
                mul_le_mul_of_nonneg_left (hM₂ θ hθ) (norm_nonneg _)
            _ < δ₁ * (M₂ + 1) := by nlinarith [hc₁ θ hθ, hM₂_nn]
        have ht2 : ‖P₁‖ * ‖ψ θ - P₂‖ < (M₁' + 1) * δ₂ := by
          calc ‖P₁‖ * ‖ψ θ - P₂‖ ≤ M₁' * ‖ψ θ - P₂‖ :=
                mul_le_mul_of_nonneg_right hP₁_bound (norm_nonneg _)
            _ < (M₁' + 1) * δ₂ := by nlinarith [hc₂ θ hθ, hM₁_nn, hδ₁]
        exact add_lt_add ht1 ht2
    _ = ε := by
        dsimp only [δ₁, δ₂]
        have hd1 : (M₂ + 1 : ℝ) ≠ 0 := by linarith
        have hd2 : (M₁' + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hd1, hd2]
        ring

/-- Multiplicativity of Toeplitz compression on the disc algebra: `T_{φ ψ} = T_φ * T_ψ`. -/
theorem toeplitzOp_mul_of_isDiscAlgebra (ℓ : ℕ) {φ ψ : ℝ → ℂ}
    (hφ : IsDiscAlgebra φ) (hψ : IsDiscAlgebra ψ) :
    toeplitzOp ℓ (fun θ => φ θ * ψ θ) (hφ.1.mul hψ.1) =
      toeplitzOp ℓ φ hφ.1 * toeplitzOp ℓ ψ hψ.1 := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := continuous_bounded_Icc_two_pi hφ.1
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := continuous_bounded_Icc_two_pi hψ.1
  have hTψ_le : ‖toeplitzOp ℓ ψ hψ.1‖ ≤ M₂ := norm_toeplitzOp_le ℓ ψ hψ.1 hM₂_nn hM₂
  let δ₁ := ε / (4 * (M₂ + 1))
  have hδ₁ : 0 < δ₁ := by positivity
  obtain ⟨m₁, c₁, hc₁⟩ := hφ.2 δ₁ hδ₁
  let M₁' := M₁ + δ₁
  let δ₂ := ε / (4 * (M₁' + 1))
  have hδ₂ : 0 < δ₂ := by positivity
  obtain ⟨m₂, c₂, hc₂⟩ := hψ.2 δ₂ hδ₂
  let P₁ : ℝ → ℂ := fun θ => ∑ j ∈ Finset.range m₁, c₁ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))
  let P₂ : ℝ → ℂ := fun θ => ∑ k ∈ Finset.range m₂, c₂ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
  have hP₁_cont : Continuous P₁ := by dsimp [P₁]; fun_prop
  have hP₂_cont : Continuous P₂ := by dsimp [P₂]; fun_prop
  have hP₁_bound : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖P₁ θ‖ ≤ M₁' := by
    intro θ hθ
    calc ‖P₁ θ‖ = ‖φ θ - (φ θ - P₁ θ)‖ := by ring_nf
      _ ≤ ‖φ θ‖ + ‖φ θ - P₁ θ‖ := norm_sub_le _ _
      _ ≤ M₁ + δ₁ := by linarith [hM₁ θ hθ, hc₁ θ hθ]
  have hTP₁_le : ‖toeplitzOp ℓ P₁ hP₁_cont‖ ≤ M₁' :=
    norm_toeplitzOp_le ℓ P₁ hP₁_cont (by positivity) hP₁_bound
  have hTP_mul : toeplitzOp ℓ (fun θ => P₁ θ * P₂ θ) (hP₁_cont.mul hP₂_cont) =
      toeplitzOp ℓ P₁ hP₁_cont * toeplitzOp ℓ P₂ hP₂_cont := by
    obtain ⟨m, c, hcmul, hcop⟩ := trigPoly_mul_eq m₁ m₂ c₁ c₂
    have hcongr : toeplitzOp ℓ (fun θ => P₁ θ * P₂ θ) (hP₁_cont.mul hP₂_cont) =
        toeplitzOp ℓ (fun θ : ℝ => ∑ n ∈ Finset.range m, c n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)))
          (by fun_prop) :=
      toeplitzOp_congr ℓ _ _ (fun θ _ => hcmul θ)
    rw [hcongr, toeplitzOp_trigPoly, ← hcop ℓ]
    dsimp only [P₁, P₂]
    rw [toeplitzOp_trigPoly, toeplitzOp_trigPoly]
  set Tφψ := toeplitzOp ℓ (fun θ => φ θ * ψ θ) (hφ.1.mul hψ.1)
  set TP₁P₂ := toeplitzOp ℓ (fun θ => P₁ θ * P₂ θ) (hP₁_cont.mul hP₂_cont)
  set Tφ := toeplitzOp ℓ φ hφ.1
  set Tψ := toeplitzOp ℓ ψ hψ.1
  set TP₁ := toeplitzOp ℓ P₁ hP₁_cont
  set TP₂ := toeplitzOp ℓ P₂ hP₂_cont
  have hdiff1 : ‖Tφψ - TP₁P₂‖ ≤ δ₁ * M₂ + M₁' * δ₂ := by
    dsimp only [Tφψ, TP₁P₂]
    rw [← toeplitzOp_sub]
    apply norm_toeplitzOp_le _ _ _ (by positivity)
    intro θ hθ
    calc ‖φ θ * ψ θ - P₁ θ * P₂ θ‖
        = ‖(φ θ - P₁ θ) * ψ θ + P₁ θ * (ψ θ - P₂ θ)‖ := by congr 1; ring
      _ ≤ ‖φ θ - P₁ θ‖ * ‖ψ θ‖ + ‖P₁ θ‖ * ‖ψ θ - P₂ θ‖ := by
          simpa [norm_mul] using norm_add_le ((φ θ - P₁ θ) * ψ θ) (P₁ θ * (ψ θ - P₂ θ))
      _ ≤ δ₁ * M₂ + M₁' * δ₂ := by
          apply add_le_add
          · exact mul_le_mul (hc₁ θ hθ).le (hM₂ θ hθ) (norm_nonneg _) hδ₁.le
          · exact mul_le_mul (hP₁_bound θ hθ) (hc₂ θ hθ).le (norm_nonneg _) (by positivity)
  have hdiff2 : ‖Tφ - TP₁‖ ≤ δ₁ := by
    dsimp only [Tφ, TP₁]
    rw [← toeplitzOp_sub]
    exact norm_toeplitzOp_le _ _ _ hδ₁.le (fun θ hθ => (hc₁ θ hθ).le)
  have hdiff3 : ‖Tψ - TP₂‖ ≤ δ₂ := by
    dsimp only [Tψ, TP₂]
    rw [← toeplitzOp_sub]
    exact norm_toeplitzOp_le _ _ _ hδ₂.le (fun θ hθ => (hc₂ θ hθ).le)
  have hident : Tφψ - Tφ * Tψ =
      (Tφψ - TP₁P₂) + (TP₁ * (TP₂ - Tψ) + (TP₁ - Tφ) * Tψ) := by
    rw [hTP_mul, mul_sub, sub_mul]
    abel
  rw [dist_eq_norm, hident]
  have hnorm_a : ‖TP₁ * (TP₂ - Tψ)‖ ≤ M₁' * δ₂ := by
    calc ‖TP₁ * (TP₂ - Tψ)‖ ≤ ‖TP₁‖ * ‖TP₂ - Tψ‖ := norm_mul_le _ _
      _ ≤ M₁' * δ₂ := by
          rw [norm_sub_rev]
          exact mul_le_mul hTP₁_le hdiff3 (norm_nonneg _) (by positivity)
  have hnorm_b : ‖(TP₁ - Tφ) * Tψ‖ ≤ δ₁ * M₂ := by
    calc ‖(TP₁ - Tφ) * Tψ‖ ≤ ‖TP₁ - Tφ‖ * ‖Tψ‖ := norm_mul_le _ _
      _ ≤ δ₁ * M₂ := by
          rw [norm_sub_rev]
          exact mul_le_mul hdiff2 hTψ_le (norm_nonneg _) hδ₁.le
  have htri : ‖(Tφψ - TP₁P₂) + (TP₁ * (TP₂ - Tψ) + (TP₁ - Tφ) * Tψ)‖ ≤
      ‖Tφψ - TP₁P₂‖ + (‖TP₁ * (TP₂ - Tψ)‖ + ‖(TP₁ - Tφ) * Tψ‖) :=
    (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have hsum_le : ‖Tφψ - TP₁P₂‖ + (‖TP₁ * (TP₂ - Tψ)‖ + ‖(TP₁ - Tφ) * Tψ‖) ≤
      2 * (δ₁ * (M₂ + 1)) + 2 * ((M₁' + 1) * δ₂) := by
    nlinarith [hdiff1, hnorm_a, hnorm_b, hδ₁, hδ₂]
  have heps : 2 * (δ₁ * (M₂ + 1)) + 2 * ((M₁' + 1) * δ₂) = ε := by
    dsimp only [δ₁, δ₂]
    have hd1 : (M₂ + 1 : ℝ) ≠ 0 := by linarith
    have hd2 : (M₁' + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hd1, hd2]
    ring
  linarith

/-- Polynomial functional calculus on the disc algebra:
`aeval (T_φ) p = T_{p ∘ φ}`. -/
lemma toeplitzOp_eval_poly (ℓ : ℕ) {φ : ℝ → ℂ} (hφ : IsDiscAlgebra φ) (p : Polynomial ℂ) :
    IsDiscAlgebra (fun θ => p.eval (φ θ)) ∧
    toeplitzOp ℓ (fun θ => p.eval (φ θ)) (p.continuous.comp hφ.1) =
      Polynomial.aeval (toeplitzOp ℓ φ hφ.1) p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    refine ⟨?_, ?_⟩
    · simpa [Polynomial.eval_add] using isDiscAlgebra_add ihp.1 ihq.1
    · have hp_c : Continuous (fun θ => p.eval (φ θ)) := p.continuous.comp hφ.1
      have hq_c : Continuous (fun θ => q.eval (φ θ)) := q.continuous.comp hφ.1
      have hcongr : toeplitzOp ℓ (fun θ => (p + q).eval (φ θ)) ((p + q).continuous.comp hφ.1) =
          toeplitzOp ℓ (fun θ => p.eval (φ θ) + q.eval (φ θ)) (hp_c.add hq_c) :=
        toeplitzOp_congr ℓ _ _ (fun θ _ => Polynomial.eval_add)
      rw [hcongr, toeplitzOp_add ℓ _ _ hp_c hq_c, ihp.2, ihq.2, map_add]
  | monomial n a =>
    have hpow : ∀ k : ℕ,
        IsDiscAlgebra (fun θ => φ θ ^ k) ∧
        toeplitzOp ℓ (fun θ => φ θ ^ k) (hφ.1.pow k) = toeplitzOp ℓ φ hφ.1 ^ k := by
      intro k
      induction k with
      | zero =>
        refine ⟨by simpa using isDiscAlgebra_const (1 : ℂ), ?_⟩
        simpa using toeplitzOp_const ℓ (1 : ℂ)
      | succ m ihm =>
        refine ⟨?_, ?_⟩
        · simpa [pow_succ] using isDiscAlgebra_mul ihm.1 hφ
        · have hcongr : toeplitzOp ℓ (fun θ => φ θ ^ (m + 1)) (hφ.1.pow (m + 1)) =
              toeplitzOp ℓ (fun θ => φ θ ^ m * φ θ) ((hφ.1.pow m).mul hφ.1) :=
            toeplitzOp_congr ℓ _ _ (fun θ _ => pow_succ (φ θ) m)
          rw [hcongr, toeplitzOp_mul_of_isDiscAlgebra ℓ ihm.1 hφ, ihm.2, pow_succ]
    refine ⟨?_, ?_⟩
    · simpa [Polynomial.eval_monomial] using isDiscAlgebra_smul a (hpow n).1
    · have hpn : Continuous (fun θ : ℝ => φ θ ^ n) := hφ.1.pow n
      have hcongr : toeplitzOp ℓ (fun θ => (Polynomial.monomial n a).eval (φ θ))
          ((Polynomial.monomial n a).continuous.comp hφ.1) =
          toeplitzOp ℓ (fun θ => a * φ θ ^ n) (continuous_const.mul hpn) :=
        toeplitzOp_congr ℓ _ _ (fun θ _ => Polynomial.eval_monomial)
      rw [hcongr, toeplitzOp_smul ℓ a (fun θ => φ θ ^ n) hpn, (hpow n).2]
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Any function continuous on `𝔻̄` and holomorphic on `𝔻` restricts on `𝕋` to a disc algebra
function (via radial dilation and Cauchy power series). -/
lemma isDiscAlgebra_of_continuousOn_differentiableOn {g : ℂ → ℂ}
    (hcont : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hdiff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) :
    IsDiscAlgebra (fun θ : ℝ => g (Complex.exp (Complex.I * (θ : ℂ)))) := by
  have hcircle_mem : ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro θ
    rw [mem_closedBall_zero_iff, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hφ_cont : Continuous (fun θ : ℝ => g (Complex.exp (Complex.I * (θ : ℂ)))) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have h1 : ContinuousAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) θ := by fun_prop
    have h2 : Tendsto (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) (𝓝 θ)
        (𝓝[Metric.closedBall (0 : ℂ) 1] (Complex.exp (Complex.I * (θ : ℂ)))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1.tendsto
        (Eventually.of_forall hcircle_mem)
    exact (hcont _ (hcircle_mem θ)).tendsto.comp h2
  refine ⟨hφ_cont, fun ε hε => ?_⟩
  have hunif : UniformContinuousOn g (Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / 2) (half_pos hε)
  let ρ : ℝ := max (1 / 2) (1 - δ / 2)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt : ρ < 1 := max_lt (by norm_num) (by linarith)
  have h1subρ : 1 - ρ < δ := by
    have : 1 - δ / 2 ≤ ρ := le_max_right _ _
    linarith
  let gρ : ℂ → ℂ := fun z => g ((ρ : ℂ) * z)
  let Rval : ℝ := (1 + ρ⁻¹) / 2
  have h1_lt_ρinv : 1 < ρ⁻¹ := one_lt_inv₀ hρ_pos |>.mpr hρ_lt
  have h1_lt_R : 1 < Rval := by dsimp [Rval]; linarith
  have hR_lt_ρinv : Rval < ρ⁻¹ := by dsimp [Rval]; linarith
  let R : NNReal := ⟨Rval, by linarith⟩
  have hR_pos : (0 : NNReal) < R := by
    change (0 : ℝ) < Rval; linarith
  have hgρ_diff : DifferentiableOn ℂ gρ (Metric.closedBall (0 : ℂ) (R : ℝ)) := by
    intro z hz
    have hz_ball : (ρ : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      have hzR : ‖z‖ ≤ Rval := mem_closedBall_zero_iff.mp hz
      calc ρ * ‖z‖ ≤ ρ * Rval := mul_le_mul_of_nonneg_left hzR hρ_pos.le
        _ < ρ * ρ⁻¹ := mul_lt_mul_of_pos_left hR_lt_ρinv hρ_pos
        _ = 1 := mul_inv_cancel₀ hρ_pos.ne'
    have hd_g : DifferentiableAt ℂ g ((ρ : ℂ) * z) :=
      (hdiff _ hz_ball).differentiableAt (isOpen_ball.mem_nhds hz_ball)
    have hd_lin : DifferentiableAt ℂ (fun w : ℂ => (ρ : ℂ) * w) z :=
      (differentiableAt_const _).mul differentiableAt_id
    exact (hd_g.comp z hd_lin).differentiableWithinAt
  have hfps := hgρ_diff.hasFPowerSeriesOnBall hR_pos
  let r' : NNReal := ⟨(1 + Rval) / 2, by linarith⟩
  have hr'_lt_R : (r' : ENNReal) < (R : ENNReal) := by
    rw [ENNReal.coe_lt_coe]
    change (1 + Rval) / 2 < Rval
    linarith
  have h1_lt_r' : (1 : ℝ) < (r' : ℝ) := by
    change 1 < (1 + Rval) / 2
    linarith
  have htend := hfps.tendstoUniformlyOn hr'_lt_R
  rw [Metric.tendstoUniformlyOn_iff] at htend
  obtain ⟨m, hm⟩ := (htend (ε / 2) (half_pos hε)).exists_forall_of_atTop
  let p := cauchyPowerSeries gρ 0 R
  let c : ℕ → ℂ := fun k => p k (fun _ => 1)
  refine ⟨m, c, fun θ _ => ?_⟩
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hz_ball_r' : z ∈ Metric.ball (0 : ℂ) (r' : ℝ) := by
    rw [mem_ball_zero_iff, hz_norm]; exact h1_lt_r'
  have hps_eq : p.partialSum m z =
      ∑ k ∈ Finset.range m, c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
    unfold FormalMultilinearSeries.partialSum
    apply Finset.sum_congr rfl
    intro k _
    have hsmul : (fun _ : Fin k => z) = (fun _ : Fin k => z • (1 : ℂ)) := by
      ext _; simp
    rw [hsmul, ContinuousMultilinearMap.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hzk : z ^ k = Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    rw [hzk]
    dsimp only [c]
    ring
  have hclose1 : ‖gρ z - p.partialSum m z‖ < ε / 2 := by
    have h := hm m le_rfl z hz_ball_r'
    simpa [dist_eq_norm, zero_add] using h
  have hclose2 : ‖g z - gρ z‖ < ε / 2 := by
    have hmem1 : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, hz_norm]
    have hmem2 : (ρ : ℂ) * z ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ_pos.le, hz_norm, mul_one]
      exact hρ_lt.le
    have hdist : dist z ((ρ : ℂ) * z) < δ := by
      rw [dist_eq_norm]
      have hrew : z - (ρ : ℂ) * z = ((1 - ρ : ℝ) : ℂ) * z := by push_cast; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz_norm, mul_one]
      exact h1subρ
    simpa [dist_eq_norm, gρ, norm_sub_rev] using hδ z hmem1 ((ρ : ℂ) * z) hmem2 hdist
  rw [← hps_eq]
  calc ‖g z - p.partialSum m z‖
      = ‖(g z - gρ z) + (gρ z - p.partialSum m z)‖ := by congr 1; ring
    _ ≤ ‖g z - gρ z‖ + ‖gρ z - p.partialSum m z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hclose2 hclose1
    _ = ε := add_halves ε

/-! ### Section 7: Auxiliary blocks `W`, Lemma 3.2, and resolvent estimate -/

/-- The finite-dimensional auxiliary block `W = r ∑_{k=1}^{ℓ-1} a_k J_ℓ^k`. -/
def auxBlockOp (α r : ℝ) (ℓ : ℕ) :
    EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ) :=
  ∑ k ∈ Finset.range ℓ, ((r : ℂ) * (fracBinomCoeff α k : ℂ)) • forwardShift ℓ ^ k

lemma continuous_r_fAlpha_circle {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (r : ℝ) :
    Continuous (fun θ : ℝ => (r : ℂ) * fAlpha α (Complex.exp (Complex.I * (θ : ℂ)))) := by
  have h1 : Continuous (fun θ : ℝ => fAlpha α (Complex.exp (Complex.I * (θ : ℂ)))) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hcircle : ∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro t; rw [mem_closedBall_zero_iff, mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hcont : ContinuousAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) θ := by fun_prop
    have htend : Tendsto (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) (𝓝 θ)
        (𝓝[Metric.closedBall (0 : ℂ) 1] (Complex.exp (Complex.I * (θ : ℂ)))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont.tendsto
        (Eventually.of_forall hcircle)
    exact (fAlpha_continuousOn hα _ (hcircle θ)).tendsto.comp htend
  exact continuous_const.mul h1

lemma isDiscAlgebra_r_fAlpha {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (r : ℝ) :
    IsDiscAlgebra (fun θ : ℝ => (r : ℂ) * fAlpha α (Complex.exp (Complex.I * (θ : ℂ)))) := by
  refine ⟨continuous_r_fAlpha_circle hα r, fun ε hε => ?_⟩
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨0, fun _ => 0, fun θ _ => ?_⟩
    simpa using hε
  · have hrpos : 0 < |r| := abs_pos.mpr hr0
    have hunif := tendstoUniformlyOn_fAlpha_partialSums hα
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨m, hm⟩ := (hunif (ε / |r|) (div_pos hε hrpos)).exists_forall_of_atTop
    refine ⟨m, fun k => (r : ℂ) * (fracBinomCoeff α k : ℂ), fun θ _ => ?_⟩
    have hmem : Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hspec := hm m le_rfl (Complex.exp (Complex.I * (θ : ℂ))) hmem
    rw [dist_eq_norm] at hspec
    have hrew : (r : ℂ) * fAlpha α (Complex.exp (Complex.I * (θ : ℂ))) -
        ∑ k ∈ Finset.range m, (r : ℂ) * (fracBinomCoeff α k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        (r : ℂ) * (fAlpha α (Complex.exp (Complex.I * (θ : ℂ))) -
          ∑ k ∈ Finset.range m, (fracBinomCoeff α k : ℂ) *
            (Complex.exp (Complex.I * (θ : ℂ))) ^ k) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [← Complex.exp_nat_mul]
      have : (k : ℂ) * (Complex.I * (θ : ℂ)) = Complex.I * (k : ℂ) * (θ : ℂ) := by ring
      rw [this]; ring
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |r| * ‖fAlpha α (Complex.exp (Complex.I * (θ : ℂ))) -
            ∑ k ∈ Finset.range m, (fracBinomCoeff α k : ℂ) *
              (Complex.exp (Complex.I * (θ : ℂ))) ^ k‖
        < |r| * (ε / |r|) := mul_lt_mul_of_pos_left hspec hrpos
      _ = ε := mul_div_cancel₀ ε hrpos.ne'

/-- `auxBlockOp α r ℓ` equals the Toeplitz compression of `θ ↦ r f_α(e^{iθ})`. -/
lemma auxBlockOp_eq_toeplitzOp {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (r : ℝ) (ℓ : ℕ) :
    auxBlockOp α r ℓ =
      toeplitzOp ℓ (fun θ => (r : ℂ) * fAlpha α (Complex.exp (Complex.I * (θ : ℂ))))
        (continuous_r_fAlpha_circle hα r) := by
  apply eq_of_forall_dist_le
  intro ε hε
  rw [dist_eq_norm]
  have hunif := tendstoUniformlyOn_fAlpha_partialSums hα
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨m₀, hm₀⟩ := (hunif (ε / (|r| + 1)) (by positivity)).exists_forall_of_atTop
  let m := max m₀ ℓ
  let P : ℝ → ℂ := fun θ =>
    ∑ k ∈ Finset.range m, ((r : ℂ) * (fracBinomCoeff α k : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
  have hP_cont : Continuous P := by dsimp [P]; fun_prop
  have hTP : toeplitzOp ℓ P hP_cont = auxBlockOp α r ℓ := by
    dsimp only [P]
    rw [toeplitzOp_trigPoly]
    unfold auxBlockOp
    symm
    apply Finset.sum_subset (Finset.range_mono (le_max_right m₀ ℓ))
    intro k _ hk
    have hge : ℓ ≤ k := by simpa [Finset.mem_range] using hk
    rw [forwardShift_pow_eq_zero ℓ hge]
    ext v i
    simp
  rw [← hTP, norm_sub_rev, ← toeplitzOp_sub]
  apply norm_toeplitzOp_le _ _ _ hε.le
  intro θ _
  have hmem : Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hspec := hm₀ m (le_max_left m₀ ℓ) (Complex.exp (Complex.I * (θ : ℂ))) hmem
  rw [dist_eq_norm] at hspec
  have hrew : (r : ℂ) * fAlpha α (Complex.exp (Complex.I * (θ : ℂ))) - P θ =
      (r : ℂ) * (fAlpha α (Complex.exp (Complex.I * (θ : ℂ))) -
        ∑ k ∈ Finset.range m, (fracBinomCoeff α k : ℂ) *
          (Complex.exp (Complex.I * (θ : ℂ))) ^ k) := by
    dsimp only [P]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [← Complex.exp_nat_mul]
    have : (k : ℂ) * (Complex.I * (θ : ℂ)) = Complex.I * (k : ℂ) * (θ : ℂ) := by ring
    rw [this]; ring
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hle1 : |r| ≤ |r| + 1 := by linarith
  have hpos : (0 : ℝ) < |r| + 1 := by positivity
  calc |r| * ‖fAlpha α (Complex.exp (Complex.I * (θ : ℂ))) -
          ∑ k ∈ Finset.range m, (fracBinomCoeff α k : ℂ) *
            (Complex.exp (Complex.I * (θ : ℂ))) ^ k‖
      ≤ (|r| + 1) * (ε / (|r| + 1)) :=
        mul_le_mul hle1 hspec.le (norm_nonneg _) hpos.le
    _ = ε := mul_div_cancel₀ ε hpos.ne'

/-- `auxBlockOp α r ℓ` has operator norm at most `r` (hence `< 1` for `r < 1`). -/
lemma norm_auxBlockOp_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) (ℓ : ℕ) :
    ‖auxBlockOp α r ℓ‖ ≤ r := by
  rw [auxBlockOp_eq_toeplitzOp hα r ℓ]
  apply norm_toeplitzOp_le _ _ _ hr
  intro θ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  have hz : ‖Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  calc r * ‖fAlpha α (Complex.exp (Complex.I * (θ : ℂ)))‖
      ≤ r * 1 := mul_le_mul_of_nonneg_left (norm_fAlpha_le_one hα hz) hr
    _ = r := mul_one r

/-- Coordinate behavior of `auxBlockOp`: it shifts support up by at least 1 and scales
the leading entry by `r * α`. -/
lemma auxBlockOp_support {α r : ℝ} {ℓ : ℕ} (v : EuclideanSpace ℂ (Fin ℓ)) (j : ℕ)
    (hv : ∀ i : Fin ℓ, i.1 < j → v i = 0) :
    (∀ i : Fin ℓ, i.1 < j + 1 → auxBlockOp α r ℓ v i = 0) ∧
    (∀ hj : j + 1 < ℓ,
      auxBlockOp α r ℓ v ⟨j + 1, hj⟩ = ((r : ℂ) * (α : ℂ)) * v ⟨j, by omega⟩) := by
  have heval : ∀ i : Fin ℓ,
      auxBlockOp α r ℓ v i =
        ∑ k ∈ Finset.range ℓ,
          ((r : ℂ) * (fracBinomCoeff α k : ℂ)) *
            (if h : k ≤ i.1 then v ⟨i.1 - k, by omega⟩ else 0) := by
    intro i
    unfold auxBlockOp
    rw [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_apply, PiLp.smul_apply, smul_eq_mul, forwardShift_pow_apply]
  constructor
  · intro i hi
    rw [heval]
    apply Finset.sum_eq_zero
    intro k _
    cases k with
    | zero => simp
    | succ m =>
      split_ifs with hle
      · have hlt : (⟨i.1 - (m + 1), by omega⟩ : Fin ℓ).1 < j := by dsimp only; omega
        rw [hv ⟨i.1 - (m + 1), by omega⟩ hlt, mul_zero]
      · simp
  · intro hj
    rw [heval]
    have h1mem : (1 : ℕ) ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1]
    · have h1le : 1 ≤ j + 1 := by omega
      simp only [fracBinomCoeff_one, h1le, ↓reduceDIte, Nat.add_sub_cancel]
    · intro k _ hk1
      cases k with
      | zero => simp
      | succ m =>
        have hm : 2 ≤ m + 1 := by omega
        split_ifs with hle
        · have hlt : (⟨j + 1 - (m + 1), by omega⟩ : Fin ℓ).1 < j := by
            dsimp only at hle ⊢; omega
          rw [hv ⟨j + 1 - (m + 1), by omega⟩ hlt, mul_zero]
        · simp
    · intro h; exact absurd h1mem h

/-- `auxBlockOp α r ℓ` is a cyclic nilpotent operator for `α ∈ (0, 1)`, `r > 0`, `ℓ ≥ 1`. -/
lemma isCyclicNilpotent_auxBlockOp {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {r : ℝ} (hr : 0 < r) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsCyclicNilpotent (auxBlockOp α r ℓ) := by
  set W := auxBlockOp α r ℓ
  constructor
  · -- Nilpotency: W^ℓ = 0 because W = J_ℓ * Q and J_ℓ commutes with Q
    refine ⟨ℓ, ?_⟩
    let Q : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ) :=
      ∑ m ∈ Finset.range (ℓ - 1),
        ((r : ℂ) * (fracBinomCoeff α (m + 1) : ℂ)) • forwardShift ℓ ^ m
    have hWQ : W = forwardShift ℓ * Q := by
      dsimp only [W, Q, auxBlockOp]
      rw [Finset.mul_sum]
      have hset : Finset.range ℓ = Finset.range ((ℓ - 1) + 1) := congrArg Finset.range (by omega)
      rw [hset, Finset.sum_range_succ']
      simp only [fracBinomCoeff_zero, Complex.ofReal_zero, mul_zero]
      have hzero_term : (0 : ℂ) • forwardShift ℓ ^ 0 = 0 := by ext v i; simp
      rw [hzero_term, add_zero]
      apply Finset.sum_congr rfl
      intro m _
      ext v i
      change ((r : ℂ) * (fracBinomCoeff α (m + 1) : ℂ)) • ((forwardShift ℓ ^ (m + 1)) v) i =
        (forwardShift ℓ (((r : ℂ) * (fracBinomCoeff α (m + 1) : ℂ)) • ((forwardShift ℓ ^ m) v))) i
      rw [map_smul, pow_succ']
      rfl
    have hcomm : Commute (forwardShift ℓ) Q := by
      dsimp only [Commute, SemiconjBy, Q]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      apply ContinuousLinearMap.ext
      intro v
      change forwardShift ℓ (((r : ℂ) * (fracBinomCoeff α (m + 1) : ℂ)) • (forwardShift ℓ ^ m) v) =
        ((r : ℂ) * (fracBinomCoeff α (m + 1) : ℂ)) • ((forwardShift ℓ ^ m) (forwardShift ℓ v))
      rw [map_smul]
      congr 1
      have hpow : forwardShift ℓ * forwardShift ℓ ^ m = forwardShift ℓ ^ m * forwardShift ℓ := by
        rw [← pow_succ', ← pow_succ]
      exact congrArg (fun T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ) => T v) hpow
    rw [hWQ, hcomm.mul_pow, forwardShift_pow_eq_zero ℓ le_rfl, zero_mul]
  · -- Cyclicity with e_0
    let e : Fin ℓ → EuclideanSpace ℂ (Fin ℓ) := fun j => PiLp.single 2 j (1 : ℂ)
    let e₀ : EuclideanSpace ℂ (Fin ℓ) := e ⟨0, by omega⟩
    refine ⟨e₀, ?_⟩
    set M : Submodule ℂ (EuclideanSpace ℂ (Fin ℓ)) :=
      Submodule.span ℂ (Set.range (fun k : ℕ => (W ^ k) e₀))
    have horbit : ∀ j : ℕ,
        (∀ i : Fin ℓ, i.1 < j → ((W ^ j) e₀) i = 0) ∧
        (∀ hj : j < ℓ, ((W ^ j) e₀) ⟨j, hj⟩ = ((r : ℂ) * (α : ℂ)) ^ j) := by
      intro j
      induction j with
      | zero =>
        refine ⟨fun i hi => by omega, fun hj => ?_⟩
        simp [e₀, e]
      | succ m ih =>
        have hstep : (W ^ (m + 1)) e₀ = W ((W ^ m) e₀) := by rw [pow_succ']; rfl
        rw [hstep]
        have hsup := auxBlockOp_support (α := α) (r := r) ((W ^ m) e₀) m ih.1
        refine ⟨hsup.1, fun hm1 => ?_⟩
        rw [hsup.2 hm1, ih.2 (by omega), pow_succ']
    have hbasis_decomp : ∀ v : EuclideanSpace ℂ (Fin ℓ), v = ∑ i : Fin ℓ, (v i) • e i := by
      intro v
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single k]
      · simp [e]
      · intro i _ hik
        simp [e, hik.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    -- Descending induction: e ⟨ℓ - 1 - d, _⟩ ∈ M for all d < ℓ
    have he_mem : ∀ d : ℕ, ∀ hd : d < ℓ, e ⟨ℓ - 1 - d, by omega⟩ ∈ M := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro hd
        let j : ℕ := ℓ - 1 - d
        have hj : j < ℓ := by omega
        have hwM : (W ^ j) e₀ ∈ M := Submodule.subset_span ⟨j, rfl⟩
        have htailM : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => j < i.1),
            (((W ^ j) e₀) i) • e i ∈ M := by
          apply Submodule.sum_mem
          intro i hi
          rw [Finset.mem_filter] at hi
          apply Submodule.smul_mem
          let d' : ℕ := ℓ - 1 - i.1
          have hd'_lt : d' < d := by dsimp [d', j] at *; omega
          have hi_eq : i = ⟨ℓ - 1 - d', by omega⟩ := Fin.ext (by dsimp [d']; omega)
          rw [hi_eq]
          exact ih d' hd'_lt (by omega)
        have hsplit : (W ^ j) e₀ =
            (((W ^ j) e₀) ⟨j, hj⟩) • e ⟨j, hj⟩ +
            ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => j < i.1),
              (((W ^ j) e₀) i) • e i := by
          conv_lhs => rw [hbasis_decomp ((W ^ j) e₀)]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin ℓ => j < i.1)]
          rw [add_comm]
          congr 1
          rw [Finset.sum_eq_single ⟨j, hj⟩]
          · intro i hi hne
            rw [Finset.mem_filter] at hi
            have hilt : i.1 < j := by
              have : i.1 ≠ j := fun h => hne (Fin.ext h)
              omega
            rw [(horbit j).1 i hilt, zero_smul]
          · intro h
            exfalso
            apply h
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
        have hleadM : (((r : ℂ) * (α : ℂ)) ^ j) • e ⟨j, hj⟩ ∈ M := by
          have hsub : (((W ^ j) e₀) ⟨j, hj⟩) • e ⟨j, hj⟩ =
              (W ^ j) e₀ - ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => j < i.1),
                (((W ^ j) e₀) i) • e i := eq_sub_of_add_eq hsplit.symm
          rw [← (horbit j).2 hj, hsub]
          exact Submodule.sub_mem M hwM htailM
        have hcne : ((r : ℂ) * (α : ℂ)) ^ j ≠ 0 := by
          apply pow_ne_zero
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
            (Complex.ofReal_ne_zero.mpr hα.1.ne')
        have := Submodule.smul_mem M (((r : ℂ) * (α : ℂ)) ^ j)⁻¹ hleadM
        rwa [smul_smul, inv_mul_cancel₀ hcne, one_smul] at this
    rw [eq_top_iff]
    intro v _
    rw [hbasis_decomp v]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    let d : ℕ := ℓ - 1 - i.1
    have hi_eq : i = ⟨ℓ - 1 - d, by omega⟩ := Fin.ext (by dsimp [d]; omega)
    rw [hi_eq]
    exact he_mem d (by omega)

/-- Witness estimate (Eq. 3.4): for `1 ≤ N < ℓ`,
`‖(1 - W) u‖ ≤ (1 - r) + √(N / ℓ) + (N + 1)^(-α)`. -/
lemma norm_one_sub_auxBlockOp_witnessVec_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) {N ℓ : ℕ} (hN : 1 ≤ N) (hNℓ : N < ℓ) :
    ‖((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - auxBlockOp α r ℓ)
        (witnessVec ℓ)‖ ≤
      (1 - r) + Real.sqrt ((N : ℝ) / (ℓ : ℝ)) + ((N : ℝ) + 1) ^ (-α) := by
  have hℓ : 1 ≤ ℓ := by omega
  set I : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ) := 1
  set u := witnessVec ℓ
  have hu : ‖u‖ = 1 := norm_witnessVec hℓ
  have hsum_all : ∑ k ∈ Finset.range ℓ, fracBinomCoeff α k + prodTerm α (ℓ - 1) = 1 := by
    have hset : Finset.range ℓ = Finset.range ((ℓ - 1) + 1) := congrArg Finset.range (by omega)
    rw [hset, sum_range_fracBinomCoeff]
    ring
  have hdecomp : (I - auxBlockOp α r ℓ) u =
      ((1 - r : ℝ) : ℂ) • u +
      (r : ℂ) • (∑ k ∈ Finset.range (N + 1),
          (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u)) +
      (r : ℂ) • (∑ k ∈ Finset.Ico (N + 1) ℓ,
          (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u)) +
      (r : ℂ) • ((prodTerm α (ℓ - 1) : ℂ) • u) := by
    have hsplit_sum : ∀ f : ℕ → EuclideanSpace ℂ (Fin ℓ),
        ∑ k ∈ Finset.range ℓ, f k =
        ∑ k ∈ Finset.range (N + 1), f k + ∑ k ∈ Finset.Ico (N + 1) ℓ, f k := by
      intro f
      have hdisj : Disjoint (Finset.range (N + 1)) (Finset.Ico (N + 1) ℓ) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_range] at hk1
        rw [Finset.mem_Ico] at hk2
        omega
      have hunion : Finset.range (N + 1) ∪ Finset.Ico (N + 1) ℓ = Finset.range ℓ := by
        ext k
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [← Finset.sum_union hdisj, hunion]
    have haux_u : auxBlockOp α r ℓ u =
        (r : ℂ) • ∑ k ∈ Finset.range ℓ, (fracBinomCoeff α k : ℂ) • ((forwardShift ℓ ^ k) u) := by
      unfold auxBlockOp
      rw [Finset.smul_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_smul]
    have hsum1 : ∑ k ∈ Finset.range ℓ, (fracBinomCoeff α k : ℂ) • u +
        (prodTerm α (ℓ - 1) : ℂ) • u = u := by
      rw [← Finset.sum_smul, ← add_smul]
      have hC : ∑ k ∈ Finset.range ℓ, (fracBinomCoeff α k : ℂ) + (prodTerm α (ℓ - 1) : ℂ) = 1 := by
        exact_mod_cast hsum_all
      rw [hC, one_smul]
    have hI_sub : (I - auxBlockOp α r ℓ) u =
        ((1 - r : ℝ) : ℂ) • u +
        (r : ℂ) • (∑ k ∈ Finset.range ℓ,
          (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u) +
          (prodTerm α (ℓ - 1) : ℂ) • u) := by
      have hterm : ∑ k ∈ Finset.range ℓ,
          (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u) =
          ∑ k ∈ Finset.range ℓ, (fracBinomCoeff α k : ℂ) • u -
          ∑ k ∈ Finset.range ℓ, (fracBinomCoeff α k : ℂ) • ((forwardShift ℓ ^ k) u) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        simp [I, smul_sub]
      rw [hterm, sub_add_eq_add_sub, hsum1, smul_sub, ← haux_u]
      simp only [sub_apply, one_apply_eq_self, I]
      push_cast
      rw [sub_smul, one_smul]
      abel
    rw [hI_sub, hsplit_sum, smul_add, smul_add]
    abel
  have hterm1 : ‖((1 - r : ℝ) : ℂ) • u‖ = 1 - r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.2]), hu, mul_one]
  have hterm2 : ‖(r : ℂ) • (∑ k ∈ Finset.range (N + 1),
      (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u))‖ ≤
      Real.sqrt ((N : ℝ) / (ℓ : ℝ)) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    have hsum_le : ‖∑ k ∈ Finset.range (N + 1),
        (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u)‖ ≤
        Real.sqrt ((N : ℝ) / (ℓ : ℝ)) := by
      calc ‖∑ k ∈ Finset.range (N + 1),
            (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u)‖
          ≤ ∑ k ∈ Finset.range (N + 1),
              ‖(fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (N + 1),
              fracBinomCoeff α k * Real.sqrt ((N : ℝ) / (ℓ : ℝ)) := by
            apply Finset.sum_le_sum
            intro k hk
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (fracBinomCoeff_nonneg hα k)]
            apply mul_le_mul_of_nonneg_left _ (fracBinomCoeff_nonneg hα k)
            calc ‖(I - forwardShift ℓ ^ k) u‖
                ≤ Real.sqrt ((min k ℓ : ℝ) / (ℓ : ℝ)) :=
                  norm_one_sub_forwardShift_pow_witnessVec_le hℓ k
              _ ≤ Real.sqrt ((N : ℝ) / (ℓ : ℝ)) := by
                  apply Real.sqrt_le_sqrt
                  apply div_le_div_of_nonneg_right _ (by positivity)
                  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                  have : (min k ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast min_le_left k ℓ
                  linarith [show (k : ℝ) ≤ (N : ℝ) by exact_mod_cast hkN]
        _ = (∑ k ∈ Finset.range (N + 1), fracBinomCoeff α k) * Real.sqrt ((N : ℝ) / (ℓ : ℝ)) := by
            rw [← Finset.sum_mul]
        _ ≤ 1 * Real.sqrt ((N : ℝ) / (ℓ : ℝ)) := by
            rw [sum_range_fracBinomCoeff]
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
            linarith [prodTerm_pos hα N]
        _ = Real.sqrt ((N : ℝ) / (ℓ : ℝ)) := one_mul _
    calc r * ‖∑ k ∈ Finset.range (N + 1),
            (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u)‖
        ≤ 1 * Real.sqrt ((N : ℝ) / (ℓ : ℝ)) :=
          mul_le_mul hr.2.le hsum_le (norm_nonneg _) zero_le_one
      _ = Real.sqrt ((N : ℝ) / (ℓ : ℝ)) := one_mul _
  have hterm34 :
      ‖(r : ℂ) • (∑ k ∈ Finset.Ico (N + 1) ℓ,
          (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u)) +
        (r : ℂ) • ((prodTerm α (ℓ - 1) : ℂ) • u)‖ ≤
      ((N : ℝ) + 1) ^ (-α) := by
    have hsum_Ico : ∑ k ∈ Finset.Ico (N + 1) ℓ, fracBinomCoeff α k + prodTerm α (ℓ - 1) =
        prodTerm α N := by
      have hdisj : Disjoint (Finset.range (N + 1)) (Finset.Ico (N + 1) ℓ) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
      have hunion : Finset.range (N + 1) ∪ Finset.Ico (N + 1) ℓ = Finset.range ℓ := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have h := Finset.sum_union (f := fracBinomCoeff α) hdisj
      rw [hunion, sum_range_fracBinomCoeff] at h
      linarith
    have hnorm3 : ‖(r : ℂ) • (∑ k ∈ Finset.Ico (N + 1) ℓ,
        (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u))‖ ≤
        ∑ k ∈ Finset.Ico (N + 1) ℓ, fracBinomCoeff α k := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      have hle : ‖∑ k ∈ Finset.Ico (N + 1) ℓ,
          (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u)‖ ≤
          ∑ k ∈ Finset.Ico (N + 1) ℓ, fracBinomCoeff α k := by
        calc ‖∑ k ∈ Finset.Ico (N + 1) ℓ,
              (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u)‖
            ≤ ∑ k ∈ Finset.Ico (N + 1) ℓ,
                ‖(fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u)‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.Ico (N + 1) ℓ, fracBinomCoeff α k := by
              apply Finset.sum_le_sum
              intro k _
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (fracBinomCoeff_nonneg hα k)]
              have hk1 : ‖(I - forwardShift ℓ ^ k) u‖ ≤ 1 := by
                calc ‖(I - forwardShift ℓ ^ k) u‖
                    ≤ Real.sqrt ((min k ℓ : ℝ) / (ℓ : ℝ)) :=
                      norm_one_sub_forwardShift_pow_witnessVec_le hℓ k
                  _ ≤ Real.sqrt 1 := by
                      apply Real.sqrt_le_sqrt
                      rw [div_le_one (by positivity)]
                      exact_mod_cast min_le_right k ℓ
                  _ = 1 := Real.sqrt_one
              calc fracBinomCoeff α k * ‖(I - forwardShift ℓ ^ k) u‖
                  ≤ fracBinomCoeff α k * 1 :=
                    mul_le_mul_of_nonneg_left hk1 (fracBinomCoeff_nonneg hα k)
                _ = fracBinomCoeff α k := mul_one _
      calc r * ‖∑ k ∈ Finset.Ico (N + 1) ℓ,
              (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u)‖
          ≤ 1 * ∑ k ∈ Finset.Ico (N + 1) ℓ, fracBinomCoeff α k :=
            mul_le_mul hr.2.le hle (norm_nonneg _) zero_le_one
        _ = ∑ k ∈ Finset.Ico (N + 1) ℓ, fracBinomCoeff α k := one_mul _
    have hnorm4 : ‖(r : ℂ) • ((prodTerm α (ℓ - 1) : ℂ) • u)‖ ≤ prodTerm α (ℓ - 1) := by
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le, Real.norm_of_nonneg (prodTerm_pos hα (ℓ - 1)).le, hu, mul_one]
      nlinarith [hr.2, prodTerm_pos hα (ℓ - 1)]
    calc ‖(r : ℂ) • (∑ k ∈ Finset.Ico (N + 1) ℓ,
            (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u)) +
          (r : ℂ) • ((prodTerm α (ℓ - 1) : ℂ) • u)‖
        ≤ ‖(r : ℂ) • (∑ k ∈ Finset.Ico (N + 1) ℓ,
            (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u))‖ +
          ‖(r : ℂ) • ((prodTerm α (ℓ - 1) : ℂ) • u)‖ := norm_add_le _ _
      _ ≤ ∑ k ∈ Finset.Ico (N + 1) ℓ, fracBinomCoeff α k + prodTerm α (ℓ - 1) :=
          add_le_add hnorm3 hnorm4
      _ = prodTerm α N := hsum_Ico
      _ ≤ ((N : ℝ) + 1) ^ (-α) := prodTerm_le_rpow hα N
  set v₁ := ((1 - r : ℝ) : ℂ) • u
  set v₂ := (r : ℂ) • (∑ k ∈ Finset.range (N + 1),
      (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u))
  set v₃ := (r : ℂ) • (∑ k ∈ Finset.Ico (N + 1) ℓ,
      (fracBinomCoeff α k : ℂ) • ((I - forwardShift ℓ ^ k) u)) +
      (r : ℂ) • ((prodTerm α (ℓ - 1) : ℂ) • u)
  have hgroup : (I - auxBlockOp α r ℓ) u = (v₁ + v₂) + v₃ := by
    rw [hdecomp]
    dsimp only [v₁, v₂, v₃]
    abel
  rw [hgroup]
  have htri1 : ‖(v₁ + v₂) + v₃‖ ≤ ‖v₁ + v₂‖ + ‖v₃‖ := norm_add_le _ _
  have htri2 : ‖v₁ + v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := norm_add_le _ _
  linarith

/-- Existence of auxiliary blocks for fixed `α ∈ (0, 1)` and `ρ > 0`, including
the Toeplitz representation, polynomial bound (Eq. 3.2), and resolvent bound for Appendix B. -/
theorem auxBlock_exists {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (r : ℝ) (_ : r ∈ Set.Ioo (0 : ℝ) 1) (ℓ : ℕ) (_ : 1 ≤ ℓ)
      (W : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ))
      (u : EuclideanSpace ℂ (Fin ℓ)),
      (W = toeplitzOp ℓ (fun θ => (r : ℂ) * fAlpha α (Complex.exp (Complex.I * (θ : ℂ))))
            (continuous_r_fAlpha_circle hα r)) ∧
      ‖W‖ < 1 ∧
      IsCyclicNilpotent W ∧
      ‖u‖ = 1 ∧
      ‖((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - W) u‖ ≤ ρ ∧
      (∀ (p : Polynomial ℂ) (M : ℝ),
        (∀ x ∈ Set.Icc (0 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ M) →
        ‖Polynomial.aeval W p‖ ≤ M + stripThickness α * polyLipConst 3 p) ∧
      (∀ (μ : ℂ) (d : ℝ), 0 < d →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, d + stripThickness α ≤ ‖μ - (x : ℂ)‖) →
        ∃ R : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ),
          (μ • (1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - W) * R = 1 ∧
          R * (μ • (1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - W) = 1 ∧
          ‖R‖ ≤ d⁻¹) := by
  -- 1. Choose r ∈ (0, 1) with 1 - r ≤ ρ / 3
  let r : ℝ := max (1 / 2) (1 - ρ / 3)
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have h1r : 1 - r ≤ ρ / 3 := by
    have : 1 - ρ / 3 ≤ r := le_max_right _ _
    linarith
  -- 2. Choose N ≥ 1 with (N + 1)^(-α) ≤ ρ / 3
  have hrpow_tend : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα.1).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hN_ev : ∀ᶠ N : ℕ in atTop, ((N : ℝ) + 1) ^ (-α) < ρ / 3 :=
    (tendsto_order.mp hrpow_tend).2 (ρ / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hN_ev
  let N : ℕ := max 1 N₀
  have hN1 : 1 ≤ N := le_max_left 1 N₀
  have hN_bound : ((N : ℝ) + 1) ^ (-α) ≤ ρ / 3 := (hN₀ N (le_max_right 1 N₀)).le
  -- 3. Choose ℓ > N with √(N / ℓ) ≤ ρ / 3
  obtain ⟨L, hL⟩ := exists_nat_gt ((N : ℝ) / ((ρ / 3) ^ 2))
  let ℓ : ℕ := max (N + 1) L
  have hNℓ : N < ℓ := lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _)
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ_bound : Real.sqrt ((N : ℝ) / (ℓ : ℝ)) ≤ ρ / 3 := by
    have hLℓ : (L : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_max_right (N + 1) L
    have hρ3 : 0 < ρ / 3 := by positivity
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    have hdiv : (N : ℝ) / (ℓ : ℝ) ≤ (ρ / 3) ^ 2 := by
      rw [div_le_iff₀ hℓpos]
      have h1 : (N : ℝ) < (L : ℝ) * (ρ / 3) ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hρ3)).mp hL
      nlinarith [sq_nonneg (ρ / 3)]
    calc Real.sqrt ((N : ℝ) / (ℓ : ℝ))
        ≤ Real.sqrt ((ρ / 3) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = ρ / 3 := Real.sqrt_sq hρ3.le
  -- 4. Set W and u
  let W := auxBlockOp α r ℓ
  let u := witnessVec ℓ
  refine ⟨r, hr, ℓ, hℓ1, W, u, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Toeplitz identity
    exact auxBlockOp_eq_toeplitzOp hα r ℓ
  · -- (2) Strict contraction
    exact (norm_auxBlockOp_le hα hr.1.le ℓ).trans_lt hr.2
  · -- (3) Cyclic nilpotent
    exact isCyclicNilpotent_auxBlockOp hα hr.1 hℓ1
  · -- (4) Unit vector
    exact norm_witnessVec hℓ1
  · -- (5) Witness bound
    calc ‖((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - W) u‖
        ≤ (1 - r) + Real.sqrt ((N : ℝ) / (ℓ : ℝ)) + ((N : ℝ) + 1) ^ (-α) :=
          norm_one_sub_auxBlockOp_witnessVec_le hα hr hN1 hNℓ
      _ ≤ ρ / 3 + ρ / 3 + ρ / 3 := by linarith
      _ = ρ := by ring
  · -- (6) Polynomial bound (Eq. 3.2)
    intro p M hM
    set φ : ℝ → ℂ := fun θ => (r : ℂ) * fAlpha α (Complex.exp (Complex.I * (θ : ℂ)))
    have hφ_da : IsDiscAlgebra φ := isDiscAlgebra_r_fAlpha hα r
    have hW_eq : W = toeplitzOp ℓ φ hφ_da.1 := auxBlockOp_eq_toeplitzOp hα r ℓ
    have hpoly := (toeplitzOp_eval_poly ℓ hφ_da p).2
    rw [← hW_eq] at hpoly
    rw [← hpoly]
    have hM0 : 0 ≤ M := (norm_nonneg (p.eval (0 : ℂ))).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
    have hRnn : 0 ≤ M + stripThickness α * polyLipConst 3 p :=
      add_nonneg hM0 (mul_nonneg (stripThickness_pos hα).le (polyLipConst_nonneg (by norm_num) p))
    apply norm_toeplitzOp_le _ _ _ hRnn
    intro θ _
    have hz : ‖Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    obtain ⟨x, hx, hdist⟩ := dist_r_fAlpha_Icc_le hα ⟨hr.1.le, hr.2.le⟩ hz
    have hφ_norm : ‖φ θ‖ ≤ 3 := by
      dsimp only [φ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      have h1 := norm_fAlpha_le_one hα hz
      nlinarith [hr.1, hr.2]
    have hx_norm : ‖(x : ℂ)‖ ≤ 3 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx.1]
      linarith [hx.2]
    have hlip := poly_lipschitz_complex hφ_norm hx_norm p
    have h1 := hM x hx
    have h2 : polyLipConst 3 p * ‖φ θ - (x : ℂ)‖ ≤ polyLipConst 3 p * stripThickness α :=
      mul_le_mul_of_nonneg_left hdist (polyLipConst_nonneg (by norm_num) p)
    have htri : ‖p.eval (φ θ)‖ ≤ ‖p.eval (x : ℂ)‖ + ‖p.eval (φ θ) - p.eval (x : ℂ)‖ := by
      simpa [add_sub_cancel] using norm_add_le (p.eval (x : ℂ)) (p.eval (φ θ) - p.eval (x : ℂ))
    linarith
  · -- (7) Resolvent estimate for Appendix B
    intro μ d hd hμ
    set φ : ℝ → ℂ := fun θ => (r : ℂ) * fAlpha α (Complex.exp (Complex.I * (θ : ℂ)))
    have hφ_da : IsDiscAlgebra φ := isDiscAlgebra_r_fAlpha hα r
    have hW_eq : W = toeplitzOp ℓ φ hφ_da.1 := auxBlockOp_eq_toeplitzOp hα r ℓ
    let g : ℂ → ℂ := fun z => (μ - (r : ℂ) * fAlpha α z)⁻¹
    have hdenom_ge : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, d ≤ ‖μ - (r : ℂ) * fAlpha α z‖ := by
      intro z hz
      obtain ⟨x, hx, hdist⟩ := dist_r_fAlpha_Icc_le hα ⟨hr.1.le, hr.2.le⟩
        (mem_closedBall_zero_iff.mp hz)
      have htri : ‖μ - (x : ℂ)‖ ≤ ‖μ - (r : ℂ) * fAlpha α z‖ + ‖(r : ℂ) * fAlpha α z - (x : ℂ)‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (μ - (r : ℂ) * fAlpha α z) ((r : ℂ) * fAlpha α z - (x : ℂ))
      linarith [hμ x hx]
    have hdenom_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, μ - (r : ℂ) * fAlpha α z ≠ 0 := by
      intro z hz h0
      have := hdenom_ge z hz
      rw [h0, norm_zero] at this
      linarith
    have hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) 1) := by
      apply ContinuousOn.inv₀
      · exact continuousOn_const.sub (continuousOn_const.mul (fAlpha_continuousOn hα))
      · exact hdenom_ne
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := by
      intro z hz
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hdf : DifferentiableAt ℂ (fAlpha α) z := (hasDerivAt_fAlpha hα hz1).differentiableAt
      have hden_diff : DifferentiableAt ℂ (fun w => μ - (r : ℂ) * fAlpha α w) z :=
        (differentiableAt_const μ).sub ((differentiableAt_const _).mul hdf)
      exact (hden_diff.inv (hdenom_ne z (mem_closedBall_zero_iff.mpr hz1.le))).differentiableWithinAt
    let h₁ : ℝ → ℂ := fun θ => μ - φ θ
    let h₂ : ℝ → ℂ := fun θ => g (Complex.exp (Complex.I * (θ : ℂ)))
    have hh₁_da : IsDiscAlgebra h₁ := isDiscAlgebra_sub (isDiscAlgebra_const μ) hφ_da
    have hh₂_da : IsDiscAlgebra h₂ :=
      isDiscAlgebra_of_continuousOn_differentiableOn hg_cont hg_diff
    have hT₁ : toeplitzOp ℓ h₁ hh₁_da.1 =
        μ • (1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - W := by
      have hsub := toeplitzOp_sub ℓ (fun _ => μ) φ continuous_const hφ_da.1
      rw [toeplitzOp_const, ← hW_eq] at hsub
      exact hsub
    refine ⟨toeplitzOp ℓ h₂ hh₂_da.1, ?_, ?_, ?_⟩
    · rw [← hT₁, ← toeplitzOp_mul_of_isDiscAlgebra ℓ hh₁_da hh₂_da]
      have hcongr : toeplitzOp ℓ (fun θ => h₁ θ * h₂ θ) (hh₁_da.1.mul hh₂_da.1) =
          toeplitzOp ℓ (fun _ => (1 : ℂ)) continuous_const := by
        apply toeplitzOp_congr ℓ
        intro θ _
        dsimp only [h₁, h₂, g, φ]
        have hmem : Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, mul_comm, Complex.norm_exp_ofReal_mul_I]
        exact mul_inv_cancel₀ (hdenom_ne _ hmem)
      rw [hcongr, toeplitzOp_const, one_smul]
    · rw [← hT₁, ← toeplitzOp_mul_of_isDiscAlgebra ℓ hh₂_da hh₁_da]
      have hcongr : toeplitzOp ℓ (fun θ => h₂ θ * h₁ θ) (hh₂_da.1.mul hh₁_da.1) =
          toeplitzOp ℓ (fun _ => (1 : ℂ)) continuous_const := by
        apply toeplitzOp_congr ℓ
        intro θ _
        dsimp only [h₁, h₂, g, φ]
        have hmem : Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, mul_comm, Complex.norm_exp_ofReal_mul_I]
        exact inv_mul_cancel₀ (hdenom_ne _ hmem)
      rw [hcongr, toeplitzOp_const, one_smul]
    · apply norm_toeplitzOp_le _ _ _ (inv_nonneg.mpr hd.le)
      intro θ _
      dsimp only [h₂, g]
      rw [norm_inv]
      have hmem : Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, mul_comm, Complex.norm_exp_ofReal_mul_I]
      exact inv_anti₀ hd (hdenom_ge _ hmem)

/-- Lemma 3.2 (Auxiliary blocks for the interval `[0, 1]`):
Given `ρ, b₀ > 0`, there exist `α ∈ (0, 1)` with `0 < b(α) ≤ b₀`, a dimension `ℓ ≥ 1`,
a strict cyclic nilpotent contraction `W` on `ℂ^ℓ`, and a unit vector `u` such that
`‖(I - W) u‖ ≤ ρ` and `‖p(W)‖ ≤ sup_{x ∈ [0, 1]} |p(x)| + b(α) C_3(p)` for every polynomial `p`. -/
theorem lemma_aux_blocks {ρ b₀ : ℝ} (hρ : 0 < ρ) (hb₀ : 0 < b₀) :
    ∃ (α : ℝ) (_ : α ∈ Set.Ioo (0 : ℝ) 1) (ℓ : ℕ) (_ : 1 ≤ ℓ)
      (W : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ))
      (u : EuclideanSpace ℂ (Fin ℓ)),
      0 < stripThickness α ∧
      stripThickness α ≤ b₀ ∧
      ‖W‖ < 1 ∧
      IsCyclicNilpotent W ∧
      ‖u‖ = 1 ∧
      ‖((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - W) u‖ ≤ ρ ∧
      ∀ (p : Polynomial ℂ) (M : ℝ),
        (∀ x ∈ Set.Icc (0 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ M) →
        ‖Polynomial.aeval W p‖ ≤ M + stripThickness α * polyLipConst 3 p := by
  have hev1 : ∀ᶠ α in 𝓝[>] (0 : ℝ), stripThickness α < b₀ :=
    (tendsto_order.mp tendsto_stripThickness_zero).2 b₀ hb₀
  have hev2 : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨α, hα_lt, hα_mem⟩ := (hev1.and hev2).exists
  obtain ⟨_, _, ℓ, hℓ, W, u, _, hW_lt, hW_cyc, hu_norm, hu_est, hpoly, _⟩ :=
    auxBlock_exists hα_mem hρ
  exact ⟨α, hα_mem, ℓ, hℓ, W, u, stripThickness_pos hα_mem, hα_lt.le,
    hW_lt, hW_cyc, hu_norm, hu_est, hpoly⟩

end SpectraTransitive
