import SpectraTransitive.Defs
import SpectraTransitive.InverseTransitivity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Arg
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Non-Closedness of the Set of Transitive Contractions (Section 10.2)

This module formalizes Section 10.2 ("A limit with spectrum `𝕋`") of
*Spectra of Transitive Contractions and Halmos's Third Problem*:
Given a transitive contraction `A : H →L[ℂ] H` with `σ(A) = {z ∈ 𝕋 | 0 ≤ Re z}`
(more generally `∀ z ∈ σ(A), 0 ≤ Re z`), for every `ε > 0` we define
- `approxOp A ε := (1 + 2ε)⁻¹ • (A² + 2ε A)`
- `shiftedSq A ε := (A + ε I)² = (1 + 2ε) A_ε + ε² I`.

We prove (without Runge's theorem or Cauchy contour integrals, using the Balakrishnan
square-root Bochner integral and analytic continuation on the open half-plane `{Re z > -ε/2}`):
1. `approxOp A ε` is a contraction for all `ε > 0`.
2. `shiftedSq A ε = (1 + 2ε) • approxOp A ε + ε² • 1`.
3. `approxOp A ε` is transitive for all `ε > 0`.
4. `approxOp A ε → A²` in operator norm as `ε → 0⁺`.
5. `σ(A²) = 𝕋` when `σ(A) = {z ∈ 𝕋 | 0 ≤ Re z}`.
6. `A² ∈ closure {T | IsContraction T ∧ IsTransitive T}`, and given the Brown–Chevreau–Pearcy
   invariant subspace theorem for contractions with `𝕋 ⊆ σ(T)`, the set of transitive
   contractions is not norm closed.
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace
open Filter Metric Set ContinuousLinearMap MeasureTheory

namespace SpectraTransitive

section HelperIntegrals

/-- `∫_{0}^{∞} (1 + v²)⁻¹ dv = π / 2`. -/
lemma integral_Ioi_inv_one_add_sq :
    ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ 2)⁻¹ = Real.pi / 2 := by
  have hderiv : ∀ v ∈ Set.Ici (0 : ℝ), HasDerivAt Real.arctan (1 + v ^ 2)⁻¹ v := by
    intro v _
    simpa [one_div] using Real.hasDerivAt_arctan v
  have hint : IntegrableOn (fun v : ℝ => (1 + v ^ 2)⁻¹) (Set.Ioi 0) volume :=
    integrable_inv_one_add_sq.integrableOn
  have htend : Tendsto Real.arctan atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend, Real.arctan_zero, sub_zero]

/-- The `k`-th scalar kernel in the partial-fraction Neumann expansion of the Balakrishnan integral:
`(-1)^k ((1 + i v)^{-(k+1)} + (1 - i v)^{-(k+1)})`. -/
def balakrishnanCoeff (k : ℕ) (v : ℝ) : ℂ :=
  (-1 : ℂ) ^ k * (((1 + Complex.I * (v : ℂ)) ^ (k + 1))⁻¹ +
    ((1 - Complex.I * (v : ℂ)) ^ (k + 1))⁻¹)

private lemma one_add_I_mul_ne_zero (v : ℝ) : (1 : ℂ) + Complex.I * (v : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

private lemma one_sub_I_mul_ne_zero (v : ℝ) : (1 : ℂ) - Complex.I * (v : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

private lemma norm_one_add_I_mul_sq (v : ℝ) :
    ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ^ 2 = 1 + v ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, sq]

private lemma norm_one_sub_I_mul_sq (v : ℝ) :
    ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ ^ 2 = 1 + v ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, sq]

private lemma one_le_norm_one_add_I_mul (v : ℝ) :
    (1 : ℝ) ≤ ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ := by
  have hsq : (1 : ℝ) ^ 2 ≤ ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ^ 2 := by
    rw [norm_one_add_I_mul_sq]
    nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) + Complex.I * (v : ℂ))]

private lemma one_le_norm_one_sub_I_mul (v : ℝ) :
    (1 : ℝ) ≤ ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ := by
  have hsq : (1 : ℝ) ^ 2 ≤ ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ ^ 2 := by
    rw [norm_one_sub_I_mul_sq]
    nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) - Complex.I * (v : ℂ))]

lemma continuous_balakrishnanCoeff (k : ℕ) : Continuous (balakrishnanCoeff k) := by
  unfold balakrishnanCoeff
  refine continuous_const.mul (Continuous.add ?_ ?_)
  · refine Continuous.inv₀ ?_ (fun v => pow_ne_zero _ (one_add_I_mul_ne_zero v))
    exact (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).pow _
  · refine Continuous.inv₀ ?_ (fun v => pow_ne_zero _ (one_sub_I_mul_ne_zero v))
    exact (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow _

lemma balakrishnanCoeff_zero (v : ℝ) :
    balakrishnanCoeff 0 v = ((2 * (1 + v ^ 2)⁻¹ : ℝ) : ℂ) := by
  unfold balakrishnanCoeff
  have hp : (1 : ℂ) + Complex.I * (v : ℂ) ≠ 0 := one_add_I_mul_ne_zero v
  have hq : (1 : ℂ) - Complex.I * (v : ℂ) ≠ 0 := one_sub_I_mul_ne_zero v
  have hdenom : (1 : ℂ) + (v : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + v ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  simp only [pow_zero, one_mul]
  push_cast
  field_simp [hp, hq, hdenom]
  ring_nf
  simp [Complex.I_sq]

lemma norm_balakrishnanCoeff_le (k : ℕ) (v : ℝ) :
    ‖balakrishnanCoeff k v‖ ≤ 2 * (1 + v ^ 2)⁻¹ := by
  cases k with
  | zero =>
    rw [balakrishnanCoeff_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  | succ m =>
    unfold balakrishnanCoeff
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have h1 : 1 + v ^ 2 ≤ ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ^ (m + 2) := by
      have hge1 : 1 ≤ ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ^ m :=
        one_le_pow₀ (one_le_norm_one_add_I_mul v)
      calc 1 + v ^ 2 = ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ^ 2 * 1 := by
            rw [norm_one_add_I_mul_sq, mul_one]
        _ ≤ ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ^ 2 * ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ^ m :=
            mul_le_mul_of_nonneg_left hge1 (by positivity)
        _ = ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ^ (m + 2) := by
            rw [← pow_add, add_comm 2 m]
    have h2 : 1 + v ^ 2 ≤ ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ ^ (m + 2) := by
      have hge1 : 1 ≤ ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ ^ m :=
        one_le_pow₀ (one_le_norm_one_sub_I_mul v)
      calc 1 + v ^ 2 = ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ ^ 2 * 1 := by
            rw [norm_one_sub_I_mul_sq, mul_one]
        _ ≤ ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ ^ 2 * ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ ^ m :=
            mul_le_mul_of_nonneg_left hge1 (by positivity)
        _ = ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ ^ (m + 2) := by
            rw [← pow_add, add_comm 2 m]
    have hpos : (0 : ℝ) < 1 + v ^ 2 := by positivity
    calc ‖((1 + Complex.I * (v : ℂ)) ^ (m + 2))⁻¹ + ((1 - Complex.I * (v : ℂ)) ^ (m + 2))⁻¹‖
        ≤ ‖((1 + Complex.I * (v : ℂ)) ^ (m + 2))⁻¹‖ + ‖((1 - Complex.I * (v : ℂ)) ^ (m + 2))⁻¹‖ :=
          norm_add_le _ _
      _ = (‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ^ (m + 2))⁻¹ +
          (‖(1 : ℂ) - Complex.I * (v : ℂ)‖ ^ (m + 2))⁻¹ := by
          rw [norm_inv, norm_pow, norm_inv, norm_pow]
      _ ≤ (1 + v ^ 2)⁻¹ + (1 + v ^ 2)⁻¹ :=
          add_le_add (inv_anti₀ hpos h1) (inv_anti₀ hpos h2)
      _ = 2 * (1 + v ^ 2)⁻¹ := by ring

lemma integrableOn_balakrishnanCoeff (k : ℕ) :
    IntegrableOn (balakrishnanCoeff k) (Set.Ioi (0 : ℝ)) volume := by
  refine (integrable_inv_one_add_sq.integrableOn.const_mul (2 : ℝ)).mono'
    ((continuous_balakrishnanCoeff k).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards with v
  exact norm_balakrishnanCoeff_le k v

lemma integral_Ioi_balakrishnanCoeff_zero :
    ∫ v in Set.Ioi (0 : ℝ), balakrishnanCoeff 0 v = (Real.pi : ℂ) := by
  have hfun : (fun v : ℝ => balakrishnanCoeff 0 v) =
      fun v : ℝ => Complex.ofRealCLM (2 * (1 + v ^ 2)⁻¹) :=
    funext balakrishnanCoeff_zero
  rw [hfun, Complex.ofRealCLM.integral_comp_comm
    (integrable_inv_one_add_sq.integrableOn.const_mul (2 : ℝ))]
  change ((∫ v in Set.Ioi (0 : ℝ), 2 * (1 + v ^ 2)⁻¹ : ℝ) : ℂ) = (Real.pi : ℂ)
  rw [integral_const_mul, integral_Ioi_inv_one_add_sq]
  push_cast
  ring

lemma integral_Ioi_balakrishnanCoeff_succ (m : ℕ) :
    ∫ v in Set.Ioi (0 : ℝ), balakrishnanCoeff (m + 1) v = 0 := by
  let G : ℝ → ℂ := fun v =>
    (-1 : ℂ) ^ (m + 1) *
      ((Complex.I / (m + 1 : ℂ)) * ((1 + Complex.I * (v : ℂ)) ^ (m + 1))⁻¹ +
       ((-Complex.I) / (m + 1 : ℂ)) * ((1 - Complex.I * (v : ℂ)) ^ (m + 1))⁻¹)
  have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hm_ne' : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  have hderiv : ∀ v ∈ Set.Ici (0 : ℝ), HasDerivAt G (balakrishnanCoeff (m + 1) v) v := by
    intro v _
    have hp_ne : (1 : ℂ) + Complex.I * (v : ℂ) ≠ 0 := one_add_I_mul_ne_zero v
    have hq_ne : (1 : ℂ) - Complex.I * (v : ℂ) ≠ 0 := one_sub_I_mul_ne_zero v
    have hofReal : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) v := Complex.ofRealCLM.hasDerivAt
    have hp : HasDerivAt (fun x : ℝ => (1 : ℂ) + Complex.I * (x : ℂ)) Complex.I v := by
      have h1 := (hofReal.const_mul Complex.I).const_add (1 : ℂ)
      convert h1 using 1
      ring
    have hq : HasDerivAt (fun x : ℝ => (1 : ℂ) - Complex.I * (x : ℂ)) (-Complex.I) v := by
      have h1 := (hasDerivAt_const v (1 : ℂ)).sub (hofReal.const_mul Complex.I)
      convert h1 using 1
      ring
    have hp_pow := hp.pow (m + 1)
    have hq_pow := hq.pow (m + 1)
    have hp_inv := (hp_pow.inv (pow_ne_zero (m + 1) hp_ne)).const_mul (Complex.I / (m + 1 : ℂ))
    have hq_inv := (hq_pow.inv (pow_ne_zero (m + 1) hq_ne)).const_mul ((-Complex.I) / (m + 1 : ℂ))
    have hG := (hp_inv.add hq_inv).const_mul ((-1 : ℂ) ^ (m + 1))
    convert hG using 1
    unfold balakrishnanCoeff
    congr 1
    have hterm1 : (Complex.I / (m + 1 : ℂ)) *
        (-(((m + 1 : ℕ) : ℂ) * ((1 : ℂ) + Complex.I * (v : ℂ)) ^ m * Complex.I) /
          (((1 : ℂ) + Complex.I * (v : ℂ)) ^ (m + 1)) ^ 2) =
        (((1 : ℂ) + Complex.I * (v : ℂ)) ^ (m + 2))⁻¹ := by
      set p := (1 : ℂ) + Complex.I * (v : ℂ)
      have hp' : p ≠ 0 := hp_ne
      have hpow2 : (p ^ (m + 1)) ^ 2 = p ^ m * p ^ (m + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hpow2, Nat.cast_add, Nat.cast_one]
      field_simp [hm_ne', hp']
      ring_nf
      simp [Complex.I_sq]
    have hterm2 : ((-Complex.I) / (m + 1 : ℂ)) *
        (-(((m + 1 : ℕ) : ℂ) * ((1 : ℂ) - Complex.I * (v : ℂ)) ^ m * (-Complex.I)) /
          (((1 : ℂ) - Complex.I * (v : ℂ)) ^ (m + 1)) ^ 2) =
        (((1 : ℂ) - Complex.I * (v : ℂ)) ^ (m + 2))⁻¹ := by
      set q := (1 : ℂ) - Complex.I * (v : ℂ)
      have hq' : q ≠ 0 := hq_ne
      have hpow2 : (q ^ (m + 1)) ^ 2 = q ^ m * q ^ (m + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hpow2, Nat.cast_add, Nat.cast_one]
      field_simp [hm_ne', hq']
      ring_nf
      simp [Complex.I_sq]
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    rw [hterm1, hterm2]
  have htend_inv_p : Tendsto (fun v : ℝ => (((1 : ℂ) + Complex.I * (v : ℂ)) ^ (m + 1))⁻¹)
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun v : ℝ => v⁻¹) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_inv, norm_pow]
    have hv_le : v ≤ ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ := by
      have hsq : v ^ 2 ≤ ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ^ 2 := by
        rw [norm_one_add_I_mul_sq]; linarith
      nlinarith [norm_nonneg ((1 : ℂ) + Complex.I * (v : ℂ))]
    have hv_pow : v ≤ ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ^ (m + 1) := by
      calc v ≤ ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ := hv_le
        _ = ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ * 1 := (mul_one _).symm
        _ ≤ ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ * ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ^ m :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_norm_one_add_I_mul v)) (norm_nonneg _)
        _ = ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ^ (m + 1) := by rw [← pow_succ']
    exact inv_anti₀ hv hv_pow
  have htend_inv_q : Tendsto (fun v : ℝ => (((1 : ℂ) - Complex.I * (v : ℂ)) ^ (m + 1))⁻¹)
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun v : ℝ => v⁻¹) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_inv, norm_pow]
    have hv_le : v ≤ ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ := by
      have hsq : v ^ 2 ≤ ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ ^ 2 := by
        rw [norm_one_sub_I_mul_sq]; linarith
      nlinarith [norm_nonneg ((1 : ℂ) - Complex.I * (v : ℂ))]
    have hv_pow : v ≤ ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ ^ (m + 1) := by
      calc v ≤ ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ := hv_le
        _ = ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ * 1 := (mul_one _).symm
        _ ≤ ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ * ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ ^ m :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_norm_one_sub_I_mul v)) (norm_nonneg _)
        _ = ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ ^ (m + 1) := by rw [← pow_succ']
    exact inv_anti₀ hv hv_pow
  have htendG : Tendsto G atTop (nhds 0) := by
    have h1 := (htend_inv_p.const_mul (Complex.I / (m + 1 : ℂ))).add
      (htend_inv_q.const_mul ((-Complex.I) / (m + 1 : ℂ)))
    simpa [G] using h1.const_mul ((-1 : ℂ) ^ (m + 1))
  have hG0 : G 0 = 0 := by
    simp [G]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_balakrishnanCoeff (m + 1)) htendG,
    hG0, sub_zero]

end HelperIntegrals

section BalakrishnanSquareRoot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma norm_pow_le_norm_pow (T : H →L[ℂ] H) (n : ℕ) : ‖T ^ n‖ ≤ ‖T‖ ^ n := by
  cases n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ m => exact norm_pow_le' T (Nat.succ_pos m)

lemma norm_resolvent_le_of_norm_lt {B : H →L[ℂ] H} {w : ℂ} (hw : ‖B‖ < ‖w‖) :
    ‖resolvent B w‖ ≤ (‖w‖ - ‖B‖)⁻¹ := by
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt (norm_nonneg B) hw
  have hlt1 : ‖B‖ / ‖w‖ < 1 := (div_lt_one hw_pos).mpr hw
  have hsum := hasSum_resolvent_of_norm_lt hw
  have hgeom : HasSum (fun n : ℕ => ‖w‖⁻¹ * (‖B‖ / ‖w‖) ^ n) (‖w‖⁻¹ * (1 - ‖B‖ / ‖w‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hlt1).mul_left ‖w‖⁻¹
  have hle_sum : ∀ N : ℕ, ‖∑ n ∈ Finset.range N, (w ^ (n + 1))⁻¹ • B ^ n‖ ≤
      ∑ n ∈ Finset.range N, ‖w‖⁻¹ * (‖B‖ / ‖w‖) ^ n := by
    intro N
    calc ‖∑ n ∈ Finset.range N, (w ^ (n + 1))⁻¹ • B ^ n‖
        ≤ ∑ n ∈ Finset.range N, ‖(w ^ (n + 1))⁻¹ • B ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, ‖w‖⁻¹ * (‖B‖ / ‖w‖) ^ n := by
          apply Finset.sum_le_sum
          intro n _
          rw [norm_smul, norm_inv, norm_pow]
          calc (‖w‖ ^ (n + 1))⁻¹ * ‖B ^ n‖
              ≤ (‖w‖ ^ (n + 1))⁻¹ * ‖B‖ ^ n :=
                mul_le_mul_of_nonneg_left (norm_pow_le_norm_pow B n) (by positivity)
            _ = ‖w‖⁻¹ * (‖B‖ / ‖w‖) ^ n := by
                rw [pow_succ', mul_inv, div_pow]
                ring
  have hlim : ‖resolvent B w‖ ≤ ‖w‖⁻¹ * (1 - ‖B‖ / ‖w‖)⁻¹ :=
    le_of_tendsto_of_tendsto hsum.tendsto_sum_nat.norm hgeom.tendsto_sum_nat
      (Eventually.of_forall hle_sum)
  have heq : ‖w‖⁻¹ * (1 - ‖B‖ / ‖w‖)⁻¹ = (‖w‖ - ‖B‖)⁻¹ := by
    rw [← mul_inv]
    congr 1
    field_simp [hw_pos.ne']
  rwa [heq] at hlim

/-- The open right half-plane `Ω_ε = {z ∈ ℂ | -ε / 2 < Re z}`. -/
def rightHalfPlane (ε : ℝ) : Set ℂ := {z : ℂ | -ε / 2 < z.re}

lemma isOpen_rightHalfPlane (ε : ℝ) : IsOpen (rightHalfPlane ε) :=
  isOpen_lt continuous_const Complex.continuous_re

lemma isPreconnected_rightHalfPlane (ε : ℝ) : IsPreconnected (rightHalfPlane ε) := by
  have hconv : Convex ℝ (rightHalfPlane ε) :=
    convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (-ε / 2)
  exact hconv.isPreconnected

omit [CompleteSpace H] in
lemma neg_add_mul_I_mem_resolventSet {B : H →L[ℂ] H} {ε : ℝ} (hε : 0 < ε)
    (hB_re : ∀ w ∈ spectrum ℂ B, ε ≤ w.re) {z : ℂ} (hz : z ∈ rightHalfPlane ε) (u : ℝ) :
    -(z + Complex.I * (u : ℂ)) ∈ resolventSet ℂ B := by
  by_contra hnot
  have hspec : -(z + Complex.I * (u : ℂ)) ∈ spectrum ℂ B := hnot
  have hge := hB_re _ hspec
  simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
    zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero] at hge
  have hz' : -ε / 2 < z.re := hz
  linarith

omit [CompleteSpace H] in
lemma neg_sub_mul_I_mem_resolventSet {B : H →L[ℂ] H} {ε : ℝ} (hε : 0 < ε)
    (hB_re : ∀ w ∈ spectrum ℂ B, ε ≤ w.re) {z : ℂ} (hz : z ∈ rightHalfPlane ε) (u : ℝ) :
    -(z - Complex.I * (u : ℂ)) ∈ resolventSet ℂ B := by
  have := neg_add_mul_I_mem_resolventSet hε hB_re hz (-u)
  simpa [sub_eq_add_neg] using this

omit [CompleteSpace H] in
/-- Algebraic identity: `(B + z • 1)^2 + u^2 • 1 = (B + (z + i u) • 1) * (B + (z - i u) • 1)`. -/
lemma sq_add_sq_factor (B : H →L[ℂ] H) (z : ℂ) (u : ℝ) :
    (B + z • (1 : H →L[ℂ] H)) ^ 2 + ((u ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) =
      (B + (z + Complex.I * (u : ℂ)) • (1 : H →L[ℂ] H)) *
      (B + (z - Complex.I * (u : ℂ)) • (1 : H →L[ℂ] H)) := by
  rw [sq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, mul_one, one_mul, smul_smul]
  have hcoeff' : (z - Complex.I * (u : ℂ)) * z + (z - Complex.I * (u : ℂ)) * (Complex.I * (u : ℂ)) =
      z * z + ((u ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [hcoeff']
  have hlin : (z + Complex.I * (u : ℂ)) • B + (z - Complex.I * (u : ℂ)) • B =
      z • B + z • B := by
    rw [← add_smul, ← add_smul]
    congr 1
    ring
  calc B * B + z • B + (z • B + (z * z) • (1 : H →L[ℂ] H)) + ((u ^ 2 : ℝ) : ℂ) • 1
      = B * B + (z • B + z • B) + ((z * z) • 1 + ((u ^ 2 : ℝ) : ℂ) • 1) := by abel
    _ = B * B + ((z + Complex.I * (u : ℂ)) • B + (z - Complex.I * (u : ℂ)) • B) +
          ((z * z) • 1 + ((u ^ 2 : ℝ) : ℂ) • 1) := by rw [hlin]
    _ = B * B + (z + Complex.I * (u : ℂ)) • B +
          ((z - Complex.I * (u : ℂ)) • B + (z * z + ((u ^ 2 : ℝ) : ℂ)) • 1) := by
          rw [add_smul (z * z)]; abel

omit [CompleteSpace H] in
lemma sq_add_sq_factor_comm (B : H →L[ℂ] H) (z : ℂ) (u : ℝ) :
    (B + z • (1 : H →L[ℂ] H)) ^ 2 + ((u ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) =
      (B + (z - Complex.I * (u : ℂ)) • (1 : H →L[ℂ] H)) *
      (B + (z + Complex.I * (u : ℂ)) • (1 : H →L[ℂ] H)) := by
  have h := sq_add_sq_factor B z (-u)
  simpa [sub_eq_add_neg] using h

omit [CompleteSpace H] in
private lemma add_smul_mul_neg_resolvent {B : H →L[ℂ] H} {w : ℂ}
    (hw : -w ∈ resolventSet ℂ B) :
    (B + w • (1 : H →L[ℂ] H)) * (-resolvent B (-w)) = 1 ∧
    (-resolvent B (-w)) * (B + w • (1 : H →L[ℂ] H)) = 1 := by
  rcases hw with ⟨v, hv⟩
  have hv_eq : (v : H →L[ℂ] H) = -(B + w • (1 : H →L[ℂ] H)) := by
    rw [hv, Algebra.algebraMap_eq_smul_one, neg_smul, neg_add, add_comm, sub_eq_add_neg]
  have hres : -resolvent B (-w) = -(v⁻¹ : (H →L[ℂ] H)ˣ) := by
    rw [resolvent, ← hv, Ring.inverse_unit]
  rw [hres]
  constructor
  · calc (B + w • (1 : H →L[ℂ] H)) * (-(v⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
        = (-(B + w • (1 : H →L[ℂ] H))) * ((v⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by
          rw [mul_neg, neg_mul]
      _ = (v : H →L[ℂ] H) * ((v⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by rw [← hv_eq]
      _ = 1 := v.mul_inv
  · calc (-(v⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (B + w • (1 : H →L[ℂ] H))
        = ((v⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (-(B + w • (1 : H →L[ℂ] H))) := by
          rw [neg_mul, mul_neg]
      _ = ((v⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (v : H →L[ℂ] H) := by rw [← hv_eq]
      _ = 1 := v.inv_mul

omit [CompleteSpace H] in
/-- For `z ∈ Ω_ε` and `u ∈ ℝ`, `-u²` lies in the resolvent set of `(B + z • 1)²`,
and `-resolvent ((B + z • 1)²) (-u²)` factors into `(-resolvent B (-(z + iu))) * (-resolvent B (-(z - iu)))`. -/
lemma neg_sq_mem_resolventSet_and_eq {B : H →L[ℂ] H} {ε : ℝ} (hε : 0 < ε)
    (hB_re : ∀ w ∈ spectrum ℂ B, ε ≤ w.re) {z : ℂ} (hz : z ∈ rightHalfPlane ε) (u : ℝ) :
    (-(u ^ 2 : ℂ)) ∈ resolventSet ℂ ((B + z • (1 : H →L[ℂ] H)) ^ 2) ∧
    -resolvent ((B + z • (1 : H →L[ℂ] H)) ^ 2) (-(u ^ 2 : ℂ)) =
      (-resolvent B (-(z + Complex.I * (u : ℂ)))) *
      (-resolvent B (-(z - Complex.I * (u : ℂ)))) ∧
    -resolvent ((B + z • (1 : H →L[ℂ] H)) ^ 2) (-(u ^ 2 : ℂ)) =
      (-resolvent B (-(z - Complex.I * (u : ℂ)))) *
      (-resolvent B (-(z + Complex.I * (u : ℂ)))) := by
  have hp := add_smul_mul_neg_resolvent (neg_add_mul_I_mem_resolventSet hε hB_re hz u)
  have hq := add_smul_mul_neg_resolvent (neg_sub_mul_I_mem_resolventSet hε hB_re hz u)
  set Rp := -resolvent B (-(z + Complex.I * (u : ℂ)))
  set Rm := -resolvent B (-(z - Complex.I * (u : ℂ)))
  set S := (B + z • (1 : H →L[ℂ] H)) ^ 2
  have hA_eq : algebraMap ℂ (H →L[ℂ] H) (-(u ^ 2 : ℂ)) - S =
      -(S + ((u ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [Algebra.algebraMap_eq_smul_one]
    push_cast
    rw [neg_smul, neg_add, add_comm, sub_eq_add_neg]
  have hmul_lr : (S + ((u ^ 2 : ℝ) : ℂ) • 1) * (Rm * Rp) = 1 := by
    rw [sq_add_sq_factor, mul_assoc, ← mul_assoc (B + (z - Complex.I * (u : ℂ)) • 1),
      hq.1, one_mul, hp.1]
  have hmul_rl : (Rm * Rp) * (S + ((u ^ 2 : ℝ) : ℂ) • 1) = 1 := by
    rw [sq_add_sq_factor, mul_assoc, ← mul_assoc Rp, hp.2, one_mul, hq.2]
  have hmul_lr' : (S + ((u ^ 2 : ℝ) : ℂ) • 1) * (Rp * Rm) = 1 := by
    rw [sq_add_sq_factor_comm, mul_assoc, ← mul_assoc (B + (z + Complex.I * (u : ℂ)) • 1),
      hp.1, one_mul, hq.1]
  let uS : (H →L[ℂ] H)ˣ :=
    { val := -(S + ((u ^ 2 : ℝ) : ℂ) • 1)
      inv := -(Rm * Rp)
      val_inv := by rw [neg_mul_neg]; exact hmul_lr
      inv_val := by rw [neg_mul_neg]; exact hmul_rl }
  have hres_mem : (-(u ^ 2 : ℂ)) ∈ resolventSet ℂ S := ⟨uS, hA_eq.symm⟩
  have hres_eq1 : -resolvent S (-(u ^ 2 : ℂ)) = Rm * Rp := by
    rw [resolvent, hA_eq]
    have hu : (uS : H →L[ℂ] H) = -(S + ((u ^ 2 : ℝ) : ℂ) • 1) := rfl
    rw [← hu, Ring.inverse_unit]
    exact neg_neg (Rm * Rp)
  have hres_eq2 : Rm * Rp = Rp * Rm := by
    calc Rm * Rp = (Rm * Rp) * 1 := (mul_one _).symm
      _ = (Rm * Rp) * ((S + ((u ^ 2 : ℝ) : ℂ) • 1) * (Rp * Rm)) := by rw [hmul_lr']
      _ = ((Rm * Rp) * (S + ((u ^ 2 : ℝ) : ℂ) • 1)) * (Rp * Rm) := by rw [← mul_assoc]
      _ = 1 * (Rp * Rm) := by rw [hmul_rl]
      _ = Rp * Rm := one_mul _
  exact ⟨hres_mem, hres_eq1.trans hres_eq2, hres_eq1⟩

/-- The Balakrishnan square-root integrand `F(z, u) = (B + z I)² ((B + z I)² + u² I)⁻¹`. -/
def balakrishnanIntegrand (B : H →L[ℂ] H) (z : ℂ) (u : ℝ) : H →L[ℂ] H :=
  (B + z • (1 : H →L[ℂ] H)) ^ 2 * (-resolvent ((B + z • (1 : H →L[ℂ] H)) ^ 2) (-(u ^ 2 : ℂ)))

/-- The Balakrishnan square-root operator `T(z) = (2 / π) ∫_0^∞ F(z, u) du`. -/
def balakrishnanOp (B : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  ((2 / Real.pi : ℝ) : ℂ) • ∫ u in Set.Ioi (0 : ℝ), balakrishnanIntegrand B z u

omit [CompleteSpace H] in
/-- Partial-fraction identity for the Balakrishnan integrand on `Ω_ε`. -/
lemma balakrishnanIntegrand_eq_partial_fraction {B : H →L[ℂ] H} {ε : ℝ} (hε : 0 < ε)
    (hB_re : ∀ w ∈ spectrum ℂ B, ε ≤ w.re) {z : ℂ} (hz : z ∈ rightHalfPlane ε) (u : ℝ) :
    balakrishnanIntegrand B z u =
      (1 / 2 : ℂ) • ((B + z • (1 : H →L[ℂ] H)) *
        ((-resolvent B (-(z + Complex.I * (u : ℂ)))) +
         (-resolvent B (-(z - Complex.I * (u : ℂ)))))) := by
  have hfac := neg_sq_mem_resolventSet_and_eq hε hB_re hz u
  have hp := add_smul_mul_neg_resolvent (neg_add_mul_I_mem_resolventSet hε hB_re hz u)
  have hq := add_smul_mul_neg_resolvent (neg_sub_mul_I_mem_resolventSet hε hB_re hz u)
  set Bz := B + z • (1 : H →L[ℂ] H)
  set Rp := -resolvent B (-(z + Complex.I * (u : ℂ)))
  set Rm := -resolvent B (-(z - Complex.I * (u : ℂ)))
  have h2Bz : (2 : ℂ) • Bz =
      (B + (z + Complex.I * (u : ℂ)) • 1) + (B + (z - Complex.I * (u : ℂ)) • 1) := by
    simp only [Bz, add_smul, sub_smul]
    rw [two_smul]
    abel
  have hmid : (2 : ℂ) • (Bz * (-resolvent (Bz ^ 2) (-(u ^ 2 : ℂ)))) = Rp + Rm := by
    rw [← smul_mul_assoc, h2Bz, add_mul]
    rw [hfac.2.1, ← mul_assoc, hp.1, one_mul]
    rw [← hfac.2.1, hfac.2.2, ← mul_assoc, hq.1, one_mul, add_comm]
  unfold balakrishnanIntegrand
  have htwo_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  calc Bz ^ 2 * (-resolvent (Bz ^ 2) (-(u ^ 2 : ℂ)))
      = Bz * (Bz * (-resolvent (Bz ^ 2) (-(u ^ 2 : ℂ)))) := by rw [sq, mul_assoc]
    _ = Bz * ((1 / 2 : ℂ) • ((2 : ℂ) • (Bz * (-resolvent (Bz ^ 2) (-(u ^ 2 : ℂ)))))) := by
        rw [smul_smul]; norm_num
    _ = (1 / 2 : ℂ) • (Bz * (Rp + Rm)) := by rw [hmid, mul_smul_comm]

/-- Uniform `O((1 + u)⁻¹)` decay bound for `(-resolvent B (-(z ± i u)))` on compact balls in `Ω_ε`. -/
lemma exists_uniform_resolvent_bound {B : H →L[ℂ] H} {ε : ℝ} (hε : 0 < ε)
    (hB_re : ∀ w ∈ spectrum ℂ B, ε ≤ w.re) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : closedBall z₀ r ⊆ rightHalfPlane ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall z₀ r, ∀ u : ℝ, 0 ≤ u →
      ‖-resolvent B (-(z + Complex.I * (u : ℂ)))‖ ≤ C / (1 + u) ∧
      ‖-resolvent B (-(z - Complex.I * (u : ℂ)))‖ ≤ C / (1 + u) := by
  have hres_cont : ContinuousOn (resolvent B) (resolventSet ℂ B) := by
    have hdiff : DifferentiableOn ℂ (resolvent B) (resolventSet ℂ B) := fun w hw =>
      (spectrum.hasDerivAt_resolvent_const_left hw).differentiableAt.differentiableWithinAt
    exact hdiff.continuousOn
  set M : ℝ := 2 * (‖B‖ + ‖z₀‖ + r + 1)
  have hM_ge2 : 2 ≤ M := by
    dsimp [M]; linarith [norm_nonneg B, norm_nonneg z₀]
  have hM_nonneg : 0 ≤ M := by linarith
  have hK : IsCompact (closedBall z₀ r ×ˢ Set.Icc (0 : ℝ) M) :=
    (isCompact_closedBall z₀ r).prod isCompact_Icc
  have hcont_p : ContinuousOn
      (fun p : ℂ × ℝ => ‖-resolvent B (-(p.1 + Complex.I * (p.2 : ℂ)))‖)
      (closedBall z₀ r ×ˢ Set.Icc (0 : ℝ) M) := by
    have hmap : ContinuousOn (fun p : ℂ × ℝ => -(p.1 + Complex.I * (p.2 : ℂ)))
        (closedBall z₀ r ×ˢ Set.Icc (0 : ℝ) M) :=
      (continuous_fst.add (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).neg.continuousOn
    have hmapsTo : Set.MapsTo (fun p : ℂ × ℝ => -(p.1 + Complex.I * (p.2 : ℂ)))
        (closedBall z₀ r ×ˢ Set.Icc (0 : ℝ) M) (resolventSet ℂ B) := by
      intro p hp
      exact neg_add_mul_I_mem_resolventSet hε hB_re (hball hp.1) p.2
    exact (hres_cont.comp hmap hmapsTo).neg.norm
  have hcont_m : ContinuousOn
      (fun p : ℂ × ℝ => ‖-resolvent B (-(p.1 - Complex.I * (p.2 : ℂ)))‖)
      (closedBall z₀ r ×ˢ Set.Icc (0 : ℝ) M) := by
    have hmap : ContinuousOn (fun p : ℂ × ℝ => -(p.1 - Complex.I * (p.2 : ℂ)))
        (closedBall z₀ r ×ˢ Set.Icc (0 : ℝ) M) :=
      (continuous_fst.sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).neg.continuousOn
    have hmapsTo : Set.MapsTo (fun p : ℂ × ℝ => -(p.1 - Complex.I * (p.2 : ℂ)))
        (closedBall z₀ r ×ˢ Set.Icc (0 : ℝ) M) (resolventSet ℂ B) := by
      intro p hp
      exact neg_sub_mul_I_mem_resolventSet hε hB_re (hball hp.1) p.2
    exact (hres_cont.comp hmap hmapsTo).neg.norm
  obtain ⟨Cp, hCp⟩ := hK.exists_bound_of_continuousOn hcont_p
  obtain ⟨Cm, hCm⟩ := hK.exists_bound_of_continuousOn hcont_m
  let C : ℝ := max 4 (max (max Cp Cm) 0 * (1 + M))
  refine ⟨C, le_trans (by norm_num) (le_max_left _ _), fun z hz u hu => ?_⟩
  have hz_norm : ‖z‖ ≤ ‖z₀‖ + r := by
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ r + ‖z₀‖ := add_le_add_left (mem_closedBall_iff_norm.mp hz) _
      _ = ‖z₀‖ + r := add_comm _ _
  by_cases huM : u ≤ M
  · have hmem : (z, u) ∈ closedBall z₀ r ×ˢ Set.Icc (0 : ℝ) M := ⟨hz, hu, huM⟩
    have hp_le : ‖-resolvent B (-(z + Complex.I * (u : ℂ)))‖ ≤ Cp := by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hCp (z, u) hmem
    have hm_le : ‖-resolvent B (-(z - Complex.I * (u : ℂ)))‖ ≤ Cm := by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hCm (z, u) hmem
    have hC_ge : max (max Cp Cm) 0 * (1 + M) ≤ C := le_max_right _ _
    have h1u_pos : 0 < 1 + u := by linarith
    have hfrac : max (max Cp Cm) 0 ≤ C / (1 + u) := by
      rw [le_div_iff₀ h1u_pos]
      calc max (max Cp Cm) 0 * (1 + u)
          ≤ max (max Cp Cm) 0 * (1 + M) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
        _ ≤ C := hC_ge
    exact ⟨hp_le.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hfrac)),
           hm_le.trans ((le_max_right _ _).trans ((le_max_left _ _).trans hfrac))⟩
  · push Not at huM
    have h4_le : 4 ≤ C := le_max_left _ _
    have hbound_aux : ∀ s : ℂ, ‖s‖ = 1 →
        ‖-resolvent B (-(z + s * (u : ℂ)))‖ ≤ C / (1 + u) := by
      intro s hs
      have hnorm_su : ‖s * (u : ℂ)‖ = u := by
        rw [norm_mul, hs, one_mul, Complex.norm_real, Real.norm_of_nonneg hu]
      have hnorm_ge : u - ‖z‖ ≤ ‖-(z + s * (u : ℂ))‖ := by
        rw [norm_neg]
        have htri : ‖s * (u : ℂ)‖ ≤ ‖z + s * (u : ℂ)‖ + ‖z‖ := by
          calc ‖s * (u : ℂ)‖ = ‖(z + s * (u : ℂ)) - z‖ := by rw [add_sub_cancel_left]
            _ ≤ ‖z + s * (u : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        linarith
      have hdiff_ge : u / 2 ≤ ‖-(z + s * (u : ℂ))‖ - ‖B‖ := by
        have : M / 2 = ‖B‖ + ‖z₀‖ + r + 1 := by dsimp [M]; ring
        linarith
      have hu2_pos : 0 < u / 2 := by linarith
      have hlt : ‖B‖ < ‖-(z + s * (u : ℂ))‖ := by linarith
      calc ‖-resolvent B (-(z + s * (u : ℂ)))‖
          = ‖resolvent B (-(z + s * (u : ℂ)))‖ := norm_neg _
        _ ≤ (‖-(z + s * (u : ℂ))‖ - ‖B‖)⁻¹ := norm_resolvent_le_of_norm_lt hlt
        _ ≤ (u / 2)⁻¹ := inv_anti₀ hu2_pos hdiff_ge
        _ = 2 / u := by rw [inv_div]
        _ ≤ 4 / (1 + u) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            linarith
        _ ≤ C / (1 + u) := div_le_div_of_nonneg_right h4_le (by linarith)
    constructor
    · exact hbound_aux Complex.I Complex.norm_I
    · have := hbound_aux (-Complex.I) (by simp)
      simpa [sub_eq_add_neg, neg_mul] using this

/-- For every `z ∈ Ω_ε`, the Balakrishnan integrand is Bochner integrable on `Ioi 0`. -/
lemma integrableOn_balakrishnanIntegrand {B : H →L[ℂ] H} {ε : ℝ} (hε : 0 < ε)
    (hB_re : ∀ w ∈ spectrum ℂ B, ε ≤ w.re) {z : ℂ} (hz : z ∈ rightHalfPlane ε) :
    IntegrableOn (balakrishnanIntegrand B z) (Set.Ioi (0 : ℝ)) volume := by
  let r : ℝ := (z.re + ε / 2) / 2
  have hr : 0 < r := by
    have hz' : -ε / 2 < z.re := hz
    dsimp [r]; linarith
  have hball : closedBall z r ⊆ rightHalfPlane ε := by
    intro w hw
    have hre : |w.re - z.re| ≤ r := by
      calc |w.re - z.re| = |(w - z).re| := by simp
        _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
        _ ≤ r := mem_closedBall_iff_norm.mp hw
    have hw' : z.re - r ≤ w.re := by linarith [(abs_le.mp hre).1]
    have hz' : -ε / 2 < z.re := hz
    change -ε / 2 < w.re
    dsimp [r] at hw' ⊢
    linarith
  obtain ⟨C, hC_nonneg, hC⟩ := exists_uniform_resolvent_bound hε hB_re hr hball
  have hres_cont : ContinuousOn (resolvent B) (resolventSet ℂ B) := by
    have hdiff : DifferentiableOn ℂ (resolvent B) (resolventSet ℂ B) := fun w hw =>
      (spectrum.hasDerivAt_resolvent_const_left hw).differentiableAt.differentiableWithinAt
    exact hdiff.continuousOn
  have hcont : Continuous (balakrishnanIntegrand B z) := by
    have heq : balakrishnanIntegrand B z = fun u : ℝ =>
        (B + z • (1 : H →L[ℂ] H)) ^ 2 *
          ((-resolvent B (-(z + Complex.I * (u : ℂ)))) *
           (-resolvent B (-(z - Complex.I * (u : ℂ))))) := by
      ext u x
      unfold balakrishnanIntegrand
      rw [(neg_sq_mem_resolventSet_and_eq hε hB_re hz u).2.1]
    rw [heq]
    refine continuous_const.mul (Continuous.mul ?_ ?_)
    · exact (hres_cont.comp_continuous
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).neg
        (fun u => neg_add_mul_I_mem_resolventSet hε hB_re hz u)).neg
    · exact (hres_cont.comp_continuous
        (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).neg
        (fun u => neg_sub_mul_I_mem_resolventSet hε hB_re hz u)).neg
  refine (integrable_inv_one_add_sq.integrableOn.const_mul
    (‖(B + z • (1 : H →L[ℂ] H)) ^ 2‖ * C ^ 2)).mono'
    (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_of_lt hu
  have hfac := (neg_sq_mem_resolventSet_and_eq hε hB_re hz u).2.1
  have hb := hC z (mem_closedBall_self (le_of_lt hr)) u hu0
  have h1u : 1 + u ^ 2 ≤ (1 + u) ^ 2 := by nlinarith
  have hinv_le : ((1 + u) ^ 2)⁻¹ ≤ (1 + u ^ 2)⁻¹ := inv_anti₀ (by positivity) h1u
  unfold balakrishnanIntegrand
  rw [hfac]
  calc ‖(B + z • (1 : H →L[ℂ] H)) ^ 2 *
          ((-resolvent B (-(z + Complex.I * (u : ℂ)))) *
           (-resolvent B (-(z - Complex.I * (u : ℂ)))))‖
      ≤ ‖(B + z • (1 : H →L[ℂ] H)) ^ 2‖ *
          (‖-resolvent B (-(z + Complex.I * (u : ℂ)))‖ *
           ‖-resolvent B (-(z - Complex.I * (u : ℂ)))‖) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖(B + z • (1 : H →L[ℂ] H)) ^ 2‖ * ((C / (1 + u)) * (C / (1 + u))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hb.1 hb.2 (norm_nonneg _) (div_nonneg hC_nonneg (by linarith)))
          (norm_nonneg _)
    _ = ‖(B + z • (1 : H →L[ℂ] H)) ^ 2‖ * C ^ 2 * ((1 + u) ^ 2)⁻¹ := by
        have h1u_pos : 0 < 1 + u := by linarith
        field_simp [h1u_pos.ne']
    _ ≤ ‖(B + z • (1 : H →L[ℂ] H)) ^ 2‖ * C ^ 2 * (1 + u ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)

private lemma hasDerivAt_neg_resolvent_neg_add {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (B : A) (c z : ℂ) (h : -(z + c) ∈ resolventSet ℂ B) :
    HasDerivAt (fun w : ℂ => -resolvent B (-(w + c))) (-(-resolvent B (-(z + c))) ^ 2) z := by
  have hres := spectrum.hasDerivAt_resolvent_const_left (a := B) h
  have hg : HasDerivAt (fun w : ℂ => -(w + c)) (-1 : ℂ) z :=
    ((hasDerivAt_id z).add_const c).neg
  have h1 := (hres.scomp z hg).neg
  refine h1.congr_deriv ?_
  rw [neg_smul, one_smul, neg_neg, neg_sq]

/-- Derivative of the Balakrishnan integrand with respect to `z ∈ Ω_ε`. -/
private lemma hasDerivAt_balakrishnanIntegrand {B : H →L[ℂ] H} {ε : ℝ} (hε : 0 < ε)
    (hB_re : ∀ w ∈ spectrum ℂ B, ε ≤ w.re) {z : ℂ} (hz : z ∈ rightHalfPlane ε) (u : ℝ) :
    HasDerivAt (fun w => balakrishnanIntegrand B w u)
      (((2 : ℂ) • (B + z • (1 : H →L[ℂ] H))) *
          ((-resolvent B (-(z + Complex.I * (u : ℂ)))) *
           (-resolvent B (-(z - Complex.I * (u : ℂ))))) +
        (B + z • (1 : H →L[ℂ] H)) ^ 2 *
          ((-(-resolvent B (-(z + Complex.I * (u : ℂ)))) ^ 2) *
              (-resolvent B (-(z - Complex.I * (u : ℂ)))) +
           (-resolvent B (-(z + Complex.I * (u : ℂ)))) *
              (-(-resolvent B (-(z - Complex.I * (u : ℂ)))) ^ 2))) z := by
  let Rp : ℂ → (H →L[ℂ] H) := fun w => -resolvent B (-(w + Complex.I * (u : ℂ)))
  let Rm : ℂ → (H →L[ℂ] H) := fun w => -resolvent B (-(w - Complex.I * (u : ℂ)))
  have hBz_d : HasDerivAt (fun w : ℂ => B + w • (1 : H →L[ℂ] H)) (1 : H →L[ℂ] H) z := by
    have h1 := ((hasDerivAt_id z).smul_const (1 : H →L[ℂ] H)).const_add B
    simpa using h1
  have hBz2_d : HasDerivAt (fun w : ℂ => (B + w • (1 : H →L[ℂ] H)) ^ 2)
      ((2 : ℂ) • (B + z • (1 : H →L[ℂ] H))) z := by
    have h1 : HasDerivAt (fun w : ℂ => (B + w • (1 : H →L[ℂ] H)) * (B + w • (1 : H →L[ℂ] H)))
        (1 * (B + z • (1 : H →L[ℂ] H)) + (B + z • (1 : H →L[ℂ] H)) * 1) z :=
      hBz_d.mul hBz_d
    have h2 : HasDerivAt (fun w : ℂ => (B + w • (1 : H →L[ℂ] H)) ^ 2)
        (1 * (B + z • (1 : H →L[ℂ] H)) + (B + z • (1 : H →L[ℂ] H)) * 1) z := by
      simpa only [sq] using h1
    refine h2.congr_deriv ?_
    rw [one_mul, mul_one, two_smul]
  have hRp_d : HasDerivAt Rp (-(Rp z) ^ 2) z :=
    hasDerivAt_neg_resolvent_neg_add B (Complex.I * (u : ℂ)) z
      (neg_add_mul_I_mem_resolventSet hε hB_re hz u)
  have hRm_d : HasDerivAt Rm (-(Rm z) ^ 2) z := by
    have h := hasDerivAt_neg_resolvent_neg_add B (-(Complex.I * (u : ℂ))) z
      (by simpa [sub_eq_add_neg] using neg_sub_mul_I_mem_resolventSet hε hB_re hz u)
    simpa only [Rm, sub_eq_add_neg] using h
  have hprod_d := hBz2_d.mul (hRp_d.mul hRm_d)
  refine hprod_d.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_rightHalfPlane ε).mem_nhds hz] with w hw
  unfold balakrishnanIntegrand
  rw [(neg_sq_mem_resolventSet_and_eq hε hB_re hw u).2.1]
  rfl

/-- `balakrishnanOp B` is complex differentiable (hence analytic) on `Ω_ε`. -/
lemma analyticOnNhd_balakrishnanOp {B : H →L[ℂ] H} {ε : ℝ} (hε : 0 < ε)
    (hB_re : ∀ w ∈ spectrum ℂ B, ε ≤ w.re) :
    AnalyticOnNhd ℂ (balakrishnanOp B) (rightHalfPlane ε) := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_rightHalfPlane ε)
  intro z₀ hz₀
  let r : ℝ := (z₀.re + ε / 2) / 2
  have hr : 0 < r := by
    have hz₀' : -ε / 2 < z₀.re := hz₀
    dsimp [r]; linarith
  have hball : closedBall z₀ r ⊆ rightHalfPlane ε := by
    intro w hw
    have hre : |w.re - z₀.re| ≤ r := by
      calc |w.re - z₀.re| = |(w - z₀).re| := by simp
        _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
        _ ≤ r := mem_closedBall_iff_norm.mp hw
    have hw' : z₀.re - r ≤ w.re := by linarith [(abs_le.mp hre).1]
    have hz₀' : -ε / 2 < z₀.re := hz₀
    change -ε / 2 < w.re
    dsimp [r] at hw' ⊢
    linarith
  obtain ⟨C, hC_nonneg, hC⟩ := exists_uniform_resolvent_bound hε hB_re hr hball
  let Rp : ℂ → ℝ → (H →L[ℂ] H) := fun z u => -resolvent B (-(z + Complex.I * (u : ℂ)))
  let Rm : ℂ → ℝ → (H →L[ℂ] H) := fun z u => -resolvent B (-(z - Complex.I * (u : ℂ)))
  let F' : ℂ → ℝ → (H →L[ℂ] H) := fun z u =>
    ((2 : ℂ) • (B + z • (1 : H →L[ℂ] H))) * (Rp z u * Rm z u) +
    (B + z • (1 : H →L[ℂ] H)) ^ 2 * ((-(Rp z u) ^ 2) * Rm z u + Rp z u * (-(Rm z u) ^ 2))
  let MB : ℝ := ‖B‖ + ‖z₀‖ + r
  have hMB_nonneg : 0 ≤ MB := by dsimp [MB]; linarith [norm_nonneg B, norm_nonneg z₀]
  have hBz_le : ∀ z ∈ closedBall z₀ r, ‖B + z • (1 : H →L[ℂ] H)‖ ≤ MB := by
    intro z hz
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + r := by
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ r + ‖z₀‖ := add_le_add_left (mem_closedBall_iff_norm.mp hz) _
        _ = ‖z₀‖ + r := add_comm _ _
    calc ‖B + z • (1 : H →L[ℂ] H)‖
        ≤ ‖B‖ + ‖z • (1 : H →L[ℂ] H)‖ := norm_add_le _ _
      _ = ‖B‖ + ‖z‖ * ‖(1 : H →L[ℂ] H)‖ := by rw [norm_smul]
      _ ≤ ‖B‖ + ‖z‖ * 1 := add_le_add_right
            (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)) _
      _ ≤ MB := by dsimp [MB]; linarith
  have hres_cont : ContinuousOn (resolvent B) (resolventSet ℂ B) := by
    have hdiff : DifferentiableOn ℂ (resolvent B) (resolventSet ℂ B) := fun w hw =>
      (spectrum.hasDerivAt_resolvent_const_left hw).differentiableAt.differentiableWithinAt
    exact hdiff.continuousOn
  have hF_meas : ∀ᶠ z in nhds z₀,
      AEStronglyMeasurable (balakrishnanIntegrand B z) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [ball_mem_nhds z₀ hr] with z hz
    exact (integrableOn_balakrishnanIntegrand hε hB_re (hball (ball_subset_closedBall hz))).aestronglyMeasurable
  have hF_int : Integrable (balakrishnanIntegrand B z₀) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_balakrishnanIntegrand hε hB_re hz₀
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont_Rp : Continuous (Rp z₀) :=
      (hres_cont.comp_continuous
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).neg
        (fun u => neg_add_mul_I_mem_resolventSet hε hB_re hz₀ u)).neg
    have hcont_Rm : Continuous (Rm z₀) :=
      (hres_cont.comp_continuous
        (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).neg
        (fun u => neg_sub_mul_I_mem_resolventSet hε hB_re hz₀ u)).neg
    have hcont_F' : Continuous (F' z₀) := by
      dsimp [F']
      refine (continuous_const.mul (hcont_Rp.mul hcont_Rm)).add
        (continuous_const.mul (((hcont_Rp.pow 2).neg.mul hcont_Rm).add
          (hcont_Rp.mul (hcont_Rm.pow 2).neg)))
    exact hcont_F'.continuousOn.aestronglyMeasurable measurableSet_Ioi
  let bound : ℝ → ℝ := fun u => (2 * MB * C ^ 2 + 2 * MB ^ 2 * C ^ 3) * (1 + u ^ 2)⁻¹
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrable_inv_one_add_sq.integrableOn.const_mul _
  have h_bound : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∀ z ∈ ball z₀ r, ‖F' z u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
    have hzc : z ∈ closedBall z₀ r := ball_subset_closedBall hz
    have hu0 : 0 ≤ u := le_of_lt hu
    have h1u_pos : 0 < 1 + u := by linarith
    have hBz := hBz_le z hzc
    have hBz2 : ‖(B + z • (1 : H →L[ℂ] H)) ^ 2‖ ≤ MB ^ 2 :=
      (norm_pow_le_norm_pow _ 2).trans (pow_le_pow_left₀ (norm_nonneg _) hBz 2)
    have hRp_le : ‖Rp z u‖ ≤ C / (1 + u) := (hC z hzc u hu0).1
    have hRm_le : ‖Rm z u‖ ≤ C / (1 + u) := (hC z hzc u hu0).2
    have hinv_le : ((1 + u) ^ 2)⁻¹ ≤ (1 + u ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    have hcube_le : ((1 + u) ^ 3)⁻¹ ≤ (1 + u ^ 2)⁻¹ := by
      have : 1 + u ^ 2 ≤ (1 + u) ^ 3 := by nlinarith
      exact inv_anti₀ (by positivity) this
    have ht1 : ‖((2 : ℂ) • (B + z • (1 : H →L[ℂ] H))) * (Rp z u * Rm z u)‖ ≤
        2 * MB * C ^ 2 * (1 + u ^ 2)⁻¹ := by
      calc ‖((2 : ℂ) • (B + z • (1 : H →L[ℂ] H))) * (Rp z u * Rm z u)‖
          ≤ ‖(2 : ℂ) • (B + z • (1 : H →L[ℂ] H))‖ * (‖Rp z u‖ * ‖Rm z u‖) :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (2 * MB) * ((C / (1 + u)) * (C / (1 + u))) := by
            apply mul_le_mul
            · rw [norm_smul, Complex.norm_ofNat]
              exact mul_le_mul_of_nonneg_left hBz (by norm_num)
            · exact mul_le_mul hRp_le hRm_le (norm_nonneg _) (div_nonneg hC_nonneg h1u_pos.le)
            · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
            · positivity
        _ = 2 * MB * C ^ 2 * ((1 + u) ^ 2)⁻¹ := by field_simp [h1u_pos.ne']
        _ ≤ 2 * MB * C ^ 2 * (1 + u ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
    have ht2 : ‖(B + z • (1 : H →L[ℂ] H)) ^ 2 *
          ((-(Rp z u) ^ 2) * Rm z u + Rp z u * (-(Rm z u) ^ 2))‖ ≤
        2 * MB ^ 2 * C ^ 3 * (1 + u ^ 2)⁻¹ := by
      have hinner : ‖(-(Rp z u) ^ 2) * Rm z u + Rp z u * (-(Rm z u) ^ 2)‖ ≤
          2 * C ^ 3 * ((1 + u) ^ 3)⁻¹ := by
        have ha : ‖(-(Rp z u) ^ 2) * Rm z u‖ ≤ C ^ 3 * ((1 + u) ^ 3)⁻¹ := by
          calc ‖(-(Rp z u) ^ 2) * Rm z u‖
              ≤ ‖(Rp z u) ^ 2‖ * ‖Rm z u‖ := by rw [← norm_neg ((Rp z u) ^ 2)]; exact norm_mul_le _ _
            _ ≤ (C / (1 + u)) ^ 2 * (C / (1 + u)) := by
                apply mul_le_mul
                · exact (norm_pow_le_norm_pow _ 2).trans
                    (pow_le_pow_left₀ (norm_nonneg _) hRp_le 2)
                · exact hRm_le
                · exact norm_nonneg _
                · positivity
            _ = C ^ 3 * ((1 + u) ^ 3)⁻¹ := by field_simp [h1u_pos.ne']
        have hb : ‖Rp z u * (-(Rm z u) ^ 2)‖ ≤ C ^ 3 * ((1 + u) ^ 3)⁻¹ := by
          calc ‖Rp z u * (-(Rm z u) ^ 2)‖
              ≤ ‖Rp z u‖ * ‖(Rm z u) ^ 2‖ := by rw [← norm_neg ((Rm z u) ^ 2)]; exact norm_mul_le _ _
            _ ≤ (C / (1 + u)) * (C / (1 + u)) ^ 2 := by
                apply mul_le_mul
                · exact hRp_le
                · exact (norm_pow_le_norm_pow _ 2).trans
                    (pow_le_pow_left₀ (norm_nonneg _) hRm_le 2)
                · exact norm_nonneg _
                · exact div_nonneg hC_nonneg h1u_pos.le
            _ = C ^ 3 * ((1 + u) ^ 3)⁻¹ := by field_simp [h1u_pos.ne']
        linarith [norm_add_le ((-(Rp z u) ^ 2) * Rm z u) (Rp z u * (-(Rm z u) ^ 2))]
      calc ‖(B + z • (1 : H →L[ℂ] H)) ^ 2 *
              ((-(Rp z u) ^ 2) * Rm z u + Rp z u * (-(Rm z u) ^ 2))‖
          ≤ ‖(B + z • (1 : H →L[ℂ] H)) ^ 2‖ *
              ‖(-(Rp z u) ^ 2) * Rm z u + Rp z u * (-(Rm z u) ^ 2)‖ := norm_mul_le _ _
        _ ≤ MB ^ 2 * (2 * C ^ 3 * ((1 + u) ^ 3)⁻¹) :=
            mul_le_mul hBz2 hinner (norm_nonneg _) (by positivity)
        _ = 2 * MB ^ 2 * C ^ 3 * ((1 + u) ^ 3)⁻¹ := by ring
        _ ≤ 2 * MB ^ 2 * C ^ 3 * (1 + u ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hcube_le (by positivity)
    dsimp [F', bound]
    linarith [norm_add_le
      (((2 : ℂ) • (B + z • (1 : H →L[ℂ] H))) * (Rp z u * Rm z u))
      ((B + z • (1 : H →L[ℂ] H)) ^ 2 * ((-(Rp z u) ^ 2) * Rm z u + Rp z u * (-(Rm z u) ^ 2)))]
  have h_diff : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∀ z ∈ ball z₀ r, HasDerivAt (fun w => balakrishnanIntegrand B w u) (F' z u) z := by
    filter_upwards with u z hz
    exact hasDerivAt_balakrishnanIntegrand hε hB_re (hball (ball_subset_closedBall hz)) u
  have hint_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z₀ hr) hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hT_deriv : HasDerivAt (balakrishnanOp B)
      (((2 / Real.pi : ℝ) : ℂ) • ∫ u in Set.Ioi (0 : ℝ), F' z₀ u) z₀ :=
    hint_deriv.2.const_smul ((2 / Real.pi : ℝ) : ℂ)
  exact hT_deriv.differentiableAt.differentiableWithinAt

/-- Evaluation of the Balakrishnan integral for large real `t > 2 ‖B‖ + 1`:
`balakrishnanOp B t = B + t • 1`. -/
lemma balakrishnanOp_eq_of_large_real {B : H →L[ℂ] H} {ε : ℝ} (hε : 0 < ε)
    (hB_re : ∀ w ∈ spectrum ℂ B, ε ≤ w.re) {t : ℝ} (ht : 2 * ‖B‖ + 1 < t) :
    balakrishnanOp B (t : ℂ) = B + (t : ℂ) • (1 : H →L[ℂ] H) := by
  have ht_pos : 0 < t := by linarith [norm_nonneg B]
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have ht_mem : (t : ℂ) ∈ rightHalfPlane ε := by
    change -ε / 2 < ((t : ℂ)).re
    simp; linarith
  set X : H →L[ℂ] H := (t : ℂ)⁻¹ • B
  have hX_norm : ‖X‖ < 1 / 2 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    rw [inv_mul_lt_iff₀ ht_pos]
    linarith
  -- Step 1: Change variable u = t * v
  have hchg : ∫ u in Set.Ioi (0 : ℝ), balakrishnanIntegrand B (t : ℂ) u =
      t • ∫ v in Set.Ioi (0 : ℝ), balakrishnanIntegrand B (t : ℂ) (t * v) := by
    have h := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => balakrishnanIntegrand B (t : ℂ) u) 0 ht_pos
    rw [mul_zero] at h
    rw [h, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  -- Step 2: Rescale resolvents by `t` and apply partial fractions
  have hres_scale_p : ∀ v : ℝ,
      -resolvent B (-((t : ℂ) + Complex.I * ((t * v : ℝ) : ℂ))) =
        (t : ℂ)⁻¹ • (-resolvent X (-((1 : ℂ) + Complex.I * (v : ℂ)))) := by
    intro v
    have hw_lt : ‖X‖ < ‖-((1 : ℂ) + Complex.I * (v : ℂ))‖ := by
      rw [norm_neg]
      linarith [one_le_norm_one_add_I_mul v]
    have hw_res : -((1 : ℂ) + Complex.I * (v : ℂ)) ∈ resolventSet ℂ X := by
      apply spectrum.mem_resolventSet_of_norm_lt_mul
      calc ‖X‖ * ‖(1 : H →L[ℂ] H)‖ ≤ ‖X‖ * 1 :=
            mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg X)
        _ = ‖X‖ := mul_one _
        _ < ‖-((1 : ℂ) + Complex.I * (v : ℂ))‖ := hw_lt
    have hXinv := add_smul_mul_neg_resolvent hw_res
    have hBinv := add_smul_mul_neg_resolvent (neg_add_mul_I_mem_resolventSet hε hB_re ht_mem (t * v))
    have hfactor : B + ((t : ℂ) + Complex.I * ((t * v : ℝ) : ℂ)) • (1 : H →L[ℂ] H) =
        (t : ℂ) • (X + ((1 : ℂ) + Complex.I * (v : ℂ)) • (1 : H →L[ℂ] H)) := by
      rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ht_ne, one_smul]
      congr 2
      push_cast
      ring
    set R1 := -resolvent B (-((t : ℂ) + Complex.I * ((t * v : ℝ) : ℂ)))
    set R2 := (t : ℂ)⁻¹ • (-resolvent X (-((1 : ℂ) + Complex.I * (v : ℂ))))
    have hmul : (B + ((t : ℂ) + Complex.I * ((t * v : ℝ) : ℂ)) • 1) * R2 = 1 := by
      rw [hfactor, smul_mul_smul_comm, mul_inv_cancel₀ ht_ne, one_smul]
      exact hXinv.1
    calc R1 = R1 * 1 := (mul_one _).symm
      _ = R1 * ((B + ((t : ℂ) + Complex.I * ((t * v : ℝ) : ℂ)) • 1) * R2) := by rw [hmul]
      _ = (R1 * (B + ((t : ℂ) + Complex.I * ((t * v : ℝ) : ℂ)) • 1)) * R2 := by rw [mul_assoc]
      _ = 1 * R2 := by rw [hBinv.2]
      _ = R2 := one_mul _
  have hres_scale_m : ∀ v : ℝ,
      -resolvent B (-((t : ℂ) - Complex.I * ((t * v : ℝ) : ℂ))) =
        (t : ℂ)⁻¹ • (-resolvent X (-((1 : ℂ) - Complex.I * (v : ℂ)))) := by
    intro v
    have h := hres_scale_p (-v)
    simpa [sub_eq_add_neg, mul_neg] using h
  -- Step 3: Neumann expansion of `(-resolvent X (-(1 + iv))) + (-resolvent X (-(1 - iv)))`
  let S_res : ℝ → (H →L[ℂ] H) := fun v =>
    (-resolvent X (-((1 : ℂ) + Complex.I * (v : ℂ)))) +
    (-resolvent X (-((1 : ℂ) - Complex.I * (v : ℂ))))
  have hS_res_eq : ∀ v : ℝ, S_res v = ∑' k : ℕ, balakrishnanCoeff k v • X ^ k := by
    intro v
    have hlt_p : ‖X‖ < ‖-((1 : ℂ) + Complex.I * (v : ℂ))‖ := by
      rw [norm_neg]; linarith [one_le_norm_one_add_I_mul v]
    have hlt_m : ‖X‖ < ‖-((1 : ℂ) - Complex.I * (v : ℂ))‖ := by
      rw [norm_neg]; linarith [one_le_norm_one_sub_I_mul v]
    have hp := (hasSum_resolvent_of_norm_lt hlt_p).neg
    have hm := (hasSum_resolvent_of_norm_lt hlt_m).neg
    have hadd := hp.add hm
    dsimp only [S_res]
    rw [← hadd.tsum_eq]
    congr 1
    ext k
    rw [← neg_smul, ← neg_smul, ← add_smul]
    congr 1
    unfold balakrishnanCoeff
    have hsgn : ∀ w : ℂ, -((-w) ^ (k + 1))⁻¹ = (-1 : ℂ) ^ k * (w ^ (k + 1))⁻¹ := by
      intro w
      rw [show (-w) = (-1 : ℂ) * w by ring, mul_pow, mul_inv, pow_succ, mul_neg_one, inv_neg,
        neg_mul, neg_neg]
      have hsq : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [← two_mul, pow_mul]; norm_num
        · rw [pow_succ, pow_mul]; norm_num
      rw [hsq]
    rw [hsgn, hsgn, ← mul_add]
  -- Step 4: Integrate `S_res` term-by-term via `MeasureTheory.integral_tsum`
  have hS_res_int : IntegrableOn S_res (Set.Ioi (0 : ℝ)) volume := by
    have hcont : Continuous S_res := by
      have hres_cont : ContinuousOn (resolvent X) (resolventSet ℂ X) := by
        have hdiff : DifferentiableOn ℂ (resolvent X) (resolventSet ℂ X) := fun w hw =>
          (spectrum.hasDerivAt_resolvent_const_left hw).differentiableAt.differentiableWithinAt
        exact hdiff.continuousOn
      have hmem_p : ∀ v : ℝ, -((1 : ℂ) + Complex.I * (v : ℂ)) ∈ resolventSet ℂ X := fun v => by
        apply spectrum.mem_resolventSet_of_norm_lt_mul
        calc ‖X‖ * ‖(1 : H →L[ℂ] H)‖ ≤ ‖X‖ * 1 :=
              mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg X)
          _ = ‖X‖ := mul_one _
          _ < ‖-((1 : ℂ) + Complex.I * (v : ℂ))‖ := by
              rw [norm_neg]; linarith [one_le_norm_one_add_I_mul v]
      have hmem_m : ∀ v : ℝ, -((1 : ℂ) - Complex.I * (v : ℂ)) ∈ resolventSet ℂ X := fun v => by
        have := hmem_p (-v); simpa [sub_eq_add_neg] using this
      exact (hres_cont.comp_continuous
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).neg hmem_p).neg.add
        (hres_cont.comp_continuous
          (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).neg hmem_m).neg
    have hbound : ∀ v : ℝ, ‖S_res v‖ ≤ 4 * (1 + v ^ 2)⁻¹ := by
      intro v
      rw [hS_res_eq v]
      have hsum_norm : Summable (fun k : ℕ => ‖balakrishnanCoeff k v • X ^ k‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
          ((summable_geometric_of_lt_one (norm_nonneg X) (by linarith)).mul_left (2 * (1 + v ^ 2)⁻¹))
        rw [norm_smul]
        exact mul_le_mul (norm_balakrishnanCoeff_le k v) (norm_pow_le_norm_pow X k)
          (norm_nonneg _) (by positivity)
      calc ‖∑' k : ℕ, balakrishnanCoeff k v • X ^ k‖
          ≤ ∑' k : ℕ, ‖balakrishnanCoeff k v • X ^ k‖ := norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' k : ℕ, (2 * (1 + v ^ 2)⁻¹) * ‖X‖ ^ k := by
            refine hsum_norm.tsum_le_tsum (fun k => ?_)
              ((summable_geometric_of_lt_one (norm_nonneg X) (by linarith)).mul_left _)
            rw [norm_smul]
            exact mul_le_mul (norm_balakrishnanCoeff_le k v) (norm_pow_le_norm_pow X k)
              (norm_nonneg _) (by positivity)
        _ = (2 * (1 + v ^ 2)⁻¹) * (1 - ‖X‖)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg X) (by linarith)]
        _ ≤ (2 * (1 + v ^ 2)⁻¹) * 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [inv_le_iff_one_le_mul₀ (by linarith)]
            linarith
        _ = 4 * (1 + v ^ 2)⁻¹ := by ring
    refine (integrable_inv_one_add_sq.integrableOn.const_mul (4 : ℝ)).mono'
      (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards with v
    exact hbound v
  have hS_res_integral : ∫ v in Set.Ioi (0 : ℝ), S_res v = (Real.pi : ℂ) • (1 : H →L[ℂ] H) := by
    have hfun : S_res = fun v => ∑' k : ℕ, balakrishnanCoeff k v • X ^ k := funext hS_res_eq
    rw [hfun]
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun v : ℝ => balakrishnanCoeff k v • X ^ k)
        (volume.restrict (Set.Ioi (0 : ℝ))) := fun k =>
      ((continuous_balakrishnanCoeff k).smul continuous_const).continuousOn.aestronglyMeasurable
        measurableSet_Ioi
    have hlintegral_ne_top :
        ∑' k : ℕ, ∫⁻ v in Set.Ioi (0 : ℝ), ‖balakrishnanCoeff k v • X ^ k‖ₑ ≠ ⊤ := by
      have hI_lt : ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + v ^ 2)⁻¹) < ⊤ := by
        have hfin : ∫⁻ v in Set.Ioi (0 : ℝ), ‖(1 + v ^ 2)⁻¹‖ₑ < ⊤ :=
          (integrable_inv_one_add_sq.integrableOn (s := Set.Ioi (0 : ℝ))).hasFiniteIntegral
        refine lt_of_eq_of_lt (lintegral_congr fun v => ?_) hfin
        exact (Real.eNorm_eq_ofReal (by positivity)).symm
      have hterm_le : ∀ k : ℕ,
          ∫⁻ v in Set.Ioi (0 : ℝ), ‖balakrishnanCoeff k v • X ^ k‖ₑ ≤
            ENNReal.ofReal (2 * ‖X‖ ^ k) * ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + v ^ 2)⁻¹) := by
        intro k
        rw [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
        refine lintegral_mono fun v => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_smul]
        calc ‖balakrishnanCoeff k v‖ * ‖X ^ k‖
            ≤ (2 * (1 + v ^ 2)⁻¹) * ‖X‖ ^ k :=
              mul_le_mul (norm_balakrishnanCoeff_le k v) (norm_pow_le_norm_pow X k)
                (norm_nonneg _) (by positivity)
          _ = 2 * ‖X‖ ^ k * (1 + v ^ 2)⁻¹ := by ring
      have hsum_le :
          ∑' k : ℕ, ∫⁻ v in Set.Ioi (0 : ℝ), ‖balakrishnanCoeff k v • X ^ k‖ₑ ≤
            (∑' k : ℕ, ENNReal.ofReal (2 * ‖X‖ ^ k)) *
              ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + v ^ 2)⁻¹) := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_le_tsum hterm_le
      have hgeom_lt : ∑' k : ℕ, ENNReal.ofReal (2 * ‖X‖ ^ k) < ⊤ := by
        have hsummable : Summable (fun k : ℕ => 2 * ‖X‖ ^ k) :=
          (summable_geometric_of_lt_one (norm_nonneg X) (by linarith)).mul_left 2
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsummable]
        exact ENNReal.ofReal_lt_top
      exact ne_of_lt (lt_of_le_of_lt hsum_le (ENNReal.mul_lt_top hgeom_lt hI_lt))
    rw [MeasureTheory.integral_tsum hmeas hlintegral_ne_top]
    have hpull : ∀ k : ℕ,
        ∫ v in Set.Ioi (0 : ℝ), balakrishnanCoeff k v • X ^ k =
          (∫ v in Set.Ioi (0 : ℝ), balakrishnanCoeff k v) • X ^ k := fun k =>
      integral_smul_const (balakrishnanCoeff k) (X ^ k)
    simp_rw [hpull]
    rw [tsum_eq_single 0]
    · rw [integral_Ioi_balakrishnanCoeff_zero, pow_zero]
    · intro k hk
      cases k with
      | zero => exact absurd rfl hk
      | succ m => rw [integral_Ioi_balakrishnanCoeff_succ m, zero_smul]
  -- Step 5: Assemble `balakrishnanOp B t = B + t • 1`
  unfold balakrishnanOp
  rw [hchg]
  have hfun_eq : (fun v : ℝ => balakrishnanIntegrand B (t : ℂ) (t * v)) =
      fun v : ℝ => ((1 / 2 : ℂ) * (t : ℂ)⁻¹) • ((B + (t : ℂ) • (1 : H →L[ℂ] H)) * S_res v) := by
    ext v x
    rw [balakrishnanIntegrand_eq_partial_fraction hε hB_re ht_mem (t * v),
      hres_scale_p v, hres_scale_m v, ← smul_add, mul_smul_comm, smul_smul]
  rw [hfun_eq, integral_smul]
  have hL : ∫ v in Set.Ioi (0 : ℝ), (B + (t : ℂ) • (1 : H →L[ℂ] H)) * S_res v =
      (B + (t : ℂ) • (1 : H →L[ℂ] H)) * ∫ v in Set.Ioi (0 : ℝ), S_res v :=
    (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (B + (t : ℂ) • (1 : H →L[ℂ] H))).integral_comp_comm
      hS_res_int
  rw [hL, hS_res_integral, mul_smul_comm, mul_one]
  have hreal_smul : ∀ (a : ℝ) (T : H →L[ℂ] H), a • T = (a : ℂ) • T := fun a T => by
    ext x; exact (Complex.coe_smul a (T x)).symm
  rw [hreal_smul t, smul_smul, smul_smul, smul_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcoeff : ((2 / Real.pi : ℝ) : ℂ) * (t : ℂ) * ((1 / 2 : ℂ) * (t : ℂ)⁻¹) * (Real.pi : ℂ) = 1 := by
    push_cast
    field_simp [hpi, ht_ne]
  rw [hcoeff, one_smul]

/-- **Balakrishnan square-root identity**: if `∀ w ∈ σ(B), ε ≤ Re w` (`ε > 0`),
then `balakrishnanOp B 0 = B`. -/
theorem balakrishnanOp_zero_eq {B : H →L[ℂ] H} {ε : ℝ} (hε : 0 < ε)
    (hB_re : ∀ w ∈ spectrum ℂ B, ε ≤ w.re) :
    balakrishnanOp B 0 = B := by
  let g : ℂ → (H →L[ℂ] H) := fun z => B + z • (1 : H →L[ℂ] H)
  have hg_anal : AnalyticOnNhd ℂ g (rightHalfPlane ε) := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_rightHalfPlane ε)
    intro z _
    have hd : HasDerivAt g (1 : H →L[ℂ] H) z := by
      simpa [g] using ((hasDerivAt_id z).smul_const (1 : H →L[ℂ] H)).const_add B
    exact hd.differentiableAt.differentiableWithinAt
  have hT_anal : AnalyticOnNhd ℂ (balakrishnanOp B) (rightHalfPlane ε) :=
    analyticOnNhd_balakrishnanOp hε hB_re
  let t₀ : ℝ := 2 * ‖B‖ + 2
  let z₀ : ℂ := (t₀ : ℂ)
  have hz₀_mem : z₀ ∈ rightHalfPlane ε := by
    change -ε / 2 < z₀.re
    simp only [z₀, Complex.ofReal_re, t₀]
    linarith [norm_nonneg B]
  have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, balakrishnanOp B z = g z := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    obtain ⟨δ, hδ, hsub⟩ := hU
    let δ' : ℝ := min (δ / 2) (1 / 2)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
    have hδ'_lt : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    let z : ℂ := ((t₀ + δ' : ℝ) : ℂ)
    have hz_ne : z ≠ z₀ := by
      intro heq
      have hre := congrArg Complex.re heq
      simp only [z, z₀, Complex.ofReal_re] at hre
      linarith
    have hz_ball : z ∈ ball z₀ δ := by
      rw [mem_ball, dist_eq_norm]
      have hsub_eq : z - z₀ = (δ' : ℂ) := by
        simp [z, z₀]
      rw [hsub_eq, Complex.norm_real, Real.norm_of_nonneg hδ'_pos.le]
      exact hδ'_lt
    refine ⟨z, hsub ⟨hz_ball, hz_ne⟩, ?_⟩
    exact balakrishnanOp_eq_of_large_real hε hB_re (by dsimp [t₀]; linarith)
  have heqOn : Set.EqOn (balakrishnanOp B) g (rightHalfPlane ε) :=
    hT_anal.eqOn_of_preconnected_of_frequently_eq hg_anal (isPreconnected_rightHalfPlane ε)
      hz₀_mem hfreq
  have h0_mem : (0 : ℂ) ∈ rightHalfPlane ε := by
    change -ε / 2 < (0 : ℂ).re
    simp; linarith
  simpa [g] using heqOn h0_mem

omit [CompleteSpace H] in
/-- Every nonpositive real number lies in the resolvent set of `B²` when `∀ w ∈ σ(B), ε ≤ Re w`. -/
lemma nonpos_real_mem_resolventSet_sq {B : H →L[ℂ] H} {ε : ℝ} (hε : 0 < ε)
    (hB_re : ∀ w ∈ spectrum ℂ B, ε ≤ w.re) {t : ℝ} (ht : t ≤ 0) :
    (t : ℂ) ∈ resolventSet ℂ (B ^ 2) := by
  have h0_mem : (0 : ℂ) ∈ rightHalfPlane ε := by
    change -ε / 2 < (0 : ℂ).re; simp; linarith
  have h := (neg_sq_mem_resolventSet_and_eq hε hB_re h0_mem (Real.sqrt (-t))).1
  have ht_eq : -((Real.sqrt (-t) : ℂ) ^ 2) = (t : ℂ) := by
    have hsq : (Real.sqrt (-t)) ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht)
    exact_mod_cast (by linarith : -((Real.sqrt (-t)) ^ 2) = t)
  simpa [ht_eq] using h

/-- If `∀ w ∈ σ(B), ε ≤ Re w` (`ε > 0`) and `M` is a closed `B²`-invariant subspace,
then `M` is invariant under `-resolvent (B²) (-u²)` for every `u : ℝ`. -/
lemma neg_resolvent_sq_mem_of_isClosedInvariant {B : H →L[ℂ] H} {ε : ℝ} (hε : 0 < ε)
    (hB_re : ∀ w ∈ spectrum ℂ B, ε ≤ w.re) {M : Submodule ℂ H}
    (hM : IsClosedInvariant (B ^ 2) M) (u : ℝ) :
    ∀ x ∈ M, (-resolvent (B ^ 2) (-(u ^ 2 : ℂ))) x ∈ M := by
  let S' : H →L[ℂ] H := B ^ 2 + ((u ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)
  have hM_S' : IsClosedInvariant S' M := by
    refine ⟨hM.1, fun x hx => ?_⟩
    exact M.add_mem (hM.2 x hx) (M.smul_mem _ hx)
  let U : Set ℂ := ((↑) : ℝ → ℂ) '' Set.Iic (0 : ℝ)
  have hU_sub : U ⊆ resolventSet ℂ S' := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ≤ 0 := Set.mem_Iic.mp ht
    have htu : t - u ^ 2 ≤ 0 := by nlinarith
    have hres := nonpos_real_mem_resolventSet_sq hε hB_re htu
    have heq : algebraMap ℂ (H →L[ℂ] H) (t : ℂ) - S' =
        algebraMap ℂ (H →L[ℂ] H) ((t - u ^ 2 : ℝ) : ℂ) - B ^ 2 := by
      simp only [S', Algebra.algebraMap_eq_smul_one]
      push_cast
      rw [sub_smul]
      abel
    change IsUnit (algebraMap ℂ (H →L[ℂ] H) (t : ℂ) - S')
    rw [heq]
    exact hres
  have hU_conn : IsPreconnected U :=
    isPreconnected_Iic.image ((↑) : ℝ → ℂ) Complex.continuous_ofReal.continuousOn
  have h0U : (0 : ℂ) ∈ U := ⟨0, Set.mem_Iic.mpr le_rfl, by simp⟩
  let r₀ : ℝ := -(‖S'‖ + 1)
  have hr₀_mem : (r₀ : ℂ) ∈ U :=
    ⟨r₀, Set.mem_Iic.mpr (by dsimp [r₀]; linarith [norm_nonneg S']), rfl⟩
  have hr₀_norm : ‖S'‖ < ‖(r₀ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonpos (by dsimp [r₀]; linarith [norm_nonneg S'])]
    dsimp [r₀]; linarith
  have hinv := inv_invariant_of_connected_resolvent hU_sub hU_conn h0U hr₀_mem hr₀_norm hM_S'
  have hres_eq : -resolvent S' (0 : ℂ) = -resolvent (B ^ 2) (-(u ^ 2 : ℂ)) := by
    congr 1
    simp only [resolvent, S', map_zero, zero_sub, Algebra.algebraMap_eq_smul_one]
    congr 1
    push_cast
    rw [neg_smul, neg_add, add_comm, sub_eq_add_neg]
  simpa [hres_eq] using hinv

/-- If `∀ w ∈ σ(B), ε ≤ Re w` (`ε > 0`), then every closed `B²`-invariant subspace is
also `B`-invariant. -/
theorem isClosedInvariant_of_sq_rightHalfPlane {B : H →L[ℂ] H} {ε : ℝ} (hε : 0 < ε)
    (hB_re : ∀ w ∈ spectrum ℂ B, ε ≤ w.re) {M : Submodule ℂ H}
    (hM : IsClosedInvariant (B ^ 2) M) :
    IsClosedInvariant B M := by
  refine ⟨hM.1, fun x hx => ?_⟩
  have h0_mem : (0 : ℂ) ∈ rightHalfPlane ε := by
    change -ε / 2 < (0 : ℂ).re; simp; linarith
  have hTeq : balakrishnanOp B 0 = B := balakrishnanOp_zero_eq hε hB_re
  rw [← hTeq]
  unfold balakrishnanOp
  rw [smul_apply]
  refine M.smul_mem _ ?_
  have : CompleteSpace M := hM.1.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal M]
  intro y hy
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ H x)
  have hint := integrableOn_balakrishnanIntegrand hε hB_re h0_mem
  have hcomm := L.integral_comp_comm hint
  have hzero : ∫ u in Set.Ioi (0 : ℝ), L (balakrishnanIntegrand B 0 u) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_
    change inner ℂ y ((balakrishnanIntegrand B 0 u) x) = 0
    have hmem_u : (balakrishnanIntegrand B 0 u) x ∈ M := by
      unfold balakrishnanIntegrand
      simp only [zero_smul, add_zero]
      exact hM.2 _ (neg_resolvent_sq_mem_of_isClosedInvariant hε hB_re hM u x hx)
    exact inner_eq_zero_symm.mp (hy _ hmem_u)
  have hLy : inner ℂ y ((∫ u in Set.Ioi (0 : ℝ), balakrishnanIntegrand B 0 u) x) = 0 := by
    change L (∫ u in Set.Ioi (0 : ℝ), balakrishnanIntegrand B 0 u) = 0
    rw [← hcomm, hzero]
  exact hLy

end BalakrishnanSquareRoot

section NonClosedTransitive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Section 10.2 approximating contraction `A_ε = (1 + 2ε)⁻¹ (A² + 2ε A)`. -/
def approxOp (A : H →L[ℂ] H) (ε : ℝ) : H →L[ℂ] H :=
  ((1 + 2 * (ε : ℂ))⁻¹) • (A ^ 2 + (2 * (ε : ℂ)) • A)

/-- Section 10.2 shifted square `S_ε = (A + ε I)²`. -/
def shiftedSq (A : H →L[ℂ] H) (ε : ℝ) : H →L[ℂ] H :=
  (A + (ε : ℂ) • (1 : H →L[ℂ] H)) ^ 2

omit [CompleteSpace H] in
/-- 1. For every contraction `A` and `ε > 0`, `A_ε` is a contraction (`‖A_ε‖ ≤ 1`). -/
theorem isContraction_approxOp {A : H →L[ℂ] H} (hA : IsContraction A)
    {ε : ℝ} (hε : 0 < ε) : IsContraction (approxOp A ε) := by
  unfold IsContraction approxOp
  have h12ε : 0 < 1 + 2 * ε := by linarith
  have hnorm_inv : ‖((1 + 2 * (ε : ℂ))⁻¹)‖ = (1 + 2 * ε)⁻¹ := by
    have heq : (1 : ℂ) + 2 * (ε : ℂ) = ((1 + 2 * ε : ℝ) : ℂ) := by push_cast; ring
    rw [norm_inv, heq, Complex.norm_real, Real.norm_of_nonneg h12ε.le]
  rw [norm_smul, hnorm_inv]
  have hA2 : ‖A ^ 2‖ ≤ 1 := by
    calc ‖A ^ 2‖ ≤ ‖A‖ ^ 2 := norm_pow_le' A (by decide)
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg A) hA 2
      _ = 1 := one_pow 2
  have h2εA : ‖(2 * (ε : ℂ)) • A‖ ≤ 2 * ε := by
    have heq : (2 : ℂ) * (ε : ℂ) = ((2 * ε : ℝ) : ℂ) := by push_cast; ring
    rw [norm_smul, heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc (2 * ε) * ‖A‖ ≤ (2 * ε) * 1 := mul_le_mul_of_nonneg_left hA (by linarith)
      _ = 2 * ε := mul_one _
  calc (1 + 2 * ε)⁻¹ * ‖A ^ 2 + (2 * (ε : ℂ)) • A‖
      ≤ (1 + 2 * ε)⁻¹ * (‖A ^ 2‖ + ‖(2 * (ε : ℂ)) • A‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (1 + 2 * ε)⁻¹ * (1 + 2 * ε) :=
        mul_le_mul_of_nonneg_left (add_le_add hA2 h2εA) (by positivity)
    _ = 1 := inv_mul_cancel₀ h12ε.ne'

omit [CompleteSpace H] in
/-- 2. Algebraic relation `S_ε = (1 + 2ε) A_ε + ε² I`. -/
theorem shiftedSq_eq_approxOp (A : H →L[ℂ] H) {ε : ℝ} (hε : 0 < ε) :
    shiftedSq A ε = (1 + 2 * (ε : ℂ)) • approxOp A ε + ((ε ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have h12ε : (1 : ℂ) + 2 * (ε : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + 2 * ε := by linarith
    have heq : (1 : ℂ) + 2 * (ε : ℂ) = ((1 + 2 * ε : ℝ) : ℂ) := by push_cast; ring
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  unfold shiftedSq approxOp
  rw [smul_smul, mul_inv_cancel₀ h12ε, one_smul, sq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, mul_one, one_mul, smul_smul]
  rw [← sq]
  have h2ε : (ε : ℂ) • A + (ε : ℂ) • A = (2 * (ε : ℂ)) • A := by
    rw [← add_smul]
    congr 1
    ring
  have hε2 : (ε : ℂ) * (ε : ℂ) = ((ε ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hε2, add_assoc (A ^ 2), ← add_assoc ((ε : ℂ) • A), h2ε, ← add_assoc]

/-- 3. If `A` is transitive and `∀ z ∈ σ(A), 0 ≤ Re z`, then `A_ε` is transitive for every `ε > 0`. -/
theorem isTransitive_approxOp {A : H →L[ℂ] H} (hA_tr : IsTransitive A)
    (hA_re : ∀ z ∈ spectrum ℂ A, 0 ≤ z.re) {ε : ℝ} (hε : 0 < ε) :
    IsTransitive (approxOp A ε) := by
  let B : H →L[ℂ] H := A + (ε : ℂ) • (1 : H →L[ℂ] H)
  have hB_re : ∀ w ∈ spectrum ℂ B, ε ≤ w.re := by
    intro w hw
    have hw_sub : w - (ε : ℂ) ∈ spectrum ℂ A := by
      intro hu
      have heq : algebraMap ℂ (H →L[ℂ] H) w - B =
          algebraMap ℂ (H →L[ℂ] H) (w - (ε : ℂ)) - A := by
        simp only [B, Algebra.algebraMap_eq_smul_one, sub_smul]
        abel
      exact hw (show IsUnit (algebraMap ℂ (H →L[ℂ] H) w - B) by rw [heq]; exact hu)
    have hge := hA_re (w - (ε : ℂ)) hw_sub
    simp only [Complex.sub_re, Complex.ofReal_re] at hge
    linarith
  intro M hM
  have hM_sq : IsClosedInvariant (B ^ 2) M := by
    refine ⟨hM.1, fun x hx => ?_⟩
    have hrel : B ^ 2 = (1 + 2 * (ε : ℂ)) • approxOp A ε + ((ε ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) :=
      shiftedSq_eq_approxOp A hε
    rw [hrel]
    exact M.add_mem (M.smul_mem _ (hM.2 x hx)) (M.smul_mem _ hx)
  have hM_B : IsClosedInvariant B M :=
    isClosedInvariant_of_sq_rightHalfPlane hε hB_re hM_sq
  have hM_A : IsClosedInvariant A M := by
    refine ⟨hM.1, fun x hx => ?_⟩
    have hAx : A x = B x - (ε : ℂ) • x := by
      simp [B]
    rw [hAx]
    exact M.sub_mem (hM_B.2 x hx) (M.smul_mem _ hx)
  exact hA_tr M hM_A

omit [CompleteSpace H] in
/-- 4. As `ε → 0⁺`, `A_ε → A²` in operator norm. -/
theorem tendsto_approxOp_sq (A : H →L[ℂ] H) :
    Tendsto (fun ε : ℝ => approxOp A ε) (𝓝[>] (0 : ℝ)) (nhds (A ^ 2)) := by
  have hcont : Tendsto (fun ε : ℝ => approxOp A ε) (nhds (0 : ℝ)) (nhds (A ^ 2)) := by
    unfold approxOp
    have h0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (nhds (0 : ℝ)) (nhds (0 : ℂ)) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
    have h1 : Tendsto (fun ε : ℝ => ((1 + 2 * (ε : ℂ))⁻¹)) (nhds (0 : ℝ)) (nhds (1 : ℂ)) := by
      have hden : Tendsto (fun ε : ℝ => (1 : ℂ) + 2 * (ε : ℂ)) (nhds (0 : ℝ)) (nhds (1 : ℂ)) := by
        simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul h0))
      simpa using hden.inv₀ one_ne_zero
    have h2 : Tendsto (fun ε : ℝ => A ^ 2 + (2 * (ε : ℂ)) • A) (nhds (0 : ℝ)) (nhds (A ^ 2)) := by
      have hlin : Tendsto (fun ε : ℝ => (2 * (ε : ℂ)) • A) (nhds (0 : ℝ)) (nhds (0 : H →L[ℂ] H)) := by
        simpa using ((tendsto_const_nhds.mul h0).smul_const A)
      simpa using tendsto_const_nhds.add hlin
    simpa using h1.smul h2
  exact hcont.mono_left nhdsWithin_le_nhds

/-- 5. Spectral mapping: if `σ(A) = {z ∈ 𝕋 | 0 ≤ Re z}`, then `σ(A²) = 𝕋`. -/
theorem spectrum_sq_eq_unitCircle {A : H →L[ℂ] H}
    (hspec : spectrum ℂ A = {z ∈ unitCircle | 0 ≤ z.re}) :
    spectrum ℂ (A ^ 2) = unitCircle := by
  have hmap : spectrum ℂ (A ^ 2) = (fun z : ℂ => z ^ 2) '' spectrum ℂ A := by
    have h := spectrum.map_polynomial_aeval A (Polynomial.X ^ 2)
    simpa using h
  rw [hmap, hspec]
  ext w
  constructor
  · rintro ⟨z, ⟨hz_circ, _⟩, rfl⟩
    simp only [mem_unitCircle, norm_pow] at hz_circ ⊢
    rw [hz_circ, one_pow]
  · intro hw
    rw [mem_unitCircle] at hw
    let θ : ℝ := Complex.arg w / 2
    let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_unitCircle]
      exact Complex.norm_exp_ofReal_mul_I θ
    · have hre : z.re = Real.cos θ := by
        simp [z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [hre]
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · have := Complex.neg_pi_lt_arg w
        dsimp [θ]; linarith
      · have := Complex.arg_le_pi w
        dsimp [θ]; linarith
    · have hz2 : z ^ 2 = Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
        dsimp [z, θ]
        rw [sq, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      dsimp only
      rw [hz2]
      have harg := Complex.norm_mul_exp_arg_mul_I w
      rw [hw] at harg
      simpa using harg

/-- 6a. `A²` lies in the norm closure of `{T | IsContraction T ∧ IsTransitive T}`. -/
theorem sq_mem_closure_transitive_contractions {A : H →L[ℂ] H}
    (hA_contr : IsContraction A) (hA_tr : IsTransitive A)
    (hA_re : ∀ z ∈ spectrum ℂ A, 0 ≤ z.re) :
    A ^ 2 ∈ closure {T : H →L[ℂ] H | IsContraction T ∧ IsTransitive T} := by
  refine mem_closure_of_tendsto (tendsto_approxOp_sq A) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact ⟨isContraction_approxOp hA_contr hε, isTransitive_approxOp hA_tr hA_re hε⟩

/-- 6b. Section 10.2 conclusion: given a transitive contraction `A` with
`σ(A) = {z ∈ 𝕋 | 0 ≤ Re z}` and the Brown–Chevreau–Pearcy theorem (contractions whose
spectrum contains `𝕋` are not transitive), the set of transitive contractions is not norm closed. -/
theorem not_isClosed_transitive_contractions {A : H →L[ℂ] H}
    (hA_contr : IsContraction A) (hA_tr : IsTransitive A)
    (hA_spec : spectrum ℂ A = {z ∈ unitCircle | 0 ≤ z.re})
    (hBCP : ∀ T : H →L[ℂ] H, IsContraction T → unitCircle ⊆ spectrum ℂ T → ¬ IsTransitive T) :
    ¬ IsClosed {T : H →L[ℂ] H | IsContraction T ∧ IsTransitive T} := by
  intro hclosed
  have hA_re : ∀ z ∈ spectrum ℂ A, 0 ≤ z.re := by
    intro z hz
    rw [hA_spec] at hz
    exact hz.2
  have hmem_cl : A ^ 2 ∈ closure {T : H →L[ℂ] H | IsContraction T ∧ IsTransitive T} :=
    sq_mem_closure_transitive_contractions hA_contr hA_tr hA_re
  have hmem : A ^ 2 ∈ {T : H →L[ℂ] H | IsContraction T ∧ IsTransitive T} := by
    rwa [hclosed.closure_eq] at hmem_cl
  have hA2_contr : IsContraction (A ^ 2) := by
    unfold IsContraction
    calc ‖A ^ 2‖ ≤ ‖A‖ ^ 2 := norm_pow_le' A (by decide)
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg A) hA_contr 2
      _ = 1 := one_pow 2
  have hA2_spec : unitCircle ⊆ spectrum ℂ (A ^ 2) := by
    rw [spectrum_sq_eq_unitCircle hA_spec]
  exact hBCP (A ^ 2) hA2_contr hA2_spec hmem.2

end NonClosedTransitive

end SpectraTransitive
