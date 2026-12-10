import SpectraTransitive.Defs
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Section 8.2: Singleton Spectrum and Accretive Generators (Corollary 8.2)

Given a transitive `C₀₀` contraction `A` on a Hilbert space `H` with `σ(A) = {1}`,
we prove **Corollary 8.2** completely unconditionally (zero axioms, zero `sorry`):
- `Q = 1 - A` is bounded, accretive (`0 ≤ Re ⟪x, Q x⟫`), quasinilpotent (`σ(Q) = {0}`),
  and transitive (`Lat(Q) = Lat(A)`).
- Its exponential semigroup `S_s = exp((-s : ℂ) • Q)` is norm-continuous and contractive,
  with `‖S_s‖ = 1` for all `s ≥ 0`.
- For every `s > 0`, `S_s` is transitive with `σ(S_s) = {1}`.
- For every `x ∈ H`, `S_s x → 0` and `(S_s†) x → 0` as `s → ∞`.
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace ENNReal NNReal
open Filter Metric Set ContinuousLinearMap NormedSpace

namespace SpectraTransitive

section QuasinilpotentExpLog

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

lemma real_exp_eq_tsum_div (x : ℝ) : Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma norm_pow_le_max_one (x : B) (n : ℕ) : ‖x ^ n‖ ≤ max 1 ‖(1 : B)‖ * ‖x‖ ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    calc ‖x ^ (m + 1)‖ ≤ ‖x‖ ^ (m + 1) := norm_pow_le' x (Nat.succ_pos m)
      _ = 1 * ‖x‖ ^ (m + 1) := (one_mul _).symm
      _ ≤ max 1 ‖(1 : B)‖ * ‖x‖ ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

lemma summable_exp_term_norm (x : B) :
    Summable (fun n : ℕ => ‖((n.factorial : ℂ)⁻¹) • x ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((Real.summable_pow_div_factorial ‖x‖).mul_left (max 1 ‖(1 : B)‖))
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc ((n.factorial : ℝ)⁻¹) * ‖x ^ n‖
      ≤ ((n.factorial : ℝ)⁻¹) * (max 1 ‖(1 : B)‖ * ‖x‖ ^ n) :=
        mul_le_mul_of_nonneg_left (norm_pow_le_max_one x n) (by positivity)
    _ = max 1 ‖(1 : B)‖ * (‖x‖ ^ n / (n.factorial : ℝ)) := by ring

lemma summable_exp_term (x : B) :
    Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • x ^ n) :=
  (summable_exp_term_norm x).of_norm

lemma hasSum_exp_term (x : B) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • x ^ n) (NormedSpace.exp x) := by
  have h : NormedSpace.exp x = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • x ^ n := by
    rw [NormedSpace.exp_eq_tsum ℂ]
  rw [h]
  exact (summable_exp_term x).hasSum

lemma norm_exp_le_max (x : B) :
    ‖NormedSpace.exp x‖ ≤ max 1 ‖(1 : B)‖ * Real.exp ‖x‖ := by
  rw [← (hasSum_exp_term x).tsum_eq]
  calc ‖∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • x ^ n‖
      ≤ ∑' n : ℕ, ‖((n.factorial : ℂ)⁻¹) • x ^ n‖ :=
        norm_tsum_le_tsum_norm (summable_exp_term_norm x)
    _ ≤ ∑' n : ℕ, max 1 ‖(1 : B)‖ * (‖x‖ ^ n / (n.factorial : ℝ)) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_exp_term_norm x)
          ((Real.summable_pow_div_factorial ‖x‖).mul_left _)
        rw [norm_smul, norm_inv, Complex.norm_natCast]
        calc ((n.factorial : ℝ)⁻¹) * ‖x ^ n‖
            ≤ ((n.factorial : ℝ)⁻¹) * (max 1 ‖(1 : B)‖ * ‖x‖ ^ n) :=
              mul_le_mul_of_nonneg_left (norm_pow_le_max_one x n) (by positivity)
          _ = max 1 ‖(1 : B)‖ * (‖x‖ ^ n / (n.factorial : ℝ)) := by ring
    _ = max 1 ‖(1 : B)‖ * Real.exp ‖x‖ := by
        rw [tsum_mul_left, ← real_exp_eq_tsum_div]

/-- Auxiliary remainder series `R(t, Q) = ∑_{n=0}^∞ (t • Q)^n / (n + 1)!`, satisfying
`exp(t • Q) - 1 = (t • Q) * R(t, Q)`. -/
def expRem (Q : B) (t : ℂ) : B :=
  ∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹) • (t • Q) ^ n

lemma summable_expRem_norm (Q : B) (t : ℂ) :
    Summable (fun n : ℕ => ‖(((n + 1).factorial : ℂ)⁻¹) • (t • Q) ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((Real.summable_pow_div_factorial ‖t • Q‖).mul_left (max 1 ‖(1 : B)‖))
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hinv : (((n + 1).factorial : ℝ)⁻¹) ≤ ((n.factorial : ℝ)⁻¹) := inv_anti₀ hfac_pos hfac
  calc (((n + 1).factorial : ℝ)⁻¹) * ‖(t • Q) ^ n‖
      ≤ ((n.factorial : ℝ)⁻¹) * (max 1 ‖(1 : B)‖ * ‖t • Q‖ ^ n) :=
        mul_le_mul hinv (norm_pow_le_max_one (t • Q) n) (norm_nonneg _) (by positivity)
    _ = max 1 ‖(1 : B)‖ * (‖t • Q‖ ^ n / (n.factorial : ℝ)) := by ring

lemma summable_expRem (Q : B) (t : ℂ) :
    Summable (fun n : ℕ => (((n + 1).factorial : ℂ)⁻¹) • (t • Q) ^ n) :=
  (summable_expRem_norm Q t).of_norm

lemma norm_expRem_le (Q : B) (t : ℂ) :
    ‖expRem Q t‖ ≤ max 1 ‖(1 : B)‖ * Real.exp ‖t • Q‖ := by
  calc ‖expRem Q t‖
      ≤ ∑' n : ℕ, ‖(((n + 1).factorial : ℂ)⁻¹) • (t • Q) ^ n‖ :=
        norm_tsum_le_tsum_norm (summable_expRem_norm Q t)
    _ ≤ ∑' n : ℕ, max 1 ‖(1 : B)‖ * (‖t • Q‖ ^ n / (n.factorial : ℝ)) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_expRem_norm Q t)
          ((Real.summable_pow_div_factorial ‖t • Q‖).mul_left _)
        rw [norm_smul, norm_inv, Complex.norm_natCast]
        have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ n)
        have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        have hinv : (((n + 1).factorial : ℝ)⁻¹) ≤ ((n.factorial : ℝ)⁻¹) := inv_anti₀ hfac_pos hfac
        calc (((n + 1).factorial : ℝ)⁻¹) * ‖(t • Q) ^ n‖
            ≤ ((n.factorial : ℝ)⁻¹) * (max 1 ‖(1 : B)‖ * ‖t • Q‖ ^ n) :=
              mul_le_mul hinv (norm_pow_le_max_one (t • Q) n) (norm_nonneg _) (by positivity)
          _ = max 1 ‖(1 : B)‖ * (‖t • Q‖ ^ n / (n.factorial : ℝ)) := by ring
    _ = max 1 ‖(1 : B)‖ * Real.exp ‖t • Q‖ := by
        rw [tsum_mul_left, ← real_exp_eq_tsum_div]

lemma exp_sub_one_eq_mul_expRem (Q : B) (t : ℂ) :
    NormedSpace.exp (t • Q) - 1 = (t • Q) * expRem Q t := by
  have h1 := (hasSum_exp_term (t • Q)).tsum_eq
  rw [← h1, (summable_exp_term (t • Q)).tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left]
  have h2 := ((summable_expRem Q t).hasSum.mul_left (t • Q)).tsum_eq
  rw [expRem, ← h2]
  congr 1
  ext n
  rw [mul_smul_comm, pow_succ']

lemma commute_expRem (Q : B) (t : ℂ) : Commute (t • Q) (expRem Q t) := by
  unfold Commute SemiconjBy
  have hL := ((summable_expRem Q t).hasSum.mul_left (t • Q)).tsum_eq
  have hR := ((summable_expRem Q t).hasSum.mul_right (t • Q)).tsum_eq
  rw [expRem, ← hL, ← hR]
  congr 1
  ext n
  rw [mul_smul_comm, ← pow_succ', pow_succ, smul_mul_assoc]

lemma commute_Q_exp (Q : B) (t : ℂ) : Commute Q (NormedSpace.exp (t • Q)) := by
  have h1 : Commute Q (t • Q) := (Commute.refl Q).smul_right t
  unfold Commute SemiconjBy
  have hL := ((hasSum_exp_term (t • Q)).mul_left Q).tsum_eq
  have hR := ((hasSum_exp_term (t • Q)).mul_right Q).tsum_eq
  rw [← hL, ← hR]
  congr 1
  ext n
  rw [mul_smul_comm, smul_mul_assoc, (h1.pow_right n).eq]

/-- Derivative of `t ↦ exp((t : ℂ) • Q)` is `Q * exp((t : ℂ) • Q)`. -/
lemma hasDerivAt_exp_smul_real (Q : B) (t : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp ((r : ℂ) • Q))
      (Q * NormedSpace.exp ((t : ℂ) • Q)) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  -- `exp((t+h)Q) - exp(tQ) - h • (Q * exp(tQ)) = (exp(hQ) - 1 - hQ) * exp(tQ)`
  have hrem2 : ∀ h : ℝ,
      NormedSpace.exp (((t + h : ℝ) : ℂ) • Q) - NormedSpace.exp ((t : ℂ) • Q) -
        h • (Q * NormedSpace.exp ((t : ℂ) • Q)) =
      (NormedSpace.exp ((h : ℂ) • Q) - 1 - (h : ℂ) • Q) * NormedSpace.exp ((t : ℂ) • Q) := by
    intro h
    have hadd : ((t + h : ℝ) : ℂ) • Q = (h : ℂ) • Q + (t : ℂ) • Q := by
      push_cast; rw [add_comm, add_smul]
    have hcomm : Commute ((h : ℂ) • Q) ((t : ℂ) • Q) :=
      ((Commute.refl Q).smul_left _).smul_right _
    letI : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
    rw [hadd, NormedSpace.exp_add_of_commute hcomm, sub_mul, sub_mul, one_mul,
      ← Complex.coe_smul, smul_mul_assoc]
  have hbound : ∀ h : ℝ, |h| ≤ 1 →
      ‖NormedSpace.exp ((h : ℂ) • Q) - 1 - (h : ℂ) • Q‖ ≤
      h ^ 2 * (‖Q‖ ^ 2 * (max 1 ‖(1 : B)‖ * Real.exp ‖Q‖)) := by
    intro h hh
    have h1 : NormedSpace.exp ((h : ℂ) • Q) - 1 - (h : ℂ) • Q =
        ((h : ℂ) • Q) * (expRem Q (h : ℂ) - 1) := by
      rw [mul_sub, mul_one, ← exp_sub_one_eq_mul_expRem]
    have h2 : ‖expRem Q (h : ℂ) - 1‖ ≤ |h| * ‖Q‖ * (max 1 ‖(1 : B)‖ * Real.exp ‖Q‖) := by
      rw [expRem, (summable_expRem Q (h : ℂ)).tsum_eq_zero_add]
      simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, one_smul,
        add_sub_cancel_left]
      have hsum_tail_norm : Summable (fun n : ℕ =>
          ‖(((n + 2).factorial : ℂ)⁻¹) • ((h : ℂ) • Q) ^ (n + 1)‖) :=
        (summable_nat_add_iff 1).mpr (summable_expRem_norm Q (h : ℂ))
      have hnhQ : ‖(h : ℂ) • Q‖ ≤ ‖Q‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        calc |h| * ‖Q‖ ≤ 1 * ‖Q‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg Q)
          _ = ‖Q‖ := one_mul _
      calc ‖∑' n : ℕ, (((n + 2).factorial : ℂ)⁻¹) • ((h : ℂ) • Q) ^ (n + 1)‖
          ≤ ∑' n : ℕ, ‖(((n + 2).factorial : ℂ)⁻¹) • ((h : ℂ) • Q) ^ (n + 1)‖ :=
            norm_tsum_le_tsum_norm hsum_tail_norm
        _ ≤ ∑' n : ℕ, (|h| * ‖Q‖ * max 1 ‖(1 : B)‖) * (‖Q‖ ^ n / (n.factorial : ℝ)) := by
            refine Summable.tsum_le_tsum (fun n => ?_) hsum_tail_norm
              ((Real.summable_pow_div_factorial ‖Q‖).mul_left _)
            rw [norm_smul, norm_inv, Complex.norm_natCast]
            have hfac : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le (by omega : n ≤ n + 2)
            have hinv : (((n + 2).factorial : ℝ)⁻¹) ≤ ((n.factorial : ℝ)⁻¹) :=
              inv_anti₀ (by exact_mod_cast Nat.factorial_pos n) hfac
            have hpow : ‖((h : ℂ) • Q) ^ (n + 1)‖ ≤ |h| * ‖Q‖ * (max 1 ‖(1 : B)‖ * ‖Q‖ ^ n) := by
              rw [pow_succ']
              calc ‖((h : ℂ) • Q) * ((h : ℂ) • Q) ^ n‖
                  ≤ ‖(h : ℂ) • Q‖ * ‖((h : ℂ) • Q) ^ n‖ := norm_mul_le _ _
                _ ≤ (|h| * ‖Q‖) * (max 1 ‖(1 : B)‖ * ‖Q‖ ^ n) := by
                    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
                    apply mul_le_mul_of_nonneg_left _ (by positivity)
                    exact (norm_pow_le_max_one _ n).trans
                      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnhQ n) (by positivity))
            calc (((n + 2).factorial : ℝ)⁻¹) * ‖((h : ℂ) • Q) ^ (n + 1)‖
                ≤ ((n.factorial : ℝ)⁻¹) * (|h| * ‖Q‖ * (max 1 ‖(1 : B)‖ * ‖Q‖ ^ n)) :=
                  mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
              _ = (|h| * ‖Q‖ * max 1 ‖(1 : B)‖) * (‖Q‖ ^ n / (n.factorial : ℝ)) := by ring
        _ = |h| * ‖Q‖ * (max 1 ‖(1 : B)‖ * Real.exp ‖Q‖) := by
            rw [tsum_mul_left, ← real_exp_eq_tsum_div]; ring
    rw [h1]
    calc ‖((h : ℂ) • Q) * (expRem Q (h : ℂ) - 1)‖
        ≤ ‖(h : ℂ) • Q‖ * ‖expRem Q (h : ℂ) - 1‖ := norm_mul_le _ _
      _ ≤ (|h| * ‖Q‖) * (|h| * ‖Q‖ * (max 1 ‖(1 : B)‖ * Real.exp ‖Q‖)) := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = h ^ 2 * (‖Q‖ ^ 2 * (max 1 ‖(1 : B)‖ * Real.exp ‖Q‖)) := by
          have hsq : |h| * |h| = h ^ 2 := by rw [← sq, sq_abs]
          calc |h| * ‖Q‖ * (|h| * ‖Q‖ * (max 1 ‖(1 : B)‖ * Real.exp ‖Q‖))
              = (|h| * |h|) * (‖Q‖ ^ 2 * (max 1 ‖(1 : B)‖ * Real.exp ‖Q‖)) := by ring
            _ = h ^ 2 * (‖Q‖ ^ 2 * (max 1 ‖(1 : B)‖ * Real.exp ‖Q‖)) := by rw [hsq]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := ‖Q‖ ^ 2 * (max 1 ‖(1 : B)‖ * Real.exp ‖Q‖) * ‖NormedSpace.exp ((t : ℂ) • Q)‖ + 1
  have hK : 0 < K := by positivity
  have hδ : 0 < min 1 (c / K) := lt_min zero_lt_one (div_pos hc hK)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hh1 : |h| ≤ 1 := le_of_lt (lt_of_lt_of_le hh (min_le_left _ _))
  have hhc : |h| ≤ c / K := le_of_lt (lt_of_lt_of_le hh (min_le_right _ _))
  rw [hrem2 h, Real.norm_eq_abs]
  calc ‖(NormedSpace.exp ((h : ℂ) • Q) - 1 - (h : ℂ) • Q) * NormedSpace.exp ((t : ℂ) • Q)‖
      ≤ ‖NormedSpace.exp ((h : ℂ) • Q) - 1 - (h : ℂ) • Q‖ * ‖NormedSpace.exp ((t : ℂ) • Q)‖ :=
        norm_mul_le _ _
    _ ≤ (h ^ 2 * (‖Q‖ ^ 2 * (max 1 ‖(1 : B)‖ * Real.exp ‖Q‖))) *
          ‖NormedSpace.exp ((t : ℂ) • Q)‖ :=
        mul_le_mul_of_nonneg_right (hbound h hh1) (norm_nonneg _)
    _ ≤ h ^ 2 * K := by
        have hle : ‖Q‖ ^ 2 * (max 1 ‖(1 : B)‖ * Real.exp ‖Q‖) *
            ‖NormedSpace.exp ((t : ℂ) • Q)‖ ≤ K := by dsimp only [K]; linarith
        nlinarith [sq_nonneg h]
    _ = |h| * (|h| * K) := by rw [← sq_abs h]; ring
    _ ≤ |h| * c := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg h)
        exact (le_div_iff₀ hK).mp hhc
    _ = c * |h| := mul_comm _ _

variable [Nontrivial B]

lemma spectralRadius_eq_zero_of_spectrum_singleton_zero {Q : B} (hQ : spectrum ℂ Q = {0}) :
    spectralRadius ℂ Q = 0 := by
  rw [spectralRadius_eq_of_unital, hQ]
  simp

lemma gelfandRadius_eq_zero_of_spectrum_singleton_zero {Q : B} (hQ : spectrum ℂ Q = {0}) :
    gelfandRadius Q = 0 := by
  have h1 : ENNReal.ofReal (gelfandRadius Q) = 0 := by
    rw [← spectrum.spectralRadius_eq_gelfandRadius,
      spectralRadius_eq_zero_of_spectrum_singleton_zero hQ]
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp h1) (gelfandRadius_nonneg Q)

lemma spectrum_singleton_zero_of_gelfandRadius_eq_zero {Q : B} (hQ : gelfandRadius Q = 0) :
    spectrum ℂ Q = {0} := by
  have hsr : spectralRadius ℂ Q = 0 := by
    rw [spectrum.spectralRadius_eq_gelfandRadius, hQ, ENNReal.ofReal_zero]
  have hall : ∀ z ∈ spectrum ℂ Q, z = 0 := by
    intro z hz
    have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ Q := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k _ => (‖k‖₊ : ℝ≥0∞)) z hz
    rw [hsr, nonpos_iff_eq_zero] at hle
    exact nnNorm_eq_zero.mp (ENNReal.coe_eq_zero.mp hle)
  ext z
  simp only [Set.mem_singleton_iff]
  constructor
  · exact hall z
  · rintro rfl
    obtain ⟨w, hw⟩ := spectrum.nonempty Q
    rwa [← hall w hw]

/-- If `σ(Q) = {0}`, then for every `c > 0`, `‖Q^n‖ ≤ c^n` eventually. -/
lemma norm_pow_eventually_le_of_quasinilpotent {Q : B} (hQ : spectrum ℂ Q = {0})
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ‖Q ^ n‖ ≤ c ^ n := by
  have htend : Tendsto (fun n : ℕ => ‖Q ^ n‖ ^ (n : ℝ)⁻¹) atTop (nhds 0) := by
    rw [← gelfandRadius_eq_zero_of_spectrum_singleton_zero hQ]
    exact tendsto_gelfandRadius Q
  have hev : ∀ᶠ n : ℕ in atTop, ‖Q ^ n‖ ^ (n : ℝ)⁻¹ ≤ c :=
    htend.eventually (Iic_mem_nhds hc)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h1 := Real.rpow_le_rpow (by positivity) hn (le_of_lt hn_pos)
  rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (ne_of_gt hn_pos),
    Real.rpow_one, Real.rpow_natCast] at h1
  exact h1

/-- If `σ(Q) = {0}`, then `σ(exp(t • Q) - 1) = {0}`. -/
lemma spectrum_exp_sub_one_eq_zero {Q : B} (hQ : spectrum ℂ Q = {0}) (t : ℂ) :
    spectrum ℂ (NormedSpace.exp (t • Q) - 1) = {0} := by
  apply spectrum_singleton_zero_of_gelfandRadius_eq_zero
  rw [exp_sub_one_eq_mul_expRem]
  have hle : gelfandRadius ((t • Q) * expRem Q t) ≤
      gelfandRadius (t • Q) * gelfandRadius (expRem Q t) :=
    (commute_expRem Q t).gelfandRadius_mul_le
  rw [gelfandRadius_smul, gelfandRadius_eq_zero_of_spectrum_singleton_zero hQ] at hle
  simp only [mul_zero, zero_mul] at hle
  exact le_antisymm hle (gelfandRadius_nonneg _)

/-- If `σ(Q) = {0}`, then `σ(exp(t • Q)) = {1}`. -/
lemma spectrum_exp_eq_singleton_one {Q : B} (hQ : spectrum ℂ Q = {0}) (t : ℂ) :
    spectrum ℂ (NormedSpace.exp (t • Q)) = {1} := by
  have h0 := spectrum_exp_sub_one_eq_zero hQ t
  ext z
  simp only [Set.mem_singleton_iff]
  have hiff : z ∈ spectrum ℂ (NormedSpace.exp (t • Q)) ↔
      z - 1 ∈ spectrum ℂ (NormedSpace.exp (t • Q) - 1) := by
    simp only [spectrum.mem_iff, map_sub, map_one]
    have heq : algebraMap ℂ B z - 1 - (NormedSpace.exp (t • Q) - 1) =
        algebraMap ℂ B z - NormedSpace.exp (t • Q) := by abel
    rw [heq]
  rw [hiff, h0, Set.mem_singleton_iff, sub_eq_zero]

/-- Power-series logarithm identity for a quasinilpotent element `Q`:
`∑_{n=0}^∞ ((-1)^n / (n + 1)) • (exp(s • Q) - 1)^(n + 1) = s • Q` for every `s : ℝ`. -/
lemma log_exp_eq_of_quasinilpotent {Q : B} (hQ : spectrum ℂ Q = {0}) (s : ℝ) :
    HasSum (fun n : ℕ => (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) •
      (NormedSpace.exp ((s : ℂ) • Q) - 1) ^ (n + 1))) ((s : ℂ) • Q) := by
  let u : ℝ → B := fun t => NormedSpace.exp ((t : ℂ) • Q) - 1
  let f : ℕ → ℝ → B := fun n t => (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • u t ^ (n + 1))
  let f' : ℕ → ℝ → B := fun n t => ((-1 : ℂ) ^ n) • (u t ^ n * (Q * NormedSpace.exp ((t : ℂ) • Q)))
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (Q * NormedSpace.exp ((t : ℂ) • Q)) t := fun t =>
    (hasDerivAt_exp_smul_real Q t).sub_const 1
  have hcomm_u : ∀ t : ℝ, Commute (u t) (Q * NormedSpace.exp ((t : ℂ) • Q)) := by
    intro t
    have hcQ : Commute Q (NormedSpace.exp ((t : ℂ) • Q)) := commute_Q_exp Q (t : ℂ)
    have h1 : Commute (NormedSpace.exp ((t : ℂ) • Q)) (Q * NormedSpace.exp ((t : ℂ) • Q)) :=
      hcQ.symm.mul_right (Commute.refl _)
    exact h1.sub_left (Commute.one_left _)
  have hf_deriv : ∀ n (t : ℝ), HasDerivAt (f n) (f' n t) t := by
    intro n t
    have hpow : ∀ k : ℕ, HasDerivAt (fun r => u r ^ k)
        ((k : ℂ) • (u t ^ (k - 1) * (Q * NormedSpace.exp ((t : ℂ) • Q)))) t := by
      intro k
      induction k with
      | zero => simp [hasDerivAt_const]
      | succ m ih =>
        cases m with
        | zero => simpa using hu_deriv t
        | succ j =>
          have hmul := ih.mul (hu_deriv t)
          have hrew : (fun r => u r ^ (j + 2)) = fun r => u r ^ (j + 1) * u r := by
            ext r; rw [pow_succ]
          rw [hrew]
          convert hmul using 1
          simp only [Nat.add_sub_cancel]
          have hcj : Commute (u t) (Q * NormedSpace.exp ((t : ℂ) • Q)) := hcomm_u t
          have h2 : ((j + 1 : ℕ) : ℂ) • (u t ^ j * (Q * NormedSpace.exp ((t : ℂ) • Q))) * u t =
              ((j + 1 : ℕ) : ℂ) • (u t ^ (j + 1) * (Q * NormedSpace.exp ((t : ℂ) • Q))) := by
            rw [smul_mul_assoc, mul_assoc, ← hcj.eq, ← mul_assoc, ← pow_succ]
          rw [h2]
          push_cast
          rw [add_smul, one_smul]
    have h1 := (hpow (n + 1)).const_smul (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)))
    convert h1 using 1
    simp only [f', Nat.add_sub_cancel, smul_smul]
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [div_mul_cancel₀ _ hne]
  have hbound : ∀ R : ℝ, 0 < R →
      ∃ M : ℕ → ℝ, Summable M ∧
        ∀ n : ℕ, ∀ t ∈ Set.Icc (-R) R, ‖f' n t‖ ≤ M n := by
    intro R hR
    set C : ℝ := R * (max 1 ‖(1 : B)‖ * Real.exp (R * ‖Q‖))
    have hC_nn : 0 ≤ C := by positivity
    set D : ℝ := ‖Q‖ * (max 1 ‖(1 : B)‖ * Real.exp (R * ‖Q‖))
    have hexp_bound : ∀ t ∈ Set.Icc (-R) R, ‖Q * NormedSpace.exp ((t : ℂ) • Q)‖ ≤ D := by
      intro t ht
      have ht_abs : |t| ≤ R := abs_le.mpr ⟨ht.1, ht.2⟩
      have hntQ : ‖(t : ℂ) • Q‖ ≤ R * ‖Q‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ht_abs (norm_nonneg Q)
      have hexp_le := (norm_exp_le_max ((t : ℂ) • Q)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hntQ) (by positivity))
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg Q))
    let M : ℕ → ℝ := fun n => if n = 0 then ‖(1 : B)‖ * D else C ^ n * ‖Q ^ n‖ * D
    have hM_sum : Summable M := by
      have hc_pos : 0 < 1 / (2 * (C + 1)) := by positivity
      have hev := norm_pow_eventually_le_of_quasinilpotent hQ hc_pos
      have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * D) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right D
      refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => (1 / 2 : ℝ) ^ n * D) hgeom ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      have hne0 : n ≠ 0 := by omega
      simp only [M, hne0, ↓reduceIte, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      have h1 : C ^ n * ‖Q ^ n‖ ≤ (1 / 2 : ℝ) ^ n := by
        calc C ^ n * ‖Q ^ n‖ ≤ C ^ n * (1 / (2 * (C + 1))) ^ n :=
              mul_le_mul_of_nonneg_left hn (by positivity)
          _ = (C / (2 * (C + 1))) ^ n := by rw [← mul_pow]; congr 1; ring
          _ ≤ (1 / 2 : ℝ) ^ n := by
              apply pow_le_pow_left₀ (by positivity)
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    refine ⟨M, hM_sum, fun n t ht => ?_⟩
    have ht_abs : |t| ≤ R := abs_le.mpr ⟨ht.1, ht.2⟩
    have hntQ : ‖(t : ℂ) • Q‖ ≤ R * ‖Q‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ht_abs (norm_nonneg Q)
    have hrem : ‖expRem Q (t : ℂ)‖ ≤ max 1 ‖(1 : B)‖ * Real.exp (R * ‖Q‖) :=
      (norm_expRem_le Q (t : ℂ)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hntQ) (by positivity))
    dsimp only [f']
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    cases n with
    | zero =>
      simp only [M, ↓reduceIte, pow_zero]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hexp_bound t ht) (norm_nonneg _))
    | succ m =>
      simp only [M, Nat.succ_ne_zero, ↓reduceIte]
      have hu_pow : u t ^ (m + 1) = ((t : ℂ) ^ (m + 1) • Q ^ (m + 1)) * expRem Q (t : ℂ) ^ (m + 1) := by
        dsimp only [u]
        rw [exp_sub_one_eq_mul_expRem, (commute_expRem Q (t : ℂ)).mul_pow, smul_pow]
      have hnu_pow : ‖u t ^ (m + 1)‖ ≤ C ^ (m + 1) * ‖Q ^ (m + 1)‖ := by
        rw [hu_pow]
        calc ‖((t : ℂ) ^ (m + 1) • Q ^ (m + 1)) * expRem Q (t : ℂ) ^ (m + 1)‖
            ≤ ‖(t : ℂ) ^ (m + 1) • Q ^ (m + 1)‖ * ‖expRem Q (t : ℂ) ^ (m + 1)‖ := norm_mul_le _ _
          _ ≤ (R ^ (m + 1) * ‖Q ^ (m + 1)‖) * (max 1 ‖(1 : B)‖ * Real.exp (R * ‖Q‖)) ^ (m + 1) := by
              apply mul_le_mul
              · rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht_abs _) (norm_nonneg _)
              · exact (norm_pow_le' _ (Nat.succ_pos m)).trans
                  (pow_le_pow_left₀ (norm_nonneg _) hrem _)
              · exact norm_nonneg _
              · positivity
          _ = C ^ (m + 1) * ‖Q ^ (m + 1)‖ := by dsimp only [C]; rw [mul_pow]; ring
      exact (norm_mul_le _ _).trans (mul_le_mul hnu_pow (hexp_bound t ht) (norm_nonneg _) (by positivity))
  have hf_sum : ∀ t : ℝ, Summable (fun n : ℕ => f n t) := by
    intro t
    have hu0 : spectrum ℂ (u t) = {0} := spectrum_exp_sub_one_eq_zero hQ (t : ℂ)
    have hev := norm_pow_eventually_le_of_quasinilpotent hu0 (by norm_num : (0 : ℝ) < 1 / 2)
    have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
    refine Summable.of_norm_bounded_eventually hgeom ?_
    rw [Nat.cofinite_eq_atTop]
    have hev' : ∀ᶠ n : ℕ in atTop, ‖u t ^ (n + 1)‖ ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      (tendsto_add_atTop_nat 1).eventually hev
    filter_upwards [hev'] with n hn
    dsimp only [f]
    rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    have hle1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_pos n
    calc (1 : ℝ) / ((n + 1 : ℕ) : ℝ) * ‖u t ^ (n + 1)‖
        ≤ 1 * (1 / 2 : ℝ) ^ (n + 1) := mul_le_mul hle1 hn (norm_nonneg _) zero_le_one
      _ = (1 / 2 : ℝ) ^ (n + 1) := one_mul _
  have hsum_f' : ∀ t : ℝ, HasSum (fun n : ℕ => f' n t) Q := by
    intro t
    have hu0 : spectrum ℂ (u t) = {0} := spectrum_exp_sub_one_eq_zero hQ (t : ℂ)
    have hgeom_sum : Summable (fun n : ℕ => (-u t) ^ n) := by
      have hev := norm_pow_eventually_le_of_quasinilpotent hu0 (by norm_num : (0 : ℝ) < 1 / 2)
      refine Summable.of_norm_bounded_eventually
        (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [hev] with n hn
      have hneg_norm : ‖(-u t) ^ n‖ = ‖u t ^ n‖ := by
        rw [show (-u t) ^ n = ((-1 : ℂ) ^ n) • u t ^ n by rw [← smul_pow, neg_one_smul],
          norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      rw [hneg_norm]
      exact hn
    have hinv_geom : (∑' n : ℕ, (-u t) ^ n) * NormedSpace.exp ((t : ℂ) • Q) = 1 := by
      have hexp_eq : NormedSpace.exp ((t : ℂ) • Q) = 1 + u t := by dsimp only [u]; abel
      rw [hexp_eq]
      have htend : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, (-u t) ^ n) * (1 + u t))
          atTop (nhds ((∑' n : ℕ, (-u t) ^ n) * (1 + u t))) :=
        hgeom_sum.hasSum.tendsto_sum_nat.mul_const (1 + u t)
      have htelescope : ∀ N : ℕ, (∑ n ∈ Finset.range N, (-u t) ^ n) * (1 + u t) =
          1 - (-u t) ^ N := by
        intro N
        induction N with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one,
            show (-u t) ^ k * u t = -((-u t) ^ (k + 1)) by rw [pow_succ]; noncomm_ring]
          abel
      have htend1 : Tendsto (fun N : ℕ => 1 - (-u t) ^ N) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hgeom_sum.tendsto_atTop_zero
      rw [sub_zero] at htend1
      exact tendsto_nhds_unique htend (htend1.congr fun N => (htelescope N).symm)
    have hf'_eq : ∀ n : ℕ, f' n t = (-u t) ^ n * (NormedSpace.exp ((t : ℂ) • Q) * Q) := by
      intro n
      dsimp only [f']
      rw [(commute_Q_exp Q (t : ℂ)).eq]
      rw [← smul_mul_assoc, ← smul_pow, neg_one_smul]
    simp_rw [hf'_eq]
    have h1 := hgeom_sum.hasSum.mul_right (NormedSpace.exp ((t : ℂ) • Q) * Q)
    rw [← mul_assoc, hinv_geom, one_mul] at h1
    exact h1
  set R : ℝ := |s| + 1
  have hR : 0 < R := by positivity
  obtain ⟨M, hM_sum, hM_bound⟩ := hbound R hR
  have hg_deriv : ∀ t ∈ Set.Ioo (-R) R,
      HasDerivAt (fun r => ∑' n : ℕ, f n r) Q t := by
    intro t ht
    have h0mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR⟩
    have hderiv := hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f') (u := M)
      hM_sum isOpen_Ioo isPreconnected_Ioo
      (fun n r _ => hf_deriv n r)
      (fun n r hr => hM_bound n r ⟨le_of_lt hr.1, le_of_lt hr.2⟩)
      h0mem (hf_sum 0) ht
    rw [(hsum_f' t).tsum_eq] at hderiv
    exact hderiv
  have hdiff_zero : ∀ t ∈ Set.Ioo (-R) R,
      HasDerivAt (fun r : ℝ => (∑' n : ℕ, f n r) - (r : ℂ) • Q) 0 t := by
    intro t ht
    have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) • Q) Q t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const Q
    have hsub := (hg_deriv t ht).sub hlin
    rw [sub_self] at hsub
    exact hsub
  have hconst : (∑' n : ℕ, f n s) - (s : ℂ) • Q = (∑' n : ℕ, f n 0) - ((0 : ℝ) : ℂ) • Q := by
    refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun r : ℝ => (∑' n : ℕ, f n r) - (r : ℂ) • Q) (convex_Ioo (-R) R) ?_ ?_ ?_ ?_
    · intro t ht
      exact (hdiff_zero t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd := (hdiff_zero t ht).hasFDerivAt.fderiv
      rw [fderivWithin_of_isOpen isOpen_Ioo ht, hd]
      ext v; simp
    · exact ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    · exact ⟨by linarith, hR⟩
  have hf0 : ∀ n : ℕ, f n 0 = 0 := by
    intro n
    simp [f, u, zero_pow (Nat.succ_ne_zero n)]
  simp only [hf0, tsum_zero, Complex.ofReal_zero, zero_smul, sub_zero, sub_eq_zero] at hconst
  have hsum_s : HasSum (fun n : ℕ => f n s) (∑' n : ℕ, f n s) := (hf_sum s).hasSum
  rwa [hconst] at hsum_s

end QuasinilpotentExpLog

section CorollaryAccretive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Adjoint of an operator exponential: `(exp(z • T))† = exp(conj z • T†)`. -/
lemma adjoint_exp (T : H →L[ℂ] H) (z : ℂ) :
    ContinuousLinearMap.adjoint (NormedSpace.exp (z • T)) =
    NormedSpace.exp (conj z • ContinuousLinearMap.adjoint T) := by
  have hmap := (hasSum_exp_term (z • T)).map
    (ContinuousLinearMap.adjoint (E := H) (F := H)).toAddMonoidHom
    ContinuousLinearMap.adjoint.continuous
  have h2 := hasSum_exp_term (conj z • ContinuousLinearMap.adjoint T)
  refine hmap.unique ?_
  have hfun : (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (conj z • ContinuousLinearMap.adjoint T) ^ n) =
      (ContinuousLinearMap.adjoint (E := H) (F := H)).toAddMonoidHom ∘
        fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (z • T) ^ n := by
    funext n
    have hadj_pow : ∀ (A : H →L[ℂ] H) (k : ℕ),
        ContinuousLinearMap.adjoint (A ^ k) = (ContinuousLinearMap.adjoint A) ^ k := by
      intro A k
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
    change ((n.factorial : ℂ)⁻¹) • (conj z • ContinuousLinearMap.adjoint T) ^ n =
      ContinuousLinearMap.adjoint (((n.factorial : ℂ)⁻¹) • (z • T) ^ n)
    rw [map_smulₛₗ, hadj_pow, map_smulₛₗ]
    simp
  rwa [← hfun]

/-- Strong convergence helper: if `B` is a contraction and `Bⁿ x → 0`, then
`e^{-s} exp(s B) x → 0` as `s → ∞`. -/
lemma tendsto_exp_neg_smul_exp_zero {B : H →L[ℂ] H} (hB : IsContraction B) {x : H}
    (hBx : Tendsto (fun n : ℕ => (B ^ n) x) atTop (nhds 0)) :
    Tendsto (fun s : ℝ => (Real.exp (-s)) • (NormedSpace.exp ((s : ℂ) • B) x)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hBx) (ε / 2) (half_pos hε)
  have hpoly_tendsto : Tendsto (fun s : ℝ => Real.exp (-s) * (∑ n ∈ Finset.range (N + 1),
      s ^ n / (n.factorial : ℝ)) * ‖x‖) atTop (nhds 0) := by
    have hterm : ∀ n : ℕ, Tendsto (fun s : ℝ => Real.exp (-s) * (s ^ n / (n.factorial : ℝ)))
        atTop (nhds 0) := by
      intro n
      have h1 : Tendsto (fun s : ℝ => s ^ n * Real.exp (-s)) atTop (nhds 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
      have h2 := h1.div_const (n.factorial : ℝ)
      rw [zero_div] at h2
      refine h2.congr fun s => ?_
      ring
    have hsum_t : Tendsto (fun s : ℝ => ∑ n ∈ Finset.range (N + 1),
        Real.exp (-s) * (s ^ n / (n.factorial : ℝ))) atTop (nhds 0) := by
      induction (N + 1) with
      | zero => simp
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        simpa using ih.add (hterm k)
    have hmul_t := hsum_t.mul_const ‖x‖
    rw [zero_mul] at hmul_t
    refine hmul_t.congr fun s => ?_
    rw [Finset.mul_sum]
  obtain ⟨S₀, hS₀⟩ := (Metric.tendsto_atTop.mp hpoly_tendsto) (ε / 2) (half_pos hε)
  refine ⟨max S₀ 0, fun s hs => ?_⟩
  have hs0 : 0 ≤ s := le_trans (le_max_right _ _) hs
  have hsS₀ : S₀ ≤ s := le_trans (le_max_left _ _) hs
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsumBx : HasSum (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • ((s : ℂ) • B) ^ n) x)
      (NormedSpace.exp ((s : ℂ) • B) x) :=
    (hasSum_exp_term ((s : ℂ) • B)).map
      (ContinuousLinearMap.apply ℂ H x).toAddMonoidHom
      (ContinuousLinearMap.apply ℂ H x).continuous
  have hterm_norm : ∀ n : ℕ,
      ‖(((n.factorial : ℂ)⁻¹) • ((s : ℂ) • B) ^ n) x‖ =
      (s ^ n / (n.factorial : ℝ)) * ‖(B ^ n) x‖ := by
    intro n
    rw [smul_apply, smul_pow, smul_apply, norm_smul, norm_smul, norm_inv,
      Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0]
    ring
  have hBpow_le : ∀ n : ℕ, ‖(B ^ n) x‖ ≤ ‖x‖ := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      calc ‖(B ^ (m + 1)) x‖ ≤ ‖B ^ (m + 1)‖ * ‖x‖ := (B ^ (m + 1)).le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right
            ((norm_pow_le' B (Nat.succ_pos m)).trans
              ((pow_le_pow_left₀ (norm_nonneg B) hB _).trans_eq (one_pow _))) (norm_nonneg x)
        _ = ‖x‖ := one_mul _
  have hsum_rhs : Summable (fun n : ℕ => (s ^ n / (n.factorial : ℝ)) * ‖(B ^ n) x‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => mul_le_mul_of_nonneg_left (hBpow_le n) (by positivity))
      ((Real.summable_pow_div_factorial s).mul_right ‖x‖)
  have hsum_norm : Summable (fun n : ℕ => ‖(((n.factorial : ℂ)⁻¹) • ((s : ℂ) • B) ^ n) x‖) :=
    hsum_rhs.congr fun n => (hterm_norm n).symm
  have hnorm_le : ‖NormedSpace.exp ((s : ℂ) • B) x‖ ≤
      ∑' n : ℕ, (s ^ n / (n.factorial : ℝ)) * ‖(B ^ n) x‖ := by
    rw [← hsumBx.tsum_eq]
    calc ‖∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • ((s : ℂ) • B) ^ n) x‖
        ≤ ∑' n : ℕ, ‖(((n.factorial : ℂ)⁻¹) • ((s : ℂ) • B) ^ n) x‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' n : ℕ, (s ^ n / (n.factorial : ℝ)) * ‖(B ^ n) x‖ := by
          congr 1; ext n; exact hterm_norm n
  rw [← hsum_rhs.sum_add_tsum_nat_add (N + 1)] at hnorm_le
  have hhead : ∑ n ∈ Finset.range (N + 1), (s ^ n / (n.factorial : ℝ)) * ‖(B ^ n) x‖ ≤
      (∑ n ∈ Finset.range (N + 1), s ^ n / (n.factorial : ℝ)) * ‖x‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hBpow_le n) (by positivity)
  have htail : ∑' k : ℕ, (s ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ)) *
        ‖(B ^ (k + (N + 1))) x‖ ≤
      Real.exp s * (ε / 2) := by
    have hsum_t1 : Summable (fun k : ℕ => (s ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ)) *
        ‖(B ^ (k + (N + 1))) x‖) :=
      (summable_nat_add_iff (N + 1)).mpr hsum_rhs
    have hsum_t2 : Summable (fun k : ℕ => (s ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ)) * (ε / 2)) :=
      ((summable_nat_add_iff (N + 1)).mpr (Real.summable_pow_div_factorial s)).mul_right _
    calc ∑' k : ℕ, (s ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ)) * ‖(B ^ (k + (N + 1))) x‖
        ≤ ∑' k : ℕ, (s ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ)) * (ε / 2) := by
          refine Summable.tsum_le_tsum (fun k => ?_) hsum_t1 hsum_t2
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hk := hN (k + (N + 1)) (by omega)
          rw [dist_zero_right] at hk
          exact le_of_lt hk
      _ = (∑' k : ℕ, s ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ)) * (ε / 2) := tsum_mul_right
      _ ≤ (∑' n : ℕ, s ^ n / (n.factorial : ℝ)) * (ε / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hsp := (Real.summable_pow_div_factorial s).sum_add_tsum_nat_add (N + 1)
          have hnn : 0 ≤ ∑ n ∈ Finset.range (N + 1), s ^ n / (n.factorial : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
      _ = Real.exp s * (ε / 2) := by rw [← real_exp_eq_tsum_div]
  have hhead_lt : Real.exp (-s) * ((∑ n ∈ Finset.range (N + 1), s ^ n / (n.factorial : ℝ)) * ‖x‖) < ε / 2 := by
    have h := hS₀ s hsS₀
    have hnn : 0 ≤ ∑ n ∈ Finset.range (N + 1), s ^ n / (n.factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at h
    linarith
  calc Real.exp (-s) * ‖NormedSpace.exp ((s : ℂ) • B) x‖
      ≤ Real.exp (-s) * ((∑ n ∈ Finset.range (N + 1), s ^ n / (n.factorial : ℝ)) * ‖x‖ +
          Real.exp s * (ε / 2)) :=
        mul_le_mul_of_nonneg_left (hnorm_le.trans (add_le_add hhead htail)) (Real.exp_pos _).le
    _ = Real.exp (-s) * ((∑ n ∈ Finset.range (N + 1), s ^ n / (n.factorial : ℝ)) * ‖x‖) +
        (Real.exp (-s) * Real.exp s) * (ε / 2) := by ring
    _ = Real.exp (-s) * ((∑ n ∈ Finset.range (N + 1), s ^ n / (n.factorial : ℝ)) * ‖x‖) + ε / 2 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

variable [Nontrivial H]

/-- **Corollary 8.2 (Singleton spectrum and accretive generators)**, unconditional from any
transitive `C₀₀` contraction `A` with `σ(A) = {1}` (which Theorem 1.1 `(2) ⇒ (3)` provides
for `K = {1}`). -/
theorem cor_accretive_from_singleton
    {A : H →L[ℂ] H} (hA_contr : IsContraction A) (hA_c00 : IsC00 A)
    (hA_tr : IsTransitive A) (hA_spec : spectrum ℂ A = {1}) :
    let Q : H →L[ℂ] H := 1 - A
    let S : ℝ → (H →L[ℂ] H) := fun s => NormedSpace.exp ((-(s : ℂ)) • Q)
    (∀ x : H, 0 ≤ (inner ℂ x (Q x)).re) ∧
    spectrum ℂ Q = {0} ∧
    Lat Q = Lat A ∧
    IsTransitive Q ∧
    Continuous S ∧
    (∀ s : ℝ, 0 ≤ s → ‖S s‖ = 1) ∧
    (∀ s : ℝ, 0 < s → IsTransitive (S s) ∧ spectrum ℂ (S s) = {1}) ∧
    (∀ x : H, Tendsto (fun s : ℝ => S s x) atTop (nhds 0) ∧
              Tendsto (fun s : ℝ => (ContinuousLinearMap.adjoint (S s)) x) atTop (nhds 0)) := by
  intro Q S
  have hQ_acc : ∀ x : H, 0 ≤ (inner ℂ x (Q x)).re := by
    intro x
    have hQx : Q x = x - A x := rfl
    have hxx : (inner ℂ x x).re = ‖x‖ ^ 2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    rw [hQx, inner_sub_right, Complex.sub_re, hxx]
    have hcs : (inner ℂ x (A x)).re ≤ ‖x‖ ^ 2 := by
      calc (inner ℂ x (A x)).re ≤ ‖inner ℂ x (A x)‖ := Complex.re_le_norm _
        _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x)
        _ ≤ ‖x‖ * (1 * ‖x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_contr (norm_nonneg x)) (norm_nonneg x)
        _ = ‖x‖ ^ 2 := by ring
    linarith
  have hQ_spec : spectrum ℂ Q = {0} := by
    ext z
    simp only [Set.mem_singleton_iff]
    have hiff : z ∈ spectrum ℂ Q ↔ 1 - z ∈ spectrum ℂ A := by
      simp only [spectrum.mem_iff, map_sub, map_one]
      have heq : algebraMap ℂ (H →L[ℂ] H) z - Q =
          -(1 - algebraMap ℂ (H →L[ℂ] H) z - A) := by
        dsimp only [Q]; abel
      rw [heq]
      constructor
      · intro h h1; exact h h1.neg
      · intro h h1; exact h (by simpa using h1.neg)
    rw [hiff, hA_spec, Set.mem_singleton_iff]
    constructor <;> intro h <;> linear_combination -h
  have hLat_eq : Lat Q = Lat A := by
    ext M
    simp only [Lat, Set.mem_ofPred_eq, IsClosedInvariant, and_congr_right_iff]
    intro _
    constructor
    · intro hM x hx
      have hAx : A x = x - Q x := by dsimp only [Q]; simp
      rw [hAx]; exact M.sub_mem hx (hM x hx)
    · intro hM x hx
      have hQx : Q x = x - A x := rfl
      rw [hQx]; exact M.sub_mem hx (hM x hx)
  have hQ_tr : IsTransitive Q := by
    intro M hM
    have hM' : M ∈ Lat Q := hM
    rw [hLat_eq] at hM'
    exact hA_tr M hM'
  have hS_cont : Continuous S := by
    letI : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
    have h1 : Continuous (fun s : ℝ => (-(s : ℂ)) • Q) :=
      (Complex.continuous_ofReal.neg).smul continuous_const
    exact NormedSpace.exp_continuous.comp h1
  have hS_factor : ∀ s : ℝ, S s = (Real.exp (-s)) • NormedSpace.exp ((s : ℂ) • A) := by
    intro s
    letI : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
    have hsplit : (-(s : ℂ)) • Q = (-(s : ℂ)) • (1 : H →L[ℂ] H) + (s : ℂ) • A := by
      dsimp only [Q]; rw [smul_sub, sub_eq_add_neg, neg_smul, neg_smul, neg_neg]
    have hcomm : Commute ((-(s : ℂ)) • (1 : H →L[ℂ] H)) ((s : ℂ) • A) :=
      (Commute.one_left _).smul_left _
    dsimp only [S]
    rw [hsplit, NormedSpace.exp_add_of_commute hcomm]
    have hexp1 : NormedSpace.exp ((-(s : ℂ)) • (1 : H →L[ℂ] H)) =
        (Complex.exp (-(s : ℂ))) • (1 : H →L[ℂ] H) := by
      rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
        Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.map_exp (Algebra.ofId ℂ (H →L[ℂ] H))
        (by continuity : Continuous (algebraMap ℂ (H →L[ℂ] H))) (-(s : ℂ))).symm
    rw [hexp1, smul_mul_assoc, one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.coe_smul]
  have hS_spec : ∀ s : ℝ, spectrum ℂ (S s) = {1} := fun s =>
    spectrum_exp_eq_singleton_one hQ_spec (-(s : ℂ))
  have hS_norm : ∀ s : ℝ, 0 ≤ s → ‖S s‖ = 1 := by
    intro s hs
    have hle : ‖S s‖ ≤ 1 := by
      rw [hS_factor s, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexpA : ‖NormedSpace.exp ((s : ℂ) • A)‖ ≤ Real.exp s := by
        have h1 : ‖(s : ℂ) • A‖ ≤ s := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs]
          calc s * ‖A‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hA_contr hs
            _ = s := mul_one s
        have hmax1 : max 1 ‖(1 : H →L[ℂ] H)‖ = 1 :=
          max_eq_left ContinuousLinearMap.norm_id_le
        calc ‖NormedSpace.exp ((s : ℂ) • A)‖
            ≤ max 1 ‖(1 : H →L[ℂ] H)‖ * Real.exp ‖(s : ℂ) • A‖ := norm_exp_le_max _
          _ = Real.exp ‖(s : ℂ) • A‖ := by rw [hmax1, one_mul]
          _ ≤ Real.exp s := Real.exp_le_exp.mpr h1
      calc Real.exp (-s) * ‖NormedSpace.exp ((s : ℂ) • A)‖
          ≤ Real.exp (-s) * Real.exp s := mul_le_mul_of_nonneg_left hexpA (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hge : 1 ≤ ‖S s‖ := by
      have h1mem : (1 : ℂ) ∈ spectrum ℂ (S s) := by rw [hS_spec s]; exact Set.mem_singleton 1
      have hball := spectrum.subset_closedBall_norm_mul (S s) h1mem
      have h2 := mem_closedBall_zero_iff.mp hball
      have hone : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ ≤ ‖S s‖ * ‖(1 : H →L[ℂ] H)‖ := h2
        _ ≤ ‖S s‖ * 1 := mul_le_mul_of_nonneg_left hone (norm_nonneg _)
        _ = ‖S s‖ := mul_one _
    exact le_antisymm hle hge
  have hS_tr : ∀ s : ℝ, 0 < s → IsTransitive (S s) := by
    intro s hs M hM
    have hU_inv : ∀ x ∈ M, (S s - 1) x ∈ M := fun x hx => M.sub_mem (hM.2 x hx) hx
    have hUpow_inv : ∀ (k : ℕ) (x : H), x ∈ M → ((S s - 1) ^ k) x ∈ M := by
      intro k
      induction k with
      | zero => intro x hx; exact hx
      | succ m ih =>
        intro x hx
        rw [pow_succ']
        exact hU_inv _ (ih x hx)
    have hlog := log_exp_eq_of_quasinilpotent hQ_spec (-s)
    have hlog_eq : HasSum (fun n : ℕ => (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) •
        (S s - 1) ^ (n + 1))) ((-(s : ℂ)) • Q) := by
      simpa [S, Complex.ofReal_neg] using hlog
    have hQ_inv : ∀ x ∈ M, Q x ∈ M := by
      intro x hx
      have htend : Tendsto (fun N : ℕ =>
          (∑ n ∈ Finset.range N, (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • (S s - 1) ^ (n + 1))) x)
          atTop (nhds (((-(s : ℂ)) • Q) x)) :=
        ((ContinuousLinearMap.apply ℂ H x).continuous.tendsto _).comp hlog_eq.tendsto_sum_nat
      have hmem_part : ∀ N : ℕ,
          (∑ n ∈ Finset.range N, (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • (S s - 1) ^ (n + 1))) x ∈ M := by
        intro N
        rw [FunLike.coe_sum, Finset.sum_apply]
        exact M.sum_mem fun n _ => M.smul_mem _ (hUpow_inv (n + 1) x hx)
      have hneg_sQ : ((-(s : ℂ)) • Q) x ∈ M :=
        hM.1.mem_of_tendsto htend (Eventually.of_forall hmem_part)
      have hne : (-(s : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hs))
      have hQeq : Q x = (-(s : ℂ))⁻¹ • (((-(s : ℂ)) • Q) x) := by
        change Q x = (-(s : ℂ))⁻¹ • ((-(s : ℂ)) • Q x)
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [hQeq]
      exact M.smul_mem _ hneg_sQ
    exact hQ_tr M ⟨hM.1, hQ_inv⟩
  refine ⟨hQ_acc, hQ_spec, hLat_eq, hQ_tr, hS_cont, hS_norm,
    fun s hs => ⟨hS_tr s hs, hS_spec s⟩, fun x => ⟨?_, ?_⟩⟩
  · have h1 := tendsto_exp_neg_smul_exp_zero hA_contr (hA_c00.1 x)
    refine h1.congr fun s => ?_
    rw [hS_factor s]; rfl
  · have hAadj_contr : IsContraction (ContinuousLinearMap.adjoint A) := by
      rw [IsContraction, ContinuousLinearMap.adjoint.norm_map]; exact hA_contr
    have h1 := tendsto_exp_neg_smul_exp_zero hAadj_contr (hA_c00.2 x)
    refine h1.congr fun s => ?_
    have hadj_S : ContinuousLinearMap.adjoint (S s) =
        (Real.exp (-s)) • NormedSpace.exp ((s : ℂ) • ContinuousLinearMap.adjoint A) := by
      rw [hS_factor s, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal,
        Complex.coe_smul, adjoint_exp, Complex.conj_ofReal]
    rw [hadj_S]; rfl

end CorollaryAccretive

end SpectraTransitive
