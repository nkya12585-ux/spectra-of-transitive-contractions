import SpectraTransitive.Defs
import SpectraTransitive.PeakInterpolation
import SpectraTransitive.FiniteExtension
import SpectraTransitive.InductiveLimit
import SpectraTransitive.MarkedSeparation
import SpectraTransitive.HilbertTransfer
import SpectraTransitive.ExternalTheorems
import SpectraTransitive.AccretiveSemigroup
import SpectraTransitive.NonClosedTransitive

/-!
# Main Theorem (Theorem 1.1) and Applications (Corollaries 8.1, 8.2, Section 10.2)

This module assembles the complete proof of the main classification theorem and all its
applications from *Spectra of Transitive Contractions and Halmos's Third Problem*:

1. `exists_transitive_C00_contraction_with_spectrum` (**Theorem 1.1 `(2) ⇒ (3)`**, 100% unconditional):
   On any separable infinite-dimensional complex Hilbert space `H`, for every nonempty compact
   connected `K ⊆ 𝔻̄` not containing `𝕋`, there exists a transitive `C₀₀` contraction `A` on `H`
   with `σ(A) = σ_e(A) = K`.
2. `thm_main` (**Theorem 1.1**, full equivalence `(1) ↔ (2) ↔ (3)`):
   Combines `(2) ⇒ (3)` with `RieszConnectedness H` and `BCPTheorem H`.
3. `cor_halmos` (**Corollary 8.1**, negative answer to Halmos's third problem):
   Applies `exists_transitive_C00_contraction_with_spectrum` to `K = [0, 1]` together with
   `FoiasPearcyTransfer H`.
4. `cor_accretive` (**Corollary 8.2**, 100% unconditional):
   Applies `exists_transitive_C00_contraction_with_spectrum` to `K = {1}` together with
   `cor_accretive_from_singleton` to produce a bounded accretive quasinilpotent transitive
   operator `Q` whose exponential semigroup `(e^{-sQ})_{s≥0}` is contractive, norm-continuous,
   transitive with spectrum `{1}` for all `s > 0`, and strongly stable together with its adjoint.
5. `cor_transitive_contractions_not_norm_closed` (**Section 10.2**):
   Applies `exists_transitive_C00_contraction_with_spectrum` to the right semicircle
   `K = {z ∈ 𝕋 | 0 ≤ Re z}` together with `not_isClosed_transitive_contractions` and
   `BCPTheorem H`.
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace BigOperators
open Filter Metric Set Polynomial ContinuousLinearMap

namespace SpectraTransitive

namespace MainConstruction

/-! ### Section 1: Small Unitary Conjugation & Nilpotent Resolvent Helpers -/

section Helpers

private lemma unitaryConj_add {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (e : E₁ ≃ₗᵢ[ℂ] E₂) (A B : E₁ →L[ℂ] E₁) :
    unitaryConj e (A + B) = unitaryConj e A + unitaryConj e B := by
  ext x; simp [unitaryConj_apply]

private lemma unitaryConj_aeval {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (e : E₁ ≃ₗᵢ[ℂ] E₂) (T : E₁ →L[ℂ] E₁) (p : Polynomial ℂ) :
    unitaryConj e (Polynomial.aeval T p) = Polynomial.aeval (unitaryConj e T) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq, unitaryConj_add]
  | monomial n c =>
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      unitaryConj_pow, unitaryConj_smul]

private lemma unitaryConj_mem_nilpBall {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (e : E₁ ≃ₗᵢ[ℂ] E₂) {T U : E₁ →L[ℂ] E₁} (hU : U ∈ nilpBall T) :
    unitaryConj e U ∈ nilpBall (unitaryConj e T) := by
  rcases hU with ⟨⟨p, rfl⟩, hnorm⟩
  refine ⟨⟨p, ?_⟩, ?_⟩
  · rw [unitaryConj_mul, unitaryConj_pow, unitaryConj_aeval]
  · rw [norm_unitaryConj]; exact hnorm

private lemma unitaryConj_symm_mem_nilpBall {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (e : E₁ ≃ₗᵢ[ℂ] E₂) {T : E₁ →L[ℂ] E₁} {U' : E₂ →L[ℂ] E₂}
    (hU' : U' ∈ nilpBall (unitaryConj e T)) :
    unitaryConj e.symm U' ∈ nilpBall T := by
  have h := unitaryConj_mem_nilpBall e.symm hU'
  rwa [unitaryConj_symm] at h

private lemma adjoint_conj_isometry {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    (e₁ : E₁ ≃ₗᵢ[ℂ] F₁) (e₂ : E₂ ≃ₗᵢ[ℂ] F₂) (J : E₁ →ₗᵢ[ℂ] E₂) (z : E₂) :
    ContinuousLinearMap.adjoint
        (e₂.toLinearIsometry.comp (J.comp e₁.symm.toLinearIsometry)).toContinuousLinearMap (e₂ z) =
      e₁ (ContinuousLinearMap.adjoint J.toContinuousLinearMap z) := by
  refine ext_inner_right ℂ (fun y => ?_)
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪e₂ z, e₂ (J.toContinuousLinearMap (e₁.symm y))⟫_ℂ =
    ⟪e₁ (ContinuousLinearMap.adjoint J.toContinuousLinearMap z), y⟫_ℂ
  rw [e₂.inner_map_map, ← ContinuousLinearMap.adjoint_inner_left J.toContinuousLinearMap]
  have h1 : ⟪e₁ (ContinuousLinearMap.adjoint J.toContinuousLinearMap z), y⟫_ℂ =
      ⟪e₁ (ContinuousLinearMap.adjoint J.toContinuousLinearMap z), e₁ (e₁.symm y)⟫_ℂ := by
    rw [e₁.apply_symm_apply]
  rw [h1, e₁.inner_map_map]

private lemma unitaryConj_split_norm_eq {E₀ E₁ F₀ F₁ : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [CompleteSpace F₀]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    (e₀ : E₀ ≃ₗᵢ[ℂ] F₀) (e₁ : E₁ ≃ₗᵢ[ℂ] F₁)
    (Jm Jp : E₀ →ₗᵢ[ℂ] E₁) (U_minus U_plus : F₀ →L[ℂ] F₀) (U : E₁ →L[ℂ] E₁) :
    ‖unitaryConj e₁ U -
      ((e₁.toLinearIsometry.comp (Jm.comp e₀.symm.toLinearIsometry)).toContinuousLinearMap.comp
          (U_minus.comp (ContinuousLinearMap.adjoint
            (e₁.toLinearIsometry.comp (Jm.comp e₀.symm.toLinearIsometry)).toContinuousLinearMap)) +
       (e₁.toLinearIsometry.comp (Jp.comp e₀.symm.toLinearIsometry)).toContinuousLinearMap.comp
          (U_plus.comp (ContinuousLinearMap.adjoint
            (e₁.toLinearIsometry.comp (Jp.comp e₀.symm.toLinearIsometry)).toContinuousLinearMap)))‖ =
    ‖U - (Jm.toContinuousLinearMap.comp
            ((unitaryConj e₀.symm U_minus).comp (ContinuousLinearMap.adjoint Jm.toContinuousLinearMap)) +
          Jp.toContinuousLinearMap.comp
            ((unitaryConj e₀.symm U_plus).comp (ContinuousLinearMap.adjoint Jp.toContinuousLinearMap)))‖ := by
  have hblock :
      (e₁.toLinearIsometry.comp (Jm.comp e₀.symm.toLinearIsometry)).toContinuousLinearMap.comp
          (U_minus.comp (ContinuousLinearMap.adjoint
            (e₁.toLinearIsometry.comp (Jm.comp e₀.symm.toLinearIsometry)).toContinuousLinearMap)) +
       (e₁.toLinearIsometry.comp (Jp.comp e₀.symm.toLinearIsometry)).toContinuousLinearMap.comp
          (U_plus.comp (ContinuousLinearMap.adjoint
            (e₁.toLinearIsometry.comp (Jp.comp e₀.symm.toLinearIsometry)).toContinuousLinearMap)) =
      unitaryConj e₁
        (Jm.toContinuousLinearMap.comp
            ((unitaryConj e₀.symm U_minus).comp (ContinuousLinearMap.adjoint Jm.toContinuousLinearMap)) +
         Jp.toContinuousLinearMap.comp
            ((unitaryConj e₀.symm U_plus).comp (ContinuousLinearMap.adjoint Jp.toContinuousLinearMap))) := by
    apply ContinuousLinearMap.ext
    intro z
    set z₀ := e₁.symm z
    have hz : e₁ z₀ = z := e₁.apply_symm_apply z
    rw [← hz]
    simp only [add_apply, ContinuousLinearMap.comp_apply, unitaryConj_apply, e₁.symm_apply_apply]
    rw [adjoint_conj_isometry e₀ e₁ Jm z₀, adjoint_conj_isometry e₀ e₁ Jp z₀, map_add]
    rfl
  rw [hblock, ← unitaryConj_sub, norm_unitaryConj]

private lemma adjoint_pow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (k : ℕ) :
    (ContinuousLinearMap.adjoint T) ^ k = ContinuousLinearMap.adjoint (T ^ k) := by
  induction k with
  | zero =>
    ext x
    refine ext_inner_right ℂ (fun y => ?_)
    rw [pow_zero, pow_zero, ContinuousLinearMap.adjoint_inner_left]
    rfl
  | succ k ih =>
    rw [pow_succ', pow_succ, ih]
    exact (ContinuousLinearMap.adjoint_comp (T ^ k) T).symm

private lemma piBlockDiag_sub_clm {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (S T : M →L[ℂ] M) (D : ℕ) :
    piBlockDiag S D - piBlockDiag T D = piBlockDiag (S - T) D := by
  ext v j; simp

/-- Explicit nilpotent resolvent inverse for `w • 1 - t` when `t ^ d = 0`, `‖t‖ ≤ 2`,
and `‖w‖⁻¹ ≤ K`. -/
private lemma nilpotent_resolvent_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {t : E →L[ℂ] E} {d : ℕ} (htd : t ^ d = 0) (ht : ‖t‖ ≤ 2)
    {w : ℂ} (hw : w ≠ 0) {K : ℝ} (hK : ‖w‖⁻¹ ≤ K) :
    let Q : E →L[ℂ] E := ∑ k ∈ Finset.range d, (w⁻¹ ^ (k + 1)) • (t ^ k)
    (w • (1 : E →L[ℂ] E) - t) * Q = 1 ∧
    Q * (w • (1 : E →L[ℂ] E) - t) = 1 ∧
    ‖Q‖ ≤ ∑ k ∈ Finset.range d, K ^ (k + 1) * (2 : ℝ) ^ k := by
  intro Q
  have hmul_left : (w • (1 : E →L[ℂ] E) - t) * Q = 1 := by
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∑ k ∈ Finset.range d, (w • (1 : E →L[ℂ] E)) * ((w⁻¹ ^ (k + 1)) • (t ^ k)) =
        ∑ k ∈ Finset.range d, (w⁻¹ ^ k) • (t ^ k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_mul_assoc, one_mul, smul_smul, pow_succ', ← mul_assoc,
        mul_inv_cancel₀ hw, one_mul]
    have h2 : ∑ k ∈ Finset.range d, t * ((w⁻¹ ^ (k + 1)) • (t ^ k)) =
        ∑ k ∈ Finset.range d, (w⁻¹ ^ (k + 1)) • (t ^ (k + 1)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_smul_comm, ← pow_succ']
    rw [h1, h2, ← Finset.sum_sub_distrib]
    have htel := Finset.sum_range_sub' (fun k => (w⁻¹ ^ k) • (t ^ k)) d
    rw [htel, pow_zero, pow_zero, one_smul, htd, smul_zero, sub_zero]
  have hcomm : Commute (w • (1 : E →L[ℂ] E) - t) Q := by
    dsimp [Q]
    refine Commute.sum_right _ _ _ (fun k _ => ?_)
    refine Commute.smul_right ?_ _
    exact (Commute.one_left _).smul_left w |>.sub_left (Commute.pow_right (Commute.refl t) k)
  refine ⟨hmul_left, by rw [← hcomm.eq, hmul_left], ?_⟩
  calc ‖Q‖ ≤ ∑ k ∈ Finset.range d, ‖(w⁻¹ ^ (k + 1)) • (t ^ k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range d, K ^ (k + 1) * (2 : ℝ) ^ k := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_smul, norm_pow, norm_inv]
        have htk : ‖t ^ k‖ ≤ (2 : ℝ) ^ k := by
          cases k with
          | zero =>
            rw [pow_zero, pow_zero]
            exact ContinuousLinearMap.norm_id_le
          | succ n =>
            calc ‖t ^ (n + 1)‖ ≤ ‖t‖ ^ (n + 1) := norm_pow_le' t (Nat.succ_pos n)
              _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg t) ht _
        have hK0 : 0 ≤ K := (inv_nonneg.mpr (norm_nonneg w)).trans hK
        have hpow : (‖w‖⁻¹) ^ (k + 1) ≤ K ^ (k + 1) :=
          pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg w)) hK _
        exact mul_le_mul hpow htk (norm_nonneg _) (pow_nonneg hK0 _)

end Helpers

/-! ### Section 2: Recursive Tower Construction -/

section Tower

variable {K : Set ℂ}

/-- Data recorded at stage `m` of the prescribed-spectrum inductive construction. -/
structure StageData (G : GeometryData K) (m : ℕ) where
  E : Type
  [instNormed : NormedAddCommGroup E]
  [instInner : InnerProductSpace ℂ E]
  [instFinDim : FiniteDimensional ℂ E]
  [instNontrivial : Nontrivial E]
  t : E →L[ℂ] E
  t_cyc : IsCyclicNilpotent t
  A_norm : ‖G.a m • (1 : E →L[ℂ] E) + t‖ < 1
  μ : ℝ
  μ_pos : 0 < μ
  μ_min : ℝ
  μ_min_pos : 0 < μ_min
  μ_min_le_one : μ_min ≤ 1
  δ : ℝ
  δ_pos : 0 < δ
  D_q : ℕ
  M_q : ℝ
  M_q_nonneg : 0 ≤ M_q
  q : (E →L[ℂ] E) → Polynomial ℂ
  q_spec : ∀ U ∈ nilpBall t,
    (q U).natDegree ≤ D_q ∧
    (∀ j, ‖(q U).coeff j‖ ≤ M_q) ∧
    Polynomial.aeval (G.a m • (1 : E →L[ℂ] E) + t) (q U) = U ∧
    (∀ z ∈ G.L m, ‖(q U).eval z‖ ≤ 1 / 4)
  Q_ret : Set (Polynomial ℂ)
  D_ret : ℕ
  M_ret : ℝ
  M_ret_nonneg : 0 ≤ M_ret
  Q_ret_deg : ∀ p ∈ Q_ret, p.natDegree ≤ D_ret
  Q_ret_coeff : ∀ p ∈ Q_ret, ∀ j, ‖p.coeff j‖ ≤ M_ret
  Q_ret_sup : ∀ p ∈ Q_ret, ∀ z ∈ G.L m, ‖p.eval z‖ ≤ 1 / 4
  q_mem_Q_ret : ∀ U ∈ nilpBall t, q U ∈ Q_ret

attribute [instance] StageData.instNormed StageData.instInner
  StageData.instFinDim StageData.instNontrivial

/-- Stage `0`: `E_0 = ℂ`, `t_0 = 0`, `A_0 = a_0 I`, `δ_0 = 1`, `μ_min = 1`. -/
def stageZero (G : GeometryData K) : StageData G 0 where
  E := ℂ
  t := 0
  t_cyc := ⟨⟨1, by simp⟩, ⟨1, by
    rw [eq_top_iff]
    intro z _
    have h1 : (1 : ℂ) ∈ Submodule.span ℂ (Set.range (fun k : ℕ => ((0 : ℂ →L[ℂ] ℂ) ^ k) (1 : ℂ))) :=
      Submodule.subset_span ⟨0, by simp⟩
    simpa using Submodule.smul_mem _ z h1⟩⟩
  A_norm := by
    rw [add_zero, norm_smul]
    have ha : ‖G.a 0‖ < 1 := mem_unitDisc.mp (G.a_mem_disc 0)
    calc ‖G.a 0‖ * ‖(1 : ℂ →L[ℂ] ℂ)‖ ≤ ‖G.a 0‖ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ = ‖G.a 0‖ := mul_one _
      _ < 1 := ha
  μ := 1
  μ_pos := zero_lt_one
  μ_min := 1
  μ_min_pos := zero_lt_one
  μ_min_le_one := le_rfl
  δ := 1
  δ_pos := zero_lt_one
  D_q := 0
  M_q := 0
  M_q_nonneg := le_rfl
  q := fun _ => 0
  q_spec := fun U hU => by
    rcases hU with ⟨⟨p, rfl⟩, _⟩
    refine ⟨by simp, by simp, by simp, fun _ _ => by norm_num⟩
  Q_ret := {0}
  D_ret := 0
  M_ret := 0
  M_ret_nonneg := le_rfl
  Q_ret_deg := fun p hp => by rw [Set.mem_singleton_iff.mp hp]; simp
  Q_ret_coeff := fun p hp j => by rw [Set.mem_singleton_iff.mp hp]; simp
  Q_ret_sup := fun p hp _ _ => by rw [Set.mem_singleton_iff.mp hp]; norm_num
  q_mem_Q_ret := fun _ _ => Set.mem_singleton 0

/-- Uniform polynomial Lipschitz constant `C_m ≥ 1` for the stage-`m` retained family `q`. -/
def C_const {G : GeometryData K} {m : ℕ} (st : StageData G m) : ℝ :=
  max 1 (((st.D_q + 1 : ℕ) : ℝ) * (st.D_q : ℝ) * st.M_q)

lemma C_const_ge_one {G : GeometryData K} {m : ℕ} (st : StageData G m) :
    1 ≤ C_const st :=
  le_max_left _ _

lemma polyLipConst_q_le {G : GeometryData K} {m : ℕ} (st : StageData G m)
    {U : st.E →L[ℂ] st.E} (hU : U ∈ nilpBall st.t) :
    polyLipConst 1 (st.q U) ≤ C_const st := by
  have h1 := polyLipConst_le_of_deg_coeff le_rfl st.M_q_nonneg (st.q_spec U hU).1 (st.q_spec U hU).2.1
  simp only [one_pow, mul_one] at h1
  exact h1.trans (le_max_right _ _)

/-- Explicit resolvent norm bound `B_m ≥ 2^{m+1}` for `(zI - A_m)⁻¹` when `dist(z, K) ≥ 2^{-m}`. -/
def B_const {G : GeometryData K} (m : ℕ) (st : StageData G m) : ℝ :=
  max ((2 : ℝ) ^ (m + 1))
    (∑ k ∈ Finset.range (Module.finrank ℂ st.E), ((2 : ℝ) ^ (m + 1)) ^ (k + 1) * (2 : ℝ) ^ k)

lemma B_const_ge_pow {G : GeometryData K} (m : ℕ) (st : StageData G m) :
    (2 : ℝ) ^ (m + 1) ≤ B_const m st :=
  le_max_left _ _

lemma B_const_ge_sum {G : GeometryData K} (m : ℕ) (st : StageData G m) :
    (∑ k ∈ Finset.range (Module.finrank ℂ st.E), ((2 : ℝ) ^ (m + 1)) ^ (k + 1) * (2 : ℝ) ^ k) ≤
      B_const m st :=
  le_max_right _ _

lemma B_const_pos {G : GeometryData K} (m : ℕ) (st : StageData G m) :
    0 < B_const m st :=
  lt_of_lt_of_le (by positivity) (B_const_ge_pow m st)

/-- Existence of a power `k_m ≥ max 1 m` with `‖A_m^{k_m}‖ ≤ 2^{-m-1}` (since `‖A_m‖ < 1`). -/
private lemma exists_k_exp (G : GeometryData K) (m : ℕ) (st : StageData G m) :
    ∃ k : ℕ, max 1 m ≤ k ∧
      ‖(G.a m • (1 : st.E →L[ℂ] st.E) + st.t) ^ k‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := by
  set A := G.a m • (1 : st.E →L[ℂ] st.E) + st.t
  have htend : Tendsto (fun k : ℕ => ‖A‖ ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) st.A_norm
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ) - 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 _ hpos)
  refine ⟨max N (max 1 m), le_max_right _ _, ?_⟩
  have hk_pos : 0 < max N (max 1 m) := lt_of_lt_of_le zero_lt_one ((le_max_left 1 m).trans (le_max_right N _))
  calc ‖A ^ max N (max 1 m)‖ ≤ ‖A‖ ^ max N (max 1 m) := norm_pow_le' A hk_pos
    _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := (hN _ (le_max_left N _)).le

/-- Chosen power `k_m ≥ max 1 m` with `‖A_m^{k_m}‖ ≤ 2^{-m-1}`. -/
def k_exp (G : GeometryData K) (m : ℕ) (st : StageData G m) : ℕ :=
  Classical.choose (exists_k_exp G m st)

lemma k_exp_ge_one (G : GeometryData K) (m : ℕ) (st : StageData G m) :
    1 ≤ k_exp G m st :=
  (le_max_left 1 m).trans (Classical.choose_spec (exists_k_exp G m st)).1

lemma k_exp_ge_m (G : GeometryData K) (m : ℕ) (st : StageData G m) :
    m ≤ k_exp G m st :=
  (le_max_right 1 m).trans (Classical.choose_spec (exists_k_exp G m st)).1

lemma norm_pow_k_exp_le (G : GeometryData K) (m : ℕ) (st : StageData G m) :
    ‖(G.a m • (1 : st.E →L[ℂ] st.E) + st.t) ^ k_exp G m st‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) :=
  (Classical.choose_spec (exists_k_exp G m st)).2

/-- Splitting budget `γ_{m+1} = 2^{-m-3} μ_min(m)` (Eq. (6.1)). -/
def γ_next {G : GeometryData K} (m : ℕ) (st : StageData G m) : ℝ :=
  (2 : ℝ) ^ (-(m : ℤ) - 3) * st.μ_min

lemma γ_next_pos {G : GeometryData K} (m : ℕ) (st : StageData G m) :
    0 < γ_next m st := by
  unfold γ_next
  have := st.μ_min_pos
  positivity

lemma γ_next_le_one {G : GeometryData K} (m : ℕ) (st : StageData G m) :
    γ_next m st ≤ 1 := by
  unfold γ_next
  have hpow : (2 : ℝ) ^ (-(m : ℤ) - 3) ≤ 1 := by
    calc (2 : ℝ) ^ (-(m : ℤ) - 3) ≤ (2 : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 := by norm_num
  calc (2 : ℝ) ^ (-(m : ℤ) - 3) * st.μ_min
      ≤ 1 * 1 := mul_le_mul hpow st.μ_min_le_one st.μ_min_pos.le zero_le_one
    _ = 1 := one_mul 1

/-- Perturbation budget `δ_{m+1}` (Eq. (6.2)). -/
def δ_next (G : GeometryData K) (m : ℕ) (st : StageData G m) : ℝ :=
  min (st.δ / 2)
    (min (γ_next m st / (2 * C_const st))
      (min (1 / (4 * B_const m st))
        ((2 : ℝ) ^ (-(m : ℤ) - 2) / (k_exp G m st : ℝ))))

lemma δ_next_pos (G : GeometryData K) (m : ℕ) (st : StageData G m) :
    0 < δ_next G m st := by
  unfold δ_next
  have h1 : 0 < st.δ / 2 := half_pos st.δ_pos
  have h2 : 0 < γ_next m st / (2 * C_const st) :=
    div_pos (γ_next_pos m st) (by linarith [C_const_ge_one st])
  have h3 : 0 < 1 / (4 * B_const m st) :=
    div_pos zero_lt_one (by linarith [B_const_pos m st])
  have hk : 0 < k_exp G m st := k_exp_ge_one G m st
  have h4 : 0 < (2 : ℝ) ^ (-(m : ℤ) - 2) / (k_exp G m st : ℝ) := by positivity
  exact lt_min h1 (lt_min h2 (lt_min h3 h4))

/-- One transition step from stage `m` to stage `m + 1`. -/
structure StepData (G : GeometryData K) (m : ℕ) (st : StageData G m) where
  P : Set ℂ
  qZ : ℕ
  Z : Fin qZ → ℂ
  P_comp : IsCompact P
  P_conn : IsConnected P
  P_disc : P ⊆ unitDisc
  a_mem_P : G.a m ∈ P
  a_next_mem_P : G.a (m + 1) ∈ P
  Z_mem_P : ∀ j : Fin qZ, Z j ∈ P
  Z_net : ∀ z ∈ K, ∃ j : Fin qZ, ‖z - Z j‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 3)
  Q_P : ∀ p ∈ st.Q_ret, ∀ z ∈ P, ‖p.eval z‖ ≤ 1
  P_to_K : ∀ z ∈ P, ∃ w ∈ K, ‖z - w‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 3)
  res : ExtensionStepResult (G.a m) (G.a (m + 1)) st.t P Z (γ_next m st) (δ_next G m st)
  D_q_next : ℕ
  M_q_next : ℝ
  M_q_next_nonneg : 0 ≤ M_q_next
  q_next : (res.E_next →L[ℂ] res.E_next) → Polynomial ℂ
  q_next_spec : ∀ U ∈ nilpBall res.t_next,
    (q_next U).natDegree ≤ D_q_next ∧
    (∀ j, ‖(q_next U).coeff j‖ ≤ M_q_next) ∧
    Polynomial.aeval (G.a (m + 1) • (1 : res.E_next →L[ℂ] res.E_next) + res.t_next) (q_next U) = U ∧
    (∀ z ∈ G.L (m + 1), ‖(q_next U).eval z‖ ≤ 1 / 4)

/-- Existence of `StepData G m st` from Proposition 5.1 (`prop_extension_step`) and
Lemma 4.1 (`polynomial_interpolation`). -/
private lemma exists_stepData (hKcomp : IsCompact K) (G : GeometryData K)
    (m : ℕ) (st : StageData G m) : Nonempty (StepData G m st) := by
  obtain ⟨P, qZ, Z, hPcomp, hPconn, hPdisc, hamP, ham1P, hZP, hZnet, hQP, hPtoK, _, ⟨res⟩⟩ :=
    prop_extension_step hKcomp G m st.t_cyc st.A_norm
      st.M_ret_nonneg st.Q_ret_deg st.Q_ret_coeff st.Q_ret_sup
      (γ_next_pos m st) (δ_next_pos G m st)
  have : FiniteDimensional ℂ res.E_next := res.E_next_finiteDimensional
  obtain ⟨Dq, Mq, qf, hMq, hqf⟩ :=
    polynomial_interpolation res.t_next res.t_next_cyclic.1
      (G.L_compact (m + 1)) (G.a_mem_L (m + 1)) (G.b_path (m + 1)) (G.peak (m + 1))
      (c := G.a (m + 1)) (by norm_num : (0 : ℝ) < 1 / 4)
  exact ⟨{
    P := P
    qZ := qZ
    Z := Z
    P_comp := hPcomp
    P_conn := hPconn
    P_disc := hPdisc
    a_mem_P := hamP
    a_next_mem_P := ham1P
    Z_mem_P := hZP
    Z_net := hZnet
    Q_P := hQP
    P_to_K := hPtoK
    res := res
    D_q_next := Dq
    M_q_next := Mq
    M_q_next_nonneg := hMq
    q_next := qf
    q_next_spec := fun U hU => by
      obtain ⟨hdeg, hcoeff, haeval, _, hsup⟩ := hqf U hU
      exact ⟨hdeg, hcoeff, haeval, hsup⟩
  }⟩

/-- Choose `StepData G m st` via `Classical.choice`. -/
def buildStep (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) (st : StageData G m) :
    StepData G m st :=
  Classical.choice (exists_stepData hKcomp G m st)

/-- Advance `StepData` into the next `StageData`, keeping `E` definitionally `res.E_next`. -/
abbrev StepData.toStageData {G : GeometryData K} {m : ℕ} {st : StageData G m}
    (step : StepData G m st) : StageData G (m + 1) where
  E := step.res.E_next
  instFinDim := step.res.E_next_finiteDimensional
  instNontrivial := step.res.E_next_nontrivial
  t := step.res.t_next
  t_cyc := step.res.t_next_cyclic
  A_norm := step.res.A_next_norm_lt_one
  μ := step.res.μ_next
  μ_pos := step.res.hμ_pos
  μ_min := min st.μ_min step.res.μ_next
  μ_min_pos := lt_min st.μ_min_pos step.res.hμ_pos
  μ_min_le_one := (min_le_left _ _).trans st.μ_min_le_one
  δ := δ_next G m st
  δ_pos := δ_next_pos G m st
  D_q := step.D_q_next
  M_q := step.M_q_next
  M_q_nonneg := step.M_q_next_nonneg
  q := step.q_next
  q_spec := step.q_next_spec
  Q_ret := st.Q_ret ∪ (step.q_next '' nilpBall step.res.t_next)
  D_ret := max st.D_ret step.D_q_next
  M_ret := max st.M_ret step.M_q_next
  M_ret_nonneg := le_trans st.M_ret_nonneg (le_max_left _ _)
  Q_ret_deg := fun p hp => by
    rcases hp with hp | ⟨U, hU, rfl⟩
    · exact (st.Q_ret_deg p hp).trans (le_max_left _ _)
    · exact (step.q_next_spec U hU).1.trans (le_max_right _ _)
  Q_ret_coeff := fun p hp j => by
    rcases hp with hp | ⟨U, hU, rfl⟩
    · exact (st.Q_ret_coeff p hp j).trans (le_max_left _ _)
    · exact (step.q_next_spec U hU).2.1 j |>.trans (le_max_right _ _)
  Q_ret_sup := fun p hp z hz => by
    rcases hp with hp | ⟨U, hU, rfl⟩
    · exact st.Q_ret_sup p hp z (G.L_antitone m hz)
    · exact (step.q_next_spec U hU).2.2.2 z hz
  q_mem_Q_ret := fun U hU => Set.mem_union_right _ ⟨U, hU, rfl⟩

/-- The recursive tower of stages `tower hKcomp G m`. -/
def tower (hKcomp : IsCompact K) (G : GeometryData K) : ∀ m : ℕ, StageData G m
  | 0 => stageZero G
  | m + 1 => (buildStep hKcomp G m (tower hKcomp G m)).toStageData

/-- Transition step from stage `m` to stage `m + 1`. -/
abbrev stepAt (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    StepData G m (tower hKcomp G m) :=
  buildStep hKcomp G m (tower hKcomp G m)

/-- Finite-dimensional Hilbert space at stage `m`. -/
abbrev E_space (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) : Type :=
  (tower hKcomp G m).E

instance instCompleteE (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    CompleteSpace (E_space hKcomp G m) :=
  FiniteDimensional.completeSpace ℂ (E_space hKcomp G m)

/-- Cyclic nilpotent `t_m` on `E_m`. -/
abbrev t_op (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    E_space hKcomp G m →L[ℂ] E_space hKcomp G m :=
  (tower hKcomp G m).t

/-- Stage strict contraction `A_m = a_m I + t_m` on `E_m`. -/
abbrev A_op (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    E_space hKcomp G m →L[ℂ] E_space hKcomp G m :=
  G.a m • (1 : E_space hKcomp G m →L[ℂ] E_space hKcomp G m) + t_op hKcomp G m

/-- Canonical isometric embedding `ι_m : E_m →ₗᵢ[ℂ] E_{m+1}`. -/
def ι_map (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    E_space hKcomp G m →ₗᵢ[ℂ] E_space hKcomp G (m + 1) :=
  (stepAt hKcomp G m).res.ι

/-- Inductive-limit Hilbert space `H_lim`. -/
abbrev H_lim (hKcomp : IsCompact K) (G : GeometryData K) : Type :=
  InductiveHilbert (E_space hKcomp G) (ι_map hKcomp G)

/-! ### Section 3: Basic Monotonicity & Dimension Growth -/

lemma finrank_succ_ge (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    Module.finrank ℂ (E_space hKcomp G m) + 1 ≤ Module.finrank ℂ (E_space hKcomp G (m + 1)) := by
  have hD : 3 ≤ (stepAt hKcomp G m).res.D := (stepAt hKcomp G m).res.hD
  have hE1 : Module.finrank ℂ (E_space hKcomp G (m + 1)) =
      (stepAt hKcomp G m).res.D * Module.finrank ℂ (stepAt hKcomp G m).res.M := by
    change Module.finrank ℂ (PiLp 2 (fun _ : Fin (stepAt hKcomp G m).res.D =>
      (stepAt hKcomp G m).res.M)) = _
    rw [(WithLp.linearEquiv 2 ℂ _).finrank_eq, Module.finrank_pi_fintype]
    simp [Finset.sum_const, smul_eq_mul]
  have hM : Module.finrank ℂ (stepAt hKcomp G m).res.M =
      Module.finrank ℂ (E_space hKcomp G m) +
      Module.finrank ℂ (stepAt hKcomp G m).res.F := by
    change Module.finrank ℂ (WithLp 2 (E_space hKcomp G m × (stepAt hKcomp G m).res.F)) = _
    rw [(WithLp.linearEquiv 2 ℂ _).finrank_eq, Module.finrank_prod]
  have hd : 1 ≤ Module.finrank ℂ (E_space hKcomp G m) := Module.finrank_pos
  rw [hE1, hM]
  nlinarith

lemma finrank_ge_succ (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    m + 1 ≤ Module.finrank ℂ (E_space hKcomp G m) := by
  induction m with
  | zero =>
    change 1 ≤ Module.finrank ℂ ℂ
    simp
  | succ m ih =>
    have := finrank_succ_ge hKcomp G m
    omega

lemma H_lim_not_finiteDimensional (hKcomp : IsCompact K) (G : GeometryData K) :
    ¬ FiniteDimensional ℂ (H_lim hKcomp G) :=
  InductiveHilbert.not_finiteDimensional (E_space hKcomp G) (ι_map hKcomp G)
    (fun N => ⟨N, by have := finrank_ge_succ hKcomp G N; omega⟩)

lemma μ_min_le_μ (hKcomp : IsCompact K) (G : GeometryData K) {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) :
    (tower hKcomp G m).μ_min ≤ (tower hKcomp G n).μ := by
  induction m, hnm using Nat.le_induction with
  | base =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact min_le_right _ _
  | succ m _ ih =>
    exact (min_le_left _ _).trans ih

lemma Q_ret_mono (hKcomp : IsCompact K) (G : GeometryData K) {m j : ℕ} (hmj : m ≤ j) :
    (tower hKcomp G m).Q_ret ⊆ (tower hKcomp G j).Q_ret := by
  induction j, hmj using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j _ ih => exact ih.trans Set.subset_union_left

lemma δ_half (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    (tower hKcomp G (m + 1)).δ ≤ (tower hKcomp G m).δ / 2 :=
  min_le_left _ _

/-! ### Section 4: Compatible Approximants `R_m` and Norm Limit `A_lim` -/

/-- Finite-stage restriction of `R_m` on `E_j` (`j ≥ m`):
`Rfin m m = A_m` and `Rfin m (j + 1) = (Rfin m j ⊕ DF_j)^{⊕ D_j}`. -/
def Rfin (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    ∀ {j : ℕ}, m ≤ j → (E_space hKcomp G j →L[ℂ] E_space hKcomp G j) :=
  fun {j} h =>
    Nat.leRec (n := m) (m := j)
      (motive := fun k _ => E_space hKcomp G k →L[ℂ] E_space hKcomp G k)
      (A_op hKcomp G m)
      (fun {k} _ X => piBlockDiag (prodDiagCLM X (stepAt hKcomp G k).res.DF) (stepAt hKcomp G k).res.D)
      h

@[simp] lemma Rfin_self (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    Rfin hKcomp G m (le_refl m) = A_op hKcomp G m :=
  Nat.leRec_self _ _

lemma Rfin_succ (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) {j : ℕ} (h : m ≤ j) :
    Rfin hKcomp G m (Nat.le_succ_of_le h) =
      piBlockDiag (prodDiagCLM (Rfin hKcomp G m h) (stepAt hKcomp G j).res.DF)
        (stepAt hKcomp G j).res.D :=
  Nat.leRec_succ _ _ h

lemma Rfin_compat (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    ∀ j (hj : m ≤ j) (x : E_space hKcomp G j),
      Rfin hKcomp G m (Nat.le_succ_of_le hj) (ι_map hKcomp G j x) =
        ι_map hKcomp G j (Rfin hKcomp G m hj x) := by
  intro j hj x
  rw [Rfin_succ]
  exact (stepAt hKcomp G j).res.ι_intertwine (Rfin hKcomp G m hj) x

lemma Rfin_adjoint_compat (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    ∀ j (hj : m ≤ j) (x : E_space hKcomp G j),
      (ContinuousLinearMap.adjoint (Rfin hKcomp G m (Nat.le_succ_of_le hj)))
          (ι_map hKcomp G j x) =
        ι_map hKcomp G j ((ContinuousLinearMap.adjoint (Rfin hKcomp G m hj)) x) := by
  intro j hj x
  rw [Rfin_succ]
  exact (stepAt hKcomp G j).res.ι_intertwine_adjoint (Rfin hKcomp G m hj) x

lemma Rfin_norm_le_one (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    ∀ j (hj : m ≤ j), ‖Rfin hKcomp G m hj‖ ≤ 1 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Rfin_self]
    exact (tower hKcomp G m).A_norm.le
  | succ j hj ih =>
    rw [Rfin_succ hKcomp G m hj]
    have hDF : ‖(stepAt hKcomp G j).res.DF‖ ≤ 1 :=
      ((stepAt hKcomp G j).res.DF_norm_lt_one (stepAt hKcomp G j).P_comp (stepAt hKcomp G j).P_disc).le
    exact (norm_piBlockDiag_le _ _).trans ((norm_prodDiagCLM_le _ _).trans (max_le ih hDF))

/-- Compatible contraction `R_m` on `H_lim` extending `A_m`. -/
def R_op (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    H_lim hKcomp G →L[ℂ] H_lim hKcomp G :=
  extendOperator zero_le_one (fun _j hj => Rfin hKcomp G m hj)
    (Rfin_compat hKcomp G m) (Rfin_norm_le_one hKcomp G m)

lemma R_op_isContraction (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    IsContraction (R_op hKcomp G m) :=
  norm_extendOperator_le zero_le_one _ _ _

lemma R_op_apply_embed (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ)
    {j : ℕ} (hj : m ≤ j) (x : E_space hKcomp G j) :
    R_op hKcomp G m (embed (E_space hKcomp G) (ι_map hKcomp G) j x) =
      embed (E_space hKcomp G) (ι_map hKcomp G) j (Rfin hKcomp G m hj x) :=
  extendOperator_apply_embed zero_le_one _ _ _ j hj x

lemma Rfin_sub_norm_le (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    ∀ j (hj : m + 1 ≤ j),
      ‖Rfin hKcomp G (m + 1) hj - Rfin hKcomp G m (le_trans (Nat.le_succ m) hj)‖ ≤
        (tower hKcomp G (m + 1)).δ := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Rfin_self, Rfin_succ hKcomp G m (le_refl m), Rfin_self]
    exact (stepAt hKcomp G m).res.A_next_close
  | succ j hj ih =>
    rw [Rfin_succ hKcomp G (m + 1) hj,
      Rfin_succ hKcomp G m (le_trans (Nat.le_succ m) hj)]
    change ‖piBlockDiag (prodDiagCLM (Rfin hKcomp G (m + 1) hj) (stepAt hKcomp G j).res.DF)
          (stepAt hKcomp G j).res.D -
        piBlockDiag (prodDiagCLM (Rfin hKcomp G m (le_trans (Nat.le_succ m) hj))
          (stepAt hKcomp G j).res.DF) (stepAt hKcomp G j).res.D‖ ≤
      (tower hKcomp G (m + 1)).δ
    rw [piBlockDiag_sub_clm, ← prodDiagCLM_sub, sub_self]
    have h0 : ‖(0 : (stepAt hKcomp G j).res.F →L[ℂ] (stepAt hKcomp G j).res.F)‖ = 0 :=
      ContinuousLinearMap.opNorm_zero
    calc ‖piBlockDiag (prodDiagCLM (Rfin hKcomp G (m + 1) hj -
            Rfin hKcomp G m (le_trans (Nat.le_succ m) hj))
            (0 : (stepAt hKcomp G j).res.F →L[ℂ] (stepAt hKcomp G j).res.F))
            (stepAt hKcomp G j).res.D‖
        ≤ ‖prodDiagCLM (Rfin hKcomp G (m + 1) hj -
            Rfin hKcomp G m (le_trans (Nat.le_succ m) hj))
            (0 : (stepAt hKcomp G j).res.F →L[ℂ] (stepAt hKcomp G j).res.F)‖ :=
          norm_piBlockDiag_le _ _
      _ ≤ max ‖Rfin hKcomp G (m + 1) hj - Rfin hKcomp G m (le_trans (Nat.le_succ m) hj)‖
            ‖(0 : (stepAt hKcomp G j).res.F →L[ℂ] (stepAt hKcomp G j).res.F)‖ :=
          norm_prodDiagCLM_le _ _
      _ = ‖Rfin hKcomp G (m + 1) hj - Rfin hKcomp G m (le_trans (Nat.le_succ m) hj)‖ := by
          rw [h0, max_eq_left (norm_nonneg _)]
      _ ≤ (tower hKcomp G (m + 1)).δ := ih

lemma R_op_diff_le (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    ‖R_op hKcomp G (m + 1) - R_op hKcomp G m‖ ≤ (tower hKcomp G (m + 1)).δ := by
  have hδ : 0 ≤ (tower hKcomp G (m + 1)).δ := (tower hKcomp G (m + 1)).δ_pos.le
  let D_op : H_lim hKcomp G →L[ℂ] H_lim hKcomp G :=
    extendOperator hδ
      (fun j (hj : m + 1 ≤ j) =>
        Rfin hKcomp G (m + 1) hj - Rfin hKcomp G m (le_trans (Nat.le_succ m) hj))
      (fun j hj x => by
        simp [Rfin_compat hKcomp G (m + 1) j hj x,
          Rfin_compat hKcomp G m j (le_trans (Nat.le_succ m) hj) x])
      (Rfin_sub_norm_le hKcomp G m)
  have heq : R_op hKcomp G (m + 1) - R_op hKcomp G m = D_op := by
    refine extendOperator_unique hδ _ _ _ (fun j hj x => ?_)
    change R_op hKcomp G (m + 1) (embed (E_space hKcomp G) (ι_map hKcomp G) j x) -
        R_op hKcomp G m (embed (E_space hKcomp G) (ι_map hKcomp G) j x) =
      embed (E_space hKcomp G) (ι_map hKcomp G) j
        (Rfin hKcomp G (m + 1) hj x - Rfin hKcomp G m (le_trans (Nat.le_succ m) hj) x)
    rw [R_op_apply_embed hKcomp G (m + 1) hj x,
      R_op_apply_embed hKcomp G m (le_trans (Nat.le_succ m) hj) x, map_sub]
  rw [heq]
  exact norm_extendOperator_le hδ _ _ _

/-- Existence of the norm limit `A = lim_m R_m` on `H_lim` (Eq. (6.3)). -/
theorem A_lim_exists (hKcomp : IsCompact K) (G : GeometryData K) :
    ∃ A : H_lim hKcomp G →L[ℂ] H_lim hKcomp G,
      Tendsto (R_op hKcomp G) atTop (nhds A) ∧
      ∀ m, ‖A - R_op hKcomp G m‖ ≤ 2 * (tower hKcomp G (m + 1)).δ :=
  norm_limit_of_geometric_bound (R_op hKcomp G) (fun m => (tower hKcomp G m).δ)
    (fun m => (tower hKcomp G m).δ_pos.le) (δ_half hKcomp G) (R_op_diff_le hKcomp G)

def A_lim (hKcomp : IsCompact K) (G : GeometryData K) :
    H_lim hKcomp G →L[ℂ] H_lim hKcomp G :=
  Classical.choose (A_lim_exists hKcomp G)

lemma tendsto_R_op_A_lim (hKcomp : IsCompact K) (G : GeometryData K) :
    Tendsto (R_op hKcomp G) atTop (nhds (A_lim hKcomp G)) :=
  (Classical.choose_spec (A_lim_exists hKcomp G)).1

lemma norm_A_lim_sub_R_op (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    ‖A_lim hKcomp G - R_op hKcomp G m‖ ≤ 2 * (tower hKcomp G (m + 1)).δ :=
  (Classical.choose_spec (A_lim_exists hKcomp G)).2 m

lemma A_lim_isContraction (hKcomp : IsCompact K) (G : GeometryData K) :
    IsContraction (A_lim hKcomp G) :=
  isContraction_of_tendsto (tendsto_R_op_A_lim hKcomp G) (R_op_isContraction hKcomp G)

/-! ### Section 5: Proposition 6.1 (`σ(A) = σ_e(A) = K` and `A ∈ C₀₀`) -/

/-- Proposition 6.1 (Part 1): approximate resolvent bounds outside `K`. -/
lemma A_lim_resolvent_approx (hKcomp : IsCompact K) (G : GeometryData K) :
    ∀ z ∉ K, ∃ (m : ℕ) (B : ℝ) (u : (H_lim hKcomp G →L[ℂ] H_lim hKcomp G)ˣ),
      0 < B ∧
      (u : H_lim hKcomp G →L[ℂ] H_lim hKcomp G) = z • (1 : _) - R_op hKcomp G m ∧
      ‖(↑u⁻¹ : H_lim hKcomp G →L[ℂ] H_lim hKcomp G)‖ ≤ B ∧
      B * ‖A_lim hKcomp G - R_op hKcomp G m‖ < 1 := by
  intro z hz
  -- 1. Since `K` is closed and `z ∉ K`, pick `r > 0` with `ball z r ⊆ Kᶜ`, then `m` with `2^{-m} ≤ r`.
  have hopen : IsOpen Kᶜ := hKcomp.isClosed.isOpen_compl
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen z hz
  have htend : Tendsto (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 r hr_pos)
  have h2m_le_r : (2 : ℝ) ^ (-(m : ℤ)) ≤ r := by
    have h1 : ((2 : ℝ)⁻¹) ^ m < r := hm m le_rfl
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact h1.le
  have hdist_ge : ∀ w ∈ K, (2 : ℝ) ^ (-(m : ℤ)) ≤ ‖z - w‖ := by
    intro w hw
    have hnot : w ∉ Metric.ball z r := fun hmem => hr_ball hmem hw
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hnot
    exact h2m_le_r.trans hnot
  set B_m : ℝ := B_const m (tower hKcomp G m)
  have hBm_pos : 0 < B_m := B_const_pos m (tower hKcomp G m)
  -- 2. Resolvent of `A_op m = a_m • 1 + t_m` at `z` has norm `≤ B_m`.
  obtain ⟨w₀, hw₀K, ham_w₀⟩ := G.dist_a_K m
  have hzam_ge : (2 : ℝ) ^ (-(m : ℤ) - 1) ≤ ‖z - G.a m‖ := by
    have htri : ‖z - w₀‖ ≤ ‖z - G.a m‖ + ‖G.a m - w₀‖ := by
      have : z - w₀ = (z - G.a m) + (G.a m - w₀) := by ring
      rw [this]; exact norm_add_le _ _
    have h1 : (2 : ℝ) ^ (-(m : ℤ) - 1) + (2 : ℝ) ^ (-(m : ℤ) - 4) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      have ha : (2 : ℝ) ^ (-(m : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
        rw [show -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have hb : (2 : ℝ) ^ (-(m : ℤ) - 4) = (1 / 16 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
        rw [show -(m : ℤ) - 4 = (-4 : ℤ) + -(m : ℤ) by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      rw [ha, hb]
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by positivity
      linarith
    linarith [hdist_ge w₀ hw₀K]
  have hzam_ne : z - G.a m ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hzam_ge)
  have hzam_inv : ‖z - G.a m‖⁻¹ ≤ (2 : ℝ) ^ (m + 1) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ) - 1) := by positivity
    calc ‖z - G.a m‖⁻¹ ≤ ((2 : ℝ) ^ (-(m : ℤ) - 1))⁻¹ := inv_anti₀ hpos hzam_ge
      _ = (2 : ℝ) ^ (m + 1) := by
          rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_inv]
  have ht_norm_le2 : ‖t_op hKcomp G m‖ ≤ 2 := by
    have heq : t_op hKcomp G m = A_op hKcomp G m - G.a m • (1 : _) := by
      dsimp only [A_op]; abel
    rw [heq]
    calc ‖A_op hKcomp G m - G.a m • (1 : _)‖
        ≤ ‖A_op hKcomp G m‖ + ‖G.a m • (1 : E_space hKcomp G m →L[ℂ] E_space hKcomp G m)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 := by
          apply add_le_add (tower hKcomp G m).A_norm.le
          rw [norm_smul]
          calc ‖G.a m‖ * ‖(1 : E_space hKcomp G m →L[ℂ] E_space hKcomp G m)‖
              ≤ 1 * 1 := mul_le_mul (mem_unitDisc.mp (G.a_mem_disc m)).le
                ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = 2 := by norm_num
  let Q₀ : E_space hKcomp G m →L[ℂ] E_space hKcomp G m :=
    ∑ k ∈ Finset.range (Module.finrank ℂ (E_space hKcomp G m)),
      ((z - G.a m)⁻¹ ^ (k + 1)) • ((t_op hKcomp G m) ^ k)
  obtain ⟨hQ₀_R', hQ₀_L', hQ₀_norm'⟩ :=
    nilpotent_resolvent_bound (tower hKcomp G m).t_cyc.pow_finrank_eq_zero ht_norm_le2
      hzam_ne hzam_inv
  have hshift : z • (1 : E_space hKcomp G m →L[ℂ] E_space hKcomp G m) - A_op hKcomp G m =
      (z - G.a m) • (1 : E_space hKcomp G m →L[ℂ] E_space hKcomp G m) - t_op hKcomp G m := by
    dsimp only [A_op]; rw [sub_smul]; abel
  have hQ₀_R : (z • (1 : _) - A_op hKcomp G m) * Q₀ = 1 := by rw [hshift]; exact hQ₀_R'
  have hQ₀_L : Q₀ * (z • (1 : _) - A_op hKcomp G m) = 1 := by rw [hshift]; exact hQ₀_L'
  have hQ₀_norm : ‖Q₀‖ ≤ B_m := hQ₀_norm'.trans (B_const_ge_sum m (tower hKcomp G m))
  -- 3. Resolvent of `(stepAt j).res.DF` for `j ≥ m` has norm `≤ 2^{m+1} ≤ B_m`.
  have hDF_inv_ex : ∀ j : ℕ, m ≤ j →
      ∃ Q_DF : (stepAt hKcomp G j).res.F →L[ℂ] (stepAt hKcomp G j).res.F,
        (z • (1 : _) - (stepAt hKcomp G j).res.DF) * Q_DF = 1 ∧
        Q_DF * (z • (1 : _) - (stepAt hKcomp G j).res.DF) = 1 ∧
        ‖Q_DF‖ ≤ B_m := by
    intro j hmj
    have hr_pos' : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ) - 1) := by positivity
    obtain ⟨Q_DF, hR, hL, hnorm⟩ := (stepAt hKcomp G j).res.DF_resolvent_bound hr_pos' (fun y hyP => by
      obtain ⟨w, hwK, hyw⟩ := (stepAt hKcomp G j).P_to_K y hyP
      have htri : ‖z - w‖ ≤ ‖z - y‖ + ‖y - w‖ := by
        have : z - w = (z - y) + (y - w) := by ring
        rw [this]; exact norm_add_le _ _
      have hj_le : (2 : ℝ) ^ (-(j : ℤ) - 3) ≤ (2 : ℝ) ^ (-(m : ℤ) - 3) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-(m : ℤ) - 1) + (2 : ℝ) ^ (-(m : ℤ) - 3) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
        have ha : (2 : ℝ) ^ (-(m : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
          rw [show -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        have hb : (2 : ℝ) ^ (-(m : ℤ) - 3) = (1 / 8 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
          rw [show -(m : ℤ) - 3 = (-3 : ℤ) + -(m : ℤ) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        rw [ha, hb]
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by positivity
        linarith
      linarith [hdist_ge w hwK])
    have hinv_eq : ((2 : ℝ) ^ (-(m : ℤ) - 1))⁻¹ = (2 : ℝ) ^ (m + 1) := by
      rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_inv]
    rw [hinv_eq] at hnorm
    exact ⟨Q_DF, hR, hL, hnorm.trans (B_const_ge_pow m (tower hKcomp G m))⟩
  let Q_DF : ∀ j : ℕ, m ≤ j → ((stepAt hKcomp G j).res.F →L[ℂ] (stepAt hKcomp G j).res.F) :=
    fun j hj => Classical.choose (hDF_inv_ex j hj)
  have hQDF_R : ∀ j (hj : m ≤ j), (z • (1 : _) - (stepAt hKcomp G j).res.DF) * Q_DF j hj = 1 :=
    fun j hj => (Classical.choose_spec (hDF_inv_ex j hj)).1
  have hQDF_L : ∀ j (hj : m ≤ j), Q_DF j hj * (z • (1 : _) - (stepAt hKcomp G j).res.DF) = 1 :=
    fun j hj => (Classical.choose_spec (hDF_inv_ex j hj)).2.1
  have hQDF_norm : ∀ j (hj : m ≤ j), ‖Q_DF j hj‖ ≤ B_m :=
    fun j hj => (Classical.choose_spec (hDF_inv_ex j hj)).2.2
  -- 4. Build compatible tail family of inverses `Qfin j hj` on `E_j` (`j ≥ m`).
  let Qfin : ∀ j : ℕ, m ≤ j → (E_space hKcomp G j →L[ℂ] E_space hKcomp G j) :=
    fun j hj =>
      Nat.leRec (n := m) (m := j)
        (motive := fun k _ => E_space hKcomp G k →L[ℂ] E_space hKcomp G k)
        Q₀
        (fun {k} hk X => piBlockDiag (prodDiagCLM X (Q_DF k hk)) (stepAt hKcomp G k).res.D)
        hj
  have hQfin_self : Qfin m (le_refl m) = Q₀ := Nat.leRec_self _ _
  have hQfin_succ : ∀ j (hj : m ≤ j),
      Qfin (j + 1) (Nat.le_succ_of_le hj) =
        piBlockDiag (prodDiagCLM (Qfin j hj) (Q_DF j hj)) (stepAt hKcomp G j).res.D :=
    fun j hj => Nat.leRec_succ _ _ hj
  have hQfin_compat : ∀ j (hj : m ≤ j) (x : E_space hKcomp G j),
      Qfin (j + 1) (Nat.le_succ_of_le hj) (ι_map hKcomp G j x) =
        ι_map hKcomp G j (Qfin j hj x) := by
    intro j hj x
    rw [hQfin_succ]
    exact stepEmbedding_intertwine (stepAt hKcomp G j).res.nF (stepAt hKcomp G j).res.D
      (stepAt hKcomp G j).res.hD (Qfin j hj) (Q_DF j hj) x
  have hQfin_norm : ∀ j (hj : m ≤ j), ‖Qfin j hj‖ ≤ B_m := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rw [hQfin_self]; exact hQ₀_norm
    | succ j hj ih =>
      rw [hQfin_succ j hj]
      exact (norm_piBlockDiag_le _ _).trans
        ((norm_prodDiagCLM_le _ _).trans (max_le ih (hQDF_norm j hj)))
  -- 5. Verify mutual inverses on every `E_j` (`j ≥ m`).
  let Tfin : ∀ j : ℕ, m ≤ j → (E_space hKcomp G j →L[ℂ] E_space hKcomp G j) :=
    fun j hj => z • (1 : _) - Rfin hKcomp G m hj
  have hTfin_compat : ∀ j (hj : m ≤ j) (x : E_space hKcomp G j),
      Tfin (j + 1) (Nat.le_succ_of_le hj) (ι_map hKcomp G j x) =
        ι_map hKcomp G j (Tfin j hj x) := by
    intro j hj x
    simp only [Tfin, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
      Rfin_compat hKcomp G m j hj x]
  have hTfin_norm : ∀ j (hj : m ≤ j), ‖Tfin j hj‖ ≤ ‖z‖ + 1 := by
    intro j hj
    dsimp [Tfin]
    calc ‖z • (1 : E_space hKcomp G j →L[ℂ] E_space hKcomp G j) - Rfin hKcomp G m hj‖
        ≤ ‖z • (1 : E_space hKcomp G j →L[ℂ] E_space hKcomp G j)‖ + ‖Rfin hKcomp G m hj‖ :=
          norm_sub_le _ _
      _ ≤ ‖z‖ * 1 + 1 := by
          apply add_le_add _ (Rfin_norm_le_one hKcomp G m j hj)
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg z)
      _ = ‖z‖ + 1 := by ring
  have hinv_both : ∀ j (hj : m ≤ j),
      Tfin j hj * Qfin j hj = 1 ∧ Qfin j hj * Tfin j hj = 1 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      dsimp [Tfin]; rw [Rfin_self, hQfin_self]; exact ⟨hQ₀_R, hQ₀_L⟩
    | succ j hj ih =>
      dsimp [Tfin] at ih ⊢
      rw [Rfin_succ hKcomp G m hj, hQfin_succ j hj]
      have hres := piBlockDiag_prodDiagCLM_resolvent_bound
        (Rfin hKcomp G m hj) (Qfin j hj) (stepAt hKcomp G j).res.DF (Q_DF j hj)
        (stepAt hKcomp G j).res.D z ih.1 ih.2 (hQDF_R j hj) (hQDF_L j hj)
        (hQfin_norm j hj) (hQDF_norm j hj)
      exact ⟨hres.1, hres.2.1⟩
  -- 6. Extend to a unit `u` on `H_lim` and check `B_m * ‖A_lim - R_m‖ < 1`.
  let u : (H_lim hKcomp G →L[ℂ] H_lim hKcomp G)ˣ :=
    extendOperator_unit (by positivity : 0 ≤ ‖z‖ + 1) hBm_pos.le
      Tfin Qfin hTfin_compat hQfin_compat hTfin_norm hQfin_norm
      (fun j hj => (hinv_both j hj).1) (fun j hj => (hinv_both j hj).2)
  refine ⟨m, B_m, u, hBm_pos, ?_, ?_, ?_⟩
  · refine eq_of_eq_on_embed_ge (E_space hKcomp G) (ι_map hKcomp G) (m₀ := m) (fun j hj x => ?_)
    change extendOperator (by positivity : 0 ≤ ‖z‖ + 1) Tfin hTfin_compat hTfin_norm
        (embed (E_space hKcomp G) (ι_map hKcomp G) j x) =
      (z • (1 : H_lim hKcomp G →L[ℂ] H_lim hKcomp G) - R_op hKcomp G m)
        (embed (E_space hKcomp G) (ι_map hKcomp G) j x)
    rw [extendOperator_apply_embed (by positivity : 0 ≤ ‖z‖ + 1) Tfin hTfin_compat hTfin_norm j hj x]
    simp only [Tfin, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
      R_op_apply_embed hKcomp G m hj x]
  · exact norm_extendOperator_le hBm_pos.le Qfin hQfin_compat hQfin_norm
  · have hδ_B : (tower hKcomp G (m + 1)).δ ≤ 1 / (4 * B_m) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    calc B_m * ‖A_lim hKcomp G - R_op hKcomp G m‖
        ≤ B_m * (2 * (tower hKcomp G (m + 1)).δ) :=
          mul_le_mul_of_nonneg_left (norm_A_lim_sub_R_op hKcomp G m) hBm_pos.le
      _ ≤ B_m * (2 * (1 / (4 * B_m))) := by
          apply mul_le_mul_of_nonneg_left _ hBm_pos.le
          linarith
      _ = 1 / 2 := by field_simp [hBm_pos.ne']; ring
      _ < 1 := by norm_num

/-- Proposition 6.1 (Part 2): orthonormal Weyl sequence for every `lam ∈ K`. -/
lemma A_lim_weyl_sequences (hKcomp : IsCompact K) (G : GeometryData K) :
    ∀ lam ∈ K, ∃ u : ℕ → H_lim hKcomp G, Orthonormal ℂ u ∧
      Tendsto (fun m : ℕ =>
        ‖(A_lim hKcomp G - lam • ContinuousLinearMap.id ℂ (H_lim hKcomp G)) (u m)‖)
        atTop (nhds 0) := by
  intro lam hlam
  -- For each `m`, pick `j_m` with `‖lam - Z_m j_m‖ ≤ 2^{-m-3}` and a marked unit eigenvector
  -- `w_m ∈ E_{m+1}` orthogonal to `range ι_m`.
  have hex : ∀ m : ℕ, ∃ (j : Fin (stepAt hKcomp G m).qZ) (w : E_space hKcomp G (m + 1)),
      ‖lam - (stepAt hKcomp G m).Z j‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 3) ∧
      ‖w‖ = 1 ∧
      (∀ x : E_space hKcomp G m, inner ℂ w (ι_map hKcomp G m x) = 0) ∧
      piBlockDiag (stepAt hKcomp G m).res.A_oplus_DF (stepAt hKcomp G m).res.D w =
        (stepAt hKcomp G m).Z j • w := by
    intro m
    obtain ⟨j, hj⟩ := (stepAt hKcomp G m).Z_net lam hlam
    obtain ⟨w, hw_norm, hw_orth, hw_eig⟩ :=
      (stepAt hKcomp G m).res.exists_marked_eigenvector_orthogonal_ι j
    exact ⟨j, w, hj, hw_norm, hw_orth, hw_eig⟩
  choose j_seq w_seq hj_close hw_norm hw_orth hw_eig using hex
  let u : ℕ → H_lim hKcomp G := fun m =>
    embed (E_space hKcomp G) (ι_map hKcomp G) (m + 1) (w_seq m)
  refine ⟨u, ?_, ?_⟩
  · -- Orthonormality of `u`
    rw [orthonormal_iff_ite]
    intro a b
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, u]
      rw [embed_inner, inner_self_eq_norm_sq_to_K, hw_norm a]
      simp
    · simp only [hab, ↓reduceIte]
      have hlt_case : ∀ p q : ℕ, p < q → ⟪u p, u q⟫_ℂ = 0 := by
        intro p q hpq
        have hp_le : p + 1 ≤ q := hpq
        dsimp only [u]
        rw [← embed_trans (E_space hKcomp G) (ι_map hKcomp G) hp_le (w_seq p),
          ← embed_ι (E_space hKcomp G) (ι_map hKcomp G) q, embed_inner,
          ← inner_conj_symm, hw_orth q _, map_zero]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hlt_case a b hlt
      · rw [← inner_conj_symm, hlt_case b a hgt, map_zero]
  · -- Weyl bound `‖(A_lim - lam • 1) (u m)‖ ≤ 2 * (2⁻¹)^(m+1) + 2^{-m-3} → 0`
    have hle : ∀ m : ℕ,
        ‖(A_lim hKcomp G - lam • ContinuousLinearMap.id ℂ (H_lim hKcomp G)) (u m)‖ ≤
          2 * ((2 : ℝ)⁻¹ ^ (m + 1)) + (2 : ℝ) ^ (-(m : ℤ) - 3) := by
      intro m
      have hRu : R_op hKcomp G m (u m) = (stepAt hKcomp G m).Z (j_seq m) • u m := by
        dsimp only [u]
        rw [R_op_apply_embed hKcomp G m (Nat.le_succ m) (w_seq m)]
        have hRfin : Rfin hKcomp G m (Nat.le_succ m) (w_seq m) =
            (stepAt hKcomp G m).Z (j_seq m) • w_seq m := by
          have hsucc := Rfin_succ hKcomp G m (le_refl m)
          rw [Rfin_self] at hsucc
          rw [hsucc]
          exact hw_eig m
        rw [hRfin, map_smul]
      have hdecomp :
          (A_lim hKcomp G - lam • ContinuousLinearMap.id ℂ (H_lim hKcomp G)) (u m) =
            (A_lim hKcomp G - R_op hKcomp G m) (u m) +
            ((stepAt hKcomp G m).Z (j_seq m) - lam) • u m := by
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_smul, hRu]
        abel
      have hu_norm : ‖u m‖ = 1 := by
        dsimp only [u]; rw [embed_norm, hw_norm m]
      have hδ_geom : (tower hKcomp G (m + 1)).δ ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by
        let δf : ℕ → ℝ := fun n => (tower hKcomp G n).δ
        have h := geometric_decay_le (δ := δf) (δ_half hKcomp G) 0 (m + 1)
        rw [zero_add] at h
        have h0 : δf 0 = 1 := rfl
        simpa [δf, h0] using h
      have h1 : ‖(A_lim hKcomp G - R_op hKcomp G m) (u m)‖ ≤ 2 * ((2 : ℝ)⁻¹ ^ (m + 1)) := by
        calc ‖(A_lim hKcomp G - R_op hKcomp G m) (u m)‖
            ≤ ‖A_lim hKcomp G - R_op hKcomp G m‖ * ‖u m‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖A_lim hKcomp G - R_op hKcomp G m‖ := by rw [hu_norm, mul_one]
          _ ≤ 2 * (tower hKcomp G (m + 1)).δ := norm_A_lim_sub_R_op hKcomp G m
          _ ≤ 2 * ((2 : ℝ)⁻¹ ^ (m + 1)) := by linarith
      have h2 : ‖((stepAt hKcomp G m).Z (j_seq m) - lam) • u m‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 3) := by
        rw [norm_smul, hu_norm, mul_one, norm_sub_rev]
        exact hj_close m
      rw [hdecomp]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hlim1 : Tendsto (fun m : ℕ => 2 * ((2 : ℝ)⁻¹ ^ (m + 1))) atTop (nhds 0) := by
      have hpow : Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ ^ (m + 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      simpa using hpow.const_mul (2 : ℝ)
    have hlim2 : Tendsto (fun m : ℕ => (2 : ℝ) ^ (-(m : ℤ) - 3)) atTop (nhds 0) := by
      have hrew : (fun m : ℕ => (2 : ℝ) ^ (-(m : ℤ) - 3)) =
          fun m : ℕ => (2 : ℝ) ^ (-3 : ℤ) * (2 : ℝ)⁻¹ ^ m := by
        ext m
        rw [show -(m : ℤ) - 3 = (-3 : ℤ) + -(m : ℤ) by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        rw [zpow_neg, zpow_natCast, inv_pow]
      rw [hrew]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).const_mul ((2 : ℝ) ^ (-3 : ℤ))
    exact squeeze_zero (fun m => norm_nonneg _) hle (by simpa using hlim1.add hlim2)

/-- Proposition 6.1 (Part 3): quantitative power decay on `embedSubmodule m` for `A` and `A†`. -/
lemma A_lim_dense_power_decay (hKcomp : IsCompact K) (G : GeometryData K) :
    ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧
      (∀ x ∈ embedSubmodule (E_space hKcomp G) (ι_map hKcomp G) m,
        ‖((A_lim hKcomp G) ^ k) x‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) * ‖x‖) ∧
      (∀ x ∈ embedSubmodule (E_space hKcomp G) (ι_map hKcomp G) m,
        ‖((ContinuousLinearMap.adjoint (A_lim hKcomp G)) ^ k) x‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) * ‖x‖) := by
  intro m
  set k := k_exp G m (tower hKcomp G m)
  have hk1 : 1 ≤ k := k_exp_ge_one G m (tower hKcomp G m)
  have hkm : m ≤ k := k_exp_ge_m G m (tower hKcomp G m)
  have hAk : ‖(A_op hKcomp G m) ^ k‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) :=
    norm_pow_k_exp_le G m (tower hKcomp G m)
  have h2kδ : (k : ℝ) * (2 * (tower hKcomp G (m + 1)).δ) ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := by
    have hδ_k : (tower hKcomp G (m + 1)).δ ≤ (2 : ℝ) ^ (-(m : ℤ) - 2) / (k : ℝ) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have h1 : (k : ℝ) * (2 * (tower hKcomp G (m + 1)).δ) ≤ 2 * (2 : ℝ) ^ (-(m : ℤ) - 2) := by
      calc (k : ℝ) * (2 * (tower hKcomp G (m + 1)).δ)
          = 2 * ((k : ℝ) * (tower hKcomp G (m + 1)).δ) := by ring
        _ ≤ 2 * ((k : ℝ) * ((2 : ℝ) ^ (-(m : ℤ) - 2) / (k : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ zero_le_two
            exact mul_le_mul_of_nonneg_left hδ_k hk_pos.le
        _ = 2 * (2 : ℝ) ^ (-(m : ℤ) - 2) := by rw [mul_div_cancel₀ _ hk_pos.ne']
    have h2 : 2 * (2 : ℝ) ^ (-(m : ℤ) - 2) = (2 : ℝ) ^ (-(m : ℤ) - 1) := by
      rw [show (-(m : ℤ) - 1) = 1 + (-(m : ℤ) - 2) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    linarith
  have hpow_diff : ‖(A_lim hKcomp G) ^ k - (R_op hKcomp G m) ^ k‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := by
    calc ‖(A_lim hKcomp G) ^ k - (R_op hKcomp G m) ^ k‖
        ≤ (k : ℝ) * (1 : ℝ) ^ (k - 1) * ‖A_lim hKcomp G - R_op hKcomp G m‖ :=
          norm_pow_sub_pow_le (A_lim_isContraction hKcomp G) (R_op_isContraction hKcomp G m) k
      _ = (k : ℝ) * ‖A_lim hKcomp G - R_op hKcomp G m‖ := by rw [one_pow, mul_one]
      _ ≤ (k : ℝ) * (2 * (tower hKcomp G (m + 1)).δ) :=
          mul_le_mul_of_nonneg_left (norm_A_lim_sub_R_op hKcomp G m) (Nat.cast_nonneg k)
      _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := h2kδ
  have hpow_adj_diff :
      ‖(ContinuousLinearMap.adjoint (A_lim hKcomp G)) ^ k -
        (ContinuousLinearMap.adjoint (R_op hKcomp G m)) ^ k‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := by
    have hAadj : ‖ContinuousLinearMap.adjoint (A_lim hKcomp G)‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact A_lim_isContraction hKcomp G
    have hRadj : ‖ContinuousLinearMap.adjoint (R_op hKcomp G m)‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact R_op_isContraction hKcomp G m
    have hdiff_adj :
        ‖ContinuousLinearMap.adjoint (A_lim hKcomp G) -
          ContinuousLinearMap.adjoint (R_op hKcomp G m)‖ =
          ‖A_lim hKcomp G - R_op hKcomp G m‖ := by
      rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
    calc ‖(ContinuousLinearMap.adjoint (A_lim hKcomp G)) ^ k -
            (ContinuousLinearMap.adjoint (R_op hKcomp G m)) ^ k‖
        ≤ (k : ℝ) * (1 : ℝ) ^ (k - 1) *
            ‖ContinuousLinearMap.adjoint (A_lim hKcomp G) -
              ContinuousLinearMap.adjoint (R_op hKcomp G m)‖ :=
          norm_pow_sub_pow_le hAadj hRadj k
      _ = (k : ℝ) * ‖A_lim hKcomp G - R_op hKcomp G m‖ := by rw [one_pow, mul_one, hdiff_adj]
      _ ≤ (k : ℝ) * (2 * (tower hKcomp G (m + 1)).δ) :=
          mul_le_mul_of_nonneg_left (norm_A_lim_sub_R_op hKcomp G m) (Nat.cast_nonneg k)
      _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := h2kδ
  have hhalf_add : (2 : ℝ) ^ (-(m : ℤ) - 1) + (2 : ℝ) ^ (-(m : ℤ) - 1) = (2 : ℝ) ^ (-(m : ℤ)) := by
    have h1 : (2 : ℝ) ^ (-(m : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [show -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [h1]; ring
  refine ⟨k, hkm, ?_, ?_⟩
  · intro v hv
    rcases hv with ⟨x, rfl⟩
    have hRpow : ((R_op hKcomp G m) ^ k) (embed (E_space hKcomp G) (ι_map hKcomp G) m x) =
        embed (E_space hKcomp G) (ι_map hKcomp G) m (((A_op hKcomp G m) ^ k) x) := by
      unfold R_op
      rw [extendOperator_pow_apply_embed zero_le_one (fun _j hj => Rfin hKcomp G m hj)
        (Rfin_compat hKcomp G m) (Rfin_norm_le_one hKcomp G m) k m (le_refl m) x, Rfin_self]
    have h1 : ‖((R_op hKcomp G m) ^ k) (embed (E_space hKcomp G) (ι_map hKcomp G) m x)‖ ≤
        (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖embed (E_space hKcomp G) (ι_map hKcomp G) m x‖ := by
      rw [hRpow, embed_norm, embed_norm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hAk (norm_nonneg x))
    have h2 : ‖((A_lim hKcomp G) ^ k - (R_op hKcomp G m) ^ k)
          (embed (E_space hKcomp G) (ι_map hKcomp G) m x)‖ ≤
        (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖embed (E_space hKcomp G) (ι_map hKcomp G) m x‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hpow_diff (norm_nonneg _))
    have hdecomp : ((A_lim hKcomp G) ^ k) (embed (E_space hKcomp G) (ι_map hKcomp G) m x) =
        ((A_lim hKcomp G) ^ k - (R_op hKcomp G m) ^ k)
          (embed (E_space hKcomp G) (ι_map hKcomp G) m x) +
        ((R_op hKcomp G m) ^ k) (embed (E_space hKcomp G) (ι_map hKcomp G) m x) := by
      simp only [sub_apply]; abel
    change ‖((A_lim hKcomp G) ^ k) (embed (E_space hKcomp G) (ι_map hKcomp G) m x)‖ ≤ _
    rw [hdecomp]
    calc ‖((A_lim hKcomp G) ^ k - (R_op hKcomp G m) ^ k)
              (embed (E_space hKcomp G) (ι_map hKcomp G) m x) +
            ((R_op hKcomp G m) ^ k) (embed (E_space hKcomp G) (ι_map hKcomp G) m x)‖
        ≤ ‖((A_lim hKcomp G) ^ k - (R_op hKcomp G m) ^ k)
              (embed (E_space hKcomp G) (ι_map hKcomp G) m x)‖ +
          ‖((R_op hKcomp G m) ^ k) (embed (E_space hKcomp G) (ι_map hKcomp G) m x)‖ :=
          norm_add_le _ _
      _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖embed (E_space hKcomp G) (ι_map hKcomp G) m x‖ +
          (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖embed (E_space hKcomp G) (ι_map hKcomp G) m x‖ :=
          add_le_add h2 h1
      _ = (2 : ℝ) ^ (-(m : ℤ)) * ‖embed (E_space hKcomp G) (ι_map hKcomp G) m x‖ := by
          rw [← add_mul, hhalf_add]
  · intro v hv
    rcases hv with ⟨x, rfl⟩
    have hRadj_pow :
        ((ContinuousLinearMap.adjoint (R_op hKcomp G m)) ^ k)
          (embed (E_space hKcomp G) (ι_map hKcomp G) m x) =
        embed (E_space hKcomp G) (ι_map hKcomp G) m
          (((ContinuousLinearMap.adjoint (A_op hKcomp G m)) ^ k) x) := by
      unfold R_op
      rw [extendOperator_adjoint zero_le_one (fun _j hj => Rfin hKcomp G m hj)
        (Rfin_compat hKcomp G m) (Rfin_adjoint_compat hKcomp G m) (Rfin_norm_le_one hKcomp G m),
        extendOperator_pow_apply_embed zero_le_one _ (Rfin_adjoint_compat hKcomp G m) _ k m
          (le_refl m) x, Rfin_self]
    have hAk_adj : ‖(ContinuousLinearMap.adjoint (A_op hKcomp G m)) ^ k‖ ≤
        (2 : ℝ) ^ (-(m : ℤ) - 1) := by
      rw [adjoint_pow, ContinuousLinearMap.adjoint.norm_map]
      exact hAk
    have h1 : ‖((ContinuousLinearMap.adjoint (R_op hKcomp G m)) ^ k)
          (embed (E_space hKcomp G) (ι_map hKcomp G) m x)‖ ≤
        (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖embed (E_space hKcomp G) (ι_map hKcomp G) m x‖ := by
      rw [hRadj_pow, embed_norm, embed_norm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hAk_adj (norm_nonneg x))
    have h2 : ‖((ContinuousLinearMap.adjoint (A_lim hKcomp G)) ^ k -
          (ContinuousLinearMap.adjoint (R_op hKcomp G m)) ^ k)
            (embed (E_space hKcomp G) (ι_map hKcomp G) m x)‖ ≤
        (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖embed (E_space hKcomp G) (ι_map hKcomp G) m x‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hpow_adj_diff (norm_nonneg _))
    have hdecomp :
        ((ContinuousLinearMap.adjoint (A_lim hKcomp G)) ^ k)
            (embed (E_space hKcomp G) (ι_map hKcomp G) m x) =
          ((ContinuousLinearMap.adjoint (A_lim hKcomp G)) ^ k -
            (ContinuousLinearMap.adjoint (R_op hKcomp G m)) ^ k)
              (embed (E_space hKcomp G) (ι_map hKcomp G) m x) +
          ((ContinuousLinearMap.adjoint (R_op hKcomp G m)) ^ k)
            (embed (E_space hKcomp G) (ι_map hKcomp G) m x) := by
      simp only [sub_apply]; abel
    change ‖((ContinuousLinearMap.adjoint (A_lim hKcomp G)) ^ k)
      (embed (E_space hKcomp G) (ι_map hKcomp G) m x)‖ ≤ _
    rw [hdecomp]
    calc ‖((ContinuousLinearMap.adjoint (A_lim hKcomp G)) ^ k -
              (ContinuousLinearMap.adjoint (R_op hKcomp G m)) ^ k)
                (embed (E_space hKcomp G) (ι_map hKcomp G) m x) +
            ((ContinuousLinearMap.adjoint (R_op hKcomp G m)) ^ k)
              (embed (E_space hKcomp G) (ι_map hKcomp G) m x)‖
        ≤ ‖((ContinuousLinearMap.adjoint (A_lim hKcomp G)) ^ k -
              (ContinuousLinearMap.adjoint (R_op hKcomp G m)) ^ k)
                (embed (E_space hKcomp G) (ι_map hKcomp G) m x)‖ +
          ‖((ContinuousLinearMap.adjoint (R_op hKcomp G m)) ^ k)
              (embed (E_space hKcomp G) (ι_map hKcomp G) m x)‖ :=
          norm_add_le _ _
      _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖embed (E_space hKcomp G) (ι_map hKcomp G) m x‖ +
          (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖embed (E_space hKcomp G) (ι_map hKcomp G) m x‖ :=
          add_le_add h2 h1
      _ = (2 : ℝ) ^ (-(m : ℤ)) * ‖embed (E_space hKcomp G) (ι_map hKcomp G) m x‖ := by
          rw [← add_mul, hhalf_add]

/-- Proposition 6.1 applied to `A_lim`: `σ(A_lim) = σ_e(A_lim) = K` and `A_lim ∈ C₀₀`. -/
lemma A_lim_prop_limit (hKcomp : IsCompact K) (G : GeometryData K) :
    spectrum ℂ (A_lim hKcomp G) = K ∧
    essentialSpectrum (A_lim hKcomp G) = K ∧
    IsC00 (A_lim hKcomp G) :=
  prop_limit (A_lim_isContraction hKcomp G)
    (embedSubmodule (E_space hKcomp G) (ι_map hKcomp G))
    (embedSubmodule_mono (E_space hKcomp G) (ι_map hKcomp G))
    (embedSubmodule_dense (E_space hKcomp G) (ι_map hKcomp G))
    (A_lim_resolvent_approx hKcomp G)
    (A_lim_weyl_sequences hKcomp G)
    (A_lim_dense_power_decay hKcomp G)

/-! ### Section 6: Section 7.1 (`MarkedTowerData` and Transitivity of `A_lim`) -/

/-- Isometric equivalence `E_m ≃ₗᵢ[ℂ] embedSubmodule m`. -/
def embedEquiv (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    E_space hKcomp G m ≃ₗᵢ[ℂ] embedSubmodule (E_space hKcomp G) (ι_map hKcomp G) m :=
  { toLinearEquiv := LinearEquiv.ofInjective
      (embed (E_space hKcomp G) (ι_map hKcomp G) m).toLinearMap
      (embed (E_space hKcomp G) (ι_map hKcomp G) m).injective
    norm_map' := fun x => (embed (E_space hKcomp G) (ι_map hKcomp G) m).norm_map x }

@[simp] lemma embedEquiv_coe (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ)
    (x : E_space hKcomp G m) :
    ((embedEquiv hKcomp G m x : embedSubmodule (E_space hKcomp G) (ι_map hKcomp G) m) :
      H_lim hKcomp G) =
      embed (E_space hKcomp G) (ι_map hKcomp G) m x := rfl

lemma poly_Rfin_norm_le_one (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ)
    (q : Polynomial ℂ)
    (hq_A : ‖Polynomial.aeval (A_op hKcomp G m) q‖ ≤ 1)
    (hq_ret : q ∈ (tower hKcomp G m).Q_ret) :
    ∀ j (hj : m ≤ j), ‖Polynomial.aeval (Rfin hKcomp G m hj) q‖ ≤ 1 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Rfin_self]
    exact hq_A
  | succ j hj ih =>
    rw [Rfin_succ hKcomp G m hj]
    change ‖Polynomial.aeval
        (piBlockDiag (prodDiagCLM (Rfin hKcomp G m hj) (stepAt hKcomp G j).res.DF)
          (stepAt hKcomp G j).res.D) q‖ ≤ 1
    rw [piBlockDiag_aeval, prodDiagCLM_aeval_poly]
    have hDF : ‖Polynomial.aeval (stepAt hKcomp G j).res.DF q‖ ≤ 1 :=
      (stepAt hKcomp G j).res.DF_aeval_norm_le q zero_le_one
        (fun z hzP => (stepAt hKcomp G j).Q_P q (Q_ret_mono hKcomp G hj hq_ret) z hzP)
    exact (norm_piBlockDiag_le _ _).trans ((norm_prodDiagCLM_le _ _).trans (max_le ih hDF))

/-- Left marked copy `J_{m,-} : E_m →ₗᵢ[ℂ] E_{m+1}` typed with codomain `E_space (m + 1)`. -/
def J_minus_raw (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    E_space hKcomp G m →ₗᵢ[ℂ] E_space hKcomp G (m + 1) :=
  (stepAt hKcomp G m).res.J_minus

/-- Right marked copy `J_{m,+} : E_m →ₗᵢ[ℂ] E_{m+1}` typed with codomain `E_space (m + 1)`. -/
def J_plus_raw (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ) :
    E_space hKcomp G m →ₗᵢ[ℂ] E_space hKcomp G (m + 1) :=
  (stepAt hKcomp G m).res.J_plus

private lemma stepAt_split (hKcomp : IsCompact K) (G : GeometryData K) (j : ℕ)
    (U_minus : E_space hKcomp G j →L[ℂ] E_space hKcomp G j) (hUm : U_minus ∈ nilpBall (t_op hKcomp G j))
    (U_plus : E_space hKcomp G j →L[ℂ] E_space hKcomp G j) (hUp : U_plus ∈ nilpBall (t_op hKcomp G j)) :
    ∃ U ∈ nilpBall (t_op hKcomp G (j + 1)),
      ‖U - ((J_minus_raw hKcomp G j).toContinuousLinearMap.comp
              (U_minus.comp (ContinuousLinearMap.adjoint (J_minus_raw hKcomp G j).toContinuousLinearMap)) +
            (J_plus_raw hKcomp G j).toContinuousLinearMap.comp
              (U_plus.comp (ContinuousLinearMap.adjoint (J_plus_raw hKcomp G j).toContinuousLinearMap)))‖ ≤
        γ_next j (tower hKcomp G j) :=
  (stepAt hKcomp G j).res.split U_minus hUm U_plus hUp

/-- Build `MarkedTowerData (H_lim hKcomp G)` for `A_lim hKcomp G` (Section 7.1). -/
def mainMarkedTowerData (hKcomp : IsCompact K) (G : GeometryData K) :
    MarkedTowerData (H_lim hKcomp G) where
  E := embedSubmodule (E_space hKcomp G) (ι_map hKcomp G)
  E_fin := embedSubmodule_fin (E_space hKcomp G) (ι_map hKcomp G)
  E_mono := embedSubmodule_mono (E_space hKcomp G) (ι_map hKcomp G)
  E_dense := embedSubmodule_dense (E_space hKcomp G) (ι_map hKcomp G)
  t := fun j => unitaryConj (embedEquiv hKcomp G j) (t_op hKcomp G j)
  J_minus := fun j =>
    (embedEquiv hKcomp G (j + 1)).toLinearIsometry.comp
      ((J_minus_raw hKcomp G j).comp (embedEquiv hKcomp G j).symm.toLinearIsometry)
  J_plus := fun j =>
    (embedEquiv hKcomp G (j + 1)).toLinearIsometry.comp
      ((J_plus_raw hKcomp G j).comp (embedEquiv hKcomp G j).symm.toLinearIsometry)
  J_orth := fun j x y => by
    change ⟪embedEquiv hKcomp G (j + 1) (J_minus_raw hKcomp G j ((embedEquiv hKcomp G j).symm x)),
      embedEquiv hKcomp G (j + 1) (J_plus_raw hKcomp G j ((embedEquiv hKcomp G j).symm y))⟫_ℂ = 0
    rw [(embedEquiv hKcomp G (j + 1)).inner_map_map]
    exact oldBlockInclMinus_inner_plus (stepAt hKcomp G j).res.nF (stepAt hKcomp G j).res.D
      (stepAt hKcomp G j).res.hD _ _
  J_incl := fun j x => by
    set x₀ := (embedEquiv hKcomp G j).symm x
    have hx_eq : (x : H_lim hKcomp G) = embed (E_space hKcomp G) (ι_map hKcomp G) j x₀ :=
      congrArg Subtype.val ((embedEquiv hKcomp G j).apply_symm_apply x).symm
    change ((1 / Real.sqrt 2 : ℂ) •
      (embedEquiv hKcomp G (j + 1) (J_minus_raw hKcomp G j x₀) +
       embedEquiv hKcomp G (j + 1) (J_plus_raw hKcomp G j x₀)) :
      embedSubmodule (E_space hKcomp G) (ι_map hKcomp G) (j + 1)).1 = x.1
    rw [← map_add, ← map_smul, embedEquiv_coe]
    have hscalar : (1 / Real.sqrt 2 : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      push_cast; rw [one_div]
    have hι : (1 / Real.sqrt 2 : ℂ) •
        (J_minus_raw hKcomp G j x₀ + J_plus_raw hKcomp G j x₀) =
        ι_map hKcomp G j x₀ := by
      rw [hscalar]; rfl
    rw [hι, embed_ι, hx_eq]
  μ := fun j => (tower hKcomp G j).μ
  μ_pos := fun j => (tower hKcomp G j).μ_pos
  γ := fun j => match j with | 0 => 0 | k + 1 => γ_next k (tower hKcomp G k)
  γ_nonneg := fun j => by
    cases j with
    | zero => exact le_rfl
    | succ k => exact (γ_next_pos k (tower hKcomp G k)).le
  reach := fun j v w hv hw hv0 hwlast => by
    have : FiniteDimensional ℂ (embedSubmodule (E_space hKcomp G) (ι_map hKcomp G) j) :=
      embedSubmodule_fin (E_space hKcomp G) (ι_map hKcomp G) j
    have : FiniteDimensional ℂ (embedSubmodule (E_space hKcomp G) (ι_map hKcomp G) (j + 1)) :=
      embedSubmodule_fin (E_space hKcomp G) (ι_map hKcomp G) (j + 1)
    have : CompleteSpace (embedSubmodule (E_space hKcomp G) (ι_map hKcomp G) j) :=
      FiniteDimensional.completeSpace ℂ _
    have : CompleteSpace (embedSubmodule (E_space hKcomp G) (ι_map hKcomp G) (j + 1)) :=
      FiniteDimensional.completeSpace ℂ _
    set v₀ := (embedEquiv hKcomp G (j + 1)).symm v
    set w₀ := (embedEquiv hKcomp G (j + 1)).symm w
    have hv_eq : embedEquiv hKcomp G (j + 1) v₀ = v :=
      (embedEquiv hKcomp G (j + 1)).apply_symm_apply v
    have hw_eq : embedEquiv hKcomp G (j + 1) w₀ = w :=
      (embedEquiv hKcomp G (j + 1)).apply_symm_apply w
    have hv₀_norm : ‖v₀‖ ≤ 2 := by rwa [(embedEquiv hKcomp G (j + 1)).symm.norm_map]
    have hw₀_norm : ‖w₀‖ ≤ 2 := by rwa [(embedEquiv hKcomp G (j + 1)).symm.norm_map]
    have hv0' : (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) •
        ((J_minus_raw hKcomp G j).toContinuousLinearMap.adjoint v₀)‖ := by
      rw [← hv_eq,
        adjoint_conj_isometry (embedEquiv hKcomp G j) (embedEquiv hKcomp G (j + 1))
          (J_minus_raw hKcomp G j) v₀,
        ← map_smul, (embedEquiv hKcomp G j).norm_map] at hv0
      exact hv0
    have hwlast' : (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) •
        ((J_plus_raw hKcomp G j).toContinuousLinearMap.adjoint w₀)‖ := by
      rw [← hw_eq,
        adjoint_conj_isometry (embedEquiv hKcomp G j) (embedEquiv hKcomp G (j + 1))
          (J_plus_raw hKcomp G j) w₀,
        ← map_smul, (embedEquiv hKcomp G j).norm_map] at hwlast
      exact hwlast
    obtain ⟨U, hU_mem, hU_re⟩ :=
      (stepAt hKcomp G j).res.reach v₀ w₀ hv₀_norm hw₀_norm hv0' hwlast'
    let U' : E_space hKcomp G (j + 1) →L[ℂ] E_space hKcomp G (j + 1) := U
    refine ⟨unitaryConj (embedEquiv hKcomp G (j + 1)) U',
      unitaryConj_mem_nilpBall (embedEquiv hKcomp G (j + 1)) hU_mem, ?_⟩
    rw [← hv_eq, ← hw_eq, unitaryConj_apply,
      (embedEquiv hKcomp G (j + 1)).symm_apply_apply,
      (embedEquiv hKcomp G (j + 1)).inner_map_map]
    exact hU_re
  split := fun j U_minus hUm U_plus hUp => by
    have : FiniteDimensional ℂ (embedSubmodule (E_space hKcomp G) (ι_map hKcomp G) j) :=
      embedSubmodule_fin (E_space hKcomp G) (ι_map hKcomp G) j
    have : FiniteDimensional ℂ (embedSubmodule (E_space hKcomp G) (ι_map hKcomp G) (j + 1)) :=
      embedSubmodule_fin (E_space hKcomp G) (ι_map hKcomp G) (j + 1)
    have : CompleteSpace (embedSubmodule (E_space hKcomp G) (ι_map hKcomp G) j) :=
      FiniteDimensional.completeSpace ℂ _
    have : CompleteSpace (embedSubmodule (E_space hKcomp G) (ι_map hKcomp G) (j + 1)) :=
      FiniteDimensional.completeSpace ℂ _
    let e₀ := embedEquiv hKcomp G j
    let e₁ := embedEquiv hKcomp G (j + 1)
    have hUm0 : unitaryConj e₀.symm U_minus ∈ nilpBall (t_op hKcomp G j) :=
      unitaryConj_symm_mem_nilpBall e₀ hUm
    have hUp0 : unitaryConj e₀.symm U_plus ∈ nilpBall (t_op hKcomp G j) :=
      unitaryConj_symm_mem_nilpBall e₀ hUp
    obtain ⟨U, hU_mem, hU_err⟩ := stepAt_split hKcomp G j _ hUm0 _ hUp0
    refine ⟨unitaryConj e₁ U, unitaryConj_mem_nilpBall e₁ hU_mem, ?_⟩
    rw [unitaryConj_split_norm_eq e₀ e₁ (J_minus_raw hKcomp G j) (J_plus_raw hKcomp G j)
      U_minus U_plus U]
    exact hU_err
  γ_sum := fun n hn m hm => by
    refine gamma_sum_of_geom_bound
      (γ := fun j => match j with | 0 => 0 | k + 1 => γ_next k (tower hKcomp G k))
      (μ := fun j => (tower hKcomp G j).μ) hn (tower hKcomp G n).μ_pos.le (fun j hnj => ?_) m hm
    change (2 : ℝ) ^ (-(j : ℤ) - 3) * (tower hKcomp G j).μ_min ≤
      (2 : ℝ) ^ (-(j : ℤ) - 3) * (tower hKcomp G n).μ
    exact mul_le_mul_of_nonneg_left (μ_min_le_μ hKcomp G hn hnj) (by positivity)
  A := A_lim hKcomp G
  R := R_op hKcomp G
  transfer := fun m U_sub hU_sub => by
    let U := unitaryConj (embedEquiv hKcomp G m).symm U_sub
    have hU : U ∈ nilpBall (t_op hKcomp G m) :=
      unitaryConj_symm_mem_nilpBall (embedEquiv hKcomp G m) hU_sub
    let q : Polynomial ℂ := (tower hKcomp G m).q U
    have hqA : Polynomial.aeval (A_op hKcomp G m) q = U :=
      ((tower hKcomp G m).q_spec U hU).2.2.1
    have hqC : polyLipConst 1 q ≤ C_const (tower hKcomp G m) :=
      polyLipConst_q_le (tower hKcomp G m) hU
    have hq_ret : q ∈ (tower hKcomp G m).Q_ret :=
      (tower hKcomp G m).q_mem_Q_ret U hU
    refine ⟨q, ?_, ?_, ?_⟩
    · -- Restriction on `E_m` equals `U_sub`
      intro x_sub
      set x := (embedEquiv hKcomp G m).symm x_sub
      have hx : (x_sub : H_lim hKcomp G) = embed (E_space hKcomp G) (ι_map hKcomp G) m x :=
        congrArg Subtype.val ((embedEquiv hKcomp G m).apply_symm_apply x_sub).symm
      rw [hx]
      have haeval := extendOperator_aeval_apply_embed zero_le_one
        (fun _j hj => Rfin hKcomp G m hj) (Rfin_compat hKcomp G m)
        (Rfin_norm_le_one hKcomp G m) q m (le_refl m) x
      change Polynomial.aeval (R_op hKcomp G m) q
          (embed (E_space hKcomp G) (ι_map hKcomp G) m x) = (U_sub x_sub : H_lim hKcomp G)
      unfold R_op
      rw [haeval, Rfin_self, hqA]
      change embed (E_space hKcomp G) (ι_map hKcomp G) m
          ((embedEquiv hKcomp G m).symm (U_sub (embedEquiv hKcomp G m x))) =
        (U_sub x_sub : H_lim hKcomp G)
      rw [← embedEquiv_coe, (embedEquiv hKcomp G m).apply_symm_apply,
        (embedEquiv hKcomp G m).apply_symm_apply]
    · -- `‖q(R_m)‖ ≤ 1`
      have hqA_norm : ‖Polynomial.aeval (A_op hKcomp G m) q‖ ≤ 1 := by rw [hqA]; exact hU.2
      have hpoly_bound := poly_Rfin_norm_le_one hKcomp G m q hqA_norm hq_ret
      have hpoly_compat : ∀ j (hj : m ≤ j) (x : E_space hKcomp G j),
          Polynomial.aeval (Rfin hKcomp G m (Nat.le_succ_of_le hj)) q (ι_map hKcomp G j x) =
            ι_map hKcomp G j (Polynomial.aeval (Rfin hKcomp G m hj) q x) := by
        intro j hj x
        have h1 := extendOperator_aeval_apply_embed zero_le_one
          (fun _k hk => Rfin hKcomp G m hk) (Rfin_compat hKcomp G m)
          (Rfin_norm_le_one hKcomp G m) q (j + 1) (Nat.le_succ_of_le hj) (ι_map hKcomp G j x)
        have h2 := extendOperator_aeval_apply_embed zero_le_one
          (fun _k hk => Rfin hKcomp G m hk) (Rfin_compat hKcomp G m)
          (Rfin_norm_le_one hKcomp G m) q j hj x
        have heq :
            embed (E_space hKcomp G) (ι_map hKcomp G) (j + 1)
              (Polynomial.aeval (Rfin hKcomp G m (Nat.le_succ_of_le hj)) q (ι_map hKcomp G j x)) =
            embed (E_space hKcomp G) (ι_map hKcomp G) (j + 1)
              (ι_map hKcomp G j (Polynomial.aeval (Rfin hKcomp G m hj) q x)) := by
          rw [← h1, embed_ι, h2, embed_ι]
        exact (embed (E_space hKcomp G) (ι_map hKcomp G) (j + 1)).injective heq
      have huniq : Polynomial.aeval (R_op hKcomp G m) q =
          extendOperator zero_le_one (fun _j hj => Polynomial.aeval (Rfin hKcomp G m hj) q)
            hpoly_compat hpoly_bound :=
        extendOperator_unique zero_le_one _ _ _ (fun j hj x =>
          extendOperator_aeval_apply_embed zero_le_one (fun _k hk => Rfin hKcomp G m hk)
            (Rfin_compat hKcomp G m) (Rfin_norm_le_one hKcomp G m) q j hj x)
      rw [huniq]
      exact norm_extendOperator_le zero_le_one _ _ _
    · -- `‖q(A_lim) - q(R_m)‖ ≤ min 1 γ_{m+1}`
      have hlip := poly_lipschitz (R := 1) (A_lim_isContraction hKcomp G)
        (R_op_isContraction hKcomp G m) q
      have hδ_γ : (tower hKcomp G (m + 1)).δ ≤
          γ_next m (tower hKcomp G m) / (2 * C_const (tower hKcomp G m)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hC_pos : 0 < 2 * C_const (tower hKcomp G m) := by
        linarith [C_const_ge_one (tower hKcomp G m)]
      have hbound : polyLipConst 1 q * ‖A_lim hKcomp G - R_op hKcomp G m‖ ≤
          γ_next m (tower hKcomp G m) := by
        calc polyLipConst 1 q * ‖A_lim hKcomp G - R_op hKcomp G m‖
            ≤ C_const (tower hKcomp G m) * (2 * (tower hKcomp G (m + 1)).δ) :=
              mul_le_mul hqC (norm_A_lim_sub_R_op hKcomp G m)
                (norm_nonneg (A_lim hKcomp G - R_op hKcomp G m))
                (by linarith [C_const_ge_one (tower hKcomp G m)])
          _ = (2 * C_const (tower hKcomp G m)) * (tower hKcomp G (m + 1)).δ := by ring
          _ ≤ (2 * C_const (tower hKcomp G m)) *
                (γ_next m (tower hKcomp G m) / (2 * C_const (tower hKcomp G m))) :=
              mul_le_mul_of_nonneg_left hδ_γ hC_pos.le
          _ = γ_next m (tower hKcomp G m) := mul_div_cancel₀ _ hC_pos.ne'
      have hmin : min 1 (γ_next m (tower hKcomp G m)) = γ_next m (tower hKcomp G m) :=
        min_eq_right (γ_next_le_one m (tower hKcomp G m))
      change ‖Polynomial.aeval (A_lim hKcomp G) q - Polynomial.aeval (R_op hKcomp G m) q‖ ≤
        min 1 (γ_next m (tower hKcomp G m))
      rw [hmin]
      exact hlip.trans hbound

lemma A_lim_isTransitive (hKcomp : IsCompact K) (G : GeometryData K) :
    IsTransitive (A_lim hKcomp G) :=
  (mainMarkedTowerData hKcomp G).isTransitive

end Tower

end MainConstruction

/-! ### Exported Main Theorems and Corollaries -/

/-- **Theorem 1.1, `(2) ⇒ (3)` (100% UNCONDITIONAL)**:
On any separable infinite-dimensional complex Hilbert space `H`, for every nonempty compact
connected set `K ⊆ 𝔻̄` not containing `𝕋`, there exists a transitive `C₀₀` contraction `A` on `H`
with `σ(A) = σ_e(A) = K`. -/
theorem exists_transitive_C00_contraction_with_spectrum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {K : Set ℂ} (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconn : IsConnected K)
    (hKdisc : K ⊆ closedUnitDisc) (hKcirc : ¬ unitCircle ⊆ K) :
    ∃ A : H →L[ℂ] H,
      IsContraction A ∧ IsC00 A ∧ IsTransitive A ∧
      spectrum ℂ A = K ∧ essentialSpectrum A = K := by
  obtain ⟨G⟩ := exists_geometryData hKne hKcomp hKconn hKdisc hKcirc
  obtain ⟨hspec, hess, hc00⟩ := MainConstruction.A_lim_prop_limit hKcomp G
  have hcontr : IsContraction (MainConstruction.A_lim hKcomp G) :=
    MainConstruction.A_lim_isContraction hKcomp G
  have htr : IsTransitive (MainConstruction.A_lim hKcomp G) :=
    MainConstruction.A_lim_isTransitive hKcomp G
  obtain ⟨U⟩ := exists_unitary_equiv (MainConstruction.H_lim hKcomp G)
    (MainConstruction.H_lim_not_finiteDimensional hKcomp G) H hinf
  refine ⟨unitaryConj U (MainConstruction.A_lim hKcomp G),
    isContraction_unitaryConj hcontr U,
    isC00_unitaryConj hc00 U,
    isTransitive_unitaryConj htr U, ?_, ?_⟩
  · rw [spectrum_unitaryConj, hspec]
  · rw [essentialSpectrum_unitaryConj, hess]

/-- **Theorem 1.1 (Full classification `(1) ↔ (2) ↔ (3)`)**:
On any separable infinite-dimensional complex Hilbert space `H`, assuming `RieszConnectedness H`
and `BCPTheorem H`, a subset `K ⊆ ℂ` is the spectrum of a transitive contraction on `H` if and
only if `K` is nonempty, compact, connected, contained in `𝔻̄`, and does not contain `𝕋`, if and
only if `K = σ(A) = σ_e(A)` for a transitive `C₀₀` contraction `A` on `H`. -/
theorem thm_main
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    (hRiesz : RieszConnectedness H) (hBCP : BCPTheorem H) (K : Set ℂ) :
    ((∃ T : H →L[ℂ] H, IsContraction T ∧ IsTransitive T ∧ spectrum ℂ T = K) ↔
     (K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧ K ⊆ closedUnitDisc ∧ ¬ unitCircle ⊆ K)) ∧
    ((K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧ K ⊆ closedUnitDisc ∧ ¬ unitCircle ⊆ K) ↔
     (∃ A : H →L[ℂ] H, IsContraction A ∧ IsC00 A ∧ IsTransitive A ∧
       spectrum ℂ A = K ∧ essentialSpectrum A = K)) := by
  have : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hinf inferInstance
  have h12 : (∃ T : H →L[ℂ] H, IsContraction T ∧ IsTransitive T ∧ spectrum ℂ T = K) →
      (K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧ K ⊆ closedUnitDisc ∧ ¬ unitCircle ⊆ K) := by
    rintro ⟨T, hcontr, htr, rfl⟩
    exact ⟨IsContraction.spectrum_nonempty T,
      IsContraction.spectrum_isCompact T,
      hRiesz.isConnected_spectrum ‹Nontrivial H› T htr,
      hcontr.spectrum_subset_closedUnitDisc,
      fun hsub => hBCP.not_transitive T hcontr hsub htr⟩
  have h23 : (K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧ K ⊆ closedUnitDisc ∧ ¬ unitCircle ⊆ K) →
      (∃ A : H →L[ℂ] H, IsContraction A ∧ IsC00 A ∧ IsTransitive A ∧
        spectrum ℂ A = K ∧ essentialSpectrum A = K) := by
    rintro ⟨hKne, hKcomp, hKconn, hKdisc, hKcirc⟩
    exact exists_transitive_C00_contraction_with_spectrum hinf hKne hKcomp hKconn hKdisc hKcirc
  have h31 : (∃ A : H →L[ℂ] H, IsContraction A ∧ IsC00 A ∧ IsTransitive A ∧
        spectrum ℂ A = K ∧ essentialSpectrum A = K) →
      (∃ T : H →L[ℂ] H, IsContraction T ∧ IsTransitive T ∧ spectrum ℂ T = K) := by
    rintro ⟨A, hcontr, _, htr, hspec, _⟩
    exact ⟨A, hcontr, htr, hspec⟩
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 h3)⟩⟩

/-- **Corollary 8.1 (Negative answer to Halmos's third problem)**:
On any separable infinite-dimensional complex Hilbert space `H`, given `FoiasPearcyTransfer H`,
there exists a boundedly invertible contraction `T` on `H` that admits a nontrivial closed
invariant subspace while `T⁻¹` is transitive. -/
theorem cor_halmos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    (hFP : FoiasPearcyTransfer H) :
    ∃ (T Tinv : H →L[ℂ] H),
      IsContraction T ∧
      T * Tinv = 1 ∧ Tinv * T = 1 ∧
      (∃ M : Submodule ℂ H, IsClosedInvariant T M ∧ M ≠ ⊥ ∧ M ≠ ⊤) ∧
      IsTransitive Tinv := by
  let K : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
  have hKne : K.Nonempty := ⟨0, 0, ⟨le_rfl, zero_le_one⟩, Complex.ofReal_zero⟩
  have hKcomp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKconn : IsConnected K :=
    (isConnected_Icc zero_le_one).image Complex.ofReal Complex.continuous_ofReal.continuousOn
  have hKdisc : K ⊆ closedUnitDisc := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedUnitDisc, Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact hx.2
  have hKcirc : ¬ unitCircle ⊆ K := by
    intro hsub
    have hmem : (-1 : ℂ) ∈ K := hsub (by simp [mem_unitCircle])
    rcases hmem with ⟨x, hx, hxeq⟩
    have hre := congrArg Complex.re hxeq
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
    linarith [hx.1]
  obtain ⟨A, hA_contr, _, hA_tr, hA_spec, _⟩ :=
    exists_transitive_C00_contraction_with_spectrum hinf hKne hKcomp hKconn hKdisc hKcirc
  exact cor_halmos_from_interval hA_contr hA_tr hA_spec hFP

/-- **Corollary 8.2 (Singleton spectrum and accretive generators, 100% UNCONDITIONAL)**:
On any separable infinite-dimensional complex Hilbert space `H`, there exists a bounded
accretive quasinilpotent transitive operator `Q` whose exponential semigroup `(e^{-sQ})_{s≥0}`
is norm-continuous and contractive with `‖e^{-sQ}‖ = 1` for all `s ≥ 0`, transitive with
spectrum `{1}` for all `s > 0`, and satisfies `e^{-sQ} x → 0` and `(e^{-sQ})† x → 0` as
`s → ∞` for every `x ∈ H`. -/
theorem cor_accretive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ (Q : H →L[ℂ] H),
      let S : ℝ → (H →L[ℂ] H) := fun s => NormedSpace.exp ((-(s : ℂ)) • Q)
      (∀ x : H, 0 ≤ (inner ℂ x (Q x)).re) ∧
      spectrum ℂ Q = {0} ∧
      IsTransitive Q ∧
      Continuous S ∧
      (∀ s : ℝ, 0 ≤ s → ‖S s‖ = 1) ∧
      (∀ s : ℝ, 0 < s → IsTransitive (S s) ∧ spectrum ℂ (S s) = {1}) ∧
      (∀ x : H, Tendsto (fun s : ℝ => S s x) atTop (nhds 0) ∧
                Tendsto (fun s : ℝ => (ContinuousLinearMap.adjoint (S s)) x) atTop (nhds 0)) := by
  have : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hinf inferInstance
  let K : Set ℂ := {1}
  have hKne : K.Nonempty := Set.singleton_nonempty 1
  have hKcomp : IsCompact K := isCompact_singleton
  have hKconn : IsConnected K := isConnected_singleton
  have hKdisc : K ⊆ closedUnitDisc := by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, mem_closedUnitDisc, norm_one]
  have hKcirc : ¬ unitCircle ⊆ K := by
    intro hsub
    have hmem : (-1 : ℂ) ∈ K := hsub (by simp [mem_unitCircle])
    rw [Set.mem_singleton_iff] at hmem
    norm_num at hmem
  obtain ⟨A, hA_contr, hA_c00, hA_tr, hA_spec, _⟩ :=
    exists_transitive_C00_contraction_with_spectrum hinf hKne hKcomp hKconn hKdisc hKcirc
  obtain ⟨hacc, hQspec, _, hQtr, hScont, hSnorm, hStr, hSc00⟩ :=
    cor_accretive_from_singleton hA_contr hA_c00 hA_tr hA_spec
  exact ⟨1 - A, hacc, hQspec, hQtr, hScont, hSnorm, hStr, hSc00⟩

/-- **Section 10.2 (Non-closedness of the set of transitive contractions)**:
On any separable infinite-dimensional complex Hilbert space `H`, given `BCPTheorem H`,
the set of transitive contractions `{T : H →L[ℂ] H | IsContraction T ∧ IsTransitive T}` is
not closed in the operator norm topology. -/
theorem cor_transitive_contractions_not_norm_closed
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    (hBCP : BCPTheorem H) :
    ¬ IsClosed {T : H →L[ℂ] H | IsContraction T ∧ IsTransitive T} := by
  let K : Set ℂ := {z ∈ unitCircle | 0 ≤ z.re}
  have hKeq : K = {z : ℂ | (1 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ 0 ≤ z.re} := by
    ext z
    simp only [K, Set.mem_ofPred_eq, mem_unitCircle]
    constructor
    · rintro ⟨hz, hre⟩; exact ⟨hz.ge, hz.le, hre⟩
    · rintro ⟨h1, h2, hre⟩; exact ⟨le_antisymm h2 h1, hre⟩
  have hKconn : IsConnected K := by
    rw [hKeq]; exact isConnected_halfAnnulusInner zero_lt_one le_rfl
  have hKne : K.Nonempty := hKconn.nonempty
  have hKcomp : IsCompact K := by
    rw [hKeq]; exact isCompact_halfAnnulusInner
  have hKdisc : K ⊆ closedUnitDisc := by
    intro z hz
    exact mem_closedUnitDisc.mpr (mem_unitCircle.mp hz.1).le
  have hKcirc : ¬ unitCircle ⊆ K := by
    intro hsub
    have hmem : (-1 : ℂ) ∈ K := hsub (by simp [mem_unitCircle])
    have hre : 0 ≤ (-1 : ℂ).re := hmem.2
    norm_num at hre
  obtain ⟨A, hA_contr, _, hA_tr, hA_spec, _⟩ :=
    exists_transitive_C00_contraction_with_spectrum hinf hKne hKcomp hKconn hKdisc hKcirc
  exact not_isClosed_transitive_contractions hA_contr hA_tr hA_spec hBCP.not_transitive

end SpectraTransitive
