import SpectraTransitive.Defs
import SpectraTransitive.PeakInterpolation
import SpectraTransitive.FiniteExtension
import SpectraTransitive.InductiveLimit
import SpectraTransitive.MarkedSeparation
import SpectraTransitive.HilbertTransfer
import SpectraTransitive.ExternalTheorems
import SpectraTransitive.InverseTransitivity

/-!
# Section 8.3: Contractive Realization on a Half-Annulus (Proposition 8.3)

This module formalizes Section 8.3 (**Proposition 8.3**) of
*Spectra of Transitive Contractions and Halmos's Third Problem*:

For every `0 < ρ < 1`, there exists a boundedly invertible contraction `A` on any separable
infinite-dimensional complex Hilbert space `H` (with inverse `Ainv`) such that:
- `σ(A) = σ_e(A) = K_ρ = {z ∈ ℂ : ρ ≤ ‖z‖ ≤ 1, Re z ≥ 0}`
- `‖A‖ ≤ 1`, `‖ρ A⁻¹‖ ≤ 1`, and `A ∈ C₀₀`
- Both `A` and `A⁻¹` are transitive
- Assuming `BCPTheorem H`, for every integer `k ≥ 2`, neither `A ^ k` nor `Ainv ^ k` is transitive.

We export:
1. `prop_annulus_unconditional`: 100% unconditional realization of all properties except the
   higher-power non-transitivity.
2. `prop_annulus`: full Proposition 8.3 adding higher positive and negative powers via `BCPTheorem H`.
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace BigOperators
open Filter Metric Set Polynomial ContinuousLinearMap

namespace SpectraTransitive

section HalfAnnulusHelpers

/-- Fixed center `a = i * (1 + ρ) / 2` for the half-annulus `K_ρ`. -/
def annulusCenter (ρ : ℝ) : ℂ :=
  Complex.I * (((1 + ρ) / 2 : ℝ) : ℂ)

lemma norm_annulusCenter {ρ : ℝ} (hρ0 : 0 < ρ) :
    ‖annulusCenter ρ‖ = (1 + ρ) / 2 := by
  dsimp only [annulusCenter]
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- Explicit nilpotent resolvent: if `t ^ d = 0` and `r ≤ ‖z - a‖` (`0 < r`), then
`z • 1 - (a • 1 + t)` has a two-sided inverse bounded in norm by
`∑ k ∈ Finset.range d, (r⁻¹) ^ (k + 1) * ‖t ^ k‖`. -/
lemma nilpotent_resolvent_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a : ℂ) {t : E →L[ℂ] E} {d : ℕ} (htd : t ^ d = 0)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hza : r ≤ ‖z - a‖) :
    ∃ S : E →L[ℂ] E,
      (z • (1 : E →L[ℂ] E) - (a • (1 : E →L[ℂ] E) + t)) * S = 1 ∧
      S * (z • (1 : E →L[ℂ] E) - (a • (1 : E →L[ℂ] E) + t)) = 1 ∧
      ‖S‖ ≤ ∑ k ∈ Finset.range d, (r⁻¹) ^ (k + 1) * ‖t ^ k‖ := by
  have hza_pos : 0 < ‖z - a‖ := lt_of_lt_of_le hr hza
  have hza_ne : z - a ≠ 0 := norm_pos_iff.mp hza_pos
  let c : ℂ := (z - a)⁻¹
  let X : E →L[ℂ] E := c • t
  let S : E →L[ℂ] E := ∑ k ∈ Finset.range d, ((z - a) ^ (k + 1))⁻¹ • (t ^ k)
  have hS_eq : S = c • ∑ k ∈ Finset.range d, X ^ k := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [X, c]
    rw [smul_pow, smul_smul, ← inv_pow, ← pow_succ']
  have hsub_eq : z • (1 : E →L[ℂ] E) - (a • (1 : E →L[ℂ] E) + t) =
      (z - a) • ((1 : E →L[ℂ] E) - X) := by
    rw [smul_sub, sub_smul, smul_smul, mul_inv_cancel₀ hza_ne, one_smul]
    abel
  have hXd : X ^ d = 0 := by
    dsimp only [X]
    rw [smul_pow, htd, smul_zero]
  have hleft_geom : ∀ n : ℕ, ((1 : E →L[ℂ] E) - X) * (∑ k ∈ Finset.range n, X ^ k) = 1 - X ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  have hright_geom : ∀ n : ℕ, (∑ k ∈ Finset.range n, X ^ k) * ((1 : E →L[ℂ] E) - X) = 1 - X ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
      abel
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [hsub_eq, hS_eq, smul_mul_smul_comm, mul_inv_cancel₀ hza_ne, one_smul,
      hleft_geom d, hXd, sub_zero]
  · rw [hsub_eq, hS_eq, smul_mul_smul_comm, inv_mul_cancel₀ hza_ne, one_smul,
      hright_geom d, hXd, sub_zero]
  · calc ‖S‖ ≤ ∑ k ∈ Finset.range d, ‖((z - a) ^ (k + 1))⁻¹ • (t ^ k)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range d, (‖z - a‖⁻¹) ^ (k + 1) * ‖t ^ k‖ := by
          apply Finset.sum_congr rfl
          intro k _
          rw [norm_smul, norm_inv, norm_pow, inv_pow]
      _ ≤ ∑ k ∈ Finset.range d, (r⁻¹) ^ (k + 1) * ‖t ^ k‖ := by
          apply Finset.sum_le_sum
          intro k _
          have hinv : ‖z - a‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hza
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv (k + 1)) (norm_nonneg _)

/-- Dimension lower bound for one extension step using the two orthogonal marked inclusions. -/
lemma finrank_extension_next_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E]
    {a c : ℂ} {t : E →L[ℂ] E} {P : Set ℂ} {qZ : ℕ} {Z : Fin qZ → ℂ} {γ δ : ℝ}
    (res : ExtensionStepResult a c t P Z γ δ) :
    2 * Module.finrank ℂ E ≤ Module.finrank ℂ res.E_next := by
  have : FiniteDimensional ℂ res.E_next := res.E_next_finiteDimensional
  let f : (E × E) →ₗ[ℂ] res.E_next :=
    { toFun := fun p => res.J_minus p.1 + res.J_plus p.2
      map_add' := fun p q => by simp [map_add]; abel
      map_smul' := fun r p => by simp [map_smul] }
  have hf_inj : Function.Injective f := by
    intro p q hpq
    have hsub : res.J_minus (p.1 - q.1) + res.J_plus (p.2 - q.2) = 0 := by
      have h0 : f (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      simpa [f] using h0
    have horth : inner ℂ (res.J_minus (p.1 - q.1)) (res.J_plus (p.2 - q.2)) = 0 :=
      oldBlockInclMinus_inner_plus res.nF res.D res.hD (p.1 - q.1) (p.2 - q.2)
    have hsq : ‖res.J_minus (p.1 - q.1)‖ ^ 2 + ‖res.J_plus (p.2 - q.2)‖ ^ 2 = 0 := by
      have h1 : ‖res.J_minus (p.1 - q.1) + res.J_plus (p.2 - q.2)‖ ^ 2 =
          ‖res.J_minus (p.1 - q.1)‖ ^ 2 + ‖res.J_plus (p.2 - q.2)‖ ^ 2 := by
        rw [@norm_add_sq ℂ, horth]; simp
      rw [← h1, hsub, norm_zero, zero_pow (by norm_num)]
    have h1 : ‖res.J_minus (p.1 - q.1)‖ = 0 := by
      nlinarith [norm_nonneg (res.J_minus (p.1 - q.1)), norm_nonneg (res.J_plus (p.2 - q.2))]
    have h2 : ‖res.J_plus (p.2 - q.2)‖ = 0 := by
      nlinarith [norm_nonneg (res.J_minus (p.1 - q.1)), norm_nonneg (res.J_plus (p.2 - q.2))]
    rw [res.J_minus.norm_map] at h1
    rw [res.J_plus.norm_map] at h2
    exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp h1)) (sub_eq_zero.mp (norm_eq_zero.mp h2))
  have hle := LinearMap.finrank_le_finrank_of_injective hf_inj
  rw [Module.finrank_prod] at hle
  omega

/-- Strict contraction power decay: if `‖A‖ < 1`, there exists `k ≥ max m 1` with
`‖A‖ ^ k ≤ 2 ^ (-m - 1)`. -/
lemma exists_pow_le_half_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (hA : ‖A‖ < 1) (m : ℕ) :
    ∃ k : ℕ, m ≤ k ∧ 1 ≤ k ∧ ‖A‖ ^ k ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := by
  have htend : Tendsto (fun k : ℕ => ‖A‖ ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) hA
  have hε : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ) - 1) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ((2 : ℝ) ^ (-(m : ℤ) - 1)) hε
  let k := max (max m 1) N
  refine ⟨k, le_trans (le_max_left m 1) (le_max_left _ N),
    le_trans (le_max_right m 1) (le_max_left _ N), ?_⟩
  have hk := hN k (le_max_right _ N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg A) k)] at hk
  exact hk.le

end HalfAnnulusHelpers

section AnnulusTowerConstruction

/-- Stage-`m` data for the half-annulus inductive construction (Proposition 8.3). -/
structure AnnulusStage (ρ : ℝ) (m : ℕ) where
  E : Type
  instNorm : NormedAddCommGroup E
  instIPS : InnerProductSpace ℂ E
  instFin : FiniteDimensional ℂ E
  instNontriv : Nontrivial E
  t : E →L[ℂ] E
  t_cyclic : IsCyclicNilpotent t
  A_norm_lt : ‖annulusCenter ρ • (1 : E →L[ℂ] E) + t‖ < 1
  s : ℝ
  hs_gt : ρ < s
  A_lower : ∀ x : E, s * ‖x‖ ≤ ‖(annulusCenter ρ • (1 : E →L[ℂ] E) + t) x‖
  μ : ℝ
  hμ_pos : 0 < μ
  μ_min : ℝ
  hμ_min_pos : 0 < μ_min
  hμ_min_le : μ_min ≤ μ
  δ : ℝ
  hδ_pos : 0 < δ
  dim_ge : m + 1 ≤ Module.finrank ℂ E

attribute [instance] AnnulusStage.instNorm AnnulusStage.instIPS
  AnnulusStage.instFin AnnulusStage.instNontriv

/-- The stage-`m` strict contraction `A_m = a I + t_m`. -/
def AnnulusStage.A {ρ : ℝ} {m : ℕ} (st : AnnulusStage ρ m) : st.E →L[ℂ] st.E :=
  annulusCenter ρ • (1 : st.E →L[ℂ] st.E) + st.t

/-- Initial stage `m = 0` on `E₀ = ℂ` with `A₀ = a I`, `t₀ = 0`, `s₀ = (1 + ρ) / 2 > ρ`. -/
def initialAnnulusStage {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : AnnulusStage ρ 0 where
  E := ℂ
  instNorm := inferInstance
  instIPS := inferInstance
  instFin := inferInstance
  instNontriv := inferInstance
  t := 0
  t_cyclic := by
    refine ⟨⟨1, pow_one 0⟩, ⟨1, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    have h1 : (1 : ℂ) ∈ Set.range (fun k : ℕ => ((0 : ℂ →L[ℂ] ℂ) ^ k) (1 : ℂ)) :=
      ⟨0, by simp⟩
    have hz : z = z • (1 : ℂ) := by simp
    rw [hz]
    exact Submodule.smul_mem _ z (Submodule.subset_span h1)
  A_norm_lt := by
    rw [add_zero, norm_smul, norm_annulusCenter hρ0]
    have hone : ‖(1 : ℂ →L[ℂ] ℂ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc ((1 + ρ) / 2) * ‖(1 : ℂ →L[ℂ] ℂ)‖ ≤ ((1 + ρ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left hone (by linarith)
      _ = (1 + ρ) / 2 := mul_one _
      _ < 1 := by linarith
  s := (1 + ρ) / 2
  hs_gt := by linarith
  A_lower := fun x => by
    rw [add_zero, smul_apply, one_apply_eq_self, norm_smul, norm_annulusCenter hρ0]
  μ := 1
  hμ_pos := zero_lt_one
  μ_min := 1
  hμ_min_pos := zero_lt_one
  hμ_min_le := le_rfl
  δ := 1
  hδ_pos := zero_lt_one
  dim_ge := by simp

/-- Complete bundle of objects produced in moving from stage `m` to stage `m + 1`. -/
structure AnnulusStepBundle (ρ : ℝ) (m : ℕ) (st : AnnulusStage ρ m) where
  ε : ℝ
  hε_pos : 0 < ε
  hP_comp : IsCompact (halfAnnulusInner ρ ε)
  hP_conn : IsConnected (halfAnnulusInner ρ ε)
  hP_sub_K : halfAnnulusInner ρ ε ⊆ halfAnnulus ρ
  hP_sub_disc : halfAnnulusInner ρ ε ⊆ unitDisc
  ha_mem_P : annulusCenter ρ ∈ halfAnnulusInner ρ ε
  hP_lower : ∀ z ∈ halfAnnulusInner ρ ε, ρ + ε ≤ ‖z‖
  qZ : ℕ
  Z : Fin qZ → ℂ
  hZ_mem_P : ∀ j : Fin qZ, Z j ∈ halfAnnulusInner ρ ε
  hZ_net : ∀ z ∈ halfAnnulus ρ, ∃ j : Fin qZ, ‖z - Z j‖ < (2 : ℝ) ^ (-(m : ℤ) - 4)
  γ_next : ℝ
  hγ_eq : γ_next = (2 : ℝ) ^ (-(m : ℤ) - 3) * st.μ_min
  hγ_pos : 0 < γ_next
  q_trans : (st.E →L[ℂ] st.E) → Polynomial ℂ
  L_q : ℝ
  hL_q_pos : 0 < L_q
  hq_trans : ∀ U ∈ nilpBall st.t,
    Polynomial.aeval st.A (q_trans U) = U ∧
    (∀ z ∈ halfAnnulus ρ, ‖(q_trans U).eval z‖ ≤ 1 / 4) ∧
    polyLipConst 1 (q_trans U) ≤ L_q
  d_nilp : ℕ
  ht_nilp : st.t ^ d_nilp = 0
  B_res : ℝ
  hB_res_pos : 0 < B_res
  hB_res_ge_sum : (∑ k ∈ Finset.range d_nilp, ((2 : ℝ) ^ m) ^ (k + 1) * ‖st.t ^ k‖) ≤ B_res
  hB_res_ge_pow : (2 : ℝ) ^ m ≤ B_res
  k_pow : ℕ
  hk_ge_m : m ≤ k_pow
  hk_ge_one : 1 ≤ k_pow
  hk_decay : ‖st.A‖ ^ k_pow ≤ (2 : ℝ) ^ (-(m : ℤ) - 1)
  δ_next : ℝ
  hδ_pos : 0 < δ_next
  hδ_half : δ_next ≤ st.δ / 2
  hδ_trans : 2 * L_q * δ_next ≤ min 1 γ_next
  hδ_res : B_res * (2 * δ_next) < 1
  hδ_c00 : 2 * (k_pow : ℝ) * δ_next ≤ (2 : ℝ) ^ (-(m : ℤ) - 1)
  hδ_lo_s : δ_next ≤ (st.s - ρ) / 2
  hδ_lo_ε : δ_next ≤ ε / 2
  res : ExtensionStepResult (annulusCenter ρ) (annulusCenter ρ) st.t
    (halfAnnulusInner ρ ε) Z γ_next δ_next

/-- Extract the next stage `AnnulusStage ρ (m + 1)` from `AnnulusStepBundle ρ m st`. -/
def AnnulusStepBundle.toNextStage {ρ : ℝ} (hρ0 : 0 < ρ) {m : ℕ} {st : AnnulusStage ρ m}
    (b : AnnulusStepBundle ρ m st) : AnnulusStage ρ (m + 1) where
  E := b.res.E_next
  instNorm := inferInstance
  instIPS := inferInstance
  instFin := b.res.E_next_finiteDimensional
  instNontriv := b.res.E_next_nontrivial
  t := b.res.t_next
  t_cyclic := b.res.t_next_cyclic
  A_norm_lt := b.res.A_next_norm_lt_one
  s := min st.s (ρ + b.ε) - b.δ_next
  hs_gt := by
    have h1 : b.δ_next ≤ (min st.s (ρ + b.ε) - ρ) / 2 := by
      rcases le_total st.s (ρ + b.ε) with hle | hle
      · rw [min_eq_left hle]; exact b.hδ_lo_s
      · rw [min_eq_right hle]; linarith [b.hδ_lo_ε]
    have h2 : ρ < min st.s (ρ + b.ε) := lt_min st.hs_gt (by linarith [b.hε_pos])
    linarith
  A_lower := by
    intro v
    set r : ℝ := min st.s (ρ + b.ε)
    have hr_nn : 0 ≤ r := le_min (le_trans hρ0.le st.hs_gt.le) (by linarith [b.hε_pos])
    have hA_r : ∀ x : st.E, r * ‖x‖ ≤ ‖st.A x‖ := fun x =>
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg x)) (st.A_lower x)
    have hDF_r : ∀ y : b.res.F, r * ‖y‖ ≤ ‖b.res.DF y‖ := fun y =>
      b.res.DF_lower_bound hr_nn (fun z hz => le_trans (min_le_right _ _) (b.hP_lower z hz)) y
    have hblock := piBlockDiag_prodDiagCLM_lower_bound st.A b.res.DF b.res.D hr_nn hA_r hDF_r v
    have hdiff : ‖(annulusCenter ρ • (1 : b.res.E_next →L[ℂ] b.res.E_next) + b.res.t_next) v -
        piBlockDiag (prodDiagCLM st.A b.res.DF) b.res.D v‖ ≤ b.δ_next * ‖v‖ := by
      have h1 := ContinuousLinearMap.le_opNorm
        ((annulusCenter ρ • (1 : b.res.E_next →L[ℂ] b.res.E_next) + b.res.t_next) -
          piBlockDiag (prodDiagCLM st.A b.res.DF) b.res.D) v
      exact h1.trans (mul_le_mul_of_nonneg_right b.res.A_next_close (norm_nonneg v))
    have htri : ‖piBlockDiag (prodDiagCLM st.A b.res.DF) b.res.D v‖ ≤
        ‖(annulusCenter ρ • (1 : b.res.E_next →L[ℂ] b.res.E_next) + b.res.t_next) v‖ +
        ‖(annulusCenter ρ • (1 : b.res.E_next →L[ℂ] b.res.E_next) + b.res.t_next) v -
          piBlockDiag (prodDiagCLM st.A b.res.DF) b.res.D v‖ := by
      have h := norm_add_le
        ((annulusCenter ρ • (1 : b.res.E_next →L[ℂ] b.res.E_next) + b.res.t_next) v)
        (piBlockDiag (prodDiagCLM st.A b.res.DF) b.res.D v -
          (annulusCenter ρ • (1 : b.res.E_next →L[ℂ] b.res.E_next) + b.res.t_next) v)
      rw [add_sub_cancel, norm_sub_rev] at h
      exact h
    have hgoal : (r - b.δ_next) * ‖v‖ = r * ‖v‖ - b.δ_next * ‖v‖ := sub_mul r b.δ_next ‖v‖
    linarith
  μ := b.res.μ_next
  hμ_pos := b.res.hμ_pos
  μ_min := min st.μ_min b.res.μ_next
  hμ_min_pos := lt_min st.hμ_min_pos b.res.hμ_pos
  hμ_min_le := min_le_right _ _
  δ := b.δ_next
  hδ_pos := b.hδ_pos
  dim_ge := by
    have hfin := finrank_extension_next_ge b.res
    have hst := st.dim_ge
    omega

/-- Construct the stage `m → m + 1` extension bundle for `halfAnnulus ρ`. -/
def makeStepBundle {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m : ℕ}
    (st : AnnulusStage ρ m) : AnnulusStepBundle ρ m st := by
  classical
  have hgeom := exists_annulus_geometry_step hρ0 hρ1
  dsimp only at hgeom
  obtain ⟨ha_mem, _, _, hb_path, hpeak, hsteps⟩ := hgeom
  have hKcomp : IsCompact (halfAnnulus ρ) := (halfAnnulus_admissible hρ0 hρ1).2.1
  -- 1. Choose inner half-annulus `P_m = halfAnnulusInner ρ ε ⊆ halfAnnulus ρ`.
  have hstepm := hsteps m
  let ε : ℝ := hstepm.choose
  obtain ⟨hε_pos, _, hP_comp, hP_conn, hP_sub_K, hP_sub_disc, ha_mem_P, hP_lower, _, hK_to_P⟩ :=
    hstepm.choose_spec
  -- 2. Extract finite net `Z` in `P_m` covering `halfAnnulus ρ` within `< 2^(-m-4)`.
  have hnet_ex := exists_finite_net_in_set hKcomp (r := (2 : ℝ) ^ (-(m : ℤ) - 4))
    (by positivity) hK_to_P
  let qZ : ℕ := hnet_ex.choose
  let Z : Fin qZ → ℂ := hnet_ex.choose_spec.choose
  have hZ_mem_P : ∀ j : Fin qZ, Z j ∈ halfAnnulusInner ρ ε := hnet_ex.choose_spec.choose_spec.1
  have hZ_net : ∀ z ∈ halfAnnulus ρ, ∃ j : Fin qZ, ‖z - Z j‖ < (2 : ℝ) ^ (-(m : ℤ) - 4) :=
    hnet_ex.choose_spec.choose_spec.2
  -- 3. Splitting tolerance `γ_{m+1} = 2^(-m-3) * μ_min m`.
  let γ_next : ℝ := (2 : ℝ) ^ (-(m : ℤ) - 3) * st.μ_min
  have hγ_pos : 0 < γ_next := mul_pos (by positivity) st.hμ_min_pos
  -- 4. Transfer polynomial family `q_trans` on `nilpBall st.t` with `sup_{K_ρ} ≤ 1/4`.
  have hq_ex := polynomial_interpolation st.t st.t_cyclic.1 hKcomp ha_mem hb_path hpeak
    (c := annulusCenter ρ) (by norm_num : (0 : ℝ) < 1 / 4)
  let D_q : ℕ := hq_ex.choose
  let M_q : ℝ := hq_ex.choose_spec.choose
  let q_trans : (st.E →L[ℂ] st.E) → Polynomial ℂ := hq_ex.choose_spec.choose_spec.choose
  have hM_q_nn : 0 ≤ M_q := hq_ex.choose_spec.choose_spec.choose_spec.1
  have hq_spec := hq_ex.choose_spec.choose_spec.choose_spec.2
  let L_q : ℝ := ((D_q + 1 : ℕ) : ℝ) * (D_q : ℝ) * M_q + 1
  have hL_q_pos : 0 < L_q := by
    have : 0 ≤ ((D_q + 1 : ℕ) : ℝ) * (D_q : ℝ) * M_q := by positivity
    dsimp [L_q]; linarith
  have hq_trans : ∀ U ∈ nilpBall st.t,
      Polynomial.aeval st.A (q_trans U) = U ∧
      (∀ z ∈ halfAnnulus ρ, ‖(q_trans U).eval z‖ ≤ 1 / 4) ∧
      polyLipConst 1 (q_trans U) ≤ L_q := by
    intro U hU
    obtain ⟨hdeg, hcoeff, haeval, _, hsup⟩ := hq_spec U hU
    refine ⟨haeval, hsup, ?_⟩
    have hlip := polyLipConst_le_of_deg_coeff le_rfl hM_q_nn hdeg hcoeff
    simp only [one_pow, mul_one] at hlip
    dsimp [L_q]; linarith
  -- 5. Nilpotent resolvent bound `B_res` on `{z : dist(z, K_ρ) ≥ 2^(-m)}`.
  let d_nilp : ℕ := st.t_cyclic.1.choose
  have ht_nilp : st.t ^ d_nilp = 0 := st.t_cyclic.1.choose_spec
  let B_res : ℝ := (∑ k ∈ Finset.range d_nilp, ((2 : ℝ) ^ m) ^ (k + 1) * ‖st.t ^ k‖) + (2 : ℝ) ^ m + 1
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range d_nilp, ((2 : ℝ) ^ m) ^ (k + 1) * ‖st.t ^ k‖ :=
    Finset.sum_nonneg (fun k _ => by positivity)
  have hB_res_pos : 0 < B_res := by dsimp [B_res]; positivity
  have hB_res_ge_sum : (∑ k ∈ Finset.range d_nilp, ((2 : ℝ) ^ m) ^ (k + 1) * ‖st.t ^ k‖) ≤ B_res := by
    dsimp [B_res]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  have hB_res_ge_pow : (2 : ℝ) ^ m ≤ B_res := by dsimp [B_res]; linarith
  -- 6. Power decay exponent `k_pow ≥ max m 1` with `‖A_m‖ ^ k_pow ≤ 2^(-m-1)`.
  have hk_ex := exists_pow_le_half_pow st.A st.A_norm_lt m
  let k_pow : ℕ := hk_ex.choose
  have hk_ge_m : m ≤ k_pow := hk_ex.choose_spec.1
  have hk_ge_one : 1 ≤ k_pow := hk_ex.choose_spec.2.1
  have hk_decay : ‖st.A‖ ^ k_pow ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := hk_ex.choose_spec.2.2
  have hk_pos : (0 : ℝ) < (k_pow : ℝ) := Nat.cast_pos.mpr (by omega)
  -- 7. Choose `δ_{m+1}` satisfying all Section 6 + lower-bound budgets simultaneously.
  let δ_next : ℝ :=
    min (st.δ / 2)
      (min ((min 1 γ_next) / (2 * L_q))
        (min (1 / (4 * B_res))
          (min ((2 : ℝ) ^ (-(m : ℤ) - 2) / (k_pow : ℝ))
            (min ((st.s - ρ) / 2) (ε / 2)))))
  have hmin1γ_pos : 0 < min 1 γ_next := lt_min zero_lt_one hγ_pos
  have hδ_pos : 0 < δ_next :=
    lt_min (half_pos st.hδ_pos)
      (lt_min (div_pos hmin1γ_pos (by positivity))
        (lt_min (by positivity)
          (lt_min (by positivity)
            (lt_min (half_pos (sub_pos.mpr st.hs_gt)) (half_pos hε_pos)))))
  have hδ_half : δ_next ≤ st.δ / 2 := min_le_left _ _
  have hδ_trans : 2 * L_q * δ_next ≤ min 1 γ_next := by
    have h1 : δ_next ≤ (min 1 γ_next) / (2 * L_q) := (min_le_right _ _).trans (min_le_left _ _)
    calc 2 * L_q * δ_next ≤ 2 * L_q * ((min 1 γ_next) / (2 * L_q)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = min 1 γ_next := by field_simp [hL_q_pos.ne']
  have hδ_res : B_res * (2 * δ_next) < 1 := by
    have h1 : δ_next ≤ 1 / (4 * B_res) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc B_res * (2 * δ_next) ≤ B_res * (2 * (1 / (4 * B_res))) := by
          apply mul_le_mul_of_nonneg_left _ hB_res_pos.le
          linarith
      _ = 1 / 2 := by field_simp [hB_res_pos.ne']; ring
      _ < 1 := by norm_num
  have hδ_c00 : 2 * (k_pow : ℝ) * δ_next ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := by
    have h1 : δ_next ≤ (2 : ℝ) ^ (-(m : ℤ) - 2) / (k_pow : ℝ) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ) - 2) = (2 : ℝ) ^ (-(m : ℤ) - 1) := by
      rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    calc 2 * (k_pow : ℝ) * δ_next ≤ 2 * (k_pow : ℝ) * ((2 : ℝ) ^ (-(m : ℤ) - 2) / (k_pow : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (2 : ℝ) ^ (-(m : ℤ) - 2) := by field_simp [hk_pos.ne']
      _ = (2 : ℝ) ^ (-(m : ℤ) - 1) := h2
  have hδ_lo_s : δ_next ≤ (st.s - ρ) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδ_lo_ε : δ_next ≤ ε / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  -- 8. Interpolating family `f` for `extension_step` with `κ = γ_{m+1} / 8`.
  set κ : ℝ := γ_next / 8
  have hκ0 : 0 < κ := by dsimp [κ]; positivity
  have hκ : κ < γ_next / 4 := by dsimp [κ]; linarith
  have hf_ex := polynomial_interpolation st.t st.t_cyclic.1 hKcomp ha_mem hb_path hpeak
    (c := annulusCenter ρ) (half_pos hκ0)
  let Df : ℕ := hf_ex.choose
  let Mf : ℝ := hf_ex.choose_spec.choose
  let f : (st.E →L[ℂ] st.E) → Polynomial ℂ := hf_ex.choose_spec.choose_spec.choose
  have hMf : 0 ≤ Mf := hf_ex.choose_spec.choose_spec.choose_spec.1
  have hf_K := hf_ex.choose_spec.choose_spec.choose_spec.2
  have hf_P : ∀ U ∈ nilpBall st.t,
      (f U).natDegree ≤ Df ∧
      (∀ j, ‖(f U).coeff j‖ ≤ Mf) ∧
      Polynomial.aeval (annulusCenter ρ • (1 : st.E →L[ℂ] st.E) + st.t) (f U) = U ∧
      ((Polynomial.X - Polynomial.C (annulusCenter ρ)) ^ 2 ∣ f U) ∧
      (∀ z ∈ halfAnnulusInner ρ ε, ‖(f U).eval z‖ ≤ 3 * κ / 4) := by
    intro U hU
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf_K U hU
    refine ⟨h1, h2, h3, h4, fun z hz => ?_⟩
    exact (h5 z (hP_sub_K hz)).trans (by linarith)
  -- 9. Call `extension_step`.
  have hres_ne := extension_step st.t_cyclic st.A_norm_lt hP_comp hP_conn hP_sub_disc
    ha_mem_P ha_mem_P Z hZ_mem_P hγ_pos hδ_pos hκ0 hκ hMf f hf_P
  exact {
    ε := ε
    hε_pos := hε_pos
    hP_comp := hP_comp
    hP_conn := hP_conn
    hP_sub_K := hP_sub_K
    hP_sub_disc := hP_sub_disc
    ha_mem_P := ha_mem_P
    hP_lower := hP_lower
    qZ := qZ
    Z := Z
    hZ_mem_P := hZ_mem_P
    hZ_net := hZ_net
    γ_next := γ_next
    hγ_eq := rfl
    hγ_pos := hγ_pos
    q_trans := q_trans
    L_q := L_q
    hL_q_pos := hL_q_pos
    hq_trans := hq_trans
    d_nilp := d_nilp
    ht_nilp := ht_nilp
    B_res := B_res
    hB_res_pos := hB_res_pos
    hB_res_ge_sum := hB_res_ge_sum
    hB_res_ge_pow := hB_res_ge_pow
    k_pow := k_pow
    hk_ge_m := hk_ge_m
    hk_ge_one := hk_ge_one
    hk_decay := hk_decay
    δ_next := δ_next
    hδ_pos := hδ_pos
    hδ_half := hδ_half
    hδ_trans := hδ_trans
    hδ_res := hδ_res
    hδ_c00 := hδ_c00
    hδ_lo_s := hδ_lo_s
    hδ_lo_ε := hδ_lo_ε
    res := Classical.choice hres_ne
  }

/-- Recursive tower of stages `AnnulusStage ρ m` for `0 < ρ < 1`. -/
def annulusTower {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : ∀ m : ℕ, AnnulusStage ρ m
  | 0 => initialAnnulusStage hρ0 hρ1
  | m + 1 => (makeStepBundle hρ0 hρ1 (annulusTower hρ0 hρ1 m)).toNextStage hρ0

/-- The extension bundle at stage `m`. -/
def annulusStep {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    AnnulusStepBundle ρ m (annulusTower hρ0 hρ1 m) :=
  makeStepBundle hρ0 hρ1 (annulusTower hρ0 hρ1 m)

/-- The finite-dimensional Hilbert space `E_m` at stage `m`. -/
abbrev AnnulusE {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) : Type :=
  (annulusTower hρ0 hρ1 m).E

/-- Transition isometry `ι_m : E_m →ₗᵢ[ℂ] E_{m+1}`. -/
def annulusIota {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    AnnulusE hρ0 hρ1 m →ₗᵢ[ℂ] AnnulusE hρ0 hρ1 (m + 1) :=
  (annulusStep hρ0 hρ1 m).res.ι

/-- Inductive-limit Hilbert space `H_lim` for the half-annulus tower. -/
abbrev AnnulusHilbert {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : Type :=
  InductiveHilbert (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1)

lemma annulusTower_μ_min_antitone {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Antitone (fun m => (annulusTower hρ0 hρ1 m).μ_min) :=
  antitone_nat_of_succ_le (fun _ => min_le_left _ _)

/-- Finite-stage tail operator family `R_fin m j : E_j →L[ℂ] E_j` for `j ≥ m`:
`R_fin m m = A_m`, and `R_fin m (j + 1) = (R_fin m j ⊕ DF_j)^{⊕ D_j}`. -/
def annulusRFin {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∀ j : ℕ, m ≤ j → AnnulusE hρ0 hρ1 j →L[ℂ] AnnulusE hρ0 hρ1 j :=
  fun j hj =>
    Nat.leRec (n := m) (m := j)
      (motive := fun k _ => AnnulusE hρ0 hρ1 k →L[ℂ] AnnulusE hρ0 hρ1 k)
      (annulusTower hρ0 hρ1 m).A
      (fun {k} _ X =>
        piBlockDiag (prodDiagCLM X (annulusStep hρ0 hρ1 k).res.DF) (annulusStep hρ0 hρ1 k).res.D)
      hj

lemma annulusRFin_self {ρ : ℝ} {hρ0 : 0 < ρ} {hρ1 : ρ < 1} (m : ℕ) :
    annulusRFin hρ0 hρ1 m m (le_refl m) = (annulusTower hρ0 hρ1 m).A :=
  Nat.leRec_self _ _

lemma annulusRFin_succ {ρ : ℝ} {hρ0 : 0 < ρ} {hρ1 : ρ < 1} {m j : ℕ} (hj : m ≤ j) :
    annulusRFin hρ0 hρ1 m (j + 1) (Nat.le_succ_of_le hj) =
      piBlockDiag (prodDiagCLM (annulusRFin hρ0 hρ1 m j hj) (annulusStep hρ0 hρ1 j).res.DF)
        (annulusStep hρ0 hρ1 j).res.D :=
  Nat.leRec_succ _ _ hj

lemma annulusRFin_compat {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∀ j (hj : m ≤ j) (x : AnnulusE hρ0 hρ1 j),
      annulusRFin hρ0 hρ1 m (j + 1) (Nat.le_succ_of_le hj) (annulusIota hρ0 hρ1 j x) =
        annulusIota hρ0 hρ1 j (annulusRFin hρ0 hρ1 m j hj x) := by
  intro j hj x
  rw [annulusRFin_succ hj]
  exact (annulusStep hρ0 hρ1 j).res.ι_intertwine (annulusRFin hρ0 hρ1 m j hj) x

lemma annulusRFin_adjoint_compat {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∀ j (hj : m ≤ j) (x : AnnulusE hρ0 hρ1 j),
      (ContinuousLinearMap.adjoint (annulusRFin hρ0 hρ1 m (j + 1) (Nat.le_succ_of_le hj)))
          (annulusIota hρ0 hρ1 j x) =
        annulusIota hρ0 hρ1 j ((ContinuousLinearMap.adjoint (annulusRFin hρ0 hρ1 m j hj)) x) := by
  intro j hj x
  rw [annulusRFin_succ hj]
  exact (annulusStep hρ0 hρ1 j).res.ι_intertwine_adjoint (annulusRFin hρ0 hρ1 m j hj) x

lemma annulusRFin_norm_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∀ j (hj : m ≤ j), ‖annulusRFin hρ0 hρ1 m j hj‖ ≤ 1 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    rw [annulusRFin_self]
    exact (annulusTower hρ0 hρ1 m).A_norm_lt.le
  | succ k hk ih =>
    rw [annulusRFin_succ hk]
    have hDF : ‖(annulusStep hρ0 hρ1 k).res.DF‖ ≤ 1 :=
      ((annulusStep hρ0 hρ1 k).res.DF_norm_lt_one
        (annulusStep hρ0 hρ1 k).hP_comp (annulusStep hρ0 hρ1 k).hP_sub_disc).le
    exact (norm_piBlockDiag_le _ _).trans ((norm_prodDiagCLM_le _ _).trans (max_le ih hDF))

lemma annulusRFin_lower {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∀ j (hj : m ≤ j) (x : AnnulusE hρ0 hρ1 j),
      ρ * ‖x‖ ≤ ‖annulusRFin hρ0 hρ1 m j hj x‖ := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro x
    rw [annulusRFin_self]
    exact le_trans
      (mul_le_mul_of_nonneg_right (annulusTower hρ0 hρ1 m).hs_gt.le (norm_nonneg x))
      ((annulusTower hρ0 hρ1 m).A_lower x)
  | succ k hk ih =>
    intro v
    rw [annulusRFin_succ hk]
    have hDF : ∀ y : (annulusStep hρ0 hρ1 k).res.F,
        ρ * ‖y‖ ≤ ‖(annulusStep hρ0 hρ1 k).res.DF y‖ := fun y =>
      (annulusStep hρ0 hρ1 k).res.DF_lower_bound hρ0.le
        (fun z hz => by linarith [(annulusStep hρ0 hρ1 k).hP_lower z hz, (annulusStep hρ0 hρ1 k).hε_pos]) y
    exact piBlockDiag_prodDiagCLM_lower_bound _ _ _ hρ0.le ih hDF v

/-- The bounded operator `R_m` on `AnnulusHilbert hρ0 hρ1`. -/
def annulusR {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    AnnulusHilbert hρ0 hρ1 →L[ℂ] AnnulusHilbert hρ0 hρ1 :=
  extendOperator zero_le_one (annulusRFin hρ0 hρ1 m)
    (annulusRFin_compat hρ0 hρ1 m) (annulusRFin_norm_le hρ0 hρ1 m)

lemma annulusR_isContraction {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    IsContraction (annulusR hρ0 hρ1 m) :=
  norm_extendOperator_le zero_le_one _ _ _

lemma annulusR_lower {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ)
    (v : AnnulusHilbert hρ0 hρ1) :
    ρ * ‖v‖ ≤ ‖annulusR hρ0 hρ1 m v‖ := by
  refine UniformSpace.Completion.induction_on v
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a
  refine Quotient.inductionOn a ?_
  rintro ⟨j, x⟩
  let k := max m j
  have hmk : m ≤ k := le_max_left m j
  have hjk : j ≤ k := le_max_right m j
  change ρ * ‖embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) j x‖ ≤
    ‖annulusR hρ0 hρ1 m (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) j x)‖
  rw [← embed_trans (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) hjk x]
  rw [annulusR, extendOperator_apply_embed, embed_norm, embed_norm]
  exact annulusRFin_lower hρ0 hρ1 m k hmk _

private lemma piBlockDiag_aeval_poly {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (S : M →L[ℂ] M) (D : ℕ) (p : Polynomial ℂ) :
    Polynomial.aeval (piBlockDiag S D) p = piBlockDiag (Polynomial.aeval S p) D := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, hp₁, hp₂]
    ext v j; simp
  | monomial r c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    have hpow : ∀ n : ℕ, piBlockDiag S D ^ n = piBlockDiag (S ^ n) D := by
      intro n
      induction n with
      | zero => exact (piBlockDiag_one D).symm
      | succ n ihn => rw [pow_succ, pow_succ, ihn, piBlockDiag_mul]
    rw [hpow r]
    ext v j; simp

private lemma annulusRFin_step_diff_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ)
    (X₁ X₂ : AnnulusE hρ0 hρ1 k →L[ℂ] AnnulusE hρ0 hρ1 k) :
    ‖(piBlockDiag (prodDiagCLM X₁ (annulusStep hρ0 hρ1 k).res.DF) (annulusStep hρ0 hρ1 k).res.D :
        AnnulusE hρ0 hρ1 (k + 1) →L[ℂ] AnnulusE hρ0 hρ1 (k + 1)) -
      piBlockDiag (prodDiagCLM X₂ (annulusStep hρ0 hρ1 k).res.DF) (annulusStep hρ0 hρ1 k).res.D‖ ≤
      ‖X₁ - X₂‖ := by
  have hsub :
      piBlockDiag (prodDiagCLM X₁ (annulusStep hρ0 hρ1 k).res.DF) (annulusStep hρ0 hρ1 k).res.D -
      piBlockDiag (prodDiagCLM X₂ (annulusStep hρ0 hρ1 k).res.DF) (annulusStep hρ0 hρ1 k).res.D =
      piBlockDiag (prodDiagCLM (X₁ - X₂)
        (0 : (annulusStep hρ0 hρ1 k).res.F →L[ℂ] (annulusStep hρ0 hρ1 k).res.F))
        (annulusStep hρ0 hρ1 k).res.D := by
    ext v i
    apply WithLp.ofLp_injective 2
    ext <;> simp
  rw [hsub]
  have h0 : ‖(0 : (annulusStep hρ0 hρ1 k).res.F →L[ℂ] (annulusStep hρ0 hρ1 k).res.F)‖ = 0 :=
    ContinuousLinearMap.opNorm_zero
  calc ‖piBlockDiag (prodDiagCLM (X₁ - X₂)
          (0 : (annulusStep hρ0 hρ1 k).res.F →L[ℂ] (annulusStep hρ0 hρ1 k).res.F))
          (annulusStep hρ0 hρ1 k).res.D‖
      ≤ ‖prodDiagCLM (X₁ - X₂)
          (0 : (annulusStep hρ0 hρ1 k).res.F →L[ℂ] (annulusStep hρ0 hρ1 k).res.F)‖ :=
        norm_piBlockDiag_le _ _
    _ ≤ max ‖X₁ - X₂‖ ‖(0 : (annulusStep hρ0 hρ1 k).res.F →L[ℂ] (annulusStep hρ0 hρ1 k).res.F)‖ :=
        norm_prodDiagCLM_le _ _
    _ = ‖X₁ - X₂‖ := by rw [h0, max_eq_left (norm_nonneg _)]

private lemma annulusRFin_step_aeval_norm_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ)
    (X : AnnulusE hρ0 hρ1 k →L[ℂ] AnnulusE hρ0 hρ1 k) (q : Polynomial ℂ) :
    ‖Polynomial.aeval
      (piBlockDiag (prodDiagCLM X (annulusStep hρ0 hρ1 k).res.DF) (annulusStep hρ0 hρ1 k).res.D :
        AnnulusE hρ0 hρ1 (k + 1) →L[ℂ] AnnulusE hρ0 hρ1 (k + 1)) q‖ ≤
      max ‖Polynomial.aeval X q‖ ‖Polynomial.aeval (annulusStep hρ0 hρ1 k).res.DF q‖ := by
  rw [piBlockDiag_aeval_poly, prodDiagCLM_aeval_poly]
  exact (norm_piBlockDiag_le _ _).trans (norm_prodDiagCLM_le _ _)

lemma annulusR_diff_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ‖annulusR hρ0 hρ1 (m + 1) - annulusR hρ0 hρ1 m‖ ≤ (annulusTower hρ0 hρ1 (m + 1)).δ := by
  have hfin_diff : ∀ j (hj : m + 1 ≤ j),
      ‖annulusRFin hρ0 hρ1 (m + 1) j hj - annulusRFin hρ0 hρ1 m j (Nat.le_of_succ_le hj)‖ ≤
        (annulusTower hρ0 hρ1 (m + 1)).δ := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      rw [annulusRFin_self, annulusRFin_succ (le_refl m), annulusRFin_self]
      exact (annulusStep hρ0 hρ1 m).res.A_next_close
    | succ k hk ih =>
      rw [annulusRFin_succ hk, annulusRFin_succ (Nat.le_of_succ_le hk)]
      exact (annulusRFin_step_diff_le hρ0 hρ1 k
        (annulusRFin hρ0 hρ1 (m + 1) k hk)
        (annulusRFin hρ0 hρ1 m k (Nat.le_of_succ_le hk))).trans ih
  have hRm_eq : annulusR hρ0 hρ1 m =
      extendOperator zero_le_one
        (fun j (hj : m + 1 ≤ j) => annulusRFin hρ0 hρ1 m j (Nat.le_of_succ_le hj))
        (fun j hj x => annulusRFin_compat hρ0 hρ1 m j (Nat.le_of_succ_le hj) x)
        (fun j hj => annulusRFin_norm_le hρ0 hρ1 m j (Nat.le_of_succ_le hj)) := by
    refine extendOperator_unique zero_le_one _ _ _ (fun j hj x => ?_)
    exact extendOperator_apply_embed zero_le_one _ _ _ j (Nat.le_of_succ_le hj) x
  have hsub_eq : annulusR hρ0 hρ1 (m + 1) - annulusR hρ0 hρ1 m =
      extendOperator (annulusTower hρ0 hρ1 (m + 1)).hδ_pos.le
        (fun j (hj : m + 1 ≤ j) =>
          annulusRFin hρ0 hρ1 (m + 1) j hj - annulusRFin hρ0 hρ1 m j (Nat.le_of_succ_le hj))
        (fun j hj x => by
          simp [annulusRFin_compat hρ0 hρ1 (m + 1) j hj x,
            annulusRFin_compat hρ0 hρ1 m j (Nat.le_of_succ_le hj) x])
        hfin_diff := by
    conv_lhs => rw [annulusR, hRm_eq]
    exact extendOperator_sub zero_le_one zero_le_one (annulusTower hρ0 hρ1 (m + 1)).hδ_pos.le
      _ _ _ _ hfin_diff
  rw [hsub_eq]
  exact norm_extendOperator_le _ _ _ _

/-- Existence of the norm limit `A_lim` of `R_m` on `AnnulusHilbert hρ0 hρ1`. -/
lemma annulus_exists_limit {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ A_lim : AnnulusHilbert hρ0 hρ1 →L[ℂ] AnnulusHilbert hρ0 hρ1,
      Tendsto (annulusR hρ0 hρ1) atTop (nhds A_lim) ∧
      ∀ m, ‖A_lim - annulusR hρ0 hρ1 m‖ ≤ 2 * (annulusTower hρ0 hρ1 (m + 1)).δ :=
  norm_limit_of_geometric_bound
    (annulusR hρ0 hρ1)
    (fun m => (annulusTower hρ0 hρ1 m).δ)
    (fun m => (annulusTower hρ0 hρ1 m).hδ_pos.le)
    (fun m => (annulusStep hρ0 hρ1 m).hδ_half)
    (fun m => annulusR_diff_le hρ0 hρ1 m)

/-- The limit operator `A_lim` on `AnnulusHilbert hρ0 hρ1`. -/
def annulusLimitOp {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    AnnulusHilbert hρ0 hρ1 →L[ℂ] AnnulusHilbert hρ0 hρ1 :=
  (annulus_exists_limit hρ0 hρ1).choose

lemma annulusLimitOp_tendsto {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (annulusR hρ0 hρ1) atTop (nhds (annulusLimitOp hρ0 hρ1)) :=
  (annulus_exists_limit hρ0 hρ1).choose_spec.1

lemma annulusLimitOp_sub_R_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ‖annulusLimitOp hρ0 hρ1 - annulusR hρ0 hρ1 m‖ ≤ 2 * (annulusTower hρ0 hρ1 (m + 1)).δ :=
  (annulus_exists_limit hρ0 hρ1).choose_spec.2 m

lemma annulusLimitOp_isContraction {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsContraction (annulusLimitOp hρ0 hρ1) :=
  isContraction_of_tendsto (annulusLimitOp_tendsto hρ0 hρ1) (annulusR_isContraction hρ0 hρ1)

lemma annulusLimitOp_lower {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (v : AnnulusHilbert hρ0 hρ1) :
    ρ * ‖v‖ ≤ ‖annulusLimitOp hρ0 hρ1 v‖ := by
  have hlim : Tendsto (fun m => ‖annulusR hρ0 hρ1 m v‖) atTop (nhds ‖annulusLimitOp hρ0 hρ1 v‖) :=
    (((ContinuousLinearMap.apply ℂ (AnnulusHilbert hρ0 hρ1) v).continuous.tendsto _).comp
      (annulusLimitOp_tendsto hρ0 hρ1)).norm
  exact ge_of_tendsto hlim (Eventually.of_forall (fun m => annulusR_lower hρ0 hρ1 m v))

/-! ### Resolvent approximation, Weyl sequences, and `C₀₀` for `annulusLimitOp` -/

lemma annulusLimitOp_resolvent_approx {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ z ∉ halfAnnulus ρ, ∃ (m : ℕ) (B : ℝ) (u : (AnnulusHilbert hρ0 hρ1 →L[ℂ] AnnulusHilbert hρ0 hρ1)ˣ),
      0 < B ∧
      (u : AnnulusHilbert hρ0 hρ1 →L[ℂ] AnnulusHilbert hρ0 hρ1) =
        z • (1 : AnnulusHilbert hρ0 hρ1 →L[ℂ] AnnulusHilbert hρ0 hρ1) - annulusR hρ0 hρ1 m ∧
      ‖(↑u⁻¹ : AnnulusHilbert hρ0 hρ1 →L[ℂ] AnnulusHilbert hρ0 hρ1)‖ ≤ B ∧
      B * ‖annulusLimitOp hρ0 hρ1 - annulusR hρ0 hρ1 m‖ < 1 := by
  intro z hzK
  have hadm := halfAnnulus_admissible hρ0 hρ1
  obtain ⟨w₀, hw₀K, hw₀min⟩ :=
    hadm.2.1.exists_isMinOn hadm.1 (continuous_const.sub continuous_id).norm.continuousOn
  have hrz_pos : 0 < ‖z - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hzK (h ▸ hw₀K)))
  -- Pick `m` such that `2^(-m) ≤ ‖z - w₀‖`.
  have htend : Tendsto (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htend) ‖z - w₀‖ hrz_pos
  have hdist_m : ∀ w ∈ halfAnnulus ρ, (2 : ℝ) ^ (-(m : ℤ)) ≤ ‖z - w‖ := by
    intro w hw
    have h1 := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 : (2 : ℝ) ^ (-(m : ℤ)) = ((2 : ℝ)⁻¹) ^ m := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [h2]
    exact h1.le.trans (hw₀min hw)
  -- Build compatible tail family of inverses `S_fin` on `E_j` (`j ≥ m`) bounded by `B_res`.
  set B : ℝ := (annulusStep hρ0 hρ1 m).B_res
  have hB_pos : 0 < B := (annulusStep hρ0 hρ1 m).hB_res_pos
  have hrm_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  have hrm_inv : ((2 : ℝ) ^ (-(m : ℤ)))⁻¹ = (2 : ℝ) ^ m := by
    rw [zpow_neg, zpow_natCast, inv_inv]
  have ha_mem : annulusCenter ρ ∈ halfAnnulus ρ := (exists_annulus_geometry_step hρ0 hρ1).1
  obtain ⟨S0, hS0_r, hS0_l, hS0_n0⟩ :=
    nilpotent_resolvent_bound (annulusCenter ρ) (annulusStep hρ0 hρ1 m).ht_nilp
      hrm_pos (hdist_m (annulusCenter ρ) ha_mem)
  have hS0_n : ‖S0‖ ≤ B := by
    rw [hrm_inv] at hS0_n0
    exact hS0_n0.trans (annulusStep hρ0 hρ1 m).hB_res_ge_sum
  have hDF_ex : ∀ k : ℕ, ∃ R_inv : (annulusStep hρ0 hρ1 k).res.F →L[ℂ] (annulusStep hρ0 hρ1 k).res.F,
      (z • (1 : _) - (annulusStep hρ0 hρ1 k).res.DF) * R_inv = 1 ∧
      R_inv * (z • (1 : _) - (annulusStep hρ0 hρ1 k).res.DF) = 1 ∧
      ‖R_inv‖ ≤ B := by
    intro k
    obtain ⟨R_inv, h1, h2, h3⟩ := (annulusStep hρ0 hρ1 k).res.DF_resolvent_bound hrm_pos
      (fun w hw => hdist_m w ((annulusStep hρ0 hρ1 k).hP_sub_K hw))
    rw [hrm_inv] at h3
    exact ⟨R_inv, h1, h2, h3.trans (annulusStep hρ0 hρ1 m).hB_res_ge_pow⟩
  let RDF : ∀ k : ℕ, (annulusStep hρ0 hρ1 k).res.F →L[ℂ] (annulusStep hρ0 hρ1 k).res.F :=
    fun k => (hDF_ex k).choose
  have hRDF_r : ∀ k, (z • (1 : _) - (annulusStep hρ0 hρ1 k).res.DF) * RDF k = 1 :=
    fun k => (hDF_ex k).choose_spec.1
  have hRDF_l : ∀ k, RDF k * (z • (1 : _) - (annulusStep hρ0 hρ1 k).res.DF) = 1 :=
    fun k => (hDF_ex k).choose_spec.2.1
  have hRDF_n : ∀ k, ‖RDF k‖ ≤ B := fun k => (hDF_ex k).choose_spec.2.2
  let S_fin : ∀ j, m ≤ j → AnnulusE hρ0 hρ1 j →L[ℂ] AnnulusE hρ0 hρ1 j :=
    fun j hj =>
      Nat.leRec (n := m) (m := j)
        (motive := fun k _ => AnnulusE hρ0 hρ1 k →L[ℂ] AnnulusE hρ0 hρ1 k)
        S0
        (fun {k} _ X => piBlockDiag (prodDiagCLM X (RDF k)) (annulusStep hρ0 hρ1 k).res.D)
        hj
  have hS_fin_self : S_fin m (le_refl m) = S0 := Nat.leRec_self _ _
  have hS_fin_succ : ∀ {j : ℕ} (hj : m ≤ j),
      S_fin (j + 1) (Nat.le_succ_of_le hj) =
        piBlockDiag (prodDiagCLM (S_fin j hj) (RDF j)) (annulusStep hρ0 hρ1 j).res.D :=
    fun hj => Nat.leRec_succ _ _ hj
  have hS_compat : ∀ j (hj : m ≤ j) (x : AnnulusE hρ0 hρ1 j),
      S_fin (j + 1) (Nat.le_succ_of_le hj) (annulusIota hρ0 hρ1 j x) =
        annulusIota hρ0 hρ1 j (S_fin j hj x) := by
    intro j hj x
    rw [hS_fin_succ hj]
    exact stepEmbedding_intertwine _ _ _ (S_fin j hj) (RDF j) x
  have hS_props : ∀ j (hj : m ≤ j),
      (z • (1 : _) - annulusRFin hρ0 hρ1 m j hj) * S_fin j hj = 1 ∧
      S_fin j hj * (z • (1 : _) - annulusRFin hρ0 hρ1 m j hj) = 1 ∧
      ‖S_fin j hj‖ ≤ B := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      rw [annulusRFin_self, hS_fin_self]
      exact ⟨hS0_r, hS0_l, hS0_n⟩
    | succ k hk ih =>
      rw [annulusRFin_succ hk, hS_fin_succ hk]
      exact piBlockDiag_prodDiagCLM_resolvent_bound
        (annulusRFin hρ0 hρ1 m k hk) (S_fin k hk)
        (annulusStep hρ0 hρ1 k).res.DF (RDF k) (annulusStep hρ0 hρ1 k).res.D z
        ih.1 ih.2.1 (hRDF_r k) (hRDF_l k) ih.2.2 (hRDF_n k)
  let T_fin : ∀ j, m ≤ j → AnnulusE hρ0 hρ1 j →L[ℂ] AnnulusE hρ0 hρ1 j :=
    fun j hj => z • (1 : _) - annulusRFin hρ0 hρ1 m j hj
  have hT_compat : ∀ j (hj : m ≤ j) (x : AnnulusE hρ0 hρ1 j),
      T_fin (j + 1) (Nat.le_succ_of_le hj) (annulusIota hρ0 hρ1 j x) =
        annulusIota hρ0 hρ1 j (T_fin j hj x) := by
    intro j hj x
    dsimp only [T_fin]
    simp [annulusRFin_compat hρ0 hρ1 m j hj x]
  have hT_bound : ∀ j (hj : m ≤ j), ‖T_fin j hj‖ ≤ ‖z‖ + 1 := by
    intro j hj
    dsimp only [T_fin]
    calc ‖z • (1 : _) - annulusRFin hρ0 hρ1 m j hj‖
        ≤ ‖z • (1 : AnnulusE hρ0 hρ1 j →L[ℂ] AnnulusE hρ0 hρ1 j)‖ +
            ‖annulusRFin hρ0 hρ1 m j hj‖ := norm_sub_le _ _
      _ ≤ ‖z‖ * 1 + 1 := by
          rw [norm_smul]
          exact add_le_add
            (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg z))
            (annulusRFin_norm_le hρ0 hρ1 m j hj)
      _ = ‖z‖ + 1 := by ring
  let u := extendOperator_unit (E := AnnulusE hρ0 hρ1) (ι := annulusIota hρ0 hρ1)
    (by positivity : 0 ≤ ‖z‖ + 1) hB_pos.le
    T_fin S_fin hT_compat hS_compat hT_bound (fun j hj => (hS_props j hj).2.2)
    (fun j hj => (hS_props j hj).1) (fun j hj => (hS_props j hj).2.1)
  have hu_eq : (u : AnnulusHilbert hρ0 hρ1 →L[ℂ] AnnulusHilbert hρ0 hρ1) =
      z • (1 : AnnulusHilbert hρ0 hρ1 →L[ℂ] AnnulusHilbert hρ0 hρ1) - annulusR hρ0 hρ1 m := by
    symm
    refine extendOperator_unique (by positivity : 0 ≤ ‖z‖ + 1) T_fin hT_compat hT_bound ?_
    intro j hj x
    change z • embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) j x -
        annulusR hρ0 hρ1 m (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) j x) =
      embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) j (z • x - annulusRFin hρ0 hρ1 m j hj x)
    rw [annulusR, extendOperator_apply_embed, map_sub, map_smul]
  have huinv_le : ‖(↑u⁻¹ : AnnulusHilbert hρ0 hρ1 →L[ℂ] AnnulusHilbert hρ0 hρ1)‖ ≤ B :=
    norm_extendOperator_le hB_pos.le S_fin hS_compat (fun j hj => (hS_props j hj).2.2)
  refine ⟨m, B, u, hB_pos, hu_eq, huinv_le, ?_⟩
  calc B * ‖annulusLimitOp hρ0 hρ1 - annulusR hρ0 hρ1 m‖
      ≤ B * (2 * (annulusTower hρ0 hρ1 (m + 1)).δ) :=
        mul_le_mul_of_nonneg_left (annulusLimitOp_sub_R_le hρ0 hρ1 m) hB_pos.le
    _ < 1 := (annulusStep hρ0 hρ1 m).hδ_res

lemma annulusLimitOp_weyl {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ lam ∈ halfAnnulus ρ, ∃ u : ℕ → AnnulusHilbert hρ0 hρ1, Orthonormal ℂ u ∧
      Tendsto (fun m : ℕ =>
        ‖(annulusLimitOp hρ0 hρ1 - lam • ContinuousLinearMap.id ℂ (AnnulusHilbert hρ0 hρ1)) (u m)‖)
        atTop (nhds 0) := by
  intro lam hlam
  have hpick : ∀ m : ℕ, ∃ w : AnnulusE hρ0 hρ1 (m + 1),
      ‖w‖ = 1 ∧
      (∀ x : AnnulusE hρ0 hρ1 m, inner ℂ w (annulusIota hρ0 hρ1 m x) = 0) ∧
      ∃ z : ℂ, ‖lam - z‖ < (2 : ℝ) ^ (-(m : ℤ) - 4) ∧
        annulusRFin hρ0 hρ1 m (m + 1) (Nat.le_succ m) w = z • w := by
    intro m
    obtain ⟨j, hj⟩ := (annulusStep hρ0 hρ1 m).hZ_net lam hlam
    obtain ⟨w, hw_norm, hw_orth, hw_eig⟩ :=
      (annulusStep hρ0 hρ1 m).res.exists_marked_eigenvector_orthogonal_ι j
    refine ⟨w, hw_norm, hw_orth, (annulusStep hρ0 hρ1 m).Z j, hj, ?_⟩
    rw [annulusRFin_succ (le_refl m), annulusRFin_self]
    exact hw_eig
  choose w hw_norm hw_orth z_m hz_close hw_eig using hpick
  let u : ℕ → AnnulusHilbert hρ0 hρ1 :=
    fun m => embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) (m + 1) (w m)
  refine ⟨u, ?_, ?_⟩
  · -- Orthonormality of `u`
    rw [orthonormal_iff_ite]
    intro m₁ m₂
    by_cases heq : m₁ = m₂
    · subst heq
      simp only [↓reduceIte, u]
      rw [embed_inner, inner_self_eq_norm_sq_to_K, hw_norm m₁]
      simp
    · simp only [heq, ↓reduceIte]
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hle : m₁ + 1 ≤ m₂ := hlt
        dsimp only [u]
        have hrew : embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) (m₁ + 1) (w m₁) =
            embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) (m₂ + 1)
              (annulusIota hρ0 hρ1 m₂ (trans (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) hle (w m₁))) := by
          rw [embed_ι, embed_trans]
        rw [hrew, embed_inner, ← inner_conj_symm, hw_orth m₂, map_zero]
      · have hle : m₂ + 1 ≤ m₁ := hgt
        dsimp only [u]
        have hrew : embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) (m₂ + 1) (w m₂) =
            embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) (m₁ + 1)
              (annulusIota hρ0 hρ1 m₁ (trans (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) hle (w m₂))) := by
          rw [embed_ι, embed_trans]
        rw [hrew, embed_inner, hw_orth m₁]
  · -- Weyl norm convergence to 0
    have hδ_bound : ∀ m : ℕ, (annulusTower hρ0 hρ1 (m + 1)).δ ≤ ((2 : ℝ)⁻¹) ^ m := by
      intro m
      have h1 := geometric_decay_le (δ := fun k => (annulusTower hρ0 hρ1 k).δ)
        (fun k => (annulusStep hρ0 hρ1 k).hδ_half) 0 (m + 1)
      have hδ0 : (annulusTower hρ0 hρ1 0).δ = 1 := rfl
      rw [zero_add, hδ0, one_mul, pow_succ] at h1
      have hnn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ m := by positivity
      linarith
    have hbound : ∀ m : ℕ,
        ‖(annulusLimitOp hρ0 hρ1 - lam • ContinuousLinearMap.id ℂ (AnnulusHilbert hρ0 hρ1)) (u m)‖ ≤
          3 * ((2 : ℝ)⁻¹) ^ m := by
      intro m
      have hRu : annulusR hρ0 hρ1 m (u m) = z_m m • u m := by
        dsimp only [u]
        rw [annulusR, extendOperator_apply_embed _ _ _ _ (m + 1) (Nat.le_succ m) (w m),
          hw_eig m, map_smul]
      have hdecomp :
          (annulusLimitOp hρ0 hρ1 - lam • ContinuousLinearMap.id ℂ (AnnulusHilbert hρ0 hρ1)) (u m) =
            (annulusLimitOp hρ0 hρ1 - annulusR hρ0 hρ1 m) (u m) + (z_m m - lam) • u m := by
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, hRu, sub_smul]
        abel
      have hu_norm : ‖u m‖ = 1 := by
        dsimp only [u]
        rw [embed_norm, hw_norm m]
      have hpow_le : (2 : ℝ) ^ (-(m : ℤ) - 4) ≤ ((2 : ℝ)⁻¹) ^ m := by
        have h1 : ((2 : ℝ)⁻¹) ^ m = (2 : ℝ) ^ (-(m : ℤ)) := by
          rw [zpow_neg, zpow_natCast, inv_pow]
        rw [h1]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      rw [hdecomp]
      calc ‖(annulusLimitOp hρ0 hρ1 - annulusR hρ0 hρ1 m) (u m) + (z_m m - lam) • u m‖
          ≤ ‖(annulusLimitOp hρ0 hρ1 - annulusR hρ0 hρ1 m) (u m)‖ + ‖(z_m m - lam) • u m‖ :=
            norm_add_le _ _
        _ ≤ ‖annulusLimitOp hρ0 hρ1 - annulusR hρ0 hρ1 m‖ * ‖u m‖ + ‖z_m m - lam‖ * ‖u m‖ := by
            rw [norm_smul]
            exact add_le_add (le_opNorm _ _) le_rfl
        _ = ‖annulusLimitOp hρ0 hρ1 - annulusR hρ0 hρ1 m‖ + ‖lam - z_m m‖ := by
            rw [hu_norm, mul_one, mul_one, norm_sub_rev]
        _ ≤ 2 * (annulusTower hρ0 hρ1 (m + 1)).δ + (2 : ℝ) ^ (-(m : ℤ) - 4) :=
            add_le_add (annulusLimitOp_sub_R_le hρ0 hρ1 m) (hz_close m).le
        _ ≤ 2 * ((2 : ℝ)⁻¹) ^ m + ((2 : ℝ)⁻¹) ^ m :=
            add_le_add (by linarith [hδ_bound m]) hpow_le
        _ = 3 * ((2 : ℝ)⁻¹) ^ m := by ring
    have hlim : Tendsto (fun m : ℕ => 3 * ((2 : ℝ)⁻¹) ^ m) atTop (nhds (3 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 3
    rw [mul_zero] at hlim
    exact squeeze_zero (fun m => norm_nonneg _) hbound hlim

lemma annulusLimitOp_c00_approx {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧
      (∀ x ∈ embedSubmodule (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m,
        ‖(annulusLimitOp hρ0 hρ1 ^ k) x‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) * ‖x‖) ∧
      (∀ x ∈ embedSubmodule (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m,
        ‖((ContinuousLinearMap.adjoint (annulusLimitOp hρ0 hρ1)) ^ k) x‖ ≤
          (2 : ℝ) ^ (-(m : ℤ)) * ‖x‖) := by
  intro m
  let k := (annulusStep hρ0 hρ1 m).k_pow
  have hk_m : m ≤ k := (annulusStep hρ0 hρ1 m).hk_ge_m
  have hk_1 : 1 ≤ k := (annulusStep hρ0 hρ1 m).hk_ge_one
  have hk_pos : 0 < k := by omega
  have hA_c : ‖annulusLimitOp hρ0 hρ1‖ ≤ 1 := annulusLimitOp_isContraction hρ0 hρ1
  have hR_c : ‖annulusR hρ0 hρ1 m‖ ≤ 1 := annulusR_isContraction hρ0 hρ1 m
  have h2pow : (2 : ℝ) ^ (-(m : ℤ) - 1) + (2 : ℝ) ^ (-(m : ℤ) - 1) = (2 : ℝ) ^ (-(m : ℤ)) := by
    have h1 : (2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ) - 1) = (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    linarith
  have hpow_diff : ‖annulusLimitOp hρ0 hρ1 ^ k - annulusR hρ0 hρ1 m ^ k‖ ≤
      (2 : ℝ) ^ (-(m : ℤ) - 1) := by
    have h1 := norm_pow_sub_pow_le
      (A := AnnulusHilbert hρ0 hρ1 →L[ℂ] AnnulusHilbert hρ0 hρ1) hA_c hR_c k
    simp only [one_pow, mul_one] at h1
    calc ‖annulusLimitOp hρ0 hρ1 ^ k - annulusR hρ0 hρ1 m ^ k‖
        ≤ (k : ℝ) * ‖annulusLimitOp hρ0 hρ1 - annulusR hρ0 hρ1 m‖ := h1
      _ ≤ (k : ℝ) * (2 * (annulusTower hρ0 hρ1 (m + 1)).δ) :=
          mul_le_mul_of_nonneg_left (annulusLimitOp_sub_R_le hρ0 hρ1 m) (Nat.cast_nonneg k)
      _ = 2 * (k : ℝ) * (annulusTower hρ0 hρ1 (m + 1)).δ := by ring
      _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := (annulusStep hρ0 hρ1 m).hδ_c00
  have hadj_diff :
      ‖(ContinuousLinearMap.adjoint (annulusLimitOp hρ0 hρ1)) ^ k -
        (ContinuousLinearMap.adjoint (annulusR hρ0 hρ1 m)) ^ k‖ ≤
      (2 : ℝ) ^ (-(m : ℤ) - 1) := by
    have hAa : ‖ContinuousLinearMap.adjoint (annulusLimitOp hρ0 hρ1)‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact hA_c
    have hRa : ‖ContinuousLinearMap.adjoint (annulusR hρ0 hρ1 m)‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact hR_c
    have h1 := norm_pow_sub_pow_le
      (A := AnnulusHilbert hρ0 hρ1 →L[ℂ] AnnulusHilbert hρ0 hρ1) hAa hRa k
    simp only [one_pow, mul_one] at h1
    have hnorm_sub :
        ‖ContinuousLinearMap.adjoint (annulusLimitOp hρ0 hρ1) -
          ContinuousLinearMap.adjoint (annulusR hρ0 hρ1 m)‖ =
        ‖annulusLimitOp hρ0 hρ1 - annulusR hρ0 hρ1 m‖ := by
      rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
    rw [hnorm_sub] at h1
    calc ‖(ContinuousLinearMap.adjoint (annulusLimitOp hρ0 hρ1)) ^ k -
            (ContinuousLinearMap.adjoint (annulusR hρ0 hρ1 m)) ^ k‖
        ≤ (k : ℝ) * ‖annulusLimitOp hρ0 hρ1 - annulusR hρ0 hρ1 m‖ := h1
      _ ≤ (k : ℝ) * (2 * (annulusTower hρ0 hρ1 (m + 1)).δ) :=
          mul_le_mul_of_nonneg_left (annulusLimitOp_sub_R_le hρ0 hρ1 m) (Nat.cast_nonneg k)
      _ = 2 * (k : ℝ) * (annulusTower hρ0 hρ1 (m + 1)).δ := by ring
      _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := (annulusStep hρ0 hρ1 m).hδ_c00
  refine ⟨k, hk_m, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    change ‖(annulusLimitOp hρ0 hρ1 ^ k) (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v)‖ ≤
      (2 : ℝ) ^ (-(m : ℤ)) * ‖embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v‖
    have hRpow : (annulusR hρ0 hρ1 m ^ k) (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v) =
        embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m (((annulusTower hρ0 hρ1 m).A ^ k) v) := by
      rw [annulusR, extendOperator_pow_apply_embed _ _ _ _ k m (le_refl m) v, annulusRFin_self]
    have h1 : ‖(annulusR hρ0 hρ1 m ^ k) (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v)‖ ≤
        (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v‖ := by
      rw [hRpow, embed_norm, embed_norm]
      calc ‖((annulusTower hρ0 hρ1 m).A ^ k) v‖
          ≤ ‖(annulusTower hρ0 hρ1 m).A ^ k‖ * ‖v‖ := le_opNorm _ _
        _ ≤ ‖(annulusTower hρ0 hρ1 m).A‖ ^ k * ‖v‖ :=
            mul_le_mul_of_nonneg_right (norm_pow_le' _ hk_pos) (norm_nonneg v)
        _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (annulusStep hρ0 hρ1 m).hk_decay (norm_nonneg v)
    have hdecomp : (annulusLimitOp hρ0 hρ1 ^ k) (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v) =
        (annulusLimitOp hρ0 hρ1 ^ k - annulusR hρ0 hρ1 m ^ k)
          (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v) +
        (annulusR hρ0 hρ1 m ^ k) (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v) := by
      simp [sub_apply]
    rw [hdecomp]
    calc ‖(annulusLimitOp hρ0 hρ1 ^ k - annulusR hρ0 hρ1 m ^ k)
            (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v) +
          (annulusR hρ0 hρ1 m ^ k) (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v)‖
        ≤ ‖(annulusLimitOp hρ0 hρ1 ^ k - annulusR hρ0 hρ1 m ^ k)
            (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v)‖ +
          ‖(annulusR hρ0 hρ1 m ^ k) (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v)‖ :=
          norm_add_le _ _
      _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v‖ +
          (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v‖ :=
          add_le_add
            ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hpow_diff (norm_nonneg _))) h1
      _ = (2 : ℝ) ^ (-(m : ℤ)) * ‖embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v‖ := by
          rw [← add_mul, h2pow]
  · rintro _ ⟨v, rfl⟩
    change ‖((ContinuousLinearMap.adjoint (annulusLimitOp hρ0 hρ1)) ^ k)
        (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v)‖ ≤
      (2 : ℝ) ^ (-(m : ℤ)) * ‖embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v‖
    have hRadj : ContinuousLinearMap.adjoint (annulusR hρ0 hρ1 m) =
        extendOperator zero_le_one
          (fun j hj => ContinuousLinearMap.adjoint (annulusRFin hρ0 hρ1 m j hj))
          (annulusRFin_adjoint_compat hρ0 hρ1 m)
          (fun j hj => by
            rw [ContinuousLinearMap.adjoint.norm_map]; exact annulusRFin_norm_le hρ0 hρ1 m j hj) :=
      extendOperator_adjoint zero_le_one _ (annulusRFin_compat hρ0 hρ1 m)
        (annulusRFin_adjoint_compat hρ0 hρ1 m) (annulusRFin_norm_le hρ0 hρ1 m)
    have hRpow : ((ContinuousLinearMap.adjoint (annulusR hρ0 hρ1 m)) ^ k)
          (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v) =
        embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m
          (((ContinuousLinearMap.adjoint (annulusTower hρ0 hρ1 m).A) ^ k) v) := by
      rw [hRadj, extendOperator_pow_apply_embed _ _ _ _ k m (le_refl m) v, annulusRFin_self]
    have h1 : ‖((ContinuousLinearMap.adjoint (annulusR hρ0 hρ1 m)) ^ k)
          (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v)‖ ≤
        (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v‖ := by
      rw [hRpow, embed_norm, embed_norm]
      have hAnorm : ‖ContinuousLinearMap.adjoint (annulusTower hρ0 hρ1 m).A‖ =
          ‖(annulusTower hρ0 hρ1 m).A‖ := ContinuousLinearMap.adjoint.norm_map _
      calc ‖((ContinuousLinearMap.adjoint (annulusTower hρ0 hρ1 m).A) ^ k) v‖
          ≤ ‖(ContinuousLinearMap.adjoint (annulusTower hρ0 hρ1 m).A) ^ k‖ * ‖v‖ := le_opNorm _ _
        _ ≤ ‖ContinuousLinearMap.adjoint (annulusTower hρ0 hρ1 m).A‖ ^ k * ‖v‖ :=
            mul_le_mul_of_nonneg_right (norm_pow_le' _ hk_pos) (norm_nonneg v)
        _ = ‖(annulusTower hρ0 hρ1 m).A‖ ^ k * ‖v‖ := by rw [hAnorm]
        _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (annulusStep hρ0 hρ1 m).hk_decay (norm_nonneg v)
    have hdecomp :
        ((ContinuousLinearMap.adjoint (annulusLimitOp hρ0 hρ1)) ^ k)
          (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v) =
        ((ContinuousLinearMap.adjoint (annulusLimitOp hρ0 hρ1)) ^ k -
          (ContinuousLinearMap.adjoint (annulusR hρ0 hρ1 m)) ^ k)
          (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v) +
        ((ContinuousLinearMap.adjoint (annulusR hρ0 hρ1 m)) ^ k)
          (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v) := by
      simp [sub_apply]
    rw [hdecomp]
    calc ‖((ContinuousLinearMap.adjoint (annulusLimitOp hρ0 hρ1)) ^ k -
            (ContinuousLinearMap.adjoint (annulusR hρ0 hρ1 m)) ^ k)
            (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v) +
          ((ContinuousLinearMap.adjoint (annulusR hρ0 hρ1 m)) ^ k)
            (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v)‖
        ≤ ‖((ContinuousLinearMap.adjoint (annulusLimitOp hρ0 hρ1)) ^ k -
            (ContinuousLinearMap.adjoint (annulusR hρ0 hρ1 m)) ^ k)
            (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v)‖ +
          ‖((ContinuousLinearMap.adjoint (annulusR hρ0 hρ1 m)) ^ k)
            (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v)‖ := norm_add_le _ _
      _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v‖ +
          (2 : ℝ) ^ (-(m : ℤ) - 1) * ‖embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v‖ :=
          add_le_add
            ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hadj_diff (norm_nonneg _))) h1
      _ = (2 : ℝ) ^ (-(m : ℤ)) * ‖embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v‖ := by
          rw [← add_mul, h2pow]

/-! ### Transitivity of `annulusLimitOp` via `MarkedTowerData` -/

/-- Isometric equivalence between `AnnulusE hρ0 hρ1 m` and `embedSubmodule m`. -/
def annulusEmbedEquiv {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    AnnulusE hρ0 hρ1 m ≃ₗᵢ[ℂ]
      embedSubmodule (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m :=
  { LinearEquiv.ofInjective
      (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m).toLinearMap
      (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m).injective with
    norm_map' := fun x => embed_norm (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m x }

@[simp]
lemma annulusEmbedEquiv_coe {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ)
    (x : AnnulusE hρ0 hρ1 m) :
    ((annulusEmbedEquiv hρ0 hρ1 m x : _) : AnnulusHilbert hρ0 hρ1) =
      embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m x := rfl

lemma unitaryConj_aeval {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁) (p : Polynomial ℂ) :
    unitaryConj U (Polynomial.aeval T p) = Polynomial.aeval (unitaryConj U T) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : ∀ A B : H₁ →L[ℂ] H₁, unitaryConj U (A + B) = unitaryConj U A + unitaryConj U B :=
      fun A B => by ext x; simp [unitaryConj_apply]
    simp only [map_add, hadd, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, unitaryConj_smul, unitaryConj_pow]

lemma mem_nilpBall_unitaryConj {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) {t : H₁ →L[ℂ] H₁} {U : H₁ →L[ℂ] H₁}
    (hU : U ∈ nilpBall t) :
    unitaryConj e U ∈ nilpBall (unitaryConj e t) := by
  rcases hU with ⟨⟨p, rfl⟩, hnorm⟩
  refine ⟨⟨p, ?_⟩, ?_⟩
  · rw [unitaryConj_mul, unitaryConj_pow, unitaryConj_aeval]
  · rwa [norm_unitaryConj]

lemma adjoint_comp_iso {X₁ X₂ Y₁ Y₂ : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℂ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℂ Y₂] [CompleteSpace Y₂]
    (eX : X₁ ≃ₗᵢ[ℂ] X₂) (eY : Y₁ ≃ₗᵢ[ℂ] Y₂) (J : X₁ →ₗᵢ[ℂ] Y₁) (v : Y₂) :
    ContinuousLinearMap.adjoint
      ((eY.toLinearIsometry.comp (J.comp eX.symm.toLinearIsometry)).toContinuousLinearMap) v =
      eX (ContinuousLinearMap.adjoint J.toContinuousLinearMap (eY.symm v)) := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  calc inner ℂ v (eY (J (eX.symm x)))
      = inner ℂ (eY (eY.symm v)) (eY (J (eX.symm x))) := by rw [eY.apply_symm_apply]
    _ = inner ℂ (eY.symm v) (J (eX.symm x)) := eY.inner_map_map _ _
    _ = inner ℂ (ContinuousLinearMap.adjoint J.toContinuousLinearMap (eY.symm v)) (eX.symm x) :=
        (ContinuousLinearMap.adjoint_inner_left J.toContinuousLinearMap _ _).symm
    _ = inner ℂ (eX (ContinuousLinearMap.adjoint J.toContinuousLinearMap (eY.symm v)))
          (eX (eX.symm x)) := (eX.inner_map_map _ _).symm
    _ = inner ℂ (eX (ContinuousLinearMap.adjoint J.toContinuousLinearMap (eY.symm v))) x := by
        rw [eX.apply_symm_apply]

/-- Typed wrapper for the left marked inclusion `J_- : AnnulusE j →ₗᵢ[ℂ] AnnulusE (j + 1)`. -/
def annulusJMinus {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (j : ℕ) :
    AnnulusE hρ0 hρ1 j →ₗᵢ[ℂ] AnnulusE hρ0 hρ1 (j + 1) :=
  (annulusStep hρ0 hρ1 j).res.J_minus

/-- Typed wrapper for the right marked inclusion `J_+ : AnnulusE j →ₗᵢ[ℂ] AnnulusE (j + 1)`. -/
def annulusJPlus {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (j : ℕ) :
    AnnulusE hρ0 hρ1 j →ₗᵢ[ℂ] AnnulusE hρ0 hρ1 (j + 1) :=
  (annulusStep hρ0 hρ1 j).res.J_plus

lemma annulusJMinus_inner_plus {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (j : ℕ)
    (x y : AnnulusE hρ0 hρ1 j) :
    inner ℂ (annulusJMinus hρ0 hρ1 j x) (annulusJPlus hρ0 hρ1 j y) = 0 :=
  oldBlockInclMinus_inner_plus _ _ (annulusStep hρ0 hρ1 j).res.hD x y

lemma annulusIota_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (j : ℕ) (x : AnnulusE hρ0 hρ1 j) :
    annulusIota hρ0 hρ1 j x =
      (1 / Real.sqrt 2 : ℂ) • (annulusJMinus hρ0 hρ1 j x + annulusJPlus hρ0 hρ1 j x) := by
  have hsc : (1 / Real.sqrt 2 : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [one_div]
  rw [hsc]
  rfl

lemma annulusStep_reach {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (j : ℕ)
    (v w : AnnulusE hρ0 hρ1 (j + 1))
    (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2)
    (hv0 : (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • ((annulusJMinus hρ0 hρ1 j).toContinuousLinearMap.adjoint v)‖)
    (hwlast : (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • ((annulusJPlus hρ0 hρ1 j).toContinuousLinearMap.adjoint w)‖) :
    ∃ U ∈ nilpBall (annulusTower hρ0 hρ1 (j + 1)).t,
      (annulusTower hρ0 hρ1 (j + 1)).μ ≤ (inner ℂ (U v) w).re :=
  (annulusStep hρ0 hρ1 j).res.reach v w hv hw hv0 hwlast

lemma annulusStep_split {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (j : ℕ)
    {Um Up : AnnulusE hρ0 hρ1 j →L[ℂ] AnnulusE hρ0 hρ1 j}
    (hUm : Um ∈ nilpBall (annulusTower hρ0 hρ1 j).t)
    (hUp : Up ∈ nilpBall (annulusTower hρ0 hρ1 j).t) :
    ∃ U ∈ nilpBall (annulusTower hρ0 hρ1 (j + 1)).t,
      ‖U - ((annulusJMinus hρ0 hρ1 j).toContinuousLinearMap.comp
              (Um.comp (annulusJMinus hρ0 hρ1 j).toContinuousLinearMap.adjoint) +
            (annulusJPlus hρ0 hρ1 j).toContinuousLinearMap.comp
              (Up.comp (annulusJPlus hρ0 hρ1 j).toContinuousLinearMap.adjoint))‖ ≤
        (annulusStep hρ0 hρ1 j).γ_next :=
  (annulusStep hρ0 hρ1 j).res.split Um hUm Up hUp

/-- Assemble `MarkedTowerData` for `annulusLimitOp hρ0 hρ1`. -/
def annulusMarkedTower {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    MarkedTowerData (AnnulusHilbert hρ0 hρ1) where
  E := embedSubmodule (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1)
  E_fin := embedSubmodule_fin (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1)
  E_mono := embedSubmodule_mono (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1)
  E_dense := embedSubmodule_dense (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1)
  t := fun j => unitaryConj (annulusEmbedEquiv hρ0 hρ1 j) (annulusTower hρ0 hρ1 j).t
  J_minus := fun j =>
    (annulusEmbedEquiv hρ0 hρ1 (j + 1)).toLinearIsometry.comp
      ((annulusJMinus hρ0 hρ1 j).comp
        (annulusEmbedEquiv hρ0 hρ1 j).symm.toLinearIsometry)
  J_plus := fun j =>
    (annulusEmbedEquiv hρ0 hρ1 (j + 1)).toLinearIsometry.comp
      ((annulusJPlus hρ0 hρ1 j).comp
        (annulusEmbedEquiv hρ0 hρ1 j).symm.toLinearIsometry)
  J_orth := fun j x y => by
    change inner ℂ
      (annulusEmbedEquiv hρ0 hρ1 (j + 1)
        (annulusJMinus hρ0 hρ1 j ((annulusEmbedEquiv hρ0 hρ1 j).symm x)))
      (annulusEmbedEquiv hρ0 hρ1 (j + 1)
        (annulusJPlus hρ0 hρ1 j ((annulusEmbedEquiv hρ0 hρ1 j).symm y))) = 0
    rw [(annulusEmbedEquiv hρ0 hρ1 (j + 1)).inner_map_map]
    exact annulusJMinus_inner_plus hρ0 hρ1 j _ _
  J_incl := fun j x => by
    let x₀ := (annulusEmbedEquiv hρ0 hρ1 j).symm x
    have hstep :
        (1 / Real.sqrt 2 : ℂ) •
          ((annulusEmbedEquiv hρ0 hρ1 (j + 1)) (annulusJMinus hρ0 hρ1 j x₀) +
           (annulusEmbedEquiv hρ0 hρ1 (j + 1)) (annulusJPlus hρ0 hρ1 j x₀)) =
        annulusEmbedEquiv hρ0 hρ1 (j + 1) (annulusIota hρ0 hρ1 j x₀) := by
      rw [← map_add, ← map_smul, ← annulusIota_eq hρ0 hρ1 j x₀]
    change (((1 / Real.sqrt 2 : ℂ) •
      ((annulusEmbedEquiv hρ0 hρ1 (j + 1)) (annulusJMinus hρ0 hρ1 j x₀) +
       (annulusEmbedEquiv hρ0 hρ1 (j + 1)) (annulusJPlus hρ0 hρ1 j x₀)) : _) :
      AnnulusHilbert hρ0 hρ1) = x.1
    rw [hstep, annulusEmbedEquiv_coe, embed_ι]
    have hx : annulusEmbedEquiv hρ0 hρ1 j x₀ = x := (annulusEmbedEquiv hρ0 hρ1 j).apply_symm_apply x
    exact congrArg Subtype.val hx
  μ := fun j => (annulusTower hρ0 hρ1 j).μ
  μ_pos := fun j => (annulusTower hρ0 hρ1 j).hμ_pos
  γ := fun j => match j with
    | 0 => 1
    | m + 1 => (annulusStep hρ0 hρ1 m).γ_next
  γ_nonneg := fun j => by
    cases j with
    | zero => exact zero_le_one
    | succ m => exact (annulusStep hρ0 hρ1 m).hγ_pos.le
  reach := by
    intro j v w hv hw hv0 hwlast
    have := embedSubmodule_fin (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) j
    have := embedSubmodule_fin (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) (j + 1)
    let e0 := annulusEmbedEquiv hρ0 hρ1 j
    let e1 := annulusEmbedEquiv hρ0 hρ1 (j + 1)
    let v₀ := e1.symm v
    let w₀ := e1.symm w
    have hv₀ : ‖v₀‖ ≤ 2 := by simpa [v₀, e1.symm.norm_map] using hv
    have hw₀ : ‖w₀‖ ≤ 2 := by simpa [w₀, e1.symm.norm_map] using hw
    have hv0' : (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) •
        ((annulusJMinus hρ0 hρ1 j).toContinuousLinearMap.adjoint v₀)‖ := by
      have hadj := adjoint_comp_iso e0 e1 (annulusJMinus hρ0 hρ1 j) v
      rw [hadj, ← map_smul, e0.norm_map] at hv0
      exact hv0
    have hwlast' : (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) •
        ((annulusJPlus hρ0 hρ1 j).toContinuousLinearMap.adjoint w₀)‖ := by
      have hadj := adjoint_comp_iso e0 e1 (annulusJPlus hρ0 hρ1 j) w
      rw [hadj, ← map_smul, e0.norm_map] at hwlast
      exact hwlast
    obtain ⟨U₀, hU₀_mem, hU₀_re⟩ :=
      annulusStep_reach hρ0 hρ1 j v₀ w₀ hv₀ hw₀ hv0' hwlast'
    refine ⟨unitaryConj e1 U₀, mem_nilpBall_unitaryConj e1 hU₀_mem, ?_⟩
    have hinner : inner ℂ (unitaryConj e1 U₀ v) w = inner ℂ (U₀ v₀) w₀ := by
      rw [unitaryConj_apply]
      calc inner ℂ (e1 (U₀ (e1.symm v))) w
          = inner ℂ (e1 (U₀ (e1.symm v))) (e1 (e1.symm w)) := by rw [e1.apply_symm_apply]
        _ = inner ℂ (U₀ v₀) w₀ := e1.inner_map_map _ _
    rw [hinner]
    exact hU₀_re
  split := by
    intro j U_minus hUm U_plus hUp
    have := embedSubmodule_fin (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) j
    have := embedSubmodule_fin (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) (j + 1)
    let e0 := annulusEmbedEquiv hρ0 hρ1 j
    let e1 := annulusEmbedEquiv hρ0 hρ1 (j + 1)
    let Um₀ := unitaryConj e0.symm U_minus
    let Up₀ := unitaryConj e0.symm U_plus
    have hUm₀ : Um₀ ∈ nilpBall (annulusTower hρ0 hρ1 j).t := by
      have h := mem_nilpBall_unitaryConj e0.symm hUm
      rwa [unitaryConj_symm] at h
    have hUp₀ : Up₀ ∈ nilpBall (annulusTower hρ0 hρ1 j).t := by
      have h := mem_nilpBall_unitaryConj e0.symm hUp
      rwa [unitaryConj_symm] at h
    obtain ⟨U₀, hU₀_mem, hU₀_err⟩ :=
      annulusStep_split hρ0 hρ1 j hUm₀ hUp₀
    refine ⟨unitaryConj e1 U₀, mem_nilpBall_unitaryConj e1 hU₀_mem, ?_⟩
    set blk₀ : AnnulusE hρ0 hρ1 (j + 1) →L[ℂ] AnnulusE hρ0 hρ1 (j + 1) :=
      (annulusJMinus hρ0 hρ1 j).toContinuousLinearMap.comp
        (Um₀.comp (annulusJMinus hρ0 hρ1 j).toContinuousLinearMap.adjoint) +
      (annulusJPlus hρ0 hρ1 j).toContinuousLinearMap.comp
        (Up₀.comp (annulusJPlus hρ0 hρ1 j).toContinuousLinearMap.adjoint)
    have hblk_eq :
        ((e1.toLinearIsometry.comp ((annulusJMinus hρ0 hρ1 j).comp e0.symm.toLinearIsometry)).toContinuousLinearMap.comp
          (U_minus.comp (ContinuousLinearMap.adjoint (e1.toLinearIsometry.comp ((annulusJMinus hρ0 hρ1 j).comp e0.symm.toLinearIsometry)).toContinuousLinearMap)) +
         (e1.toLinearIsometry.comp ((annulusJPlus hρ0 hρ1 j).comp e0.symm.toLinearIsometry)).toContinuousLinearMap.comp
          (U_plus.comp (ContinuousLinearMap.adjoint (e1.toLinearIsometry.comp ((annulusJPlus hρ0 hρ1 j).comp e0.symm.toLinearIsometry)).toContinuousLinearMap))) =
        unitaryConj e1 blk₀ := by
      ext v
      apply congrArg Subtype.val
      change
        e1 (annulusJMinus hρ0 hρ1 j (e0.symm (U_minus
          (ContinuousLinearMap.adjoint (e1.toLinearIsometry.comp ((annulusJMinus hρ0 hρ1 j).comp e0.symm.toLinearIsometry)).toContinuousLinearMap v)))) +
        e1 (annulusJPlus hρ0 hρ1 j (e0.symm (U_plus
          (ContinuousLinearMap.adjoint (e1.toLinearIsometry.comp ((annulusJPlus hρ0 hρ1 j).comp e0.symm.toLinearIsometry)).toContinuousLinearMap v)))) =
        e1 (blk₀ (e1.symm v))
      rw [adjoint_comp_iso e0 e1 (annulusJMinus hρ0 hρ1 j) v,
        adjoint_comp_iso e0 e1 (annulusJPlus hρ0 hρ1 j) v, ← map_add]
      rfl
    rw [hblk_eq, ← unitaryConj_sub, norm_unitaryConj]
    exact hU₀_err
  γ_sum := by
    intro n hn
    refine gamma_sum_of_geom_bound
      (γ := fun j => match j with | 0 => 1 | m + 1 => (annulusStep hρ0 hρ1 m).γ_next)
      (μ := fun k => (annulusTower hρ0 hρ1 k).μ)
      hn (annulusTower hρ0 hρ1 n).hμ_pos.le ?_
    intro j hj
    dsimp only
    rw [(annulusStep hρ0 hρ1 j).hγ_eq]
    have hμ_le : (annulusTower hρ0 hρ1 j).μ_min ≤ (annulusTower hρ0 hρ1 n).μ :=
      (annulusTower_μ_min_antitone hρ0 hρ1 hj).trans (annulusTower hρ0 hρ1 n).hμ_min_le
    exact mul_le_mul_of_nonneg_left hμ_le (by positivity)
  A := annulusLimitOp hρ0 hρ1
  R := annulusR hρ0 hρ1
  transfer := by
    intro m U hU
    let e := annulusEmbedEquiv hρ0 hρ1 m
    let U₀ := unitaryConj e.symm U
    have hU₀ : U₀ ∈ nilpBall (annulusTower hρ0 hρ1 m).t := by
      have h := mem_nilpBall_unitaryConj e.symm hU
      rwa [unitaryConj_symm] at h
    let q := (annulusStep hρ0 hρ1 m).q_trans U₀
    obtain ⟨hq_aeval, hq_sup, hq_lip⟩ := (annulusStep hρ0 hρ1 m).hq_trans U₀ hU₀
    refine ⟨q, ?_, ?_, ?_⟩
    · -- Exact action on `embedSubmodule m`
      intro x
      let v := e.symm x
      have hx_eq : (x : AnnulusHilbert hρ0 hρ1) =
          embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m v := by
        have h := e.apply_symm_apply x
        exact (congrArg Subtype.val h).symm
      rw [hx_eq, annulusR, extendOperator_aeval_apply_embed _ _ _ _ q m (le_refl m) v,
        annulusRFin_self, hq_aeval]
      have hUv : (U x : AnnulusHilbert hρ0 hρ1) =
          embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) m (U₀ v) := by
        dsimp only [U₀, v]
        rw [unitaryConj_apply]
        have h1 : e (e.symm (U (e (e.symm x)))) = U x := by simp
        exact (congrArg Subtype.val h1).symm
      exact hUv.symm
    · -- `‖q(R m)‖ ≤ 1`
      have hq_fin_le : ∀ j (hj : m ≤ j), ‖Polynomial.aeval (annulusRFin hρ0 hρ1 m j hj) q‖ ≤ 1 := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base =>
          rw [annulusRFin_self, hq_aeval]
          exact hU₀.2
        | succ k hk ih =>
          rw [annulusRFin_succ hk]
          have hDF_q : ‖Polynomial.aeval (annulusStep hρ0 hρ1 k).res.DF q‖ ≤ 1 :=
            (annulusStep hρ0 hρ1 k).res.DF_aeval_norm_le q zero_le_one
              (fun z hz => (hq_sup z ((annulusStep hρ0 hρ1 k).hP_sub_K hz)).trans (by norm_num))
          exact (annulusRFin_step_aeval_norm_le hρ0 hρ1 k (annulusRFin hρ0 hρ1 m k hk) q).trans
            (max_le ih hDF_q)
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
      rw [one_mul]
      refine UniformSpace.Completion.induction_on v
        (isClosed_le (by fun_prop) (by fun_prop)) ?_
      intro a
      refine Quotient.inductionOn a ?_
      rintro ⟨j, x⟩
      let k := max m j
      have hmk : m ≤ k := le_max_left m j
      have hjk : j ≤ k := le_max_right m j
      change ‖Polynomial.aeval (annulusR hρ0 hρ1 m) q
          (embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) j x)‖ ≤
        ‖embed (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) j x‖
      rw [← embed_trans (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) hjk x]
      rw [annulusR, extendOperator_aeval_apply_embed _ _ _ _ q k hmk, embed_norm, embed_norm]
      calc ‖Polynomial.aeval (annulusRFin hρ0 hρ1 m k hmk) q
              (trans (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) hjk x)‖
          ≤ ‖Polynomial.aeval (annulusRFin hρ0 hρ1 m k hmk) q‖ *
              ‖trans (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) hjk x‖ := le_opNorm _ _
        _ ≤ 1 * ‖trans (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) hjk x‖ :=
            mul_le_mul_of_nonneg_right (hq_fin_le k hmk) (norm_nonneg _)
        _ = ‖trans (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1) hjk x‖ := one_mul _
    · -- `‖q(A_lim) - q(R m)‖ ≤ min 1 (γ (m + 1))`
      have hlip := poly_lipschitz (annulusLimitOp_isContraction hρ0 hρ1)
        (annulusR_isContraction hρ0 hρ1 m) q
      calc ‖Polynomial.aeval (annulusLimitOp hρ0 hρ1) q -
              Polynomial.aeval (annulusR hρ0 hρ1 m) q‖
          ≤ polyLipConst 1 q * ‖annulusLimitOp hρ0 hρ1 - annulusR hρ0 hρ1 m‖ := hlip
        _ ≤ (annulusStep hρ0 hρ1 m).L_q * (2 * (annulusTower hρ0 hρ1 (m + 1)).δ) :=
            mul_le_mul hq_lip (annulusLimitOp_sub_R_le hρ0 hρ1 m)
              (norm_nonneg (annulusLimitOp hρ0 hρ1 - annulusR hρ0 hρ1 m))
              (annulusStep hρ0 hρ1 m).hL_q_pos.le
        _ = 2 * (annulusStep hρ0 hρ1 m).L_q * (annulusTower hρ0 hρ1 (m + 1)).δ := by ring
        _ ≤ min 1 (annulusStep hρ0 hρ1 m).γ_next := (annulusStep hρ0 hρ1 m).hδ_trans

/-- Complete realization on `AnnulusHilbert hρ0 hρ1` before unitary transfer. -/
lemma annulusLimitOp_properties {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ¬ FiniteDimensional ℂ (AnnulusHilbert hρ0 hρ1) ∧
    spectrum ℂ (annulusLimitOp hρ0 hρ1) = halfAnnulus ρ ∧
    essentialSpectrum (annulusLimitOp hρ0 hρ1) = halfAnnulus ρ ∧
    IsContraction (annulusLimitOp hρ0 hρ1) ∧
    IsC00 (annulusLimitOp hρ0 hρ1) ∧
    IsTransitive (annulusLimitOp hρ0 hρ1) ∧
    (∀ x : AnnulusHilbert hρ0 hρ1, ρ * ‖x‖ ≤ ‖annulusLimitOp hρ0 hρ1 x‖) := by
  have hinf : ¬ FiniteDimensional ℂ (AnnulusHilbert hρ0 hρ1) :=
    InductiveHilbert.not_finiteDimensional (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1)
      (fun N => ⟨N, Nat.le_of_succ_le (annulusTower hρ0 hρ1 N).dim_ge⟩)
  have hcontr := annulusLimitOp_isContraction hρ0 hρ1
  obtain ⟨hspec, hess, hc00⟩ := prop_limit hcontr
    (embedSubmodule (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1))
    (embedSubmodule_mono (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1))
    (embedSubmodule_dense (AnnulusE hρ0 hρ1) (annulusIota hρ0 hρ1))
    (annulusLimitOp_resolvent_approx hρ0 hρ1)
    (annulusLimitOp_weyl hρ0 hρ1)
    (annulusLimitOp_c00_approx hρ0 hρ1)
  have htr : IsTransitive (annulusLimitOp hρ0 hρ1) :=
    (annulusMarkedTower hρ0 hρ1).isTransitive
  exact ⟨hinf, hspec, hess, hcontr, hc00, htr, annulusLimitOp_lower hρ0 hρ1⟩

end AnnulusTowerConstruction

section InverseAndPowers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- If `A` has `σ(A) = K_ρ` and `A * Ainv = 1`, `Ainv * A = 1`, then `B = ρ • Ainv` also has
`σ(B) = K_ρ`. -/
lemma spectrum_scaled_inv_halfAnnulus {A Ainv : H →L[ℂ] H} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hAAinv : A * Ainv = 1) (hAinvA : Ainv * A = 1)
    (hspec : spectrum ℂ A = halfAnnulus ρ) :
    spectrum ℂ ((ρ : ℂ) • Ainv) = halfAnnulus ρ := by
  set B : H →L[ℂ] H := (ρ : ℂ) • Ainv
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hAinv_unit : IsUnit Ainv := ⟨⟨Ainv, A, hAinvA, hAAinv⟩, rfl⟩
  let uAinv : (H →L[ℂ] H)ˣ := ⟨Ainv, A, hAinvA, hAAinv⟩
  have hB_unit : IsUnit B := by
    refine ⟨⟨B, (ρ : ℂ)⁻¹ • A, ?_, ?_⟩, rfl⟩
    · change ((ρ : ℂ) • Ainv) * ((ρ : ℂ)⁻¹ • A) = 1
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hρc, one_smul, hAinvA]
    · change ((ρ : ℂ)⁻¹ • A) * ((ρ : ℂ) • Ainv) = 1
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hρc, one_smul, hAAinv]
  ext z
  by_cases hz0 : z = 0
  · subst hz0
    have hnotB : (0 : ℂ) ∉ spectrum ℂ B := by
      rw [spectrum.mem_iff]
      simp only [map_zero, zero_sub, not_not]
      exact hB_unit.neg
    have hnotK : (0 : ℂ) ∉ halfAnnulus ρ := by
      intro hmem
      have h1 : ρ ≤ ‖(0 : ℂ)‖ := hmem.1
      rw [norm_zero] at h1
      linarith
    exact iff_of_false hnotB hnotK
  · have hident : algebraMap ℂ (H →L[ℂ] H) z - B =
        (((-z) • (1 : H →L[ℂ] H)) * (algebraMap ℂ (H →L[ℂ] H) ((ρ : ℂ) / z) - A)) * Ainv := by
      simp only [Algebra.algebraMap_eq_smul_one, B]
      rw [smul_mul_assoc, one_mul, smul_sub, smul_smul, neg_mul, mul_div_cancel₀ _ hz0,
        sub_mul, smul_mul_assoc, one_mul, neg_smul, smul_mul_assoc, hAAinv, neg_smul]
      abel
    let unz : (H →L[ℂ] H)ˣ :=
      ⟨(-z) • 1, (-z)⁻¹ • 1,
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ (neg_ne_zero.mpr hz0), one_smul, mul_one],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ (neg_ne_zero.mpr hz0), one_smul, mul_one]⟩
    have hunit_iff : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - B) ↔
        IsUnit (algebraMap ℂ (H →L[ℂ] H) ((ρ : ℂ) / z) - A) := by
      rw [hident]
      constructor
      · rintro ⟨v, hv⟩
        have hX : algebraMap ℂ (H →L[ℂ] H) ((ρ : ℂ) / z) - A =
            ((↑unz⁻¹ : H →L[ℂ] H) * (v : H →L[ℂ] H)) * (↑uAinv⁻¹ : H →L[ℂ] H) := by
          have hv' : (v : H →L[ℂ] H) = ((unz : H →L[ℂ] H) *
              (algebraMap ℂ (H →L[ℂ] H) ((ρ : ℂ) / z) - A)) * (uAinv : H →L[ℂ] H) := hv
          rw [hv']
          symm
          calc ((↑unz⁻¹ : H →L[ℂ] H) *
                  (((unz : H →L[ℂ] H) * (algebraMap ℂ (H →L[ℂ] H) ((ρ : ℂ) / z) - A)) *
                    (uAinv : H →L[ℂ] H))) * (↑uAinv⁻¹ : H →L[ℂ] H)
              = (((↑unz⁻¹ : H →L[ℂ] H) * (unz : H →L[ℂ] H)) *
                  (algebraMap ℂ (H →L[ℂ] H) ((ρ : ℂ) / z) - A)) *
                  ((uAinv : H →L[ℂ] H) * (↑uAinv⁻¹ : H →L[ℂ] H)) := by simp only [mul_assoc]
            _ = (1 * (algebraMap ℂ (H →L[ℂ] H) ((ρ : ℂ) / z) - A)) * 1 := by
                  rw [unz.inv_mul, uAinv.mul_inv]
            _ = algebraMap ℂ (H →L[ℂ] H) ((ρ : ℂ) / z) - A := by rw [one_mul, mul_one]
        rw [hX]
        exact (unz⁻¹.isUnit.mul v.isUnit).mul uAinv⁻¹.isUnit
      · intro h
        exact (unz.isUnit.mul h).mul hAinv_unit
    have hspec_iff : z ∈ spectrum ℂ B ↔ (ρ : ℂ) / z ∈ halfAnnulus ρ := by
      rw [← hspec, spectrum.mem_iff, spectrum.mem_iff, hunit_iff]
    rw [hspec_iff]
    have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnorm_div : ‖(ρ : ℂ) / z‖ = ρ / ‖z‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    have hre_div : ((ρ : ℂ) / z).re = ρ * z.re / Complex.normSq z := by
      rw [div_eq_mul_inv, Complex.inv_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    have hnsq_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    simp only [halfAnnulus, Set.mem_ofPred_eq, hnorm_div, hre_div]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · exact (div_le_one hzn_pos).mp h2
      · have hle := (le_div_iff₀ hzn_pos).mp h1
        nlinarith
      · have hmul : 0 ≤ ρ * z.re := (div_nonneg_iff.mp h3).elim
          (fun h => h.1) (fun h => absurd h.2 (not_le_of_gt hnsq_pos))
        nlinarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · exact (le_div_iff₀ hzn_pos).mpr (by nlinarith)
      · exact (div_le_one hzn_pos).mpr h1
      · exact div_nonneg (mul_nonneg hρ0.le h3) hnsq_pos.le

omit [CompleteSpace H] in
/-- For `k ≥ 2`, if `σ(T) = K_ρ` (`0 < ρ < 1`), then `𝕋 ⊆ σ(T ^ k)`. -/
lemma unitCircle_subset_spectrum_pow_of_halfAnnulus {T : H →L[ℂ] H} {ρ : ℝ}
    (_hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hspec : spectrum ℂ T = halfAnnulus ρ)
    {k : ℕ} (hk : 2 ≤ k) :
    unitCircle ⊆ spectrum ℂ (T ^ k) := by
  intro w hw
  have hw_norm : ‖w‖ = 1 := mem_unitCircle.mp hw
  let θ : ℝ := Complex.arg w
  have hθ_lo : -Real.pi < θ := Complex.neg_pi_lt_arg w
  have hθ_hi : θ ≤ Real.pi := Complex.arg_le_pi w
  let φ : ℝ := θ / (k : ℝ)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hφ_lo : -(Real.pi / 2) ≤ φ := by
    dsimp [φ]
    rw [le_div_iff₀ hk_pos]
    nlinarith [Real.pi_pos]
  have hφ_hi : φ ≤ Real.pi / 2 := by
    dsimp [φ]
    rw [div_le_iff₀ hk_pos]
    nlinarith [Real.pi_pos]
  let z : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hz_re : 0 ≤ z.re := by
    dsimp [z]
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc ⟨hφ_lo, hφ_hi⟩
  have hz_mem : z ∈ spectrum ℂ T := by
    rw [hspec]
    exact ⟨by rw [hz_norm]; exact hρ1.le, by rw [hz_norm], hz_re⟩
  have hzk : z ^ k = w := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have harg : (k : ℂ) * ((φ : ℂ) * Complex.I) = (θ : ℂ) * Complex.I := by
      dsimp [φ]
      have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hkc]
    rw [harg]
    have hw_polar := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul] at hw_polar
    exact hw_polar
  rw [← hzk]
  exact spectrum.pow_mem_pow T k hz_mem

end InverseAndPowers

section MainHalfAnnulusTheorems

/-- **Proposition 8.3 (Unconditional core)**:
For every `0 < ρ < 1` and every separable infinite-dimensional complex Hilbert space `H`,
there unconditionally exists an invertible contraction `A` on `H` (with inverse `Ainv`) such that
`σ(A) = σ_e(A) = K_ρ`, `‖A‖ ≤ 1`, `‖ρ A⁻¹‖ ≤ 1`, `A ∈ C₀₀`, and both `A` and `A⁻¹` are transitive. -/
theorem prop_annulus_unconditional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (A Ainv : H →L[ℂ] H),
      A * Ainv = 1 ∧ Ainv * A = 1 ∧
      spectrum ℂ A = halfAnnulus ρ ∧
      essentialSpectrum A = halfAnnulus ρ ∧
      IsContraction A ∧
      IsContraction ((ρ : ℂ) • Ainv) ∧
      IsC00 A ∧
      IsTransitive A ∧
      IsTransitive Ainv := by
  obtain ⟨hinf_lim, hspec_lim, hess_lim, hcontr_lim, hc00_lim, htr_lim, hlo_lim⟩ :=
    annulusLimitOp_properties hρ0 hρ1
  obtain ⟨U⟩ := exists_unitary_equiv (AnnulusHilbert hρ0 hρ1) hinf_lim H hinf
  let A : H →L[ℂ] H := unitaryConj U (annulusLimitOp hρ0 hρ1)
  have hA_spec : spectrum ℂ A = halfAnnulus ρ := by
    rw [spectrum_unitaryConj, hspec_lim]
  have hA_ess : essentialSpectrum A = halfAnnulus ρ := by
    rw [essentialSpectrum_unitaryConj, hess_lim]
  have hA_contr : IsContraction A := isContraction_unitaryConj hcontr_lim U
  have hA_c00 : IsC00 A := isC00_unitaryConj hc00_lim U
  have hA_tr : IsTransitive A := isTransitive_unitaryConj htr_lim U
  have hA_lo : ∀ x : H, ρ * ‖x‖ ≤ ‖A x‖ := lower_bound_unitaryConj U hlo_lim
  -- Invertibility of `A` from `0 ∉ halfAnnulus ρ`.
  have h0_not : (0 : ℂ) ∉ spectrum ℂ A := by
    rw [hA_spec]
    intro h0
    have h1 : ρ ≤ ‖(0 : ℂ)‖ := h0.1
    rw [norm_zero] at h1
    linarith
  have hA_unit : IsUnit A := by
    rw [spectrum.mem_iff] at h0_not
    simp only [map_zero, zero_sub, not_not] at h0_not
    simpa using h0_not.neg
  rcases hA_unit with ⟨u, hu⟩
  let Ainv : H →L[ℂ] H := ↑u⁻¹
  have hAAinv : A * Ainv = 1 := by
    rw [← hu]
    exact u.mul_inv
  have hAinvA : Ainv * A = 1 := by
    rw [← hu]
    exact u.inv_mul
  -- `B = ρ • Ainv` is a contraction.
  let B : H →L[ℂ] H := (ρ : ℂ) • Ainv
  have hB_contr : IsContraction B := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    rw [one_mul]
    dsimp only [B]
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    have h1 := hA_lo (Ainv x)
    have h2 : A (Ainv x) = x := by
      change (A * Ainv) x = x
      rw [hAAinv]; rfl
    rwa [h2] at h1
  -- `σ(B) = halfAnnulus ρ`.
  have hB_spec : spectrum ℂ B = halfAnnulus ρ :=
    spectrum_scaled_inv_halfAnnulus hρ0 hAAinv hAinvA hA_spec
  -- Transitivity of `B` via analytic continuation along the negative real ray.
  let Uray : Set ℂ := Complex.ofReal '' Set.Iic (0 : ℝ)
  have hU_conn : IsPreconnected Uray :=
    (isPreconnected_Iic (a := (0 : ℝ))).image Complex.ofReal Complex.continuous_ofReal.continuousOn
  have h0U : (0 : ℂ) ∈ Uray := ⟨0, Set.mem_Iic.mpr le_rfl, Complex.ofReal_zero⟩
  have hz₀U : ((-(‖B‖ + 1) : ℝ) : ℂ) ∈ Uray :=
    ⟨-(‖B‖ + 1), Set.mem_Iic.mpr (by linarith [norm_nonneg B]), rfl⟩
  have hz₀_norm : ‖B‖ < ‖((-(‖B‖ + 1) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [norm_nonneg B])]
    linarith
  have hU_sub : Uray ⊆ resolventSet ℂ B := by
    rintro _ ⟨t, ht, rfl⟩
    have hnot : (t : ℂ) ∉ spectrum ℂ B := by
      rw [hB_spec]
      rintro ⟨h1, _, hre⟩
      simp only [Complex.ofReal_re] at hre
      have ht0 : t = 0 := le_antisymm ht hre
      rw [ht0, Complex.ofReal_zero, norm_zero] at h1
      linarith
    exact not_not.mp hnot
  have hAB : A * B = (ρ : ℂ) • 1 := by
    dsimp only [B]
    rw [mul_smul_comm, hAAinv]
  have hB_tr : IsTransitive B :=
    isTransitive_of_inv_transitive hAB hU_sub hU_conn h0U hz₀U hz₀_norm hA_tr
  have hAinv_tr : IsTransitive Ainv := by
    intro M hM
    have hMB : IsClosedInvariant B M := by
      refine ⟨hM.1, fun x hx => ?_⟩
      dsimp only [B]
      rw [smul_apply]
      exact M.smul_mem (ρ : ℂ) (hM.2 x hx)
    exact hB_tr M hMB
  exact ⟨A, Ainv, hAAinv, hAinvA, hA_spec, hA_ess, hA_contr, hB_contr, hA_c00, hA_tr, hAinv_tr⟩

/-- **Proposition 8.3 (Full statement with higher powers via Brown–Chevreau–Pearcy)**:
For every `0 < ρ < 1` and every separable infinite-dimensional complex Hilbert space `H`
satisfying `BCPTheorem H`, there exists an invertible contraction `A` on `H` (with inverse `Ainv`)
such that `σ(A) = σ_e(A) = K_ρ`, `‖A‖ ≤ 1`, `‖ρ A⁻¹‖ ≤ 1`, `A ∈ C₀₀`, both `A` and `A⁻¹` are
transitive, and for every `k ≥ 2`, neither `A ^ k` nor `Ainv ^ k` is transitive. -/
theorem prop_annulus
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    (hBCP : BCPTheorem H) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (A Ainv : H →L[ℂ] H),
      A * Ainv = 1 ∧ Ainv * A = 1 ∧
      spectrum ℂ A = halfAnnulus ρ ∧
      essentialSpectrum A = halfAnnulus ρ ∧
      IsContraction A ∧
      IsContraction ((ρ : ℂ) • Ainv) ∧
      IsC00 A ∧
      IsTransitive A ∧
      IsTransitive Ainv ∧
      (∀ k : ℕ, 2 ≤ k → ¬ IsTransitive (A ^ k) ∧ ¬ IsTransitive (Ainv ^ k)) := by
  obtain ⟨A, Ainv, hAAinv, hAinvA, hA_spec, hA_ess, hA_contr, hB_contr, hA_c00, hA_tr, hAinv_tr⟩ :=
    prop_annulus_unconditional hinf hρ0 hρ1
  refine ⟨A, Ainv, hAAinv, hAinvA, hA_spec, hA_ess, hA_contr, hB_contr, hA_c00, hA_tr, hAinv_tr, ?_⟩
  set B : H →L[ℂ] H := (ρ : ℂ) • Ainv
  have hB_spec : spectrum ℂ B = halfAnnulus ρ :=
    spectrum_scaled_inv_halfAnnulus hρ0 hAAinv hAinvA hA_spec
  intro k hk
  have hk_pos : 0 < k := by omega
  have hAk_contr : IsContraction (A ^ k) := by
    calc ‖A ^ k‖ ≤ ‖A‖ ^ k := norm_pow_le' A hk_pos
      _ ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg A) hA_contr k
      _ = 1 := one_pow k
  have hBk_contr : IsContraction (B ^ k) := by
    calc ‖B ^ k‖ ≤ ‖B‖ ^ k := norm_pow_le' B hk_pos
      _ ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg B) hB_contr k
      _ = 1 := one_pow k
  have hAk_circ : unitCircle ⊆ spectrum ℂ (A ^ k) :=
    unitCircle_subset_spectrum_pow_of_halfAnnulus hρ0 hρ1 hA_spec hk
  have hBk_circ : unitCircle ⊆ spectrum ℂ (B ^ k) :=
    unitCircle_subset_spectrum_pow_of_halfAnnulus hρ0 hρ1 hB_spec hk
  have hAk_not : ¬ IsTransitive (A ^ k) := hBCP.not_transitive (A ^ k) hAk_contr hAk_circ
  have hBk_not : ¬ IsTransitive (B ^ k) := hBCP.not_transitive (B ^ k) hBk_contr hBk_circ
  refine ⟨hAk_not, ?_⟩
  intro hAinvk_tr
  apply hBk_not
  intro M hM
  have hρk : ((ρ : ℂ) ^ k) ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hρ0.ne')
  have hBk_eq : B ^ k = ((ρ : ℂ) ^ k) • (Ainv ^ k) := smul_pow (ρ : ℂ) Ainv k
  have hMAinvk : IsClosedInvariant (Ainv ^ k) M := by
    refine ⟨hM.1, fun x hx => ?_⟩
    have h1 : (Ainv ^ k) x = (((ρ : ℂ) ^ k)⁻¹) • ((B ^ k) x) := by
      rw [hBk_eq, smul_apply, smul_smul, inv_mul_cancel₀ hρk, one_smul]
    rw [h1]
    exact M.smul_mem _ (hM.2 x hx)
  exact hAinvk_tr M hMAinvk

end MainHalfAnnulusTheorems

end SpectraTransitive
