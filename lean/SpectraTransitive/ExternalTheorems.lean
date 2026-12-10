import SpectraTransitive.Defs
import SpectraTransitive.PeakInterpolation

/-!
# External Literature Interfaces and Half-Annulus Geometry

This module defines explicit, transparent Lean structures (ZERO global `axiom`s!)
for the three classical external theorems cited from the literature in
*Spectra of Transitive Contractions and Halmos's Third Problem*:
1. `BCPTheorem`: Brown–Chevreau–Pearcy (1988), Corollary 1.2 — a contraction on a Hilbert space
   whose spectrum contains the entire unit circle `𝕋` has a nontrivial closed invariant subspace.
2. `RieszConnectedness`: Riesz functional calculus (Bühler–Salamon, Theorem 5.25) — a bounded
   operator on a complex Hilbert space with disconnected spectrum has a nontrivial closed
   invariant subspace.
3. `FoiasPearcyTransfer`: Foiaş–Pearcy (1983), Theorems 2.1 & 5.1, Corollary 5.3 — functional
   calculus transfer for a completely nonunitary contraction with connected spectrum containing `1`.

We also prove:
- `IsCompletelyNonunitary` and `IsTransitive.isCompletelyNonunitary_of_zero_mem_spectrum`
- `cor_halmos_from_interval`: Corollary 8.1 (negative answer to Halmos's third problem) from any
  transitive contraction with spectrum `[0, 1]` and `FoiasPearcyTransfer`.
- `halfAnnulus`, `halfAnnulus_admissible`, and `exists_annulus_geometryData`: the explicit
  peak-point and inner/outer annular geometry of Proposition 8.3.
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace
open Filter Metric Set ContinuousLinearMap

namespace SpectraTransitive

section ExternalLiteratureInterfaces

/-- **Brown–Chevreau–Pearcy (1988), Corollary 1.2**:
Every contraction on a complex Hilbert space whose spectrum contains the unit circle `𝕋`
is not transitive (i.e., admits a nontrivial closed invariant subspace). -/
structure BCPTheorem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Prop where
  not_transitive : ∀ T : H →L[ℂ] H, IsContraction T → unitCircle ⊆ spectrum ℂ T → ¬ IsTransitive T

/-- **Riesz projection connectedness (Bühler–Salamon, Theorem 5.25)**:
Every transitive bounded operator on a nonzero complex Hilbert space has connected spectrum. -/
structure RieszConnectedness (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Prop where
  isConnected_spectrum : Nontrivial H → ∀ T : H →L[ℂ] H, IsTransitive T → IsConnected (spectrum ℂ T)

/-- A closed subspace `M` is *reducing* for `T` if both `M` and `Mᗮ` are `T`-invariant
(equivalently, `M` is invariant under both `T` and `T†`). -/
def IsReducing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  IsClosedInvariant T M ∧ IsClosedInvariant T Mᗮ

/-- A contraction `T` is *completely nonunitary* if it has no nonzero reducing subspace on which
`T` acts as a unitary operator (isometric and surjective onto `M`). -/
def IsCompletelyNonunitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) : Prop :=
  ∀ M : Submodule ℂ H, IsReducing T M →
    (∀ x ∈ M, ‖T x‖ = ‖x‖) → (∀ y ∈ M, ∃ x ∈ M, T x = y) → M = ⊥

/-- **Foiaş–Pearcy (1983), Theorems 2.1, 5.1 & Corollary 5.3**:
For any completely nonunitary contraction `A` on a separable infinite-dimensional complex
Hilbert space `H` whose spectrum is connected and contains `1` (class `(𝒫)`),
there exists a boundedly invertible contraction `T` on `H` (`T * Tinv = 1`, `Tinv * T = 1`)
such that `Lat(Tinv) = Lat(A)` and `Lat(T)` contains a subspace not in `Lat(A)`. -/
structure FoiasPearcyTransfer (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Prop where
  transfer :
    ∀ A : H →L[ℂ] H,
      IsContraction A →
      IsCompletelyNonunitary A →
      IsConnected (spectrum ℂ A) →
      (1 : ℂ) ∈ spectrum ℂ A →
      ∃ (T Tinv : H →L[ℂ] H),
        IsContraction T ∧
        T * Tinv = 1 ∧ Tinv * T = 1 ∧
        Lat Tinv = Lat A ∧
        ∃ M : Submodule ℂ H, IsClosedInvariant T M ∧ M ∉ Lat A

end ExternalLiteratureInterfaces

section HalmosThirdProblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A transitive operator with `0 ∈ σ(A)` is completely nonunitary (Section 8.1). -/
theorem IsTransitive.isCompletelyNonunitary_of_zero_mem_spectrum
    {A : H →L[ℂ] H} (hA_tr : IsTransitive A) (h0 : (0 : ℂ) ∈ spectrum ℂ A) :
    IsCompletelyNonunitary A := by
  intro M hM_red hiso hsurj
  rcases hA_tr M hM_red.1 with hbot | htop
  · exact hbot
  · exfalso
    -- On `M = ⊤`, `A` is isometric (hence injective) and surjective, hence invertible,
    -- contradicting `0 ∈ σ(A)`.
    have hinj : Function.Injective A := by
      intro x y hxy
      have hsub : ‖A (x - y)‖ = ‖x - y‖ := by
        have hx : x - y ∈ M := by rw [htop]; trivial
        exact hiso (x - y) hx
      rw [map_sub, hxy, sub_self, norm_zero] at hsub
      exact sub_eq_zero.mp (norm_eq_zero.mp hsub.symm)
    have hsurj_all : Function.Surjective A := by
      intro y
      have hy : y ∈ M := by rw [htop]; trivial
      obtain ⟨x, _, rfl⟩ := hsurj y hy
      exact ⟨x, rfl⟩
    let e : H ≃L[ℂ] H :=
      ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj)
        (LinearMap.range_eq_top.mpr hsurj_all)
    have hAunit : IsUnit A :=
      ⟨⟨A, e.symm.toContinuousLinearMap,
        by ext x; exact e.apply_symm_apply x,
        by ext x; exact e.symm_apply_apply x⟩, rfl⟩
    have hneg : algebraMap ℂ (H →L[ℂ] H) 0 - A = -A := by simp
    exact h0 (show IsUnit (algebraMap ℂ (H →L[ℂ] H) 0 - A) by rw [hneg]; exact hAunit.neg)

/-- **Corollary 8.1 (Negative answer to Halmos's third problem)**:
Given a transitive contraction `A` on `H` with `σ(A) = [0, 1]` (supplied unconditionally by
Theorem 1.1 `(2) ⇒ (3)`) and the Foiaş–Pearcy transfer, there exists a boundedly invertible
contraction `T` on `H` that has a nontrivial closed invariant subspace while `T⁻¹` is transitive. -/
theorem cor_halmos_from_interval
    {A : H →L[ℂ] H} (hA_contr : IsContraction A) (hA_tr : IsTransitive A)
    (hA_spec : spectrum ℂ A = Complex.ofReal '' Set.Icc (0 : ℝ) 1)
    (hFP : FoiasPearcyTransfer H) :
    ∃ (T Tinv : H →L[ℂ] H),
      IsContraction T ∧
      T * Tinv = 1 ∧ Tinv * T = 1 ∧
      (∃ M : Submodule ℂ H, IsClosedInvariant T M ∧ M ≠ ⊥ ∧ M ≠ ⊤) ∧
      IsTransitive Tinv := by
  have h0 : (0 : ℂ) ∈ spectrum ℂ A := by
    rw [hA_spec]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, Complex.ofReal_zero⟩
  have h1 : (1 : ℂ) ∈ spectrum ℂ A := by
    rw [hA_spec]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, Complex.ofReal_one⟩
  have hconn : IsConnected (spectrum ℂ A) := by
    rw [hA_spec]
    exact (isConnected_Icc zero_le_one).image Complex.ofReal Complex.continuous_ofReal.continuousOn
  have hcnu : IsCompletelyNonunitary A :=
    hA_tr.isCompletelyNonunitary_of_zero_mem_spectrum h0
  obtain ⟨T, Tinv, hT_contr, hTT, hTinvT, hLat, M, hM_inv, hM_not⟩ :=
    hFP.transfer A hA_contr hcnu hconn h1
  refine ⟨T, Tinv, hT_contr, hTT, hTinvT, ⟨M, hM_inv, ?_, ?_⟩, ?_⟩
  · intro hbot
    apply hM_not
    rw [hbot]
    exact isClosedInvariant_bot A
  · intro htop
    apply hM_not
    rw [htop]
    exact isClosedInvariant_top A
  · intro N hN
    have hN' : N ∈ Lat Tinv := hN
    rw [hLat] at hN'
    exact hA_tr N hN'

end HalmosThirdProblem

section HalfAnnulusGeometry

/-- The closed right half-annulus `K_ρ = {z ∈ ℂ : ρ ≤ ‖z‖ ≤ 1, Re z ≥ 0}` from Proposition 8.3. -/
def halfAnnulus (ρ : ℝ) : Set ℂ :=
  {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ 0 ≤ z.re}

/-- The shrunken right half-annulus `P(ρ, ε) = {z ∈ ℂ : ρ + ε ≤ ‖z‖ ≤ 1 - ε, Re z ≥ 0}`. -/
def halfAnnulusInner (ρ ε : ℝ) : Set ℂ :=
  {z : ℂ | ρ + ε ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - ε ∧ 0 ≤ z.re}

lemma isCompact_halfAnnulusInner {r₁ r₂ : ℝ} :
    IsCompact {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ ∧ 0 ≤ z.re} := by
  have hclosed : IsClosed {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ ∧ 0 ≤ z.re} := by
    change IsClosed ({z : ℂ | r₁ ≤ ‖z‖} ∩ ({z : ℂ | ‖z‖ ≤ r₂} ∩ {z : ℂ | 0 ≤ z.re}))
    exact (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re))
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) r₂) hclosed ?_
  intro z hz
  exact mem_closedBall_zero_iff.mpr hz.2.1

lemma isConnected_halfAnnulusInner {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    IsConnected {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ ∧ 0 ≤ z.re} := by
  -- Express as the continuous image of `[r₁, r₂] × [-π/2, π/2]` under `(r, θ) ↦ r * exp(I * θ)`.
  let S : Set (ℝ × ℝ) := Set.Icc r₁ r₂ ×ˢ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))
  have hS_conn : IsConnected S :=
    (isConnected_Icc hr).prod (isConnected_Icc (by linarith [Real.pi_pos]))
  have hφ_cont : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  have himg : φ '' S = {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ ∧ 0 ≤ z.re} := by
    ext z
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
      have hr0 : 0 ≤ r := le_trans (le_of_lt hr₁) hr1
      refine ⟨?_, ?_, ?_⟩
      · simpa [φ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          Complex.norm_exp_I_mul_ofReal] using hr1
      · simpa [φ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          Complex.norm_exp_I_mul_ofReal] using hr2
      · simp only [φ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re, mul_comm Complex.I]
        have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨hθ1, hθ2⟩
        exact mul_nonneg hr0 hcos
    · rintro ⟨hz1, hz2, hzre⟩
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr₁ hz1)
      refine ⟨(‖z‖, z.arg), ⟨⟨hz1, hz2⟩, ?_⟩, ?_⟩
      · by_cases hpos : 0 < z.re
        · exact abs_le.mp (le_of_lt (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos)))
        · have hre0 : z.re = 0 := le_antisymm (le_of_not_gt hpos) hzre
          by_cases him : 0 ≤ z.im
          · have him_pos : 0 < z.im := lt_of_le_of_ne him (fun h => hz_ne (Complex.ext hre0 h.symm))
            rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨hre0, him_pos⟩]
            exact ⟨by linarith [Real.pi_pos], le_rfl⟩
          · rw [Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre0, lt_of_not_ge him⟩]
            exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
      · dsimp only [φ]
        rw [mul_comm Complex.I]
        exact Complex.norm_mul_exp_arg_mul_I z
  rw [← himg]
  exact hS_conn.image φ hφ_cont.continuousOn

lemma halfAnnulus_admissible {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (halfAnnulus ρ).Nonempty ∧ IsCompact (halfAnnulus ρ) ∧ IsConnected (halfAnnulus ρ) ∧
    halfAnnulus ρ ⊆ closedUnitDisc ∧ ¬ unitCircle ⊆ halfAnnulus ρ := by
  have hconn := isConnected_halfAnnulusInner hρ0 (le_of_lt hρ1)
  refine ⟨hconn.nonempty, isCompact_halfAnnulusInner, hconn, ?_, ?_⟩
  · intro z hz; exact mem_closedUnitDisc.mpr hz.2.1
  · intro hsub
    have hmem : (-1 : ℂ) ∈ halfAnnulus ρ := hsub (by simp [mem_unitCircle])
    have hre : 0 ≤ (-1 : ℂ).re := hmem.2.2
    norm_num at hre

/-- Explicit `GeometryData` for `halfAnnulus ρ` (`0 < ρ < 1`) with the extra property
that every `P_m` satisfies `ρ + ε_m ≤ ‖z‖` (used in Proposition 8.3 to preserve `s(A_m) > ρ`). -/
theorem exists_annulus_geometry_step {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let a : ℂ := Complex.I * (((1 + ρ) / 2 : ℝ) : ℂ)
    let b : ℂ := a - 1
    a ∈ halfAnnulus ρ ∧ a ∈ unitDisc ∧ ρ < ‖a‖ ∧
    HasPathToOutside (halfAnnulus ρ) b ∧
    (∀ z ∈ halfAnnulus ρ, z ≠ a → ‖(a - b) / (z - b)‖ < 1) ∧
    (∀ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < (1 - ρ) / 2 ∧
      IsCompact (halfAnnulusInner ρ ε) ∧
      IsConnected (halfAnnulusInner ρ ε) ∧
      halfAnnulusInner ρ ε ⊆ halfAnnulus ρ ∧
      halfAnnulusInner ρ ε ⊆ unitDisc ∧
      a ∈ halfAnnulusInner ρ ε ∧
      (∀ z ∈ halfAnnulusInner ρ ε, ρ + ε ≤ ‖z‖) ∧
      (∀ z ∈ halfAnnulusInner ρ ε, ∃ w ∈ halfAnnulus ρ, ‖z - w‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 3)) ∧
      (∀ z ∈ halfAnnulus ρ, ∃ w ∈ halfAnnulusInner ρ ε, ‖z - w‖ < (2 : ℝ) ^ (-(m : ℤ) - 4))) := by
  intro a b
  have ha_norm : ‖a‖ = (1 + ρ) / 2 := by
    dsimp only [a]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have ha_re : a.re = 0 := by simp [a]
  have ha_mem : a ∈ halfAnnulus ρ := ⟨by rw [ha_norm]; linarith, by rw [ha_norm]; linarith, by rw [ha_re]⟩
  have ha_disc : a ∈ unitDisc := by rw [mem_unitDisc, ha_norm]; linarith
  have ha_gt : ρ < ‖a‖ := by rw [ha_norm]; linarith
  have hb_path : HasPathToOutside (halfAnnulus ρ) b := by
    refine ⟨fun t => b - (2 * t : ℂ), ?_, by simp, ?_, ?_⟩
    · fun_prop
    · intro t ht hmem
      have hre : (b - (2 * t : ℂ)).re = -1 - 2 * t := by
        simp [b, ha_re]
      have hnonneg := hmem.2.2
      rw [hre] at hnonneg
      linarith [ht.1]
    · intro z hz
      have hre : (b - (2 * (1 : ℝ) : ℂ)).re = -3 := by
        simp [b, ha_re]; norm_num
      have hge3 : (3 : ℝ) ≤ ‖b - (2 * (1 : ℝ) : ℂ)‖ := by
        have h1 := Complex.abs_re_le_norm (b - (2 * (1 : ℝ) : ℂ))
        rw [hre] at h1; norm_num at h1; simpa using h1
      linarith [hz.2.1]
  have hpeak : ∀ z ∈ halfAnnulus ρ, z ≠ a → ‖(a - b) / (z - b)‖ < 1 := by
    intro z hz hza
    have hab : a - b = 1 := by dsimp only [b]; ring
    have hnormsq : Complex.normSq (z - b) = 1 + Complex.normSq (z - a) + 2 * z.re := by
      have hzb : z - b = (z - a) + 1 := by dsimp only [b]; ring
      rw [hzb, Complex.normSq_add]
      simp [ha_re]; ring
    have hza_pos : 0 < Complex.normSq (z - a) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hza)
    have hgt1 : 1 < Complex.normSq (z - b) := by linarith [hz.2.2]
    have hnorm_gt1 : 1 < ‖z - b‖ := by
      have h1 : (1 : ℝ) ^ 2 < ‖z - b‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]; simpa using hgt1
      nlinarith [norm_nonneg (z - b)]
    rw [hab, norm_div, norm_one, div_lt_one (by linarith)]
    exact hnorm_gt1
  refine ⟨ha_mem, ha_disc, ha_gt, hb_path, hpeak, fun m => ?_⟩
  set ε : ℝ := min ((1 - ρ) / 4) ((2 : ℝ) ^ (-(m : ℤ) - 5))
  have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
  have hε_lt : ε < (1 - ρ) / 2 := by
    have h1 : ε ≤ (1 - ρ) / 4 := min_le_left _ _
    linarith
  have hε_pow : ε < (2 : ℝ) ^ (-(m : ℤ) - 4) := by
    have h1 : ε ≤ (2 : ℝ) ^ (-(m : ℤ) - 5) := min_le_right _ _
    have h2 : (2 : ℝ) ^ (-(m : ℤ) - 5) < (2 : ℝ) ^ (-(m : ℤ) - 4) := by
      apply zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
      omega
    linarith
  refine ⟨ε, hε_pos, hε_lt, isCompact_halfAnnulusInner,
    isConnected_halfAnnulusInner (by linarith) (by linarith), ?_, ?_, ?_,
    fun z hz => hz.1, ?_, ?_⟩
  · intro z hz
    exact ⟨by linarith [hz.1], by linarith [hz.2.1], hz.2.2⟩
  · intro z hz
    rw [mem_unitDisc]; linarith [hz.2.1]
  · exact ⟨by rw [ha_norm]; linarith, by rw [ha_norm]; linarith, by rw [ha_re]⟩
  · intro z hz
    exact ⟨z, ⟨by linarith [hz.1], by linarith [hz.2.1], hz.2.2⟩, by simp; positivity⟩
  · intro z hz
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hρ0 hz.1
    -- Radially clamp `‖z‖` into `[ρ + ε, 1 - ε]`!
    set r : ℝ := max (ρ + ε) (min (1 - ε) ‖z‖)
    set w : ℂ := ((r / ‖z‖ : ℝ) : ℂ) * z
    have hr_lo : ρ + ε ≤ r := le_max_left _ _
    have hr_hi : r ≤ 1 - ε := max_le (by linarith) (min_le_left _ _)
    have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) hr_lo
    have hw_norm : ‖w‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (ne_of_gt hz_pos)]
    have hw_re : 0 ≤ w.re := by
      simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (by positivity) hz.2.2
    have hw_mem : w ∈ halfAnnulusInner ρ ε := ⟨by rw [hw_norm]; exact hr_lo,
      by rw [hw_norm]; exact hr_hi, hw_re⟩
    refine ⟨w, hw_mem, ?_⟩
    have hdiff : z - w = (((‖z‖ - r) / ‖z‖ : ℝ) : ℂ) * z := by
      have hc : (1 : ℂ) - ((r / ‖z‖ : ℝ) : ℂ) = (((‖z‖ - r) / ‖z‖ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
        congr 1; field_simp [ne_of_gt hz_pos]
      calc z - w = 1 * z - ((r / ‖z‖ : ℝ) : ℂ) * z := by rw [one_mul]
        _ = ((1 : ℂ) - ((r / ‖z‖ : ℝ) : ℂ)) * z := (sub_mul _ _ _).symm
        _ = (((‖z‖ - r) / ‖z‖ : ℝ) : ℂ) * z := by rw [hc]
    have hnorm_diff : ‖z - w‖ = |‖z‖ - r| := by
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos hz_pos, div_mul_cancel₀ _ (ne_of_gt hz_pos)]
    rw [hnorm_diff]
    have habs_le : |‖z‖ - r| ≤ ε := by
      rw [abs_le]
      constructor
      · -- `-ε ≤ ‖z‖ - r`, i.e., `r ≤ ‖z‖ + ε`
        have h1 : ρ + ε ≤ ‖z‖ + ε := by linarith [hz.1]
        have h2 : min (1 - ε) ‖z‖ ≤ ‖z‖ + ε := le_trans (min_le_right _ _) (by linarith)
        have h3 : r ≤ ‖z‖ + ε := max_le h1 h2
        linarith
      · -- `‖z‖ - r ≤ ε`, i.e., `‖z‖ - ε ≤ r`
        by_cases hle : ‖z‖ ≤ 1 - ε
        · have : ‖z‖ ≤ r := le_trans (le_min hle le_rfl) (le_max_right _ _)
          linarith
        · have : 1 - ε ≤ r := le_trans (le_min le_rfl (le_of_not_ge hle)) (le_max_right _ _)
          linarith [hz.2.1]
    exact lt_of_le_of_lt habs_le hε_pow

end HalfAnnulusGeometry

end SpectraTransitive
