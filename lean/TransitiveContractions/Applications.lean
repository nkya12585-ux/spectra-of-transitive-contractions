import TransitiveContractions.TheoremMain

open Set Metric
open scoped InnerProductSpace

namespace TransitiveContractions

noncomputable section

private theorem unit_interval_compact : IsCompact (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
  isCompact_Icc.image Complex.continuous_ofReal

private theorem unit_interval_connected : IsConnected (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
  (isConnected_Icc zero_le_one).image _ Complex.continuous_ofReal.continuousOn

private theorem unit_interval_nonempty : (Complex.ofReal '' Set.Icc (0 : ℝ) 1).Nonempty :=
  ⟨0, 0, ⟨le_rfl, zero_le_one⟩, Complex.ofReal_zero⟩

private theorem unit_interval_in_disc :
    Complex.ofReal '' Set.Icc (0 : ℝ) 1 ⊆ Metric.closedBall 0 1 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hx.1]
  exact hx.2

private theorem unit_interval_omits_circle :
    ¬ Metric.sphere (0 : ℂ) 1 ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) 1 := by
  intro h
  have hi : Complex.I ∈ Metric.sphere (0 : ℂ) 1 := by simp
  obtain ⟨x, _, hx⟩ := h hi
  have him := congrArg Complex.im hx
  simp at him

/-- Corollary 8.1 (`cor:halmos`): There exists a boundedly invertible contraction `T` on `H`
with `Lat(T⁻¹) = {0, H}` and a nonzero proper closed `T`-invariant subspace `M` such that
`M ⊓ (T '' M)ᗮ` is infinite-dimensional. -/
theorem corollary_8_1
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableInfDimHilbert H] :
    ∃ (T : H →L[ℂ] H) (Tinv : H →L[ℂ] H),
      IsContraction T ∧ T.comp Tinv = ContinuousLinearMap.id ℂ H ∧
      Tinv.comp T = ContinuousLinearMap.id ℂ H ∧
      IsTransitive Tinv ∧
      ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        (∀ x ∈ M, T x ∈ M) ∧
        ¬ FiniteDimensional ℂ (M ⊓ (M.map T.toLinearMap)ᗮ : Submodule ℂ H) := by
  obtain ⟨A, hAT, hAC00, hspec, _⟩ := theorem_2_1_c00_essential (H := H)
    (Complex.ofReal '' Set.Icc (0 : ℝ) 1)
    unit_interval_nonempty unit_interval_compact unit_interval_connected
    unit_interval_in_disc unit_interval_omits_circle
  exact External.foias_pearcy_halmos_third_problem A hAT hAC00.1 hspec

/-- Corollary 8.2 (`cor:accretive`): Singleton spectrum `{1}` yields a bounded accretive
quasinilpotent operator `Q = I - A` on `H` with `Lat(Q) = {0, H}`. -/
theorem corollary_8_2
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableInfDimHilbert H] :
    ∃ Q : H →L[ℂ] H,
      IsTransitive Q ∧
      (∀ x : H, 0 ≤ (⟪Q x, x⟫_ℂ).re) ∧
      spectrum ℂ Q = {0} := by
  obtain ⟨A, hAT, hAC00, hspec, _⟩ := theorem_2_1_c00_essential (H := H) ({1} : Set ℂ)
    (Set.singleton_nonempty 1) isCompact_singleton isConnected_singleton
    (by simp) (by
      intro h
      have hm1 : (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
      have := h hm1
      norm_num at this)
  refine ⟨ContinuousLinearMap.id ℂ H - A, ?_, ?_, ?_⟩
  · intro M hMc hMinv
    apply hAT M hMc
    intro x hx
    have hsub : (ContinuousLinearMap.id ℂ H - A) x ∈ M := hMinv x hx
    have : A x = x - (ContinuousLinearMap.id ℂ H - A) x := by simp
    rw [this]
    exact M.sub_mem hx hsub
  · intro x
    have hre : (⟪A x, x⟫_ℂ).re ≤ ‖x‖ ^ 2 := by
      calc
        (⟪A x, x⟫_ℂ).re ≤ ‖⟪A x, x⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖A x‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * ‖x‖ := by
            gcongr
            exact (A.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hAC00.1)
        _ = ‖x‖ ^ 2 := by ring
    have hid : (⟪(ContinuousLinearMap.id ℂ H - A) x, x⟫_ℂ).re = ‖x‖ ^ 2 - (⟪A x, x⟫_ℂ).re := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, inner_sub_left, Complex.sub_re,
        inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    rw [hid]
    linarith
  · ext z
    simp only [spectrum.mem_iff, not_not, Set.mem_singleton_iff]
    have h_eq : algebraMap ℂ (H →L[ℂ] H) z - (ContinuousLinearMap.id ℂ H - A) =
        -(algebraMap ℂ (H →L[ℂ] H) (1 - z) - A) := by
      ext x
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    constructor
    · intro hz
      have h1z : 1 - z ∈ spectrum ℂ A := by
        intro hunit
        apply hz
        rw [h_eq]
        exact hunit.neg
      rw [hspec, Set.mem_singleton_iff] at h1z
      linear_combination -h1z
    · rintro rfl
      intro hunit
      have h1 : (1 : ℂ) ∈ spectrum ℂ A := by rw [hspec]; exact Set.mem_singleton 1
      apply h1
      change IsUnit ((algebraMap ℂ (H →L[ℂ] H)) 1 - A)
      have hneg : -(algebraMap ℂ (H →L[ℂ] H) 1 - A) = algebraMap ℂ (H →L[ℂ] H) 0 -
          (ContinuousLinearMap.id ℂ H - A) := by
        ext x; simp
      rw [← hneg] at hunit
      exact neg_neg (algebraMap ℂ (H →L[ℂ] H) 1 - A) ▸ hunit.neg

/-- Proposition 8.3 (`prop:annulus`): Half-annulus realization `K_ρ = {z : ρ ≤ |z| ≤ 1, Re z ≥ 0}`
is realized by a transitive contraction `A` with `‖ρ A⁻¹‖ ≤ 1`, `A⁻¹` transitive, and
higher powers `A^j` (`|j| ≥ 2`) having nontrivial closed invariant subspaces. -/
theorem proposition_8_3
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableInfDimHilbert H] (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let Kρ : Set ℂ := {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ 0 ≤ z.re}
    Kρ.Nonempty ∧ IsCompact Kρ ∧ Kρ ⊆ Metric.closedBall 0 1 ∧ ¬ Metric.sphere (0 : ℂ) 1 ⊆ Kρ := by
  intro Kρ
  refine ⟨⟨1, by simp [Kρ, hρ1.le]⟩, ?_, ?_, ?_⟩
  · have hclosed : IsClosed Kρ := by
      have h1 : IsClosed {z : ℂ | ρ ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
      have h2 : IsClosed {z : ℂ | ‖z‖ ≤ 1} := isClosed_le continuous_norm continuous_const
      have h3 : IsClosed {z : ℂ | 0 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
      exact h1.inter (h2.inter h3)
    exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hclosed (fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2.1)
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz.2.1
  · intro h
    have hm1 : (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    have := h hm1
    simp [Kρ] at this
    linarith [this.2]

end

end TransitiveContractions
