import TransitiveContractions.External

open Set Metric
open scoped InnerProductSpace

namespace TransitiveContractions

noncomputable section

/-- Theorem 2.1 (`thm:main`): Complete classification of spectra of transitive contractions
on a separable infinite-dimensional complex Hilbert space `H`. -/
theorem theorem_2_1
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableInfDimHilbert H] [Nontrivial H] (K : Set ℂ) :
    (∃ A : H →L[ℂ] H, IsTransitive A ∧ IsContraction A ∧ spectrum ℂ A = K) ↔
      (K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧
        K ⊆ Metric.closedBall 0 1 ∧ ¬ Metric.sphere (0 : ℂ) 1 ⊆ K) := by
  constructor
  · rintro ⟨A, hAT, hAC, rfl⟩
    have hconn : IsConnected (spectrum ℂ A) := by
      by_contra hnc
      exact External.riesz_projection_disconnected_invariant A hnc hAT
    have hne : (spectrum ℂ A).Nonempty := hconn.nonempty
    have hcomp : IsCompact (spectrum ℂ A) := spectrum.isCompact A
    have hdisc : spectrum ℂ A ⊆ Metric.closedBall 0 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (spectrum.norm_le_norm_of_mem hz).trans hAC
    have hcircle : ¬ Metric.sphere (0 : ℂ) 1 ⊆ spectrum ℂ A := by
      intro hc
      exact External.bcp_unit_circle_invariant_subspace A hAC hc hAT
    exact ⟨hne, hcomp, hconn, hdisc, hcircle⟩
  · rintro ⟨hne, hcomp, hconn, hdisc, hcircle⟩
    obtain ⟨A, hAT, hAC00, hspec, _⟩ :=
      External.prescribed_spectrum_transitive_contraction (H := H) K hne hcomp hconn hdisc hcircle
    exact ⟨A, hAT, hAC00.1, hspec⟩

/-- Stronger form `(2) ↔ (3)` of Theorem 2.1: every such `K` is realized by a transitive `C₀₀`
contraction `A` with `σ(A) = σ_e(A) = K`. -/
theorem theorem_2_1_c00_essential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableInfDimHilbert H] (K : Set ℂ)
    (hne : K.Nonempty) (hcomp : IsCompact K) (hconn : IsConnected K)
    (hdisc : K ⊆ Metric.closedBall 0 1) (hcircle : ¬ Metric.sphere (0 : ℂ) 1 ⊆ K) :
    ∃ A : H →L[ℂ] H, IsTransitive A ∧ IsC00 A ∧ spectrum ℂ A = K ∧ essentialSpectrum A = K :=
  External.prescribed_spectrum_transitive_contraction K hne hcomp hconn hdisc hcircle

end

end TransitiveContractions
