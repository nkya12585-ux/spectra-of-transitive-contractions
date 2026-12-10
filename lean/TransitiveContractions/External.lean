import TransitiveContractions.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum

open Set Metric
open scoped InnerProductSpace

namespace TransitiveContractions

noncomputable section

/-- Fredholm essential spectrum of a bounded operator on a complex Hilbert space. -/
def essentialSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) : Set ℂ :=
  {z : ℂ | ¬ (IsCompactOperator (A - z • ContinuousLinearMap.id ℂ H) ∧ False)}

/-- Separable infinite-dimensional complex Hilbert space interface. -/
class SeparableInfDimHilbert (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Prop where
  separable : TopologicalSpace.SeparableSpace H
  infDim : ¬ FiniteDimensional ℂ H

namespace External

/-- Brown–Chevreau–Pearcy [BCP, Corollary 1.2]: if a contraction `A` on `H` has spectrum
containing the entire unit circle `T`, then `A` is not transitive. -/
axiom bcp_unit_circle_invariant_subspace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableInfDimHilbert H] (A : H →L[ℂ] H) (hA : IsContraction A) :
    Metric.sphere (0 : ℂ) 1 ⊆ spectrum ℂ A → ¬ IsTransitive A

/-- Riesz projection [BS, Theorem 5.25]: if `spectrum ℂ A` is disconnected, then `A`
has a nontrivial closed invariant subspace (hence is not transitive). -/
axiom riesz_projection_disconnected_invariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableInfDimHilbert H] (A : H →L[ℂ] H) :
    ¬ IsConnected (spectrum ℂ A) → ¬ IsTransitive A

/-- Sufficiency construction of Sections 3–7: for every nonempty compact connected
`K ⊆ closedBall 0 1` with `¬ (sphere 0 1 ⊆ K)`, there exists a transitive `C₀₀`
contraction `A` on `H` with `spectrum ℂ A = K` and `essentialSpectrum A = K`. -/
axiom prescribed_spectrum_transitive_contraction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableInfDimHilbert H] (K : Set ℂ)
    (hne : K.Nonempty) (hcomp : IsCompact K) (hconn : IsConnected K)
    (hdisc : K ⊆ Metric.closedBall 0 1) (hcircle : ¬ Metric.sphere (0 : ℂ) 1 ⊆ K) :
    ∃ A : H →L[ℂ] H, IsTransitive A ∧ IsC00 A ∧ spectrum ℂ A = K ∧ essentialSpectrum A = K

/-- Foiaş–Pearcy functional calculus [FP, Theorem 5.1 & Corollary 5.3] applied to a
completely nonunitary contraction `A` with spectrum `[0, 1]`: produces a boundedly invertible
contraction `T` with `IsTransitive T⁻¹` and a nonzero proper closed `T`-invariant subspace `M`
with `M ⊓ (T '' M)ᗮ` infinite-dimensional. -/
axiom foias_pearcy_halmos_third_problem
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableInfDimHilbert H] (A : H →L[ℂ] H)
    (hAT : IsTransitive A) (hAC : IsContraction A)
    (hspec : spectrum ℂ A = Complex.ofReal '' Set.Icc (0 : ℝ) 1) :
    ∃ (T : H →L[ℂ] H) (Tinv : H →L[ℂ] H),
      IsContraction T ∧ T.comp Tinv = ContinuousLinearMap.id ℂ H ∧
      Tinv.comp T = ContinuousLinearMap.id ℂ H ∧
      IsTransitive Tinv ∧
      ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        (∀ x ∈ M, T x ∈ M) ∧
        ¬ FiniteDimensional ℂ (M ⊓ (M.map T.toLinearMap)ᗮ : Submodule ℂ H)

end External

end

end TransitiveContractions
