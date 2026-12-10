import SpectraTransitive.Defs
import SpectraTransitive.Coupling
import SpectraTransitive.AuxBlocks
import SpectraTransitive.NilpotentApprox
import SpectraTransitive.PeakInterpolation
import SpectraTransitive.SchurNilpotent
import SpectraTransitive.FiniteExtension
import SpectraTransitive.InductiveLimit
import SpectraTransitive.MarkedSeparation
import SpectraTransitive.HilbertTransfer
import SpectraTransitive.ExternalTheorems
import SpectraTransitive.AccretiveSemigroup
import SpectraTransitive.InverseTransitivity
import SpectraTransitive.NonClosedTransitive
import SpectraTransitive.HomogeneousObstruction
import SpectraTransitive.DirectInterval
import SpectraTransitive.MainTheorem
import SpectraTransitive.HalfAnnulus

/-!
# Spectra of Transitive Contractions and Halmos's Third Problem

Top-level umbrella module importing the complete Lean 4 formalization of
*Spectra of Transitive Contractions and Halmos's Third Problem*.

## Main Results
- **Theorem 1.1 `(2) ⇒ (3)`** (`SpectraTransitive.exists_transitive_C00_contraction_with_spectrum`):
  100% unconditional, axiom-free construction of a transitive `C₀₀` contraction `A` on any
  separable infinite-dimensional complex Hilbert space `H` with prescribed spectrum and
  Fredholm essential spectrum `σ(A) = σ_e(A) = K`.
- **Theorem 1.1** (`SpectraTransitive.thm_main`): full equivalence `(1) ↔ (2) ↔ (3)`
  (with `(1) ⇒ (2)` parameterized explicitly by `RieszConnectedness H` and `BCPTheorem H`).
- **Corollary 8.1** (`SpectraTransitive.cor_halmos`): negative answer to Halmos's third problem
  (parameterized explicitly by `FoiasPearcyTransfer H`).
- **Corollary 8.2** (`SpectraTransitive.cor_accretive`): 100% unconditional bounded accretive
  quasinilpotent transitive `Q` and contractive transitive semigroup `e^{-sQ}` with strong stability.
- **Proposition 8.3** (`SpectraTransitive.prop_annulus_unconditional` and
  `SpectraTransitive.prop_annulus`): contractive half-annulus realization with both `A` and `A⁻¹`
  unconditionally transitive, and nontrivial invariant subspaces for `A^j` (`|j| ≥ 2`) under `BCPTheorem H`.
- **Propositions 9.1 & 9.2** (`SpectraTransitive.prop_homogeneous_spectrum`,
  `SpectraTransitive.prop_homogeneous_metric`): 100% unconditional obstructions for homogeneous towers.
- **Section 10.2** (`SpectraTransitive.cor_transitive_contractions_not_norm_closed`):
  transitivity of `A_ε = (A² + 2ε A)/(1 + 2ε)` via Balakrishnan square-root integral and
  non-closedness of the set of transitive contractions.
- **Appendix B, Proposition B.1** (`SpectraTransitive.prop_interval_direct_unconditional` and
  `SpectraTransitive.prop_interval_direct`): elementary Runge-free direct construction for `[0, 1]`.
-/
