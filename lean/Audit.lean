import SpectraTransitive
import Lean.Util.FoldConsts

set_option pp.universes false

#check @SpectraTransitive.exists_transitive_C00_contraction_with_spectrum
#check @SpectraTransitive.thm_main
#check @SpectraTransitive.cor_halmos
#check @SpectraTransitive.cor_accretive
#check @SpectraTransitive.prop_annulus_unconditional
#check @SpectraTransitive.prop_annulus
#check @SpectraTransitive.prop_interval_direct_unconditional
#print SpectraTransitive.BCPTheorem
#print SpectraTransitive.RieszConnectedness
#print SpectraTransitive.FoiasPearcyTransfer
#print axioms SpectraTransitive.exists_transitive_C00_contraction_with_spectrum
#print axioms SpectraTransitive.thm_main
#print axioms SpectraTransitive.cor_halmos
#print axioms SpectraTransitive.cor_accretive
#print axioms SpectraTransitive.prop_annulus_unconditional
#print axioms SpectraTransitive.prop_annulus
#print axioms SpectraTransitive.prop_interval_direct_unconditional
#print axioms SpectraTransitive.claude_coupling
#print axioms SpectraTransitive.polynomial_interpolation
#print axioms SpectraTransitive.prop_extension_step
#print axioms SpectraTransitive.prop_limit
#print axioms SpectraTransitive.MarkedTowerData.isTransitive
#print axioms SpectraTransitive.exists_unitary_equiv

run_elab do
  let env ← Lean.getEnv
  for root in #[`SpectraTransitive.exists_transitive_C00_contraction_with_spectrum,
      `SpectraTransitive.MainConstruction.A_lim_isTransitive,
      `SpectraTransitive.MainConstruction.mainMarkedTowerData,
      `SpectraTransitive.MainConstruction.A_lim_prop_limit,
      `SpectraTransitive.thm_main, `SpectraTransitive.cor_halmos] do
    let some ci := env.find? root | throwError "Missing audited declaration: {root}"
    let deps := ci.getUsedConstantsAsSet.toList.filter fun n =>
      "SpectraTransitive".isPrefixOf n.toString
    Lean.logInfo m!"DIRECT DEPENDENCIES {root}: {deps}"

/-- Regression check for the previous constant-universe placeholder. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (0 : ℂ) ∉ SpectraTransitive.essentialSpectrum (ContinuousLinearMap.id ℂ H) := by
  simp only [SpectraTransitive.essentialSpectrum, Set.mem_setOf_eq, zero_smul, sub_zero]
  exact fun h => h ContinuousLinearMap.IsFredholm.id
