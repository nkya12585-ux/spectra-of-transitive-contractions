import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Core Definitions and Basic Operator Theory

This module defines the fundamental notions from *Spectra of Transitive Contractions
and Halmos's Third Problem*:
- Closed invariant subspaces `IsClosedInvariant`, lattice `Lat`, transitivity `IsTransitive`
- Contractions `IsContraction`, class `C₀₀` (`IsC00`), and Fredholm essential spectrum
  `essentialSpectrum` (using Mathlib's `ContinuousLinearMap.IsFredholm`)
- Cyclic nilpotents `IsCyclicNilpotent` and the nilpotent unit ball `nilpBall` (`ℐ(t)`)
- Polynomial Lipschitz constant `polyLipConst` (`C_R(p)`) and the telescoping bound `poly_lipschitz`
- Section 2 basic spectral properties of transitive operators and contractions
- Section 10.1 pure Sz.-Nagy–Foiaş class dichotomy for transitive contractions
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace
open Filter Metric Set Polynomial ContinuousLinearMap

namespace SpectraTransitive

/-- The open unit disc `𝔻 = {z ∈ ℂ : ‖z‖ < 1}`. -/
def unitDisc : Set ℂ := Metric.ball 0 1

/-- The closed unit disc `𝔻̄ = {z ∈ ℂ : ‖z‖ ≤ 1}`. -/
def closedUnitDisc : Set ℂ := Metric.closedBall 0 1

/-- The unit circle `𝕋 = {z ∈ ℂ : ‖z‖ = 1}`. -/
def unitCircle : Set ℂ := Metric.sphere 0 1

@[simp] lemma mem_unitDisc {z : ℂ} : z ∈ unitDisc ↔ ‖z‖ < 1 := by
  simp [unitDisc]

@[simp] lemma mem_closedUnitDisc {z : ℂ} : z ∈ closedUnitDisc ↔ ‖z‖ ≤ 1 := by
  simp [closedUnitDisc]

@[simp] lemma mem_unitCircle {z : ℂ} : z ∈ unitCircle ↔ ‖z‖ = 1 := by
  simp [unitCircle]

section HilbertBasics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A submodule `M` of `H` is a closed `T`-invariant subspace. -/
def IsClosedInvariant (T : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  IsClosed (M : Set H) ∧ ∀ x ∈ M, T x ∈ M

/-- The lattice `Lat(T)` of closed `T`-invariant subspaces. -/
def Lat (T : H →L[ℂ] H) : Set (Submodule ℂ H) :=
  {M | IsClosedInvariant T M}

/-- A bounded operator `T` is *transitive* if its only closed invariant subspaces are `{0}` and `H`. -/
def IsTransitive (T : H →L[ℂ] H) : Prop :=
  ∀ M : Submodule ℂ H, IsClosedInvariant T M → M = ⊥ ∨ M = ⊤

/-- A bounded operator `T` is a *contraction* if `‖T‖ ≤ 1`. -/
def IsContraction (T : H →L[ℂ] H) : Prop :=
  ‖T‖ ≤ 1

/-- A bounded operator `T` is of class `C₀₀` if `Tⁿ → 0` and `(T*)ⁿ → 0` strongly. -/
def IsC00 (T : H →L[ℂ] H) : Prop :=
  (∀ x : H, Tendsto (fun n : ℕ => (T ^ n) x) atTop (nhds 0)) ∧
  (∀ x : H, Tendsto (fun n : ℕ => ((ContinuousLinearMap.adjoint T) ^ n) x) atTop (nhds 0))

/-- The Fredholm essential spectrum `σ_e(T)` of `T ∈ B(H)`. -/
def essentialSpectrum (T : H →L[ℂ] H) : Set ℂ :=
  {z : ℂ | ¬ (T - z • ContinuousLinearMap.id ℂ H).IsFredholm}

lemma isClosedInvariant_bot (T : H →L[ℂ] H) : IsClosedInvariant T ⊥ := by
  refine ⟨?_, ?_⟩
  · simpa using (isClosed_singleton : IsClosed ({(0 : H)} : Set H))
  · intro x hx
    simp only [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

lemma isClosedInvariant_top (T : H →L[ℂ] H) : IsClosedInvariant T ⊤ :=
  ⟨isClosed_univ, fun _ _ => trivial⟩

lemma isClosedInvariant_orthogonal_adjoint {T : H →L[ℂ] H} {M : Submodule ℂ H}
    (hM : IsClosedInvariant T M) :
    IsClosedInvariant (ContinuousLinearMap.adjoint T) Mᗮ := by
  refine ⟨M.isClosed_orthogonal, ?_⟩
  intro y hy x hx
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hy (T x) (hM.2 x hx)

lemma IsTransitive.adjoint {T : H →L[ℂ] H} (hT : IsTransitive T) :
    IsTransitive (ContinuousLinearMap.adjoint T) := by
  intro M hM
  have hM' : IsClosedInvariant T Mᗮ := by
    have := isClosedInvariant_orthogonal_adjoint hM
    rwa [ContinuousLinearMap.adjoint_adjoint] at this
  rcases hT Mᗮ hM' with h | h
  · right
    have : CompleteSpace M := hM.1.completeSpace_coe
    have h2 : Mᗮᗮ = (⊥ : Submodule ℂ H)ᗮ := congrArg (fun S : Submodule ℂ H => Sᗮ) h
    simpa [Submodule.orthogonal_orthogonal] using h2
  · left
    have : CompleteSpace M := hM.1.completeSpace_coe
    have h2 : Mᗮᗮ = (⊤ : Submodule ℂ H)ᗮ := congrArg (fun S : Submodule ℂ H => Sᗮ) h
    simpa [Submodule.orthogonal_orthogonal] using h2

lemma isClosedInvariant_ker_sub_smul (T : H →L[ℂ] H) (z : ℂ) :
    IsClosedInvariant T (T - z • ContinuousLinearMap.id ℂ H).ker := by
  refine ⟨(T - z • ContinuousLinearMap.id ℂ H).isClosed_ker, ?_⟩
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  change (T - z • ContinuousLinearMap.id ℂ H) x = 0 at hx
  change (T - z • ContinuousLinearMap.id ℂ H) (T x) = 0
  have hTx : T x = z • x := sub_eq_zero.mp hx
  simp [hTx]

lemma isClosedInvariant_closure_range_sub_smul (T : H →L[ℂ] H) (z : ℂ) :
    IsClosedInvariant T (T - z • ContinuousLinearMap.id ℂ H).range.topologicalClosure := by
  refine ⟨Submodule.isClosed_topologicalClosure _, ?_⟩
  intro y hy
  have hmem : ∀ u ∈ (T - z • ContinuousLinearMap.id ℂ H).range,
      T u ∈ (T - z • ContinuousLinearMap.id ℂ H).range := by
    rintro _ ⟨x, rfl⟩
    refine ⟨T x, ?_⟩
    simp [map_sub, map_smul]
  have hmaps : Set.MapsTo T ((T - z • ContinuousLinearMap.id ℂ H).range : Set H)
      ((T - z • ContinuousLinearMap.id ℂ H).range.topologicalClosure : Set H) := by
    intro u hu
    exact Submodule.le_topologicalClosure _ (hmem u hu)
  have hsub : T '' closure ((T - z • ContinuousLinearMap.id ℂ H).range : Set H) ⊆
      closure (T '' ((T - z • ContinuousLinearMap.id ℂ H).range : Set H)) :=
    image_closure_subset_closure_image T.continuous
  have hcl_sub : closure (T '' ((T - z • ContinuousLinearMap.id ℂ H).range : Set H)) ⊆
      ((T - z • ContinuousLinearMap.id ℂ H).range.topologicalClosure : Set H) :=
    closure_minimal (by rintro _ ⟨u, hu, rfl⟩; exact hmaps hu)
      (Submodule.isClosed_topologicalClosure _)
  exact hcl_sub (hsub ⟨y, hy, rfl⟩)

lemma isClosedInvariant_of_eq_smul_id (z : ℂ) (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) :
    IsClosedInvariant (z • ContinuousLinearMap.id ℂ H) M :=
  ⟨hM, fun x hx => M.smul_mem z hx⟩

/-- A scalar multiple of the identity is not transitive if `H` has two linearly independent vectors. -/
lemma not_isTransitive_smul_id_of_two_linIndep {z : ℂ} {x y : H}
    (hx : x ≠ 0) (hy : y ∉ Submodule.span ℂ ({x} : Set H)) :
    ¬ IsTransitive (z • ContinuousLinearMap.id ℂ H) := by
  intro htr
  let M : Submodule ℂ H := Submodule.span ℂ ({x} : Set H)
  have : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton x)
  have hclosed : IsClosed (M : Set H) := M.isClosed_of_finiteDimensional
  rcases htr M (isClosedInvariant_of_eq_smul_id z M hclosed) with hbot | htop
  · have hxM : x ∈ M := Submodule.subset_span (Set.mem_singleton x)
    rw [hbot] at hxM
    exact hx ((Submodule.mem_bot ℂ).mp hxM)
  · exact hy (show y ∈ M by rw [htop]; trivial)

/-- An infinite-dimensional Hilbert space admits two linearly independent vectors. -/
lemma exists_two_linIndep_of_infiniteDimensional (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ x y : H, x ≠ 0 ∧ y ∉ Submodule.span ℂ ({x} : Set H) := by
  have hnt : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hinf inferInstance
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hne : Submodule.span ℂ ({x} : Set H) ≠ ⊤ := by
    intro htop
    have : FiniteDimensional ℂ (Submodule.span ℂ ({x} : Set H)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton x)
    have : FiniteDimensional ℂ H := by
      have e : (Submodule.span ℂ ({x} : Set H)) ≃ₗ[ℂ] H :=
        LinearEquiv.ofTop _ htop
      exact Module.Finite.equiv e
    exact hinf inferInstance
  obtain ⟨y, hy⟩ : ∃ y : H, y ∉ Submodule.span ℂ ({x} : Set H) := by
    by_contra hall
    push Not at hall
    exact hne (eq_top_iff.mpr fun v _ => hall v)
  exact ⟨x, y, hx, hy⟩

/-- Helper: every unit in `H →L[ℂ] H` is a Fredholm operator. -/
lemma isUnit_isFredholm {S : H →L[ℂ] H} (hS : IsUnit S) : S.IsFredholm := by
  rcases hS with ⟨u, rfl⟩
  let uinv : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
  let e : H ≃L[ℂ] H :=
    { toFun := (u : H →L[ℂ] H)
      map_add' := (u : H →L[ℂ] H).map_add
      map_smul' := (u : H →L[ℂ] H).map_smul
      invFun := uinv
      left_inv := fun x => by
        change (uinv * (u : H →L[ℂ] H)) x = x
        have hmul : uinv * (u : H →L[ℂ] H) = 1 := u.inv_mul
        rw [hmul]; rfl
      right_inv := fun x => by
        change ((u : H →L[ℂ] H) * uinv) x = x
        have hmul : (u : H →L[ℂ] H) * uinv = 1 := u.mul_inv
        rw [hmul]; rfl
      continuous_toFun := (u : H →L[ℂ] H).continuous
      continuous_invFun := uinv.continuous }
  have he : (e : H →L[ℂ] H) = (u : H →L[ℂ] H) := rfl
  rw [← he]
  exact e.isFredholm

/-- Section 2: A transitive operator on an infinite-dimensional Hilbert space has empty
point spectrum (no eigenvalues). -/
theorem IsTransitive.ker_sub_smul_eq_bot (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsTransitive T) (z : ℂ) :
    (T - z • ContinuousLinearMap.id ℂ H).ker = ⊥ := by
  rcases hT _ (isClosedInvariant_ker_sub_smul T z) with hbot | htop
  · exact hbot
  · exfalso
    have hTeq : T = z • ContinuousLinearMap.id ℂ H := by
      ext x
      have hx : x ∈ (T - z • ContinuousLinearMap.id ℂ H).ker := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hx
      exact sub_eq_zero.mp hx
    obtain ⟨x, y, hx, hy⟩ := exists_two_linIndep_of_infiniteDimensional hinf
    rw [hTeq] at hT
    exact not_isTransitive_smul_id_of_two_linIndep hx hy hT

/-- Section 2: Every translate `T - z I` of a transitive operator has dense range. -/
theorem IsTransitive.range_sub_smul_dense (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsTransitive T) (z : ℂ) :
    (T - z • ContinuousLinearMap.id ℂ H).range.topologicalClosure = ⊤ := by
  rcases hT _ (isClosedInvariant_closure_range_sub_smul T z) with hbot | htop
  · exfalso
    have hTeq : T = z • ContinuousLinearMap.id ℂ H := by
      ext x
      have hx : (T - z • ContinuousLinearMap.id ℂ H) x ∈
          (T - z • ContinuousLinearMap.id ℂ H).range.topologicalClosure :=
        Submodule.le_topologicalClosure _ ⟨x, rfl⟩
      rw [hbot] at hx
      exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp hx)
    obtain ⟨x, y, hx, hy⟩ := exists_two_linIndep_of_infiniteDimensional hinf
    rw [hTeq] at hT
    exact not_isTransitive_smul_id_of_two_linIndep hx hy hT
  · exact htop

/-- Essential spectrum is always contained in the spectrum. -/
theorem essentialSpectrum_subset_spectrum (T : H →L[ℂ] H) :
    essentialSpectrum T ⊆ spectrum ℂ T := by
  intro z hz hnot
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - T) := hnot
  have hS : IsUnit (T - z • ContinuousLinearMap.id ℂ H) := by
    have hneg : T - z • ContinuousLinearMap.id ℂ H = -(algebraMap ℂ (H →L[ℂ] H) z - T) := by
      ext x; simp [Algebra.algebraMap_eq_smul_one]
    rw [hneg]; exact hu.neg
  exact hz (isUnit_isFredholm hS)

/-- Section 2: For a transitive operator `T` on an infinite-dimensional Hilbert space,
`σ(T) = σ_e(T)`. -/
theorem IsTransitive.spectrum_eq_essentialSpectrum (hinf : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsTransitive T) :
    spectrum ℂ T = essentialSpectrum T := by
  refine Set.Subset.antisymm ?_ (essentialSpectrum_subset_spectrum T)
  intro z hz hfred
  let S := T - z • ContinuousLinearMap.id ℂ H
  have hker : S.ker = ⊥ := hT.ker_sub_smul_eq_bot hinf z
  have hclosed : IsClosed (S.range : Set H) := hfred.isClosed_range
  have hrange_top : S.range = ⊤ := by
    have hcl := hT.range_sub_smul_dense hinf z
    rwa [hclosed.submodule_topologicalClosure_eq] at hcl
  let e : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective S hker hrange_top
  have hSunit : IsUnit S :=
    ⟨⟨S, e.symm.toContinuousLinearMap,
      by ext x; exact e.apply_symm_apply x,
      by ext x; exact e.symm_apply_apply x⟩, rfl⟩
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - T) := by
    have hneg : algebraMap ℂ (H →L[ℂ] H) z - T = -S := by
      ext x
      simp [S, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_comm]
    rw [hneg]
    exact hSunit.neg
  exact hz hu

/-- Basic spectral properties of a contraction on a nontrivial Hilbert space:
`σ(T)` is nonempty, compact, and contained in `𝔻̄`. -/
theorem IsContraction.spectrum_nonempty [Nontrivial H] (T : H →L[ℂ] H) :
    (spectrum ℂ T).Nonempty :=
  spectrum.nonempty T

theorem IsContraction.spectrum_isCompact (T : H →L[ℂ] H) :
    IsCompact (spectrum ℂ T) :=
  spectrum.isCompact T

theorem IsContraction.spectrum_subset_closedUnitDisc {T : H →L[ℂ] H} (hT : IsContraction T) :
    spectrum ℂ T ⊆ closedUnitDisc := by
  intro z hz
  have h1 : z ∈ Metric.closedBall (0 : ℂ) (‖T‖ * ‖(1 : H →L[ℂ] H)‖) :=
    spectrum.subset_closedBall_norm_mul T hz
  have hone : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hmul : ‖T‖ * ‖(1 : H →L[ℂ] H)‖ ≤ 1 := by
    calc ‖T‖ * ‖(1 : H →L[ℂ] H)‖ ≤ 1 * 1 :=
          mul_le_mul hT hone (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  simp only [mem_closedUnitDisc]
  exact (mem_closedBall_zero_iff.mp h1).trans hmul

/-- Section 2: If `A` is a contraction whose spectrum meets `𝕋`, then `‖Aⁿ‖ = 1` for all `n ≥ 1`. -/
theorem IsContraction.norm_pow_eq_one_of_spectrum_inter_unitCircle
    {A : H →L[ℂ] H} (hA : IsContraction A)
    (hmeet : (spectrum ℂ A ∩ unitCircle).Nonempty) {n : ℕ} (hn : 1 ≤ n) :
    ‖A ^ n‖ = 1 := by
  rcases hmeet with ⟨z, hz_spec, hz_circ⟩
  have hzn : z ^ n ∈ spectrum ℂ (A ^ n) := spectrum.pow_mem_pow A n hz_spec
  have hnorm_zn : ‖z ^ n‖ = 1 := by
    rw [norm_pow, mem_unitCircle.mp hz_circ, one_pow]
  have hle : ‖A ^ n‖ ≤ 1 := by
    calc ‖A ^ n‖ ≤ ‖A‖ ^ n := norm_pow_le' A (by omega)
      _ ≤ 1 ^ n := pow_le_pow_left₀ (norm_nonneg A) hA n
      _ = 1 := one_pow n
  have hge : 1 ≤ ‖A ^ n‖ := by
    have h1 : z ^ n ∈ Metric.closedBall (0 : ℂ) (‖A ^ n‖ * ‖(1 : H →L[ℂ] H)‖) :=
      spectrum.subset_closedBall_norm_mul (A ^ n) hzn
    have h2 : ‖z ^ n‖ ≤ ‖A ^ n‖ * ‖(1 : H →L[ℂ] H)‖ := mem_closedBall_zero_iff.mp h1
    have hone : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc (1 : ℝ) = ‖z ^ n‖ := hnorm_zn.symm
      _ ≤ ‖A ^ n‖ * ‖(1 : H →L[ℂ] H)‖ := h2
      _ ≤ ‖A ^ n‖ * 1 := mul_le_mul_of_nonneg_left hone (norm_nonneg _)
      _ = ‖A ^ n‖ := mul_one _
  exact le_antisymm hle hge

omit [CompleteSpace H] in
/-- Section 10.1: For a contraction `T`, `{x : Tⁿ x → 0}` is a closed `T`-invariant subspace. -/
theorem isClosedInvariant_tendsto_zero {T : H →L[ℂ] H} (hT : IsContraction T) :
    IsClosedInvariant T
      { carrier := {x : H | Tendsto (fun n : ℕ => (T ^ n) x) atTop (nhds 0)}
        add_mem' := fun {x y} hx hy => by
          simpa [map_add] using hx.add hy
        zero_mem' := by simp
        smul_mem' := fun c {x} hx => by
          simpa [map_smul] using hx.const_smul c } := by
  set M : Submodule ℂ H :=
    { carrier := {x : H | Tendsto (fun n : ℕ => (T ^ n) x) atTop (nhds 0)}
      add_mem' := fun {x y} hx hy => by simpa [map_add] using hx.add hy
      zero_mem' := by simp
      smul_mem' := fun c {x} hx => by simpa [map_smul] using hx.const_smul c }
  refine ⟨?_, ?_⟩
  · rw [← isSeqClosed_iff_isClosed]
    intro u x hu hux
    change Tendsto (fun n : ℕ => (T ^ n) x) atTop (nhds 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hux) (ε / 2) (half_pos hε)
    have huk : Tendsto (fun n : ℕ => (T ^ n) (u k)) atTop (nhds 0) := hu k
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp huk) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    have hTn : ‖T ^ n‖ ≤ 1 := by
      cases n with
      | zero => exact ContinuousLinearMap.norm_id_le
      | succ m =>
        calc ‖T ^ (m + 1)‖ ≤ ‖T‖ ^ (m + 1) := norm_pow_le' T (Nat.succ_pos m)
          _ ≤ 1 ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg T) hT _
          _ = 1 := one_pow _
    calc ‖(T ^ n) x‖
        = ‖(T ^ n) (x - u k) + (T ^ n) (u k)‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖(T ^ n) (x - u k)‖ + ‖(T ^ n) (u k)‖ := norm_add_le _ _
      _ ≤ ‖T ^ n‖ * ‖x - u k‖ + ‖(T ^ n) (u k)‖ := add_le_add_left (le_opNorm _ _) _
      _ ≤ 1 * ‖x - u k‖ + ‖(T ^ n) (u k)‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_right hTn (norm_nonneg _)) _
      _ = dist (u k) x + dist ((T ^ n) (u k)) 0 := by
          rw [one_mul, dist_eq_norm, norm_sub_rev, dist_zero_right]
      _ < ε / 2 + ε / 2 := add_lt_add (hk k le_rfl) (hN n hn)
      _ = ε := add_halves ε
  · intro x hx
    change Tendsto (fun n : ℕ => (T ^ n) (T x)) atTop (nhds 0)
    have hshift : (fun n : ℕ => (T ^ n) (T x)) = fun n => (T ^ (n + 1)) x := by
      ext n
      rw [pow_succ]
      rfl
    rw [hshift]
    exact (tendsto_add_atTop_iff_nat 1).mpr hx

/-- Section 10.1: Every transitive contraction belongs to one of the four pure Sz.-Nagy–Foiaş
classes: either `Tⁿ x → 0` for all `x` or only for `x = 0`, and similarly for `T*`. -/
theorem IsTransitive.pure_class {T : H →L[ℂ] H} (hT : IsContraction T) (htr : IsTransitive T) :
    ((∀ x : H, Tendsto (fun n : ℕ => (T ^ n) x) atTop (nhds 0)) ∨
     (∀ x : H, Tendsto (fun n : ℕ => (T ^ n) x) atTop (nhds 0) → x = 0)) ∧
    ((∀ x : H, Tendsto (fun n : ℕ => ((ContinuousLinearMap.adjoint T) ^ n) x) atTop (nhds 0)) ∨
     (∀ x : H, Tendsto (fun n : ℕ => ((ContinuousLinearMap.adjoint T) ^ n) x) atTop (nhds 0) → x = 0)) := by
  constructor
  · rcases htr _ (isClosedInvariant_tendsto_zero hT) with hbot | htop
    · right
      intro x hx
      have hx' : x ∈ (⊥ : Submodule ℂ H) := hbot ▸ hx
      exact (Submodule.mem_bot ℂ).mp hx'
    · left
      intro x
      have hx' : x ∈ ({ carrier := {x : H | Tendsto (fun n : ℕ => (T ^ n) x) atTop (nhds 0)}
                        add_mem' := fun {x y} hx hy => by simpa [map_add] using hx.add hy
                        zero_mem' := by simp
                        smul_mem' := fun c {x} hx => by simpa [map_smul] using hx.const_smul c } :
          Submodule ℂ H) := by rw [htop]; trivial
      exact hx'
  · have hTadj : IsContraction (ContinuousLinearMap.adjoint T) := by
      rw [IsContraction, ContinuousLinearMap.adjoint.norm_map]; exact hT
    rcases htr.adjoint _ (isClosedInvariant_tendsto_zero hTadj) with hbot | htop
    · right
      intro x hx
      have hx' : x ∈ (⊥ : Submodule ℂ H) := hbot ▸ hx
      exact (Submodule.mem_bot ℂ).mp hx'
    · left
      intro x
      have hx' : x ∈ ({ carrier := {x : H | Tendsto (fun n : ℕ => ((ContinuousLinearMap.adjoint T) ^ n) x) atTop (nhds 0)}
                        add_mem' := fun {x y} hx hy => by simpa [map_add] using hx.add hy
                        zero_mem' := by simp
                        smul_mem' := fun c {x} hx => by simpa [map_smul] using hx.const_smul c } :
          Submodule ℂ H) := by rw [htop]; trivial
      exact hx'

end HilbertBasics

section NilpotentAndPolynomials

/-- A finite-dimensional operator `t` is *cyclic nilpotent* if it is nilpotent and has a cyclic vector. -/
def IsCyclicNilpotent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : E →L[ℂ] E) : Prop :=
  (∃ n : ℕ, t ^ n = 0) ∧
  ∃ v : E, Submodule.span ℂ (Set.range (fun k : ℕ => (t ^ k) v)) = ⊤

/-- The nilpotent unit ball `ℐ(t) = {U ∈ t² ℂ[t] : ‖U‖ ≤ 1}`. -/
def nilpBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : E →L[ℂ] E) : Set (E →L[ℂ] E) :=
  {U | (∃ p : Polynomial ℂ, U = t ^ 2 * Polynomial.aeval t p) ∧ ‖U‖ ≤ 1}

lemma zero_mem_nilpBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : E →L[ℂ] E) : (0 : E →L[ℂ] E) ∈ nilpBall t :=
  ⟨⟨0, by simp⟩, by simp⟩

/-- The polynomial Lipschitz constant `C_R(p) = ∑_{k ≥ 1} k |c_k| R^{k - 1}`. -/
def polyLipConst (R : ℝ) (p : Polynomial ℂ) : ℝ :=
  ∑ k ∈ p.support, (k : ℝ) * ‖p.coeff k‖ * R ^ (k - 1)

lemma polyLipConst_nonneg {R : ℝ} (hR : 0 ≤ R) (p : Polynomial ℂ) :
    0 ≤ polyLipConst R p := by
  apply Finset.sum_nonneg
  intro k _
  positivity

/-- Telescoping power difference bound in any normed ring. -/
theorem norm_pow_sub_pow_le {A : Type*} [NormedRing A] {X Y : A} {R : ℝ}
    (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) (k : ℕ) :
    ‖X ^ k - Y ^ k‖ ≤ (k : ℝ) * R ^ (k - 1) * ‖X - Y‖ := by
  have hR : 0 ≤ R := (norm_nonneg X).trans hX
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ n =>
      have hdecomp : X ^ (n + 2) - Y ^ (n + 2) =
          X * (X ^ (n + 1) - Y ^ (n + 1)) + (X - Y) * Y ^ (n + 1) := by
        rw [pow_succ' X, pow_succ' Y, mul_sub, sub_mul]
        abel
      rw [hdecomp]
      calc ‖X * (X ^ (n + 1) - Y ^ (n + 1)) + (X - Y) * Y ^ (n + 1)‖
          ≤ ‖X * (X ^ (n + 1) - Y ^ (n + 1))‖ + ‖(X - Y) * Y ^ (n + 1)‖ := norm_add_le _ _
        _ ≤ ‖X‖ * ‖X ^ (n + 1) - Y ^ (n + 1)‖ + ‖X - Y‖ * ‖Y ^ (n + 1)‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ R * ((n + 1 : ℝ) * R ^ n * ‖X - Y‖) + ‖X - Y‖ * R ^ (n + 1) := by
            apply add_le_add
            · calc ‖X‖ * ‖X ^ (n + 1) - Y ^ (n + 1)‖
                  ≤ R * ‖X ^ (n + 1) - Y ^ (n + 1)‖ :=
                    mul_le_mul_of_nonneg_right hX (norm_nonneg _)
                _ ≤ R * ((n + 1 : ℝ) * R ^ n * ‖X - Y‖) := by
                    have ih' : ‖X ^ (n + 1) - Y ^ (n + 1)‖ ≤
                        ((n + 1 : ℕ) : ℝ) * R ^ (n + 1 - 1) * ‖X - Y‖ := ih
                    simpa [Nat.add_sub_cancel] using mul_le_mul_of_nonneg_left ih' hR
            · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              calc ‖Y ^ (n + 1)‖ ≤ ‖Y‖ ^ (n + 1) := norm_pow_le' Y (Nat.succ_pos n)
                _ ≤ R ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg Y) hY _
        _ = ((n + 2 : ℕ) : ℝ) * R ^ (n + 2 - 1) * ‖X - Y‖ := by
            have hsub : n + 2 - 1 = n + 1 := rfl
            rw [hsub]
            push_cast
            ring

/-- Equation (3.1): Polynomial Lipschitz estimate `‖p(X) - p(Y)‖ ≤ C_R(p) ‖X - Y‖`. -/
theorem poly_lipschitz {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {X Y : A} {R : ℝ} (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) (p : Polynomial ℂ) :
    ‖Polynomial.aeval X p - Polynomial.aeval Y p‖ ≤ polyLipConst R p * ‖X - Y‖ := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  have hsum : (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • X ^ i) -
      (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • Y ^ i) =
      ∑ i ∈ p.support, p.coeff i • (X ^ i - Y ^ i) := by
    rw [← Finset.sum_sub_distrib]
    have hsub : ∀ i, p.coeff i • X ^ i - p.coeff i • Y ^ i = p.coeff i • (X ^ i - Y ^ i) :=
      fun i => (smul_sub _ _ _).symm
    simp_rw [hsub]
    symm
    apply Finset.sum_subset
    · intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
    · intro k _ hk
      rw [Polynomial.notMem_support_iff.mp hk, zero_smul]
  rw [hsum, polyLipConst, Finset.sum_mul]
  calc ‖∑ i ∈ p.support, p.coeff i • (X ^ i - Y ^ i)‖
      ≤ ∑ i ∈ p.support, ‖p.coeff i • (X ^ i - Y ^ i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ p.support, (i : ℝ) * ‖p.coeff i‖ * R ^ (i - 1) * ‖X - Y‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        calc ‖p.coeff i‖ * ‖X ^ i - Y ^ i‖
            ≤ ‖p.coeff i‖ * ((i : ℝ) * R ^ (i - 1) * ‖X - Y‖) :=
              mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le hX hY i) (norm_nonneg _)
          _ = (i : ℝ) * ‖p.coeff i‖ * R ^ (i - 1) * ‖X - Y‖ := by ring

/-- Scalar specialization of Equation (3.1): `‖p(z) - p(w)‖ ≤ C_R(p) ‖z - w‖`. -/
theorem poly_lipschitz_complex {z w : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R)
    (p : Polynomial ℂ) :
    ‖p.eval z - p.eval w‖ ≤ polyLipConst R p * ‖z - w‖ := by
  have h := poly_lipschitz (A := ℂ) hz hw p
  simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using h

/-- `nilpBall t` is invariant under nonzero scalar rescaling of `t`. -/
lemma nilpBall_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : E →L[ℂ] E) {c : ℂ} (hc : c ≠ 0) :
    nilpBall (c • t) = nilpBall t := by
  ext U
  simp only [nilpBall, Set.mem_ofPred_eq, and_congr_left_iff]
  intro _
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨(c ^ 2) • p.comp (Polynomial.C c * Polynomial.X), ?_⟩
    rw [map_smul, Polynomial.aeval_comp]
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_pow, mul_smul_comm, smul_mul_assoc, one_mul]
  · rintro ⟨p, rfl⟩
    refine ⟨(c⁻¹ ^ 2) • p.comp (Polynomial.C c⁻¹ * Polynomial.X), ?_⟩
    rw [map_smul, Polynomial.aeval_comp]
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_pow, mul_smul_comm, smul_mul_assoc, one_mul]
    rw [← mul_smul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_smul]
    congr 2
    rw [← mul_smul, mul_inv_cancel₀ hc, one_smul]

end NilpotentAndPolynomials

end SpectraTransitive
