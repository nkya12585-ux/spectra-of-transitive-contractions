import SpectraTransitive.Defs
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Unitary Transfer Between Separable Infinite-Dimensional Complex Hilbert Spaces

This module proves:
1. `exists_unitary_equiv`: Any two separable infinite-dimensional complex Hilbert spaces
   `H₁` and `H₂` are linearly isometrically equivalent (`Nonempty (H₁ ≃ₗᵢ[ℂ] H₂)`).
2. Conjugating an operator `A : H₁ →L[ℂ] H₁` by `U : H₁ ≃ₗᵢ[ℂ] H₂` preserves:
   - `IsContraction`, `IsC00`, `IsTransitive`
   - `spectrum ℂ`, `essentialSpectrum`
   - Lower bounds `∀ x, ρ * ‖x‖ ≤ ‖A x‖`.
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace
open Filter Metric Set ContinuousLinearMap

namespace SpectraTransitive

section UnitaryEquiv

/-- In a separable inner product space, any orthonormal family is countable. -/
lemma countable_of_orthonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] {ι : Type*} {v : ι → H} (hv : Orthonormal ℂ v) :
    Countable ι := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hmem : ∀ i : ι, ∃ y ∈ s, y ∈ Metric.ball (v i) (1 / 2) := fun i =>
    hs_dense.exists_mem_open Metric.isOpen_ball ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  let f : ι → s := fun i => ⟨(hmem i).choose, (hmem i).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hi : (f i : H) ∈ Metric.ball (v i) (1 / 2) := (hmem i).choose_spec.2
    have hj : (f j : H) ∈ Metric.ball (v j) (1 / 2) := (hmem j).choose_spec.2
    rw [hij] at hi
    rw [Metric.mem_ball] at hi hj
    have htri : dist (v i) (v j) ≤ dist (v i) (f j : H) + dist (f j : H) (v j) :=
      dist_triangle _ _ _
    rw [dist_comm (v i) (f j : H)] at htri
    have hlt1 : ‖v i - v j‖ < 1 := by rw [← dist_eq_norm]; linarith
    have hsq : ‖v i - v j‖ ^ 2 = 2 := by
      have hsub := norm_sub_sq (𝕜 := ℂ) (v i) (v j)
      rw [hv.1 i, hv.1 j, hv.2 hne] at hsub
      norm_num at hsub
      linarith
    nlinarith [norm_nonneg (v i - v j)]
  haveI : Countable s := hs_count.to_subtype
  exact hf_inj.countable

/-- Reindexing `ℓ²(ι₁)` to `ℓ²(ι₂)` along a bijection `e : ι₁ ≃ ι₂`. -/
def lpReindex {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    lp (fun _ : ι₁ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι₂ => ℂ) 2 where
  toFun f := ⟨fun j => f (e.symm j), by
    have hf : Memℓp (f : ι₁ → ℂ) 2 := f.2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hf
    show Memℓp (fun j => f (e.symm j)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact (e.symm.summable_iff).mpr hf⟩
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl
  invFun g := ⟨fun i => g (e i), by
    have hg : Memℓp (g : ι₂ → ℂ) 2 := g.2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hg
    show Memℓp (fun i => g (e i)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact (e.summable_iff).mpr hg⟩
  left_inv f := by ext i; simp
  right_inv g := by ext j; simp
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    congr 1
    exact Equiv.tsum_eq e.symm (fun i => ‖f i‖ ^ (2 : ENNReal).toReal)

/-- Any separable infinite-dimensional complex Hilbert space is unitarily equivalent to `ℓ²(ℕ)`. -/
theorem exists_unitary_equiv_l2 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    Nonempty (H ≃ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  have hcount : Countable w := countable_of_orthonormal b.orthonormal
  have hinf_w : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    haveI : Fintype w := Fintype.ofFinite w
    let eLin : lp (fun _ : w => ℂ) 2 ≃ₗ[ℂ] (w → ℂ) :=
      { toFun := fun f i => f i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨f, by
          show Memℓp f 2
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
          exact Summable.of_finite⟩
        left_inv := fun f => by ext i; rfl
        right_inv := fun f => by ext i; rfl }
    have : FiniteDimensional ℂ H :=
      Module.Finite.equiv (b.repr.toLinearEquiv.trans eLin).symm
    exact hinf this
  have : Countable w := hcount
  have : Infinite w := hinf_w
  letI : Encodable w := Encodable.ofCountable w
  let e : w ≃ ℕ := (Denumerable.ofEncodableOfInfinite w).eqv w
  exact ⟨b.repr.trans (lpReindex e)⟩

/-- Any two separable infinite-dimensional complex Hilbert spaces are unitarily equivalent. -/
theorem exists_unitary_equiv
    (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [TopologicalSpace.SeparableSpace H₁] (hinf₁ : ¬ FiniteDimensional ℂ H₁)
    (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [TopologicalSpace.SeparableSpace H₂] (hinf₂ : ¬ FiniteDimensional ℂ H₂) :
    Nonempty (H₁ ≃ₗᵢ[ℂ] H₂) := by
  obtain ⟨e₁⟩ := exists_unitary_equiv_l2 H₁ hinf₁
  obtain ⟨e₂⟩ := exists_unitary_equiv_l2 H₂ hinf₂
  exact ⟨e₁.trans e₂.symm⟩

end UnitaryEquiv

section ConjugationPreservation

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Unitary conjugation of a bounded operator `A` by `U : H₁ ≃ₗᵢ[ℂ] H₂`. -/
def unitaryConj (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) : H₂ →L[ℂ] H₂ :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma unitaryConj_apply (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) (x : H₂) :
    unitaryConj U A x = U (A (U.symm x)) := rfl

lemma unitaryConj_one (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    unitaryConj U (1 : H₁ →L[ℂ] H₁) = 1 := by
  ext x; simp [unitaryConj_apply]

lemma unitaryConj_mul (U : H₁ ≃ₗᵢ[ℂ] H₂) (A B : H₁ →L[ℂ] H₁) :
    unitaryConj U (A * B) = unitaryConj U A * unitaryConj U B := by
  ext x; simp [unitaryConj_apply]

lemma unitaryConj_pow (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) (n : ℕ) :
    unitaryConj U (A ^ n) = (unitaryConj U A) ^ n := by
  induction n with
  | zero => exact unitaryConj_one U
  | succ k ih => rw [pow_succ, pow_succ, unitaryConj_mul, ih]

lemma unitaryConj_sub (U : H₁ ≃ₗᵢ[ℂ] H₂) (A B : H₁ →L[ℂ] H₁) :
    unitaryConj U (A - B) = unitaryConj U A - unitaryConj U B := by
  ext x; simp [unitaryConj_apply]

lemma unitaryConj_smul (U : H₁ ≃ₗᵢ[ℂ] H₂) (c : ℂ) (A : H₁ →L[ℂ] H₁) :
    unitaryConj U (c • A) = c • unitaryConj U A := by
  ext x; simp [unitaryConj_apply]

lemma unitaryConj_symm (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) :
    unitaryConj U.symm (unitaryConj U A) = A := by
  ext x; simp [unitaryConj_apply]

lemma norm_unitaryConj (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) :
    ‖unitaryConj U A‖ = ‖A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
    rw [unitaryConj_apply, U.norm_map]
    simpa [U.symm.norm_map] using A.le_opNorm (U.symm x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h1 : A x = U.symm (unitaryConj U A (U x)) := by simp [unitaryConj_apply]
    rw [h1, U.symm.norm_map]
    simpa [U.norm_map] using (unitaryConj U A).le_opNorm (U x)

lemma lower_bound_unitaryConj (U : H₁ ≃ₗᵢ[ℂ] H₂) {A : H₁ →L[ℂ] H₁} {ρ : ℝ}
    (hlo : ∀ x : H₁, ρ * ‖x‖ ≤ ‖A x‖) :
    ∀ x : H₂, ρ * ‖x‖ ≤ ‖unitaryConj U A x‖ := by
  intro x
  rw [unitaryConj_apply, U.norm_map]
  simpa [U.symm.norm_map] using hlo (U.symm x)

variable [CompleteSpace H₁] [CompleteSpace H₂]

lemma unitaryConj_adjoint (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) :
    ContinuousLinearMap.adjoint (unitaryConj U A) =
    unitaryConj U (ContinuousLinearMap.adjoint A) := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [unitaryConj_apply, unitaryConj_apply]
  calc inner ℂ (U ((ContinuousLinearMap.adjoint A) (U.symm x))) y
      = inner ℂ (U ((ContinuousLinearMap.adjoint A) (U.symm x))) (U (U.symm y)) := by
        rw [U.apply_symm_apply]
    _ = inner ℂ ((ContinuousLinearMap.adjoint A) (U.symm x)) (U.symm y) := U.inner_map_map _ _
    _ = inner ℂ (U.symm x) (A (U.symm y)) := ContinuousLinearMap.adjoint_inner_left A _ _
    _ = inner ℂ (U (U.symm x)) (U (A (U.symm y))) := (U.inner_map_map _ _).symm
    _ = inner ℂ x (U (A (U.symm y))) := by rw [U.apply_symm_apply]

lemma isContraction_unitaryConj {A : H₁ →L[ℂ] H₁} (hA : IsContraction A) (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    IsContraction (unitaryConj U A) := by
  rw [IsContraction, norm_unitaryConj]; exact hA

lemma isC00_unitaryConj {A : H₁ →L[ℂ] H₁} (hA : IsC00 A) (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    IsC00 (unitaryConj U A) := by
  constructor
  · intro x
    have h1 := (U.continuous.tendsto 0).comp (hA.1 (U.symm x))
    rw [map_zero] at h1
    refine h1.congr fun n => ?_
    change U ((A ^ n) (U.symm x)) = ((unitaryConj U A) ^ n) x
    rw [← unitaryConj_pow, unitaryConj_apply]
  · intro x
    have h1 := (U.continuous.tendsto 0).comp (hA.2 (U.symm x))
    rw [map_zero] at h1
    refine h1.congr fun n => ?_
    change U (((ContinuousLinearMap.adjoint A) ^ n) (U.symm x)) =
      ((ContinuousLinearMap.adjoint (unitaryConj U A)) ^ n) x
    rw [unitaryConj_adjoint, ← unitaryConj_pow, unitaryConj_apply]

lemma isTransitive_unitaryConj {A : H₁ →L[ℂ] H₁} (hA : IsTransitive A) (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    IsTransitive (unitaryConj U A) := by
  intro M hM
  let M₁ : Submodule ℂ H₁ := M.comap U.toLinearMap
  have hM₁ : IsClosedInvariant A M₁ := by
    refine ⟨hM.1.preimage U.continuous, fun x hx => ?_⟩
    change U (A x) ∈ M
    have h1 : U (A x) = unitaryConj U A (U x) := by simp [unitaryConj_apply]
    rw [h1]
    exact hM.2 (U x) hx
  rcases hA M₁ hM₁ with hbot | htop
  · left
    rw [eq_bot_iff]
    intro y hy
    have hmem : U.symm y ∈ M₁ := by
      change U (U.symm y) ∈ M; simpa using hy
    rw [hbot] at hmem
    have h0 : U.symm y = 0 := (Submodule.mem_bot ℂ).mp hmem
    have hy0 : y = 0 := by
      calc y = U (U.symm y) := (U.apply_symm_apply y).symm
        _ = U 0 := by rw [h0]
        _ = 0 := map_zero U
    rw [hy0]; exact Submodule.zero_mem _
  · right
    rw [eq_top_iff]
    intro y _
    have hmem : U.symm y ∈ M₁ := by rw [htop]; trivial
    change U (U.symm y) ∈ M at hmem
    simpa using hmem

lemma spectrum_unitaryConj (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) :
    spectrum ℂ (unitaryConj U A) = spectrum ℂ A := by
  ext z
  simp only [spectrum.mem_iff]
  have heq : algebraMap ℂ (H₂ →L[ℂ] H₂) z - unitaryConj U A =
      unitaryConj U (algebraMap ℂ (H₁ →L[ℂ] H₁) z - A) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      unitaryConj_sub, unitaryConj_smul, unitaryConj_one]
  rw [heq]
  have hiff : IsUnit (unitaryConj U (algebraMap ℂ (H₁ →L[ℂ] H₁) z - A)) ↔
      IsUnit (algebraMap ℂ (H₁ →L[ℂ] H₁) z - A) := by
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨⟨unitaryConj U.symm (u : H₂ →L[ℂ] H₂), unitaryConj U.symm (u⁻¹ : (H₂ →L[ℂ] H₂)ˣ),
        ?_, ?_⟩, ?_⟩
      · rw [← unitaryConj_mul, u.mul_inv, unitaryConj_one]
      · rw [← unitaryConj_mul, u.inv_mul, unitaryConj_one]
      · dsimp; rw [hu, unitaryConj_symm]
    · rintro ⟨u, hu⟩
      refine ⟨⟨unitaryConj U (u : H₁ →L[ℂ] H₁), unitaryConj U (u⁻¹ : (H₁ →L[ℂ] H₁)ˣ),
        ?_, ?_⟩, ?_⟩
      · rw [← unitaryConj_mul, u.mul_inv, unitaryConj_one]
      · rw [← unitaryConj_mul, u.inv_mul, unitaryConj_one]
      · dsimp; rw [hu]
  rw [hiff]

lemma essentialSpectrum_unitaryConj (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) :
    essentialSpectrum (unitaryConj U A) = essentialSpectrum A := by
  ext z
  simp only [essentialSpectrum, Set.mem_ofPred_eq]
  have heq : unitaryConj U A - z • ContinuousLinearMap.id ℂ H₂ =
      unitaryConj U (A - z • ContinuousLinearMap.id ℂ H₁) := by
    rw [unitaryConj_sub, unitaryConj_smul]
    congr 2
    exact (unitaryConj_one U).symm
  rw [heq]
  have hiff : (unitaryConj U (A - z • ContinuousLinearMap.id ℂ H₁)).IsFredholm ↔
      (A - z • ContinuousLinearMap.id ℂ H₁).IsFredholm := by
    constructor
    · intro hfred
      have h1 := (U.symm.toContinuousLinearEquiv.isFredholm.comp hfred).comp
        U.toContinuousLinearEquiv.isFredholm
      have hrew : (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (unitaryConj U (A - z • ContinuousLinearMap.id ℂ H₁))).comp
            U.toContinuousLinearEquiv.toContinuousLinearMap =
          A - z • ContinuousLinearMap.id ℂ H₁ := by
        ext x; simp [unitaryConj_apply]
      rwa [hrew] at h1
    · intro hfred
      exact (U.toContinuousLinearEquiv.isFredholm.comp hfred).comp
        U.symm.toContinuousLinearEquiv.isFredholm
  rw [hiff]

end ConjugationPreservation

end SpectraTransitive
