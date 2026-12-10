import SpectraTransitive.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite-Dimensional Coupling Lemma (Section 3 & Appendix A)

This module formalizes Section 3 (Lemma 3.1, Claude's coupling lemma) and Appendix A
of *Spectra of Transitive Contractions and Halmos's Third Problem*:
- Nilpotency index and cyclic basis of a cyclic nilpotent (`IsCyclicNilpotent.pow_finrank_eq_zero`,
  `IsCyclicNilpotent.cyclicBasis`)
- Badea's coefficient-by-coefficient choice of multipliers (`exists_multipliers`)
- Block-diagonal and endpoint-diagonal operators (`piBlockDiag`, `endDiag`)
- Polynomial coefficient bound constant (`L_const`)
- Strict-contraction coupling (`claude_coupling_strict`) and general rescaled coupling
  (`claude_coupling`, Lemma 3.1)
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace BigOperators
open Filter Metric Set Polynomial ContinuousLinearMap

namespace SpectraTransitive

/-! ### Section 1: Cyclic Nilpotents and Cyclic Bases -/

section CyclicNilpotent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A nonzero scalar multiple of a cyclic nilpotent is cyclic nilpotent. -/
lemma IsCyclicNilpotent.smul {t : E →L[ℂ] E} (ht : IsCyclicNilpotent t) {c : ℂ} (hc : c ≠ 0) :
    IsCyclicNilpotent (c • t) := by
  rcases ht with ⟨⟨n, hn⟩, ⟨a, ha⟩⟩
  refine ⟨⟨n, ?_⟩, ⟨a, ?_⟩⟩
  · rw [smul_pow, hn, smul_zero]
  · rw [eq_top_iff, ← ha, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hmem : ((c • t) ^ k) a ∈ Submodule.span ℂ (Set.range (fun k : ℕ => ((c • t) ^ k) a)) :=
      Submodule.subset_span ⟨k, rfl⟩
    have hsmul : (c ^ k)⁻¹ • ((c • t) ^ k) a ∈
        Submodule.span ℂ (Set.range (fun k : ℕ => ((c • t) ^ k) a)) :=
      Submodule.smul_mem _ _ hmem
    have heq : (c ^ k)⁻¹ • ((c • t) ^ k) a = (t ^ k) a := by
      rw [smul_pow, smul_apply, smul_smul, inv_mul_cancel₀ (pow_ne_zero k hc), one_smul]
    rwa [heq] at hsmul

private lemma cyclic_orbit_basis_aux [FiniteDimensional ℂ E] {t : E →L[ℂ] E}
    (ht : IsCyclicNilpotent t) {a : E}
    (ha : Submodule.span ℂ (Set.range (fun k : ℕ => (t ^ k) a)) = ⊤) :
    ∃ m : ℕ, (t ^ m) a = 0 ∧
      LinearIndependent ℂ (fun i : Fin m => (t ^ i.1) a) ∧
      Submodule.span ℂ (Set.range (fun i : Fin m => (t ^ i.1) a)) = ⊤ := by
  classical
  have hex : ∃ k : ℕ, (t ^ k) a = 0 := by
    rcases ht.1 with ⟨n, hn⟩
    exact ⟨n, by simp [hn]⟩
  let m := Nat.find hex
  have hm_zero : (t ^ m) a = 0 := Nat.find_spec hex
  have hm_min : ∀ k < m, (t ^ k) a ≠ 0 := fun k hk => Nat.find_min hex hk
  have hge_zero : ∀ k ≥ m, (t ^ k) a = 0 := by
    intro k hk
    have hdecomp : k = (k - m) + m := (Nat.sub_add_cancel hk).symm
    rw [hdecomp, pow_add, mul_apply_eq_comp, hm_zero, map_zero]
  refine ⟨m, hm_zero, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    have hex_nz : ∃ i : ℕ, ∃ hi : i < m, g ⟨i, hi⟩ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (fun ⟨i, hi⟩ => hall i hi)
    let i₀ := Nat.find hex_nz
    obtain ⟨hi₀_lt, hi₀_ne⟩ := Nat.find_spec hex_nz
    have hi₀_min : ∀ j < i₀, ∀ hj : j < m, g ⟨j, hj⟩ = 0 := by
      intro j hj hj_lt
      by_contra hgnz
      exact Nat.find_min hex_nz hj ⟨hj_lt, hgnz⟩
    have happly : (t ^ (m - 1 - i₀)) (∑ i : Fin m, g i • (t ^ i.1) a) = 0 := by
      rw [hg, map_zero]
    rw [map_sum] at happly
    let i₀Fin : Fin m := ⟨i₀, hi₀_lt⟩
    have hterm : ∀ i : Fin m,
        (t ^ (m - 1 - i₀)) (g i • (t ^ i.1) a) =
        if i = i₀Fin then g i₀Fin • (t ^ (m - 1)) a else 0 := by
      intro i
      rw [map_smul]
      change g i • ((t ^ (m - 1 - i₀) * t ^ i.1) a) = _
      rw [← pow_add]
      by_cases hlt : i.1 < i₀
      · have hgi : g i = 0 := hi₀_min i.1 hlt i.2
        have hne' : i ≠ i₀Fin := fun h => by
          have hv : i.1 = i₀ := congrArg Fin.val h
          omega
        simp [hgi, hne']
      · by_cases heq : i.1 = i₀
        · have hi_eq : i = i₀Fin := Fin.ext heq
          subst hi_eq
          have hexp : m - 1 - i₀ + i₀ = m - 1 := by omega
          simp [i₀Fin, hexp]
        · have hge : m ≤ m - 1 - i₀ + i.1 := by omega
          have hne' : i ≠ i₀Fin := fun h => heq (congrArg Fin.val h)
          simp [hge_zero _ hge, hne']
    simp_rw [hterm] at happly
    rw [Finset.sum_ite_eq' Finset.univ i₀Fin] at happly
    simp only [Finset.mem_univ, ↓reduceIte] at happly
    rcases smul_eq_zero.mp happly with h0 | h0
    · exact hi₀_ne h0
    · exact hm_min (m - 1) (by omega) h0
  · rw [eq_top_iff, ← ha, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change (t ^ k) a ∈ (Submodule.span ℂ (Set.range (fun i : Fin m => (t ^ i.1) a)) : Set E)
    by_cases hk : k < m
    · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    · rw [hge_zero k (by omega)]
      exact Submodule.zero_mem _

/-- For a cyclic nilpotent `t` on a finite-dimensional space `E` with cyclic vector `a`,
the cyclic orbit `fun i : Fin (finrank ℂ E) => (t ^ i.1) a` is a basis of `E`. -/
def IsCyclicNilpotent.cyclicBasis [FiniteDimensional ℂ E] {t : E →L[ℂ] E}
    (ht : IsCyclicNilpotent t) {a : E}
    (ha : Submodule.span ℂ (Set.range (fun k : ℕ => (t ^ k) a)) = ⊤) :
    Module.Basis (Fin (Module.finrank ℂ E)) ℂ E := by
  classical
  let haux := cyclic_orbit_basis_aux ht ha
  let m := Classical.choose haux
  have hm := Classical.choose_spec haux
  let b : Module.Basis (Fin m) ℂ E :=
    Module.Basis.mk hm.2.1 (le_of_eq hm.2.2.symm)
  have hcard : m = Module.finrank ℂ E := by
    have := Module.finrank_eq_card_basis b
    simpa using this.symm
  exact b.reindex (finCongr hcard)

@[simp]
lemma IsCyclicNilpotent.cyclicBasis_apply [FiniteDimensional ℂ E] {t : E →L[ℂ] E}
    (ht : IsCyclicNilpotent t) {a : E}
    (ha : Submodule.span ℂ (Set.range (fun k : ℕ => (t ^ k) a)) = ⊤)
    (i : Fin (Module.finrank ℂ E)) :
    ht.cyclicBasis ha i = (t ^ i.1) a := by
  classical
  simp only [IsCyclicNilpotent.cyclicBasis, Module.Basis.reindex_apply, Module.Basis.mk_apply,
    finCongr_symm, finCongr_apply, Fin.val_cast]

/-- A cyclic nilpotent on a finite-dimensional space `E` satisfies `t ^ (finrank ℂ E) = 0`. -/
theorem IsCyclicNilpotent.pow_finrank_eq_zero [FiniteDimensional ℂ E] {t : E →L[ℂ] E}
    (ht : IsCyclicNilpotent t) :
    t ^ (Module.finrank ℂ E) = 0 := by
  classical
  rcases ht.2 with ⟨a, ha⟩
  obtain ⟨m, hm_zero, hli, hspan⟩ := cyclic_orbit_basis_aux ht ha
  let b : Module.Basis (Fin m) ℂ E := Module.Basis.mk hli (le_of_eq hspan.symm)
  have hcard : Module.finrank ℂ E = m := by
    simpa using Module.finrank_eq_card_basis b
  rw [hcard]
  have hker : ∀ v ∈ Submodule.span ℂ (Set.range (fun k : ℕ => (t ^ k) a)), (t ^ m) v = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨k, rfl⟩
      change (t ^ m * t ^ k) a = 0
      rw [← pow_add, add_comm, pow_add, mul_apply_eq_comp, hm_zero, map_zero]
    · simp
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [map_smul, hx, smul_zero]
  ext x
  exact hker x (by rw [ha]; trivial)

end CyclicNilpotent

/-! ### Section 2: Badea Multipliers -/

section Multipliers

private lemma prod_X_sub_pow_eq_X_pow_sub_one {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) :
    (∏ j : Fin m, (Polynomial.X - Polynomial.C (ζ ^ j.1))) = Polynomial.X ^ m - 1 := by
  have hm0 : m ≠ 0 := by omega
  have hmonic_lhs : (∏ j : Fin m, (Polynomial.X - Polynomial.C (ζ ^ j.1))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
  have hmonic_rhs : (Polynomial.X ^ m - 1 : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 hm0
  have hdeg_lhs : (∏ j : Fin m, (Polynomial.X - Polynomial.C (ζ ^ j.1))).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hdeg_rhs : (Polynomial.X ^ m - 1 : Polynomial ℂ).natDegree = m := by
    rw [← map_one Polynomial.C]
    exact Polynomial.natDegree_X_pow_sub_C (n := m) (1 : ℂ)
  have hdvd : (∏ j : Fin m, (Polynomial.X - Polynomial.C (ζ ^ j.1))) ∣ (Polynomial.X ^ m - 1) := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      apply IsUnit.mk0
      intro heq
      have hsub : ζ ^ i.1 = ζ ^ j.1 := sub_eq_zero.mp heq
      have hval : i.1 = j.1 := hζ.injOn_pow
        (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr j.2)) hsub
      exact hij (Fin.ext hval)
    · intro j _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic_lhs hmonic_rhs hdvd
    (by rw [hdeg_lhs, hdeg_rhs])).symm

private lemma prod_one_sub_roots_eq {m : ℕ} (hm : 1 ≤ m) {w : ℂ} (hw : w ≠ 0) :
    ∃ u : Fin m → ℂ,
      (∀ j : Fin m, ‖u j‖ = ‖w‖ ^ ((1 : ℝ) / m)) ∧
      (∏ j : Fin m, (1 - Polynomial.C (u j) * Polynomial.X)) = 1 - Polynomial.C w * Polynomial.X ^ m := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let r : ℝ := ‖w‖ ^ ((1 : ℝ) / (m : ℝ))
  let θ : ℝ := Complex.arg w / (m : ℝ)
  let u₀ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm0
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (norm_nonneg w) _
  have hu₀_norm : ‖u₀‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nonneg,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hu₀_pow : u₀ ^ m = w := by
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    have hrpow : r ^ m = ‖w‖ := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]
      have h1 : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hm_pos)
      rw [h1, Real.rpow_one]
    have hθ : (m : ℂ) * ((θ : ℂ) * Complex.I) = (Complex.arg w : ℂ) * Complex.I := by
      dsimp [θ]
      push_cast
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      field_simp [hm_ne]
    rw [hrpow, hθ, Complex.norm_mul_exp_arg_mul_I]
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm0] at hu₀_pow
    exact hw hu₀_pow.symm
  have hζ_norm : ∀ j : Fin m, ‖ζ ^ j.1‖ = 1 := by
    intro j
    rw [norm_pow]
    have h1 : ‖ζ‖ = 1 := by
      dsimp [ζ]
      have harg : (2 * Real.pi * Complex.I / (m : ℂ)) =
          (((2 * Real.pi / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_pow]
  refine ⟨fun j => u₀ * ζ ^ j.1, ?_, ?_⟩
  · intro j
    rw [norm_mul, hu₀_norm, hζ_norm j, mul_one]
  · apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    by_cases hx : x = 0
    · simp [hx, zero_pow hm0]
    · have hux : u₀ * x ≠ 0 := mul_ne_zero hu₀_ne hx
      have hfactor : ∀ j : Fin m,
          1 - u₀ * ζ ^ j.1 * x = (u₀ * x) * ((u₀ * x)⁻¹ - ζ ^ j.1) := by
        intro j
        rw [mul_sub, mul_inv_cancel₀ hux]
        ring
      simp_rw [hfactor]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hprod_eval : (∏ j : Fin m, ((u₀ * x)⁻¹ - ζ ^ j.1)) = ((u₀ * x)⁻¹) ^ m - 1 := by
        have hpoly := congrArg (Polynomial.eval (u₀ * x)⁻¹) (prod_X_sub_pow_eq_X_pow_sub_one hm hζ)
        simpa [Polynomial.eval_prod] using hpoly
      rw [hprod_eval, mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hux, one_pow, mul_pow, hu₀_pow]

private lemma one_sub_monomial_pow_coeffs {m : ℕ} (hm : 1 ≤ m) (w : ℂ) (M : ℕ) :
    ((1 - Polynomial.C w * Polynomial.X ^ m) ^ M).coeff 0 = 1 ∧
    (∀ j : ℕ, 1 ≤ j → j < m → ((1 - Polynomial.C w * Polynomial.X ^ m) ^ M).coeff j = 0) ∧
    ((1 - Polynomial.C w * Polynomial.X ^ m) ^ M).coeff m = -(M : ℂ) * w := by
  induction M with
  | zero =>
    refine ⟨by simp, fun j hj1 _ => ?_, ?_⟩
    · simp [Polynomial.coeff_one, show j ≠ 0 by omega]
    · simp [Polynomial.coeff_one, show m ≠ 0 by omega]
  | succ M ih =>
    rcases ih with ⟨ih0, ih_mid, ih_m⟩
    set Q := (1 - Polynomial.C w * Polynomial.X ^ m) ^ M
    have hpow : (1 - Polynomial.C w * Polynomial.X ^ m) ^ (M + 1) =
        Q - Polynomial.C w * (Q * Polynomial.X ^ m) := by
      rw [pow_succ, mul_sub, mul_one]
      ring
    rw [hpow]
    refine ⟨?_, ?_, ?_⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow',
        ite_eq_right_iff.mpr (fun h => by omega), mul_zero, sub_zero, ih0]
    · intro j hj1 hjm
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow',
        ite_eq_right_iff.mpr (fun h => by omega), mul_zero, sub_zero, ih_mid j hj1 hjm]
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow',
        ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.sub_self, ih_m, ih0]
      push_cast
      ring

private lemma coeff_mul_cancel {m : ℕ} (hm : 1 ≤ m) (P : Polynomial ℂ) (M : ℕ) (hM : M ≠ 0)
    (hP0 : P.coeff 0 = 1) (hP_mid : ∀ k : ℕ, 1 ≤ k → k < m → P.coeff k = 0) :
    let w : ℂ := P.coeff m / (M : ℂ)
    let Q : Polynomial ℂ := (1 - Polynomial.C w * Polynomial.X ^ m) ^ M
    (P * Q).coeff 0 = 1 ∧ (∀ k : ℕ, 1 ≤ k → k < m + 1 → (P * Q).coeff k = 0) := by
  intro w Q
  have hM_cne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  obtain ⟨hQ0, hQ_mid, hQm⟩ := one_sub_monomial_pow_coeffs hm w M
  refine ⟨?_, ?_⟩
  · rw [Polynomial.mul_coeff_zero, hP0, hQ0, mul_one]
  · intro k hk1 hkm
    rw [Polynomial.coeff_mul]
    by_cases hlt : k < m
    · apply Finset.sum_eq_zero
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha0 : a = 0
      · subst ha0
        have hb : b = k := by omega
        rw [hb, hQ_mid k hk1 hlt, mul_zero]
      · have ha1 : 1 ≤ a := by omega
        have ham : a < m := by omega
        rw [hP_mid a ha1 ham, zero_mul]
    · have hkeq : k = m := by omega
      rw [hkeq]
      have hterm : ∀ x ∈ Finset.antidiagonal m,
          P.coeff x.1 * Q.coeff x.2 =
          if x = (0, m) then -P.coeff m else if x = (m, 0) then P.coeff m else 0 := by
        rintro ⟨a, b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        by_cases ha0 : a = 0
        · have hb : b = m := by omega
          rw [ha0, hb]
          simp only [↓reduceIte, hP0, one_mul]
          rw [hQm]
          dsimp [w]
          field_simp [hM_cne]
        · by_cases ham : a = m
          · have hb : b = 0 := by omega
            have hne0 : (a, b) ≠ (0, m) := by intro h; simp at h; omega
            have heq_m0 : (a, b) = (m, 0) := Prod.ext ham hb
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne0),
              ite_eq_left_iff.mpr (fun h => absurd heq_m0 h), ham, hb, hQ0, mul_one]
          · have ha1 : 1 ≤ a := by omega
            have halt : a < m := by omega
            have hne1 : (a, b) ≠ (0, m) := by intro h; simp at h; omega
            have hne2 : (a, b) ≠ (m, 0) := by intro h; simp at h; omega
            simp [hne1, hne2, hP_mid a ha1 halt]
      rw [Finset.sum_congr rfl hterm]
      have hmem1 : (0, m) ∈ Finset.antidiagonal m := by simp
      have hmem2 : (m, 0) ∈ Finset.antidiagonal m := by simp
      have hne12 : (m, 0) ≠ (0, m) := by intro h; simp at h; omega
      rw [Finset.sum_ite, Finset.sum_ite]
      have hf1 : (Finset.antidiagonal m).filter (fun x => x = (0, m)) = {(0, m)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem1, h⟩⟩
      have hf2 : ((Finset.antidiagonal m).filter (fun x => ¬x = (0, m))).filter
          (fun x => x = (m, 0)) = {(m, 0)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨⟨hmem2, hne12⟩, rfl⟩
      rw [hf1, hf2]
      simp

private lemma exists_middle_multipliers {τ : ℝ} (hτ : 0 < τ) :
    ∀ m : ℕ, 2 ≤ m →
      ∃ L : List ℂ,
        (∀ z ∈ L, ‖z‖ ≤ τ) ∧
        let P : Polynomial ℂ :=
          (1 - Polynomial.X ^ 2) * (L.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod
        P.coeff 0 = 1 ∧
        (∀ k : ℕ, 1 ≤ k → k < m → P.coeff k = 0) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m < 2
    · have hm1 : m = 1 := by omega
      subst hm1
      refine ⟨[], by simp, ?_, ?_⟩
      · simp only [List.map_nil, List.prod_nil, mul_one, Polynomial.coeff_sub,
          Polynomial.coeff_one, Polynomial.coeff_X_pow]
        norm_num
      · intro k hk1 hk2
        have hk : k = 1 := by omega
        subst hk
        simp only [List.map_nil, List.prod_nil, mul_one, Polynomial.coeff_sub,
          Polynomial.coeff_one, Polynomial.coeff_X_pow]
        norm_num
    · have hm_ge2 : 2 ≤ m := by omega
      obtain ⟨L, hL_norm, hP0, hP_mid⟩ := ih hm_ge2
      set P : Polynomial ℂ :=
        (1 - Polynomial.X ^ 2) * (L.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod
      set c : ℂ := P.coeff m
      by_cases hc : c = 0
      · refine ⟨L, hL_norm, hP0, ?_⟩
        intro k hk1 hkm
        by_cases hlt : k < m
        · exact hP_mid k hk1 hlt
        · have hkm' : k = m := by omega
          subst hkm'
          exact hc
      · let M : ℕ := Nat.ceil (‖c‖ / τ ^ m) + 1
        have hM_pos : 0 < M := Nat.succ_pos _
        have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
        have hM_ge : ‖c‖ / τ ^ m ≤ (M : ℝ) := by
          have h1 : ‖c‖ / τ ^ m ≤ (Nat.ceil (‖c‖ / τ ^ m) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (‖c‖ / τ ^ m) : ℝ) ≤ (M : ℝ) := by
            dsimp [M]; push_cast; linarith
          exact h1.trans h2
        let w : ℂ := c / (M : ℂ)
        have hM_cne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hw_ne : w ≠ 0 := div_ne_zero hc hM_cne
        have hw_norm : ‖w‖ ≤ τ ^ m := by
          dsimp [w]
          rw [norm_div, Complex.norm_natCast]
          have hτm : 0 < τ ^ m := pow_pos hτ m
          rw [div_le_iff₀ hM_real_pos]
          have := (div_le_iff₀ hτm).mp hM_ge
          linarith
        obtain ⟨u, hu_norm, hu_prod⟩ := prod_one_sub_roots_eq (m := m) (by omega) hw_ne
        have hu_le : ∀ j : Fin m, ‖u j‖ ≤ τ := by
          intro j
          rw [hu_norm j]
          have h1 : ‖w‖ ^ ((1 : ℝ) / (m : ℝ)) ≤ (τ ^ m) ^ ((1 : ℝ) / (m : ℝ)) :=
            Real.rpow_le_rpow (norm_nonneg w) hw_norm (by positivity)
          have h2 : (τ ^ m) ^ ((1 : ℝ) / (m : ℝ)) = τ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hτ)]
            have hmul : (m : ℝ) * ((1 : ℝ) / (m : ℝ)) = 1 :=
              mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))
            rw [hmul, Real.rpow_one]
          linarith
        let block : List ℂ := List.ofFn u
        let L' : List ℂ := L ++ (List.replicate M block).flatten
        have hblock_prod : (block.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod =
            1 - Polynomial.C w * Polynomial.X ^ m := by
          dsimp [block]
          rw [List.map_ofFn, List.prod_ofFn]
          exact hu_prod
        have hrep_prod : (((List.replicate M block).flatten).map
            (fun z => 1 - Polynomial.C z * Polynomial.X)).prod =
            (1 - Polynomial.C w * Polynomial.X ^ m) ^ M := by
          rw [List.map_flatten, List.prod_flatten, List.map_replicate, List.map_replicate,
            List.prod_replicate, hblock_prod]
        have hL'_norm : ∀ z ∈ L', ‖z‖ ≤ τ := by
          intro z hz
          rw [List.mem_append] at hz
          rcases hz with hzL | hzR
          · exact hL_norm z hzL
          · rw [List.mem_flatten] at hzR
            rcases hzR with ⟨b, hb_mem, hzb⟩
            rw [List.mem_replicate] at hb_mem
            rw [hb_mem.2] at hzb
            dsimp [block] at hzb
            rw [List.mem_ofFn] at hzb
            rcases hzb with ⟨j, rfl⟩
            exact hu_le j
        have hP' : (1 - Polynomial.X ^ 2) *
            (L'.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod =
            P * (1 - Polynomial.C w * Polynomial.X ^ m) ^ M := by
          dsimp [L', P]
          rw [List.map_append, List.prod_append, hrep_prod, mul_assoc]
        obtain ⟨hc0, hcm⟩ := coeff_mul_cancel (by omega) P M (by omega) hP0 hP_mid
        refine ⟨L', hL'_norm, ?_, ?_⟩
        · rw [hP']; exact hc0
        · intro k hk1 hkm
          rw [hP']
          exact hcm k hk1 hkm

/-- Badea's coefficient-by-coefficient choice of multipliers (Appendix A, Eq. (A.1)). -/
theorem exists_multipliers (d : ℕ) (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (D : ℕ) (_hD : 2 * d + 1 ≤ D),
      ∃ u : Fin D → ℂ,
        u ⟨0, by omega⟩ = -1 ∧
        u ⟨D - 1, by omega⟩ = 1 ∧
        (∀ j : Fin D, 0 < j.1 → j.1 + 1 < D → ‖u j‖ ≤ τ) ∧
        (∀ k : ℕ, 1 ≤ k → k < d →
          (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)).coeff k = 0) := by
  obtain ⟨L₀, hL₀_norm, _, hL₀_mid⟩ := exists_middle_multipliers hτ (max 2 d) (le_max_left 2 d)
  let pad : ℕ := (2 * d + 1) - (L₀.length + 2)
  let L : List ℂ := L₀ ++ List.replicate pad 0
  let D : ℕ := L.length + 2
  have hD_ge : 2 * d + 1 ≤ D := by
    dsimp [D, L, pad]
    rw [List.length_append, List.length_replicate]
    omega
  have hL_norm : ∀ z ∈ L, ‖z‖ ≤ τ := by
    intro z hz
    rw [List.mem_append] at hz
    rcases hz with hz0 | hz1
    · exact hL₀_norm z hz0
    · rw [List.mem_replicate] at hz1
      rw [hz1.2, norm_zero]
      exact le_of_lt hτ
  have hL_prod : (L.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod =
      (L₀.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod := by
    dsimp [L]
    rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    simp
  let u : Fin D → ℂ := fun j =>
    if h0 : j.1 = 0 then -1
    else if hlast : j.1 = D - 1 then 1
    else L.get ⟨j.1 - 1, by dsimp [D] at *; omega⟩
  refine ⟨D, hD_ge, u, ?_, ?_, ?_, ?_⟩
  · simp [u]
  · simp [u, show D - 1 ≠ 0 by omega]
  · intro j hj0 hjlast
    have h1 : j.1 ≠ 0 := by omega
    have h2 : j.1 ≠ D - 1 := by omega
    simp only [u, h1, h2, ↓reduceDIte]
    exact hL_norm _ (List.get_mem L _)
  · intro k hk1 hkd
    have hprod_eq : (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)) =
        (1 - Polynomial.X ^ 2) * (L₀.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod := by
      have hD_eq : D = L.length + 2 := rfl
      rw [← hL_prod]
      have hsplit : (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)) =
          (1 - Polynomial.C (u ⟨0, by omega⟩) * Polynomial.X) *
          (1 - Polynomial.C (u ⟨D - 1, by omega⟩) * Polynomial.X) *
          (∏ i : Fin L.length, (1 - Polynomial.C (u ⟨i.1 + 1, by omega⟩) * Polynomial.X)) := by
        have h0_ne_last : (⟨0, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin D))]
        have hmem_last : (⟨D - 1, by omega⟩ : Fin D) ∈
            Finset.univ.erase (⟨0, by omega⟩ : Fin D) := by
          simp [show D - 1 ≠ 0 by omega]
        rw [← Finset.mul_prod_erase _ _ hmem_last, ← mul_assoc]
        congr 1
        refine Finset.prod_bij (fun j hj => ⟨j.1 - 1, by
            have hj0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have hjlast : j ≠ ⟨D - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
            have h1 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
            have h2 : j.1 ≠ D - 1 := fun h => hjlast (Fin.ext h)
            omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : j₁.1 ≠ 0 := fun h =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp hj₁).2).1 (Fin.ext h)
          have h2 : j₂.1 ≠ 0 := fun h =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1 (Fin.ext h)
          have hv : j₁.1 - 1 = j₂.1 - 1 := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro i _
          refine ⟨⟨i.1 + 1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨fun h => ?_, fun h => ?_⟩
            · have := congrArg Fin.val h; dsimp at this; omega
            · have := congrArg Fin.val h; dsimp at this; omega
          · ext; simp
        · intro j hj
          have h1 : j.1 ≠ 0 := fun h =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
          have hjeq : j = ⟨j.1 - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← hjeq]
      rw [hsplit]
      have hu0 : u ⟨0, by omega⟩ = -1 := by simp [u]
      have hulast : u ⟨D - 1, by omega⟩ = 1 := by simp [u, show D - 1 ≠ 0 by omega]
      have humid : ∀ i : Fin L.length, u ⟨i.1 + 1, by omega⟩ = L.get i := by
        intro i
        have h1 : i.1 + 1 ≠ 0 := by omega
        have h2 : i.1 + 1 ≠ D - 1 := by omega
        simp only [u, h1, h2, ↓reduceDIte]
        rfl
      rw [hu0, hulast]
      simp_rw [humid]
      have h12 : (1 - Polynomial.C (-1 : ℂ) * Polynomial.X) *
          (1 - Polynomial.C (1 : ℂ) * Polynomial.X) = 1 - Polynomial.X ^ 2 := by
        simp only [map_neg, map_one, neg_mul, sub_neg_eq_add, one_mul]
        ring
      rw [h12]
      congr 1
      rw [← List.prod_ofFn]
      congr 1
      conv_rhs => rw [← List.ofFn_get L]
      rw [List.map_ofFn]
      rfl
    rw [hprod_eq]
    exact hL₀_mid k hk1 (lt_of_lt_of_le hkd (le_max_right 2 d))

end Multipliers

/-! ### Section 3: Block-Diagonal and Slot Operators on `PiLp 2` -/

section BlockOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Helper to bound norms from squared norms. -/
private lemma norm_le_of_sq_le {α β : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    {x : α} {y : β} {C : ℝ} (hC : 0 ≤ C) (h : ‖x‖ ^ 2 ≤ C ^ 2 * ‖y‖ ^ 2) :
    ‖x‖ ≤ C * ‖y‖ := by
  have h1 : ‖x‖ ^ 2 ≤ (C * ‖y‖) ^ 2 := by rw [mul_pow]; exact h
  have h2 : |‖x‖| ≤ |C * ‖y‖| := sq_le_sq.mp h1
  rwa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (mul_nonneg hC (norm_nonneg y))] at h2

/-- Block-diagonal operator `t^{\oplus D}` on `PiLp 2 (fun _ : Fin D => E)`. -/
def piBlockDiag (t : E →L[ℂ] E) (D : ℕ) :
    PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E) :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 (fun j : Fin D => t (v j))
      map_add' := fun v w => by ext j; simp
      map_smul' := fun c v => by ext j; simp }
    ‖t‖
    (fun v => by
      apply norm_le_of_sq_le (norm_nonneg t)
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      change ‖t (v j)‖ ^ 2 ≤ ‖t‖ ^ 2 * ‖v j‖ ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (t.le_opNorm (v j)) 2)

@[simp]
lemma piBlockDiag_apply (t : E →L[ℂ] E) (D : ℕ) (v : PiLp 2 (fun _ : Fin D => E)) (j : Fin D) :
    piBlockDiag t D v j = t (v j) := rfl

lemma norm_piBlockDiag_le (t : E →L[ℂ] E) (D : ℕ) :
    ‖piBlockDiag t D‖ ≤ ‖t‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg t) _

lemma piBlockDiag_one (D : ℕ) :
    piBlockDiag (1 : E →L[ℂ] E) D = 1 := by
  ext v j; simp

lemma piBlockDiag_zero (D : ℕ) :
    piBlockDiag (0 : E →L[ℂ] E) D = 0 := by
  ext v j; simp

lemma piBlockDiag_mul (s t : E →L[ℂ] E) (D : ℕ) :
    piBlockDiag (s * t) D = piBlockDiag s D * piBlockDiag t D := by
  ext v j; simp

lemma piBlockDiag_add (s t : E →L[ℂ] E) (D : ℕ) :
    piBlockDiag (s + t) D = piBlockDiag s D + piBlockDiag t D := by
  ext v j; simp

lemma piBlockDiag_smul (c : ℂ) (t : E →L[ℂ] E) (D : ℕ) :
    piBlockDiag (c • t) D = c • piBlockDiag t D := by
  ext v j; simp

lemma piBlockDiag_pow (t : E →L[ℂ] E) (D : ℕ) (k : ℕ) :
    (piBlockDiag t D) ^ k = piBlockDiag (t ^ k) D := by
  induction k with
  | zero => exact (piBlockDiag_one D).symm
  | succ k ih => rw [pow_succ, pow_succ, ih, piBlockDiag_mul]

lemma piBlockDiag_aeval (t : E →L[ℂ] E) (D : ℕ) (p : Polynomial ℂ) :
    Polynomial.aeval (piBlockDiag t D) p = piBlockDiag (Polynomial.aeval t p) D := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq, piBlockDiag_add]
  | monomial n c =>
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      piBlockDiag_pow, piBlockDiag_smul]

/-- Endpoint-diagonal operator `diag(U_minus, 0, ..., 0, U_plus)` on `PiLp 2 (fun _ : Fin D => E)`. -/
def endDiag (D : ℕ) (_hD : 2 ≤ D) (U_minus U_plus : E →L[ℂ] E) :
    PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E) :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 (fun j : Fin D =>
        if j.1 = 0 then U_minus (v j)
        else if j.1 = D - 1 then U_plus (v j)
        else 0)
      map_add' := fun v w => by
        ext j
        change (if j.1 = 0 then U_minus (v j + w j)
                else if j.1 = D - 1 then U_plus (v j + w j) else 0) =
               (if j.1 = 0 then U_minus (v j)
                else if j.1 = D - 1 then U_plus (v j) else 0) +
               (if j.1 = 0 then U_minus (w j)
                else if j.1 = D - 1 then U_plus (w j) else 0)
        split_ifs <;> simp
      map_smul' := fun c v => by
        ext j
        change (if j.1 = 0 then U_minus (c • v j)
                else if j.1 = D - 1 then U_plus (c • v j) else 0) =
               c • (if j.1 = 0 then U_minus (v j)
                    else if j.1 = D - 1 then U_plus (v j) else 0)
        split_ifs <;> simp }
    (max ‖U_minus‖ ‖U_plus‖)
    (fun v => by
      have hmax : 0 ≤ max ‖U_minus‖ ‖U_plus‖ := le_trans (norm_nonneg _) (le_max_left _ _)
      apply norm_le_of_sq_le hmax
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      change ‖if j.1 = 0 then U_minus (v j) else if j.1 = D - 1 then U_plus (v j) else 0‖ ^ 2 ≤
        (max ‖U_minus‖ ‖U_plus‖) ^ 2 * ‖v j‖ ^ 2
      split_ifs
      · rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((U_minus.le_opNorm (v j)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
      · rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((U_plus.le_opNorm (v j)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity)

@[simp]
lemma endDiag_apply (D : ℕ) (hD : 2 ≤ D) (U_minus U_plus : E →L[ℂ] E)
    (v : PiLp 2 (fun _ : Fin D => E)) (j : Fin D) :
    endDiag D hD U_minus U_plus v j =
      if j.1 = 0 then U_minus (v j)
      else if j.1 = D - 1 then U_plus (v j)
      else 0 := rfl

lemma norm_endDiag_le (D : ℕ) (hD : 2 ≤ D) (U_minus U_plus : E →L[ℂ] E) :
    ‖endDiag D hD U_minus U_plus‖ ≤ max ‖U_minus‖ ‖U_plus‖ :=
  LinearMap.mkContinuous_norm_le _ (le_trans (norm_nonneg _) (le_max_left _ _)) _

/-- Place vector `b : E` into slot `k : Fin D` of `PiLp 2 (fun _ : Fin D => E)`. -/
def singleSlot (D : ℕ) (k : Fin D) (b : E) : PiLp 2 (fun _ : Fin D => E) :=
  WithLp.toLp 2 (fun j : Fin D => if j = k then b else 0)

omit [InnerProductSpace ℂ E] in
@[simp]
lemma singleSlot_apply (D : ℕ) (k : Fin D) (b : E) (j : Fin D) :
    singleSlot D k b j = if j = k then b else 0 := rfl

omit [InnerProductSpace ℂ E] in
lemma singleSlot_zero (D : ℕ) (k : Fin D) : singleSlot D k (0 : E) = 0 := by
  ext j; simp

omit [InnerProductSpace ℂ E] in
lemma singleSlot_add (D : ℕ) (k : Fin D) (a b : E) :
    singleSlot D k (a + b) = singleSlot D k a + singleSlot D k b := by
  ext j; simp only [singleSlot_apply, PiLp.add_apply]; split_ifs <;> simp

lemma singleSlot_smul (D : ℕ) (k : Fin D) (c : ℂ) (b : E) :
    singleSlot D k (c • b) = c • singleSlot D k b := by
  ext j; simp only [singleSlot_apply, PiLp.smul_apply]; split_ifs <;> simp

omit [InnerProductSpace ℂ E] in
lemma sum_singleSlot (D : ℕ) (v : PiLp 2 (fun _ : Fin D => E)) :
    ∑ k : Fin D, singleSlot D k (v k) = v := by
  ext j
  simp [singleSlot_apply]

/-- Coordinate projection onto slot `k : Fin D`. -/
def slotProj (D : ℕ) (k : Fin D) :
    PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E) :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 (fun j : Fin D => if j = k then v j else 0)
      map_add' := fun v w => by
        ext j
        change (if j = k then v j + w j else 0) =
               (if j = k then v j else 0) + (if j = k then w j else 0)
        split_ifs <;> simp
      map_smul' := fun c v => by
        ext j
        change (if j = k then c • v j else 0) = c • (if j = k then v j else 0)
        split_ifs <;> simp }
    1
    (fun v => by
      apply norm_le_of_sq_le zero_le_one
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, one_pow, one_mul]
      apply Finset.sum_le_sum
      intro j _
      change ‖if j = k then v j else 0‖ ^ 2 ≤ ‖v j‖ ^ 2
      split_ifs
      · exact le_rfl
      · simp)

@[simp]
lemma slotProj_apply (D : ℕ) (k : Fin D) (v : PiLp 2 (fun _ : Fin D => E)) (j : Fin D) :
    slotProj D k v j = if j = k then v j else 0 := rfl

lemma norm_slotProj_le (D : ℕ) (k : Fin D) :
    ‖(slotProj (E := E) D k)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end BlockOperators

/-! ### Section 4: Polynomial Coefficient Bound `L_const` -/

section LConst

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The finite constant `L(t) ≥ 1` bounding `∑ (i + 1) |c_i|` over degree-reduced polynomial
representatives `U = t² p(t) ∈ ℐ(t)`. -/
def L_const (t : E →L[ℂ] E) : ℝ := by
  classical
  exact if IsCyclicNilpotent t then
    max 1 (sSup {r : ℝ | ∃ c : Fin (Module.finrank ℂ E - 2) → ℂ,
      ‖∑ i : Fin (Module.finrank ℂ E - 2), c i • t ^ (i.1 + 2)‖ ≤ 1 ∧
      r = ∑ i : Fin (Module.finrank ℂ E - 2), ((i.1 + 1 : ℕ) : ℝ) * ‖c i‖})
  else 1

omit [FiniteDimensional ℂ E] in
lemma one_le_L_const (t : E →L[ℂ] E) : 1 ≤ L_const t := by
  classical
  unfold L_const
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

omit [FiniteDimensional ℂ E] in
lemma L_const_pos (t : E →L[ℂ] E) : 0 < L_const t :=
  lt_of_lt_of_le zero_lt_one (one_le_L_const t)

/-- For every `U ∈ nilpBall t` of a cyclic nilpotent `t` on a space of dimension `d`,
there exists a polynomial `p` of degree `< d - 2` (or `p = 0` when `d ≤ 2`) such that
`U = t ^ 2 * Polynomial.aeval t p` and `∑ i ∈ p.support, ((i + 1 : ℕ) : ℝ) * ‖p.coeff i‖ ≤ L_const t`. -/
theorem exists_poly_rep_le_L_const {t : E →L[ℂ] E} (ht : IsCyclicNilpotent t)
    {U : E →L[ℂ] E} (hU : U ∈ nilpBall t) :
    ∃ p : Polynomial ℂ,
      (Module.finrank ℂ E ≤ 2 → p = 0) ∧
      (2 < Module.finrank ℂ E → p.natDegree < Module.finrank ℂ E - 2) ∧
      U = t ^ 2 * Polynomial.aeval t p ∧
      ∑ i ∈ p.support, ((i + 1 : ℕ) : ℝ) * ‖p.coeff i‖ ≤ L_const t := by
  classical
  set d := Module.finrank ℂ E
  have htd : t ^ d = 0 := ht.pow_finrank_eq_zero
  rcases hU with ⟨⟨q, hUq⟩, hUnorm⟩
  by_cases hd2 : d ≤ 2
  · refine ⟨0, fun _ => rfl, fun h => by omega, ?_, ?_⟩
    · have ht2 : t ^ 2 = 0 := by
        have hdecomp : 2 = (2 - d) + d := (Nat.sub_add_cancel hd2).symm
        rw [hdecomp, pow_add, htd, mul_zero]
      rw [hUq, ht2, zero_mul, zero_mul]
    · simp only [Polynomial.support_zero, Finset.sum_empty]
      exact le_of_lt (L_const_pos t)
  · have hd_gt2 : 2 < d := by omega
    let m : ℕ := d - 2
    have hm_pos : 0 < m := by omega
    let c : Fin m → ℂ := fun i => q.coeff i.1
    let p : Polynomial ℂ := ∑ i : Fin m, Polynomial.monomial i.1 (c i)
    have hp_coeff : ∀ k : ℕ, p.coeff k = if hk : k < m then c ⟨k, hk⟩ else 0 := by
      intro k
      dsimp [p]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      by_cases hk : k < m
      · simp only [hk, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro i _ hi
          have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hk, ↓reduceDIte]
        apply Finset.sum_eq_zero
        intro i _
        have hne : i.1 ≠ k := by omega
        simp [hne]
    have hp_deg : p.natDegree < m := by
      by_cases hp0 : p = 0
      · rw [hp0, Polynomial.natDegree_zero]; omega
      · apply Nat.lt_of_not_le
        intro hge
        have hne := Polynomial.leadingCoeff_ne_zero.mpr hp0
        rw [Polynomial.leadingCoeff, hp_coeff p.natDegree,
          dite_eq_right_iff.mpr (fun h => by omega)] at hne
        exact hne rfl
    have hU_eq : U = t ^ 2 * Polynomial.aeval t p := by
      rw [hUq, Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
      rw [Finset.mul_sum, Finset.mul_sum]
      have hterm : ∀ k : ℕ, t ^ 2 * (q.coeff k • t ^ k) =
          if k < m then q.coeff k • t ^ (k + 2) else 0 := by
        intro k
        rw [mul_smul_comm, ← pow_add, add_comm 2 k]
        by_cases hk : k < m
        · simp [hk]
        · have hge : d ≤ k + 2 := by omega
          have hpow0 : t ^ (k + 2) = 0 := by
            have hdecomp : k + 2 = (k + 2 - d) + d := (Nat.sub_add_cancel hge).symm
            rw [hdecomp, pow_add, htd, mul_zero]
          simp [hk, hpow0]
      have hterm_p : ∀ k : ℕ, t ^ 2 * (p.coeff k • t ^ k) =
          if k < m then q.coeff k • t ^ (k + 2) else 0 := by
        intro k
        rw [hp_coeff k]
        split_ifs with hk
        · rw [mul_smul_comm, ← pow_add, add_comm 2 k]
        · simp
      simp_rw [hterm, hterm_p]
      have hsum_eq : ∀ N : ℕ, m ≤ N →
          (∑ k ∈ Finset.range N, if k < m then q.coeff k • t ^ (k + 2) else 0) =
          ∑ k ∈ Finset.range m, q.coeff k • t ^ (k + 2) := by
        intro N hN
        rw [← Finset.sum_subset (Finset.range_mono hN)]
        · apply Finset.sum_congr rfl
          intro k hk
          exact ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_range.mp hk) h)
        · intro k _ hk
          exact ite_eq_right_iff.mpr (fun h => absurd (Finset.mem_range.mpr h) hk)
      have hsum_le : ∀ N : ℕ, N ≤ m →
          (∑ k ∈ Finset.range N, if k < m then q.coeff k • t ^ (k + 2) else 0) =
          ∑ k ∈ Finset.range N, q.coeff k • t ^ (k + 2) := by
        intro N hN
        apply Finset.sum_congr rfl
        intro k hk
        exact ite_eq_left_iff.mpr (fun h => absurd (lt_of_lt_of_le (Finset.mem_range.mp hk) hN) h)
      have hq_extend : (∑ k ∈ Finset.range (q.natDegree + 1),
            if k < m then q.coeff k • t ^ (k + 2) else 0) =
          ∑ k ∈ Finset.range m, q.coeff k • t ^ (k + 2) := by
        by_cases hqm : m ≤ q.natDegree + 1
        · exact hsum_eq _ hqm
        · rw [hsum_le _ (by omega)]
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro k _ hk
          have hgt : q.natDegree < k := by
            rw [Finset.mem_range] at hk; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_smul]
      have hp_extend : (∑ k ∈ Finset.range (p.natDegree + 1),
            if k < m then q.coeff k • t ^ (k + 2) else 0) =
          ∑ k ∈ Finset.range m, q.coeff k • t ^ (k + 2) := by
        rw [hsum_le _ (by omega)]
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro k hk_m hk_p
        have hgt : p.natDegree < k := by
          rw [Finset.mem_range] at hk_p; omega
        have hp0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        rw [hp_coeff k] at hp0
        simp only [Finset.mem_range.mp hk_m, ↓reduceDIte] at hp0
        change q.coeff k = 0 at hp0
        rw [hp0, zero_smul]
      rw [hq_extend, hp_extend]
    have hU_sum : U = ∑ i : Fin m, c i • t ^ (i.1 + 2) := by
      rw [hU_eq]
      dsimp [p]
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        mul_smul_comm, ← pow_add, add_comm 2 i.1]
    -- Show the set in `L_const` is bounded above via compactness of the unit sphere in `Fin m → ℂ`
    let Φ : (Fin m → ℂ) →ₗ[ℂ] (E →L[ℂ] E) :=
      { toFun := fun f => ∑ i : Fin m, f i • t ^ (i.1 + 2)
        map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r f => by simp [Finset.smul_sum, smul_smul] }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      rcases ht.2 with ⟨a, ha⟩
      let b := ht.cyclicBasis ha
      have happly : (Φ f) a = 0 := by rw [hf]; rfl
      dsimp [Φ] at happly
      rw [sum_apply] at happly
      have hcomb : ∑ i : Fin m, f i • b ⟨i.1 + 2, by omega⟩ = 0 := by
        have hrew : ∀ i : Fin m, b ⟨i.1 + 2, by omega⟩ = (t ^ (i.1 + 2)) a := fun i =>
          IsCyclicNilpotent.cyclicBasis_apply ht ha ⟨i.1 + 2, by omega⟩
        simp_rw [hrew]
        simpa [smul_apply] using happly
      ext k
      have hrepr : b.repr (∑ i : Fin m, f i • b ⟨i.1 + 2, by omega⟩) ⟨k.1 + 2, by omega⟩ = 0 := by
        rw [hcomb, map_zero, Finsupp.zero_apply]
      have hrepr_sum : b.repr (∑ i : Fin m, f i • b ⟨i.1 + 2, by omega⟩) ⟨k.1 + 2, by omega⟩ =
          ∑ i : Fin m, (b.repr (f i • b ⟨i.1 + 2, by omega⟩)) ⟨k.1 + 2, by omega⟩ := by
        have h := map_sum ((Finsupp.lapply (⟨k.1 + 2, by omega⟩ : Fin d)).comp b.repr.toLinearMap)
          (fun i : Fin m => f i • b ⟨i.1 + 2, by omega⟩) Finset.univ
        exact h
      rw [hrepr_sum] at hrepr
      have hterm_r : ∀ i : Fin m,
          (b.repr (f i • b ⟨i.1 + 2, by omega⟩)) ⟨k.1 + 2, by omega⟩ =
          if i = k then f k else 0 := by
        intro i
        rw [map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply]
        by_cases hik : i = k
        · subst hik; simp
        · have hne : (⟨i.1 + 2, by omega⟩ : Fin d) ≠ ⟨k.1 + 2, by omega⟩ := by
            intro h; apply hik; apply Fin.ext
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hik, hne]
      simp_rw [hterm_r] at hrepr
      simpa using hrepr
    let Φc : (Fin m → ℂ) →L[ℂ] (E →L[ℂ] E) := Φ.toContinuousLinearMap
    have hsph_ne : (Metric.sphere (0 : Fin m → ℂ) 1).Nonempty := by
      refine ⟨fun i => if i = ⟨0, hm_pos⟩ then 1 else 0, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
      have hle : (Finset.univ.sup fun i : Fin m => ‖(if i = ⟨0, hm_pos⟩ then (1 : ℂ) else 0)‖₊) = 1 := by
        apply le_antisymm
        · apply Finset.sup_le
          intro i _
          split_ifs <;> simp
        · exact le_trans (by simp) (Finset.le_sup (f := fun i : Fin m =>
            ‖(if i = ⟨0, hm_pos⟩ then (1 : ℂ) else 0)‖₊) (Finset.mem_univ ⟨0, hm_pos⟩))
      simp [hle]
    have hsph_comp : IsCompact (Metric.sphere (0 : Fin m → ℂ) 1) := isCompact_sphere 0 1
    have hcont : ContinuousOn (fun f : Fin m → ℂ => ‖Φc f‖) (Metric.sphere 0 1) :=
      (continuous_norm.comp Φc.continuous).continuousOn
    obtain ⟨f₀, hf₀_mem, hf₀_min⟩ := hsph_comp.exists_isMinOn hsph_ne hcont
    have hf₀_ne : f₀ ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hf₀_mem
      norm_num at hf₀_mem
    have hα_pos : 0 < ‖Φc f₀‖ := by
      rw [norm_pos_iff]
      intro h0
      exact hf₀_ne (hΦ_inj (by simpa [Φc] using h0))
    have hlower : ∀ f : Fin m → ℂ, ‖Φc f₀‖ * ‖f‖ ≤ ‖Φc f‖ := by
      intro f
      by_cases hf : f = 0
      · simp [hf]
      · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
        let s : ℂ := ((‖f‖⁻¹ : ℝ) : ℂ)
        let g : Fin m → ℂ := s • f
        have hs_norm : ‖s‖ = ‖f‖⁻¹ := by
          dsimp [s]
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hfn))]
        have hg_mem : g ∈ Metric.sphere (0 : Fin m → ℂ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right]
          dsimp [g]
          rw [norm_smul, hs_norm, inv_mul_cancel₀ (ne_of_gt hfn)]
        have hmin : ‖Φc f₀‖ ≤ ‖Φc g‖ := hf₀_min hg_mem
        have hΦg : ‖Φc g‖ = ‖f‖⁻¹ * ‖Φc f‖ := by
          dsimp [g]
          rw [map_smul, norm_smul, hs_norm]
        rw [hΦg] at hmin
        have := mul_le_mul_of_nonneg_right hmin (le_of_lt hfn)
        calc ‖Φc f₀‖ * ‖f‖ ≤ ‖f‖⁻¹ * ‖Φc f‖ * ‖f‖ := this
          _ = ‖Φc f‖ * (‖f‖⁻¹ * ‖f‖) := by ring
          _ = ‖Φc f‖ := by rw [inv_mul_cancel₀ (ne_of_gt hfn), mul_one]
    let S : Set ℝ := {r : ℝ | ∃ f : Fin m → ℂ,
      ‖∑ i : Fin m, f i • t ^ (i.1 + 2)‖ ≤ 1 ∧
      r = ∑ i : Fin m, ((i.1 + 1 : ℕ) : ℝ) * ‖f i‖}
    have hSbdd : BddAbove S := by
      refine ⟨∑ i : Fin m, ((i.1 + 1 : ℕ) : ℝ) * ‖Φc f₀‖⁻¹, ?_⟩
      rintro r ⟨f, hf_norm, rfl⟩
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hfi : ‖f i‖ ≤ ‖f‖ := norm_le_pi_norm f i
      have hf_le : ‖f‖ ≤ ‖Φc f₀‖⁻¹ := by
        have h1 : ‖Φc f₀‖ * ‖f‖ ≤ 1 := (hlower f).trans (by simpa [Φc, Φ] using hf_norm)
        calc ‖f‖ = ‖Φc f₀‖⁻¹ * (‖Φc f₀‖ * ‖f‖) := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hα_pos), one_mul]
          _ ≤ ‖Φc f₀‖⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hα_pos))
          _ = ‖Φc f₀‖⁻¹ := mul_one _
      exact hfi.trans hf_le
    have hsum_eq : ∑ i ∈ p.support, ((i + 1 : ℕ) : ℝ) * ‖p.coeff i‖ =
        ∑ i : Fin m, ((i.1 + 1 : ℕ) : ℝ) * ‖c i‖ := by
      have hsub : p.support ⊆ Finset.range m := by
        intro k hk
        rw [Finset.mem_range]
        by_contra hge
        have h0 := Polynomial.mem_support_iff.mp hk
        rw [hp_coeff k] at h0
        simp only [hge, ↓reduceDIte] at h0
        exact h0 rfl
      rw [Finset.sum_subset hsub]
      · rw [Finset.sum_range]
        apply Finset.sum_congr rfl
        intro i _
        rw [hp_coeff i.1]
        simp only [i.2, ↓reduceDIte]
      · intro k _ hk
        rw [Polynomial.notMem_support_iff.mp hk, norm_zero, mul_zero]
    refine ⟨p, fun h => by omega, fun _ => hp_deg, hU_eq, ?_⟩
    rw [hsum_eq]
    have hmem : (∑ i : Fin m, ((i.1 + 1 : ℕ) : ℝ) * ‖c i‖) ∈ S :=
      ⟨c, by rwa [← hU_sum], rfl⟩
    have hle_sup : (∑ i : Fin m, ((i.1 + 1 : ℕ) : ℝ) * ‖c i‖) ≤ sSup S :=
      le_csSup hSbdd hmem
    unfold L_const
    rw [ite_eq_left_iff.mpr (fun h => absurd ht h)]
    exact le_trans hle_sup (le_max_right _ _)

end LConst

/-! ### Section 5: Strict-Contraction Coupling Lemma (Appendix A) -/

section StrictCoupling

-- High-priority local instances so typeclass search on `PiLp 2` endomorphisms is instant.
private local instance (priority := high) piLpCLMNormedAddCommGroup {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : ℕ) :
    NormedAddCommGroup (PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E)) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := high) piLpCLMNormedRing {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : ℕ) :
    NormedRing (PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E)) :=
  ContinuousLinearMap.toNormedRing

private local instance (priority := high) piLpCLMNormedAlgebra {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : ℕ) :
    NormedAlgebra ℂ (PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E)) :=
  ContinuousLinearMap.toNormedAlgebra

private local instance (priority := high) piLpCLMNormSMulClass {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : ℕ) :
    NormSMulClass ℂ (PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E)) :=
  NormedSpace.toNormSMulClass

private local instance (priority := high) piLpCLMIsScalarTower {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : ℕ) :
    IsScalarTower ℂ (PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E))
      (PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E)) :=
  ⟨fun c A B => by ext v; simp⟩

private local instance (priority := high) piLpCLMSMulCommClass {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : ℕ) :
    SMulCommClass ℂ (PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E))
      (PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E)) :=
  ⟨fun c A B => by ext v; simp⟩

/-- Homogeneous expansion of `(L.map (fun z => Y - z • X)).prod` for commuting `X, Y` in a
`ℂ`-algebra (works in noncommutative operator rings). -/
private lemma list_prod_sub_smul_eq_sum {A : Type*} [Ring A] [Algebra ℂ A]
    {X Y : A} (hXY : Commute X Y) (L : List ℂ) :
    (L.map (fun z => Y - z • X)).prod =
      ∑ k ∈ Finset.range (L.length + 1),
        ((L.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod.coeff k) •
          (X ^ k * Y ^ (L.length - k)) := by
  have hdeg_prod : ∀ M : List ℂ, ∀ k : ℕ, M.length < k →
      (M.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod.coeff k = 0 := by
    intro M
    induction M with
    | nil =>
      intro k hk
      simp only [List.map_nil, List.prod_nil, List.length_nil] at hk ⊢
      rw [Polynomial.coeff_one, ite_eq_right_iff.mpr (fun h => by omega)]
    | cons a M ih =>
      intro k hk
      simp only [List.length_cons] at hk
      rw [List.map_cons, List.prod_cons, sub_mul, one_mul, Polynomial.coeff_sub,
        mul_assoc, Polynomial.coeff_C_mul]
      have h1 : (M.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod.coeff k = 0 :=
        ih k (by omega)
      rw [h1, zero_sub]
      cases k with
      | zero => omega
      | succ k' =>
        rw [Polynomial.coeff_X_mul]
        have h2 : (M.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod.coeff k' = 0 :=
          ih k' (by omega)
        rw [h2, mul_zero, neg_zero]
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [ih]
    set n := L.length
    set Q : Polynomial ℂ := (L.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod
    have hQn : Q.coeff (n + 1) = 0 := hdeg_prod L (n + 1) (by omega)
    have hcoeff0 : ((1 - Polynomial.C a * Polynomial.X) * Q).coeff 0 = Q.coeff 0 := by
      rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, sub_zero]
    have hcoeff_succ : ∀ k : ℕ,
        ((1 - Polynomial.C a * Polynomial.X) * Q).coeff (k + 1) =
        Q.coeff (k + 1) - a * Q.coeff k := by
      intro k
      rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    have htermY : ∀ k ∈ Finset.range (n + 1),
        Y * (Q.coeff k • (X ^ k * Y ^ (n - k))) =
        Q.coeff k • (X ^ k * Y ^ (n + 1 - k)) := by
      intro k hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_smul_comm, ← mul_assoc, (hXY.pow_left k).symm.eq, mul_assoc, ← pow_succ']
      have hexp : n - k + 1 = n + 1 - k := by omega
      rw [hexp]
    have htermX : ∀ k ∈ Finset.range (n + 1),
        (a • X) * (Q.coeff k • (X ^ k * Y ^ (n - k))) =
        (a * Q.coeff k) • (X ^ (k + 1) * Y ^ (n - k)) := by
      intro k _
      rw [smul_mul_smul_comm, ← mul_assoc, ← pow_succ']
    rw [Finset.sum_congr rfl htermY, Finset.sum_congr rfl htermX]
    rw [Finset.sum_range_succ' _ (n + 1), hcoeff0]
    simp_rw [hcoeff_succ, sub_smul]
    rw [Finset.sum_sub_distrib]
    have hshift : (∑ k ∈ Finset.range (n + 1),
          Q.coeff (k + 1) • (X ^ (k + 1) * Y ^ (n + 1 - (k + 1)))) +
        Q.coeff 0 • (X ^ 0 * Y ^ (n + 1 - 0)) =
        ∑ k ∈ Finset.range (n + 1), Q.coeff k • (X ^ k * Y ^ (n + 1 - k)) := by
      have h1 := Finset.sum_range_succ'
        (fun k => Q.coeff k • (X ^ k * Y ^ (n + 1 - k))) (n + 1)
      have h2 := Finset.sum_range_succ
        (fun k => Q.coeff k • (X ^ k * Y ^ (n + 1 - k))) (n + 1)
      rw [hQn, zero_smul, add_zero] at h2
      rw [← h1, h2]
    have hsub_idx : ∀ k ∈ Finset.range (n + 1),
        (a * Q.coeff k) • (X ^ (k + 1) * Y ^ (n + 1 - (k + 1))) =
        (a * Q.coeff k) • (X ^ (k + 1) * Y ^ (n - k)) := by
      intro k _; rw [Nat.succ_sub_succ]
    rw [Finset.sum_congr rfl hsub_idx]
    rw [sub_add_eq_add_sub, hshift]

/-- If `B ^ N = 0` and `p.coeff 0 ≠ 0`, then `aeval B p` has a polynomial inverse. -/
private lemma exists_poly_inv_of_nilpotent {A : Type*} [Ring A] [Algebra ℂ A]
    {B : A} {N : ℕ} (hBN : B ^ N = 0) {p : Polynomial ℂ} (hp0 : p.coeff 0 ≠ 0) :
    ∃ q : Polynomial ℂ, Polynomial.aeval B q * Polynomial.aeval B p = 1 := by
  let c₀ : ℂ := p.coeff 0
  let r : Polynomial ℂ := 1 - Polynomial.C c₀⁻¹ * p
  have hr0 : r.coeff 0 = 0 := by
    change (1 - Polynomial.C c₀⁻¹ * p).coeff 0 = 0
    rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_C_mul,
      inv_mul_cancel₀ hp0, sub_self]
  have hX_dvd_r : Polynomial.X ∣ r := by
    rw [Polynomial.X_dvd_iff]; exact hr0
  rcases hX_dvd_r with ⟨s, hs⟩
  have hrN : (Polynomial.aeval B r) ^ N = 0 := by
    rw [hs, map_mul, Polynomial.aeval_X]
    have hcomm : Commute B (Polynomial.aeval B s) := by
      simpa [Polynomial.aeval_X] using (Commute.all Polynomial.X s).map (Polynomial.aeval B)
    rw [hcomm.mul_pow, hBN, zero_mul]
  let q : Polynomial ℂ := Polynomial.C c₀⁻¹ * ∑ j ∈ Finset.range N, r ^ j
  refine ⟨q, ?_⟩
  have hp_eq : Polynomial.C c₀⁻¹ * p = 1 - r := by dsimp [r]; ring
  have hqp : q * p = (∑ j ∈ Finset.range N, r ^ j) * (1 - r) := by
    dsimp [q]
    calc Polynomial.C c₀⁻¹ * (∑ j ∈ Finset.range N, r ^ j) * p
        = (∑ j ∈ Finset.range N, r ^ j) * (Polynomial.C c₀⁻¹ * p) := by ring
      _ = (∑ j ∈ Finset.range N, r ^ j) * (1 - r) := by rw [hp_eq]
  rw [← map_mul, hqp, map_mul, map_sub, map_one, map_sum]
  simp_rw [map_pow]
  rw [geom_sum_mul_neg, hrN, sub_zero]

/-- If `‖B‖ ≤ 1`, then `‖aeval B p‖ ≤ ∑ i ∈ p.support, ‖p.coeff i‖`. -/
private lemma norm_aeval_le_sum_coeff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {B : E →L[ℂ] E} (hB : ‖B‖ ≤ 1) (p : Polynomial ℂ) :
    ‖Polynomial.aeval B p‖ ≤ ∑ i ∈ p.support, ‖p.coeff i‖ := by
  rw [Polynomial.aeval_eq_sum_range]
  have hsum : (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • B ^ i) =
      ∑ i ∈ p.support, p.coeff i • B ^ i := by
    symm
    apply Finset.sum_subset
    · intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
    · intro k _ hk
      rw [Polynomial.notMem_support_iff.mp hk, zero_smul]
  rw [hsum]
  calc ‖∑ i ∈ p.support, p.coeff i • B ^ i‖
      ≤ ∑ i ∈ p.support, ‖p.coeff i • B ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ p.support, ‖p.coeff i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        have hBi : ‖B ^ i‖ ≤ 1 := by
          cases i with
          | zero => exact ContinuousLinearMap.norm_id_le
          | succ k =>
            calc ‖B ^ (k + 1)‖ ≤ ‖B‖ ^ (k + 1) := norm_pow_le' B (Nat.succ_pos k)
              _ ≤ 1 ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg B) hB _
              _ = 1 := one_pow _
        calc ‖p.coeff i‖ * ‖B ^ i‖ ≤ ‖p.coeff i‖ * 1 :=
              mul_le_mul_of_nonneg_left hBi (norm_nonneg _)
          _ = ‖p.coeff i‖ := mul_one _

/-- Dimension of `PiLp 2 (fun _ : Fin D => E)` equals `Module.finrank ℂ E * D`. -/
private lemma finrank_piLp_fin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (D : ℕ) :
    Module.finrank ℂ (PiLp 2 (fun _ : Fin D => E)) = Module.finrank ℂ E * D := by
  have heq := LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℂ (Fin D → E))
  rw [heq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm]

/-- The coupling operator `Y` on `PiLp 2 (fun _ : Fin D => E)` defined by
`(Y v)_j = u_j • t (v_j) + τ • v_{j-1}` (with `v_{-1} = 0`). -/
private def coupledY {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : E →L[ℂ] E) (D : ℕ) (u : Fin D → ℂ) (τ : ℝ) :
    PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E) :=
  let M : ℝ := (∑ j : Fin D, ‖u j‖) * ‖t‖ + |τ|
  have hM : 0 ≤ M := by positivity
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 (fun j : Fin D =>
        u j • t (v j) +
        if h : 0 < j.1 then (τ : ℂ) • v ⟨j.1 - 1, by omega⟩ else 0)
      map_add' := fun v w => by
        ext j
        change u j • t (v j + w j) +
            (if h : 0 < j.1 then (τ : ℂ) • (v ⟨j.1 - 1, by omega⟩ + w ⟨j.1 - 1, by omega⟩) else 0) =
          (u j • t (v j) + if h : 0 < j.1 then (τ : ℂ) • v ⟨j.1 - 1, by omega⟩ else 0) +
          (u j • t (w j) + if h : 0 < j.1 then (τ : ℂ) • w ⟨j.1 - 1, by omega⟩ else 0)
        split_ifs with h
        · rw [map_add, smul_add, smul_add]; abel
        · rw [map_add, smul_add, add_zero, add_zero, add_zero]
      map_smul' := fun c v => by
        ext j
        change u j • t (c • v j) +
            (if h : 0 < j.1 then (τ : ℂ) • (c • v ⟨j.1 - 1, by omega⟩) else 0) =
          c • (u j • t (v j) + if h : 0 < j.1 then (τ : ℂ) • v ⟨j.1 - 1, by omega⟩ else 0)
        split_ifs with h
        · rw [map_smul, smul_add, smul_comm c (u j), smul_comm c (τ : ℂ)]
        · rw [map_smul, add_zero, add_zero, smul_comm c (u j)] }
    M
    (fun v => by
      let diagPart : PiLp 2 (fun _ : Fin D => E) :=
        WithLp.toLp 2 (fun j : Fin D => u j • t (v j))
      let shiftPart : PiLp 2 (fun _ : Fin D => E) :=
        WithLp.toLp 2 (fun j : Fin D =>
          if h : 0 < j.1 then (τ : ℂ) • v ⟨j.1 - 1, by omega⟩ else 0)
      have hdecomp : WithLp.toLp 2 (fun j : Fin D =>
          u j • t (v j) + if h : 0 < j.1 then (τ : ℂ) • v ⟨j.1 - 1, by omega⟩ else 0) =
          diagPart + shiftPart := by
        ext j; rfl
      change ‖WithLp.toLp 2 (fun j : Fin D =>
          u j • t (v j) + if h : 0 < j.1 then (τ : ℂ) • v ⟨j.1 - 1, by omega⟩ else 0)‖ ≤ M * ‖v‖
      rw [hdecomp]
      have hdiag : ‖diagPart‖ ≤ ((∑ j : Fin D, ‖u j‖) * ‖t‖) * ‖v‖ := by
        apply norm_le_of_sq_le (by positivity)
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        change ‖u j • t (v j)‖ ^ 2 ≤ ((∑ k : Fin D, ‖u k‖) * ‖t‖) ^ 2 * ‖v j‖ ^ 2
        rw [← mul_pow]
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [norm_smul]
        have hu_le : ‖u j‖ ≤ ∑ k : Fin D, ‖u k‖ :=
          Finset.single_le_sum (fun k _ => norm_nonneg (u k)) (Finset.mem_univ j)
        calc ‖u j‖ * ‖t (v j)‖
            ≤ ‖u j‖ * (‖t‖ * ‖v j‖) := mul_le_mul_of_nonneg_left (t.le_opNorm _) (norm_nonneg _)
          _ = (‖u j‖ * ‖t‖) * ‖v j‖ := by ring
          _ ≤ ((∑ k : Fin D, ‖u k‖) * ‖t‖) * ‖v j‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hu_le (norm_nonneg t)) (norm_nonneg _)
      have hshift : ‖shiftPart‖ ≤ |τ| * ‖v‖ := by
        apply norm_le_of_sq_le (abs_nonneg τ)
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        have hterm : ∀ j : Fin D,
            ‖shiftPart.ofLp j‖ ^ 2 =
            if h : 0 < j.1 then |τ| ^ 2 * ‖v ⟨j.1 - 1, by omega⟩‖ ^ 2 else 0 := by
          intro j
          change ‖if h : 0 < j.1 then (τ : ℂ) • v ⟨j.1 - 1, by omega⟩ else 0‖ ^ 2 = _
          split_ifs with h
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          · simp
        simp_rw [hterm]
        calc ∑ j : Fin D, (if h : 0 < j.1 then |τ| ^ 2 * ‖v ⟨j.1 - 1, by omega⟩‖ ^ 2 else 0)
            = ∑ j ∈ Finset.univ.filter (fun j : Fin D => 0 < j.1),
                |τ| ^ 2 * ‖v ⟨j.1 - 1, by omega⟩‖ ^ 2 := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro j _
              split_ifs <;> rfl
          _ ≤ ∑ j : Fin D, |τ| ^ 2 * ‖v j‖ ^ 2 := by
              have hinj : ∀ j₁ ∈ Finset.univ.filter (fun j : Fin D => 0 < j.1),
                  ∀ j₂ ∈ Finset.univ.filter (fun j : Fin D => 0 < j.1),
                  (⟨j₁.1 - 1, by omega⟩ : Fin D) = ⟨j₂.1 - 1, by omega⟩ → j₁ = j₂ := by
                intro j₁ hj₁ j₂ hj₂ heq
                have h1 : 0 < j₁.1 := (Finset.mem_filter.mp hj₁).2
                have h2 : 0 < j₂.1 := (Finset.mem_filter.mp hj₂).2
                have hv : j₁.1 - 1 = j₂.1 - 1 := congrArg Fin.val heq
                exact Fin.ext (by omega)
              calc ∑ j ∈ Finset.univ.filter (fun j : Fin D => 0 < j.1),
                    |τ| ^ 2 * ‖v ⟨j.1 - 1, by omega⟩‖ ^ 2
                  = ∑ j ∈ (Finset.univ.filter (fun j : Fin D => 0 < j.1)).image
                      (fun j : Fin D => (⟨j.1 - 1, by omega⟩ : Fin D)),
                      |τ| ^ 2 * ‖v j‖ ^ 2 := by
                    symm
                    exact Finset.sum_image (fun x hx y hy hxy => hinj x hx y hy hxy)
                _ ≤ ∑ j : Fin D, |τ| ^ 2 * ‖v j‖ ^ 2 :=
                    Finset.sum_le_univ_sum_of_nonneg (fun j => by positivity)
      calc ‖diagPart + shiftPart‖ ≤ ‖diagPart‖ + ‖shiftPart‖ := norm_add_le _ _
        _ ≤ ((∑ j : Fin D, ‖u j‖) * ‖t‖) * ‖v‖ + |τ| * ‖v‖ := add_le_add hdiag hshift
        _ = M * ‖v‖ := by dsimp [M]; ring)

@[simp]
private lemma coupledY_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : E →L[ℂ] E) (D : ℕ) (u : Fin D → ℂ) (τ : ℝ)
    (v : PiLp 2 (fun _ : Fin D => E)) (j : Fin D) :
    coupledY t D u τ v j =
      u j • t (v j) + if h : 0 < j.1 then (τ : ℂ) • v ⟨j.1 - 1, by omega⟩ else 0 := rfl

private lemma commute_piBlockDiag_coupledY {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : E →L[ℂ] E) (D : ℕ) (u : Fin D → ℂ) (τ : ℝ) :
    Commute (piBlockDiag t D) (coupledY t D u τ) := by
  ext v j
  simp only [mul_apply_eq_comp, piBlockDiag_apply, coupledY_apply, map_add, map_smul]
  split_ifs <;> simp

/-- `((List.finRange D).reverse.map (fun j => Y - u j • X)).prod = 0`. -/
private lemma prod_coupledY_sub_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : E →L[ℂ] E) (D : ℕ) (u : Fin D → ℂ) (τ : ℝ) :
    (((List.finRange D).reverse.map u).map (fun z => coupledY t D u τ - z • piBlockDiag t D)).prod = 0 := by
  set X := piBlockDiag t D
  set Y := coupledY t D u τ
  have hstep : ∀ (k : ℕ) (hk : k < D) (v : PiLp 2 (fun _ : Fin D => E)),
      (∀ j : Fin D, j.1 < k → v j = 0) →
      ∀ j : Fin D, j.1 < k + 1 → ((Y - u ⟨k, hk⟩ • X) v) j = 0 := by
    intro k hk v hv j hj
    change (Y v) j - u ⟨k, hk⟩ • (X v) j = 0
    simp only [Y, X, coupledY_apply, piBlockDiag_apply]
    by_cases hlt : j.1 < k
    · have hvj : v j = 0 := hv j hlt
      rw [hvj, map_zero, smul_zero, smul_zero, zero_add, sub_zero]
      split_ifs with h0
      · have hprev_lt : (⟨j.1 - 1, by omega⟩ : Fin D).1 < k := by dsimp; omega
        rw [hv ⟨j.1 - 1, by omega⟩ hprev_lt, smul_zero]
      · rfl
    · have heq : j.1 = k := by omega
      have hjeq : j = ⟨k, hk⟩ := Fin.ext heq
      rw [hjeq]
      by_cases hk0 : 0 < k
      · simp only [hk0, ↓reduceDIte]
        have hprev_lt : (⟨k - 1, by omega⟩ : Fin D).1 < k := by dsimp; omega
        rw [hv ⟨k - 1, by omega⟩ hprev_lt, smul_zero, add_zero, sub_self]
      · simp only [hk0, ↓reduceDIte, add_zero, sub_self]
  have hind : ∀ (m : ℕ) (hm : m ≤ D) (v : PiLp 2 (fun _ : Fin D => E)),
      ∀ j : Fin D, j.1 < m →
        (((((List.finRange D).take m).reverse.map u).map (fun z => Y - z • X)).prod v) j = 0 := by
    intro m
    induction m with
    | zero => intro _ _ j hj; omega
    | succ m ih =>
      intro hm v j hj
      have htake : (List.finRange D).take (m + 1) =
          (List.finRange D).take m ++ [⟨m, by omega⟩] := by
        have hlen : m < (List.finRange D).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlen]
        congr 2
        ext
        simp
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.map_cons, List.prod_cons, mul_apply_eq_comp]
      exact hstep m (by omega) _ (ih (by omega) v) j hj
  ext v j
  have htake_all : (List.finRange D).take D = List.finRange D := by
    rw [List.take_of_length_le (by simp)]
  rw [← htake_all]
  exact hind D le_rfl v j j.2

/-- Nilpotency `Y ^ D = 0` from the Badea multiplier congruence. -/
private lemma coupledY_pow_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : E →L[ℂ] E) {d D : ℕ} (htd : t ^ d = 0) (u : Fin D → ℂ) (τ : ℝ)
    (hcong : ∀ k : ℕ, 1 ≤ k → k < d →
      (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)).coeff k = 0) :
    (coupledY t D u τ) ^ D = 0 := by
  set X := piBlockDiag t D
  set Y := coupledY t D u τ
  have hXY : Commute X Y := commute_piBlockDiag_coupledY t D u τ
  have hXd : X ^ d = 0 := by
    dsimp [X]
    rw [piBlockDiag_pow, htd, piBlockDiag_zero]
  let L : List ℂ := (List.finRange D).reverse.map u
  have hL_len : L.length = D := by simp [L]
  have hL_poly : (L.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod =
      ∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X) := by
    dsimp [L]
    rw [List.map_map, List.map_reverse, List.prod_reverse]
    have hfin : (List.finRange D).map (fun j => 1 - Polynomial.C (u j) * Polynomial.X) =
        List.ofFn (fun j : Fin D => 1 - Polynomial.C (u j) * Polynomial.X) := by
      rw [← List.ofFn_id (n := D), List.map_ofFn]
      rfl
    change ((List.finRange D).map (fun j => 1 - Polynomial.C (u j) * Polynomial.X)).prod = _
    rw [hfin, List.prod_ofFn]
  have hprod0 : (L.map (fun z => Y - z • X)).prod = 0 := prod_coupledY_sub_eq_zero t D u τ
  rw [list_prod_sub_smul_eq_sum hXY L, hL_len, hL_poly] at hprod0
  have hP0 : (∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [Polynomial.eval_prod]
  have hsum_single : (∑ k ∈ Finset.range (D + 1),
      ((∏ j : Fin D, (1 - Polynomial.C (u j) * Polynomial.X)).coeff k) •
        (X ^ k * Y ^ (D - k))) = Y ^ D := by
    rw [Finset.sum_eq_single 0]
    · simp [hP0]
    · intro k _ hk0
      by_cases hkd : k < d
      · rw [hcong k (by omega) hkd, zero_smul]
      · have hXk : X ^ k = 0 := by
          have hdecomp : k = (k - d) + d := (Nat.sub_add_cancel (by omega)).symm
          rw [hdecomp, pow_add, hXd, mul_zero]
        rw [hXk, zero_mul, smul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos D)) h
  rw [hsum_single] at hprod0
  exact hprod0

/-- First slot of `Y ^ k v` when `u 0 = -1`. -/
private lemma coupledY_pow_apply_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : E →L[ℂ] E) {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ) (τ : ℝ)
    (hu0 : u ⟨0, hD⟩ = -1) (k : ℕ) (v : PiLp 2 (fun _ : Fin D => E)) :
    ((coupledY t D u τ) ^ k) v ⟨0, hD⟩ = ((-1 : ℂ) ^ k) • (t ^ k) (v ⟨0, hD⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, coupledY_apply]
    simp only [lt_self_iff_false, ↓reduceDIte, add_zero, hu0, ih, map_smul]
    rw [smul_smul, pow_succ', neg_one_mul]
    change (-(-1 : ℂ) ^ k) • ((t * t ^ k) (v ⟨0, hD⟩)) = _
    rw [← pow_succ']

/-- Last slot invariance of `Y ^ k` when `u (D - 1) = 1`. -/
private lemma coupledY_pow_singleSlot_last {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : E →L[ℂ] E) {D : ℕ} (hD : 1 ≤ D) (u : Fin D → ℂ) (τ : ℝ)
    (hulast : u ⟨D - 1, by omega⟩ = 1) (k : ℕ) (b : E) :
    ((coupledY t D u τ) ^ k) (singleSlot D ⟨D - 1, by omega⟩ b) =
      singleSlot D ⟨D - 1, by omega⟩ ((t ^ k) b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    ext j
    simp only [coupledY_apply, singleSlot_apply]
    by_cases hj : j = ⟨D - 1, by omega⟩
    · subst hj
      simp only [↓reduceIte, hulast, one_smul]
      have hprev : (if h : 0 < D - 1 then (τ : ℂ) •
          (if (⟨D - 1 - 1, by omega⟩ : Fin D) = ⟨D - 1, by omega⟩ then (t ^ k) b else 0) else 0) = 0 := by
        split_ifs with h1 h2
        · have := congrArg Fin.val h2; dsimp at this; omega
        · simp
        · rfl
      rw [hprev, add_zero]
      change t ((t ^ k) b) = (t ^ (k + 1)) b
      rw [pow_succ', mul_apply_eq_comp]
    · simp only [hj, ↓reduceIte, map_zero, smul_zero, zero_add]
      split_ifs with h1 h2
      · exfalso
        have hv : j.1 - 1 = D - 1 := congrArg Fin.val h2
        omega
      · simp
      · rfl

/-- Norm estimates for `Y - Z` and `Y` where `Z = X * (P_plus - P_minus)` (Appendix A, Split). -/
private lemma coupledY_sub_Z_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : E →L[ℂ] E) {D : ℕ} (hD : 2 ≤ D) (u : Fin D → ℂ) {τ : ℝ}
    (hτ : 0 < τ) (ht_norm : ‖t‖ < 1) (hτ_le : τ ≤ 1 - ‖t‖)
    (hu0 : u ⟨0, by omega⟩ = -1) (hulast : u ⟨D - 1, by omega⟩ = 1)
    (hum : ∀ j : Fin D, 0 < j.1 → j.1 + 1 < D → ‖u j‖ ≤ τ) :
    let X := piBlockDiag t D
    let Y := coupledY t D u τ
    let P_minus := slotProj (E := E) D ⟨0, by omega⟩
    let P_plus := slotProj (E := E) D ⟨D - 1, by omega⟩
    let Z := X * (P_plus - P_minus)
    ‖Z‖ ≤ 1 ∧ ‖Y - Z‖ ≤ 2 * τ ∧ ‖Y‖ ≤ 2 := by
  intro X Y P_minus P_plus Z
  have hPdiff : ‖P_plus - P_minus‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    apply norm_le_of_sq_le zero_le_one
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, one_pow, one_mul]
    apply Finset.sum_le_sum
    intro j _
    change ‖(if j = ⟨D - 1, by omega⟩ then v j else 0) -
            (if j = ⟨0, by omega⟩ then v j else 0)‖ ^ 2 ≤ ‖v j‖ ^ 2
    have hDne : D - 1 ≠ 0 := by omega
    by_cases h1 : j = ⟨D - 1, by omega⟩
    · simp [h1, hDne]
    · by_cases h2 : j = ⟨0, by omega⟩
      · simp [h2, Ne.symm hDne]
      · simp [h1, h2]
  have hZ_norm : ‖Z‖ ≤ ‖t‖ := by
    calc ‖Z‖ = ‖X * (P_plus - P_minus)‖ := rfl
      _ ≤ ‖X‖ * ‖P_plus - P_minus‖ := norm_mul_le _ _
      _ ≤ ‖t‖ * 1 := mul_le_mul (norm_piBlockDiag_le t D) hPdiff (norm_nonneg _) (norm_nonneg _)
      _ = ‖t‖ := mul_one _
  have hZ_le1 : ‖Z‖ ≤ 1 := hZ_norm.trans (le_of_lt ht_norm)
  have hYZ_le : ‖Y - Z‖ ≤ 2 * τ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    let midPart : PiLp 2 (fun _ : Fin D => E) :=
      WithLp.toLp 2 (fun j : Fin D => if 0 < j.1 ∧ j.1 + 1 < D then u j • t (v j) else 0)
    let shiftPart : PiLp 2 (fun _ : Fin D => E) :=
      WithLp.toLp 2 (fun j : Fin D =>
        if h : 0 < j.1 then (τ : ℂ) • v ⟨j.1 - 1, by omega⟩ else 0)
    have hdecomp : (Y - Z) v = midPart + shiftPart := by
      ext j
      change (Y v) j - (Z v) j = midPart.ofLp j + shiftPart.ofLp j
      have hZj : (Z v) j = t ((if j = ⟨D - 1, by omega⟩ then v j else 0) -
          (if j = ⟨0, by omega⟩ then v j else 0)) := rfl
      rw [coupledY_apply, hZj]
      dsimp [midPart, shiftPart]
      by_cases hj0 : j.1 = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have h0ne : (0 : ℕ) ≠ D - 1 := by omega
        simp [hjeq, hu0, h0ne]
      · by_cases hjlast : j.1 = D - 1
        · have hjeq : j = ⟨D - 1, by omega⟩ := Fin.ext hjlast
          have hnotlt : ¬(D - 1 + 1 < D) := by omega
          have hpos : 0 < D - 1 := by omega
          have hne0 : D - 1 ≠ 0 := by omega
          simp [hjeq, hulast, hnotlt, hpos, hne0]
        · have hne0 : j ≠ ⟨0, by omega⟩ := by intro h; exact hj0 (congrArg Fin.val h)
          have hnelast : j ≠ ⟨D - 1, by omega⟩ := by intro h; exact hjlast (congrArg Fin.val h)
          have hmid : 0 < j.1 ∧ j.1 + 1 < D := ⟨by omega, by omega⟩
          simp [hne0, hnelast, hmid.1, hmid.2]
    rw [hdecomp]
    have hmid_norm : ‖midPart‖ ≤ τ * ‖v‖ := by
      apply norm_le_of_sq_le (le_of_lt hτ)
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      change ‖if 0 < j.1 ∧ j.1 + 1 < D then u j • t (v j) else 0‖ ^ 2 ≤ τ ^ 2 * ‖v j‖ ^ 2
      split_ifs with hmid
      · rw [← mul_pow]
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [norm_smul]
        calc ‖u j‖ * ‖t (v j)‖
            ≤ τ * (‖t‖ * ‖v j‖) :=
              mul_le_mul (hum j hmid.1 hmid.2) (t.le_opNorm _) (norm_nonneg _) (le_of_lt hτ)
          _ ≤ τ * (1 * ‖v j‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (le_of_lt ht_norm) (norm_nonneg _)) (le_of_lt hτ)
          _ = τ * ‖v j‖ := by ring
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    have hshift_norm : ‖shiftPart‖ ≤ τ * ‖v‖ := by
      apply norm_le_of_sq_le (le_of_lt hτ)
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      have hterm : ∀ j : Fin D,
          ‖shiftPart.ofLp j‖ ^ 2 =
          if h : 0 < j.1 then τ ^ 2 * ‖v ⟨j.1 - 1, by omega⟩‖ ^ 2 else 0 := by
        intro j
        change ‖if h : 0 < j.1 then (τ : ℂ) • v ⟨j.1 - 1, by omega⟩ else 0‖ ^ 2 = _
        split_ifs with h
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hτ), mul_pow]
        · simp
      simp_rw [hterm]
      calc ∑ j : Fin D, (if h : 0 < j.1 then τ ^ 2 * ‖v ⟨j.1 - 1, by omega⟩‖ ^ 2 else 0)
          = ∑ j ∈ Finset.univ.filter (fun j : Fin D => 0 < j.1),
              τ ^ 2 * ‖v ⟨j.1 - 1, by omega⟩‖ ^ 2 := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro j _
            split_ifs <;> rfl
        _ = ∑ j ∈ (Finset.univ.filter (fun j : Fin D => 0 < j.1)).image
              (fun j : Fin D => (⟨j.1 - 1, by omega⟩ : Fin D)),
              τ ^ 2 * ‖v j‖ ^ 2 := by
            symm
            refine Finset.sum_image (fun j₁ hj₁ j₂ hj₂ heq => ?_)
            have h1 : 0 < j₁.1 := (Finset.mem_filter.mp hj₁).2
            have h2 : 0 < j₂.1 := (Finset.mem_filter.mp hj₂).2
            have hv : j₁.1 - 1 = j₂.1 - 1 := congrArg Fin.val heq
            exact Fin.ext (by omega)
        _ ≤ ∑ j : Fin D, τ ^ 2 * ‖v j‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun j => by positivity)
    calc ‖midPart + shiftPart‖ ≤ ‖midPart‖ + ‖shiftPart‖ := norm_add_le _ _
      _ ≤ τ * ‖v‖ + τ * ‖v‖ := add_le_add hmid_norm hshift_norm
      _ = 2 * τ * ‖v‖ := by ring
  have hY_le2 : ‖Y‖ ≤ 2 := by
    have hτ1 : τ ≤ 1 := by linarith [norm_nonneg t]
    calc ‖Y‖ = ‖Z + (Y - Z)‖ := by rw [add_sub_cancel]
      _ ≤ ‖Z‖ + ‖Y - Z‖ := norm_add_le _ _
      _ ≤ ‖t‖ + 2 * τ := add_le_add hZ_norm hYZ_le
      _ ≤ 2 := by linarith
  exact ⟨hZ_le1, hYZ_le, hY_le2⟩

/-- The grid basis `g (i, j) = (X ^ i * Y ^ j) [a]_0` of `PiLp 2 (fun _ : Fin D => E)`. -/
private def coupledGridBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {t : E →L[ℂ] E} (ht : IsCyclicNilpotent t)
    {a : E} (ha : Submodule.span ℂ (Set.range (fun k : ℕ => (t ^ k) a)) = ⊤)
    {D : ℕ} (hD : 1 ≤ D) (u : Fin D → ℂ) {τ : ℝ} (hτ : 0 < τ)
    (hYD : (coupledY t D u τ) ^ D = 0) :
    Module.Basis (Fin (Module.finrank ℂ E) × Fin D) ℂ (PiLp 2 (fun _ : Fin D => E)) := by
  classical
  set d := Module.finrank ℂ E
  set X := piBlockDiag t D
  set Y := coupledY t D u τ
  have hXY : Commute X Y := commute_piBlockDiag_coupledY t D u τ
  have htd : t ^ d = 0 := ht.pow_finrank_eq_zero
  have hXd : X ^ d = 0 := by dsimp [X]; rw [piBlockDiag_pow, htd, piBlockDiag_zero]
  let a₀ : PiLp 2 (fun _ : Fin D => E) := singleSlot D ⟨0, by omega⟩ a
  let g : Fin d × Fin D → PiLp 2 (fun _ : Fin D => E) := fun p => ((X ^ p.1.1) * (Y ^ p.2.1)) a₀
  let S : Submodule ℂ (PiLp 2 (fun _ : Fin D => E)) := Submodule.span ℂ (Set.range g)
  have hSX : ∀ v ∈ S, X v ∈ S := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      change X (((X ^ i.1) * (Y ^ j.1)) a₀) ∈ S
      have heq : X (((X ^ i.1) * (Y ^ j.1)) a₀) = ((X ^ (i.1 + 1)) * (Y ^ j.1)) a₀ := by
        rw [← mul_apply_eq_comp, ← mul_assoc, ← pow_succ']
      rw [heq]
      by_cases hi : i.1 + 1 < d
      · exact Submodule.subset_span ⟨(⟨i.1 + 1, hi⟩, j), rfl⟩
      · have hi_eq : i.1 + 1 = d := by omega
        rw [hi_eq, hXd, zero_mul, zero_apply]
        exact S.zero_mem
    · rw [map_zero]; exact S.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact S.add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact S.smul_mem c hx
  have hSY : ∀ v ∈ S, Y v ∈ S := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      change Y (((X ^ i.1) * (Y ^ j.1)) a₀) ∈ S
      have heq : Y (((X ^ i.1) * (Y ^ j.1)) a₀) = ((X ^ i.1) * (Y ^ (j.1 + 1))) a₀ := by
        rw [← mul_apply_eq_comp, ← mul_assoc, (hXY.pow_left i.1).symm.eq, mul_assoc, ← pow_succ']
      rw [heq]
      by_cases hj : j.1 + 1 < D
      · exact Submodule.subset_span ⟨(i, ⟨j.1 + 1, hj⟩), rfl⟩
      · have hj_eq : j.1 + 1 = D := by omega
        rw [hj_eq, hYD, mul_zero, zero_apply]
        exact S.zero_mem
    · rw [map_zero]; exact S.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact S.add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact S.smul_mem c hx
  have hslot0 : ∀ b : E, singleSlot D ⟨0, by omega⟩ b ∈ S := by
    intro b
    have hb_mem : b ∈ Submodule.span ℂ (Set.range (fun k : ℕ => (t ^ k) a)) := by
      rw [ha]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb_mem
    · rintro _ ⟨k, rfl⟩
      by_cases hk : k < d
      · have heq : singleSlot D ⟨0, by omega⟩ ((t ^ k) a) = g (⟨k, hk⟩, ⟨0, by omega⟩) := by
          ext j
          dsimp [g, a₀, X]
          rw [pow_zero, mul_one, piBlockDiag_pow, piBlockDiag_apply]
          simp only [singleSlot_apply]
          split_ifs <;> simp
        rw [heq]
        exact Submodule.subset_span ⟨(⟨k, hk⟩, ⟨0, by omega⟩), rfl⟩
      · have htk : t ^ k = 0 := by
          have hdecomp : k = (k - d) + d := (Nat.sub_add_cancel (by omega)).symm
          rw [hdecomp, pow_add, htd, mul_zero]
        change singleSlot D ⟨0, by omega⟩ ((t ^ k) a) ∈ S
        rw [htk, zero_apply, singleSlot_zero]
        exact S.zero_mem
    · rw [singleSlot_zero]; exact S.zero_mem
    · intro x y _ _ hx hy; rw [singleSlot_add]; exact S.add_mem hx hy
    · intro c x _ hx; rw [singleSlot_smul]; exact S.smul_mem c hx
  have hslot : ∀ (k : ℕ) (hk : k < D) (b : E), singleSlot D ⟨k, hk⟩ b ∈ S := by
    intro k
    induction k with
    | zero => intro _ b; exact hslot0 b
    | succ k ih =>
      intro hk b
      have hmem_k : singleSlot D ⟨k, by omega⟩ b ∈ S := ih (by omega) b
      have hstep : (Y - u ⟨k, by omega⟩ • X) (singleSlot D ⟨k, by omega⟩ b) =
          (τ : ℂ) • singleSlot D ⟨k + 1, hk⟩ b := by
        ext j
        change (Y (singleSlot D ⟨k, by omega⟩ b)) j -
            u ⟨k, by omega⟩ • (X (singleSlot D ⟨k, by omega⟩ b)) j =
            (τ : ℂ) • singleSlot D ⟨k + 1, hk⟩ b j
        simp only [Y, X, coupledY_apply, piBlockDiag_apply, singleSlot_apply]
        by_cases hjk : j = ⟨k, by omega⟩
        · subst hjk
          have hne : (⟨k, by omega⟩ : Fin D) ≠ ⟨k + 1, hk⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne, ↓reduceIte, smul_zero]
          have hprev : (if h : 0 < k then (τ : ℂ) •
              (if (⟨k - 1, by omega⟩ : Fin D) = ⟨k, by omega⟩ then b else 0) else 0) = 0 := by
            split_ifs with h1 h2
            · have := congrArg Fin.val h2; dsimp at this; omega
            · simp
            · rfl
          rw [hprev, add_zero, sub_self]
        · simp only [hjk, ↓reduceIte, map_zero, smul_zero, zero_add, sub_zero]
          by_cases hjk1 : j = ⟨k + 1, hk⟩
          · subst hjk1
            have hpos : 0 < k + 1 := Nat.succ_pos k
            simp [hpos]
          · simp only [hjk1, ↓reduceIte, smul_zero]
            split_ifs with h1 h2
            · exfalso
              apply hjk1
              apply Fin.ext
              have hv : j.1 - 1 = k := congrArg Fin.val h2
              dsimp; omega
            · simp
            · rfl
      have hmem_step : (Y - u ⟨k, by omega⟩ • X) (singleSlot D ⟨k, by omega⟩ b) ∈ S := by
        change Y (singleSlot D ⟨k, by omega⟩ b) -
            u ⟨k, by omega⟩ • X (singleSlot D ⟨k, by omega⟩ b) ∈ S
        exact S.sub_mem (hSY _ hmem_k) (S.smul_mem _ (hSX _ hmem_k))
      rw [hstep] at hmem_step
      have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)
      have hinv := S.smul_mem (τ : ℂ)⁻¹ hmem_step
      rwa [smul_smul, inv_mul_cancel₀ hτ_ne, one_smul] at hinv
  have hspan_top : S = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [← sum_singleSlot D v]
    exact S.sum_mem (fun k _ => hslot k.1 k.2 (v k))
  have hli : LinearIndependent ℂ g := by
    let f : (Fin d × Fin D →₀ ℂ) →ₗ[ℂ] PiLp 2 (fun _ : Fin D => E) :=
      Finsupp.linearCombination ℂ g
    have hfinrank : Module.finrank ℂ (Fin d × Fin D →₀ ℂ) =
        Module.finrank ℂ (PiLp 2 (fun _ : Fin D => E)) := by
      have heq_fin := LinearEquiv.finrank_eq (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin d × Fin D))
      rw [heq_fin, Module.finrank_pi, finrank_piLp_fin D]
      simp [d]
    have hsurj : Function.Surjective f := by
      rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
      exact hspan_top
    have hinj : Function.Injective f :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mpr hsurj
    exact hinj
  exact Module.Basis.mk hli (le_of_eq hspan_top.symm)

@[simp]
private lemma coupledGridBasis_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {t : E →L[ℂ] E} (ht : IsCyclicNilpotent t)
    {a : E} (ha : Submodule.span ℂ (Set.range (fun k : ℕ => (t ^ k) a)) = ⊤)
    {D : ℕ} (hD : 1 ≤ D) (u : Fin D → ℂ) {τ : ℝ} (hτ : 0 < τ)
    (hYD : (coupledY t D u τ) ^ D = 0)
    (p : Fin (Module.finrank ℂ E) × Fin D) :
    coupledGridBasis ht ha hD u hτ hYD p =
      (((piBlockDiag t D) ^ p.1.1) * ((coupledY t D u τ) ^ p.2.1))
        (singleSlot D ⟨0, by omega⟩ a) := by
  classical
  simp [coupledGridBasis]

/-- Reach property for the coupled cyclic nilpotent `B` (Appendix A, Reach). -/
private lemma coupled_reach {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E]
    {t : E →L[ℂ] E} (ht : IsCyclicNilpotent t)
    {D : ℕ} (hD : 2 * Module.finrank ℂ E + 1 ≤ D)
    {u : Fin D → ℂ} {τ : ℝ}
    (hu0 : u ⟨0, by omega⟩ = -1) (hulast : u ⟨D - 1, by omega⟩ = 1)
    {B : PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E)}
    (hB : IsCyclicNilpotent B) {ε : ℂ} (_hε : ε ≠ 0)
    (hBd : B ^ (Module.finrank ℂ E) = ε • coupledY t D u τ) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ v w : PiLp 2 (fun _ : Fin D => E),
        ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
        (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • v ⟨0, by omega⟩‖ →
        (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • w ⟨D - 1, by omega⟩‖ →
        ∃ U ∈ nilpBall B, μ ≤ (inner ℂ (U v) w).re := by
  classical
  set d := Module.finrank ℂ E
  have hd_pos : 0 < d := Module.finrank_pos
  set N := Module.finrank ℂ (PiLp 2 (fun _ : Fin D => E))
  have hN_eq : N = d * D := finrank_piLp_fin D
  have hBN : B ^ N = 0 := hB.pow_finrank_eq_zero
  have htd : t ^ d = 0 := ht.pow_finrank_eq_zero
  have hBd2 : B ^ (d * d) = (ε ^ d) • (coupledY t D u τ) ^ d := by
    rw [pow_mul, hBd, smul_pow]
  have hfirst_zero : ∀ x : PiLp 2 (fun _ : Fin D => E),
      ((B ^ (d * d)) x) ⟨0, by omega⟩ = 0 := by
    intro x
    rw [hBd2, smul_apply, PiLp.smul_apply,
      coupledY_pow_apply_zero t (by omega) u τ hu0 d x, htd,
      zero_apply, smul_zero, smul_zero]
  have hlast_ker : ∀ b : E,
      (B ^ (d * d)) (singleSlot D ⟨D - 1, by omega⟩ b) = 0 := by
    intro b
    rw [hBd2, smul_apply,
      coupledY_pow_singleSlot_last t (by omega) u τ hulast d b, htd,
      zero_apply, singleSlot_zero, smul_zero]
  rcases hB.2 with ⟨a₀, ha₀⟩
  let b := hB.cyclicBasis ha₀
  have hN_ineq : d * d + 1 ≤ N - d * d := by
    rw [hN_eq]
    have h1 : d * (2 * d + 1) ≤ d * D := Nat.mul_le_mul_left d hD
    have h2 : d * d + (d * d + 1) ≤ d * D := by nlinarith
    omega
  have hd2_lt_N : d * d < N := by omega
  -- Pointwise Reach: for any v with v 0 ≠ 0 and w with w (D-1) ≠ 0, some U ∈ nilpBall B has Re⟨Uv, w⟩ > 0
  have hpointwise : ∀ v w : PiLp 2 (fun _ : Fin D => E),
      v ⟨0, by omega⟩ ≠ 0 → w ⟨D - 1, by omega⟩ ≠ 0 →
      ∃ U ∈ nilpBall B, 0 < (inner ℂ (U v) w).re := by
    intro v w hv0 hwlast
    have hv_sum : v = ∑ m : Fin N, b.repr v m • (B ^ m.1) a₀ := by
      conv_lhs => rw [← b.sum_repr v]
      apply Finset.sum_congr rfl
      intro m _
      rw [IsCyclicNilpotent.cyclicBasis_apply]
    have hex_small : ∃ k : ℕ, ∃ hk : k < d * d, b.repr v ⟨k, lt_trans hk hd2_lt_N⟩ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hv_in_ran : v = (B ^ (d * d)) (∑ m : Fin N,
          if h : d * d ≤ m.1 then b.repr v m • (B ^ (m.1 - d * d)) a₀ else 0) := by
        conv_lhs => rw [hv_sum]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm : d * d ≤ m.1
        · simp only [hm, ↓reduceDIte, map_smul]
          change b.repr v m • (B ^ m.1) a₀ = b.repr v m • ((B ^ (d * d) * B ^ (m.1 - d * d)) a₀)
          rw [← pow_add, Nat.add_sub_cancel' hm]
        · have hm_lt : m.1 < d * d := by omega
          have h0 : b.repr v m = 0 := hall m.1 hm_lt
          simp only [hm, ↓reduceDIte, h0, zero_smul, map_zero]
      have h0 : v ⟨0, by omega⟩ = 0 := by
        rw [hv_in_ran]; exact hfirst_zero _
      exact hv0 h0
    let k := Nat.find hex_small
    obtain ⟨hk_lt, hk_ne⟩ := Nat.find_spec hex_small
    have hk_min : ∀ j < k, ∀ hj : j < N, b.repr v ⟨j, hj⟩ = 0 := by
      intro j hj hjN
      by_contra hnz
      exact Nat.find_min hex_small hj ⟨lt_trans hj hk_lt, hnz⟩
    let p : Polynomial ℂ :=
      ∑ r : Fin (N - k), Polynomial.monomial r.1 (b.repr v ⟨k + r.1, by omega⟩)
    have hp0 : p.coeff 0 ≠ 0 := by
      dsimp [p]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (N - k))]
      · simp only [Finsupp.single_eq_same, add_zero]
        exact hk_ne
      · intro r _ hr0
        have hr_ne : r.1 ≠ 0 := fun h => hr0 (Fin.ext h)
        simp [hr_ne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hv_poly : v = (B ^ k * Polynomial.aeval B p) a₀ := by
      conv_lhs => rw [hv_sum]
      dsimp [p]
      rw [map_sum, Finset.mul_sum, sum_apply]
      have hterm_p : ∀ r : Fin (N - k),
          (B ^ k * (Polynomial.aeval B) (Polynomial.monomial r.1 (b.repr v ⟨k + r.1, by omega⟩))) a₀ =
          b.repr v ⟨k + r.1, by omega⟩ • (B ^ (k + r.1)) a₀ := by
        intro r
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          mul_smul_comm, ← pow_add, smul_apply]
      simp_rw [hterm_p]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin N => k ≤ m.1)]
      have hsmall0 : (∑ m ∈ Finset.univ.filter (fun m : Fin N => ¬k ≤ m.1),
          b.repr v m • (B ^ m.1) a₀) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have hlt : m.1 < k := by have := (Finset.mem_filter.mp hm).2; omega
        rw [hk_min m.1 hlt m.2, zero_smul]
      rw [hsmall0, add_zero]
      refine Finset.sum_bij (fun (r : Fin (N - k)) _ => (⟨k + r.1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro r _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro r₁ _ r₂ _ heq
        have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
      · intro m hm
        have hge : k ≤ m.1 := (Finset.mem_filter.mp hm).2
        refine ⟨⟨m.1 - k, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp; omega
      · intro r _; rfl
    obtain ⟨q, hqp⟩ := exists_poly_inv_of_nilpotent hBN hp0
    -- Express w_end = singleSlot (D-1) (w (D-1)) as B^(N - d^2) * aeval B r_w applied to a₀
    let w_end : PiLp 2 (fun _ : Fin D => E) := singleSlot D ⟨D - 1, by omega⟩ (w ⟨D - 1, by omega⟩)
    have hwend_ker : (B ^ (d * d)) w_end = 0 := hlast_ker (w ⟨D - 1, by omega⟩)
    have hwend_sum : w_end = ∑ m : Fin N, b.repr w_end m • (B ^ m.1) a₀ := by
      conv_lhs => rw [← b.sum_repr w_end]
      apply Finset.sum_congr rfl
      intro m _
      rw [IsCyclicNilpotent.cyclicBasis_apply]
    have hwend_low : ∀ m : Fin N, m.1 < N - d * d → b.repr w_end m = 0 := by
      intro m hm
      have h0 : (B ^ (d * d)) w_end = 0 := hwend_ker
      rw [hwend_sum, map_sum] at h0
      have hterm_w : ∀ i : Fin N,
          (B ^ (d * d)) (b.repr w_end i • (B ^ i.1) a₀) =
          if hi : i.1 + d * d < N then b.repr w_end i • b ⟨i.1 + d * d, hi⟩ else 0 := by
        intro i
        rw [map_smul]
        change b.repr w_end i • ((B ^ (d * d) * B ^ i.1) a₀) = _
        rw [← pow_add, add_comm (d * d) i.1]
        by_cases hi : i.1 + d * d < N
        · simp only [hi, ↓reduceDIte]
          dsimp [b]
          rw [IsCyclicNilpotent.cyclicBasis_apply]
        · have hge : N ≤ i.1 + d * d := by omega
          have hpow0 : B ^ (i.1 + d * d) = 0 := by
            have hdecomp : i.1 + d * d = (i.1 + d * d - N) + N := (Nat.sub_add_cancel hge).symm
            rw [hdecomp, pow_add, hBN, mul_zero]
          simp [hi, hpow0]
      simp_rw [hterm_w] at h0
      have hrepr0 : b.repr (∑ i : Fin N,
          if hi : i.1 + d * d < N then b.repr w_end i • b ⟨i.1 + d * d, hi⟩ else 0)
          ⟨m.1 + d * d, by omega⟩ = 0 := by
        rw [h0, map_zero, Finsupp.zero_apply]
      have hrepr_sum : b.repr (∑ i : Fin N,
          if hi : i.1 + d * d < N then b.repr w_end i • b ⟨i.1 + d * d, hi⟩ else 0)
          ⟨m.1 + d * d, by omega⟩ =
          ∑ i : Fin N, (b.repr (if hi : i.1 + d * d < N then
            b.repr w_end i • b ⟨i.1 + d * d, hi⟩ else 0)) ⟨m.1 + d * d, by omega⟩ :=
        map_sum ((Finsupp.lapply (⟨m.1 + d * d, by omega⟩ : Fin N)).comp b.repr.toLinearMap) _ _
      rw [hrepr_sum] at hrepr0
      have hterm_r : ∀ i : Fin N,
          (b.repr (if hi : i.1 + d * d < N then
            b.repr w_end i • b ⟨i.1 + d * d, hi⟩ else 0)) ⟨m.1 + d * d, by omega⟩ =
          if i = m then b.repr w_end m else 0 := by
        intro i
        by_cases hi : i.1 + d * d < N
        · simp only [hi, ↓reduceDIte, map_smul, Finsupp.smul_apply, b.repr_self,
            Finsupp.single_apply]
          by_cases him : i = m
          · subst him; simp
          · have hne : (⟨i.1 + d * d, hi⟩ : Fin N) ≠ ⟨m.1 + d * d, by omega⟩ := by
              intro h; apply him; apply Fin.ext
              have := congrArg Fin.val h; dsimp at this; omega
            simp [him, hne]
        · have him : i ≠ m := by intro h; subst h; omega
          simp [hi, him]
      simp_rw [hterm_r] at hrepr0
      simpa using hrepr0
    let r_w : Polynomial ℂ :=
      ∑ j : Fin (d * d),
        Polynomial.monomial j.1 (b.repr w_end ⟨N - d * d + j.1, by omega⟩)
    have hwend_poly : w_end = (B ^ (N - d * d) * Polynomial.aeval B r_w) a₀ := by
      conv_lhs => rw [hwend_sum]
      dsimp [r_w]
      rw [map_sum, Finset.mul_sum, sum_apply]
      have hterm_rw : ∀ j : Fin (d * d),
          (B ^ (N - d * d) * (Polynomial.aeval B)
            (Polynomial.monomial j.1 (b.repr w_end ⟨N - d * d + j.1, by omega⟩))) a₀ =
          b.repr w_end ⟨N - d * d + j.1, by omega⟩ • (B ^ (N - d * d + j.1)) a₀ := by
        intro j
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          mul_smul_comm, ← pow_add, smul_apply]
      simp_rw [hterm_rw]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin N => N - d * d ≤ m.1)]
      have hlow0 : (∑ m ∈ Finset.univ.filter (fun m : Fin N => ¬N - d * d ≤ m.1),
          b.repr w_end m • (B ^ m.1) a₀) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have hlt : m.1 < N - d * d := by have := (Finset.mem_filter.mp hm).2; omega
        rw [hwend_low m hlt, zero_smul]
      rw [hlow0, add_zero]
      refine Finset.sum_bij (fun (j : Fin (d * d)) _ => (⟨N - d * d + j.1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro j _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro j₁ _ j₂ _ heq
        have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
      · intro m hm
        have hge : N - d * d ≤ m.1 := (Finset.mem_filter.mp hm).2
        refine ⟨⟨m.1 - (N - d * d), by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp; omega
      · intro j _; rfl
    have hk2_le : k + 2 ≤ N - d * d := by omega
    let s_w : Polynomial ℂ := Polynomial.X ^ (N - d * d - (k + 2)) * r_w * q
    let T₀ : PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E) :=
      B ^ 2 * Polynomial.aeval B s_w
    have hT₀v : T₀ v = w_end := by
      rw [hv_poly, hwend_poly]
      dsimp [T₀, s_w]
      rw [← mul_apply_eq_comp]
      have hcomm1 : Commute (Polynomial.aeval B r_w) (B ^ k) := by
        have h := (Commute.all r_w (Polynomial.X ^ k)).map (Polynomial.aeval B)
        simpa [map_pow, Polynomial.aeval_X] using h
      have hcomm2 : Commute (Polynomial.aeval B q) (B ^ k) := by
        have h := (Commute.all q (Polynomial.X ^ k)).map (Polynomial.aeval B)
        simpa [map_pow, Polynomial.aeval_X] using h
      have hprod : B ^ 2 * Polynomial.aeval B (Polynomial.X ^ (N - d * d - (k + 2)) * r_w * q) *
          (B ^ k * Polynomial.aeval B p) = B ^ (N - d * d) * Polynomial.aeval B r_w := by
        simp only [map_mul, map_pow, Polynomial.aeval_X]
        calc B ^ 2 * (B ^ (N - d * d - (k + 2)) * Polynomial.aeval B r_w * Polynomial.aeval B q) *
              (B ^ k * Polynomial.aeval B p)
            = B ^ 2 * B ^ (N - d * d - (k + 2)) * Polynomial.aeval B r_w *
              (Polynomial.aeval B q * B ^ k) * Polynomial.aeval B p := by noncomm_ring
          _ = B ^ 2 * B ^ (N - d * d - (k + 2)) * Polynomial.aeval B r_w *
              (B ^ k * Polynomial.aeval B q) * Polynomial.aeval B p := by rw [hcomm2.eq]
          _ = B ^ 2 * B ^ (N - d * d - (k + 2)) * (Polynomial.aeval B r_w * B ^ k) *
              (Polynomial.aeval B q * Polynomial.aeval B p) := by noncomm_ring
          _ = B ^ 2 * B ^ (N - d * d - (k + 2)) * (B ^ k * Polynomial.aeval B r_w) * 1 := by
              rw [hcomm1.eq, hqp]
          _ = (B ^ 2 * B ^ (N - d * d - (k + 2)) * B ^ k) * Polynomial.aeval B r_w := by
              noncomm_ring
          _ = B ^ (N - d * d) * Polynomial.aeval B r_w := by
              rw [← pow_add, ← pow_add]
              congr 2; omega
      rw [hprod]
    have hinner_T₀ : (inner ℂ (T₀ v) w).re = ‖w ⟨D - 1, by omega⟩‖ ^ 2 := by
      rw [hT₀v, PiLp.inner_apply]
      have hterm_in : ∀ j : Fin D,
          inner ℂ (w_end.ofLp j) (w.ofLp j) =
          if j = ⟨D - 1, by omega⟩ then inner ℂ (w ⟨D - 1, by omega⟩) (w ⟨D - 1, by omega⟩) else 0 := by
        intro j
        change inner ℂ (if j = ⟨D - 1, by omega⟩ then w ⟨D - 1, by omega⟩ else 0) (w j) = _
        split_ifs with h
        · subst h; rfl
        · simp
      simp_rw [hterm_in]
      rw [Finset.sum_ite_eq' Finset.univ (⟨D - 1, by omega⟩ : Fin D)]
      simp only [Finset.mem_univ, ↓reduceIte, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hT₀_ne : T₀ ≠ 0 := by
      intro h0
      rw [h0, zero_apply] at hT₀v
      have hlast0 : w_end ⟨D - 1, by omega⟩ = 0 := by rw [← hT₀v]; rfl
      simp [w_end] at hlast0
      exact hwlast hlast0
    have hT₀_pos : 0 < ‖T₀‖ := norm_pos_iff.mpr hT₀_ne
    let c : ℂ := ((‖T₀‖⁻¹ : ℝ) : ℂ)
    have hc_norm : ‖c‖ = ‖T₀‖⁻¹ := by
      dsimp [c]
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hT₀_pos))]
    let U := c • T₀
    have hU_mem : U ∈ nilpBall B := by
      refine ⟨⟨Polynomial.C c * s_w, ?_⟩, ?_⟩
      · change c • (B ^ 2 * Polynomial.aeval B s_w) = B ^ 2 * Polynomial.aeval B (Polynomial.C c * s_w)
        conv_rhs =>
          rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            mul_smul_comm]
      · change ‖c • T₀‖ ≤ 1
        rw [norm_smul, hc_norm, inv_mul_cancel₀ (ne_of_gt hT₀_pos)]
    refine ⟨U, hU_mem, ?_⟩
    have hinner_U : (inner ℂ (U v) w).re = ‖T₀‖⁻¹ * ‖w ⟨D - 1, by omega⟩‖ ^ 2 := by
      change (inner ℂ ((c • T₀) v) w).re = _
      rw [smul_apply, inner_smul_left]
      dsimp [c]
      simp only [Complex.conj_ofReal, Complex.re_ofReal_mul, hinner_T₀]
    rw [hinner_U]
    have hw_pos : 0 < ‖w ⟨D - 1, by omega⟩‖ := norm_pos_iff.mpr hwlast
    positivity
  -- Compactness of the Reach test set K ⊆ E^D × E^D
  let K : Set (PiLp 2 (fun _ : Fin D => E) × PiLp 2 (fun _ : Fin D => E)) :=
    {p | ‖p.1‖ ≤ 2 ∧ ‖p.2‖ ≤ 2 ∧
      (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • p.1 ⟨0, by omega⟩‖ ∧
      (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • p.2 ⟨D - 1, by omega⟩‖}
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Metric.closedBall (0 : PiLp 2 (fun _ : Fin D => E)) 2 ×ˢ
        Metric.closedBall (0 : PiLp 2 (fun _ : Fin D => E)) 2) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hsub : K ⊆ Metric.closedBall (0 : PiLp 2 (fun _ : Fin D => E)) 2 ×ˢ
        Metric.closedBall (0 : PiLp 2 (fun _ : Fin D => E)) 2 := by
      rintro ⟨v, w⟩ ⟨hv, hw, _, _⟩
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hv,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hw⟩
    have hclosed : IsClosed K := by
      have hc1 : Continuous (fun p : PiLp 2 (fun _ : Fin D => E) × PiLp 2 (fun _ : Fin D => E) =>
          ‖p.1‖) := continuous_norm.comp continuous_fst
      have hc2 : Continuous (fun p : PiLp 2 (fun _ : Fin D => E) × PiLp 2 (fun _ : Fin D => E) =>
          ‖p.2‖) := continuous_norm.comp continuous_snd
      have hc3 : Continuous (fun p : PiLp 2 (fun _ : Fin D => E) × PiLp 2 (fun _ : Fin D => E) =>
          ‖(Real.sqrt 2 : ℂ) • p.1 ⟨0, by omega⟩‖) :=
        continuous_norm.comp
          (continuous_const.smul
            ((PiLp.continuous_apply 2 (fun _ : Fin D => E) ⟨0, by omega⟩).comp continuous_fst))
      have hc4 : Continuous (fun p : PiLp 2 (fun _ : Fin D => E) × PiLp 2 (fun _ : Fin D => E) =>
          ‖(Real.sqrt 2 : ℂ) • p.2 ⟨D - 1, by omega⟩‖) :=
        continuous_norm.comp
          (continuous_const.smul
            ((PiLp.continuous_apply 2 (fun _ : Fin D => E) ⟨D - 1, by omega⟩).comp continuous_snd))
      have hK_eq : K =
          {p | ‖p.1‖ ≤ 2} ∩ {p | ‖p.2‖ ≤ 2} ∩
          {p | (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • p.1 ⟨0, by omega⟩‖} ∩
          {p | (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • p.2 ⟨D - 1, by omega⟩‖} := by
        ext p; simp [K, and_assoc]
      rw [hK_eq]
      exact (((isClosed_le hc1 continuous_const).inter (isClosed_le hc2 continuous_const)).inter
        (isClosed_le continuous_const hc3)).inter (isClosed_le continuous_const hc4)
    exact hbox.of_isClosed_subset hclosed hsub
  -- Open cover indexed by pairs (U, δ) with U ∈ nilpBall B and 0 < δ
  let I := {x : (PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E)) × ℝ //
    x.1 ∈ nilpBall B ∧ 0 < x.2}
  let O : I → Set (PiLp 2 (fun _ : Fin D => E) × PiLp 2 (fun _ : Fin D => E)) :=
    fun idx => {p | idx.1.2 < (inner ℂ (idx.1.1 p.1) p.2).re}
  have hO_open : ∀ idx : I, IsOpen (O idx) := by
    intro idx
    have hcont : Continuous (fun p : PiLp 2 (fun _ : Fin D => E) × PiLp 2 (fun _ : Fin D => E) =>
        (inner ℂ (idx.1.1 p.1) p.2).re) :=
      Complex.continuous_re.comp
        ((idx.1.1.continuous.comp continuous_fst).inner continuous_snd)
    exact isOpen_lt continuous_const hcont
  have hK_cover : K ⊆ ⋃ idx : I, O idx := by
    rintro ⟨v, w⟩ ⟨_, _, hv0_ge, hwlast_ge⟩
    have hv0_ne : v ⟨0, by omega⟩ ≠ 0 := by
      intro h0; rw [h0, smul_zero, norm_zero] at hv0_ge; norm_num at hv0_ge
    have hwlast_ne : w ⟨D - 1, by omega⟩ ≠ 0 := by
      intro h0; rw [h0, smul_zero, norm_zero] at hwlast_ge; norm_num at hwlast_ge
    obtain ⟨U, hU_mem, hU_pos⟩ := hpointwise v w hv0_ne hwlast_ne
    refine Set.mem_iUnion.mpr
      ⟨(⟨(U, (inner ℂ (U v) w).re / 2), hU_mem, half_pos hU_pos⟩ : I), ?_⟩
    change (inner ℂ (U v) w).re / 2 < (inner ℂ (U v) w).re
    linarith
  obtain ⟨F, hKF⟩ := hK_compact.elim_finite_subcover O hO_open hK_cover
  have hex_μ : ∃ μ : ℝ, 0 < μ ∧ ∀ idx ∈ F, μ ≤ idx.1.2 := by
    clear hKF
    induction F using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert a s _ ih =>
      obtain ⟨μ₀, hμ₀_pos, hμ₀_le⟩ := ih
      refine ⟨min a.1.2 μ₀, lt_min a.2.2 hμ₀_pos, ?_⟩
      intro idx hidx
      rcases Finset.mem_insert.mp hidx with rfl | hidx'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hμ₀_le idx hidx')
  obtain ⟨μ, hμ_pos, hμ_le⟩ := hex_μ
  refine ⟨μ, hμ_pos, ?_⟩
  intro v w hv hw hv0 hwlast
  have hmem : (v, w) ∈ ⋃ idx ∈ F, O idx := hKF ⟨hv, hw, hv0, hwlast⟩
  rw [Set.mem_iUnion₂] at hmem
  rcases hmem with ⟨idx, hidxF, hlt⟩
  exact ⟨idx.1.1, idx.2.1, le_of_lt (lt_of_le_of_lt (hμ_le idx hidxF) hlt)⟩

/-- Polynomial and norm estimates for `W_± = (1/2)(Y² ± BY)` in the Split step. -/
private lemma coupled_W_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E]
    {t : E →L[ℂ] E} (hnorm : ‖t‖ < 1)
    {D : ℕ} (hD2 : 2 ≤ D) {u : Fin D → ℂ} {τ : ℝ}
    (hτ : 0 < τ) (hτ_le : τ ≤ 1 - ‖t‖)
    (hu0 : u ⟨0, by omega⟩ = -1) (hulast : u ⟨D - 1, by omega⟩ = 1)
    (hum : ∀ j : Fin D, 0 < j.1 → j.1 + 1 < D → ‖u j‖ ≤ τ)
    {B : PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E)}
    (hB_norm : ‖B‖ ≤ 1) (hBX_norm : ‖B - piBlockDiag t D‖ ≤ τ)
    {ε : ℂ} (hε_ne : ε ≠ 0)
    (hBd : B ^ (Module.finrank ℂ E) = ε • coupledY t D u τ) :
    let X := piBlockDiag t D
    let Y := coupledY t D u τ
    let P_minus := slotProj (E := E) D ⟨0, by omega⟩
    let P_plus := slotProj (E := E) D ⟨D - 1, by omega⟩
    let W_plus := (2⁻¹ : ℂ) • (Y ^ 2 + B * Y)
    let W_minus := (2⁻¹ : ℂ) • (Y ^ 2 - B * Y)
    ‖W_plus - X ^ 2 * P_plus‖ ≤ 9 / 2 * τ ∧
    ‖W_minus - X ^ 2 * P_minus‖ ≤ 9 / 2 * τ ∧
    (∃ q_plus : Polynomial ℂ, W_plus = B ^ 2 * Polynomial.aeval B q_plus) ∧
    (∃ q_minus : Polynomial ℂ, W_minus = B ^ 2 * Polynomial.aeval B q_minus) := by
  set d := Module.finrank ℂ E
  have hd_pos : 0 < d := Module.finrank_pos
  intro X Y P_minus P_plus W_plus W_minus
  let Z := X * (P_plus - P_minus)
  obtain ⟨hZ_le1, hYZ_le, hY_le2⟩ :=
    coupledY_sub_Z_norm_le t hD2 u hτ hnorm hτ_le hu0 hulast hum
  have hP0_ne_last : (⟨0, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hX_Pminus : Commute X P_minus := by
    ext v j; simp only [mul_apply_eq_comp, X, P_minus, piBlockDiag_apply, slotProj_apply]
    split_ifs <;> simp
  have hX_Pplus : Commute X P_plus := by
    ext v j; simp only [mul_apply_eq_comp, X, P_plus, piBlockDiag_apply, slotProj_apply]
    split_ifs <;> simp
  have hPminus_sq : P_minus * P_minus = P_minus := by
    ext v j; simp only [mul_apply_eq_comp, P_minus, slotProj_apply]; split_ifs <;> rfl
  have hPplus_sq : P_plus * P_plus = P_plus := by
    ext v j; simp only [mul_apply_eq_comp, P_plus, slotProj_apply]; split_ifs <;> rfl
  have hPmp : P_minus * P_plus = 0 := by
    ext v j; simp only [mul_apply_eq_comp, P_minus, P_plus, slotProj_apply,
      zero_apply, PiLp.zero_apply]
    split_ifs with h1 h2
    · exfalso; exact hP0_ne_last (h1.symm.trans h2)
    · rfl
    · rfl
  have hPpm : P_plus * P_minus = 0 := by
    ext v j; simp only [mul_apply_eq_comp, P_minus, P_plus, slotProj_apply,
      zero_apply, PiLp.zero_apply]
    split_ifs with h1 h2
    · exfalso; exact hP0_ne_last (h2.symm.trans h1)
    · rfl
    · rfl
  have hZ2_add : Z ^ 2 + X * Z = (2 : ℂ) • (X ^ 2 * P_plus) := by
    dsimp [Z]
    rw [sq, mul_assoc, ← mul_assoc (P_plus - P_minus) X, (hX_Pplus.sub_right hX_Pminus).symm.eq]
    calc X * (X * (P_plus - P_minus) * (P_plus - P_minus)) + X * (X * (P_plus - P_minus))
        = X ^ 2 * ((P_plus - P_minus) * (P_plus - P_minus) + (P_plus - P_minus)) := by
          rw [sq]; noncomm_ring
      _ = X ^ 2 * (P_plus * P_plus - P_plus * P_minus - P_minus * P_plus + P_minus * P_minus +
          (P_plus - P_minus)) := by noncomm_ring
      _ = X ^ 2 * (P_plus + P_plus) := by
          rw [hPplus_sq, hPminus_sq, hPpm, hPmp]; abel_nf
      _ = (2 : ℂ) • (X ^ 2 * P_plus) := by rw [mul_add, two_smul]
  have hZ2_sub : Z ^ 2 - X * Z = (2 : ℂ) • (X ^ 2 * P_minus) := by
    dsimp [Z]
    rw [sq, mul_assoc, ← mul_assoc (P_plus - P_minus) X, (hX_Pplus.sub_right hX_Pminus).symm.eq]
    calc X * (X * (P_plus - P_minus) * (P_plus - P_minus)) - X * (X * (P_plus - P_minus))
        = X ^ 2 * ((P_plus - P_minus) * (P_plus - P_minus) - (P_plus - P_minus)) := by
          rw [sq]; noncomm_ring
      _ = X ^ 2 * (P_plus * P_plus - P_plus * P_minus - P_minus * P_plus + P_minus * P_minus -
          (P_plus - P_minus)) := by noncomm_ring
      _ = X ^ 2 * (P_minus + P_minus) := by
          rw [hPplus_sq, hPminus_sq, hPpm, hPmp]; abel_nf
      _ = (2 : ℂ) • (X ^ 2 * P_minus) := by rw [mul_add, two_smul]
  have hY2Z2 : ‖Y ^ 2 - Z ^ 2‖ ≤ 6 * τ := by
    have hdecomp : Y ^ 2 - Z ^ 2 = Y * (Y - Z) + (Y - Z) * Z := by rw [sq, sq]; noncomm_ring
    rw [hdecomp]
    calc ‖Y * (Y - Z) + (Y - Z) * Z‖
        ≤ ‖Y * (Y - Z)‖ + ‖(Y - Z) * Z‖ := norm_add_le _ _
      _ ≤ ‖Y‖ * ‖Y - Z‖ + ‖Y - Z‖ * ‖Z‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 2 * (2 * τ) + (2 * τ) * 1 := add_le_add
          (mul_le_mul hY_le2 hYZ_le (norm_nonneg _) (by positivity))
          (mul_le_mul hYZ_le hZ_le1 (norm_nonneg _) (by positivity))
      _ = 6 * τ := by ring
  have hBYXZ : ‖B * Y - X * Z‖ ≤ 3 * τ := by
    have hdecomp : B * Y - X * Z = B * (Y - Z) + (B - X) * Z := by noncomm_ring
    rw [hdecomp]
    calc ‖B * (Y - Z) + (B - X) * Z‖
        ≤ ‖B * (Y - Z)‖ + ‖(B - X) * Z‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖Y - Z‖ + ‖B - X‖ * ‖Z‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * (2 * τ) + τ * 1 := add_le_add
          (mul_le_mul hB_norm hYZ_le (norm_nonneg _) zero_le_one)
          (mul_le_mul hBX_norm hZ_le1 (norm_nonneg _) (le_of_lt hτ))
      _ = 3 * τ := by ring
  have hW_plus_norm : ‖W_plus - X ^ 2 * P_plus‖ ≤ 9 / 2 * τ := by
    have heq : W_plus - X ^ 2 * P_plus = (2⁻¹ : ℂ) • ((Y ^ 2 - Z ^ 2) + (B * Y - X * Z)) := by
      dsimp [W_plus]
      have hX2P : X ^ 2 * P_plus = (2⁻¹ : ℂ) • (Z ^ 2 + X * Z) := by
        rw [hZ2_add, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
      rw [hX2P, ← smul_sub]
      congr 1; abel
    rw [heq, norm_smul]
    have hhalf : ‖(2⁻¹ : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    calc (1 / 2 : ℝ) * ‖(Y ^ 2 - Z ^ 2) + (B * Y - X * Z)‖
        ≤ (1 / 2 : ℝ) * (‖Y ^ 2 - Z ^ 2‖ + ‖B * Y - X * Z‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (6 * τ + 3 * τ) :=
          mul_le_mul_of_nonneg_left (add_le_add hY2Z2 hBYXZ) (by positivity)
      _ = 9 / 2 * τ := by ring
  have hW_minus_norm : ‖W_minus - X ^ 2 * P_minus‖ ≤ 9 / 2 * τ := by
    have heq : W_minus - X ^ 2 * P_minus = (2⁻¹ : ℂ) • ((Y ^ 2 - Z ^ 2) - (B * Y - X * Z)) := by
      dsimp [W_minus]
      have hX2P : X ^ 2 * P_minus = (2⁻¹ : ℂ) • (Z ^ 2 - X * Z) := by
        rw [hZ2_sub, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
      rw [hX2P, ← smul_sub]
      congr 1; abel
    rw [heq, norm_smul]
    have hhalf : ‖(2⁻¹ : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    calc (1 / 2 : ℝ) * ‖(Y ^ 2 - Z ^ 2) - (B * Y - X * Z)‖
        ≤ (1 / 2 : ℝ) * (‖Y ^ 2 - Z ^ 2‖ + ‖B * Y - X * Z‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (6 * τ + 3 * τ) :=
          mul_le_mul_of_nonneg_left (add_le_add hY2Z2 hBYXZ) (by positivity)
      _ = 9 / 2 * τ := by ring
  have hY_eq_B : Y = ε⁻¹ • B ^ d := by
    rw [hBd, smul_smul, inv_mul_cancel₀ hε_ne, one_smul]
  let q_plus : Polynomial ℂ :=
    Polynomial.C (2⁻¹ : ℂ) *
      (Polynomial.C (ε⁻¹ ^ 2) * Polynomial.X ^ (2 * d - 2) +
        Polynomial.C ε⁻¹ * Polynomial.X ^ (d - 1))
  let q_minus : Polynomial ℂ :=
    Polynomial.C (2⁻¹ : ℂ) *
      (Polynomial.C (ε⁻¹ ^ 2) * Polynomial.X ^ (2 * d - 2) -
        Polynomial.C ε⁻¹ * Polynomial.X ^ (d - 1))
  have hB2_2d : B ^ 2 * B ^ (2 * d - 2) = B ^ (2 * d) := by
    rw [← pow_add, show 2 + (2 * d - 2) = 2 * d by omega]
  have hB2_d1 : B ^ 2 * B ^ (d - 1) = B ^ (d + 1) := by
    rw [← pow_add, show 2 + (d - 1) = d + 1 by omega]
  have hW_plus_poly : W_plus = B ^ 2 * Polynomial.aeval B q_plus := by
    dsimp [W_plus, q_plus]
    simp only [map_mul, map_add, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [mul_smul_comm, mul_add, mul_smul_comm, mul_smul_comm, hB2_2d, hB2_d1,
      hY_eq_B, smul_pow, mul_smul_comm, ← pow_mul, mul_comm d 2, ← pow_succ']
  have hW_minus_poly : W_minus = B ^ 2 * Polynomial.aeval B q_minus := by
    dsimp [W_minus, q_minus]
    simp only [map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_smul_comm, hB2_2d, hB2_d1,
      hY_eq_B, smul_pow, mul_smul_comm, ← pow_mul, mul_comm d 2, ← pow_succ']
  exact ⟨hW_plus_norm, hW_minus_norm, ⟨q_plus, hW_plus_poly⟩, ⟨q_minus, hW_minus_poly⟩⟩

/-- Split property for the coupled cyclic nilpotent `B` (Appendix A, Split). -/
private lemma coupled_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E]
    {t : E →L[ℂ] E} (ht : IsCyclicNilpotent t) (hnorm : ‖t‖ < 1)
    {D : ℕ} (hD2 : 2 ≤ D) {u : Fin D → ℂ} {τ : ℝ}
    (hτ : 0 < τ) (hτ_le : τ ≤ 1 - ‖t‖)
    (hu0 : u ⟨0, by omega⟩ = -1) (hulast : u ⟨D - 1, by omega⟩ = 1)
    (hum : ∀ j : Fin D, 0 < j.1 → j.1 + 1 < D → ‖u j‖ ≤ τ)
    {B : PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E)}
    (hB_norm : ‖B‖ ≤ 1) (hBX_norm : ‖B - piBlockDiag t D‖ ≤ τ)
    {ε : ℂ} (hε_ne : ε ≠ 0)
    (hBd : B ^ (Module.finrank ℂ E) = ε • coupledY t D u τ) :
    ∀ U_minus ∈ nilpBall t, ∀ U_plus ∈ nilpBall t,
      ∃ U ∈ nilpBall B, ‖U - endDiag D hD2 U_minus U_plus‖ ≤ 24 * L_const t * τ := by
  set X := piBlockDiag t D
  set Y := coupledY t D u τ
  have hL_pos : 0 < L_const t := L_const_pos t
  let P_minus := slotProj (E := E) D ⟨0, by omega⟩
  let P_plus := slotProj (E := E) D ⟨D - 1, by omega⟩
  let W_plus := (2⁻¹ : ℂ) • (Y ^ 2 + B * Y)
  let W_minus := (2⁻¹ : ℂ) • (Y ^ 2 - B * Y)
  obtain ⟨hW_plus_norm, hW_minus_norm, ⟨q_plus, hW_plus_poly⟩, ⟨q_minus, hW_minus_poly⟩⟩ :=
    coupled_W_bounds hnorm hD2 hτ hτ_le hu0 hulast hum hB_norm hBX_norm hε_ne hBd
  have hP0_ne_last : (⟨0, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  intro U_minus hUm U_plus hUp
  obtain ⟨p_minus, _, _, hUm_eq, hpm_bound⟩ := exists_poly_rep_le_L_const ht hUm
  obtain ⟨p_plus, _, _, hUp_eq, hpp_bound⟩ := exists_poly_rep_le_L_const ht hUp
  have hpoly_bounds : ∀ p : Polynomial ℂ,
      (∑ i ∈ p.support, ((i + 1 : ℕ) : ℝ) * ‖p.coeff i‖ ≤ L_const t) →
      ‖Polynomial.aeval B p‖ ≤ L_const t ∧
      ‖Polynomial.aeval B p - Polynomial.aeval X p‖ ≤ L_const t * τ := by
    intro p hp
    have hsum_le : ∑ i ∈ p.support, ‖p.coeff i‖ ≤ L_const t := by
      calc ∑ i ∈ p.support, ‖p.coeff i‖
          ≤ ∑ i ∈ p.support, ((i + 1 : ℕ) : ℝ) * ‖p.coeff i‖ := by
            apply Finset.sum_le_sum
            intro i _
            have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
            calc ‖p.coeff i‖ = 1 * ‖p.coeff i‖ := (one_mul _).symm
              _ ≤ ((i + 1 : ℕ) : ℝ) * ‖p.coeff i‖ :=
                  mul_le_mul_of_nonneg_right hi1 (norm_nonneg _)
        _ ≤ L_const t := hp
    have hlip_le : polyLipConst 1 p ≤ L_const t := by
      unfold polyLipConst
      calc ∑ k ∈ p.support, (k : ℝ) * ‖p.coeff k‖ * 1 ^ (k - 1)
          = ∑ k ∈ p.support, (k : ℝ) * ‖p.coeff k‖ := by simp
        _ ≤ ∑ k ∈ p.support, ((k + 1 : ℕ) : ℝ) * ‖p.coeff k‖ := by
            apply Finset.sum_le_sum
            intro k _
            have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
            exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
        _ ≤ L_const t := hp
    refine ⟨(norm_aeval_le_sum_coeff hB_norm p).trans hsum_le, ?_⟩
    have hX_le1 : ‖X‖ ≤ 1 := (norm_piBlockDiag_le t D).trans (le_of_lt hnorm)
    calc ‖Polynomial.aeval B p - Polynomial.aeval X p‖
        ≤ polyLipConst 1 p * ‖B - X‖ := poly_lipschitz hB_norm hX_le1 p
      _ ≤ L_const t * τ :=
          mul_le_mul hlip_le hBX_norm (norm_nonneg _) (le_of_lt hL_pos)
  obtain ⟨hpm_norm, hpm_lip⟩ := hpoly_bounds p_minus hpm_bound
  obtain ⟨hpp_norm, hpp_lip⟩ := hpoly_bounds p_plus hpp_bound
  let G₀ := Polynomial.aeval B p_minus * W_minus + Polynomial.aeval B p_plus * W_plus
  let C_op := Polynomial.aeval X p_minus * (X ^ 2 * P_minus) +
    Polynomial.aeval X p_plus * (X ^ 2 * P_plus)
  have hC_eq : C_op = endDiag D hD2 U_minus U_plus := by
    have hcomm_m : (Polynomial.aeval t p_minus) * (t ^ 2) = t ^ 2 * Polynomial.aeval t p_minus := by
      have h : Polynomial.aeval t (p_minus * Polynomial.X ^ 2) =
          Polynomial.aeval t (Polynomial.X ^ 2 * p_minus) := by rw [mul_comm]
      simpa [map_mul, Polynomial.aeval_X_pow] using h
    have hcomm_p : (Polynomial.aeval t p_plus) * (t ^ 2) = t ^ 2 * Polynomial.aeval t p_plus := by
      have h : Polynomial.aeval t (p_plus * Polynomial.X ^ 2) =
          Polynomial.aeval t (Polynomial.X ^ 2 * p_plus) := by rw [mul_comm]
      simpa [map_mul, Polynomial.aeval_X_pow] using h
    ext v j
    dsimp [C_op, X, P_minus, P_plus]
    simp only [add_apply, PiLp.add_apply, mul_apply_eq_comp, piBlockDiag_aeval, piBlockDiag_pow,
      piBlockDiag_apply, slotProj_apply]
    by_cases hj0 : j.1 = 0
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hjeq]
      simp only [↓reduceIte, hP0_ne_last, map_zero, add_zero]
      rw [← mul_apply_eq_comp, hcomm_m, ← hUm_eq]
    · by_cases hjlast : j.1 = D - 1
      · have hjeq : j = ⟨D - 1, by omega⟩ := Fin.ext hjlast
        have hDne : D - 1 ≠ 0 := by omega
        rw [hjeq]
        simp only [hDne, ↓reduceIte, hP0_ne_last.symm, map_zero, zero_add]
        rw [← mul_apply_eq_comp, hcomm_p, ← hUp_eq]
      · have hne0 : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
        have hnelast : j ≠ ⟨D - 1, by omega⟩ := fun h => hjlast (congrArg Fin.val h)
        simp [hj0, hjlast, hne0, hnelast]
  have hC_norm : ‖C_op‖ ≤ 1 := by
    rw [hC_eq]
    exact (norm_endDiag_le D hD2 U_minus U_plus).trans (max_le hUm.2 hUp.2)
  have hX2P_le1 : ∀ k : Fin D, ‖X ^ 2 * slotProj (E := E) D k‖ ≤ 1 := by
    intro k
    have hX_le1 : ‖X‖ ≤ 1 := (norm_piBlockDiag_le t D).trans (le_of_lt hnorm)
    calc ‖X ^ 2 * slotProj (E := E) D k‖
        ≤ ‖X ^ 2‖ * ‖slotProj (E := E) D k‖ := norm_mul_le _ _
      _ ≤ (‖X‖ ^ 2) * 1 := mul_le_mul (norm_pow_le' X (by omega)) (norm_slotProj_le D k)
          (norm_nonneg _) (by positivity)
      _ ≤ 1 ^ 2 * 1 := by nlinarith [norm_nonneg X]
      _ = 1 := by norm_num
  have hG₀C : ‖G₀ - C_op‖ ≤ 12 * L_const t * τ := by
    have hLτ_pos : 0 < L_const t * τ := mul_pos hL_pos hτ
    have hterm_diff : ∀ (p : Polynomial ℂ)
        (W P_k : PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E)),
        ‖Polynomial.aeval B p‖ ≤ L_const t →
        ‖Polynomial.aeval B p - Polynomial.aeval X p‖ ≤ L_const t * τ →
        ‖W - X ^ 2 * P_k‖ ≤ 9 / 2 * τ →
        ‖X ^ 2 * P_k‖ ≤ 1 →
        ‖Polynomial.aeval B p * W - Polynomial.aeval X p * (X ^ 2 * P_k)‖ ≤
          11 / 2 * L_const t * τ := by
      intro p W P_k hpn hpl hW hXP
      have hdecomp : Polynomial.aeval B p * W - Polynomial.aeval X p * (X ^ 2 * P_k) =
          Polynomial.aeval B p * (W - X ^ 2 * P_k) +
          (Polynomial.aeval B p - Polynomial.aeval X p) * (X ^ 2 * P_k) := by noncomm_ring
      rw [hdecomp]
      calc ‖Polynomial.aeval B p * (W - X ^ 2 * P_k) +
            (Polynomial.aeval B p - Polynomial.aeval X p) * (X ^ 2 * P_k)‖
          ≤ ‖Polynomial.aeval B p * (W - X ^ 2 * P_k)‖ +
            ‖(Polynomial.aeval B p - Polynomial.aeval X p) * (X ^ 2 * P_k)‖ := norm_add_le _ _
        _ ≤ ‖Polynomial.aeval B p‖ * ‖W - X ^ 2 * P_k‖ +
            ‖Polynomial.aeval B p - Polynomial.aeval X p‖ * ‖X ^ 2 * P_k‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ L_const t * (9 / 2 * τ) + (L_const t * τ) * 1 := add_le_add
            (mul_le_mul hpn hW (norm_nonneg _) (le_of_lt hL_pos))
            (mul_le_mul hpl hXP (norm_nonneg _) (le_of_lt hLτ_pos))
        _ = 11 / 2 * L_const t * τ := by ring
    have hdecomp : G₀ - C_op =
        (Polynomial.aeval B p_minus * W_minus - Polynomial.aeval X p_minus * (X ^ 2 * P_minus)) +
        (Polynomial.aeval B p_plus * W_plus - Polynomial.aeval X p_plus * (X ^ 2 * P_plus)) := by
      dsimp [G₀, C_op]; abel
    rw [hdecomp]
    have h1 := hterm_diff p_minus W_minus P_minus hpm_norm hpm_lip hW_minus_norm (hX2P_le1 _)
    have h2 := hterm_diff p_plus W_plus P_plus hpp_norm hpp_lip hW_plus_norm (hX2P_le1 _)
    calc ‖(Polynomial.aeval B p_minus * W_minus - Polynomial.aeval X p_minus * (X ^ 2 * P_minus)) +
          (Polynomial.aeval B p_plus * W_plus - Polynomial.aeval X p_plus * (X ^ 2 * P_plus))‖
        ≤ 11 / 2 * L_const t * τ + 11 / 2 * L_const t * τ :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ 12 * L_const t * τ := by linarith
  let denom : ℝ := 1 + 12 * L_const t * τ
  have hdenom_pos : 0 < denom := by
    dsimp [denom]
    have : 0 < L_const t * τ := mul_pos hL_pos hτ
    linarith
  have hG₀_norm : ‖G₀‖ ≤ denom := by
    calc ‖G₀‖ = ‖C_op + (G₀ - C_op)‖ := by rw [add_sub_cancel]
      _ ≤ ‖C_op‖ + ‖G₀ - C_op‖ := norm_add_le _ _
      _ ≤ 1 + 12 * L_const t * τ := add_le_add hC_norm hG₀C
  let dInv : ℂ := ((denom⁻¹ : ℝ) : ℂ)
  have hdInv_norm : ‖dInv‖ = denom⁻¹ := by
    dsimp [dInv]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hdenom_pos))]
  let G := dInv • G₀
  have hG_mem : G ∈ nilpBall B := by
    refine ⟨⟨Polynomial.C dInv * (p_minus * q_minus + p_plus * q_plus), ?_⟩, ?_⟩
    · have hcomm_m : Commute (Polynomial.aeval B p_minus) (B ^ 2) := by
        have h := (Commute.all p_minus (Polynomial.X ^ 2)).map (Polynomial.aeval B)
        simpa [map_pow, Polynomial.aeval_X] using h
      have hcomm_p : Commute (Polynomial.aeval B p_plus) (B ^ 2) := by
        have h := (Commute.all p_plus (Polynomial.X ^ 2)).map (Polynomial.aeval B)
        simpa [map_pow, Polynomial.aeval_X] using h
      change dInv • (Polynomial.aeval B p_minus * W_minus + Polynomial.aeval B p_plus * W_plus) =
        B ^ 2 * Polynomial.aeval B (Polynomial.C dInv * (p_minus * q_minus + p_plus * q_plus))
      change W_minus = B ^ 2 * Polynomial.aeval B q_minus at hW_minus_poly
      change W_plus = B ^ 2 * Polynomial.aeval B q_plus at hW_plus_poly
      rw [hW_minus_poly, hW_plus_poly]
      simp only [map_mul, map_add, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, mul_smul_comm, mul_add]
      rw [← mul_assoc (Polynomial.aeval B p_minus), hcomm_m.eq, mul_assoc,
        ← mul_assoc (Polynomial.aeval B p_plus), hcomm_p.eq, mul_assoc, smul_add]
    · change ‖dInv • G₀‖ ≤ 1
      rw [norm_smul, hdInv_norm]
      calc denom⁻¹ * ‖G₀‖ ≤ denom⁻¹ * denom :=
            mul_le_mul_of_nonneg_left hG₀_norm (inv_nonneg.mpr (le_of_lt hdenom_pos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hdenom_pos)
  refine ⟨G, hG_mem, ?_⟩
  rw [← hC_eq]
  have h12_nn : 0 ≤ 12 * L_const t * τ :=
    mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hL_pos)) (le_of_lt hτ)
  have hGG₀ : ‖G - G₀‖ ≤ 12 * L_const t * τ := by
    let cDiff : ℂ := ((denom⁻¹ - 1 : ℝ) : ℂ)
    have heq : G - G₀ = cDiff • G₀ := by
      calc dInv • G₀ - G₀ = dInv • G₀ - (1 : ℂ) • G₀ := by rw [one_smul]
        _ = (dInv - 1) • G₀ := (sub_smul _ _ _).symm
        _ = cDiff • G₀ := by
            congr 1
            dsimp [dInv, cDiff]
            rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [heq, norm_smul]
    have hcDiff_norm : ‖cDiff‖ = 12 * L_const t * τ / denom := by
      dsimp [cDiff]
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hdiff : denom⁻¹ - 1 = -(12 * L_const t * τ) / denom := by
        rw [eq_div_iff (ne_of_gt hdenom_pos), sub_mul, inv_mul_cancel₀ (ne_of_gt hdenom_pos),
          one_mul]
        dsimp [denom]
        ring
      rw [hdiff, abs_div, abs_neg, abs_of_nonneg h12_nn, abs_of_pos hdenom_pos]
    rw [hcDiff_norm]
    have hcoeff_nn : 0 ≤ 12 * L_const t * τ / denom := div_nonneg h12_nn (le_of_lt hdenom_pos)
    calc (12 * L_const t * τ / denom) * ‖G₀‖
        ≤ (12 * L_const t * τ / denom) * denom :=
          mul_le_mul_of_nonneg_left hG₀_norm hcoeff_nn
      _ = 12 * L_const t * τ := div_mul_cancel₀ _ (ne_of_gt hdenom_pos)
  calc ‖G - C_op‖ = ‖(G - G₀) + (G₀ - C_op)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖G - G₀‖ + ‖G₀ - C_op‖ := norm_add_le _ _
    _ ≤ 12 * L_const t * τ + 12 * L_const t * τ := add_le_add hGG₀ hG₀C
    _ = 24 * L_const t * τ := by ring

/-- Appendix A: Strict-contraction case of Claude's coupling lemma. -/
theorem claude_coupling_strict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E]
    (t : E →L[ℂ] E) (ht : IsCyclicNilpotent t) (hnorm : ‖t‖ < 1)
    {τ : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ 1 - ‖t‖) :
    ∃ (D : ℕ) (hD : 2 * Module.finrank ℂ E + 1 ≤ D)
      (B : PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E)) (μ : ℝ),
      0 < μ ∧
      IsCyclicNilpotent B ∧
      ‖B‖ ≤ 1 ∧
      ‖B - piBlockDiag t D‖ ≤ τ ∧
      (∀ v w : PiLp 2 (fun _ : Fin D => E),
        ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
        (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • v ⟨0, by omega⟩‖ →
        (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • w ⟨D - 1, by omega⟩‖ →
        ∃ U ∈ nilpBall B, μ ≤ (inner ℂ (U v) w).re) ∧
      (∀ U_minus ∈ nilpBall t, ∀ U_plus ∈ nilpBall t,
        ∃ U ∈ nilpBall B,
          ‖U - endDiag D (by
            have : 0 < Module.finrank ℂ E := Module.finrank_pos
            omega) U_minus U_plus‖ ≤ 24 * L_const t * τ) := by
  classical
  set d := Module.finrank ℂ E
  have hd_pos : 0 < d := Module.finrank_pos
  have htd : t ^ d = 0 := ht.pow_finrank_eq_zero
  rcases ht.2 with ⟨a, ha⟩
  obtain ⟨D, hD, u, hu0, hulast, hum, hcong⟩ := exists_multipliers d hd_pos hτ
  have hD2 : 2 ≤ D := by omega
  set X := piBlockDiag t D
  set Y := coupledY t D u τ
  have hXY : Commute X Y := commute_piBlockDiag_coupledY t D u τ
  have hXd : X ^ d = 0 := by dsimp [X]; rw [piBlockDiag_pow, htd, piBlockDiag_zero]
  have hYD : Y ^ D = 0 := coupledY_pow_eq_zero t htd u τ hcong
  let g := coupledGridBasis ht ha (by omega) u hτ hYD
  let a₀ : PiLp 2 (fun _ : Fin D => E) := singleSlot D ⟨0, by omega⟩ a
  -- Define R on the grid basis: R g_{d-1, j} = g_{0, j+1} (or 0 if j = D - 1), and 0 if i < d - 1
  let Rlin : PiLp 2 (fun _ : Fin D => E) →ₗ[ℂ] PiLp 2 (fun _ : Fin D => E) :=
    g.constr ℂ (fun p : Fin d × Fin D =>
      if h : p.1.1 = d - 1 ∧ p.2.1 + 1 < D then
        g (⟨0, hd_pos⟩, ⟨p.2.1 + 1, h.2⟩)
      else 0)
  let R : PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E) :=
    Rlin.toContinuousLinearMap
  have hRg : ∀ (i : Fin d) (j : Fin D),
      R (g (i, j)) =
      if h : i.1 = d - 1 ∧ j.1 + 1 < D then g (⟨0, hd_pos⟩, ⟨j.1 + 1, h.2⟩) else 0 := by
    intro i j
    exact g.constr_basis ℂ _ (i, j)
  let εr : ℝ := τ / (‖R‖ + 1)
  have hεr_pos : 0 < εr := div_pos hτ (by positivity)
  let ε : ℂ := (εr : ℂ)
  have hε_ne : ε ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hεr_pos)
  let B : PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E) := X + ε • R
  have hBX_norm : ‖B - X‖ ≤ τ := by
    have hsub : B - X = ε • R := add_sub_cancel_left X (ε • R)
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hεr_pos)]
    dsimp [εr]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < ‖R‖ + 1)]
    nlinarith
  have hB_norm : ‖B‖ ≤ 1 := by
    calc ‖B‖ = ‖X + (B - X)‖ := by rw [add_sub_cancel]
      _ ≤ ‖X‖ + ‖B - X‖ := norm_add_le _ _
      _ ≤ ‖t‖ + τ := add_le_add (norm_piBlockDiag_le t D) hBX_norm
      _ ≤ 1 := by linarith
  -- Action of B on the grid basis g (i, j)
  have hBg : ∀ (i : Fin d) (j : Fin D),
      B (g (i, j)) =
      if hi : i.1 + 1 < d then g (⟨i.1 + 1, hi⟩, j)
      else if hj : j.1 + 1 < D then ε • g (⟨0, hd_pos⟩, ⟨j.1 + 1, hj⟩)
      else 0 := by
    intro i j
    change X (g (i, j)) + ε • R (g (i, j)) = _
    have hXg : X (g (i, j)) =
        if hi : i.1 + 1 < d then g (⟨i.1 + 1, hi⟩, j) else 0 := by
      dsimp [g]
      rw [coupledGridBasis_apply]
      have heq : X (((X ^ i.1) * (Y ^ j.1)) a₀) = ((X ^ (i.1 + 1)) * (Y ^ j.1)) a₀ := by
        rw [← mul_apply_eq_comp, ← mul_assoc, ← pow_succ']
      rw [heq]
      by_cases hi : i.1 + 1 < d
      · simp only [hi, ↓reduceDIte]
        rw [coupledGridBasis_apply]
      · have hi_eq : i.1 + 1 = d := by omega
        simp [hi_eq, hXd]
    rw [hXg, hRg]
    by_cases hi : i.1 + 1 < d
    · have hnot : ¬(i.1 = d - 1 ∧ j.1 + 1 < D) := by omega
      simp [hi, hnot]
    · have hi_eq : i.1 = d - 1 := by omega
      by_cases hj : j.1 + 1 < D
      · have hboth : i.1 = d - 1 ∧ j.1 + 1 < D := ⟨hi_eq, hj⟩
        have hnotd : ¬(d - 1 + 1 < d) := by omega
        simp [hj, hboth, hnotd]
      · simp [hi, hj]
  -- Explicit formula for (B ^ n) a₀
  have hBpow_a0 : ∀ n : ℕ,
      (B ^ n) a₀ =
      if hn : n < d * D then
        (ε ^ (n / d)) • g (⟨n % d, Nat.mod_lt n hd_pos⟩, ⟨n / d, Nat.div_lt_of_lt_mul hn⟩)
      else 0 := by
    intro n
    induction n with
    | zero =>
      have h0 : 0 < d * D := Nat.mul_pos hd_pos (by omega)
      simp only [pow_zero, h0, ↓reduceDIte, Nat.zero_div, one_smul, Nat.zero_mod]
      dsimp [g]
      rw [coupledGridBasis_apply]
      simp [a₀]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      by_cases hn : n < d * D
      · simp only [hn, ↓reduceDIte, map_smul, hBg]
        by_cases hmod : n % d + 1 < d
        · have hn1 : n + 1 < d * D := by
            have hdiv : n / d < D := Nat.div_lt_of_lt_mul hn
            have hdeq : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
            nlinarith
          have hdiv_eq : (n + 1) / d = n / d := by
            have hdeq : n + 1 = n % d + 1 + d * (n / d) := by
              have := Nat.div_add_mod n d; omega
            rw [hdeq, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt hmod, zero_add]
          have hmod_eq : (n + 1) % d = n % d + 1 := by
            have hdeq : n + 1 = n % d + 1 + d * (n / d) := by
              have := Nat.div_add_mod n d; omega
            rw [hdeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod]
          simp only [hmod, hn1, ↓reduceDIte]
          congr 1
          · rw [hdiv_eq]
          · congr 1
            exact Prod.ext (Fin.ext hmod_eq.symm) (Fin.ext hdiv_eq.symm)
        · have hmod_last : n % d + 1 = d := by
            have := Nat.mod_lt n hd_pos; omega
          have hdeq : n + 1 = d * (n / d + 1) := by
            have := Nat.div_add_mod n d; nlinarith
          by_cases hdiv1 : n / d + 1 < D
          · have hn1 : n + 1 < d * D := by
              rw [hdeq]; exact Nat.mul_lt_mul_of_pos_left hdiv1 hd_pos
            have hdiv_eq : (n + 1) / d = n / d + 1 := by
              rw [hdeq, Nat.mul_div_right _ hd_pos]
            have hmod_eq : (n + 1) % d = 0 := by
              rw [hdeq, Nat.mul_mod_right]
            simp only [hmod, hdiv1, hn1, ↓reduceDIte, smul_smul]
            congr 1
            · rw [hdiv_eq, pow_succ]
            · congr 1
              exact Prod.ext (Fin.ext hmod_eq.symm) (Fin.ext hdiv_eq.symm)
          · have hn1 : ¬(n + 1 < d * D) := by
              rw [hdeq]
              have hge : D ≤ n / d + 1 := by omega
              have := Nat.mul_le_mul_left d hge
              omega
            simp [hmod, hdiv1, hn1]
      · have hn1 : ¬(n + 1 < d * D) := by omega
        simp [hn, hn1]
  -- Deduce g (i, j) = (ε ^ j.1)⁻¹ • (B ^ (j.1 * d + i.1)) a₀
  have hg_from_B : ∀ (i : Fin d) (j : Fin D),
      g (i, j) = ((ε ^ j.1)⁻¹) • (B ^ (j.1 * d + i.1)) a₀ := by
    intro i j
    have hlt : j.1 * d + i.1 < d * D := by
      have hj : j.1 + 1 ≤ D := j.2
      nlinarith [i.2]
    rw [hBpow_a0 (j.1 * d + i.1)]
    simp only [hlt, ↓reduceDIte]
    have hdiv : (j.1 * d + i.1) / d = j.1 := by
      rw [mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt i.2, add_zero]
    have hmod : (j.1 * d + i.1) % d = i.1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
    have hpair : (⟨(j.1 * d + i.1) % d, Nat.mod_lt _ hd_pos⟩,
        ⟨(j.1 * d + i.1) / d, Nat.div_lt_of_lt_mul hlt⟩) = (i, j) :=
      Prod.ext (Fin.ext hmod) (Fin.ext hdiv)
    rw [hpair, hdiv, smul_smul, inv_mul_cancel₀ (pow_ne_zero j.1 hε_ne), one_smul]
  -- B is cyclic nilpotent
  have hB_cyclic : IsCyclicNilpotent B := by
    refine ⟨⟨d * D, ?_⟩, ⟨a₀, ?_⟩⟩
    · apply ContinuousLinearMap.coe_inj.mp
      apply g.ext
      rintro ⟨i, j⟩
      change (B ^ (d * D)) (g (i, j)) = 0
      rw [hg_from_B i j, map_smul]
      change ((ε ^ j.1)⁻¹) • ((B ^ (d * D) * B ^ (j.1 * d + i.1)) a₀) = 0
      have hnotlt : ¬(d * D + (j.1 * d + i.1) < d * D) := by omega
      rw [← pow_add, hBpow_a0]
      simp [hnotlt]
    · rw [eq_top_iff]
      intro v _
      rw [← g.sum_repr v]
      apply Submodule.sum_mem
      rintro ⟨i, j⟩ _
      rw [hg_from_B i j, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1 * d + i.1, rfl⟩)
  -- B ^ d = ε • Y
  have hBd : B ^ d = ε • Y := by
    apply ContinuousLinearMap.coe_inj.mp
    apply g.ext
    rintro ⟨i, j⟩
    change (B ^ d) (g (i, j)) = ε • Y (g (i, j))
    conv_lhs => rw [hg_from_B i j]
    rw [map_smul]
    have hLHS : (B ^ d) ((B ^ (j.1 * d + i.1)) a₀) = (B ^ ((j.1 + 1) * d + i.1)) a₀ := by
      change (B ^ d * B ^ (j.1 * d + i.1)) a₀ = _
      rw [← pow_add]
      congr 2; ring
    rw [hLHS, hBpow_a0]
    have hYg : Y (g (i, j)) = if hj : j.1 + 1 < D then g (i, ⟨j.1 + 1, hj⟩) else 0 := by
      dsimp [g]
      rw [coupledGridBasis_apply]
      have heq : Y (((X ^ i.1) * (Y ^ j.1)) a₀) = ((X ^ i.1) * (Y ^ (j.1 + 1))) a₀ := by
        rw [← mul_apply_eq_comp, ← mul_assoc, (hXY.pow_left i.1).symm.eq, mul_assoc, ← pow_succ']
      rw [heq]
      by_cases hj : j.1 + 1 < D
      · simp only [hj, ↓reduceDIte]
        rw [coupledGridBasis_apply]
      · have hj_eq : j.1 + 1 = D := by omega
        simp [hj_eq, hYD]
    rw [hYg]
    by_cases hj : j.1 + 1 < D
    · have hlt : (j.1 + 1) * d + i.1 < d * D := by nlinarith [i.2]
      simp only [hlt, hj, ↓reduceDIte]
      have hdiv : ((j.1 + 1) * d + i.1) / d = j.1 + 1 := by
        rw [mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt i.2, add_zero]
      have hmod : ((j.1 + 1) * d + i.1) % d = i.1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
      have hpair : ((⟨((j.1 + 1) * d + i.1) % d, Nat.mod_lt _ hd_pos⟩,
          ⟨((j.1 + 1) * d + i.1) / d, Nat.div_lt_of_lt_mul hlt⟩) : Fin d × Fin D) =
          (i, ⟨j.1 + 1, hj⟩) :=
        Prod.ext (Fin.ext hmod) (Fin.ext hdiv)
      rw [hpair, hdiv, smul_smul, pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j.1 hε_ne),
        one_mul]
    · have hnotlt : ¬((j.1 + 1) * d + i.1 < d * D) := by nlinarith
      simp [hnotlt, hj]
  -- Reach & Split
  obtain ⟨μ, hμ_pos, hreach⟩ := coupled_reach ht hD hu0 hulast hB_cyclic hε_ne hBd
  have hsplit := coupled_split ht hnorm hD2 hτ hτ_le hu0 hulast hum hB_norm hBX_norm hε_ne hBd
  exact ⟨D, hD, B, μ, hμ_pos, hB_cyclic, hB_norm, hBX_norm, hreach, hsplit⟩

/-! ### Section 6: Claude's Coupling Lemma (Section 3, Lemma 3.1) -/

/-- Lemma 3.1 (Claude's coupling lemma): general rescaled version for any cyclic nilpotent `t`
on a nontrivial finite-dimensional Hilbert space `E`. -/
theorem claude_coupling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E]
    (t : E →L[ℂ] E) (ht : IsCyclicNilpotent t)
    {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) :
    ∃ (D : ℕ) (hD : 3 ≤ D)
      (B : PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E)) (μ : ℝ),
      0 < μ ∧
      IsCyclicNilpotent B ∧
      ‖B - piBlockDiag t D‖ < τ ∧
      (∀ v w : PiLp 2 (fun _ : Fin D => E),
        ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
        (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • v ⟨0, by omega⟩‖ →
        (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • w ⟨D - 1, by omega⟩‖ →
        ∃ U ∈ nilpBall B, μ ≤ (inner ℂ (U v) w).re) ∧
      (∀ U_minus ∈ nilpBall t, ∀ U_plus ∈ nilpBall t,
        ∃ U ∈ nilpBall B, ‖U - endDiag D (by omega) U_minus U_plus‖ ≤ η) := by
  have hd_pos : 1 ≤ Module.finrank ℂ E := Module.finrank_pos
  let s : ℝ := (2 * (‖t‖ + 1))⁻¹
  have hs_pos : 0 < s := by dsimp [s]; positivity
  let sc : ℂ := (s : ℂ)
  have hsc_ne : sc ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
  have hsc_norm : ‖sc‖ = s := by
    dsimp [sc]
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)]
  let t₀ : E →L[ℂ] E := sc • t
  have ht₀_cyclic : IsCyclicNilpotent t₀ := ht.smul hsc_ne
  have ht₀_norm : ‖t₀‖ < 1 := by
    dsimp [t₀]
    rw [norm_smul, hsc_norm]
    dsimp [s]
    have hdenom : 0 < 2 * (‖t‖ + 1) := by positivity
    rw [inv_mul_lt_iff₀ hdenom]
    linarith [norm_nonneg t]
  have h1_sub_pos : 0 < 1 - ‖t₀‖ := sub_pos.mpr ht₀_norm
  let τ₀ : ℝ := min (1 - ‖t₀‖) (min (s * τ / 2) (η / (24 * L_const t₀)))
  have hL_pos : 0 < L_const t₀ := L_const_pos t₀
  have hτ₀_pos : 0 < τ₀ := by
    dsimp [τ₀]
    refine lt_min h1_sub_pos (lt_min (by positivity) (by positivity))
  have hτ₀_le1 : τ₀ ≤ 1 - ‖t₀‖ := min_le_left _ _
  have hτ₀_lt_sτ : τ₀ < s * τ := by
    have h1 : τ₀ ≤ s * τ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 0 < s * τ := mul_pos hs_pos hτ
    linarith
  have hτ₀_η : 24 * L_const t₀ * τ₀ ≤ η := by
    have h1 : τ₀ ≤ η / (24 * L_const t₀) := (min_le_right _ _).trans (min_le_right _ _)
    have h24L : 0 < 24 * L_const t₀ := by positivity
    calc 24 * L_const t₀ * τ₀
        ≤ 24 * L_const t₀ * (η / (24 * L_const t₀)) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt h24L)
      _ = η := mul_div_cancel₀ η (ne_of_gt h24L)
  obtain ⟨D, hD_big, B₀, μ, hμ_pos, hB₀_cyclic, _, hB₀_pert, hB₀_reach, hB₀_split⟩ :=
    claude_coupling_strict t₀ ht₀_cyclic ht₀_norm hτ₀_pos hτ₀_le1
  have hD3 : 3 ≤ D := by omega
  let sinv : ℂ := ((s⁻¹ : ℝ) : ℂ)
  have hsinv_ne : sinv ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt hs_pos))
  have hsinv_norm : ‖sinv‖ = s⁻¹ := by
    dsimp [sinv]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hs_pos))]
  let B := sinv • B₀
  have hB_cyclic : IsCyclicNilpotent B := hB₀_cyclic.smul hsinv_ne
  have hnilpB : nilpBall B = nilpBall B₀ := nilpBall_smul B₀ hsinv_ne
  have hnilpt : nilpBall t₀ = nilpBall t := nilpBall_smul t hsc_ne
  have hB_pert : ‖B - piBlockDiag t D‖ < τ := by
    have hpi_eq : piBlockDiag t D = sinv • piBlockDiag t₀ D := by
      change piBlockDiag t D = sinv • piBlockDiag (sc • t) D
      rw [piBlockDiag_smul, smul_smul]
      have hmul : sinv * sc = 1 := by
        dsimp [sinv, sc]
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hs_pos), Complex.ofReal_one]
      rw [hmul, one_smul]
    rw [hpi_eq]
    dsimp [B]
    rw [← smul_sub, norm_smul, hsinv_norm]
    calc s⁻¹ * ‖B₀ - piBlockDiag t₀ D‖
        ≤ s⁻¹ * τ₀ := mul_le_mul_of_nonneg_left hB₀_pert (inv_nonneg.mpr (le_of_lt hs_pos))
      _ < s⁻¹ * (s * τ) := mul_lt_mul_of_pos_left hτ₀_lt_sτ (inv_pos.mpr hs_pos)
      _ = τ := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs_pos), one_mul]
  refine ⟨D, hD3, B, μ, hμ_pos, hB_cyclic, hB_pert, ?_, ?_⟩
  · intro v w hv hw hv0 hwlast
    obtain ⟨U, hU_mem, hU_re⟩ := hB₀_reach v w hv hw hv0 hwlast
    exact ⟨U, hnilpB ▸ hU_mem, hU_re⟩
  · intro U_minus hUm U_plus hUp
    obtain ⟨U, hU_mem, hU_err⟩ := hB₀_split U_minus (hnilpt.symm ▸ hUm) U_plus (hnilpt.symm ▸ hUp)
    exact ⟨U, hnilpB ▸ hU_mem, hU_err.trans hτ₀_η⟩

end StrictCoupling

end SpectraTransitive
