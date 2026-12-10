import SpectraTransitive.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Schur Triangularization and Cyclic Perturbation of Nilpotents (Section 5, Step 2)

This module proves the two finite-dimensional lemmas used in Step 2 of Proposition 5.1:
1. `exists_schur_basis_of_nilpotent`: Every nilpotent operator `T` on a finite-dimensional
   complex Hilbert space `E` admits an orthonormal basis in which `T` is strictly upper triangular.
2. `exists_cyclicNilpotent_near`: Every nilpotent operator `T` on a finite-dimensional
   nontrivial complex Hilbert space `E` can be approximated arbitrarily closely in operator norm
   by a cyclic nilpotent operator `N` (`IsCyclicNilpotent N` and `‖N - T‖ < ε`).
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace
open ContinuousLinearMap

namespace SpectraTransitive

section SchurNilpotent

/-- A nilpotent operator on a nontrivial vector space has a nonzero kernel vector. -/
lemma exists_ker_ne_zero_of_nilpotent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Nontrivial E] {T : E →L[ℂ] E} (hT : ∃ n : ℕ, T ^ n = 0) :
    ∃ v : E, v ≠ 0 ∧ T v = 0 := by
  classical
  let k := Nat.find hT
  have hk : T ^ k = 0 := Nat.find_spec hT
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have : (1 : E →L[ℂ] E) x = 0 := by rw [hk]; rfl
    exact hx this
  have hprev : T ^ (k - 1) ≠ 0 := Nat.find_min hT (by omega)
  have hex : ∃ x : E, (T ^ (k - 1)) x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hprev
    ext x
    exact hall x
  obtain ⟨x, hx⟩ := hex
  refine ⟨(T ^ (k - 1)) x, hx, ?_⟩
  have hpow : T ((T ^ (k - 1)) x) = (T ^ k) x := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk_eq, pow_succ']
    rfl
  rw [hpow, hk]
  rfl

/-- Helper: prepend a unit vector `e₀` to an orthonormal basis of `(ℂ ∙ e₀)ᗮ`. -/
def prependOrthonormalBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d : ℕ}
    (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (bK : OrthonormalBasis (Fin d) ℂ (Submodule.span ℂ ({e₀} : Set E))ᗮ)
    (hdim : Module.finrank ℂ E = d + 1) :
    OrthonormalBasis (Fin (d + 1)) ℂ E := by
  let f : Fin (d + 1) → E := Fin.cases e₀ (fun i => (bK i).1)
  have horth : Orthonormal ℂ f := by
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact he₀
      · intro j
        change ‖(bK j).1‖ = 1
        exact bK.orthonormal.1 j
    · intro i j hij
      revert hij
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro hij; exact absurd rfl hij
      · intro j' _
        change inner ℂ e₀ (bK j').1 = 0
        exact (bK j').2 e₀ (Submodule.subset_span (Set.mem_singleton e₀))
      · intro i' _
        change inner ℂ (bK i').1 e₀ = 0
        exact inner_eq_zero_symm.mp ((bK i').2 e₀ (Submodule.subset_span (Set.mem_singleton e₀)))
      · intro i' j' hij
        have hij' : j' ≠ i' := fun h => hij (by rw [h])
        change inner ℂ (bK j').1 (bK i').1 = 0
        exact bK.orthonormal.2 hij'
  let bLin : Module.Basis (Fin (d + 1)) ℂ E :=
    basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by rw [Fintype.card_fin, hdim])
  exact bLin.toOrthonormalBasis (by rwa [coe_basisOfLinearIndependentOfCardEqFinrank])

lemma prependOrthonormalBasis_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d : ℕ}
    (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (bK : OrthonormalBasis (Fin d) ℂ (Submodule.span ℂ ({e₀} : Set E))ᗮ)
    (hdim : Module.finrank ℂ E = d + 1) :
    prependOrthonormalBasis e₀ he₀ bK hdim 0 = e₀ := by
  simp [prependOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank]

lemma prependOrthonormalBasis_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d : ℕ}
    (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (bK : OrthonormalBasis (Fin d) ℂ (Submodule.span ℂ ({e₀} : Set E))ᗮ)
    (hdim : Module.finrank ℂ E = d + 1) (i : Fin d) :
    prependOrthonormalBasis e₀ he₀ bK hdim i.succ = (bK i).1 := by
  simp [prependOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank]

/-- **Schur triangularization for nilpotent operators**:
Every nilpotent operator `T` on a `d`-dimensional complex Hilbert space admits an orthonormal basis
`b : OrthonormalBasis (Fin d) ℂ E` in which `T` is strictly upper triangular:
`∀ i j, j ≤ i → ⟪b i, T (b j)⟫ = 0`. -/
theorem exists_schur_basis_of_nilpotent :
    ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] (hdim : Module.finrank ℂ E = d)
      (T : E →L[ℂ] E) (hT : ∃ n : ℕ, T ^ n = 0),
      ∃ b : OrthonormalBasis (Fin d) ℂ E,
        ∀ i j : Fin d, j.1 ≤ i.1 → inner ℂ (b i) (T (b j)) = 0 := by
  intro d
  induction d with
  | zero =>
    intro E _ _ _ hdim T _
    let b : OrthonormalBasis (Fin 0) ℂ E :=
      (stdOrthonormalBasis ℂ E).reindex (finCongr hdim)
    exact ⟨b, fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro E _ _ _ hdim T hT
    have hnt : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ E)
    obtain ⟨v, hv_ne, hv_ker⟩ := exists_ker_ne_zero_of_nilpotent hT
    set e₀ : E := ((‖v‖ : ℂ)⁻¹) • v
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; norm_num)
    have hTe₀ : T e₀ = 0 := by
      dsimp only [e₀]; rw [map_smul, hv_ker, smul_zero]
    let L : Submodule ℂ E := Submodule.span ℂ ({e₀} : Set E)
    let K : Submodule ℂ E := Lᗮ
    have hL_dim : Module.finrank ℂ L = 1 := finrank_span_singleton he₀_ne
    have : CompleteSpace L := FiniteDimensional.completeSpace ℂ L
    have : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
    have hK_dim : Module.finrank ℂ K = d := by
      have hadd := Submodule.finrank_add_eq_of_isCompl L.isCompl_orthogonal
      change Module.finrank ℂ L + Module.finrank ℂ K = Module.finrank ℂ E at hadd
      omega
    let TK : K →L[ℂ] K := K.orthogonalProjectionOnto.comp (T.comp K.subtypeL)
    -- Show `TK` is nilpotent (with the same exponent `n` as `T`).
    have hTK_nilp : ∃ n : ℕ, TK ^ n = 0 := by
      rcases hT with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      -- By induction on `m`, `(T ^ m) x.1 - ((TK ^ m) x).1 ∈ L` for all `x : K`.
      have hdiff_mem : ∀ (m : ℕ) (x : K), (T ^ m) x.1 - ((TK ^ m) x).1 ∈ L := by
        intro m
        induction m with
        | zero =>
          intro x; simp
        | succ m ihm =>
          intro x
          have h1 : (T ^ (m + 1)) x.1 - ((TK ^ (m + 1)) x).1 =
              T ((T ^ m) x.1 - ((TK ^ m) x).1) + (T ((TK ^ m) x).1 - (TK ((TK ^ m) x)).1) := by
            rw [pow_succ', pow_succ', map_sub]
            change T ((T ^ m) x.1) - (TK ((TK ^ m) x)).1 =
              T ((T ^ m) x.1) - T ((TK ^ m) x).1 + (T ((TK ^ m) x).1 - (TK ((TK ^ m) x)).1)
            abel
          rw [h1]
          have hT_L : ∀ y ∈ L, T y = 0 := by
            intro y hy
            rw [Submodule.mem_span_singleton] at hy
            rcases hy with ⟨c, rfl⟩
            rw [map_smul, hTe₀, smul_zero]
          rw [hT_L _ (ihm x), zero_add]
          -- `T y - K.orthogonalProjectionOnto (T y) ∈ Kᗮ = L`
          have hproj_mem : ∀ z : E, z - (K.orthogonalProjectionOnto z).1 ∈ Kᗮ := fun z =>
            Submodule.sub_starProjection_mem_orthogonal z
          have hKorth : Kᗮ = L := Submodule.orthogonal_orthogonal L
          rw [← hKorth]
          exact hproj_mem (T ((TK ^ m) x).1)
      ext x
      have hmemL : (T ^ n) x.1 - ((TK ^ n) x).1 ∈ L := hdiff_mem n x
      rw [hn] at hmemL
      simp only [ContinuousLinearMap.zero_apply, zero_sub, neg_mem_iff] at hmemL
      have hmemK : ((TK ^ n) x).1 ∈ K := ((TK ^ n) x).2
      have h0 : ((TK ^ n) x).1 = 0 := by
        have hbot : L ⊓ K = ⊥ := L.isCompl_orthogonal.inf_eq_bot
        have hmem_inf : ((TK ^ n) x).1 ∈ L ⊓ K := ⟨hmemL, hmemK⟩
        rw [hbot] at hmem_inf
        exact (Submodule.mem_bot ℂ).mp hmem_inf
      exact h0
    obtain ⟨bK, hbK⟩ := ih hK_dim TK hTK_nilp
    let b := prependOrthonormalBasis e₀ he₀_norm bK hdim
    refine ⟨b, fun i j hji => ?_⟩
    revert hji
    refine Fin.cases ?_ ?_ j
    · intro _
      rw [prependOrthonormalBasis_zero, hTe₀, inner_zero_right]
    · intro j'
      refine Fin.cases ?_ ?_ i
      · intro hji
        exfalso
        simp only [Fin.val_succ, Fin.val_zero] at hji
        omega
      · intro i' hji
        simp only [Fin.val_succ] at hji
        have hji' : j'.1 ≤ i'.1 := by omega
        rw [prependOrthonormalBasis_succ, prependOrthonormalBasis_succ]
        have hproj := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bK i') (T (bK j').1)
        rw [← hproj]
        exact hbK i' j' hji'

/-- Strictly upper triangular operators on a `d`-dimensional space are nilpotent of index `≤ d`. -/
lemma pow_eq_zero_of_strictUpperTri {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ E)
    {N : E →L[ℂ] E} (hN : ∀ i j : Fin d, j.1 ≤ i.1 → inner ℂ (b i) (N (b j)) = 0) :
    N ^ d = 0 := by
  -- Show by induction on `k` that for every `j`, `inner ℂ (b i) ((N ^ k) (b j)) = 0` when `j < i + k`.
  have hshift : ∀ (k : ℕ) (i j : Fin d), j.1 < i.1 + k →
      inner ℂ (b i) ((N ^ k) (b j)) = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      simp only [pow_zero, ContinuousLinearMap.one_apply, add_zero] at hij ⊢
      exact b.orthonormal.2 (by intro h; rw [h] at hij; exact lt_irrefl _ hij)
    | succ m ih =>
      intro i j hij
      rw [pow_succ']
      change inner ℂ (b i) (N ((N ^ m) (b j))) = 0
      rw [← b.sum_repr ((N ^ m) (b j)), map_sum, inner_sum]
      apply Finset.sum_eq_zero
      intro l _
      rw [map_smul, inner_smul_right]
      by_cases hli : l.1 ≤ i.1
      · rw [hN i l hli, mul_zero]
      · have hjl : j.1 < l.1 + m := by omega
        have hrepr : b.repr ((N ^ m) (b j)) l = inner ℂ (b l) ((N ^ m) (b j)) :=
          b.repr_apply_apply _ l
        rw [hrepr, ih l j hjl, zero_mul]
  ext x
  rw [← b.sum_repr x, map_sum, ContinuousLinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  suffices h0 : (N ^ d) (b j) = 0 by rw [h0, smul_zero]
  rw [← b.sum_repr ((N ^ d) (b j))]
  apply Finset.sum_eq_zero
  intro i _
  rw [b.repr_apply_apply, hshift d i j (by omega), zero_smul]

/-- **Step 2 of Proposition 5.1 (Cyclic perturbation of a nilpotent operator)**:
Every nilpotent operator `T` on a finite-dimensional nontrivial complex Hilbert space `E`
can be approximated within `ε > 0` by a cyclic nilpotent operator `N` on `E`. -/
theorem exists_cyclicNilpotent_near {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E]
    {T : E →L[ℂ] E} (hT : ∃ n : ℕ, T ^ n = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : E →L[ℂ] E, IsCyclicNilpotent N ∧ ‖N - T‖ < ε := by
  set d := Module.finrank ℂ E
  have hd_pos : 0 < d := Module.finrank_pos
  obtain ⟨b, hb⟩ := exists_schur_basis_of_nilpotent d rfl T hT
  -- Choose superdiagonal perturbations `δ k` of norm `< ε` so `⟪b k, (T + P) (b (k+1))⟫ ≠ 0`.
  let δ : Fin (d - 1) → ℂ := fun k =>
    if inner ℂ (b ⟨k.1, by omega⟩) (T (b ⟨k.1 + 1, by omega⟩)) = 0 then ((ε / 2 : ℝ) : ℂ) else 0
  have hδ_norm : ∀ k : Fin (d - 1), ‖δ k‖ ≤ ε / 2 := by
    intro k
    dsimp only [δ]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · simp; positivity
  let P : E →L[ℂ] E :=
    ∑ k : Fin (d - 1), δ k • ContinuousLinearMap.smulRight (innerSL ℂ (b ⟨k.1 + 1, by omega⟩))
      (b ⟨k.1, by omega⟩)
  let N : E →L[ℂ] E := T + P
  have hbo_ite : ∀ i j : Fin d, inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hP_basis : ∀ j : Fin d,
      P (b j) = if h : 0 < j.1 then δ ⟨j.1 - 1, by omega⟩ • b ⟨j.1 - 1, by omega⟩ else 0 := by
    intro j
    simp only [P, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      hbo_ite]
    split_ifs with hj
    · rw [Finset.sum_eq_single (⟨j.1 - 1, by omega⟩ : Fin (d - 1))]
      · have heq : (⟨(j.1 - 1) + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
        simp [heq]
      · intro k _ hk
        have hne : (⟨k.1 + 1, by omega⟩ : Fin d) ≠ j := by
          intro h; apply hk; apply Fin.ext; dsimp
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Finset.sum_eq_zero
      intro k _
      have hne : (⟨k.1 + 1, by omega⟩ : Fin d) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne]
  -- Norm bound `‖P‖ ≤ ε / 2 < ε`
  have hP_norm : ‖P‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound P (by positivity)
    intro x
    have hPx : P x = ∑ j : Fin d, b.repr x j • P (b j) := by
      conv_lhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul]
    have hPx_norm_sq : ‖P x‖ ^ 2 ≤ (ε / 2) ^ 2 * ‖x‖ ^ 2 := by
      rw [hPx, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin d,
          b.repr (∑ j : Fin d, b.repr x j • P (b j)) i =
          if h : i.1 + 1 < d then b.repr x ⟨i.1 + 1, h⟩ * δ ⟨i.1, by omega⟩ else 0 := by
        intro i
        rw [b.repr_apply_apply, inner_sum]
        simp_rw [inner_smul_right, hP_basis]
        split_ifs with hi
        · rw [Finset.sum_eq_single (⟨i.1 + 1, hi⟩ : Fin d)]
          · have hpos : 0 < (⟨i.1 + 1, hi⟩ : Fin d).1 := Nat.succ_pos i.1
            simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel, inner_smul_right, hbo_ite,
              ite_true, mul_one]
          · intro j _ hj
            split_ifs with hj0
            · rw [inner_smul_right, hbo_ite]
              have hne : i ≠ ⟨j.1 - 1, by omega⟩ := by
                intro h; apply hj; apply Fin.ext; dsimp
                have := congrArg Fin.val h; dsimp at this; omega
              simp [hne]
            · simp
          · intro h; exact absurd (Finset.mem_univ _) h
        · apply Finset.sum_eq_zero
          intro j _
          split_ifs with hj0
          · rw [inner_smul_right, hbo_ite]
            have hne : i ≠ ⟨j.1 - 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [hne]
          · simp
      simp_rw [hcoord]
      have hnorm_x : ‖x‖ ^ 2 = ∑ j : Fin d, ‖b.repr x j‖ ^ 2 := by
        rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
      rw [hnorm_x, Finset.mul_sum]
      -- Bound each term by `(ε / 2)^2 * ‖b.repr x (i + 1)‖^2`, then reindex sum.
      have hle_sum : ∑ i : Fin d,
            ‖if h : i.1 + 1 < d then b.repr x ⟨i.1 + 1, h⟩ * δ ⟨i.1, by omega⟩ else 0‖ ^ 2 ≤
          ∑ i : Fin d,
            if h : i.1 + 1 < d then (ε / 2) ^ 2 * ‖b.repr x ⟨i.1 + 1, h⟩‖ ^ 2 else 0 := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with hi
        · rw [norm_mul, mul_pow, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq' (by linarith [norm_nonneg (δ ⟨i.1, by omega⟩), hε]) (hδ_norm _))
            (sq_nonneg _)
        · simp
      have hreindex : ∑ i : Fin d,
            (if h : i.1 + 1 < d then (ε / 2) ^ 2 * ‖b.repr x ⟨i.1 + 1, h⟩‖ ^ 2 else 0) ≤
          ∑ j : Fin d, (ε / 2) ^ 2 * ‖b.repr x j‖ ^ 2 := by
        have hstep : ∀ i : Fin d,
            (if h : i.1 + 1 < d then (ε / 2) ^ 2 * ‖b.repr x ⟨i.1 + 1, h⟩‖ ^ 2 else 0) =
            ∑ j : Fin d, if j.1 = i.1 + 1 then (ε / 2) ^ 2 * ‖b.repr x j‖ ^ 2 else 0 := by
          intro i
          split_ifs with hi
          · rw [Finset.sum_eq_single (⟨i.1 + 1, hi⟩ : Fin d)]
            · simp
            · intro j _ hj
              have hne : j.1 ≠ i.1 + 1 := fun h => hj (Fin.ext h)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · symm; apply Finset.sum_eq_zero; intro j _
            have hne : j.1 ≠ i.1 + 1 := by omega
            simp [hne]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : 0 < j.1
        · rw [Finset.sum_eq_single (⟨j.1 - 1, by omega⟩ : Fin d)]
          · rw [if_pos (by dsimp; omega)]
          · intro i _ hi
            have hne : j.1 ≠ i.1 + 1 := by
              intro h; apply hi; apply Fin.ext; dsimp; omega
            rw [if_neg hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · positivity
          · intro i _
            have hne : j.1 ≠ i.1 + 1 := by omega
            simp [hne]
      exact hle_sum.trans hreindex
    have hnn : 0 ≤ (ε / 2) * ‖x‖ := by positivity
    rw [← mul_pow] at hPx_norm_sq
    nlinarith [norm_nonneg (P x)]
  -- `N` is strictly upper triangular in `b`
  have hN_upper : ∀ i j : Fin d, j.1 ≤ i.1 → inner ℂ (b i) (N (b j)) = 0 := by
    intro i j hji
    change inner ℂ (b i) (T (b j) + P (b j)) = 0
    rw [inner_add_right, hb i j hji, zero_add, hP_basis j]
    split_ifs with hj
    · rw [inner_smul_right, hbo_ite]
      have hne : i ≠ ⟨j.1 - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne]
    · simp
  -- Superdiagonal entries of `N` are nonzero
  have hN_super : ∀ k : Fin (d - 1),
      inner ℂ (b ⟨k.1, by omega⟩) (N (b ⟨k.1 + 1, by omega⟩)) ≠ 0 := by
    intro k
    change inner ℂ (b ⟨k.1, by omega⟩) (T (b ⟨k.1 + 1, by omega⟩) + P (b ⟨k.1 + 1, by omega⟩)) ≠ 0
    rw [inner_add_right, hP_basis ⟨k.1 + 1, by omega⟩]
    have hpos : 0 < (⟨k.1 + 1, by omega⟩ : Fin d).1 := Nat.succ_pos k.1
    simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel, inner_smul_right, hbo_ite, ite_true, mul_one]
    dsimp only [δ]
    split_ifs with h0
    · rw [h0, zero_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    · rwa [add_zero]
  -- Prove `N` is cyclic using `v = b ⟨d - 1, _⟩`
  have hN_nilp : N ^ d = 0 := pow_eq_zero_of_strictUpperTri b hN_upper
  have hN_cyclic : ∃ v : E, Submodule.span ℂ (Set.range (fun k : ℕ => (N ^ k) v)) = ⊤ := by
    let v : E := b ⟨d - 1, by omega⟩
    refine ⟨v, ?_⟩
    set S := Submodule.span ℂ (Set.range (fun k : ℕ => (N ^ k) v))
    -- Key triangular structure of `(N ^ m) v` for `m < d`:
    -- 1. `inner ℂ (b i) ((N ^ m) v) = 0` for `i.1 > d - 1 - m`
    -- 2. `inner ℂ (b ⟨d - 1 - m, _⟩) ((N ^ m) v) ≠ 0`
    have horbit : ∀ m : ℕ, (hm : m < d) →
        (∀ i : Fin d, d - 1 - m < i.1 → inner ℂ (b i) ((N ^ m) v) = 0) ∧
        inner ℂ (b ⟨d - 1 - m, by omega⟩) ((N ^ m) v) ≠ 0 := by
      intro m
      induction m with
      | zero =>
        intro hm
        constructor
        · intro i hi
          simp only [pow_zero, ContinuousLinearMap.one_apply, v, hbo_ite]
          have hne : i ≠ ⟨d - 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
        · simp only [pow_zero, ContinuousLinearMap.one_apply, Nat.sub_zero, v, hbo_ite, ite_true]
          exact one_ne_zero
      | succ m ihm =>
        intro hm
        obtain ⟨hzero, hne⟩ := ihm (by omega)
        constructor
        · intro i hi
          rw [pow_succ']
          change inner ℂ (b i) (N ((N ^ m) v)) = 0
          rw [← b.sum_repr ((N ^ m) v), map_sum, inner_sum]
          apply Finset.sum_eq_zero
          intro l _
          rw [map_smul, inner_smul_right, b.repr_apply_apply]
          by_cases hli : l.1 ≤ i.1
          · rw [hN_upper i l hli, mul_zero]
          · rw [hzero l (by omega), zero_mul]
        · rw [pow_succ']
          change inner ℂ (b ⟨d - 1 - (m + 1), by omega⟩) (N ((N ^ m) v)) ≠ 0
          rw [← b.sum_repr ((N ^ m) v), map_sum, inner_sum]
          rw [Finset.sum_eq_single (⟨d - 1 - m, by omega⟩ : Fin d)]
          · rw [map_smul, inner_smul_right, b.repr_apply_apply]
            have hidx : (⟨d - 1 - m, by omega⟩ : Fin d) = ⟨(d - 1 - (m + 1)) + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]
            exact mul_ne_zero (by rwa [← hidx]) (hN_super ⟨d - 1 - (m + 1), by omega⟩)
          · intro l _ hl
            rw [map_smul, inner_smul_right, b.repr_apply_apply]
            by_cases hlt : d - 1 - m < l.1
            · rw [hzero l hlt, zero_mul]
            · have hle : l.1 ≤ d - 1 - (m + 1) := by
                have hne_val : l.1 ≠ d - 1 - m := fun h => hl (Fin.ext h)
                omega
              rw [hN_upper ⟨d - 1 - (m + 1), by omega⟩ l hle, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
    -- Show by strong induction on `r : ℕ` (for `r < d`) that `b ⟨r, _⟩ ∈ S`!
    have hbasis_mem : ∀ r : ℕ, (hr : r < d) → b ⟨r, hr⟩ ∈ S := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ihr =>
        intro hr
        set m := d - 1 - r
        have hm : m < d := by omega
        have hrm : d - 1 - m = r := by omega
        obtain ⟨hzero, hne⟩ := horbit m hm
        have hNm_mem : (N ^ m) v ∈ S := Submodule.subset_span ⟨m, rfl⟩
        -- Expand `(N ^ m) v = ∑_{i ≤ r} c_i • b i`
        have hexp : (N ^ m) v =
            b.repr ((N ^ m) v) ⟨r, hr⟩ • b ⟨r, hr⟩ +
            ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < r),
              b.repr ((N ^ m) v) i • b i := by
          conv_lhs => rw [← b.sum_repr ((N ^ m) v)]
          have hpart : ∑ i : Fin d, b.repr ((N ^ m) v) i • b i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 ≤ r),
                b.repr ((N ^ m) v) i • b i := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro i _ hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
            rw [b.repr_apply_apply, hzero i (by omega), zero_smul]
          rw [hpart]
          have hsplit : Finset.univ.filter (fun i : Fin d => i.1 ≤ r) =
              insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin d => i.1 < r)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          rw [hsplit, Finset.sum_insert]
          simp
        have hlow_mem : (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < r),
            b.repr ((N ^ m) v) i • b i) ∈ S := by
          apply S.sum_mem
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact S.smul_mem _ (ihr i.1 hi i.2)
        have hterm_mem : b.repr ((N ^ m) v) ⟨r, hr⟩ • b ⟨r, hr⟩ ∈ S := by
          have heq : b.repr ((N ^ m) v) ⟨r, hr⟩ • b ⟨r, hr⟩ =
              (N ^ m) v - ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < r),
                b.repr ((N ^ m) v) i • b i :=
            eq_sub_of_add_eq hexp.symm
          rw [heq]
          exact S.sub_mem hNm_mem hlow_mem
        have hc_ne : b.repr ((N ^ m) v) ⟨r, hr⟩ ≠ 0 := by
          rw [b.repr_apply_apply]
          have hfin : (⟨r, hr⟩ : Fin d) = ⟨d - 1 - m, by omega⟩ := Fin.ext hrm.symm
          rwa [hfin]
        have hbr : b ⟨r, hr⟩ = (b.repr ((N ^ m) v) ⟨r, hr⟩)⁻¹ •
            (b.repr ((N ^ m) v) ⟨r, hr⟩ • b ⟨r, hr⟩) := by
          rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        rw [hbr]
        exact S.smul_mem _ hterm_mem
    rw [eq_top_iff]
    intro x _
    rw [← b.sum_repr x]
    exact S.sum_mem fun i _ => S.smul_mem _ (hbasis_mem i.1 i.2)
  refine ⟨N, ⟨⟨d, hN_nilp⟩, hN_cyclic⟩, ?_⟩
  have hsub : N - T = P := by dsimp only [N]; abel
  rw [hsub]
  linarith

end SchurNilpotent

end SpectraTransitive
