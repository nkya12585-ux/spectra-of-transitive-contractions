import SpectraTransitive.Defs
import SpectraTransitive.Coupling
import SpectraTransitive.AuxBlocks
import SpectraTransitive.InductiveLimit
import SpectraTransitive.MarkedSeparation
import SpectraTransitive.ExternalTheorems
import SpectraTransitive.HilbertTransfer
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Appendix B: Elementary Runge-Free Construction for `[0, 1]`

This module formalizes Appendix B (Proposition B.1) of
*Spectra of Transitive Contractions and Halmos's Third Problem*:
1. `interval_poly_lifts`: polynomial lifts `q_U(z) = p_U(z) (1 - z^d)^N` on `[0, 1]`
   with uniform `polyLipConst 1` and `polyLipConst 3` bounds.
2. `interval_extension_step`: one finite cyclic-nilpotent extension combining
   `claude_coupling`, `interval_poly_lifts`, `auxBlock_exists`, and a small rank-one
   coupling `L(x, y) = (0, θ ℓ_B(x) v_W)`.
3. Recursive tower `StageData` / `StepData`, inductive limit `InductiveHilbert`,
   compatible contractions `R m` converging in norm to `A`.
4. `prop_interval_direct_unconditional` and `prop_interval_direct` (assuming
   `RieszConnectedness H`).
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace BigOperators
open Filter Metric Set Polynomial ContinuousLinearMap

namespace SpectraTransitive

namespace DirectInterval

/-! ### Section 1: L2 Direct-Sum, Slot, and Polynomial Lipschitz Helpers -/

lemma clm_norm_smul {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (c : ℂ) (T : A →L[ℂ] A) : ‖c • T‖ = ‖c‖ * ‖T‖ :=
  norm_smul c T

lemma clm_norm_nonneg {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (T : A →L[ℂ] A) : 0 ≤ ‖T‖ :=
  norm_nonneg T

lemma clm_units_norm_pos {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [Nontrivial (A →L[ℂ] A)] (u : (A →L[ℂ] A)ˣ) : 0 < ‖(↑u : A →L[ℂ] A)‖ :=
  Units.norm_pos u

lemma clm_isUnit_add {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    (u : (A →L[ℂ] A)ˣ) (t : A →L[ℂ] A) (h : ‖t‖ < ‖(↑u⁻¹ : A →L[ℂ] A)‖⁻¹) :
    IsUnit ((u : A →L[ℂ] A) + t) :=
  (u.add t h).isUnit

lemma clm_norm_add_le {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (S T : A →L[ℂ] A) : ‖S + T‖ ≤ ‖S‖ + ‖T‖ :=
  norm_add_le S T

lemma clm_norm_le_sub_add {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (X Y : A →L[ℂ] A) : ‖X‖ ≤ ‖X - Y‖ + ‖Y‖ := by
  have h := norm_add_le (X - Y) Y
  rwa [sub_add_cancel] at h

lemma clm_norm_sub_le_trans {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (X Y Z : A →L[ℂ] A) : ‖X - Z‖ ≤ ‖X - Y‖ + ‖Y - Z‖ := by
  have h := norm_add_le (X - Y) (Y - Z)
  rwa [sub_add_sub_cancel] at h

lemma clm_poly_lipschitz {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    {X Y : A →L[ℂ] A} {R : ℝ} (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) (p : Polynomial ℂ) :
    ‖Polynomial.aeval X p - Polynomial.aeval Y p‖ ≤ polyLipConst R p * ‖X - Y‖ :=
  poly_lipschitz hX hY p

/-- The L2 direct sum `(E^⊕D) ⊕ ℂ^ℓ` used at each extension step. -/
abbrev ExtSpace (E : Type*) (D ℓ : ℕ) :=
  WithLp 2 (PiLp 2 (fun _ : Fin D => E) × EuclideanSpace ℂ (Fin ℓ))

section ProductHelpers

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private lemma norm_le_of_sq_le {α β : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    {x : α} {y : β} {C : ℝ} (hC : 0 ≤ C) (h : ‖x‖ ^ 2 ≤ C ^ 2 * ‖y‖ ^ 2) :
    ‖x‖ ≤ C * ‖y‖ := by
  have h1 : ‖x‖ ^ 2 ≤ (C * ‖y‖) ^ 2 := by rw [mul_pow]; exact h
  have h2 : |‖x‖| ≤ |C * ‖y‖| := sq_le_sq.mp h1
  rwa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (mul_nonneg hC (norm_nonneg y))] at h2

/-- Block-diagonal operator `A ⊕ B` on `WithLp 2 (E × F)`. -/
def prodOp (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  LinearMap.mkContinuous
    { toFun := fun z => WithLp.toLp 2 (A z.fst, B z.snd)
      map_add' := fun z w => by
        apply WithLp.ofLp_injective 2
        exact Prod.ext (map_add A _ _) (map_add B _ _)
      map_smul' := fun c z => by
        apply WithLp.ofLp_injective 2
        exact Prod.ext (map_smul A c _) (map_smul B c _) }
    (max ‖A‖ ‖B‖)
    (fun z => by
      have hM : 0 ≤ max ‖A‖ ‖B‖ := le_trans (norm_nonneg A) (le_max_left _ _)
      apply norm_le_of_sq_le hM
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      have h1 : ‖A z.fst‖ ^ 2 ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖z.fst‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((A.le_opNorm z.fst).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
      have h2 : ‖B z.snd‖ ^ 2 ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖z.snd‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((B.le_opNorm z.snd).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2
      change ‖A z.fst‖ ^ 2 + ‖B z.snd‖ ^ 2 ≤ (max ‖A‖ ‖B‖) ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2)
      nlinarith)

@[simp] lemma prodOp_fst (A : E →L[ℂ] E) (B : F →L[ℂ] F) (z : WithLp 2 (E × F)) :
    (prodOp A B z).fst = A z.fst := rfl

@[simp] lemma prodOp_snd (A : E →L[ℂ] E) (B : F →L[ℂ] F) (z : WithLp 2 (E × F)) :
    (prodOp A B z).snd = B z.snd := rfl

lemma norm_prodOp_le (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    ‖prodOp A B‖ ≤ max ‖A‖ ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (le_trans (norm_nonneg A) (le_max_left _ _)) _

lemma norm_prodOp_zero_right (A : E →L[ℂ] E) :
    ‖prodOp A (0 : F →L[ℂ] F)‖ ≤ ‖A‖ := by
  have h := norm_prodOp_le A (0 : F →L[ℂ] F)
  rwa [norm_zero, max_eq_left (norm_nonneg A)] at h

lemma norm_prodOp_zero_left (B : F →L[ℂ] F) :
    ‖prodOp (0 : E →L[ℂ] E) B‖ ≤ ‖B‖ := by
  have h := norm_prodOp_le (0 : E →L[ℂ] E) B
  rwa [norm_zero, max_eq_right (norm_nonneg B)] at h

lemma prodOp_ext {S T : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)}
    (h1 : ∀ z, (S z).fst = (T z).fst) (h2 : ∀ z, (S z).snd = (T z).snd) : S = T := by
  ext z
  apply WithLp.ofLp_injective 2
  exact Prod.ext (h1 z) (h2 z)

@[simp] lemma prodOp_one : prodOp (1 : E →L[ℂ] E) (1 : F →L[ℂ] F) = 1 := by
  apply prodOp_ext <;> intro z <;> rfl

@[simp] lemma prodOp_zero : prodOp (0 : E →L[ℂ] E) (0 : F →L[ℂ] F) = 0 := by
  apply prodOp_ext <;> intro z <;> rfl

lemma prodOp_add (A₁ A₂ : E →L[ℂ] E) (B₁ B₂ : F →L[ℂ] F) :
    prodOp (A₁ + A₂) (B₁ + B₂) = prodOp A₁ B₁ + prodOp A₂ B₂ := by
  apply prodOp_ext <;> intro z <;> simp

lemma prodOp_sub (A₁ A₂ : E →L[ℂ] E) (B₁ B₂ : F →L[ℂ] F) :
    prodOp (A₁ - A₂) (B₁ - B₂) = prodOp A₁ B₁ - prodOp A₂ B₂ := by
  apply prodOp_ext <;> intro z <;> simp

lemma prodOp_smul (c : ℂ) (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    prodOp (c • A) (c • B) = c • prodOp A B := by
  apply prodOp_ext <;> intro z <;> simp

lemma prodOp_mul (A₁ A₂ : E →L[ℂ] E) (B₁ B₂ : F →L[ℂ] F) :
    prodOp (A₁ * A₂) (B₁ * B₂) = prodOp A₁ B₁ * prodOp A₂ B₂ := by
  apply prodOp_ext <;> intro z <;> rfl

lemma prodOp_pow (A : E →L[ℂ] E) (B : F →L[ℂ] F) (k : ℕ) :
    (prodOp A B) ^ k = prodOp (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, prodOp_mul]

lemma prodOp_aeval (A : E →L[ℂ] E) (B : F →L[ℂ] F) (p : Polynomial ℂ) :
    Polynomial.aeval (prodOp A B) p = prodOp (Polynomial.aeval A p) (Polynomial.aeval B p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq, prodOp_add]
  | monomial n c =>
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      prodOp_pow, prodOp_smul]

lemma prodOp_adjoint [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    ContinuousLinearMap.adjoint (prodOp A B) =
      prodOp (ContinuousLinearMap.adjoint A) (ContinuousLinearMap.adjoint B) := by
  apply prodOp_ext
  · intro z
    refine ext_inner_right ℂ (fun x => ?_)
    have h := ContinuousLinearMap.adjoint_inner_left (prodOp A B) (WithLp.toLp 2 (x, (0 : F))) z
    have hA := ContinuousLinearMap.adjoint_inner_left A x z.fst
    change ⟪(ContinuousLinearMap.adjoint (prodOp A B) z).fst, x⟫_ℂ +
        ⟪(ContinuousLinearMap.adjoint (prodOp A B) z).snd, 0⟫_ℂ =
        ⟪z.fst, A x⟫_ℂ + ⟪z.snd, B 0⟫_ℂ at h
    simp only [map_zero, inner_zero_right, add_zero] at h
    exact h.trans hA.symm
  · intro z
    refine ext_inner_right ℂ (fun y => ?_)
    have h := ContinuousLinearMap.adjoint_inner_left (prodOp A B) (WithLp.toLp 2 ((0 : E), y)) z
    have hB := ContinuousLinearMap.adjoint_inner_left B y z.snd
    change ⟪(ContinuousLinearMap.adjoint (prodOp A B) z).fst, 0⟫_ℂ +
        ⟪(ContinuousLinearMap.adjoint (prodOp A B) z).snd, y⟫_ℂ =
        ⟪z.fst, A 0⟫_ℂ + ⟪z.snd, B y⟫_ℂ at h
    simp only [map_zero, inner_zero_right, zero_add] at h
    exact h.trans hB.symm

/-- Isometric inclusion of the left factor into `WithLp 2 (E × F)`. -/
def prodInl : E →ₗᵢ[ℂ] WithLp 2 (E × F) where
  toLinearMap :=
    { toFun := fun x => WithLp.toLp 2 (x, (0 : F))
      map_add' := fun x y => by apply WithLp.ofLp_injective 2; simp
      map_smul' := fun c x => by apply WithLp.ofLp_injective 2; simp }
  norm_map' x := by
    change ‖WithLp.toLp 2 (x, (0 : F))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (x, (0 : F))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (x, (0 : F))), norm_nonneg x]

/-- Isometric inclusion of the right factor into `WithLp 2 (E × F)`. -/
def prodInr : F →ₗᵢ[ℂ] WithLp 2 (E × F) where
  toLinearMap :=
    { toFun := fun y => WithLp.toLp 2 ((0 : E), y)
      map_add' := fun x y => by apply WithLp.ofLp_injective 2; simp
      map_smul' := fun c x => by apply WithLp.ofLp_injective 2; simp }
  norm_map' y := by
    change ‖WithLp.toLp 2 ((0 : E), y)‖ = ‖y‖
    have hsq : ‖WithLp.toLp 2 ((0 : E), y)‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : E), y)), norm_nonneg y]

@[simp] lemma prodInl_fst (x : E) : (prodInl (F := F) x).fst = x := rfl
@[simp] lemma prodInl_snd (x : E) : (prodInl (F := F) x).snd = 0 := rfl
@[simp] lemma prodInr_fst (y : F) : (prodInr (E := E) y).fst = 0 := rfl
@[simp] lemma prodInr_snd (y : F) : (prodInr (E := E) y).snd = y := rfl

lemma prodInl_inner_prodInr (x : E) (y : F) :
    ⟪prodInl (F := F) x, prodInr (E := E) y⟫_ℂ = 0 := by
  simp [WithLp.prod_inner_apply]

lemma prodOp_prodInl (A : E →L[ℂ] E) (B : F →L[ℂ] F) (x : E) :
    prodOp A B (prodInl x) = prodInl (A x) := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext rfl (map_zero B)

lemma prodOp_prodInr (A : E →L[ℂ] E) (B : F →L[ℂ] F) (y : F) :
    prodOp A B (prodInr y) = prodInr (B y) := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (map_zero A) rfl

omit [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] in
lemma norm_fst_le (z : WithLp 2 (E × F)) : ‖z.fst‖ ≤ ‖z‖ := by
  have hsq : ‖z.fst‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖z.snd‖]
  nlinarith [norm_nonneg z.fst, norm_nonneg z]

lemma piBlockDiag_sub (s t : E →L[ℂ] E) (D : ℕ) :
    piBlockDiag (s - t) D = piBlockDiag s D - piBlockDiag t D := by
  ext v j; simp

lemma piBlockDiag_adjoint [CompleteSpace E] (t : E →L[ℂ] E) (D : ℕ) :
    ContinuousLinearMap.adjoint (piBlockDiag t D) =
      piBlockDiag (ContinuousLinearMap.adjoint t) D := by
  ext v j
  refine ext_inner_right ℂ (fun x => ?_)
  have h := ContinuousLinearMap.adjoint_inner_left (piBlockDiag t D) (singleSlot D j x) v
  rw [PiLp.inner_apply, PiLp.inner_apply] at h
  have hL : ∑ i : Fin D, ⟪(ContinuousLinearMap.adjoint (piBlockDiag t D) v) i, (singleSlot D j x) i⟫_ℂ =
      ⟪(ContinuousLinearMap.adjoint (piBlockDiag t D) v) j, x⟫_ℂ := by
    rw [Finset.sum_eq_single j]
    · simp [singleSlot_apply]
    · intro i _ hij; simp [singleSlot_apply, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hR : ∑ i : Fin D, ⟪v i, (piBlockDiag t D (singleSlot D j x)) i⟫_ℂ = ⟪v j, t x⟫_ℂ := by
    rw [Finset.sum_eq_single j]
    · simp [singleSlot_apply]
    · intro i _ hij; simp [singleSlot_apply, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hL, hR] at h
  exact h.trans (ContinuousLinearMap.adjoint_inner_left t x (v j)).symm

/-- Isometric inclusion into slot `k : Fin D` of `PiLp 2 (fun _ : Fin D => E)`. -/
def slotIn (D : ℕ) (k : Fin D) : E →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin D => E) where
  toLinearMap :=
    { toFun := singleSlot D k
      map_add' := singleSlot_add D k
      map_smul' := singleSlot_smul D k }
  norm_map' x := by
    change ‖singleSlot D k x‖ = ‖x‖
    have hsq : ‖singleSlot D k x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single k]
      · simp [singleSlot_apply]
      · intro j _ hjk; simp [singleSlot_apply, hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    nlinarith [norm_nonneg (singleSlot D k x), norm_nonneg x]

@[simp] lemma slotIn_apply (D : ℕ) (k : Fin D) (x : E) :
    slotIn D k x = singleSlot D k x := rfl

lemma slotIn_inner_of_ne (D : ℕ) {k₁ k₂ : Fin D} (hne : k₁ ≠ k₂) (x y : E) :
    ⟪slotIn D k₁ x, slotIn D k₂ y⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro j _
  simp only [slotIn_apply, singleSlot_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hne
  · simp
  · simp
  · simp

lemma adjoint_prodInl_comp_slotIn [CompleteSpace E] [CompleteSpace F]
    (D : ℕ) (k : Fin D) (z : WithLp 2 (PiLp 2 (fun _ : Fin D => E) × F)) :
    ContinuousLinearMap.adjoint ((prodInl (F := F)).comp (slotIn D k)).toContinuousLinearMap z =
      z.fst k := by
  refine ext_inner_right ℂ (fun x => ?_)
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪z.fst, singleSlot D k x⟫_ℂ + ⟪z.snd, (0 : F)⟫_ℂ = ⟪z.fst k, x⟫_ℂ
  rw [inner_zero_right, add_zero, PiLp.inner_apply, Finset.sum_eq_single k]
  · simp [singleSlot_apply]
  · intro j _ hjk; simp [singleSlot_apply, hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Diagonal embedding `x ↦ (1/√2)(slot_0(x) + slot_{D-1}(x), 0)`. -/
def slotDiagEmbed (D : ℕ) (hD : 2 ≤ D) :
    E →ₗᵢ[ℂ] WithLp 2 (PiLp 2 (fun _ : Fin D => E) × F) where
  toLinearMap :=
    { toFun := fun x =>
        prodInl ((1 / Real.sqrt 2 : ℂ) •
          (singleSlot D ⟨0, by omega⟩ x + singleSlot D ⟨D - 1, by omega⟩ x))
      map_add' := fun x y => by
        simp only [singleSlot_add, ← map_add, ← smul_add]
        congr 2; abel
      map_smul' := fun c x => by
        simp only [singleSlot_smul, RingHom.id_apply, ← smul_add, smul_comm c, map_smul] }
  norm_map' x := by
    change ‖prodInl (F := F) ((1 / Real.sqrt 2 : ℂ) •
      (singleSlot D ⟨0, by omega⟩ x + singleSlot D ⟨D - 1, by omega⟩ x))‖ = ‖x‖
    rw [prodInl.norm_map, norm_smul]
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hscalar : ‖(1 / Real.sqrt 2 : ℂ)‖ = 1 / Real.sqrt 2 := by
      have : (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hscalar]
    have hne : (⟨0, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have horth : ⟪singleSlot D ⟨0, by omega⟩ x, singleSlot D ⟨D - 1, by omega⟩ x⟫_ℂ = 0 :=
      slotIn_inner_of_ne D hne x x
    have hsq : ‖singleSlot D ⟨0, by omega⟩ x + singleSlot D ⟨D - 1, by omega⟩ x‖ ^ 2 =
        2 * ‖x‖ ^ 2 := by
      rw [@norm_add_sq ℂ, horth]
      have h0 : ‖singleSlot D ⟨0, by omega⟩ x‖ = ‖x‖ := (slotIn D ⟨0, by omega⟩).norm_map x
      have h1 : ‖singleSlot D ⟨D - 1, by omega⟩ x‖ = ‖x‖ := (slotIn D ⟨D - 1, by omega⟩).norm_map x
      rw [h0, h1]
      simp; ring
    have hnorm : ‖singleSlot D ⟨0, by omega⟩ x + singleSlot D ⟨D - 1, by omega⟩ x‖ =
        Real.sqrt 2 * ‖x‖ := by
      have hsq2 : (Real.sqrt 2 * ‖x‖) ^ 2 = 2 * ‖x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [norm_nonneg (singleSlot D ⟨0, by omega⟩ x + singleSlot D ⟨D - 1, by omega⟩ x),
        mul_nonneg hsqrt_pos.le (norm_nonneg x)]
    rw [hnorm, ← mul_assoc, one_div_mul_cancel hsqrt_pos.ne', one_mul]

lemma prodOp_piBlockDiag_slotDiagEmbed (D : ℕ) (hD : 2 ≤ D)
    (X : E →L[ℂ] E) (W : F →L[ℂ] F) (x : E) :
    prodOp (piBlockDiag X D) W (slotDiagEmbed (F := F) D hD x) =
      slotDiagEmbed (F := F) D hD (X x) := by
  change prodOp (piBlockDiag X D) W
      (prodInl ((1 / Real.sqrt 2 : ℂ) •
        (singleSlot D ⟨0, by omega⟩ x + singleSlot D ⟨D - 1, by omega⟩ x))) =
    prodInl ((1 / Real.sqrt 2 : ℂ) •
        (singleSlot D ⟨0, by omega⟩ (X x) + singleSlot D ⟨D - 1, by omega⟩ (X x)))
  rw [prodOp_prodInl, map_smul, map_add]
  apply congrArg (prodInl (F := F))
  apply congrArg ((1 / Real.sqrt 2 : ℂ) • ·)
  ext j
  simp only [PiLp.add_apply, piBlockDiag_apply, singleSlot_apply]
  split_ifs <;> simp

end ProductHelpers

section PolyLipHelpers

/-- Weighted `ℓ¹` coefficient sum `∑_k ‖p.coeff k‖ R^k`. -/
def polyAbsSum (R : ℝ) (p : Polynomial ℂ) : ℝ :=
  ∑ k ∈ p.support, ‖p.coeff k‖ * R ^ k

lemma polyAbsSum_nonneg {R : ℝ} (hR : 0 ≤ R) (p : Polynomial ℂ) :
    0 ≤ polyAbsSum R p :=
  Finset.sum_nonneg (fun _ _ => by positivity)

lemma polyAbsSum_eq_sum_of_subset {R : ℝ} {p : Polynomial ℂ} {s : Finset ℕ}
    (hs : p.support ⊆ s) :
    polyAbsSum R p = ∑ k ∈ s, ‖p.coeff k‖ * R ^ k := by
  apply Finset.sum_subset hs
  intro k _ hk
  rw [Polynomial.notMem_support_iff.mp hk, norm_zero, zero_mul]

lemma polyLipConst_eq_sum_of_subset {R : ℝ} {p : Polynomial ℂ} {s : Finset ℕ}
    (hs : p.support ⊆ s) :
    polyLipConst R p = ∑ k ∈ s, (k : ℝ) * ‖p.coeff k‖ * R ^ (k - 1) := by
  apply Finset.sum_subset hs
  intro k _ hk
  rw [Polynomial.notMem_support_iff.mp hk, norm_zero, mul_zero, zero_mul]

lemma polyLipConst_add_le {R : ℝ} (hR : 0 ≤ R) (p q : Polynomial ℂ) :
    polyLipConst R (p + q) ≤ polyLipConst R p + polyLipConst R q := by
  classical
  let s := p.support ∪ q.support
  have hp : p.support ⊆ s := Finset.subset_union_left
  have hq : q.support ⊆ s := Finset.subset_union_right
  have hpq : (p + q).support ⊆ s := Polynomial.support_add
  rw [polyLipConst_eq_sum_of_subset hpq, polyLipConst_eq_sum_of_subset hp,
    polyLipConst_eq_sum_of_subset hq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [Polynomial.coeff_add]
  have htri : ‖p.coeff k + q.coeff k‖ ≤ ‖p.coeff k‖ + ‖q.coeff k‖ := norm_add_le _ _
  have hnn : 0 ≤ (k : ℝ) * R ^ (k - 1) := by positivity
  calc (k : ℝ) * ‖p.coeff k + q.coeff k‖ * R ^ (k - 1)
      = ‖p.coeff k + q.coeff k‖ * ((k : ℝ) * R ^ (k - 1)) := by ring
    _ ≤ (‖p.coeff k‖ + ‖q.coeff k‖) * ((k : ℝ) * R ^ (k - 1)) :=
        mul_le_mul_of_nonneg_right htri hnn
    _ = (k : ℝ) * ‖p.coeff k‖ * R ^ (k - 1) + (k : ℝ) * ‖q.coeff k‖ * R ^ (k - 1) := by ring

lemma polyLipConst_sum_le {ι : Type*} {R : ℝ} (hR : 0 ≤ R) (s : Finset ι)
    (f : ι → Polynomial ℂ) :
    polyLipConst R (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyLipConst R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyLipConst]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyLipConst_add_le hR (f a) _).trans (add_le_add le_rfl ih)

private lemma nat_add_mul_pow_sub_one (n j : ℕ) (R : ℝ) :
    ((n + j : ℕ) : ℝ) * R ^ (n + j - 1) =
      (n : ℝ) * R ^ (n - 1) * R ^ j + R ^ n * ((j : ℝ) * R ^ (j - 1)) := by
  cases n with
  | zero => simp
  | succ n =>
    cases j with
    | zero => simp
    | succ j =>
      have h1 : n + 1 + (j + 1) - 1 = n + (j + 1) := by omega
      have h2 : n + (j + 1) = (n + 1) + j := by omega
      rw [h1, Nat.add_sub_cancel, Nat.add_sub_cancel]
      have hp1 : R ^ (n + (j + 1)) = R ^ n * R ^ (j + 1) := pow_add R n (j + 1)
      have hp2 : R ^ (n + (j + 1)) = R ^ (n + 1) * R ^ j := by rw [h2, pow_add]
      push_cast
      linear_combination ((n : ℝ) + 1) * hp1 + ((j : ℝ) + 1) * hp2

private lemma coeff_monomial_mul_eq (n : ℕ) (c : ℂ) (g : Polynomial ℂ) (k : ℕ) :
    (Polynomial.monomial n c * g).coeff k = if n ≤ k then c * g.coeff (k - n) else 0 := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp

lemma polyLipConst_monomial_mul_le {R : ℝ} (_hR : 0 ≤ R) (n : ℕ) (c : ℂ) (g : Polynomial ℂ) :
    polyLipConst R (Polynomial.monomial n c * g) ≤
      ((n : ℝ) * ‖c‖ * R ^ (n - 1)) * polyAbsSum R g +
      (‖c‖ * R ^ n) * polyLipConst R g := by
  classical
  have hsupp : (Polynomial.monomial n c * g).support ⊆ g.support.image (fun j => n + j) := by
    intro k hk
    rw [Polynomial.mem_support_iff, coeff_monomial_mul_eq] at hk
    split_ifs at hk with hnk
    · refine Finset.mem_image.mpr ⟨k - n, ?_, Nat.add_sub_of_le hnk⟩
      rw [Polynomial.mem_support_iff]
      intro h0; exact hk (by simp [h0])
    · exact absurd rfl hk
  rw [polyLipConst_eq_sum_of_subset hsupp,
    Finset.sum_image (fun a _ b _ hab => Nat.add_left_cancel hab)]
  rw [polyAbsSum, polyLipConst, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hcoeff : (Polynomial.monomial n c * g).coeff (n + j) = c * g.coeff j := by
    rw [coeff_monomial_mul_eq]
    simp
  rw [hcoeff, norm_mul]
  have hid := nat_add_mul_pow_sub_one n j R
  have heq : ((n + j : ℕ) : ℝ) * (‖c‖ * ‖g.coeff j‖) * R ^ (n + j - 1) =
      ((n : ℝ) * ‖c‖ * R ^ (n - 1)) * (‖g.coeff j‖ * R ^ j) +
      (‖c‖ * R ^ n) * ((j : ℝ) * ‖g.coeff j‖ * R ^ (j - 1)) := by
    linear_combination (‖c‖ * ‖g.coeff j‖) * hid
  exact le_of_eq heq

/-- Product rule for `polyLipConst`: `C_R(f g) ≤ C_R(f) ‖g‖_{1,R} + ‖f‖_{1,R} C_R(g)`. -/
lemma polyLipConst_mul_le {R : ℝ} (hR : 0 ≤ R) (f g : Polynomial ℂ) :
    polyLipConst R (f * g) ≤
      polyLipConst R f * polyAbsSum R g + polyAbsSum R f * polyLipConst R g := by
  conv_lhs => rw [f.as_sum_support, Finset.sum_mul]
  calc polyLipConst R (∑ n ∈ f.support, Polynomial.monomial n (f.coeff n) * g)
      ≤ ∑ n ∈ f.support, polyLipConst R (Polynomial.monomial n (f.coeff n) * g) :=
        polyLipConst_sum_le hR _ _
    _ ≤ ∑ n ∈ f.support,
          (((n : ℝ) * ‖f.coeff n‖ * R ^ (n - 1)) * polyAbsSum R g +
           (‖f.coeff n‖ * R ^ n) * polyLipConst R g) := by
        apply Finset.sum_le_sum
        intro n _
        exact polyLipConst_monomial_mul_le hR n (f.coeff n) g
    _ = polyLipConst R f * polyAbsSum R g + polyAbsSum R f * polyLipConst R g := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        rfl

end PolyLipHelpers

private lemma polyLipConst_X_sq_mul_mul_le {d : ℕ} {L R : ℝ} (hR : 1 ≤ R)
    (g p : Polynomial ℂ) (hpdeg : p.natDegree < d - 2)
    (hpcoeff : (∑ i ∈ p.support, ((i + 1 : ℕ) : ℝ) * ‖p.coeff i‖) ≤ L) :
    polyLipConst R (Polynomial.X ^ 2 * p * g) ≤
      ((d : ℝ) * L * R ^ d) * polyAbsSum R g + (L * R ^ d) * polyLipConst R g := by
  classical
  have hR0 : 0 ≤ R := by linarith
  have hRpow_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → R ^ k₁ ≤ R ^ k₂ :=
    fun h => pow_le_pow_right₀ hR h
  have hcoeff_sum : ∑ i ∈ p.support, ‖p.coeff i‖ ≤ L := by
    calc ∑ i ∈ p.support, ‖p.coeff i‖
        ≤ ∑ i ∈ p.support, ((i + 1 : ℕ) : ℝ) * ‖p.coeff i‖ := by
          apply Finset.sum_le_sum
          intro i _
          have h1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
          nlinarith [norm_nonneg (p.coeff i)]
      _ ≤ L := hpcoeff
  have hsupp : (Polynomial.X ^ 2 * p).support ⊆ p.support.image (fun i => 2 + i) := by
    intro k hk
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hk
    split_ifs at hk with h2k
    · refine Finset.mem_image.mpr ⟨k - 2, ?_, Nat.add_sub_of_le h2k⟩
      rwa [Polynomial.mem_support_iff]
    · exact absurd rfl hk
  have hcoeff2 : ∀ i : ℕ, (Polynomial.X ^ 2 * p).coeff (2 + i) = p.coeff i := by
    intro i
    rw [Polynomial.coeff_X_pow_mul']
    simp
  have habs_p : polyAbsSum R (Polynomial.X ^ 2 * p) ≤ L * R ^ d := by
    rw [polyAbsSum_eq_sum_of_subset hsupp,
      Finset.sum_image (fun a _ b _ hab => Nat.add_left_cancel hab)]
    have hstep1 : ∑ i ∈ p.support, ‖(Polynomial.X ^ 2 * p).coeff (2 + i)‖ * R ^ (2 + i) ≤
        ∑ i ∈ p.support, ‖p.coeff i‖ * R ^ d := by
      apply Finset.sum_le_sum
      intro i hi
      rw [hcoeff2 i]
      have hi_le : 2 + i ≤ d := by
        have := Polynomial.le_natDegree_of_mem_supp i hi; omega
      exact mul_le_mul_of_nonneg_left (hRpow_mono hi_le) (norm_nonneg _)
    have hstep2 : ∑ i ∈ p.support, ‖p.coeff i‖ * R ^ d ≤ L * R ^ d := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hcoeff_sum (by positivity)
    exact hstep1.trans hstep2
  have hlip_p : polyLipConst R (Polynomial.X ^ 2 * p) ≤ (d : ℝ) * L * R ^ d := by
    rw [polyLipConst_eq_sum_of_subset hsupp,
      Finset.sum_image (fun a _ b _ hab => Nat.add_left_cancel hab)]
    have hstep1 : ∑ i ∈ p.support,
        ((2 + i : ℕ) : ℝ) * ‖(Polynomial.X ^ 2 * p).coeff (2 + i)‖ * R ^ (2 + i - 1) ≤
        ∑ i ∈ p.support, (d : ℝ) * ‖p.coeff i‖ * R ^ d := by
      apply Finset.sum_le_sum
      intro i hi
      rw [hcoeff2 i]
      have hi_le : 2 + i ≤ d := by
        have := Polynomial.le_natDegree_of_mem_supp i hi; omega
      have h1 : ((2 + i : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hi_le
      have h2 : R ^ (2 + i - 1) ≤ R ^ d := hRpow_mono (by omega)
      have h3 : ((2 + i : ℕ) : ℝ) * ‖p.coeff i‖ ≤ (d : ℝ) * ‖p.coeff i‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      exact mul_le_mul h3 h2 (by positivity) (by positivity)
    have hstep2 : ∑ i ∈ p.support, (d : ℝ) * ‖p.coeff i‖ * R ^ d ≤ (d : ℝ) * L * R ^ d := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff_sum hd_nn) (by positivity)
    exact hstep1.trans hstep2
  calc polyLipConst R (Polynomial.X ^ 2 * p * g)
      ≤ polyLipConst R (Polynomial.X ^ 2 * p) * polyAbsSum R g +
        polyAbsSum R (Polynomial.X ^ 2 * p) * polyLipConst R g :=
        polyLipConst_mul_le hR0 _ _
    _ ≤ ((d : ℝ) * L * R ^ d) * polyAbsSum R g + (L * R ^ d) * polyLipConst R g :=
        add_le_add
          (mul_le_mul_of_nonneg_right hlip_p (polyAbsSum_nonneg hR0 g))
          (mul_le_mul_of_nonneg_right habs_p (polyLipConst_nonneg hR0 g))

/-! ### Section 2: Polynomial Lifts on `[0, 1]` -/

/-- Appendix B, *Polynomial lifts on the interval*:
For a cyclic nilpotent `t` on a finite-dimensional space `E` and any `a > 0`, there is a family
of lifts `q_U ∈ X² ℂ[X]` for `U ∈ nilpBall t` with `q_U(t) = U`, `sup_{[0,1]} |q_U| ≤ a`, and
uniformly bounded `polyLipConst 1` and `polyLipConst 3`. -/
theorem interval_poly_lifts {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {t : E →L[ℂ] E} (ht : IsCyclicNilpotent t)
    {a : ℝ} (ha : 0 < a) :
    ∃ (C₁ C₃ : ℝ), 0 ≤ C₁ ∧ 0 ≤ C₃ ∧
      ∀ U ∈ nilpBall t, ∃ q : Polynomial ℂ,
        Polynomial.aeval t q = U ∧
        Polynomial.X ^ 2 ∣ q ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, ‖q.eval (x : ℂ)‖ ≤ a) ∧
        polyLipConst 1 q ≤ C₁ ∧
        polyLipConst 3 q ≤ C₃ := by
  set d := Module.finrank ℂ E
  by_cases hd2 : d ≤ 2
  · refine ⟨0, 0, le_rfl, le_rfl, fun U hU => ?_⟩
    obtain ⟨p, hp0, _, hUeq, _⟩ := exists_poly_rep_le_L_const ht hU
    have hpz : p = 0 := hp0 hd2
    rw [hpz, map_zero, mul_zero] at hUeq
    refine ⟨0, by simp [hUeq], dvd_zero _, fun x _ => by simp [ha.le], by simp [polyLipConst],
      by simp [polyLipConst]⟩
  · have hd_gt2 : 2 < d := by omega
    set L : ℝ := L_const t
    have hL_ge1 : 1 ≤ L := one_le_L_const t
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
    -- Choose δ ∈ (0, 1) with L * δ^2 ≤ a.
    set δ : ℝ := min (1 / 2 : ℝ) (Real.sqrt (a / L))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos ha hL_pos))
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hLδ2 : L * δ ^ 2 ≤ a := by
      have h1 : δ ≤ Real.sqrt (a / L) := min_le_right _ _
      have h2 : δ ^ 2 ≤ a / L := by
        calc δ ^ 2 ≤ (Real.sqrt (a / L)) ^ 2 := pow_le_pow_left₀ hδ_pos.le h1 2
          _ = a / L := Real.sq_sqrt (div_nonneg ha.le hL_pos.le)
      calc L * δ ^ 2 ≤ L * (a / L) := mul_le_mul_of_nonneg_left h2 hL_pos.le
        _ = a := mul_div_cancel₀ a hL_pos.ne'
    -- Choose N so that L * (1 - δ^d)^N ≤ a.
    have hδd_pos : 0 < δ ^ d := pow_pos hδ_pos d
    have hδd_lt1 : δ ^ d < 1 := pow_lt_one₀ hδ_pos.le hδ_lt1 (by omega)
    have hbase_nn : 0 ≤ 1 - δ ^ d := by linarith
    have hbase_lt1 : 1 - δ ^ d < 1 := by linarith
    have htend : Tendsto (fun N : ℕ => L * (1 - δ ^ d) ^ N) atTop (𝓝 (L * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt1).const_mul L
    rw [mul_zero] at htend
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 a ha)
    have hLN : L * (1 - δ ^ d) ^ N ≤ a := (hN N le_rfl).le
    set g : Polynomial ℂ := (1 - Polynomial.X ^ d) ^ N
    set C₁ : ℝ := ((d : ℝ) * L * (1 : ℝ) ^ d) * polyAbsSum 1 g + (L * (1 : ℝ) ^ d) * polyLipConst 1 g
    set C₃ : ℝ := ((d : ℝ) * L * (3 : ℝ) ^ d) * polyAbsSum 3 g + (L * (3 : ℝ) ^ d) * polyLipConst 3 g
    have hC₁_nn : 0 ≤ C₁ := by
      have := polyAbsSum_nonneg (show (0 : ℝ) ≤ 1 by norm_num) g
      have := polyLipConst_nonneg (show (0 : ℝ) ≤ 1 by norm_num) g
      positivity
    have hC₃_nn : 0 ≤ C₃ := by
      have := polyAbsSum_nonneg (show (0 : ℝ) ≤ 3 by norm_num) g
      have := polyLipConst_nonneg (show (0 : ℝ) ≤ 3 by norm_num) g
      positivity
    refine ⟨C₁, C₃, hC₁_nn, hC₃_nn, fun U hU => ?_⟩
    obtain ⟨p, _, hpdeg, hUeq, hpcoeff⟩ := exists_poly_rep_le_L_const ht hU
    have hpdeg' : p.natDegree < d - 2 := hpdeg hd_gt2
    let q : Polynomial ℂ := Polynomial.X ^ 2 * p * g
    refine ⟨q, ?_, ?_, ?_,
      polyLipConst_X_sq_mul_mul_le le_rfl g p hpdeg' hpcoeff,
      polyLipConst_X_sq_mul_mul_le (by norm_num) g p hpdeg' hpcoeff⟩
    · -- aeval t q = U
      have htd : t ^ d = 0 := ht.pow_finrank_eq_zero
      have hgt : Polynomial.aeval t g = 1 := by
        simp [g, htd]
      simp only [q, map_mul, map_pow, Polynomial.aeval_X, hgt, mul_one, ← hUeq]
    · -- X ^ 2 ∣ q
      exact ⟨p * g, by simp [q, mul_assoc]⟩
    · -- sup_{[0,1]} |q| ≤ a
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x ≤ 1 := hx.2
      have hp_eval : ‖p.eval (x : ℂ)‖ ≤ L := by
        rw [Polynomial.eval_eq_sum]
        calc ‖∑ i ∈ p.support, p.coeff i * (x : ℂ) ^ i‖
            ≤ ∑ i ∈ p.support, ‖p.coeff i * (x : ℂ) ^ i‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ p.support, ((i + 1 : ℕ) : ℝ) * ‖p.coeff i‖ := by
              apply Finset.sum_le_sum
              intro i _
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0]
              have hpow : x ^ i ≤ 1 := pow_le_one₀ hx0 hx1
              have h1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
              nlinarith [norm_nonneg (p.coeff i)]
          _ ≤ L := hpcoeff
      have hq_norm : ‖q.eval (x : ℂ)‖ = x ^ 2 * ‖p.eval (x : ℂ)‖ * (1 - x ^ d) ^ N := by
        simp only [q, g, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X, norm_mul, norm_pow]
        have hx_norm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]
        have h1xd_nn : 0 ≤ 1 - x ^ d := by
          have : x ^ d ≤ 1 := pow_le_one₀ hx0 hx1
          linarith
        have h1xd : ‖(1 : ℂ) - (x : ℂ) ^ d‖ = 1 - x ^ d := by
          have heq : (1 : ℂ) - (x : ℂ) ^ d = ((1 - x ^ d : ℝ) : ℂ) := by push_cast; rfl
          rw [heq, Complex.norm_real, Real.norm_of_nonneg h1xd_nn]
        rw [hx_norm, h1xd]
      rw [hq_norm]
      have h1xd_nn : 0 ≤ 1 - x ^ d := by linarith [pow_le_one₀ hx0 hx1 (n := d)]
      have h1xd_le1 : 1 - x ^ d ≤ 1 := by linarith [pow_nonneg hx0 d]
      by_cases hle : x ≤ δ
      · have hx2 : x ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hx0 hle 2
        have hpowN : (1 - x ^ d) ^ N ≤ 1 := pow_le_one₀ h1xd_nn h1xd_le1
        calc x ^ 2 * ‖p.eval (x : ℂ)‖ * (1 - x ^ d) ^ N
            ≤ x ^ 2 * L * 1 := by
              have h1 : x ^ 2 * ‖p.eval (x : ℂ)‖ ≤ x ^ 2 * L :=
                mul_le_mul_of_nonneg_left hp_eval (sq_nonneg x)
              exact mul_le_mul h1 hpowN (pow_nonneg h1xd_nn N) (by positivity)
          _ = L * x ^ 2 := by ring
          _ ≤ L * δ ^ 2 := mul_le_mul_of_nonneg_left hx2 hL_pos.le
          _ ≤ a := hLδ2
      · have hgt : δ ≤ x := le_of_not_ge hle
        have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
        have hxd : δ ^ d ≤ x ^ d := pow_le_pow_left₀ hδ_pos.le hgt d
        have hpowN : (1 - x ^ d) ^ N ≤ (1 - δ ^ d) ^ N :=
          pow_le_pow_left₀ h1xd_nn (by linarith) N
        calc x ^ 2 * ‖p.eval (x : ℂ)‖ * (1 - x ^ d) ^ N
            ≤ (1 * L) * (1 - δ ^ d) ^ N := by
              have h1 : x ^ 2 * ‖p.eval (x : ℂ)‖ ≤ 1 * L :=
                mul_le_mul hx2 hp_eval (norm_nonneg _) zero_le_one
              exact mul_le_mul h1 hpowN (pow_nonneg h1xd_nn N) (by positivity)
          _ = L * (1 - δ ^ d) ^ N := by ring
          _ ≤ a := hLN

/-! ### Section 3: One Finite Extension (`interval_extension_step`) -/

/-- Adding a small nonzero rank-one coupling `L(x, y) = (0, θ ℓ_B(x) v_W)` to `B ⊕ W`
for cyclic nilpotents `B` and `W` produces a cyclic nilpotent operator `S = B ⊕ W + L`. -/
private lemma exists_rankOne_coupling {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂] [Nontrivial E₂]
    (B : E₁ →L[ℂ] E₁) (hB : IsCyclicNilpotent B)
    (W : E₂ →L[ℂ] E₂) (hW : IsCyclicNilpotent W) :
    ∃ L₀ : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂),
      (∀ y : E₂, L₀ (prodInr y) = 0) ∧
      (∀ θ : ℝ, 0 < θ → IsCyclicNilpotent (prodOp B W + (θ : ℂ) • L₀)) := by
  set d_B := Module.finrank ℂ E₁
  set d_W := Module.finrank ℂ E₂
  have hdB_pos : 1 ≤ d_B := Module.finrank_pos
  obtain ⟨v_B, hv_B⟩ := hB.2
  obtain ⟨v_W, hv_W⟩ := hW.2
  let b_B : Module.Basis (Fin d_B) ℂ E₁ := hB.cyclicBasis hv_B
  let b_W : Module.Basis (Fin d_W) ℂ E₂ := hW.cyclicBasis hv_W
  let ℓ_B : E₁ →L[ℂ] ℂ := (b_B.coord ⟨d_B - 1, by omega⟩).toContinuousLinearMap
  let L₀ : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂) :=
    (prodInr (E := E₁) (F := E₂)).toContinuousLinearMap.comp
      (ContinuousLinearMap.smulRight (ℓ_B.comp (WithLp.fstL 2 ℂ E₁ E₂)) v_W)
  have hL₀_inr : ∀ y : E₂, L₀ (prodInr y) = 0 := by
    intro y
    change prodInr (ℓ_B (prodInr (E := E₁) y).fst • v_W) = 0
    simp
  have hℓB_apply : ∀ k : ℕ, (hk : k < d_B) →
      ℓ_B ((B ^ k) v_B) = if k = d_B - 1 then 1 else 0 := by
    intro k hk
    have hbk : (B ^ k) v_B = b_B ⟨k, hk⟩ := (hB.cyclicBasis_apply hv_B ⟨k, hk⟩).symm
    rw [hbk]
    change (b_B.coord ⟨d_B - 1, by omega⟩) (b_B ⟨k, hk⟩) = _
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : k = d_B - 1
    · simp [h]
    · have hfin : (⟨k, hk⟩ : Fin d_B) ≠ ⟨d_B - 1, by omega⟩ := fun heq => h (congrArg Fin.val heq)
      simp [h, hfin]
  refine ⟨L₀, hL₀_inr, fun θ hθ => ?_⟩
  have hθ_ne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  let S : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂) := prodOp B W + (θ : ℂ) • L₀
  have hS_inr : ∀ y : E₂, S (prodInr y) = prodInr (W y) := by
    intro y
    change prodOp B W (prodInr y) + (θ : ℂ) • L₀ (prodInr y) = prodInr (W y)
    rw [prodOp_prodInr, hL₀_inr, smul_zero, add_zero]
  have hS_pow_lo : ∀ k : ℕ, k < d_B → (S ^ k) (prodInl v_B) = prodInl ((B ^ k) v_B) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih (by omega)]
      change prodOp B W (prodInl ((B ^ k) v_B)) + (θ : ℂ) • prodInr (ℓ_B ((B ^ k) v_B) • v_W) = _
      rw [prodOp_prodInl, hℓB_apply k (by omega)]
      have hne : k ≠ d_B - 1 := by omega
      simp only [hne, ↓reduceIte, zero_smul, map_zero, smul_zero, add_zero]
      rw [pow_succ']
      rfl
  have hS_pow_dB : (S ^ d_B) (prodInl v_B) = (θ : ℂ) • prodInr v_W := by
    have hdecomp : d_B = (d_B - 1) + 1 := by omega
    conv_lhs => rw [hdecomp]
    rw [pow_succ', mul_apply_eq_comp, hS_pow_lo (d_B - 1) (by omega)]
    change prodOp B W (prodInl ((B ^ (d_B - 1)) v_B)) +
      (θ : ℂ) • prodInr (ℓ_B ((B ^ (d_B - 1)) v_B) • v_W) = _
    rw [prodOp_prodInl, hℓB_apply (d_B - 1) (by omega)]
    have hBd : B ((B ^ (d_B - 1)) v_B) = 0 := by
      have : B ((B ^ (d_B - 1)) v_B) = (B ^ d_B) v_B := by
        conv_rhs => rw [hdecomp, pow_succ']
        rfl
      rw [this, hB.pow_finrank_eq_zero, zero_apply]
    simp [hBd]
  have hS_pow_hi : ∀ j : ℕ, (S ^ (d_B + j)) (prodInl v_B) = (θ : ℂ) • prodInr ((W ^ j) v_W) := by
    intro j
    induction j with
    | zero => simpa using hS_pow_dB
    | succ j ih =>
      rw [← Nat.add_assoc, pow_succ', mul_apply_eq_comp, ih, map_smul, hS_inr, pow_succ']
      rfl
  have hS_span : Submodule.span ℂ (Set.range (fun k : ℕ => (S ^ k) (prodInl v_B))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz_decomp : z = prodInl z.fst + prodInr z.snd := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext (by simp) (by simp)
    rw [hz_decomp]
    apply Submodule.add_mem
    · rw [← b_B.sum_repr z.fst, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul, hB.cyclicBasis_apply hv_B i, ← hS_pow_lo i.1 i.2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩)
    · rw [← b_W.sum_repr z.snd, map_sum]
      apply Submodule.sum_mem
      intro j _
      rw [map_smul, hW.cyclicBasis_apply hv_W j]
      have hmem : (θ : ℂ) • prodInr ((W ^ j.1) v_W) ∈
          Submodule.span ℂ (Set.range (fun k : ℕ => (S ^ k) (prodInl v_B))) := by
        rw [← hS_pow_hi j.1]
        exact Submodule.subset_span ⟨d_B + j.1, rfl⟩
      have hscaled := Submodule.smul_mem _ ((b_W.repr z.snd) j * (θ : ℂ)⁻¹) hmem
      rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hθ_ne, mul_one] at hscaled
  have hS_nilp : S ^ (d_B + d_W) = 0 := by
    have hzero_orbit : (S ^ (d_B + d_W)) (prodInl v_B) = 0 := by
      rw [hS_pow_hi d_W, hW.pow_finrank_eq_zero, zero_apply, map_zero, smul_zero]
    have hker : ∀ z ∈ Submodule.span ℂ (Set.range (fun k : ℕ => (S ^ k) (prodInl v_B))),
        (S ^ (d_B + d_W)) z = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨k, rfl⟩
        change (S ^ (d_B + d_W) * S ^ k) (prodInl v_B) = 0
        rw [← pow_add, add_comm, pow_add, mul_apply_eq_comp, hzero_orbit, map_zero]
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro c x _ hx; rw [map_smul, hx, smul_zero]
    ext z
    exact hker z (by rw [hS_span]; trivial)
  exact ⟨⟨d_B + d_W, hS_nilp⟩, ⟨prodInl v_B, hS_span⟩⟩

/-- Polynomial lift transfer from `B` to `S = B ⊕ W + L`:
if `f(B) = U`, `X^2 ∣ f`, `‖f(W)‖ ≤ e/2`, and `C_1(f) ‖L‖ ≤ e/2`, then `f(S)` approximates
`U ⊕ 0` within `e`, and `G = (1 + e)⁻¹ • f(S) ∈ nilpBall S` approximates `U ⊕ 0` within `2e`. -/
private lemma prodOp_add_approx_nilpBall {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {B U : E₁ →L[ℂ] E₁} {W : E₂ →L[ℂ] E₂}
    {S L : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂)}
    {f : Polynomial ℂ} {e : ℝ}
    (hSL : S = prodOp B W + L)
    (he : 0 < e) (hU : ‖U‖ ≤ 1)
    (hBW : ‖prodOp B W‖ ≤ 1) (hS : ‖S‖ ≤ 1)
    (hfB : Polynomial.aeval B f = U) (hf_dvd : Polynomial.X ^ 2 ∣ f)
    (hfW : ‖Polynomial.aeval W f‖ ≤ e / 2)
    (hLip : polyLipConst 1 f * ‖L‖ ≤ e / 2) :
    ‖Polynomial.aeval S f - prodOp U (0 : E₂ →L[ℂ] E₂)‖ ≤ e ∧
    (((1 + e)⁻¹ : ℝ) : ℂ) • Polynomial.aeval S f ∈ nilpBall S ∧
    ‖(((1 + e)⁻¹ : ℝ) : ℂ) • Polynomial.aeval S f - prodOp U (0 : E₂ →L[ℂ] E₂)‖ ≤ 2 * e := by
  have hprod_f : Polynomial.aeval (prodOp B W) f = prodOp U (Polynomial.aeval W f) := by
    rw [prodOp_aeval, hfB]
  have hlip_f : ‖Polynomial.aeval S f - Polynomial.aeval (prodOp B W) f‖ ≤ e / 2 := by
    have h1 := clm_poly_lipschitz (R := 1) hS hBW f
    have hsub : S - prodOp B W = L := by rw [hSL]; abel
    rw [hsub] at h1
    exact h1.trans hLip
  have hf_err : ‖Polynomial.aeval S f - prodOp U (0 : E₂ →L[ℂ] E₂)‖ ≤ e := by
    have hsplit : Polynomial.aeval S f - prodOp U (0 : E₂ →L[ℂ] E₂) =
        (Polynomial.aeval S f - Polynomial.aeval (prodOp B W) f) +
        prodOp (0 : E₁ →L[ℂ] E₁) (Polynomial.aeval W f) := by
      rw [hprod_f]
      have h1 : prodOp U (Polynomial.aeval W f) - prodOp U (0 : E₂ →L[ℂ] E₂) =
          prodOp (0 : E₁ →L[ℂ] E₁) (Polynomial.aeval W f) := by
        rw [← prodOp_sub, sub_self, sub_zero]
      rw [← h1]; abel
    rw [hsplit]
    have h0W : ‖prodOp (0 : E₁ →L[ℂ] E₁) (Polynomial.aeval W f)‖ ≤ e / 2 :=
      (norm_prodOp_zero_left (Polynomial.aeval W f)).trans hfW
    have htri := clm_norm_add_le (Polynomial.aeval S f - Polynomial.aeval (prodOp B W) f)
      (prodOp (0 : E₁ →L[ℂ] E₁) (Polynomial.aeval W f))
    linarith only [htri, hlip_f, h0W]
  have hfS_norm : ‖Polynomial.aeval S f‖ ≤ 1 + e := by
    have hU0 : ‖prodOp U (0 : E₂ →L[ℂ] E₂)‖ ≤ 1 := (norm_prodOp_zero_right U).trans hU
    have htri := clm_norm_le_sub_add (Polynomial.aeval S f) (prodOp U (0 : E₂ →L[ℂ] E₂))
    linarith only [htri, hf_err, hU0]
  have h1e_pos : 0 < 1 + e := by linarith
  have hG_mem : (((1 + e)⁻¹ : ℝ) : ℂ) • Polynomial.aeval S f ∈ nilpBall S := by
    refine ⟨?_, ?_⟩
    · rcases hf_dvd with ⟨r, rfl⟩
      refine ⟨(((1 + e)⁻¹ : ℝ) : ℂ) • r, ?_⟩
      simp only [map_mul, map_pow, Polynomial.aeval_X, map_smul, mul_smul_comm]
    · rw [clm_norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h1e_pos.le)]
      calc (1 + e)⁻¹ * ‖Polynomial.aeval S f‖
          ≤ (1 + e)⁻¹ * (1 + e) := mul_le_mul_of_nonneg_left hfS_norm (inv_nonneg.mpr h1e_pos.le)
        _ = 1 := inv_mul_cancel₀ h1e_pos.ne'
  have hG_err : ‖(((1 + e)⁻¹ : ℝ) : ℂ) • Polynomial.aeval S f - prodOp U (0 : E₂ →L[ℂ] E₂)‖ ≤ 2 * e := by
    have hsplit : (((1 + e)⁻¹ : ℝ) : ℂ) • Polynomial.aeval S f - prodOp U (0 : E₂ →L[ℂ] E₂) =
        ((((1 + e)⁻¹ - 1 : ℝ) : ℂ) • Polynomial.aeval S f) +
        (Polynomial.aeval S f - prodOp U (0 : E₂ →L[ℂ] E₂)) := by
      ext z
      simp only [sub_apply, add_apply, smul_apply, Complex.ofReal_sub, Complex.ofReal_one,
        sub_smul, one_smul]
      abel
    rw [hsplit]
    have hcoeff : |(1 + e)⁻¹ - 1| = e / (1 + e) := by
      have hEq : (1 + e)⁻¹ - 1 = -(e / (1 + e)) := by field_simp [h1e_pos.ne']; ring
      rw [hEq, abs_neg, abs_of_nonneg (by positivity)]
    have hterm1 : ‖((((1 + e)⁻¹ - 1 : ℝ) : ℂ) • Polynomial.aeval S f)‖ ≤ e := by
      rw [clm_norm_smul, Complex.norm_real, Real.norm_eq_abs, hcoeff]
      calc (e / (1 + e)) * ‖Polynomial.aeval S f‖
          ≤ (e / (1 + e)) * (1 + e) := mul_le_mul_of_nonneg_left hfS_norm (by positivity)
        _ = e := div_mul_cancel₀ e h1e_pos.ne'
    have htri := clm_norm_add_le ((((1 + e)⁻¹ - 1 : ℝ) : ℂ) • Polynomial.aeval S f)
      (Polynomial.aeval S f - prodOp U (0 : E₂ →L[ℂ] E₂))
    linarith only [htri, hterm1, hf_err]
  exact ⟨hf_err, hG_mem, hG_err⟩

/-- Reach transfer from `B` to `S = B ⊕ W + L` with margin `3 * μ_B / 8`. -/
private lemma prodOp_add_reach {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {B U : E₁ →L[ℂ] E₁} {W : E₂ →L[ℂ] E₂}
    {S L : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂)}
    {f : Polynomial ℂ} {e μ_B : ℝ}
    {v w : WithLp 2 (E₁ × E₂)}
    (hSL : S = prodOp B W + L)
    (he : 0 < e) (he1 : e ≤ 1) (heμ : e ≤ μ_B / 16)
    (hU : ‖U‖ ≤ 1) (hBW : ‖prodOp B W‖ ≤ 1) (hS : ‖S‖ ≤ 1)
    (hfB : Polynomial.aeval B f = U) (hf_dvd : Polynomial.X ^ 2 ∣ f)
    (hfW : ‖Polynomial.aeval W f‖ ≤ e / 2)
    (hLip : polyLipConst 1 f * ‖L‖ ≤ e / 2)
    (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2)
    (hU_re : μ_B ≤ (inner ℂ (U v.fst) w.fst).re) :
    ∃ G ∈ nilpBall S, 3 * μ_B / 8 ≤ (inner ℂ (G v) w).re := by
  obtain ⟨hf_err, hG_mem, _⟩ :=
    prodOp_add_approx_nilpBall hSL he hU hBW hS hfB hf_dvd hfW hLip
  refine ⟨(((1 + e)⁻¹ : ℝ) : ℂ) • Polynomial.aeval S f, hG_mem, ?_⟩
  have hpair_U : inner ℂ (prodOp U (0 : E₂ →L[ℂ] E₂) v) w = inner ℂ (U v.fst) w.fst := by
    simp [WithLp.prod_inner_apply]
  have hdiff_re : |(inner ℂ (Polynomial.aeval S f v) w - inner ℂ (U v.fst) w.fst).re| ≤ 4 * e := by
    rw [← hpair_U, ← inner_sub_left]
    calc |(inner ℂ ((Polynomial.aeval S f - prodOp U (0 : E₂ →L[ℂ] E₂)) v) w).re|
        ≤ ‖inner ℂ ((Polynomial.aeval S f - prodOp U (0 : E₂ →L[ℂ] E₂)) v) w‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖(Polynomial.aeval S f - prodOp U (0 : E₂ →L[ℂ] E₂)) v‖ * ‖w‖ := norm_inner_le_norm _ _
      _ ≤ (‖Polynomial.aeval S f - prodOp U (0 : E₂ →L[ℂ] E₂)‖ * ‖v‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg w)
      _ ≤ (e * 2) * 2 := by
          have h1 : ‖Polynomial.aeval S f - prodOp U (0 : E₂ →L[ℂ] E₂)‖ * ‖v‖ ≤ e * 2 :=
            mul_le_mul hf_err hv (norm_nonneg v) he.le
          exact mul_le_mul h1 hw (norm_nonneg w) (by positivity)
      _ = 4 * e := by ring
  have hfS_re : 3 * μ_B / 4 ≤ (inner ℂ (Polynomial.aeval S f v) w).re := by
    have h1 := (abs_le.mp hdiff_re).1
    rw [Complex.sub_re] at h1
    linarith
  have hscale : (inner ℂ ((((1 + e)⁻¹ : ℝ) : ℂ) • Polynomial.aeval S f v) w).re =
      (1 + e)⁻¹ * (inner ℂ (Polynomial.aeval S f v) w).re := by
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  change 3 * μ_B / 8 ≤ (inner ℂ ((((1 + e)⁻¹ : ℝ) : ℂ) • Polynomial.aeval S f v) w).re
  rw [hscale]
  have h1e_pos : 0 < 1 + e := by linarith
  have h1e_le2 : 1 + e ≤ 2 := by linarith
  have hinv : (1 / 2 : ℝ) ≤ (1 + e)⁻¹ := by
    rw [one_div]; exact inv_anti₀ h1e_pos h1e_le2
  have hμ_pos : 0 < μ_B := by linarith
  calc 3 * μ_B / 8 = (1 / 2 : ℝ) * (3 * μ_B / 4) := by ring
    _ ≤ (1 + e)⁻¹ * (3 * μ_B / 4) := mul_le_mul_of_nonneg_right hinv (by positivity)
    _ ≤ (1 + e)⁻¹ * (inner ℂ (Polynomial.aeval S f v) w).re :=
        mul_le_mul_of_nonneg_left hfS_re (inv_nonneg.mpr h1e_pos.le)

/-- Split transfer from `B` to `S = B ⊕ W + L` with total error `≤ γ`. -/
private lemma prodOp_add_split {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {B U U₀ : E₁ →L[ℂ] E₁} {W : E₂ →L[ℂ] E₂}
    {S L : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂)}
    {f : Polynomial ℂ} {e γ : ℝ}
    (hSL : S = prodOp B W + L)
    (he : 0 < e) (heγ : e ≤ γ / 4)
    (hU : ‖U‖ ≤ 1) (hBW : ‖prodOp B W‖ ≤ 1) (hS : ‖S‖ ≤ 1)
    (hfB : Polynomial.aeval B f = U) (hf_dvd : Polynomial.X ^ 2 ∣ f)
    (hfW : ‖Polynomial.aeval W f‖ ≤ e / 2)
    (hLip : polyLipConst 1 f * ‖L‖ ≤ e / 2)
    (hU_err : ‖U - U₀‖ ≤ γ / 2) :
    ∃ G ∈ nilpBall S, ‖G - prodOp U₀ (0 : E₂ →L[ℂ] E₂)‖ ≤ γ := by
  obtain ⟨_, hG_mem, hG_err⟩ :=
    prodOp_add_approx_nilpBall hSL he hU hBW hS hfB hf_dvd hfW hLip
  refine ⟨(((1 + e)⁻¹ : ℝ) : ℂ) • Polynomial.aeval S f, hG_mem, ?_⟩
  have htri := clm_norm_sub_le_trans ((((1 + e)⁻¹ : ℝ) : ℂ) • Polynomial.aeval S f)
    (prodOp U (0 : E₂ →L[ℂ] E₂)) (prodOp U₀ (0 : E₂ →L[ℂ] E₂))
  have h2 : ‖prodOp U (0 : E₂ →L[ℂ] E₂) - prodOp U₀ (0 : E₂ →L[ℂ] E₂)‖ ≤ γ / 2 := by
    rw [← prodOp_sub, sub_self]
    exact (norm_prodOp_zero_right (U - U₀)).trans hU_err
  linarith only [htri, hG_err, h2, heγ]

/-- Appendix B, *One finite extension*:
Given a strict cyclic nilpotent contraction `t` on a nontrivial finite-dimensional Hilbert space `E`,
positive budgets `δ, γ, b₀, ρ`, and a uniform `C₃` bound `C₃_prev ≥ 0` for earlier polynomial
families, constructs a strict cyclic nilpotent contraction `S` on `ExtSpace E D ℓ` with Reach,
Split, auxiliary block `W`, unit witness `u`, polynomial bound on `W`, and resolvent bound on `W`. -/
theorem interval_extension_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E]
    (t : E →L[ℂ] E) (ht_cyc : IsCyclicNilpotent t) (ht_norm : ‖t‖ < 1)
    {δ γ b₀ ρ C₃_prev : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hb₀ : 0 < b₀) (hρ : 0 < ρ)
    (hC₃_prev : 0 ≤ C₃_prev) :
    ∃ (D : ℕ) (hD : 3 ≤ D) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
      (W : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ))
      (u : EuclideanSpace ℂ (Fin ℓ))
      (S : ExtSpace E D ℓ →L[ℂ] ExtSpace E D ℓ)
      (μ_S : ℝ),
      0 < μ_S ∧
      ‖W‖ < 1 ∧
      IsCyclicNilpotent W ∧
      ‖u‖ = 1 ∧
      ‖((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - W) u‖ ≤ ρ ∧
      ‖S‖ < 1 ∧
      IsCyclicNilpotent S ∧
      (∀ y : EuclideanSpace ℂ (Fin ℓ), S (prodInr y) = prodInr (W y)) ∧
      ‖S - prodOp (piBlockDiag t D) W‖ ≤ δ ∧
      (∀ v w : ExtSpace E D ℓ,
        ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
        (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • v.fst ⟨0, by omega⟩‖ →
        (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • w.fst ⟨D - 1, by omega⟩‖ →
        ∃ U ∈ nilpBall S, μ_S ≤ (inner ℂ (U v) w).re) ∧
      (∀ U_minus ∈ nilpBall t, ∀ U_plus ∈ nilpBall t,
        ∃ U ∈ nilpBall S, ‖U - prodOp (endDiag D (by omega) U_minus U_plus) 0‖ ≤ γ) ∧
      (∀ p : Polynomial ℂ,
        (∀ x ∈ Set.Icc (0 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ 1 / 4) →
        polyLipConst 3 p ≤ C₃_prev →
        ‖Polynomial.aeval W p‖ ≤ 1) ∧
      (∀ (z : ℂ) (d : ℝ), 0 < d →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, d + b₀ ≤ ‖z - (x : ℂ)‖) →
        ∃ R : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ),
          (z • (1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - W) * R = 1 ∧
          R * (z • (1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - W) = 1 ∧
          ‖R‖ ≤ d⁻¹) := by
  -- 1. Apply Claude's coupling lemma to `t`.
  set τ : ℝ := min (δ / 2) ((1 - ‖t‖) / 2)
  have hτ : 0 < τ := lt_min (by positivity) (by linarith)
  have hη : 0 < γ / 2 := by positivity
  obtain ⟨D, hD, B, μ_B, hμ_B, hB_cyc, hB_pert, hB_reach, hB_split⟩ :=
    claude_coupling t ht_cyc hτ hη
  have hB_norm : ‖B‖ < 1 := by
    have htri : ‖B‖ ≤ ‖B - piBlockDiag t D‖ + ‖piBlockDiag t D‖ := by
      simpa [sub_add_cancel] using norm_add_le (B - piBlockDiag t D) (piBlockDiag t D)
    have hpi : ‖piBlockDiag t D‖ ≤ ‖t‖ := norm_piBlockDiag_le t D
    have hτ2 : τ ≤ (1 - ‖t‖) / 2 := min_le_right _ _
    linarith
  -- 2. Set `e` and obtain polynomial lifts for `B` with sup ≤ e / 4.
  set e : ℝ := min 1 (min (μ_B / 16) (γ / 4))
  have he_pos : 0 < e := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have he_le1 : e ≤ 1 := min_le_left _ _
  have he_leμ : e ≤ μ_B / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have he_leγ : e ≤ γ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C₁_B, C₃_B, hC₁_B, hC₃_B, hB_lifts⟩ :=
    interval_poly_lifts hB_cyc (a := e / 4) (by positivity)
  -- 3. Choose α ∈ (0, 1) with small stripThickness and apply `auxBlock_exists`.
  set b_target : ℝ := min b₀ (min (e / (4 * (C₃_B + 1))) (3 / (4 * (C₃_prev + 1))))
  have hb_target : 0 < b_target :=
    lt_min hb₀ (lt_min (by positivity) (by positivity))
  have hev1 : ∀ᶠ α in 𝓝[>] (0 : ℝ), stripThickness α < b_target :=
    (tendsto_order.mp tendsto_stripThickness_zero).2 b_target hb_target
  have hev2 : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨α, hα_lt, hα_mem⟩ := (hev1.and hev2).exists
  have hb_pos : 0 < stripThickness α := stripThickness_pos hα_mem
  have hb_le_b0 : stripThickness α ≤ b₀ := hα_lt.le.trans (min_le_left _ _)
  have hb_C3B : stripThickness α * C₃_B ≤ e / 4 := by
    have h1 : stripThickness α ≤ e / (4 * (C₃_B + 1)) :=
      hα_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc stripThickness α * C₃_B
        ≤ (e / (4 * (C₃_B + 1))) * (C₃_B + 1) :=
          mul_le_mul h1 (by linarith) hC₃_B (by positivity)
      _ = e / 4 := by field_simp [show C₃_B + 1 ≠ 0 by linarith]
  have hb_C3prev : stripThickness α * C₃_prev ≤ 3 / 4 := by
    have h1 : stripThickness α ≤ 3 / (4 * (C₃_prev + 1)) :=
      hα_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc stripThickness α * C₃_prev
        ≤ (3 / (4 * (C₃_prev + 1))) * (C₃_prev + 1) :=
          mul_le_mul h1 (by linarith) hC₃_prev (by positivity)
      _ = 3 / 4 := by field_simp [show C₃_prev + 1 ≠ 0 by linarith]
  obtain ⟨_, _, ℓ, hℓ, W, u, _, hW_norm, hW_cyc, hu_norm, hu_est, hW_poly, hW_res⟩ :=
    auxBlock_exists hα_mem hρ
  -- 4. Build the rank-one coupling `L = θ • L₀` and `S = B ⊕ W + L`.
  have : Nontrivial (PiLp 2 (fun _ : Fin D => E)) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine ⟨singleSlot D ⟨0, by omega⟩ x, 0, fun h => hx ?_⟩
    have := congrArg (fun v : PiLp 2 (fun _ : Fin D => E) => v ⟨0, by omega⟩) h
    simpa [singleSlot_apply] using this
  have : Nontrivial (EuclideanSpace ℂ (Fin ℓ)) := by
    refine ⟨u, 0, fun h => ?_⟩
    rw [h, norm_zero] at hu_norm
    norm_num at hu_norm
  obtain ⟨L₀, hL₀_inr, hL₀_cyc⟩ := exists_rankOne_coupling B hB_cyc W hW_cyc
  have hmax_lt1 : max ‖B‖ ‖W‖ < 1 := max_lt hB_norm hW_norm
  set θ : ℝ := min ((1 - max ‖B‖ ‖W‖) / (2 * (‖L₀‖ + 1)))
    (min (δ / (2 * (‖L₀‖ + 1))) (e / (2 * (C₁_B + 1) * (‖L₀‖ + 1))))
  have hL₀_nn : 0 ≤ ‖L₀‖ := clm_norm_nonneg L₀
  have hθ_pos : 0 < θ :=
    lt_min (div_pos (by linarith) (by positivity))
      (lt_min (div_pos hδ (by positivity)) (div_pos he_pos (by positivity)))
  obtain ⟨L, hL_eq⟩ : ∃ L : ExtSpace E D ℓ →L[ℂ] ExtSpace E D ℓ, L = (θ : ℂ) • L₀ := ⟨_, rfl⟩
  have hL_norm_eq : ‖L‖ = θ * ‖L₀‖ := by
    rw [hL_eq, clm_norm_smul, Complex.norm_real, Real.norm_of_nonneg hθ_pos.le]
  have hL_lt_gap : ‖L‖ < 1 - max ‖B‖ ‖W‖ := by
    rw [hL_norm_eq]
    have h1 : θ ≤ (1 - max ‖B‖ ‖W‖) / (2 * (‖L₀‖ + 1)) := min_le_left _ _
    have h2 : θ * ‖L₀‖ ≤ ((1 - max ‖B‖ ‖W‖) / (2 * (‖L₀‖ + 1))) * (‖L₀‖ + 1) :=
      mul_le_mul h1 (by linarith) hL₀_nn (by positivity)
    have h3 : ((1 - max ‖B‖ ‖W‖) / (2 * (‖L₀‖ + 1))) * (‖L₀‖ + 1) = (1 - max ‖B‖ ‖W‖) / 2 := by
      field_simp [show ‖L₀‖ + 1 ≠ 0 by positivity]
    linarith
  have hL_le_δ : ‖L‖ ≤ δ / 2 := by
    rw [hL_norm_eq]
    have h1 : θ ≤ δ / (2 * (‖L₀‖ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc θ * ‖L₀‖ ≤ (δ / (2 * (‖L₀‖ + 1))) * (‖L₀‖ + 1) :=
          mul_le_mul h1 (by linarith) hL₀_nn (by positivity)
      _ = δ / 2 := by field_simp [show ‖L₀‖ + 1 ≠ 0 by positivity]
  have hC1_L : C₁_B * ‖L‖ ≤ e / 2 := by
    rw [hL_norm_eq]
    have h1 : θ ≤ e / (2 * (C₁_B + 1) * (‖L₀‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc C₁_B * (θ * ‖L₀‖)
        ≤ (C₁_B + 1) * ((e / (2 * (C₁_B + 1) * (‖L₀‖ + 1))) * (‖L₀‖ + 1)) := by
          have hmul : θ * ‖L₀‖ ≤ (e / (2 * (C₁_B + 1) * (‖L₀‖ + 1))) * (‖L₀‖ + 1) :=
            mul_le_mul h1 (by linarith) hL₀_nn (by positivity)
          exact mul_le_mul (by linarith) hmul (by positivity) (by positivity)
      _ = e / 2 := by
          field_simp [show C₁_B + 1 ≠ 0 by positivity, show ‖L₀‖ + 1 ≠ 0 by positivity]
  obtain ⟨S, hS_eq⟩ : ∃ S : ExtSpace E D ℓ →L[ℂ] ExtSpace E D ℓ, S = prodOp B W + L := ⟨_, rfl⟩
  have hS_norm : ‖S‖ < 1 := by
    have h1 : ‖S‖ ≤ ‖prodOp B W‖ + ‖L‖ := by rw [hS_eq]; exact clm_norm_add_le (prodOp B W) L
    have h2 : ‖prodOp B W‖ ≤ max ‖B‖ ‖W‖ := norm_prodOp_le B W
    linarith only [h1, h2, hL_lt_gap]
  have hS_prodInr : ∀ y : EuclideanSpace ℂ (Fin ℓ), S (prodInr y) = prodInr (W y) := by
    intro y
    rw [hS_eq, hL_eq]
    change prodOp B W (prodInr y) + (θ : ℂ) • L₀ (prodInr y) = prodInr (W y)
    rw [prodOp_prodInr, hL₀_inr, smul_zero, add_zero]
  have hS_cyc : IsCyclicNilpotent S := by
    rw [hS_eq, hL_eq]
    exact hL₀_cyc θ hθ_pos
  -- 6. Perturbation bound `‖S - (t^⊕D ⊕ W)‖ ≤ δ`.
  have hS_pert : ‖S - prodOp (piBlockDiag t D) W‖ ≤ δ := by
    have hdiff : S - prodOp (piBlockDiag t D) W = prodOp (B - piBlockDiag t D) 0 + L := by
      rw [hS_eq]
      rw [show prodOp B W + L - prodOp (piBlockDiag t D) W =
        (prodOp B W - prodOp (piBlockDiag t D) W) + L by abel, ← prodOp_sub, sub_self]
    rw [hdiff]
    have h1 : ‖prodOp (B - piBlockDiag t D) (0 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) + L‖ ≤
        ‖prodOp (B - piBlockDiag t D) (0 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ))‖ + ‖L‖ :=
      clm_norm_add_le _ _
    have h2 : ‖prodOp (B - piBlockDiag t D)
        (0 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ))‖ ≤ ‖B - piBlockDiag t D‖ :=
      norm_prodOp_zero_right (B - piBlockDiag t D)
    have h4 : τ ≤ δ / 2 := min_le_left _ _
    linarith only [h1, h2, hB_pert, h4, hL_le_δ]
  -- 7. Assemble all conclusions with μ_S = 3 * μ_B / 8.
  have hprod_norm : ‖prodOp B W‖ ≤ 1 := (norm_prodOp_le B W).trans hmax_lt1.le
  refine ⟨D, hD, ℓ, hℓ, W, u, S, 3 * μ_B / 8, by positivity,
    hW_norm, hW_cyc, hu_norm, hu_est, hS_norm, hS_cyc, hS_prodInr, hS_pert, ?_, ?_, ?_, ?_⟩
  · -- Reach for S with margin 3 * μ_B / 8
    intro v w hv hw hv0 hwlast
    obtain ⟨U, hU_mem, hU_re⟩ :=
      hB_reach v.fst w.fst ((norm_fst_le v).trans hv) ((norm_fst_le w).trans hw) hv0 hwlast
    obtain ⟨f, hfB, hf_dvd, hf_sup, hf_C1, hf_C3⟩ := hB_lifts U hU_mem
    have hfW : ‖Polynomial.aeval W f‖ ≤ e / 2 := by
      have h1 := hW_poly f (e / 4) hf_sup
      have h2 : stripThickness α * polyLipConst 3 f ≤ stripThickness α * C₃_B :=
        mul_le_mul_of_nonneg_left hf_C3 hb_pos.le
      linarith only [h1, h2, hb_C3B]
    have hLip : polyLipConst 1 f * ‖L‖ ≤ e / 2 :=
      (mul_le_mul_of_nonneg_right hf_C1 (clm_norm_nonneg L)).trans hC1_L
    exact prodOp_add_reach hS_eq he_pos he_le1 he_leμ hU_mem.2 hprod_norm hS_norm.le
      hfB hf_dvd hfW hLip hv hw hU_re
  · -- Split for S with error γ
    intro U_minus hUm U_plus hUp
    obtain ⟨U, hU_mem, hU_err⟩ := hB_split U_minus hUm U_plus hUp
    obtain ⟨f, hfB, hf_dvd, hf_sup, hf_C1, hf_C3⟩ := hB_lifts U hU_mem
    have hfW : ‖Polynomial.aeval W f‖ ≤ e / 2 := by
      have h1 := hW_poly f (e / 4) hf_sup
      have h2 : stripThickness α * polyLipConst 3 f ≤ stripThickness α * C₃_B :=
        mul_le_mul_of_nonneg_left hf_C3 hb_pos.le
      linarith only [h1, h2, hb_C3B]
    have hLip : polyLipConst 1 f * ‖L‖ ≤ e / 2 :=
      (mul_le_mul_of_nonneg_right hf_C1 (clm_norm_nonneg L)).trans hC1_L
    exact prodOp_add_split hS_eq he_pos he_leγ hU_mem.2 hprod_norm hS_norm.le
      hfB hf_dvd hfW hLip hU_err
  · -- Polynomial bound on W for earlier families
    intro p hp_sup hp_C3
    have h1 := hW_poly p (1 / 4) hp_sup
    have h2 : stripThickness α * polyLipConst 3 p ≤ stripThickness α * C₃_prev :=
      mul_le_mul_of_nonneg_left hp_C3 hb_pos.le
    linarith only [h1, h2, hb_C3prev]
  · -- Resolvent estimate on W with strip thickness ≤ b₀
    intro z d hd hz
    exact hW_res z d hd (fun x hx => by linarith [hz x hx, hb_le_b0])

/-! ### Section 4: Conjugation Helpers & Recursive Tower -/

section ConjHelpers

variable {E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]

/-- Conjugate a continuous linear operator across a linear isometry equivalence. -/
def conjOp (e : E₁ ≃ₗᵢ[ℂ] E₂) (T : E₁ →L[ℂ] E₁) : E₂ →L[ℂ] E₂ :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] lemma conjOp_apply (e : E₁ ≃ₗᵢ[ℂ] E₂) (T : E₁ →L[ℂ] E₁) (x : E₂) :
    conjOp e T x = e (T (e.symm x)) := rfl

lemma conjOp_norm (e : E₁ ≃ₗᵢ[ℂ] E₂) (T : E₁ →L[ℂ] E₁) :
    ‖conjOp e T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) (fun x => ?_)
    rw [conjOp_apply, e.norm_map]
    calc ‖T (e.symm x)‖ ≤ ‖T‖ * ‖e.symm x‖ := T.le_opNorm _
      _ = ‖T‖ * ‖x‖ := by rw [e.symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (conjOp e T)) (fun x => ?_)
    have h1 : ‖T x‖ = ‖conjOp e T (e x)‖ := by
      rw [conjOp_apply, e.symm_apply_apply, e.norm_map]
    rw [h1]
    calc ‖conjOp e T (e x)‖ ≤ ‖conjOp e T‖ * ‖e x‖ := (conjOp e T).le_opNorm _
      _ = ‖conjOp e T‖ * ‖x‖ := by rw [e.norm_map]

lemma conjOp_one (e : E₁ ≃ₗᵢ[ℂ] E₂) : conjOp e 1 = 1 := by
  ext x; simp

lemma conjOp_add (e : E₁ ≃ₗᵢ[ℂ] E₂) (S T : E₁ →L[ℂ] E₁) :
    conjOp e (S + T) = conjOp e S + conjOp e T := by
  ext x; simp

lemma conjOp_sub (e : E₁ ≃ₗᵢ[ℂ] E₂) (S T : E₁ →L[ℂ] E₁) :
    conjOp e (S - T) = conjOp e S - conjOp e T := by
  ext x; simp

lemma conjOp_smul (e : E₁ ≃ₗᵢ[ℂ] E₂) (c : ℂ) (T : E₁ →L[ℂ] E₁) :
    conjOp e (c • T) = c • conjOp e T := by
  ext x; simp

lemma conjOp_mul (e : E₁ ≃ₗᵢ[ℂ] E₂) (S T : E₁ →L[ℂ] E₁) :
    conjOp e (S * T) = conjOp e S * conjOp e T := by
  ext x; simp

lemma conjOp_pow (e : E₁ ≃ₗᵢ[ℂ] E₂) (T : E₁ →L[ℂ] E₁) (k : ℕ) :
    conjOp e (T ^ k) = (conjOp e T) ^ k := by
  induction k with
  | zero => simp [conjOp_one]
  | succ k ih => rw [pow_succ, pow_succ, conjOp_mul, ih]

lemma conjOp_aeval (e : E₁ ≃ₗᵢ[ℂ] E₂) (T : E₁ →L[ℂ] E₁) (p : Polynomial ℂ) :
    conjOp e (Polynomial.aeval T p) = Polynomial.aeval (conjOp e T) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, conjOp_add, hp, hq]
  | monomial n c =>
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      conjOp_pow, conjOp_smul]

lemma conjOp_symm_conjOp (e : E₁ ≃ₗᵢ[ℂ] E₂) (T : E₁ →L[ℂ] E₁) :
    conjOp e.symm (conjOp e T) = T := by
  ext x; simp

lemma conjOp_mem_nilpBall (e : E₁ ≃ₗᵢ[ℂ] E₂) {T U : E₁ →L[ℂ] E₁} (hU : U ∈ nilpBall T) :
    conjOp e U ∈ nilpBall (conjOp e T) := by
  rcases hU with ⟨⟨p, rfl⟩, hnorm⟩
  refine ⟨⟨p, ?_⟩, ?_⟩
  · rw [conjOp_mul, conjOp_pow, conjOp_aeval]
  · rw [conjOp_norm]; exact hnorm

lemma conjOp_symm_mem_nilpBall (e : E₁ ≃ₗᵢ[ℂ] E₂) {T : E₁ →L[ℂ] E₁} {U' : E₂ →L[ℂ] E₂}
    (hU' : U' ∈ nilpBall (conjOp e T)) :
    conjOp e.symm U' ∈ nilpBall T := by
  have h := conjOp_mem_nilpBall e.symm hU'
  rwa [conjOp_symm_conjOp] at h

lemma adjoint_conj_isometry {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [CompleteSpace E₁] [CompleteSpace E₂]
    (e₁ : E₁ ≃ₗᵢ[ℂ] F₁) (e₂ : E₂ ≃ₗᵢ[ℂ] F₂) (J : E₁ →ₗᵢ[ℂ] E₂) (z : E₂) :
    ContinuousLinearMap.adjoint
        (e₂.toLinearIsometry.comp (J.comp e₁.symm.toLinearIsometry)).toContinuousLinearMap (e₂ z) =
      e₁ (ContinuousLinearMap.adjoint J.toContinuousLinearMap z) := by
  refine ext_inner_right ℂ (fun y => ?_)
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪e₂ z, e₂ (J.toContinuousLinearMap (e₁.symm y))⟫_ℂ =
    ⟪e₁ (ContinuousLinearMap.adjoint J.toContinuousLinearMap z), y⟫_ℂ
  rw [e₂.inner_map_map, ← ContinuousLinearMap.adjoint_inner_left J.toContinuousLinearMap]
  have h1 : ⟪e₁ (ContinuousLinearMap.adjoint J.toContinuousLinearMap z), y⟫_ℂ =
      ⟪e₁ (ContinuousLinearMap.adjoint J.toContinuousLinearMap z), e₁ (e₁.symm y)⟫_ℂ := by
    rw [e₁.apply_symm_apply]
  rw [h1, e₁.inner_map_map]

lemma adjoint_pow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (k : ℕ) :
    (ContinuousLinearMap.adjoint T) ^ k = ContinuousLinearMap.adjoint (T ^ k) := by
  induction k with
  | zero =>
    ext x
    refine ext_inner_right ℂ (fun y => ?_)
    rw [pow_zero, pow_zero, ContinuousLinearMap.adjoint_inner_left]
    rfl
  | succ k ih =>
    rw [pow_succ', pow_succ, ih]
    exact (ContinuousLinearMap.adjoint_comp (T ^ k) T).symm

lemma endDiag_eq_marked_sum {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (D : ℕ) (hD : 3 ≤ D) (U_minus U_plus : E →L[ℂ] E) :
    let J_m : E →ₗᵢ[ℂ] WithLp 2 (PiLp 2 (fun _ : Fin D => E) × F) :=
      prodInl.comp (slotIn D ⟨0, by omega⟩)
    let J_p : E →ₗᵢ[ℂ] WithLp 2 (PiLp 2 (fun _ : Fin D => E) × F) :=
      prodInl.comp (slotIn D ⟨D - 1, by omega⟩)
    J_m.toContinuousLinearMap.comp (U_minus.comp (ContinuousLinearMap.adjoint J_m.toContinuousLinearMap)) +
      J_p.toContinuousLinearMap.comp (U_plus.comp (ContinuousLinearMap.adjoint J_p.toContinuousLinearMap)) =
      prodOp (endDiag D (by omega) U_minus U_plus) (0 : F →L[ℂ] F) := by
  intro J_m J_p
  apply prodOp_ext
  · intro z
    ext j
    simp only [add_apply, ContinuousLinearMap.comp_apply, prodOp_fst, endDiag_apply]
    change (prodInl (F := F) (singleSlot D ⟨0, by omega⟩
        (U_minus (ContinuousLinearMap.adjoint J_m.toContinuousLinearMap z)))).fst j +
      (prodInl (F := F) (singleSlot D ⟨D - 1, by omega⟩
        (U_plus (ContinuousLinearMap.adjoint J_p.toContinuousLinearMap z)))).fst j = _
    rw [adjoint_prodInl_comp_slotIn D ⟨0, by omega⟩ z,
      adjoint_prodInl_comp_slotIn D ⟨D - 1, by omega⟩ z]
    simp only [prodInl_fst, singleSlot_apply]
    have hD0 : D - 1 ≠ 0 := by omega
    have h0D : 0 ≠ D - 1 := by omega
    by_cases h0 : j.1 = 0
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext h0
      rw [hj0]
      simp [h0D]
    · have hj0 : j ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
      by_cases hlast : j.1 = D - 1
      · have hjlast : j = ⟨D - 1, by omega⟩ := Fin.ext hlast
        rw [hjlast]
        simp [hD0]
      · have hjlast : j ≠ ⟨D - 1, by omega⟩ := fun h => hlast (congrArg Fin.val h)
        simp [h0, hj0, hlast, hjlast]
  · intro z
    simp [J_m, J_p]

end ConjHelpers

/-- Data recorded at stage `m` of the Appendix B recursive construction. -/
structure StageData where
  E : Type
  [instNormed : NormedAddCommGroup E]
  [instInner : InnerProductSpace ℂ E]
  [instFinDim : FiniteDimensional ℂ E]
  [instNontrivial : Nontrivial E]
  S : E →L[ℂ] E
  S_cyc : IsCyclicNilpotent S
  S_norm : ‖S‖ < 1
  μ : ℝ
  μ_pos : 0 < μ
  μ_min : ℝ
  μ_min_pos : 0 < μ_min
  μ_min_le_one : μ_min ≤ 1
  δ : ℝ
  δ_pos : 0 < δ
  C₁ : ℝ
  C₁_ge_one : 1 ≤ C₁
  C₃ : ℝ
  C₃_nonneg : 0 ≤ C₃
  C₃_max : ℝ
  C₃_max_nonneg : 0 ≤ C₃_max
  C₃_le_max : C₃ ≤ C₃_max
  lift : ∀ U ∈ nilpBall S, ∃ q : Polynomial ℂ,
    Polynomial.aeval S q = U ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ‖q.eval (x : ℂ)‖ ≤ 1 / 4) ∧
    polyLipConst 1 q ≤ C₁ ∧
    polyLipConst 3 q ≤ C₃

attribute [instance] StageData.instNormed StageData.instInner
  StageData.instFinDim StageData.instNontrivial

/-- Stage `0`: `E_0 = ℂ`, `S_0 = 0`, `δ_0 = 1`, `μ_min = 1`. -/
def stageZero : StageData where
  E := ℂ
  S := 0
  S_cyc := ⟨⟨1, by simp⟩, ⟨1, by
    rw [eq_top_iff]
    intro z _
    have h1 : (1 : ℂ) ∈ Submodule.span ℂ (Set.range (fun k : ℕ => ((0 : ℂ →L[ℂ] ℂ) ^ k) (1 : ℂ))) :=
      Submodule.subset_span ⟨0, by simp⟩
    simpa using Submodule.smul_mem _ z h1⟩⟩
  S_norm := by simp
  μ := 1
  μ_pos := zero_lt_one
  μ_min := 1
  μ_min_pos := zero_lt_one
  μ_min_le_one := le_rfl
  δ := 1
  δ_pos := zero_lt_one
  C₁ := 1
  C₁_ge_one := le_rfl
  C₃ := 0
  C₃_nonneg := le_rfl
  C₃_max := 0
  C₃_max_nonneg := le_rfl
  C₃_le_max := le_rfl
  lift := fun U hU => by
    rcases hU with ⟨⟨p, rfl⟩, _⟩
    refine ⟨0, by simp, fun _ _ => by norm_num, by simp [polyLipConst], by simp [polyLipConst]⟩

/-- Resolvent bound constant `M_m = max(2^{m+1}, ∑_{k=0}^{d_m-1} 2^{m(k+1)})`. -/
def M_const (m : ℕ) (st : StageData) : ℝ :=
  max ((2 : ℝ) ^ (m + 1))
    (∑ k ∈ Finset.range (Module.finrank ℂ st.E), (2 : ℝ) ^ (m * (k + 1)))

lemma M_const_ge_pow (m : ℕ) (st : StageData) :
    (2 : ℝ) ^ (m + 1) ≤ M_const m st :=
  le_max_left _ _

lemma M_const_ge_sum (m : ℕ) (st : StageData) :
    (∑ k ∈ Finset.range (Module.finrank ℂ st.E), (2 : ℝ) ^ (m * (k + 1))) ≤ M_const m st :=
  le_max_right _ _

lemma M_const_pos (m : ℕ) (st : StageData) : 0 < M_const m st :=
  lt_of_lt_of_le (by positivity) (M_const_ge_pow m st)

/-- Splitting budget `γ_{m+1} = 2^{-m-3} μ_min(m)`. -/
def γ_next (m : ℕ) (st : StageData) : ℝ :=
  (2 : ℝ) ^ (-(m : ℤ) - 3) * st.μ_min

lemma γ_next_pos (m : ℕ) (st : StageData) : 0 < γ_next m st := by
  unfold γ_next
  have := st.μ_min_pos
  positivity

lemma γ_next_le_one (m : ℕ) (st : StageData) : γ_next m st ≤ 1 := by
  unfold γ_next
  have hpow : (2 : ℝ) ^ (-(m : ℤ) - 3) ≤ 1 := by
    calc (2 : ℝ) ^ (-(m : ℤ) - 3) ≤ (2 : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 := by norm_num
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℤ) - 3) := by positivity
  calc (2 : ℝ) ^ (-(m : ℤ) - 3) * st.μ_min
      ≤ 1 * 1 := mul_le_mul hpow st.μ_min_le_one st.μ_min_pos.le zero_le_one
    _ = 1 := one_mul 1

/-- Perturbation budget `δ_{m+1}` from Appendix B (line 1486). -/
def δ_next (m : ℕ) (st : StageData) : ℝ :=
  min (st.δ / 2)
    (min (γ_next m st / (2 * st.C₁))
      (min (1 / (4 * M_const m st))
        ((2 : ℝ) ^ (-(m : ℤ) - 2) / (Module.finrank ℂ st.E : ℝ))))

lemma δ_next_pos (m : ℕ) (st : StageData) : 0 < δ_next m st := by
  unfold δ_next
  have h1 : 0 < st.δ / 2 := half_pos st.δ_pos
  have h2 : 0 < γ_next m st / (2 * st.C₁) := div_pos (γ_next_pos m st) (by linarith [st.C₁_ge_one])
  have h3 : 0 < 1 / (4 * M_const m st) := div_pos zero_lt_one (by linarith [M_const_pos m st])
  have hd : 0 < Module.finrank ℂ st.E := Module.finrank_pos
  have h4 : 0 < (2 : ℝ) ^ (-(m : ℤ) - 2) / (Module.finrank ℂ st.E : ℝ) := by positivity
  exact lt_min h1 (lt_min h2 (lt_min h3 h4))

/-- Transition step data from `st` at index `m` to the next stage. -/
structure StepData (m : ℕ) (st : StageData) where
  D : ℕ
  hD : 3 ≤ D
  ℓ : ℕ
  hℓ : 1 ≤ ℓ
  W : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)
  u : EuclideanSpace ℂ (Fin ℓ)
  S_next : ExtSpace st.E D ℓ →L[ℂ] ExtSpace st.E D ℓ
  μ_next : ℝ
  μ_next_pos : 0 < μ_next
  W_norm : ‖W‖ < 1
  W_cyc : IsCyclicNilpotent W
  u_norm : ‖u‖ = 1
  u_est : ‖((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - W) u‖ ≤
    (2 : ℝ) ^ (-(m : ℤ) - 1)
  S_next_norm : ‖S_next‖ < 1
  S_next_cyc : IsCyclicNilpotent S_next
  S_next_inr : ∀ y : EuclideanSpace ℂ (Fin ℓ), S_next (prodInr y) = prodInr (W y)
  S_next_pert : ‖S_next - prodOp (piBlockDiag st.S D) W‖ ≤ δ_next m st
  reach : ∀ v w : ExtSpace st.E D ℓ,
    ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
    (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • v.fst ⟨0, by omega⟩‖ →
    (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • w.fst ⟨D - 1, by omega⟩‖ →
    ∃ U ∈ nilpBall S_next, μ_next ≤ (inner ℂ (U v) w).re
  split : ∀ U_minus ∈ nilpBall st.S, ∀ U_plus ∈ nilpBall st.S,
    ∃ U ∈ nilpBall S_next,
      ‖U - prodOp (endDiag D (by omega) U_minus U_plus) 0‖ ≤ γ_next m st
  W_poly : ∀ p : Polynomial ℂ,
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ 1 / 4) →
    polyLipConst 3 p ≤ st.C₃_max →
    ‖Polynomial.aeval W p‖ ≤ 1
  W_res : ∀ (z : ℂ) (d : ℝ), 0 < d →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, d + (2 : ℝ) ^ (-(m : ℤ) - 3) ≤ ‖z - (x : ℂ)‖) →
    ∃ Q : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ),
      (z • (1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - W) * Q = 1 ∧
      Q * (z • (1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - W) = 1 ∧
      ‖Q‖ ≤ d⁻¹
  C₁_next : ℝ
  C₁_next_ge_one : 1 ≤ C₁_next
  C₃_next : ℝ
  C₃_next_nonneg : 0 ≤ C₃_next
  lift_next : ∀ U ∈ nilpBall S_next, ∃ q : Polynomial ℂ,
    Polynomial.aeval S_next q = U ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ‖q.eval (x : ℂ)‖ ≤ 1 / 4) ∧
    polyLipConst 1 q ≤ C₁_next ∧
    polyLipConst 3 q ≤ C₃_next

/-- Existence of `StepData m st` by calling `interval_extension_step` and `interval_poly_lifts`. -/
private lemma exists_stepData (m : ℕ) (st : StageData) : Nonempty (StepData m st) := by
  obtain ⟨D, hD, ℓ, hℓ, W, u, S_next, μ_next, hμ_pos, hW_norm, hW_cyc, hu_norm, hu_est,
    hS_norm, hS_cyc, hS_inr, hS_pert, hreach, hsplit, hW_poly, hW_res⟩ :=
    interval_extension_step st.S st.S_cyc st.S_norm
      (δ_next_pos m st) (γ_next_pos m st)
      (show (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ) - 3) by positivity)
      (show (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ) - 1) by positivity)
      st.C₃_max_nonneg
  have : FiniteDimensional ℂ (ExtSpace st.E D ℓ) :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℂ _).symm
  obtain ⟨C₁_raw, C₃_next, _, hC₃_nn, hlift⟩ :=
    interval_poly_lifts hS_cyc (a := 1 / 4) (by norm_num)
  exact ⟨
    { D := D
      hD := hD
      ℓ := ℓ
      hℓ := hℓ
      W := W
      u := u
      S_next := S_next
      μ_next := μ_next
      μ_next_pos := hμ_pos
      W_norm := hW_norm
      W_cyc := hW_cyc
      u_norm := hu_norm
      u_est := hu_est
      S_next_norm := hS_norm
      S_next_cyc := hS_cyc
      S_next_inr := hS_inr
      S_next_pert := hS_pert
      reach := hreach
      split := hsplit
      W_poly := hW_poly
      W_res := hW_res
      C₁_next := max 1 C₁_raw
      C₁_next_ge_one := le_max_left 1 C₁_raw
      C₃_next := C₃_next
      C₃_next_nonneg := hC₃_nn
      lift_next := fun U hU => by
        obtain ⟨q, hqS, _, hqsup, hq1, hq3⟩ := hlift U hU
        exact ⟨q, hqS, hqsup, hq1.trans (le_max_right 1 C₁_raw), hq3⟩ }⟩

/-- Construct `StepData m st` via `Classical.choice` on `exists_stepData`. -/
def buildStep (m : ℕ) (st : StageData) : StepData m st :=
  Classical.choice (exists_stepData m st)

/-- Convert `StepData m st` into the next `StageData`, keeping `E` definitionally `ExtSpace`. -/
abbrev StepData.toStageData {m : ℕ} {st : StageData} (step : StepData m st) : StageData where
  E := ExtSpace st.E step.D step.ℓ
  instFinDim := Module.Finite.equiv (WithLp.linearEquiv 2 ℂ _).symm
  instNontrivial := ⟨prodInr step.u, 0, fun h => by
    have hsnd : step.u = 0 := congrArg (fun z : ExtSpace st.E step.D step.ℓ => z.snd) h
    have h1 := step.u_norm
    rw [hsnd, norm_zero] at h1
    norm_num at h1⟩
  S := step.S_next
  S_cyc := step.S_next_cyc
  S_norm := step.S_next_norm
  μ := step.μ_next
  μ_pos := step.μ_next_pos
  μ_min := min st.μ_min step.μ_next
  μ_min_pos := lt_min st.μ_min_pos step.μ_next_pos
  μ_min_le_one := (min_le_left _ _).trans st.μ_min_le_one
  δ := δ_next m st
  δ_pos := δ_next_pos m st
  C₁ := step.C₁_next
  C₁_ge_one := step.C₁_next_ge_one
  C₃ := step.C₃_next
  C₃_nonneg := step.C₃_next_nonneg
  C₃_max := max st.C₃_max step.C₃_next
  C₃_max_nonneg := le_trans st.C₃_max_nonneg (le_max_left _ _)
  C₃_le_max := le_max_right _ _
  lift := step.lift_next

/-- The recursive tower of stages `tower m`. -/
def tower : ℕ → StageData
  | 0 => stageZero
  | m + 1 => (buildStep m (tower m)).toStageData

/-- The transition step from `tower m` to `tower (m + 1)`. -/
abbrev stepAt (m : ℕ) : StepData m (tower m) := buildStep m (tower m)

/-- Finite-dimensional Hilbert space at stage `m`. -/
abbrev E (m : ℕ) : Type := (tower m).E

instance instCompleteE (m : ℕ) : CompleteSpace (E m) :=
  FiniteDimensional.completeSpace ℂ (E m)

/-- Stage operator `S_m` on `E m`. -/
abbrev S_op (m : ℕ) : E m →L[ℂ] E m := (tower m).S

/-- Isometric embedding `ι_m : E m →ₗᵢ[ℂ] E (m + 1)` putting `x/√2` in slots `0` and `D-1`. -/
def ι_map (m : ℕ) : E m →ₗᵢ[ℂ] E (m + 1) :=
  slotDiagEmbed (F := EuclideanSpace ℂ (Fin (stepAt m).ℓ)) (stepAt m).D (by have := (stepAt m).hD; omega)

/-- The inductive-limit Hilbert space `H`. -/
abbrev H_lim : Type := InductiveHilbert E ι_map

lemma finrank_succ_ge (m : ℕ) : Module.finrank ℂ (E m) + 1 ≤ Module.finrank ℂ (E (m + 1)) := by
  have hD : 3 ≤ (stepAt m).D := (stepAt m).hD
  have hℓ : 1 ≤ (stepAt m).ℓ := (stepAt m).hℓ
  have hprod : Module.finrank ℂ (E (m + 1)) =
      Module.finrank ℂ (PiLp 2 (fun _ : Fin (stepAt m).D => E m)) +
      Module.finrank ℂ (EuclideanSpace ℂ (Fin (stepAt m).ℓ)) := by
    change Module.finrank ℂ (ExtSpace (E m) (stepAt m).D (stepAt m).ℓ) = _
    rw [(WithLp.linearEquiv 2 ℂ _).finrank_eq, Module.finrank_prod]
  have hpi : Module.finrank ℂ (PiLp 2 (fun _ : Fin (stepAt m).D => E m)) =
      (stepAt m).D * Module.finrank ℂ (E m) := by
    rw [(WithLp.linearEquiv 2 ℂ _).finrank_eq, Module.finrank_pi_fintype]
    simp [Finset.sum_const, smul_eq_mul]
  have hF : Module.finrank ℂ (EuclideanSpace ℂ (Fin (stepAt m).ℓ)) = (stepAt m).ℓ :=
    finrank_euclideanSpace_fin
  have hd : 1 ≤ Module.finrank ℂ (E m) := Module.finrank_pos
  rw [hprod, hpi, hF]
  nlinarith

lemma finrank_ge_succ (m : ℕ) : m + 1 ≤ Module.finrank ℂ (E m) := by
  induction m with
  | zero =>
    change 1 ≤ Module.finrank ℂ ℂ
    simp
  | succ m ih =>
    have := finrank_succ_ge m
    omega

lemma μ_min_le_μ {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (tower m).μ_min ≤ (tower n).μ := by
  induction m, hnm using Nat.le_induction with
  | base =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact min_le_right _ _
  | succ m _ ih =>
    exact (min_le_left _ _).trans ih

lemma C3_max_mono {m j : ℕ} (hmj : m ≤ j) : (tower m).C₃_max ≤ (tower j).C₃_max := by
  induction j, hmj using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (le_max_left _ _)

/-! ### Section 5: Compatible Approximants `R m`, Norm Limit `A`, and Main Propositions -/

/-- Finite-stage restriction of `R_m` on `E_j` for `j ≥ m`:
`Rfin m m = S_m`, and `Rfin m (j + 1) = (Rfin m j)^{⊕ D_j} ⊕ W_j`. -/
def Rfin (m : ℕ) : ∀ {j : ℕ}, m ≤ j → (E j →L[ℂ] E j) :=
  fun {j} h =>
    Nat.leRec (n := m) (m := j) (motive := fun k _ => E k →L[ℂ] E k)
      (S_op m)
      (fun {k} _ X => prodOp (piBlockDiag X (stepAt k).D) (stepAt k).W)
      h

@[simp] lemma Rfin_self (m : ℕ) : Rfin m (le_refl m) = S_op m :=
  Nat.leRec_self _ _

lemma Rfin_succ (m : ℕ) {j : ℕ} (h : m ≤ j) :
    Rfin m (Nat.le_succ_of_le h) = prodOp (piBlockDiag (Rfin m h) (stepAt j).D) (stepAt j).W :=
  Nat.leRec_succ _ _ h

lemma Rfin_compat (m : ℕ) :
    ∀ j (hj : m ≤ j) (x : E j),
      Rfin m (Nat.le_succ_of_le hj) (ι_map j x) = ι_map j (Rfin m hj x) := by
  intro j hj x
  rw [Rfin_succ]
  exact prodOp_piBlockDiag_slotDiagEmbed (stepAt j).D (by have := (stepAt j).hD; omega)
    (Rfin m hj) (stepAt j).W x

lemma Rfin_adjoint_compat (m : ℕ) :
    ∀ j (hj : m ≤ j) (x : E j),
      (ContinuousLinearMap.adjoint (Rfin m (Nat.le_succ_of_le hj))) (ι_map j x) =
        ι_map j ((ContinuousLinearMap.adjoint (Rfin m hj)) x) := by
  intro j hj x
  rw [Rfin_succ m hj]
  change (ContinuousLinearMap.adjoint
      (prodOp (piBlockDiag (Rfin m hj) (stepAt j).D) (stepAt j).W)) (ι_map j x) = _
  rw [prodOp_adjoint, piBlockDiag_adjoint]
  exact prodOp_piBlockDiag_slotDiagEmbed (stepAt j).D (by have := (stepAt j).hD; omega)
    (ContinuousLinearMap.adjoint (Rfin m hj)) (ContinuousLinearMap.adjoint (stepAt j).W) x

lemma Rfin_norm_le_one (m : ℕ) : ∀ j (hj : m ≤ j), ‖Rfin m hj‖ ≤ 1 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Rfin_self]
    exact (tower m).S_norm.le
  | succ j hj ih =>
    rw [Rfin_succ m hj]
    change ‖prodOp (piBlockDiag (Rfin m hj) (stepAt j).D) (stepAt j).W‖ ≤ 1
    refine (norm_prodOp_le _ _).trans (max_le ?_ (stepAt j).W_norm.le)
    exact (norm_piBlockDiag_le _ _).trans ih

/-- Compatible contraction `R_m` on `H_lim` extending `S_m`. -/
def R_op (m : ℕ) : H_lim →L[ℂ] H_lim :=
  extendOperator zero_le_one (fun _j hj => Rfin m hj) (Rfin_compat m) (Rfin_norm_le_one m)

lemma R_op_isContraction (m : ℕ) : IsContraction (R_op m) :=
  norm_extendOperator_le zero_le_one _ _ _

lemma R_op_apply_embed (m : ℕ) {j : ℕ} (hj : m ≤ j) (x : E j) :
    R_op m (embed E ι_map j x) = embed E ι_map j (Rfin m hj x) :=
  extendOperator_apply_embed zero_le_one _ _ _ j hj x

lemma R_op_apply_embed_self (m : ℕ) (x : E m) :
    R_op m (embed E ι_map m x) = embed E ι_map m (S_op m x) := by
  simpa using R_op_apply_embed m (le_refl m) x

lemma R_op_adjoint_apply_embed_self (m : ℕ) (x : E m) :
    (ContinuousLinearMap.adjoint (R_op m)) (embed E ι_map m x) =
      embed E ι_map m ((ContinuousLinearMap.adjoint (S_op m)) x) := by
  have h := extendOperator_adjoint_apply_embed zero_le_one (fun j hj => Rfin m hj)
    (Rfin_compat m) (Rfin_adjoint_compat m) (Rfin_norm_le_one m) m (le_refl m) x
  simpa [R_op] using h

lemma Rfin_sub_norm_le (m : ℕ) :
    ∀ j (hj : m + 1 ≤ j), ‖Rfin (m + 1) hj - Rfin m (le_trans (Nat.le_succ m) hj)‖ ≤ (tower (m + 1)).δ := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Rfin_self, Rfin_succ m (le_refl m), Rfin_self]
    exact (stepAt m).S_next_pert
  | succ j hj ih =>
    rw [Rfin_succ (m + 1) hj, Rfin_succ m (le_trans (Nat.le_succ m) hj)]
    change ‖prodOp (piBlockDiag (Rfin (m + 1) hj) (stepAt j).D) (stepAt j).W -
        prodOp (piBlockDiag (Rfin m (le_trans (Nat.le_succ m) hj)) (stepAt j).D) (stepAt j).W‖ ≤
      (tower (m + 1)).δ
    rw [← prodOp_sub, ← piBlockDiag_sub, sub_self]
    have h1 := norm_prodOp_zero_right (F := EuclideanSpace ℂ (Fin (stepAt j).ℓ))
      (piBlockDiag (Rfin (m + 1) hj - Rfin m (le_trans (Nat.le_succ m) hj)) (stepAt j).D)
    have h2 := norm_piBlockDiag_le (Rfin (m + 1) hj - Rfin m (le_trans (Nat.le_succ m) hj)) (stepAt j).D
    exact (h1.trans h2).trans ih

lemma R_op_diff_le (m : ℕ) : ‖R_op (m + 1) - R_op m‖ ≤ (tower (m + 1)).δ := by
  have hδ : 0 ≤ (tower (m + 1)).δ := (tower (m + 1)).δ_pos.le
  let D_op : H_lim →L[ℂ] H_lim :=
    extendOperator hδ
      (fun j (hj : m + 1 ≤ j) => Rfin (m + 1) hj - Rfin m (le_trans (Nat.le_succ m) hj))
      (fun j hj x => by
        simp [Rfin_compat (m + 1) j hj x, Rfin_compat m j (le_trans (Nat.le_succ m) hj) x])
      (Rfin_sub_norm_le m)
  have heq : R_op (m + 1) - R_op m = D_op := by
    refine extendOperator_unique hδ _ _ _ (fun j hj x => ?_)
    change R_op (m + 1) (embed E ι_map j x) - R_op m (embed E ι_map j x) =
      embed E ι_map j (Rfin (m + 1) hj x - Rfin m (le_trans (Nat.le_succ m) hj) x)
    rw [R_op_apply_embed (m + 1) hj x, R_op_apply_embed m (le_trans (Nat.le_succ m) hj) x, map_sub]
  rw [heq]
  exact norm_extendOperator_le hδ _ _ _

lemma δ_half (m : ℕ) : (tower (m + 1)).δ ≤ (tower m).δ / 2 :=
  min_le_left _ _

/-- The norm limit `A = lim_m R_m` on `H_lim`. -/
theorem A_lim_exists :
    ∃ A : H_lim →L[ℂ] H_lim,
      Tendsto R_op atTop (nhds A) ∧
      ∀ m, ‖A - R_op m‖ ≤ 2 * (tower (m + 1)).δ :=
  norm_limit_of_geometric_bound R_op (fun m => (tower m).δ)
    (fun m => (tower m).δ_pos.le) δ_half R_op_diff_le

def A_lim : H_lim →L[ℂ] H_lim := Classical.choose A_lim_exists

lemma tendsto_R_op_A_lim : Tendsto R_op atTop (nhds A_lim) :=
  (Classical.choose_spec A_lim_exists).1

lemma norm_A_lim_sub_R_op (m : ℕ) : ‖A_lim - R_op m‖ ≤ 2 * (tower (m + 1)).δ :=
  (Classical.choose_spec A_lim_exists).2 m

lemma A_lim_isContraction : IsContraction A_lim :=
  isContraction_of_tendsto tendsto_R_op_A_lim R_op_isContraction

/-- Class `C₀₀` for `A_lim`. -/
lemma A_lim_isC00 : IsC00 A_lim := by
  refine isC00_of_dense_approx A_lim_isContraction (embedSubmodule E ι_map)
    (embedSubmodule_mono E ι_map) (embedSubmodule_dense E ι_map) (fun m => ?_)
  set d := Module.finrank ℂ (E m)
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hm_le_d : m ≤ d := by have := finrank_ge_succ m; omega
  have h2dδ : (d : ℝ) * (2 * (tower (m + 1)).δ) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    have hδ_d : (tower (m + 1)).δ ≤ (2 : ℝ) ^ (-(m : ℤ) - 2) / (d : ℝ) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have h1 : (d : ℝ) * (2 * (tower (m + 1)).δ) ≤ 2 * (2 : ℝ) ^ (-(m : ℤ) - 2) := by
      calc (d : ℝ) * (2 * (tower (m + 1)).δ)
          = 2 * ((d : ℝ) * (tower (m + 1)).δ) := by ring
        _ ≤ 2 * ((d : ℝ) * ((2 : ℝ) ^ (-(m : ℤ) - 2) / (d : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ zero_le_two
            exact mul_le_mul_of_nonneg_left hδ_d hd_real_pos.le
        _ = 2 * (2 : ℝ) ^ (-(m : ℤ) - 2) := by rw [mul_div_cancel₀ _ hd_real_pos.ne']
    have h2 : 2 * (2 : ℝ) ^ (-(m : ℤ) - 2) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      have hpow : (2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ) - 2) = (2 : ℝ) ^ (-(m : ℤ) - 1) := by
        rw [show (-(m : ℤ) - 1) = 1 + (-(m : ℤ) - 2) by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      rw [hpow]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact h1.trans h2
  have hpow_diff : ‖A_lim ^ d - (R_op m) ^ d‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    calc ‖A_lim ^ d - (R_op m) ^ d‖
        ≤ (d : ℝ) * (1 : ℝ) ^ (d - 1) * ‖A_lim - R_op m‖ :=
          norm_pow_sub_pow_le A_lim_isContraction (R_op_isContraction m) d
      _ = (d : ℝ) * ‖A_lim - R_op m‖ := by rw [one_pow, mul_one]
      _ ≤ (d : ℝ) * (2 * (tower (m + 1)).δ) :=
          mul_le_mul_of_nonneg_left (norm_A_lim_sub_R_op m) (Nat.cast_nonneg d)
      _ ≤ (2 : ℝ) ^ (-(m : ℤ)) := h2dδ
  have hpow_adj_diff : ‖(ContinuousLinearMap.adjoint A_lim) ^ d -
      (ContinuousLinearMap.adjoint (R_op m)) ^ d‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    have hAadj : ‖ContinuousLinearMap.adjoint A_lim‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact A_lim_isContraction
    have hRadj : ‖ContinuousLinearMap.adjoint (R_op m)‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact R_op_isContraction m
    have hdiff_adj : ‖ContinuousLinearMap.adjoint A_lim - ContinuousLinearMap.adjoint (R_op m)‖ =
        ‖A_lim - R_op m‖ := by
      rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
    calc ‖(ContinuousLinearMap.adjoint A_lim) ^ d - (ContinuousLinearMap.adjoint (R_op m)) ^ d‖
        ≤ (d : ℝ) * (1 : ℝ) ^ (d - 1) *
            ‖ContinuousLinearMap.adjoint A_lim - ContinuousLinearMap.adjoint (R_op m)‖ :=
          norm_pow_sub_pow_le hAadj hRadj d
      _ = (d : ℝ) * ‖A_lim - R_op m‖ := by rw [one_pow, mul_one, hdiff_adj]
      _ ≤ (d : ℝ) * (2 * (tower (m + 1)).δ) :=
          mul_le_mul_of_nonneg_left (norm_A_lim_sub_R_op m) (Nat.cast_nonneg d)
      _ ≤ (2 : ℝ) ^ (-(m : ℤ)) := h2dδ
  refine ⟨d, hm_le_d, ?_, ?_⟩
  · intro v hv
    rcases hv with ⟨x, rfl⟩
    change ‖(A_lim ^ d) (embed E ι_map m x)‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) * ‖embed E ι_map m x‖
    have hR0 : ((R_op m) ^ d) (embed E ι_map m x) = 0 := by
      unfold R_op
      rw [extendOperator_pow_apply_embed zero_le_one (fun _j hj => Rfin m hj)
        (Rfin_compat m) (Rfin_norm_le_one m) d m (le_refl m) x,
        Rfin_self, (tower m).S_cyc.pow_finrank_eq_zero, zero_apply, map_zero]
    have hEq : (A_lim ^ d) (embed E ι_map m x) = (A_lim ^ d - (R_op m) ^ d) (embed E ι_map m x) := by
      rw [sub_apply, hR0, sub_zero]
    rw [hEq]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hpow_diff (norm_nonneg _))
  · intro v hv
    rcases hv with ⟨x, rfl⟩
    change ‖((ContinuousLinearMap.adjoint A_lim) ^ d) (embed E ι_map m x)‖ ≤
      (2 : ℝ) ^ (-(m : ℤ)) * ‖embed E ι_map m x‖
    have hRadj0 : ((ContinuousLinearMap.adjoint (R_op m)) ^ d) (embed E ι_map m x) = 0 := by
      unfold R_op
      rw [extendOperator_adjoint zero_le_one (fun _j hj => Rfin m hj)
        (Rfin_compat m) (Rfin_adjoint_compat m) (Rfin_norm_le_one m),
        extendOperator_pow_apply_embed zero_le_one _ (Rfin_adjoint_compat m) _ d m (le_refl m) x,
        Rfin_self, adjoint_pow, (tower m).S_cyc.pow_finrank_eq_zero, map_zero, zero_apply, map_zero]
    have hEq : ((ContinuousLinearMap.adjoint A_lim) ^ d) (embed E ι_map m x) =
        ((ContinuousLinearMap.adjoint A_lim) ^ d -
          (ContinuousLinearMap.adjoint (R_op m)) ^ d) (embed E ι_map m x) := by
      rw [sub_apply, hRadj0, sub_zero]
    rw [hEq]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hpow_adj_diff (norm_nonneg _))

/-- Isometric equivalence `E m ≃ₗᵢ[ℂ] embedSubmodule E ι_map m`. -/
def embedEquiv (m : ℕ) : E m ≃ₗᵢ[ℂ] embedSubmodule E ι_map m :=
  { toLinearEquiv := LinearEquiv.ofInjective (embed E ι_map m).toLinearMap (embed E ι_map m).injective
    norm_map' := fun x => (embed E ι_map m).norm_map x }

@[simp] lemma embedEquiv_coe (m : ℕ) (x : E m) :
    ((embedEquiv m x : embedSubmodule E ι_map m) : H_lim) = embed E ι_map m x := rfl

lemma embedEquiv_symm_apply (m : ℕ) (x : E m) :
    (embedEquiv m).symm (embedEquiv m x) = x :=
  (embedEquiv m).symm_apply_apply x

/-- Left marked copy `J_{m,-} : E m →ₗᵢ[ℂ] E (m + 1)` into slot `0`. -/
def J_minus_raw (m : ℕ) : E m →ₗᵢ[ℂ] E (m + 1) :=
  (prodInl (F := EuclideanSpace ℂ (Fin (stepAt m).ℓ))).comp
    (slotIn (stepAt m).D ⟨0, by have := (stepAt m).hD; omega⟩)

/-- Right marked copy `J_{m,+} : E m →ₗᵢ[ℂ] E (m + 1)` into slot `D - 1`. -/
def J_plus_raw (m : ℕ) : E m →ₗᵢ[ℂ] E (m + 1) :=
  (prodInl (F := EuclideanSpace ℂ (Fin (stepAt m).ℓ))).comp
    (slotIn (stepAt m).D ⟨(stepAt m).D - 1, by have := (stepAt m).hD; omega⟩)

lemma poly_Rfin_norm_le_one (m : ℕ) (q : Polynomial ℂ)
    (hq_S : ‖Polynomial.aeval (S_op m) q‖ ≤ 1)
    (hq_sup : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖q.eval (x : ℂ)‖ ≤ 1 / 4)
    (hq_C3 : polyLipConst 3 q ≤ (tower m).C₃_max) :
    ∀ j (hj : m ≤ j), ‖Polynomial.aeval (Rfin m hj) q‖ ≤ 1 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Rfin_self]
    exact hq_S
  | succ j hj ih =>
    rw [Rfin_succ m hj]
    change ‖Polynomial.aeval (prodOp (piBlockDiag (Rfin m hj) (stepAt j).D) (stepAt j).W) q‖ ≤ 1
    rw [prodOp_aeval, piBlockDiag_aeval]
    have hW : ‖Polynomial.aeval (stepAt j).W q‖ ≤ 1 :=
      (stepAt j).W_poly q hq_sup (hq_C3.trans (C3_max_mono hj))
    exact (norm_prodOp_le _ _).trans (max_le ((norm_piBlockDiag_le _ _).trans ih) hW)

/-- Build `MarkedTowerData H_lim` for `A_lim` to establish transitivity via Proposition 7.1. -/
def directMarkedTowerData : MarkedTowerData H_lim where
  E := embedSubmodule E ι_map
  E_fin := embedSubmodule_fin E ι_map
  E_mono := embedSubmodule_mono E ι_map
  E_dense := embedSubmodule_dense E ι_map
  t := fun j => conjOp (embedEquiv j) (S_op j)
  J_minus := fun j =>
    (embedEquiv (j + 1)).toLinearIsometry.comp
      ((J_minus_raw j).comp (embedEquiv j).symm.toLinearIsometry)
  J_plus := fun j =>
    (embedEquiv (j + 1)).toLinearIsometry.comp
      ((J_plus_raw j).comp (embedEquiv j).symm.toLinearIsometry)
  J_orth := fun j x y => by
    change ⟪embedEquiv (j + 1) (J_minus_raw j ((embedEquiv j).symm x)),
      embedEquiv (j + 1) (J_plus_raw j ((embedEquiv j).symm y))⟫_ℂ = 0
    rw [(embedEquiv (j + 1)).inner_map_map]
    change ⟪slotIn (stepAt j).D ⟨0, by have := (stepAt j).hD; omega⟩ ((embedEquiv j).symm x),
        slotIn (stepAt j).D ⟨(stepAt j).D - 1, by have := (stepAt j).hD; omega⟩ ((embedEquiv j).symm y)⟫_ℂ +
      ⟪(0 : EuclideanSpace ℂ (Fin (stepAt j).ℓ)), 0⟫_ℂ = 0
    rw [inner_zero_right, add_zero]
    have hne : (⟨0, by have := (stepAt j).hD; omega⟩ : Fin (stepAt j).D) ≠
        ⟨(stepAt j).D - 1, by have := (stepAt j).hD; omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; have := (stepAt j).hD; omega
    exact slotIn_inner_of_ne (stepAt j).D hne _ _
  J_incl := fun j x => by
    set x₀ := (embedEquiv j).symm x
    have hx_eq : (x : H_lim) = embed E ι_map j x₀ :=
      congrArg Subtype.val ((embedEquiv j).apply_symm_apply x).symm
    change ((1 / Real.sqrt 2 : ℂ) •
      (embedEquiv (j + 1) (J_minus_raw j x₀) + embedEquiv (j + 1) (J_plus_raw j x₀)) :
      embedSubmodule E ι_map (j + 1)).1 = x.1
    rw [← map_add, ← map_smul, embedEquiv_coe]
    have hι : (1 / Real.sqrt 2 : ℂ) • (J_minus_raw j x₀ + J_plus_raw j x₀) = ι_map j x₀ := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · ext k
        change (1 / Real.sqrt 2 : ℂ) •
            (singleSlot (stepAt j).D ⟨0, by have := (stepAt j).hD; omega⟩ x₀ k +
             singleSlot (stepAt j).D ⟨(stepAt j).D - 1, by have := (stepAt j).hD; omega⟩ x₀ k) =
          (1 / Real.sqrt 2 : ℂ) •
            (singleSlot (stepAt j).D ⟨0, by have := (stepAt j).hD; omega⟩ x₀ k +
             singleSlot (stepAt j).D ⟨(stepAt j).D - 1, by have := (stepAt j).hD; omega⟩ x₀ k)
        rfl
      · change (1 / Real.sqrt 2 : ℂ) •
            ((0 : EuclideanSpace ℂ (Fin (stepAt j).ℓ)) + 0) = 0
        simp
    rw [hι, embed_ι, hx_eq]
  μ := fun j => (tower j).μ
  μ_pos := fun j => (tower j).μ_pos
  γ := fun j => match j with | 0 => 0 | k + 1 => γ_next k (tower k)
  γ_nonneg := fun j => by cases j with | zero => exact le_rfl | succ k => exact (γ_next_pos k (tower k)).le
  reach := fun j v w hv hw hv0 hwlast => by
    have : FiniteDimensional ℂ (embedSubmodule E ι_map j) := embedSubmodule_fin E ι_map j
    have : FiniteDimensional ℂ (embedSubmodule E ι_map (j + 1)) := embedSubmodule_fin E ι_map (j + 1)
    have : CompleteSpace (embedSubmodule E ι_map j) := FiniteDimensional.completeSpace ℂ _
    have : CompleteSpace (embedSubmodule E ι_map (j + 1)) := FiniteDimensional.completeSpace ℂ _
    have hDj : 3 ≤ (stepAt j).D := (stepAt j).hD
    set v₀ := (embedEquiv (j + 1)).symm v
    set w₀ := (embedEquiv (j + 1)).symm w
    have hv_eq : embedEquiv (j + 1) v₀ = v := (embedEquiv (j + 1)).apply_symm_apply v
    have hw_eq : embedEquiv (j + 1) w₀ = w := (embedEquiv (j + 1)).apply_symm_apply w
    have hv₀_norm : ‖v₀‖ ≤ 2 := by rwa [(embedEquiv (j + 1)).symm.norm_map]
    have hw₀_norm : ‖w₀‖ ≤ 2 := by rwa [(embedEquiv (j + 1)).symm.norm_map]
    let v₀' : ExtSpace (E j) (stepAt j).D (stepAt j).ℓ := v₀
    let w₀' : ExtSpace (E j) (stepAt j).D (stepAt j).ℓ := w₀
    have hv0' : (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • v₀'.fst ⟨0, by omega⟩‖ := by
      rw [← hv_eq, adjoint_conj_isometry (embedEquiv j) (embedEquiv (j + 1)) (J_minus_raw j) v₀,
        ← map_smul, (embedEquiv j).norm_map] at hv0
      change (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) •
        ContinuousLinearMap.adjoint
          ((prodInl (F := EuclideanSpace ℂ (Fin (stepAt j).ℓ))).comp
            (slotIn (stepAt j).D ⟨0, by omega⟩)).toContinuousLinearMap v₀'‖ at hv0
      rwa [adjoint_prodInl_comp_slotIn (stepAt j).D ⟨0, by omega⟩ v₀'] at hv0
    have hwlast' : (1 / 2 : ℝ) ≤
        ‖(Real.sqrt 2 : ℂ) • w₀'.fst ⟨(stepAt j).D - 1, by omega⟩‖ := by
      rw [← hw_eq, adjoint_conj_isometry (embedEquiv j) (embedEquiv (j + 1)) (J_plus_raw j) w₀,
        ← map_smul, (embedEquiv j).norm_map] at hwlast
      change (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) •
        ContinuousLinearMap.adjoint
          ((prodInl (F := EuclideanSpace ℂ (Fin (stepAt j).ℓ))).comp
            (slotIn (stepAt j).D ⟨(stepAt j).D - 1, by omega⟩)).toContinuousLinearMap w₀'‖ at hwlast
      rwa [adjoint_prodInl_comp_slotIn (stepAt j).D ⟨(stepAt j).D - 1, by omega⟩ w₀'] at hwlast
    obtain ⟨U, hU_mem, hU_re⟩ := (stepAt j).reach v₀' w₀' hv₀_norm hw₀_norm hv0' hwlast'
    let U' : E (j + 1) →L[ℂ] E (j + 1) := U
    refine ⟨conjOp (embedEquiv (j + 1)) U', conjOp_mem_nilpBall (embedEquiv (j + 1)) hU_mem, ?_⟩
    rw [← hv_eq, ← hw_eq, conjOp_apply, embedEquiv_symm_apply, (embedEquiv (j + 1)).inner_map_map]
    exact hU_re
  split := fun j U_minus hUm U_plus hUp => by
    have : FiniteDimensional ℂ (embedSubmodule E ι_map j) := embedSubmodule_fin E ι_map j
    have : FiniteDimensional ℂ (embedSubmodule E ι_map (j + 1)) := embedSubmodule_fin E ι_map (j + 1)
    have : CompleteSpace (embedSubmodule E ι_map j) := FiniteDimensional.completeSpace ℂ _
    have : CompleteSpace (embedSubmodule E ι_map (j + 1)) := FiniteDimensional.completeSpace ℂ _
    let e₀ := embedEquiv j
    let e₁ := embedEquiv (j + 1)
    let U_m0 := conjOp e₀.symm U_minus
    let U_p0 := conjOp e₀.symm U_plus
    have hUm0 : U_m0 ∈ nilpBall (S_op j) := conjOp_symm_mem_nilpBall e₀ hUm
    have hUp0 : U_p0 ∈ nilpBall (S_op j) := conjOp_symm_mem_nilpBall e₀ hUp
    obtain ⟨U, hU_mem, hU_err⟩ := (stepAt j).split U_m0 hUm0 U_p0 hUp0
    let U' : E (j + 1) →L[ℂ] E (j + 1) := U
    refine ⟨conjOp e₁ U', conjOp_mem_nilpBall e₁ hU_mem, ?_⟩
    let E_end : E (j + 1) →L[ℂ] E (j + 1) :=
      prodOp (endDiag (stepAt j).D (by have := (stepAt j).hD; omega) U_m0 U_p0) 0
    have hblock :
        (e₁.toLinearIsometry.comp ((J_minus_raw j).comp e₀.symm.toLinearIsometry)).toContinuousLinearMap.comp
          (U_minus.comp (ContinuousLinearMap.adjoint
            (e₁.toLinearIsometry.comp ((J_minus_raw j).comp e₀.symm.toLinearIsometry)).toContinuousLinearMap)) +
        (e₁.toLinearIsometry.comp ((J_plus_raw j).comp e₀.symm.toLinearIsometry)).toContinuousLinearMap.comp
          (U_plus.comp (ContinuousLinearMap.adjoint
            (e₁.toLinearIsometry.comp ((J_plus_raw j).comp e₀.symm.toLinearIsometry)).toContinuousLinearMap)) =
        conjOp e₁ E_end := by
      have hend : E_end =
          (J_minus_raw j).toContinuousLinearMap.comp
            (U_m0.comp (ContinuousLinearMap.adjoint (J_minus_raw j).toContinuousLinearMap)) +
          (J_plus_raw j).toContinuousLinearMap.comp
            (U_p0.comp (ContinuousLinearMap.adjoint (J_plus_raw j).toContinuousLinearMap)) :=
        (endDiag_eq_marked_sum (stepAt j).D (stepAt j).hD U_m0 U_p0).symm
      rw [hend]
      ext z
      set z₀ := e₁.symm z
      have hz : e₁ z₀ = z := e₁.apply_symm_apply z
      rw [← hz]
      simp only [add_apply, ContinuousLinearMap.comp_apply, conjOp_apply,
        e₁.symm_apply_apply, map_add]
      rw [adjoint_conj_isometry e₀ e₁ (J_minus_raw j) z₀,
        adjoint_conj_isometry e₀ e₁ (J_plus_raw j) z₀]
      rfl
    rw [hblock, ← conjOp_sub, conjOp_norm]
    exact hU_err
  γ_sum := fun n hn m hm => by
    refine gamma_sum_of_geom_bound
      (γ := fun j => match j with | 0 => 0 | k + 1 => γ_next k (tower k))
      (μ := fun j => (tower j).μ) hn (tower n).μ_pos.le (fun j hnj => ?_) m hm
    change (2 : ℝ) ^ (-(j : ℤ) - 3) * (tower j).μ_min ≤ (2 : ℝ) ^ (-(j : ℤ) - 3) * (tower n).μ
    exact mul_le_mul_of_nonneg_left (μ_min_le_μ hn hnj) (by positivity)
  A := A_lim
  R := R_op
  transfer := fun m U_sub hU_sub => by
    let U := conjOp (embedEquiv m).symm U_sub
    have hU : U ∈ nilpBall (S_op m) := conjOp_symm_mem_nilpBall (embedEquiv m) hU_sub
    obtain ⟨q, hqS, hqsup, hqC1, hqC3⟩ := (tower m).lift U hU
    refine ⟨q, ?_, ?_, ?_⟩
    · -- Restriction on E_m equals U_sub
      intro x_sub
      set x := (embedEquiv m).symm x_sub
      have hx : (x_sub : H_lim) = embed E ι_map m x :=
        congrArg Subtype.val ((embedEquiv m).apply_symm_apply x_sub).symm
      rw [hx]
      have haeval := extendOperator_aeval_apply_embed zero_le_one (fun _j hj => Rfin m hj)
        (Rfin_compat m) (Rfin_norm_le_one m) q m (le_refl m) x
      change Polynomial.aeval (extendOperator zero_le_one (fun _j hj => Rfin m hj)
        (Rfin_compat m) (Rfin_norm_le_one m)) q (embed E ι_map m x) = (U_sub x_sub : H_lim)
      rw [haeval, Rfin_self, hqS]
      change embed E ι_map m ((embedEquiv m).symm (U_sub (embedEquiv m x))) = (U_sub x_sub : H_lim)
      rw [← embedEquiv_coe, (embedEquiv m).apply_symm_apply, (embedEquiv m).apply_symm_apply]
    · -- ‖q(R_m)‖ ≤ 1
      have hqS_norm : ‖Polynomial.aeval (S_op m) q‖ ≤ 1 := by rw [hqS]; exact hU.2
      have hpoly_bound := poly_Rfin_norm_le_one m q hqS_norm hqsup (hqC3.trans (tower m).C₃_le_max)
      have hpoly_compat : ∀ j (hj : m ≤ j) (x : E j),
          Polynomial.aeval (Rfin m (Nat.le_succ_of_le hj)) q (ι_map j x) =
            ι_map j (Polynomial.aeval (Rfin m hj) q x) := by
        intro j hj x
        have h1 := extendOperator_aeval_apply_embed zero_le_one (fun _k hk => Rfin m hk)
          (Rfin_compat m) (Rfin_norm_le_one m) q (j + 1) (Nat.le_succ_of_le hj) (ι_map j x)
        have h2 := extendOperator_aeval_apply_embed zero_le_one (fun _k hk => Rfin m hk)
          (Rfin_compat m) (Rfin_norm_le_one m) q j hj x
        have heq : embed E ι_map (j + 1) (Polynomial.aeval (Rfin m (Nat.le_succ_of_le hj)) q (ι_map j x)) =
            embed E ι_map (j + 1) (ι_map j (Polynomial.aeval (Rfin m hj) q x)) := by
          rw [← h1, embed_ι, h2, embed_ι]
        exact (embed E ι_map (j + 1)).injective heq
      have huniq : Polynomial.aeval (R_op m) q =
          extendOperator zero_le_one (fun _j hj => Polynomial.aeval (Rfin m hj) q)
            hpoly_compat hpoly_bound :=
        extendOperator_unique zero_le_one _ _ _ (fun j hj x =>
          extendOperator_aeval_apply_embed zero_le_one (fun _k hk => Rfin m hk)
            (Rfin_compat m) (Rfin_norm_le_one m) q j hj x)
      rw [huniq]
      exact norm_extendOperator_le zero_le_one _ _ _
    · -- ‖q(A) - q(R_m)‖ ≤ min 1 (γ_{m+1})
      have hlip := poly_lipschitz (R := 1) A_lim_isContraction (R_op_isContraction m) q
      have hδ_γ : (tower (m + 1)).δ ≤ γ_next m (tower m) / (2 * (tower m).C₁) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hC1_pos : 0 < 2 * (tower m).C₁ := by linarith [(tower m).C₁_ge_one]
      have hbound : polyLipConst 1 q * ‖A_lim - R_op m‖ ≤ γ_next m (tower m) := by
        calc polyLipConst 1 q * ‖A_lim - R_op m‖
            ≤ (tower m).C₁ * (2 * (tower (m + 1)).δ) :=
              mul_le_mul hqC1 (norm_A_lim_sub_R_op m) (clm_norm_nonneg (A_lim - R_op m))
                (by linarith [(tower m).C₁_ge_one])
          _ = (2 * (tower m).C₁) * (tower (m + 1)).δ := by ring
          _ ≤ (2 * (tower m).C₁) * (γ_next m (tower m) / (2 * (tower m).C₁)) :=
              mul_le_mul_of_nonneg_left hδ_γ hC1_pos.le
          _ = γ_next m (tower m) := mul_div_cancel₀ _ hC1_pos.ne'
      have hmin : min 1 (γ_next m (tower m)) = γ_next m (tower m) :=
        min_eq_right (γ_next_le_one m (tower m))
      change ‖Polynomial.aeval A_lim q - Polynomial.aeval (R_op m) q‖ ≤ min 1 (γ_next m (tower m))
      rw [hmin]
      exact hlip.trans hbound

lemma A_lim_isTransitive : IsTransitive A_lim :=
  directMarkedTowerData.isTransitive

/-- Witness vector at stage `j + 1`, typed as `E (j + 1)`. -/
def witnessVecAt (j : ℕ) : E (j + 1) :=
  prodInr (stepAt j).u

/-- Witness error vector `(1 - W_{j+1}) u_{j+1}` embedded into `E (j + 1)`. -/
def witnessErrAt (j : ℕ) : E (j + 1) :=
  prodInr ((1 - (stepAt j).W) (stepAt j).u)

/-- Orthonormal witness sequence `u_j = embed (j + 1) (0, u_{j+1})`. -/
def u_witness (j : ℕ) : H_lim :=
  embed E ι_map (j + 1) (witnessVecAt j)

lemma u_witness_orthonormal : Orthonormal ℂ u_witness := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, u_witness]
    rw [embed_inner]
    change ⟪(0 : PiLp 2 (fun _ : Fin (stepAt i).D => E i)), 0⟫_ℂ +
      ⟪(stepAt i).u, (stepAt i).u⟫_ℂ = 1
    rw [inner_zero_left, zero_add, inner_self_eq_norm_sq_to_K, (stepAt i).u_norm]
    simp
  · simp only [hij, ↓reduceIte]
    have hlt_case : ∀ a b : ℕ, a < b → ⟪u_witness a, u_witness b⟫_ℂ = 0 := by
      intro a b hab
      have ha_le : a + 1 ≤ b := hab
      unfold u_witness
      rw [← embed_trans E ι_map ha_le (witnessVecAt a), ← embed_ι E ι_map b, embed_inner]
      change ⟪(prodInl (F := EuclideanSpace ℂ (Fin (stepAt b).ℓ)) _ :
          ExtSpace (E b) (stepAt b).D (stepAt b).ℓ),
        (prodInr (E := PiLp 2 (fun _ : Fin (stepAt b).D => E b)) (stepAt b).u :
          ExtSpace (E b) (stepAt b).D (stepAt b).ℓ)⟫_ℂ = 0
      exact prodInl_inner_prodInr _ _
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_case i j hlt
    · rw [← inner_conj_symm, hlt_case j i hgt, map_zero]

lemma tendsto_one_sub_A_lim_u_witness :
    Tendsto (fun j : ℕ => ‖((1 : H_lim →L[ℂ] H_lim) - A_lim) (u_witness j)‖) atTop (nhds 0) := by
  have hle : ∀ j : ℕ, ‖((1 : H_lim →L[ℂ] H_lim) - A_lim) (u_witness j)‖ ≤
      (2 : ℝ) ^ (-(j : ℤ) - 1) + 2 * ((2 : ℝ)⁻¹ ^ (j + 2)) := by
    intro j
    have hR : ((1 : H_lim →L[ℂ] H_lim) - R_op (j + 1)) (u_witness j) =
        embed E ι_map (j + 1) (witnessErrAt j) := by
      change u_witness j - R_op (j + 1) (u_witness j) = _
      unfold u_witness
      rw [R_op_apply_embed_self (j + 1) (witnessVecAt j), ← map_sub]
      congr 1
      change (prodInr (stepAt j).u : ExtSpace (E j) (stepAt j).D (stepAt j).ℓ) -
          (stepAt j).S_next (prodInr (stepAt j).u) =
        prodInr ((1 - (stepAt j).W) (stepAt j).u)
      rw [(stepAt j).S_next_inr, ← map_sub]
      rfl
    have hnorm1 : ‖((1 : H_lim →L[ℂ] H_lim) - R_op (j + 1)) (u_witness j)‖ ≤
        (2 : ℝ) ^ (-(j : ℤ) - 1) := by
      rw [hR, embed_norm]
      change ‖(prodInr ((1 - (stepAt j).W) (stepAt j).u) : ExtSpace (E j) (stepAt j).D (stepAt j).ℓ)‖ ≤ _
      rw [(prodInr (E := PiLp 2 (fun _ : Fin (stepAt j).D => E j))).norm_map]
      exact (stepAt j).u_est
    have hδ_geom : (tower (j + 2)).δ ≤ (2 : ℝ)⁻¹ ^ (j + 2) := by
      have h := geometric_decay_le δ_half 0 (j + 2)
      simp only [zero_add] at h
      have h0 : (tower 0).δ = 1 := rfl
      simpa [h0] using h
    have hnorm2 : ‖(R_op (j + 1) - A_lim) (u_witness j)‖ ≤ 2 * ((2 : ℝ)⁻¹ ^ (j + 2)) := by
      have hu1 : ‖u_witness j‖ = 1 := u_witness_orthonormal.1 j
      calc ‖(R_op (j + 1) - A_lim) (u_witness j)‖
          ≤ ‖R_op (j + 1) - A_lim‖ * ‖u_witness j‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖A_lim - R_op (j + 1)‖ := by rw [hu1, mul_one, norm_sub_rev (R_op (j + 1)) A_lim]
        _ ≤ 2 * (tower (j + 2)).δ := norm_A_lim_sub_R_op (j + 1)
        _ ≤ 2 * ((2 : ℝ)⁻¹ ^ (j + 2)) := by linarith
    have hdecomp : ((1 : H_lim →L[ℂ] H_lim) - A_lim) (u_witness j) =
        ((1 : H_lim →L[ℂ] H_lim) - R_op (j + 1)) (u_witness j) +
        (R_op (j + 1) - A_lim) (u_witness j) := by
      simp only [sub_apply]; abel
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add hnorm1 hnorm2)
  have hlim1 : Tendsto (fun j : ℕ => (2 : ℝ) ^ (-(j : ℤ) - 1)) atTop (nhds 0) := by
    have hrew : (fun j : ℕ => (2 : ℝ) ^ (-(j : ℤ) - 1)) = fun j : ℕ => (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ j := by
      ext j
      rw [show -(j : ℤ) - 1 = (-1 : ℤ) + (-(j : ℕ) : ℤ) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, zpow_neg, zpow_natCast, inv_pow]
    rw [hrew]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num)).const_mul (2 : ℝ)⁻¹
  have hlim2 : Tendsto (fun j : ℕ => 2 * ((2 : ℝ)⁻¹ ^ (j + 2))) atTop (nhds 0) := by
    have hpow : Tendsto (fun j : ℕ => (2 : ℝ)⁻¹ ^ (j + 2)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    simpa using hpow.const_mul (2 : ℝ)
  exact squeeze_zero (fun j => norm_nonneg _) hle (by simpa using hlim1.add hlim2)

lemma one_mem_spectrum_A_lim : (1 : ℂ) ∈ spectrum ℂ A_lim := by
  apply essentialSpectrum_subset_spectrum A_lim
  apply subset_essentialSpectrum_of_orthonormal_weyl u_witness_orthonormal
  have hrew : (fun j : ℕ => ‖(A_lim - (1 : ℂ) • ContinuousLinearMap.id ℂ H_lim) (u_witness j)‖) =
      fun j : ℕ => ‖((1 : H_lim →L[ℂ] H_lim) - A_lim) (u_witness j)‖ := by
    ext j
    have : (A_lim - (1 : ℂ) • ContinuousLinearMap.id ℂ H_lim) (u_witness j) =
        -(((1 : H_lim →L[ℂ] H_lim) - A_lim) (u_witness j)) := by
      simp [sub_eq_add_neg, add_comm]
    rw [this, norm_neg]
  rw [hrew]
  exact tendsto_one_sub_A_lim_u_witness

lemma zero_mem_spectrum_A_lim : (0 : ℂ) ∈ spectrum ℂ A_lim := by
  have hR_not_unit : ∀ m : ℕ, ¬ IsUnit (R_op m) := by
    intro m ⟨u, hu⟩
    -- Pick the last cyclic basis vector of `S_op m`: it is nonzero and mapped to `0`.
    obtain ⟨v_cyc, hv_cyc⟩ := (tower m).S_cyc.2
    have hd : 1 ≤ Module.finrank ℂ (tower m).E := Module.finrank_pos
    let b := (tower m).S_cyc.cyclicBasis hv_cyc
    let v : E m := b ⟨Module.finrank ℂ (tower m).E - 1, by omega⟩
    have hv_ne : v ≠ 0 := b.ne_zero ⟨Module.finrank ℂ (tower m).E - 1, by omega⟩
    have hSv : S_op m v = 0 := by
      have hv_eq : v = ((tower m).S ^ (Module.finrank ℂ (tower m).E - 1)) v_cyc :=
        (tower m).S_cyc.cyclicBasis_apply hv_cyc ⟨Module.finrank ℂ (tower m).E - 1, by omega⟩
      rw [hv_eq]
      have hdecomp : Module.finrank ℂ (tower m).E = (Module.finrank ℂ (tower m).E - 1) + 1 := by omega
      have h1 : (tower m).S (((tower m).S ^ (Module.finrank ℂ (tower m).E - 1)) v_cyc) =
          ((tower m).S ^ Module.finrank ℂ (tower m).E) v_cyc := by
        conv_rhs => rw [hdecomp, pow_succ']
        rfl
      change (tower m).S (((tower m).S ^ (Module.finrank ℂ (tower m).E - 1)) v_cyc) = 0
      rw [h1, (tower m).S_cyc.pow_finrank_eq_zero, zero_apply]
    have hRv : R_op m (embed E ι_map m v) = 0 := by
      rw [R_op_apply_embed_self, hSv, map_zero]
    have hinv : (↑u⁻¹ : H_lim →L[ℂ] H_lim) (R_op m (embed E ι_map m v)) = embed E ι_map m v := by
      rw [← hu]
      change ((↑u⁻¹ : H_lim →L[ℂ] H_lim) * (u : H_lim →L[ℂ] H_lim)) (embed E ι_map m v) = _
      rw [Units.inv_mul]; rfl
    rw [hRv, map_zero] at hinv
    exact hv_ne ((embed E ι_map m).injective (by simpa using hinv.symm))
  intro h0
  change IsUnit (algebraMap ℂ (H_lim →L[ℂ] H_lim) 0 - A_lim) at h0
  have hA_unit : IsUnit A_lim := by
    have hneg : algebraMap ℂ (H_lim →L[ℂ] H_lim) 0 - A_lim = -A_lim := by simp
    rw [hneg] at h0
    simpa using h0.neg
  rcases hA_unit with ⟨u, hu⟩
  have : Nontrivial (H_lim →L[ℂ] H_lim) := by
    let one₀ : E 0 := (1 : ℂ)
    refine ⟨1, 0, fun h => ?_⟩
    have h1 := congrArg (fun T : H_lim →L[ℂ] H_lim => T (embed E ι_map 0 one₀)) h
    have hne : embed E ι_map 0 one₀ ≠ 0 := by
      intro hz
      have hnorm := embed_norm E ι_map 0 one₀
      rw [hz, norm_zero] at hnorm
      have h1_norm : ‖one₀‖ = 1 := by change ‖(1 : ℂ)‖ = 1; exact norm_one
      rw [h1_norm] at hnorm
      norm_num at hnorm
    exact hne (by simpa using h1)
  have hpos : 0 < ‖(↑u⁻¹ : H_lim →L[ℂ] H_lim)‖ := clm_units_norm_pos u⁻¹
  have htend_geom : Tendsto (fun m : ℕ => 2 * ((2 : ℝ)⁻¹ ^ (m + 1))) atTop (nhds 0) := by
    have hpow : Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ ^ (m + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa using hpow.const_mul (2 : ℝ)
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    ((tendsto_order.mp htend_geom).2 ‖(↑u⁻¹ : H_lim →L[ℂ] H_lim)‖⁻¹ (inv_pos.mpr hpos))
  have hdist : ‖R_op m - A_lim‖ < ‖(↑u⁻¹ : H_lim →L[ℂ] H_lim)‖⁻¹ := by
    have hδ_geom : (tower (m + 1)).δ ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by
      have h := geometric_decay_le δ_half 0 (m + 1)
      simp only [zero_add] at h
      have h0 : (tower 0).δ = 1 := rfl
      simpa [h0] using h
    calc ‖R_op m - A_lim‖ = ‖A_lim - R_op m‖ := norm_sub_rev (R_op m) A_lim
      _ ≤ 2 * (tower (m + 1)).δ := norm_A_lim_sub_R_op m
      _ ≤ 2 * ((2 : ℝ)⁻¹ ^ (m + 1)) := by linarith
      _ < ‖(↑u⁻¹ : H_lim →L[ℂ] H_lim)‖⁻¹ := hm m le_rfl
  have hRm_unit : IsUnit ((u : H_lim →L[ℂ] H_lim) + (R_op m - A_lim)) :=
    clm_isUnit_add u (R_op m - A_lim) hdist
  have heq : (u : H_lim →L[ℂ] H_lim) + (R_op m - A_lim) = R_op m := by rw [hu]; abel
  rw [heq] at hRm_unit
  exact hR_not_unit m hRm_unit

/-- Nilpotent resolvent inverse for `z • 1 - S` when `S ^ d = 0` and `z ≠ 0`. -/
private lemma nilpotent_resolvent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : E →L[ℂ] E} {d : ℕ} (hSd : S ^ d = 0) (hS : ‖S‖ ≤ 1)
    {z : ℂ} (hz : z ≠ 0) {K : ℝ} (hK : ‖z‖⁻¹ ≤ K) :
    let Q : E →L[ℂ] E := ∑ k ∈ Finset.range d, (z⁻¹ ^ (k + 1)) • (S ^ k)
    (z • (1 : E →L[ℂ] E) - S) * Q = 1 ∧
    Q * (z • (1 : E →L[ℂ] E) - S) = 1 ∧
    ‖Q‖ ≤ ∑ k ∈ Finset.range d, K ^ (k + 1) := by
  intro Q
  have hmul_left : (z • (1 : E →L[ℂ] E) - S) * Q = 1 := by
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∑ k ∈ Finset.range d, (z • (1 : E →L[ℂ] E)) * ((z⁻¹ ^ (k + 1)) • (S ^ k)) =
        ∑ k ∈ Finset.range d, (z⁻¹ ^ k) • (S ^ k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_mul_assoc, one_mul, smul_smul, pow_succ', ← mul_assoc,
        mul_inv_cancel₀ hz, one_mul]
    have h2 : ∑ k ∈ Finset.range d, S * ((z⁻¹ ^ (k + 1)) • (S ^ k)) =
        ∑ k ∈ Finset.range d, (z⁻¹ ^ (k + 1)) • (S ^ (k + 1)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_smul_comm, ← pow_succ']
    rw [h1, h2, ← Finset.sum_sub_distrib]
    have htel := Finset.sum_range_sub' (fun k => (z⁻¹ ^ k) • (S ^ k)) d
    rw [htel, pow_zero, pow_zero, one_smul, hSd, smul_zero, sub_zero]
  have hcomm : Commute (z • (1 : E →L[ℂ] E) - S) Q := by
    dsimp [Q]
    refine Commute.sum_right _ _ _ (fun k _ => ?_)
    refine Commute.smul_right ?_ _
    exact (Commute.one_left _).smul_left z |>.sub_left (Commute.pow_right (Commute.refl S) k)
  refine ⟨hmul_left, by rw [← hcomm.eq, hmul_left], ?_⟩
  calc ‖Q‖ ≤ ∑ k ∈ Finset.range d, ‖(z⁻¹ ^ (k + 1)) • (S ^ k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range d, K ^ (k + 1) := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_smul, norm_pow, norm_inv]
        have hSk : ‖S ^ k‖ ≤ 1 := by
          cases k with
          | zero => exact ContinuousLinearMap.norm_id_le
          | succ n =>
            calc ‖S ^ (n + 1)‖ ≤ ‖S‖ ^ (n + 1) := norm_pow_le' S (Nat.succ_pos n)
              _ ≤ 1 ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg S) hS _
              _ = 1 := one_pow _
        have hK0 : 0 ≤ K := (inv_nonneg.mpr (norm_nonneg z)).trans hK
        have hpow : (‖z‖⁻¹) ^ (k + 1) ≤ K ^ (k + 1) :=
          pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg z)) hK _
        calc (‖z‖⁻¹) ^ (k + 1) * ‖S ^ k‖
            ≤ K ^ (k + 1) * 1 := mul_le_mul hpow hSk (norm_nonneg _) (pow_nonneg hK0 _)
          _ = K ^ (k + 1) := mul_one _

/-- Spectral inclusion `σ(A_lim) ⊆ [0, 1]`. -/
lemma spectrum_A_lim_subset_Icc :
    spectrum ℂ A_lim ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) 1 := by
  apply spectrum_subset_of_resolvent_approx (R := R_op)
  intro z hz
  -- 1. Distance from z to [0, 1] is positive.
  have hcomp : IsCompact (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hopen : IsOpen (Complex.ofReal '' Set.Icc (0 : ℝ) 1)ᶜ := hcomp.isClosed.isOpen_compl
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen z hz
  -- 2. Choose m with 2^(-m) ≤ r.
  have htend : Tendsto (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 r hr_pos)
  have h2m_le_r : (2 : ℝ) ^ (-(m : ℤ)) ≤ r := by
    have h1 : ((2 : ℝ)⁻¹) ^ m < r := hm m le_rfl
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact h1.le
  have hdist_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, (2 : ℝ) ^ (-(m : ℤ)) ≤ ‖z - (x : ℂ)‖ := by
    intro x hx
    have hnot : (x : ℂ) ∉ Metric.ball z r := by
      intro hmem
      exact hr_ball hmem ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hnot
    exact h2m_le_r.trans hnot
  -- 3. Resolvent of S_op m at z has norm ≤ M_m.
  set M_m := M_const m (tower m)
  have hMm_pos : 0 < M_m := M_const_pos m (tower m)
  have hz_ge : (2 : ℝ) ^ (-(m : ℤ)) ≤ ‖z‖ := by
    simpa using hdist_ge 0 ⟨le_rfl, zero_le_one⟩
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hz_ge)
  have hz_inv : ‖z‖⁻¹ ≤ (2 : ℝ) ^ m := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
    calc ‖z‖⁻¹ ≤ ((2 : ℝ) ^ (-(m : ℤ)))⁻¹ := inv_anti₀ hpos hz_ge
      _ = (2 : ℝ) ^ m := by rw [zpow_neg, zpow_natCast, inv_inv]
  let Q₀ : E m →L[ℂ] E m :=
    ∑ k ∈ Finset.range (Module.finrank ℂ (E m)), (z⁻¹ ^ (k + 1)) • ((S_op m) ^ k)
  obtain ⟨hQ₀_R, hQ₀_L, hQ₀_norm'⟩ :=
    nilpotent_resolvent (tower m).S_cyc.pow_finrank_eq_zero (tower m).S_norm.le hz_ne hz_inv
  have hQ₀_norm : ‖Q₀‖ ≤ M_m := by
    have heq : ∑ k ∈ Finset.range (Module.finrank ℂ (E m)), ((2 : ℝ) ^ m) ^ (k + 1) =
        ∑ k ∈ Finset.range (Module.finrank ℂ (E m)), (2 : ℝ) ^ (m * (k + 1)) := by
      apply Finset.sum_congr rfl
      intro k _; rw [← pow_mul]
    rw [heq] at hQ₀_norm'
    exact hQ₀_norm'.trans (M_const_ge_sum m (tower m))
  -- 4. Resolvent of (stepAt j).W for j ≥ m has norm ≤ 2^(m+1) ≤ M_m.
  have hW_inv_ex : ∀ j : ℕ, m ≤ j →
      ∃ Q_W : EuclideanSpace ℂ (Fin (stepAt j).ℓ) →L[ℂ] EuclideanSpace ℂ (Fin (stepAt j).ℓ),
        (z • (1 : EuclideanSpace ℂ (Fin (stepAt j).ℓ) →L[ℂ] EuclideanSpace ℂ (Fin (stepAt j).ℓ)) -
            (stepAt j).W) * Q_W = 1 ∧
        Q_W * (z • (1 : EuclideanSpace ℂ (Fin (stepAt j).ℓ) →L[ℂ] EuclideanSpace ℂ (Fin (stepAt j).ℓ)) -
            (stepAt j).W) = 1 ∧
        ‖Q_W‖ ≤ M_m := by
    intro j hmj
    have hd_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ) - 1) := by positivity
    obtain ⟨Q_W, hR, hL, hnorm⟩ := (stepAt j).W_res z ((2 : ℝ) ^ (-(m : ℤ) - 1)) hd_pos (fun x hx => by
      have h1 : (2 : ℝ) ^ (-(j : ℤ) - 3) ≤ (2 : ℝ) ^ (-(m : ℤ) - 3) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-(m : ℤ) - 1) + (2 : ℝ) ^ (-(m : ℤ) - 3) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
        have ha : (2 : ℝ) ^ (-(m : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
          rw [show -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        have hb : (2 : ℝ) ^ (-(m : ℤ) - 3) = (1 / 8 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
          rw [show -(m : ℤ) - 3 = (-3 : ℤ) + -(m : ℤ) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        rw [ha, hb]
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by positivity
        linarith
      linarith [hdist_ge x hx])
    have hinv_eq : ((2 : ℝ) ^ (-(m : ℤ) - 1))⁻¹ = (2 : ℝ) ^ (m + 1) := by
      rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_inv]
    rw [hinv_eq] at hnorm
    exact ⟨Q_W, hR, hL, hnorm.trans (M_const_ge_pow m (tower m))⟩
  let Q_W : ∀ (j : ℕ), m ≤ j →
      (EuclideanSpace ℂ (Fin (stepAt j).ℓ) →L[ℂ] EuclideanSpace ℂ (Fin (stepAt j).ℓ)) :=
    fun j hj => Classical.choose (hW_inv_ex j hj)
  have hQW_R : ∀ (j : ℕ) (hj : m ≤ j),
      (z • (1 : EuclideanSpace ℂ (Fin (stepAt j).ℓ) →L[ℂ] EuclideanSpace ℂ (Fin (stepAt j).ℓ)) -
          (stepAt j).W) * Q_W j hj = 1 :=
    fun j hj => (Classical.choose_spec (hW_inv_ex j hj)).1
  have hQW_L : ∀ (j : ℕ) (hj : m ≤ j),
      Q_W j hj * (z • (1 : EuclideanSpace ℂ (Fin (stepAt j).ℓ) →L[ℂ] EuclideanSpace ℂ (Fin (stepAt j).ℓ)) -
          (stepAt j).W) = 1 :=
    fun j hj => (Classical.choose_spec (hW_inv_ex j hj)).2.1
  have hQW_norm : ∀ (j : ℕ) (hj : m ≤ j), ‖Q_W j hj‖ ≤ M_m :=
    fun j hj => (Classical.choose_spec (hW_inv_ex j hj)).2.2
  -- 5. Build compatible tail family of inverses `Qfin j hj` on `E j` (`j ≥ m`).
  let Qfin : ∀ (j : ℕ), m ≤ j → (E j →L[ℂ] E j) := fun j hj =>
    Nat.leRec (n := m) (m := j) (motive := fun k _ => E k →L[ℂ] E k)
      Q₀
      (fun {k} hk X => prodOp (piBlockDiag X (stepAt k).D) (Q_W k hk))
      hj
  have hQfin_self : Qfin m (le_refl m) = Q₀ := Nat.leRec_self _ _
  have hQfin_succ : ∀ (j : ℕ) (hj : m ≤ j),
      Qfin (j + 1) (Nat.le_succ_of_le hj) =
        prodOp (piBlockDiag (Qfin j hj) (stepAt j).D) (Q_W j hj) :=
    fun j hj => Nat.leRec_succ _ _ hj
  have hQfin_compat : ∀ j (hj : m ≤ j) (x : E j),
      Qfin (j + 1) (Nat.le_succ_of_le hj) (ι_map j x) = ι_map j (Qfin j hj x) := by
    intro j hj x
    rw [hQfin_succ]
    exact prodOp_piBlockDiag_slotDiagEmbed (stepAt j).D (by have := (stepAt j).hD; omega)
      (Qfin j hj) (Q_W j hj) x
  have hQfin_norm : ∀ j (hj : m ≤ j), ‖Qfin j hj‖ ≤ M_m := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rw [hQfin_self]; exact hQ₀_norm
    | succ j hj ih =>
      rw [hQfin_succ j hj]
      change ‖prodOp (piBlockDiag (Qfin j hj) (stepAt j).D) (Q_W j hj)‖ ≤ M_m
      exact (norm_prodOp_le _ _).trans
        (max_le ((norm_piBlockDiag_le _ _).trans ih) (hQW_norm j hj))
  -- 6. Verify mutual inverses on every E j (j ≥ m).
  let Tfin : ∀ (j : ℕ), m ≤ j → (E j →L[ℂ] E j) := fun j hj => z • 1 - Rfin m hj
  have hTfin_compat : ∀ j (hj : m ≤ j) (x : E j),
      Tfin (j + 1) (Nat.le_succ_of_le hj) (ι_map j x) = ι_map j (Tfin j hj x) := by
    intro j hj x
    simp only [Tfin, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
      Rfin_compat m j hj x]
  have hTfin_norm : ∀ j (hj : m ≤ j), ‖Tfin j hj‖ ≤ ‖z‖ + 1 := by
    intro j hj
    dsimp [Tfin]
    calc ‖z • (1 : E j →L[ℂ] E j) - Rfin m hj‖
        ≤ ‖z • (1 : E j →L[ℂ] E j)‖ + ‖Rfin m hj‖ := norm_sub_le _ _
      _ ≤ ‖z‖ * 1 + 1 := by
          apply add_le_add _ (Rfin_norm_le_one m j hj)
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg z)
      _ = ‖z‖ + 1 := by ring
  have hTQ : ∀ j (hj : m ≤ j), Tfin j hj * Qfin j hj = 1 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      dsimp [Tfin]; rw [Rfin_self, hQfin_self]; exact hQ₀_R
    | succ j hj ih =>
      dsimp [Tfin] at ih ⊢
      rw [Rfin_succ m hj, hQfin_succ j hj]
      change (z • (1 : ExtSpace (E j) (stepAt j).D (stepAt j).ℓ →L[ℂ]
            ExtSpace (E j) (stepAt j).D (stepAt j).ℓ) -
          prodOp (piBlockDiag (Rfin m hj) (stepAt j).D) (stepAt j).W) *
          prodOp (piBlockDiag (Qfin j hj) (stepAt j).D) (Q_W j hj) = 1
      have hsub : z • (1 : ExtSpace (E j) (stepAt j).D (stepAt j).ℓ →L[ℂ]
            ExtSpace (E j) (stepAt j).D (stepAt j).ℓ) -
          prodOp (piBlockDiag (Rfin m hj) (stepAt j).D) (stepAt j).W =
          prodOp (piBlockDiag (z • 1 - Rfin m hj) (stepAt j).D) (z • 1 - (stepAt j).W) := by
        rw [← prodOp_one, ← prodOp_smul, ← prodOp_sub, ← piBlockDiag_one, ← piBlockDiag_smul,
          ← piBlockDiag_sub]
      rw [hsub, ← prodOp_mul, ← piBlockDiag_mul, ih, piBlockDiag_one, hQW_R j hj, prodOp_one]
  have hQT : ∀ j (hj : m ≤ j), Qfin j hj * Tfin j hj = 1 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      dsimp [Tfin]; rw [Rfin_self, hQfin_self]; exact hQ₀_L
    | succ j hj ih =>
      dsimp [Tfin] at ih ⊢
      rw [Rfin_succ m hj, hQfin_succ j hj]
      change prodOp (piBlockDiag (Qfin j hj) (stepAt j).D) (Q_W j hj) *
          (z • (1 : ExtSpace (E j) (stepAt j).D (stepAt j).ℓ →L[ℂ]
            ExtSpace (E j) (stepAt j).D (stepAt j).ℓ) -
          prodOp (piBlockDiag (Rfin m hj) (stepAt j).D) (stepAt j).W) = 1
      have hsub : z • (1 : ExtSpace (E j) (stepAt j).D (stepAt j).ℓ →L[ℂ]
            ExtSpace (E j) (stepAt j).D (stepAt j).ℓ) -
          prodOp (piBlockDiag (Rfin m hj) (stepAt j).D) (stepAt j).W =
          prodOp (piBlockDiag (z • 1 - Rfin m hj) (stepAt j).D) (z • 1 - (stepAt j).W) := by
        rw [← prodOp_one, ← prodOp_smul, ← prodOp_sub, ← piBlockDiag_one, ← piBlockDiag_smul,
          ← piBlockDiag_sub]
      rw [hsub, ← prodOp_mul, ← piBlockDiag_mul, ih, piBlockDiag_one, hQW_L j hj, prodOp_one]
  -- 7. Extend to a unit `u` on `H_lim` and check `M_m * ‖A - R_m‖ < 1`.
  let u : (H_lim →L[ℂ] H_lim)ˣ :=
    extendOperator_unit (by positivity : 0 ≤ ‖z‖ + 1) hMm_pos.le
      Tfin Qfin hTfin_compat hQfin_compat hTfin_norm hQfin_norm hTQ hQT
  refine ⟨m, M_m, u, hMm_pos, ?_, ?_, ?_⟩
  · refine eq_of_eq_on_embed_ge E ι_map (m₀ := m) (fun j hj x => ?_)
    change extendOperator (by positivity : 0 ≤ ‖z‖ + 1) Tfin hTfin_compat hTfin_norm
        (embed E ι_map j x) = (z • (1 : H_lim →L[ℂ] H_lim) - R_op m) (embed E ι_map j x)
    rw [extendOperator_apply_embed (by positivity : 0 ≤ ‖z‖ + 1) Tfin hTfin_compat hTfin_norm j hj x]
    simp only [Tfin, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
      R_op_apply_embed m hj x]
  · exact norm_extendOperator_le hMm_pos.le Qfin hQfin_compat hQfin_norm
  · have hδ_M : (tower (m + 1)).δ ≤ 1 / (4 * M_m) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    calc M_m * ‖A_lim - R_op m‖
        ≤ M_m * (2 * (tower (m + 1)).δ) := mul_le_mul_of_nonneg_left (norm_A_lim_sub_R_op m) hMm_pos.le
      _ ≤ M_m * (2 * (1 / (4 * M_m))) := by
          apply mul_le_mul_of_nonneg_left _ hMm_pos.le
          linarith
      _ = 1 / 2 := by field_simp [hMm_pos.ne']; ring
      _ < 1 := by norm_num

end DirectInterval

/-! ### Exported Public Theorems (Appendix B, Proposition B.1) -/

export DirectInterval (interval_poly_lifts interval_extension_step)

/-- **Proposition B.1 (Unconditional Runge-free construction for `[0, 1]`)**:
On any separable infinite-dimensional complex Hilbert space `H`, there exists a transitive `C₀₀`
contraction `A : H →L[ℂ] H` and an orthonormal sequence `u : ℕ → H` with `‖(I - A) u_j‖ → 0`
such that `0 ∈ σ(A)`, `1 ∈ σ(A)`, and `σ(A) ⊆ [0, 1]`. -/
theorem prop_interval_direct_unconditional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ (A : H →L[ℂ] H) (u : ℕ → H),
      IsContraction A ∧ IsC00 A ∧ IsTransitive A ∧
      Orthonormal ℂ u ∧
      Tendsto (fun j => ‖((1 : H →L[ℂ] H) - A) (u j)‖) atTop (nhds 0) ∧
      (0 : ℂ) ∈ spectrum ℂ A ∧
      (1 : ℂ) ∈ spectrum ℂ A ∧
      spectrum ℂ A ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) 1 := by
  have hinf_lim : ¬ FiniteDimensional ℂ DirectInterval.H_lim :=
    InductiveHilbert.not_finiteDimensional DirectInterval.E DirectInterval.ι_map
      (fun N => ⟨N, by have := DirectInterval.finrank_ge_succ N; omega⟩)
  obtain ⟨U⟩ := exists_unitary_equiv (H₁ := DirectInterval.H_lim) (H₂ := H) hinf_lim hinf
  refine ⟨unitaryConj U DirectInterval.A_lim, fun j => U (DirectInterval.u_witness j),
    isContraction_unitaryConj DirectInterval.A_lim_isContraction U,
    isC00_unitaryConj DirectInterval.A_lim_isC00 U,
    isTransitive_unitaryConj DirectInterval.A_lim_isTransitive U, ?_, ?_, ?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    rw [U.inner_map_map]
    exact (orthonormal_iff_ite.mp DirectInterval.u_witness_orthonormal) i j
  · refine DirectInterval.tendsto_one_sub_A_lim_u_witness.congr fun j => ?_
    have heq : ((1 : H →L[ℂ] H) - unitaryConj U DirectInterval.A_lim) (U (DirectInterval.u_witness j)) =
        U (((1 : DirectInterval.H_lim →L[ℂ] DirectInterval.H_lim) - DirectInterval.A_lim)
          (DirectInterval.u_witness j)) := by
      simp [unitaryConj_apply, map_sub]
    rw [heq, U.norm_map]
  · rw [spectrum_unitaryConj]; exact DirectInterval.zero_mem_spectrum_A_lim
  · rw [spectrum_unitaryConj]; exact DirectInterval.one_mem_spectrum_A_lim
  · rw [spectrum_unitaryConj]; exact DirectInterval.spectrum_A_lim_subset_Icc

/-- **Proposition B.1 (With Riesz Connectedness)**:
On any separable infinite-dimensional complex Hilbert space `H`, assuming `RieszConnectedness H`,
the elementary Runge-free transitive `C₀₀` contraction `A` constructed in Appendix B satisfies
`σ(A) = [0, 1]`. -/
theorem prop_interval_direct
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    (hRiesz : RieszConnectedness H) :
    ∃ (A : H →L[ℂ] H) (u : ℕ → H),
      IsContraction A ∧ IsC00 A ∧ IsTransitive A ∧
      Orthonormal ℂ u ∧
      Tendsto (fun j => ‖((1 : H →L[ℂ] H) - A) (u j)‖) atTop (nhds 0) ∧
      spectrum ℂ A = Complex.ofReal '' Set.Icc (0 : ℝ) 1 := by
  have hnt : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hinf inferInstance
  obtain ⟨A, u, hcontr, hc00, htr, horth, hu, h0, h1, hsub⟩ :=
    prop_interval_direct_unconditional hinf
  refine ⟨A, u, hcontr, hc00, htr, horth, hu, ?_⟩
  apply Set.Subset.antisymm hsub
  have hconn : IsConnected (spectrum ℂ A) := hRiesz.isConnected_spectrum hnt A htr
  have hre_conn : IsPreconnected (Complex.re '' spectrum ℂ A) :=
    (hconn.image Complex.re Complex.continuous_re.continuousOn).isPreconnected
  have hre_ord : (Complex.re '' spectrum ℂ A).OrdConnected := hre_conn.ordConnected
  have h0_re : (0 : ℝ) ∈ Complex.re '' spectrum ℂ A := ⟨0, h0, Complex.zero_re⟩
  have h1_re : (1 : ℝ) ∈ Complex.re '' spectrum ℂ A := ⟨1, h1, Complex.one_re⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx_re : x ∈ Complex.re '' spectrum ℂ A := hre_ord.out h0_re h1_re hx
  rcases hx_re with ⟨z, hz_spec, hz_re⟩
  rcases hsub hz_spec with ⟨y, _, rfl⟩
  have hyx : y = x := by simpa using hz_re
  rwa [← hyx]

end SpectraTransitive
