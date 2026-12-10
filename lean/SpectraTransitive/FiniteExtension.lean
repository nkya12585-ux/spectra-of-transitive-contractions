import SpectraTransitive.Defs
import SpectraTransitive.Coupling
import SpectraTransitive.NilpotentApprox
import SpectraTransitive.SchurNilpotent
import SpectraTransitive.PeakInterpolation
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Section 5: The Finite Extension (Proposition 5.1)

This module formalizes Section 5 (Proposition 5.1: One extension step) of
*Spectra of Transitive Contractions and Halmos's Third Problem*:

1. **Diagonal block operators** `diagBlockCLM` on `F = PiLp 2 (fun _ : Fin nF => E)`:
   adjoint, normality, norm bounds, polynomial functional calculus, lower bounds,
   resolvent bounds, and unit eigenvectors for marked eigenvalues.
2. **Direct sum operators** `prodDiagCLM` on `M = WithLp 2 (E × F)` and lifting
   operators `liftOp` from `EuclideanSpace ℂ (Fin N)` to `PiLp 2 (fun _ : Fin N => E)`
   with Parseval norm bound `‖liftOp V‖ ≤ ‖V‖`, plus the Schur filtration proof that
   `slot0Op t N hN + liftOp V` is nilpotent.
3. **Old-block inclusions & step embedding**:
   `oldBlockInclMinus`, `oldBlockInclPlus : E →ₗᵢ[ℂ] E_next`, their adjoints,
   orthogonality, the isometry `stepEmbedding = (J_minus + J_plus) / √2`,
   intertwining with `piBlockDiag (prodDiagCLM X DF) D` and its adjoint,
   and orthogonality of `F`-block vectors to `range ι`.
4. **Core extension step** (`extension_step`, packed into `ExtensionStepResult`):
   combining `lemma_nilpotent_approx_marked`, `exists_cyclicNilpotent_near`,
   and `claude_coupling` to achieve Steps 2–5 of Proposition 5.1 (usable directly
   by both Theorem 1.1 and Proposition 8.3).
5. **Step 1 scalar data helper** (`choose_extension_step_from_geometry`) and the
   full self-contained **Proposition 5.1** (`prop_extension_step`).
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace BigOperators
open Filter Metric Set Polynomial ContinuousLinearMap

namespace SpectraTransitive

/-! ### Section 1: Diagonal Normal Operators `diagBlockCLM` on `PiLp 2 (fun _ : Fin n => E)` -/

section DiagBlock

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Helper to deduce `‖x‖ ≤ C * ‖y‖` from `‖x‖^2 ≤ C^2 * ‖y‖^2`. -/
private lemma norm_le_of_sq_le_aux {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] {x : α} {y : β} {C : ℝ} (hC : 0 ≤ C)
    (h : ‖x‖ ^ 2 ≤ C ^ 2 * ‖y‖ ^ 2) : ‖x‖ ≤ C * ‖y‖ := by
  have h1 : ‖x‖ ^ 2 ≤ (C * ‖y‖) ^ 2 := by rw [mul_pow]; exact h
  have h2 : |‖x‖| ≤ |C * ‖y‖| := sq_le_sq.mp h1
  rwa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (mul_nonneg hC (norm_nonneg y))] at h2

/-- Scalar block-diagonal operator on `PiLp 2 (fun _ : Fin n => E)` acting as
`(diagBlockCLM d y) k = d k • y k`. -/
def diagBlockCLM {n : ℕ} (d : Fin n → ℂ) :
    PiLp 2 (fun _ : Fin n => E) →L[ℂ] PiLp 2 (fun _ : Fin n => E) :=
  LinearMap.mkContinuous
    { toFun := fun y => WithLp.toLp 2 (fun k : Fin n => d k • y k)
      map_add' := fun y₁ y₂ => by ext k; simp [smul_add]
      map_smul' := fun c y => by
        ext k
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_smul, mul_comm] }
    (∑ k : Fin n, ‖d k‖)
    (fun y => by
      have hC : 0 ≤ ∑ k : Fin n, ‖d k‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      apply norm_le_of_sq_le_aux hC
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      change ‖d k • y k‖ ^ 2 ≤ (∑ j : Fin n, ‖d j‖) ^ 2 * ‖y k‖ ^ 2
      rw [norm_smul, mul_pow]
      have hdk : ‖d k‖ ≤ ∑ j : Fin n, ‖d j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (d j)) (Finset.mem_univ k)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdk 2) (sq_nonneg _))

@[simp]
lemma diagBlockCLM_apply {n : ℕ} (d : Fin n → ℂ) (y : PiLp 2 (fun _ : Fin n => E)) (k : Fin n) :
    diagBlockCLM d y k = d k • y k := rfl

lemma diagBlockCLM_zero (n : ℕ) :
    diagBlockCLM (E := E) (fun _ : Fin n => (0 : ℂ)) = 0 := by
  ext y k; simp

lemma diagBlockCLM_one (n : ℕ) :
    diagBlockCLM (E := E) (fun _ : Fin n => (1 : ℂ)) = 1 := by
  ext y k; simp

lemma diagBlockCLM_add {n : ℕ} (d₁ d₂ : Fin n → ℂ) :
    diagBlockCLM (E := E) (fun k => d₁ k + d₂ k) = diagBlockCLM d₁ + diagBlockCLM d₂ := by
  ext y k; simp [add_smul]

lemma diagBlockCLM_sub {n : ℕ} (d₁ d₂ : Fin n → ℂ) :
    diagBlockCLM (E := E) (fun k => d₁ k - d₂ k) = diagBlockCLM d₁ - diagBlockCLM d₂ := by
  ext y k; simp [sub_smul]

lemma diagBlockCLM_smul {n : ℕ} (c : ℂ) (d : Fin n → ℂ) :
    diagBlockCLM (E := E) (fun k => c * d k) = c • diagBlockCLM d := by
  ext y k; simp [mul_smul]

lemma diagBlockCLM_mul {n : ℕ} (d₁ d₂ : Fin n → ℂ) :
    diagBlockCLM (E := E) (fun k => d₁ k * d₂ k) = diagBlockCLM d₁ * diagBlockCLM d₂ := by
  ext y k
  change (d₁ k * d₂ k) • y k = d₁ k • (d₂ k • y k)
  rw [mul_smul]

lemma diagBlockCLM_pow {n : ℕ} (d : Fin n → ℂ) (m : ℕ) :
    diagBlockCLM (E := E) (fun k => d k ^ m) = diagBlockCLM d ^ m := by
  induction m with
  | zero => simpa using diagBlockCLM_one (E := E) n
  | succ m ih =>
    have h1 : (fun k : Fin n => d k ^ (m + 1)) = fun k => d k ^ m * d k := by
      ext k; exact pow_succ (d k) m
    rw [h1, diagBlockCLM_mul, ih, pow_succ]

/-- Adjoint of `diagBlockCLM d` is `diagBlockCLM (conj ∘ d)`. -/
theorem diagBlockCLM_adjoint [CompleteSpace E] {n : ℕ} (d : Fin n → ℂ) :
    ContinuousLinearMap.adjoint (diagBlockCLM (E := E) d) =
      diagBlockCLM (E := E) (fun k => conj (d k)) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff
    (A := diagBlockCLM (E := E) (fun k => conj (d k)))
    (B := diagBlockCLM (E := E) d)).mpr
  intro v w
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [diagBlockCLM_apply, inner_smul_left, inner_smul_right, Complex.conj_conj]

/-- Every scalar block-diagonal operator `diagBlockCLM d` is normal (`IsStarNormal`). -/
theorem diagBlockCLM_isNormal [CompleteSpace E] {n : ℕ} (d : Fin n → ℂ) :
    IsStarNormal (diagBlockCLM (E := E) d) := by
  rw [isStarNormal_iff, ContinuousLinearMap.star_eq_adjoint, diagBlockCLM_adjoint]
  change diagBlockCLM (E := E) (fun k => conj (d k)) * diagBlockCLM d =
    diagBlockCLM d * diagBlockCLM (fun k => conj (d k))
  rw [← diagBlockCLM_mul, ← diagBlockCLM_mul]
  congr 1
  ext k
  ring

/-- Operator norm bound for `diagBlockCLM`: if `∀ k, ‖d k‖ ≤ R` (`0 ≤ R`), then `‖diagBlockCLM d‖ ≤ R`. -/
theorem diagBlockCLM_norm_le {n : ℕ} (d : Fin n → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hd : ∀ k : Fin n, ‖d k‖ ≤ R) :
    ‖diagBlockCLM (E := E) d‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro y
  apply norm_le_of_sq_le_aux hR
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  change ‖d k • y k‖ ^ 2 ≤ R ^ 2 * ‖y k‖ ^ 2
  rw [norm_smul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd k) 2) (sq_nonneg _)

/-- Polynomial functional calculus for `diagBlockCLM`:
`aeval (diagBlockCLM d) p = diagBlockCLM (fun k => p.eval (d k))`. -/
theorem diagBlockCLM_aeval_poly {n : ℕ} (d : Fin n → ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (diagBlockCLM (E := E) d) p =
      diagBlockCLM (E := E) (fun k => p.eval (d k)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, ihp, ihq, ← diagBlockCLM_add]
  | monomial m a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ← diagBlockCLM_pow, ← diagBlockCLM_smul]

/-- Norm bound for polynomial functional calculus of `diagBlockCLM`. -/
theorem diagBlockCLM_aeval_norm_le {n : ℕ} (d : Fin n → ℂ) (p : Polynomial ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hp : ∀ k : Fin n, ‖p.eval (d k)‖ ≤ M) :
    ‖Polynomial.aeval (diagBlockCLM (E := E) d) p‖ ≤ M := by
  rw [diagBlockCLM_aeval_poly]
  exact diagBlockCLM_norm_le _ hM hp

/-- Lower bound for `diagBlockCLM`: if `∀ k, r ≤ ‖d k‖` (`0 ≤ r`), then `r * ‖y‖ ≤ ‖diagBlockCLM d y‖`. -/
theorem diagBlockCLM_lower_bound {n : ℕ} (d : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ k : Fin n, r ≤ ‖d k‖) (y : PiLp 2 (fun _ : Fin n => E)) :
    r * ‖y‖ ≤ ‖diagBlockCLM (E := E) d y‖ := by
  have hsq : (r * ‖y‖) ^ 2 ≤ ‖diagBlockCLM (E := E) d y‖ ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    change r ^ 2 * ‖y k‖ ^ 2 ≤ ‖d k • y k‖ ^ 2
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (hd k) 2) (sq_nonneg _)
  have hnn : 0 ≤ r * ‖y‖ := mul_nonneg hr (norm_nonneg y)
  nlinarith [norm_nonneg (diagBlockCLM (E := E) d y)]

/-- Explicit resolvent and norm bound for `w • 1 - diagBlockCLM d`. -/
theorem diagBlockCLM_resolvent_bound {n : ℕ} (d : Fin n → ℂ) {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ k : Fin n, r ≤ ‖w - d k‖) :
    ∃ R_inv : PiLp 2 (fun _ : Fin n => E) →L[ℂ] PiLp 2 (fun _ : Fin n => E),
      (w • (1 : _) - diagBlockCLM (E := E) d) * R_inv = 1 ∧
      R_inv * (w • (1 : _) - diagBlockCLM (E := E) d) = 1 ∧
      ‖R_inv‖ ≤ r⁻¹ := by
  let R_inv := diagBlockCLM (E := E) (fun k => (w - d k)⁻¹)
  have hsub : w • (1 : PiLp 2 (fun _ : Fin n => E) →L[ℂ] PiLp 2 (fun _ : Fin n => E)) -
      diagBlockCLM d = diagBlockCLM (fun k => w - d k) := by
    rw [← diagBlockCLM_one n, ← diagBlockCLM_smul, ← diagBlockCLM_sub]
    congr 1; ext k; simp
  have hne : ∀ k : Fin n, w - d k ≠ 0 := fun k =>
    norm_pos_iff.mp (lt_of_lt_of_le hr (hd k))
  refine ⟨R_inv, ?_, ?_, ?_⟩
  · rw [hsub, ← diagBlockCLM_mul]
    have h1 : (fun k : Fin n => (w - d k) * (w - d k)⁻¹) = fun _ => 1 := by
      ext k; exact mul_inv_cancel₀ (hne k)
    rw [h1, diagBlockCLM_one]
  · rw [hsub, ← diagBlockCLM_mul]
    have h1 : (fun k : Fin n => (w - d k)⁻¹ * (w - d k)) = fun _ => 1 := by
      ext k; exact inv_mul_cancel₀ (hne k)
    rw [h1, diagBlockCLM_one]
  · apply diagBlockCLM_norm_le _ (inv_nonneg.mpr hr.le)
    intro k
    rw [norm_inv]
    exact inv_anti₀ hr (hd k)

/-- Helper for extensionality in `WithLp 2 (E × F)`. -/
private lemma prodL2_ext {E F : Type*} {a b : WithLp 2 (E × F)}
    (h1 : (WithLp.ofLp a).1 = (WithLp.ofLp b).1)
    (h2 : (WithLp.ofLp a).2 = (WithLp.ofLp b).2) : a = b :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

omit [InnerProductSpace ℂ E] in
/-- Norm of `singleSlot D k b` equals `‖b‖`. -/
lemma norm_singleSlot {D : ℕ} (k : Fin D) (b : E) :
    ‖singleSlot D k b‖ = ‖b‖ := by
  have hsq : ‖singleSlot D k b‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_eq_single k]
    · simp [singleSlot_apply]
    · intro j _ hjk
      simp [singleSlot_apply, hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  nlinarith [norm_nonneg (singleSlot D k b), norm_nonneg b]

/-- Every diagonal entry `d k` of `diagBlockCLM d` has a unit eigenvector when `E` is nontrivial. -/
theorem diagBlockCLM_eigenvector [Nontrivial E] {n : ℕ} (d : Fin n → ℂ) (k : Fin n) :
    ∃ u : PiLp 2 (fun _ : Fin n => E), ‖u‖ = 1 ∧ diagBlockCLM (E := E) d u = d k • u := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let e₀ : E := ((‖x‖ : ℂ)⁻¹) • x
  have he₀ : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  refine ⟨singleSlot n k e₀, ?_, ?_⟩
  · rw [norm_singleSlot, he₀]
  · ext j
    simp only [diagBlockCLM_apply, singleSlot_apply, PiLp.smul_apply]
    split_ifs with h
    · subst h; rfl
    · simp

end DiagBlock

/-! ### Section 2: Direct Sum Operators `prodDiagCLM` on `WithLp 2 (E × F)` -/

section ProdDiag

universe u

variable {E F : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Block-diagonal direct sum operator `X ⊕ Y` on `WithLp 2 (E × F)`. -/
def prodDiagCLM (X : E →L[ℂ] E) (Y : F →L[ℂ] F) :
    WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (X (WithLp.ofLp p).1, Y (WithLp.ofLp p).2)
      map_add' := fun p q => by
        apply WithLp.ofLp_injective 2
        ext <;> simp
      map_smul' := fun c p => by
        apply WithLp.ofLp_injective 2
        ext <;> simp }
    (max ‖X‖ ‖Y‖)
    (fun p => by
      have hM : 0 ≤ max ‖X‖ ‖Y‖ := le_trans (norm_nonneg X) (le_max_left _ _)
      apply norm_le_of_sq_le_aux hM
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add]
      apply add_le_add
      · change ‖X (WithLp.ofLp p).1‖ ^ 2 ≤ (max ‖X‖ ‖Y‖) ^ 2 * ‖(WithLp.ofLp p).1‖ ^ 2
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((X.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
      · change ‖Y (WithLp.ofLp p).2‖ ^ 2 ≤ (max ‖X‖ ‖Y‖) ^ 2 * ‖(WithLp.ofLp p).2‖ ^ 2
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((Y.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2)

@[simp]
lemma prodDiagCLM_apply_fst (X : E →L[ℂ] E) (Y : F →L[ℂ] F) (p : WithLp 2 (E × F)) :
    (prodDiagCLM X Y p).fst = X p.fst := rfl

@[simp]
lemma prodDiagCLM_apply_snd (X : E →L[ℂ] E) (Y : F →L[ℂ] F) (p : WithLp 2 (E × F)) :
    (prodDiagCLM X Y p).snd = Y p.snd := rfl

lemma norm_prodDiagCLM_le (X : E →L[ℂ] E) (Y : F →L[ℂ] F) :
    ‖prodDiagCLM X Y‖ ≤ max ‖X‖ ‖Y‖ :=
  LinearMap.mkContinuous_norm_le _ (le_trans (norm_nonneg X) (le_max_left _ _)) _

lemma prodDiagCLM_zero : prodDiagCLM (0 : E →L[ℂ] E) (0 : F →L[ℂ] F) = 0 := by
  ext p
  exact prodL2_ext (by simp) (by simp)

lemma prodDiagCLM_one : prodDiagCLM (1 : E →L[ℂ] E) (1 : F →L[ℂ] F) = 1 := by
  ext p
  exact prodL2_ext (by simp) (by simp)

lemma prodDiagCLM_add (X₁ X₂ : E →L[ℂ] E) (Y₁ Y₂ : F →L[ℂ] F) :
    prodDiagCLM (X₁ + X₂) (Y₁ + Y₂) = prodDiagCLM X₁ Y₁ + prodDiagCLM X₂ Y₂ := by
  ext p
  exact prodL2_ext (by simp) (by simp)

lemma prodDiagCLM_sub (X₁ X₂ : E →L[ℂ] E) (Y₁ Y₂ : F →L[ℂ] F) :
    prodDiagCLM (X₁ - X₂) (Y₁ - Y₂) = prodDiagCLM X₁ Y₁ - prodDiagCLM X₂ Y₂ := by
  ext p
  exact prodL2_ext (by simp) (by simp)

lemma prodDiagCLM_smul (c : ℂ) (X : E →L[ℂ] E) (Y : F →L[ℂ] F) :
    prodDiagCLM (c • X) (c • Y) = c • prodDiagCLM X Y := by
  ext p
  exact prodL2_ext (by simp) (by simp)

lemma prodDiagCLM_mul (X₁ X₂ : E →L[ℂ] E) (Y₁ Y₂ : F →L[ℂ] F) :
    prodDiagCLM (X₁ * X₂) (Y₁ * Y₂) = prodDiagCLM X₁ Y₁ * prodDiagCLM X₂ Y₂ := by
  ext p
  exact prodL2_ext (by simp) (by simp)

lemma prodDiagCLM_pow (X : E →L[ℂ] E) (Y : F →L[ℂ] F) (k : ℕ) :
    prodDiagCLM (X ^ k) (Y ^ k) = prodDiagCLM X Y ^ k := by
  induction k with
  | zero => simpa using prodDiagCLM_one (E := E) (F := F)
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, prodDiagCLM_mul, ih]

lemma prodDiagCLM_aeval_poly (X : E →L[ℂ] E) (Y : F →L[ℂ] F) (p : Polynomial ℂ) :
    Polynomial.aeval (prodDiagCLM X Y) p =
      prodDiagCLM (Polynomial.aeval X p) (Polynomial.aeval Y p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, ← prodDiagCLM_add]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, ← prodDiagCLM_pow, ← prodDiagCLM_smul]

lemma prodDiagCLM_adjoint [CompleteSpace E] [CompleteSpace F]
    (X : E →L[ℂ] E) (Y : F →L[ℂ] F) :
    ContinuousLinearMap.adjoint (prodDiagCLM X Y) =
      prodDiagCLM (ContinuousLinearMap.adjoint X) (ContinuousLinearMap.adjoint Y) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff
    (A := prodDiagCLM (ContinuousLinearMap.adjoint X) (ContinuousLinearMap.adjoint Y))
    (B := prodDiagCLM X Y)).mpr
  intro p q
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪(ContinuousLinearMap.adjoint X) p.fst, q.fst⟫_ℂ +
      ⟪(ContinuousLinearMap.adjoint Y) p.snd, q.snd⟫_ℂ =
    ⟪p.fst, X q.fst⟫_ℂ + ⟪p.snd, Y q.snd⟫_ℂ
  simp only [ContinuousLinearMap.adjoint_inner_left]

lemma prodDiagCLM_lower_bound (X : E →L[ℂ] E) (Y : F →L[ℂ] F) {r : ℝ} (hr : 0 ≤ r)
    (hX : ∀ x : E, r * ‖x‖ ≤ ‖X x‖) (hY : ∀ y : F, r * ‖y‖ ≤ ‖Y y‖)
    (p : WithLp 2 (E × F)) :
    r * ‖p‖ ≤ ‖prodDiagCLM X Y p‖ := by
  have hsq : (r * ‖p‖) ^ 2 ≤ ‖prodDiagCLM X Y p‖ ^ 2 := by
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    apply add_le_add
    · change r ^ 2 * ‖(WithLp.ofLp p).1‖ ^ 2 ≤ ‖X (WithLp.ofLp p).1‖ ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hr (norm_nonneg _)) (hX _) 2
    · change r ^ 2 * ‖(WithLp.ofLp p).2‖ ^ 2 ≤ ‖Y (WithLp.ofLp p).2‖ ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hr (norm_nonneg _)) (hY _) 2
  have hnn : 0 ≤ r * ‖p‖ := mul_nonneg hr (norm_nonneg p)
  nlinarith [norm_nonneg (prodDiagCLM X Y p)]

lemma piBlockDiag_adjoint [CompleteSpace E] (S : E →L[ℂ] E) (D : ℕ) :
    ContinuousLinearMap.adjoint (piBlockDiag S D) =
      piBlockDiag (ContinuousLinearMap.adjoint S) D := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff
    (A := piBlockDiag (ContinuousLinearMap.adjoint S) D)
    (B := piBlockDiag S D)).mpr
  intro v w
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [piBlockDiag_apply, ContinuousLinearMap.adjoint_inner_left]

lemma piBlockDiag_lower_bound (S : E →L[ℂ] E) (D : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hS : ∀ x : E, r * ‖x‖ ≤ ‖S x‖) (v : PiLp 2 (fun _ : Fin D => E)) :
    r * ‖v‖ ≤ ‖piBlockDiag S D v‖ := by
  have hsq : (r * ‖v‖) ^ 2 ≤ ‖piBlockDiag S D v‖ ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    change r ^ 2 * ‖v j‖ ^ 2 ≤ ‖S (v j)‖ ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hr (norm_nonneg _)) (hS (v j)) 2
  have hnn : 0 ≤ r * ‖v‖ := mul_nonneg hr (norm_nonneg v)
  nlinarith [norm_nonneg (piBlockDiag S D v)]

lemma piBlockDiag_prodDiagCLM_lower_bound (X : E →L[ℂ] E) (Y : F →L[ℂ] F) (D : ℕ)
    {r : ℝ} (hr : 0 ≤ r)
    (hX : ∀ x : E, r * ‖x‖ ≤ ‖X x‖) (hY : ∀ y : F, r * ‖y‖ ≤ ‖Y y‖)
    (v : PiLp 2 (fun _ : Fin D => WithLp 2 (E × F))) :
    r * ‖v‖ ≤ ‖piBlockDiag (prodDiagCLM X Y) D v‖ :=
  piBlockDiag_lower_bound (prodDiagCLM X Y) D hr (prodDiagCLM_lower_bound X Y hr hX hY) v

lemma piBlockDiag_prodDiagCLM_resolvent_bound (X RX : E →L[ℂ] E) (Y RY : F →L[ℂ] F) (D : ℕ)
    (w : ℂ) {B : ℝ}
    (hXR : (w • (1 : E →L[ℂ] E) - X) * RX = 1) (hRX : RX * (w • (1 : E →L[ℂ] E) - X) = 1)
    (hYR : (w • (1 : F →L[ℂ] F) - Y) * RY = 1) (hRY : RY * (w • (1 : F →L[ℂ] F) - Y) = 1)
    (hRXn : ‖RX‖ ≤ B) (hRYn : ‖RY‖ ≤ B) :
    let R := piBlockDiag (prodDiagCLM RX RY) D
    (w • (1 : _) - piBlockDiag (prodDiagCLM X Y) D) * R = 1 ∧
    R * (w • (1 : _) - piBlockDiag (prodDiagCLM X Y) D) = 1 ∧
    ‖R‖ ≤ B := by
  intro R
  have hsub : w • (1 : PiLp 2 (fun _ : Fin D => WithLp 2 (E × F)) →L[ℂ]
      PiLp 2 (fun _ : Fin D => WithLp 2 (E × F))) - piBlockDiag (prodDiagCLM X Y) D =
      piBlockDiag (prodDiagCLM (w • 1 - X) (w • 1 - Y)) D := by
    ext v j
    exact prodL2_ext (by simp) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [hsub, ← piBlockDiag_mul, ← prodDiagCLM_mul, hXR, hYR, prodDiagCLM_one, piBlockDiag_one]
  · rw [hsub, ← piBlockDiag_mul, ← prodDiagCLM_mul, hRX, hRY, prodDiagCLM_one, piBlockDiag_one]
  · exact (norm_piBlockDiag_le _ D).trans ((norm_prodDiagCLM_le RX RY).trans (max_le hRXn hRYn))

end ProdDiag

/-! ### Section 3: Lifting Operators from `ℂ^N` to `PiLp 2 (fun _ : Fin N => E)` and Schur Nilpotency -/

section LiftAndSchur

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Lift an operator `V` on `EuclideanSpace ℂ (Fin N)` to `PiLp 2 (fun _ : Fin N => E)`
(the concrete counterpart of `I_E ⊗ V` without abstract tensor products). -/
def liftOp {N : ℕ} (V : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :
    PiLp 2 (fun _ : Fin N => E) →L[ℂ] PiLp 2 (fun _ : Fin N => E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin N =>
        ∑ j : Fin N, V (PiLp.single 2 j (1 : ℂ)) i • v j)
      map_add' := fun v w => by
        ext i
        change (∑ j : Fin N, V (PiLp.single 2 j (1 : ℂ)) i • (v j + w j)) =
          (∑ j : Fin N, V (PiLp.single 2 j (1 : ℂ)) i • v j) +
          (∑ j : Fin N, V (PiLp.single 2 j (1 : ℂ)) i • w j)
        simp_rw [smul_add]
        rw [Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext i
        change (∑ j : Fin N, V (PiLp.single 2 j (1 : ℂ)) i • (c • v j)) =
          c • (∑ j : Fin N, V (PiLp.single 2 j (1 : ℂ)) i • v j)
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [smul_smul, smul_smul, mul_comm] }

@[simp]
lemma liftOp_apply {N : ℕ} (V : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (v : PiLp 2 (fun _ : Fin N => E)) (i : Fin N) :
    liftOp V v i = ∑ j : Fin N, V (PiLp.single 2 j (1 : ℂ)) i • v j := rfl

/-- Standard coordinate expansion for `V` on `EuclideanSpace ℂ (Fin N)`. -/
private lemma euclidean_apply_eq_sum {N : ℕ}
    (V : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (u : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    V u i = ∑ j : Fin N, V (PiLp.single 2 j (1 : ℂ)) i * u j := by
  have hu : u = ∑ j : Fin N, u j • PiLp.single 2 j (1 : ℂ) := by
    ext k
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk.symm]
    · intro h; exact absurd (Finset.mem_univ k) h
  conv_lhs => rw [hu]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Coordinate slice action of `liftOp V` in any orthonormal basis `b` of `E`. -/
private lemma repr_liftOp_apply {N d : ℕ} (b : OrthonormalBasis (Fin d) ℂ E)
    (V : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (v : PiLp 2 (fun _ : Fin N => E)) (i : Fin N) (α : Fin d) :
    b.repr (liftOp V v i) α =
      V (WithLp.toLp 2 (fun j : Fin N => b.repr (v j) α)) i := by
  rw [liftOp_apply, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  rw [euclidean_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul]

/-- Parseval norm bound: `‖liftOp V‖ ≤ ‖V‖`. -/
theorem norm_liftOp_le {N : ℕ} (V : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :
    ‖liftOp (E := E) V‖ ≤ ‖V‖ := by
  let b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E := stdOrthonormalBasis ℂ E
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg V)
  intro v
  apply norm_le_of_sq_le_aux (norm_nonneg V)
  let slice : Fin (Module.finrank ℂ E) → EuclideanSpace ℂ (Fin N) :=
    fun α => WithLp.toLp 2 (fun j : Fin N => b.repr (v j) α)
  have hLHS : ‖liftOp (E := E) V v‖ ^ 2 =
      ∑ α : Fin (Module.finrank ℂ E), ‖V (slice α)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have h1 : ∀ i : Fin N, ‖liftOp (E := E) V v i‖ ^ 2 =
        ∑ α : Fin (Module.finrank ℂ E), ‖V (slice α) i‖ ^ 2 := by
      intro i
      rw [← b.repr.norm_map (liftOp (E := E) V v i), EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro α _
      rw [repr_liftOp_apply b V v i α]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    rw [EuclideanSpace.norm_sq_eq]
  have hRHS : ‖v‖ ^ 2 = ∑ α : Fin (Module.finrank ℂ E), ‖slice α‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have h1 : ∀ j : Fin N, ‖v j‖ ^ 2 =
        ∑ α : Fin (Module.finrank ℂ E), ‖slice α j‖ ^ 2 := by
      intro j
      rw [← b.repr.norm_map (v j), EuclideanSpace.norm_sq_eq]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    rw [EuclideanSpace.norm_sq_eq]
  rw [hLHS, hRHS, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro α _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (V.le_opNorm (slice α)) 2

lemma liftOp_sub {N : ℕ} (V W : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :
    liftOp (E := E) (V - W) = liftOp V - liftOp W := by
  ext v i
  simp only [liftOp_apply, sub_apply, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma liftOp_diagCLM {N : ℕ} (d : Fin N → ℂ) :
    liftOp (E := E) (diagCLM d) = diagBlockCLM d := by
  ext v i
  rw [liftOp_apply, diagBlockCLM_apply]
  rw [Finset.sum_eq_single i]
  · simp [diagCLM_apply]
  · intro j _ hji
    simp [diagCLM_apply, hji.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Operator acting as `t` on slot `0` and `0` on all other slots of `PiLp 2 (fun _ : Fin N => E)`. -/
def slot0Op {N : ℕ} (_hN : 1 ≤ N) (t : E →L[ℂ] E) :
    PiLp 2 (fun _ : Fin N => E) →L[ℂ] PiLp 2 (fun _ : Fin N => E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin N => if i.1 = 0 then t (v i) else 0)
      map_add' := fun v w => by
        ext i
        change (if i.1 = 0 then t (v i + w i) else 0) =
          (if i.1 = 0 then t (v i) else 0) + (if i.1 = 0 then t (w i) else 0)
        split_ifs <;> simp
      map_smul' := fun c v => by
        ext i
        change (if i.1 = 0 then t (c • v i) else 0) =
          c • (if i.1 = 0 then t (v i) else 0)
        split_ifs <;> simp }

@[simp]
lemma slot0Op_apply {N : ℕ} (hN : 1 ≤ N) (t : E →L[ℂ] E)
    (v : PiLp 2 (fun _ : Fin N => E)) (i : Fin N) :
    slot0Op hN t v i = if i.1 = 0 then t (v i) else 0 := rfl

/-- Schur filtration nilpotency: if `t` is nilpotent on finite-dimensional `E` and `V` is nilpotent
on `EuclideanSpace ℂ (Fin N)`, then `slot0Op hN t + liftOp V` is nilpotent. -/
theorem nilpotent_slot0Op_add_liftOp {N : ℕ} (hN : 1 ≤ N)
    {t : E →L[ℂ] E} (ht : ∃ n : ℕ, t ^ n = 0)
    {V : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    (hV : ∃ m : ℕ, V ^ m = 0) :
    ∃ k : ℕ, (slot0Op hN t + liftOp V) ^ k = 0 := by
  rcases hV with ⟨m, hVm⟩
  set d := Module.finrank ℂ E
  obtain ⟨b, hb⟩ := exists_schur_basis_of_nilpotent d rfl t ht
  set T : PiLp 2 (fun _ : Fin N => E) →L[ℂ] PiLp 2 (fun _ : Fin N => E) :=
    slot0Op hN t + liftOp V
  let slice : PiLp 2 (fun _ : Fin N => E) → Fin d → EuclideanSpace ℂ (Fin N) :=
    fun v α => WithLp.toLp 2 (fun i : Fin N => b.repr (v i) α)
  -- Key triangular step: if all strictly higher slices vanish, `T` acts as `V` on slice `α`.
  have hstep : ∀ (v : PiLp 2 (fun _ : Fin N => E)) (α : Fin d),
      (∀ β : Fin d, α.1 < β.1 → slice v β = 0) →
      slice (T v) α = V (slice v α) := by
    intro v α hhi
    ext i
    change b.repr (slot0Op hN t v i + liftOp V v i) α = V (slice v α) i
    rw [map_add, PiLp.add_apply, repr_liftOp_apply b V v i α]
    suffices h0 : b.repr (slot0Op hN t v i) α = 0 by
      rw [h0, zero_add]
    rw [slot0Op_apply]
    split_ifs with hi0
    · rw [b.repr_apply_apply]
      conv_lhs => rw [← b.sum_repr (v i)]
      rw [map_sum, inner_sum]
      apply Finset.sum_eq_zero
      intro β _
      rw [map_smul, inner_smul_right]
      by_cases hβα : β.1 ≤ α.1
      · rw [hb α β hβα, mul_zero]
      · have hlt : α.1 < β.1 := by omega
        have hzero : b.repr (v i) β = 0 := congrArg (fun u : EuclideanSpace ℂ (Fin N) => u i) (hhi β hlt)
        rw [hzero, zero_mul]
    · simp
  -- Induction on `j`: after `j * m` applications of `T`, all slices `α ≥ d - j` vanish.
  have hfilt : ∀ j : ℕ, ∀ v : PiLp 2 (fun _ : Fin N => E),
      ∀ α : Fin d, d - j ≤ α.1 → slice ((T ^ (j * m)) v) α = 0 := by
    intro j
    induction j with
    | zero =>
      intro v α hα
      exfalso
      have : α.1 < d := α.2
      omega
    | succ j ih =>
      intro v
      set u := (T ^ (j * m)) v
      have hu : ∀ α : Fin d, d - j ≤ α.1 → slice u α = 0 := ih v
      have hA : ∀ r : ℕ, ∀ α : Fin d, d - j ≤ α.1 → slice ((T ^ r) u) α = 0 := by
        intro r
        induction r with
        | zero => simpa using hu
        | succ r ihr =>
          intro α hα
          have hpow : (T ^ (r + 1)) u = T ((T ^ r) u) := by rw [pow_succ']; rfl
          rw [hpow, hstep ((T ^ r) u) α (fun β hβ => ihr β (by omega)), ihr α hα, map_zero]
      have hB : ∀ r : ℕ, ∀ α : Fin d, d - (j + 1) ≤ α.1 →
          slice ((T ^ r) u) α = (V ^ r) (slice u α) := by
        intro r
        induction r with
        | zero => intro α _; simp
        | succ r ihr =>
          intro α hα
          have hpowT : (T ^ (r + 1)) u = T ((T ^ r) u) := by rw [pow_succ']; rfl
          have hpowV : (V ^ (r + 1)) (slice u α) = V ((V ^ r) (slice u α)) := by rw [pow_succ']; rfl
          rw [hpowT, hpowV, hstep ((T ^ r) u) α (fun β hβ => hA r β (by omega)), ihr α hα]
      intro α hα
      have hexp : (j + 1) * m = m + j * m := by ring
      rw [hexp, pow_add]
      change slice ((T ^ m) u) α = 0
      rw [hB m α hα, hVm]
      rfl
  refine ⟨d * m, ?_⟩
  ext v i
  change ((T ^ (d * m)) v) i = 0
  rw [← b.sum_repr (((T ^ (d * m)) v) i)]
  apply Finset.sum_eq_zero
  intro α _
  have hα0 : slice ((T ^ (d * m)) v) α = 0 := hfilt d v α (by omega)
  have hcoord : b.repr (((T ^ (d * m)) v) i) α = 0 :=
    congrArg (fun u : EuclideanSpace ℂ (Fin N) => u i) hα0
  rw [hcoord, zero_smul]

/-- Linear isometry equivalence splitting off coordinate `0` of `PiLp 2 (fun _ : Fin N => E)`:
`WithLp 2 (E × PiLp 2 (fun _ : Fin (N - 1) => E)) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin N => E)`. -/
def splitFirstEquiv {N : ℕ} (hN : 1 ≤ N) :
    WithLp 2 (E × PiLp 2 (fun _ : Fin (N - 1) => E)) ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : Fin N => E) where
  toFun p := WithLp.toLp 2 (fun i : Fin N =>
    if hi : i.1 = 0 then (WithLp.ofLp p).1
    else (WithLp.ofLp p).2 ⟨i.1 - 1, by omega⟩)
  invFun v := WithLp.toLp 2 (v ⟨0, by omega⟩,
    WithLp.toLp 2 (fun k : Fin (N - 1) => v ⟨k.1 + 1, by omega⟩))
  map_add' p q := by
    ext i
    change (if hi : i.1 = 0 then (WithLp.ofLp p).1 + (WithLp.ofLp q).1
      else (WithLp.ofLp p).2 ⟨i.1 - 1, by omega⟩ + (WithLp.ofLp q).2 ⟨i.1 - 1, by omega⟩) =
      (if hi : i.1 = 0 then (WithLp.ofLp p).1
        else (WithLp.ofLp p).2 ⟨i.1 - 1, by omega⟩) +
      (if hi : i.1 = 0 then (WithLp.ofLp q).1
        else (WithLp.ofLp q).2 ⟨i.1 - 1, by omega⟩)
    split_ifs <;> rfl
  map_smul' c p := by
    ext i
    change (if hi : i.1 = 0 then c • (WithLp.ofLp p).1
      else c • (WithLp.ofLp p).2 ⟨i.1 - 1, by omega⟩) =
      c • (if hi : i.1 = 0 then (WithLp.ofLp p).1
        else (WithLp.ofLp p).2 ⟨i.1 - 1, by omega⟩)
    split_ifs <;> rfl
  left_inv p := by
    apply prodL2_ext
    · simp
    · ext k
      have hne : k.1 + 1 ≠ 0 := Nat.succ_ne_zero k.1
      change (if hi : k.1 + 1 = 0 then (WithLp.ofLp p).1
        else (WithLp.ofLp p).2 ⟨k.1 + 1 - 1, by omega⟩) = (WithLp.ofLp p).2 k
      rw [dite_eq_right hne]
      exact congrArg (WithLp.ofLp p).2 (Fin.ext (by dsimp))
  right_inv v := by
    ext i
    change (if hi : i.1 = 0 then v ⟨0, by omega⟩
      else v ⟨i.1 - 1 + 1, by omega⟩) = v i
    split_ifs with hi
    · exact congrArg v (Fin.ext (by dsimp; omega))
    · exact congrArg v (Fin.ext (by dsimp; omega))
  norm_map' p := by
    change ‖WithLp.toLp 2 (fun i : Fin N =>
        if hi : i.1 = 0 then (WithLp.ofLp p).1
        else (WithLp.ofLp p).2 ⟨i.1 - 1, by omega⟩)‖ = ‖p‖
    have hsq : ‖WithLp.toLp 2 (fun i : Fin N =>
        if hi : i.1 = 0 then (WithLp.ofLp p).1
        else (WithLp.ofLp p).2 ⟨i.1 - 1, by omega⟩)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      let i0 : Fin N := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hfirst : ‖(WithLp.toLp 2 (fun i : Fin N =>
          if hi : i.1 = 0 then (WithLp.ofLp p).1
          else (WithLp.ofLp p).2 ⟨i.1 - 1, by omega⟩)) i0‖ ^ 2 = ‖(WithLp.ofLp p).1‖ ^ 2 := by
        simp [i0]
      rw [hfirst]
      congr 1
      refine Finset.sum_bij (fun i hi => ⟨i.1 - 1, by
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          have hne0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
          omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
        have h2 : i₂.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
        have hv : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro k _
        refine ⟨⟨k.1 + 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true, i0]
          intro h
          have := congrArg Fin.val h
          dsimp at this; omega
        · ext; simp
      · intro i hi
        have hne0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        change ‖if hi : i.1 = 0 then (WithLp.ofLp p).1
          else (WithLp.ofLp p).2 ⟨i.1 - 1, by omega⟩‖ ^ 2 =
          ‖(WithLp.ofLp p).2 ⟨i.1 - 1, by omega⟩‖ ^ 2
        rw [dite_eq_right hne0]
    nlinarith [norm_nonneg p,
      norm_nonneg (WithLp.toLp 2 (fun i : Fin N =>
        if hi : i.1 = 0 then (WithLp.ofLp p).1
        else (WithLp.ofLp p).2 ⟨i.1 - 1, by omega⟩))]

omit [FiniteDimensional ℂ E] in
lemma splitFirstEquiv_apply_zero {N : ℕ} (hN : 1 ≤ N)
    (p : WithLp 2 (E × PiLp 2 (fun _ : Fin (N - 1) => E))) :
    splitFirstEquiv hN p ⟨0, by omega⟩ = (WithLp.ofLp p).1 := by
  change (if hi : (0 : ℕ) = 0 then (WithLp.ofLp p).1
    else (WithLp.ofLp p).2 ⟨0 - 1, by omega⟩) = (WithLp.ofLp p).1
  simp

omit [FiniteDimensional ℂ E] in
lemma splitFirstEquiv_apply_succ {N : ℕ} (hN : 1 ≤ N)
    (p : WithLp 2 (E × PiLp 2 (fun _ : Fin (N - 1) => E))) (k : Fin (N - 1)) :
    splitFirstEquiv hN p ⟨k.1 + 1, by omega⟩ = (WithLp.ofLp p).2 k := by
  change (if hi : (k.1 + 1 : ℕ) = 0 then (WithLp.ofLp p).1
    else (WithLp.ofLp p).2 ⟨k.1 + 1 - 1, by omega⟩) = (WithLp.ofLp p).2 k
  rw [dite_eq_right (Nat.succ_ne_zero k.1)]
  exact congrArg (WithLp.ofLp p).2 (Fin.ext (by dsimp))

/-- Conjugation of an operator by a linear isometry equivalence. -/
private def conjIso {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) (T : X →L[ℂ] X) : Y →L[ℂ] Y :=
  e.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp e.symm.toLinearIsometry.toContinuousLinearMap)

private lemma conjIso_apply {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) (T : X →L[ℂ] X) (y : Y) :
    conjIso e T y = e (T (e.symm y)) := rfl

private lemma conjIso_sub {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) (T S : X →L[ℂ] X) :
    conjIso e (T - S) = conjIso e T - conjIso e S := by
  ext y; simp [conjIso_apply]

private lemma conjIso_one {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) :
    conjIso e (1 : X →L[ℂ] X) = 1 := by
  ext y; simp [conjIso_apply]

private lemma conjIso_smul {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) (c : ℂ) (T : X →L[ℂ] X) :
    conjIso e (c • T) = c • conjIso e T := by
  ext y; simp [conjIso_apply]

private lemma conjIso_mul {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) (T S : X →L[ℂ] X) :
    conjIso e (T * S) = conjIso e T * conjIso e S := by
  ext y; simp [conjIso_apply]

private lemma conjIso_pow {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) (T : X →L[ℂ] X) (k : ℕ) :
    conjIso e (T ^ k) = (conjIso e T) ^ k := by
  induction k with
  | zero => exact conjIso_one e
  | succ k ih => rw [pow_succ, pow_succ, conjIso_mul, ih]

private lemma norm_conjIso_le {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) (T : X →L[ℂ] X) :
    ‖conjIso e T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro y
  rw [conjIso_apply, e.norm_map]
  calc ‖T (e.symm y)‖ ≤ ‖T‖ * ‖e.symm y‖ := T.le_opNorm _
    _ = ‖T‖ * ‖y‖ := by rw [e.symm.norm_map]

end LiftAndSchur

/-! ### Section 4: Old-Block Inclusions `J_minus`, `J_plus` and Step Embedding `ι` -/

section OldBlockAndEmbedding

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Isometric inclusion of `E` into the first summand of `WithLp 2 (E × F)`. -/
def inlProdL2 (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    E →ₗᵢ[ℂ] WithLp 2 (E × F) where
  toFun x := WithLp.toLp 2 (x, (0 : F))
  map_add' x y := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_smul' c x := by apply WithLp.ofLp_injective 2; ext <;> simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (x, (0 : F))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (x, (0 : F))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 (x, (0 : F)))]

/-- Isometric inclusion of `F` into the second summand of `WithLp 2 (E × F)`. -/
def inrProdL2 (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    F →ₗᵢ[ℂ] WithLp 2 (E × F) where
  toFun y := WithLp.toLp 2 ((0 : E), y)
  map_add' y₁ y₂ := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_smul' c y := by apply WithLp.ofLp_injective 2; ext <;> simp
  norm_map' y := by
    change ‖WithLp.toLp 2 ((0 : E), y)‖ = ‖y‖
    have hsq : ‖WithLp.toLp 2 ((0 : E), y)‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    nlinarith [norm_nonneg y, norm_nonneg (WithLp.toLp 2 ((0 : E), y))]

/-- Isometric inclusion placing a vector of `M` into slot `k` of `PiLp 2 (fun _ : Fin D => M)`. -/
def slotIncl {M : Type u} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (D : ℕ) (k : Fin D) : M →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin D => M) where
  toFun m := singleSlot D k m
  map_add' m₁ m₂ := singleSlot_add D k m₁ m₂
  map_smul' c m := singleSlot_smul D k c m
  norm_map' m := norm_singleSlot k m

@[simp]
lemma slotIncl_apply {M : Type u} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (D : ℕ) (k : Fin D) (m : M) (j : Fin D) :
    slotIncl D k m j = if j = k then m else 0 := rfl

lemma slotIncl_adjoint_apply {M : Type u} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [CompleteSpace M] (D : ℕ) (k : Fin D) (v : PiLp 2 (fun _ : Fin D => M)) :
    (slotIncl (M := M) D k).toContinuousLinearMap.adjoint v = v k := by
  apply ext_inner_left ℂ
  intro m
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (singleSlot D k m) v = inner ℂ m (v k)
  rw [PiLp.inner_apply, Finset.sum_eq_single k]
  · simp [singleSlot_apply]
  · intro j _ hjk
    simp [singleSlot_apply, hjk]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma inlProdL2_adjoint_apply {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F] (p : WithLp 2 (E × F)) :
    (inlProdL2 (E := E) F).toContinuousLinearMap.adjoint p = (WithLp.ofLp p).1 := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (WithLp.toLp 2 (x, (0 : F))) p = inner ℂ x (WithLp.ofLp p).1
  rw [WithLp.prod_inner_apply]
  simp

/-- Marked old-block inclusion `J_- : E →ₗᵢ[ℂ] E_next` onto the first old block (slot `0`). -/
def oldBlockInclMinus (nF D : ℕ) (hD : 3 ≤ D) :
    E →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin D => WithLp 2 (E × PiLp 2 (fun _ : Fin nF => E))) :=
  (slotIncl D ⟨0, by omega⟩).comp (inlProdL2 (PiLp 2 (fun _ : Fin nF => E)))

/-- Marked old-block inclusion `J_+ : E →ₗᵢ[ℂ] E_next` onto the last old block (slot `D - 1`). -/
def oldBlockInclPlus (nF D : ℕ) (hD : 3 ≤ D) :
    E →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin D => WithLp 2 (E × PiLp 2 (fun _ : Fin nF => E))) :=
  (slotIncl D ⟨D - 1, by omega⟩).comp (inlProdL2 (PiLp 2 (fun _ : Fin nF => E)))

@[simp]
lemma oldBlockInclMinus_apply (nF D : ℕ) (hD : 3 ≤ D) (x : E) (j : Fin D) :
    oldBlockInclMinus (E := E) nF D hD x j =
      if j = ⟨0, by omega⟩ then WithLp.toLp 2 (x, (0 : PiLp 2 (fun _ : Fin nF => E))) else 0 :=
  rfl

@[simp]
lemma oldBlockInclPlus_apply (nF D : ℕ) (hD : 3 ≤ D) (x : E) (j : Fin D) :
    oldBlockInclPlus (E := E) nF D hD x j =
      if j = ⟨D - 1, by omega⟩ then WithLp.toLp 2 (x, (0 : PiLp 2 (fun _ : Fin nF => E))) else 0 :=
  rfl

lemma oldBlockInclMinus_adjoint_apply [CompleteSpace E] (nF D : ℕ) (hD : 3 ≤ D)
    (v : PiLp 2 (fun _ : Fin D => WithLp 2 (E × PiLp 2 (fun _ : Fin nF => E)))) :
    (oldBlockInclMinus (E := E) nF D hD).toContinuousLinearMap.adjoint v =
      (WithLp.ofLp (v ⟨0, by omega⟩)).1 := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (singleSlot D ⟨0, by omega⟩ (WithLp.toLp 2 (x, 0))) v =
    inner ℂ x (WithLp.ofLp (v ⟨0, by omega⟩)).1
  rw [PiLp.inner_apply, Finset.sum_eq_single ⟨0, by omega⟩]
  · simp [singleSlot_apply, WithLp.prod_inner_apply]
  · intro j _ hjk
    simp [singleSlot_apply, hjk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma oldBlockInclPlus_adjoint_apply [CompleteSpace E] (nF D : ℕ) (hD : 3 ≤ D)
    (v : PiLp 2 (fun _ : Fin D => WithLp 2 (E × PiLp 2 (fun _ : Fin nF => E)))) :
    (oldBlockInclPlus (E := E) nF D hD).toContinuousLinearMap.adjoint v =
      (WithLp.ofLp (v ⟨D - 1, by omega⟩)).1 := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (singleSlot D ⟨D - 1, by omega⟩ (WithLp.toLp 2 (x, 0))) v =
    inner ℂ x (WithLp.ofLp (v ⟨D - 1, by omega⟩)).1
  rw [PiLp.inner_apply, Finset.sum_eq_single ⟨D - 1, by omega⟩]
  · simp [singleSlot_apply, WithLp.prod_inner_apply]
  · intro j _ hjk
    simp [singleSlot_apply, hjk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The ranges of `J_-` and `J_+` are orthogonal. -/
lemma oldBlockInclMinus_inner_plus (nF D : ℕ) (hD : 3 ≤ D) (x y : E) :
    inner ℂ (oldBlockInclMinus (E := E) nF D hD x)
      (oldBlockInclPlus (E := E) nF D hD y) = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro j _
  simp only [oldBlockInclMinus_apply, oldBlockInclPlus_apply]
  split_ifs with h1 h2
  · exfalso
    have : (0 : ℕ) = D - 1 := by
      have h1' : j.1 = 0 := congrArg Fin.val h1
      have h2' : j.1 = D - 1 := congrArg Fin.val h2
      omega
    omega
  · simp
  · simp
  · simp

/-- Step embedding `ι = (1 / √2) • (J_- + J_+) : E →ₗᵢ[ℂ] E_next`. -/
def stepEmbedding (nF D : ℕ) (hD : 3 ≤ D) :
    E →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin D => WithLp 2 (E × PiLp 2 (fun _ : Fin nF => E))) where
  toFun x := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (oldBlockInclMinus (E := E) nF D hD x + oldBlockInclPlus (E := E) nF D hD x)
  map_add' x y := by
    simp only [map_add, smul_add]
    abel
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply, ← smul_add, smul_smul, mul_comm]
  norm_map' x := by
    change ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (oldBlockInclMinus (E := E) nF D hD x + oldBlockInclPlus (E := E) nF D hD x)‖ = ‖x‖
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hnorm_sum : ‖oldBlockInclMinus (E := E) nF D hD x +
        oldBlockInclPlus (E := E) nF D hD x‖ ^ 2 = 2 * ‖x‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ)]
      have horth := oldBlockInclMinus_inner_plus (E := E) nF D hD x x
      have hre : RCLike.re (inner ℂ (oldBlockInclMinus (E := E) nF D hD x)
          (oldBlockInclPlus (E := E) nF D hD x)) = 0 := by
        rw [horth]; simp
      rw [hre, (oldBlockInclMinus nF D hD).norm_map, (oldBlockInclPlus nF D hD).norm_map]
      ring
    have hsq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (oldBlockInclMinus (E := E) nF D hD x + oldBlockInclPlus (E := E) nF D hD x)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
        mul_pow, hnorm_sum, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    nlinarith [norm_nonneg x, norm_nonneg ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (oldBlockInclMinus (E := E) nF D hD x + oldBlockInclPlus (E := E) nF D hD x))]

lemma stepEmbedding_eq (nF D : ℕ) (hD : 3 ≤ D) (x : E) :
    stepEmbedding (E := E) nF D hD x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (oldBlockInclMinus (E := E) nF D hD x + oldBlockInclPlus (E := E) nF D hD x) := rfl

/-- Intertwining of `stepEmbedding` with `piBlockDiag (prodDiagCLM X Y) D` for every `X, Y`. -/
lemma stepEmbedding_intertwine (nF D : ℕ) (hD : 3 ≤ D)
    (X : E →L[ℂ] E)
    (Y : PiLp 2 (fun _ : Fin nF => E) →L[ℂ] PiLp 2 (fun _ : Fin nF => E)) (x : E) :
    piBlockDiag (prodDiagCLM X Y) D (stepEmbedding (E := E) nF D hD x) =
      stepEmbedding (E := E) nF D hD (X x) := by
  ext j
  apply prodL2_ext
  · simp only [piBlockDiag_apply, stepEmbedding_eq, PiLp.smul_apply,
      PiLp.add_apply, oldBlockInclMinus_apply, oldBlockInclPlus_apply,
      WithLp.ofLp_smul, WithLp.ofLp_add, Prod.smul_fst, Prod.fst_add]
    split_ifs <;> simp
  · simp only [piBlockDiag_apply, stepEmbedding_eq, PiLp.smul_apply,
      PiLp.add_apply, oldBlockInclMinus_apply, oldBlockInclPlus_apply,
      WithLp.ofLp_smul, WithLp.ofLp_add, Prod.smul_snd, Prod.snd_add]
    split_ifs <;> simp

/-- Adjoint intertwining of `stepEmbedding` with `(piBlockDiag (prodDiagCLM X Y) D)†`. -/
lemma stepEmbedding_intertwine_adjoint [CompleteSpace E] (nF D : ℕ) (hD : 3 ≤ D)
    (X : E →L[ℂ] E)
    (Y : PiLp 2 (fun _ : Fin nF => E) →L[ℂ] PiLp 2 (fun _ : Fin nF => E)) (x : E) :
    (ContinuousLinearMap.adjoint (piBlockDiag (prodDiagCLM X Y) D))
        (stepEmbedding (E := E) nF D hD x) =
      stepEmbedding (E := E) nF D hD ((ContinuousLinearMap.adjoint X) x) := by
  rw [piBlockDiag_adjoint, prodDiagCLM_adjoint]
  exact stepEmbedding_intertwine nF D hD (ContinuousLinearMap.adjoint X)
    (ContinuousLinearMap.adjoint Y) x

/-- Placing any `F`-vector `u` into any slot `k` of `E_next` is orthogonal to `range ι`. -/
lemma slotIncl_inr_inner_stepEmbedding (nF D : ℕ) (hD : 3 ≤ D) (k : Fin D)
    (u : PiLp 2 (fun _ : Fin nF => E)) (x : E) :
    inner ℂ (slotIncl D k (inrProdL2 E u)) (stepEmbedding (E := E) nF D hD x) = 0 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single k]
  · simp only [slotIncl_apply, ↓reduceIte, inrProdL2, LinearIsometry.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, stepEmbedding_eq, PiLp.smul_apply, PiLp.add_apply,
      oldBlockInclMinus_apply, oldBlockInclPlus_apply, WithLp.prod_inner_apply,
      WithLp.ofLp_smul, WithLp.ofLp_add, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      inner_zero_left, zero_add]
    split_ifs <;> simp
  · intro j _ hjk
    simp [slotIncl_apply, hjk]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Identity expressing `J_- U_- J_-^* + J_+ U_+ J_+^*` as `endDiag (U_- ⊕ 0) (U_+ ⊕ 0)`. -/
lemma oldBlock_split_eq_endDiag [CompleteSpace E] (nF D : ℕ) (hD : 3 ≤ D)
    (U_minus U_plus : E →L[ℂ] E) :
    (oldBlockInclMinus (E := E) nF D hD).toContinuousLinearMap.comp
        (U_minus.comp (oldBlockInclMinus (E := E) nF D hD).toContinuousLinearMap.adjoint) +
      (oldBlockInclPlus (E := E) nF D hD).toContinuousLinearMap.comp
        (U_plus.comp (oldBlockInclPlus (E := E) nF D hD).toContinuousLinearMap.adjoint) =
      endDiag D (by omega)
        (prodDiagCLM U_minus (0 : PiLp 2 (fun _ : Fin nF => E) →L[ℂ] PiLp 2 (fun _ : Fin nF => E)))
        (prodDiagCLM U_plus (0 : PiLp 2 (fun _ : Fin nF => E) →L[ℂ] PiLp 2 (fun _ : Fin nF => E))) := by
  ext v j
  have h0last : (0 : ℕ) ≠ D - 1 := by omega
  have hlast0 : D - 1 ≠ 0 := by omega
  apply prodL2_ext
  · simp only [add_apply, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      PiLp.add_apply, oldBlockInclMinus_apply, oldBlockInclPlus_apply,
      oldBlockInclMinus_adjoint_apply, oldBlockInclPlus_adjoint_apply, endDiag_apply,
      WithLp.ofLp_add, Prod.fst_add]
    by_cases h0 : j.1 = 0
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext h0
      simp [hj0, h0last]
    · have hj0 : j ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
      by_cases hlast : j.1 = D - 1
      · have hjlast : j = ⟨D - 1, by omega⟩ := Fin.ext hlast
        simp [hjlast, hlast0]
      · have hjlast : j ≠ ⟨D - 1, by omega⟩ := fun h => hlast (congrArg Fin.val h)
        simp [hj0, hjlast, h0, hlast]
  · simp only [add_apply, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      PiLp.add_apply, oldBlockInclMinus_apply, oldBlockInclPlus_apply,
      oldBlockInclMinus_adjoint_apply, oldBlockInclPlus_adjoint_apply, endDiag_apply,
      WithLp.ofLp_add, Prod.snd_add]
    by_cases h0 : j.1 = 0
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext h0
      simp [hj0, h0last]
    · have hj0 : j ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
      by_cases hlast : j.1 = D - 1
      · have hjlast : j = ⟨D - 1, by omega⟩ := Fin.ext hlast
        simp [hjlast, hlast0]
      · have hjlast : j ≠ ⟨D - 1, by omega⟩ := fun h => hlast (congrArg Fin.val h)
        simp [hj0, hjlast, h0, hlast]

end OldBlockAndEmbedding

/-! ### Section 5: Core Extension Step Result & Construction (Steps 2–5 of Proposition 5.1) -/

section CoreExtensionStep

universe u

/-- Uniform bound on `polyLipConst R p` for polynomials of degree `≤ D_deg` and
coefficients of norm `≤ M_coeff` (`1 ≤ R`, `0 ≤ M_coeff`). -/
lemma polyLipConst_le_of_deg_coeff {R : ℝ} (hR : 1 ≤ R) {D_deg : ℕ} {M_coeff : ℝ}
    (hM : 0 ≤ M_coeff) {p : Polynomial ℂ}
    (hdeg : p.natDegree ≤ D_deg) (hcoeff : ∀ j, ‖p.coeff j‖ ≤ M_coeff) :
    polyLipConst R p ≤ ((D_deg + 1 : ℕ) : ℝ) * (D_deg : ℝ) * M_coeff * R ^ D_deg := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  unfold polyLipConst
  have hsub : p.support ⊆ Finset.range (D_deg + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans hdeg))
  calc ∑ k ∈ p.support, (k : ℝ) * ‖p.coeff k‖ * R ^ (k - 1)
      ≤ ∑ k ∈ Finset.range (D_deg + 1), (k : ℝ) * ‖p.coeff k‖ * R ^ (k - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
    _ ≤ ∑ _k ∈ Finset.range (D_deg + 1), (D_deg : ℝ) * M_coeff * R ^ D_deg := by
        apply Finset.sum_le_sum
        intro k hk
        have hk_le : k ≤ D_deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 : (k : ℝ) * ‖p.coeff k‖ ≤ (D_deg : ℝ) * M_coeff :=
          mul_le_mul (Nat.cast_le.mpr hk_le) (hcoeff k) (norm_nonneg _) (Nat.cast_nonneg _)
        have h2 : R ^ (k - 1) ≤ R ^ D_deg := pow_le_pow_right₀ hR (by omega)
        exact mul_le_mul h1 h2 (pow_nonneg hR0 _) (mul_nonneg (Nat.cast_nonneg _) hM)
    _ = ((D_deg + 1 : ℕ) : ℝ) * ((D_deg : ℝ) * M_coeff * R ^ D_deg) := by
        simp [Finset.sum_const, Finset.card_range]
    _ = ((D_deg + 1 : ℕ) : ℝ) * (D_deg : ℝ) * M_coeff * R ^ D_deg := by ring

/-- Output bundle of one finite extension step (Proposition 5.1, Steps 2–5).
Designed so both Theorem 1.1 (`MainTheorem.lean`) and Proposition 8.3 (Half-annulus)
can iterate it directly with `Nat.rec`. -/
structure ExtensionStepResult
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E]
    (a c : ℂ) (t : E →L[ℂ] E) (P : Set ℂ)
    {qZ : ℕ} (Z : Fin qZ → ℂ) (γ δ : ℝ) where
  nF : ℕ
  hqZ_le : qZ ≤ nF
  dF : Fin nF → ℂ
  dF_mem_P : ∀ k : Fin nF, dF k ∈ P
  dF_marked : ∀ j : Fin qZ, dF ⟨j.1, by omega⟩ = Z j
  D : ℕ
  hD : 3 ≤ D
  t_next : PiLp 2 (fun _ : Fin D => WithLp 2 (E × PiLp 2 (fun _ : Fin nF => E))) →L[ℂ]
           PiLp 2 (fun _ : Fin D => WithLp 2 (E × PiLp 2 (fun _ : Fin nF => E)))
  μ_next : ℝ
  hμ_pos : 0 < μ_next
  t_next_cyclic : IsCyclicNilpotent t_next
  A_next_norm_lt_one : ‖c • (1 : _) + t_next‖ < 1
  A_next_close :
    ‖(c • (1 : _) + t_next) -
      piBlockDiag (prodDiagCLM (a • (1 : E →L[ℂ] E) + t) (diagBlockCLM (E := E) dF)) D‖ ≤ δ
  reach :
    ∀ v w : PiLp 2 (fun _ : Fin D => WithLp 2 (E × PiLp 2 (fun _ : Fin nF => E))),
      ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
      (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) •
        ((oldBlockInclMinus (E := E) nF D hD).toContinuousLinearMap.adjoint v)‖ →
      (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) •
        ((oldBlockInclPlus (E := E) nF D hD).toContinuousLinearMap.adjoint w)‖ →
      ∃ U ∈ nilpBall t_next, μ_next ≤ (inner ℂ (U v) w).re
  split :
    ∀ U_minus ∈ nilpBall t, ∀ U_plus ∈ nilpBall t,
      ∃ U ∈ nilpBall t_next,
        ‖U - ((oldBlockInclMinus (E := E) nF D hD).toContinuousLinearMap.comp
                (U_minus.comp (oldBlockInclMinus (E := E) nF D hD).toContinuousLinearMap.adjoint) +
              (oldBlockInclPlus (E := E) nF D hD).toContinuousLinearMap.comp
                (U_plus.comp (oldBlockInclPlus (E := E) nF D hD).toContinuousLinearMap.adjoint))‖ ≤ γ

namespace ExtensionStepResult

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E]
  {a c : ℂ} {t : E →L[ℂ] E} {P : Set ℂ} {qZ : ℕ} {Z : Fin qZ → ℂ} {γ δ : ℝ}

/-- The auxiliary finite-dimensional space `F = E^{⊕ nF}`. -/
abbrev F (res : ExtensionStepResult a c t P Z γ δ) : Type u :=
  PiLp 2 (fun _ : Fin res.nF => E)

/-- The comparison block space `M = E ⊕ F`. -/
abbrev M (res : ExtensionStepResult a c t P Z γ δ) : Type u :=
  WithLp 2 (E × res.F)

/-- The next-stage finite-dimensional space `E_next = (E ⊕ F)^{⊕ D}`. -/
abbrev E_next (res : ExtensionStepResult a c t P Z γ δ) : Type u :=
  PiLp 2 (fun _ : Fin res.D => res.M)

/-- The normal diagonal operator `DF` on `F`. -/
def DF (res : ExtensionStepResult a c t P Z γ δ) : res.F →L[ℂ] res.F :=
  diagBlockCLM res.dF

/-- The next-stage strict contraction `A_next = c I + t_next`. -/
def A_next (res : ExtensionStepResult a c t P Z γ δ) : res.E_next →L[ℂ] res.E_next :=
  c • (1 : res.E_next →L[ℂ] res.E_next) + res.t_next

/-- The direct sum comparison block `A ⊕ DF` on `M`. -/
def A_oplus_DF (res : ExtensionStepResult a c t P Z γ δ) : res.M →L[ℂ] res.M :=
  prodDiagCLM (a • (1 : E →L[ℂ] E) + t) res.DF

/-- Marked inclusion `J_- : E →ₗᵢ[ℂ] E_next` onto the first old block. -/
def J_minus (res : ExtensionStepResult a c t P Z γ δ) : E →ₗᵢ[ℂ] res.E_next :=
  oldBlockInclMinus res.nF res.D res.hD

/-- Marked inclusion `J_+ : E →ₗᵢ[ℂ] E_next` onto the last old block. -/
def J_plus (res : ExtensionStepResult a c t P Z γ δ) : E →ₗᵢ[ℂ] res.E_next :=
  oldBlockInclPlus res.nF res.D res.hD

/-- Canonical isometric embedding `ι = (J_- + J_+) / √2 : E →ₗᵢ[ℂ] E_next`. -/
def ι (res : ExtensionStepResult a c t P Z γ δ) : E →ₗᵢ[ℂ] res.E_next :=
  stepEmbedding res.nF res.D res.hD

lemma E_next_finiteDimensional (res : ExtensionStepResult a c t P Z γ δ) :
    FiniteDimensional ℂ res.E_next := by
  have : FiniteDimensional ℂ res.F := inferInstance
  have : FiniteDimensional ℂ res.M :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℂ (E × res.F)).symm
  infer_instance

lemma E_next_nontrivial (res : ExtensionStepResult a c t P Z γ δ) :
    Nontrivial res.E_next := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨⟨res.ι x, 0, ?_⟩⟩
  intro h
  have hn : ‖res.ι x‖ = 0 := by rw [h, norm_zero]
  rw [res.ι.norm_map] at hn
  exact hx (norm_eq_zero.mp hn)

@[simp]
lemma DF_apply (res : ExtensionStepResult a c t P Z γ δ) (y : res.F) (k : Fin res.nF) :
    res.DF y k = res.dF k • y k := rfl

lemma DF_adjoint (res : ExtensionStepResult a c t P Z γ δ) :
    ContinuousLinearMap.adjoint res.DF = diagBlockCLM (fun k => conj (res.dF k)) :=
  diagBlockCLM_adjoint res.dF

lemma DF_isNormal (res : ExtensionStepResult a c t P Z γ δ) :
    IsStarNormal res.DF :=
  diagBlockCLM_isNormal res.dF

lemma DF_norm_le (res : ExtensionStepResult a c t P Z γ δ) {R : ℝ} (hR : 0 ≤ R)
    (hP : ∀ z ∈ P, ‖z‖ ≤ R) :
    ‖res.DF‖ ≤ R :=
  diagBlockCLM_norm_le res.dF hR (fun k => hP (res.dF k) (res.dF_mem_P k))

lemma DF_norm_lt_one (res : ExtensionStepResult a c t P Z γ δ)
    (hPcomp : IsCompact P) (hPdisc : P ⊆ unitDisc) :
    ‖res.DF‖ < 1 := by
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · have hn0 : res.nF = 0 := by
      by_contra h
      exact res.dF_mem_P ⟨0, Nat.pos_of_ne_zero h⟩
    have hDF0 : ‖res.DF‖ ≤ 0 := diagBlockCLM_norm_le res.dF le_rfl (fun k => (hn0 ▸ k).elim0)
    linarith
  · obtain ⟨z_max, hz_max, hmax⟩ := hPcomp.exists_isMaxOn hPne continuous_norm.continuousOn
    have hlt : ‖z_max‖ < 1 := mem_unitDisc.mp (hPdisc hz_max)
    exact (res.DF_norm_le (norm_nonneg z_max) (fun z hz => hmax hz)).trans_lt hlt

lemma DF_aeval_poly (res : ExtensionStepResult a c t P Z γ δ) (p : Polynomial ℂ)
    (y : res.F) (k : Fin res.nF) :
    Polynomial.aeval res.DF p y k = p.eval (res.dF k) • y k := by
  rw [DF, diagBlockCLM_aeval_poly, diagBlockCLM_apply]

lemma DF_aeval_norm_le (res : ExtensionStepResult a c t P Z γ δ) (p : Polynomial ℂ)
    {M_bd : ℝ} (hM : 0 ≤ M_bd) (hp : ∀ z ∈ P, ‖p.eval z‖ ≤ M_bd) :
    ‖Polynomial.aeval res.DF p‖ ≤ M_bd :=
  diagBlockCLM_aeval_norm_le res.dF p hM (fun k => hp (res.dF k) (res.dF_mem_P k))

lemma DF_lower_bound (res : ExtensionStepResult a c t P Z γ δ) {r : ℝ} (hr : 0 ≤ r)
    (hP : ∀ z ∈ P, r ≤ ‖z‖) (y : res.F) :
    r * ‖y‖ ≤ ‖res.DF y‖ :=
  diagBlockCLM_lower_bound res.dF hr (fun k => hP (res.dF k) (res.dF_mem_P k)) y

lemma DF_resolvent_bound (res : ExtensionStepResult a c t P Z γ δ) {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hP : ∀ z ∈ P, r ≤ ‖w - z‖) :
    ∃ R_inv : res.F →L[ℂ] res.F,
      (w • (1 : res.F →L[ℂ] res.F) - res.DF) * R_inv = 1 ∧
      R_inv * (w • (1 : res.F →L[ℂ] res.F) - res.DF) = 1 ∧
      ‖R_inv‖ ≤ r⁻¹ :=
  diagBlockCLM_resolvent_bound res.dF hr (fun k => hP (res.dF k) (res.dF_mem_P k))

lemma DF_eigenvector (res : ExtensionStepResult a c t P Z γ δ) (j : Fin qZ) :
    ∃ u : res.F, ‖u‖ = 1 ∧ res.DF u = Z j • u := by
  let k : Fin res.nF := ⟨j.1, lt_of_lt_of_le j.2 res.hqZ_le⟩
  obtain ⟨u, hu_norm, hu_eig⟩ := diagBlockCLM_eigenvector (E := E) res.dF k
  refine ⟨u, hu_norm, ?_⟩
  have hdk : res.dF k = Z j := res.dF_marked j
  simpa [DF, hdk] using hu_eig

lemma ι_intertwine (res : ExtensionStepResult a c t P Z γ δ) (X : E →L[ℂ] E) (x : E) :
    piBlockDiag (prodDiagCLM X res.DF) res.D (res.ι x) = res.ι (X x) :=
  stepEmbedding_intertwine res.nF res.D res.hD X res.DF x

lemma ι_intertwine_adjoint (res : ExtensionStepResult a c t P Z γ δ) (X : E →L[ℂ] E) (x : E) :
    (ContinuousLinearMap.adjoint (piBlockDiag (prodDiagCLM X res.DF) res.D)) (res.ι x) =
      res.ι ((ContinuousLinearMap.adjoint X) x) :=
  stepEmbedding_intertwine_adjoint res.nF res.D res.hD X res.DF x

/-- Placing `(0, u)` in slot `0` of `E_next` gives a vector orthogonal to `range ι`. -/
lemma slot0_F_orthogonal_ι (res : ExtensionStepResult a c t P Z γ δ) (u : res.F) (x : E) :
    inner ℂ (slotIncl res.D ⟨0, lt_of_lt_of_le (by norm_num) res.hD⟩ (inrProdL2 E u)) (res.ι x) = 0 :=
  slotIncl_inr_inner_stepEmbedding res.nF res.D res.hD
    ⟨0, lt_of_lt_of_le (by norm_num) res.hD⟩ u x

/-- For every marked point `Z j`, there is a unit vector `w ∈ E_next` orthogonal to `range ι`
that is an eigenvector of `piBlockDiag A_oplus_DF D` with eigenvalue `Z j`. -/
lemma exists_marked_eigenvector_orthogonal_ι (res : ExtensionStepResult a c t P Z γ δ)
    (j : Fin qZ) :
    ∃ w : res.E_next, ‖w‖ = 1 ∧
      (∀ x : E, inner ℂ w (res.ι x) = 0) ∧
      piBlockDiag res.A_oplus_DF res.D w = Z j • w := by
  have hDpos : 0 < res.D := lt_of_lt_of_le (by norm_num) res.hD
  obtain ⟨u, hu_norm, hu_eig⟩ := res.DF_eigenvector j
  let w : res.E_next := slotIncl res.D ⟨0, hDpos⟩ (inrProdL2 E u)
  refine ⟨w, ?_, ?_, ?_⟩
  · dsimp only [w]
    rw [(slotIncl res.D ⟨0, hDpos⟩).norm_map, (inrProdL2 E).norm_map, hu_norm]
  · intro x
    exact res.slot0_F_orthogonal_ι u x
  · ext k
    apply prodL2_ext
    · simp only [w, piBlockDiag_apply, A_oplus_DF, slotIncl_apply,
        inrProdL2, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply,
        WithLp.ofLp_smul, Prod.smul_fst]
      split_ifs <;> simp
    · simp only [w, piBlockDiag_apply, A_oplus_DF, slotIncl_apply,
        inrProdL2, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply,
        WithLp.ofLp_smul, Prod.smul_snd]
      split_ifs
      · exact hu_eig
      · simp

end ExtensionStepResult

/-- Reducible abbreviations for the intermediate spaces in `extension_step` so typeclass
resolution remains completely transparent. -/
private abbrev StepF (E : Type u) (nF : ℕ) := PiLp 2 (fun _ : Fin nF => E)
private abbrev StepM (E : Type u) (nF : ℕ) := WithLp 2 (E × StepF E nF)

/-- Generic algebraic shift lemma: if `(X - C c)^2 ∣ p`, then
`s • p(c • 1 + N_op) = N_op ^ 2 * q(N_op)` for some polynomial `q`. -/
private lemma aeval_shift_mul_sq {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (c : ℂ) (N_op : M →L[ℂ] M) (p : Polynomial ℂ) (hdvd : (Polynomial.X - Polynomial.C c) ^ 2 ∣ p)
    (s : ℂ) :
    ∃ q : Polynomial ℂ, s • Polynomial.aeval (c • (1 : M →L[ℂ] M) + N_op) p =
      N_op ^ 2 * Polynomial.aeval N_op q := by
  rcases hdvd with ⟨r, rfl⟩
  refine ⟨s • r.comp (Polynomial.X + Polynomial.C c), ?_⟩
  rw [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one]
  have hsub : (c • (1 : M →L[ℂ] M) + N_op) - c • 1 = N_op := by abel
  rw [hsub, map_smul, Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, add_comm N_op (c • 1), mul_smul_comm]

/-- Specialization of `poly_lipschitz` to `M →L[ℂ] M` on an opaque Hilbert space `M`
to avoid unfolding concrete `WithLp`/`PiLp` algebra instances during unification. -/
private lemma poly_lipschitz_clm {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {X Y : M →L[ℂ] M} {R : ℝ} (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) (p : Polynomial ℂ) :
    ‖Polynomial.aeval X p - Polynomial.aeval Y p‖ ≤ polyLipConst R p * ‖X - Y‖ :=
  poly_lipschitz hX hY p

private lemma piBlockDiag_sub_clm {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (S T : M →L[ℂ] M) (D : ℕ) :
    piBlockDiag S D - piBlockDiag T D = piBlockDiag (S - T) D := by
  ext v j; simp

private lemma endDiag_sub_clm {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (D : ℕ) (hD : 2 ≤ D) (A₁ A₂ B₁ B₂ : M →L[ℂ] M) :
    endDiag D hD A₁ B₁ - endDiag D hD A₂ B₂ = endDiag D hD (A₁ - A₂) (B₁ - B₂) := by
  ext v j
  simp only [sub_apply, PiLp.sub_apply, endDiag_apply]
  split_ifs <;> simp

/-- Generic rescaled-perturbation estimate: if `‖S - Z‖ ≤ κ`, `‖Z‖ ≤ 1`, and `0 < κ`,
then `G = (1 + κ)⁻¹ • S` satisfies `‖G‖ ≤ 1` and `‖G - Z‖ ≤ 2 * κ`. -/
private lemma rescaled_approx_le {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {S Z : M} {κ : ℝ} (hκ0 : 0 < κ) (hZ : ‖Z‖ ≤ 1) (hSZ : ‖S - Z‖ ≤ κ) :
    ‖(((1 + κ : ℝ)⁻¹ : ℝ) : ℂ) • S‖ ≤ 1 ∧
    ‖(((1 + κ : ℝ)⁻¹ : ℝ) : ℂ) • S - Z‖ ≤ 2 * κ := by
  have h1κ_pos : 0 < 1 + κ := by linarith
  have hS : ‖S‖ ≤ 1 + κ := by
    have htri : ‖S‖ ≤ ‖Z‖ + ‖S - Z‖ := by
      have : S = Z + (S - Z) := by abel
      conv_lhs => rw [this]
      exact norm_add_le Z (S - Z)
    linarith
  constructor
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h1κ_pos.le)]
    calc (1 + κ)⁻¹ * ‖S‖ ≤ (1 + κ)⁻¹ * (1 + κ) :=
          mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr h1κ_pos.le)
      _ = 1 := inv_mul_cancel₀ h1κ_pos.ne'
  · have hdecomp : (((1 + κ : ℝ)⁻¹ : ℝ) : ℂ) • S - Z =
        (((1 + κ : ℝ)⁻¹ : ℝ) : ℂ) • (S - Z) - (((κ / (1 + κ) : ℝ)) : ℂ) • Z := by
      rw [smul_sub, sub_sub, ← add_smul]
      congr 2
      rw [← Complex.ofReal_add]
      have h1 : (1 + κ)⁻¹ + κ / (1 + κ) = (1 : ℝ) := by
        field_simp [h1κ_pos.ne']
      rw [h1, Complex.ofReal_one, one_smul]
    rw [hdecomp]
    calc ‖(((1 + κ : ℝ)⁻¹ : ℝ) : ℂ) • (S - Z) - (((κ / (1 + κ) : ℝ)) : ℂ) • Z‖
        ≤ ‖(((1 + κ : ℝ)⁻¹ : ℝ) : ℂ) • (S - Z)‖ + ‖(((κ / (1 + κ) : ℝ)) : ℂ) • Z‖ :=
          norm_sub_le _ _
      _ = (1 + κ)⁻¹ * ‖S - Z‖ + (κ / (1 + κ)) * ‖Z‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr h1κ_pos.le),
            Real.norm_of_nonneg (div_nonneg hκ0.le h1κ_pos.le)]
      _ ≤ (1 + κ)⁻¹ * κ + (κ / (1 + κ)) * 1 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hSZ (inv_nonneg.mpr h1κ_pos.le)
          · exact mul_le_mul_of_nonneg_left hZ (div_nonneg hκ0.le h1κ_pos.le)
      _ ≤ 1 * κ + κ * 1 := by
          have hinv_le1 : (1 + κ)⁻¹ ≤ 1 := by rw [inv_le_one₀ h1κ_pos]; linarith
          have hdiv_le : κ / (1 + κ) ≤ κ := by rw [div_le_iff₀ h1κ_pos]; nlinarith
          exact add_le_add (mul_le_mul_of_nonneg_right hinv_le1 hκ0.le)
            (mul_le_mul_of_nonneg_right hdiv_le zero_le_one)
      _ = 2 * κ := by ring

/-- **Step 2 of Proposition 5.1 (Comparison block)**:
Constructs `nF ≥ qZ`, diagonal entries `dF : Fin nF → ℂ` in `P` with marked entries `Z`,
and a cyclic nilpotent `N_op` on `StepM E nF = E ⊕ F` such that `cI + N_op` is a strict
contraction within `δ / 2` of `A ⊕ DF`, and every `U ∈ nilpBall t` has a `G_U ∈ nilpBall N_op`
within `2κ` of `U ⊕ 0`. -/
private lemma extension_step_comparison_block
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E]
    {a c : ℂ} {t : E →L[ℂ] E} (ht : IsCyclicNilpotent t)
    (hA_norm : ‖a • (1 : E →L[ℂ] E) + t‖ < 1)
    {P : Set ℂ} (hPcomp : IsCompact P) (hPconn : IsConnected P) (hPdisc : P ⊆ unitDisc)
    (haP : a ∈ P) (hcP : c ∈ P)
    {qZ : ℕ} (Z : Fin qZ → ℂ) (hZP : ∀ j : Fin qZ, Z j ∈ P)
    {δ κ : ℝ} (hδ : 0 < δ) (hκ0 : 0 < κ)
    {Df : ℕ} {Mf : ℝ} (hMf : 0 ≤ Mf) (f : (E →L[ℂ] E) → Polynomial ℂ)
    (hf : ∀ U ∈ nilpBall t,
      (f U).natDegree ≤ Df ∧
      (∀ j, ‖(f U).coeff j‖ ≤ Mf) ∧
      Polynomial.aeval (a • (1 : E →L[ℂ] E) + t) (f U) = U ∧
      ((Polynomial.X - Polynomial.C c) ^ 2 ∣ f U) ∧
      (∀ z ∈ P, ‖(f U).eval z‖ ≤ 3 * κ / 4)) :
    ∃ (nF : ℕ) (hqZ : qZ ≤ nF) (dF : Fin nF → ℂ)
      (N_op : StepM E nF →L[ℂ] StepM E nF),
      (∀ k : Fin nF, dF k ∈ P) ∧
      (∀ j : Fin qZ, dF ⟨j.1, lt_of_lt_of_le j.2 hqZ⟩ = Z j) ∧
      IsCyclicNilpotent N_op ∧
      ‖c • (1 : StepM E nF →L[ℂ] StepM E nF) + N_op‖ < 1 ∧
      ‖(c • (1 : StepM E nF →L[ℂ] StepM E nF) + N_op) -
        prodDiagCLM (a • (1 : E →L[ℂ] E) + t) (diagBlockCLM (E := E) dF)‖ < δ / 2 ∧
      (∀ U ∈ nilpBall t, ∃ G_U ∈ nilpBall N_op,
        ‖G_U - prodDiagCLM U (0 : StepF E nF →L[ℂ] StepF E nF)‖ ≤ 2 * κ) := by
  set A : E →L[ℂ] E := a • (1 : E →L[ℂ] E) + t
  -- 1. Uniform upper bound `RP < 1` on `‖z‖` for `z ∈ P`, and `R0 = max ‖A‖ RP < 1`.
  obtain ⟨z_max, hz_max, hmax⟩ := hPcomp.exists_isMaxOn ⟨a, haP⟩ continuous_norm.continuousOn
  set RP : ℝ := ‖z_max‖
  have hRP_nn : 0 ≤ RP := norm_nonneg z_max
  have hRP_lt1 : RP < 1 := mem_unitDisc.mp (hPdisc hz_max)
  have hP_le_RP : ∀ z ∈ P, ‖z‖ ≤ RP := fun z hz => hmax hz
  set R0 : ℝ := max ‖A‖ RP
  have hR0_lt1 : R0 < 1 := max_lt hA_norm hRP_lt1
  have hgap : 0 < 1 - R0 := sub_pos.mpr hR0_lt1
  -- 2. Uniform Lipschitz bound `Cf` for `f U` on the closed unit ball.
  set Cf : ℝ := ((Df + 1 : ℕ) : ℝ) * (Df : ℝ) * Mf + 1
  have hCf_pos : 0 < Cf := by
    have : 0 ≤ ((Df + 1 : ℕ) : ℝ) * (Df : ℝ) * Mf := by positivity
    linarith
  have hCf_lip : ∀ U ∈ nilpBall t, polyLipConst 1 (f U) ≤ Cf := by
    intro U hU
    have h1 := polyLipConst_le_of_deg_coeff le_rfl hMf (hf U hU).1 (hf U hU).2.1
    simp only [one_pow, mul_one] at h1
    dsimp [Cf]; linarith
  -- 3. Choose Step 2 approximation tolerance `ε > 0`.
  set ε : ℝ := min ((1 - R0) / 4) (min (δ / 8) (κ / (16 * Cf)))
  have hε_pos : 0 < ε :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h2ε_gap : 2 * ε < 1 - R0 := by
    have h1 : ε ≤ (1 - R0) / 4 := min_le_left _ _
    linarith
  have h2ε_δ : 2 * ε < δ / 2 := by
    have h1 : ε ≤ δ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h2ε_κ : Cf * (2 * ε) ≤ κ / 4 := by
    have h1 : ε ≤ κ / (16 * Cf) := (min_le_right _ _).trans (min_le_right _ _)
    have h16 : 0 < 16 * Cf := by positivity
    calc Cf * (2 * ε) ≤ Cf * (2 * (κ / (16 * Cf))) := by
          apply mul_le_mul_of_nonneg_left (by linarith) hCf_pos.le
      _ = κ / 8 := by field_simp [hCf_pos.ne']; ring
      _ ≤ κ / 4 := by linarith
  -- 4. Apply Lemma 3.3 (`lemma_nilpotent_approx_marked`) to `P - c` with marks `a - c` and `Z j - c`.
  let L_shift : Set ℂ := (fun z => z - c) '' P
  have hL_comp : IsCompact L_shift := hPcomp.image (continuous_id.sub continuous_const)
  have hL_conn : IsConnected L_shift :=
    hPconn.image _ (continuous_id.sub continuous_const).continuousOn
  have h0L : (0 : ℂ) ∈ L_shift := ⟨c, hcP, sub_self c⟩
  let ν : Fin (qZ + 1) → ℂ := Fin.cases (a - c) (fun j => Z j - c)
  have hν : ∀ i : Fin (qZ + 1), ν i ∈ L_shift := by
    intro i
    refine Fin.cases ?_ ?_ i
    · exact ⟨a, haP, rfl⟩
    · intro j; exact ⟨Z j, hZP j, rfl⟩
  obtain ⟨N, hNq, hN1, diagVals, V, hdiag_mem, hdiag_mark, hV_nilp, hV_close⟩ :=
    lemma_nilpotent_approx_marked hL_comp hL_conn h0L ν hν hε_pos
  -- 5. Unpack `nF := N - 1`, `dF`, `DF`, `M`, `A_oplus_DF`.
  let nF : ℕ := N - 1
  have hqZ_le : qZ ≤ nF := by omega
  let dF : Fin nF → ℂ := fun k => c + diagVals ⟨k.1 + 1, by omega⟩
  have hdF_mem : ∀ k : Fin nF, dF k ∈ P := by
    intro k
    obtain ⟨z, hzP, hzc⟩ := hdiag_mem ⟨k.1 + 1, by omega⟩
    dsimp [dF]
    rw [← hzc]
    simpa using hzP
  have hdF_marked : ∀ j : Fin qZ, dF ⟨j.1, by omega⟩ = Z j := by
    intro j
    dsimp [dF]
    have hm := hdiag_mark j.succ
    have hidx : (⟨j.1 + 1, by omega⟩ : Fin N) = ⟨j.succ.1, by omega⟩ := Fin.ext rfl
    rw [hidx, hm]
    simp [ν]
  have hdiag0 : diagVals ⟨0, by omega⟩ = a - c := by
    have hm := hdiag_mark 0
    simpa [ν] using hm
  have : FiniteDimensional ℂ (StepF E nF) := inferInstance
  have : FiniteDimensional ℂ (StepM E nF) :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℂ (E × StepF E nF)).symm
  have : Nontrivial (StepM E nF) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine ⟨⟨WithLp.toLp 2 (x, (0 : StepF E nF)), 0, ?_⟩⟩
    intro h
    have := congrArg (fun p : StepM E nF => (WithLp.ofLp p).1) h
    exact hx this
  let DF : StepF E nF →L[ℂ] StepF E nF := diagBlockCLM dF
  let A_oplus_DF : StepM E nF →L[ℂ] StepM E nF := prodDiagCLM A DF
  have hDF_norm : ‖DF‖ ≤ RP :=
    diagBlockCLM_norm_le dF hRP_nn (fun k => hP_le_RP (dF k) (hdF_mem k))
  have hAoplusDF_norm : ‖A_oplus_DF‖ ≤ R0 :=
    (norm_prodDiagCLM_le A DF).trans (max_le_max_left ‖A‖ hDF_norm)
  -- 6. Build `W` on `StepM E nF` via `splitFirstEquiv hN1`, show `W - cI` is nilpotent and `‖W - (A ⊕ DF)‖ < ε`.
  let e := splitFirstEquiv (E := E) hN1
  let S_lift : PiLp 2 (fun _ : Fin N => E) →L[ℂ] PiLp 2 (fun _ : Fin N => E) :=
    c • (1 : _) + slot0Op hN1 t + liftOp (diagCLM diagVals)
  let W_lift : PiLp 2 (fun _ : Fin N => E) →L[ℂ] PiLp 2 (fun _ : Fin N => E) :=
    c • (1 : _) + slot0Op hN1 t + liftOp V
  let W : StepM E nF →L[ℂ] StepM E nF := conjIso e.symm W_lift
  have hS_conj : conjIso e.symm S_lift = A_oplus_DF := by
    ext p
    apply prodL2_ext
    · -- First coordinate (`E`)
      change (S_lift (e p)) ⟨0, by omega⟩ = A (WithLp.ofLp p).1
      dsimp only [S_lift]
      rw [add_apply, add_apply, smul_apply, one_apply_eq_self,
        PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, slot0Op_apply,
        liftOp_diagCLM, diagBlockCLM_apply]
      have he0 : e p ⟨0, by omega⟩ = (WithLp.ofLp p).1 := splitFirstEquiv_apply_zero hN1 p
      simp only [↓reduceIte, he0, hdiag0]
      change c • (WithLp.ofLp p).1 + t (WithLp.ofLp p).1 + (a - c) • (WithLp.ofLp p).1 =
        a • (WithLp.ofLp p).1 + t (WithLp.ofLp p).1
      rw [sub_smul]
      abel
    · -- Second coordinate (`StepF E nF`) at index `k : Fin nF`
      ext k
      change (S_lift (e p)) ⟨k.1 + 1, by omega⟩ = DF (WithLp.ofLp p).2 k
      dsimp only [S_lift]
      rw [add_apply, add_apply, smul_apply, one_apply_eq_self,
        PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, slot0Op_apply,
        liftOp_diagCLM, diagBlockCLM_apply]
      have hne0 : (⟨k.1 + 1, by omega⟩ : Fin N).1 ≠ 0 := Nat.succ_ne_zero k.1
      have hek : e p ⟨k.1 + 1, by omega⟩ = (WithLp.ofLp p).2 k :=
        splitFirstEquiv_apply_succ hN1 p k
      simp only [hne0, ↓reduceIte, hek, add_zero]
      dsimp only [DF, diagBlockCLM_apply, dF]
      rw [add_smul]
  have hW_close : ‖W - A_oplus_DF‖ < ε := by
    rw [← hS_conj]
    dsimp only [W]
    rw [← conjIso_sub]
    have hdiff : W_lift - S_lift = liftOp (V - diagCLM diagVals) := by
      dsimp only [W_lift, S_lift]
      rw [liftOp_sub]
      abel
    rw [hdiff]
    calc ‖conjIso e.symm (liftOp (V - diagCLM diagVals))‖
        ≤ ‖liftOp (E := E) (V - diagCLM diagVals)‖ := norm_conjIso_le _ _
      _ ≤ ‖V - diagCLM diagVals‖ := norm_liftOp_le _
      _ < ε := hV_close
  have hW_nilp : ∃ k : ℕ, (W - c • (1 : StepM E nF →L[ℂ] StepM E nF)) ^ k = 0 := by
    obtain ⟨k, hk⟩ := nilpotent_slot0Op_add_liftOp hN1 ht.1 hV_nilp
    refine ⟨k, ?_⟩
    have hsub : W - c • (1 : StepM E nF →L[ℂ] StepM E nF) =
        conjIso e.symm (slot0Op hN1 t + liftOp V) := by
      dsimp only [W, W_lift]
      rw [← conjIso_one e.symm, ← conjIso_smul, ← conjIso_sub]
      congr 1
      abel
    rw [hsub, ← conjIso_pow, hk]
    ext p
    exact prodL2_ext (by simp [conjIso_apply]) (by simp [conjIso_apply])
  -- 7. Perturb `W - cI` to a cyclic nilpotent `N_op` on `StepM E nF` with `‖(cI + N_op) - W‖ < ε`.
  obtain ⟨N_op, hN_cyc, hN_close⟩ := exists_cyclicNilpotent_near hW_nilp hε_pos
  set B_M : StepM E nF →L[ℂ] StepM E nF := c • (1 : StepM E nF →L[ℂ] StepM E nF) + N_op
  have hBM_W : ‖B_M - W‖ < ε := by
    have heq : B_M - W = N_op - (W - c • (1 : StepM E nF →L[ℂ] StepM E nF)) := by
      dsimp only [B_M]; abel
    rwa [heq]
  have hBM_close : ‖B_M - A_oplus_DF‖ < 2 * ε := by
    have htri : ‖B_M - A_oplus_DF‖ ≤ ‖B_M - W‖ + ‖W - A_oplus_DF‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (B_M - W) (W - A_oplus_DF)
    linarith
  have hBM_norm : ‖B_M‖ < 1 := by
    have htri : ‖B_M‖ ≤ ‖A_oplus_DF‖ + ‖B_M - A_oplus_DF‖ := by
      have : B_M = A_oplus_DF + (B_M - A_oplus_DF) := by abel
      conv_lhs => rw [this]
      exact norm_add_le A_oplus_DF (B_M - A_oplus_DF)
    linarith
  -- 8. Polynomial functional calculus estimate (Eq. (5.3)): `‖f_U(cI + N_op) - (U ⊕ 0)‖ ≤ κ`.
  have hf_est : ∀ U ∈ nilpBall t,
      ‖Polynomial.aeval B_M (f U) - prodDiagCLM U (0 : StepF E nF →L[ℂ] StepF E nF)‖ ≤ κ := by
    intro U hU
    have h1 : Polynomial.aeval A_oplus_DF (f U) = prodDiagCLM U (Polynomial.aeval DF (f U)) := by
      dsimp only [A_oplus_DF]
      rw [prodDiagCLM_aeval_poly, (hf U hU).2.2.1]
    have hlip : ‖Polynomial.aeval B_M (f U) - Polynomial.aeval A_oplus_DF (f U)‖ ≤ κ / 4 := by
      have hlip0 := poly_lipschitz_clm (R := 1) hBM_norm.le (hAoplusDF_norm.trans hR0_lt1.le) (f U)
      calc ‖Polynomial.aeval B_M (f U) - Polynomial.aeval A_oplus_DF (f U)‖
          ≤ polyLipConst 1 (f U) * ‖B_M - A_oplus_DF‖ := hlip0
        _ ≤ Cf * (2 * ε) :=
            mul_le_mul (hCf_lip U hU) hBM_close.le (norm_nonneg (B_M - A_oplus_DF)) hCf_pos.le
        _ ≤ κ / 4 := h2ε_κ
    have hDF_fU : ‖Polynomial.aeval DF (f U)‖ ≤ 3 * κ / 4 :=
      diagBlockCLM_aeval_norm_le dF (f U) (by positivity)
        (fun k => (hf U hU).2.2.2.2 (dF k) (hdF_mem k))
    have h2 : ‖Polynomial.aeval A_oplus_DF (f U) -
        prodDiagCLM U (0 : StepF E nF →L[ℂ] StepF E nF)‖ ≤ 3 * κ / 4 := by
      rw [h1, ← prodDiagCLM_sub, sub_self, sub_zero]
      have h0 : ‖(0 : E →L[ℂ] E)‖ = 0 := ContinuousLinearMap.opNorm_zero
      calc ‖prodDiagCLM (0 : E →L[ℂ] E) (Polynomial.aeval DF (f U))‖
          ≤ max ‖(0 : E →L[ℂ] E)‖ ‖Polynomial.aeval DF (f U)‖ := norm_prodDiagCLM_le _ _
        _ = ‖Polynomial.aeval DF (f U)‖ := by
            rw [h0, max_eq_right (norm_nonneg (Polynomial.aeval DF (f U)))]
        _ ≤ 3 * κ / 4 := hDF_fU
    have htri : ‖Polynomial.aeval B_M (f U) - prodDiagCLM U (0 : StepF E nF →L[ℂ] StepF E nF)‖ ≤
        ‖Polynomial.aeval B_M (f U) - Polynomial.aeval A_oplus_DF (f U)‖ +
        ‖Polynomial.aeval A_oplus_DF (f U) - prodDiagCLM U (0 : StepF E nF →L[ℂ] StepF E nF)‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le
        (Polynomial.aeval B_M (f U) - Polynomial.aeval A_oplus_DF (f U))
        (Polynomial.aeval A_oplus_DF (f U) - prodDiagCLM U (0 : StepF E nF →L[ℂ] StepF E nF))
    linarith
  -- Construct `G_U = f_U(cI + N_op) / (1 + κ) ∈ nilpBall N_op` within `2κ` of `U ⊕ 0`.
  have hGU : ∀ U ∈ nilpBall t,
      let G_U : StepM E nF →L[ℂ] StepM E nF :=
        (((1 + κ : ℝ)⁻¹ : ℝ) : ℂ) • Polynomial.aeval B_M (f U)
      G_U ∈ nilpBall N_op ∧ ‖G_U - prodDiagCLM U (0 : StepF E nF →L[ℂ] StepF E nF)‖ ≤ 2 * κ := by
    intro U hU G_U
    have hZ_norm : ‖prodDiagCLM U (0 : StepF E nF →L[ℂ] StepF E nF)‖ ≤ 1 := by
      have h0 : ‖(0 : StepF E nF →L[ℂ] StepF E nF)‖ = 0 := ContinuousLinearMap.opNorm_zero
      calc ‖prodDiagCLM U (0 : StepF E nF →L[ℂ] StepF E nF)‖
          ≤ max ‖U‖ ‖(0 : StepF E nF →L[ℂ] StepF E nF)‖ := norm_prodDiagCLM_le _ _
        _ = ‖U‖ := by rw [h0, max_eq_left (norm_nonneg U)]
        _ ≤ 1 := hU.2
    obtain ⟨hG_norm, hG_close⟩ :=
      rescaled_approx_le (M := StepM E nF →L[ℂ] StepM E nF) hκ0 hZ_norm (hf_est U hU)
    have hG_alg := aeval_shift_mul_sq (M := StepM E nF) c N_op (f U) (hf U hU).2.2.2.1
      (((1 + κ : ℝ)⁻¹ : ℝ) : ℂ)
    exact ⟨⟨hG_alg, hG_norm⟩, hG_close⟩
  refine ⟨nF, hqZ_le, dF, N_op, hdF_mem, hdF_marked, hN_cyc, hBM_norm, hBM_close.trans h2ε_δ, ?_⟩
  intro U hU
  obtain ⟨hGm, hGc⟩ := hGU U hU
  exact ⟨(((1 + κ : ℝ)⁻¹ : ℝ) : ℂ) • Polynomial.aeval B_M (f U), hGm, hGc⟩

/-- **Core finite extension step (Steps 2–5 of Proposition 5.1)**:
Given `E`, `a c : ℂ`, cyclic nilpotent `t` with `‖a • 1 + t‖ < 1`, compact connected
`P ⊆ unitDisc` containing `a` and `c`, marked points `Z : Fin qZ → ℂ` in `P`,
budgets `γ > 0`, `δ > 0`, `κ ∈ (0, γ / 4)`, and a uniformly bounded interpolating
polynomial family `f` on `nilpBall t`, produces `ExtensionStepResult a c t P Z γ δ`. -/
theorem extension_step
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E]
    {a c : ℂ} {t : E →L[ℂ] E} (ht : IsCyclicNilpotent t)
    (hA_norm : ‖a • (1 : E →L[ℂ] E) + t‖ < 1)
    {P : Set ℂ} (hPcomp : IsCompact P) (hPconn : IsConnected P) (hPdisc : P ⊆ unitDisc)
    (haP : a ∈ P) (hcP : c ∈ P)
    {qZ : ℕ} (Z : Fin qZ → ℂ) (hZP : ∀ j : Fin qZ, Z j ∈ P)
    {γ δ κ : ℝ} (_hγ : 0 < γ) (hδ : 0 < δ) (hκ0 : 0 < κ) (hκ : κ < γ / 4)
    {Df : ℕ} {Mf : ℝ} (hMf : 0 ≤ Mf) (f : (E →L[ℂ] E) → Polynomial ℂ)
    (hf : ∀ U ∈ nilpBall t,
      (f U).natDegree ≤ Df ∧
      (∀ j, ‖(f U).coeff j‖ ≤ Mf) ∧
      Polynomial.aeval (a • (1 : E →L[ℂ] E) + t) (f U) = U ∧
      ((Polynomial.X - Polynomial.C c) ^ 2 ∣ f U) ∧
      (∀ z ∈ P, ‖(f U).eval z‖ ≤ 3 * κ / 4)) :
    Nonempty (ExtensionStepResult a c t P Z γ δ) := by
  obtain ⟨nF, hqZ_le, dF, N_op, hdF_mem, hdF_marked, hN_cyc, hBM_norm, hBM_close, hGU⟩ :=
    extension_step_comparison_block ht hA_norm hPcomp hPconn hPdisc haP hcP Z hZP hδ hκ0 hMf f hf
  have : FiniteDimensional ℂ (StepF E nF) := inferInstance
  have : FiniteDimensional ℂ (StepM E nF) :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℂ (E × StepF E nF)).symm
  have : Nontrivial (StepM E nF) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine ⟨⟨WithLp.toLp 2 (x, (0 : StepF E nF)), 0, ?_⟩⟩
    intro h
    have := congrArg (fun p : StepM E nF => (WithLp.ofLp p).1) h
    exact hx this
  let A_oplus_DF : StepM E nF →L[ℂ] StepM E nF :=
    prodDiagCLM (a • (1 : E →L[ℂ] E) + t) (diagBlockCLM (E := E) dF)
  let B_M : StepM E nF →L[ℂ] StepM E nF := c • (1 : StepM E nF →L[ℂ] StepM E nF) + N_op
  -- Step 3: Apply `claude_coupling` to `N_op`.
  set τ_coup : ℝ := min (δ / 2) (1 - ‖B_M‖)
  set η_coup : ℝ := γ - 2 * κ
  have hτ_coup : 0 < τ_coup := lt_min (half_pos hδ) (sub_pos.mpr hBM_norm)
  have hη_coup : 0 < η_coup := by linarith
  obtain ⟨D, hD3, t_next, μ_next, hμ_pos, ht_next_cyc, ht_next_close, hreach_coup, hsplit_coup⟩ :=
    claude_coupling N_op hN_cyc hτ_coup hη_coup
  have hAnext_BM : ‖(c • (1 : _) + t_next) - piBlockDiag B_M D‖ < τ_coup := by
    have heq : (c • (1 : _) + t_next) - piBlockDiag B_M D = t_next - piBlockDiag N_op D := by
      dsimp only [B_M]
      rw [piBlockDiag_add, piBlockDiag_smul, piBlockDiag_one]
      abel
    rwa [heq]
  have hAnext_norm : ‖c • (1 : _) + t_next‖ < 1 := by
    have htri : ‖c • (1 : _) + t_next‖ ≤
        ‖piBlockDiag B_M D‖ + ‖(c • (1 : _) + t_next) - piBlockDiag B_M D‖ := by
      have h := norm_add_le (piBlockDiag B_M D) ((c • (1 : _) + t_next) - piBlockDiag B_M D)
      rwa [add_sub_cancel] at h
    have h1 : ‖piBlockDiag B_M D‖ ≤ ‖B_M‖ := norm_piBlockDiag_le B_M D
    have h2 : τ_coup ≤ 1 - ‖B_M‖ := min_le_right _ _
    linarith
  have hAnext_close :
      ‖(c • (1 : _) + t_next) - piBlockDiag A_oplus_DF D‖ ≤ δ := by
    have htri : ‖(c • (1 : _) + t_next) - piBlockDiag A_oplus_DF D‖ ≤
        ‖(c • (1 : _) + t_next) - piBlockDiag B_M D‖ +
        ‖piBlockDiag B_M D - piBlockDiag A_oplus_DF D‖ := by
      have h := norm_add_le
        ((c • (1 : _) + t_next) - piBlockDiag B_M D)
        (piBlockDiag B_M D - piBlockDiag A_oplus_DF D)
      rwa [sub_add_sub_cancel] at h
    have h2 : ‖piBlockDiag B_M D - piBlockDiag A_oplus_DF D‖ < δ / 2 := by
      rw [piBlockDiag_sub_clm]
      exact (norm_piBlockDiag_le (B_M - A_oplus_DF) D).trans_lt hBM_close
    have h1 : τ_coup ≤ δ / 2 := min_le_left _ _
    linarith
  -- Assemble `ExtensionStepResult` with Steps 4 (Reach) and 5 (Split).
  refine ⟨{
    nF := nF
    hqZ_le := hqZ_le
    dF := dF
    dF_mem_P := hdF_mem
    dF_marked := hdF_marked
    D := D
    hD := hD3
    t_next := t_next
    μ_next := μ_next
    hμ_pos := hμ_pos
    t_next_cyclic := ht_next_cyc
    A_next_norm_lt_one := hAnext_norm
    A_next_close := hAnext_close
    reach := ?_
    split := ?_
  }⟩
  · -- Step 4: Reach
    intro v w hv hw hv0 hwlast
    have hfst_le : ∀ p : StepM E nF, ‖(WithLp.ofLp p).1‖ ≤ ‖p‖ := by
      intro p
      change ‖p.fst‖ ≤ ‖p‖
      have hsq : ‖p.fst‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖p.snd‖]
      nlinarith [norm_nonneg p.fst, norm_nonneg p]
    rw [oldBlockInclMinus_adjoint_apply] at hv0
    rw [oldBlockInclPlus_adjoint_apply] at hwlast
    have hv0' : (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • v ⟨0, by omega⟩‖ := by
      calc (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • (WithLp.ofLp (v ⟨0, by omega⟩)).1‖ := hv0
        _ = ‖(Real.sqrt 2 : ℂ)‖ * ‖(WithLp.ofLp (v ⟨0, by omega⟩)).1‖ := norm_smul _ _
        _ ≤ ‖(Real.sqrt 2 : ℂ)‖ * ‖v ⟨0, by omega⟩‖ :=
            mul_le_mul_of_nonneg_left (hfst_le _) (norm_nonneg _)
        _ = ‖(Real.sqrt 2 : ℂ) • v ⟨0, by omega⟩‖ := (norm_smul _ _).symm
    have hwlast' : (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • w ⟨D - 1, by omega⟩‖ := by
      calc (1 / 2 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ) • (WithLp.ofLp (w ⟨D - 1, by omega⟩)).1‖ := hwlast
        _ = ‖(Real.sqrt 2 : ℂ)‖ * ‖(WithLp.ofLp (w ⟨D - 1, by omega⟩)).1‖ := norm_smul _ _
        _ ≤ ‖(Real.sqrt 2 : ℂ)‖ * ‖w ⟨D - 1, by omega⟩‖ :=
            mul_le_mul_of_nonneg_left (hfst_le _) (norm_nonneg _)
        _ = ‖(Real.sqrt 2 : ℂ) • w ⟨D - 1, by omega⟩‖ := (norm_smul _ _).symm
    exact hreach_coup v w hv hw hv0' hwlast'
  · -- Step 5: Split
    intro U_minus hUm U_plus hUp
    obtain ⟨G_minus, hGm_mem, hGm_close⟩ := hGU U_minus hUm
    obtain ⟨G_plus, hGp_mem, hGp_close⟩ := hGU U_plus hUp
    obtain ⟨U, hU_mem, hU_err⟩ := hsplit_coup G_minus hGm_mem G_plus hGp_mem
    refine ⟨U, hU_mem, ?_⟩
    rw [oldBlock_split_eq_endDiag nF D hD3 U_minus U_plus]
    have hend_le :
        ‖endDiag D (by omega) G_minus G_plus -
          endDiag D (by omega) (prodDiagCLM U_minus (0 : StepF E nF →L[ℂ] StepF E nF))
            (prodDiagCLM U_plus (0 : StepF E nF →L[ℂ] StepF E nF))‖ ≤ 2 * κ := by
      rw [endDiag_sub_clm]
      exact (norm_endDiag_le D (by omega) _ _).trans (max_le hGm_close hGp_close)
    have htri :
        ‖U - endDiag D (by omega) (prodDiagCLM U_minus (0 : StepF E nF →L[ℂ] StepF E nF))
          (prodDiagCLM U_plus (0 : StepF E nF →L[ℂ] StepF E nF))‖ ≤
        ‖U - endDiag D (by omega) G_minus G_plus‖ +
        ‖endDiag D (by omega) G_minus G_plus -
          endDiag D (by omega) (prodDiagCLM U_minus (0 : StepF E nF →L[ℂ] StepF E nF))
            (prodDiagCLM U_plus (0 : StepF E nF →L[ℂ] StepF E nF))‖ := by
      have h := norm_add_le
        (U - endDiag D (by omega) G_minus G_plus)
        (endDiag D (by omega) G_minus G_plus -
          endDiag D (by omega) (prodDiagCLM U_minus (0 : StepF E nF →L[ℂ] StepF E nF))
            (prodDiagCLM U_plus (0 : StepF E nF →L[ℂ] StepF E nF)))
      rwa [sub_add_sub_cancel] at h
    linarith

end CoreExtensionStep

/-! ### Section 6: Step 1 Helper and Full Proposition 5.1 -/

section Proposition51

universe u

/-- Combine finitely many uniformly bounded polynomial families (e.g., retained families
`q_{0, U}, ..., q_{m, U}` with `sup_{L_i} |q_{i, U}| ≤ 1/4` and `L_m ⊆ L_i`) into a single
uniformly bounded set of polynomials on `L_m`. -/
lemma combine_retained_families {k : ℕ}
    (D_fam : Fin k → ℕ) (M_fam : Fin k → ℝ) (hM_fam : ∀ i, 0 ≤ M_fam i)
    (Q_fam : Fin k → Set (Polynomial ℂ)) {L_m : Set ℂ}
    (hdeg : ∀ i, ∀ p ∈ Q_fam i, p.natDegree ≤ D_fam i)
    (hcoeff : ∀ i, ∀ p ∈ Q_fam i, ∀ j, ‖p.coeff j‖ ≤ M_fam i)
    (hsup : ∀ i, ∀ p ∈ Q_fam i, ∀ z ∈ L_m, ‖p.eval z‖ ≤ 1 / 4) :
    ∃ (D_ret : ℕ) (M_ret : ℝ), 0 ≤ M_ret ∧
      ∀ p ∈ ⋃ i : Fin k, Q_fam i,
        p.natDegree ≤ D_ret ∧
        (∀ j, ‖p.coeff j‖ ≤ M_ret) ∧
        (∀ z ∈ L_m, ‖p.eval z‖ ≤ 1 / 4) := by
  let D_ret : ℕ := Finset.univ.sup D_fam
  let M_ret : ℝ := ∑ i : Fin k, M_fam i
  refine ⟨D_ret, M_ret, Finset.sum_nonneg (fun i _ => hM_fam i), ?_⟩
  rintro p hp
  rw [Set.mem_iUnion] at hp
  rcases hp with ⟨i, hpi⟩
  refine ⟨(hdeg i p hpi).trans (Finset.le_sup (Finset.mem_univ i)), ?_, hsup i p hpi⟩
  intro j
  exact (hcoeff i p hpi j).trans
    (Finset.single_le_sum (fun l _ => hM_fam l) (Finset.mem_univ i))

/-- Finite net extraction from compactness of `K`: if every `z ∈ K` lies within `< r` of some
point of `P`, then there exists a finite list `Z : Fin qZ → ℂ` in `P` such that every `z ∈ K`
lies within `< r` of some `Z j`. -/
lemma exists_finite_net_in_set {K P : Set ℂ} (hKcomp : IsCompact K) {r : ℝ} (_hr : 0 < r)
    (hcov : ∀ z ∈ K, ∃ w ∈ P, ‖z - w‖ < r) :
    ∃ (qZ : ℕ) (Z : Fin qZ → ℂ),
      (∀ j : Fin qZ, Z j ∈ P) ∧
      (∀ z ∈ K, ∃ j : Fin qZ, ‖z - Z j‖ < r) := by
  classical
  have hsub : K ⊆ ⋃ w ∈ P, Metric.ball w r := by
    intro z hz
    obtain ⟨w, hwP, hzw⟩ := hcov z hz
    exact Set.mem_biUnion hwP (by simpa [Metric.mem_ball, dist_eq_norm] using hzw)
  obtain ⟨T, hTP, hTfin, hKsub⟩ :=
    hKcomp.elim_finite_subcover_image (fun w _ => Metric.isOpen_ball (x := w) (ε := r)) hsub
  let S : Finset ℂ := hTfin.toFinset
  let e : S ≃ Fin S.card := S.equivFin
  refine ⟨S.card, fun j => (e.symm j).1, ?_, ?_⟩
  · intro j
    exact hTP ((Set.Finite.mem_toFinset hTfin).mp (e.symm j).2)
  · intro z hz
    have hz' := hKsub hz
    rw [Set.mem_iUnion₂] at hz'
    rcases hz' with ⟨w, hwT, hzw⟩
    have hwS : w ∈ S := (Set.Finite.mem_toFinset hTfin).mpr hwT
    refine ⟨e ⟨w, hwS⟩, ?_⟩
    dsimp only
    have heq : (e.symm (e ⟨w, hwS⟩)).1 = w := by simp
    rw [heq]
    simpa [Metric.mem_ball, dist_eq_norm] using hzw

/-- **Step 1 of Proposition 5.1**:
From `GeometryData K`, a retained uniformly bounded polynomial family `Q` (with `sup_{L_m} ≤ 1/4`),
and budgets `κ > 0`, constructs:
- the interpolating polynomial family `f` on `nilpBall t` (with double zero at `a_{m+1}`),
- the compact connected set `P_m ⊆ unitDisc` containing `a_m, a_{m+1}` satisfying (5.1) and (5.2)
  as well as `sup_{P_m} |f_U| ≤ 3κ/4`,
- and the finite net `Z_m : Fin qZ → ℂ` in `P_m` with `dist(λ, Z_m) ≤ 2^{-m-3}` for all `λ ∈ K`.
Note that `P_m`, `Z_m`, `f` are fixed independently of `δ`, allowing `δ` to be shrunk before
calling `extension_step`! -/
theorem choose_extension_step_from_geometry
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    {K : Set ℂ} (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ)
    (t : E →L[ℂ] E) (hnilp : ∃ n : ℕ, t ^ n = 0)
    {Q : Set (Polynomial ℂ)} {D_ret : ℕ} {M_ret : ℝ} (hM_ret : 0 ≤ M_ret)
    (hQ_deg : ∀ p ∈ Q, p.natDegree ≤ D_ret)
    (hQ_coeff : ∀ p ∈ Q, ∀ j, ‖p.coeff j‖ ≤ M_ret)
    (hQ_sup : ∀ p ∈ Q, ∀ z ∈ G.L m, ‖p.eval z‖ ≤ 1 / 4)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (P : Set ℂ) (qZ : ℕ) (Z : Fin qZ → ℂ)
      (Df : ℕ) (Mf : ℝ) (f : (E →L[ℂ] E) → Polynomial ℂ),
      0 ≤ Mf ∧
      IsCompact P ∧ IsConnected P ∧ P ⊆ unitDisc ∧
      G.a m ∈ P ∧ G.a (m + 1) ∈ P ∧
      (∀ j : Fin qZ, Z j ∈ P) ∧
      (∀ z ∈ K, ∃ j : Fin qZ, ‖z - Z j‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 3)) ∧
      (∀ p ∈ Q, ∀ z ∈ P, ‖p.eval z‖ ≤ 1) ∧
      (∀ z ∈ P, ∃ w ∈ K, ‖z - w‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 3)) ∧
      (∀ z ∈ K, ∃ w ∈ P, ‖z - w‖ < (2 : ℝ) ^ (-(m : ℤ) - 4)) ∧
      (∀ U ∈ nilpBall t,
        (f U).natDegree ≤ Df ∧
        (∀ j, ‖(f U).coeff j‖ ≤ Mf) ∧
        Polynomial.aeval (G.a m • (1 : E →L[ℂ] E) + t) (f U) = U ∧
        ((Polynomial.X - Polynomial.C (G.a (m + 1))) ^ 2 ∣ f U) ∧
        (∀ z ∈ P, ‖(f U).eval z‖ ≤ 3 * κ / 4)) := by
  -- 1. Interpolating family `f` with `sup_{L_m} |f U| ≤ κ / 2`.
  obtain ⟨Df, Mf, f, hMf, hf⟩ :=
    polynomial_interpolation t hnilp (G.L_compact m) (G.a_mem_L m) (G.b_path m) (G.peak m)
      (c := G.a (m + 1)) (half_pos hκ)
  -- 2. Uniform radius `R_L ≥ 1` bounding `L_m` (and `unitDisc`).
  obtain ⟨w_max, _, hw_max⟩ :=
    (G.L_compact m).exists_isMaxOn ⟨G.a m, G.a_mem_L m⟩ continuous_norm.continuousOn
  set R_L : ℝ := max 1 ‖w_max‖
  have hRL_ge1 : 1 ≤ R_L := le_max_left 1 _
  have hL_le_RL : ∀ w ∈ G.L m, ‖w‖ ≤ R_L := fun w hw =>
    (hw_max hw).trans (le_max_right 1 _)
  -- 3. Uniform Lipschitz bounds on `closedBall 0 R_L` for `Q` and `f`.
  set C_ret : ℝ := ((D_ret + 1 : ℕ) : ℝ) * (D_ret : ℝ) * M_ret * R_L ^ D_ret + 1
  set C_f : ℝ := ((Df + 1 : ℕ) : ℝ) * (Df : ℝ) * Mf * R_L ^ Df + 1
  have hRL_nn : 0 ≤ R_L := zero_le_one.trans hRL_ge1
  have hCret_pos : 0 < C_ret := by
    have : 0 ≤ ((D_ret + 1 : ℕ) : ℝ) * (D_ret : ℝ) * M_ret * R_L ^ D_ret := by positivity
    linarith
  have hCf_pos : 0 < C_f := by
    have : 0 ≤ ((Df + 1 : ℕ) : ℝ) * (Df : ℝ) * Mf * R_L ^ Df := by positivity
    linarith
  set δ_P : ℝ := min (3 / (4 * C_ret)) (κ / (4 * C_f))
  have hδP_pos : 0 < δ_P := lt_min (by positivity) (by positivity)
  -- 4. Choose `P_m` from `G.exists_Pm m δ_P`.
  obtain ⟨P, hPcomp, hPconn, hPdisc, hamP, ham1P, hP_nearL, hP_toK, hK_toP⟩ :=
    G.exists_Pm m δ_P hδP_pos
  -- 5. Extract finite net `Z` in `P` covering `K` within `2^{-m-4} ≤ 2^{-m-3}`.
  obtain ⟨qZ, Z, hZP, hZnet⟩ := exists_finite_net_in_set hKcomp
    (r := (2 : ℝ) ^ (-(m : ℤ) - 4)) (by positivity) hK_toP
  have hpow_le : (2 : ℝ) ^ (-(m : ℤ) - 4) ≤ (2 : ℝ) ^ (-(m : ℤ) - 3) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  refine ⟨P, qZ, Z, Df, Mf, f, hMf, hPcomp, hPconn, hPdisc, hamP, ham1P, hZP, ?_, ?_, hP_toK, hK_toP, ?_⟩
  · intro z hz
    obtain ⟨j, hj⟩ := hZnet z hz
    exact ⟨j, hj.le.trans hpow_le⟩
  · -- `∀ p ∈ Q, ∀ z ∈ P, ‖p.eval z‖ ≤ 1`
    intro p hp z hz
    obtain ⟨w, hwL, hzw⟩ := hP_nearL z hz
    have hz_RL : ‖z‖ ≤ R_L := (mem_unitDisc.mp (hPdisc hz)).le.trans hRL_ge1
    have hw_RL : ‖w‖ ≤ R_L := hL_le_RL w hwL
    have hlip := poly_lipschitz_complex hz_RL hw_RL p
    have hC : polyLipConst R_L p ≤ C_ret := by
      have := polyLipConst_le_of_deg_coeff hRL_ge1 hM_ret (hQ_deg p hp) (hQ_coeff p hp)
      dsimp [C_ret]; linarith
    have hdiff : ‖p.eval z - p.eval w‖ ≤ 3 / 4 := by
      have hδ1 : δ_P ≤ 3 / (4 * C_ret) := min_le_left _ _
      calc ‖p.eval z - p.eval w‖
          ≤ polyLipConst R_L p * ‖z - w‖ := hlip
        _ ≤ C_ret * δ_P := mul_le_mul hC hzw.le (norm_nonneg _) hCret_pos.le
        _ ≤ C_ret * (3 / (4 * C_ret)) := mul_le_mul_of_nonneg_left hδ1 hCret_pos.le
        _ = 3 / 4 := by field_simp [hCret_pos.ne']
    have htri : ‖p.eval z‖ ≤ ‖p.eval w‖ + ‖p.eval z - p.eval w‖ := by
      have : p.eval z = p.eval w + (p.eval z - p.eval w) := by ring
      conv_lhs => rw [this]
      exact norm_add_le _ _
    linarith [hQ_sup p hp w hwL]
  · -- Bounds on `f U` on `P`
    intro U hU
    obtain ⟨hdegU, hcoeffU, haevalU, hdvdU, hsupU⟩ := hf U hU
    refine ⟨hdegU, hcoeffU, haevalU, hdvdU, fun z hz => ?_⟩
    obtain ⟨w, hwL, hzw⟩ := hP_nearL z hz
    have hz_RL : ‖z‖ ≤ R_L := (mem_unitDisc.mp (hPdisc hz)).le.trans hRL_ge1
    have hw_RL : ‖w‖ ≤ R_L := hL_le_RL w hwL
    have hlip := poly_lipschitz_complex hz_RL hw_RL (f U)
    have hC : polyLipConst R_L (f U) ≤ C_f := by
      have := polyLipConst_le_of_deg_coeff hRL_ge1 hMf hdegU hcoeffU
      dsimp [C_f]; linarith
    have hdiff : ‖(f U).eval z - (f U).eval w‖ ≤ κ / 4 := by
      have hδ2 : δ_P ≤ κ / (4 * C_f) := min_le_right _ _
      calc ‖(f U).eval z - (f U).eval w‖
          ≤ polyLipConst R_L (f U) * ‖z - w‖ := hlip
        _ ≤ C_f * δ_P := mul_le_mul hC hzw.le (norm_nonneg _) hCf_pos.le
        _ ≤ C_f * (κ / (4 * C_f)) := mul_le_mul_of_nonneg_left hδ2 hCf_pos.le
        _ = κ / 4 := by field_simp [hCf_pos.ne']
    have htri : ‖(f U).eval z‖ ≤ ‖(f U).eval w‖ + ‖(f U).eval z - (f U).eval w‖ := by
      have : (f U).eval z = (f U).eval w + ((f U).eval z - (f U).eval w) := by ring
      conv_lhs => rw [this]
      exact norm_add_le _ _
    linarith [hsupU w hwL]

/-- **Proposition 5.1 (One extension step)**:
Self-contained combination of Step 1 (`choose_extension_step_from_geometry`) and
Steps 2–5 (`extension_step`) ready for inductive iteration in Theorem 1.1 (`MainTheorem.lean`). -/
theorem prop_extension_step
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E]
    {K : Set ℂ} (hKcomp : IsCompact K) (G : GeometryData K) (m : ℕ)
    {t : E →L[ℂ] E} (ht : IsCyclicNilpotent t)
    (hA_norm : ‖G.a m • (1 : E →L[ℂ] E) + t‖ < 1)
    {Q : Set (Polynomial ℂ)} {D_ret : ℕ} {M_ret : ℝ} (hM_ret : 0 ≤ M_ret)
    (hQ_deg : ∀ p ∈ Q, p.natDegree ≤ D_ret)
    (hQ_coeff : ∀ p ∈ Q, ∀ j, ‖p.coeff j‖ ≤ M_ret)
    (hQ_sup : ∀ p ∈ Q, ∀ z ∈ G.L m, ‖p.eval z‖ ≤ 1 / 4)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ (P : Set ℂ) (qZ : ℕ) (Z : Fin qZ → ℂ),
      IsCompact P ∧ IsConnected P ∧ P ⊆ unitDisc ∧
      G.a m ∈ P ∧ G.a (m + 1) ∈ P ∧
      (∀ j : Fin qZ, Z j ∈ P) ∧
      (∀ z ∈ K, ∃ j : Fin qZ, ‖z - Z j‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 3)) ∧
      (∀ p ∈ Q, ∀ z ∈ P, ‖p.eval z‖ ≤ 1) ∧
      (∀ z ∈ P, ∃ w ∈ K, ‖z - w‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 3)) ∧
      (∀ z ∈ K, ∃ w ∈ P, ‖z - w‖ < (2 : ℝ) ^ (-(m : ℤ) - 4)) ∧
      Nonempty (ExtensionStepResult (G.a m) (G.a (m + 1)) t P Z γ δ) := by
  set κ : ℝ := γ / 8
  have hκ0 : 0 < κ := by dsimp [κ]; positivity
  have hκ : κ < γ / 4 := by dsimp [κ]; linarith
  obtain ⟨P, qZ, Z, Df, Mf, f, hMf, hPcomp, hPconn, hPdisc, hamP, ham1P, hZP, hZnet,
      hQ_P, hP_toK, hK_toP, hf⟩ :=
    choose_extension_step_from_geometry hKcomp G m t ht.1 hM_ret hQ_deg hQ_coeff hQ_sup hκ0
  have hres := extension_step ht hA_norm hPcomp hPconn hPdisc hamP ham1P Z hZP hγ hδ hκ0 hκ hMf f hf
  exact ⟨P, qZ, Z, hPcomp, hPconn, hPdisc, hamP, ham1P, hZP, hZnet, hQ_P, hP_toK, hK_toP, hres⟩

end Proposition51

end SpectraTransitive
