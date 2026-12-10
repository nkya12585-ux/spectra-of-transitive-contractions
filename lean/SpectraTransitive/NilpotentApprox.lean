import SpectraTransitive.Defs
import SpectraTransitive.AuxBlocks
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.Clopen

/-!
# Section 3, Lemma 3.3: Nilpotent Approximation with Marked Entries

This module formalizes Section 3 (Lemma 3.3) of *Spectra of Transitive Contractions
and Halmos's Third Problem*:
- Diagonal operators `diagCLM` on `EuclideanSpace ℂ (Fin N)` with norm, adjoint, normality,
  and polynomial functional calculus
- Metric projection `projIcc` onto `[0, 1]` and positive Toeplitz compression `B`
- Spectral density of `B` in `[0, 1]` via continuity of characteristic polynomials,
  the maximum modulus principle, and connectedness of `[0, 1]`
- Path connectedness of the `ε / 8`-neighborhood of a compact connected set `L ⊆ ℂ`
  and complex polynomial approximation on `[0, 1]` via Bernstein polynomials
- Lemma 3.3 (`lemma_nilpotent_approx_marked`): nilpotent approximation of a diagonal normal
  operator with spectrum in `L` and prescribed marked diagonal entries `ν_1, …, ν_q`.
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace BigOperators
open Filter Metric Set Polynomial ContinuousLinearMap

namespace SpectraTransitive

/-! ### Section 1: Diagonal operators `diagCLM` on `EuclideanSpace ℂ (Fin N)` -/

/-- The diagonal continuous linear operator on `EuclideanSpace ℂ (Fin N)` multiplying
coordinate `i` by `d i`. -/
def diagCLM {N : ℕ} (d : Fin N → ℂ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin N => d i * v i)
      map_add' := fun v w => by
        ext i
        simp [mul_add]
      map_smul' := fun c v => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

@[simp] lemma diagCLM_apply {N : ℕ} (d : Fin N → ℂ) (v : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    diagCLM d v i = d i * v i := rfl

lemma diagCLM_zero (N : ℕ) :
    diagCLM (fun _ : Fin N => (0 : ℂ)) = 0 := by
  ext v i
  simp

lemma diagCLM_one (N : ℕ) :
    diagCLM (fun _ : Fin N => (1 : ℂ)) = 1 := by
  ext v i
  simp

lemma diagCLM_add {N : ℕ} (d₁ d₂ : Fin N → ℂ) :
    diagCLM (fun i => d₁ i + d₂ i) = diagCLM d₁ + diagCLM d₂ := by
  ext v i
  simp [add_mul]

lemma diagCLM_sub {N : ℕ} (d₁ d₂ : Fin N → ℂ) :
    diagCLM (fun i => d₁ i - d₂ i) = diagCLM d₁ - diagCLM d₂ := by
  ext v i
  simp [sub_mul]

lemma diagCLM_smul {N : ℕ} (c : ℂ) (d : Fin N → ℂ) :
    diagCLM (fun i => c * d i) = c • diagCLM d := by
  ext v i
  simp [mul_assoc]

lemma diagCLM_mul {N : ℕ} (d₁ d₂ : Fin N → ℂ) :
    diagCLM (fun i => d₁ i * d₂ i) = diagCLM d₁ * diagCLM d₂ := by
  ext v i
  change d₁ i * d₂ i * v i = d₁ i * (d₂ i * v i)
  ring

lemma diagCLM_pow {N : ℕ} (d : Fin N → ℂ) (k : ℕ) :
    diagCLM (fun i => d i ^ k) = diagCLM d ^ k := by
  induction k with
  | zero =>
    simpa using diagCLM_one N
  | succ m ih =>
    have h1 : (fun i : Fin N => d i ^ (m + 1)) = fun i => d i ^ m * d i := by
      ext i; exact pow_succ (d i) m
    rw [h1, diagCLM_mul, ih, pow_succ]

/-- Operator norm bound for diagonal operators: if `‖d i‖ ≤ M` for all `i`, then `‖diagCLM d‖ ≤ M`. -/
theorem diagCLM_norm_le {N : ℕ} (d : Fin N → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ i : Fin N, ‖d i‖ ≤ M) :
    ‖diagCLM d‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro v
  have hsq : ‖diagCLM d v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change ‖d i * v i‖ ^ 2 ≤ M ^ 2 * ‖v i‖ ^ 2
    rw [norm_mul, mul_pow]
    have hdi : ‖d i‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hd i) 2
    exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
  have hnn : 0 ≤ M * ‖v‖ := mul_nonneg hM (norm_nonneg v)
  nlinarith [norm_nonneg (diagCLM d v)]

/-- The Hilbert space adjoint of `diagCLM d` is `diagCLM (conj ∘ d)`. -/
theorem diagCLM_adjoint {N : ℕ} (d : Fin N → ℂ) :
    ContinuousLinearMap.adjoint (diagCLM d) = diagCLM (fun i => conj (d i)) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff (A := diagCLM (fun i => conj (d i))) (B := diagCLM d)).mpr
  intro v w
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [RCLike.inner_apply, diagCLM_apply, map_mul, Complex.conj_conj]
  ring

/-- Every diagonal operator `diagCLM d` is normal (`IsStarNormal`). -/
theorem diagCLM_isNormal {N : ℕ} (d : Fin N → ℂ) :
    IsStarNormal (diagCLM d) := by
  rw [isStarNormal_iff, ContinuousLinearMap.star_eq_adjoint, diagCLM_adjoint]
  change diagCLM (fun i => conj (d i)) * diagCLM d = diagCLM d * diagCLM (fun i => conj (d i))
  rw [← diagCLM_mul, ← diagCLM_mul]
  congr 1
  ext i
  ring

/-- Polynomial functional calculus for diagonal operators:
`aeval (diagCLM d) p = diagCLM (fun i => p.eval (d i))`. -/
theorem diagCLM_aeval_poly {N : ℕ} (d : Fin N → ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (diagCLM d) p = diagCLM (fun i => p.eval (d i)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, ihp, ihq, ← diagCLM_add]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← diagCLM_pow, ← diagCLM_smul]

/-! ### Section 2: Metric projection `projIcc` onto `[0, 1]` -/

/-- Metric projection of `z ∈ ℂ` onto the closed interval `[0, 1] ⊆ ℝ`. -/
def projIcc (z : ℂ) : ℝ :=
  max 0 (min 1 z.re)

lemma projIcc_mem (z : ℂ) : projIcc z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold projIcc
  exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 z.re)⟩

@[fun_prop]
lemma continuous_projIcc : Continuous projIcc := by
  unfold projIcc
  fun_prop

lemma norm_sub_projIcc_le (z : ℂ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖z - (projIcc z : ℂ)‖ ≤ ‖z - (x : ℂ)‖ := by
  have hsq : ‖z - (projIcc z : ℂ)‖ ^ 2 ≤ ‖z - (x : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    have hre : (z.re - projIcc z) * (z.re - projIcc z) ≤ (z.re - x) * (z.re - x) := by
      unfold projIcc
      rcases le_total z.re 0 with h0 | h0
      · have hmin : min 1 z.re = z.re := min_eq_right (by linarith)
        have hmax : max 0 (min 1 z.re) = 0 := by rw [hmin]; exact max_eq_left h0
        rw [hmax, sub_zero]
        nlinarith [hx.1]
      · rcases le_total z.re 1 with h1 | h1
        · have hmin : min 1 z.re = z.re := min_eq_right h1
          have hmax : max 0 (min 1 z.re) = z.re := by rw [hmin]; exact max_eq_right h0
          rw [hmax, sub_self, mul_zero]
          nlinarith
        · have hmin : min 1 z.re = 1 := min_eq_left h1
          have hmax : max 0 (min 1 z.re) = 1 := by rw [hmin]; exact max_eq_right zero_le_one
          rw [hmax]
          nlinarith [hx.2]
    linarith
  nlinarith [norm_nonneg (z - (projIcc z : ℂ)), norm_nonneg (z - (x : ℂ))]

lemma dist_r_fAlpha_projIcc_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(r : ℂ) * fAlpha α z - (projIcc ((r : ℂ) * fAlpha α z) : ℂ)‖ ≤ stripThickness α := by
  obtain ⟨x, hx, hdist⟩ := dist_r_fAlpha_Icc_le hα hr hz
  exact (norm_sub_projIcc_le _ hx).trans hdist

/-! ### Section 3: Spectral density of positive Toeplitz compression `B` -/

/-- Maximum-modulus root existence: if a complex polynomial `p` satisfies `‖p(z₀)‖ < ‖p(w)‖`
on `sphere z₀ r` (`r > 0`), then `p` has a root in `ball z₀ r`. -/
private lemma exists_root_of_norm_lt_on_sphere {p : Polynomial ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hsphere : ∀ w ∈ Metric.sphere z₀ r, ‖p.eval z₀‖ < ‖p.eval w‖) :
    ∃ z₁ ∈ Metric.ball z₀ r, p.eval z₁ = 0 := by
  by_contra hno
  push Not at hno
  have hne_closed : ∀ w ∈ Metric.closedBall z₀ r, p.eval w ≠ 0 := by
    intro w hw h0
    rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hw) with hlt | heq
    · exact hno w (Metric.mem_ball.mpr hlt) h0
    · have hlt' := hsphere w (Metric.mem_sphere.mpr heq)
      rw [h0, norm_zero] at hlt'
      linarith [norm_nonneg (p.eval z₀)]
  let f : ℂ → ℂ := fun w => (p.eval w)⁻¹
  have hf_cont : ContinuousOn f (Metric.closedBall z₀ r) :=
    p.continuous.continuousOn.inv₀ hne_closed
  have hf_diff : DiffContOnCl ℂ f (Metric.ball z₀ r) := by
    refine ⟨?_, ?_⟩
    · intro w hw
      have hne : p.eval w ≠ 0 := hne_closed w (Metric.ball_subset_closedBall hw)
      exact (p.differentiableAt.inv hne).differentiableWithinAt
    · rwa [closure_ball z₀ hr.ne']
  have hne_cb : (Metric.closedBall z₀ r).Nonempty := ⟨z₀, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨z₁, hz₁_cb, hz₁_max⟩ :=
    (isCompact_closedBall z₀ r).exists_isMaxOn hne_cb (continuous_norm.comp_continuousOn hf_cont)
  have hz₁_ball : z₁ ∈ Metric.ball z₀ r := by
    by_contra hnot
    have hz₁_sph : z₁ ∈ Metric.sphere z₀ r := by
      have hle : dist z₁ z₀ ≤ r := Metric.mem_closedBall.mp hz₁_cb
      have hge : r ≤ dist z₁ z₀ := not_lt.mp (by simpa [Metric.mem_ball] using hnot)
      exact Metric.mem_sphere.mpr (le_antisymm hle hge)
    have hlt : ‖p.eval z₀‖ < ‖p.eval z₁‖ := hsphere z₁ hz₁_sph
    have hpos0 : 0 < ‖p.eval z₀‖ :=
      norm_pos_iff.mpr (hne_closed z₀ (Metric.mem_closedBall_self hr.le))
    have hinv_lt : ‖f z₁‖ < ‖f z₀‖ := by
      dsimp only [f]
      rw [norm_inv, norm_inv]
      exact inv_strictAnti₀ hpos0 hlt
    have hmax0 : ‖f z₀‖ ≤ ‖f z₁‖ := hz₁_max (Metric.mem_closedBall_self hr.le)
    linarith
  have hz₁_max_ball : IsMaxOn (norm ∘ f) (Metric.ball z₀ r) z₁ :=
    fun w hw => hz₁_max (Metric.ball_subset_closedBall hw)
  have hconst := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn
    (convex_ball z₀ r).isPreconnected isOpen_ball hf_diff hz₁_ball hz₁_max_ball
  let z₂ : ℂ := z₀ + (r : ℂ)
  have hz₂_sph : z₂ ∈ Metric.sphere z₀ r := by
    rw [Metric.mem_sphere, dist_eq_norm]
    have hsub : z₂ - z₀ = (r : ℂ) := by dsimp [z₂]; ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hz₂_cl : z₂ ∈ closure (Metric.ball z₀ r) := by
    rw [closure_ball z₀ hr.ne']
    exact Metric.sphere_subset_closedBall hz₂_sph
  have heq : ‖f z₂‖ = ‖f z₁‖ := hconst hz₂_cl
  have hmax0 : ‖f z₀‖ ≤ ‖f z₁‖ := hz₁_max (Metric.mem_closedBall_self hr.le)
  have hlt2 : ‖p.eval z₀‖ < ‖p.eval z₂‖ := hsphere z₂ hz₂_sph
  have hpos0 : 0 < ‖p.eval z₀‖ :=
    norm_pos_iff.mpr (hne_closed z₀ (Metric.mem_closedBall_self hr.le))
  have hinv_lt2 : ‖f z₂‖ < ‖f z₀‖ := by
    dsimp only [f]
    rw [norm_inv, norm_inv]
    exact inv_strictAnti₀ hpos0 hlt2
  linarith

/-- Standard matrix of an operator on `EuclideanSpace ℂ (Fin ℓ)`. -/
private def opMatrix {ℓ : ℕ} (T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) :
    Matrix (Fin ℓ) (Fin ℓ) ℂ :=
  fun i j => T (PiLp.single 2 j (1 : ℂ)) i

private lemma opMatrix_mulVec {ℓ : ℕ}
    (T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ))
    (v : EuclideanSpace ℂ (Fin ℓ)) (i : Fin ℓ) :
    (opMatrix T).mulVec v.ofLp i = T v i := by
  have hv : v = ∑ j : Fin ℓ, v j • PiLp.single 2 j (1 : ℂ) := by
    ext k
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk.symm]
    · intro h; exact absurd (Finset.mem_univ k) h
  conv_rhs => rw [hv]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  unfold Matrix.mulVec dotProduct opMatrix
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

private lemma eval_opMatrix_charpoly_eq_zero_iff {ℓ : ℕ}
    (T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) (z : ℂ) :
    (opMatrix T).charpoly.eval z = 0 ↔
      ∃ v : EuclideanSpace ℂ (Fin ℓ), v ≠ 0 ∧ T v = z • v := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨x, hx_ne, hx_mul⟩
    refine ⟨WithLp.toLp 2 x, ?_, ?_⟩
    · intro h0
      apply hx_ne
      funext i
      exact congrArg (fun u : EuclideanSpace ℂ (Fin ℓ) => u i) h0
    · ext i
      have hi : ((Matrix.scalar (Fin ℓ) z - opMatrix T).mulVec x) i = 0 := by
        rw [hx_mul]; rfl
      rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal] at hi
      have hT : (opMatrix T).mulVec x i = T (WithLp.toLp 2 x) i :=
        opMatrix_mulVec T (WithLp.toLp 2 x) i
      rw [hT] at hi
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact (sub_eq_zero.mp hi).symm
  · rintro ⟨v, hv_ne, hv_eig⟩
    refine ⟨v.ofLp, ?_, ?_⟩
    · intro h0
      apply hv_ne
      ext i
      exact congrFun h0 i
    · funext i
      rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
        opMatrix_mulVec T v i, hv_eig]
      simp

/-- Continuity of `(s, z) ↦ charpoly(opMatrix (A + s • D)).eval z` on `ℝ × ℂ`. -/
private lemma continuous_eval_charpoly_line {ℓ : ℕ}
    (A D : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) :
    Continuous (fun p : ℝ × ℂ =>
      ((opMatrix (A + (p.1 : ℂ) • D)).charpoly).eval p.2) := by
  have hrepr : (fun p : ℝ × ℂ =>
      ((opMatrix (A + (p.1 : ℂ) • D)).charpoly).eval p.2) =
      fun p : ℝ × ℂ =>
        ∑ perm : Equiv.Perm (Fin ℓ), Equiv.Perm.sign perm •
          ∏ i : Fin ℓ,
            (p.2 * (if perm i = i then (1 : ℂ) else 0) -
              (A (PiLp.single 2 i 1) (perm i) + (p.1 : ℂ) * D (PiLp.single 2 i 1) (perm i))) := by
    ext p
    rw [Matrix.eval_charpoly, Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro perm _
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, opMatrix,
      add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hrepr]
  fun_prop

/-- Abstract homotopy principle for roots of a continuous family of nonzero complex polynomials:
if `P s` has no root on `K_rect \ U_rect` for `s ∈ [0, 1]`, has a root in `U_rect` at `s = 0`,
and has no root in `U_rect` at `s = 1`, contradiction. -/
private lemma no_root_homotopy_Icc
    {P : ℝ → Polynomial ℂ} {U_rect K_rect : Set ℂ}
    (hU_open : IsOpen U_rect) (hK_comp : IsCompact K_rect) (hUK : U_rect ⊆ K_rect)
    (hP_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, P s ≠ 0)
    (hcont_P : Continuous (fun p : ℝ × ℂ => (P p.1).eval p.2))
    (hno_bdry : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ K_rect, z ∉ U_rect → (P s).eval z ≠ 0)
    (h0_root : ∃ z ∈ U_rect, (P 0).eval z = 0)
    (h1_no_root : ∀ z ∈ U_rect, (P 1).eval z ≠ 0) : False := by
  let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | ∃ z ∈ U_rect, (P s).eval z = 0}
  have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, h0_root⟩
  have h1_not_mem : (1 : ℝ) ∉ S := by
    rintro ⟨_, z, hzU, hroot⟩
    exact h1_no_root z hzU hroot
  -- S is closed in ℝ
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro u_seq s hu_mem hs_tend
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto hs_tend (Eventually.of_forall (fun n => (hu_mem n).1))
    choose z_seq hzU hzero using fun n => (hu_mem n).2
    obtain ⟨z, hzK, φ_sub, hφ_mono, hz_tend⟩ :=
      hK_comp.tendsto_subseq (fun n => hUK (hzU n))
    have hs_sub : Tendsto (u_seq ∘ φ_sub) atTop (𝓝 s) :=
      hs_tend.comp hφ_mono.tendsto_atTop
    have hpair : Tendsto (fun n => (u_seq (φ_sub n), z_seq (φ_sub n))) atTop (𝓝 (s, z)) :=
      hs_sub.prodMk_nhds hz_tend
    have heval_tend : Tendsto (fun n => (P (u_seq (φ_sub n))).eval (z_seq (φ_sub n)))
        atTop (𝓝 ((P s).eval z)) := by
      have h1 := (hcont_P.tendsto (s, z)).comp hpair
      exact h1
    have heval_zero : (P s).eval z = 0 := by
      have hconst0 : (fun n => (P (u_seq (φ_sub n))).eval (z_seq (φ_sub n))) = fun _ => 0 := by
        ext n; exact hzero (φ_sub n)
      rw [hconst0] at heval_tend
      exact tendsto_nhds_unique heval_tend tendsto_const_nhds
    have hzU_lim : z ∈ U_rect := by
      by_contra hnot
      exact hno_bdry s hs_Icc z hzK hnot heval_zero
    exact ⟨hs_Icc, z, hzU_lim, heval_zero⟩
  -- S is relatively open in [0, 1]
  let S_sub : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' S
  have hS_sub_closed : IsClosed S_sub := hS_closed.preimage continuous_subtype_val
  have hS_sub_open : IsOpen S_sub := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    obtain ⟨_, z₀, hz₀U, hz₀_root⟩ := ht₀
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀U
    have hPt₀_ne : P t₀.1 ≠ 0 := hP_ne t₀.1 t₀.2
    let badRadii : Set ℝ := ((P t₀.1).roots.toFinset : Set ℂ).image (fun w => dist w z₀)
    have hbad_fin : badRadii.Finite :=
      ((P t₀.1).roots.toFinset.finite_toSet).image _
    have hIoo_inf : (Set.Ioo (0 : ℝ) (r₀ / 2)).Infinite :=
      Set.Ioo_infinite (half_pos hr₀_pos)
    obtain ⟨r_rad, hr_mem, hr_not_bad⟩ := (hIoo_inf.sdiff hbad_fin).nonempty
    have hr_pos : 0 < r_rad := hr_mem.1
    have hr_cb_sub : Metric.closedBall z₀ r_rad ⊆ U_rect := by
      intro w hw
      apply hr₀_ball
      have : dist w z₀ ≤ r_rad := Metric.mem_closedBall.mp hw
      rw [Metric.mem_ball]
      linarith [hr_mem.2]
    have hno_sph : ∀ w ∈ Metric.sphere z₀ r_rad, (P t₀.1).eval w ≠ 0 := by
      intro w hw h0
      apply hr_not_bad
      refine ⟨w, ?_, Metric.mem_sphere.mp hw⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPt₀_ne]
      exact h0
    have hsph_ne : (Metric.sphere z₀ r_rad).Nonempty := by
      refine ⟨z₀ + (r_rad : ℂ), ?_⟩
      rw [Metric.mem_sphere, dist_eq_norm]
      have : z₀ + (r_rad : ℂ) - z₀ = (r_rad : ℂ) := by ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    obtain ⟨w_min, hw_min_sph, hw_min⟩ :=
      (isCompact_sphere z₀ r_rad).exists_isMinOn hsph_ne
        (continuous_norm.comp (P t₀.1).continuous).continuousOn
    set m : ℝ := ‖(P t₀.1).eval w_min‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hno_sph w_min hw_min_sph)
    have hcomp_prod : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z₀ r_rad) :=
      isCompact_Icc.prod (isCompact_closedBall z₀ r_rad)
    have hunif : UniformContinuousOn (fun p : ℝ × ℂ => (P p.1).eval p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z₀ r_rad) :=
      hcomp_prod.uniformContinuousOn_of_continuous hcont_P.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif (m / 2) (half_pos hm_pos)
    refine ⟨δ, hδ_pos, fun t ht => ?_⟩
    have hclose : ∀ w ∈ Metric.closedBall z₀ r_rad,
        ‖(P t.1).eval w - (P t₀.1).eval w‖ < m / 2 := by
      intro w hw
      have hp1 : (t.1, w) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z₀ r_rad := ⟨t.2, hw⟩
      have hp2 : (t₀.1, w) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z₀ r_rad := ⟨t₀.2, hw⟩
      have hdist : dist (t.1, w) (t₀.1, w) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact Metric.mem_ball.mp ht
      simpa [dist_eq_norm] using hδ (t.1, w) hp1 (t₀.1, w) hp2 hdist
    have hstrict : ∀ w ∈ Metric.sphere z₀ r_rad, ‖(P t.1).eval z₀‖ < ‖(P t.1).eval w‖ := by
      intro w hw
      have h0lt : ‖(P t.1).eval z₀‖ < m / 2 := by
        have := hclose z₀ (Metric.mem_closedBall_self hr_pos.le)
        simpa [hz₀_root] using this
      have hw_ge : m ≤ ‖(P t₀.1).eval w‖ := hw_min hw
      have hw_close : ‖(P t.1).eval w - (P t₀.1).eval w‖ < m / 2 :=
        hclose w (Metric.sphere_subset_closedBall hw)
      have htri : ‖(P t₀.1).eval w‖ ≤ ‖(P t.1).eval w‖ + ‖(P t.1).eval w - (P t₀.1).eval w‖ := by
        have : (P t₀.1).eval w = (P t.1).eval w - ((P t.1).eval w - (P t₀.1).eval w) := by ring
        conv_lhs => rw [this]
        exact norm_sub_le _ _
      linarith
    obtain ⟨z₁, hz₁_ball, hz₁_root⟩ := exists_root_of_norm_lt_on_sphere hr_pos hstrict
    exact ⟨t.2, z₁, hr_cb_sub (Metric.ball_subset_closedBall hz₁_ball), hz₁_root⟩
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
  rcases isClopen_iff.mp ⟨hS_sub_closed, hS_sub_open⟩ with hemp | huniv
  · have hmem : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ S_sub := h0_mem
    rw [hemp] at hmem
    exact hmem
  · have hmem : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ S_sub := by
      rw [huniv]; trivial
    exact h1_not_mem hmem

/-- Core spectral density argument via connectedness of `[0, 1]` and the maximum modulus principle:
if `B` has orthonormal eigenbasis `e` with eigenvalues `lam i ∈ [0, 1]` and maximum eigenvalue
`lam i₀ = ‖B‖`, `W` is nilpotent, `‖B‖ ≤ 1`, and `‖W - B‖ < η < 1/4`, then every `x ∈ (0, ‖B‖)`
lies within `η` of some eigenvalue `lam i`. -/
private lemma exists_eigenvalue_close_of_perturbation {ℓ : ℕ}
    {W B : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)}
    {e : OrthonormalBasis (Fin ℓ) ℂ (EuclideanSpace ℂ (Fin ℓ))}
    {lam : Fin ℓ → ℝ} {i₀ : Fin ℓ} {η x : ℝ}
    (hη0 : 0 < η) (hη4 : η < 1 / 4)
    (hW_nilp : ∃ m : ℕ, W ^ m = 0)
    (hB_norm : ‖B‖ ≤ 1) (hWB : ‖W - B‖ < η)
    (he_eig : ∀ i : Fin ℓ, B (e i) = (lam i : ℂ) • e i)
    (hB_repr : ∀ (v : EuclideanSpace ℂ (Fin ℓ)) (i : Fin ℓ),
      e.repr (B v) i = (lam i : ℂ) * e.repr v i)
    (hlam_i₀ : lam i₀ = ‖B‖)
    (hx0 : 0 < x) (hxB : x < ‖B‖) :
    ∃ i : Fin ℓ, |x - lam i| ≤ η := by
  by_contra hfar
  push Not at hfar
  let M : ℝ → EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ) :=
    fun s => B + (s : ℂ) • (W - B)
  let P : ℝ → Polynomial ℂ := fun s => (opMatrix (M s)).charpoly
  let U_rect : Set ℂ := {z : ℂ | x < z.re ∧ z.re < 2 ∧ -2 < z.im ∧ z.im < 2}
  let K_rect : Set ℂ := {z : ℂ | x ≤ z.re ∧ z.re ≤ 2 ∧ -2 ≤ z.im ∧ z.im ≤ 2}
  have hU_open : IsOpen U_rect := by
    have h1 : IsOpen {z : ℂ | x < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < 2} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | -2 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h4 : IsOpen {z : ℂ | z.im < 2} := isOpen_lt Complex.continuous_im continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hK_closed : IsClosed K_rect := by
    have h1 : IsClosed {z : ℂ | x ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.re ≤ 2} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {z : ℂ | -2 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have h4 : IsClosed {z : ℂ | z.im ≤ 2} := isClosed_le Complex.continuous_im continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hK_comp : IsCompact K_rect := by
    apply (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset hK_closed
    intro z hz
    rw [mem_closedBall_zero_iff]
    have hre : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith [hz.1], hz.2.1⟩
    have him : |z.im| ≤ 2 := abs_le.mpr ⟨hz.2.2.1, hz.2.2.2⟩
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ 2 + 2 := add_le_add hre him
      _ = 4 := by norm_num
  have hUK : U_rect ⊆ K_rect := fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  -- No root of P s on K_rect \ U_rect for s ∈ [0, 1]
  have hno_bdry : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ K_rect, z ∉ U_rect → (P s).eval z ≠ 0 := by
    intro s hs z hzK hznotU hroot
    obtain ⟨v, hv_ne, hMsv⟩ := (eval_opMatrix_charpoly_eq_zero_iff (M s) z).mp hroot
    have hMs_norm : ‖M s‖ < 2 := by
      calc ‖M s‖ = ‖B + (s : ℂ) • (W - B)‖ := rfl
        _ ≤ ‖B‖ + ‖(s : ℂ) • (W - B)‖ := norm_add_le _ _
        _ = ‖B‖ + s * ‖W - B‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        _ ≤ 1 + 1 * η := by
            have : s * ‖W - B‖ ≤ 1 * η := mul_le_mul hs.2 hWB.le (norm_nonneg _) zero_le_one
            linarith
        _ < 2 := by linarith
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    by_cases hre_x : z.re = x
    · have hgap : ∀ i : Fin ℓ, η < ‖z - (lam i : ℂ)‖ := by
        intro i
        have h1 : |z.re - lam i| ≤ ‖z - (lam i : ℂ)‖ := by
          have := Complex.abs_re_le_norm (z - (lam i : ℂ))
          simpa using this
        rw [hre_x] at h1
        exact (hfar i).trans_le h1
      have hBv_lower : η * ‖v‖ < ‖z • v - B v‖ := by
        have hsq_lt : (η * ‖v‖) ^ 2 < ‖z • v - B v‖ ^ 2 := by
          have hnv : ‖v‖ ^ 2 = ∑ i : Fin ℓ, ‖e.repr v i‖ ^ 2 := by
            rw [← e.repr.norm_map v, EuclideanSpace.norm_sq_eq]
          have hndiff : ‖z • v - B v‖ ^ 2 =
              ∑ i : Fin ℓ, ‖z - (lam i : ℂ)‖ ^ 2 * ‖e.repr v i‖ ^ 2 := by
            rw [← e.repr.norm_map (z • v - B v), EuclideanSpace.norm_sq_eq]
            apply Finset.sum_congr rfl
            intro i _
            rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hB_repr v i,
              ← sub_mul, norm_mul, mul_pow]
          rw [mul_pow, hnv, Finset.mul_sum, hndiff]
          apply Finset.sum_lt_sum
          · intro i _
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hη0.le (hgap i).le 2) (sq_nonneg _)
          · have hex : ∃ i : Fin ℓ, 0 < ‖e.repr v i‖ ^ 2 := by
              by_contra hall
              push Not at hall
              have hzero : ‖v‖ ^ 2 = 0 := by
                rw [hnv]
                apply Finset.sum_eq_zero
                intro i _
                exact le_antisymm (hall i) (sq_nonneg _)
              nlinarith [sq_pos_of_pos hv_pos]
            obtain ⟨i, hi⟩ := hex
            refine ⟨i, Finset.mem_univ i, ?_⟩
            have hlt_sq : η ^ 2 < ‖z - (lam i : ℂ)‖ ^ 2 := by
              nlinarith [hη0, hgap i]
            exact mul_lt_mul_of_pos_right hlt_sq hi
        nlinarith [norm_nonneg (z • v - B v), mul_pos hη0 hv_pos]
      have heq_pert : z • v - B v = (s : ℂ) • (W - B) v := by
        have : B v + (s : ℂ) • (W - B) v = z • v := by simpa [M] using hMsv
        exact (eq_sub_of_add_eq' this).symm
      have hpert_le : ‖(s : ℂ) • (W - B) v‖ ≤ η * ‖v‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        calc s * ‖(W - B) v‖ ≤ 1 * (‖W - B‖ * ‖v‖) :=
              mul_le_mul hs.2 (le_opNorm (W - B) v) (norm_nonneg _) zero_le_one
          _ ≤ 1 * (η * ‖v‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWB.le (norm_nonneg v)) zero_le_one
          _ = η * ‖v‖ := one_mul _
      rw [heq_pert] at hBv_lower
      linarith
    · have hz_ge : 2 ≤ ‖z‖ := by
        have hcases : z.re = 2 ∨ z.im = -2 ∨ z.im = 2 := by
          by_contra hnone
          push Not at hnone
          apply hznotU
          exact ⟨lt_of_le_of_ne hzK.1 (Ne.symm hre_x),
            lt_of_le_of_ne hzK.2.1 hnone.1,
            lt_of_le_of_ne hzK.2.2.1 (Ne.symm hnone.2.1),
            lt_of_le_of_ne hzK.2.2.2 hnone.2.2⟩
        rcases hcases with h1 | h2 | h3
        · have := Complex.abs_re_le_norm z
          rw [h1] at this; norm_num at this; exact this
        · have := Complex.abs_im_le_norm z
          rw [h2] at this; norm_num at this; exact this
        · have := Complex.abs_im_le_norm z
          rw [h3] at this; norm_num at this; exact this
      have h1 : ‖z • v‖ = ‖M s v‖ := by rw [hMsv]
      rw [norm_smul] at h1
      have h2 : ‖M s v‖ ≤ ‖M s‖ * ‖v‖ := le_opNorm (M s) v
      nlinarith
  -- Apply homotopy principle to P s = (opMatrix (B + s • (W - B))).charpoly
  apply no_root_homotopy_Icc (P := P) hU_open hK_comp hUK
    (fun s _ => (Matrix.charpoly_monic _).ne_zero)
    (continuous_eval_charpoly_line B (W - B))
    hno_bdry
  · refine ⟨(lam i₀ : ℂ), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Complex.ofReal_re]; linarith
      · simp only [Complex.ofReal_re]; linarith [hB_norm, hlam_i₀]
      · simp
      · simp
    · have hM0 : M 0 = B := by ext v i; simp [M]
      dsimp only [P]
      rw [hM0, eval_opMatrix_charpoly_eq_zero_iff]
      have he_ne : e i₀ ≠ 0 := by
        intro h0
        have := e.orthonormal.1 i₀
        rw [h0, norm_zero] at this
        norm_num at this
      exact ⟨e i₀, he_ne, he_eig i₀⟩
  · intro z hzU hroot
    have hM1 : M 1 = W := by ext v i; simp [M]
    dsimp only [P] at hroot
    rw [hM1, eval_opMatrix_charpoly_eq_zero_iff] at hroot
    obtain ⟨v, hv_ne, hWv⟩ := hroot
    obtain ⟨m, hm⟩ := hW_nilp
    have hpow : ∀ k : ℕ, (W ^ k) v = z ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ n ih =>
        have hstep : (W ^ (n + 1)) v = W ((W ^ n) v) := by rw [pow_succ']; rfl
        rw [hstep, ih, map_smul, hWv, smul_smul, pow_succ]
    have hzm : z ^ m • v = 0 := by
      rw [← hpow m, hm]; simp
    have hz0 : z = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hzm).resolve_right hv_ne)
    have hre : x < z.re := hzU.1
    rw [hz0, Complex.zero_re] at hre
    linarith

/-- Spectral density of the positive Toeplitz compression `B`:
for every `η ∈ (0, 1/4)`, there exist `ℓ ≥ 1`, a strict nilpotent contraction `W`,
a positive self-adjoint contraction `B` with `‖W - B‖ < η`, and an orthonormal eigenbasis `e`
of `B` with eigenvalues `lam i ∈ [0, 1]` that are `2η`-dense in `[0, 1]`. -/
theorem spectral_density_positive_toeplitz {η : ℝ} (hη0 : 0 < η) (hη4 : η < 1 / 4) :
    ∃ (ℓ : ℕ) (_ : 1 ≤ ℓ)
      (W B : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ))
      (e : OrthonormalBasis (Fin ℓ) ℂ (EuclideanSpace ℂ (Fin ℓ)))
      (lam : Fin ℓ → ℝ),
      ‖W‖ < 1 ∧
      (∃ m : ℕ, W ^ m = 0) ∧
      ‖B‖ ≤ 1 ∧
      ‖W - B‖ < η ∧
      (∀ i : Fin ℓ, B (e i) = (lam i : ℂ) • e i) ∧
      (∀ (v : EuclideanSpace ℂ (Fin ℓ)) (i : Fin ℓ),
        e.repr (B v) i = (lam i : ℂ) * e.repr v i) ∧
      (∀ i : Fin ℓ, lam i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin ℓ, |x - lam i| ≤ 2 * η) := by
  -- 1. Choose α ∈ (0, 1) with stripThickness α < η, and build W, u via auxBlock_exists
  have hev1 : ∀ᶠ α in 𝓝[>] (0 : ℝ), stripThickness α < η :=
    (tendsto_order.mp tendsto_stripThickness_zero).2 η hη0
  have hev2 : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨α, hα_lt, hα_mem⟩ := (hev1.and hev2).exists
  obtain ⟨r, hr, ℓ, hℓ, W, u, hW_toep, hW_lt, hW_cyc, hu_norm, hu_est, _, _⟩ :=
    auxBlock_exists hα_mem (half_pos hη0)
  have hℓpos : 0 < ℓ := by omega
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓpos⟩⟩
  -- 2. Define the positive Toeplitz compression B
  let φ : ℝ → ℂ := fun θ => (r : ℂ) * fAlpha α (Complex.exp (Complex.I * (θ : ℂ)))
  have hφ_cont : Continuous φ := continuous_r_fAlpha_circle hα_mem r
  let g : ℝ → ℂ := fun θ => (projIcc (φ θ) : ℂ)
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp (continuous_projIcc.comp hφ_cont)
  let B : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ) := toeplitzOp ℓ g hg_cont
  have hB_sa : IsSelfAdjoint B := by
    apply toeplitzOp_isSelfAdjoint_of_real
    intro θ _
    simp [g]
  have hB_pos : ∀ v : EuclideanSpace ℂ (Fin ℓ), 0 ≤ (inner ℂ v (B v)).re := by
    apply toeplitzOp_nonneg_of_nonneg
    · intro θ _; simp [g]
    · intro θ _; simpa [g] using (projIcc_mem (φ θ)).1
  have hB_norm : ‖B‖ ≤ 1 := by
    apply norm_toeplitzOp_le _ _ _ zero_le_one
    intro θ _
    dsimp only [g]
    have hm := projIcc_mem (φ θ)
    rw [Complex.norm_real, Real.norm_of_nonneg hm.1]
    exact hm.2
  have hWB : ‖W - B‖ < η := by
    have hle : ‖W - B‖ ≤ stripThickness α := by
      rw [hW_toep]
      dsimp only [B]
      rw [← toeplitzOp_sub]
      apply norm_toeplitzOp_le _ _ _ (stripThickness_pos hα_mem).le
      intro θ _
      have hz : ‖Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      exact dist_r_fAlpha_projIcc_le hα_mem ⟨hr.1.le, hr.2.le⟩ hz
    exact hle.trans_lt hα_lt
  have hBu_diff : ‖((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - B) u‖ < 2 * η := by
    have hsplit : ((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - B) u =
        ((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - W) u + (W - B) u := by
      simp [sub_apply]
    rw [hsplit]
    have htri := norm_add_le
      (((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - W) u) ((W - B) u)
    have h2 : ‖(W - B) u‖ ≤ ‖W - B‖ * ‖u‖ := le_opNorm (W - B) u
    rw [hu_norm, mul_one] at h2
    linarith
  have hB_gt : 1 - 2 * η < ‖B‖ := by
    have htri : ‖u‖ ≤ ‖((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - B) u‖ + ‖B u‖ := by
      have : u = ((1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) - B) u + B u := by
        simp [sub_apply]
      conv_lhs => rw [this]
      exact norm_add_le _ _
    have hBu : ‖B u‖ ≤ ‖B‖ * ‖u‖ := le_opNorm B u
    rw [hu_norm] at htri hBu
    rw [mul_one] at hBu
    linarith
  -- 3. Spectral decomposition of B via eigenvectorBasis
  have hB_symm : B.toLinearMap.IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp hB_sa
  have hfinrank : Module.finrank ℂ (EuclideanSpace ℂ (Fin ℓ)) = ℓ := finrank_euclideanSpace_fin
  let e : OrthonormalBasis (Fin ℓ) ℂ (EuclideanSpace ℂ (Fin ℓ)) :=
    hB_symm.eigenvectorBasis hfinrank
  let lam : Fin ℓ → ℝ := hB_symm.eigenvalues hfinrank
  have he_eig : ∀ i : Fin ℓ, B (e i) = (lam i : ℂ) • e i :=
    fun i => hB_symm.apply_eigenvectorBasis hfinrank i
  have hlam_mem : ∀ i : Fin ℓ, lam i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have hnorm_ei : ‖e i‖ = 1 := e.orthonormal.1 i
    constructor
    · have hp := hB_pos (e i)
      rw [he_eig i, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm_ei] at hp
      simpa using hp
    · have h1 : ‖B (e i)‖ ≤ ‖B‖ * ‖e i‖ := le_opNorm B (e i)
      rw [he_eig i, norm_smul, Complex.norm_real, hnorm_ei, mul_one] at h1
      have h2 : lam i ≤ |lam i| := le_abs_self (lam i)
      rw [Real.norm_eq_abs] at h1
      linarith
  have hB_repr : ∀ (v : EuclideanSpace ℂ (Fin ℓ)) (i : Fin ℓ),
      e.repr (B v) i = (lam i : ℂ) * e.repr v i := by
    intro v i
    have h1 : e.repr (B v) i = inner ℂ (e i) (B v) := e.repr_apply_apply (B v) i
    rw [h1]
    have hsym : inner ℂ (e i) (B v) = inner ℂ (B (e i)) v := (hB_symm (e i) v).symm
    rw [hsym, he_eig i, inner_smul_left, Complex.conj_ofReal, ← e.repr_apply_apply v i]
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ lam Finset.univ_nonempty
  have hlam_i₀ : lam i₀ = ‖B‖ := by
    apply le_antisymm
    · have h1 : ‖B (e i₀)‖ ≤ ‖B‖ * ‖e i₀‖ := le_opNorm B (e i₀)
      rw [he_eig i₀, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hlam_mem i₀).1,
        e.orthonormal.1 i₀, mul_one, mul_one] at h1
      exact h1
    · apply ContinuousLinearMap.opNorm_le_bound _ (hlam_mem i₀).1
      intro v
      have hsq : ‖B v‖ ^ 2 ≤ (lam i₀ * ‖v‖) ^ 2 := by
        have hnv : ‖v‖ ^ 2 = ∑ i : Fin ℓ, ‖e.repr v i‖ ^ 2 := by
          rw [← e.repr.norm_map v, EuclideanSpace.norm_sq_eq]
        have hnBv : ‖B v‖ ^ 2 = ∑ i : Fin ℓ, ‖e.repr (B v) i‖ ^ 2 := by
          rw [← e.repr.norm_map (B v), EuclideanSpace.norm_sq_eq]
        rw [hnBv, mul_pow, hnv, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [hB_repr v i, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (hlam_mem i).1]
        have hli : lam i ^ 2 ≤ lam i₀ ^ 2 :=
          pow_le_pow_left₀ (hlam_mem i).1 (hi₀_max i (Finset.mem_univ i)) 2
        exact mul_le_mul_of_nonneg_right hli (sq_nonneg _)
      have hnn : 0 ≤ lam i₀ * ‖v‖ := mul_nonneg (hlam_mem i₀).1 (norm_nonneg v)
      nlinarith [norm_nonneg (B v)]
  -- 4. Apply core spectral density and extend to [0, 1]
  refine ⟨ℓ, hℓ, W, B, e, lam, hW_lt, hW_cyc.1, hB_norm, hWB, he_eig, hB_repr, hlam_mem, ?_⟩
  intro x hx
  have hη_lt_B : η < ‖B‖ := by linarith
  by_cases hx1 : x ≤ η
  · obtain ⟨i, hi⟩ := exists_eigenvalue_close_of_perturbation hη0 hη4 hW_cyc.1 hB_norm hWB
      he_eig hB_repr hlam_i₀ hη0 hη_lt_B
    refine ⟨i, ?_⟩
    have hdiff : |x - η| ≤ η := abs_le.mpr ⟨by linarith [hx.1], by linarith⟩
    calc |x - lam i| = |(x - η) + (η - lam i)| := by ring_nf
      _ ≤ |x - η| + |η - lam i| := abs_add_le _ _
      _ ≤ η + η := add_le_add hdiff hi
      _ = 2 * η := by ring
  · by_cases hx2 : x < ‖B‖
    · obtain ⟨i, hi⟩ := exists_eigenvalue_close_of_perturbation hη0 hη4 hW_cyc.1 hB_norm hWB
        he_eig hB_repr hlam_i₀ (by linarith) hx2
      exact ⟨i, by linarith⟩
    · refine ⟨i₀, ?_⟩
      rw [hlam_i₀, abs_of_nonneg (by linarith)]
      linarith [hx.2]

/-! ### Section 4: Path in the `δ`-neighborhood of `L` and complex polynomial approximation -/

/-- The open `δ`-neighborhood of a connected set `L ⊆ ℂ` is open and connected (hence path-connected). -/
private lemma isPathConnected_thickening {L : Set ℂ} (hLconn : IsConnected L)
    {δ : ℝ} (hδ : 0 < δ) :
    IsPathConnected {z : ℂ | ∃ w ∈ L, ‖z - w‖ < δ} := by
  let U : Set ℂ := {z : ℂ | ∃ w ∈ L, ‖z - w‖ < δ}
  have hU_eq : U = ⋃ w ∈ L, Metric.ball w δ := by
    ext z
    simp [U, Metric.mem_ball, dist_eq_norm]
  have hU_open : IsOpen U := by
    rw [hU_eq]
    exact isOpen_biUnion (fun _ _ => isOpen_ball)
  have hLU : L ⊆ U := fun w hw => ⟨w, hw, by simpa using hδ⟩
  have hU_ne : U.Nonempty := hLconn.nonempty.mono hLU
  have hU_preconn : IsPreconnected U := by
    intro A B hA hB hsub hUA hUB
    by_cases hLA : (L ∩ A).Nonempty
    · by_cases hLB : (L ∩ B).Nonempty
      · obtain ⟨w, hwL, hwA, hwB⟩ := hLconn.isPreconnected A B hA hB (hLU.trans hsub) hLA hLB
        exact ⟨w, hLU hwL, hwA, hwB⟩
      · obtain ⟨z₂, hz₂U, hz₂B⟩ := hUB
        obtain ⟨w₂, hw₂L, hw₂_dist⟩ := hz₂U
        have hball_sub : Metric.ball w₂ δ ⊆ U := fun z hz =>
          ⟨w₂, hw₂L, by simpa [Metric.mem_ball, dist_eq_norm] using hz⟩
        have hw₂A : w₂ ∈ A := by
          rcases hsub (hLU hw₂L) with h | h
          · exact h
          · exact absurd ⟨w₂, hw₂L, h⟩ hLB
        have hmeetA : (Metric.ball w₂ δ ∩ A).Nonempty :=
          ⟨w₂, Metric.mem_ball_self hδ, hw₂A⟩
        have hmeetB : (Metric.ball w₂ δ ∩ B).Nonempty :=
          ⟨z₂, by simpa [Metric.mem_ball, dist_eq_norm] using hw₂_dist, hz₂B⟩
        obtain ⟨z, hz_ball, hzAB⟩ :=
          (convex_ball w₂ δ).isPreconnected A B hA hB (hball_sub.trans hsub) hmeetA hmeetB
        exact ⟨z, hball_sub hz_ball, hzAB⟩
    · obtain ⟨z₁, hz₁U, hz₁A⟩ := hUA
      obtain ⟨w₁, hw₁L, hw₁_dist⟩ := hz₁U
      have hball_sub : Metric.ball w₁ δ ⊆ U := fun z hz =>
        ⟨w₁, hw₁L, by simpa [Metric.mem_ball, dist_eq_norm] using hz⟩
      have hw₁B : w₁ ∈ B := by
        rcases hsub (hLU hw₁L) with h | h
        · exact absurd ⟨w₁, hw₁L, h⟩ hLA
        · exact h
      have hmeetA : (Metric.ball w₁ δ ∩ A).Nonempty :=
        ⟨z₁, by simpa [Metric.mem_ball, dist_eq_norm] using hw₁_dist, hz₁A⟩
      have hmeetB : (Metric.ball w₁ δ ∩ B).Nonempty :=
        ⟨w₁, Metric.mem_ball_self hδ, hw₁B⟩
      obtain ⟨z, hz_ball, hzAB⟩ :=
        (convex_ball w₁ δ).isPreconnected A B hA hB (hball_sub.trans hsub) hmeetA hmeetB
      exact ⟨z, hball_sub hz_ball, hzAB⟩
  exact hU_open.isConnected_iff_isPathConnected.mp ⟨hU_ne, hU_preconn⟩

/-- Given a path-connected set `U ⊆ ℂ` with `0 ∈ U` and points `ν : Fin q → ℂ` in `U`,
there is a continuous path `γ` on `[0, 1]` inside `U` starting at `0` that visits every `ν j`. -/
private lemma exists_path_visiting {U : Set ℂ} (hUpc : IsPathConnected U) (h0U : (0 : ℂ) ∈ U)
    {q : ℕ} (ν : Fin q → ℂ) (hν : ∀ j, ν j ∈ U) :
    ∃ (endpt : ℂ) (_ : endpt ∈ U) (γ : Path (0 : ℂ) endpt),
      (∀ t : unitInterval, γ t ∈ U) ∧ ∀ j : Fin q, ∃ t : unitInterval, γ t = ν j := by
  induction q with
  | zero =>
    exact ⟨0, h0U, Path.refl 0, fun _ => h0U, fun j => Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨endpt, hendpt, γ₁, hγ₁U, hγ₁_vis⟩ :=
      ih (fun j : Fin k => ν j.castSucc) (fun j => hν j.castSucc)
    obtain ⟨γ₂, hγ₂U⟩ := hUpc.joinedIn endpt hendpt (ν (Fin.last k)) (hν (Fin.last k))
    refine ⟨ν (Fin.last k), hν (Fin.last k), γ₁.trans γ₂, ?_, ?_⟩
    · intro t
      rw [Path.trans_apply]
      split_ifs with h
      · exact hγ₁U _
      · exact hγ₂U _
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · exact ⟨1, (γ₁.trans γ₂).target⟩
      · intro i
        obtain ⟨t, ht⟩ := hγ₁_vis i
        let t' : unitInterval := ⟨(t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩
        refine ⟨t', ?_⟩
        rw [Path.trans_apply]
        have hhalf : (t' : ℝ) ≤ 1 / 2 := by
          change (t : ℝ) / 2 ≤ 1 / 2
          linarith [t.2.2]
        rw [dite_eq_left hhalf]
        have hsub : (⟨2 * (t' : ℝ), by
            constructor
            · change 0 ≤ 2 * ((t : ℝ) / 2); linarith [t.2.1]
            · change 2 * ((t : ℝ) / 2) ≤ 1; linarith [t.2.2]⟩ : unitInterval) = t := by
          apply Subtype.ext
          change 2 * ((t : ℝ) / 2) = (t : ℝ)
          ring
        rw [hsub, ht]

/-- Complex polynomial approximation on `[0, 1]` preserving the value `0` at `0`. -/
private lemma exists_poly_approx_zero (γ : C(unitInterval, ℂ)) (hγ0 : γ 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Polynomial ℂ,
      p.eval 0 = 0 ∧
      ∀ t : unitInterval, ‖p.eval ((t : ℝ) : ℂ) - γ t‖ < δ := by
  have htend := bernsteinApproximation_uniform γ
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨n, hn⟩ := htend (δ / 2) (half_pos hδ)
  have hdist : dist (bernsteinApproximation n γ) γ < δ / 2 := hn n le_rfl
  let p₀ : Polynomial ℂ :=
    ∑ k : Fin (n + 1),
      Polynomial.C (γ (bernstein.z k)) *
        (bernsteinPolynomial ℝ n k).map (algebraMap ℝ ℂ)
  have hp₀_eval : ∀ t : unitInterval, p₀.eval ((t : ℝ) : ℂ) = bernsteinApproximation n γ t := by
    intro t
    dsimp only [p₀, bernsteinApproximation]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, ContinuousMap.coe_sum, Finset.sum_apply,
      Polynomial.eval_mul, Polynomial.eval_C]
    apply Finset.sum_congr rfl
    intro k _
    have heval_map :
        Polynomial.eval ((t : ℝ) : ℂ) ((bernsteinPolynomial ℝ n k).map (algebraMap ℝ ℂ)) =
        ((Polynomial.eval (t : ℝ) (bernsteinPolynomial ℝ n k) : ℝ) : ℂ) := by
      rw [Polynomial.eval_map]
      simpa using (Polynomial.hom_eval₂ (bernsteinPolynomial ℝ n k) (RingHom.id ℝ)
        (algebraMap ℝ ℂ) (t : ℝ)).symm
    rw [heval_map]
    change γ (bernstein.z k) *
        ((Polynomial.eval (t : ℝ) (bernsteinPolynomial ℝ n k) : ℝ) : ℂ) =
      (bernstein n k t) • γ (bernstein.z k)
    have hbern : bernstein n k t = Polynomial.eval (t : ℝ) (bernsteinPolynomial ℝ n k) := rfl
    rw [hbern, Complex.real_smul, mul_comm]
  have hp₀_close : ∀ t : unitInterval, ‖p₀.eval ((t : ℝ) : ℂ) - γ t‖ < δ / 2 := by
    intro t
    rw [hp₀_eval t]
    have hle : dist (bernsteinApproximation n γ t) (γ t) ≤ dist (bernsteinApproximation n γ) γ :=
      ContinuousMap.dist_apply_le_dist t
    rw [dist_eq_norm] at hle
    exact hle.trans_lt hdist
  let p : Polynomial ℂ := p₀ - Polynomial.C (p₀.eval 0)
  refine ⟨p, ?_, ?_⟩
  · simp [p]
  · intro t
    have h0 : ‖p₀.eval 0‖ < δ / 2 := by
      have hspec := hp₀_close 0
      simpa [hγ0] using hspec
    have hrew : p.eval ((t : ℝ) : ℂ) - γ t = (p₀.eval ((t : ℝ) : ℂ) - γ t) - p₀.eval 0 := by
      simp [p]; ring
    rw [hrew]
    calc ‖(p₀.eval ((t : ℝ) : ℂ) - γ t) - p₀.eval 0‖
        ≤ ‖p₀.eval ((t : ℝ) : ℂ) - γ t‖ + ‖p₀.eval 0‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hp₀_close t) h0
      _ = δ := add_halves δ

/-! ### Section 5: Eigenbasis conjugation, block-diagonal repetition, and Lemma 3.3 -/

/-- Conjugate an operator by a linear isometry equivalence `U`. -/
private def conjByIso {ℓ : ℕ}
    (U : EuclideanSpace ℂ (Fin ℓ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin ℓ))
    (T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) :
    EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ) :=
  U.toContinuousLinearMap.comp (T.comp U.symm.toContinuousLinearMap)

private lemma conjByIso_apply {ℓ : ℕ}
    (U : EuclideanSpace ℂ (Fin ℓ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin ℓ))
    (T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ))
    (v : EuclideanSpace ℂ (Fin ℓ)) :
    conjByIso U T v = U (T (U.symm v)) := rfl

private lemma conjByIso_sub {ℓ : ℕ}
    (U : EuclideanSpace ℂ (Fin ℓ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin ℓ))
    (T₁ T₂ : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) :
    conjByIso U (T₁ - T₂) = conjByIso U T₁ - conjByIso U T₂ := by
  ext v i
  simp [conjByIso_apply, map_sub]

private lemma conjByIso_add {ℓ : ℕ}
    (U : EuclideanSpace ℂ (Fin ℓ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin ℓ))
    (T₁ T₂ : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) :
    conjByIso U (T₁ + T₂) = conjByIso U T₁ + conjByIso U T₂ := by
  ext v i
  simp [conjByIso_apply, map_add]

private lemma conjByIso_smul {ℓ : ℕ}
    (U : EuclideanSpace ℂ (Fin ℓ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin ℓ))
    (c : ℂ) (T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) :
    conjByIso U (c • T) = c • conjByIso U T := by
  ext v i
  simp [conjByIso_apply, map_smul]

private lemma conjByIso_mul {ℓ : ℕ}
    (U : EuclideanSpace ℂ (Fin ℓ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin ℓ))
    (T₁ T₂ : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) :
    conjByIso U (T₁ * T₂) = conjByIso U T₁ * conjByIso U T₂ := by
  ext v i
  change (U (T₁ (T₂ (U.symm v)))) i = (U (T₁ (U.symm (U (T₂ (U.symm v)))))) i
  simp

private lemma conjByIso_one {ℓ : ℕ}
    (U : EuclideanSpace ℂ (Fin ℓ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin ℓ)) :
    conjByIso U 1 = 1 := by
  ext v i
  simp [conjByIso_apply]

private lemma conjByIso_zero {ℓ : ℕ}
    (U : EuclideanSpace ℂ (Fin ℓ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin ℓ)) :
    conjByIso U 0 = 0 := by
  ext v i
  simp [conjByIso_apply]

private lemma conjByIso_pow {ℓ : ℕ}
    (U : EuclideanSpace ℂ (Fin ℓ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin ℓ))
    (T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) (k : ℕ) :
    conjByIso U (T ^ k) = conjByIso U T ^ k := by
  induction k with
  | zero => exact conjByIso_one U
  | succ m ih => rw [pow_succ, conjByIso_mul, ih, pow_succ]

private lemma conjByIso_aeval {ℓ : ℕ}
    (U : EuclideanSpace ℂ (Fin ℓ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin ℓ))
    (T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) (p : Polynomial ℂ) :
    Polynomial.aeval (conjByIso U T) p = conjByIso U (Polynomial.aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, ihp, ihq, conjByIso_add]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, ← conjByIso_pow, ← conjByIso_smul]

private lemma norm_conjByIso_le {ℓ : ℕ}
    (U : EuclideanSpace ℂ (Fin ℓ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin ℓ))
    (T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) :
    ‖conjByIso U T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro v
  rw [conjByIso_apply, U.norm_map]
  calc ‖T (U.symm v)‖ ≤ ‖T‖ * ‖U.symm v‖ := le_opNorm T (U.symm v)
    _ = ‖T‖ * ‖v‖ := by rw [U.symm.norm_map]

/-- Explicit bijection `Fin (q * ℓ) ≃ Fin q × Fin ℓ` placing `(j, idx j)` at index `j.1`
for every `j : Fin q` (when `1 ≤ q` and `1 ≤ ℓ`). -/
private def markedEquiv {q ℓ : ℕ} (hq : 1 ≤ q) (hℓ : 1 ≤ ℓ) (idx : Fin q → Fin ℓ) :
    Fin (q * ℓ) ≃ Fin q × Fin ℓ :=
  let eCol : Fin (q * ℓ) ≃ Fin q × Fin ℓ :=
    { toFun := fun k =>
        (⟨k.1 % q, Nat.mod_lt _ (by omega)⟩,
         ⟨k.1 / q, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩)
      invFun := fun p =>
        ⟨q * p.2.1 + p.1.1, by
          have h1 : p.1.1 < q := p.1.2
          have h2 : p.2.1 + 1 ≤ ℓ := p.2.2
          nlinarith⟩
      left_inv := fun k => by
        apply Fin.ext
        dsimp only
        exact Nat.div_add_mod k.1 q
      right_inv := fun ⟨j, i⟩ => by
        apply Prod.ext
        · apply Fin.ext
          dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        · apply Fin.ext
          dsimp only
          rw [Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt j.2, add_zero] }
  let eSwap : Fin q × Fin ℓ ≃ Fin q × Fin ℓ :=
    { toFun := fun p => (p.1, Equiv.swap ⟨0, by omega⟩ (idx p.1) p.2)
      invFun := fun p => (p.1, Equiv.swap ⟨0, by omega⟩ (idx p.1) p.2)
      left_inv := fun ⟨j, i⟩ => by simp
      right_inv := fun ⟨j, i⟩ => by simp }
  eCol.trans eSwap

private lemma markedEquiv_apply_lt {q ℓ : ℕ} (hq : 1 ≤ q) (hℓ : 1 ≤ ℓ) (idx : Fin q → Fin ℓ)
    (j : Fin q) :
    markedEquiv hq hℓ idx ⟨j.1, by nlinarith [j.2]⟩ = (j, idx j) := by
  dsimp only [markedEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  have hmod : (⟨j.1 % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = j := by
    apply Fin.ext; exact Nat.mod_eq_of_lt j.2
  have hdiv : (⟨j.1 / q, Nat.div_lt_of_lt_mul (by nlinarith [j.2])⟩ : Fin ℓ) = ⟨0, by omega⟩ := by
    apply Fin.ext; exact Nat.div_eq_of_lt j.2
  rw [hmod, hdiv]
  simp

/-- Extract the `j`-th copy of `ℂ^ℓ` from `ℂ^(q * ℓ)` via `σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ`. -/
private def sliceVec {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ)
    (v : EuclideanSpace ℂ (Fin (q * ℓ))) (j : Fin q) : EuclideanSpace ℂ (Fin ℓ) :=
  WithLp.toLp 2 (fun i : Fin ℓ => v (σ.symm (j, i)))

@[simp] private lemma sliceVec_apply {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ)
    (v : EuclideanSpace ℂ (Fin (q * ℓ))) (j : Fin q) (i : Fin ℓ) :
    sliceVec σ v j i = v (σ.symm (j, i)) := rfl

private lemma sliceVec_add {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ)
    (v w : EuclideanSpace ℂ (Fin (q * ℓ))) (j : Fin q) :
    sliceVec σ (v + w) j = sliceVec σ v j + sliceVec σ w j := by
  ext i; simp

private lemma sliceVec_smul {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ)
    (c : ℂ) (v : EuclideanSpace ℂ (Fin (q * ℓ))) (j : Fin q) :
    sliceVec σ (c • v) j = c • sliceVec σ v j := by
  ext i; simp

private lemma norm_sq_eq_sum_sliceVec {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ)
    (v : EuclideanSpace ℂ (Fin (q * ℓ))) :
    ‖v‖ ^ 2 = ∑ j : Fin q, ‖sliceVec σ v j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv σ (fun k => ‖v.ofLp k‖ ^ 2)
    (fun p => ‖(sliceVec σ v p.1).ofLp p.2‖ ^ 2)
    (fun k => by simp [sliceVec_apply])

/-- Block-diagonal repetition of `T` on `q` copies of `ℂ^ℓ`, reindexed by `σ`. -/
private def repeatOp {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ)
    (T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) :
    EuclideanSpace ℂ (Fin (q * ℓ)) →L[ℂ] EuclideanSpace ℂ (Fin (q * ℓ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun k : Fin (q * ℓ) => T (sliceVec σ v (σ k).1) (σ k).2)
      map_add' := fun v w => by
        ext k
        simp [sliceVec_add, map_add]
      map_smul' := fun c v => by
        ext k
        simp [sliceVec_smul, map_smul] }

@[simp] private lemma repeatOp_apply {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ)
    (T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ))
    (v : EuclideanSpace ℂ (Fin (q * ℓ))) (k : Fin (q * ℓ)) :
    repeatOp σ T v k = T (sliceVec σ v (σ k).1) (σ k).2 := rfl

private lemma sliceVec_repeatOp {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ)
    (T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ))
    (v : EuclideanSpace ℂ (Fin (q * ℓ))) (j : Fin q) :
    sliceVec σ (repeatOp σ T v) j = T (sliceVec σ v j) := by
  ext i
  simp [sliceVec_apply, repeatOp_apply]

private lemma repeatOp_sub {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ)
    (T₁ T₂ : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) :
    repeatOp σ (T₁ - T₂) = repeatOp σ T₁ - repeatOp σ T₂ := by
  ext v k
  simp [repeatOp_apply]

private lemma repeatOp_mul {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ)
    (T₁ T₂ : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) :
    repeatOp σ (T₁ * T₂) = repeatOp σ T₁ * repeatOp σ T₂ := by
  ext v k
  change T₁ (T₂ (sliceVec σ v (σ k).1)) (σ k).2 =
    T₁ (sliceVec σ (repeatOp σ T₂ v) (σ k).1) (σ k).2
  rw [sliceVec_repeatOp]

private lemma repeatOp_one {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ) :
    repeatOp σ (1 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) = 1 := by
  ext v k
  simp [repeatOp_apply, sliceVec_apply]

private lemma repeatOp_zero {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ) :
    repeatOp σ (0 : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) = 0 := by
  ext v k
  simp [repeatOp_apply]

private lemma repeatOp_pow {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ)
    (T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) (m : ℕ) :
    repeatOp σ (T ^ m) = repeatOp σ T ^ m := by
  induction m with
  | zero => exact repeatOp_one σ
  | succ k ih => rw [pow_succ, repeatOp_mul, ih, pow_succ]

private lemma repeatOp_diagCLM {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ)
    (d : Fin ℓ → ℂ) :
    repeatOp σ (diagCLM d) = diagCLM (fun k => d (σ k).2) := by
  ext v k
  simp [repeatOp_apply, diagCLM_apply, sliceVec_apply]

private lemma norm_repeatOp_le {q ℓ : ℕ} (σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ)
    (T : EuclideanSpace ℂ (Fin ℓ) →L[ℂ] EuclideanSpace ℂ (Fin ℓ)) :
    ‖repeatOp σ T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro v
  have hsq : ‖repeatOp σ T v‖ ^ 2 ≤ (‖T‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_eq_sum_sliceVec σ (repeatOp σ T v), mul_pow, norm_sq_eq_sum_sliceVec σ v,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [sliceVec_repeatOp]
    have h1 : ‖T (sliceVec σ v j)‖ ≤ ‖T‖ * ‖sliceVec σ v j‖ := le_opNorm T _
    have h2 : ‖T (sliceVec σ v j)‖ ^ 2 ≤ (‖T‖ * ‖sliceVec σ v j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa [mul_pow] using h2
  have hnn : 0 ≤ ‖T‖ * ‖v‖ := mul_nonneg (norm_nonneg T) (norm_nonneg v)
  nlinarith [norm_nonneg (repeatOp σ T v)]

/-- If `W` is nilpotent and `p.eval 0 = 0`, then `Polynomial.aeval W p` is nilpotent. -/
private lemma nilpotent_aeval_of_eval_zero {A : Type*} [Ring A] [Algebra ℂ A]
    {W : A} {m : ℕ} (hm : W ^ m = 0) {p : Polynomial ℂ} (hp0 : p.eval 0 = 0) :
    (Polynomial.aeval W p) ^ m = 0 := by
  have hdvd : Polynomial.X ∣ p := by
    rw [← sub_zero Polynomial.X, ← map_zero Polynomial.C, Polynomial.dvd_iff_isRoot]
    exact hp0
  rcases hdvd with ⟨r, rfl⟩
  rw [map_mul, Polynomial.aeval_X]
  have hcomm : Commute W (Polynomial.aeval W r) := by
    have h := congrArg (Polynomial.aeval W) (mul_comm Polynomial.X r)
    simpa [Commute, SemiconjBy, map_mul] using h
  rw [hcomm.mul_pow, hm, zero_mul]

/-- **Lemma 3.3 (Nilpotent approximation with marked entries)**:
Given compact connected `L ⊆ ℂ` with `0 ∈ L`, a finite list `ν : Fin q → ℂ` of points in `L`,
and `ε > 0`, there exist `N ≥ q`, a diagonal normal operator `S` on `EuclideanSpace ℂ (Fin N)`
whose diagonal entries `d : Fin N → ℂ` all lie in `L` and satisfy `d ⟨j.1, by omega⟩ = ν j`
for every `j : Fin q`, and a nilpotent operator `V` on `EuclideanSpace ℂ (Fin N)` such that
`‖V - S‖ < ε`. -/
theorem lemma_nilpotent_approx_marked
    {L : Set ℂ} (_hLcomp : IsCompact L) (hLconn : IsConnected L) (h0L : (0 : ℂ) ∈ L)
    {q : ℕ} (ν : Fin q → ℂ) (hν : ∀ j, ν j ∈ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (hNq : q ≤ N) (_ : 1 ≤ N)
      (diagVals : Fin N → ℂ)
      (V : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)),
      (∀ i, diagVals i ∈ L) ∧
      (∀ j : Fin q, diagVals ⟨j.1, by omega⟩ = ν j) ∧
      (∃ m : ℕ, V ^ m = 0) ∧
      ‖V - diagCLM diagVals‖ < ε := by
  by_cases hq0 : q = 0
  · subst hq0
    refine ⟨1, by omega, le_rfl, fun _ => 0, 0, fun _ => h0L, fun j => Fin.elim0 j,
      ⟨1, pow_one 0⟩, ?_⟩
    rw [diagCLM_zero, sub_self, norm_zero]
    exact hε
  · have hq : 1 ≤ q := by omega
    -- 1. Open connected (ε / 8)-neighborhood U of L
    let U : Set ℂ := {z : ℂ | ∃ w ∈ L, ‖z - w‖ < ε / 8}
    have hUpc : IsPathConnected U := isPathConnected_thickening hLconn (by positivity)
    have h0U : (0 : ℂ) ∈ U := ⟨0, h0L, by simpa using (show 0 < ε / 8 by positivity)⟩
    have hνU : ∀ j : Fin q, ν j ∈ U := fun j =>
      ⟨ν j, hν j, by simpa using (show 0 < ε / 8 by positivity)⟩
    -- 2. Continuous path γ on [0, 1] inside U starting at 0 and visiting every ν j
    obtain ⟨_, _, γ_path, hγU, hγ_vis⟩ := exists_path_visiting hUpc h0U ν hνU
    let γ : C(unitInterval, ℂ) := γ_path.toContinuousMap
    have hγ0 : γ 0 = 0 := γ_path.source
    choose s_mark hs_mark using hγ_vis
    -- 3. Complex polynomial p with p(0) = 0 and sup_{[0,1]} ‖p - γ‖ < ε / 8
    obtain ⟨p, hp0, hp_close⟩ := exists_poly_approx_zero γ hγ0 (by positivity : 0 < ε / 8)
    -- 4. Choose η ∈ (0, 1/4) small enough for the Lipschitz bounds of p
    let C2 : ℝ := polyLipConst 2 p
    let C1 : ℝ := polyLipConst 1 p
    have hC2_nn : 0 ≤ C2 := polyLipConst_nonneg (by norm_num) p
    have hC1_nn : 0 ≤ C1 := polyLipConst_nonneg zero_le_one p
    let η : ℝ := min (1 / 8) (min (ε / (4 * (C2 + 1))) (ε / (32 * (C1 + 1))))
    have hη0 : 0 < η := by
      dsimp only [η]
      apply lt_min (by norm_num)
      exact lt_min (by positivity) (by positivity)
    have hη4 : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη_C2 : C2 * η < ε / 2 := by
      have hle : η ≤ ε / (4 * (C2 + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hpos : (0 : ℝ) < C2 + 1 := by linarith
      calc C2 * η ≤ C2 * (ε / (4 * (C2 + 1))) := mul_le_mul_of_nonneg_left hle hC2_nn
        _ < (C2 + 1) * (ε / (4 * (C2 + 1))) := by
            have : 0 < ε / (4 * (C2 + 1)) := by positivity
            nlinarith
        _ = ε / 4 := by field_simp [hpos.ne']
        _ < ε / 2 := by linarith
    have hη_C1 : C1 * (2 * η) < ε / 8 := by
      have hle : η ≤ ε / (32 * (C1 + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hpos : (0 : ℝ) < C1 + 1 := by linarith
      calc C1 * (2 * η) ≤ C1 * (2 * (ε / (32 * (C1 + 1)))) :=
            mul_le_mul_of_nonneg_left (by linarith) hC1_nn
        _ < (C1 + 1) * (2 * (ε / (32 * (C1 + 1)))) := by
            have : 0 < 2 * (ε / (32 * (C1 + 1))) := by positivity
            nlinarith
        _ = ε / 16 := by field_simp [hpos.ne']; ring
        _ < ε / 8 := by linarith
    -- 5. Apply spectral density for η
    obtain ⟨ℓ, hℓ, W, B, e, lam, hW_lt, ⟨m, hWm⟩, hB_norm, hWB, _, hB_repr, hlam_mem, hdense⟩ :=
      spectral_density_positive_toeplitz hη0 hη4
    -- 6. Conjugate into eigenbasis e so B becomes diagCLM (fun i => (lam i : ℂ))
    let W₁ := conjByIso e.repr W
    let B₁ := conjByIso e.repr B
    have hB₁_diag : B₁ = diagCLM (fun i => (lam i : ℂ)) := by
      ext v i
      dsimp only [B₁]
      rw [conjByIso_apply, diagCLM_apply, hB_repr (e.repr.symm v) i, e.repr.apply_symm_apply]
    have hW₁_nilp : (Polynomial.aeval W₁ p) ^ m = 0 := by
      have hW₁m : W₁ ^ m = 0 := by
        dsimp only [W₁]
        rw [← conjByIso_pow, hWm, conjByIso_zero]
      exact nilpotent_aeval_of_eval_zero hW₁m hp0
    have hpW₁B₁ : ‖Polynomial.aeval W₁ p - Polynomial.aeval B₁ p‖ < ε / 2 := by
      dsimp only [W₁, B₁]
      rw [conjByIso_aeval, conjByIso_aeval, ← conjByIso_sub]
      calc ‖conjByIso e.repr (Polynomial.aeval W p - Polynomial.aeval B p)‖
          ≤ ‖Polynomial.aeval W p - Polynomial.aeval B p‖ := norm_conjByIso_le _ _
        _ ≤ C2 * ‖W - B‖ := poly_lipschitz (by linarith) (by linarith) p
        _ ≤ C2 * η := mul_le_mul_of_nonneg_left hWB.le hC2_nn
        _ < ε / 2 := hη_C2
    -- 7. Pick marked eigenvalue index idx j for each j : Fin q
    have hidx_ex : ∀ j : Fin q, ∃ i : Fin ℓ, |(s_mark j : ℝ) - lam i| ≤ 2 * η :=
      fun j => hdense (s_mark j : ℝ) (s_mark j).2
    choose idx hidx using hidx_ex
    -- 8. Build σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ and repeat operators
    let N : ℕ := q * ℓ
    have hNq : q ≤ N := Nat.le_mul_of_pos_right q (by omega)
    have hNpos : 1 ≤ N := by nlinarith
    let σ : Fin (q * ℓ) ≃ Fin q × Fin ℓ := markedEquiv hq hℓ idx
    let V : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
      repeatOp σ (Polynomial.aeval W₁ p)
    let D₀ : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
      repeatOp σ (Polynomial.aeval B₁ p)
    have hV_nilp : V ^ m = 0 := by
      dsimp only [V]
      rw [← repeatOp_pow, hW₁_nilp, repeatOp_zero]
    have hVD₀ : ‖V - D₀‖ < ε / 2 := by
      dsimp only [V, D₀]
      rw [← repeatOp_sub]
      exact (norm_repeatOp_le σ _).trans_lt hpW₁B₁
    have hD₀_diag : D₀ = diagCLM (fun k => p.eval (lam (σ k).2 : ℂ)) := by
      dsimp only [D₀]
      rw [hB₁_diag, diagCLM_aeval_poly, repeatOp_diagCLM]
    -- 9. Choose nearby points in L for every diagonal entry, placing ν j at indices < q
    have hnearL : ∀ i : Fin ℓ, ∃ w ∈ L, ‖γ ⟨lam i, hlam_mem i⟩ - w‖ < ε / 8 :=
      fun i => hγU ⟨lam i, hlam_mem i⟩
    choose nearPt hnearPt_mem hnearPt_dist using hnearL
    let diagVals : Fin N → ℂ := fun k =>
      if hk : k.1 < q then ν ⟨k.1, hk⟩ else nearPt (σ k).2
    have hdiag_mem : ∀ k : Fin N, diagVals k ∈ L := by
      intro k
      dsimp only [diagVals]
      split_ifs with hk
      · exact hν ⟨k.1, hk⟩
      · exact hnearPt_mem (σ k).2
    have hdiag_mark : ∀ j : Fin q, diagVals ⟨j.1, by omega⟩ = ν j := by
      intro j
      dsimp only [diagVals]
      rw [dite_eq_left j.2]
    have hdiag_close : ∀ k : Fin N, ‖p.eval (lam (σ k).2 : ℂ) - diagVals k‖ ≤ ε / 4 := by
      intro k
      dsimp only [diagVals]
      split_ifs with hk
      · let j : Fin q := ⟨k.1, hk⟩
        have hk_eq : k = ⟨j.1, by nlinarith [j.2]⟩ := Fin.ext rfl
        have hσk : (σ k).2 = idx j := by
          rw [hk_eq]
          exact congrArg Prod.snd (markedEquiv_apply_lt hq hℓ idx j)
        rw [hσk]
        have h1 : ‖p.eval (lam (idx j) : ℂ) - p.eval ((s_mark j : ℝ) : ℂ)‖ < ε / 8 := by
          have hnorm1 : ‖(lam (idx j) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (hlam_mem _).1]; exact (hlam_mem _).2
          have hnorm2 : ‖((s_mark j : ℝ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (s_mark j).2.1]; exact (s_mark j).2.2
          have hlip := poly_lipschitz_complex hnorm1 hnorm2 p
          have hdiff_norm : ‖(lam (idx j) : ℂ) - ((s_mark j : ℝ) : ℂ)‖ = |(s_mark j : ℝ) - lam (idx j)| := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          rw [hdiff_norm] at hlip
          calc ‖p.eval (lam (idx j) : ℂ) - p.eval ((s_mark j : ℝ) : ℂ)‖
              ≤ C1 * |(s_mark j : ℝ) - lam (idx j)| := hlip
            _ ≤ C1 * (2 * η) := mul_le_mul_of_nonneg_left (hidx j) hC1_nn
            _ < ε / 8 := hη_C1
        have h2 : ‖p.eval ((s_mark j : ℝ) : ℂ) - ν j‖ < ε / 8 := by
          have hspec := hp_close (s_mark j)
          change ‖p.eval ((s_mark j : ℝ) : ℂ) - γ_path (s_mark j)‖ < ε / 8 at hspec
          rwa [hs_mark j] at hspec
        have htri : ‖p.eval (lam (idx j) : ℂ) - ν j‖ ≤
            ‖p.eval (lam (idx j) : ℂ) - p.eval ((s_mark j : ℝ) : ℂ)‖ +
            ‖p.eval ((s_mark j : ℝ) : ℂ) - ν j‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (p.eval (lam (idx j) : ℂ) - p.eval ((s_mark j : ℝ) : ℂ))
              (p.eval ((s_mark j : ℝ) : ℂ) - ν j)
        linarith
      · let t : unitInterval := ⟨lam (σ k).2, hlam_mem (σ k).2⟩
        have h1 : ‖p.eval (lam (σ k).2 : ℂ) - γ t‖ < ε / 8 := hp_close t
        have h2 : ‖γ t - nearPt (σ k).2‖ < ε / 8 := hnearPt_dist (σ k).2
        have htri : ‖p.eval (lam (σ k).2 : ℂ) - nearPt (σ k).2‖ ≤
            ‖p.eval (lam (σ k).2 : ℂ) - γ t‖ + ‖γ t - nearPt (σ k).2‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (p.eval (lam (σ k).2 : ℂ) - γ t) (γ t - nearPt (σ k).2)
        linarith
    have hD₀_S : ‖D₀ - diagCLM diagVals‖ ≤ ε / 4 := by
      rw [hD₀_diag, ← diagCLM_sub]
      exact diagCLM_norm_le _ (by positivity) hdiag_close
    refine ⟨N, hNq, hNpos, diagVals, V, hdiag_mem, hdiag_mark, ⟨m, hV_nilp⟩, ?_⟩
    have htri : ‖V - diagCLM diagVals‖ ≤ ‖V - D₀‖ + ‖D₀ - diagCLM diagVals‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (V - D₀) (D₀ - diagCLM diagVals)
    linarith

end SpectraTransitive
