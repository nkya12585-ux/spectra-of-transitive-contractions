import SpectraTransitive.Defs
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Transitivity of the Inverse via Analytic Continuation (Section 8.3)

This module proves the resolvent analytic-continuation argument used in
**Proposition 8.3** and **Remark 8.4**:
If `B : H →L[ℂ] H` is boundedly invertible, `0` is connected to `∞` in the
resolvent set `resolventSet ℂ B` (for instance, via a ray `{t • u | t ≤ 0}` or
a continuous curve to a point outside `closedBall 0 ‖B‖`), and `B⁻¹` (or `ρ • B⁻¹`
for `ρ ≠ 0`) is transitive, then `B` is transitive.
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace
open Filter Metric Set ContinuousLinearMap

namespace SpectraTransitive

section InverseTransitivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For `‖B‖ < ‖z‖`, the Neumann series `∑_{n=0}^∞ z^{-(n+1)} • B^n` converges in operator norm
to `spectrum.resolvent B z = (z • 1 - B)⁻¹`. -/
lemma hasSum_resolvent_of_norm_lt {B : H →L[ℂ] H} {z : ℂ} (hz : ‖B‖ < ‖z‖) :
    HasSum (fun n : ℕ => (z ^ (n + 1))⁻¹ • B ^ n) (resolvent B z) := by
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg B) hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hlt1 : ‖z⁻¹ • B‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_iff₀ hz_pos).mpr (by simpa using hz)
  -- Summability of `(z⁻¹ • B) ^ n`
  have hsum_norm : Summable (fun n : ℕ => ‖(z⁻¹ • B) ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg _) hlt1).mul_left (max 1 ‖(1 : H →L[ℂ] H)‖))
    cases n with
    | zero => simp
    | succ m =>
      calc ‖(z⁻¹ • B) ^ (m + 1)‖ ≤ ‖z⁻¹ • B‖ ^ (m + 1) := norm_pow_le' _ (Nat.succ_pos m)
        _ = 1 * ‖z⁻¹ • B‖ ^ (m + 1) := (one_mul _).symm
        _ ≤ max 1 ‖(1 : H →L[ℂ] H)‖ * ‖z⁻¹ • B‖ ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hsum_geom : Summable (fun n : ℕ => (z⁻¹ • B) ^ n) := hsum_norm.of_norm
  -- Check `(z • 1 - B) * (z⁻¹ • ∑' n, (z⁻¹ • B)^n) = 1`
  have hprod : (algebraMap ℂ (H →L[ℂ] H) z - B) * (z⁻¹ • ∑' n : ℕ, (z⁻¹ • B) ^ n) = 1 := by
    have hfactor : algebraMap ℂ (H →L[ℂ] H) z - B = z • ((1 : H →L[ℂ] H) - z⁻¹ • B) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
    rw [hfactor, smul_mul_smul_comm, mul_inv_cancel₀ hz_ne, one_smul]
    have htend : Tendsto (fun N : ℕ => (1 - z⁻¹ • B) * ∑ n ∈ Finset.range N, (z⁻¹ • B) ^ n)
        atTop (nhds ((1 - z⁻¹ • B) * ∑' n : ℕ, (z⁻¹ • B) ^ n)) :=
      tendsto_const_nhds.mul hsum_geom.hasSum.tendsto_sum_nat
    have htelescope : ∀ N : ℕ, (1 - z⁻¹ • B) * ∑ n ∈ Finset.range N, (z⁻¹ • B) ^ n =
        1 - (z⁻¹ • B) ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
        abel
    have htend1 : Tendsto (fun N : ℕ => 1 - (z⁻¹ • B) ^ N) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hsum_geom.tendsto_atTop_zero
    rw [sub_zero] at htend1
    exact tendsto_nhds_unique htend (htend1.congr fun N => (htelescope N).symm)
  -- Check `z ∈ resolventSet ℂ B` and hence `spectrum.resolvent B z = z⁻¹ • ∑' n, (z⁻¹ • B)^n`
  have hres : z ∈ resolventSet ℂ B := by
    apply spectrum.mem_resolventSet_of_norm_lt_mul
    have hone : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc ‖B‖ * ‖(1 : H →L[ℂ] H)‖ ≤ ‖B‖ * 1 := mul_le_mul_of_nonneg_left hone (norm_nonneg B)
      _ = ‖B‖ := mul_one _
      _ < ‖z‖ := hz
  have hres_eq : resolvent B z = z⁻¹ • ∑' n : ℕ, (z⁻¹ • B) ^ n := by
    rcases hres with ⟨u, hu⟩
    have hmul : (u : H →L[ℂ] H) * (z⁻¹ • ∑' n : ℕ, (z⁻¹ • B) ^ n) = 1 := by
      rwa [hu]
    have hinv : (u⁻¹ : (H →L[ℂ] H)ˣ) = z⁻¹ • ∑' n : ℕ, (z⁻¹ • B) ^ n := by
      calc ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
          = ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * 1 := (mul_one _).symm
        _ = ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * ((u : H →L[ℂ] H) * (z⁻¹ • ∑' n : ℕ, (z⁻¹ • B) ^ n)) := by
            rw [hmul]
        _ = (((u⁻¹ * u : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) * (z⁻¹ • ∑' n : ℕ, (z⁻¹ • B) ^ n) := by
            rw [← mul_assoc]; rfl
        _ = z⁻¹ • ∑' n : ℕ, (z⁻¹ • B) ^ n := by rw [inv_mul_cancel]; exact one_mul _
    rw [resolvent, ← hu, Ring.inverse_unit, hinv]
  rw [hres_eq]
  have hsmul := hsum_geom.hasSum.const_smul z⁻¹
  convert hsmul using 1
  ext n
  rw [smul_pow, smul_smul, ← inv_pow, ← pow_succ']

/-- If `M` is a closed `B`-invariant subspace and `‖B‖ < ‖z‖`, then `resolvent B z` preserves `M`. -/
lemma resolvent_mem_of_norm_lt {B : H →L[ℂ] H} {M : Submodule ℂ H}
    (hM : IsClosedInvariant B M) {z : ℂ} (hz : ‖B‖ < ‖z‖) {x : H} (hx : x ∈ M) :
    resolvent B z x ∈ M := by
  have hpow : ∀ n : ℕ, (B ^ n) x ∈ M := by
    intro n
    induction n with
    | zero => exact hx
    | succ k ih => rw [pow_succ']; exact hM.2 _ ih
  have hsum := (hasSum_resolvent_of_norm_lt hz).map
    (ContinuousLinearMap.apply ℂ H x).toAddMonoidHom
    (ContinuousLinearMap.apply ℂ H x).continuous
  refine hM.1.mem_of_tendsto hsum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
  change (∑ n ∈ Finset.range N, ((z ^ (n + 1))⁻¹ • B ^ n) x) ∈ M
  exact M.sum_mem fun n _ => M.smul_mem _ (hpow n)

/-- **Analytic continuation of resolvent invariance (Section 8.3 & Remark 8.4)**:
Suppose `U ⊆ resolventSet ℂ B` is connected (e.g. a ray from `0` to `∞` in the resolvent set),
`0 ∈ U`, and `U` contains some point `z₀` with `‖B‖ < ‖z₀‖`.
Then every closed `B`-invariant subspace `M` is also invariant under `B⁻¹` (`-(resolvent B 0)`). -/
theorem inv_invariant_of_connected_resolvent {B : H →L[ℂ] H} {U : Set ℂ}
    (hU_sub : U ⊆ resolventSet ℂ B) (hU_conn : IsPreconnected U)
    (h0U : (0 : ℂ) ∈ U) {z₀ : ℂ} (hz₀U : z₀ ∈ U) (hz₀_norm : ‖B‖ < ‖z₀‖)
    {M : Submodule ℂ H} (hM : IsClosedInvariant B M) :
    ∀ x ∈ M, (-resolvent B (0 : ℂ)) x ∈ M := by
  set W : Set ℂ := connectedComponentIn (resolventSet ℂ B) 0
  have hres_open : IsOpen (resolventSet ℂ B) := spectrum.isOpen_resolventSet B
  have hW_open : IsOpen W := hres_open.connectedComponentIn
  have hW_conn : IsPreconnected W := isPreconnected_connectedComponentIn
  have hW_sub : W ⊆ resolventSet ℂ B := connectedComponentIn_subset _ _
  have hU_W : U ⊆ W := hU_conn.subset_connectedComponentIn h0U hU_sub
  have h0W : (0 : ℂ) ∈ W := hU_W h0U
  have hz₀W : z₀ ∈ W := hU_W hz₀U
  intro x hx
  have : CompleteSpace M := hM.1.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal M]
  intro y hy
  rw [neg_apply, inner_neg_right, neg_eq_zero]
  let f : ℂ → ℂ := fun z => inner ℂ y (resolvent B z x)
  have hf_diff : DifferentiableOn ℂ f W := by
    intro z hz
    have hres_d : HasDerivAt (resolvent B) (-(resolvent B z) ^ 2) z :=
      spectrum.hasDerivAt_resolvent_const_left (hW_sub hz)
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ H x)
    have hLf : HasDerivAt f (L (-(resolvent B z) ^ 2)) z :=
      L.hasFDerivAt.comp_hasDerivAt z hres_d
    exact hLf.differentiableAt.differentiableWithinAt
  have hf_anal : AnalyticOnNhd ℂ f W := hf_diff.analyticOnNhd hW_open
  have hf_ev_zero : f =ᶠ[nhds z₀] 0 := by
    have hopen_ext : IsOpen {z : ℂ | ‖B‖ < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    have hmem_nhds : {z : ℂ | ‖B‖ < ‖z‖} ∈ nhds z₀ := hopen_ext.mem_nhds hz₀_norm
    filter_upwards [hmem_nhds] with z hz
    exact inner_eq_zero_symm.mp (hy _ (resolvent_mem_of_norm_lt hM hz hx))
  have hf_zero : Set.EqOn f 0 W :=
    hf_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hW_conn hz₀W hf_ev_zero
  simpa [f] using hf_zero h0W

/-- **Transitivity of the inverse (Proposition 8.3 & Remark 8.4)**:
If `B` is invertible (`IsUnit B`), `0` is connected to `{z | ‖B‖ < ‖z‖}` in `resolventSet ℂ B`,
and `ρ • B⁻¹` is transitive (for some `ρ ≠ 0`), then `B` is transitive. -/
theorem isTransitive_of_inv_transitive {B A : H →L[ℂ] H} {ρ : ℂ}
    (hAB : A * B = ρ • 1)
    {U : Set ℂ} (hU_sub : U ⊆ resolventSet ℂ B) (hU_conn : IsPreconnected U)
    (h0U : (0 : ℂ) ∈ U) {z₀ : ℂ} (hz₀U : z₀ ∈ U) (hz₀_norm : ‖B‖ < ‖z₀‖)
    (hA_tr : IsTransitive A) :
    IsTransitive B := by
  have hA_eq : A = ρ • (-resolvent B (0 : ℂ)) := by
    have h0res : (0 : ℂ) ∈ resolventSet ℂ B := hU_sub h0U
    rcases h0res with ⟨u, hu⟩
    have hu_eq : (u : H →L[ℂ] H) = -B := by
      simpa using hu
    have hneg_res : -resolvent B (0 : ℂ) = -(u⁻¹ : (H →L[ℂ] H)ˣ) := by
      rw [resolvent, ← hu, Ring.inverse_unit]
    have hB_mul_r : B * (-(u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 1 := by
      calc B * (-(u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
          = (-B) * ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by noncomm_ring
        _ = (u : H →L[ℂ] H) * ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by rw [← hu_eq]
        _ = 1 := u.mul_inv
    calc A = A * 1 := (mul_one A).symm
      _ = A * (B * (-(u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) := by rw [hB_mul_r]
      _ = (A * B) * (-(u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by rw [mul_assoc]
      _ = (ρ • 1) * (-(u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by rw [hAB]
      _ = ρ • (-(u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by rw [smul_mul_assoc, one_mul]
      _ = ρ • (-resolvent B (0 : ℂ)) := by rw [hneg_res]
  intro M hM
  have hM_A : IsClosedInvariant A M := by
    refine ⟨hM.1, fun x hx => ?_⟩
    rw [hA_eq, smul_apply]
    exact M.smul_mem ρ (inv_invariant_of_connected_resolvent hU_sub hU_conn h0U hz₀U hz₀_norm hM x hx)
  exact hA_tr M hM_A

end InverseTransitivity

end SpectraTransitive
