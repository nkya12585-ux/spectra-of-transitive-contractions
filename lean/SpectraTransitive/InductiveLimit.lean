import SpectraTransitive.Defs
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 6: Inductive Limit of Hilbert Spaces, Norm Limit, Spectrum, and Class `C₀₀`

This module formalizes Section 6 of *Spectra of Transitive Contractions and Halmos's Third Problem*:
- Transition linear isometries `trans` for an inductive system `(E m, ι m)` of complex inner
  product spaces.
- The algebraic direct limit `InductivePreHilbert E ι` equipped with its `InnerProductSpace ℂ`
  structure, and its Hilbert-space completion `InductiveHilbert E ι`.
- Canonical isometric embeddings `embed m : E m →ₗᵢ[ℂ] InductiveHilbert E ι`, the increasing
  chain of finite-dimensional subspaces `embedSubmodule m` with dense union, separability, and
  infinite-dimensionality under growing dimensions.
- Compatible bounded operator extensions `extendOperator` from tail systems `T : ∀ j ≥ m₀, E j →L[ℂ] E j`,
  with norm bounds, uniqueness on the dense union, algebraic compatibilities (subtraction,
  composition, powers, polynomials, units/inverses), and adjoint compatibility.
- Norm limit construction for rapidly Cauchy operator sequences (`norm_limit_of_geometric_bound`).
- Proposition 6.1 on any complex Hilbert space `H`:
  - `spectrum_subset_of_resolvent_approx` (`σ(A) ⊆ K`)
  - `subset_essentialSpectrum_of_orthonormal_weyl` (`K ⊆ σ_e(A)`)
  - `isC00_of_dense_approx` (`A ∈ C₀₀`)
  - `prop_limit` combining all three (`σ(A) = σ_e(A) = K` and `A ∈ C₀₀`).
-/

noncomputable section

open scoped ComplexConjugate Topology InnerProductSpace
open Filter Metric Set ContinuousLinearMap

namespace SpectraTransitive

/-! ## 1. Transition Isometries -/

section InductiveSystem

universe u

variable (E : ℕ → Type u) [∀ m, NormedAddCommGroup (E m)] [∀ m, InnerProductSpace ℂ (E m)]
variable (ι : ∀ m, E m →ₗᵢ[ℂ] E (m + 1))

/-- Transition linear isometry `E m →ₗᵢ[ℂ] E n` for `m ≤ n`, defined by iterating `ι`. -/
def trans {m n : ℕ} (h : m ≤ n) : E m →ₗᵢ[ℂ] E n :=
  Nat.leRec (n := m) (m := n) (motive := fun k _ => E m →ₗᵢ[ℂ] E k)
    LinearIsometry.id
    (fun {k} _ f => (ι k).comp f)
    h

@[simp]
lemma trans_refl (m : ℕ) : trans E ι (le_refl m) = LinearIsometry.id :=
  Nat.leRec_self _ _

@[simp]
lemma trans_refl_apply (m : ℕ) (x : E m) : trans E ι (le_refl m) x = x := by
  simp [trans_refl]

lemma trans_succ {m n : ℕ} (h : m ≤ n) :
    trans E ι (Nat.le_succ_of_le h) = (ι n).comp (trans E ι h) :=
  Nat.leRec_succ _ _ h

@[simp]
lemma trans_succ_apply {m n : ℕ} (h : m ≤ n) (x : E m) :
    trans E ι (Nat.le_succ_of_le h) x = ι n (trans E ι h x) := by
  rw [trans_succ]; rfl

@[simp]
lemma trans_succ_self (m : ℕ) : trans E ι (Nat.le_succ m) = ι m := by
  rw [trans_succ E ι (le_refl m), trans_refl]
  ext x; rfl

@[simp]
lemma trans_succ_self_apply (m : ℕ) (x : E m) : trans E ι (Nat.le_succ m) x = ι m x := by
  rw [trans_succ_self]

lemma trans_comp {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) :
    (trans E ι h₂).comp (trans E ι h₁) = trans E ι (h₁.trans h₂) := by
  induction k, h₂ using Nat.le_induction with
  | base =>
    rw [trans_refl]
    ext x; rfl
  | succ k hk ih =>
    rw [trans_succ E ι hk, LinearIsometry.comp_assoc, ih, trans_succ E ι (h₁.trans hk)]

@[simp]
lemma trans_trans_apply {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) (x : E m) :
    trans E ι h₂ (trans E ι h₁ x) = trans E ι (h₁.trans h₂) x := by
  have := congrArg (fun f : E m →ₗᵢ[ℂ] E k => f x) (trans_comp E ι h₁ h₂)
  exact this

lemma trans_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (trans E ι h) :=
  (trans E ι h).injective

lemma trans_inner {m n : ℕ} (h : m ≤ n) (x y : E m) :
    ⟪trans E ι h x, trans E ι h y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (trans E ι h).inner_map_map x y

lemma trans_norm {m n : ℕ} (h : m ≤ n) (x : E m) :
    ‖trans E ι h x‖ = ‖x‖ :=
  (trans E ι h).norm_map x

/-! ## 2. Algebraic Direct Limit `InductivePreHilbert` -/

/-- Equivalence relation on `Σ m : ℕ, E m` identifying vectors that become equal at `max m n`. -/
def preEquiv (p q : Σ m : ℕ, E m) : Prop :=
  trans E ι (le_max_left p.1 q.1) p.2 = trans E ι (le_max_right p.1 q.1) q.2

lemma preEquiv_iff_of_le {p q : Σ m : ℕ, E m} {k : ℕ} (hp : p.1 ≤ k) (hq : q.1 ≤ k) :
    preEquiv E ι p q ↔ trans E ι hp p.2 = trans E ι hq q.2 := by
  have hmax : max p.1 q.1 ≤ k := max_le hp hq
  constructor
  · intro h
    have h' := congrArg (trans E ι hmax) h
    simpa [trans_trans_apply] using h'
  · intro h
    apply trans_injective E ι hmax
    simpa [preEquiv, trans_trans_apply] using h

lemma preEquiv_equivalence : Equivalence (preEquiv E ι) where
  refl p := by
    rw [preEquiv_iff_of_le E ι (le_refl p.1) (le_refl p.1)]
  symm {p q} h := by
    rw [preEquiv_iff_of_le E ι (le_max_right p.1 q.1) (le_max_left p.1 q.1)]
    exact h.symm
  trans {p q r} hpq hqr := by
    let N := max (max p.1 q.1) r.1
    have hp : p.1 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    have hq : q.1 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    have hr : r.1 ≤ N := le_max_right _ _
    rw [preEquiv_iff_of_le E ι hp hr]
    exact ((preEquiv_iff_of_le E ι hp hq).mp hpq).trans ((preEquiv_iff_of_le E ι hq hr).mp hqr)

/-- Setoid defining the algebraic direct limit of `(E m, ι m)`. -/
def preSetoid : Setoid (Σ m : ℕ, E m) where
  r := preEquiv E ι
  iseqv := preEquiv_equivalence E ι

/-- The algebraic direct limit of the inductive system `(E m, ι m)`. -/
def InductivePreHilbert : Type u :=
  Quotient (preSetoid E ι)

namespace InductivePreHilbert

variable {E ι}

/-- Canonical map `E m → InductivePreHilbert E ι`. -/
def mk (m : ℕ) (x : E m) : InductivePreHilbert E ι :=
  Quotient.mk (preSetoid E ι) ⟨m, x⟩

lemma mk_eq_mk_iff {m n : ℕ} {x : E m} {y : E n} {k : ℕ} (hm : m ≤ k) (hn : n ≤ k) :
    mk (E := E) (ι := ι) m x = mk (E := E) (ι := ι) n y ↔
      trans E ι hm x = trans E ι hn y := by
  change Quotient.mk (preSetoid E ι) ⟨m, x⟩ = Quotient.mk (preSetoid E ι) ⟨n, y⟩ ↔ _
  rw [Quotient.eq]
  exact preEquiv_iff_of_le E ι hm hn

@[simp]
lemma mk_trans {m n : ℕ} (h : m ≤ n) (x : E m) :
    mk (E := E) (ι := ι) n (trans E ι h x) = mk (E := E) (ι := ι) m x := by
  rw [mk_eq_mk_iff (le_refl n) h, trans_refl_apply]

@[simp]
lemma mk_ι (m : ℕ) (x : E m) :
    mk (E := E) (ι := ι) (m + 1) (ι m x) = mk (E := E) (ι := ι) m x := by
  simpa using mk_trans (E := E) (ι := ι) (Nat.le_succ m) x

lemma mk_zero_eq (m n : ℕ) :
    mk (E := E) (ι := ι) m 0 = mk (E := E) (ι := ι) n 0 := by
  rw [mk_eq_mk_iff (le_max_left m n) (le_max_right m n), map_zero, map_zero]

instance instZero : Zero (InductivePreHilbert E ι) where
  zero := mk 0 0

@[simp]
lemma mk_zero (m : ℕ) : mk (E := E) (ι := ι) m 0 = 0 :=
  mk_zero_eq m 0

instance instAdd : Add (InductivePreHilbert E ι) where
  add := Quotient.lift₂
    (fun p q : Σ m : ℕ, E m =>
      mk (max p.1 q.1) (trans E ι (le_max_left p.1 q.1) p.2 + trans E ι (le_max_right p.1 q.1) q.2))
    (by
      intro p₁ q₁ p₂ q₂ hp hq
      let N := max (max p₁.1 q₁.1) (max p₂.1 q₂.1)
      have h1 : max p₁.1 q₁.1 ≤ N := le_max_left _ _
      have h2 : max p₂.1 q₂.1 ≤ N := le_max_right _ _
      rw [mk_eq_mk_iff h1 h2, map_add, map_add,
        trans_trans_apply, trans_trans_apply, trans_trans_apply, trans_trans_apply]
      have hp' := (preEquiv_iff_of_le E ι
        (le_trans (le_max_left p₁.1 q₁.1) h1)
        (le_trans (le_max_left p₂.1 q₂.1) h2)).mp hp
      have hq' := (preEquiv_iff_of_le E ι
        (le_trans (le_max_right p₁.1 q₁.1) h1)
        (le_trans (le_max_right p₂.1 q₂.1) h2)).mp hq
      rw [hp', hq'])

lemma mk_add_mk {m n : ℕ} (x : E m) (y : E n) :
    mk (E := E) (ι := ι) m x + mk (E := E) (ι := ι) n y =
      mk (max m n) (trans E ι (le_max_left m n) x + trans E ι (le_max_right m n) y) := rfl

@[simp]
lemma mk_add (m : ℕ) (x y : E m) :
    mk (E := E) (ι := ι) m x + mk (E := E) (ι := ι) m y = mk m (x + y) := by
  rw [mk_add_mk, mk_eq_mk_iff (le_refl (max m m)) (le_max_left m m)]
  simp

instance instNeg : Neg (InductivePreHilbert E ι) where
  neg := Quotient.lift
    (fun p : Σ m : ℕ, E m => mk p.1 (-p.2))
    (by
      intro p q h
      rw [mk_eq_mk_iff (le_max_left p.1 q.1) (le_max_right p.1 q.1), map_neg, map_neg, h])

@[simp]
lemma neg_mk (m : ℕ) (x : E m) : -(mk (E := E) (ι := ι) m x) = mk m (-x) := rfl

instance instSMulComplex : SMul ℂ (InductivePreHilbert E ι) where
  smul c := Quotient.lift
    (fun p : Σ m : ℕ, E m => mk p.1 (c • p.2))
    (by
      intro p q h
      rw [mk_eq_mk_iff (le_max_left p.1 q.1) (le_max_right p.1 q.1), map_smul, map_smul, h])

@[simp]
lemma smul_mk (c : ℂ) (m : ℕ) (x : E m) :
    c • mk (E := E) (ι := ι) m x = mk m (c • x) := rfl

instance instAddCommGroup : AddCommGroup (InductivePreHilbert E ι) where
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    rintro ⟨m, x⟩ ⟨n, y⟩ ⟨k, z⟩
    let N := max (max m n) k
    have hm : m ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn : n ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    have hk : k ≤ N := le_max_right _ _
    change mk m x + mk n y + mk k z = mk m x + (mk n y + mk k z)
    rw [← mk_trans hm x, ← mk_trans hn y, ← mk_trans hk z,
      mk_add, mk_add, mk_add, mk_add, add_assoc]
  zero_add a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change 0 + mk m x = mk m x
    rw [← mk_zero m, mk_add, zero_add]
  add_zero a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change mk m x + 0 = mk m x
    rw [← mk_zero m, mk_add, add_zero]
  neg_add_cancel a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change -(mk m x) + mk m x = 0
    rw [neg_mk, mk_add, neg_add_cancel, mk_zero]
  add_comm a b := by
    refine Quotient.inductionOn₂ a b ?_
    rintro ⟨m, x⟩ ⟨n, y⟩
    change mk m x + mk n y = mk n y + mk m x
    rw [← mk_trans (le_max_left m n) x, ← mk_trans (le_max_right m n) y,
      mk_add, mk_add, add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp]
lemma mk_sub (m : ℕ) (x y : E m) :
    mk (E := E) (ι := ι) m x - mk (E := E) (ι := ι) m y = mk m (x - y) := by
  rw [sub_eq_add_neg, neg_mk, mk_add, sub_eq_add_neg]

instance instModuleComplex : Module ℂ (InductivePreHilbert E ι) where
  one_smul a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change (1 : ℂ) • mk m x = mk m x
    rw [smul_mk, one_smul]
  mul_smul c d a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change (c * d) • mk m x = c • (d • mk m x)
    rw [smul_mk, smul_mk, smul_mk, mul_smul]
  smul_zero c := by
    change c • mk 0 (0 : E 0) = mk 0 0
    rw [smul_mk, smul_zero]
  smul_add c a b := by
    refine Quotient.inductionOn₂ a b ?_
    rintro ⟨m, x⟩ ⟨n, y⟩
    change c • (mk m x + mk n y) = c • mk m x + c • mk n y
    rw [← mk_trans (le_max_left m n) x, ← mk_trans (le_max_right m n) y,
      mk_add, smul_mk, smul_mk, smul_mk, mk_add, smul_add]
  add_smul c d a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change (c + d) • mk m x = c • mk m x + d • mk m x
    rw [smul_mk, smul_mk, smul_mk, mk_add, add_smul]
  zero_smul a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change (0 : ℂ) • mk m x = 0
    rw [smul_mk, zero_smul, mk_zero]

/-- Underlying sesquilinear inner product on `InductivePreHilbert E ι`. -/
def innerFun : InductivePreHilbert E ι → InductivePreHilbert E ι → ℂ :=
  Quotient.lift₂
    (fun p q : Σ m : ℕ, E m =>
      ⟪trans E ι (le_max_left p.1 q.1) p.2, trans E ι (le_max_right p.1 q.1) q.2⟫_ℂ)
    (by
      intro p₁ q₁ p₂ q₂ hp hq
      let N := max (max p₁.1 q₁.1) (max p₂.1 q₂.1)
      have h1 : max p₁.1 q₁.1 ≤ N := le_max_left _ _
      have h2 : max p₂.1 q₂.1 ≤ N := le_max_right _ _
      have hp' := (preEquiv_iff_of_le E ι
        (le_trans (le_max_left p₁.1 q₁.1) h1)
        (le_trans (le_max_left p₂.1 q₂.1) h2)).mp hp
      have hq' := (preEquiv_iff_of_le E ι
        (le_trans (le_max_right p₁.1 q₁.1) h1)
        (le_trans (le_max_right p₂.1 q₂.1) h2)).mp hq
      calc ⟪trans E ι (le_max_left p₁.1 q₁.1) p₁.2, trans E ι (le_max_right p₁.1 q₁.1) q₁.2⟫_ℂ
          = ⟪trans E ι h1 (trans E ι (le_max_left p₁.1 q₁.1) p₁.2),
              trans E ι h1 (trans E ι (le_max_right p₁.1 q₁.1) q₁.2)⟫_ℂ :=
            (trans_inner E ι h1 _ _).symm
        _ = ⟪trans E ι (le_trans (le_max_left p₁.1 q₁.1) h1) p₁.2,
              trans E ι (le_trans (le_max_right p₁.1 q₁.1) h1) q₁.2⟫_ℂ := by
            simp [trans_trans_apply]
        _ = ⟪trans E ι (le_trans (le_max_left p₂.1 q₂.1) h2) p₂.2,
              trans E ι (le_trans (le_max_right p₂.1 q₂.1) h2) q₂.2⟫_ℂ := by
            rw [hp', hq']
        _ = ⟪trans E ι h2 (trans E ι (le_max_left p₂.1 q₂.1) p₂.2),
              trans E ι h2 (trans E ι (le_max_right p₂.1 q₂.1) q₂.2)⟫_ℂ := by
            simp [trans_trans_apply]
        _ = ⟪trans E ι (le_max_left p₂.1 q₂.1) p₂.2, trans E ι (le_max_right p₂.1 q₂.1) q₂.2⟫_ℂ :=
            trans_inner E ι h2 _ _)

lemma innerFun_mk_mk (m : ℕ) (x y : E m) :
    innerFun (E := E) (ι := ι) (mk m x) (mk m y) = ⟪x, y⟫_ℂ := by
  change ⟪trans E ι (le_max_left m m) x, trans E ι (le_max_right m m) y⟫_ℂ = ⟪x, y⟫_ℂ
  exact trans_inner E ι (le_max_left m m) x y

/-- `InnerProductSpace.Core` structure on `InductivePreHilbert E ι`. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℂ (InductivePreHilbert E ι) where
  inner := innerFun
  conj_inner_symm a b := by
    refine Quotient.inductionOn₂ a b ?_
    rintro ⟨m, x⟩ ⟨n, y⟩
    change conj (innerFun (mk n y) (mk m x)) = innerFun (mk m x) (mk n y)
    rw [← mk_trans (le_max_left m n) x, ← mk_trans (le_max_right m n) y,
      innerFun_mk_mk, innerFun_mk_mk, inner_conj_symm]
  re_inner_nonneg a := by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change 0 ≤ RCLike.re (innerFun (mk m x) (mk m x))
    rw [innerFun_mk_mk]
    exact inner_self_nonneg
  definite a ha := by
    refine Quotient.inductionOn a (fun p hp => ?_) ha
    rcases p with ⟨m, x⟩
    change innerFun (mk m x) (mk m x) = 0 at hp
    rw [innerFun_mk_mk, inner_self_eq_zero] at hp
    change mk m x = 0
    rw [hp, mk_zero]
  add_left a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    rintro ⟨m, x⟩ ⟨n, y⟩ ⟨k, z⟩
    let N := max (max m n) k
    have hm : m ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn : n ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    have hk : k ≤ N := le_max_right _ _
    change innerFun (mk m x + mk n y) (mk k z) =
      innerFun (mk m x) (mk k z) + innerFun (mk n y) (mk k z)
    rw [← mk_trans hm x, ← mk_trans hn y, ← mk_trans hk z, mk_add,
      innerFun_mk_mk, innerFun_mk_mk, innerFun_mk_mk, inner_add_left]
  smul_left a b c := by
    refine Quotient.inductionOn₂ a b ?_
    rintro ⟨m, x⟩ ⟨n, y⟩
    change innerFun (c • mk m x) (mk n y) = conj c * innerFun (mk m x) (mk n y)
    rw [← mk_trans (le_max_left m n) x, ← mk_trans (le_max_right m n) y,
      smul_mk, innerFun_mk_mk, innerFun_mk_mk, inner_smul_left]

instance instNormedAddCommGroup : NormedAddCommGroup (InductivePreHilbert E ι) :=
  (innerCore (E := E) (ι := ι)).toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℂ (InductivePreHilbert E ι) :=
  InnerProductSpace.ofCore (innerCore (E := E) (ι := ι)).toCore

@[simp]
lemma inner_mk_mk (m : ℕ) (x y : E m) :
    ⟪mk (E := E) (ι := ι) m x, mk (E := E) (ι := ι) m y⟫_ℂ = ⟪x, y⟫_ℂ :=
  innerFun_mk_mk m x y

@[simp]
lemma norm_mk (m : ℕ) (x : E m) : ‖mk (E := E) (ι := ι) m x‖ = ‖x‖ := by
  have h1 : ‖mk (E := E) (ι := ι) m x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_mk_mk]
  nlinarith [norm_nonneg (mk (E := E) (ι := ι) m x), norm_nonneg x]

end InductivePreHilbert

/-- Canonical isometric embedding `E m →ₗᵢ[ℂ] InductivePreHilbert E ι`. -/
def preEmbed (m : ℕ) : E m →ₗᵢ[ℂ] InductivePreHilbert E ι where
  toFun := InductivePreHilbert.mk m
  map_add' x y := (InductivePreHilbert.mk_add m x y).symm
  map_smul' c x := (InductivePreHilbert.smul_mk c m x).symm
  norm_map' x := InductivePreHilbert.norm_mk m x

@[simp]
lemma preEmbed_apply (m : ℕ) (x : E m) :
    preEmbed E ι m x = InductivePreHilbert.mk m x := rfl

@[simp]
lemma preEmbed_trans {m n : ℕ} (h : m ≤ n) (x : E m) :
    preEmbed E ι n (trans E ι h x) = preEmbed E ι m x :=
  InductivePreHilbert.mk_trans h x

@[simp]
lemma preEmbed_ι (m : ℕ) (x : E m) :
    preEmbed E ι (m + 1) (ι m x) = preEmbed E ι m x :=
  InductivePreHilbert.mk_ι m x

/-! ## 3. Hilbert Space Completion `InductiveHilbert` and Subspace Properties -/

/-- The inductive limit Hilbert space: completion of `InductivePreHilbert E ι`. -/
abbrev InductiveHilbert : Type u :=
  UniformSpace.Completion (InductivePreHilbert E ι)

/-- Canonical isometric embedding `E m →ₗᵢ[ℂ] InductiveHilbert E ι`. -/
def embed (m : ℕ) : E m →ₗᵢ[ℂ] InductiveHilbert E ι :=
  UniformSpace.Completion.toComplₗᵢ.comp (preEmbed E ι m)

@[simp]
lemma embed_apply (m : ℕ) (x : E m) :
    embed E ι m x = (preEmbed E ι m x : InductiveHilbert E ι) := rfl

@[simp]
lemma embed_trans {m n : ℕ} (h : m ≤ n) (x : E m) :
    embed E ι n (trans E ι h x) = embed E ι m x := by
  simp [embed_apply]

@[simp]
lemma embed_ι (m : ℕ) (x : E m) :
    embed E ι (m + 1) (ι m x) = embed E ι m x := by
  simp [embed_apply]

lemma embed_inner (m : ℕ) (x y : E m) :
    ⟪embed E ι m x, embed E ι m y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (embed E ι m).inner_map_map x y

lemma embed_norm (m : ℕ) (x : E m) :
    ‖embed E ι m x‖ = ‖x‖ :=
  (embed E ι m).norm_map x

/-- The image of `E m` inside `InductiveHilbert E ι` as a submodule. -/
def embedSubmodule (m : ℕ) : Submodule ℂ (InductiveHilbert E ι) :=
  (embed E ι m).toLinearMap.range

lemma embedSubmodule_mono : ∀ m, embedSubmodule E ι m ≤ embedSubmodule E ι (m + 1) := by
  intro m y hy
  rcases hy with ⟨x, rfl⟩
  exact ⟨ι m x, embed_ι E ι m x⟩

lemma embedSubmodule_monotone : Monotone (embedSubmodule E ι) :=
  monotone_nat_of_le_succ (embedSubmodule_mono E ι)

lemma embedSubmodule_fin [∀ m, FiniteDimensional ℂ (E m)] :
    ∀ m, FiniteDimensional ℂ (embedSubmodule E ι m) := fun m =>
  Module.Finite.range (embed E ι m).toLinearMap

lemma embedSubmodule_dense :
    (⨆ m, embedSubmodule E ι m).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hsub : Set.range ((↑) : InductivePreHilbert E ι → InductiveHilbert E ι) ⊆
      ((⨆ m, embedSubmodule E ι m : Submodule ℂ (InductiveHilbert E ι)) : Set (InductiveHilbert E ι)) := by
    rintro _ ⟨a, rfl⟩
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    have hx : embed E ι m x ∈ embedSubmodule E ι m := ⟨x, rfl⟩
    exact Submodule.mem_iSup_of_mem m hx
  have hcl := closure_mono hsub
  rw [UniformSpace.Completion.denseRange_coe.closure_eq] at hcl
  exact hcl (Set.mem_univ v)

/-- Density induction principle for continuous linear maps on `InductiveHilbert E ι` agreeing
on all `E j` for `j ≥ m₀`. -/
lemma eq_of_eq_on_embed_ge {m₀ : ℕ}
    {S₁ S₂ : InductiveHilbert E ι →L[ℂ] InductiveHilbert E ι}
    (h : ∀ j, m₀ ≤ j → ∀ x : E j, S₁ (embed E ι j x) = S₂ (embed E ι j x)) :
    S₁ = S₂ := by
  ext v
  refine UniformSpace.Completion.induction_on v
    (isClosed_eq S₁.continuous S₂.continuous) ?_
  intro a
  refine Quotient.inductionOn a ?_
  rintro ⟨j, x⟩
  let k := max m₀ j
  have hjk : j ≤ k := le_max_right m₀ j
  have hmk : m₀ ≤ k := le_max_left m₀ j
  change S₁ (embed E ι j x) = S₂ (embed E ι j x)
  rw [← embed_trans E ι hjk x]
  exact h k hmk (trans E ι hjk x)

lemma eq_of_eq_on_embed {S₁ S₂ : InductiveHilbert E ι →L[ℂ] InductiveHilbert E ι}
    (h : ∀ j, ∀ x : E j, S₁ (embed E ι j x) = S₂ (embed E ι j x)) :
    S₁ = S₂ :=
  eq_of_eq_on_embed_ge E ι (m₀ := 0) (fun j _ x => h j x)

/-- The inductive limit of finite-dimensional complex inner product spaces is separable. -/
instance InductiveHilbert.separableSpace [∀ m, FiniteDimensional ℂ (E m)] :
    TopologicalSpace.SeparableSpace (InductiveHilbert E ι) := by
  have hdense_each : ∀ m, ∃ s : Set (E m), s.Countable ∧ Dense s := fun m =>
    TopologicalSpace.exists_countable_dense (E m)
  choose s hs_count hs_dense using hdense_each
  refine ⟨⟨⋃ m, (embed E ι m) '' (s m), ?_, ?_⟩⟩
  · exact Set.countable_iUnion (fun m => (hs_count m).image _)
  · rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_forall
    intro v
    have hv : v ∈ closure (Set.range ((↑) : InductivePreHilbert E ι → InductiveHilbert E ι)) :=
      UniformSpace.Completion.denseRange_coe v
    refine closure_minimal ?_ isClosed_closure hv
    rintro _ ⟨a, rfl⟩
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    have hx_cl : embed E ι m x ∈ closure ((embed E ι m) '' (s m)) := by
      have h1 : x ∈ closure (s m) := (hs_dense m) x
      exact image_closure_subset_closure_image (embed E ι m).continuous ⟨x, h1, rfl⟩
    exact closure_mono (Set.subset_iUnion (fun k => (embed E ι k) '' (s k)) m) hx_cl

/-- If the dimensions of `E m` are unbounded, `InductiveHilbert E ι` is infinite-dimensional. -/
theorem InductiveHilbert.not_finiteDimensional [∀ m, FiniteDimensional ℂ (E m)]
    (hgrow : ∀ N : ℕ, ∃ m : ℕ, N ≤ Module.finrank ℂ (E m)) :
    ¬ FiniteDimensional ℂ (InductiveHilbert E ι) := by
  intro hfin
  obtain ⟨m, hm⟩ := hgrow (Module.finrank ℂ (InductiveHilbert E ι) + 1)
  have hle : Module.finrank ℂ (E m) ≤ Module.finrank ℂ (InductiveHilbert E ι) :=
    LinearMap.finrank_le_finrank_of_injective (embed E ι m).injective
  omega

/-! ## 4. Compatible Operator Extension (`extendOperator`) -/

section ExtendOperator

variable {E ι}

lemma compat_trans {m₀ : ℕ}
    (T : ∀ j, m₀ ≤ j → E j →L[ℂ] E j)
    (hcompat : ∀ j (hj : m₀ ≤ j) (x : E j),
      T (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T j hj x))
    {j k : ℕ} (hj : m₀ ≤ j) (hjk : j ≤ k) (x : E j) :
    T k (hj.trans hjk) (trans E ι hjk x) = trans E ι hjk (T j hj x) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [trans_succ_apply E ι hk, hcompat k (hj.trans hk), ih, trans_succ_apply E ι hk]

/-- Algebraic pre-extension of a compatible uniformly bounded tail family of operators to
`InductivePreHilbert E ι`. -/
def preExtendOperator {m₀ : ℕ} {M : ℝ}
    (T : ∀ j, m₀ ≤ j → E j →L[ℂ] E j)
    (hcompat : ∀ j (hj : m₀ ≤ j) (x : E j),
      T (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T j hj x))
    (hbound : ∀ j (hj : m₀ ≤ j), ‖T j hj‖ ≤ M) :
    InductivePreHilbert E ι →L[ℂ] InductivePreHilbert E ι :=
  let toFun : InductivePreHilbert E ι → InductivePreHilbert E ι :=
    Quotient.lift
      (fun p : Σ m : ℕ, E m =>
        InductivePreHilbert.mk (max m₀ p.1)
          (T (max m₀ p.1) (le_max_left m₀ p.1) (trans E ι (le_max_right m₀ p.1) p.2)))
      (by
        intro p q hpq
        let N := max m₀ (max p.1 q.1)
        have h1 : max m₀ p.1 ≤ N := max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
        have h2 : max m₀ q.1 ≤ N := max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        rw [InductivePreHilbert.mk_eq_mk_iff h1 h2]
        rw [← compat_trans T hcompat (le_max_left m₀ p.1) h1,
          ← compat_trans T hcompat (le_max_left m₀ q.1) h2,
          trans_trans_apply, trans_trans_apply]
        have hpq' := (preEquiv_iff_of_le E ι
          (le_trans (le_max_right m₀ p.1) h1)
          (le_trans (le_max_right m₀ q.1) h2)).mp hpq
        rw [hpq'])
  let f : InductivePreHilbert E ι →ₗ[ℂ] InductivePreHilbert E ι :=
    { toFun := toFun
      map_add' := fun a b => by
        refine Quotient.inductionOn₂ a b ?_
        rintro ⟨m, x⟩ ⟨n, y⟩
        let N := max m₀ (max m n)
        have hmN : m ≤ N := le_trans (le_max_left m n) (le_max_right m₀ _)
        have hnN : n ≤ N := le_trans (le_max_right m n) (le_max_right m₀ _)
        have hmnN : max m n ≤ N := le_max_right m₀ _
        have h1 : max m₀ (max m n) ≤ N := le_refl N
        have h2 : max m₀ m ≤ N := max_le (le_max_left _ _) hmN
        have h3 : max m₀ n ≤ N := max_le (le_max_left _ _) hnN
        change toFun (InductivePreHilbert.mk m x + InductivePreHilbert.mk n y) =
          toFun (InductivePreHilbert.mk m x) + toFun (InductivePreHilbert.mk n y)
        rw [InductivePreHilbert.mk_add_mk]
        dsimp only [toFun]
        change InductivePreHilbert.mk (max m₀ (max m n))
            (T (max m₀ (max m n)) (le_max_left _ _)
              (trans E ι (le_max_right _ _) (trans E ι (le_max_left m n) x + trans E ι (le_max_right m n) y))) =
          InductivePreHilbert.mk (max m₀ m) (T (max m₀ m) (le_max_left _ _) (trans E ι (le_max_right _ _) x)) +
          InductivePreHilbert.mk (max m₀ n) (T (max m₀ n) (le_max_left _ _) (trans E ι (le_max_right _ _) y))
        rw [← InductivePreHilbert.mk_trans h2, ← InductivePreHilbert.mk_trans h3,
          InductivePreHilbert.mk_add,
          ← compat_trans T hcompat (le_max_left m₀ m) h2,
          ← compat_trans T hcompat (le_max_left m₀ n) h3,
          trans_trans_apply, trans_trans_apply]
        rw [InductivePreHilbert.mk_eq_mk_iff h1 (le_refl N)]
        dsimp only [N]
        simp [map_add]
      map_smul' := fun c a => by
        refine Quotient.inductionOn a ?_
        rintro ⟨m, x⟩
        change toFun (c • InductivePreHilbert.mk m x) = c • toFun (InductivePreHilbert.mk m x)
        rw [InductivePreHilbert.smul_mk]
        dsimp only [toFun]
        change InductivePreHilbert.mk (max m₀ m)
            (T (max m₀ m) (le_max_left _ _) (trans E ι (le_max_right _ _) (c • x))) =
          c • InductivePreHilbert.mk (max m₀ m)
            (T (max m₀ m) (le_max_left _ _) (trans E ι (le_max_right _ _) x))
        rw [InductivePreHilbert.smul_mk, map_smul, map_smul] }
  f.mkContinuous M (fun a => by
    refine Quotient.inductionOn a ?_
    rintro ⟨m, x⟩
    change ‖InductivePreHilbert.mk (max m₀ m)
        (T (max m₀ m) (le_max_left m₀ m) (trans E ι (le_max_right m₀ m) x))‖ ≤
      M * ‖InductivePreHilbert.mk (E := E) (ι := ι) m x‖
    rw [InductivePreHilbert.norm_mk, InductivePreHilbert.norm_mk]
    calc ‖T (max m₀ m) (le_max_left m₀ m) (trans E ι (le_max_right m₀ m) x)‖
        ≤ ‖T (max m₀ m) (le_max_left m₀ m)‖ * ‖trans E ι (le_max_right m₀ m) x‖ :=
          le_opNorm _ _
      _ ≤ M * ‖trans E ι (le_max_right m₀ m) x‖ :=
          mul_le_mul_of_nonneg_right (hbound (max m₀ m) (le_max_left m₀ m)) (norm_nonneg _)
      _ = M * ‖x‖ := by rw [trans_norm])

lemma preExtendOperator_apply_mk_ge {m₀ : ℕ} {M : ℝ}
    (T : ∀ j, m₀ ≤ j → E j →L[ℂ] E j)
    (hcompat : ∀ j (hj : m₀ ≤ j) (x : E j),
      T (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T j hj x))
    (hbound : ∀ j (hj : m₀ ≤ j), ‖T j hj‖ ≤ M)
    {j : ℕ} (hj : m₀ ≤ j) (x : E j) :
    preExtendOperator T hcompat hbound (preEmbed E ι j x) =
      preEmbed E ι j (T j hj x) := by
  change InductivePreHilbert.mk (max m₀ j)
      (T (max m₀ j) (le_max_left m₀ j) (trans E ι (le_max_right m₀ j) x)) =
    InductivePreHilbert.mk j (T j hj x)
  have hmax : max m₀ j = j := max_eq_right hj
  rw [InductivePreHilbert.mk_eq_mk_iff (le_of_eq hmax) (le_refl j)]
  have hcompat' := compat_trans T hcompat hj (le_max_right m₀ j) x
  have h1 : trans E ι (le_of_eq hmax) (T (max m₀ j) (le_max_left m₀ j) (trans E ι (le_max_right m₀ j) x)) =
      trans E ι (le_of_eq hmax) (trans E ι (le_max_right m₀ j) (T j hj x)) := by
    congr 1
  rw [h1, trans_trans_apply, trans_refl_apply]

lemma norm_preExtendOperator_apply_le {m₀ : ℕ} {M : ℝ}
    (T : ∀ j, m₀ ≤ j → E j →L[ℂ] E j)
    (hcompat : ∀ j (hj : m₀ ≤ j) (x : E j),
      T (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T j hj x))
    (hbound : ∀ j (hj : m₀ ≤ j), ‖T j hj‖ ≤ M)
    (a : InductivePreHilbert E ι) :
    ‖preExtendOperator T hcompat hbound a‖ ≤ M * ‖a‖ := by
  refine Quotient.inductionOn a ?_
  rintro ⟨m, x⟩
  change ‖InductivePreHilbert.mk (max m₀ m)
      (T (max m₀ m) (le_max_left m₀ m) (trans E ι (le_max_right m₀ m) x))‖ ≤
    M * ‖InductivePreHilbert.mk (E := E) (ι := ι) m x‖
  rw [InductivePreHilbert.norm_mk, InductivePreHilbert.norm_mk]
  calc ‖T (max m₀ m) (le_max_left m₀ m) (trans E ι (le_max_right m₀ m) x)‖
      ≤ ‖T (max m₀ m) (le_max_left m₀ m)‖ * ‖trans E ι (le_max_right m₀ m) x‖ :=
        le_opNorm _ _
    _ ≤ M * ‖trans E ι (le_max_right m₀ m) x‖ :=
        mul_le_mul_of_nonneg_right (hbound (max m₀ m) (le_max_left m₀ m)) (norm_nonneg _)
    _ = M * ‖x‖ := by rw [trans_norm]

/-- Extension of a compatible uniformly bounded tail family of operators
`T : ∀ j ≥ m₀, E j →L[ℂ] E j` to a bounded operator on `InductiveHilbert E ι`. -/
def extendOperator {m₀ : ℕ} {M : ℝ} (_hM : 0 ≤ M)
    (T : ∀ j, m₀ ≤ j → E j →L[ℂ] E j)
    (hcompat : ∀ j (hj : m₀ ≤ j) (x : E j),
      T (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T j hj x))
    (hbound : ∀ j (hj : m₀ ≤ j), ‖T j hj‖ ≤ M) :
    InductiveHilbert E ι →L[ℂ] InductiveHilbert E ι :=
  (preExtendOperator T hcompat hbound).completion

lemma extendOperator_apply_embed {m₀ : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (T : ∀ j, m₀ ≤ j → E j →L[ℂ] E j)
    (hcompat : ∀ j (hj : m₀ ≤ j) (x : E j),
      T (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T j hj x))
    (hbound : ∀ j (hj : m₀ ≤ j), ‖T j hj‖ ≤ M)
    (j : ℕ) (hj : m₀ ≤ j) (x : E j) :
    extendOperator hM T hcompat hbound (embed E ι j x) = embed E ι j (T j hj x) := by
  rw [embed_apply, extendOperator, ContinuousLinearMap.completion_apply_coe,
    preExtendOperator_apply_mk_ge, embed_apply]

lemma norm_extendOperator_le {m₀ : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (T : ∀ j, m₀ ≤ j → E j →L[ℂ] E j)
    (hcompat : ∀ j (hj : m₀ ≤ j) (x : E j),
      T (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T j hj x))
    (hbound : ∀ j (hj : m₀ ≤ j), ‖T j hj‖ ≤ M) :
    ‖extendOperator hM T hcompat hbound‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM (fun v => ?_)
  refine UniformSpace.Completion.induction_on v
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a
  rw [extendOperator, ContinuousLinearMap.completion_apply_coe,
    UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  exact norm_preExtendOperator_apply_le T hcompat hbound a

lemma extendOperator_unique {m₀ : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (T : ∀ j, m₀ ≤ j → E j →L[ℂ] E j)
    (hcompat : ∀ j (hj : m₀ ≤ j) (x : E j),
      T (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T j hj x))
    (hbound : ∀ j (hj : m₀ ≤ j), ‖T j hj‖ ≤ M)
    {S : InductiveHilbert E ι →L[ℂ] InductiveHilbert E ι}
    (hS : ∀ j (hj : m₀ ≤ j) (x : E j), S (embed E ι j x) = embed E ι j (T j hj x)) :
    S = extendOperator hM T hcompat hbound :=
  eq_of_eq_on_embed_ge E ι (fun j hj x => by
    rw [hS j hj x, extendOperator_apply_embed])

lemma extendOperator_sub {m₀ : ℕ} {M₁ M₂ M : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM : 0 ≤ M)
    {T₁ T₂ : ∀ j, m₀ ≤ j → E j →L[ℂ] E j}
    (hc₁ : ∀ j (hj : m₀ ≤ j) (x : E j), T₁ (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T₁ j hj x))
    (hc₂ : ∀ j (hj : m₀ ≤ j) (x : E j), T₂ (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T₂ j hj x))
    (hb₁ : ∀ j (hj : m₀ ≤ j), ‖T₁ j hj‖ ≤ M₁)
    (hb₂ : ∀ j (hj : m₀ ≤ j), ‖T₂ j hj‖ ≤ M₂)
    (hb : ∀ j (hj : m₀ ≤ j), ‖T₁ j hj - T₂ j hj‖ ≤ M) :
    extendOperator hM₁ T₁ hc₁ hb₁ - extendOperator hM₂ T₂ hc₂ hb₂ =
      extendOperator hM (fun j hj => T₁ j hj - T₂ j hj)
        (fun j hj x => by simp [hc₁ j hj x, hc₂ j hj x]) hb := by
  refine extendOperator_unique hM _ _ hb (fun j hj x => ?_)
  change extendOperator hM₁ T₁ hc₁ hb₁ (embed E ι j x) -
      extendOperator hM₂ T₂ hc₂ hb₂ (embed E ι j x) =
    embed E ι j (T₁ j hj x - T₂ j hj x)
  rw [extendOperator_apply_embed hM₁ T₁ hc₁ hb₁ j hj x,
    extendOperator_apply_embed hM₂ T₂ hc₂ hb₂ j hj x, map_sub]

lemma extendOperator_comp {m₀ : ℕ} {M₁ M₂ M : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM : 0 ≤ M)
    {T₁ T₂ : ∀ j, m₀ ≤ j → E j →L[ℂ] E j}
    (hc₁ : ∀ j (hj : m₀ ≤ j) (x : E j), T₁ (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T₁ j hj x))
    (hc₂ : ∀ j (hj : m₀ ≤ j) (x : E j), T₂ (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T₂ j hj x))
    (hb₁ : ∀ j (hj : m₀ ≤ j), ‖T₁ j hj‖ ≤ M₁)
    (hb₂ : ∀ j (hj : m₀ ≤ j), ‖T₂ j hj‖ ≤ M₂)
    (hb : ∀ j (hj : m₀ ≤ j), ‖(T₁ j hj).comp (T₂ j hj)‖ ≤ M) :
    (extendOperator hM₁ T₁ hc₁ hb₁).comp (extendOperator hM₂ T₂ hc₂ hb₂) =
      extendOperator hM (fun j hj => (T₁ j hj).comp (T₂ j hj))
        (fun j hj x => by simp [hc₁ j hj, hc₂ j hj]) hb := by
  refine extendOperator_unique hM _ _ hb (fun j hj x => ?_)
  change extendOperator hM₁ T₁ hc₁ hb₁ (extendOperator hM₂ T₂ hc₂ hb₂ (embed E ι j x)) =
    embed E ι j (T₁ j hj (T₂ j hj x))
  rw [extendOperator_apply_embed hM₂ T₂ hc₂ hb₂ j hj x,
    extendOperator_apply_embed hM₁ T₁ hc₁ hb₁ j hj (T₂ j hj x)]

lemma extendOperator_pow_apply_embed {m₀ : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (T : ∀ j, m₀ ≤ j → E j →L[ℂ] E j)
    (hcompat : ∀ j (hj : m₀ ≤ j) (x : E j),
      T (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T j hj x))
    (hbound : ∀ j (hj : m₀ ≤ j), ‖T j hj‖ ≤ M)
    (n : ℕ) (j : ℕ) (hj : m₀ ≤ j) (x : E j) :
    ((extendOperator hM T hcompat hbound) ^ n) (embed E ι j x) =
      embed E ι j (((T j hj) ^ n) x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change extendOperator hM T hcompat hbound
        (((extendOperator hM T hcompat hbound) ^ k) (embed E ι j x)) =
      embed E ι j ((T j hj) (((T j hj) ^ k) x))
    rw [ih, extendOperator_apply_embed hM T hcompat hbound j hj]

lemma extendOperator_aeval_apply_embed {m₀ : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (T : ∀ j, m₀ ≤ j → E j →L[ℂ] E j)
    (hcompat : ∀ j (hj : m₀ ≤ j) (x : E j),
      T (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T j hj x))
    (hbound : ∀ j (hj : m₀ ≤ j), ‖T j hj‖ ≤ M)
    (p : Polynomial ℂ) (j : ℕ) (hj : m₀ ≤ j) (x : E j) :
    (Polynomial.aeval (extendOperator hM T hcompat hbound) p) (embed E ι j x) =
      embed E ι j ((Polynomial.aeval (T j hj) p) x) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [extendOperator_pow_apply_embed hM T hcompat hbound k j hj x]

/-- If `T` and `S` are compatible tail families that are mutual inverses on every `E j` (`j ≥ m₀`),
then `extendOperator T` is a unit with inverse `extendOperator S`. -/
def extendOperator_unit {m₀ : ℕ} {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (T S : ∀ j, m₀ ≤ j → E j →L[ℂ] E j)
    (hcT : ∀ j (hj : m₀ ≤ j) (x : E j), T (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T j hj x))
    (hcS : ∀ j (hj : m₀ ≤ j) (x : E j), S (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (S j hj x))
    (hbT : ∀ j (hj : m₀ ≤ j), ‖T j hj‖ ≤ M)
    (hbS : ∀ j (hj : m₀ ≤ j), ‖S j hj‖ ≤ B)
    (hTS : ∀ j (hj : m₀ ≤ j), T j hj * S j hj = 1)
    (hST : ∀ j (hj : m₀ ≤ j), S j hj * T j hj = 1) :
    (InductiveHilbert E ι →L[ℂ] InductiveHilbert E ι)ˣ where
  val := extendOperator hM T hcT hbT
  inv := extendOperator hB S hcS hbS
  val_inv := by
    refine eq_of_eq_on_embed_ge E ι (m₀ := m₀) (fun j hj x => ?_)
    change extendOperator hM T hcT hbT (extendOperator hB S hcS hbS (embed E ι j x)) = embed E ι j x
    rw [extendOperator_apply_embed hB S hcS hbS j hj x,
      extendOperator_apply_embed hM T hcT hbT j hj (S j hj x)]
    have h := congrArg (fun f : E j →L[ℂ] E j => f x) (hTS j hj)
    exact congrArg (embed E ι j) h
  inv_val := by
    refine eq_of_eq_on_embed_ge E ι (m₀ := m₀) (fun j hj x => ?_)
    change extendOperator hB S hcS hbS (extendOperator hM T hcT hbT (embed E ι j x)) = embed E ι j x
    rw [extendOperator_apply_embed hM T hcT hbT j hj x,
      extendOperator_apply_embed hB S hcS hbS j hj (T j hj x)]
    have h := congrArg (fun f : E j →L[ℂ] E j => f x) (hST j hj)
    exact congrArg (embed E ι j) h

lemma extendOperator_adjoint_apply_embed [∀ m, CompleteSpace (E m)]
    {m₀ : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (T : ∀ j, m₀ ≤ j → E j →L[ℂ] E j)
    (hcompat : ∀ j (hj : m₀ ≤ j) (x : E j),
      T (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T j hj x))
    (hadj : ∀ j (hj : m₀ ≤ j) (x : E j),
      (ContinuousLinearMap.adjoint (T (j + 1) (Nat.le_succ_of_le hj))) (ι j x) =
        ι j ((ContinuousLinearMap.adjoint (T j hj)) x))
    (hbound : ∀ j (hj : m₀ ≤ j), ‖T j hj‖ ≤ M)
    (j : ℕ) (hj : m₀ ≤ j) (x : E j) :
    (ContinuousLinearMap.adjoint (extendOperator hM T hcompat hbound)) (embed E ι j x) =
      embed E ι j ((ContinuousLinearMap.adjoint (T j hj)) x) := by
  let S := extendOperator hM T hcompat hbound
  refine ext_inner_right ℂ (fun v => ?_)
  refine UniformSpace.Completion.induction_on v
    (isClosed_eq (Continuous.inner continuous_const continuous_id)
      (Continuous.inner continuous_const continuous_id)) ?_
  intro a
  refine Quotient.inductionOn a ?_
  rintro ⟨k, y⟩
  change ⟪(ContinuousLinearMap.adjoint S) (embed E ι j x), embed E ι k y⟫_ℂ =
    ⟪embed E ι j ((ContinuousLinearMap.adjoint (T j hj)) x), embed E ι k y⟫_ℂ
  let N := max j k
  have hjN : j ≤ N := le_max_left j k
  have hkN : k ≤ N := le_max_right j k
  have hmN : m₀ ≤ N := hj.trans hjN
  calc ⟪(ContinuousLinearMap.adjoint S) (embed E ι j x), embed E ι k y⟫_ℂ
      = ⟪embed E ι j x, S (embed E ι k y)⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_left S (embed E ι k y) (embed E ι j x)
    _ = ⟪embed E ι N (trans E ι hjN x), S (embed E ι N (trans E ι hkN y))⟫_ℂ := by
        rw [embed_trans E ι hjN x, embed_trans E ι hkN y]
    _ = ⟪embed E ι N (trans E ι hjN x), embed E ι N (T N hmN (trans E ι hkN y))⟫_ℂ := by
        rw [extendOperator_apply_embed hM T hcompat hbound N hmN (trans E ι hkN y)]
    _ = ⟪trans E ι hjN x, T N hmN (trans E ι hkN y)⟫_ℂ := embed_inner E ι N _ _
    _ = ⟪(ContinuousLinearMap.adjoint (T N hmN)) (trans E ι hjN x), trans E ι hkN y⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left (T N hmN) (trans E ι hkN y) (trans E ι hjN x)).symm
    _ = ⟪trans E ι hjN ((ContinuousLinearMap.adjoint (T j hj)) x), trans E ι hkN y⟫_ℂ := by
        rw [compat_trans (fun i hi => ContinuousLinearMap.adjoint (T i hi)) hadj hj hjN x]
    _ = ⟪embed E ι N (trans E ι hjN ((ContinuousLinearMap.adjoint (T j hj)) x)),
          embed E ι N (trans E ι hkN y)⟫_ℂ := (embed_inner E ι N _ _).symm
    _ = ⟪embed E ι j ((ContinuousLinearMap.adjoint (T j hj)) x), embed E ι k y⟫_ℂ := by
        rw [embed_trans E ι hjN, embed_trans E ι hkN]

lemma extendOperator_adjoint [∀ m, CompleteSpace (E m)]
    {m₀ : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (T : ∀ j, m₀ ≤ j → E j →L[ℂ] E j)
    (hcompat : ∀ j (hj : m₀ ≤ j) (x : E j),
      T (j + 1) (Nat.le_succ_of_le hj) (ι j x) = ι j (T j hj x))
    (hadj : ∀ j (hj : m₀ ≤ j) (x : E j),
      (ContinuousLinearMap.adjoint (T (j + 1) (Nat.le_succ_of_le hj))) (ι j x) =
        ι j ((ContinuousLinearMap.adjoint (T j hj)) x))
    (hbound : ∀ j (hj : m₀ ≤ j), ‖T j hj‖ ≤ M) :
    ContinuousLinearMap.adjoint (extendOperator hM T hcompat hbound) =
      extendOperator hM (fun j hj => ContinuousLinearMap.adjoint (T j hj)) hadj
        (fun j hj => by rw [ContinuousLinearMap.adjoint.norm_map]; exact hbound j hj) :=
  extendOperator_unique hM _ hadj _ (fun j hj x =>
    extendOperator_adjoint_apply_embed hM T hcompat hadj hbound j hj x)

end ExtendOperator

end InductiveSystem

/-! ## 5. Norm Limit and Proposition 6.1 on an Abstract Hilbert Space -/

section PropLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Geometric tail bound for a sequence `δ : ℕ → ℝ` satisfying `δ (m + 1) ≤ δ m / 2`. -/
lemma geometric_decay_le {δ : ℕ → ℝ} (hstep : ∀ m, δ (m + 1) ≤ δ m / 2) (m k : ℕ) :
    δ (m + k) ≤ δ m * (2 : ℝ)⁻¹ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc δ (m + (k + 1)) = δ ((m + k) + 1) := by rw [Nat.add_assoc]
      _ ≤ δ (m + k) / 2 := hstep (m + k)
      _ ≤ (δ m * (2 : ℝ)⁻¹ ^ k) / 2 := by linarith
      _ = δ m * (2 : ℝ)⁻¹ ^ (k + 1) := by ring

/-- Equation (6.3): If `‖R (m + 1) - R m‖ ≤ δ (m + 1)` with `0 ≤ δ m` and `δ (m + 1) ≤ δ m / 2`,
then `R` converges in norm to an operator `A` satisfying `‖A - R m‖ ≤ 2 * δ (m + 1)`.
Moreover, if every `R m` is a contraction, then `A` is a contraction. -/
theorem norm_limit_of_geometric_bound
    (R : ℕ → H →L[ℂ] H) (δ : ℕ → ℝ)
    (hδ_nonneg : ∀ m, 0 ≤ δ m)
    (hδ_half : ∀ m, δ (m + 1) ≤ δ m / 2)
    (hdiff : ∀ m, ‖R (m + 1) - R m‖ ≤ δ (m + 1)) :
    ∃ A : H →L[ℂ] H,
      Tendsto R atTop (nhds A) ∧
      ∀ m, ‖A - R m‖ ≤ 2 * δ (m + 1) := by
  have hsum_bound : ∀ m n : ℕ, ‖R (m + n) - R m‖ ≤ 2 * δ (m + 1) * (1 - (2 : ℝ)⁻¹ ^ n) := by
    intro m n
    induction n with
    | zero => simp
    | succ k ih =>
      have htri : ‖R (m + (k + 1)) - R m‖ ≤ ‖R (m + k + 1) - R (m + k)‖ + ‖R (m + k) - R m‖ := by
        have : R (m + (k + 1)) - R m = (R (m + k + 1) - R (m + k)) + (R (m + k) - R m) := by
          rw [Nat.add_assoc]; abel
        rw [this]
        exact norm_add_le _ _
      have hstep : ‖R (m + k + 1) - R (m + k)‖ ≤ δ (m + 1) * (2 : ℝ)⁻¹ ^ k := by
        calc ‖R (m + k + 1) - R (m + k)‖ ≤ δ (m + k + 1) := hdiff (m + k)
          _ = δ ((m + 1) + k) := by ring_nf
          _ ≤ δ (m + 1) * (2 : ℝ)⁻¹ ^ k := geometric_decay_le hδ_half (m + 1) k
      calc ‖R (m + (k + 1)) - R m‖
          ≤ δ (m + 1) * (2 : ℝ)⁻¹ ^ k + 2 * δ (m + 1) * (1 - (2 : ℝ)⁻¹ ^ k) :=
            htri.trans (add_le_add hstep ih)
        _ = 2 * δ (m + 1) * (1 - (2 : ℝ)⁻¹ ^ (k + 1)) := by ring
  have hbound_le : ∀ m n : ℕ, m ≤ n → ‖R n - R m‖ ≤ 2 * δ (m + 1) := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hpow : 0 ≤ (2 : ℝ)⁻¹ ^ k := by positivity
    have h1 : 1 - (2 : ℝ)⁻¹ ^ k ≤ 1 := by linarith
    calc ‖R (m + k) - R m‖ ≤ 2 * δ (m + 1) * (1 - (2 : ℝ)⁻¹ ^ k) := hsum_bound m k
      _ ≤ 2 * δ (m + 1) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith [hδ_nonneg (m + 1)])
      _ = 2 * δ (m + 1) := mul_one _
  have hδ_zero : Tendsto (fun m => 2 * δ (m + 1)) atTop (nhds 0) := by
    have hpow : Tendsto (fun m : ℕ => 2 * (δ 1 * (2 : ℝ)⁻¹ ^ m)) atTop (nhds (2 * (δ 1 * 0))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_mul _
    rw [mul_zero, mul_zero] at hpow
    refine squeeze_zero (fun m => by linarith [hδ_nonneg (m + 1)]) (fun m => ?_) hpow
    have := geometric_decay_le hδ_half 1 m
    rw [add_comm] at this
    linarith
  have hcauchy : CauchySeq R := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hδ_zero) (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hNlt : 2 * δ (N + 1) < ε / 2 := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hδ_nonneg (N + 1)])] at this
      exact this
    calc dist (R m) (R n) ≤ dist (R m) (R N) + dist (R N) (R n) := dist_triangle _ _ _
      _ = ‖R m - R N‖ + ‖R n - R N‖ := by rw [dist_eq_norm, dist_comm (R N), dist_eq_norm]
      _ ≤ 2 * δ (N + 1) + 2 * δ (N + 1) := add_le_add (hbound_le N m hm) (hbound_le N n hn)
      _ < ε / 2 + ε / 2 := add_lt_add hNlt hNlt
      _ = ε := add_halves ε
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨A, hA, fun m => ?_⟩
  have hlim : Tendsto (fun n => ‖R n - R m‖) atTop (nhds ‖A - R m‖) :=
    (hA.sub tendsto_const_nhds).norm
  exact le_of_tendsto hlim (eventually_atTop.mpr ⟨m, fun n hn => hbound_le m n hn⟩)

omit [CompleteSpace H] in
lemma isContraction_of_tendsto {R : ℕ → H →L[ℂ] H} {A : H →L[ℂ] H}
    (hlim : Tendsto R atTop (nhds A)) (hR : ∀ m, IsContraction (R m)) :
    IsContraction A :=
  le_of_tendsto hlim.norm (Eventually.of_forall hR)

/-- Proposition 6.1 (Part 1): `σ(A) ⊆ K` from approximate resolvent bounds via Neumann series. -/
theorem spectrum_subset_of_resolvent_approx
    {R : ℕ → H →L[ℂ] H} {A : H →L[ℂ] H} {K : Set ℂ}
    (hres : ∀ z ∉ K, ∃ (m : ℕ) (B : ℝ) (u : (H →L[ℂ] H)ˣ),
      0 < B ∧
      (u : H →L[ℂ] H) = z • (1 : H →L[ℂ] H) - R m ∧
      ‖(↑u⁻¹ : H →L[ℂ] H)‖ ≤ B ∧
      B * ‖A - R m‖ < 1) :
    spectrum ℂ A ⊆ K := by
  intro z hz
  by_contra hzK
  obtain ⟨m, B, u, hB, hu, huinv, hsmall⟩ := hres z hzK
  by_cases hnt : Nontrivial (H →L[ℂ] H)
  · have hpos : 0 < ‖(↑u⁻¹ : H →L[ℂ] H)‖ := Units.norm_pos u⁻¹
    have hlt : ‖R m - A‖ < ‖(↑u⁻¹ : H →L[ℂ] H)‖⁻¹ := by
      rw [norm_sub_rev, inv_eq_one_div, lt_div_iff₀' hpos]
      calc ‖(↑u⁻¹ : H →L[ℂ] H)‖ * ‖A - R m‖
          ≤ B * ‖A - R m‖ := mul_le_mul_of_nonneg_right huinv (norm_nonneg _)
        _ < 1 := hsmall
    have hunit : IsUnit ((u : H →L[ℂ] H) + (R m - A)) := (u.add (R m - A) hlt).isUnit
    have heq : (u : H →L[ℂ] H) + (R m - A) = algebraMap ℂ (H →L[ℂ] H) z - A := by
      rw [hu, Algebra.algebraMap_eq_smul_one]
      abel
    rw [heq] at hunit
    exact hz hunit
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact hz (isUnit_of_subsingleton _)

omit [CompleteSpace H] in
/-- Weak-nullness of an orthonormal sequence in a Hilbert space (from Bessel's inequality). -/
lemma Orthonormal.tendsto_inner_zero {u : ℕ → H} (hu : Orthonormal ℂ u) (v : H) :
    Tendsto (fun m : ℕ => ‖⟪v, u m⟫_ℂ‖ ^ 2) atTop (nhds 0) := by
  have hsum : Summable (fun m : ℕ => ‖⟪u m, v⟫_ℂ‖ ^ 2) := hu.inner_products_summable v
  have hlim : Tendsto (fun m : ℕ => ‖⟪u m, v⟫_ℂ‖ ^ 2) atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  simpa [norm_inner_symm] using hlim

/-- Proposition 6.1 (Part 2): If `u` is an orthonormal Weyl sequence for `A` at `λ`, then
`λ ∈ σ_e(A)`. -/
theorem subset_essentialSpectrum_of_orthonormal_weyl
    {A : H →L[ℂ] H} {lam : ℂ} {u : ℕ → H}
    (hu : Orthonormal ℂ u)
    (hweyl : Tendsto (fun m : ℕ => ‖(A - lam • ContinuousLinearMap.id ℂ H) (u m)‖) atTop (nhds 0)) :
    lam ∈ essentialSpectrum A := by
  intro hfred
  set S : H →L[ℂ] H := A - lam • ContinuousLinearMap.id ℂ H
  obtain ⟨pkg⟩ := hfred.nonempty_fredholmPackage
  have : FiniteDimensional ℂ pkg.decDom.X₀ := pkg.decDom.finite_X₀
  let Q : H →L[ℂ] pkg.decDom.X₀ :=
    pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm
  -- Show ‖Q (u m)‖ → 0 using an orthonormal basis of the finite-dimensional subspace X₀
  have hQ_sq : Tendsto (fun m : ℕ => ‖Q (u m)‖ ^ 2) atTop (nhds 0) := by
    let b := stdOrthonormalBasis ℂ pkg.decDom.X₀
    have hnorm_eq : ∀ m, ‖Q (u m)‖ ^ 2 = ∑ i, ‖⟪b i, Q (u m)⟫_ℂ‖ ^ 2 := fun m =>
      (b.sum_sq_norm_inner_right (Q (u m))).symm
    simp_rw [hnorm_eq]
    have hsum_tendsto : ∀ s : Finset (Fin (Module.finrank ℂ pkg.decDom.X₀)),
        Tendsto (fun m : ℕ => ∑ i ∈ s, ‖⟪b i, Q (u m)⟫_ℂ‖ ^ 2) atTop (nhds 0) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons i s hi ih =>
        simp_rw [Finset.sum_cons]
        have hi_lim : Tendsto (fun m : ℕ => ‖⟪b i, Q (u m)⟫_ℂ‖ ^ 2) atTop (nhds 0) := by
          have hinner : ∀ m, ⟪b i, Q (u m)⟫_ℂ = ⟪(ContinuousLinearMap.adjoint Q) (b i), u m⟫_ℂ :=
            fun m => (ContinuousLinearMap.adjoint_inner_left Q (u m) (b i)).symm
          simp_rw [hinner]
          exact Orthonormal.tendsto_inner_zero hu ((ContinuousLinearMap.adjoint Q) (b i))
        simpa using hi_lim.add ih
    exact hsum_tendsto Finset.univ
  have hQ_zero : Tendsto (fun m : ℕ => ‖Q (u m)‖) atTop (nhds 0) := by
    have hsqrt : Tendsto (fun m : ℕ => √(‖Q (u m)‖ ^ 2)) atTop (nhds √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hQ_sq
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  -- Compare lower bound 1 - ‖Q (u m)‖ with upper bound ‖pkg.equiv.symm‖ * ‖S (u m)‖
  have hineq : ∀ m : ℕ,
      1 - ‖Q (u m)‖ ≤
        ‖(pkg.equiv.symm : pkg.decCodom.X₁ →L[ℂ] pkg.decDom.X₁)‖ * ‖S (u m)‖ := by
    intro m
    have hdecomp : (pkg.decDom.proj (u m) : H) + (Q (u m) : H) = u m :=
      Submodule.projectionL_add_projectionL_eq_self pkg.decDom.isTopCompl (u m)
    have h1 : (1 : ℝ) ≤ ‖pkg.decDom.proj (u m)‖ + ‖Q (u m)‖ := by
      calc (1 : ℝ) = ‖u m‖ := (hu.1 m).symm
        _ = ‖(pkg.decDom.proj (u m) : H) + (Q (u m) : H)‖ := by rw [hdecomp]
        _ ≤ ‖(pkg.decDom.proj (u m) : H)‖ + ‖(Q (u m) : H)‖ := norm_add_le _ _
        _ = ‖pkg.decDom.proj (u m)‖ + ‖Q (u m)‖ := rfl
    have hS_apply : S (u m) = (pkg.equiv (pkg.decDom.proj (u m)) : H) :=
      congrArg (fun f : H →L[ℂ] H => f (u m)) pkg.eq_equiv
    have hS_norm : ‖S (u m)‖ = ‖pkg.equiv (pkg.decDom.proj (u m))‖ := by
      rw [hS_apply]; rfl
    have h2 : ‖pkg.decDom.proj (u m)‖ ≤
        ‖(pkg.equiv.symm : pkg.decCodom.X₁ →L[ℂ] pkg.decDom.X₁)‖ * ‖S (u m)‖ := by
      calc ‖pkg.decDom.proj (u m)‖
          = ‖pkg.equiv.symm (pkg.equiv (pkg.decDom.proj (u m)))‖ := by
            rw [pkg.equiv.symm_apply_apply]
        _ ≤ ‖(pkg.equiv.symm : pkg.decCodom.X₁ →L[ℂ] pkg.decDom.X₁)‖ *
              ‖pkg.equiv (pkg.decDom.proj (u m))‖ :=
            le_opNorm (pkg.equiv.symm : pkg.decCodom.X₁ →L[ℂ] pkg.decDom.X₁) _
        _ = ‖(pkg.equiv.symm : pkg.decCodom.X₁ →L[ℂ] pkg.decDom.X₁)‖ * ‖S (u m)‖ := by
            rw [hS_norm]
    linarith
  have hlhs : Tendsto (fun m : ℕ => 1 - ‖Q (u m)‖) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hQ_zero
  have hrhs : Tendsto (fun m : ℕ =>
      ‖(pkg.equiv.symm : pkg.decCodom.X₁ →L[ℂ] pkg.decDom.X₁)‖ * ‖S (u m)‖) atTop
      (nhds (‖(pkg.equiv.symm : pkg.decCodom.X₁ →L[ℂ] pkg.decDom.X₁)‖ * 0)) :=
    hweyl.const_mul _
  have hle : 1 - 0 ≤ ‖(pkg.equiv.symm : pkg.decCodom.X₁ →L[ℂ] pkg.decDom.X₁)‖ * 0 :=
    le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hineq)
  linarith

omit [CompleteSpace H] in
/-- Orbit norms of a contraction are nonincreasing. -/
lemma IsContraction.norm_pow_apply_antitone {T : H →L[ℂ] H} (hT : IsContraction T) (x : H) :
    Antitone (fun n : ℕ => ‖(T ^ n) x‖) := by
  intro k n hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have hTd : ‖T ^ d‖ ≤ 1 := by
    cases d with
    | zero => exact ContinuousLinearMap.norm_id_le
    | succ r =>
      calc ‖T ^ (r + 1)‖ ≤ ‖T‖ ^ (r + 1) := norm_pow_le' T (Nat.succ_pos r)
        _ ≤ 1 ^ (r + 1) := pow_le_pow_left₀ (norm_nonneg T) hT _
        _ = 1 := one_pow _
  have hpow : (T ^ (k + d)) x = (T ^ d) ((T ^ k) x) := by
    rw [add_comm, pow_add]; rfl
  dsimp only
  rw [hpow]
  calc ‖(T ^ d) ((T ^ k) x)‖ ≤ ‖T ^ d‖ * ‖(T ^ k) x‖ := le_opNorm _ _
    _ ≤ 1 * ‖(T ^ k) x‖ := mul_le_mul_of_nonneg_right hTd (norm_nonneg _)
    _ = ‖(T ^ k) x‖ := one_mul _

omit [CompleteSpace H] in
/-- Helper for Proposition 6.1 (Part 3): Strong stability `Tⁿ x → 0` for a single contraction
from quantitative decay on an increasing dense chain of subspaces. -/
theorem tendsto_pow_zero_of_dense_approx {T : H →L[ℂ] H} (hT : IsContraction T)
    (E : ℕ → Submodule ℂ H) (hmono : ∀ m, E m ≤ E (m + 1))
    (hdense : (⨆ m, E m).topologicalClosure = ⊤)
    (happrox : ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ ∀ x ∈ E m, ‖(T ^ k) x‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) * ‖x‖) :
    ∀ x : H, Tendsto (fun n : ℕ => (T ^ n) x) atTop (nhds 0) := by
  have hE_mono : Monotone E := monotone_nat_of_le_succ hmono
  let M : Submodule ℂ H :=
    { carrier := {x : H | Tendsto (fun n : ℕ => (T ^ n) x) atTop (nhds 0)}
      add_mem' := fun {x y} hx hy => by simpa [map_add] using hx.add hy
      zero_mem' := by simp
      smul_mem' := fun c {x} hx => by simpa [map_smul] using hx.const_smul c }
  have hM_closed : IsClosed (M : Set H) := (isClosedInvariant_tendsto_zero hT).1
  have hE_le : ∀ j, E j ≤ M := by
    intro j x hx
    change Tendsto (fun n : ℕ => (T ^ n) x) atTop (nhds 0)
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m * ‖x‖) atTop (nhds (0 * ‖x‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const ‖x‖
    rw [zero_mul] at hpow
    obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    let m := max j m₀
    have hxm : x ∈ E m := hE_mono (le_max_left j m₀) hx
    obtain ⟨k, _, hk⟩ := happrox m
    refine ⟨k, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hdec : ‖(T ^ n) x‖ ≤ ‖(T ^ k) x‖ := hT.norm_pow_apply_antitone x hn
    have h2 : (2 : ℝ) ^ (-(m : ℤ)) = ((2 : ℝ)⁻¹) ^ m := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    have hlt : ((2 : ℝ)⁻¹) ^ m * ‖x‖ < ε := by
      have := hm₀ m (le_max_right j m₀)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    calc ‖(T ^ n) x‖ ≤ ‖(T ^ k) x‖ := hdec
      _ ≤ (2 : ℝ) ^ (-(m : ℤ)) * ‖x‖ := hk x hxm
      _ = ((2 : ℝ)⁻¹) ^ m * ‖x‖ := by rw [h2]
      _ < ε := hlt
  have hsup_le : (⨆ j, E j) ≤ M := iSup_le hE_le
  have htop : (⊤ : Submodule ℂ H) ≤ M := by
    rw [← hdense]
    exact Submodule.topologicalClosure_minimal (⨆ j, E j) hsup_le hM_closed
  intro x
  exact htop (Submodule.mem_top : x ∈ ⊤)

/-- Proposition 6.1 (Part 3): `A` is of class `C₀₀` from quantitative decay of `A^{k_m}` and
`(A*)^{k_m}` on an increasing dense chain of subspaces. -/
theorem isC00_of_dense_approx {A : H →L[ℂ] H} (hA : IsContraction A)
    (E : ℕ → Submodule ℂ H) (hmono : ∀ m, E m ≤ E (m + 1))
    (hdense : (⨆ m, E m).topologicalClosure = ⊤)
    (happrox : ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧
      (∀ x ∈ E m, ‖(A ^ k) x‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) * ‖x‖) ∧
      (∀ x ∈ E m, ‖((ContinuousLinearMap.adjoint A) ^ k) x‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) * ‖x‖)) :
    IsC00 A := by
  refine ⟨?_, ?_⟩
  · exact tendsto_pow_zero_of_dense_approx hA E hmono hdense
      (fun m => let ⟨k, hk, h1, _⟩ := happrox m; ⟨k, hk, h1⟩)
  · have hAadj : IsContraction (ContinuousLinearMap.adjoint A) := by
      rw [IsContraction, ContinuousLinearMap.adjoint.norm_map]; exact hA
    exact tendsto_pow_zero_of_dense_approx hAadj E hmono hdense
      (fun m => let ⟨k, hk, _, h2⟩ := happrox m; ⟨k, hk, h2⟩)

/-- Proposition 6.1 (Combined): Under the resolvent approximation, orthonormal Weyl sequences,
and dense strong-stability hypotheses, `σ(A) = σ_e(A) = K` and `A ∈ C₀₀`. -/
theorem prop_limit
    {R : ℕ → H →L[ℂ] H} {A : H →L[ℂ] H} {K : Set ℂ}
    (hA : IsContraction A)
    (E : ℕ → Submodule ℂ H) (hmono : ∀ m, E m ≤ E (m + 1))
    (hdense : (⨆ m, E m).topologicalClosure = ⊤)
    (hres : ∀ z ∉ K, ∃ (m : ℕ) (B : ℝ) (u : (H →L[ℂ] H)ˣ),
      0 < B ∧
      (u : H →L[ℂ] H) = z • (1 : H →L[ℂ] H) - R m ∧
      ‖(↑u⁻¹ : H →L[ℂ] H)‖ ≤ B ∧
      B * ‖A - R m‖ < 1)
    (hweyl : ∀ lam ∈ K, ∃ u : ℕ → H, Orthonormal ℂ u ∧
      Tendsto (fun m : ℕ => ‖(A - lam • ContinuousLinearMap.id ℂ H) (u m)‖) atTop (nhds 0))
    (happrox : ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧
      (∀ x ∈ E m, ‖(A ^ k) x‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) * ‖x‖) ∧
      (∀ x ∈ E m, ‖((ContinuousLinearMap.adjoint A) ^ k) x‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) * ‖x‖)) :
    spectrum ℂ A = K ∧ essentialSpectrum A = K ∧ IsC00 A := by
  have hsub : spectrum ℂ A ⊆ K := spectrum_subset_of_resolvent_approx hres
  have hsup : K ⊆ essentialSpectrum A := fun lam hlam =>
    let ⟨u, hu, hw⟩ := hweyl lam hlam
    subset_essentialSpectrum_of_orthonormal_weyl hu hw
  have hess : essentialSpectrum A ⊆ spectrum ℂ A := essentialSpectrum_subset_spectrum A
  refine ⟨Set.Subset.antisymm hsub (hsup.trans hess),
    Set.Subset.antisymm (hess.trans hsub) hsup,
    isC00_of_dense_approx hA E hmono hdense happrox⟩

end PropLimit

end SpectraTransitive
