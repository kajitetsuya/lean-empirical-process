/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ReproducingKernelFeature
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Existence of the reproducing kernel Hilbert space; Lemma 3.4.28 (iv)–(v)

van der Vaart and Wellner (2023), §3.4.12, Lemma 3.4.28 (p. 462). Let `K : 𝒳 × 𝒳 → ℝ` be
symmetric and nonnegative-definite on an arbitrary set `𝒳`. The lemma asserts that there is a
Hilbert space of functions on `𝒳` with the properties (i)–(v). The space constructed from a
feature map `Φ : 𝒳 → H` with `K(x, y) = ⟨Φ(x), Φ(y)⟩` has properties (i)–(iii)
(`ReproducingKernelFeature.lean`); this file supplies a feature map for every such `K` and part
(v).

## Main results

* `exists_feature_of_isNonnegDefKernel`: every symmetric nonnegative-definite kernel has a feature
  map into a real Hilbert space, `K(x, y) = ⟨Φ(x), Φ(y)⟩` (the existence part of Lemma 3.4.28,
  with (iv)). `exists_feature_iff`: conversely every such kernel is symmetric and
  nonnegative-definite.
* `exists_rkhs_of_isNonnegDefKernel`: **Lemma 3.4.28 (i)–(iv)** for every symmetric
  nonnegative-definite kernel: the space `ℍ = {f_β : β ∈ H}`, `f_β(x) = ⟨Φ(x), β⟩`, normed by
  `‖·‖_ℍ` (`featureNorm`), contains every `K(x, ·)`, the span of these is dense, and the
  reproducing property and `K(x, y) = ⟨K(x, ·), K(y, ·)⟩_ℍ` hold.
* `injective_of_isStrictPosDefKernel`: **Lemma 3.4.28 (v)**: `x ↦ K(x, ·)` is injective if `K` is
  strictly positive-definite. Only the two-point case of strict positive-definiteness and no
  symmetry are used.
* `injective_featureKernel_iff`, `injective_featureKernel_iff_pos`: for a feature kernel,
  `x ↦ K(x, ·)` is injective if and only if `Φ` is, if and only if
  `K(x, x) − 2K(x, y) + K(y, y) > 0` for all `x ≠ y`.
* `not_isStrictPosDefKernel_of_injective`: the converse of (v) fails (`K(x, y) = xy` on `ℝ`).

## Construction

The book's proof uses the Gaussian process with covariance `K` (Kolmogorov's extension theorem).
Here `H` is the completion of the space `𝒳 →₀ ℝ` of finitely supported coefficient vectors,
with the semi-inner product `⟨a, b⟩_K = ∑ₓ ∑ᵧ aₓ b_y K(x, y)` (the completion of a seminormed
space is separated), and `Φ(x)` is the image of the unit vector at `x`. No probability is needed.

## Conventions

Nonnegative-definiteness is stated for finite sets of distinct points (`IsNonnegDefKernel`); the
book's form, nonnegative-definiteness of every matrix `(K(uᵢ, uⱼ))` for `u₁, …, uₙ ∈ 𝒳`, implies
it (`isNonnegDefKernel_of_matrix`). Strict positive-definiteness (`IsStrictPosDefKernel`) is
`∑ₓ ∑ᵧ cₓ c_y K(x, y) > 0` for every finite set and coefficients not all zero on it.
-/

namespace EmpiricalProcess.SupportVectorMachines

open Set Function
open scoped RealInnerProductSpace

universe u

variable {𝒳 : Type u}

/-- `K` is nonnegative-definite: `∑_{x ∈ s} ∑_{y ∈ s} c(x) c(y) K(x, y) ≥ 0` for every finite set
`s` and every `c : 𝒳 → ℝ` (Lemma 3.4.28, p. 462). -/
def IsNonnegDefKernel (K : 𝒳 → 𝒳 → ℝ) : Prop :=
  ∀ (s : Finset 𝒳) (c : 𝒳 → ℝ), 0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * K x y

/-- `K` is strictly positive-definite: `∑_{x ∈ s} ∑_{y ∈ s} c(x) c(y) K(x, y) > 0` whenever `c`
does not vanish on the finite set `s` (Lemma 3.4.28 (v), p. 462). -/
def IsStrictPosDefKernel (K : 𝒳 → 𝒳 → ℝ) : Prop :=
  ∀ (s : Finset 𝒳) (c : 𝒳 → ℝ), (∃ x ∈ s, c x ≠ 0) →
    0 < ∑ x ∈ s, ∑ y ∈ s, c x * c y * K x y

theorem IsStrictPosDefKernel.isNonnegDefKernel {K : 𝒳 → 𝒳 → ℝ} (hK : IsStrictPosDefKernel K) :
    IsNonnegDefKernel K := by
  intro s c
  by_cases h : ∃ x ∈ s, c x ≠ 0
  · exact (hK s c h).le
  · simp only [not_exists, not_and, not_not] at h
    exact (Finset.sum_eq_zero fun x hx => by simp [h x hx]).ge

/-- The book's form of nonnegative-definiteness (every matrix `(K(uᵢ, uⱼ))`, `u₁, …, uₙ ∈ 𝒳`, is
nonnegative-definite) implies `IsNonnegDefKernel`. -/
theorem isNonnegDefKernel_of_matrix {K : 𝒳 → 𝒳 → ℝ}
    (h : ∀ (n : ℕ) (u : Fin n → 𝒳) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * K (u i) (u j)) :
    IsNonnegDefKernel K := by
  intro s c
  have key : ∀ G : 𝒳 → ℝ, ∑ i, G (s.equivFin.symm i) = ∑ x ∈ s, G x := fun G => by
    rw [Equiv.sum_comp s.equivFin.symm (fun x : s => G x), Finset.sum_coe_sort]
  have h' := h s.card (fun i => s.equivFin.symm i) (fun i => c (s.equivFin.symm i))
  rw [← key]
  refine h'.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  exact key (fun y => c (s.equivFin.symm i) * c y * K (s.equivFin.symm i) y)

section Feature

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A feature kernel `K(x, y) = ⟨Φ(x), Φ(y)⟩` is nonnegative-definite. -/
theorem isNonnegDefKernel_featureKernel (Φ : 𝒳 → H) : IsNonnegDefKernel (featureKernel Φ) := by
  intro s c
  calc (0 : ℝ) ≤ ⟪∑ x ∈ s, c x • Φ x, ∑ y ∈ s, c y • Φ y⟫ := real_inner_self_nonneg
    _ = _ := by
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, featureKernel]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [real_inner_comm (Φ x) (Φ y)]; ring

theorem featureKernel_symm (Φ : 𝒳 → H) (x y : 𝒳) : featureKernel Φ x y = featureKernel Φ y x :=
  real_inner_comm _ _

/-- `‖Φ(x) − Φ(y)‖² = K(x, x) − 2K(x, y) + K(y, y)`. -/
theorem norm_sub_sq_eq_featureKernel (Φ : 𝒳 → H) (x y : 𝒳) :
    ‖Φ x - Φ y‖ ^ 2 = featureKernel Φ x x - 2 * featureKernel Φ x y + featureKernel Φ y y := by
  rw [norm_sub_sq_real, featureKernel, featureKernel, featureKernel, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- For a feature kernel, `x ↦ K(x, ·)` is injective if and only if the feature map is. -/
theorem injective_featureKernel_iff (Φ : 𝒳 → H) :
    Injective (featureKernel Φ) ↔ Injective Φ := by
  constructor
  · intro h x y hxy
    apply h
    funext z
    simp [featureKernel, hxy]
  · intro h x y hxy
    apply h
    have hf : featureFun Φ (Φ x) = featureFun Φ (Φ y) := by
      rw [featureFun_feature_apply, featureFun_feature_apply]
      exact hxy
    exact featureFun_injOn Φ (feature_mem_featureSpan Φ x) (feature_mem_featureSpan Φ y) hf

/-- The exact condition for injectivity of `x ↦ K(x, ·)` for a feature kernel (strict
positive-definiteness on pairs of points): `K(x, x) − 2K(x, y) + K(y, y) > 0` for `x ≠ y`. -/
theorem injective_featureKernel_iff_pos (Φ : 𝒳 → H) :
    Injective (featureKernel Φ) ↔
      ∀ x y, x ≠ y →
        0 < featureKernel Φ x x - 2 * featureKernel Φ x y + featureKernel Φ y y := by
  rw [injective_featureKernel_iff]
  constructor
  · intro h x y hxy
    rw [← norm_sub_sq_eq_featureKernel]
    have : Φ x - Φ y ≠ 0 := sub_ne_zero.2 (h.ne hxy)
    positivity
  · intro h x y hxy
    by_contra hne
    have := h x y hne
    rw [← norm_sub_sq_eq_featureKernel, hxy, sub_self, norm_zero] at this
    norm_num at this

end Feature

/-- **Lemma 3.4.28 (v)** (p. 462): if `K` is strictly positive-definite, then `x ↦ K(x, ·)` is
injective. Only the two-point case `{x, y}`, `c = (1, −1)` is used, and `K` need not be
symmetric. -/
theorem injective_of_isStrictPosDefKernel {K : 𝒳 → 𝒳 → ℝ} (hK : IsStrictPosDefKernel K) :
    Injective K := by
  classical
  intro x y hxy
  by_contra hne
  have h := hK {x, y} (fun z => if z = x then 1 else -1) ⟨x, by simp, by simp⟩
  have hyx : ¬ y = x := fun h => hne h.symm
  simp [Finset.sum_pair hne, hyx] at h
  have h1 : K x x = K y x := congrFun hxy x
  have h2 : K x y = K y y := congrFun hxy y
  linarith

/-- **Non-vacuity of Lemma 3.4.28 (v)**: the Kronecker kernel `K(x, y) = 1_{x = y}` on any type
is strictly positive-definite (`∑ₓ ∑ᵧ cₓ c_y 1_{x = y} = ∑ₓ cₓ²`), so `x ↦ K(x, ·)` is
injective. -/
theorem isStrictPosDefKernel_kronecker (α : Type*) [DecidableEq α] :
    IsStrictPosDefKernel (fun x y : α => if x = y then (1 : ℝ) else 0) ∧
      Injective (fun x y : α => if x = y then (1 : ℝ) else 0) := by
  have h : IsStrictPosDefKernel (fun x y : α => if x = y then (1 : ℝ) else 0) := by
    rintro s c ⟨x, hx, hcx⟩
    have : ∑ a ∈ s, ∑ b ∈ s, c a * c b * (if a = b then (1 : ℝ) else 0) =
        ∑ a ∈ s, c a ^ 2 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ha, ↓reduceIte]
      ring
    rw [this]
    exact Finset.sum_pos' (fun a _ => sq_nonneg _) ⟨x, hx, by positivity⟩
  exact ⟨h, injective_of_isStrictPosDefKernel h⟩

/-- The converse of Lemma 3.4.28 (v) fails: `K(x, y) = xy` on `ℝ` (the feature map `x ↦ x`)
has `x ↦ K(x, ·)` injective but is not strictly positive-definite (`c = (2, −1)` on `{1, 2}`). -/
theorem not_isStrictPosDefKernel_of_injective :
    Injective (featureKernel (fun x : ℝ => x)) ∧
      ¬ IsStrictPosDefKernel (featureKernel (fun x : ℝ => x)) := by
  classical
  refine ⟨(injective_featureKernel_iff _).2 injective_id, fun h => ?_⟩
  have h' := h {1, 2} (fun z => if z = 1 then 2 else -1) ⟨1, by simp, by norm_num⟩
  have h12 : (1 : ℝ) ≠ 2 := by norm_num
  simp only [Finset.sum_pair h12, featureKernel] at h'
  norm_num at h'

/-! ### The free construction -/

/-- The space `𝒳 →₀ ℝ` of finitely supported coefficient vectors, to be equipped with the
semi-inner product of the kernel `K`. -/
@[nolint unusedArguments]
def KernelFree (_K : 𝒳 → 𝒳 → ℝ) : Type u := 𝒳 →₀ ℝ

namespace KernelFree

variable (K : 𝒳 → 𝒳 → ℝ)

noncomputable instance : AddCommGroup (KernelFree K) := inferInstanceAs (AddCommGroup (𝒳 →₀ ℝ))

noncomputable instance : Module ℝ (KernelFree K) := inferInstanceAs (Module ℝ (𝒳 →₀ ℝ))

/-- The bilinear form `⟨a, b⟩_K = ∑ₓ ∑ᵧ aₓ b_y K(x, y)`. -/
noncomputable def form (a b : 𝒳 →₀ ℝ) : ℝ := a.sum fun x r => b.sum fun y s => r * s * K x y

theorem form_add_left (a a' b : 𝒳 →₀ ℝ) : form K (a + a') b = form K a b + form K a' b := by
  unfold form
  refine Finsupp.sum_add_index' (fun x => by simp) fun x r r' => ?_
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun y _ => by ring

theorem form_smul_left (c : ℝ) (a b : 𝒳 →₀ ℝ) : form K (c • a) b = c * form K a b := by
  unfold form
  rw [Finsupp.sum_smul_index' (fun x => by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun y _ => by simp only [smul_eq_mul]; ring

theorem form_comm (hs : ∀ x y, K x y = K y x) (a b : 𝒳 →₀ ℝ) : form K a b = form K b a := by
  unfold form Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  show a x * b y * K x y = b y * a x * K y x
  rw [hs]; ring

theorem form_self_nonneg (hK : IsNonnegDefKernel K) (a : 𝒳 →₀ ℝ) : 0 ≤ form K a a :=
  hK a.support a

/-- The unit coefficient vector at `x`. -/
noncomputable def unit (x : 𝒳) : KernelFree K := Finsupp.single x 1

theorem form_unit (x y : 𝒳) : form K (unit K x) (unit K y) = K x y := by
  simp [form, unit, Finsupp.sum_single_index]

/-- The semi-inner product structure of a symmetric nonnegative-definite kernel. -/
@[instance_reducible]
noncomputable def core (hs : ∀ x y, K x y = K y x) (hK : IsNonnegDefKernel K) :
    PreInnerProductSpace.Core ℝ (KernelFree K) where
  inner a b := form K a b
  conj_inner_symm a b := by
    simp only [conj_trivial]
    exact form_comm K hs b a
  re_inner_nonneg a := by
    simp only [RCLike.re_to_real]
    exact form_self_nonneg K hK a
  add_left a a' b := form_add_left K a a' b
  smul_left a b c := by
    simp only [conj_trivial]
    exact form_smul_left K c a b

end KernelFree

/-- **Existence of a feature map** (Lemma 3.4.28, p. 462, with (iv)): every symmetric
nonnegative-definite kernel on an arbitrary set is `K(x, y) = ⟨Φ(x), Φ(y)⟩` for a map `Φ` into a
real Hilbert space. The space is the completion of `𝒳 →₀ ℝ` under `⟨·, ·⟩_K`; the book uses a
Gaussian process instead. -/
theorem exists_feature_of_isNonnegDefKernel (K : 𝒳 → 𝒳 → ℝ) (hs : ∀ x y, K x y = K y x)
    (hK : IsNonnegDefKernel K) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (Φ : 𝒳 → H), ∀ x y, ⟪Φ x, Φ y⟫ = K x y := by
  let cd : PreInnerProductSpace.Core ℝ (KernelFree K) := KernelFree.core K hs hK
  let _ : SeminormedAddCommGroup (KernelFree K) :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup _ _ _ _ _ cd
  let _ : InnerProductSpace ℝ (KernelFree K) := InnerProductSpace.ofCore cd
  refine ⟨UniformSpace.Completion (KernelFree K), inferInstance, inferInstance, inferInstance,
    fun x => (KernelFree.unit K x : UniformSpace.Completion (KernelFree K)), fun x y => ?_⟩
  exact (UniformSpace.Completion.inner_coe _ _).trans (KernelFree.form_unit K x y)

/-- A kernel is a feature kernel `⟨Φ(x), Φ(y)⟩` for a map into a real Hilbert space if and only if
it is symmetric and nonnegative-definite. -/
theorem exists_feature_iff (K : 𝒳 → 𝒳 → ℝ) :
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (Φ : 𝒳 → H), ∀ x y, ⟪Φ x, Φ y⟫ = K x y) ↔
      (∀ x y, K x y = K y x) ∧ IsNonnegDefKernel K := by
  constructor
  · rintro ⟨H, _, _, _, Φ, hΦ⟩
    have hK : featureKernel Φ = K := funext fun x => funext fun y => hΦ x y
    exact ⟨fun x y => hK ▸ featureKernel_symm Φ x y, hK ▸ isNonnegDefKernel_featureKernel Φ⟩
  · rintro ⟨hs, hK⟩
    exact exists_feature_of_isNonnegDefKernel K hs hK

/-- **Lemma 3.4.28 (i)–(iv)** (p. 462) for every symmetric nonnegative-definite kernel `K` on an
arbitrary set: there are a real Hilbert space `H` and `Φ : 𝒳 → H` with `⟨Φ(x), Φ(y)⟩ = K(x, y)`
(iv), such that the space `ℍ = {f_β : β ∈ H}`, `f_β(x) = ⟨Φ(x), β⟩`, with norm `featureNorm Φ` and
inner product `featureInner Φ`, satisfies: (i) `K(x, ·) = f_{Φ(x)} ∈ ℍ`, and finite linear
combinations of the `K(x, ·)` approximate every element of `ℍ` in `‖·‖_ℍ`; (ii)
`f(x) = ⟨K(x, ·), f⟩_ℍ` for `f ∈ ℍ`; (iii) `K(x, y) = ⟨K(x, ·), K(y, ·)⟩_ℍ`. That `ℍ` is a
Hilbert space follows from `featureFun_injOn` and `featureNorm_featureFun_of_mem` (an isometry of
the closed span of `Φ(𝒳)` onto `ℍ`). -/
theorem exists_rkhs_of_isNonnegDefKernel (K : 𝒳 → 𝒳 → ℝ) (hs : ∀ x y, K x y = K y x)
    (hK : IsNonnegDefKernel K) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (Φ : 𝒳 → H),
      (∀ x y, ⟪Φ x, Φ y⟫ = K x y) ∧
      (∀ x, featureFun Φ (Φ x) = K x) ∧
      (∀ (β : H) (ε : ℝ), 0 < ε → ∃ g ∈ Submodule.span ℝ (range K),
        featureNorm Φ (featureFun Φ β - g) < ε) ∧
      (∀ (β : H) (x : 𝒳), featureFun Φ β x = featureInner Φ (K x) (featureFun Φ β)) ∧
      (∀ x y, K x y = featureInner Φ (K x) (K y)) := by
  obtain ⟨H, i1, i2, i3, Φ, hΦ⟩ := exists_feature_of_isNonnegDefKernel K hs hK
  have hK' : featureKernel Φ = K := funext fun x => funext fun y => hΦ x y
  refine ⟨H, i1, i2, i3, Φ, hΦ, fun x => ?_, fun β ε hε => ?_, fun β x => ?_, fun x y => ?_⟩
  · rw [featureFun_feature_apply, hK']
  · have := exists_mem_span_kernel_featureNorm_sub_lt Φ β hε
    simp only [hK'] at this
    exact this
  · have := featureFun_apply_eq_featureInner Φ β x
    simp only [hK'] at this
    exact this
  · have := kernel_eq_featureInner Φ x y
    simp only [hK'] at this
    exact this

/-- **Non-vacuity of `exists_feature_of_isNonnegDefKernel`**: the linear kernel `K(x, y) = xy`
on `ℝ` is symmetric and nonnegative-definite (`∑∑ cₓ c_y xy = (∑ cₓ x)²`), so it has a feature
map, and `exists_rkhs_of_isNonnegDefKernel` gives its reproducing kernel Hilbert space. Every
feature kernel is a further example (`exists_feature_iff`). -/
theorem exists_rkhs_mul_kernel :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (Φ : ℝ → H), ∀ x y, ⟪Φ x, Φ y⟫ = x * y := by
  have hK : IsNonnegDefKernel (fun x y : ℝ => x * y) := by
    intro s c
    have : ∑ x ∈ s, ∑ y ∈ s, c x * c y * (x * y) = (∑ x ∈ s, c x * x) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [this]
    positivity
  exact exists_feature_of_isNonnegDefKernel _ (fun x y => mul_comm x y) hK

end EmpiricalProcess.SupportVectorMachines
