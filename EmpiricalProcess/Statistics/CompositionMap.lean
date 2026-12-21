/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.QuantileMap

/-!
# The composition map `A ↦ g ∘ A` on `ℓ^∞(X)` (van der Vaart and Wellner (2023), §3.10.5.3)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.3 "Composition", p. 533: Lemma 3.10.26 and Example 3.10.27.

## Encoding

* `ℓ^∞(X)` is `LInf X` (bounded real functions on an arbitrary set `X`, uniform norm). The map is
  `compMapLInf g A = g ∘ A` when this is bounded (`linfOfFun`; junk `0` otherwise, never used
  near the points of differentiability).
* The derivative `α ↦ g'(A) α` is multiplication by the bounded function `g' ∘ A` in the Banach
  algebra `ℓ^∞(X)`: `ContinuousLinearMap.mul ℝ (LInf X) (linfOfFun (g' ∘ A))`.

## Main declarations

* `hasFDerivWithinAt_compMapLInf` (general form): `φ(B) = g ∘ B` on the domain
  `{B : B(x) ∈ S ∀ x}` is **Fréchet** differentiable at `A` (within the domain) with derivative
  `α ↦ g'(A) α`, for any set `S ⊆ ℝ` such that, for some `ρ > 0`, segments from `A(x)` to points of
  `S` within `ρ` stay in `S`; `g` has derivative `g'` within `S` at every point of `S`; and `g'` is
  uniformly continuous on `S ∩ {y : |y − A(x)| ≤ ρ for some x}`. Tools:
  `abs_sub_sub_mul_le_of_hasDerivWithinAt` (mean value step),
  `exists_abs_le_of_uniformContinuousOn` (uniform continuity on a bounded set gives a bound).
* **Lemma 3.10.26** (the book's form): `hasFDerivWithinAt_compMapLInf_of_ordConnected` and
  `hadamardDiff_compMapLInf_of_ordConnected`: `S` order-connected (an interval, possibly with
  infinite endpoints, as the book's `(a, b)`), `g` differentiable within `S` with uniformly
  continuous derivative, `A ∈ D = {B : B(x) ∈ S ∀ x}`; Hadamard differentiability tangentially to
  all of `ℓ^∞(X)`. The delta method for it: `weakConv_compMapLInf_of_ordConnected`.
* **Example 3.10.27**: `hasFDerivWithinAt_invMapLInf`, `hadamardDiff_invMapLInf`: `A ↦ 1/A` at
  every `A` bounded away from zero (`|A| ≥ δ > 0`), on the domain of nowhere-vanishing functions,
  with derivative `α ↦ −α/A²`.
* Non-vacuity examples: the square map `A ↦ A²` (`S = ℝ`, unbounded derivative),
  `A ↦ sin ∘ A` on `(0, 1)`, and `A ↦ 1/A`.

## Deviations and generality

* The conclusion is Fréchet differentiability (the book states Hadamard differentiability,
  which follows: `HasFDerivWithinAt.hadamardDiff`).
* The book's hypothesis that `g'` is bounded is redundant given uniform continuity: only
  boundedness of `g'` near the range of `A`, a bounded set, is used, and uniform continuity on a
  bounded set gives it. This redundancy is why `g(y) = y²` on `ℝ` (unbounded, uniformly
  continuous derivative) is covered. The general form also allows non-interval domains, e.g.
  `g(y) = 1/y` on `ℝ ∖ {0}` (Example 3.10.27), which the book's statement does not cover.
* "`g` differentiable on `(a, b)`" is taken as `HasDerivWithinAt g (g' y) S y` for `y ∈ S`
  (for open `S` the same as `HasDerivAt`), with `g'` the given derivative.

## Not formalized

* (Formalized elsewhere.) Multivariate trimming (Lemma 3.10.34, Example 3.10.35) is in
  `Statistics/TrimmingMap.lean`. The product integral and Kaplan–Meier (Problem 3.10.5,
  Lemma 3.10.32, Example 3.10.33) are in `Statistics/ProductIntegral.lean`,
  `Statistics/ProductIntegralMap.lean` and `Statistics/KaplanMeier.lean`, and the two-parameter
  product integral with Problems 3.10.6–3.10.8 is in `Statistics/ProductIntegralTwoParam.lean`.
  The copula map (Lemma 3.10.30,
  Example 3.10.31) is in `Statistics/CopulaMap.lean`. Lemma
  3.10.28 (composition `(A, B) ↦ B ∘ A` with both arguments varying) is in
  `Statistics/CompositionPairMap.lean`, the Stieltjes integral maps (Lemma 3.10.18) in
  `Statistics/StieltjesMap.lean`, Examples 3.10.19–3.10.20 (Wilcoxon, Nelson–Aalen) in
  `Statistics/StieltjesExamples.lean`, `Statistics/DeltaMethodExamplesCLT.lean`,
  `Statistics/DeltaMethodExamplesCov.lean` and `Statistics/WilcoxonLimit.lean`, the inverse
  map (§3.10.5.2) in
  `Statistics/QuantileMap.lean` and Z-functionals (§3.10.5.7) in
  `Statistics/ZEstimatorMap.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric Asymptotics

section MeanValue

/-- **Mean value step**: if `g` has derivative `g'` within a convex `s` at every point of `s` and
`|g' − c| ≤ ε` on `s`, then `|g(b) − g(a) − c (b − a)| ≤ ε |b − a|` for `a, b ∈ s`. -/
theorem abs_sub_sub_mul_le_of_hasDerivWithinAt {g g' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ y ∈ s, HasDerivWithinAt g (g' y) s y) {c ε : ℝ} (hc : ∀ y ∈ s, |g' y - c| ≤ ε)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : |g b - g a - c * (b - a)| ≤ ε * |b - a| := by
  have hf : ∀ y ∈ s, HasDerivWithinAt (fun z => g z - c * z) (g' y - c) s y := fun y hy => by
    have h2 : HasDerivWithinAt (fun z => c * z) c s y := by
      simpa using ((hasDerivAt_id y).const_mul c).hasDerivWithinAt
    exact (hd y hy).sub h2
  have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun y hy => by rw [Real.norm_eq_abs]; exact hc y hy) ha hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  calc |g b - g a - c * (b - a)| = |g b - c * b - (g a - c * a)| := by ring_nf
    _ ≤ ε * |b - a| := this

end MeanValue

section Composition

variable {X : Type*}

/-- A function uniformly continuous on a bounded subset of `ℝ` is bounded there. -/
theorem exists_abs_le_of_uniformContinuousOn {f : ℝ → ℝ} {s : Set ℝ} {R : ℝ}
    (hs : s ⊆ Icc (-R) R) (hf : UniformContinuousOn f s) : ∃ C, ∀ y ∈ s, |f y| ≤ C := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hf 1 one_pos
  obtain ⟨t, hts, htf, hcov⟩ :=
    finite_approx_of_totallyBounded ((totallyBounded_Icc (-R) R).subset hs) δ hδ
  obtain ⟨M, hM⟩ := (htf.image fun c => |f c|).bddAbove
  refine ⟨M + 1, fun y hy => ?_⟩
  obtain ⟨c, hct, hyc⟩ := mem_iUnion₂.1 (hcov hy)
  have h1 := h y hy c (hts hct) (mem_ball.1 hyc)
  have h2 : |f c| ≤ M := hM ⟨c, hct, rfl⟩
  rw [Real.dist_eq] at h1
  have := abs_sub_abs_le_abs_sub (f y) (f c)
  linarith

/-- The composition map `A ↦ g ∘ A` on `ℓ^∞(X)` (`linfOfFun`: junk `0` when `g ∘ A` is
unbounded). -/
noncomputable def compMapLInf (g : ℝ → ℝ) (A : LInf X) : LInf X :=
  linfOfFun fun x => g (A x)

/-- **Lemma 3.10.26, general form** (van der Vaart and Wellner (2023), p. 533): Fréchet
differentiability of `B ↦ g ∘ B` at `A` within `{B : B(x) ∈ S ∀ x}`, with derivative
`α ↦ g'(A) α`. Hypotheses (local near the range of `A`): `A(x) ∈ S`; for some `ρ > 0`, the
segment from `A(x)` to any `y ∈ S` with `|y − A(x)| ≤ ρ` lies in `S`; `g` has derivative `g'(y)`
within `S` at every `y ∈ S`; and `g'` is uniformly continuous on
`N = S ∩ {y : ∃ x, |y − A(x)| ≤ ρ}`. Boundedness of `g'` on `N` (`N` is bounded) and of `g ∘ A`
(mean value inequality along segments from a finite `ρ`-net of the range of `A`) follow. -/
theorem hasFDerivWithinAt_compMapLInf {g g' : ℝ → ℝ} {S : Set ℝ} {A : LInf X}
    (hA : ∀ x, A x ∈ S) {ρ : ℝ} (hρ : 0 < ρ)
    (hseg : ∀ x, ∀ y ∈ S, |y - A x| ≤ ρ → uIcc (A x) y ⊆ S)
    (hd : ∀ y ∈ S, HasDerivWithinAt g (g' y) S y)
    (hUC : UniformContinuousOn g' {y | y ∈ S ∧ ∃ x, |y - A x| ≤ ρ}) :
    HasFDerivWithinAt (compMapLInf g)
      (ContinuousLinearMap.mul ℝ (LInf X) (linfOfFun fun x => g' (A x)))
      {B | ∀ x, B x ∈ S} A := by
  -- `g'` is bounded near the range of `A`
  obtain ⟨C, hC0⟩ := exists_abs_le_of_uniformContinuousOn (R := ‖A‖ + ρ) (fun y hy => by
    obtain ⟨-, x, hx⟩ := hy
    have := abs_apply_le_norm A x
    have := abs_sub_abs_le_abs_sub y (A x)
    exact abs_le.1 (by linarith)) hUC
  have hC : ∀ y ∈ S, (∃ x, |y - A x| ≤ ρ) → |g' y| ≤ C := fun y hy hx => hC0 y ⟨hy, hx⟩
  have hCA : ∀ x, |g' (A x)| ≤ C := fun x => hC _ (hA x) ⟨x, by simp [hρ.le]⟩
  -- `g ∘ A` is bounded: a finite `ρ`-net of the range of `A` and the mean value inequality
  obtain ⟨Cg, hgA⟩ : ∃ Cg, ∀ x, |g (A x)| ≤ Cg := by
    have hsub : (range fun x => A x) ⊆ Icc (-‖A‖) ‖A‖ := by
      rintro _ ⟨x, rfl⟩; exact abs_le.1 (abs_apply_le_norm A x)
    obtain ⟨t, hts, htf, hcov⟩ := finite_approx_of_totallyBounded
      ((totallyBounded_Icc (-‖A‖) ‖A‖).subset hsub) ρ hρ
    obtain ⟨M, hM⟩ := (htf.image fun c => |g c|).bddAbove
    refine ⟨M + C * ρ, fun x => ?_⟩
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.1 (hcov ⟨x, rfl⟩)
    obtain ⟨xc, hxc'⟩ := hts hct
    subst hxc'
    have hdist : |A x - A xc| ≤ ρ := by
      have := mem_ball.1 hxc; rw [Real.dist_eq] at this; exact this.le
    have hT : uIcc (A xc) (A x) ⊆ S := hseg xc (A x) (hA x) hdist
    have hmv := (convex_uIcc (A xc) (A x)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := g') (fun z hz => (hd z (hT hz)).mono hT)
      (fun z hz => by
        rw [Real.norm_eq_abs]
        exact hC z (hT hz) ⟨xc, (abs_sub_left_of_mem_uIcc hz).trans hdist⟩)
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hC0' : 0 ≤ C := (abs_nonneg _).trans (hCA xc)
    have h1 : |g (A xc)| ≤ M := hM ⟨A xc, hct, rfl⟩
    have h2 : C * |A x - A xc| ≤ C * ρ := mul_le_mul_of_nonneg_left hdist hC0'
    have := abs_sub_abs_le_abs_sub (g (A x)) (g (A xc))
    linarith
  have hm : ∀ x, linfOfFun (fun x => g' (A x)) x = g' (A x) := linfOfFun_apply hCA
  have hφA : ∀ x, compMapLInf g A x = g (A x) := linfOfFun_apply hgA
  -- the pointwise expansion
  have key : ∀ ε : ℝ, 0 < ε → ∃ η > 0, ∀ x, ∀ y ∈ S, |y - A x| < η →
      |g y - g (A x) - g' (A x) * (y - A x)| ≤ ε * |y - A x| := by
    intro ε hε
    obtain ⟨δ, hδ, hUCδ⟩ := Metric.uniformContinuousOn_iff.1 hUC ε hε
    refine ⟨min δ ρ, lt_min hδ hρ, fun x y hy hyx => ?_⟩
    have hyρ : |y - A x| ≤ ρ := hyx.le.trans (min_le_right _ _)
    have hT : uIcc (A x) y ⊆ S := hseg x y hy hyρ
    have hnear : ∀ z ∈ uIcc (A x) y, |z - A x| ≤ |y - A x| := fun z hz =>
      abs_sub_left_of_mem_uIcc hz
    refine abs_sub_sub_mul_le_of_hasDerivWithinAt (convex_uIcc _ _)
      (fun z hz => (hd z (hT hz)).mono hT) (fun z hz => ?_) left_mem_uIcc right_mem_uIcc
    have hzN : z ∈ {y | y ∈ S ∧ ∃ x, |y - A x| ≤ ρ} := ⟨hT hz, x, (hnear z hz).trans hyρ⟩
    have hxN : A x ∈ {y | y ∈ S ∧ ∃ x, |y - A x| ≤ ρ} := ⟨hA x, x, by simp [hρ.le]⟩
    have := hUCδ z hzN (A x) hxN (by
      rw [Real.dist_eq]; exact (hnear z hz).trans_lt (hyx.trans_le (min_le_left _ _)))
    rw [Real.dist_eq] at this
    exact this.le
  rw [hasFDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  obtain ⟨η, hη, hkey⟩ := key ε hε
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds A hη)] with B hB hBA
  rw [mem_ball, dist_eq_norm] at hBA
  have hBx : ∀ x, |B x - A x| ≤ ‖B - A‖ := fun x => abs_apply_sub_le B A x
  have hpt : ∀ x, |g (B x) - g (A x) - g' (A x) * (B x - A x)| ≤ ε * ‖B - A‖ := fun x =>
    (hkey x (B x) (hB x) ((hBx x).trans_lt hBA)).trans
      (mul_le_mul_of_nonneg_left (hBx x) hε.le)
  have hgB : ∀ x, |g (B x)| ≤ Cg + (C + ε) * ‖B - A‖ := fun x => by
    have h1 := hpt x
    have h2 : |g' (A x) * (B x - A x)| ≤ C * ‖B - A‖ := by
      rw [abs_mul]
      exact mul_le_mul (hCA x) (hBx x) (abs_nonneg _) ((abs_nonneg _).trans (hCA x))
    have h3 := abs_sub_abs_le_abs_sub (g (B x) - g (A x)) (g' (A x) * (B x - A x))
    have h4 := abs_sub_abs_le_abs_sub (g (B x)) (g (A x))
    have h5 := hgA x
    nlinarith [abs_nonneg (g (B x) - g (A x))]
  have hφB : ∀ x, compMapLInf g B x = g (B x) := linfOfFun_apply hgB
  refine lp.norm_le_of_forall_le (by positivity) fun x => ?_
  have e : (compMapLInf g B - compMapLInf g A - ContinuousLinearMap.mul ℝ (LInf X)
      (linfOfFun fun x => g' (A x)) (B - A)) x =
        g (B x) - g (A x) - g' (A x) * (B x - A x) := by
    rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.mul_apply',
      FunLike.coe_mul, Pi.mul_apply, hm, hφA, hφB, FunLike.coe_sub, Pi.sub_apply]
  rw [e, Real.norm_eq_abs]
  exact hpt x

/-- **Lemma 3.10.26** (van der Vaart and Wellner (2023), p. 533) in the book's setting, Fréchet
form, for an order-connected domain `S ⊆ ℝ` (an interval, possibly with infinite endpoints, such
as the book's `(a, b)` with `−∞ ≤ a < b ≤ ∞`): if `g` has derivative `g'` within `S` at every
point of `S`, `g'` is uniformly continuous on `S`, and `A ∈ D = {B : B(x) ∈ S ∀ x}`, then
`B ↦ g ∘ B` is Fréchet differentiable at `A` within `D` with derivative `α ↦ g'(A) α`. The book's
bounded-derivative hypothesis is not needed: only boundedness of `g'` near the (bounded) range
of `A` is used, and it follows from uniform continuity. -/
theorem hasFDerivWithinAt_compMapLInf_of_ordConnected {g g' : ℝ → ℝ} {S : Set ℝ}
    (hS : S.OrdConnected) (hd : ∀ y ∈ S, HasDerivWithinAt g (g' y) S y)
    (hUC : UniformContinuousOn g' S) {A : LInf X} (hA : ∀ x, A x ∈ S) :
    HasFDerivWithinAt (compMapLInf g)
      (ContinuousLinearMap.mul ℝ (LInf X) (linfOfFun fun x => g' (A x)))
      {B | ∀ x, B x ∈ S} A :=
  hasFDerivWithinAt_compMapLInf hA one_pos (fun x _ hy _ => hS.uIcc_subset (hA x) hy) hd
    (hUC.mono fun _ hy => hy.1)

/-- **Lemma 3.10.26** (van der Vaart and Wellner (2023), p. 533), the book's statement: under the
hypotheses of `hasFDerivWithinAt_compMapLInf_of_ordConnected`, `B ↦ g ∘ B` is Hadamard
differentiable at `A` (tangentially to all of `ℓ^∞(X)`), as a map `D ⊆ ℓ^∞(X) → ℓ^∞(X)`, with
derivative `α ↦ g'(A) α`. -/
theorem hadamardDiff_compMapLInf_of_ordConnected {g g' : ℝ → ℝ} {S : Set ℝ}
    (hS : S.OrdConnected) (hd : ∀ y ∈ S, HasDerivWithinAt g (g' y) S y)
    (hUC : UniformContinuousOn g' S) {A : LInf X} (hA : ∀ x, A x ∈ S) :
    HadamardDiff (compMapLInf g) {B | ∀ x, B x ∈ S} A univ
      (ContinuousLinearMap.mul ℝ (LInf X) (linfOfFun fun x => g' (A x))) :=
  HasFDerivWithinAt.hadamardDiff (hasFDerivWithinAt_compMapLInf_of_ordConnected hS hd hUC hA) univ

/-- **The delta method for Lemma 3.10.26**: if `r_n → ∞`, the maps `A_n` take values in
`D = {B : B(x) ∈ S ∀ x}` and `r_n(A_n − A) ⇝ L` in `ℓ^∞(X)` with `L` concentrated on compacts,
then `r_n(g ∘ A_n − g ∘ A) ⇝ L ∘ (α ↦ g'(A) α)⁻¹` (Theorem 3.10.4 with Lemma 3.10.26). -/
theorem weakConv_compMapLInf_of_ordConnected {g g' : ℝ → ℝ} {S : Set ℝ}
    (hS : S.OrdConnected) (hd : ∀ y ∈ S, HasDerivWithinAt g (g' y) S y)
    (hUC : UniformContinuousOn g' S) {A : LInf X} (hA : ∀ x, A x ∈ S)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {An : ∀ n, Ω n → LInf X} (hAn : ∀ n ω x, An n ω x ∈ S) {L : Measure (LInf X)}
    (hconv : WeakConv μ (fun n ω => r n • (An n ω - A)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    WeakConv μ (fun n ω => r n • (compMapLInf g (An n ω) - compMapLInf g A)) atTop
      (L.map (ContinuousLinearMap.mul ℝ (LInf X) (linfOfFun fun x => g' (A x)))) :=
  ((hadamardDiff_compMapLInf_of_ordConnected hS hd hUC hA).deltaMethod
    (ContinuousLinearMap.continuous _) hr (fun n ω => hAn n ω) hconv fun η hη => by
      obtain ⟨K, hK, hLK⟩ := hcpt η hη
      exact ⟨K, hK, subset_univ _, hLK⟩).2

/-- **Example 3.10.27** (van der Vaart and Wellner (2023), p. 533), Fréchet form: the map
`B ↦ 1/B` is Fréchet differentiable at every `A` with `|A| ≥ δ > 0`, within the domain of
nowhere-vanishing functions, with derivative `α ↦ −α/A²`. -/
theorem hasFDerivWithinAt_invMapLInf {A : LInf X} {δ : ℝ} (hδ : 0 < δ) (hA : ∀ x, δ ≤ |A x|) :
    HasFDerivWithinAt (compMapLInf fun y => y⁻¹)
      (ContinuousLinearMap.mul ℝ (LInf X) (linfOfFun fun x => -(A x ^ 2)⁻¹))
      {B | ∀ x, B x ≠ 0} A := by
  have hfar : ∀ x, ∀ y, |y - A x| ≤ δ / 2 → δ / 2 ≤ |y| := fun x y hy => by
    have := abs_sub_abs_le_abs_sub (A x) y
    rw [abs_sub_comm] at hy
    linarith [hA x]
  set K : Set ℝ := {y | δ / 2 ≤ |y| ∧ |y| ≤ ‖A‖ + δ / 2} with hK
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)) ?_
    refine (Metric.isBounded_Icc (-(‖A‖ + δ / 2)) (‖A‖ + δ / 2)).subset fun y hy => ?_
    exact abs_le.1 hy.2
  have hK0 : ∀ y ∈ K, y ≠ 0 := fun y hy h => by
    subst h
    have := hy.1
    rw [abs_zero] at this
    linarith
  have hNK : {y | y ∈ {y : ℝ | y ≠ 0} ∧ ∃ x, |y - A x| ≤ δ / 2} ⊆ K := by
    rintro y ⟨-, x, hx⟩
    refine ⟨hfar x y hx, ?_⟩
    have := abs_apply_le_norm A x
    have := abs_sub_abs_le_abs_sub y (A x)
    linarith
  have hcont : ContinuousOn (fun y : ℝ => -(y ^ 2)⁻¹) K :=
    ((continuousOn_pow 2).inv₀ fun y hy => pow_ne_zero 2 (hK0 y hy)).neg
  have hAS : ∀ x, A x ∈ {y : ℝ | y ≠ 0} := fun x h => by
    have := hA x
    rw [h, abs_zero] at this
    linarith
  have hseg : ∀ x, ∀ y ∈ {y : ℝ | y ≠ 0}, |y - A x| ≤ δ / 2 → uIcc (A x) y ⊆ {y : ℝ | y ≠ 0} :=
    fun x y _ hy z hz h0 => by
      have h1 : |z - A x| ≤ δ / 2 := (abs_sub_left_of_mem_uIcc hz).trans hy
      have := hfar x z h1
      rw [h0, abs_zero] at this
      linarith
  have hd : ∀ y ∈ {y : ℝ | y ≠ 0}, HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(y ^ 2)⁻¹)
      {y : ℝ | y ≠ 0} y := fun y hy => (hasDerivAt_inv hy).hasDerivWithinAt
  have hUC : UniformContinuousOn (fun y : ℝ => -(y ^ 2)⁻¹)
      {y | y ∈ {y : ℝ | y ≠ 0} ∧ ∃ x, |y - A x| ≤ δ / 2} :=
    (hKc.uniformContinuousOn_of_continuous hcont).mono hNK
  exact hasFDerivWithinAt_compMapLInf (g := fun y => y⁻¹) (g' := fun y => -(y ^ 2)⁻¹)
    (S := {y | y ≠ 0}) (A := A) hAS (ρ := δ / 2) (by positivity) hseg hd hUC

/-- **Example 3.10.27** (van der Vaart and Wellner (2023), p. 533): `B ↦ 1/B` is Hadamard
differentiable at every `A` bounded away from zero, tangentially to all of `ℓ^∞(X)`. -/
theorem hadamardDiff_invMapLInf {A : LInf X} {δ : ℝ} (hδ : 0 < δ) (hA : ∀ x, δ ≤ |A x|) :
    HadamardDiff (compMapLInf fun y => y⁻¹) {B | ∀ x, B x ≠ 0} A univ
      (ContinuousLinearMap.mul ℝ (LInf X) (linfOfFun fun x => -(A x ^ 2)⁻¹)) :=
  HasFDerivWithinAt.hadamardDiff (hasFDerivWithinAt_invMapLInf hδ hA) univ

end Composition

/-! ### Non-vacuity -/

section NonVacuity

/-- Non-vacuity of `hasFDerivWithinAt_compMapLInf_of_ordConnected` on `S = ℝ` with an unbounded
derivative (the book's statement assumes a bounded derivative): the square map `B ↦ B²` on
`ℓ^∞(X)`, derivative `α ↦ 2Aα`. -/
example {X : Type*} (A : LInf X) :
    HasFDerivWithinAt (compMapLInf fun y => y ^ 2)
      (ContinuousLinearMap.mul ℝ (LInf X) (linfOfFun fun x => 2 * A x)) {B | ∀ x, B x ∈ univ}
      A := by
  have hL : LipschitzWith 2 (fun y : ℝ => 2 * y) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]; norm_num
  exact hasFDerivWithinAt_compMapLInf_of_ordConnected (S := univ) (g' := fun y => 2 * y)
    ordConnected_univ (fun y _ => by simpa using (hasDerivAt_pow 2 y))
    hL.uniformContinuous.uniformContinuousOn fun _ => mem_univ _

/-- Non-vacuity of `hadamardDiff_compMapLInf_of_ordConnected` (the book's form): `g = sin` on
`(0, 1)` (derivative `cos`, `1`-Lipschitz), at the constant function `1/2`. -/
example : HadamardDiff (compMapLInf Real.sin) {B | ∀ x, B x ∈ Ioo (0 : ℝ) 1}
    (linfOfFun fun _ : ℕ => (1 / 2 : ℝ)) univ
    (ContinuousLinearMap.mul ℝ (LInf ℕ)
      (linfOfFun fun x => Real.cos (linfOfFun (fun _ : ℕ => (1 / 2 : ℝ)) x))) := by
  have hA : ∀ x : ℕ, linfOfFun (fun _ : ℕ => (1 / 2 : ℝ)) x = 1 / 2 :=
    linfOfFun_apply (M := 1 / 2) fun _ => by norm_num [abs_of_pos]
  refine hadamardDiff_compMapLInf_of_ordConnected ordConnected_Ioo
    (fun y _ => (Real.hasDerivAt_sin y).hasDerivWithinAt)
    Real.lipschitzWith_cos.uniformContinuous.uniformContinuousOn fun x => ?_
  rw [hA]; norm_num

/-- Non-vacuity of `hadamardDiff_invMapLInf` (Example 3.10.27): `B ↦ 1/B` at the constant
function `1` on `ℕ`. -/
example : HadamardDiff (compMapLInf fun y => y⁻¹) {B | ∀ x, B x ≠ 0}
    (linfOfFun fun _ : ℕ => (1 : ℝ)) univ
    (ContinuousLinearMap.mul ℝ (LInf ℕ)
      (linfOfFun fun x => -(linfOfFun (fun _ : ℕ => (1 : ℝ)) x ^ 2)⁻¹)) := by
  have hA : ∀ x : ℕ, linfOfFun (fun _ : ℕ => (1 : ℝ)) x = 1 :=
    linfOfFun_apply (M := 1) fun _ => by norm_num
  exact hadamardDiff_invMapLInf one_pos fun x => by rw [hA]; norm_num

end NonVacuity

end EmpiricalProcess
