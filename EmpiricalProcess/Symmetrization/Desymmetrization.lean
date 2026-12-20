/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.Basic
import EmpiricalProcess.Maximal.Young
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Variance

/-!
# More symmetrization: convex `Φ`, desymmetrization

van der Vaart and Wellner (2023), §2.3.1–2.3.2: Lemma 2.3.1 (p. 172) for a general
nondecreasing convex `Φ`, and Lemma 2.3.6 (p. 175), both inequalities, for the empirical
process.

The model is that of `EmpiricalProcess.Symmetrization.Basic` (p. 172 and p. 175): the sample is the
coordinate projection on `(𝒳ⁿ, Pⁿ)` (i.i.d. coordinates only), the Rademacher signs live on the
extra factor `({±1}ⁿ, uniform)` (`rademacherMeasure`), and outer expectations are `outerLIntegral`
on these product spaces. Lemma 2.3.6 is stated in the book for arbitrary independent mean-zero
processes `Z₁, …, Zₙ`; here `Zᵢ(f) = f(Xᵢ) − P f` (the empirical process, "the empirical
distribution corresponds to taking `Zᵢ(f) = f(Xᵢ) − P f`", p. 175), with the `n⁻¹`-normalisation of
`ℙₙ − P` and `ℙₙ°` of Lemma 2.3.1. Lemma 2.3.6 is stated in the book for unnormalized sums; since
`t ↦ Φ (n * t)` is again nondecreasing and convex (`IsNondecConvex.comp_const_mul`), the
`n⁻¹`-normalized form here is equivalent over the class of `Φ`. The functions in `𝓕` are assumed
measurable and `P`-integrable (integrability, implicit in the book, is needed for `P f`).

## The function `Φ`

The book's `Φ : ℝ → ℝ` is nondecreasing and convex, and is only evaluated at nonnegative
arguments. Since the suprema here take values in `[0, ∞]`, the library encodes `Φ` as a map
`[0, ∞] → [0, ∞]` satisfying `IsNondecConvex` (the library's own convention): nondecreasing,
continuous (on `[0, ∞)` this follows from convexity and monotonicity; at `∞` it fixes
`Φ(∞) = lim Φ`), finite at finite arguments, and convex in the form
`Φ(a y + b z) ≤ a Φ y + b Φ z` for `a + b = 1`. A real `Φ` with `Φ(0) ≥ 0`, extended by
`Φ(∞) = lim Φ`, gives such a map (this embedding is not formalized); the general case reduces to
it by adding the constant `−Φ(0)`, which shifts both outer expectations by the same amount (all
measures are probability measures). The value at `∞` is the library's extension: the book's
`Φ : ℝ → ℝ` leaves `Φ(‖·‖)` undefined when the supremum is infinite. `Φ = id`
(`isNondecConvex_id`) and the extension `youngExt ψ` of a Young function
(`IsYoung.isNondecConvex_youngExt`) are instances.

## Main declarations

* `IsNondecConvex.map_lintegral_le`: Jensen's inequality `Φ(∫ h) ≤ ∫ Φ ∘ h` for `[0, ∞]`-valued
  measurable `h` and a probability measure (from Mathlib's `ConvexOn.map_integral_le` by
  truncation).
* `outerLIntegral_prod_le_lintegral_outerLIntegral`: `E*T ≤ E_ρ E*_μ T` when the second factor
  is countable and discrete (the case of Lemma 1.2.7, p. 11, used in the proof of Lemma 2.3.6).
* `symmetrizedSupCentered 𝓕 n m (x, e) = sup_{f ∈ 𝓕} |n⁻¹ ∑ eᵢ (f(xᵢ) − mᵢ f)|`.
* `outerLIntegral_map_empiricalSup_le`: **Lemma 2.3.6**, right inequality:
  `E*Φ(‖ℙₙ − P‖_𝓕) ≤ E*Φ(2 ‖n⁻¹ ∑ εᵢ (δ_{Xᵢ} − mᵢ)‖_𝓕)` for arbitrary centerings `mᵢ`.
* `outerLIntegral_map_empiricalSup_le_symmetrizedSup`: **Lemma 2.3.1** for general `Φ`.
* `outerLIntegral_map_half_symmetrizedSupCentered_le`: **Lemma 2.3.6**, left inequality
  (desymmetrization): `E*Φ(½ ‖n⁻¹ ∑ εᵢ (δ_{Xᵢ} − P)‖_𝓕) ≤ E*Φ(‖ℙₙ − P‖_𝓕)`.
* `outerLIntegral_symmetrizedSupCentered_le`: the case `Φ = id`,
  `E*‖n⁻¹ ∑ εᵢ (δ_{Xᵢ} − P)‖_𝓕 ≤ 2 E*‖ℙₙ − P‖_𝓕`.
* `mul_measure_lt_empiricalSup_le`: **Lemma 2.3.7** (symmetrization for probabilities, p. 176),
  `β P*(‖ℙₙ − P‖_𝓕 > t) ≤ 2 P*(4 ‖n⁻¹ ∑ εᵢ (δ_{Xᵢ} − mᵢ)‖_𝓕 > t)`;
  `one_sub_le_measure_two_mul_lt` and `mul_measure_lt_empiricalSup_le_of_variance_le`: its
  Chebyshev clause, `β = 1 − 4σ²/(n t²)` with `σ² ≥ sup_f var f`.

## Not formalized

Lemma 2.3.6 (left inequality) for general independent (not necessarily identically
distributed or empirical) processes `Zᵢ` (p. 175); the right inequality with `Φ(x) = x` and
Lemma 2.3.7, for distinct `Pᵢ` on `(𝒳^m, ⊗ Pᵢ)`, are `outerLIntegral_indepCenteredSup_le`
(`Donsker/IndependentProcesses.lean`) and `measure_iSup_enorm_sum_sub_lt_le`
(`Donsker/IndependentProcessesCLT.lean`); Lemmas 2.3.9 and 2.3.11
and Corollary 2.3.13 for general i.i.d. processes (they need weak convergence to a tight
Gaussian limit, Lévy's and Hoffmann-Jørgensen's inequalities; for the empirical process of a
pointwise measurable class with an integrable envelope they are in
`Symmetrization/WeakSecondMoment.lean`, `Symmetrization/DonskerMoments.lean` and
`Symmetrization/DonskerEnvelopeTail.lean`); and §2.3.3 (separable versions, Lemma 2.3.14,
Theorems 2.3.15, 2.3.16 and 2.3.18, and the consistent lifting of Proposition 2.3.17, which the
book takes from Talagrand (1982)).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Nondecreasing convex functions on `[0, ∞]` -/

/-- The library's encoding of the book's "nondecreasing, convex `Φ`" (Lemmas 2.3.1 and 2.3.6,
pp. 172, 175) on `[0, ∞]`; see the module docstring. -/
structure IsNondecConvex (Φ : ℝ≥0∞ → ℝ≥0∞) : Prop where
  mono : Monotone Φ
  continuous : Continuous Φ
  ne_top : ∀ t, t ≠ ⊤ → Φ t ≠ ⊤
  convex : ∀ a b : ℝ≥0∞, a + b = 1 → ∀ y z, Φ (a * y + b * z) ≤ a * Φ y + b * Φ z

theorem isNondecConvex_id : IsNondecConvex id :=
  ⟨monotone_id, continuous_id, fun _ h => h, fun _ _ _ _ _ => le_rfl⟩

/-- The extension `youngExt ψ` of a Young function (p. 144) is nondecreasing and convex. -/
theorem IsYoung.isNondecConvex_youngExt {ψ : ℝ → ℝ} (hψ : IsYoung ψ) :
    IsNondecConvex (youngExt ψ) :=
  ⟨hψ.monotone_youngExt, hψ.continuous_youngExt,
    fun _ h => by rw [youngExt_of_ne_top ψ h]; exact ENNReal.ofReal_ne_top,
    fun _ _ hab y z => hψ.youngExt_add_le hab y z⟩

namespace IsNondecConvex

variable {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : IsNondecConvex Φ)
include hΦ

/-- `t ↦ Φ (c t)` is again nondecreasing and convex for finite `c`. -/
theorem comp_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) : IsNondecConvex fun t => Φ (c * t) where
  mono _ _ h := hΦ.mono (mul_le_mul_right h c)
  continuous := hΦ.continuous.comp (ENNReal.continuous_const_mul hc)
  ne_top t ht := hΦ.ne_top _ (ENNReal.mul_ne_top hc ht)
  convex a b hab y z := by
    have : c * (a * y + b * z) = a * (c * y) + b * (c * z) := by ring
    rw [this]
    exact hΦ.convex a b hab _ _

/-- `Φ` of a supremum over a set is bounded by any common bound of `Φ` of the terms and of
`Φ 0` (for the empty set). -/
theorem map_iSup₂_le {ι : Type*} {s : Set ι} {a : ι → ℝ≥0∞} {c : ℝ≥0∞} (h0 : Φ 0 ≤ c)
    (h : ∀ i ∈ s, Φ (a i) ≤ c) : Φ (⨆ i ∈ s, a i) ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using h0
  have : Nonempty s := hs.to_subtype
  rw [iSup_subtype', hΦ.mono.map_ciSup_of_continuousAt hΦ.continuous.continuousAt
    (OrderTop.bddAbove _)]
  exact iSup_le fun i => h i i.2

/-- The real function `t ↦ Φ(t)` on `[0, ∞)` is convex. -/
theorem convexOn_toReal : ConvexOn ℝ (Ici 0) fun t : ℝ => (Φ (ENNReal.ofReal t)).toReal := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have key := hΦ.convex (ENNReal.ofReal a) (ENNReal.ofReal b)
    (by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]) (ENNReal.ofReal x)
    (ENNReal.ofReal y)
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (mul_nonneg ha (mem_Ici.1 hx)) (mul_nonneg hb (mem_Ici.1 hy))] at key
  have h1 : ENNReal.ofReal a * Φ (ENNReal.ofReal x) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΦ.ne_top _ ENNReal.ofReal_ne_top)
  have h2 : ENNReal.ofReal b * Φ (ENNReal.ofReal y) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΦ.ne_top _ ENNReal.ofReal_ne_top)
  calc (Φ (ENNReal.ofReal (a * x + b * y))).toReal
      ≤ (ENNReal.ofReal a * Φ (ENNReal.ofReal x) +
          ENNReal.ofReal b * Φ (ENNReal.ofReal y)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) key
    _ = _ := by
        rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

theorem continuous_toReal : Continuous fun t : ℝ => (Φ (ENNReal.ofReal t)).toReal := by
  rw [continuous_iff_continuousAt]
  intro t
  have h2 : ContinuousAt (fun s : ℝ => Φ (ENNReal.ofReal s)) t :=
    (hΦ.continuous.comp ENNReal.continuous_ofReal).continuousAt
  exact ContinuousAt.comp (g := ENNReal.toReal) (f := fun s : ℝ => Φ (ENNReal.ofReal s))
    (ENNReal.continuousAt_toReal (hΦ.ne_top _ ENNReal.ofReal_ne_top)) h2

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]

/-- Jensen's inequality for a bounded `[0, ∞]`-valued measurable map. -/
theorem map_lintegral_le_of_le {h : Y → ℝ≥0∞} (hh : Measurable h) {k : ℝ≥0∞} (hk : k ≠ ⊤)
    (hhk : ∀ y, h y ≤ k) : Φ (∫⁻ y, h y ∂ν) ≤ ∫⁻ y, Φ (h y) ∂ν := by
  set g : Y → ℝ := fun y => (h y).toReal with hg
  set φ : ℝ → ℝ := fun t => (Φ (ENNReal.ofReal t)).toReal with hφ
  have hfin : ∀ y, h y ≠ ⊤ := fun y => ne_top_of_le_ne_top hk (hhk y)
  have hofg : ∀ y, ENNReal.ofReal (g y) = h y := fun y => ENNReal.ofReal_toReal (hfin y)
  have hgnn : ∀ y, 0 ≤ g y := fun y => ENNReal.toReal_nonneg
  have hgi : Integrable g ν := by
    refine Integrable.of_bound hh.ennreal_toReal.aestronglyMeasurable k.toReal
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hgnn y)]
    exact ENNReal.toReal_mono hk (hhk y)
  have hφg : ∀ y, φ (g y) = (Φ (h y)).toReal := fun y => by simp only [hφ, hofg]
  have hφgi : Integrable (φ ∘ g) ν := by
    have : φ ∘ g = fun y => (Φ (h y)).toReal := funext hφg
    rw [this]
    refine Integrable.of_bound
      (hΦ.continuous.measurable.comp hh).ennreal_toReal.aestronglyMeasurable
      (Φ k).toReal (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (hΦ.ne_top _ hk) (hΦ.mono (hhk y))
  have hJ := hΦ.convexOn_toReal.map_integral_le hΦ.continuous_toReal.continuousOn isClosed_Ici
    (ae_of_all _ hgnn) hgi hφgi
  have h1 : ∫⁻ y, h y ∂ν = ENNReal.ofReal (∫ y, g y ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hgnn)]
    simp only [hofg]
  have h2 : ∫⁻ y, Φ (h y) ∂ν = ENNReal.ofReal (∫ y, φ (g y) ∂ν) := by
    rw [show (∫ y, φ (g y) ∂ν) = ∫ y, (φ ∘ g) y ∂ν from rfl,
      ofReal_integral_eq_lintegral_ofReal hφgi (ae_of_all _ fun y => ENNReal.toReal_nonneg)]
    refine lintegral_congr fun y => ?_
    simp only [Function.comp_apply, hφg]
    exact (ENNReal.ofReal_toReal (hΦ.ne_top _ (hfin y))).symm
  rw [h1, h2, ← ENNReal.ofReal_toReal (hΦ.ne_top _ ENNReal.ofReal_ne_top)]
  exact ENNReal.ofReal_le_ofReal hJ

/-- **Jensen's inequality** for `[0, ∞]`-valued measurable maps and a probability measure:
`Φ(∫ h dν) ≤ ∫ Φ ∘ h dν`. -/
theorem map_lintegral_le {h : Y → ℝ≥0∞} (hh : Measurable h) :
    Φ (∫⁻ y, h y ∂ν) ≤ ∫⁻ y, Φ (h y) ∂ν := by
  set hk : ℕ → Y → ℝ≥0∞ := fun k y => min (h y) k with hhk
  have hmono : Monotone hk := fun j k hjk y =>
    min_le_min_left _ (Nat.cast_le.2 hjk)
  have hsup : ∀ y, ⨆ k, hk k y = h y := fun y => by
    simp only [hhk]
    rw [← inf_iSup_eq, ENNReal.iSup_natCast]
    exact min_eq_left le_top
  have hlim : Tendsto (fun k => ∫⁻ y, hk k y ∂ν) atTop (𝓝 (∫⁻ y, h y ∂ν)) := by
    have := tendsto_atTop_iSup (f := fun k => ∫⁻ y, hk k y ∂ν)
      (fun j k hjk => lintegral_mono fun y => hmono hjk y)
    rwa [← lintegral_iSup (fun k => hh.min measurable_const) hmono, lintegral_congr hsup]
      at this
  refine le_of_tendsto' ((hΦ.continuous.tendsto _).comp hlim) fun k => ?_
  calc Φ (∫⁻ y, hk k y ∂ν) ≤ ∫⁻ y, Φ (hk k y) ∂ν :=
        hΦ.map_lintegral_le_of_le (hh.min measurable_const) (ENNReal.natCast_ne_top k)
          fun y => min_le_right _ _
    _ ≤ ∫⁻ y, Φ (h y) ∂ν := lintegral_mono fun y => hΦ.mono (min_le_left _ _)

end IsNondecConvex

/-! ### Outer integrals over a product with a countable discrete factor -/

/-- `E*T ≤ E_ν E*_μ T` on `μ × ν` when the second factor is countable with measurable
singletons. This is the inequality from Lemma 1.2.7 (p. 11) that the proof of Lemma 2.3.6
(p. 175) uses; for a discrete factor it needs no Lipschitz condition: the sectionwise measurable
covers form a jointly measurable majorant. -/
theorem outerLIntegral_prod_le_lintegral_outerLIntegral {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] {μ : Measure α}
    [IsFiniteMeasure μ] {ν : Measure β} [SFinite ν] (T : α × β → ℝ≥0∞) :
    outerLIntegral (μ.prod ν) T ≤ ∫⁻ b, outerLIntegral μ (fun a => T (a, b)) ∂ν := by
  set U : α × β → ℝ≥0∞ := fun p => measurableCover μ (fun a => T (a, p.2)) p.1 with hU
  have hUm : Measurable U :=
    measurable_from_prod_countable_left fun b =>
      measurable_measurableCover μ (fun a => T (a, b))
  calc outerLIntegral (μ.prod ν) T ≤ ∫⁻ p, U p ∂(μ.prod ν) :=
        outerLIntegral_le_lintegral hUm fun p =>
          le_measurableCover μ (fun a => T (a, p.2)) p.1
    _ = ∫⁻ b, ∫⁻ a, U (a, b) ∂μ ∂ν := lintegral_prod_symm U hUm.aemeasurable
    _ = _ := lintegral_congr fun b =>
        (outerLIntegral_eq_lintegral_measurableCover (μ := μ) (fun a => T (a, b))).symm

/-! ### Centered symmetrized suprema -/

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `sup_{f ∈ 𝓕} |n⁻¹ ∑ eᵢ (f(xᵢ) − mᵢ f)|` at the sample `x` and signs `e`: the symmetrized
process `n⁻¹ ∑ εᵢ (Zᵢ − μᵢ)` of Lemma 2.3.6 (p. 175) for `Zᵢ(f) = f(Xᵢ) − P f`, with
`mᵢ f = P f + μᵢ(f)`. -/
noncomputable def symmetrizedSupCentered (𝓕 : Set (𝒳 → ℝ)) (n : ℕ)
    (m : Fin n → (𝒳 → ℝ) → ℝ) (p : (Fin n → 𝒳) × (Fin n → Bool)) : ℝ≥0∞ :=
  ⨆ f ∈ 𝓕, ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i) * (f (p.1 i) - m i f)‖ₑ

omit [MeasurableSpace 𝒳] in
theorem symmetrizedSupCentered_zero (𝓕 : Set (𝒳 → ℝ)) (n : ℕ) :
    symmetrizedSupCentered 𝓕 n (fun _ _ => 0) = symmetrizedSup 𝓕 n := by
  funext p
  simp [symmetrizedSupCentered, symmetrizedSup]

theorem empiricalSup_eq_symmetrizedSupCentered (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) {n : ℕ}
    (x : Fin n → 𝒳) :
    empiricalSup P 𝓕 n x =
      symmetrizedSupCentered 𝓕 n (fun _ f => ∫ y, f y ∂P) (x, fun _ => true) := by
  simp [empiricalSup, symmetrizedSupCentered]

omit [MeasurableSpace 𝒳] in
/-- The triangle inequality separating two samples, with any centering. -/
theorem diffSup_le_symmetrizedSupCentered (𝓕 : Set (𝒳 → ℝ)) {n : ℕ}
    (m : Fin n → (𝒳 → ℝ) → ℝ) (e : Fin n → Bool) (x y : Fin n → 𝒳) :
    diffSup 𝓕 n e (x, y) ≤
      symmetrizedSupCentered 𝓕 n m (x, e) + symmetrizedSupCentered 𝓕 n m (y, e) := by
  refine iSup₂_le fun f hf => ?_
  calc ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (x i) - f (y i))‖ₑ
      = ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (x i) - m i f) -
          (n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (y i) - m i f)‖ₑ := by
        congr 1
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 2
        funext i
        ring
    _ ≤ ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (x i) - m i f)‖ₑ +
          ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (y i) - m i f)‖ₑ := enorm_sub_le
    _ ≤ _ := add_le_add (le_iSup₂_of_le f hf le_rfl) (le_iSup₂_of_le f hf le_rfl)

/-- The triangle inequality for the unsigned difference: `D(x, y) ≤ ‖ℙₙ − P‖(x) + ‖ℙₙ − P‖(y)`. -/
theorem diffSup_le_empiricalSup (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) {n : ℕ}
    (x y : Fin n → 𝒳) :
    diffSup 𝓕 n (fun _ => true) (x, y) ≤ empiricalSup P 𝓕 n x + empiricalSup P 𝓕 n y := by
  rw [empiricalSup_eq_symmetrizedSupCentered, empiricalSup_eq_symmetrizedSupCentered]
  exact diffSup_le_symmetrizedSupCentered 𝓕 _ _ x y

/-- `u + v = 2⁻¹ (2u) + 2⁻¹ (2v)` in `[0, ∞]`. -/
private theorem add_eq_inv_two_mul_two_mul (u v : ℝ≥0∞) :
    u + v = 2⁻¹ * (2 * u) + 2⁻¹ * (2 * v) := by
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_mul, one_mul]

variable (P : Measure 𝒳) [IsProbabilityMeasure P]

/-- First step of the proofs of Lemmas 2.3.1 and 2.3.6 (pp. 172, 175), for a general `Φ`: for a
fixed sample `x` and fixed signs `e`, with `Y` an independent copy of the sample,
`Φ(sup_f |n⁻¹ ∑ eᵢ (f(xᵢ) − P f)|) ≤ E*_Y Φ(sup_f |n⁻¹ ∑ eᵢ (f(xᵢ) − f(Yᵢ))|)`
(`P f = E f(Yᵢ)` and Jensen's inequality). -/
theorem map_symmetrizedSupCentered_le {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : IsNondecConvex Φ)
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) {n : ℕ}
    (x : Fin n → 𝒳) (e : Fin n → Bool) :
    Φ (symmetrizedSupCentered 𝓕 n (fun _ f => ∫ y, f y ∂P) (x, e)) ≤
      outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun y => Φ (diffSup 𝓕 n e (x, y))) := by
  set Pn := Measure.pi fun _ : Fin n => P
  refine hΦ.map_iSup₂_le ?_ fun f hf => ?_
  · calc Φ 0 = ∫⁻ _, Φ 0 ∂Pn := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ y, Φ (diffSup 𝓕 n e (x, y)) ∂Pn := lintegral_mono fun y => hΦ.mono zero_le
      _ ≤ _ := lintegral_le_outerLIntegral _ _
  have hint : ∀ i, Integrable (fun y : Fin n → 𝒳 => f (y i)) Pn := fun i =>
    ((measurePreserving_eval (μ := fun _ : Fin n => P) i).integrable_comp
      (h𝓕m f hf).aestronglyMeasurable).2 (h𝓕i f hf)
  have heval : ∀ i, ∫ y, f (y i) ∂Pn = ∫ y, f y ∂P := fun i => by
    rw [← (measurePreserving_eval (μ := fun _ : Fin n => P) i).map_eq]
    exact (integral_map (measurable_pi_apply i).aemeasurable
      (h𝓕m f hf).aestronglyMeasurable).symm
  have hint' : ∀ i, Integrable
      (fun y : Fin n → 𝒳 => boolSign (e i) * (f (x i) - f (y i))) Pn := fun i =>
    ((integrable_const _).sub (hint i)).const_mul _
  have hkey : (n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (x i) - ∫ y, f y ∂P) =
      ∫ y, (n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (x i) - f (y i)) ∂Pn := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint' i]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_sub (integrable_const _) (hint i), integral_const, heval i]
    simp
  have hmeas : Measurable fun y : Fin n → 𝒳 =>
      ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (x i) - f (y i))‖ₑ :=
    (measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_const.mul
      (measurable_const.sub ((h𝓕m f hf).comp (measurable_pi_apply i))))).enorm
  show Φ ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (x i) - ∫ y, f y ∂P)‖ₑ ≤ _
  rw [hkey]
  calc Φ ‖∫ y, (n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (x i) - f (y i)) ∂Pn‖ₑ
      ≤ Φ (∫⁻ y, ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (x i) - f (y i))‖ₑ ∂Pn) :=
        hΦ.mono (eNorm_integral_le_lintegral_eNorm _)
    _ ≤ ∫⁻ y, Φ ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (x i) - f (y i))‖ₑ ∂Pn :=
        hΦ.map_lintegral_le hmeas
    _ ≤ ∫⁻ y, Φ (diffSup 𝓕 n e (x, y)) ∂Pn :=
        lintegral_mono fun y => hΦ.mono (le_iSup₂_of_le f hf le_rfl)
    _ ≤ _ := lintegral_le_outerLIntegral _ _


/-! ### Rearranging the factors -/

section Rearrange

variable {n : ℕ}

/-- Perfectness of the coordinate projections (Lemma 1.2.5, p. 10) after rearranging the
factors: on `(signs) × (𝒳ⁿ × 𝒳ⁿ)`, a map of the first sample and the signs has the outer
integral it has on `𝒳ⁿ × (signs)`. -/
theorem outerLIntegral_rad_prod_comp_fst (T : (Fin n → 𝒳) × (Fin n → Bool) → ℝ≥0∞) :
    outerLIntegral ((rademacherMeasure n).prod
        ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P)))
        (fun q => T (q.2.1, q.1)) =
      outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n)) T := by
  set Pn := Measure.pi fun _ : Fin n => P
  set ρ := rademacherMeasure n
  set E₁ : (Fin n → Bool) × ((Fin n → 𝒳) × (Fin n → 𝒳)) ≃ᵐ
      ((Fin n → 𝒳) × (Fin n → Bool)) × (Fin n → 𝒳) :=
    MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)) with hE₁
  have hE₁ : MeasurePreserving E₁ (ρ.prod (Pn.prod Pn)) ((Pn.prod ρ).prod Pn) :=
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id Pn))).comp
      (measurePreserving_prodAssoc ρ Pn Pn).symm
  have : (fun q : (Fin n → Bool) × ((Fin n → 𝒳) × (Fin n → 𝒳)) => T (q.2.1, q.1)) =
      (T ∘ Prod.fst) ∘ E₁ := by
    funext q
    rfl
  rw [this, outerLIntegral_comp_measurableEquiv E₁ hE₁, outerLIntegral_comp_fst]

/-- The same for the second sample. -/
theorem outerLIntegral_rad_prod_comp_snd (T : (Fin n → 𝒳) × (Fin n → Bool) → ℝ≥0∞) :
    outerLIntegral ((rademacherMeasure n).prod
        ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P)))
        (fun q => T (q.2.2, q.1)) =
      outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n)) T := by
  set Pn := Measure.pi fun _ : Fin n => P
  set ρ := rademacherMeasure n
  set E₀ : (Fin n → Bool) × ((Fin n → 𝒳) × (Fin n → 𝒳)) ≃ᵐ
      (Fin n → Bool) × ((Fin n → 𝒳) × (Fin n → 𝒳)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm with hE₀
  have hE₀ : MeasurePreserving E₀ (ρ.prod (Pn.prod Pn)) (ρ.prod (Pn.prod Pn)) :=
    (MeasurePreserving.id ρ).prod Measure.measurePreserving_swap
  have : (fun q : (Fin n → Bool) × ((Fin n → 𝒳) × (Fin n → 𝒳)) => T (q.2.2, q.1)) =
      (fun q => T (q.2.1, q.1)) ∘ E₀ := by
    funext q
    rfl
  rw [this, outerLIntegral_comp_measurableEquiv E₀ hE₀, outerLIntegral_rad_prod_comp_fst]

/-- On `𝒳ⁿ × 𝒳ⁿ`, a map of the second sample has the outer integral it has on `𝒳ⁿ`. -/
theorem outerLIntegral_prod_comp_snd (T : (Fin n → 𝒳) → ℝ≥0∞) :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P))
        (fun q => T q.2) = outerLIntegral (Measure.pi fun _ : Fin n => P) T := by
  set Pn := Measure.pi fun _ : Fin n => P
  have : (fun q : (Fin n → 𝒳) × (Fin n → 𝒳) => T q.2) =
      (T ∘ Prod.fst) ∘ (MeasurableEquiv.prodComm : _ ≃ᵐ _) := by
    funext q
    rfl
  rw [this, outerLIntegral_comp_measurableEquiv _ Measure.measurePreserving_swap,
    outerLIntegral_comp_fst]

/-- Invariance of `E*Φ(sup_f |n⁻¹ ∑ eᵢ (f(xᵢ) − f(yᵢ))|)` under the signs `e` (p. 173). -/
theorem outerLIntegral_comp_diffSup_eq (𝓕 : Set (𝒳 → ℝ)) (Φ : ℝ≥0∞ → ℝ≥0∞)
    (e : Fin n → Bool) :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P))
        (fun q => Φ (diffSup 𝓕 n e q)) =
      outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P))
        (fun q => Φ (diffSup 𝓕 n (fun _ => true) q)) := by
  have : (fun q => Φ (diffSup 𝓕 n e q)) =
      (fun q => Φ (diffSup 𝓕 n (fun _ => true) q)) ∘ swapBySign e := by
    rw [← diffSup_comp_swapBySign 𝓕 e]
    rfl
  rw [this, outerLIntegral_comp_involutive (measurePreserving_swapBySign P e)
    (swapBySign_involutive e)]

end Rearrange

/-! ### Lemma 2.3.6 and Lemma 2.3.1 for convex `Φ` -/

/-- **Lemma 2.3.6** (p. 175), right inequality, for the empirical process
(`Zᵢ(f) = f(Xᵢ) − P f`): for every nondecreasing convex `Φ`, every class `𝓕` of measurable,
`P`-integrable functions and arbitrary centerings `mᵢ : 𝓕 → ℝ`,
`E*Φ(‖ℙₙ − P‖_𝓕) ≤ E*Φ(2 sup_{f ∈ 𝓕} |n⁻¹ ∑ εᵢ (f(Xᵢ) − mᵢ f)|)`.
The book's `μᵢ` is `mᵢ − P` here. The book says the proof follows "by similar arguments as in
the proof of Lemma 2.3.1"; it is that proof with Jensen's inequality for `Φ` at the first step
and convexity of `Φ` at the triangle inequality. -/
theorem outerLIntegral_map_empiricalSup_le {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : IsNondecConvex Φ)
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) (n : ℕ)
    (m : Fin n → (𝒳 → ℝ) → ℝ) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => Φ (empiricalSup P 𝓕 n x)) ≤
      outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
        (fun p => Φ (2 * symmetrizedSupCentered 𝓕 n m p)) := by
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  set ρ := rademacherMeasure n
  set μ₂ := Pn.prod Pn
  set D := diffSup 𝓕 n (fun _ => true)
  set S := symmetrizedSupCentered 𝓕 n m
  -- Jensen and Fubini (Lemma 1.2.6)
  have h1 : outerLIntegral Pn (fun x => Φ (empiricalSup P 𝓕 n x)) ≤
      outerLIntegral μ₂ (fun q => Φ (D q)) := by
    refine (outerLIntegral_mono fun x => ?_).trans
      (outer_outer_le_outerLIntegral_prod (fun q => Φ (D q)))
    rw [empiricalSup_eq_symmetrizedSupCentered]
    exact map_symmetrizedSupCentered_le P hΦ h𝓕m h𝓕i x _
  -- averaging over the signs, and Fubini again
  have h3 : outerLIntegral μ₂ (fun q => Φ (D q)) ≤
      outerLIntegral (ρ.prod μ₂) fun q => Φ (diffSup 𝓕 n q.1 q.2) := by
    calc outerLIntegral μ₂ (fun q => Φ (D q))
        = ∫⁻ e, outerLIntegral μ₂ (fun q => Φ (D q)) ∂ρ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ e, outerLIntegral μ₂ (fun q => Φ (diffSup 𝓕 n e q)) ∂ρ :=
          lintegral_congr fun e => (outerLIntegral_comp_diffSup_eq P 𝓕 Φ e).symm
      _ ≤ outerLIntegral ρ (fun e => outerLIntegral μ₂ (fun q => Φ (diffSup 𝓕 n e q))) :=
          lintegral_le_outerLIntegral _ _
      _ ≤ _ := outer_outer_le_outerLIntegral_prod (fun q => Φ (diffSup 𝓕 n q.1 q.2))
  -- the triangle inequality and convexity separate the two samples
  have h4 : ∀ q : (Fin n → Bool) × ((Fin n → 𝒳) × (Fin n → 𝒳)),
      Φ (diffSup 𝓕 n q.1 q.2) ≤
        2⁻¹ * Φ (2 * S (q.2.1, q.1)) + 2⁻¹ * Φ (2 * S (q.2.2, q.1)) := by
    rintro ⟨e, x, y⟩
    calc Φ (diffSup 𝓕 n e (x, y)) ≤ Φ (S (x, e) + S (y, e)) :=
          hΦ.mono (diffSup_le_symmetrizedSupCentered 𝓕 m e x y)
      _ = Φ (2⁻¹ * (2 * S (x, e)) + 2⁻¹ * (2 * S (y, e))) := by
          rw [add_eq_inv_two_mul_two_mul]
      _ ≤ _ := hΦ.convex _ _ ENNReal.inv_two_add_inv_two _ _
  calc outerLIntegral Pn (fun x => Φ (empiricalSup P 𝓕 n x))
      ≤ outerLIntegral μ₂ (fun q => Φ (D q)) := h1
    _ ≤ outerLIntegral (ρ.prod μ₂) fun q => Φ (diffSup 𝓕 n q.1 q.2) := h3
    _ ≤ outerLIntegral (ρ.prod μ₂)
          (fun q => 2⁻¹ * Φ (2 * S (q.2.1, q.1)) + 2⁻¹ * Φ (2 * S (q.2.2, q.1))) :=
        outerLIntegral_mono h4
    _ ≤ outerLIntegral (ρ.prod μ₂) (fun q => 2⁻¹ * Φ (2 * S (q.2.1, q.1))) +
          outerLIntegral (ρ.prod μ₂) (fun q => 2⁻¹ * Φ (2 * S (q.2.2, q.1))) :=
        outerLIntegral_add_le _ _
    _ ≤ 2⁻¹ * outerLIntegral (ρ.prod μ₂) (fun q => Φ (2 * S (q.2.1, q.1))) +
          2⁻¹ * outerLIntegral (ρ.prod μ₂) (fun q => Φ (2 * S (q.2.2, q.1))) :=
        add_le_add (outerLIntegral_const_mul_le _ _) (outerLIntegral_const_mul_le _ _)
    _ = _ := by
        rw [outerLIntegral_rad_prod_comp_fst P (fun p => Φ (2 * S p)),
          outerLIntegral_rad_prod_comp_snd P (fun p => Φ (2 * S p)), ← add_mul,
          ENNReal.inv_two_add_inv_two, one_mul]

/-- **Lemma 2.3.1** (symmetrization, p. 172) for every nondecreasing convex `Φ`:
`E*Φ(‖ℙₙ − P‖_𝓕) ≤ E*Φ(2 ‖ℙₙ°‖_𝓕)`. This is the case `mᵢ = 0` of
`outerLIntegral_map_empiricalSup_le`; `Φ = id` is `outerLIntegral_empiricalSup_le`. -/
theorem outerLIntegral_map_empiricalSup_le_symmetrizedSup {Φ : ℝ≥0∞ → ℝ≥0∞}
    (hΦ : IsNondecConvex Φ) {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) (n : ℕ) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => Φ (empiricalSup P 𝓕 n x)) ≤
      outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
        (fun p => Φ (2 * symmetrizedSup 𝓕 n p)) := by
  have h := outerLIntegral_map_empiricalSup_le P hΦ h𝓕m h𝓕i n (fun _ _ => 0)
  rwa [symmetrizedSupCentered_zero] at h

/-- **Lemma 2.3.6** (p. 175), left inequality (desymmetrization), for the empirical process:
for every nondecreasing convex `Φ` and every class `𝓕` of measurable, `P`-integrable functions,
`E*Φ(½ sup_{f ∈ 𝓕} |n⁻¹ ∑ εᵢ (f(Xᵢ) − P f)|) ≤ E*Φ(‖ℙₙ − P‖_𝓕)`.

The proof is the book's: for fixed signs `e`, Jensen's inequality over an independent copy `Y`
of the sample (with `E f(Yᵢ) = P f`) gives `Φ(½ ‖n⁻¹ ∑ eᵢ (δ_{Xᵢ} − P)‖) ≤
E*_Y Φ(½ ‖n⁻¹ ∑ eᵢ (δ_{Xᵢ} − δ_{Yᵢ})‖)`; the signs can be removed by exchanging `Xᵢ` and `Yᵢ`,
and then the triangle inequality and the convexity of `Φ` give the bound. The outer
expectation over the signs is an average over `{±1}ⁿ`
(`outerLIntegral_prod_le_lintegral_outerLIntegral`; the book's "cf. Lemma 1.2.7"). -/
theorem outerLIntegral_map_half_symmetrizedSupCentered_le {Φ : ℝ≥0∞ → ℝ≥0∞}
    (hΦ : IsNondecConvex Φ) {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) (n : ℕ) :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
        (fun p => Φ (2⁻¹ * symmetrizedSupCentered 𝓕 n (fun _ f => ∫ y, f y ∂P) p)) ≤
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => Φ (empiricalSup P 𝓕 n x)) := by
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  set ρ := rademacherMeasure n
  set μ₂ := Pn.prod Pn
  set D := diffSup 𝓕 n (fun _ => true)
  set S := symmetrizedSupCentered 𝓕 n (fun _ f => ∫ y, f y ∂P)
  set E := empiricalSup P 𝓕 n
  set Ψ : ℝ≥0∞ → ℝ≥0∞ := fun t => Φ (2⁻¹ * t) with hΨ
  have hΨc : IsNondecConvex Ψ := hΦ.comp_const_mul (ENNReal.inv_ne_top.2 two_ne_zero)
  set G : (Fin n → 𝒳) × (Fin n → Bool) → ℝ≥0∞ :=
    fun p => outerLIntegral Pn (fun y => Ψ (diffSup 𝓕 n p.2 (p.1, y))) with hG
  -- Jensen over the independent copy, for fixed signs
  have ha : ∀ p, Ψ (S p) ≤ G p := fun p => map_symmetrizedSupCentered_le P hΨc h𝓕m h𝓕i p.1 p.2
  -- Fubini, and removal of the signs
  have hc : ∀ e, outerLIntegral Pn (fun x => G (x, e)) ≤ outerLIntegral μ₂ (fun q => Ψ (D q)) :=
    fun e => (outer_outer_le_outerLIntegral_prod (fun q => Ψ (diffSup 𝓕 n e q))).trans_eq
      (outerLIntegral_comp_diffSup_eq P 𝓕 Ψ e)
  -- the triangle inequality and convexity
  have hd : ∀ q : (Fin n → 𝒳) × (Fin n → 𝒳), Ψ (D q) ≤ 2⁻¹ * Φ (E q.1) + 2⁻¹ * Φ (E q.2) := by
    rintro ⟨x, y⟩
    calc Ψ (D (x, y)) ≤ Ψ (E x + E y) := hΨc.mono (diffSup_le_empiricalSup P 𝓕 x y)
      _ = Φ (2⁻¹ * E x + 2⁻¹ * E y) := by simp only [hΨ, mul_add]
      _ ≤ _ := hΦ.convex _ _ ENNReal.inv_two_add_inv_two _ _
  have he1 : outerLIntegral μ₂ (fun q => Φ (E q.1)) = outerLIntegral Pn (fun x => Φ (E x)) :=
    outerLIntegral_comp_fst (fun x => Φ (E x))
  have he2 : outerLIntegral μ₂ (fun q => Φ (E q.2)) = outerLIntegral Pn (fun x => Φ (E x)) :=
    outerLIntegral_prod_comp_snd P (fun x => Φ (E x))
  calc outerLIntegral (Pn.prod ρ) (fun p => Ψ (S p))
      ≤ outerLIntegral (Pn.prod ρ) G := outerLIntegral_mono ha
    _ ≤ ∫⁻ e, outerLIntegral Pn (fun x => G (x, e)) ∂ρ :=
        outerLIntegral_prod_le_lintegral_outerLIntegral G
    _ ≤ ∫⁻ _, outerLIntegral μ₂ (fun q => Ψ (D q)) ∂ρ := lintegral_mono hc
    _ = outerLIntegral μ₂ (fun q => Ψ (D q)) := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ outerLIntegral μ₂ (fun q => 2⁻¹ * Φ (E q.1) + 2⁻¹ * Φ (E q.2)) :=
        outerLIntegral_mono hd
    _ ≤ outerLIntegral μ₂ (fun q => 2⁻¹ * Φ (E q.1)) +
          outerLIntegral μ₂ (fun q => 2⁻¹ * Φ (E q.2)) := outerLIntegral_add_le _ _
    _ ≤ 2⁻¹ * outerLIntegral μ₂ (fun q => Φ (E q.1)) +
          2⁻¹ * outerLIntegral μ₂ (fun q => Φ (E q.2)) :=
        add_le_add (outerLIntegral_const_mul_le _ _) (outerLIntegral_const_mul_le _ _)
    _ = _ := by rw [he1, he2, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- **Lemma 2.3.6** (p. 175), left inequality, with `Φ(x) = x`:
`E* sup_{f ∈ 𝓕} |n⁻¹ ∑ εᵢ (f(Xᵢ) − P f)| ≤ 2 E*‖ℙₙ − P‖_𝓕`. With
`outerLIntegral_map_empiricalSup_le` for `mᵢ f = P f` this shows that the two outer
expectations are comparable within the factor `2` (p. 175). -/
theorem outerLIntegral_symmetrizedSupCentered_le {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) (n : ℕ) :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
        (symmetrizedSupCentered 𝓕 n (fun _ f => ∫ y, f y ∂P)) ≤
      2 * outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P 𝓕 n) := by
  set S := symmetrizedSupCentered 𝓕 n (fun _ f => ∫ y, f y ∂P)
  have h := outerLIntegral_map_half_symmetrizedSupCentered_le P isNondecConvex_id h𝓕m h𝓕i n
  have hc := outerLIntegral_const_mul
    (μ := (Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n)) (2⁻¹ : ℝ≥0) S
  rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat] at hc
  simp only [id] at h
  rw [hc] at h
  calc outerLIntegral _ S = 2 * (2⁻¹ * outerLIntegral _ S) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ _ := by gcongr


/-! ### Lemma 2.3.7: symmetrization for probabilities -/

/-- **Lemma 2.3.7** (symmetrization for probabilities, p. 176), for the empirical process
(`Zᵢ(f) = f(Xᵢ) − P f`): for every class `𝓕`, arbitrary centerings `mᵢ` (the book's `μᵢ` is
`mᵢ − P`), every `t` and every `β` with `β ≤ Pⁿ(2 |n⁻¹ ∑ (f(Yᵢ) − P f)| < t)` for all `f ∈ 𝓕`,
`β P*(‖ℙₙ − P‖_𝓕 > t) ≤ 2 P*(4 sup_{f ∈ 𝓕} |n⁻¹ ∑ εᵢ (f(Xᵢ) − mᵢ f)| > t)`.
Here `P*` is the outer measure (`μ` applied to an arbitrary set), as in the book; no
measurability of `𝓕` is needed, and the book's `n`-unnormalized sums are rescaled by `n⁻¹` on both
sides. Here `t` and `β` range over `[0, ∞]`, dropping the book's `x > 0` (the cases `t = 0` and
`t = ∞` are trivial), and the hypothesis "for all `f`" replaces the book's infimum. The final
clause of the lemma (`β = 1 − (4n/x²) sup_f var Z₁(f)` by Chebyshev's inequality, with
`x = n t`) is `mul_measure_lt_empiricalSup_le_of_variance_le`. -/
theorem mul_measure_lt_empiricalSup_le (𝓕 : Set (𝒳 → ℝ)) (n : ℕ) (m : Fin n → (𝒳 → ℝ) → ℝ)
    {t β : ℝ≥0∞}
    (hβ : ∀ f ∈ 𝓕, β ≤ (Measure.pi fun _ : Fin n => P)
      {y | 2 * ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P)‖ₑ < t}) :
    β * (Measure.pi fun _ : Fin n => P) {x | t < empiricalSup P 𝓕 n x} ≤
      2 * ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
        {p | t < 4 * symmetrizedSupCentered 𝓕 n m p} := by
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  set ρ := rademacherMeasure n
  set μ₂ := Pn.prod Pn
  set D := diffSup 𝓕 n (fun _ => true)
  set S := symmetrizedSupCentered 𝓕 n m
  set E := empiricalSup P 𝓕 n
  set A := {x | t < E x} with hA
  set K : ℝ≥0∞ → ℝ≥0∞ := {s | t < 2 * s}.indicator fun _ => 1 with hK
  set L : ℝ≥0∞ → ℝ≥0∞ := {s | t < 4 * s}.indicator fun _ => 1 with hL
  rcases A.eq_empty_or_nonempty with hA0 | ⟨x₀, hx₀⟩
  · rw [hA0, measure_empty, mul_zero]
    exact zero_le
  have hβtop : β ≠ ⊤ := by
    obtain ⟨f, hf, -⟩ := lt_biSup_iff.1 (show t < E x₀ from hx₀)
    exact ne_top_of_le_ne_top (measure_ne_top Pn _) (hβ f hf)
  -- for a fixed sample in `A`, the bound holds for the copy `Y`
  have h1 : ∀ x, β * A.indicator (fun _ => 1) x ≤ outerLIntegral Pn (fun y => K (D (x, y))) := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, mul_one]
      obtain ⟨f, hf, hlt⟩ := lt_biSup_iff.1 (show t < E x from hx)
      have htop : t ≠ ⊤ := ne_top_of_lt hlt
      have hsub : {y | 2 * ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P)‖ₑ < t} ⊆
          {y | t < 2 * D (x, y)} := by
        intro y hy
        simp only [mem_ofPred_eq] at hy ⊢
        set a := ‖(n : ℝ)⁻¹ * ∑ i, (f (x i) - ∫ z, f z ∂P)‖ₑ
        set b := ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P)‖ₑ
        set v := ‖(n : ℝ)⁻¹ * ∑ i, boolSign ((fun _ : Fin n => true) i) * (f (x i) - f (y i))‖ₑ
        have hsum : (n : ℝ)⁻¹ * ∑ i, (f (x i) - ∫ z, f z ∂P) =
            (n : ℝ)⁻¹ * ∑ i, boolSign ((fun _ : Fin n => true) i) * (f (x i) - f (y i)) +
              (n : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [boolSign_true, one_mul]
          ring
        have hab : a ≤ v + b := by
          show ‖(n : ℝ)⁻¹ * ∑ i, (f (x i) - ∫ z, f z ∂P)‖ₑ ≤ v + b
          rw [hsum]
          exact enorm_add_le _ _
        have hvD : v ≤ D (x, y) := le_iSup₂_of_le f hf le_rfl
        by_contra hcon
        push Not at hcon
        have : 2 * t < 2 * t :=
          calc 2 * t < 2 * a := ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top hlt
            _ ≤ 2 * (v + b) := by gcongr
            _ = 2 * v + 2 * b := mul_add _ _ _
            _ ≤ t + 2 * b := by
                gcongr
                exact (by gcongr : 2 * v ≤ 2 * D (x, y)).trans hcon
            _ < t + t := ENNReal.add_lt_add_left htop hy
            _ = 2 * t := (two_mul t).symm
        exact lt_irrefl _ this
      calc β ≤ Pn {y | 2 * ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P)‖ₑ < t} := hβ f hf
        _ ≤ Pn {y | t < 2 * D (x, y)} := measure_mono hsub
        _ = _ := by
            rw [measure_eq_outerLIntegral_indicator]
            congr 1
    · rw [indicator_of_notMem hx, mul_zero]
      exact zero_le
  -- integrating out the sample over `A` (Lemma 1.2.6)
  have h2 : β * Pn A ≤ outerLIntegral μ₂ (fun q => K (D q)) := by
    rw [measure_eq_outerLIntegral_indicator Pn A, ← ENNReal.coe_toNNReal hβtop,
      ← outerLIntegral_const_mul]
    refine (outerLIntegral_mono fun x => ?_).trans
      (outer_outer_le_outerLIntegral_prod (fun q => K (D q)))
    rw [ENNReal.coe_toNNReal hβtop]
    exact h1 x
  -- symmetry, and averaging over the signs
  have h3 : outerLIntegral μ₂ (fun q => K (D q)) ≤
      outerLIntegral (ρ.prod μ₂) fun q => K (diffSup 𝓕 n q.1 q.2) := by
    calc outerLIntegral μ₂ (fun q => K (D q))
        = ∫⁻ e, outerLIntegral μ₂ (fun q => K (D q)) ∂ρ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ e, outerLIntegral μ₂ (fun q => K (diffSup 𝓕 n e q)) ∂ρ :=
          lintegral_congr fun e => (outerLIntegral_comp_diffSup_eq P 𝓕 K e).symm
      _ ≤ outerLIntegral ρ (fun e => outerLIntegral μ₂ (fun q => K (diffSup 𝓕 n e q))) :=
          lintegral_le_outerLIntegral _ _
      _ ≤ _ := outer_outer_le_outerLIntegral_prod (fun q => K (diffSup 𝓕 n q.1 q.2))
  -- the triangle inequality
  have h4 : ∀ q : (Fin n → Bool) × ((Fin n → 𝒳) × (Fin n → 𝒳)),
      K (diffSup 𝓕 n q.1 q.2) ≤ L (S (q.2.1, q.1)) + L (S (q.2.2, q.1)) := by
    rintro ⟨e, x, y⟩
    by_cases hq : t < 2 * diffSup 𝓕 n e (x, y)
    · have hK1 : K (diffSup 𝓕 n e (x, y)) = 1 :=
        indicator_of_mem (show _ ∈ {s | t < 2 * s} from hq) _
      rw [hK1]
      by_cases hx : t < 4 * S (x, e)
      · rw [show L (S (x, e)) = 1 from indicator_of_mem (show _ ∈ {s | t < 4 * s} from hx) _]
        exact le_self_add
      by_cases hy : t < 4 * S (y, e)
      · rw [show L (S (y, e)) = 1 from indicator_of_mem (show _ ∈ {s | t < 4 * s} from hy) _]
        exact le_add_self
      push Not at hx hy
      have hD := diffSup_le_symmetrizedSupCentered 𝓕 m e x y
      have : 2 * t < 2 * t :=
        calc 2 * t < 2 * (2 * diffSup 𝓕 n e (x, y)) :=
              ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top hq
          _ = 4 * diffSup 𝓕 n e (x, y) := by rw [← mul_assoc]; norm_num
          _ ≤ 4 * (S (x, e) + S (y, e)) := by gcongr
          _ = 4 * S (x, e) + 4 * S (y, e) := mul_add _ _ _
          _ ≤ t + t := add_le_add hx hy
          _ = 2 * t := (two_mul t).symm
      exact absurd this (lt_irrefl _)
    · rw [show K (diffSup 𝓕 n e (x, y)) = 0 from
        indicator_of_notMem (show _ ∉ {s | t < 2 * s} from hq) _]
      exact zero_le
  have hC : ((Measure.pi fun _ : Fin n => P).prod ρ) {p | t < 4 * S p} =
      outerLIntegral (Pn.prod ρ) (fun p => L (S p)) := by
    rw [measure_eq_outerLIntegral_indicator]
    congr 1
  calc β * Pn A ≤ outerLIntegral μ₂ (fun q => K (D q)) := h2
    _ ≤ outerLIntegral (ρ.prod μ₂) fun q => K (diffSup 𝓕 n q.1 q.2) := h3
    _ ≤ outerLIntegral (ρ.prod μ₂) (fun q => L (S (q.2.1, q.1)) + L (S (q.2.2, q.1))) :=
        outerLIntegral_mono h4
    _ ≤ outerLIntegral (ρ.prod μ₂) (fun q => L (S (q.2.1, q.1))) +
          outerLIntegral (ρ.prod μ₂) (fun q => L (S (q.2.2, q.1))) := outerLIntegral_add_le _ _
    _ = _ := by
        rw [outerLIntegral_rad_prod_comp_fst P (fun p => L (S p)),
          outerLIntegral_rad_prod_comp_snd P (fun p => L (S p)), ← two_mul, hC]


/-- The Chebyshev step of **Lemma 2.3.7** (p. 176), for i.i.d. coordinates: for `f ∈ L₂(P)`,
`Pⁿ(2 |n⁻¹ ∑ (f(Yᵢ) − P f)| < t) ≥ 1 − 4 var f / (n t²)`. (The book's
`βₙ(x) = 1 − (4n/x²) sup_f var Z₁(f)` for the unnormalized sums, with `x = n t`.) -/
theorem one_sub_le_measure_two_mul_lt {f : 𝒳 → ℝ} (hf : MemLp f 2 P) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) :
    1 - ENNReal.ofReal (4 * ProbabilityTheory.variance f P / (n * t ^ 2)) ≤
      (Measure.pi fun _ : Fin n => P)
        {y | 2 * ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P)‖ₑ < ENNReal.ofReal t} := by
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  set c := ∫ z, f z ∂P
  set g : (Fin n → 𝒳) → ℝ := fun y => (n : ℝ)⁻¹ * ∑ i, (f (y i) - c) with hg
  have hX : ∀ i : Fin n, MemLp (fun z => f z - c) 2 P := fun _ => hf.sub (memLp_const c)
  have hterm : ∀ i : Fin n, MemLp (fun y : Fin n → 𝒳 => f (y i) - c) 2 Pn := fun i =>
    (hX i).comp_measurePreserving (measurePreserving_eval (μ := fun _ : Fin n => P) i)
  have hgm : MemLp g 2 Pn :=
    (memLp_finsetSum Finset.univ fun i _ => hterm i).const_mul _
  have hint : ∀ i : Fin n, ∫ y, (f (y i) - c) ∂Pn = 0 := fun i => by
    have hmap := (measurePreserving_eval (μ := fun _ : Fin n => P) i).map_eq
    have h := integral_map (μ := Pn) (measurable_pi_apply i).aemeasurable
      (f := fun z => f z - c) (by rw [hmap]; exact (hX i).aestronglyMeasurable)
    rw [hmap] at h
    rw [← h, integral_sub (hf.integrable one_le_two) (integrable_const c), integral_const]
    simp [c]
  have hmean : ∫ y, g y ∂Pn = 0 := by
    rw [hg, integral_const_mul, integral_finsetSum _ fun i _ => (hterm i).integrable one_le_two]
    simp [hint]
  have hvar : ProbabilityTheory.variance g Pn = ProbabilityTheory.variance f P / n := by
    have hsum : (fun y : Fin n → 𝒳 => ∑ i, (f (y i) - c)) =
        ∑ i : Fin n, fun ω : Fin n → 𝒳 => (fun z => f z - c) (ω i) := by
      funext y
      simp
    rw [hg, ProbabilityTheory.variance_const_mul, hsum,
      ProbabilityTheory.variance_sum_pi (X := fun _ => fun z => f z - c) hX,
      ProbabilityTheory.variance_sub_const hf.aestronglyMeasurable]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hgm (half_pos ht)
  rw [hmean, hvar] at hcheb
  have hset : {y | 2 * ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - c)‖ₑ < ENNReal.ofReal t}ᶜ ⊆
      {y | t / 2 ≤ |g y - 0|} := by
    intro y hy
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt, sub_zero] at hy ⊢
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg zero_le_two (abs_nonneg _))] at hy
    show t / 2 ≤ |(n : ℝ)⁻¹ * ∑ i, (f (y i) - c)|
    linarith
  have hbound : ENNReal.ofReal (ProbabilityTheory.variance f P / n / (t / 2) ^ 2) =
      ENNReal.ofReal (4 * ProbabilityTheory.variance f P / (n * t ^ 2)) := by
    congr 1
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
    ring
  set B := {y : Fin n → 𝒳 | 2 * ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - c)‖ₑ < ENNReal.ofReal t}
  have h1 : (1 : ℝ≥0∞) ≤ Pn B + Pn Bᶜ := by
    rw [← measure_univ (μ := Pn), ← union_compl_self B]
    exact measure_union_le _ _
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) ≤ Pn B + Pn Bᶜ := h1
    _ ≤ Pn B + ENNReal.ofReal (4 * ProbabilityTheory.variance f P / (n * t ^ 2)) := by
        gcongr
        exact (measure_mono hset).trans (hcheb.trans_eq hbound)

/-- **Lemma 2.3.7** (p. 176) with the book's `βₙ` for i.i.d. coordinates: if
`var f ≤ σ²` for every `f ∈ 𝓕 ⊆ L₂(P)`, then
`(1 − 4σ²/(n t²)) P*(‖ℙₙ − P‖_𝓕 > t) ≤ 2 P*(4 sup_{f ∈ 𝓕} |n⁻¹ ∑ εᵢ (f(Xᵢ) − mᵢ f)| > t)`. -/
theorem mul_measure_lt_empiricalSup_le_of_variance_le {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕 : ∀ f ∈ 𝓕, MemLp f 2 P) {σ2 : ℝ} (hσ : ∀ f ∈ 𝓕, ProbabilityTheory.variance f P ≤ σ2)
    {n : ℕ} (hn : 0 < n) (m : Fin n → (𝒳 → ℝ) → ℝ) {t : ℝ} (ht : 0 < t) :
    (1 - ENNReal.ofReal (4 * σ2 / (n * t ^ 2))) *
        (Measure.pi fun _ : Fin n => P) {x | ENNReal.ofReal t < empiricalSup P 𝓕 n x} ≤
      2 * ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
        {p | ENNReal.ofReal t < 4 * symmetrizedSupCentered 𝓕 n m p} := by
  refine mul_measure_lt_empiricalSup_le P 𝓕 n m fun f hf => ?_
  refine le_trans ?_ (one_sub_le_measure_two_mul_lt P (h𝓕 f hf) hn ht)
  refine tsub_le_tsub_left (ENNReal.ofReal_le_ofReal ?_) 1
  gcongr
  exact hσ f hf

end EmpiricalProcess
