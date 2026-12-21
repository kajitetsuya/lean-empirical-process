/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.IndependenceBootstrapZ
import EmpiricalProcess.Donsker.GlivenkoCantelliUniformEntropy
import EmpiricalProcess.Donsker.GlivenkoCantelliComposition

/-!
# Theorem 3.9.3 under the book's uniform entropy condition

van der Vaart and Wellner (2023), §3.9, Theorem 3.9.3 (pp. 515–516). The book assumes that `𝓕`
and `𝓖` are separable classes of measurable functions on `𝒳` and `𝒴` and that the product class
`𝓕 × 𝓖 = {(x, y) ↦ f(x) g(y)}` satisfies the uniform entropy condition for envelopes `F`, `G`
and `F × G` that are `H`-square integrable. The library's `ae_weakConv_indepBoot` and
`ae_weakConv_indepBootZ` assume instead that `{f_s f_t}`, `{f_t}`, `{g_s g_t}`, `{g_t}` are
`H`-Glivenko–Cantelli (the almost sure uniform convergence of `ρ_{ℙₙ×ℚₙ}` to `ρ_{P×Q}`, which
the book attributes to the strong law of large numbers). This file derives these hypotheses
from the book's conditions and states both assertions of Theorem 3.9.3 with them discharged.

## Main results

* `isGlivenkoCantelli_comp_fst_of_uniformEntropy`, `isGlivenkoCantelli_comp_snd_of_uniformEntropy`:
  `𝓕` (as functions of `(x, y)`) is `H`-Glivenko–Cantelli when `J(δ, 𝓕 × 𝓖 | F × G) < ∞`, `𝓕`
  is pointwise separable, `H F² < ∞`, and some `g ∈ 𝓖` is not identically `0`; symmetrically
  for `𝓖`. Restricting the product class to `{f(x) g₀(y₀)}` along `x ↦ (x, y₀)` transfers the
  uniform packing bounds (`HasUniformPackingBound.of_section`).
* `isGlivenkoCantelli_range_mul`: products `{u_a u_{a'}}` of a separable Glivenko–Cantelli family
  with a square-integrable envelope are Glivenko–Cantelli (Theorem 2.10.5 with `φ(u, v) = uv`).
* `isGlivenkoCantelli_indepBoot_of_uniformEntropy`: **the four Glivenko–Cantelli hypotheses**
  of Theorem 3.9.3 from the book's conditions.
* `ae_weakConv_indepBoot_of_uniformEntropy`: **Theorem 3.9.3** for `Ĝₙ = √n(Ĥₙ − ℙₙ × ℚₙ)`
  under the book's conditions (the degenerate case where all products vanish included).
* `ae_weakConv_indepBootZ_of_uniformEntropy`: **Theorem 3.9.3, second assertion**, for
  `Ẑₙ = √n(Ĥₙ − P̂ₙ × Q̂ₙ)` under the book's conditions.
* Non-vacuity: three `example`s, one on infinite classes (half-line indicators, whose product
  class is the VC-class of quadrant indicators) for the Glivenko–Cantelli derivation, and the
  one-point indicator instances of both assertions.

## Setting and deviations from the book

* The classes are indexed families `𝓕 = {f a : a ∈ A}`, `𝓖 = {g b : b ∈ B}`, "separable"
  is pointwise separability (`IsSeparableFamily`), and the uniform entropy condition is the
  library's: `J(τ, 𝓕 × 𝓖 | F × G) → 0` as `τ ↓ 0`, with the supremum over empirical measures
  (weaker than the book's supremum over finitely discrete measures). The book's
  `H(F × G)² < ∞` is not used.
* The processes are indexed by a totally bounded semimetric space through maps into `A × B`, as
  in `ae_weakConv_indepBoot`; total boundedness, the bound of the `L₂(P × Q)` distance by the
  semimetric, and the library's measurability conditions on the indexed products are kept from
  there. The book's index set is `𝓕 × 𝓖` itself.
* **A nondegeneracy condition.** The uniform entropy of `𝓕 × 𝓖` says nothing about `𝓕` if every
  `g ∈ 𝓖` vanishes: with `𝓖 = {0}` the product class is `{0}` for every `𝓕`, which need not be
  Glivenko–Cantelli. Then all products vanish and Theorem 3.9.3 holds trivially;
  `ae_weakConv_indepBoot_of_uniformEntropy` treats this case separately. In
  `ae_weakConv_indepBootZ_of_uniformEntropy` both classes contain the constant `1` (the book's
  proof uses `f × 1` and `1 × g`), so the condition holds as soon as the index set `T` of `Ẑₙ`
  is nonempty, which is assumed.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Products of a Glivenko–Cantelli class -/

section Products

variable {𝒵 A : Type*} [MeasurableSpace 𝒵]

/-- **Pairwise products of a Glivenko–Cantelli class** (Theorem 2.10.5 with `φ(u, v) = uv`,
p. 282): if `{u a : a ∈ A}` is a pointwise separable `P`-Glivenko–Cantelli family of measurable
functions with a measurable envelope `E`, `P E² < ∞`, then `{u a · u a' : a, a' ∈ A}` is
`P`-Glivenko–Cantelli. -/
theorem isGlivenkoCantelli_range_mul (P : Measure 𝒵) [IsProbabilityMeasure P]
    {u : A → 𝒵 → ℝ} (hum : ∀ a, Measurable (u a)) (hsep : IsSeparableFamily u) {E : 𝒵 → ℝ}
    (hEm : Measurable E) (huE : ∀ a z, |u a z| ≤ E z)
    (hE2 : Integrable (fun z => E z ^ 2) P) (hGC : IsGlivenkoCantelli P (range u)) :
    IsGlivenkoCantelli P (range fun q : A × A => fun z => u q.1 z * u q.2 z) := by
  obtain ⟨𝓖, h𝓖, h𝓖c, h𝓖m, happ⟩ := hsep.exists_countable_comp hum (π := id) measurable_id
  have hrange : range (fun a z => u a (id z)) = range u := rfl
  rw [hrange] at h𝓖 happ
  have hEL : MemLp E 2 P := (memLp_two_iff_integrable_sq hEm.aestronglyMeasurable).2 hE2
  have hEi : Integrable E P := hEL.integrable one_le_two
  have hcomp := isGlivenkoCantelli_compClass P (ι := Fin 2) (𝓕 := fun _ => range u)
    (𝓖 := fun _ => 𝓖) (fun _ => h𝓖) (fun _ => h𝓖c) (fun _ => h𝓖m) (fun _ => happ)
    (F := fun _ => E) (fun _ => hEm) (fun _ => hEi)
    (fun _ => by rintro _ ⟨a, rfl⟩ z; exact huE a z) (fun _ => hGC)
    (φ := fun v => v 0 * v 1) (by fun_prop) (H := fun z => E z ^ 2) (hEm.pow_const 2) hE2
    (by
      rintro _ ⟨w, hw, rfl⟩ z
      obtain ⟨a, ha⟩ := hw 0 (mem_univ _)
      obtain ⟨b, hb⟩ := hw 1 (mem_univ _)
      simp only
      rw [← ha, ← hb, abs_mul, sq]
      exact mul_le_mul (huE a z) (huE b z) (abs_nonneg _) ((abs_nonneg _).trans (huE a z)))
  refine hcomp.mono ?_
  rintro _ ⟨q, rfl⟩
  refine ⟨![u q.1, u q.2], fun j _ => ?_, ?_⟩
  · fin_cases j
    · exact mem_range_self q.1
    · exact mem_range_self q.2
  · rfl

end Products

/-! ### The Glivenko–Cantelli hypotheses from uniform entropy -/

section GlivenkoCantelli

variable {𝒳 𝒴 A B : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- **The first marginal class is Glivenko–Cantelli under the book's uniform entropy condition.**
Let `𝓕 = {f a : a ∈ A}` and `𝓖 = {g b : b ∈ B}` be classes of measurable functions on `𝒳` and
`𝒴` with measurable envelopes `F`, `G`, let `𝓕` be pointwise separable, `H F² < ∞` for a law `H`
on `𝒳 × 𝒴`, and let the product class `𝓕 × 𝓖 = {f(x) g(y)}` have a finite uniform entropy
integral `J(δ, 𝓕 × 𝓖 | F × G) < ∞` for some `δ > 0`. If some `g b₀` does not vanish at some
`y₀`, then `{(x, y) ↦ f a x : a ∈ A}` is `H`-Glivenko–Cantelli.

The sample `(xᵢ, yᵢ)` is carried to `(xᵢ, y₀)`, where `f a × g b₀` equals `g b₀(y₀) f a` and the
envelope equals `G(y₀) F` (`HasUniformPackingBound.of_section`); the uniform packing bounds then
give the Glivenko–Cantelli property (`isGlivenkoCantelli_of_hasUniformPackingBound`). Without
the nonvanishing condition the conclusion can fail: if every `g b` is `0`, the product class is
`{0}` and `𝓕` is arbitrary. -/
theorem isGlivenkoCantelli_comp_fst_of_uniformEntropy (H : Measure (𝒳 × 𝒴))
    [IsProbabilityMeasure H] {f : A → 𝒳 → ℝ} {g : B → 𝒴 → ℝ} (hfm : ∀ a, Measurable (f a))
    (hgm : ∀ b, Measurable (g b)) {F : 𝒳 → ℝ} {G : 𝒴 → ℝ} (hFm : Measurable F)
    (hGm : Measurable G) (hfF : ∀ a x, |f a x| ≤ F x) (hgG : ∀ b y, |g b y| ≤ G y)
    (hF2 : Integrable (fun z : 𝒳 × 𝒴 => F z.1 ^ 2) H) (hsepf : IsSeparableFamily f)
    {δ : ℝ} (hδ : 0 < δ)
    (hJ : uniformEntropyIntegral (range fun q : A × B => fun p : 𝒳 × 𝒴 => f q.1 p.1 * g q.2 p.2)
      (fun p => F p.1 * G p.2) δ ≠ ⊤) {b₀ : B} {y₀ : 𝒴} (hne : g b₀ y₀ ≠ 0) :
    IsGlivenkoCantelli H (range fun a => fun z : 𝒳 × 𝒴 => f a z.1) := by
  have hEm : Measurable fun p : 𝒳 × 𝒴 => F p.1 * G p.2 :=
    (hFm.comp measurable_fst).mul (hGm.comp measurable_snd)
  have hK := hasUniformPackingBound_of_uniformEntropyIntegral_ne_top hEm hδ hJ
  have hG0 : 0 < G y₀ := (abs_pos.2 hne).trans_le (hgG b₀ y₀)
  have hK' := hK.of_section (𝓕 := range f) (F := F) (π := (Prod.fst : 𝒳 × 𝒴 → 𝒳))
    (σ := fun x => (x, y₀)) measurable_fst (measurable_id.prodMk measurable_const)
    (by rintro _ ⟨q, rfl⟩; exact ((hfm q.1).comp measurable_fst).mul ((hgm q.2).comp
      measurable_snd)) hEm hne hG0
    (by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨(a, b₀), rfl⟩, fun x => mul_comm _ _⟩)
    (fun x => mul_comm _ _)
  have hset : (fun φ => φ ∘ (Prod.fst : 𝒳 × 𝒴 → 𝒳)) '' range f =
      range fun a => fun z : 𝒳 × 𝒴 => f a z.1 := (range_comp _ _).symm
  rw [hset] at hK'
  obtain ⟨𝓖, h𝓖, h𝓖c, h𝓖m, happ⟩ := hsepf.exists_countable_comp hfm
    (π := (Prod.fst : 𝒳 × 𝒴 → 𝒳)) measurable_fst
  exact isGlivenkoCantelli_of_hasUniformPackingBound H one_le_two ENNReal.ofNat_ne_top h𝓖 h𝓖c
    h𝓖m happ (hFm.comp measurable_fst) (by rintro _ ⟨a, rfl⟩ z; exact hfF a z.1)
    ((memLp_two_iff_integrable_sq (hFm.comp measurable_fst).aestronglyMeasurable).2 hF2) hK'

/-- **The second marginal class is Glivenko–Cantelli under the book's uniform entropy
condition**: the mirror image of `isGlivenkoCantelli_comp_fst_of_uniformEntropy`, for
`{(x, y) ↦ g b y : b ∈ B}`, when some `f a₀` does not vanish at some `x₀`. -/
theorem isGlivenkoCantelli_comp_snd_of_uniformEntropy (H : Measure (𝒳 × 𝒴))
    [IsProbabilityMeasure H] {f : A → 𝒳 → ℝ} {g : B → 𝒴 → ℝ} (hfm : ∀ a, Measurable (f a))
    (hgm : ∀ b, Measurable (g b)) {F : 𝒳 → ℝ} {G : 𝒴 → ℝ} (hFm : Measurable F)
    (hGm : Measurable G) (hfF : ∀ a x, |f a x| ≤ F x) (hgG : ∀ b y, |g b y| ≤ G y)
    (hG2 : Integrable (fun z : 𝒳 × 𝒴 => G z.2 ^ 2) H) (hsepg : IsSeparableFamily g)
    {δ : ℝ} (hδ : 0 < δ)
    (hJ : uniformEntropyIntegral (range fun q : A × B => fun p : 𝒳 × 𝒴 => f q.1 p.1 * g q.2 p.2)
      (fun p => F p.1 * G p.2) δ ≠ ⊤) {a₀ : A} {x₀ : 𝒳} (hne : f a₀ x₀ ≠ 0) :
    IsGlivenkoCantelli H (range fun b => fun z : 𝒳 × 𝒴 => g b z.2) := by
  have hEm : Measurable fun p : 𝒳 × 𝒴 => F p.1 * G p.2 :=
    (hFm.comp measurable_fst).mul (hGm.comp measurable_snd)
  have hK := hasUniformPackingBound_of_uniformEntropyIntegral_ne_top hEm hδ hJ
  have hF0 : 0 < F x₀ := (abs_pos.2 hne).trans_le (hfF a₀ x₀)
  have hK' := hK.of_section (𝓕 := range g) (F := G) (π := (Prod.snd : 𝒳 × 𝒴 → 𝒴))
    (σ := fun y => (x₀, y)) measurable_snd (measurable_const.prodMk measurable_id)
    (by rintro _ ⟨q, rfl⟩; exact ((hfm q.1).comp measurable_fst).mul ((hgm q.2).comp
      measurable_snd)) hEm hne hF0
    (by rintro _ ⟨b, rfl⟩; exact ⟨_, ⟨(a₀, b), rfl⟩, fun y => rfl⟩)
    (fun y => rfl)
  have hset : (fun φ => φ ∘ (Prod.snd : 𝒳 × 𝒴 → 𝒴)) '' range g =
      range fun b => fun z : 𝒳 × 𝒴 => g b z.2 := (range_comp _ _).symm
  rw [hset] at hK'
  obtain ⟨𝓖, h𝓖, h𝓖c, h𝓖m, happ⟩ := hsepg.exists_countable_comp hgm
    (π := (Prod.snd : 𝒳 × 𝒴 → 𝒴)) measurable_snd
  exact isGlivenkoCantelli_of_hasUniformPackingBound H one_le_two ENNReal.ofNat_ne_top h𝓖 h𝓖c
    h𝓖m happ (hGm.comp measurable_snd) (by rintro _ ⟨b, rfl⟩ z; exact hgG b z.2)
    ((memLp_two_iff_integrable_sq (hGm.comp measurable_snd).aestronglyMeasurable).2 hG2) hK'

/-- **The four Glivenko–Cantelli hypotheses of Theorem 3.9.3 from the book's conditions.** Under
the conditions of `isGlivenkoCantelli_comp_fst_of_uniformEntropy` for both factors (`𝓕` and `𝓖`
pointwise separable, `H F², H G² < ∞`, `J(δ, 𝓕 × 𝓖 | F × G) < ∞` for some `δ > 0`) and if
neither `𝓕` nor `𝓖` consists of the zero function only, the classes `{f a f a'}`, `{f a}`,
`{g b g b'}`, `{g b}` (as functions on `𝒳 × 𝒴`) are `H`-Glivenko–Cantelli. The product classes
follow from the marginal ones by Theorem 2.10.5 (`isGlivenkoCantelli_range_mul`). -/
theorem isGlivenkoCantelli_indepBoot_of_uniformEntropy (H : Measure (𝒳 × 𝒴))
    [IsProbabilityMeasure H] {f : A → 𝒳 → ℝ} {g : B → 𝒴 → ℝ} (hfm : ∀ a, Measurable (f a))
    (hgm : ∀ b, Measurable (g b)) {F : 𝒳 → ℝ} {G : 𝒴 → ℝ} (hFm : Measurable F)
    (hGm : Measurable G) (hfF : ∀ a x, |f a x| ≤ F x) (hgG : ∀ b y, |g b y| ≤ G y)
    (hF2 : Integrable (fun z : 𝒳 × 𝒴 => F z.1 ^ 2) H)
    (hG2 : Integrable (fun z : 𝒳 × 𝒴 => G z.2 ^ 2) H) (hsepf : IsSeparableFamily f)
    (hsepg : IsSeparableFamily g) {δ : ℝ} (hδ : 0 < δ)
    (hJ : uniformEntropyIntegral (range fun q : A × B => fun p : 𝒳 × 𝒴 => f q.1 p.1 * g q.2 p.2)
      (fun p => F p.1 * G p.2) δ ≠ ⊤) {a₀ : A} {x₀ : 𝒳} (hfne : f a₀ x₀ ≠ 0) {b₀ : B} {y₀ : 𝒴}
    (hgne : g b₀ y₀ ≠ 0) :
    IsGlivenkoCantelli H (range fun q : A × A => fun z : 𝒳 × 𝒴 => f q.1 z.1 * f q.2 z.1) ∧
      IsGlivenkoCantelli H (range fun a => fun z : 𝒳 × 𝒴 => f a z.1) ∧
      IsGlivenkoCantelli H (range fun q : B × B => fun z : 𝒳 × 𝒴 => g q.1 z.2 * g q.2 z.2) ∧
      IsGlivenkoCantelli H (range fun b => fun z : 𝒳 × 𝒴 => g b z.2) := by
  have hGCf := isGlivenkoCantelli_comp_fst_of_uniformEntropy H hfm hgm hFm hGm hfF hgG hF2 hsepf
    hδ hJ hgne
  have hGCg := isGlivenkoCantelli_comp_snd_of_uniformEntropy H hfm hgm hFm hGm hfF hgG hG2 hsepg
    hδ hJ hfne
  refine ⟨?_, hGCf, ?_, hGCg⟩
  · exact isGlivenkoCantelli_range_mul H (u := fun a (z : 𝒳 × 𝒴) => f a z.1)
      (fun a => (hfm a).comp measurable_fst) (hsepf.comp Prod.fst) (E := fun z => F z.1)
      (hFm.comp measurable_fst) (fun a z => hfF a z.1) hF2 hGCf
  · exact isGlivenkoCantelli_range_mul H (u := fun b (z : 𝒳 × 𝒴) => g b z.2)
      (fun b => (hgm b).comp measurable_snd) (hsepg.comp Prod.snd) (E := fun z => G z.2)
      (hGm.comp measurable_snd) (fun b z => hgG b z.2) hG2 hGCg

/-- A uniform entropy integral tending to `0` at `0` is finite at some `δ > 0`. -/
theorem exists_uniformEntropyIntegral_ne_top {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝓕 : Set (𝒵 → ℝ)} {F : 𝒵 → ℝ}
    (hJ : Tendsto (uniformEntropyIntegral 𝓕 F) (𝓝[>] 0) (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ uniformEntropyIntegral 𝓕 F δ ≠ ⊤ := by
  obtain ⟨δ, hJδ, hδ⟩ :=
    ((hJ.eventually (gt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ, ne_top_of_lt hJδ⟩

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] in
/-- **The separability hypothesis `hsep` of Theorem 3.9.3 for the book's index set.** If
`𝓕 = {f a}` and `𝓖 = {g b}` are pointwise separable and `t ↦ (ia t, ib t)` maps `T` onto
`A × B` (the book's `T = 𝓕 × 𝓖`), the products `{f (ia t) × g (ib t)}` have a countable subclass
approximating every member pointwise; this is the hypothesis `hsep` of
`ae_weakConv_indepBoot_of_uniformEntropy` (and, with `T = S`, of
`ae_weakConv_indepBootZ_of_uniformEntropy`). -/
theorem exists_countable_prod_of_isSeparableFamily {T : Type*} {f : A → 𝒳 → ℝ}
    {g : B → 𝒴 → ℝ} (hsepf : IsSeparableFamily f) (hsepg : IsSeparableFamily g)
    {ia : T → A} {ib : T → B} (hsurj : Function.Surjective fun t => (ia t, ib t)) :
    ∃ 𝓖 : Set (𝒳 × 𝒴 → ℝ),
      𝓖 ⊆ range (fun t (p : 𝒳 × 𝒴) => f (ia t) p.1 * g (ib t) p.2) ∧
      𝓖.Countable ∧ ∀ t, ∃ φ : ℕ → 𝒳 × 𝒴 → ℝ, (∀ k, φ k ∈ 𝓖) ∧
        ∀ p, Tendsto (fun k => φ k p) atTop (𝓝 (f (ia t) p.1 * g (ib t) p.2)) := by
  obtain ⟨A₀, hA₀, happA⟩ := hsepf
  obtain ⟨B₀, hB₀, happB⟩ := hsepg
  refine ⟨(fun q : A × B => fun p : 𝒳 × 𝒴 => f q.1 p.1 * g q.2 p.2) '' (A₀ ×ˢ B₀), ?_,
    (hA₀.prod hB₀).image _, fun t => ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    obtain ⟨t, ht⟩ := hsurj q
    exact ⟨t, by rw [← ht]⟩
  · obtain ⟨u, huA, hu⟩ := happA (ia t)
    obtain ⟨v, hvB, hv⟩ := happB (ib t)
    exact ⟨fun k p => f (u k) p.1 * g (v k) p.2,
      fun k => ⟨(u k, v k), ⟨huA k, hvB k⟩, rfl⟩, fun p => (hu p.1).mul (hv p.2)⟩

end GlivenkoCantelli

/-! ### Theorem 3.9.3 -/

section Bootstrap

variable {𝒳 𝒴 A B T : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace T]

/-- **Theorem 3.9.3** (van der Vaart and Wellner (2023), §3.9, pp. 515–516), for the bootstrap
process `Ĝₙ = √n(Ĥₙ − ℙₙ × ℚₙ)`, **under the book's uniform entropy condition on `𝓕 × 𝓖`** in
place of the Glivenko–Cantelli hypotheses of `ae_weakConv_indepBoot`.

Setting: `𝓕 = {f a : a ∈ A}` and `𝓖 = {g b : b ∈ B}` are pointwise separable classes of
measurable functions on `𝒳` and `𝒴` (the book's "separable classes") with measurable envelopes
`F`, `G`, `H F², H G² < ∞`, and the product class `𝓕 × 𝓖 = {f(x) g(y) : a ∈ A, b ∈ B}`
satisfies the uniform entropy condition with envelope `F × G` (`J(τ) → 0` as `τ ↓ 0`). The
process is indexed by a totally bounded semimetric space `(T, ρ)` through `t ↦ (ia t, ib t)`,
`h_t = f (ia t) × g (ib t)`, with `(P × Q)(h_s − h_t)² ≤ ρ(s, t)²`; the book's index set is
`T = 𝓕 × 𝓖`. The library's measurability conditions for `{h_t}` (a countable pointwise dense
subclass and measurable symmetrized suprema) are kept from `ae_weakConv_indepBoot`; when
`t ↦ (ia t, ib t)` is onto `A × B` (the book's `T = 𝓕 × 𝓖`), the countable subclass `hsep`
is supplied by `exists_countable_prod_of_isSeparableFamily`.

Conclusion: as in `ae_weakConv_indepBoot`, a tight limit with the `P × Q`-Brownian bridge
covariance and `Ĝₙ ⇝` it given almost every data sequence.

**Proof.** If neither class is identically zero, the Glivenko–Cantelli hypotheses of
`ae_weakConv_indepBoot` hold (`isGlivenkoCantelli_indepBoot_of_uniformEntropy`). Otherwise
every `h_t` is `0`, and `ae_weakConv_indepBoot` applies with `f = g = 0`. -/
theorem ae_weakConv_indepBoot_of_uniformEntropy [Nonempty T] (hT : TotallyBounded (univ : Set T))
    (H : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure H] {f : A → 𝒳 → ℝ} {g : B → 𝒴 → ℝ}
    (hfm : ∀ a, Measurable (f a)) (hgm : ∀ b, Measurable (g b)) {F : 𝒳 → ℝ} {G : 𝒴 → ℝ}
    (hFm : Measurable F) (hGm : Measurable G)
    (hfF : ∀ a x, |f a x| ≤ F x) (hgG : ∀ b y, |g b y| ≤ G y)
    (hF2 : Integrable (fun z : 𝒳 × 𝒴 => F z.1 ^ 2) H)
    (hG2 : Integrable (fun z : 𝒳 × 𝒴 => G z.2 ^ 2) H)
    (hsepf : IsSeparableFamily f) (hsepg : IsSeparableFamily g)
    (hJ : Tendsto (uniformEntropyIntegral (range fun q : A × B => fun p : 𝒳 × 𝒴 =>
      f q.1 p.1 * g q.2 p.2) (fun p => F p.1 * G p.2)) (𝓝[>] 0) (𝓝 0))
    {ia : T → A} {ib : T → B}
    (hρ : ∀ s t, ∫ p, (f (ia s) p.1 * g (ib s) p.2 - f (ia t) p.1 * g (ib t) p.2) ^ 2
      ∂(H.map Prod.fst).prod (H.map Prod.snd) ≤ dist s t ^ 2)
    (hsep : ∃ 𝓖 : Set (𝒳 × 𝒴 → ℝ),
      𝓖 ⊆ range (fun t (p : 𝒳 × 𝒴) => f (ia t) p.1 * g (ib t) p.2) ∧
      𝓖.Countable ∧ ∀ t, ∃ φ : ℕ → 𝒳 × 𝒴 → ℝ, (∀ k, φ k ∈ 𝓖) ∧
        ∀ p, Tendsto (fun k => φ k p) atTop (𝓝 (f (ia t) p.1 * g (ib t) p.2)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (fun _ t (p : 𝒳 × 𝒴) => f (ia t) p.1 * g (ib t) p.2) n) δ) (x, e))
    {X : (ℕ → 𝒳 × 𝒴) → ∀ n, (Fin n → 𝒳 × 𝒴) → LInf T}
    (hX : ∀ z n x t, X z n x t = (Real.sqrt n)⁻¹ * ∑ i,
      (f (ia t) (x i).1 * g (ib t) (x i).2 -
        ∫ p, f (ia t) p.1 * g (ib t) p.2 ∂indepBootLaw z n)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ k (c : Fin k → T) (φ : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, φ (coordVec c z) ∂ν =
          ∫ v, φ v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => ∫ p, (f (ia (c j)) p.1 * g (ib (c j)) p.2 -
              ∫ q, f (ia (c j)) q.1 * g (ib (c j)) q.2 ∂(H.map Prod.fst).prod (H.map Prod.snd)) *
              (f (ia (c l)) p.1 * g (ib (c l)) p.2 -
              ∫ q, f (ia (c l)) q.1 * g (ib (c l)) q.2 ∂(H.map Prod.fst).prod (H.map Prod.snd))
              ∂(H.map Prod.fst).prod (H.map Prod.snd)))) ∧
      (∀ᵐ w ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |w s - w t| ≤ ε) ∧
      ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
        (X z) atTop ν := by
  by_cases hnd : (∃ a x, f a x ≠ 0) ∧ ∃ b y, g b y ≠ 0
  · obtain ⟨⟨a₀, x₀, hfne⟩, b₀, y₀, hgne⟩ := hnd
    obtain ⟨δ, hδ, hJt⟩ := exists_uniformEntropyIntegral_ne_top hJ
    obtain ⟨hGCff, hGCf, hGCgg, hGCg⟩ := isGlivenkoCantelli_indepBoot_of_uniformEntropy H hfm
      hgm hFm hGm hfF hgG hF2 hG2 hsepf hsepg hδ hJt hfne hgne
    have hJT : Tendsto (uniformEntropyIntegral
        (range fun t (p : 𝒳 × 𝒴) => f (ia t) p.1 * g (ib t) p.2) (fun p => F p.1 * G p.2))
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ (fun _ => zero_le)
        fun τ => uniformEntropyIntegral_mono_set
          (by rintro _ ⟨t, rfl⟩; exact ⟨(ia t, ib t), rfl⟩) _ τ
    exact ae_weakConv_indepBoot hT H (f := fun t => f (ia t)) (g := fun t => g (ib t))
      (fun t => hfm _) (fun t => hgm _) hFm hGm (fun t => hfF _) (fun t => hgG _) hF2 hG2 hρ
      hJT hsep hmeas
      (hGCff.mono (by rintro _ ⟨q, rfl⟩; exact ⟨(ia q.1, ia q.2), rfl⟩))
      (hGCgg.mono (by rintro _ ⟨q, rfl⟩; exact ⟨(ib q.1, ib q.2), rfl⟩))
      (hGCf.mono (by rintro _ ⟨t, rfl⟩; exact ⟨ia t, rfl⟩))
      (hGCg.mono (by rintro _ ⟨t, rfl⟩; exact ⟨ib t, rfl⟩)) hX
  · -- the degenerate case: every product vanishes
    have hz : ∀ a b x y, f a x * g b y = 0 := fun a b x y => by
      by_contra h
      exact hnd ⟨⟨a, x, left_ne_zero_of_mul h⟩, b, y, right_ne_zero_of_mul h⟩
    have hF0 : ∀ x, 0 ≤ F x := fun x =>
      (abs_nonneg _).trans (hfF (ia (Classical.arbitrary T)) x)
    have hG0 : ∀ y, 0 ≤ G y := fun y =>
      (abs_nonneg _).trans (hgG (ib (Classical.arbitrary T)) y)
    have h0m : Measurable fun _ : 𝒳 × 𝒴 => (0 : ℝ) * 0 := measurable_const
    have hGC0 : ∀ s : Set (𝒳 × 𝒴 → ℝ), (∀ c ∈ s, c = 0) → IsGlivenkoCantelli H s := by
      intro s hs
      have hsub : s ⊆ {0} := fun c hc => hs c hc
      exact isGlivenkoCantelli_of_finite H ((finite_singleton _).subset hsub)
        (fun c hc => by rw [hs c hc]; exact measurable_const) (F := fun _ => 0)
        measurable_const (integrable_const 0) (fun c hc p => by simp [hs c hc])
    have key := ae_weakConv_indepBoot hT H (f := fun _ _ => (0 : ℝ)) (g := fun _ _ => (0 : ℝ))
      (fun _ => measurable_const) (fun _ => measurable_const) hFm hGm
      (fun _ x => by simpa using hF0 x) (fun _ y => by simpa using hG0 y) hF2 hG2
      (fun s t => by simp)
      (by
        rw [range_const]
        refine tendsto_uniformEntropyIntegral_of_isVCClass ?_ (by rintro _ rfl; exact h0m)
          ((hFm.comp measurable_fst).mul (hGm.comp measurable_snd))
          (by rintro _ rfl p; simpa using mul_nonneg (hF0 p.1) (hG0 p.2))
        rw [image_singleton]
        exact isVCClass_singleton _)
      ⟨{fun _ => (0 : ℝ) * 0}, singleton_subset_iff.2 (mem_range_self (Classical.arbitrary T)),
        countable_singleton _, fun t => ⟨fun _ _ => 0 * 0, fun _ => rfl,
          fun _ => tendsto_const_nhds⟩⟩
      (fun n δ _ e => measurable_const' fun x y => by
        simp [indepSignedSup, closePairIncr, changingClassArray])
      (hGC0 _ (by rintro _ ⟨q, rfl⟩; funext z; simp))
      (hGC0 _ (by rintro _ ⟨q, rfl⟩; funext z; simp))
      (hGC0 _ (by rintro _ ⟨q, rfl⟩; funext z; simp))
      (hGC0 _ (by rintro _ ⟨q, rfl⟩; funext z; simp)) (X := X)
      (fun z n x t => by rw [hX]; simp [hz])
    simpa [hz] using key

end Bootstrap

section BootstrapZ

variable {𝒳 𝒴 A B S T : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace S]

/-- **Theorem 3.9.3, second assertion** (van der Vaart and Wellner (2023), §3.9, pp. 515–516),
for the bootstrap independence process `Ẑₙ = √n(Ĥₙ − P̂ₙ × Q̂ₙ)`, **under the book's uniform
entropy condition on `𝓕 × 𝓖`** in place of the Glivenko–Cantelli hypotheses of
`ae_weakConv_indepBootZ`.

Setting: as in `ae_weakConv_indepBoot_of_uniformEntropy`, `𝓕 = {fA a}` and `𝓖 = {gB b}` are
pointwise separable classes with envelopes `F`, `G`, `H F², H G² < ∞`, and `𝓕 × 𝓖` satisfies the
uniform entropy condition for `F × G`. The bootstrap process `Ĝₙ` is indexed by a totally
bounded semimetric space `(S, ρ)` through `s ↦ fA (ia s) × gB (ib s)`, with the measurability
conditions and the bound `(P × Q)(h_s − h_r)² ≤ ρ(s, r)²` of `ae_weakConv_indepBootZ`
(`hsep` follows from `exists_countable_prod_of_isSeparableFamily` when `s ↦ (ia s, ib s)` is
onto `A × B`). The
process `Ẑₙ` is indexed by a nonempty set `T`, with `f_t × g_t`, `f_t × 1` and `1 × g_t` at
`jfg t`, `jf t`, `jg t` (so `1 ∈ 𝓕` and `1 ∈ 𝓖`, as the book's proof uses implicitly).

Conclusion: as in `ae_weakConv_indepBootZ`, `Ẑₙ` converges, given almost every data sequence,
to a tight limit with the covariance `(P f_s f_t − Pf_s Pf_t)(Q g_s g_t − Qg_s Qg_t)` of
`Z_{P×Q}`.

**Proof.** The constant `1` belongs to both classes, so neither vanishes identically and
`isGlivenkoCantelli_indepBoot_of_uniformEntropy` gives the Glivenko–Cantelli hypotheses of
`ae_weakConv_indepBootZ`. The nonemptiness of `T` is used only to find the constants; the book
has `T = 𝓕 × 𝓖` nonempty. -/
theorem ae_weakConv_indepBootZ_of_uniformEntropy [Nonempty T] (hS : TotallyBounded (univ : Set S))
    (H : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure H] {fA : A → 𝒳 → ℝ} {gB : B → 𝒴 → ℝ}
    (hfm : ∀ a, Measurable (fA a)) (hgm : ∀ b, Measurable (gB b)) {F : 𝒳 → ℝ} {G : 𝒴 → ℝ}
    (hFm : Measurable F) (hGm : Measurable G)
    (hfF : ∀ a x, |fA a x| ≤ F x) (hgG : ∀ b y, |gB b y| ≤ G y)
    (hF2 : Integrable (fun z : 𝒳 × 𝒴 => F z.1 ^ 2) H)
    (hG2 : Integrable (fun z : 𝒳 × 𝒴 => G z.2 ^ 2) H)
    (hsepf : IsSeparableFamily fA) (hsepg : IsSeparableFamily gB)
    (hJ : Tendsto (uniformEntropyIntegral (range fun q : A × B => fun p : 𝒳 × 𝒴 =>
      fA q.1 p.1 * gB q.2 p.2) (fun p => F p.1 * G p.2)) (𝓝[>] 0) (𝓝 0))
    {ia : S → A} {ib : S → B}
    (hρ : ∀ s r, ∫ p, (fA (ia s) p.1 * gB (ib s) p.2 - fA (ia r) p.1 * gB (ib r) p.2) ^ 2
      ∂(H.map Prod.fst).prod (H.map Prod.snd) ≤ dist s r ^ 2)
    (hsep : ∃ 𝓖 : Set (𝒳 × 𝒴 → ℝ),
      𝓖 ⊆ range (fun s (p : 𝒳 × 𝒴) => fA (ia s) p.1 * gB (ib s) p.2) ∧
      𝓖.Countable ∧ ∀ s, ∃ φ : ℕ → 𝒳 × 𝒴 → ℝ, (∀ k, φ k ∈ 𝓖) ∧
        ∀ p, Tendsto (fun k => φ k p) atTop (𝓝 (fA (ia s) p.1 * gB (ib s) p.2)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (fun _ s (p : 𝒳 × 𝒴) => fA (ia s) p.1 * gB (ib s) p.2) n) δ) (x, e))
    {f : T → 𝒳 → ℝ} {g : T → 𝒴 → ℝ} {jfg jf jg : T → S}
    (hfa : ∀ t, fA (ia (jfg t)) = f t) (hga : ∀ t, gB (ib (jfg t)) = g t)
    (hfb : ∀ t, fA (ia (jf t)) = f t) (hgb : ∀ t, gB (ib (jf t)) = fun _ => 1)
    (hfc : ∀ t, fA (ia (jg t)) = fun _ => 1) (hgc : ∀ t, gB (ib (jg t)) = g t)
    {Zb : (ℕ → 𝒳 × 𝒴) → ∀ n, (Fin n → 𝒳 × 𝒴) → LInf T}
    (hZb : ∀ z n x t, Zb z n x t = √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, f t (x i).1 * g t (x i).2 -
      ((n : ℝ)⁻¹ * ∑ i, f t (x i).1) * ((n : ℝ)⁻¹ * ∑ i, g t (x i).2))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ k (c : Fin k → T) (φ : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ w, φ (coordVec c w) ∂ν =
          ∫ v, φ v ∂(multivariateGaussian 0 (Matrix.of fun j l =>
            ((∫ x, f (c j) x * f (c l) x ∂H.map Prod.fst) -
              (∫ x, f (c j) x ∂H.map Prod.fst) * ∫ x, f (c l) x ∂H.map Prod.fst) *
            ((∫ y, g (c j) y * g (c l) y ∂H.map Prod.snd) -
              (∫ y, g (c j) y ∂H.map Prod.snd) * ∫ y, g (c l) y ∂H.map Prod.snd)))) ∧
      ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
        (Zb z) atTop ν := by
  have t₀ := Classical.arbitrary T
  have : Nonempty S := ⟨jfg t₀⟩
  obtain ⟨⟨x₀, y₀⟩⟩ := nonempty_of_isProbabilityMeasure H
  have hfne : fA (ia (jg t₀)) x₀ ≠ 0 := by rw [hfc t₀]; exact one_ne_zero
  have hgne : gB (ib (jf t₀)) y₀ ≠ 0 := by rw [hgb t₀]; exact one_ne_zero
  obtain ⟨δ, hδ, hJt⟩ := exists_uniformEntropyIntegral_ne_top hJ
  obtain ⟨hGCff, hGCf, hGCgg, hGCg⟩ := isGlivenkoCantelli_indepBoot_of_uniformEntropy H hfm
    hgm hFm hGm hfF hgG hF2 hG2 hsepf hsepg hδ hJt hfne hgne
  have hJS : Tendsto (uniformEntropyIntegral
      (range fun s (p : 𝒳 × 𝒴) => fA (ia s) p.1 * gB (ib s) p.2) (fun p => F p.1 * G p.2))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ (fun _ => zero_le)
      fun τ => uniformEntropyIntegral_mono_set
        (by rintro _ ⟨s, rfl⟩; exact ⟨(ia s, ib s), rfl⟩) _ τ
  exact ae_weakConv_indepBootZ hS H (f' := fun s => fA (ia s)) (g' := fun s => gB (ib s))
    (fun s => hfm _) (fun s => hgm _) hFm hGm (fun s => hfF _) (fun s => hgG _) hF2 hG2 hρ
    hJS hsep hmeas
    (hGCff.mono (by rintro _ ⟨q, rfl⟩; exact ⟨(ia q.1, ia q.2), rfl⟩))
    (hGCgg.mono (by rintro _ ⟨q, rfl⟩; exact ⟨(ib q.1, ib q.2), rfl⟩))
    (hGCf.mono (by rintro _ ⟨s, rfl⟩; exact ⟨ia s, rfl⟩))
    (hGCg.mono (by rintro _ ⟨s, rfl⟩; exact ⟨ib s, rfl⟩))
    hfa hga hfb hgb hfc hgc hZb

end BootstrapZ

/-! ### Non-vacuity -/

section Examples

/-- Every family indexed by a countable set is pointwise separable. -/
theorem isSeparableFamily_of_countable {𝒳 A : Type*} [Countable A] (u : A → 𝒳 → ℝ) :
    IsSeparableFamily u :=
  ⟨univ, countable_univ, fun a => ⟨fun _ => a, fun _ => mem_univ _, fun _ => tendsto_const_nhds⟩⟩

/-- **Non-vacuity of `isGlivenkoCantelli_indepBoot_of_uniformEntropy`**, on infinite classes:
for every law `H` on `ℝ²`, with `𝓕 = 𝓖 = {1_{(−∞, t]} : t ∈ ℝ}` and `F = G = 1`, the product
class `𝓕 × 𝓖` is the class of indicators of the quadrants `(−∞, s] × (−∞, t]`, a VC-class, so
it satisfies the uniform entropy condition; the four Glivenko–Cantelli conclusions follow. -/
example (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H] :
    IsGlivenkoCantelli H (range fun q : ℝ × ℝ => fun z : ℝ × ℝ =>
        (Iic q.1).indicator (1 : ℝ → ℝ) z.1 * (Iic q.2).indicator (1 : ℝ → ℝ) z.1) ∧
      IsGlivenkoCantelli H
        (range fun a : ℝ => fun z : ℝ × ℝ => (Iic a).indicator (1 : ℝ → ℝ) z.1) ∧
      IsGlivenkoCantelli H (range fun q : ℝ × ℝ => fun z : ℝ × ℝ =>
        (Iic q.1).indicator (1 : ℝ → ℝ) z.2 * (Iic q.2).indicator (1 : ℝ → ℝ) z.2) ∧
      IsGlivenkoCantelli H
        (range fun b : ℝ => fun z : ℝ × ℝ => (Iic b).indicator (1 : ℝ → ℝ) z.2) := by
  have hm : ∀ t : ℝ, Measurable ((Iic t).indicator (1 : ℝ → ℝ)) := fun t =>
    measurable_const.indicator measurableSet_Iic
  have hIic : IsVCClass (range (Iic : ℝ → Set ℝ)) :=
    isVCClass_of_isChain (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
      rcases le_total a b with h | h
      · exact Or.inl (Iic_subset_Iic.2 h)
      · exact Or.inr (Iic_subset_Iic.2 h))
  have hsub : (range fun q : ℝ × ℝ => fun p : ℝ × ℝ =>
      (Iic q.1).indicator (1 : ℝ → ℝ) p.1 * (Iic q.2).indicator (1 : ℝ → ℝ) p.2) ⊆
      indicatorClass (image2 (· ×ˢ ·) (range (Iic : ℝ → Set ℝ)) (range (Iic : ℝ → Set ℝ))) := by
    rintro _ ⟨q, rfl⟩
    refine ⟨Iic q.1 ×ˢ Iic q.2, ⟨_, ⟨q.1, rfl⟩, _, ⟨q.2, rfl⟩, rfl⟩, funext fun p => ?_⟩
    exact Set.indicator_prod_one
  have hVC : IsVCClass (subgraph '' (range fun q : ℝ × ℝ => fun p : ℝ × ℝ =>
      (Iic q.1).indicator (1 : ℝ → ℝ) p.1 * (Iic q.2).indicator (1 : ℝ → ℝ) p.2)) :=
    IsVCClass.mono (isVCSubgraph_indicatorClass (hIic.prod hIic)) (image_mono hsub)
  have hb : ∀ (q : ℝ × ℝ) (p : ℝ × ℝ),
      |(Iic q.1).indicator (1 : ℝ → ℝ) p.1 * (Iic q.2).indicator (1 : ℝ → ℝ) p.2| ≤ 1 * 1 :=
    fun q p => by
      rw [abs_mul]
      exact mul_le_mul (abs_indicator_Iic_one_le_one _ _) (abs_indicator_Iic_one_le_one _ _)
        (abs_nonneg _) zero_le_one
  have hJ : Tendsto (uniformEntropyIntegral (range fun q : ℝ × ℝ => fun p : ℝ × ℝ =>
      (Iic q.1).indicator (1 : ℝ → ℝ) p.1 * (Iic q.2).indicator (1 : ℝ → ℝ) p.2)
      (fun p => (fun _ => (1 : ℝ)) p.1 * (fun _ => (1 : ℝ)) p.2)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_uniformEntropyIntegral_of_isVCClass hVC
      (by rintro _ ⟨q, rfl⟩; exact ((hm q.1).comp measurable_fst).mul ((hm q.2).comp
        measurable_snd))
      (measurable_const.mul measurable_const) (by rintro _ ⟨q, rfl⟩ p; exact hb q p)
  obtain ⟨δ, hδ, hJt⟩ := exists_uniformEntropyIntegral_ne_top hJ
  exact isGlivenkoCantelli_indepBoot_of_uniformEntropy H
    (f := fun a => (Iic a).indicator (1 : ℝ → ℝ)) (g := fun b => (Iic b).indicator (1 : ℝ → ℝ))
    (F := fun _ => 1) (G := fun _ => 1) hm hm measurable_const measurable_const
    abs_indicator_Iic_one_le_one abs_indicator_Iic_one_le_one (integrable_const _)
    (integrable_const _) isSeparableFamily_indicator_Iic isSeparableFamily_indicator_Iic hδ hJt
    (a₀ := 0) (x₀ := 0) (by simp [indicator]) (b₀ := 0) (y₀ := 0) (by simp [indicator])

/-- **Non-vacuity of `ae_weakConv_indepBoot_of_uniformEntropy`**: for an arbitrary law `H` on
`ℝ²`, the one-point classes `𝓕 = 𝓖 = {1_{(−∞, 0]}}` with envelopes `1` and the one-point
index set `T = Unit` satisfy all the hypotheses (the product class is finite, hence VC), so
`√n(Ĥₙ − ℙₙ × ℚₙ)h` converges, given almost every data sequence, to a law with marginals
`N(0, Var_{P×Q} h)`, `h(x, y) = 1{x ≤ 0} 1{y ≤ 0}`. -/
example (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H]
    {X : (ℕ → ℝ × ℝ) → ∀ n, (Fin n → ℝ × ℝ) → LInf Unit}
    (hX : ∀ z n x t, X z n x t = (Real.sqrt n)⁻¹ * ∑ i,
      ((Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (x i).1 * (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (x i).2 -
        ∫ p, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) p.1 * (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) p.2
          ∂indepBootLaw z n)) :
    ∃ ν : Measure (LInf Unit), IsProbabilityMeasure ν ∧
      (∀ k (c : Fin k → Unit) (φ : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, φ (coordVec c z) ∂ν =
          ∫ v, φ v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun _ _ => ∫ p, ((Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) p.1 *
              (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) p.2 -
              ∫ q, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) q.1 *
                (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) q.2
                ∂(H.map Prod.fst).prod (H.map Prod.snd)) ^ 2
              ∂(H.map Prod.fst).prod (H.map Prod.snd)))) ∧
      ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
        (X z) atTop ν := by
  set ι : ℝ → ℝ := (Iic (0 : ℝ)).indicator 1 with hι
  have hιm : Measurable ι := measurable_const.indicator measurableSet_Iic
  have hιb : ∀ x, |ι x| ≤ 1 := abs_indicator_Iic_one_le_one 0
  have hhm : Measurable fun p : ℝ × ℝ => ι p.1 * ι p.2 :=
    (hιm.comp measurable_fst).mul (hιm.comp measurable_snd)
  have hb : ∀ p : ℝ × ℝ, |ι p.1 * ι p.2| ≤ 1 * 1 := fun p => by
    rw [abs_mul]
    exact mul_le_mul (hιb _) (hιb _) (abs_nonneg _) zero_le_one
  obtain ⟨ν, hν, -, hm, -, hw⟩ := ae_weakConv_indepBoot_of_uniformEntropy (T := Unit)
    Set.finite_univ.totallyBounded H (f := fun (_ : Unit) => ι) (g := fun (_ : Unit) => ι)
    (fun _ => hιm) (fun _ => hιm) (F := fun _ => 1) (G := fun _ => 1) measurable_const
    measurable_const (fun _ => hιb) (fun _ => hιb) (integrable_const _) (integrable_const _)
    (isSeparableFamily_of_countable _) (isSeparableFamily_of_countable _)
    (tendsto_uniformEntropyIntegral_of_isVCClass (isVCClass_of_finite ((finite_range _).image _))
      (by rintro _ ⟨q, rfl⟩; exact hhm) (measurable_const.mul measurable_const)
      (by rintro _ ⟨q, rfl⟩ p; exact hb p))
    (ia := id) (ib := id) (fun s t => by simp)
    ⟨range fun (_ : Unit) (p : ℝ × ℝ) => ι p.1 * ι p.2, subset_rfl, countable_range _,
      fun t => ⟨fun _ p => ι p.1 * ι p.2, fun _ => mem_range_self t,
        fun _ => tendsto_const_nhds⟩⟩
    (fun n δ _ e => by
      simp only [indepSignedSup, closePairIncr]
      exact Measurable.iSup fun p => (Finset.measurable_sum _ fun i _ =>
        (((hhm.const_mul _).sub (hhm.const_mul _)).comp (measurable_pi_apply i)).const_mul _).eNorm)
    hX
  refine ⟨ν, hν, fun k c φ => ?_, hw⟩
  rw [hm k c φ]
  simp only [sq]

/-- **Non-vacuity of `ae_weakConv_indepBootZ_of_uniformEntropy`**: for an arbitrary law `H` on
`ℝ²`, the classes `𝓕 = 𝓖 = {1_{(−∞, 0]}, 1}` with envelopes `1`, the index set `S = Fin 3` of
`1_{(−∞,0]} × 1_{(−∞,0]}`, `1_{(−∞,0]} × 1`, `1 × 1_{(−∞,0]}` (with the metric of `ℕ`) and the
one-point index set `T = Unit` satisfy all the hypotheses, so `Ẑₙ` converges, given almost every
data sequence, to a law with marginals `N(0, (p − p²)(q − q²))`, `p = P(−∞, 0]`,
`q = Q(−∞, 0]`, nondegenerate when `0 < p, q < 1`. -/
example (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H]
    {Zb : (ℕ → ℝ × ℝ) → ∀ n, (Fin n → ℝ × ℝ) → LInf Unit}
    (hZb : ∀ z n x t, Zb z n x t = √(n : ℝ) *
      ((n : ℝ)⁻¹ * ∑ i, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (x i).1 *
          (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (x i).2 -
        ((n : ℝ)⁻¹ * ∑ i, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (x i).1) *
          ((n : ℝ)⁻¹ * ∑ i, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (x i).2))) :
    ∃ ν : Measure (LInf Unit), IsProbabilityMeasure ν ∧
      (∀ k (c : Fin k → Unit) (φ : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ w, φ (coordVec c w) ∂ν =
          ∫ v, φ v ∂(multivariateGaussian 0 (Matrix.of fun _ _ =>
            ((∫ x, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) x *
                (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) x ∂H.map Prod.fst) -
              (∫ x, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) x ∂H.map Prod.fst) *
                ∫ x, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) x ∂H.map Prod.fst) *
            ((∫ y, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) y *
                (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) y ∂H.map Prod.snd) -
              (∫ y, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) y ∂H.map Prod.snd) *
                ∫ y, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) y ∂H.map Prod.snd)))) ∧
      ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
        (Zb z) atTop ν := by
  set ι : ℝ → ℝ := (Iic (0 : ℝ)).indicator 1 with hι
  have hιm : Measurable ι := measurable_const.indicator measurableSet_Iic
  have hι01 : ∀ x, 0 ≤ ι x ∧ ι x ≤ 1 := fun x => by
    simp only [ι, indicator]; split_ifs <;> norm_num
  set f' : Fin 3 → ℝ → ℝ := ![ι, ι, fun _ => 1]
  set g' : Fin 3 → ℝ → ℝ := ![ι, fun _ => 1, ι]
  have hf'm : ∀ s, Measurable (f' s) := fun s => by
    fin_cases s
    · exact hιm
    · exact hιm
    · exact measurable_const
  have hg'm : ∀ s, Measurable (g' s) := fun s => by
    fin_cases s
    · exact hιm
    · exact measurable_const
    · exact hιm
  have hf'01 : ∀ s x, 0 ≤ f' s x ∧ f' s x ≤ 1 := fun s x => by
    fin_cases s
    · exact hι01 x
    · exact hι01 x
    · exact ⟨zero_le_one, le_rfl⟩
  have hg'01 : ∀ s y, 0 ≤ g' s y ∧ g' s y ≤ 1 := fun s y => by
    fin_cases s
    · exact hι01 y
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hι01 y
  have hf'1 : ∀ s x, |f' s x| ≤ 1 := fun s x => by
    rw [abs_of_nonneg (hf'01 s x).1]; exact (hf'01 s x).2
  have hg'1 : ∀ s y, |g' s y| ≤ 1 := fun s y => by
    rw [abs_of_nonneg (hg'01 s y).1]; exact (hg'01 s y).2
  set h : Fin 3 → ℝ × ℝ → ℝ := fun s p => f' s p.1 * g' s p.2
  have hhm : ∀ s, Measurable (h s) := fun s =>
    ((hf'm s).comp measurable_fst).mul ((hg'm s).comp measurable_snd)
  have hh01 : ∀ s p, 0 ≤ h s p ∧ h s p ≤ 1 := fun s p =>
    ⟨mul_nonneg (hf'01 s p.1).1 (hg'01 s p.2).1,
      by nlinarith [hf'01 s p.1, hg'01 s p.2]⟩
  have hprod : ∀ (q : Fin 3 × Fin 3) (p : ℝ × ℝ), |f' q.1 p.1 * g' q.2 p.2| ≤ 1 * 1 :=
    fun q p => by
      rw [abs_mul]
      exact mul_le_mul (hf'1 _ _) (hg'1 _ _) (abs_nonneg _) zero_le_one
  let : MetricSpace (Fin 3) := MetricSpace.induced Fin.val Fin.val_injective inferInstance
  have hdist : ∀ s t : Fin 3, dist s t = |((s : ℕ) : ℝ) - (t : ℕ)| := fun s t => rfl
  have hρ : ∀ s t, ∫ p, (f' s p.1 * g' s p.2 - f' t p.1 * g' t p.2) ^ 2
      ∂(H.map Prod.fst).prod (H.map Prod.snd) ≤ dist s t ^ 2 := by
    intro s t
    by_cases hst : s = t
    · subst hst; simp
    · have hd : 1 ≤ dist s t := by
        rw [hdist]
        fin_cases s <;> fin_cases t <;> simp_all <;> norm_num
      have hle : ∀ p : ℝ × ℝ, (f' s p.1 * g' s p.2 - f' t p.1 * g' t p.2) ^ 2 ≤ 1 := fun p => by
        have := hh01 s p
        have := hh01 t p
        simp only [h] at *
        nlinarith
      have hint : Integrable (fun p : ℝ × ℝ => (f' s p.1 * g' s p.2 - f' t p.1 * g' t p.2) ^ 2)
          ((H.map Prod.fst).prod (H.map Prod.snd)) :=
        Integrable.of_bound (((hhm s).sub (hhm t)).pow_const 2).aestronglyMeasurable 1
          (Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle p)
      calc _ ≤ ∫ _p, (1 : ℝ) ∂(H.map Prod.fst).prod (H.map Prod.snd) :=
            integral_mono hint (integrable_const 1) hle
        _ = 1 := by simp
        _ ≤ dist s t ^ 2 := by nlinarith
  obtain ⟨ν, hν, -, hm, hw⟩ := ae_weakConv_indepBootZ_of_uniformEntropy (S := Fin 3) (T := Unit)
    Set.finite_univ.totallyBounded H (fA := f') (gB := g') hf'm hg'm (F := fun _ => 1)
    (G := fun _ => 1) measurable_const measurable_const hf'1 hg'1
    (integrable_const _) (integrable_const _) (isSeparableFamily_of_countable _)
    (isSeparableFamily_of_countable _)
    (tendsto_uniformEntropyIntegral_of_isVCClass (isVCClass_of_finite ((finite_range _).image _))
      (by
        rintro _ ⟨q, rfl⟩
        exact ((hf'm q.1).comp measurable_fst).mul ((hg'm q.2).comp measurable_snd))
      (measurable_const.mul measurable_const) (by rintro _ ⟨q, rfl⟩ p; exact hprod q p))
    (ia := id) (ib := id) hρ
    ⟨range h, subset_rfl, countable_range _,
      fun s => ⟨fun _ => h s, fun _ => mem_range_self s, fun _ => tendsto_const_nhds⟩⟩
    (fun n δ _ e => by
      simp only [indepSignedSup, closePairIncr]
      exact Measurable.iSup fun p => (Finset.measurable_sum _ fun i _ =>
        ((((hhm _).const_mul _).sub ((hhm _).const_mul _)).comp
          (measurable_pi_apply i)).const_mul _).eNorm)
    (f := fun _ => ι) (g := fun _ => ι) (jfg := fun _ => 0) (jf := fun _ => 1)
    (jg := fun _ => 2) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hZb
  exact ⟨ν, hν, hm, hw⟩

end Examples

end EmpiricalProcess
