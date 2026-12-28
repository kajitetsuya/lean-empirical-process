/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.LipschitzHypotheses
import EmpiricalProcess.Bootstrap.InProbability

/-!
# Theorem 2.10.8 for pointwise measurable classes

van der Vaart and Wellner (2023), §2.10.3, Theorem 2.10.8 (p. 284). The library's
`EmpiricalProcess.Donsker.LipschitzHypotheses` proves the theorem for *countable* classes
`𝓖₁, …, 𝓖ₖ` of measurable functions with square-integrable envelopes
(`isDonsker_compClass_of_isDonskerL2`, `isDonsker_compClass_of_isDonsker`). This file removes
countability. It suffices that each `𝓖ₗ` contains a countable subclass `𝓒ₗ` whose closure under
simultaneous pointwise and `L₂(P)` convergence (the closure `𝓕̄₂` of p. 280,
`lpPointwiseClosure`) contains `𝓖ₗ`; with a square-integrable envelope this holds for every
pointwise measurable class in the sense of Example 2.3.4 (p. 174), by dominated convergence.

The proof: the countable theorem applies to the `𝓒ₗ` ((2.10.7) restricts to subclasses), so
`φ∘(𝓒₁, …, 𝓒ₖ)` is Donsker; by (2.10.7) the class `φ∘(𝓖₁, …, 𝓖ₖ)` lies in the closure
`𝓕̄₂` of `φ∘(𝓒₁, …, 𝓒ₖ)`; and Theorem 2.10.2 (ii) (p. 281, the library's
`IsDonsker.lpPointwiseClosure`) with Theorem 2.10.1 (ii) (`IsDonsker.mono`) transfers the
Donsker property. The general transfer "Donsker for a dense countable subclass implies Donsker"
is therefore already in the library (`IsDonsker.lpPointwiseClosure` and `IsDonsker.mono`,
`IsDonskerL2.lpPointwiseClosure` and `IsDonskerL2.mono`) and is not restated here.

## Main results

* `IsLipschitzComp.mono_classes`: (2.10.7) restricts to subclasses.
* `IsLipschitzComp.compClass_subset_lpPointwiseClosure`: under (2.10.7), if each `𝓖ₗ` lies in
  the closure `𝓕̄₂` of `𝓒ₗ ⊆ 𝓖ₗ`, then `φ∘𝓖` lies in the closure of `φ∘𝓒`.
* `IsPointwiseMeasurable.exists_subset_lpPointwiseClosure`: a pointwise measurable class with an
  envelope in `L₂(P)` lies in the closure `𝓕̄₂` of a countable subclass.
* `isDonsker_compClass_of_isDonskerL2_of_dense`, `isDonsker_compClass_of_isDonsker_of_dense`:
  **Theorem 2.10.8** for classes with a countable subclass dense in the sense of `𝓕̄₂`;
  `isDonsker_compClass_of_isDonskerL2_of_dense'` with the per-class hypotheses on the `𝓒ₗ` only.
* `isDonsker_compClass_of_isDonskerL2_of_pointwiseMeasurable`,
  `isDonsker_compClass_of_isDonsker_of_pointwiseMeasurable`: **Theorem 2.10.8** for pointwise
  measurable classes with square-integrable envelopes.
* Non-vacuity with uncountable classes: `isDonsker_min_realInterval` (`φ = min` applied to all
  half-line indicators `1{x ≥ s}` and `1{x < t}`, `s, t ∈ ℝ`, giving all interval indicators
  `1{s ≤ x < t}`), with `isPointwiseMeasurable_realHalfLineClass` and
  `isPointwiseMeasurable_realLowerHalfLineClass`; both classes are uncountable
  (`not_countable_realHalfLineClass`, `not_countable_realLowerHalfLineClass`).

## Deviations from the book (the library's own)

* As in `EmpiricalProcess.Donsker.LipschitzHypotheses`: each class has an envelope in `L₂(P)`
  (the book: `‖P‖_{𝓖ₗ} < ∞` only), measurable members, and (2.10.7) holds with a constant `K`
  (the book: `K = 1`). The forms without square-integrable envelopes (integrable envelopes, or
  the book's `‖P‖_{𝓖ₗ} < ∞` for pointwise measurable Donsker classes) are in
  `EmpiricalProcess.Donsker.LipschitzDonskerGeneral`.
* The book places no measurability condition on the `𝓖ₗ` (outer probabilities). Here each `𝓖ₗ`
  has a countable subclass `𝓒ₗ` with `𝓖ₗ ⊆ 𝓕̄₂(𝓒ₗ)`; pointwise measurability (Example 2.3.4)
  with an `L₂(P)` envelope is the main sufficient condition. Pointwise separable classes in the
  sense of §2.3.3 (p. 180, with sample-dependent null sets, `IsPointwiseSeparable`; the
  separable versions of Theorem 2.3.15) are not covered.
* The square-integrable envelope enters this file only through the `L₂(P)` half of the closure
  `𝓕̄₂` (dominated convergence in `IsPointwiseMeasurable.exists_subset_lpPointwiseClosure`); the
  countable theorem it reduces to uses it as in `EmpiricalProcess.Donsker.LipschitzHypotheses`.
  The envelope bound `|f| ≤ Fₗ` is required at every point, not `P`-almost everywhere, because
  the library's `IsDonsker` asks for `sup_f |f(x) − Pf| < ∞` at every `x` (p. 130,
  `IsPointwiseCenteredBounded`) and the assembly step bounds `φ∘𝓖` pointwise from it.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

section Transfer

variable {ι : Type*} [Fintype ι]

omit [MeasurableSpace 𝒳] in
/-- **(2.10.7) restricts to subclasses**: condition (2.10.7) (p. 284, with constant `K`) for
`𝓖₁ × ⋯ × 𝓖ₖ` gives it for `𝓒₁ × ⋯ × 𝓒ₖ` when `𝓒ₗ ⊆ 𝓖ₗ`. -/
theorem IsLipschitzComp.mono_classes {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓖 𝓒 : ι → Set (𝒳 → ℝ)}
    (h : IsLipschitzComp K φ 𝓖) (h𝓒 : ∀ l, 𝓒 l ⊆ 𝓖 l) : IsLipschitzComp K φ 𝓒 :=
  fun f hf g hg x => h f (pi_mono (fun l _ => h𝓒 l) hf) g (pi_mono (fun l _ => h𝓒 l) hg) x

omit [IsProbabilityMeasure P] in
/-- **Density passes through `φ` under (2.10.7).** If `𝓒ₗ ⊆ 𝓖ₗ` and every member of `𝓖ₗ` is a
simultaneous pointwise and `L₂(P)` limit of a sequence in `𝓒ₗ` (`𝓖ₗ ⊆ 𝓕̄₂(𝓒ₗ)`, the closure
of p. 280), then every member of `φ∘(𝓖₁, …, 𝓖ₖ)` is such a limit of a sequence in
`φ∘(𝓒₁, …, 𝓒ₖ)`: `|φ∘g − φ∘f| ≤ √K ∑ₗ |gₗ − fₗ|` pointwise and
`‖φ∘g − φ∘f‖_{P,2} ≤ √K ∑ₗ ‖gₗ − fₗ‖_{P,2}`. -/
theorem IsLipschitzComp.compClass_subset_lpPointwiseClosure {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 𝓒 : ι → Set (𝒳 → ℝ)} (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ)
    (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) (h𝓒 : ∀ l, 𝓒 l ⊆ 𝓖 l)
    (hcl : ∀ l, 𝓖 l ⊆ lpPointwiseClosure 2 P (𝓒 l)) :
    compClass φ 𝓖 ⊆ lpPointwiseClosure 2 P (compClass φ 𝓒) := by
  rintro _ ⟨f, hf, rfl⟩
  choose u hu hupt huL using fun l => hcl l (hf l (mem_univ l))
  have hc : ∀ m, (fun l => u l m) ∈ Set.pi univ 𝓒 := fun m l _ => hu l m
  have hcG : ∀ m, (fun l => u l m) ∈ Set.pi univ 𝓖 := fun m l _ => h𝓒 l (hu l m)
  refine ⟨fun m x => φ fun l => u l m x, fun m => mem_image_of_mem _ (hc m), fun x => ?_, ?_⟩
  · have hsum : Tendsto (fun m => √K * ∑ l, |u l m x - f l x|) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := √K)).mul (tendsto_finsetSum Finset.univ
        fun l _ => ((hupt l x).sub (tendsto_const_nhds (x := f l x))).abs)
      simpa using h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hsum
    rw [Real.norm_eq_abs]
    exact hφ.abs_sub_le (hcG m) hf x
  · have hsum : Tendsto (fun m => ENNReal.ofReal √K * ∑ l, eLpNorm (u l m - f l) 2 P) atTop
        (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (tendsto_finsetSum Finset.univ fun l _ => huL l)
        (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal √K)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun m => ?_
    exact hφ.eLpNorm_sub_le hφm hm one_le_two (hcG m) hf

omit [IsProbabilityMeasure P] in
/-- **Pointwise convergence inside a class with an `L₂(P)` envelope is `L₂(P)` convergence**:
if `gₘ, f ∈ 𝓕` are measurable, `|h| ≤ F` on `𝓕` with `F ∈ L₂(P)`, and `gₘ → f` pointwise,
then `‖gₘ − f‖_{P,2} → 0` (dominated convergence with `2F`,
`tendsto_eLpNorm_sub_of_dominated`). -/
theorem tendsto_eLpNorm_sub_of_envelope {𝓕 : Set (𝒳 → ℝ)} (hm : ∀ f ∈ 𝓕, Measurable f)
    {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P) {g : ℕ → 𝒳 → ℝ}
    (hg : ∀ m, g m ∈ 𝓕) {f : 𝒳 → ℝ} (hf : f ∈ 𝓕)
    (hlim : ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x))) :
    Tendsto (fun m => eLpNorm (g m - f) 2 P) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_sub_of_dominated (hF2.const_mul 2) (fun m => hm _ (hg m)) (hm f hf)
    (fun m x => ?_) hlim
  have h1 := hF _ (hg m) x
  have h2 := hF f hf x
  have h3 := abs_sub (g m x) (f x)
  linarith

-- The `L₂(P)` step below (`tendsto_eLpNorm_sub_of_envelope`) repeats the argument inside
-- `IsPointwiseMeasurable.exists_isPointwiseSeparable` (`EmpiricalProcess.Donsker.Sequential`);
-- that file is left unchanged.
omit [IsProbabilityMeasure P] in
/-- **Pointwise measurable classes are `𝓕̄₂`-dense countable closures** (Example 2.3.4, p. 174,
with dominated convergence): if `𝓕` is pointwise measurable and has an envelope `F ∈ L₂(P)`, the
countable subclass `𝓒` of the definition satisfies `𝓕 ⊆ 𝓕̄₂(𝓒)`, the approximating sequences
converging in `L₂(P)` by domination with `2F` (`tendsto_eLpNorm_sub_of_envelope`). This is the
only place where the envelope is used beyond the countable theorem. -/
theorem IsPointwiseMeasurable.exists_subset_lpPointwiseClosure {𝓕 : Set (𝒳 → ℝ)}
    (h : IsPointwiseMeasurable 𝓕) {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hF2 : MemLp F 2 P) :
    ∃ 𝓒 ⊆ 𝓕, 𝓒.Countable ∧ 𝓕 ⊆ lpPointwiseClosure 2 P 𝓒 := by
  obtain ⟨hm, 𝓒, h𝓒, hc, ha⟩ := h
  refine ⟨𝓒, h𝓒, hc, fun f hf => ?_⟩
  obtain ⟨g, hg, hlim⟩ := ha f hf
  exact ⟨g, hg, hlim,
    tendsto_eLpNorm_sub_of_envelope hm hF hF2 (fun m => h𝓒 (hg m)) hf hlim⟩

end Transfer

/-! ### Theorem 2.10.8 without countability -/

section Main

variable {ι : Type*} [Fintype ι]

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284) for classes with a dense countable subclass**, the
library's general form. Let each `𝓖ₗ` be a class of measurable functions with
`IsDonskerL2 P 𝓖ₗ` and an envelope `Fₗ ∈ L₂(P)`, containing a countable subclass `𝓒ₗ` with
`𝓖ₗ ⊆ 𝓕̄₂(𝓒ₗ)` (every member is a simultaneous pointwise and `L₂(P)` limit of a sequence in
`𝓒ₗ`). Let `φ` be measurable with (2.10.7) for a constant `K` on `𝓖₁ × ⋯ × 𝓖ₖ`, and
`φ∘f₀ ∈ L₂(P)` for one `f₀`. Then `φ∘(𝓖₁, …, 𝓖ₖ)` is `P`-Donsker.

Proof: `isDonsker_compClass_of_isDonskerL2` for the countable classes `𝓒ₗ` (`IsDonskerL2.mono`,
`IsLipschitzComp.mono_classes`, and a base point of `𝓒₁ × ⋯ × 𝓒ₖ` from the approximating
sequences of `f₀`), then `IsLipschitzComp.compClass_subset_lpPointwiseClosure` with
Theorem 2.10.2 (ii) (p. 281, `IsDonsker.lpPointwiseClosure`) and `IsDonsker.mono`. -/
theorem isDonsker_compClass_of_isDonskerL2_of_dense {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 : ι → Set (𝒳 → ℝ)} (𝓒 : ι → Set (𝒳 → ℝ)) (hφ : IsLipschitzComp K φ 𝓖)
    (hφm : Measurable φ) (hD : ∀ l, IsDonskerL2 P (𝓖 l)) (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f)
    {F : ι → 𝒳 → ℝ} (hF2 : ∀ l, MemLp (F l) 2 P) (hF : ∀ l, ∀ f ∈ 𝓖 l, ∀ z, |f z| ≤ F l z)
    (h𝓒 : ∀ l, 𝓒 l ⊆ 𝓖 l) (h𝓒c : ∀ l, (𝓒 l).Countable)
    (hcl : ∀ l, 𝓖 l ⊆ lpPointwiseClosure 2 P (𝓒 l))
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓖) := by
  have h2 : ∀ l, ∀ f ∈ 𝓖 l, MemLp f 2 P := fun l => (hD l).1
  have hbase : ∀ l, ∃ c, c ∈ 𝓒 l := fun l => by
    obtain ⟨u, hu, -, -⟩ := hcl l (hf₀ l (mem_univ l))
    exact ⟨u 0, hu 0⟩
  choose c hc using hbase
  have hcpi : c ∈ Set.pi univ 𝓒 := fun l _ => hc l
  have hcG : c ∈ Set.pi univ 𝓖 := fun l _ => h𝓒 l (hc l)
  have hφ𝓒 := hφ.mono_classes h𝓒
  have hm𝓒 : ∀ l, ∀ f ∈ 𝓒 l, Measurable f := fun l f hf => hm l f (h𝓒 l hf)
  have h2𝓒 : ∀ l, ∀ f ∈ 𝓒 l, MemLp f 2 P := fun l f hf => h2 l f (h𝓒 l hf)
  have hF𝓒 : ∀ l, ∀ f ∈ 𝓒 l, ∀ z, |f z| ≤ F l z := fun l f hf => hF l f (h𝓒 l hf)
  have h0c : MemLp (fun x => φ fun l => c l x) 2 P :=
    hφ.memLp hφm hm h2 hf₀ h0 _ (mem_image_of_mem _ hcG)
  have hD𝓒 : IsDonsker P (compClass φ 𝓒) :=
    isDonsker_compClass_of_isDonskerL2 hφ𝓒 hφm (fun l => (hD l).mono (h𝓒 l)) h𝓒c hm𝓒 hF2 hF𝓒
      hcpi h0c
  have : Nonempty (compClass φ 𝓒) := ⟨⟨_, mem_image_of_mem _ hcpi⟩⟩
  have hGi : Integrable (fun z => |φ (fun i => c i z)| + √K * ∑ i, (F i z + |c i z|)) P :=
    (h0c.integrable one_le_two).abs.add ((integrable_finsetSum _ fun i _ =>
      ((hF2 i).integrable one_le_two).add ((h2𝓒 i _ (hc i)).integrable one_le_two).abs).const_mul _)
  exact (hD𝓒.lpPointwiseClosure (measurable_of_mem_compClass hφm hm𝓒)
    (hφ𝓒.memLp hφm hm𝓒 h2𝓒 hcpi h0c) hGi (hφ𝓒.abs_le_envelope hF𝓒 hcpi)).mono
    (hφ.compClass_subset_lpPointwiseClosure hφm hm h𝓒 hcl)

/-- **Theorem 2.10.8 with all per-class hypotheses on the countable subclasses**: as
`isDonsker_compClass_of_isDonskerL2_of_dense`, but `IsDonskerL2`, measurability and the
envelope `Fₗ ∈ L₂(P)` are assumed only for the countable `𝓒ₗ`. They pass to `𝓖ₗ ⊆ 𝓕̄₂(𝓒ₗ)`:
`IsDonskerL2` by Theorem 2.10.2 (ii) (`IsDonskerL2.lpPointwiseClosure`) and
`IsDonskerL2.mono`, measurability and the envelope bound by pointwise limits. (2.10.7) is still
assumed on `𝓖₁ × ⋯ × 𝓖ₖ`. -/
theorem isDonsker_compClass_of_isDonskerL2_of_dense' {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 : ι → Set (𝒳 → ℝ)} (𝓒 : ι → Set (𝒳 → ℝ)) (hφ : IsLipschitzComp K φ 𝓖)
    (hφm : Measurable φ) (hD : ∀ l, IsDonskerL2 P (𝓒 l)) (hm : ∀ l, ∀ f ∈ 𝓒 l, Measurable f)
    {F : ι → 𝒳 → ℝ} (hF2 : ∀ l, MemLp (F l) 2 P) (hF : ∀ l, ∀ f ∈ 𝓒 l, ∀ z, |f z| ≤ F l z)
    (h𝓒 : ∀ l, 𝓒 l ⊆ 𝓖 l) (h𝓒c : ∀ l, (𝓒 l).Countable)
    (hcl : ∀ l, 𝓖 l ⊆ lpPointwiseClosure 2 P (𝓒 l))
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓖) := by
  refine isDonsker_compClass_of_isDonskerL2_of_dense 𝓒 hφ hφm
    (fun l => (hD l).lpPointwiseClosure.mono (hcl l)) (fun l f hf => ?_) hF2
    (fun l f hf z => ?_) h𝓒 h𝓒c hcl hf₀ h0
  · obtain ⟨u, hu, hupt, -⟩ := hcl l hf
    exact measurable_of_tendsto_metrizable (fun m => hm l _ (hu m)) (tendsto_pi_nhds.2 hupt)
  · obtain ⟨u, hu, hupt, -⟩ := hcl l hf
    exact le_of_tendsto' (hupt z).abs fun m => hF l _ (hu m) z

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284) in the book's Donsker predicate, for classes with a
dense countable subclass**: as `isDonsker_compClass_of_isDonskerL2_of_dense`, with each `𝓖ₗ`
`P`-Donsker (`IsDonsker`, p. 130); the envelope gives `L₂(P)` members and bounded means, so
`IsDonsker.isDonskerL2` applies. -/
theorem isDonsker_compClass_of_isDonsker_of_dense {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 : ι → Set (𝒳 → ℝ)} (𝓒 : ι → Set (𝒳 → ℝ)) (hφ : IsLipschitzComp K φ 𝓖)
    (hφm : Measurable φ) (hD : ∀ l, IsDonsker P (𝓖 l)) (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f)
    {F : ι → 𝒳 → ℝ} (hF2 : ∀ l, MemLp (F l) 2 P) (hF : ∀ l, ∀ f ∈ 𝓖 l, ∀ z, |f z| ≤ F l z)
    (h𝓒 : ∀ l, 𝓒 l ⊆ 𝓖 l) (h𝓒c : ∀ l, (𝓒 l).Countable)
    (hcl : ∀ l, 𝓖 l ⊆ lpPointwiseClosure 2 P (𝓒 l))
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓖) := by
  have h2 : ∀ l, ∀ f ∈ 𝓖 l, MemLp f 2 P := fun l f hf =>
    (hF2 l).of_le (hm l f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hF l f hf z).trans (le_abs_self _))
  exact isDonsker_compClass_of_isDonskerL2_of_dense 𝓒 hφ hφm
    (fun l => (hD l).isDonskerL2 (hm l) (h2 l)
      (fun f hf => abs_integral_le_integral_of_envelope ((hF2 l).integrable one_le_two)
        (hF l) hf))
    hm hF2 hF h𝓒 h𝓒c hcl hf₀ h0

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284) for pointwise measurable classes** with
square-integrable envelopes: if each `𝓖ₗ` is pointwise measurable (Example 2.3.4, p. 174) with
`IsDonskerL2 P 𝓖ₗ` and an envelope `Fₗ ∈ L₂(P)`, `φ` is measurable with (2.10.7) for a constant
`K`, and `φ∘f₀ ∈ L₂(P)` for one `f₀`, then `φ∘(𝓖₁, …, 𝓖ₖ)` is `P`-Donsker. Countability of the
`𝓖ₗ` (required by `isDonsker_compClass_of_isDonskerL2`) is not needed. -/
theorem isDonsker_compClass_of_isDonskerL2_of_pointwiseMeasurable {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 : ι → Set (𝒳 → ℝ)} (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ)
    (hD : ∀ l, IsDonskerL2 P (𝓖 l)) (hpm : ∀ l, IsPointwiseMeasurable (𝓖 l))
    {F : ι → 𝒳 → ℝ} (hF2 : ∀ l, MemLp (F l) 2 P) (hF : ∀ l, ∀ f ∈ 𝓖 l, ∀ z, |f z| ≤ F l z)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓖) := by
  choose 𝓒 h𝓒 h𝓒c hcl using fun l => (hpm l).exists_subset_lpPointwiseClosure (hF l) (hF2 l)
  exact isDonsker_compClass_of_isDonskerL2_of_dense 𝓒 hφ hφm hD (fun l => (hpm l).1) hF2 hF
    h𝓒 h𝓒c hcl hf₀ h0

/-- **Theorem 2.10.8 (vdV&W (2023), p. 284) in the book's Donsker predicate, for pointwise
measurable classes** with square-integrable envelopes: as
`isDonsker_compClass_of_isDonskerL2_of_pointwiseMeasurable`, with each `𝓖ₗ` `P`-Donsker
(`IsDonsker`, p. 130). -/
theorem isDonsker_compClass_of_isDonsker_of_pointwiseMeasurable {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 : ι → Set (𝒳 → ℝ)} (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ)
    (hD : ∀ l, IsDonsker P (𝓖 l)) (hpm : ∀ l, IsPointwiseMeasurable (𝓖 l))
    {F : ι → 𝒳 → ℝ} (hF2 : ∀ l, MemLp (F l) 2 P) (hF : ∀ l, ∀ f ∈ 𝓖 l, ∀ z, |f z| ≤ F l z)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓖) := by
  choose 𝓒 h𝓒 h𝓒c hcl using fun l => (hpm l).exists_subset_lpPointwiseClosure (hF l) (hF2 l)
  exact isDonsker_compClass_of_isDonsker_of_dense 𝓒 hφ hφm hD (fun l => (hpm l).1) hF2 hF
    h𝓒 h𝓒c hcl hf₀ h0

end Main

/-! ### Non-vacuity: uncountable classes of half-line indicators -/

section Example

/-- All upper half-line indicators `{1{x ≥ t} : t ∈ ℝ}` (an uncountable class,
`not_countable_realHalfLineClass`). -/
noncomputable def realHalfLineClass : Set (ℝ → ℝ) := range fun t : ℝ => (Ici t).indicator fun _ => 1

/-- All lower half-line indicators `{1{x < t} : t ∈ ℝ}` (an uncountable class,
`not_countable_realLowerHalfLineClass`). -/
noncomputable def realLowerHalfLineClass : Set (ℝ → ℝ) := range fun t : ℝ => (Iio t).indicator fun _ => 1

/-- `realHalfLineClass` is uncountable: `t ↦ 1{· ≥ t}` is injective. -/
theorem not_countable_realHalfLineClass : ¬ realHalfLineClass.Countable := by
  intro h
  have hinj : Function.Injective fun t : ℝ => (Ici t).indicator fun _ => (1 : ℝ) := by
    intro s t hst
    have h1 := congrFun hst s
    have h2 := congrFun hst t
    simp only [indicator_apply, mem_Ici, le_refl, ↓reduceIte] at h1 h2
    by_cases a : t ≤ s
    · by_cases b : s ≤ t
      · exact le_antisymm b a
      · rw [ite_eq_right b] at h2
        exact absurd h2 zero_ne_one
    · rw [ite_eq_right a] at h1
      exact absurd h1 one_ne_zero
  exact Cardinal.not_countable_real
    (by simpa [realHalfLineClass, preimage_range] using h.preimage hinj)

/-- `realLowerHalfLineClass` is uncountable: `t ↦ 1{· < t}` is injective. -/
theorem not_countable_realLowerHalfLineClass : ¬ realLowerHalfLineClass.Countable := by
  intro h
  have hinj : Function.Injective fun t : ℝ => (Iio t).indicator fun _ => (1 : ℝ) := by
    intro s t hst
    have h1 := congrFun hst s
    have h2 := congrFun hst t
    simp only [indicator_apply, mem_Iio, lt_irrefl, ↓reduceIte] at h1 h2
    by_cases a : s < t
    · rw [ite_eq_left a] at h1
      exact absurd h1 zero_ne_one
    by_cases b : t < s
    · rw [ite_eq_left b] at h2
      exact absurd h2 one_ne_zero
    exact le_antisymm (not_lt.1 b) (not_lt.1 a)
  exact Cardinal.not_countable_real
    (by simpa [realLowerHalfLineClass, preimage_range] using h.preimage hinj)

/-- Each `1{x ≥ t}` is monotone with values in `[0, 1]`. -/
theorem realHalfLineClass_subset : realHalfLineClass ⊆ monotoneUnitClass := by
  rintro _ ⟨q, rfl⟩
  dsimp only
  refine ⟨Or.inl fun a b hab => ?_, fun x => ?_⟩
  · by_cases ha : a ∈ Ici q
    · rw [indicator_of_mem ha, indicator_of_mem (mem_Ici.2 ((mem_Ici.1 ha).trans hab))]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (fun _ _ => zero_le_one) b
  · by_cases hx : x ∈ Ici q
    · rw [indicator_of_mem hx]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [indicator_of_notMem hx]
      exact ⟨le_rfl, zero_le_one⟩

/-- Each `1{x < t}` is antitone with values in `[0, 1]`. -/
theorem realLowerHalfLineClass_subset : realLowerHalfLineClass ⊆ monotoneUnitClass := by
  rintro _ ⟨q, rfl⟩
  dsimp only
  refine ⟨Or.inr fun a b hab => ?_, fun x => ?_⟩
  · by_cases hb : b ∈ Iio q
    · rw [indicator_of_mem hb, indicator_of_mem (mem_Iio.2 (lt_of_le_of_lt hab (mem_Iio.1 hb)))]
    · rw [indicator_of_notMem hb]
      exact indicator_nonneg (fun _ _ => zero_le_one) a
  · by_cases hx : x ∈ Iio q
    · rw [indicator_of_mem hx]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [indicator_of_notMem hx]
      exact ⟨le_rfl, zero_le_one⟩

/-- The constant `1` is an envelope of the upper half-line indicators. -/
theorem realHalfLineClass_le_one :
    ∀ f ∈ realHalfLineClass, ∀ z, |f z| ≤ (fun _ => (1 : ℝ)) z := by
  rintro _ ⟨q, rfl⟩ z
  by_cases hz : z ∈ Ici q <;> simp [hz]

/-- The constant `1` is an envelope of the lower half-line indicators. -/
theorem realLowerHalfLineClass_le_one :
    ∀ f ∈ realLowerHalfLineClass, ∀ z, |f z| ≤ (fun _ => (1 : ℝ)) z := by
  rintro _ ⟨q, rfl⟩ z
  by_cases hz : z ∈ Iio q <;> simp [hz]

/-- The upper half-line indicators are pointwise measurable (Example 2.3.4, p. 174, "indicators
of cells"), through the rational ones: `1{x ≥ qₘ} → 1{x ≥ t}` at every `x` for rationals
`qₘ ↑ t`, `qₘ < t`. -/
theorem isPointwiseMeasurable_realHalfLineClass : IsPointwiseMeasurable realHalfLineClass := by
  refine ⟨?_, ratHalfLineClass, ?_, countable_range _, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  · rintro _ ⟨q, rfl⟩
    exact ⟨(q : ℝ), rfl⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨q, -, hqt, hq⟩ := Real.exists_seq_rat_strictMono_tendsto t
    refine ⟨fun m => (Ici (q m : ℝ)).indicator fun _ => 1, fun m => ⟨q m, rfl⟩, fun x => ?_⟩
    by_cases hx : t ≤ x
    · have hmem : ∀ m, x ∈ Ici (q m : ℝ) := fun m => mem_Ici.2 ((hqt m).le.trans hx)
      dsimp only
      rw [indicator_of_mem (mem_Ici.2 hx)]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun m =>
        (indicator_of_mem (hmem m) _).symm)
    · have hxt : x < t := not_le.1 hx
      have hev : ∀ᶠ m in atTop, x < (q m : ℝ) := hq.eventually (lt_mem_nhds hxt)
      dsimp only
      rw [indicator_of_notMem (fun h => hx (mem_Ici.1 h))]
      exact tendsto_const_nhds.congr' (hev.mono fun m hm =>
        (indicator_of_notMem (fun h => (not_le.2 hm) (mem_Ici.1 h)) _).symm)

/-- The lower half-line indicators are pointwise measurable (Example 2.3.4, p. 174), through
the rational ones: `1{x < qₘ} → 1{x < t}` at every `x` for rationals `qₘ ↑ t`, `qₘ < t`. -/
theorem isPointwiseMeasurable_realLowerHalfLineClass :
    IsPointwiseMeasurable realLowerHalfLineClass := by
  refine ⟨?_, ratLowerHalfLineClass, ?_, countable_range _, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact measurable_const.indicator measurableSet_Iio
  · rintro _ ⟨q, rfl⟩
    exact ⟨(q : ℝ), rfl⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨q, -, hqt, hq⟩ := Real.exists_seq_rat_strictMono_tendsto t
    refine ⟨fun m => (Iio (q m : ℝ)).indicator fun _ => 1, fun m => ⟨q m, rfl⟩, fun x => ?_⟩
    by_cases hx : x < t
    · have hev : ∀ᶠ m in atTop, x < (q m : ℝ) := hq.eventually (lt_mem_nhds hx)
      dsimp only
      rw [indicator_of_mem (mem_Iio.2 hx)]
      exact tendsto_const_nhds.congr' (hev.mono fun m hm =>
        (indicator_of_mem (mem_Iio.2 hm) _).symm)
    · have hnot : ∀ m, x ∉ Iio (q m : ℝ) := fun m h =>
        hx (lt_trans (mem_Iio.1 h) (hqt m))
      dsimp only
      rw [indicator_of_notMem (fun h => hx (mem_Iio.1 h))]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun m =>
        (indicator_of_notMem (hnot m) _).symm)

/-- The upper half-line indicators are `L₂`-Donsker under every law on `ℝ` (Theorem 2.5.6,
p. 194, through the bracketing bound for monotone functions). -/
theorem isDonskerL2_realHalfLineClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P realHalfLineClass :=
  isDonskerL2_of_l2Bracketing isPointwiseMeasurable_realHalfLineClass.1
    (ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set realHalfLineClass_subset))

/-- The lower half-line indicators are `L₂`-Donsker under every law on `ℝ` (Theorem 2.5.6,
p. 194, through the bracketing bound for monotone functions). -/
theorem isDonskerL2_realLowerHalfLineClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P realLowerHalfLineClass :=
  isDonskerL2_of_l2Bracketing isPointwiseMeasurable_realLowerHalfLineClass.1
    (ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set realLowerHalfLineClass_subset))

/-- **Non-vacuity of Theorem 2.10.8 for uncountable classes**: with `φ = min` applied to all
upper and lower half-line indicators, the class
`{min(1{x ≥ s}, 1{x < t}) : s, t ∈ ℝ} = {1{s ≤ x < t}}` of all interval indicators (together
with `0`) is `P`-Donsker under every law `P` on `ℝ`, by
`isDonsker_compClass_of_isDonskerL2_of_pointwiseMeasurable`. Neither input class is
countable, so the countable theorem `isDonsker_compClass_of_isDonskerL2` does not apply
directly. -/
theorem isDonsker_min_realInterval (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonsker P (compClass (fun a : Fin 2 → ℝ => min (a 0) (a 1))
      ![realHalfLineClass, realLowerHalfLineClass]) := by
  have hm₁ := isPointwiseMeasurable_realHalfLineClass.1
  have hm₂ := isPointwiseMeasurable_realLowerHalfLineClass.1
  set f₁ : ℝ → ℝ := (Ici (0 : ℝ)).indicator fun _ => 1 with hf₁
  set g₁ : ℝ → ℝ := (Iio (1 : ℝ)).indicator fun _ => 1 with hg₁
  have hf₁m : f₁ ∈ realHalfLineClass := mem_range_self (0 : ℝ)
  have hg₁m : g₁ ∈ realLowerHalfLineClass := mem_range_self (1 : ℝ)
  refine isDonsker_compClass_of_isDonskerL2_of_pointwiseMeasurable (isLipschitzComp_min _)
    ((measurable_pi_apply 0).min (measurable_pi_apply 1)) (fun l => ?_) (fun l => ?_)
    (F := fun _ _ => 1) (fun _ => memLp_const 1) (fun l => ?_)
    (f₀ := ![f₁, g₁]) (fun l _ => ?_) ?_
  · fin_cases l
    · exact isDonskerL2_realHalfLineClass P
    · exact isDonskerL2_realLowerHalfLineClass P
  · fin_cases l
    · exact isPointwiseMeasurable_realHalfLineClass
    · exact isPointwiseMeasurable_realLowerHalfLineClass
  · fin_cases l
    · exact realHalfLineClass_le_one
    · exact realLowerHalfLineClass_le_one
  · fin_cases l
    · exact hf₁m
    · exact hg₁m
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := (realHalfLineClass_subset hf₁m).2
    have h2 := (realLowerHalfLineClass_subset hg₁m).2
    refine (memLp_const (1 : ℝ)).of_le
      ((hm₁ f₁ hf₁m).min (hm₂ g₁ hg₁m)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_le]
    exact ⟨by linarith [le_min (h1 x).1 (h2 x).1], (min_le_left _ _).trans (h1 x).2⟩

end Example

end EmpiricalProcess
