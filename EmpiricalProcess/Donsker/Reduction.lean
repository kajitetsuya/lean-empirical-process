/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Reductions for the Donsker theorem

Two reductions used for asymptotic equicontinuity (van der Vaart and Wellner 2023, §2.5.1 and the
convention of p. 172 that the sample is the coordinate projection on a product space):

* `measure_sample_preimage_le`: for an i.i.d. sequence `Xᵢ` on a general probability space `Ω`,
  the outer probability of an event defined through `(X₀, …, X_{n−1})` is at most the outer
  probability of the corresponding set under `Pⁿ`, `P` the law of `X₀`.
* `exists_mem_of_pointwiseSeparable`: for a pointwise separable class (a countable `𝓖 ⊆ 𝓕`
  approximating every member pointwise and in `L₂(P)`, §2.3.3), a pair in `𝓕` with
  `‖f − g‖_{P,2} < δ` and `|𝔾ₙ(f − g)| > x` at a sample point can be replaced by a pair in `𝓖`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The empirical process `𝔾ₙ h = n^{-1/2} ∑ (h(yᵢ) − P h)` at the sample `y`. -/
noncomputable def empProc (P : Measure 𝒳) {n : ℕ} (h : 𝒳 → ℝ) (y : Fin n → 𝒳) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ i, (h (y i) - ∫ z, h z ∂P)

/-- The first `n` observations of an independent sequence with common law `P` have law `Pⁿ`. -/
theorem map_sample_eq_pi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (n : ℕ) :
    μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ : Fin n => P := by
  have h := hind.precomp (g := (Fin.val : Fin n → ℕ)) Fin.val_injective
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n => (hX i).aemeasurable] at h
  simpa only [hlaw] using h

/-- For an i.i.d. sequence on `Ω`, events defined through the first `n` observations have outer
probability at most that of the corresponding set under the product of the marginal laws. -/
theorem measure_sample_preimage_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (n : ℕ)
    (A : Set (Fin n → 𝒳)) :
    μ {ω | (fun i : Fin n => X i ω) ∈ A} ≤
      (Measure.pi fun _ : Fin n => μ.map (X 0)) A := by
  have hY : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX i
  have hmap := map_sample_eq_pi hX hind (fun i => (hid i).map_eq) n
  calc μ {ω | (fun i : Fin n => X i ω) ∈ A} = μ ((fun ω (i : Fin n) => X i ω) ⁻¹' A) := rfl
    _ ≤ μ.map (fun ω (i : Fin n) => X i ω) A := Measure.le_map_apply hY.aemeasurable A
    _ = _ := by rw [hmap]

/-- Means converge along an `L₂(P)`-convergent sequence (probability measure). -/
theorem tendsto_integral_of_eLpNorm_two {P : Measure 𝒳} [IsProbabilityMeasure P]
    {u : ℕ → 𝒳 → ℝ} {v : 𝒳 → ℝ} (hu : ∀ m, MemLp (u m) 2 P) (hv : MemLp v 2 P)
    (h : Tendsto (fun m => eLpNorm (u m - v) 2 P) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ z, u m z ∂P) atTop (𝓝 (∫ z, v z ∂P)) := by
  refine tendsto_integral_of_L1 v hv.aestronglyMeasurable
    (Eventually.of_forall fun m => (hu m).integrable one_le_two) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun m => ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm]
  · exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  · exact (hu m).aestronglyMeasurable.sub hv.aestronglyMeasurable

/-- **Pointwise separability** relative to the `L₂(P)` norm (van der Vaart and Wellner 2023,
§2.3.3, p. 180): `𝓖 ⊆ 𝓕` is countable and for each `n` there is a `Pⁿ`-null set `Nₙ` such that
for every sample `y ∉ Nₙ` and every `f ∈ 𝓕` some sequence in `𝓖` converges to `f` in `L₂(P)`
and at the sample points `y₁, …, yₙ`. The sequence may depend on the sample. -/
def IsPointwiseSeparable (P : Measure 𝒳) (𝓕 𝓖 : Set (𝒳 → ℝ)) : Prop :=
  𝓖 ⊆ 𝓕 ∧ 𝓖.Countable ∧ ∀ n : ℕ, ∃ N : Set (Fin n → 𝒳), Measure.pi (fun _ : Fin n => P) N = 0 ∧
    ∀ y ∉ N, ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      Tendsto (fun m => eLpNorm (g m - f) 2 P) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun m => g m (y i)) atTop (𝓝 (f (y i)))

/-- A countable subclass approximating every member in `L₂(P)` and at every point (one sequence
for all samples) makes the class pointwise separable, with empty null sets. -/
theorem isPointwiseSeparable_of_forall {P : Measure 𝒳} {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕)
    (h𝓖c : 𝓖.Countable)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      Tendsto (fun m => eLpNorm (g m - f) 2 P) atTop (𝓝 0) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z))) :
    IsPointwiseSeparable P 𝓕 𝓖 := by
  refine ⟨h𝓖, h𝓖c, fun n => ⟨∅, measure_empty, fun y _ f hf => ?_⟩⟩
  obtain ⟨g, hg, hL, hp⟩ := happrox f hf
  exact ⟨g, hg, hL, fun i => hp (y i)⟩

/-- **Countable reduction.** If a countable subclass approximates every member of `𝓕` in
`L₂(P)` and at the sample points `y₁, …, yₙ`, a pair `f, g ∈ 𝓕` with `‖f − g‖_{P,2} < δ` and
`|𝔾ₙ(f − g)(y)| > x` can be replaced by a pair in the subclass. -/
theorem exists_mem_of_pointwiseSeparable {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕) (hmem : ∀ f ∈ 𝓕, MemLp f 2 P)
    {n : ℕ} {y : Fin n → 𝒳}
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      Tendsto (fun m => eLpNorm (g m - f) 2 P) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun m => g m (y i)) atTop (𝓝 (f (y i))))
    {x : ℝ} {δ : ℝ≥0∞} {f g : 𝒳 → ℝ} (hf : f ∈ 𝓕) (hg : g ∈ 𝓕)
    (hδ : eLpNorm (f - g) 2 P < δ) (hx : x < |empProc P (f - g) y|) :
    ∃ f' ∈ 𝓖, ∃ g' ∈ 𝓖, eLpNorm (f' - g') 2 P < δ ∧ x < |empProc P (f' - g') y| := by
  obtain ⟨a, ha𝓖, haL, hap⟩ := happrox f hf
  obtain ⟨b, hb𝓖, hbL, hbp⟩ := happrox g hg
  have hmemd : ∀ m, MemLp (a m - b m) 2 P := fun m =>
    (hmem _ (h𝓖 (ha𝓖 m))).sub (hmem _ (h𝓖 (hb𝓖 m)))
  -- `L₂` convergence of the differences
  have hL : Tendsto (fun m => eLpNorm ((a m - b m) - (f - g)) 2 P) atTop (𝓝 0) := by
    have hsum : Tendsto (fun m => eLpNorm (a m - f) 2 P + eLpNorm (b m - g) 2 P) atTop
        (𝓝 0) := by simpa using haL.add hbL
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun m => ?_
    have : (a m - b m) - (f - g) = (a m - f) - (b m - g) := by abel
    rw [this]
    exact eLpNorm_sub_le one_le_two
  -- eventually `‖a m − b m‖_{P,2} < δ`
  have hev1 : ∀ᶠ m in atTop, eLpNorm (a m - b m) 2 P < δ := by
    have hfin : eLpNorm (f - g) 2 P ≠ ⊤ := ((hmem f hf).sub (hmem g hg)).eLpNorm_ne_top
    obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hδ
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 hL) r (by exact_mod_cast hr1)] with m hm
    calc eLpNorm (a m - b m) 2 P ≤ eLpNorm (f - g) 2 P + eLpNorm ((a m - b m) - (f - g)) 2 P := by
          have := eLpNorm_add_le (p := 2) (μ := P) (f := f - g)
            (g := (a m - b m) - (f - g)) one_le_two
          simpa using this
      _ ≤ eLpNorm (f - g) 2 P + r := add_le_add le_rfl hm
      _ < δ := hr2
  -- eventually `|𝔾ₙ(a m − b m)(y)| > x`
  have hconv : Tendsto (fun m => empProc P (a m - b m) y) atTop (𝓝 (empProc P (f - g) y)) := by
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => Tendsto.sub ?_ ?_)
    · exact (hap i).sub (hbp i)
    · exact tendsto_integral_of_eLpNorm_two hmemd ((hmem f hf).sub (hmem g hg)) hL
  have hev2 : ∀ᶠ m in atTop, x < |empProc P (a m - b m) y| :=
    (continuous_abs.tendsto _ |>.comp hconv).eventually (lt_mem_nhds hx)
  obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
  exact ⟨a m, ha𝓖 m, b m, hb𝓖 m, hm1, hm2⟩

end EmpiricalProcess
