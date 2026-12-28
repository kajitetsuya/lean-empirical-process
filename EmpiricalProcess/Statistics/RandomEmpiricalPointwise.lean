/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalUniform
import EmpiricalProcess.Symmetrization.DonskerMoments
import EmpiricalProcess.Donsker.LipschitzPointwise
import EmpiricalProcess.Statistics.RandomEmpiricalSurvival
import EmpiricalProcess.CubeRoot.BootstrapFidi

/-!
# Random empirical processes on pointwise measurable classes

Lemma 3.13.13 of van der Vaart and Wellner (2023), p. 574, in the uniform entropy
case for classes that may be uncountable. A countable pointwise approximating subclass
has smaller entropy and the same empirical-process supremum under an integrable envelope.
Thus the countable-class maximal inequality applies without loss at any sample size.

Pointwise measurability implies the book's `P`-measurability but is stronger. The genuine
`P`-measurable extension is in `RandomEmpiricalPMeasurableLocal`, through
`tendsto_measure_sup_empProc_of_pMeasurable_uniformEntropy`: localized classes and ambient
squared classes have explicit P-measurability, with no countable approximation or essential
supremum replacement. `SingletonSpikes.nonpointwise_spikes_example` is a fully discharged
instance with no countable pointwise approximating subclass and positive sample spikes.
The quantitative P-measurable variance inequality and rate theorem are in
`RandomEmpiricalPMeasurableVariance` and `RandomEmpiricalPMeasurableRate`; the latter requires
closed localized class and localized squared-class P-measurability, with entropy at the
L2 radius `rₙ` and squared-risk rate `O*_P(rₙ²)`, controlling the actual differences.
General composition propagation is in `RandomEmpiricalPMeasurableComposition`, with the
actual composed differences and their squares explicitly P-measurable. Fixed-class library
`J(1)` finiteness implies small-radius continuity by `RandomEmpiricalFiniteEntropy`, with
the supremum outside the integral. `Statistics.CoveringUniformEntropy` supplies the open external
L2 covering comparison and source-shaped P-measurable variance, rate and composition
statements, with its finitely discrete and empty-class conventions explicit. The literal
original-class Theorem 3.13.8 is refuted through the source bracketing branch in
`RandomEmpiricalRateCounterexample`; the corrected actual-difference statements and the
pointwise-transfer result here remain valid. Strict Lindeberg tails retain their stated scope.
-/

namespace EmpiricalProcess
namespace RandomEmpirical

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

/-- Strict exceedance events agree on a pointwise approximating subclass, under an
integrable envelope. This transfers outer probabilities as well as measurable probabilities. -/
theorem exists_empProc_gt_iff_of_pointwise {P : Measure 𝒳} {D G : Set (𝒳 → ℝ)}
    (hG : G ⊆ D) (hDm : ∀ f ∈ D, AEStronglyMeasurable f P)
    (happrox : ∀ f ∈ D, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ G) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFi : Integrable F P) (hDF : ∀ f ∈ D, ∀ z, |f z| ≤ F z)
    {n : ℕ} (y : Fin n → 𝒳) {x : ℝ} (hx : 0 < x) :
    (∃ f ∈ D, x < |empProc P f y|) ↔ ∃ f ∈ G, x < |empProc P f y| := by
  have heq := empProcSup_eq_of_pointwise hG hDm happrox hFi hDF y
  have hchar : ∀ A : Set (𝒳 → ℝ),
      (∃ f ∈ A, x < |empProc P f y|) ↔ ENNReal.ofReal x < empProcSup P A y := by
    intro A
    simp only [empProcSup, lt_iSup_iff]
    simp only [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le]
    constructor <;> rintro ⟨f, hf, hgt⟩ <;> exact ⟨f, hf, hgt⟩
  rw [hchar D, heq, ← hchar G]

/-- **Lemma 3.13.13**, uniform entropy case, for pointwise measurable classes depending
on the sample size (van der Vaart and Wellner 2023, p. 574). The envelope assumptions
are the Lindeberg condition of p. 570, with a strict tail. Every class has an integrable
envelope because its envelope has a uniformly bounded second moment. Entropy uses the
library's packing integral. The condition on every positive sequence tending to zero
is equivalent to the decreasing-sequence condition by monotonicity of the integral. -/
theorem tendsto_measure_sup_empProc_of_uniformEntropy_pointwise [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    {D : ℕ → Set (𝒳 → ℝ)} (hpm : ∀ n, IsPointwiseMeasurable (D n))
    {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n z, 0 ≤ F n z)
    (hDF : ∀ n, ∀ f ∈ D n, ∀ z, |f z| ≤ F n z) {C : ℝ}
    (hF2 : ∀ n, eLpNorm (F n) 2 (μ.map (X 0)) ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < F n z}.indicator
        (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂(μ.map (X 0))) atTop (𝓝 0))
    (hJ : ∀ δs : ℕ → ℝ, (∀ n, 0 < δs n) → Tendsto δs atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (D n) (F n) (δs n)) atTop (𝓝 0))
    (hL2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ D n,
      eLpNorm f 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ f ∈ D n,
      x < |empProc (μ.map (X 0)) f (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  classical
  choose G hGD hGc happrox using fun n => (hpm n).2
  have hGm : ∀ n, ∀ f ∈ G n, Measurable f :=
    fun n f hf => (hpm n).1 f (hGD n hf)
  have hlim := tendsto_measure_sup_empProc_of_uniformEntropy_envelope hX hind hid
    hGc hGm hFm hF0 (fun n f hf => hDF n f (hGD n hf)) hF2 hLind
    (fun δs hpos hlim => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hJ δs hpos hlim) (fun _ => zero_le)
      (fun n => uniformEntropyIntegral_mono_set (hGD n) _ _))
    (fun ε hε => (hL2 ε hε).mono fun n hn f hf => hn f (hGD n hf)) hx
  have hFi : ∀ n, Integrable (F n) (μ.map (X 0)) := fun n =>
    (show MemLp (F n) 2 (μ.map (X 0)) from
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hF2 n).trans_lt ENNReal.ofReal_lt_top)).integrable
        one_le_two
  convert hlim using 1
  ext n
  congr 1
  ext ω
  exact exists_empProc_gt_iff_of_pointwise (hGD n)
    (fun f hf => ((hpm n).1 f hf).aestronglyMeasurable)
    (happrox n) (hFi n) (hDF n) _ hx

/-- A fixed scalar multiple preserves pointwise measurability, including its countable
approximating subclass. -/
private theorem isPointwiseMeasurable_const_mul {D : Set (𝒳 → ℝ)}
    (h : IsPointwiseMeasurable D) (c : ℝ) :
    IsPointwiseMeasurable ((fun f z => c * f z) '' D) := by
  obtain ⟨hm, G, hG, hc, ha⟩ := h
  refine ⟨?_, (fun f z => c * f z) '' G, image_mono hG, hc.image _, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (hm f hf).const_mul c
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hlim⟩ := ha f hf
    exact ⟨fun m z => c * g m z, fun m => ⟨g m, hg m, rfl⟩,
      fun z => (hlim z).const_mul c⟩

/-- Every nonzero scalar multiple of the half-line class is uncountable. -/
theorem not_countable_const_mul_halfLines {c : ℝ} (hc : c ≠ 0) :
    ¬ ((fun g z => c * g z) '' realHalfLineClass).Countable := by
  intro h
  have hinj : Function.Injective (fun (g : ℝ → ℝ) z => c * g z) := by
    intro f g hfg
    funext z
    exact mul_left_cancel₀ hc (congrFun hfg z)
  have hsub : realHalfLineClass ⊆ (fun (g : ℝ → ℝ) z => c * g z) ⁻¹'
      ((fun g z => c * g z) '' realHalfLineClass) := by
    intro f hf
    exact ⟨f, hf, rfl⟩
  exact not_countable_realHalfLineClass ((h.preimage hinj).mono hsub)

/-- **Non-vacuity of Lemma 3.13.13 for uncountable classes**: the scaled half-line
indicators `{(n+1)⁻¹ 1{z ≥ t} : t ∈ ℝ}` satisfy the conclusion for every i.i.d. real
sample. All entropy, measurability, shrinking-variance and Lindeberg hypotheses are
derived. The sample law is arbitrary and may have atoms. -/
theorem tendsto_measure_sup_empProc_scaled_halfLines [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ f ∈
      (fun g z => (1 / ((n : ℝ) + 1)) * g z) '' realHalfLineClass,
      x < |empProc (μ.map (X 0)) f (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ha : ∀ n, 0 < a n := fun n => by dsimp [a]; positivity
  have ha1 : ∀ n, a n ≤ 1 := fun n => by
    dsimp [a]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnorm : ∀ n, eLpNorm (fun _ : ℝ => a n) 2 (μ.map (X 0)) =
      ENNReal.ofReal (a n) := fun n => by
    rw [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top,
      Real.eNorm_eq_ofReal (ha n).le]
    simp
  have hvc : IsVCClass (subgraph '' realHalfLineClass) :=
    (isVCSubgraph_indicatorClass isVCClass_range_Ici_real).mono (by
      rintro _ ⟨t, rfl⟩
      exact ⟨Ici t, ⟨t, rfl⟩, rfl⟩)
  refine tendsto_measure_sup_empProc_of_uniformEntropy_pointwise hX hind hid
    (fun n => isPointwiseMeasurable_const_mul isPointwiseMeasurable_realHalfLineClass (a n))
    (F := fun n _ => a n) (C := 1) (fun _ => measurable_const)
    (fun n _ => (ha n).le) ?_ ?_ ?_ ?_ ?_ hx
  · rintro n _ ⟨g, hg, rfl⟩ z
    rw [abs_mul, abs_of_pos (ha n)]
    exact mul_le_of_le_one_right (ha n).le (realHalfLineClass_le_one g hg z)
  · intro n
    rw [hnorm n]
    exact ENNReal.ofReal_le_ofReal (ha1 n)
  · intro ε hε
    exact tendsto_lindeberg_of_le (G := fun _ => 1) measurable_const (by simp)
      (fun n _ => (ha n).le) (fun n _ => ha1 n) hε
  · intro δs hpos hlim
    have hbase := (tendsto_uniformEntropyIntegral_of_isVCClass hvc
      isPointwiseMeasurable_realHalfLineClass.1 measurable_const
      realHalfLineClass_le_one).comp (tendsto_nhdsWithin_iff.2
        ⟨hlim, Eventually.of_forall hpos⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase
      (fun _ => zero_le) fun n => ?_
    simpa using CubeRoot.uniformEntropyIntegral_image_const_mul_le
      (𝓕 := realHalfLineClass) (F := fun _ => 1) (ha n) (δs n)
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn
    rintro _ ⟨g, hg, rfl⟩
    refine (eLpNorm_mono_real (g := fun _ => a n)
      ((isPointwiseMeasurable_realHalfLineClass.1 g hg).const_mul (a n)).aestronglyMeasurable
      fun z => ?_).trans_lt ?_
    · simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (ha n)]
      exact mul_le_of_le_one_right (ha n).le (realHalfLineClass_le_one g hg z)
    · rw [hnorm n]
      apply (ENNReal.ofReal_lt_ofReal_iff hε).2
      refine lt_of_le_of_lt ?_ hN
      dsimp [a]
      gcongr

end RandomEmpirical
end EmpiricalProcess
