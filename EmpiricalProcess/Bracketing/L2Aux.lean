/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.L2Defs
import EmpiricalProcess.Bracketing.EntropySums
import EmpiricalProcess.Outer.Basic

/-!
# Consequences of a finite `L₂(P)` bracketing integral

Facts used in the proof of the bracketing central limit theorem (van der Vaart and Wellner
2023, Theorem 2.5.6, p. 194):

* a finite bracketing integral `J_[](1, 𝓕, L₂(P)) < ∞` makes every bracketing number finite
  (`bracketingNumber_ne_top_of_bracketingIntegral_ne_top`, in `Bracketing.EntropySums`);
* a finite bracketing number yields a square-integrable envelope ("the existence of such an
  envelope is implicit in the assumption", p. 194) and total boundedness of `𝓕` in `L₂(P)`;
* `J_[](δ, 𝓕, L₂(P)) → 0` as `δ ↓ 0`;
* Markov's inequality for outer probabilities, `P*(T > c) ≤ E*T / c`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

section Generic

variable {𝒳 : Type*} {β : Type*} [Preorder β] {adm : (𝒳 → β) → (𝒳 → β) → Prop}
  {size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞}

/-- `J_[](δ, 𝓕) → 0` as `δ ↓ 0` when `J_[](δ₀, 𝓕) < ∞` for some `δ₀ > 0`. -/
theorem tendsto_bracketingIntegral_zero {F : Set (𝒳 → β)} {δ₀ : ℝ}
    (hJ : bracketingIntegral adm size δ₀ F ≠ ⊤) (hδ₀ : 0 < δ₀) :
    Tendsto (fun δ => bracketingIntegral adm size δ F) (𝓝[>] 0) (𝓝 0) := by
  set φ := fun t : ℝ => entropyIntegrand (bracketingNumber adm size (ENNReal.ofReal t) F)
  set g := (Ioc 0 δ₀).indicator φ
  have hg : ∫⁻ t, g t ≠ ⊤ := by
    rwa [lintegral_indicator measurableSet_Ioc]
  have hs : Tendsto (fun δ : ℝ => volume (Ioc (0 : ℝ) δ)) (𝓝[>] 0) (𝓝 0) := by
    simp only [Real.volume_Ioc, sub_zero]
    have : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    simpa using this
  have hlim := tendsto_setLIntegral_zero hg hs
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  rw [bracketingIntegral]
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  exact indicator_of_mem (show t ∈ Ioc 0 δ₀ from ⟨ht.1, ht.2.trans hδ.2.le⟩) φ

end Generic

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-- **The envelope** (p. 194): a finite `L₂(P)` bracket cover yields a measurable,
nonnegative, square-integrable envelope. -/
theorem exists_envelope_of_l2BracketingNumber_ne_top {F : Set (𝒳 → ℝ)} {ε : ℝ≥0∞}
    (h : l2BracketingNumber P ε F ≠ ⊤) :
    ∃ G : 𝒳 → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧ MemLp G 2 P ∧ ∀ f ∈ F, ∀ z, |f z| ≤ G z := by
  obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top h
  refine ⟨fun z => ∑ i, (|(b i).1 z| + |(b i).2 z|), ?_, fun z => ?_, ?_, ?_⟩
  · exact Finset.measurable_sum _ fun i _ =>
      (continuous_abs.measurable.comp (hb.1 i).1.1).add
        (continuous_abs.measurable.comp (hb.1 i).1.2.1)
  · exact Finset.sum_nonneg fun i _ => by positivity
  · exact memLp_finsetSum _ fun i _ => ((hb.1 i).1.2.2.1.abs).add ((hb.1 i).1.2.2.2.abs)
  · intro f hf z
    obtain ⟨i, hl, hu⟩ := hb.2 f hf
    have h1 : |f z| ≤ |(b i).1 z| + |(b i).2 z| := by
      have := hl z; have := hu z
      rcases le_total 0 (f z) with h0 | h0
      · rw [abs_of_nonneg h0]; linarith [le_abs_self ((b i).2 z), abs_nonneg ((b i).1 z)]
      · rw [abs_of_nonpos h0]; linarith [neg_abs_le ((b i).1 z), abs_nonneg ((b i).2 z)]
    refine h1.trans ?_
    exact Finset.single_le_sum (f := fun i => |(b i).1 z| + |(b i).2 z|)
      (fun j _ => by positivity) (Finset.mem_univ i)

/-- **Total boundedness**: a finite `L₂(P)` bracketing number at `ε` gives a finite `ε`-net of
`𝓕` in `L₂(P)` consisting of members of `𝓕`. -/
theorem exists_finite_net_of_l2BracketingNumber_ne_top {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f) {ε : ℝ≥0∞} (h : l2BracketingNumber P ε F ≠ ⊤) :
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ F ∧ ∀ f ∈ F, ∃ g ∈ S, eLpNorm (f - g) 2 P < ε := by
  classical
  obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top h
  rcases F.eq_empty_or_nonempty with hF | ⟨f₀, hf₀⟩
  · exact ⟨∅, by simp, by simp [hF]⟩
  let rep : Fin (l2BracketingNumber P ε F).toNat → 𝒳 → ℝ := fun i =>
    if hi : ∃ f ∈ F, (b i).1 ≤ f ∧ f ≤ (b i).2 then hi.choose else f₀
  have hrep : ∀ i, rep i ∈ F := by
    intro i
    simp only [rep]
    split_ifs with hi
    · exact hi.choose_spec.1
    · exact hf₀
  refine ⟨Finset.univ.image rep, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
    exact hrep i
  · intro f hf
    obtain ⟨i, hl, hu⟩ := hb.2 f hf
    have hi : ∃ f ∈ F, (b i).1 ≤ f ∧ f ≤ (b i).2 := ⟨f, hf, hl, hu⟩
    have hgi : rep i = hi.choose := by simp only [rep, dite_eq_left hi]
    obtain ⟨-, hgl, hgu⟩ := hi.choose_spec
    refine ⟨rep i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    refine lt_of_le_of_lt (eLpNorm_mono_real
      ((hFm f hf).sub (hFm _ (hrep i))).aestronglyMeasurable fun z => ?_) (hb.1 i).2.2
    rw [hgi, Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply]
    have := hl z; have := hu z; have := hgl z; have := hgu z
    rw [abs_le]; constructor <;> linarith

/-- **Markov's inequality for outer probabilities**: `P*(T > c) ≤ E*T / c`. -/
theorem measure_lt_le_outerLIntegral_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (T : Ω → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) :
    μ {ω | c < T ω} ≤ outerLIntegral μ T / c := by
  rw [outerLIntegral_eq_lintegral_measurableCover]
  calc μ {ω | c < T ω} ≤ μ {ω | c ≤ measurableCover μ T ω} :=
        measure_mono fun ω (hω : c < T ω) =>
          show c ≤ measurableCover μ T ω from hω.le.trans (le_measurableCover μ T ω)
    _ ≤ (∫⁻ ω, measurableCover μ T ω ∂μ) / c :=
        meas_ge_le_lintegral_div (measurable_measurableCover μ T).aemeasurable hc hc'

/-- **The truncation tail** (proof of Theorem 2.5.8, p. 196; cf. Problem 2.5.6, p. 198): for a
square-integrable `G ≥ 0` and `a > 0`, `√n P(G 1{G > a√n}) → 0`. -/
theorem tendsto_sqrt_mul_lintegral_tail [IsFiniteMeasure P] {G : 𝒳 → ℝ} (hGm : Measurable G)
    (hG2 : MemLp G 2 P) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n) *
      ∫⁻ z, {z | a * Real.sqrt n < G z}.indicator (fun z => ENNReal.ofReal (G z)) z ∂P)
      atTop (𝓝 0) := by
  set B : 𝒳 → ℝ≥0∞ := fun z => ENNReal.ofReal (G z ^ 2 / a)
  have hBm : Measurable B := ENNReal.measurable_ofReal.comp ((hGm.pow_const 2).div_const a)
  have hBi : ∫⁻ z, B z ∂P ≠ ⊤ :=
    ((hG2.integrable_sq).div_const a).lintegral_lt_top.ne
  set u : ℕ → 𝒳 → ℝ≥0∞ := fun n => {z | a * Real.sqrt n < G z}.indicator B
  have hset : ∀ n : ℕ, MeasurableSet {z | a * Real.sqrt n < G z} := fun n =>
    measurableSet_lt measurable_const hGm
  have hu : Tendsto (fun n => ∫⁻ z, u n z ∂P) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _, (0 : ℝ≥0∞) ∂P := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence B (fun n => hBm.indicator (hset n))
      (fun n => Eventually.of_forall fun z => indicator_le_self _ _ z) hBi
      (Eventually.of_forall fun z => ?_)
    have hs : Tendsto (fun n : ℕ => a * Real.sqrt n) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs.eventually_ge_atTop (G z)] with n hn
    exact (indicator_of_notMem (show z ∉ {z | a * Real.sqrt n < G z} from not_lt.2 hn) B).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le)
    fun n => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  by_cases hz : a * Real.sqrt n < G z
  · simp only [u, indicator_of_mem (show z ∈ {z | a * Real.sqrt n < G z} from hz), B]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ ha]
    have hG0 : 0 < G z := lt_of_le_of_lt (by positivity) hz
    nlinarith [mul_le_mul_of_nonneg_left hz.le hG0.le]
  · simp [u, indicator_of_notMem (show z ∉ {z | a * Real.sqrt n < G z} from hz)]

end EmpiricalProcess
