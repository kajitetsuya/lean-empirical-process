/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CoveringUniformEntropy
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableModels
import EmpiricalProcess.Statistics.RandomEmpiricalCompositionSpikes

/-!
# Non-pointwise measurable examples for source covering entropy

The examples discharge the open external covering entropy assumptions of
van der Vaart and Wellner (2023), p. 330, for the positive-radius maximal
inequality (Theorem 2.14.2), the rate step of Theorem 3.13.8 and general
composition (Lemma 3.13.14). Their literal suprema retain the singleton spikes.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open SingletonSpikes
open scoped ENNReal NNReal

private theorem spike_bound : ∀ f ∈ spikes, ∀ z, |f z| ≤ (1 : ℝ) := by
  rintro f ⟨a, rfl⟩ z
  by_cases hz : z = a <;> simp [spike, hz]

/-- The source covering entropy assumption of p. 330 holds at every radius
for the non-pointwise measurable class of singleton indicators used for
Lemma 3.13.14 (p. 575). -/
theorem coveringEntropyIntegral_spikes_ne_top (δ : ℝ) :
    finitelyDiscreteCoveringEntropyIntegral spikes (isPMeasurableClass_spikes uniformLaw).1
      (fun _ => 1) measurable_const δ ≠ ⊤ := by
  have hj : uniformEntropyIntegral spikes (fun _ => 1) (δ / 2) ≠ ⊤ :=
    uniformEntropyIntegral_ne_top_of_tendsto
      (tendsto_uniformEntropyIntegral_of_isVCClass isVCSubgraph_spikes
        (isPMeasurableClass_spikes uniformLaw).1 measurable_const spike_bound) (δ / 2)
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (by norm_num) hj⟩)
    (finitelyDiscreteCoveringEntropyIntegral_le spikes
      (isPMeasurableClass_spikes uniformLaw).1 measurable_const δ)

/-- The source covering entropy assumption of p. 330 holds for the positive-radius
non-pointwise measurable class in the Theorem 2.14.2 (pp. 331–332) example. -/
theorem coveringEntropyIntegral_positiveSpikes_ne_top (δ : ℝ) :
    finitelyDiscreteCoveringEntropyIntegral PositiveSpikes.positiveSpikes
      (PositiveSpikes.isPMeasurableClass_positiveSpikes uniformLaw).1
      (fun _ => 1) measurable_const δ ≠ ⊤ := by
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (by norm_num)
      (PositiveSpikes.uniformEntropyIntegral_positiveSpikes_ne_top (δ / 2))⟩)
    (finitelyDiscreteCoveringEntropyIntegral_le PositiveSpikes.positiveSpikes
      (PositiveSpikes.isPMeasurableClass_positiveSpikes uniformLaw).1 measurable_const δ)

/-- A fully discharged non-pointwise positive-radius source-covering instance of
Theorem 2.14.2 (van der Vaart and Wellner (2023), pp. 330–332). The source entropy
is finite, and every member has population squared L2 norm one eighth. -/
theorem positiveSpikes_lintegral_empProcSup_le {n : ℕ} (hn : 0 < n) :
    let Ψ := 1 + rademacherConst * (2 * finitelyDiscreteCoveringEntropyIntegral
      PositiveSpikes.positiveSpikes
      (PositiveSpikes.isPMeasurableClass_positiveSpikes uniformLaw).1
      (fun _ => 1) measurable_const 1)
    outerLIntegral (Measure.pi fun _ : Fin n => uniformLaw)
      (fun y => empProcSup uniformLaw PositiveSpikes.positiveSpikes y) ≤
        4 * Ψ * (1 + 8 * Ψ / ENNReal.ofReal (Real.sqrt n)) := by
  have hm := PositiveSpikes.isPMeasurableClass_positiveSpikes uniformLaw
  have hb : ∀ f ∈ PositiveSpikes.positiveSpikes, ∀ z, |f z| ≤ (1 : ℝ) := by
    rintro f ⟨a, rfl⟩ z
    have hg : 0 ≤ (Iic (1 / 2 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) z ∧
        (Iic (1 / 2 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) z ≤ 1 := by
      by_cases hz : z ≤ 1 / 2 <;> simp only [indicator_apply, mem_Iic, hz, ite_true,
        ite_false] <;> norm_num
    have hs : 0 ≤ spike a z ∧ spike a z ≤ 1 := by
      by_cases hz : z = a <;> simp [spike, hz]
    change |((Iic (1 / 2 : ℝ)).indicator (fun _ : ℝ => 1) z + spike a z) / 2| ≤ 1
    rw [abs_of_nonneg (div_nonneg (add_nonneg hg.1 hs.1) (by norm_num))]
    linarith [hg.2, hs.2]
  have hvar : ∀ f ∈ PositiveSpikes.positiveSpikes, eLpNorm f 2 uniformLaw ≤ 1 := by
    intro f hf
    calc eLpNorm f 2 uniformLaw ≤ eLpNorm (1 : ℝ → ℝ) 2 uniformLaw :=
        eLpNorm_mono_real (hm.1 f hf).aestronglyMeasurable (fun z => by
          rw [Real.norm_eq_abs]
          exact hb f hf z)
      _ = 1 := RandomEmpirical.eLpNorm_one_two_eq_one uniformLaw
  have h := outerLIntegral_empProcSup_le_of_pMeasurable_coveringEntropy_variance uniformLaw hm
    (PositiveSpikes.isPMeasurableClass_sq_positiveSpikes uniformLaw) measurable_const hb
    (by intro z; simp) (by simp [RandomEmpirical.eLpNorm_one_two_eq_one])
    (by norm_num : (0 : ℝ) < 1)
    (by simpa only [ENNReal.ofReal_one, RandomEmpirical.eLpNorm_one_two_eq_one,
      mul_one] using hvar) hn
  simpa only [ENNReal.ofReal_one, RandomEmpirical.eLpNorm_one_two_eq_one,
    one_pow, one_mul, mul_one] using h

private theorem composed_spikes_eq (c : ℝ) :
    ((fun φ : ℝ → ℝ => φ ∘ (fun x => x + c) - φ ∘ id) '' spikes) =
      range (TranslatedSpikes.translatedSpike c) := by
  ext f
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨spike a, ⟨a, rfl⟩, rfl⟩

/-- A fully discharged non-pointwise measurable instance of Lemma 3.13.14
(van der Vaart and Wellner (2023), p. 575), through its source open-covering
entropy hypothesis on p. 330. Actual composed and squared classes are
P-measurable, and literal exceedance probabilities vanish on the canonical sample. -/
theorem tendsto_measure_sup_empProc_translatedSpikes_of_coveringEntropy
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => canonLaw uniformLaw {ω | ∃ a : ℝ,
      x < |empProc uniformLaw (TranslatedSpikes.translatedSpike ((Real.sqrt (n + 1))⁻¹) a)
        (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) := by
  have hm := (isPMeasurableClass_spikes uniformLaw).1
  have hD : ∀ n : ℕ, IsPMeasurableClass uniformLaw
      ((fun φ : ℝ → ℝ => φ ∘ (fun z => z + (Real.sqrt (n + 1))⁻¹) - φ ∘ id) '' spikes) := by
    intro n
    rw [composed_spikes_eq]
    exact TranslatedSpikes.isPMeasurableClass_translatedSpikes uniformLaw _
  have hSq : ∀ n : ℕ, IsPMeasurableClass uniformLaw ((fun f z => f z ^ 2) ''
      ((fun φ : ℝ → ℝ => φ ∘ (fun z => z + (Real.sqrt (n + 1))⁻¹) - φ ∘ id) '' spikes)) := by
    intro n
    rw [composed_spikes_eq]
    exact TranslatedSpikes.isPMeasurableClass_sq_translatedSpikes uniformLaw _
  have hL2 : Tendsto (fun n : ℕ => ⨆ φ ∈ spikes,
      eLpNorm (φ ∘ (fun z => z + (Real.sqrt (n + 1))⁻¹) - φ ∘ id) 2 uniformLaw)
        atTop (𝓝 0) := by
    have he : ∀ n : ℕ, (⨆ φ ∈ spikes,
        eLpNorm (φ ∘ (fun z => z + (Real.sqrt (n + 1))⁻¹) - φ ∘ id) 2 uniformLaw) = 0 := by
      intro n
      refine le_antisymm (iSup₂_le fun f hf => ?_) bot_le
      obtain ⟨a, rfl⟩ := hf
      exact (TranslatedSpikes.eLpNorm_translatedSpike_eq_zero uniformLaw _ a).le
    simpa only [he] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  have h := tendsto_measure_sup_empProc_comp_of_pMeasurable_coveringEntropy uniformLaw
    (canonLaw uniformLaw) measurable_canonSample (iIndepFun_canonSample uniformLaw)
    (map_canonSample uniformLaw) hm measurable_const (fun _ => zero_le_one) spike_bound
    (coveringEntropyIntegral_spikes_ne_top 1)
    measurable_id (fun _ => measurable_id.add_const _) hD hSq
    (by simp [RandomEmpirical.eLpNorm_one_two_eq_one]) (C := 1)
    (by intro n; change eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 uniformLaw ≤ ENNReal.ofReal 1
        rw [RandomEmpirical.eLpNorm_one_two_eq_one, ENNReal.ofReal_one])
    (fun ε hε => RandomEmpirical.tendsto_lindeberg_of_le (G := fun _ => (1 : ℝ))
      measurable_const (by simp) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hε) hL2 hx
  convert h using 1
  funext n
  congr 1
  ext ω
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨spike a, ⟨a, rfl⟩, ha⟩
  · rintro ⟨φ, ⟨a, rfl⟩, ha⟩
    exact ⟨a, ha⟩

/-- A positive radius for the source-entropy rate example of Theorem 3.13.8
(van der Vaart and Wellner (2023), p. 572): its square is one over sqrt(n+1). -/
noncomputable def spikeCoveringRadius (n : ℕ) : ℝ :=
  Real.sqrt ((Real.sqrt (n + 1))⁻¹)

private theorem spikeRadius_pos (n : ℕ) : 0 < spikeCoveringRadius n := by
  apply Real.sqrt_pos.2
  apply inv_pos.2
  exact Real.sqrt_pos.2 (by positivity)

private theorem spikeRadius_tendsto : Tendsto spikeCoveringRadius atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (Real.sqrt (n + 1))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop 1
      tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have hc := (Real.continuous_sqrt.tendsto 0).comp h
  simp only [Real.sqrt_zero] at hc
  exact hc.congr' (Eventually.of_forall fun n => by
    simp only [spikeCoveringRadius, Function.comp_apply, Real.sqrt_inv])

private theorem spikeRadius_balance {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ 2 * Real.sqrt n * spikeCoveringRadius n ^ 2 := by
  have h0 : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by positivity)
  have hs : Real.sqrt (n + 1) ≤ 2 * Real.sqrt n := by
    have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)
    have h2 := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have h3 := Real.sqrt_nonneg (n + 1 : ℝ)
    have h4 := Real.sqrt_nonneg (n : ℝ)
    have h5 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [h1, h2, h3, h4, h5]
  rw [spikeCoveringRadius, Real.sq_sqrt (inv_nonneg.2 h0.le), ← div_eq_mul_inv,
    le_div_iff₀ h0]
  simpa only [one_mul] using hs

/-- A fully discharged non-pointwise measurable source-entropy rate instance
of the maximal-inequality step underlying Theorem 3.13.8 (van der Vaart and
Wellner (2023), p. 572). Open external covering entropy tends to zero and
satisfies the radius balance. Closed localizations and their squares are
explicitly P-measurable. Literal centered spike exceedances vanish on the
actual canonical iid uniform sample; no essential supremum is substituted. -/
theorem tendsto_measure_sup_empProc_spikes_of_coveringEntropy_rate
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => canonLaw uniformLaw {ω | ∃ f ∈ spikes,
      x < |empProc uniformLaw f (fun i : Fin n => canonSample i ω)|})
      atTop (𝓝 0) := by
  have hm := (isPMeasurableClass_spikes uniformLaw).1
  have hlocal : ∀ δ : ℝ, {f | f ∈ spikes ∧ eLpNorm f 2 uniformLaw ≤ ENNReal.ofReal δ} =
      spikes := by
    intro δ
    ext f
    constructor
    · exact fun hf => hf.1
    · intro hf
      refine ⟨hf, ?_⟩
      obtain ⟨a, rfl⟩ := hf
      rw [eLpNorm_spike_eq_zero]
      exact bot_le
  have hJ0 : Tendsto (fun n : ℕ => finitelyDiscreteCoveringEntropyIntegral spikes hm
      (fun _ => 1) measurable_const (spikeCoveringRadius n)) atTop (𝓝 0) :=
    (tendsto_finitelyDiscreteCoveringEntropyIntegral_zero spikes hm measurable_const
      (coveringEntropyIntegral_spikes_ne_top 1)).comp
      (tendsto_nhdsWithin_iff.2 ⟨spikeRadius_tendsto, Eventually.of_forall spikeRadius_pos⟩)
  have hJC : ∀ᶠ n in atTop, finitelyDiscreteCoveringEntropyIntegral spikes hm
      (fun _ => 1) measurable_const (spikeCoveringRadius n) ≤
        ENNReal.ofReal (2 * Real.sqrt n * spikeCoveringRadius n ^ 2) := by
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 hJ0) 1 one_pos, eventually_ge_atTop 1]
      with n hJ hn
    exact hJ.trans (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (spikeRadius_balance hn))
  have hprod := tendsto_measure_exists_empProc_gt_of_pMeasurable_coveringEntropy_rate
    uniformLaw (D := fun _ => spikes)
    (by intro n δ hδ; rw [hlocal]; exact isPMeasurableClass_spikes uniformLaw)
    (by intro n δ hδ; rw [hlocal, sqImage_spikes]
        exact isPMeasurableClass_spikes uniformLaw)
    (fun n f hf => ⟨hm f hf, spike_bound f hf⟩) spikeRadius_pos hJ0 hJC hx
    (by norm_num : (0 : ℝ) < 1)
  have he : ∀ n : ℕ, {y : Fin n → ℝ | ∃ f ∈ spikes,
      eLpNorm f 2 uniformLaw < ENNReal.ofReal (spikeCoveringRadius n) ∧
        x < |empProc uniformLaw f y|} =
      {y : Fin n → ℝ | ∃ f ∈ spikes, x < |empProc uniformLaw f y|} := by
    intro n
    ext y
    constructor
    · rintro ⟨f, hf, _, hfx⟩
      exact ⟨f, hf, hfx⟩
    · rintro ⟨f, hf, hfx⟩
      refine ⟨f, hf, ?_, hfx⟩
      obtain ⟨a, rfl⟩ := hf
      rw [eLpNorm_spike_eq_zero]
      exact ENNReal.ofReal_pos.2 (spikeRadius_pos n)
  simp only [one_mul, he] at hprod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
    (fun _ => bot_le) fun n => ?_
  have ht := measure_sample_preimage_le (canonLaw uniformLaw) canonSample
    measurable_canonSample (iIndepFun_canonSample uniformLaw)
    (identDistrib_canonSample uniformLaw) n
    {y | ∃ f ∈ spikes, x < |empProc uniformLaw f y|}
  rw [map_canonSample uniformLaw 0] at ht
  exact ht

end EmpiricalProcess
