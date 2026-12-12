/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableLocal

/-!
# P-measurable uniform entropy for estimated functions

Localized P-measurability and ambient squared-class P-measurability supply the modulus at
zero. This propagates the shrinking-class argument to Theorem 3.13.5 (van der Vaart and
Wellner (2023), pp. 570–571) under explicit control of the actual differences. Entropy
control of the original uncentered class alone does not guarantee that controller condition.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set RandomEmpirical
open scoped ENNReal NNReal

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]

/-- The maximal-inequality step of Theorem 3.13.5 (pp. 570–571) with its distinct auxiliary
classes: each localized class is P-measurable and the original ambient squared class is
P-measurable. The auxiliary classes are closed L₂ balls; strict modulus events are bounded
by their closed-ball majorizers. No measurability of a localized squared subclass is inferred. -/
theorem asympL2NullModulus_of_pMeasurable_uniformEntropy
    (P : Measure 𝒳) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {G : ℕ → Set (𝒳 → ℝ)} {F : ℕ → 𝒳 → ℝ}
    (hLocal : ∀ n δ, 0 < δ → IsPMeasurableClass P
      {g ∈ G n | eLpNorm g 2 P ≤ ENNReal.ofReal δ})
    (hm : ∀ n, ∀ f ∈ G n, Measurable f)
    (hSq : ∀ n, IsPMeasurableClass P ((fun f z => f z ^ 2) '' G n))
    (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n z, 0 ≤ F n z)
    (hGF : ∀ n, ∀ f ∈ G n, ∀ z, |f z| ≤ F n z) {C : ℝ}
    (hF2 : ∀ n, eLpNorm (F n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < F n z}.indicator (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂P)
        atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (G n) (F n) (δ n)) atTop (𝓝 0)) :
    AsympL2NullModulus μ X P G := by
  intro x hx η hη
  let Q (n : ℕ) (δ : ℝ) := μ {ω | ∃ g ∈ G n, eLpNorm g 2 P ≤ ENNReal.ofReal δ ∧
    x < |empProc P g (fun i : Fin n => X i ω)|} ≤ η
  have hseq : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ᶠ n in atTop, Q n (δ n) := by
    intro δ hδ hlim
    let D (n : ℕ) := {g ∈ G n | eLpNorm g 2 P ≤ ENNReal.ofReal (δ n)}
    have hδR : Tendsto (fun n => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim
    have hB : Tendsto (fun n => ⨆ g ∈ D n, eLpNorm g 2 P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδR
        (fun _ => zero_le) (fun n => iSup₂_le fun g hg => hg.2)
    have h := tendsto_measure_sup_empProc_of_pMeasurable_uniformEntropy P μ hX hind hlaw
      (D := D) (G := G) (F := F) (fun n g hg => hg.1)
      (fun n => hLocal n (δ n) (hδ n)) hm hSq hFm hF0 hGF hF2 hLind hJ hB hx
    simpa only [Q, D, mem_sep_iff, and_assoc] using ENNReal.tendsto_nhds_zero.1 h η hη
  obtain ⟨δ, hδ, hev⟩ := exists_pos_eventually_of_forall_tendsto_zero (Q := Q) hseq
  refine ⟨δ, hδ, hev.mono fun n hn => ?_⟩
  refine (measure_mono fun ω hω => ?_).trans hn
  obtain ⟨g, hg, hgn, hgx⟩ := hω
  exact ⟨g, hg, hgn.le, hgx⟩

/-- A corrected P-measurable uniform-entropy form of Theorem 3.13.5 (pp. 570–571): an
ambient controller contains the actual base-subtracted functions, and its localized classes
and squared class have the explicitly stated P-measurability. The estimator may be arbitrary
and data dependent. The envelope and entropy conventions are those of the shrinking theorem. -/
theorem tendsto_measure_sup_empProc_sub_of_pMeasurable_uniformEntropy
    (P : Measure 𝒳) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {T H : Type*} {f : T → H → 𝒳 → ℝ}
    {Hn : ℕ → Set H} {η₀ : H} {G : ℕ → Set (𝒳 → ℝ)} {F : ℕ → 𝒳 → ℝ}
    (hmem : ∀ n θ η, η ∈ Hn n → f θ η - f θ η₀ ∈ G n)
    (hLocal : ∀ n δ, 0 < δ → IsPMeasurableClass P
      {g ∈ G n | eLpNorm g 2 P ≤ ENNReal.ofReal δ})
    (hm : ∀ n, ∀ g ∈ G n, Measurable g)
    (hSq : ∀ n, IsPMeasurableClass P ((fun g z => g z ^ 2) '' G n))
    (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n z, 0 ≤ F n z)
    (hGF : ∀ n, ∀ g ∈ G n, ∀ z, |g z| ≤ F n z) {C : ℝ}
    (hF2 : ∀ n, eLpNorm (F n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < F n z}.indicator (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂P)
        atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (G n) (F n) (δ n)) atTop (𝓝 0))
    {ηh : ℕ → Ω → H} (hH : Tendsto (fun n => μ {ω | ηh n ω ∉ Hn n}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ∃ θ,
      ENNReal.ofReal ε ≤ eLpNorm (f θ (ηh n ω) - f θ η₀) 2 P}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ, x < |empProc P (f θ (ηh n ω) - f θ η₀)
      (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have hmod := asympL2NullModulus_of_pMeasurable_uniformEntropy P μ hX hind hlaw hLocal hm hSq
    hFm hF0 hGF hF2 hLind hJ
  have hmod' : AsympL2NullModulus μ X P (fun n => paramDiffSet f (Hn n) η₀) := by
    intro y hy ε hε
    obtain ⟨δ, hδ, hev⟩ := hmod y hy ε hε
    refine ⟨δ, hδ, hev.mono fun n hn => ?_⟩
    refine (measure_mono fun ω hω => ?_).trans hn
    obtain ⟨g, ⟨θ, η, hη, he⟩, hg, hgy⟩ := hω
    exact ⟨g, by rw [he]; exact hmem n θ η hη, hg, hgy⟩
  exact tendsto_measure_sup_empProc_sub_of_modulus hmod' hH hcons hx

end EmpiricalProcess
