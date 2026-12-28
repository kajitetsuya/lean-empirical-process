/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalObservableCompositionDirections

/-!
# Almost-everywhere measurable envelope compositions

van der Vaart and Wellner (2023), Theorem 3.13.9(i), p. 572 and Lemma 3.13.14,
p. 575. The composed envelopes `env ∘ g n` need only be almost everywhere
measurable under `P`. All raw maps are replaced by a constant on one measurable
`P`-null set that contains every exceptional point; the iid sample avoids that
set almost surely, so the original centered events keep their probabilities.
The scalar criteria `φ ∘ g n` stay literally measurable, as in the standing
convention of pp. 569-570.
-/

namespace EmpiricalProcess.ObservableComposition

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open RandomEmpirical
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Changing a function on a `P`-null set does not change the empirical process
at a sample that avoids the change. -/
theorem empProc_congr_of_ae_of_sample {P : Measure 𝒳} {f f' : 𝒳 → ℝ}
    (hae : f' =ᵐ[P] f) {n : ℕ} (y : Fin n → 𝒳) (hy : ∀ i, f' (y i) = f (y i)) :
    empProc P f' y = empProc P f y := by
  simp only [empProc, hy, integral_congr_ae hae]

/-- An iid sample with law `P` almost surely avoids a measurable `P`-null set. -/
theorem ae_forall_sample_notMem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Measure 𝒳} {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, μ.map (X i) = P) {M : Set 𝒳} (hM : MeasurableSet M) (hM0 : P M = 0) :
    ∀ᵐ ω ∂μ, ∀ i, X i ω ∉ M := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  simp only [not_not]
  have h := Measure.map_apply (μ := μ) (hX i) hM
  rw [hlaw i] at h
  exact h.symm.trans hM0

/-- Under the product law a finite sample almost surely avoids a `P`-null set (a private copy
of the lemma in `Donsker/GlivenkoCantelliEntropyNecessity`, which is not imported here). -/
private theorem ae_pi_forall_notMem' {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}
    {M : Set 𝒳} (hM0 : P M = 0) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P), ∀ i, x i ∉ M := by
  rw [ae_all_iff]
  intro i
  have hP : ∀ᵐ z ∂P, z ∉ M := measure_eq_zero_iff_ae_notMem.1 hM0
  exact (measurePreserving_eval (μ := fun _ : Fin n => P) i).quasiMeasurePreserving.ae hP
/-- P-measurability of an indexed class transfers to measurable modifications
that agree with it off a `P`-null set. -/
theorem isPMeasurableClass_image_congr {ι : Type*} {P : Measure 𝒳}
    [IsProbabilityMeasure P] {Φ : Set ι} {F F' : ι → 𝒳 → ℝ} {M : Set 𝒳}
    (hM0 : P M = 0) (hF'm : ∀ φ ∈ Φ, Measurable (F' φ))
    (hFF' : ∀ φ ∈ Φ, ∀ z, z ∉ M → F' φ z = F φ z)
    (h : IsPMeasurableClass P (F '' Φ)) : IsPMeasurableClass P (F' '' Φ) := by
  refine ⟨?_, fun n e => ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    exact hF'm φ hφ
  · refine (h.2 n e).congr ?_
    filter_upwards [ae_pi_forall_notMem' (n := n) hM0] with x hx
    have hsum : ∀ φ ∈ Φ, (∑ i, e i * F φ (x i)) = ∑ i, e i * F' φ (x i) :=
      fun φ hφ => Finset.sum_congr rfl fun i _ => by rw [hFF' φ hφ (x i) (hx i)]
    simp only [iSup_image]
    exact iSup_congr fun φ => iSup_congr fun hφ => by rw [hsum φ hφ]

/-- Condition (i) of the fixed-path composition result with composed envelopes
that are only almost everywhere measurable under `P`. The scalar criteria, the
difference and square classes, the entropy, Lindeberg and REAL risk inputs are
those of the literal-measurability form; the conclusion is the same ORIGINAL
absolute centered outer event on the SAME iid observations.
van der Vaart and Wellner (2023), Theorem 3.13.9(i), p. 572 and Lemma 3.13.14,
p. 575, with the scalar measurability and Lindeberg convention of pp. 569-570. -/
theorem tendsto_measure_sup_empProc_comp_of_risk_ae
    {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {Φ : Set (𝒴 → ℝ)}
    (hΦm : ∀ φ ∈ Φ, Measurable φ) {env : 𝒴 → ℝ} (henv : Measurable env)
    (henv0 : ∀ u, 0 ≤ env u) (hΦenv : ∀ φ ∈ Φ, ∀ u, |φ u| ≤ env u)
    (hJ : finitelyDiscreteCoveringEntropyIntegral Φ hΦm env henv 1 ≠ ⊤)
    {g₀ : 𝒳 → 𝒴} {g : ℕ → 𝒳 → 𝒴}
    (hg₀ : ∀ φ ∈ Φ, Measurable (φ ∘ g₀))
    (hg : ∀ n, ∀ φ ∈ Φ, Measurable (φ ∘ g n))
    (he₀ : AEMeasurable (env ∘ g₀) P) (he : ∀ n, AEMeasurable (env ∘ g n) P)
    (hD : ∀ n, IsPMeasurableClass P ((fun φ => φ ∘ g n - φ ∘ g₀) '' Φ))
    (hSq : ∀ n, IsPMeasurableClass P
      ((fun f z => f z ^ 2) '' ((fun φ => φ ∘ g n - φ ∘ g₀) '' Φ)))
    (h₀2 : eLpNorm (env ∘ g₀) 2 P ≠ ⊤)
    (hg2 : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      eLpNorm (env ∘ g n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < env (g n z)}.indicator
        (fun z => ENNReal.ofReal (env (g n z) ^ 2)) z ∂P) atTop (𝓝 0))
    (hRisk : Tendsto (fun n ↦ ⨆ φ : Φ,
      ∫ z, (φ.1 (g n z) - φ.1 (g₀ z)) ^ 2 ∂P) atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ φ ∈ Φ,
      x < |empProc P (φ ∘ g n - φ ∘ g₀) (fun i : Fin n => X i ω)|})
      atTop (𝓝 0) := by
  classical
  let N : Set 𝒳 := {z | env (g₀ z) ≠ he₀.mk _ z} ∪ ⋃ n, {z | env (g n z) ≠ (he n).mk _ z}
  have hN : P N = 0 := by
    refine measure_union_null ?_ (measure_iUnion_null fun n => ?_)
    · exact ae_iff.1 he₀.ae_eq_mk
    · exact ae_iff.1 (he n).ae_eq_mk
  let M : Set 𝒳 := toMeasurable P N
  have hMm : MeasurableSet M := measurableSet_toMeasurable P N
  have hM0 : P M = 0 := by rw [measure_toMeasurable]; exact hN
  have hNM : N ⊆ M := subset_toMeasurable P N
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure P
  let r : (𝒳 → 𝒴) → 𝒳 → 𝒴 := fun h => M.piecewise (fun _ => g₀ z₀) h
  have hr_out : ∀ h z, z ∉ M → r h z = h z := fun h z hz => by
    simp [r, hz]
  have hR : ∀ᵐ z ∂P, ∀ h : 𝒳 → 𝒴, r h z = h z :=
    (measure_eq_zero_iff_ae_notMem.1 hM0).mono fun z hz h => hr_out h z hz
  have hrm : ∀ (h : 𝒳 → 𝒴) (f : 𝒴 → ℝ), Measurable (f ∘ h) → Measurable (f ∘ r h) := by
    intro h f hf
    have heq : f ∘ r h = M.piecewise (fun _ => f (g₀ z₀)) (f ∘ h) := by
      funext z
      by_cases hz : z ∈ M <;> simp [r, hz]
    rw [heq]
    exact Measurable.piecewise hMm measurable_const hf
  have hrenv : ∀ (h : 𝒳 → 𝒴) (k : 𝒳 → ℝ), Measurable k →
      (∀ z, z ∉ M → env (h z) = k z) → Measurable (env ∘ r h) := by
    intro h k hk hhk
    have heq : env ∘ r h = M.piecewise (fun _ => env (g₀ z₀)) k := by
      funext z
      by_cases hz : z ∈ M
      · simp [r, Set.piecewise, hz]
      · simp [r, Set.piecewise, hz, hhk z hz]
    rw [heq]
    exact Measurable.piecewise hMm measurable_const hk
  have hem0 : Measurable (env ∘ r g₀) := by
    refine hrenv g₀ _ he₀.measurable_mk fun z hz => ?_
    by_contra hne
    exact hz (hNM (Or.inl hne))
  have hem : ∀ n, Measurable (env ∘ r (g n)) := by
    intro n
    refine hrenv (g n) _ (he n).measurable_mk fun z hz => ?_
    by_contra hne
    exact hz (hNM (Or.inr (mem_iUnion.2 ⟨n, hne⟩)))
  have hg₀' : ∀ φ ∈ Φ, Measurable (φ ∘ r g₀) := fun φ hφ => hrm _ _ (hg₀ φ hφ)
  have hg' : ∀ n, ∀ φ ∈ Φ, Measurable (φ ∘ r (g n)) :=
    fun n φ hφ => hrm _ _ (hg n φ hφ)
  have hD' : ∀ n, IsPMeasurableClass P
      ((fun φ => φ ∘ r (g n) - φ ∘ r g₀) '' Φ) := by
    intro n
    refine isPMeasurableClass_image_congr hM0
      (fun φ hφ => (hg' n φ hφ).sub (hg₀' φ hφ)) (fun φ _ z hz => ?_) (hD n)
    simp only [Pi.sub_apply, Function.comp_apply, hr_out _ z hz]
  have hSq' : ∀ n, IsPMeasurableClass P
      ((fun f z => f z ^ 2) '' ((fun φ => φ ∘ r (g n) - φ ∘ r g₀) '' Φ)) := by
    intro n
    have h := hSq n
    rw [image_image] at h ⊢
    refine isPMeasurableClass_image_congr hM0
      (fun φ hφ => ((hg' n φ hφ).sub (hg₀' φ hφ)).pow_const 2) (fun φ _ z hz => ?_) h
    simp only [Pi.sub_apply, Function.comp_apply, hr_out _ z hz]
  have hcomp : ∀ (h : 𝒳 → 𝒴) (f : 𝒴 → ℝ), f ∘ r h =ᵐ[P] f ∘ h :=
    fun h f => hR.mono fun z hz => by simp only [Function.comp_apply, hz]
  have h₀2' : eLpNorm (env ∘ r g₀) 2 P ≠ ⊤ := by
    rw [eLpNorm_congr_ae (hcomp g₀ env)]
    exact h₀2
  have hg2' : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      eLpNorm (env ∘ r (g n)) 2 P ≤ ENNReal.ofReal C := by
    obtain ⟨C, hC⟩ := hg2
    exact ⟨C, hC.mono fun n hn => by rw [eLpNorm_congr_ae (hcomp (g n) env)]; exact hn⟩
  have hLind' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < env (r (g n) z)}.indicator
        (fun z => ENNReal.ofReal (env (r (g n) z) ^ 2)) z ∂P) atTop (𝓝 0) := by
    intro ε hε
    refine (hLind ε hε).congr' (Eventually.of_forall fun n => lintegral_congr_ae ?_)
    filter_upwards [hR] with z hz
    simp only [Set.indicator, Set.mem_ofPred_eq, hz]
  have hRisk' : Tendsto (fun n ↦ ⨆ φ : Φ,
      ∫ z, (φ.1 (r (g n) z) - φ.1 (r g₀ z)) ^ 2 ∂P) atTop (𝓝 0) := by
    refine hRisk.congr' (Eventually.of_forall fun n => iSup_congr fun φ => ?_)
    refine integral_congr_ae ?_
    filter_upwards [hR] with z hz
    simp only [hz]
  have h := tendsto_measure_sup_empProc_comp_of_risk P μ hX hind hlaw hΦm henv henv0 hΦenv
    hJ (g₀ := r g₀) (g := fun n => r (g n)) hg₀' hg' hem0 hem hD' hSq' h₀2' hg2'
    hLind' hRisk' hx
  have hXM := ae_forall_sample_notMem hX hlaw hMm hM0
  refine h.congr' (Eventually.of_forall fun n => measure_congr ?_)
  filter_upwards [hXM] with ω hω
  have hEq : ∀ φ ∈ Φ, empProc P (φ ∘ r (g n) - φ ∘ r g₀) (fun i : Fin n => X i ω) =
      empProc P (φ ∘ g n - φ ∘ g₀) (fun i : Fin n => X i ω) := fun φ _ =>
    empProc_congr_of_ae_of_sample
      (hR.mono fun z hz => by simp only [Pi.sub_apply, Function.comp_apply, hz]) _
      fun i => by simp only [Pi.sub_apply, Function.comp_apply, hr_out _ _ (hω i)]
  exact exists_congr fun φ => and_congr_right fun hφ => by rw [hEq φ hφ]

/-- Every fixed direction of a source path family gives condition (i) when the
composed envelopes along the path are only almost everywhere measurable under
`P`. The other inputs are those of the literal-measurability form: the printed
compound Lindeberg condition, REAL squared-risk nullity per direction, and the
difference and square-class P-measurability as explicit source qualifications.
The limit is pointwise in the direction; no uniformity over the direction set is
claimed. van der Vaart and Wellner (2023), Theorem 3.13.9(i), p. 572,
Lemma 3.13.14, p. 575, and the Lindeberg convention of p. 570. -/
theorem tendsto_measure_sup_empProc_comp_perturbedPath_forall_ae
    {V Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [MeasurableSpace Ω]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {Φ : Set (V → ℝ)}
    (hΦm : ∀ φ ∈ Φ, Measurable φ) {env : V → ℝ} (henv : Measurable env)
    (henv0 : ∀ u, 0 ≤ env u) (hΦenv : ∀ φ ∈ Φ, ∀ u, |φ u| ≤ env u)
    (hJ : finitelyDiscreteCoveringEntropyIntegral Φ hΦm env henv 1 ≠ ⊤) (eta0 : 𝒳 → V)
    (H0 : Set (𝒳 → V))
    (heta0 : ∀ φ ∈ Φ, Measurable (φ ∘ eta0)) (he₀ : AEMeasurable (env ∘ eta0) P)
    (h₀2 : ∫⁻ z, ENNReal.ofReal (env (eta0 z) ^ 2) ∂P ≠ ⊤)
    (hg : ∀ h0 ∈ H0, ∀ n, ∀ φ ∈ Φ, Measurable (φ ∘ perturbedPath eta0 h0 n))
    (he : ∀ h0 ∈ H0, ∀ n, AEMeasurable (env ∘ perturbedPath eta0 h0 n) P)
    (hD : ∀ h0 ∈ H0, ∀ n, IsPMeasurableClass P
      ((fun φ => φ ∘ perturbedPath eta0 h0 n - φ ∘ eta0) '' Φ))
    (hSq : ∀ h0 ∈ H0, ∀ n, IsPMeasurableClass P
      ((fun f z => f z ^ 2) '' ((fun φ => φ ∘ perturbedPath eta0 h0 n - φ ∘ eta0) '' Φ)))
    (hBound : ∀ h0 ∈ H0, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∫⁻ z, ENNReal.ofReal (env (perturbedPath eta0 h0 n z) ^ 2) ∂P ≤ ENNReal.ofReal C)
    (hLind : ∀ h0 ∈ H0, ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < env (perturbedPath eta0 h0 n z)}.indicator
        (fun z => ENNReal.ofReal (env (perturbedPath eta0 h0 n z) ^ 2)) z ∂P) atTop (𝓝 0))
    (hRisk : ∀ h0 ∈ H0, Tendsto (fun n ↦ ⨆ φ : Φ,
      ∫ z, (φ.1 (perturbedPath eta0 h0 n z) - φ.1 (eta0 z)) ^ 2 ∂P) atTop (𝓝 0)) :
    ∀ h0 ∈ H0, ∀ x : ℝ, 0 < x → Tendsto (fun n => μ {ω | ∃ φ ∈ Φ,
      x < |empProc P (φ ∘ perturbedPath eta0 h0 n - φ ∘ eta0) (fun i : Fin n => X i ω)|})
      atTop (𝓝 0) := by
  intro h0 hh0 x hx
  have h₀2' : eLpNorm (env ∘ eta0) 2 P ≠ ⊤ := by
    have hle := eLpNorm_two_le_of_lintegral_sq_le (P := P) (f := env ∘ eta0)
      he₀.aestronglyMeasurable
      (C := (∫⁻ z, ENNReal.ofReal (env (eta0 z) ^ 2) ∂P).toReal)
      (by rw [ENNReal.ofReal_toReal h₀2]; exact le_rfl)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  obtain ⟨C, hC⟩ := hBound h0 hh0
  have hg2 : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      eLpNorm (env ∘ perturbedPath eta0 h0 n) 2 P ≤ ENNReal.ofReal C :=
    ⟨Real.sqrt C, hC.mono fun n hn ↦
      eLpNorm_two_le_of_lintegral_sq_le (he h0 hh0 n).aestronglyMeasurable hn⟩
  exact tendsto_measure_sup_empProc_comp_of_risk_ae P μ hX hind hlaw hΦm henv henv0 hΦenv
    hJ heta0 (hg h0 hh0) he₀ (he h0 hh0) (hD h0 hh0) (hSq h0 hh0) h₀2' hg2
    (hLind h0 hh0) (hRisk h0 hh0) hx

end EmpiricalProcess.ObservableComposition
