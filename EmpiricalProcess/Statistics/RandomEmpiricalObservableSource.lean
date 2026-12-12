/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalLipschitzSource

/-!
# Observable inputs for random empirical compositions

The library's packing entropy is invariant under a measurable surjection when the
class is measurable and the normalizer is constant. The proof lifts finite sample
points, without requiring a measurable inverse. This does not assert equality of
external covering numbers with arbitrary centers on a coarser sigma-field.

These transport results support the observable-composition formulation of
van der Vaart and Wellner (2023), Lemma 3.13.15, p. 576.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric TopologicalSpace
open scoped ENNReal NNReal

namespace EmpiricalProcess.RandomEmpirical

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Packing numbers agree at a sample and its measurable image for a class of
measurable functions. No inverse of the sample map is needed. -/
theorem lpPackingNumber_comp_empiricalMeasure_eq {Phi : Set (Y → ℝ)}
    (hPhi : ∀ f ∈ Phi, Measurable f) {g : X → Y} (hg : Measurable g)
    {n : ℕ} (x : Fin n → X) (eps : ℝ≥0∞) :
    lpPackingNumber 2 (empiricalMeasure x) eps ((fun f => f ∘ g) '' Phi) =
      lpPackingNumber 2 (empiricalMeasure (g ∘ x)) eps Phi := by
  refine le_antisymm (lpPackingNumber_comp_le hPhi hg x eps) ?_
  refine lpPackingNumber_le_of_mapsTo (fun f => f ∘ g)
    (fun f hf => mem_image_of_mem _ hf) ?_
  intro f hf f' hf' hsep
  change eps < eLpNorm ((f - f') ∘ g) 2 (empiricalMeasure x)
  rw [eLpNorm_comp_empiricalMeasure ((hPhi f hf).sub (hPhi f' hf')) hg]
  exact hsep

/-- A measurable surjection preserves the library's uniform packing entropy with
a constant normalizer. Empty classes, zero normalizers and empty samples retain
their defining conventions. No external-covering equality is asserted. -/
theorem uniformEntropyIntegral_comp_const_eq {Phi : Set (Y → ℝ)}
    (hPhi : ∀ f ∈ Phi, Measurable f) {g : X → Y} (hg : Measurable g)
    (hgs : Function.Surjective g) (C delta : ℝ) :
    uniformEntropyIntegral ((fun f => f ∘ g) '' Phi) (fun _ => C) delta =
      uniformEntropyIntegral Phi (fun _ => C) delta := by
  classical
  refine le_antisymm (uniformEntropyIntegral_comp_le hPhi measurable_const hg delta) ?_
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  let x : Fin n → X := fun i => Classical.choose (hgs (y i))
  have hxy : g ∘ x = y := by
    funext i
    exact Classical.choose_spec (hgs (y i))
  have he : eLpNorm (fun _ : X => C) 2 (empiricalMeasure x) =
      eLpNorm (fun _ : Y => C) 2 (empiricalMeasure y) := by
    simpa only [hxy, Function.comp_def] using
      (eLpNorm_comp_empiricalMeasure (h := fun _ : Y => C) measurable_const hg x)
  have hs : sampleEntropyIntegral ((fun f => f ∘ g) '' Phi) (fun _ => C) x delta =
      sampleEntropyIntegral Phi (fun _ => C) y delta := by
    unfold sampleEntropyIntegral
    rw [he]
    congr 1
    funext u
    rw [lpPackingNumber_comp_empiricalMeasure_eq hPhi hg, hxy]
  rw [← hs]
  exact sampleEntropyIntegral_le_uniform _ _ x (by rwa [he]) delta

/-- Individual measurability of the actual scalar compositions suffices for the
SAME-original-function differences and their squares to be pointwise measurable.
The countable approximants remain inside the original Lipschitz class. Raw input
maps need not be measurable, and the class need not separate their values. -/
theorem isPointwiseMeasurable_comp_sub_sq_observable {V X : Type*}
    [PseudoMetricSpace V] [SeparableSpace V] [Nonempty V]
    [MeasurableSpace X]
    {Θ : Set (V → ℝ)} {K : ℝ≥0} (hΘ : ∀ f ∈ Θ, LipschitzWith K f)
    {g₀ g₁ : X → V}
    (hg₀ : ∀ f ∈ Θ, Measurable (f ∘ g₀))
    (hg₁ : ∀ f ∈ Θ, Measurable (f ∘ g₁)) :
    IsPointwiseMeasurable ((fun f => f ∘ g₁ - f ∘ g₀) '' Θ) ∧
    IsPointwiseMeasurable
      ((fun f z => f z ^ 2) '' ((fun f => f ∘ g₁ - f ∘ g₀) '' Θ)) := by
  classical
  obtain ⟨G, hGΘ, hGc, hGa⟩ := exists_countable_subset_pointwise_of_lipschitz hΘ
  let d : (V → ℝ) → X → ℝ := fun f z => f (g₁ z) - f (g₀ z)
  have hdm : ∀ f ∈ Θ, Measurable (d f) := by
    intro f hf
    exact (hg₁ f hf).sub (hg₀ f hf)
  have hda : ∀ f ∈ Θ, ∃ u : ℕ → V → ℝ, (∀ n, u n ∈ G) ∧
      ∀ z, Tendsto (fun n => d (u n) z) atTop (𝓝 (d f z)) := by
    intro f hf
    obtain ⟨u, hu, huf⟩ := hGa f hf
    exact ⟨u, hu, fun z => (huf (g₁ z)).sub (huf (g₀ z))⟩
  constructor
  · refine ⟨?_, d '' G, image_mono hGΘ, hGc.image _, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact hdm f hf
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨u, hu, huf⟩ := hda f hf
      exact ⟨fun n => d (u n), fun n => ⟨u n, hu n, rfl⟩, huf⟩
  · refine ⟨?_, (fun f z => d f z ^ 2) '' G, ?_, hGc.image _, ?_⟩
    · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact (hdm f hf).pow_const 2
    · rintro _ ⟨f, hf, rfl⟩
      exact ⟨d f, ⟨f, hGΘ hf, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      obtain ⟨u, hu, huf⟩ := hda f hf
      exact ⟨fun n z => d (u n) z ^ 2, fun n => ⟨u n, hu n, rfl⟩,
        fun z => (huf z).pow 2⟩

/-- Lemma 3.13.15 (van der Vaart and Wellner (2023), p. 576), with measurable
actual scalar criteria. The bounded base profile and local directions need not
be measurable as vector-valued maps. Measurability is imposed on every member of
the indexed family, including every fixed direction, not only realized estimates.
Native compact covering entropy first bounds packing entropy on the original
Borel carrier, then transfers to its evaluation-generated observable copy.
The original statistic, arbitrary indexing and arbitrary iid sample are retained. -/
theorem tendsto_measure_sup_empProc_comp_observable
    {X Ω T H V : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    [PseudoMetricSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {obs : ℕ → Ω → X}
    (hobs : ∀ i, Measurable (obs i)) (hind : iIndepFun obs μ)
    (hid : ∀ i, IdentDistrib (obs i) (obs 0) μ μ)
    {θ : T → V → ℝ} {K : NNReal} (hθ : ∀ t, LipschitzWith K (θ t))
    {B : ℝ} (hθB : ∀ t u, |θ t u| ≤ B)
    (hJ : ∀ (A : Set V), IsCompact A →
      finitelyDiscreteCoveringEntropyIntegral
        (range fun t => fun u : A => θ t u)
        (by rintro _ ⟨t, rfl⟩; exact (hθ t).continuous.measurable.comp measurable_subtype_coe)
        (fun _ => (1 : ℝ)) measurable_const 1 ≠ ⊤)
    {η₀ : X → V} (hη₀ : ∀ t, Measurable (fun z => θ t (η₀ z)))
    (hη₀b : ∃ R, ∀ z, ‖η₀ z‖ ≤ R)
    {ev : H → X → V} (hev : ∀ h h' z, ‖ev h z - ev h' z‖ ≤ dist h h')
    (hevm : ∀ (n : ℕ) h t,
      Measurable (fun z => θ t (η₀ z + (Real.sqrt n)⁻¹ • ev h z)))
    {𝒦 : Set (Set H)} (h𝒦 : ∀ A ∈ 𝒦, IsCompact A)
    (hevb : ∀ h ∈ ⋃₀ 𝒦, ∃ R, ∀ z, ‖ev h z‖ ≤ R) {hh : ℕ → Ω → H}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ A ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ A}) atTop ≤ ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ t,
      x < |empProc (μ.map (obs 0))
        ((fun z => θ t (η₀ z + (Real.sqrt n)⁻¹ • ev (hh n ω) z)) - fun z => θ t (η₀ z))
        (fun i : Fin n => obs i ω)|}) atTop (𝓝 0) := by
  classical
  let P := μ.map (obs 0)
  have : IsProbabilityMeasure P := inferInstance
  let C : ℝ := max 1 B
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hθC : ∀ t u, |θ t u| ≤ C := fun t u => (hθB t u).trans (le_max_right _ _)
  have hint : ∀ (n : ℕ) h t,
      Integrable (fun z => θ t (η₀ z + (Real.sqrt n)⁻¹ • ev h z)) P :=
    fun n h t => Integrable.of_bound (hevm n h t).aestronglyMeasurable
      C (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hθC t _)
  have hint₀ : ∀ t, Integrable (fun z => θ t (η₀ z)) P :=
    fun t => Integrable.of_bound (hη₀ t).aestronglyMeasurable
      C (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hθC t _)
  have hθdist : ∀ t u v, |θ t u - θ t v| ≤ (K : ℝ) * ‖u - v‖ := by
    intro t u v
    simpa only [dist_eq_norm, Real.norm_eq_abs] using (hθ t).dist_le_mul u v
  refine RandomEmpirical.tendsto_measure_sup_empProc_comp (P := P)
    K.coe_nonneg hθdist hev (fun n t h => hint n h t) hint₀ h𝒦 htight ?_ hx
  intro h₀ hh₀ y hy
  obtain ⟨R₀, hR₀⟩ := hη₀b
  obtain ⟨R₁, hR₁⟩ := hevb h₀ hh₀
  let R := |R₀| + |R₁|
  let A := closedBall (0 : V) R
  have hA : IsCompact A := isCompact_closedBall _ _
  have hmem₀ : ∀ z, η₀ z ∈ A := fun z => by
    rw [mem_closedBall, dist_zero_right]
    exact (hR₀ z).trans ((le_abs_self R₀).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hmem : ∀ (n : ℕ) z, η₀ z + (Real.sqrt n)⁻¹ • ev h₀ z ∈ A := by
    intro n z
    rw [mem_closedBall, dist_zero_right]
    have hs0 : (0 : ℝ) ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    calc ‖η₀ z + (Real.sqrt n)⁻¹ • ev h₀ z‖ ≤
        ‖η₀ z‖ + (Real.sqrt n)⁻¹ * ‖ev h₀ z‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      _ ≤ |R₀| + 1 * |R₁| := by
          gcongr
          · exact (hR₀ z).trans (le_abs_self _)
          · exact RandomEmpirical.inv_sqrt_natCast_le_one n
          · exact (hR₁ z).trans (le_abs_self _)
      _ = R := by rw [one_mul]
  let a₀ : X → A := fun z => ⟨η₀ z, hmem₀ z⟩
  let a : ℕ → X → A := fun n z =>
    ⟨η₀ z + (Real.sqrt n)⁻¹ • ev h₀ z, hmem n z⟩
  let Y := ULift.{0} A
  let eval : Y → T → ℝ := fun u t => θ t u.down
  let : MeasurableSpace Y := MeasurableSpace.comap eval inferInstance
  let copy : A → Y := ULift.up
  have hcopy : Measurable copy := measurable_comap_iff.2
    (measurable_pi_iff.2 fun t =>
      (hθ t).continuous.measurable.comp measurable_subtype_coe)
  have hcopys : Function.Surjective copy := fun u => ⟨u.down, rfl⟩
  let g₀ : X → Y := fun z => copy (a₀ z)
  let g : ℕ → X → Y := fun n z => copy (a n z)
  have hg₀ : Measurable g₀ :=
    measurable_comap_iff.2 (measurable_pi_iff.2 hη₀)
  have hg : ∀ n, Measurable (g n) := fun n =>
    measurable_comap_iff.2 (measurable_pi_iff.2 (hevm n h₀))
  let Φ := range fun t => fun u : Y => θ t u.down
  let ΦA := range fun t => fun u : A => θ t u
  have hΦm : ∀ f ∈ Φ, Measurable f := by
    rintro _ ⟨t, rfl⟩
    exact (measurable_pi_apply t).comp (comap_measurable eval)
  have hΦAm : ∀ f ∈ ΦA, Measurable f := by
    rintro _ ⟨t, rfl⟩
    exact (hθ t).continuous.measurable.comp measurable_subtype_coe
  have hJUnit : uniformEntropyIntegral ΦA (fun _ => (1 : ℝ)) 1 ≠ ⊤ :=
    uniformEntropyIntegral_ne_top_of_covering ΦA hΦAm measurable_const (hJ A hA)
  have hJAC : uniformEntropyIntegral ΦA (fun _ => C) 1 ≠ ⊤ :=
    ne_top_of_le_ne_top hJUnit (uniformEntropyIntegral_const_le_one ΦA hC1 1)
  have hJtransport : uniformEntropyIntegral ΦA (fun _ => C) 1 =
      uniformEntropyIntegral Φ (fun _ => C) 1 := by
    have hclass : ((fun f : Y → ℝ => f ∘ copy) '' Φ) = ΦA := by
      ext f
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨_, ⟨t, rfl⟩, rfl⟩
    have ht := uniformEntropyIntegral_comp_const_eq (X := A) (Y := Y)
      (g := copy) hΦm hcopy hcopys C 1
    rw [hclass] at ht
    exact ht
  have hJC : uniformEntropyIntegral Φ (fun _ => C) 1 ≠ ⊤ := by
    rwa [← hJtransport]
  have hone : ∀ c : ℝ, 0 ≤ c → eLpNorm (fun _ : X => c) 2 P = ENNReal.ofReal c := by
    intro c hc
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P)]
    simp [Real.enorm_eq_ofReal hc]
  have hrate : Tendsto (fun n : ℕ => (K : ℝ) * |R₁| * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul ((K : ℝ) * |R₁|)
  have hL2 : Tendsto (fun n => ⨆ φ ∈ Φ, eLpNorm (φ ∘ g n - φ ∘ g₀) 2 P)
      atTop (𝓝 0) := by
    have hbound : ∀ n, (⨆ φ ∈ Φ, eLpNorm (φ ∘ g n - φ ∘ g₀) 2 P) ≤
        ENNReal.ofReal ((K : ℝ) * |R₁| * (Real.sqrt n)⁻¹) := by
      intro n
      refine iSup₂_le fun φ hφ => ?_
      obtain ⟨t, rfl⟩ := hφ
      have hs0 : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
      rw [← hone _ (by positivity)]
      refine eLpNorm_mono_real (((hevm n h₀ t).sub (hη₀ t)).aestronglyMeasurable) fun z => ?_
      change ‖θ t (η₀ z + (Real.sqrt n)⁻¹ • ev h₀ z) - θ t (η₀ z)‖ ≤ _
      rw [Real.norm_eq_abs]
      refine (hθdist t _ _).trans ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      calc (K : ℝ) * ((Real.sqrt n)⁻¹ * ‖ev h₀ z‖) =
          (K : ℝ) * ‖ev h₀ z‖ * (Real.sqrt n)⁻¹ := by ring
        _ ≤ (K : ℝ) * |R₁| * (Real.sqrt n)⁻¹ := by
          gcongr
          exact (hR₁ z).trans (le_abs_self _)
    have hc := ENNReal.tendsto_ofReal hrate
    simp only [ENNReal.ofReal_zero] at hc
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ => bot_le) hbound
  have hpm (n : ℕ) := isPointwiseMeasurable_comp_sub_sq_observable
    (Θ := range θ) (g₀ := η₀)
    (g₁ := fun z => η₀ z + (Real.sqrt n)⁻¹ • ev h₀ z)
    (by rintro _ ⟨t, rfl⟩; exact hθ t)
    (by rintro _ ⟨t, rfl⟩; exact hη₀ t)
    (by rintro _ ⟨t, rfl⟩; exact hevm n h₀ t)
  have hD (n : ℕ) : ((fun f => f ∘ g n - f ∘ g₀) '' Φ) =
      ((fun f => f ∘ (fun z => η₀ z + (Real.sqrt n)⁻¹ • ev h₀ z) - f ∘ η₀) ''
        range θ) := by
    ext f
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨θ t, mem_range_self t, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨_, mem_range_self t, rfl⟩
  have key := tendsto_measure_sup_empProc_comp_of_pMeasurable_uniformEntropy
    P μ hobs hind (fun i => (hid i).map_eq) hΦm measurable_const (fun _ => hC0)
    (by rintro _ ⟨t, rfl⟩ u; exact hθC t u.down) hJC hg₀ hg
    (fun n => by
      rw [hD n]
      exact (hpm n).1.isPMeasurableClass P)
    (fun n => by
      rw [hD n]
      exact (hpm n).2.isPMeasurableClass P)
    (show eLpNorm (fun _ : X => C) 2 P ≠ ⊤ by rw [hone C hC0]; exact ENNReal.ofReal_ne_top)
    (C := C) (fun n => show eLpNorm (fun _ : X => C) 2 P ≤ ENNReal.ofReal C by rw [hone C hC0])
    (fun ε hε => RandomEmpirical.tendsto_lintegral_indicator_sq
      measurable_const (by simp) hε) hL2 hy
  refine key.congr fun n => ?_
  congr 1
  ext ω
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, ⟨t, rfl⟩, ht⟩

/-- The observable-input source conclusion under genuine weak convergence of the
original local parameter. Actual compact mass of its limit law derives the
neighborhood-concentration input. No law pullback or measurable raw evaluation
map is assumed; the scalar criterion measurability hypotheses are unchanged. -/
theorem tendsto_measure_sup_empProc_comp_observable_weakConv
    {X Ω T H V : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    [PseudoMetricSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {obs : ℕ → Ω → X}
    (hobs : ∀ i, Measurable (obs i)) (hind : iIndepFun obs μ)
    (hid : ∀ i, IdentDistrib (obs i) (obs 0) μ μ)
    {θ : T → V → ℝ} {K : NNReal} (hθ : ∀ t, LipschitzWith K (θ t))
    {B : ℝ} (hθB : ∀ t u, |θ t u| ≤ B)
    (hJ : ∀ (A : Set V), IsCompact A →
      finitelyDiscreteCoveringEntropyIntegral
        (range fun t => fun u : A => θ t u)
        (by rintro _ ⟨t, rfl⟩; exact (hθ t).continuous.measurable.comp measurable_subtype_coe)
        (fun _ => (1 : ℝ)) measurable_const 1 ≠ ⊤)
    {η₀ : X → V} (hη₀ : ∀ t, Measurable (fun z => θ t (η₀ z)))
    (hη₀b : ∃ R, ∀ z, ‖η₀ z‖ ≤ R)
    {ev : H → X → V} (hev : ∀ h h' z, ‖ev h z - ev h' z‖ ≤ dist h h')
    (hevm : ∀ (n : ℕ) h t,
      Measurable (fun z => θ t (η₀ z + (Real.sqrt n)⁻¹ • ev h z)))
    {𝒦 : Set (Set H)} (h𝒦 : ∀ A ∈ 𝒦, IsCompact A)
    (hevb : ∀ h ∈ ⋃₀ 𝒦, ∃ R, ∀ z, ‖ev h z‖ ≤ R) {hh : ℕ → Ω → H}
    {L : Measure H} [IsProbabilityMeasure L]
    (hweak : WeakConv (fun _ : ℕ => μ) hh atTop L)
    (hmass : ∀ ε : ℝ, 0 < ε → ∃ A ∈ 𝒦, ENNReal.ofReal (1 - ε) ≤ L A)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ t,
      x < |empProc (μ.map (obs 0))
        ((fun z => θ t (η₀ z + (Real.sqrt n)⁻¹ • ev (hh n ω) z)) - fun z => θ t (η₀ z))
        (fun i : Fin n => obs i ω)|}) atTop (𝓝 0) := by
  refine tendsto_measure_sup_empProc_comp_observable hobs hind hid hθ hθB hJ
    hη₀ hη₀b hev hevm h𝒦 hevb ?_ hx
  intro ε hε
  obtain ⟨A, hA, hLA⟩ := hmass ε hε
  exact ⟨A, hA, fun δ hδ => limsup_measure_not_mem_thickening_le hweak hLA hδ⟩

end EmpiricalProcess.RandomEmpirical
