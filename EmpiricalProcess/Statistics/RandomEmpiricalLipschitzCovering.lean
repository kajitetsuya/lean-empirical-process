/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalLipschitzPointwise
import EmpiricalProcess.Statistics.RandomEmpiricalLipschitz
import EmpiricalProcess.Statistics.CoveringUniformEntropy
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bounded Lipschitz random composition with source covering entropy

Lemma 3.13.15 of van der Vaart and Wellner (2023), p. 576, uses finite source
open-covering entropy at one on every compact input set. The unit normalizer is
retained as the entropy input, while the actual bounded functions may have any
finite bound. Increasing a positive constant normalizer decreases the packing
integral; the comparison is proved with the eligible finite-sample laws explicit.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-- Increasing the constant normalization from one to `C ≥ 1` decreases the library
packing integral. In particular a unit-normalized entropy hypothesis may be used with
a larger constant envelope; zero-size empirical laws are excluded by eligibility. -/
theorem uniformEntropyIntegral_const_le_one {X : Type*} [MeasurableSpace X]
    (Θ : Set (X → ℝ)) {C : ℝ} (hC : 1 ≤ C) (δ : ℝ) :
    uniformEntropyIntegral Θ (fun _ => C) δ ≤
      uniformEntropyIntegral Θ (fun _ => (1 : ℝ)) δ := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (by simp [empiricalMeasure_zero]) hy
    · exact hn
  let : IsProbabilityMeasure (empiricalMeasure y) :=
    isProbabilityMeasure_empiricalMeasure y hn
  have hnorm : eLpNorm (fun _ : X => C) 2 (empiricalMeasure y) = ENNReal.ofReal C := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _)]
    simp [Real.eNorm_eq_ofReal hC0]
  have hone : eLpNorm (fun _ : X => (1 : ℝ)) 2 (empiricalMeasure y) = 1 :=
    RandomEmpirical.eLpNorm_one_two_eq_one _
  have hsample : sampleEntropyIntegral Θ (fun _ => C) y δ ≤
      sampleEntropyIntegral Θ (fun _ => (1 : ℝ)) y δ := by
    unfold sampleEntropyIntegral
    apply setLIntegral_mono' measurableSet_Ioc
    intro u hu
    apply youngInv_mono _ (ENat.toENNReal_le.2 (lpPackingNumber_anti ?_))
    simp only [hnorm, hone, ENNReal.toReal_ofReal hC0, ENNReal.toReal_one, mul_one]
    change ENNReal.ofReal u ≤ ENNReal.ofReal (u * C)
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hC hu.1.le
  exact hsample.trans (sampleEntropyIntegral_le_uniform Θ _ y (by rw [hone]; norm_num) δ)

/-- Lemma 3.13.15 (van der Vaart and Wellner (2023), p. 576), for the original
arbitrary bounded Lipschitz family on a finite-dimensional real input space.
Finite native unit-normalized covering entropy on every compact set derives the
fixed-direction empirical condition; no countability, supplied approximation,
P-measurability or small-radius entropy conclusion is assumed. Local directions
are measurable and bounded as stated, and may depend on the same sample. -/
theorem tendsto_measure_sup_empProc_comp_of_lipschitz_coveringEntropy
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
        (by rintro _ ⟨t, rfl⟩; exact (hθ t).continuous.measurable.comp measurable_subtypeVal)
        (fun _ => (1 : ℝ)) measurable_const 1 ≠ ⊤)
    {η₀ : X → V} (hη₀ : Measurable η₀) (hη₀b : ∃ R, ∀ z, ‖η₀ z‖ ≤ R)
    {ev : H → X → V} (hev : ∀ h h' z, ‖ev h z - ev h' z‖ ≤ dist h h')
    (hevm : ∀ h, Measurable (ev h))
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
  have hgm : ∀ (n : ℕ) h, Measurable fun z => η₀ z + (Real.sqrt n)⁻¹ • ev h z :=
    fun n h => hη₀.add ((hevm h).const_smul _)
  have hint : ∀ (g : X → V), Measurable g → ∀ t, Integrable (fun z => θ t (g z)) P :=
    fun g hg t => Integrable.of_bound ((hθ t).continuous.measurable.comp hg).aestronglyMeasurable
      C (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hθC t _)
  have hθdist : ∀ t u v, |θ t u - θ t v| ≤ (K : ℝ) * ‖u - v‖ := by
    intro t u v
    simpa only [dist_eq_norm, Real.norm_eq_abs] using (hθ t).dist_le_mul u v
  refine RandomEmpirical.tendsto_measure_sup_empProc_comp (P := P)
    K.coe_nonneg hθdist hev (fun n t h => hint _ (hgm n h) t)
    (fun t => hint _ hη₀ t) h𝒦 htight ?_ hx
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
  let g₀ : X → A := fun z => ⟨η₀ z, hmem₀ z⟩
  let g : ℕ → X → A := fun n z =>
    ⟨η₀ z + (Real.sqrt n)⁻¹ • ev h₀ z, hmem n z⟩
  have hg₀ : Measurable g₀ := hη₀.subtype_mk
  have hg : ∀ n, Measurable (g n) := fun n => (hgm n h₀).subtype_mk
  let Φ := range fun t => fun u : A => θ t u
  have hΦLip : ∀ f ∈ Φ, LipschitzWith K f := by
    rintro _ ⟨t, rfl⟩
    exact (hθ t).restrict A
  have hΦm : ∀ f ∈ Φ, Measurable f := fun f hf => (hΦLip f hf).continuous.measurable
  have hJUnit : uniformEntropyIntegral Φ (fun _ => (1 : ℝ)) 1 ≠ ⊤ :=
    uniformEntropyIntegral_ne_top_of_covering Φ hΦm measurable_const (hJ A hA)
  have hJC : uniformEntropyIntegral Φ (fun _ => C) 1 ≠ ⊤ :=
    ne_top_of_le_ne_top hJUnit (uniformEntropyIntegral_const_le_one Φ hC1 1)
  have hone : ∀ c : ℝ, 0 ≤ c → eLpNorm (fun _ : X => c) 2 P = ENNReal.ofReal c := by
    intro c hc
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P)]
    simp [Real.eNorm_eq_ofReal hc]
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
      refine eLpNorm_mono_real ((((hθ t).continuous.measurable.comp (hgm n h₀)).sub
        ((hθ t).continuous.measurable.comp hη₀)).aestronglyMeasurable) fun z => ?_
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
  have : Nonempty A := ⟨⟨0, by
    change dist (0 : V) 0 ≤ |R₀| + |R₁|
    rw [dist_self]
    positivity⟩⟩
  have hpm (n : ℕ) := isPointwiseMeasurable_comp_sub_sq_of_lipschitz hΦLip hg₀ (hg n)
  have key := tendsto_measure_sup_empProc_comp_of_pMeasurable_uniformEntropy
    P μ hobs hind (fun i => (hid i).map_eq) hΦm measurable_const (fun _ => hC0)
    (by rintro _ ⟨t, rfl⟩ u; exact hθC t u) hJC hg₀ hg
    (fun n => (hpm n).1.isPMeasurableClass P) (fun n => (hpm n).2.isPMeasurableClass P)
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

end EmpiricalProcess
