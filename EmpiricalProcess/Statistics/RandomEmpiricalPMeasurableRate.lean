/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableVariance

/-!
# P-measurable uniform-entropy rates for estimated functions

Theorem 3.13.8 (van der Vaart and Wellner (2023), p. 572) requires the localized
class and its localized squared image to be P-measurable. Closed localizations
below majorize the strict population-radius events. Actual difference classes
or explicit controllers retain the necessary base control.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open RandomEmpirical
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Theorem 3.13.8 (van der Vaart and Wellner (2023), p. 572), uniform-entropy
radius bound for arbitrary classes with P-measurable closed localizations and
their squared images. The library's strict packing integral uses the explicit
base-point term r_n; literal supremum exceedance probabilities tend to zero. -/
theorem tendsto_measure_exists_empProc_gt_of_pMeasurable_uniformEntropy_rate (P : Measure 𝒳)
    [IsProbabilityMeasure P] {D : ℕ → Set (𝒳 → ℝ)} (hLocal : ∀ n δ, 0 < δ → IsPMeasurableClass P
      {f | f ∈ D n ∧ eLpNorm f 2 P ≤ ENNReal.ofReal δ})
    (hLocalSq : ∀ n δ, 0 < δ → IsPMeasurableClass P
      ((fun f z => f z ^ 2) '' {f | f ∈ D n ∧ eLpNorm f 2 P ≤ ENNReal.ofReal δ}))
    (hD : ∀ n, ∀ f ∈ D n, Measurable f ∧ ∀ z, |f z| ≤ 1) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hS0 : Tendsto (fun n => ENNReal.ofReal (r n) +
      uniformEntropyIntegral (D n) (fun _ => 1) (r n)) atTop (𝓝 0)) {C : ℝ}
    (hSC : ∀ᶠ n in atTop, ENNReal.ofReal (r n) + uniformEntropyIntegral (D n) (fun _ => 1) (r n) ≤
      ENNReal.ofReal (C * Real.sqrt n * r n ^ 2))
    {x : ℝ} (hx : 0 < x) {M : ℝ} (hM : 0 < M) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ∃ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal (M * r n) ∧ x < |empProc P f y|})
      atTop (𝓝 0) := by
  set K : ℝ≥0∞ := (rademacherConst : ℝ≥0∞)
  set a : ℝ := max (2 * M) 1 with hadef
  have ha1 : 1 ≤ a := le_max_right _ _
  set c₁ : ℝ≥0∞ := ENNReal.ofReal M + K * ENNReal.ofReal a with hc₁
  set q : ℝ≥0∞ := ENNReal.ofReal (C / M ^ 2) with hq
  set k : ℝ≥0∞ := 4 * c₁ * (1 + 8 * (c₁ * q)) / ENNReal.ofReal x with hk
  have hkt : k ≠ ⊤ := by
    refine ENNReal.div_ne_top (by finiteness) (ENNReal.ofReal_pos.2 hx).ne'
  set S : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (r n) +
    uniformEntropyIntegral (D n) (fun _ => 1) (r n) with hS
  have hlim : Tendsto (fun n => S n * k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hS0 (Or.inr hkt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hSC, eventually_gt_atTop 0] with n hn hn0
  set Pn := Measure.pi fun _ : Fin n => P
  set δ := M * r n with hδdef
  have hδ : 0 < δ := mul_pos hM (hr n)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  set Dr : Set (𝒳 → ℝ) := {f | f ∈ D n ∧ eLpNorm f 2 P ≤ ENNReal.ofReal δ} with hDrdef
  have hDrP : IsPMeasurableClass P Dr := hLocal n δ hδ
  have hDrSq : IsPMeasurableClass P ((fun f z => f z ^ 2) '' Dr) :=
    hLocalSq n δ hδ
  have hDrm : ∀ f ∈ Dr, Measurable f := fun f hf => (hD n f hf.1).1
  have hone := eLpNorm_one_two_eq_one P
  have hlib := outerLIntegral_empProcSup_le_of_pMeasurable_uniformEntropy_variance P hDrP hDrSq hDrm
    (F := fun _ => 1) measurable_const (fun f hf z => (hD n f hf.1).2 z) (fun z => by simp)
    (by rw [hone]; exact one_ne_zero) hδ (fun f hf => by rw [hone, mul_one]; exact hf.2) hn0
  rw [hone, mul_one, mul_one] at hlib
  set Φ := ENNReal.ofReal δ + K * uniformEntropyIntegral Dr (fun _ => 1) (2 * δ) with hΦ
  have hJle : uniformEntropyIntegral Dr (fun _ => 1) (2 * δ) ≤
      ENNReal.ofReal a * uniformEntropyIntegral (D n) (fun _ => 1) (r n) := by
    refine (uniformEntropyIntegral_mono_set (show Dr ⊆ D n from fun _ hf => hf.1) _ _).trans ?_
    refine (uniformEntropyIntegral_mono _ _ ?_).trans
      (uniformEntropyIntegral_mul_le _ _ ha1 (r n))
    rw [hδdef, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hr n).le
  have hΦS : Φ ≤ c₁ * S n := by
    rw [hΦ, hδdef, ENNReal.ofReal_mul hM.le, hc₁, hS]
    calc ENNReal.ofReal M * ENNReal.ofReal (r n) +
          K * uniformEntropyIntegral Dr (fun _ => 1) (2 * (M * r n))
        ≤ ENNReal.ofReal M * (ENNReal.ofReal (r n) +
            uniformEntropyIntegral (D n) (fun _ => 1) (r n)) +
          K * ENNReal.ofReal a * (ENNReal.ofReal (r n) +
            uniformEntropyIntegral (D n) (fun _ => 1) (r n)) := by
          refine add_le_add (mul_le_mul_right le_self_add _) ?_
          rw [mul_assoc]
          exact mul_le_mul_right (hJle.trans (mul_le_mul_right le_add_self _)) _
      _ = _ := by ring
  have hΦq : Φ / ENNReal.ofReal (δ ^ 2 * Real.sqrt n) ≤ c₁ * q := by
    have hpos : 0 < δ ^ 2 * Real.sqrt n := by positivity
    calc Φ / ENNReal.ofReal (δ ^ 2 * Real.sqrt n)
        ≤ c₁ * ENNReal.ofReal (C * Real.sqrt n * r n ^ 2) /
            ENNReal.ofReal (δ ^ 2 * Real.sqrt n) := by
          gcongr
          exact hΦS.trans (mul_le_mul_right hn _)
      _ = c₁ * q := by
          rw [mul_div_assoc, ← ENNReal.ofReal_div_of_pos hpos, hq, hδdef]
          congr 2
          have hr0 := (hr n).ne'
          field_simp
  have hE : outerLIntegral Pn (fun y => empProcSup P Dr y) ≤
      4 * c₁ * (1 + 8 * (c₁ * q)) * S n := by
    refine hlib.trans ?_
    rw [mul_div_assoc]
    calc 4 * Φ * (1 + 8 * (Φ / ENNReal.ofReal (δ ^ 2 * Real.sqrt n)))
        ≤ 4 * (c₁ * S n) * (1 + 8 * (c₁ * q)) := by gcongr
      _ = _ := by ring
  calc Pn {y | ∃ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal δ ∧ x < |empProc P f y|}
      ≤ Pn {y | ENNReal.ofReal x < empProcSup P Dr y} := by
        refine measure_mono fun y hy => ?_
        obtain ⟨f, hf, hfδ, hfx⟩ := hy
        exact ((ENNReal.ofReal_lt_ofReal_iff (hx.trans hfx)).2 hfx).trans_le
          (le_iSup₂ (f := fun f (_ : f ∈ Dr) => ENNReal.ofReal |empProc P f y|)
            f ⟨hf, hfδ.le⟩)
    _ ≤ outerLIntegral Pn (fun y => empProcSup P Dr y) / ENNReal.ofReal x :=
        measure_lt_le_outerLIntegral_div Pn _ (ENNReal.ofReal_pos.2 hx).ne'
          ENNReal.ofReal_ne_top
    _ ≤ 4 * c₁ * (1 + 8 * (c₁ * q)) * S n / ENNReal.ofReal x := by gcongr
    _ = S n * k := by
        rw [hk]
        simp only [div_eq_mul_inv]
        ring

/-- Theorem 3.13.8 (van der Vaart and Wellner (2023), p. 572), for estimated
functions, in the uniform-entropy branch, controlled by their actual difference
classes bounded in absolute value by one. Closed localizations
and their squared images are explicitly P-measurable. The population L2 rate
is O in outer probability, and the conclusion uses literal supremum events.
This uses the radius-normalized convention: the L2 norm is O in outer probability
of r_n, hence the squared risk is O in outer probability of r_n squared. Printed
(3.13.7), p. 571, instead writes a squared-risk rate of delta_n, inconsistent with
the proof's balls and entropy radius. Its literal risk premise alone is not
asserted to imply this result. Entropy is evaluated at r_n for the actual
differences, supplying explicit base control; the library's packing integral
and explicit base-point term apply. -/
theorem tendsto_measure_sup_empProc_sub_of_pMeasurable_uniformEntropy_rate
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {T H : Type*}
    {f : T → H → 𝒳 → ℝ} {Hn : ℕ → Set H} {η₀ : H}
    (hLocal : ∀ n δ, 0 < δ → IsPMeasurableClass (μ.map (X 0))
      {h | h ∈ paramDiffSet f (Hn n) η₀ ∧ eLpNorm h 2 (μ.map (X 0)) ≤ ENNReal.ofReal δ})
    (hLocalSq : ∀ n δ, 0 < δ → IsPMeasurableClass (μ.map (X 0))
      ((fun h z => h z ^ 2) '' {h | h ∈ paramDiffSet f (Hn n) η₀ ∧
        eLpNorm h 2 (μ.map (X 0)) ≤ ENNReal.ofReal δ}))
    (hD : ∀ n, ∀ h ∈ paramDiffSet f (Hn n) η₀, Measurable h ∧ ∀ z, |h z| ≤ 1)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hS0 : Tendsto (fun n => ENNReal.ofReal (r n) +
      uniformEntropyIntegral (paramDiffSet f (Hn n) η₀) (fun _ => 1) (r n)) atTop (𝓝 0))
    {C : ℝ} (hSC : ∀ᶠ n in atTop, ENNReal.ofReal (r n) +
      uniformEntropyIntegral (paramDiffSet f (Hn n) η₀) (fun _ => 1) (r n) ≤
        ENNReal.ofReal (C * Real.sqrt n * r n ^ 2))
    {ηh : ℕ → Ω → H} (hH : Tendsto (fun n => μ {ω | ηh n ω ∉ Hn n}) atTop (𝓝 0))
    (hrate : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, μ {ω | ∃ θ,
      ENNReal.ofReal (M * r n) ≤ eLpNorm (f θ (ηh n ω) - f θ η₀) 2 (μ.map (X 0))} ≤ η)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ, x < |empProc (μ.map (X 0)) (f θ (ηh n ω) - f θ η₀)
      (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (X 0)) := inferInstance
  refine tendsto_measure_sup_empProc_sub_of_rate (fun x' hx' M hM => ?_) hH hrate hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_exists_empProc_gt_of_pMeasurable_uniformEntropy_rate
      (μ.map (X 0)) hLocal hLocalSq hD hr hS0 hSC hx' hM)
    (fun _ => zero_le) fun n => measure_sample_preimage_le μ X hX hind hid n
      {y | ∃ h ∈ paramDiffSet f (Hn n) η₀, eLpNorm h 2 (μ.map (X 0)) <
        ENNReal.ofReal (M * r n) ∧ x' < |empProc (μ.map (X 0)) h y|}

end EmpiricalProcess
