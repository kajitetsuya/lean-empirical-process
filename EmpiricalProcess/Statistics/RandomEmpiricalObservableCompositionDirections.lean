/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalObservableComposition

/-!
# Source-path condition (i) for every direction

van der Vaart and Wellner (2023), Theorem 3.13.9(i), p. 572 and Lemma 3.13.14,
p. 575. The fixed-path observable composition result is applied to each
direction of a direction set, with the printed compound Lindeberg condition in
place of an eventual L2 bound. Extended-real second moments avoid Bochner
defaults. Measurability of the composed criteria and envelopes and
P-measurability of the difference and square classes remain explicit.
-/

namespace EmpiricalProcess.ObservableComposition

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open RandomEmpirical
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- A finite second moment written as an extended-real expectation bounds the
L2 norm by its square root; no Bochner default is used. -/
theorem eLpNorm_two_le_of_lintegral_sq_le {P : Measure 𝒳} {f : 𝒳 → ℝ}
    (hf : AEStronglyMeasurable f P) {C : ℝ}
    (h : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P ≤ ENNReal.ofReal C) :
    eLpNorm f 2 P ≤ ENNReal.ofReal (Real.sqrt C) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf]
  have hsq : ∀ z, ‖f z‖ₑ ^ ((2 : ℝ≥0∞).toReal) = ENNReal.ofReal (f z ^ 2) := by
    intro z
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg
      (abs_nonneg _) (by norm_num)]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  simp_rw [hsq, ENNReal.toReal_ofNat]
  rcases le_or_gt 0 C with hC | hC
  · calc (∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P) ^ (1 / 2 : ℝ)
          ≤ ENNReal.ofReal C ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt C) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hC (by norm_num), Real.sqrt_eq_rpow]
  · have h0 : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P = 0 :=
      le_antisymm (h.trans (ENNReal.ofReal_of_nonpos hC.le).le) bot_le
    rw [h0, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact bot_le

/-- Every fixed direction of a source path family gives condition (i) on the
SAME iid observations. For each direction the printed compound Lindeberg
condition (bounded second moments of the envelope along the path and the
vanishing truncated tail) and the REAL squared-risk nullity are the inputs;
the eventual original-envelope L2 bound is derived from the second-moment bound.
P-measurability of the difference class and of its square image is the
source's standing measurability qualification and stays a hypothesis: neither
class is derived here, the square class not from the difference class. The limit
is pointwise in the direction; no uniformity over the direction set is claimed.
van der Vaart and Wellner (2023), Theorem 3.13.9(i), p. 572, Lemma 3.13.14,
p. 575, and the Lindeberg convention of p. 570. -/
theorem tendsto_measure_sup_empProc_comp_perturbedPath_forall
    {V Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [MeasurableSpace Ω]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {Φ : Set (V → ℝ)}
    (hΦm : ∀ φ ∈ Φ, Measurable φ) {env : V → ℝ} (henv : Measurable env)
    (henv0 : ∀ u, 0 ≤ env u) (hΦenv : ∀ φ ∈ Φ, ∀ u, |φ u| ≤ env u)
    (hJ : finitelyDiscreteCoveringEntropyIntegral Φ hΦm env henv 1 ≠ ⊤) (eta0 : 𝒳 → V)
    (H0 : Set (𝒳 → V))
    (heta0 : ∀ φ ∈ Φ, Measurable (φ ∘ eta0)) (he₀ : Measurable (env ∘ eta0))
    (h₀2 : ∫⁻ z, ENNReal.ofReal (env (eta0 z) ^ 2) ∂P ≠ ⊤)
    (hg : ∀ h0 ∈ H0, ∀ n, ∀ φ ∈ Φ, Measurable (φ ∘ perturbedPath eta0 h0 n))
    (he : ∀ h0 ∈ H0, ∀ n, Measurable (env ∘ perturbedPath eta0 h0 n))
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
  exact tendsto_measure_sup_empProc_comp_perturbedPath P μ hX hind hlaw hΦm henv henv0 hΦenv
    hJ eta0 h0 heta0 (hg h0 hh0) he₀ (he h0 hh0) (hD h0 hh0) (hSq h0 hh0) h₀2' hg2
    (hLind h0 hh0) (hRisk h0 hh0) hx

end EmpiricalProcess.ObservableComposition
