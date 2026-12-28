/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.FiniteDimensional
import DependentEmpiricalProcess.BracketingMaximal

/-!
# Oscillation of sums along arbitrary sets of times

A resample of blocks visits the observations in an irregular pattern. The sums over the observations of a sequence at an
arbitrary finite set of times still behave well if the class satisfies a condition that is inherited by subsequences.
Mixing conditions are inherited: a subsequence mixes at least as fast.

* `HasSmallOscillation`: the oscillation of the centered sums within the cells of a finite partition is small in mean,
  uniformly over the sets of times.
* `exists_strictMono_image_range`: a finite set of times is the initial part of a subsequence.
* `IsAbsolutelyRegular.comp_strictMono`, `IsStronglyMixing.comp_strictMono`: a subsequence is absolutely regular, or
  strongly mixing, with the same rate.
* `hasSmallOscillation_of_betaBracketing`: classes with a finite bracketing integral for the norm of Doukhan, Massart,
  and Rio satisfy the condition.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology StrongMixing EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝒳 : Type*} [MeasurableSpace 𝒳]
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {b : ℕ → ℝ} {𝓕 : Set (𝒳 → ℝ)}

/-- For every `η > 0` there is a finite partition of the class such that, for every large enough finite set `A` of times,
the oscillation of the centered sums over `A` within the cells has a mean of at most `η √|A|`. The oscillation need not be
measurable, so the mean is that of a measurable majorant. -/
def HasSmallOscillation (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (m : ℕ) (cell : 𝓕 → Fin m) (n₀ : ℕ), ∀ A : Finset ℕ, n₀ ≤ A.card → ∃ Ψ : Ω → ℝ≥0∞, Measurable Ψ ∧
    (∀ f g : 𝓕, cell f = cell g → ∀ ω,
      ENNReal.ofReal |∑ i ∈ A, ((f.1 (X i ω) - g.1 (X i ω)) - ∫ ω, (f.1 (X i ω) - g.1 (X i ω)) ∂μ)| ≤ Ψ ω) ∧
    ∫⁻ ω, Ψ ω ∂μ ≤ ENNReal.ofReal (η * √A.card)

omit [MeasurableSpace 𝒳] in
/-- Every finite class has small oscillation, for any sequence. -/
theorem hasSmallOscillation_of_finite (μ : Measure Ω) (X : ℕ → Ω → 𝒳) {𝓕 : Set (𝒳 → ℝ)} (h : 𝓕.Finite) :
    HasSmallOscillation μ X 𝓕 := by
  have : Finite 𝓕 := h
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin 𝓕
  refine fun η _ => ⟨m, e, 0, fun A _ => ⟨fun _ => 0, measurable_const, fun f g hfg ω => ?_, by simp⟩⟩
  rw [e.injective hfg]; simp

/-- A finite set of times is the initial part of a subsequence. -/
theorem exists_strictMono_image_range (A : Finset ℕ) : ∃ τ : ℕ → ℕ, StrictMono τ ∧ (Finset.range A.card).image τ = A := by
  induction A using Finset.induction_on_max with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert a A ha ih =>
    obtain ⟨τ, hτ, hA⟩ := ih
    have haA : a ∉ A := fun h => (ha a h).false
    have hlt : ∀ i < A.card, τ i < a := fun i hi =>
      ha _ (hA ▸ Finset.mem_image_of_mem τ (Finset.mem_range.2 hi))
    refine ⟨fun i => if i < A.card then τ i else a + (i - A.card), fun i j hij => ?_, ?_⟩
    · change (if i < A.card then τ i else a + (i - A.card)) < if j < A.card then τ j else a + (j - A.card)
      split_ifs with h1 h2 h2
      · exact hτ hij
      · have := hlt i h1; omega
      · omega
      · omega
    · rw [Finset.card_insert_of_notMem haA, Finset.range_add_one, Finset.image_insert]
      congr 1
      · simp
      · refine (Finset.image_congr fun i hi => ?_).trans hA
        exact ite_eq_left (Finset.mem_range.1 hi)

/-- **Subsequences of absolutely regular sequences** are absolutely regular with the same rate. -/
theorem IsAbsolutelyRegular.comp_strictMono [IsProbabilityMeasure μ] (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) {τ : ℕ → ℕ}
    (hτ : StrictMono τ) :
    IsAbsolutelyRegular μ (fun i => 𝒢 (τ i)) (fun i => ℱ (τ i)) (fun i => X (τ i)) b where
  past_mono := hX.past_mono.comp hτ.monotone
  past_le _ := hX.past_le _
  future_anti := hX.future_anti.comp_monotone hτ.monotone
  future_le _ := hX.future_le _
  measurable_past _ := hX.measurable_past _
  measurable_future _ := hX.measurable_future _
  mixing t k := by
    have h1 : τ t + k ≤ τ (t + k) := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => have := hτ (show t + k < t + (k + 1) by omega); omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    have h2 := hX.mixing (τ t) (k + d)
    rw [← add_assoc, ← hd] at h2
    exact h2.mono le_rfl le_rfl (hX.rate_anti (Nat.le_add_right _ _))
  rate_anti := hX.rate_anti
  rate_le_one := hX.rate_le_one

theorem IsStronglyMixing.comp_strictMono [IsProbabilityMeasure μ] (hX : IsStronglyMixing μ 𝒢 ℱ X b) {τ : ℕ → ℕ}
    (hτ : StrictMono τ) :
    IsStronglyMixing μ (fun i => 𝒢 (τ i)) (fun i => ℱ (τ i)) (fun i => X (τ i)) b where
  past_mono := hX.past_mono.comp hτ.monotone
  past_le _ := hX.past_le _
  future_anti := hX.future_anti.comp_monotone hτ.monotone
  future_le _ := hX.future_le _
  measurable_past _ := hX.measurable_past _
  measurable_future _ := hX.measurable_future _
  mixing t k := by
    have h1 : τ t + k ≤ τ (t + k) := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => have := hτ (show t + k < t + (k + 1) by omega); omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    have h2 := hX.mixing (τ t) (k + d)
    rw [← add_assoc, ← hd] at h2
    exact h2.mono le_rfl le_rfl (hX.rate_anti (Nat.le_add_right _ _))
  rate_anti := hX.rate_anti

/-- **Classes with a finite bracketing integral** for the norm of Doukhan, Massart, and Rio have small oscillation along
all sets of times. -/
theorem hasSmallOscillation_of_betaBracketing [IsProbabilityMeasure μ] (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) {P : Measure 𝒳}
    (hP : ∀ i, μ.map (X i) = P) (hb : Tendsto b atTop (𝓝 0)) (hne : 𝓕.Nonempty) (hfm : ∀ f ∈ 𝓕, Measurable f)
    {F : 𝒳 → ℝ} (hF : Measurable F) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hJ : betaBracketingIntegral (fun _ : ℕ => P) b δ₀ 𝓕 ≠ ∞) : HasSmallOscillation μ X 𝓕 := by
  intro η hη
  have hPp : IsProbabilityMeasure P := hP 0 ▸
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hlim := tendsto_bracketingIntegral_zero (adm := MeasurableBracket) (size := betaBracketSize (fun _ : ℕ => P) b)
    hJ hδ₀
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 3520) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨δ, hJδ, hδ⟩ := ((hlim.eventually (gt_mem_nhds hpos)).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  have hJr : (betaBracketingIntegral (fun _ : ℕ => P) b δ 𝓕).toReal ≤ η / 3520 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hJδ.le
  obtain ⟨m, m', cell, rep, w, L, hrep, hwm, -, hws, hint, hL, hmain⟩ := exists_cells_majorant_family
    (κ := {τ : ℕ → ℕ // StrictMono τ}) (fun τ => hX.comp_strictMono τ.2) (P := fun _ : ℕ => P) (fun τ i => ⟨0, hP _⟩)
    hne hfm hF hfF hδ hJδ.ne_top
  simp only [hP] at hmain hws
  have hws0 : ∀ k, betaNormSq P b (w k) ≤ ENNReal.ofReal (δ ^ 2) := fun k => hws k ⟨id, strictMono_id⟩ 0
  obtain ⟨n₀, hn₀⟩ := exists_forall_lintegral_le_of_majorant (P := fun _ : {τ : ℕ → ℕ // StrictMono τ} => P) hX.rate_anti
    hX.rate_le_one hb hδ hη hJr hwm (fun _ => hws0) hL (fun τ hτ => by
      obtain ⟨c, hc, h⟩ := exists_sum_setLIntegral_le (P := P) (b := b) (w := w)
        (fun k => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hws0 k)) (ENNReal.ofReal_pos.2 hτ)
      exact ⟨c, hc, fun _ => h⟩) hmain
  refine ⟨m, cell, n₀, fun A hA => ?_⟩
  obtain ⟨τ, hτ, hτA⟩ := exists_strictMono_image_range A
  obtain ⟨Ψ, hΨm, hΨ, hΨi⟩ := hn₀ _ hA ⟨τ, hτ⟩
  refine ⟨fun ω => 2 * Ψ ω, hΨm.const_mul 2, fun f g hfg ω => ?_, ?_⟩
  · have e1 : ∑ i ∈ A, ((f.1 (X i ω) - g.1 (X i ω)) - ∫ ω, (f.1 (X i ω) - g.1 (X i ω)) ∂μ) =
        centeredSum μ (fun i => X (τ i)) A.card (fun y => f.1 y - g.1 y) ω := by
      conv_lhs => rw [← hτA]
      rw [Finset.sum_image fun i _ j _ h => hτ.injective h, centeredSum]
    have e : centeredSum μ (fun i => X (τ i)) A.card (fun y => f.1 y - g.1 y) ω =
        centeredSum μ (fun i => X (τ i)) A.card (fun y => f.1 y - (rep f).1 y) ω -
        centeredSum μ (fun i => X (τ i)) A.card (fun y => g.1 y - (rep g).1 y) ω := by
      rw [← centeredSum_sub (f := fun y => f.1 y - (rep f).1 y) (g := fun y => g.1 y - (rep g).1 y)
        (hint f ⟨τ, hτ⟩) (hint g ⟨τ, hτ⟩), hrep f g hfg]
      congr 1; funext y; ring
    change _ ≤ 2 * Ψ ω
    rw [e1, e, ← Real.eNorm_eq_ofReal_abs, two_mul]
    exact (eNorm_sub_le).trans (add_le_add (hΨ f ω) (hΨ g ω))
  · rw [lintegral_const_mul 2 hΨm]
    refine (mul_le_mul_right hΨi 2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    congr 1; ring

end DependentEmpiricalProcess
