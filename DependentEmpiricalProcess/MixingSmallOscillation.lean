/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.EntropyDonsker
import DependentEmpiricalProcess.MixingBracketing
import DependentEmpiricalProcess.TimeSubsets

/-!
# Small oscillation at arbitrary times, by chaining along the block length

The observations of a strictly stationary, absolutely regular sequence at times `a 0 < a 1 < ⋯` are not stationary, but
they have a common marginal distribution, and their blocks can be coupled with independent blocks at a cost that is bounded
by the same measures, since the measures of the lags decrease with the lag (`antitone_lagMeasure`). The chaining needs
nothing else. So the classes whose Donsker theorems are proved with it also have small oscillation over arbitrary sets of
times, which is the condition for the block bootstrap.

* `hasSmallOscillation_of_forall_majorant`: the passage from a bound for all sequences with these couplings, and from a
  subclass that approximates every member of the class pointwise.
* `hasSmallOscillation_of_hasUniformL1Entropy`, and its cases `…_of_bounded` and `…_of_memLp`: classes with uniform entropy
  in `L₁`.
* `hasSmallOscillation_of_isVCSubgraph_of_bounded`, `hasSmallOscillation_of_isVCSubgraph`, `hasSmallOscillation_of_isVCClass`:
  **VC classes**.
* `hasSmallOscillation_of_bracketing_mixingMeasure`: brackets in `L₁` of the mixing measure.

The conditions are those of the Donsker theorems in `EntropyDonsker` and `MixingBracketing`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {b : ℕ → ℝ} {lag : ℕ → Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} {N : ℕ → ℕ}

omit [IsProbabilityMeasure μ] in
/-- **Small oscillation from a maximal inequality for all sequences with given couplings.** It suffices to bound the oscillation
on a subclass whose sequences reach every member of the class pointwise. -/
theorem hasSmallOscillation_of_forall_majorant [MeasurableEq 𝒳] (hXm : ∀ i, Measurable (X i))
    (hid : ∀ i, μ.map (X i) = μ.map (X 0)) (hcp : HasBlockCoupling μ X lag) (hlag : Antitone lag) {𝓖 : Set (𝒳 → ℝ)}
    (h𝓖 : 𝓖 ⊆ 𝓕) (hfm : ∀ f ∈ 𝓕, Measurable f) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hFi : Integrable F (μ.map (X 0)))
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧ ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (h : ∀ η : ℝ, 0 < η → ∃ (m : ℕ) (cell : 𝓖 → Fin m) (n₀ : ℕ), ∀ n > n₀, ∀ Y : ℕ → Ω → 𝒳, (∀ i, Measurable (Y i)) →
      (∀ i, μ.map (Y i) = μ.map (X 0)) → HasBlockCoupling μ Y lag → ∃ Ψ : Ω → ℝ≥0∞, Measurable Ψ ∧
        (∀ s t : 𝓖, cell s = cell t → ∀ ω, ‖centeredSum μ Y n (fun y => s.1 y - t.1 y) ω‖ₑ ≤ Ψ ω) ∧
        ∫⁻ ω, Ψ ω ∂μ ≤ ENNReal.ofReal (η * √n)) : HasSmallOscillation μ X 𝓕 := by
  intro η hη
  obtain ⟨m, cell, n₀, h⟩ := h η hη
  obtain ⟨cell', hcell'⟩ := exists_cells_of_forall_tendsto_family (κ := {τ : ℕ → ℕ // StrictMono τ}) (Ω := fun _ => Ω)
    (μ := fun _ => μ) (X := fun τ i => X (τ.1 i)) (fun τ i => hXm _) (fun τ i => (hid _).trans (hid _).symm) h𝓖 hfm hfF
    (fun τ => by rw [hid]; exact hFi) happrox cell
  refine ⟨m, cell', n₀ + 1, fun A hA => ?_⟩
  obtain ⟨τ, hτ, hτA⟩ := exists_strictMono_image_range A
  obtain ⟨Ψ, hΨm, hΨ, hΨi⟩ := h A.card (by omega) (fun i => X (τ i)) (fun i => hXm _) (fun i => hid _)
    (hcp.comp_strictMono hXm hlag hτ)
  refine ⟨Ψ, hΨm, fun f g hfg ω => ?_, hΨi⟩
  have e : ∑ i ∈ A, ((f.1 (X i ω) - g.1 (X i ω)) - ∫ ω, (f.1 (X i ω) - g.1 (X i ω)) ∂μ) =
      centeredSum μ (fun i => X (τ i)) A.card (fun y => f.1 y - g.1 y) ω := by
    conv_lhs => rw [← hτA]
    rw [Finset.sum_image fun i _ j _ h => hτ.injective h, centeredSum]
  rw [e]
  by_contra hcon
  rw [not_le] at hcon
  have hfin : Ψ ω ≠ ∞ := (hcon.trans_le le_top).ne
  obtain ⟨s, t, hst, hlt⟩ := hcell' ⟨τ, hτ⟩ A.card (Ψ ω).toReal ω ⟨f, g, hfg, (ENNReal.lt_ofReal_iff_toReal_lt hfin).1 hcon⟩
  have h1 := hΨ s t hst ω
  rw [Real.eNorm_eq_ofReal_abs] at h1
  exact absurd ((ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hlt) (not_lt.2 h1)

variable [StandardBorelSpace 𝒳]

/-- **Classes with uniform entropy in `L₁` have small oscillation over arbitrary sets of times**, under absolute regularity.
The condition on the envelope `F` is `∑ i, 2 ^ i √Q(F > 2 ^ i) < ∞`, where `Q` is the mixing measure. -/
theorem hasSmallOscillation_of_hasUniformL1Entropy (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X)
    (hb : Summable b) (hne : 𝓕.Nonempty) (h𝓕 : IsPointwiseMeasurable 𝓕) (hF : Measurable F) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hN : HasUniformL1Entropy (fun f : 𝓕 => (f : 𝒳 → ℝ)) F N) (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j))
    (htail : Summable fun i : ℕ => 2 ^ i * √((mixingMeasure μ X).real {x | 2 ^ i < F x})) : HasSmallOscillation μ X 𝓕 := by
  obtain ⟨N, hNm, hN, hsum⟩ := hN.exists_monotone hsum
  have hXm := hX.measurable
  have : IsFiniteMeasure (mixingMeasure μ X) := isFiniteMeasure_mixingMeasure hX hst hb
  have : IsFiniteMeasure (lagSum μ X (lagMeasure μ X)) := isFiniteMeasure_mixingMeasure hX hst hb
  have : Nonempty 𝒳 := (nonempty_of_isProbabilityMeasure μ).map (X 0)
  have hF0 : ∀ x, 0 ≤ F x := fun x => (abs_nonneg _).trans (hfF _ hne.some_mem x)
  have hFi : Integrable F (μ.map (X 0)) := (integrable_mixingMeasure_of_summable hF hF0 htail).mono_measure map_le_mixingMeasure
  obtain ⟨hfm, 𝓖, h𝓖, h𝓖c, happrox⟩ := h𝓕
  have : Countable 𝓖 := h𝓖c.to_subtype
  exact hasSmallOscillation_of_forall_majorant hXm (hst.map_eq hXm) (hasBlockCoupling_lagMeasure hXm hst)
    (antitone_lagMeasure hXm hst) h𝓖 hfm hfF hFi happrox fun η hη =>
      exists_cells_forall_majorant_of_hasUniformL1Entropy (hXm 0) (f := fun g : 𝓖 => (g : 𝒳 → ℝ)) (fun g => hfm _ (h𝓖 g.2)) hF
        (fun g => hfF _ (h𝓖 g.2)) hF0 hFi hNm (hN.comp fun g : 𝓖 => (⟨g, h𝓖 g.2⟩ : 𝓕)) hsum htail hη

/-- **Uniformly bounded classes with uniform entropy in `L₁`**, for absolutely regular sequences with summable
coefficients. -/
theorem hasSmallOscillation_of_hasUniformL1Entropy_of_bounded (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X)
    (hb : Summable b) (hne : 𝓕.Nonempty) (h𝓕 : IsPointwiseMeasurable 𝓕) {M : ℝ} (hfM : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M)
    (hN : HasUniformL1Entropy (fun f : 𝓕 => (f : 𝒳 → ℝ)) (fun _ => M) N)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) : HasSmallOscillation μ X 𝓕 :=
  hasSmallOscillation_of_hasUniformL1Entropy hX hst hb hne h𝓕 measurable_const hfM hN hsum
    (summable_two_pow_mul_sqrt_of_bounded _ M)

/-- **Classes with uniform entropy in `L₁` and an envelope in `L_p`, `p > 2`**, for absolutely regular sequences with
`∑ k, k ^ s b k < ∞` for some `s > 2 / (p - 2)`. -/
theorem hasSmallOscillation_of_hasUniformL1Entropy_of_memLp (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X)
    {p s : ℝ} (hp : 2 < p) (hs : 2 / (p - 2) < s) (hb : Summable fun k : ℕ => ((k : ℝ) + 1) ^ s * b k) (hne : 𝓕.Nonempty)
    (h𝓕 : IsPointwiseMeasurable 𝓕) (hF : Measurable F) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hFp : MemLp F (ENNReal.ofReal p) (μ.map (X 0))) (hN : HasUniformL1Entropy (fun f : 𝓕 => (f : 𝒳 → ℝ)) F N)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) : HasSmallOscillation μ X 𝓕 := by
  have hp2 : 0 < 2 / (p - 2) := div_pos two_pos (by linarith)
  have hb0 : Summable b := Summable.of_nonneg_of_le hX.rate_nonneg (fun k => by
    have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ s := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    nlinarith [hX.rate_nonneg k]) hb
  exact hasSmallOscillation_of_hasUniformL1Entropy hX hst hb0 hne h𝓕 hF hfF hN hsum
    (summable_two_pow_mul_sqrt_mixingMeasure hX hst hF hp hs hFp hb)

/-- **Uniformly bounded VC subgraph classes**, for absolutely regular sequences with summable coefficients. -/
theorem hasSmallOscillation_of_isVCSubgraph_of_bounded (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X)
    (hb : Summable b) (h𝓕 : IsPointwiseMeasurable 𝓕) (hV : IsVCSubgraph 𝓕) {M : ℝ}
    (hfM : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M) : HasSmallOscillation μ X 𝓕 := by
  rcases 𝓕.eq_empty_or_nonempty with rfl | hne
  · exact hasSmallOscillation_of_finite μ X finite_empty
  have hM : 0 ≤ M := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hfM _ hne.some_mem (X 0 ω))
  obtain ⟨N, -, hN, hsum⟩ := exists_hasUniformL1Entropy_of_isVCSubgraph hV h𝓕.1 measurable_const (fun _ => hM) hfM
  exact hasSmallOscillation_of_hasUniformL1Entropy_of_bounded hX hst hb hne h𝓕 hfM hN hsum

/-- **VC subgraph classes with an envelope in `L_p`, `p > 2`**, for absolutely regular sequences with `∑ k, k ^ s b k < ∞`
for some `s > 2 / (p - 2)`. -/
theorem hasSmallOscillation_of_isVCSubgraph (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X) {p s : ℝ}
    (hp : 2 < p) (hs : 2 / (p - 2) < s) (hb : Summable fun k : ℕ => ((k : ℝ) + 1) ^ s * b k) (hne : 𝓕.Nonempty)
    (h𝓕 : IsPointwiseMeasurable 𝓕) (hV : IsVCSubgraph 𝓕) (hF : Measurable F) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hFp : MemLp F (ENNReal.ofReal p) (μ.map (X 0))) : HasSmallOscillation μ X 𝓕 := by
  obtain ⟨N, -, hN, hsum⟩ := exists_hasUniformL1Entropy_of_isVCSubgraph hV h𝓕.1 hF
    (fun x => (abs_nonneg _).trans (hfF _ hne.some_mem x)) hfF
  exact hasSmallOscillation_of_hasUniformL1Entropy_of_memLp hX hst hp hs hb hne h𝓕 hF hfF hFp hN hsum

/-- **VC classes of sets**, for absolutely regular sequences with summable coefficients. -/
theorem hasSmallOscillation_of_isVCClass (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X) (hb : Summable b)
    {𝒞 : Set (Set 𝒳)} (hV : IsVCClass 𝒞) (h𝓕 : IsPointwiseMeasurable (indicatorClass 𝒞)) :
    HasSmallOscillation μ X (indicatorClass 𝒞) :=
  hasSmallOscillation_of_isVCSubgraph_of_bounded hX hst hb h𝓕 (isVCSubgraph_indicatorClass hV) (M := 1) (by
    rintro _ ⟨C, -, rfl⟩ x
    by_cases hx : x ∈ C <;> simp [hx])

/-- **Bounded classes with brackets in `L₁` of the mixing measure**, for absolutely regular sequences with summable
coefficients. -/
theorem hasSmallOscillation_of_bracketing_mixingMeasure (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X)
    (hb : Summable b) (hne : 𝓕.Nonempty) (hfm : ∀ f ∈ 𝓕, Measurable f) {M : ℝ} (hfM : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M)
    (hN : ∀ j, bracketingNumber MeasurableBracket (fun l u => eLpNorm (u - l) 1 (mixingMeasure μ X))
      (ENNReal.ofReal (1 / 2 ^ j)) 𝓕 ≤ N j)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) : HasSmallOscillation μ X 𝓕 := by
  have hXm := hX.measurable
  have hQ : IsFiniteMeasure (lagSum μ X (lagMeasure μ X)) := isFiniteMeasure_mixingMeasure hX hst hb
  have : Nonempty 𝒳 := (nonempty_of_isProbabilityMeasure μ).map (X 0)
  have hM' : 0 < max M 1 := by positivity
  have hfM' : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ max M 1 := fun f hf x => (hfM f hf x).trans (le_max_left _ _)
  obtain ⟨⟨B⟩, hN1⟩ := exists_bracketLevels (Q := lagSum μ X (lagMeasure μ X)) hne hM' hfM' hN
  refine hasSmallOscillation_of_forall_majorant (F := fun _ => max M 1) hXm (hst.map_eq hXm) (hasBlockCoupling_lagMeasure hXm hst)
    (antitone_lagMeasure hXm hst) subset_rfl hfm hfM' (integrable_const _)
    (fun f hf => ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩) fun η hη => ?_
  have h2M : 0 < 2 * max M 1 := by positivity
  obtain ⟨m, cell, n₀, h⟩ := B.exists_cells_forall_majorant (μ := μ) (lag := lagMeasure μ X) (hXm 0)
    (fun f => (hfm _ f.2).const_mul _) (inv_pos.2 h2M) hN1 hsum (mul_pos (inv_pos.2 h2M) hη)
  refine ⟨m, cell, n₀, fun n hn Y hYm hY hcp => ?_⟩
  obtain ⟨Ψ, hΨm, hΨ, hΨi⟩ := h n hn Y hYm hY hcp
  refine ⟨fun ω => ENNReal.ofReal (2 * max M 1) * Ψ ω, hΨm.const_mul _, fun s t hst ω => ?_, ?_⟩
  · have h1 := hΨ s t hst ω
    simp only [← mul_sub] at h1
    rw [centeredSum_const_mul, eNorm_mul, Real.eNorm_eq_ofReal (inv_pos.2 h2M).le] at h1
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul h2M.le, mul_inv_cancel₀ h2M.ne', ENNReal.ofReal_one, one_mul]
  · rw [lintegral_const_mul _ hΨm]
    refine (mul_le_mul_right hΨi _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul h2M.le]
    congr 1; field_simp

end DependentEmpiricalProcess
