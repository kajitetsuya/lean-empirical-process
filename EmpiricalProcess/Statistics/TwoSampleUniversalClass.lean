/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.TwoSampleAlternatives
import EmpiricalProcess.Donsker.Elliptical

/-!
# A Kolmogorov–Smirnov class consistent against every alternative

van der Vaart and Wellner (2023), Example 3.8.5 (p. 510). If the σ-field of the sample space
`𝒳` is countably generated, there are measurable sets `A₁, A₂, …` with `P ≠ Q` if and only if
`P(Aᵢ) ≠ Q(Aᵢ)` for some `i` (all finite intersections of a countable generator form a
countable intersection-stable generator, hence a measure-determining class), and by Theorem
2.13.1 the class `{cᵢ 1_{Aᵢ}}` is universally Donsker for `cᵢ` decreasing to zero fast enough.
Hence the Kolmogorov–Smirnov test indexed by this class is asymptotically consistent against
every alternative.

## Main results

* `piGeneratingSequence`, `isPiSystem_range_piGeneratingSequence`,
  `generateFrom_range_piGeneratingSequence`: the countable intersection-stable generator.
* `eq_iff_forall_measure_piGeneratingSequence_eq`: `P = Q` iff `P(Aᵢ) = Q(Aᵢ)` for all `i`.
* `separatingIndicatorClass`: the class `{2^{-i} 1_{Aᵢ}}`;
  `isDonskerL2_separatingIndicatorClass`: it is `P`-Donsker for every `P`;
  `exists_mem_separatingIndicatorClass_integral_ne`: `‖P − Q‖_𝓕 > 0` whenever `P ≠ Q`.
* `tendsto_measure_ksStat_le_critVal_separatingIndicatorClass`: **Example 3.8.5**, the
  bootstrap and permutation Kolmogorov–Smirnov tests with this class are consistent against
  every pair `P ≠ Q`; `tendsto_measure_ksStat_le_critVal_separatingIndicatorClass_dirac`:
  non-vacuity on `ℝ` with `δ₀` and `δ₁`.

## Relation to the book

* The weights are `cᵢ = 2^{-i}`, one admissible choice of the book's "sufficiently fast"
  sequence; Theorem 2.13.1 is used in the library's `L₂` form
  (`isDonskerL2_range_of_summable`).
* As the book remarks, the class proves existence and is not recommended for power; the power
  is not studied here.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set MeasurableSpace
open scoped ENNReal NNReal

section PiGenerator

variable (𝒳 : Type*) [MeasurableSpace 𝒳] [CountablyGenerated 𝒳]

/-- **A countable intersection-stable generator** of a countably generated σ-field (Example
3.8.5, p. 510: "replace a given countable generator by the collection of all finite
intersections"): the `i`-th set is the intersection of the members of the generating sequence
`natGeneratingSequence 𝒳` indexed by the `i`-th finite subset of `ℕ`. -/
noncomputable def piGeneratingSequence (i : ℕ) : Set 𝒳 :=
  ⋂ j ∈ (Denumerable.eqv (Finset ℕ)).symm i, natGeneratingSequence 𝒳 j

variable {𝒳}

theorem measurableSet_piGeneratingSequence (i : ℕ) :
    MeasurableSet (piGeneratingSequence 𝒳 i) :=
  Finset.measurableSet_biInter _ fun j _ => measurableSet_natGeneratingSequence j

theorem piGeneratingSequence_eqv (s : Finset ℕ) :
    piGeneratingSequence 𝒳 (Denumerable.eqv (Finset ℕ) s) =
      ⋂ j ∈ s, natGeneratingSequence 𝒳 j := by
  rw [piGeneratingSequence, Equiv.symm_apply_apply]

/-- The sets `piGeneratingSequence 𝒳 i` form a π-system. -/
theorem isPiSystem_range_piGeneratingSequence : IsPiSystem (range (piGeneratingSequence 𝒳)) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
  refine ⟨Denumerable.eqv (Finset ℕ)
    ((Denumerable.eqv (Finset ℕ)).symm i ∪ (Denumerable.eqv (Finset ℕ)).symm j), ?_⟩
  rw [piGeneratingSequence_eqv, Finset.set_biInter_inter]
  rfl

/-- The sets `piGeneratingSequence 𝒳 i` generate the σ-field. -/
theorem generateFrom_range_piGeneratingSequence :
    generateFrom (range (piGeneratingSequence 𝒳)) = ‹MeasurableSpace 𝒳› := by
  refine le_antisymm (generateFrom_le ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact measurableSet_piGeneratingSequence i
  · conv_lhs => rw [← generateFrom_natGeneratingSequence 𝒳]
    refine generateFrom_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨Denumerable.eqv (Finset ℕ) {j}, by
      rw [piGeneratingSequence_eqv, Finset.set_biInter_singleton]⟩

/-- **Example 3.8.5, first assertion** (p. 510): on a countably generated σ-field, two
probability measures are equal if and only if they agree on every set of the countable
intersection-stable generator `piGeneratingSequence 𝒳`; that is, `P ≠ Q` if and only if
`P(Aᵢ) ≠ Q(Aᵢ)` for at least one `i`. -/
theorem eq_iff_forall_measure_piGeneratingSequence_eq {P Q : Measure 𝒳} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    P = Q ↔ ∀ i, P (piGeneratingSequence 𝒳 i) = Q (piGeneratingSequence 𝒳 i) := by
  refine ⟨fun h i => h ▸ rfl, fun h => ?_⟩
  refine ext_of_generate_finite _ generateFrom_range_piGeneratingSequence.symm
    isPiSystem_range_piGeneratingSequence ?_ (by simp)
  rintro _ ⟨i, rfl⟩
  exact h i

end PiGenerator

section UniversalClass

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [CountablyGenerated 𝒳]

/-- **The class of Example 3.8.5** (p. 510): `{cᵢ 1_{Aᵢ}}` for the countable
intersection-stable generator `Aᵢ = piGeneratingSequence 𝒳 i` and `cᵢ = 2^{-i}`. -/
noncomputable def separatingIndicatorClass (𝒳 : Type*) [MeasurableSpace 𝒳] [CountablyGenerated 𝒳] :
    Set (𝒳 → ℝ) :=
  range fun i : ℕ => (piGeneratingSequence 𝒳 i).indicator fun _ => ((1 : ℝ) / 2) ^ i

theorem measurable_of_mem_separatingIndicatorClass {f : 𝒳 → ℝ}
    (hf : f ∈ separatingIndicatorClass 𝒳) : Measurable f := by
  obtain ⟨i, rfl⟩ := hf
  exact measurable_const.indicator (measurableSet_piGeneratingSequence i)

/-- The members of `separatingIndicatorClass 𝒳` take values in `[0, 1]`. -/
theorem separatingIndicatorClass_le_one :
    ∀ f ∈ separatingIndicatorClass 𝒳, ∀ z, |f z| ≤ (fun _ : 𝒳 => (1 : ℝ)) z := by
  rintro _ ⟨i, rfl⟩ z
  show |(piGeneratingSequence 𝒳 i).indicator (fun _ => ((1 : ℝ) / 2) ^ i) z| ≤ 1
  by_cases hz : z ∈ piGeneratingSequence 𝒳 i
  · rw [indicator_of_mem hz, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · rw [indicator_of_notMem hz, abs_zero]
    exact zero_le_one

theorem isPointwiseMeasurable_separatingIndicatorClass :
    IsPointwiseMeasurable (separatingIndicatorClass 𝒳) :=
  ⟨fun _ hf => measurable_of_mem_separatingIndicatorClass hf, separatingIndicatorClass 𝒳,
    subset_rfl, countable_range _, fun f hf => ⟨fun _ => f, fun _ => hf,
      fun _ => tendsto_const_nhds⟩⟩

instance : Nonempty (separatingIndicatorClass 𝒳) := ⟨⟨_, mem_range_self 0⟩⟩

/-- **Example 3.8.5, universal Donsker property** (p. 510, by Theorem 2.13.1): the class
`{2^{-i} 1_{Aᵢ}}` is `P`-Donsker (`IsDonskerL2`) for every probability measure `P`, since
`∑ᵢ P(2^{-i} 1_{Aᵢ})² ≤ ∑ᵢ 4^{-i} < ∞` (`isDonskerL2_range_of_summable`). -/
theorem isDonskerL2_separatingIndicatorClass (P : Measure 𝒳) [IsProbabilityMeasure P] :
    IsDonskerL2 P (separatingIndicatorClass 𝒳) := by
  have h2 : ∀ i : ℕ, MemLp ((piGeneratingSequence 𝒳 i).indicator
      fun _ => ((1 : ℝ) / 2) ^ i) 2 P := fun i =>
    MemLp.indicator (measurableSet_piGeneratingSequence i).nullMeasurableSet (memLp_const _)
  refine isDonskerL2_range_of_summable h2 ?_
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => sq_nonneg _) (fun i => ?_)
    (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
  calc ∫ x, ((piGeneratingSequence 𝒳 i).indicator (fun _ => ((1 : ℝ) / 2) ^ i) x) ^ 2 ∂P
      ≤ ∫ _x, (((1 : ℝ) / 2) ^ i) ^ 2 ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
          (integrable_const _) (ae_of_all _ fun x => ?_)
        simp only
        by_cases hx : x ∈ piGeneratingSequence 𝒳 i
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, zero_pow two_ne_zero]
          positivity
    _ = (1 / 4 : ℝ) ^ i := by
        rw [integral_const, probReal_univ, one_smul, ← pow_mul, mul_comm, pow_mul]
        norm_num

/-- **Example 3.8.5, separation** (p. 510): `‖P − Q‖_𝓕 > 0` for every pair `P ≠ Q` of
probability measures, for `𝓕 = separatingIndicatorClass 𝒳`: some member has different means
under `P` and `Q`. -/
theorem exists_mem_separatingIndicatorClass_integral_ne {P Q : Measure 𝒳} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≠ Q) :
    ∃ f ∈ separatingIndicatorClass 𝒳, ∫ x, f x ∂P ≠ ∫ x, f x ∂Q := by
  obtain ⟨i, hi⟩ : ∃ i, P (piGeneratingSequence 𝒳 i) ≠ Q (piGeneratingSequence 𝒳 i) := by
    have h := mt eq_iff_forall_measure_piGeneratingSequence_eq.2 hPQ
    simpa only [not_forall] using h
  refine ⟨_, mem_range_self i, ?_⟩
  rw [integral_indicator_const _ (measurableSet_piGeneratingSequence i),
    integral_indicator_const _ (measurableSet_piGeneratingSequence i), smul_eq_mul, smul_eq_mul,
    measureReal_def, measureReal_def]
  intro h
  have h' := mul_right_cancel₀ (pow_ne_zero i (by norm_num : ((1 : ℝ) / 2) ≠ 0)) h
  exact hi ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h')

/-- **Example 3.8.5** (p. 510: "any sample space with a countably generated σ-field supports a
class `𝓕` for which the Kolmogorov–Smirnov test is asymptotically consistent against every
possible alternative"): for `𝓕 = separatingIndicatorClass 𝒳` (envelope `1`), every pair of
probability measures `P ≠ Q` on `𝒳`, every `m, n → ∞` with `m/N → r ∈ (0, 1)` along a countably
generated filter and every `α ∈ (0, 1)`, both the bootstrap and the permutation
Kolmogorov–Smirnov tests are consistent on the canonical two-sample space:
`P*(D_{m,n} ≤ ĉ_{m,n}) → 0` and `P*(D_{m,n} ≤ c̃_{m,n}) → 0`. -/
theorem tendsto_measure_ksStat_le_critVal_separatingIndicatorClass {P Q : Measure 𝒳}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≠ Q)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun i => (canonLaw P).prod (canonLaw Q)
      {ω | ksStat separatingIndicatorClass_le_one (m i) (n i)
        (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j)) ≤
          bootCritVal (separatingIndicatorClass 𝒳) (m i) (n i) α
            (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j))}) l
      (𝓝 0) ∧
    Tendsto (fun i => (canonLaw P).prod (canonLaw Q)
      {ω | ksStat separatingIndicatorClass_le_one (m i) (n i)
        (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j)) ≤
          permCritVal (ksStat separatingIndicatorClass_le_one (m i) (n i)) α
            (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j))}) l
      (𝓝 0) := by
  obtain ⟨f₀, hf₀, hne⟩ := exists_mem_separatingIndicatorClass_integral_ne hPQ
  exact ⟨tendsto_measure_ksStat_le_bootCritVal_of_donsker
      (isDonskerL2_separatingIndicatorClass P) (isDonskerL2_separatingIndicatorClass Q)
      isPointwiseMeasurable_separatingIndicatorClass (memLp_const 1) (memLp_const 1)
      separatingIndicatorClass_le_one hf₀ hne hm hn hr hr0 hr1 hα0 hα1,
    tendsto_measure_ksStat_le_permCritVal_of_donsker
      (isDonskerL2_separatingIndicatorClass P) (isDonskerL2_separatingIndicatorClass Q)
      isPointwiseMeasurable_separatingIndicatorClass (memLp_const 1) (memLp_const 1)
      separatingIndicatorClass_le_one hf₀ hne hm hn hr hr0 hr1 hα0 hα1⟩

/-- **Non-vacuity of `tendsto_measure_ksStat_le_critVal_separatingIndicatorClass`**: on `ℝ`
(whose Borel σ-field is countably generated) with `P = δ₀`, `Q = δ₁` and equal sample sizes,
both tests are consistent. -/
theorem tendsto_measure_ksStat_le_critVal_separatingIndicatorClass_dirac {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun i => (canonLaw (Measure.dirac (0 : ℝ))).prod (canonLaw (Measure.dirac 1))
      {ω | ksStat separatingIndicatorClass_le_one i i
        (Fin.append (fun j : Fin i => ω.1 j) (fun j : Fin i => ω.2 j)) ≤
          bootCritVal (separatingIndicatorClass ℝ) i i α
            (Fin.append (fun j : Fin i => ω.1 j) (fun j : Fin i => ω.2 j))}) atTop (𝓝 0) ∧
    Tendsto (fun i => (canonLaw (Measure.dirac (0 : ℝ))).prod (canonLaw (Measure.dirac 1))
      {ω | ksStat separatingIndicatorClass_le_one i i
        (Fin.append (fun j : Fin i => ω.1 j) (fun j : Fin i => ω.2 j)) ≤
          permCritVal (ksStat separatingIndicatorClass_le_one i i) α
            (Fin.append (fun j : Fin i => ω.1 j) (fun j : Fin i => ω.2 j))}) atTop (𝓝 0) := by
  have hne : (Measure.dirac (0 : ℝ)) ≠ Measure.dirac 1 := by
    intro h
    have := congrArg (fun μ : Measure ℝ => μ {0}) h
    simp at this
  exact tendsto_measure_ksStat_le_critVal_separatingIndicatorClass hne (m := id) (n := id)
    tendsto_id tendsto_id tendsto_natCast_div_add_self (by norm_num) (by norm_num) hα0 hα1

end UniversalClass

end EmpiricalProcess
