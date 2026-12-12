/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalSurvival
import EmpiricalProcess.Donsker.PartialSumExamples
import EmpiricalProcess.Bracketing.Defs

/-!
# Random empirical processes: multivariate survival functions

van der Vaart and Wellner (2023), §3.13.3.2, Lemma 3.13.17 (p. 577) for `d ≥ 2`. The lemma is
stated for survival functions `θ : ℝ^d → [0, 1]`, but its proof (p. 578) covers only `d = 1`
(the case `d = 1` is in `EmpiricalProcess.Statistics.RandomEmpiricalSurvival`). This file proves
a corrected form for an arbitrary finite index set `ι` (so `ℝ^ι`, `d = #ι`).

## Setting

`θ(u) = ν_θ{s : u ≤ s}` (`ν_θ (Ici u)` for the coordinatewise order of `ι → ℝ`) for measures
`ν_θ` of mass at most one, concentrated on a box `[a, b]`. The local parameters `h` act through
`ev h : 𝒳 → ι → ℝ`, `1`-Lipschitz in each coordinate, and `η = η₀ + n^{-1/2} ev h`.

## Method

* **Envelope.** For `‖u' − u‖_∞ ≤ e` the orthants `{s ≥ u'}` and `{s ≥ u}` differ only on the
  union of the coordinate slabs `{s : |s_j − u_j| ≤ e}`, so
  `|θ(u') − θ(u)| ≤ ∑_j ν_{θ,j}[u_j − e, u_j + e]` with `ν_{θ,j}` the `j`-th marginal of `ν_θ`
  (`abs_measureReal_Ici_pi_sub_le`). This replaces the book's envelope `ν_θ[u − δ, u + δ]`
  (a box), which does not dominate the increments for `d ≥ 2`: for `ν = δ_{(0,10)}` the box
  around `u = 0` has mass `0` while `θ(u) − θ(u + δ) = 1`
  (`measureReal_Icc_lt_measureReal_Ici_sub_Ici_dirac`).
* **Condition (ii) and (iii)** of Theorem 3.13.9 for this envelope reduce to the one-dimensional
  conditions for each coordinate `(η₀_j, ev_j h, ν_{θ,j})`: the empirical process of a finite
  sum is controlled termwise (`tendsto_measure_sup_empProc_finset_sum`), and the `d = 1`
  results (`tendsto_measure_sup_empProc_survival_window`, and Lemma 3.13.19 through
  `exists_sqrt_mul_integral_envelope_le`) apply to each coordinate.
* **Condition (i)** by the mixture representation `θ(u) = ∫ 1{u ≤ s} dν_θ(s)` as for `d = 1`,
  with the countable VC class of indicators of the lower orthants `{u ≤ q}`, `q ∈ ℚ^ι`
  (`isVCSubgraph_range_indicator_Iic_pi`, from the bound `#ι` on the VC-dimension of lower
  orthants), and the `L₂(P)` bound by the coordinate slabs.

## Main results

* `abs_measureReal_Ici_pi_sub_le`: the slab envelope inequality.
* `tendsto_measure_sup_empProc_survival_pi_comp_sub`: condition (i) of Theorem 3.13.9.
* `tendsto_measure_sup_empProc_survival_pi`: **Lemma 3.13.17 for `ℝ^ι`** with condition (i) and
  the coordinatewise condition (ii) as hypotheses (any sample).
* `tendsto_measure_sup_empProc_survival_pi_of_iid`: **Lemma 3.13.17 for `ℝ^ι`**, i.i.d. sample,
  without those hypotheses.
* Non-vacuity, `d = 2`: `tendsto_measure_sup_empProc_survival_pi_uniform` (uniform law on
  `[0, 1]²`, all probability measures `ν_θ` on `[1/4, 3/4]²`).
* Book error and necessity: `measureReal_Icc_lt_measureReal_Ici_sub_Ici_dirac` (the displayed
  identity of the proof fails for `d = 2`),
  `tendsto_sqrt_mul_integral_envelope_atTop_of_degenerate` (there are a degenerate coordinate,
  a single survival function and local parameters, with `h₀ = 0 ∈ K`, for which condition (iii)
  of Theorem 3.13.9 fails for every envelope).

## Hypotheses: deviations from the book

The hypotheses are made for **each coordinate** `j`: `η₀_j(X₁)` has a Lebesgue density `f_j`
continuous at every point of `[a_j, b_j]`, and for each local parameter `h₀` the conditional law
of `ev_j h₀ (X₁)` given `η₀_j(X₁) = s` is weakly continuous at every `s ∈ [a_j, b_j]`. They are
made in place of the joint hypotheses of the book (a density of `η₀(X₁)` on `ℝ^d`, stated only
in the text before the lemma; continuity of the conditional law of `h₀(X₁)` given
`η₀(X₁) = s ∈ ℝ^d`), and are not implied by them in general. No joint density of `η₀(X₁)` on
`ℝ^ι` is needed. Further, `ev h` is essentially bounded for `h ∈ ⋃ 𝒦` (`hevb`), and the
`ν_θ` are concentrated on the closed box `[a, b]` (the book: `(a, b)`).

There are a degenerate coordinate, a single survival function and local parameters (with
`h₀ = 0 ∈ K`) for which condition (iii) of Theorem 3.13.9 fails for every envelope
(`tendsto_sqrt_mul_integral_envelope_atTop_of_degenerate`), so a hypothesis on the other
coordinate alone does not make the route through Theorem 3.13.9 work.

## Not formalized

That the conclusion itself fails without the coordinatewise hypotheses: this needs a lower bound
for the law of `𝔾ₙ 1{η₀,₁ ≤ c}` (a central limit theorem lower bound), not used here.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-- An indicator with values in `{0, 1}` has absolute value at most one. -/
private theorem abs_indicator_one_le {α : Type*} (s : Set α) (u : α) :
    |s.indicator (1 : α → ℝ) u| ≤ 1 := by
  by_cases hu : u ∈ s
  · rw [indicator_of_mem hu]; simp
  · rw [indicator_of_notMem hu]; simp

/-! ### Integration in a general parameter -/

section Reduction

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {S : Type*} [MeasurableSpace S]

/-- `𝔾ₙ` commutes with integration in a parameter `s` ranging over a measurable space: for a
bounded jointly measurable kernel `k(z, s)` and a finite measure `ν`,
`𝔾ₙ(∫ k(·, s) dν(s)) = ∫ 𝔾ₙ k(·, s) dν(s)` (Fubini). -/
theorem empProc_integral_param_eq [IsFiniteMeasure P] {ν : Measure S} [IsFiniteMeasure ν]
    {k : 𝒳 → S → ℝ} (hk : Measurable (Function.uncurry k)) {C : ℝ}
    (hkC : ∀ z s, |k z s| ≤ C) {n : ℕ} (y : Fin n → 𝒳) :
    empProc P (fun z => ∫ s, k z s ∂ν) y = ∫ s, empProc P (fun z => k z s) y ∂ν := by
  have hint : Integrable (Function.uncurry k) (P.prod ν) :=
    Integrable.of_bound hk.aestronglyMeasurable C (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hkC p.1 p.2)
  have hks : ∀ z, Integrable (k z) ν := fun z =>
    Integrable.of_bound (hk.comp measurable_prodMk_left).aestronglyMeasurable C
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hkC z s)
  have hPs : Integrable (fun s => ∫ z, k z s ∂P) ν := hint.integral_prod_right
  simp only [empProc]
  rw [integral_const_mul, integral_finsetSum (μ := ν) Finset.univ
    (f := fun i a => k (y i) a - ∫ z, k z a ∂P) fun i _ => (hks (y i)).sub hPs]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (hks _) hPs]
  congr 1
  exact integral_integral_swap hint

/-- **Reduction to a single parameter**: if `|𝔾ₙ(∫ k(·, s) dν(s))| > x` for a measure `ν` of
mass at most one on a measurable space, then `|𝔾ₙ k(·, s)| > x` for some `s`. -/
theorem exists_lt_abs_empProc_of_lt_abs_empProc_integral_param [IsFiniteMeasure P]
    {ν : Measure S} [IsFiniteMeasure ν] (hν1 : ν univ ≤ 1) {k : 𝒳 → S → ℝ}
    (hk : Measurable (Function.uncurry k)) {C : ℝ} (hkC : ∀ z s, |k z s| ≤ C) {n : ℕ}
    (y : Fin n → 𝒳) {x : ℝ} (hx : 0 ≤ x)
    (h : x < |empProc P (fun z => ∫ s, k z s ∂ν) y|) :
    ∃ s, x < |empProc P (fun z => k z s) y| := by
  by_contra hcon
  push Not at hcon
  rw [empProc_integral_param_eq hk hkC y] at h
  have hν1' : ν.real univ ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν1)
  have := norm_integral_le_of_norm_le_const (μ := ν) (C := x)
    (f := fun s => empProc P (fun z => k z s) y)
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hcon s)
  rw [Real.norm_eq_abs] at this
  nlinarith [measureReal_nonneg (μ := ν) (s := univ)]

end Reduction

/-! ### Orthants: approximation, pointwise bounds, measurability, VC -/

section Orthant

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Rational points strictly above `t` in every coordinate, converging to `t`. -/
theorem exists_seq_pi_rat_gt_tendsto (t : ι → ℝ) :
    ∃ q : ℕ → ι → ℚ, (∀ k j, t j < q k j) ∧
      ∀ j, Tendsto (fun k => (q k j : ℝ)) atTop (𝓝 (t j)) := by
  choose q hq hlim using fun j => exists_seq_rat_gt_tendsto (t j)
  exact ⟨fun k j => q j k, fun k j => hq j k, hlim⟩

/-- Indicators of the lower orthants `{u ≤ rₖ}` with `rₖ ↓ t` strictly in every coordinate
converge pointwise to the indicator of `{u ≤ t}`. -/
theorem tendsto_indicator_Iic_pi_of_gt {r : ℕ → ι → ℝ} {t : ι → ℝ}
    (hr : ∀ j, Tendsto (fun k => r k j) atTop (𝓝 (t j))) (hrt : ∀ k j, t j < r k j)
    (u : ι → ℝ) :
    Tendsto (fun k => (Iic (r k)).indicator (1 : (ι → ℝ) → ℝ) u) atTop
      (𝓝 ((Iic t).indicator 1 u)) := by
  by_cases hu : u ≤ t
  · refine tendsto_const_nhds.congr fun k => ?_
    rw [indicator_of_mem (show u ∈ Iic t from hu),
      indicator_of_mem (show u ∈ Iic (r k) from fun j => (hu j).trans (hrt k j).le)]
  · rw [indicator_of_notMem (show u ∉ Iic t from hu)]
    obtain ⟨j, hj⟩ : ∃ j, t j < u j := by
      by_contra hcon
      push Not at hcon
      exact hu hcon
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hr j).eventually (gt_mem_nhds hj)] with k hk
    rw [indicator_of_notMem (show u ∉ Iic (r k) from fun h' => not_le.2 hk (h' j))]

/-- The union of the coordinate slabs `{u : u_j ∈ [q_j − c, q_j + c]}`. -/
def coordSlabs (q : ι → ℝ) (c : ℝ) : Set (ι → ℝ) :=
  ⋃ j, {u | u j ∈ Icc (q j - c) (q j + c)}

theorem measurableSet_coordSlabs (q : ι → ℝ) (c : ℝ) : MeasurableSet (coordSlabs q c) :=
  MeasurableSet.iUnion fun j => measurable_pi_apply j measurableSet_Icc

/-- If `‖a − b‖_∞ ≤ c`, the indicators of the lower orthant `{u ≤ q}` at `a` and `b` differ
only when `b` lies in a coordinate slab of half-width `c` around `q`. -/
theorem abs_indicator_Iic_pi_sub_le {a b q : ι → ℝ} {c : ℝ} (h : ∀ j, |a j - b j| ≤ c) :
    |(Iic q).indicator (1 : (ι → ℝ) → ℝ) a - (Iic q).indicator 1 b| ≤
      (coordSlabs q c).indicator 1 b := by
  have h0 : (0 : ℝ) ≤ (coordSlabs q c).indicator 1 b :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hslab : ∀ j, b j ∈ Icc (q j - c) (q j + c) →
      (coordSlabs q c).indicator (1 : (ι → ℝ) → ℝ) b = 1 :=
    fun j hj => indicator_of_mem (mem_iUnion.2 ⟨j, hj⟩) _
  have hex : ∀ v : ι → ℝ, ¬ v ≤ q → ∃ j, q j < v j := fun v hv => by
    by_contra hcon
    push Not at hcon
    exact hv hcon
  by_cases ha : a ≤ q <;> by_cases hb : b ≤ q
  · rw [indicator_of_mem (show a ∈ Iic q from ha), indicator_of_mem (show b ∈ Iic q from hb)]
    simpa using h0
  · obtain ⟨j, hj⟩ := hex b hb
    have := abs_le.1 (h j)
    rw [indicator_of_mem (show a ∈ Iic q from ha),
      indicator_of_notMem (show b ∉ Iic q from hb)]
    simp only [Pi.one_apply, sub_zero, abs_one]
    exact (hslab j ⟨by linarith, by linarith [ha j]⟩).ge
  · obtain ⟨j, hj⟩ := hex a ha
    have := abs_le.1 (h j)
    rw [indicator_of_notMem (show a ∉ Iic q from ha),
      indicator_of_mem (show b ∈ Iic q from hb)]
    simp only [Pi.one_apply, zero_sub, abs_neg, abs_one]
    exact (hslab j ⟨by linarith, by linarith [hb j]⟩).ge
  · rw [indicator_of_notMem (show a ∉ Iic q from ha),
      indicator_of_notMem (show b ∉ Iic q from hb)]
    simpa using h0

/-- `{(u, s) : u ≤ s}` is measurable in `(ι → ℝ) × (ι → ℝ)`. -/
theorem measurableSet_setOf_fst_le_snd_pi :
    MeasurableSet {p : (ι → ℝ) × (ι → ℝ) | p.1 ≤ p.2} := by
  have : {p : (ι → ℝ) × (ι → ℝ) | p.1 ≤ p.2} = ⋂ j, {p | p.1 j ≤ p.2 j} := by
    ext p; simp [Pi.le_def]
  rw [this]
  exact MeasurableSet.iInter fun j => measurableSet_le
    ((measurable_pi_apply j).comp measurable_fst) ((measurable_pi_apply j).comp measurable_snd)

/-- The multivariate survival function `u ↦ ν{s : u ≤ s}` of a finite measure is measurable. -/
theorem measurable_measureReal_Ici_pi (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν] :
    Measurable fun u : ι → ℝ => ν.real (Ici u) :=
  (measurable_measure_prodMk_left (ν := ν) measurableSet_setOf_fst_le_snd_pi).ennreal_toReal

/-- The indicators of the lower orthants `{u ≤ t}` of `ℝ^ι` form a VC-subgraph class. -/
theorem isVCSubgraph_range_indicator_Iic_pi :
    IsVCSubgraph (range fun t : ι → ℝ => (Iic t).indicator (1 : (ι → ℝ) → ℝ)) := by
  have hvc : IsVCClass (range (lowerOrthant : (ι → ℝ) → Set (ι → ℝ))) :=
    ⟨Fintype.card ι, fun s hs => card_le_of_shatters_lowerOrthant hs⟩
  refine (isVCSubgraph_indicatorClass hvc).mono ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨lowerOrthant t, ⟨t, rfl⟩, rfl⟩

/-- `∫ 1{u ≤ s} dν(s) = ν{s : u ≤ s}` on `ℝ^ι`. -/
theorem integral_indicator_Iic_pi_param (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν]
    (u : ι → ℝ) : ∫ s, (Iic s).indicator (1 : (ι → ℝ) → ℝ) u ∂ν = ν.real (Ici u) := by
  have : (fun s => (Iic s).indicator (1 : (ι → ℝ) → ℝ) u) = (Ici u).indicator 1 := by
    funext s
    by_cases h : u ≤ s
    · rw [indicator_of_mem (show u ∈ Iic s from h), indicator_of_mem (show s ∈ Ici u from h)]
      rfl
    · rw [indicator_of_notMem (show u ∉ Iic s from h),
        indicator_of_notMem (show s ∉ Ici u from h)]
  rw [this, integral_indicator_one measurableSet_Ici]

/-- `s ↦ 1{u ≤ s}` is integrable for a finite measure on `ℝ^ι`. -/
theorem integrable_indicator_Iic_pi_param (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν]
    (u : ι → ℝ) : Integrable (fun s => (Iic s).indicator (1 : (ι → ℝ) → ℝ) u) ν := by
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs]; exact abs_indicator_one_le _ _)
  have : (fun s => (Iic s).indicator (1 : (ι → ℝ) → ℝ) u) = (Ici u).indicator 1 := by
    funext s
    by_cases h : u ≤ s
    · rw [indicator_of_mem (show u ∈ Iic s from h), indicator_of_mem (show s ∈ Ici u from h)]
      rfl
    · rw [indicator_of_notMem (show u ∉ Iic s from h),
        indicator_of_notMem (show s ∉ Ici u from h)]
  rw [this]
  exact (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `(z, s) ↦ 1{g(z) ≤ s}` is jointly measurable for `g : 𝒳 → ℝ^ι`. -/
theorem measurable_indicator_Iic_pi_param {g : 𝒳 → ι → ℝ} (hg : Measurable g) :
    Measurable fun p : 𝒳 × (ι → ℝ) => (Iic p.2).indicator (1 : (ι → ℝ) → ℝ) (g p.1) := by
  have : (fun p : 𝒳 × (ι → ℝ) => (Iic p.2).indicator (1 : (ι → ℝ) → ℝ) (g p.1)) =
      fun p => if g p.1 ≤ p.2 then 1 else 0 := by
    funext p; simp [indicator_apply]
  rw [this]
  exact Measurable.ite (measurableSet_setOf_fst_le_snd_pi.preimage
    ((hg.comp measurable_fst).prodMk measurable_snd)) measurable_const measurable_const

end Orthant

/-! ### The slab envelope -/

section Envelope

variable {ι : Type*} [Fintype ι]

/-- **The envelope inequality for multivariate survival functions** (a corrected form of the
envelope in the proof of van der Vaart and Wellner (2023), Lemma 3.13.17, p. 578): for a finite
measure `ν` on `ℝ^ι` and `|u'_j − u_j| ≤ e` for all `j`,
`|ν{s ≥ u'} − ν{s ≥ u}| ≤ ∑_j ν_j[u_j − e, u_j + e]`, with `ν_j` the `j`-th marginal. The
book's envelope `ν[u − e, u + e]` (a box) is too small for `#ι ≥ 2`: for `ν = δ_{(0,10)}` on
`ℝ²` and `u = 0`, `e = 1`, the box has mass `0` while `ν{s ≥ u} − ν{s ≥ u + e} = 1`
(`measureReal_Icc_lt_measureReal_Ici_sub_Ici_dirac`). -/
theorem abs_measureReal_Ici_pi_sub_le {ν : Measure (ι → ℝ)} [IsFiniteMeasure ν]
    {u u' : ι → ℝ} {e : ℝ} (h : ∀ j, |u' j - u j| ≤ e) :
    |ν.real (Ici u') - ν.real (Ici u)| ≤
      ∑ j, (ν.map fun s => s j).real (Icc (u j - e) (u j + e)) := by
  set T : Set (ι → ℝ) := ⋃ j, (fun s => s j) ⁻¹' Icc (u j - e) (u j + e) with hT
  have hex : ∀ v w : ι → ℝ, ¬ v ≤ w → ∃ j, w j < v j := fun v w hv => by
    by_contra hcon
    push Not at hcon
    exact hv hcon
  have h1 : Ici u' \ Ici u ⊆ T := by
    rintro s ⟨hs, hs'⟩
    obtain ⟨j, hj⟩ := hex u s hs'
    have := abs_le.1 (h j)
    exact mem_iUnion.2 ⟨j, ⟨by linarith [hs j], by linarith⟩⟩
  have h2 : Ici u \ Ici u' ⊆ T := by
    rintro s ⟨hs, hs'⟩
    obtain ⟨j, hj⟩ := hex u' s hs'
    have := abs_le.1 (h j)
    exact mem_iUnion.2 ⟨j, ⟨by linarith [hs j], by linarith⟩⟩
  have hTle : ν.real T ≤ ∑ j, (ν.map fun s => s j).real (Icc (u j - e) (u j + e)) := by
    refine (measureReal_iUnion_fintype_le _).trans (le_of_eq (Finset.sum_congr rfl
      fun j _ => ?_))
    rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_pi_apply j)
      measurableSet_Icc]
  have hd1 : ν.real (Ici u') - ν.real (Ici u) ≤ ν.real T :=
    (le_measureReal_sdiff).trans (measureReal_mono h1)
  have hd2 : ν.real (Ici u) - ν.real (Ici u') ≤ ν.real T :=
    (le_measureReal_sdiff).trans (measureReal_mono h2)
  rw [abs_le]
  constructor <;> linarith

end Envelope

/-! ### Condition (i) of Theorem 3.13.9 -/

section ConditionI

variable {ι : Type*} [Fintype ι] {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

/-- **Condition (i) of Theorem 3.13.9 for multivariate survival functions** (van der Vaart and
Wellner (2023), proof of Lemma 3.13.17, p. 578, for `ℝ^ι`), for an i.i.d. sample with law
`P = μ ∘ X₀⁻¹`: let `η₀ : 𝒳 → ℝ^ι` be measurable with each coordinate law `P ∘ η₀,ⱼ⁻¹`
absolutely continuous with respect to Lebesgue measure, and let `gₙ : 𝒳 → ℝ^ι` be measurable
with `max_j |gₙ,ⱼ − η₀,ⱼ| ≤ cₙ` `P`-almost everywhere, `cₙ → 0`. Then, uniformly over all
survival functions `θ(u) = ν_θ{s : u ≤ s}` of measures `ν_θ` of mass at most one,
`sup_θ |𝔾ₙ(θ ∘ gₙ − θ ∘ η₀)| → 0` in outer probability.

The family `Θ` is arbitrary. As for `d = 1`
(`tendsto_measure_sup_empProc_survival_comp_sub`), the mixture representation
`θ(u) = ∫ 1{u ≤ s} dν_θ(s)` reduces the supremum to the lower-orthant indicators `1{· ≤ q}`,
`q ∈ ℚ^ι`, a countable VC class (`isVCSubgraph_range_indicator_Iic_pi`), to which Lemma 3.13.14
(`RandomEmpirical.tendsto_measure_sup_empProc_comp_of_uniformEntropy`) applies; the `L₂(P)`
condition follows from the bound of the increments by the coordinate slabs
(`abs_indicator_Iic_pi_sub_le`) and the absolute continuity of each coordinate. -/
theorem tendsto_measure_sup_empProc_survival_pi_comp_sub [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {η₀ : 𝒳 → ι → ℝ} (hη₀ : Measurable η₀)
    (hac : ∀ j, (μ.map (X 0)).map (fun z => η₀ z j) ≪ volume) {g : ℕ → 𝒳 → ι → ℝ}
    (hg : ∀ n, Measurable (g n)) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hgc : ∀ n, ∀ᵐ z ∂(μ.map (X 0)), ∀ j, |g n z j - η₀ z j| ≤ c n)
    {Θ : Type*} (ν : Θ → Measure (ι → ℝ)) [∀ θ, IsFiniteMeasure (ν θ)]
    (hν1 : ∀ θ, ν θ univ ≤ 1) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ, x < |empProc (μ.map (X 0))
      ((fun z ↦ (ν θ).real (Ici (g n z))) - fun z ↦ (ν θ).real (Ici (η₀ z)))
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P := inferInstance
  set Φ : Set ((ι → ℝ) → ℝ) :=
    range fun q : ι → ℚ => (Iic fun j => (q j : ℝ)).indicator (1 : (ι → ℝ) → ℝ) with hΦ
  have hΦm : ∀ φ ∈ Φ, Measurable φ := by
    rintro _ ⟨q, rfl⟩; exact measurable_const.indicator measurableSet_Iic
  have hΦb : ∀ φ ∈ Φ, ∀ u, |φ u| ≤ (fun _ : ι → ℝ => (1 : ℝ)) u := by
    rintro _ ⟨q, rfl⟩ u; exact abs_indicator_one_le _ _
  have hΦvc : IsVCSubgraph Φ := isVCSubgraph_range_indicator_Iic_pi.mono (by
    rintro _ ⟨q, rfl⟩; exact ⟨fun j => (q j : ℝ), rfl⟩)
  have hone := RandomEmpirical.eLpNorm_one_two_eq_one P
  have hmain := RandomEmpirical.tendsto_measure_sup_empProc_comp_of_uniformEntropy hX hind hid
    (countable_range _) hΦm (env := fun _ => 1) measurable_const (fun _ => zero_le_one) hΦb
    (tendsto_uniformEntropyIntegral_of_isVCClass hΦvc hΦm measurable_const hΦb) hη₀ hg
    (show eLpNorm (fun _ : 𝒳 => (1 : ℝ)) 2 P ≠ ⊤ by rw [hone]; exact ENNReal.one_ne_top)
    (C := 1)
    (fun n => show eLpNorm (fun _ : 𝒳 => (1 : ℝ)) 2 P ≤ ENNReal.ofReal 1 by
      rw [hone, ENNReal.ofReal_one])
    (fun ε hε => RandomEmpirical.tendsto_lintegral_indicator_sq measurable_const (by simp) hε)
    ?_ hx
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmain
      (fun _ => zero_le) fun n => measure_mono ?_
    rintro ω ⟨θ, hθ⟩
    set y : Fin n → 𝒳 := fun i => X i ω
    set k : 𝒳 → (ι → ℝ) → ℝ := fun z s =>
      (Iic s).indicator (1 : (ι → ℝ) → ℝ) (g n z) - (Iic s).indicator 1 (η₀ z) with hk
    have hkm : Measurable (Function.uncurry k) :=
      (measurable_indicator_Iic_pi_param (hg n)).sub (measurable_indicator_Iic_pi_param hη₀)
    have hkb : ∀ z s, |k z s| ≤ 2 := fun z s =>
      abs_sub_le_two_of_abs_le_one (abs_indicator_one_le _ _) (abs_indicator_one_le _ _)
    have hfun : ((fun z ↦ (ν θ).real (Ici (g n z))) - fun z ↦ (ν θ).real (Ici (η₀ z))) =
        fun z => ∫ s, k z s ∂(ν θ) := by
      funext z
      rw [Pi.sub_apply, integral_sub (integrable_indicator_Iic_pi_param _ _)
        (integrable_indicator_Iic_pi_param _ _), integral_indicator_Iic_pi_param,
        integral_indicator_Iic_pi_param]
    rw [hfun] at hθ
    obtain ⟨s, hs⟩ :=
      exists_lt_abs_empProc_of_lt_abs_empProc_integral_param (hν1 θ) hkm hkb y hx.le hθ
    obtain ⟨q, hq, hql⟩ := exists_seq_pi_rat_gt_tendsto s
    obtain ⟨j, hj⟩ := (eventually_lt_abs_empProc_of_tendsto (P := P)
      (f := fun j => (Iic fun i => ((q j i : ℚ) : ℝ)).indicator (1 : (ι → ℝ) → ℝ) ∘ g n -
        (Iic fun i => ((q j i : ℚ) : ℝ)).indicator (1 : (ι → ℝ) → ℝ) ∘ η₀)
      (fun j => (((measurable_const.indicator measurableSet_Iic).comp (hg n)).sub
        ((measurable_const.indicator measurableSet_Iic).comp hη₀)).aestronglyMeasurable)
      (C := 2) (fun j z => abs_sub_le_two_of_abs_le_one (abs_indicator_one_le _ _)
        (abs_indicator_one_le _ _))
      (fun z => (tendsto_indicator_Iic_pi_of_gt (r := fun k i => ((q k i : ℚ) : ℝ)) hql hq
        (g n z)).sub (tendsto_indicator_Iic_pi_of_gt (r := fun k i => ((q k i : ℚ) : ℝ)) hql
        hq (η₀ z))) y hs).exists
    exact ⟨_, ⟨q j, rfl⟩, hj⟩
  · intro ε hε
    set m : ℝ := (Fintype.card ι : ℝ) + 1 with hm
    have hm0 : 0 < m := by positivity
    have hε' : ENNReal.ofReal (ε ^ 2 / m) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    choose δ hδ hI using fun j => exists_pos_forall_measure_Icc_lt (hac j) hε'
    filter_upwards [Filter.eventually_all.2 fun j =>
      hc.eventually (gt_mem_nhds (half_pos (hδ j)))] with n hn
    rintro _ ⟨q, rfl⟩
    refine eLpNorm_lt_of_abs_le_indicator
      ((((measurable_const.indicator measurableSet_Iic).comp (hg n)).sub
        ((measurable_const.indicator measurableSet_Iic).comp hη₀)).aestronglyMeasurable)
      (s := η₀ ⁻¹' coordSlabs (fun j => (q j : ℝ)) (c n))
      (hη₀ (measurableSet_coordSlabs _ _)) ((hgc n).mono fun z hz => ?_) hε ?_
    · exact abs_indicator_Iic_pi_sub_le hz
    · have hpre : η₀ ⁻¹' coordSlabs (fun j => (q j : ℝ)) (c n) =
          ⋃ j, (fun z => η₀ z j) ⁻¹' Icc ((q j : ℝ) - c n) ((q j : ℝ) + c n) := by
        ext z; simp [coordSlabs]
      have hj : ∀ j, P ((fun z => η₀ z j) ⁻¹' Icc ((q j : ℝ) - c n) ((q j : ℝ) + c n)) ≤
          ENNReal.ofReal (ε ^ 2 / m) := fun j => by
        rw [← Measure.map_apply (show Measurable fun z => η₀ z j from
          (measurable_pi_apply j).comp hη₀) measurableSet_Icc]
        exact (hI j _ _ (by linarith [hn j])).le
      rw [hpre]
      calc P (⋃ j, (fun z => η₀ z j) ⁻¹' Icc ((q j : ℝ) - c n) ((q j : ℝ) + c n))
          ≤ ∑ j, P ((fun z => η₀ z j) ⁻¹' Icc ((q j : ℝ) - c n) ((q j : ℝ) + c n)) :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _j : ι, ENNReal.ofReal (ε ^ 2 / m) := Finset.sum_le_sum fun j _ => hj j
        _ = ENNReal.ofReal (Fintype.card ι * (ε ^ 2 / m)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ < ENNReal.ofReal (ε ^ 2) := by
            rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
            rw [mul_div_assoc', div_lt_iff₀ hm0, hm]
            nlinarith [sq_pos_of_pos hε]

end ConditionI

/-! ### Finite sums of envelopes -/

section Sum

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

/-- **The empirical process of a finite sum, uniformly in a parameter**: if for every term
`sup_θ |𝔾ₙ F_{j,n,θ}| → 0` in outer probability, then `sup_θ |𝔾ₙ ∑_j F_{j,n,θ}| → 0`. -/
theorem tendsto_measure_sup_empProc_finset_sum {α : Type*} (s : Finset α) {Θ : Type*}
    {F : α → ℕ → Θ → 𝒳 → ℝ} (hFi : ∀ j ∈ s, ∀ n θ, Integrable (F j n θ) P)
    (hF : ∀ j ∈ s, ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ θ,
      x < |empProc P (F j n θ) (fun i : Fin n => X i ω)|}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ,
      x < |empProc P (fun z => ∑ j ∈ s, F j n θ z) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set m : ℝ := (s.card : ℝ) + 1 with hm
  have hm0 : 0 < m := by positivity
  have hx' : 0 < x / m := div_pos hx hm0
  have hsum := tendsto_finsetSum s fun j hj => hF j hj (x / m) hx'
  simp only [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => ?_
  refine (measure_mono ?_).trans (measure_biUnion_finset_le s _)
  rintro ω ⟨θ, hθ⟩
  have hfun : (fun z => ∑ j ∈ s, F j n θ z) = ∑ j ∈ s, F j n θ := by
    funext z; simp [Finset.sum_apply]
  rw [hfun, empProc_finset_sum P s (fun j hj => hFi j hj n θ)] at hθ
  by_contra hcon
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hcon
  have hle : |∑ j ∈ s, empProc P (F j n θ) (fun i : Fin n => X i ω)| ≤ s.card * (x / m) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj => hcon j hj θ).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]))
  have : (s.card : ℝ) * (x / m) < x := by
    rw [mul_div_assoc', div_lt_iff₀ hm0, hm]; nlinarith
  linarith

end Sum

/-! ### Lemma 3.13.17 for `ℝ^ι` -/

section Lemma

open Metric

variable {ι : Type*} [Fintype ι] {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

omit [Fintype ι] in
/-- A marginal has the same total mass. -/
theorem map_eval_univ_le (ν : Measure (ι → ℝ)) (j : ι) :
    (ν.map fun s => s j) univ ≤ ν univ := by
  rw [Measure.map_apply (measurable_pi_apply j) MeasurableSet.univ, preimage_univ]

omit [Fintype ι] in
/-- A measure concentrated on the box `[a, b]` has `j`-th marginal concentrated on
`[a_j, b_j]`. -/
theorem map_eval_compl_Icc_eq_zero {ν : Measure (ι → ℝ)} {a b : ι → ℝ}
    (h : ν (Icc a b)ᶜ = 0) (j : ι) : (ν.map fun s => s j) (Icc (a j) (b j))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_pi_apply j) measurableSet_Icc.compl]
  exact measure_mono_null (show (fun s : ι → ℝ => s j) ⁻¹' (Icc (a j) (b j))ᶜ ⊆ (Icc a b)ᶜ from
    fun s hs hs' => hs ⟨hs'.1 j, hs'.2 j⟩) h

/-- `z ↦ ρ[U(z) − e, U(z) + e]` is integrable for finite `ρ` on `ℝ` and measurable `U`. -/
theorem integrable_measureReal_Icc_sub_add_comp [IsFiniteMeasure P] {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] {U : 𝒳 → ℝ} (hU : Measurable U) (e : ℝ) :
    Integrable (fun z => ρ.real (Icc (U z - e) (U z + e))) P := by
  rcases le_or_gt 0 e with he | he
  · refine Integrable.of_bound ((measurable_measureReal_Icc_sub_add (ν := ρ) he).comp
      hU).aestronglyMeasurable (ρ.real univ) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  · have : ∀ z, Icc (U z - e) (U z + e) = ∅ := fun z => Icc_eq_empty (by linarith)
    simp only [this, measureReal_empty]
    exact integrable_zero _ _ _

/-- **Lemma 3.13.17 for `ℝ^ι`** (van der Vaart and Wellner (2023), p. 577, stated there for
`θ : ℝ^d → [0, 1]` with a proof only for `d = 1`), with condition (i) of Theorem 3.13.9 and the
coordinatewise form of condition (ii) as hypotheses. Let `Θ` be a family of survival functions
`θ(u) = ν_θ{s : u ≤ s}` on `ℝ^ι` of subprobability measures `ν_θ` concentrated on the box
`[a, b]`. For each coordinate `j`, let `η₀,ⱼ(X₁)` have a Lebesgue density `f_j` continuous at
every point of `[a_j, b_j]`, and for each local parameter `h₀ ∈ ⋃ 𝒦` let the conditional law
`κ_{h₀,j}` of `ev_j h₀ (X₁)` given `η₀,ⱼ(X₁) = s` be weakly continuous at every point of
`[a_j, b_j]`. Let the local parameters `ĥₙ` (the book's `√n(η̂ₙ − η₀)`) be asymptotically
concentrated on the compacta `𝒦`. Then `sup_θ |𝔾ₙ(θ(η₀ + n^{-1/2}ĥₙ) − θ(η₀))| → 0` in outer
probability.

The proof applies Theorem 3.13.9 (`RandomEmpirical.tendsto_measure_sup_empProc_of_tight`) with
the slab envelope `F_{n,θ,h₀,δ} = ∑_j ν_{θ,j}[Uⱼ − δ/√n, Uⱼ + δ/√n]`, `U = η₀ + h₀/√n`
(`abs_measureReal_Ici_pi_sub_le`), in place of the book's box envelope, which fails for
`#ι ≥ 2` (`measureReal_Icc_lt_measureReal_Ici_sub_Ici_dirac`). Condition (ii) for this
envelope follows from its coordinatewise form `hii` (`tendsto_measure_sup_empProc_finset_sum`),
and condition (iii) from the case `d = 1` for each coordinate
(`exists_sqrt_mul_integral_envelope_le`, through Lemma 3.13.19).

Deviations from the book: the hypotheses on the law of `(η₀(X₁), h₀(X₁))` are made for each
coordinate (densities of the marginals `η₀,ⱼ(X₁)`, conditional laws of `ev_j h₀(X₁)` given
`η₀,ⱼ(X₁)`), in place of the joint hypotheses of the book (a density of `η₀(X₁)` on `ℝ^d`,
stated only in the text before the lemma; continuity of the conditional law of `h₀(X₁)` given
`η₀(X₁) = s ∈ ℝ^d`), and not implied by them in general; no joint density on `ℝ^ι` is assumed.
The other deviations are those of the case `d = 1` (`tendsto_measure_sup_empProc_survival`):
asymptotic tightness on `𝒦`; a pseudometric parameter space acting through `ev`, `1`-Lipschitz
in each coordinate, with `ev h` essentially bounded (`hevb`); `ν_θ` concentrated on the closed
box `[a, b]` (the book: `(a, b)`); `Θ` arbitrary; no independence of the sample is
assumed. -/
theorem tendsto_measure_sup_empProc_survival_pi [IsProbabilityMeasure P] {η₀ : 𝒳 → ι → ℝ}
    (hη₀ : Measurable η₀) {f : ι → ℝ → ℝ} (hfm : ∀ j, Measurable (f j))
    (hf0 : ∀ j s, 0 ≤ f j s) {a b : ι → ℝ}
    (hfK : ∀ j, ∀ s ∈ Icc (a j) (b j), ContinuousAt (f j) s) {H : Type*} [PseudoMetricSpace H]
    {ev : H → 𝒳 → ι → ℝ} (hevm : ∀ h, Measurable (ev h))
    (hevL : ∀ h h' z j, |ev h z j - ev h' z j| ≤ dist h h')
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K)
    (hevb : ∀ h ∈ ⋃₀ 𝒦, ∃ M, ∀ᵐ z ∂P, ∀ j, |ev h z j| ≤ M)
    (κ : H → ι → Kernel ℝ ℝ) [∀ h j, IsMarkovKernel (κ h j)]
    (hlaw : ∀ h ∈ ⋃₀ 𝒦, ∀ j, P.map (fun z ↦ (η₀ z j, ev h z j)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f j s)) ⊗ₘ κ h j)
    (hκ : ∀ h ∈ ⋃₀ 𝒦, ∀ j, ∀ s ∈ Icc (a j) (b j), IsWeaklyContinuousAt (κ h j) s)
    {Θ : Type*} (ν : Θ → Measure (ι → ℝ)) [∀ θ, IsFiniteMeasure (ν θ)]
    (hν1 : ∀ θ, ν θ univ ≤ 1) (hνab : ∀ θ, ν θ (Icc a b)ᶜ = 0) {hh : ℕ → Ω → H}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    (hi : ∀ h₀ ∈ ⋃₀ 𝒦, ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ θ,
      x < |empProc P ((fun z ↦ (ν θ).real (Ici fun j => η₀ z j +
        (Real.sqrt n)⁻¹ * ev h₀ z j)) - fun z ↦ (ν θ).real (Ici (η₀ z)))
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0))
    (hii : ∀ h₀ ∈ ⋃₀ 𝒦, ∀ j, ∀ δ : ℝ, 0 < δ → ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ =>
      μ {ω | ∃ θ, x < |empProc P (fun z ↦ ((ν θ).map fun s => s j).real
        (Icc (η₀ z j + (Real.sqrt n)⁻¹ * ev h₀ z j - δ * (Real.sqrt n)⁻¹)
          (η₀ z j + (Real.sqrt n)⁻¹ * ev h₀ z j + δ * (Real.sqrt n)⁻¹)))
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ,
      x < |empProc P ((fun z ↦ (ν θ).real (Ici fun j => η₀ z j +
        (Real.sqrt n)⁻¹ * ev (hh n ω) z j)) - fun z ↦ (ν θ).real (Ici (η₀ z)))
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have hcoord : ∀ j, Measurable fun z => η₀ z j := fun j => (measurable_pi_apply j).comp hη₀
  have hevj : ∀ h j, Measurable fun z => ev h z j :=
    fun h j => (measurable_pi_apply j).comp (hevm h)
  have hU : ∀ (n : ℕ) h j, Measurable fun z => η₀ z j + (Real.sqrt n)⁻¹ * ev h z j :=
    fun n h j => (hcoord j).add (measurable_const.mul (hevj h j))
  have hwin : ∀ (n : ℕ) θ h j (δ : ℝ), Integrable (fun z => ((ν θ).map fun s => s j).real
      (Icc (η₀ z j + (Real.sqrt n)⁻¹ * ev h z j - δ * (Real.sqrt n)⁻¹)
        (η₀ z j + (Real.sqrt n)⁻¹ * ev h z j + δ * (Real.sqrt n)⁻¹))) P :=
    fun n θ h j δ => integrable_measureReal_Icc_sub_add_comp (hU n h j) _
  have hsurv : ∀ θ (V : 𝒳 → ι → ℝ), Measurable V →
      Integrable (fun z ↦ (ν θ).real (Ici (V z))) P := fun θ V hV ↦ by
    refine Integrable.of_bound ((measurable_measureReal_Ici_pi _).comp hV).aestronglyMeasurable
      ((ν θ).real univ) (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  refine RandomEmpirical.tendsto_measure_sup_empProc_of_tight
    (f := fun n θ h z ↦ (ν θ).real (Ici fun j => η₀ z j + (Real.sqrt n)⁻¹ * ev h z j))
    (f₀ := fun θ z ↦ (ν θ).real (Ici (η₀ z)))
    (fun n θ h ↦ hsurv θ _ (measurable_pi_iff.2 fun j => hU n h j))
    (fun θ ↦ hsurv θ _ hη₀) h𝒦 htight
    (F := fun n θ h₀ δ z ↦ ∑ j, ((ν θ).map fun s => s j).real
      (Icc (η₀ z j + (Real.sqrt n)⁻¹ * ev h₀ z j - δ * (Real.sqrt n)⁻¹)
        (η₀ z j + (Real.sqrt n)⁻¹ * ev h₀ z j + δ * (Real.sqrt n)⁻¹)))
    (fun n θ h₀ _ δ h hd z ↦ ?_)
    (fun n θ h₀ _ δ ↦ integrable_finsetSum _ fun j _ => hwin n θ h₀ j δ) hi
    (fun h₀ hh₀ δ hδ x hx ↦ tendsto_measure_sup_empProc_finset_sum Finset.univ
      (F := fun j (n : ℕ) θ z ↦ ((ν θ).map fun s => s j).real
        (Icc (η₀ z j + (Real.sqrt n)⁻¹ * ev h₀ z j - δ * (Real.sqrt n)⁻¹)
          (η₀ z j + (Real.sqrt n)⁻¹ * ev h₀ z j + δ * (Real.sqrt n)⁻¹)))
      (fun j _ n θ => hwin n θ h₀ j δ) (fun j _ x hx => hii h₀ hh₀ j δ hδ x hx) hx)
    (fun K hK ε hε ↦ ?_) hx
  · refine abs_measureReal_Ici_pi_sub_le (u := fun j => η₀ z j + (Real.sqrt n)⁻¹ * ev h₀ z j)
      (u' := fun j => η₀ z j + (Real.sqrt n)⁻¹ * ev h z j) fun j => ?_
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hevL h h₀ z j).trans hd.le)
      (inv_nonneg.2 (Real.sqrt_nonneg _))
  · have hK' : IsCompact K := h𝒦 K hK
    set m : ℝ := (Fintype.card ι : ℝ) + 1 with hm
    have hm0 : 0 < m := by positivity
    have hε' : 0 < ε / m := div_pos hε hm0
    have hj : ∀ j, ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ θ, ∀ h ∈ K,
        Real.sqrt n * ∫ z, ((ν θ).map fun s => s j).real
          (Icc (η₀ z j + (Real.sqrt n)⁻¹ * ev h z j - δ * (Real.sqrt n)⁻¹)
            (η₀ z j + (Real.sqrt n)⁻¹ * ev h z j + δ * (Real.sqrt n)⁻¹)) ∂P ≤ ε / m :=
      fun j => exists_sqrt_mul_integral_envelope_le (η₀ := fun z => η₀ z j) (hcoord j) (hfm j)
        (hf0 j) (hfK j) (ev := fun h z => ev h z j) (fun h => hevj h j)
        (fun h h' z => hevL h h' z j) hK'
        (fun h hh => (hevb h ⟨K, hK, hh⟩).imp fun M hM => hM.mono fun z hz => hz j)
        (fun h => κ h j) (fun h hh => hlaw h ⟨K, hK, hh⟩ j) (fun h hh => hκ h ⟨K, hK, hh⟩ j)
        (fun θ => (ν θ).map fun s => s j) (fun θ => (map_eval_univ_le _ j).trans (hν1 θ))
        (fun θ => map_eval_compl_Icc_eq_zero (hνab θ) j) (ε / m) hε'
    choose δs hδs hev using hj
    set D : Finset ℝ := insert 1 (Finset.univ.image δs) with hD
    have hDne : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    have hδpos : 0 < D.min' hDne := (Finset.lt_min'_iff _ _).2 fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact one_pos
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy; exact hδs j
    have hδle : ∀ j, D.min' hDne ≤ δs j := fun j => Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    refine ⟨D.min' hDne, hδpos, ?_⟩
    filter_upwards [Filter.eventually_all.2 hev] with n hn θ h₀ hh₀
    rw [integral_finsetSum _ fun j _ => hwin n θ h₀ j _, Finset.mul_sum]
    have hc0 : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    calc ∑ j, Real.sqrt n * ∫ z, ((ν θ).map fun s => s j).real
          (Icc (η₀ z j + (Real.sqrt n)⁻¹ * ev h₀ z j - D.min' hDne * (Real.sqrt n)⁻¹)
            (η₀ z j + (Real.sqrt n)⁻¹ * ev h₀ z j + D.min' hDne * (Real.sqrt n)⁻¹)) ∂P
        ≤ ∑ j, Real.sqrt n * ∫ z, ((ν θ).map fun s => s j).real
          (Icc (η₀ z j + (Real.sqrt n)⁻¹ * ev h₀ z j - δs j * (Real.sqrt n)⁻¹)
            (η₀ z j + (Real.sqrt n)⁻¹ * ev h₀ z j + δs j * (Real.sqrt n)⁻¹)) ∂P := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (integral_mono (hwin n θ h₀ j _) (hwin n θ h₀ j _) fun z => measureReal_mono
              (Icc_subset_Icc ?_ ?_)) (Real.sqrt_nonneg _)
          · linarith [mul_le_mul_of_nonneg_right (hδle j) hc0]
          · linarith [mul_le_mul_of_nonneg_right (hδle j) hc0]
      _ ≤ ∑ _j : ι, ε / m := Finset.sum_le_sum fun j _ => hn j θ h₀ hh₀
      _ = Fintype.card ι * (ε / m) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hm0, hm]; nlinarith

/-- **Lemma 3.13.17 for `ℝ^ι`** (van der Vaart and Wellner (2023), p. 577; the book states it
for `θ : ℝ^d → [0, 1]` but proves only `d = 1`), for an i.i.d. sample `X₁, X₂, …` with law
`P = μ ∘ X₀⁻¹`, with conditions (i)–(ii) of Theorem 3.13.9 discharged. Let `Θ` be any family of
survival functions `θ(u) = ν_θ{s : u ≤ s}` of subprobability measures `ν_θ` on `ℝ^ι`
concentrated on the box `[a, b]`. For each coordinate `j`, let `η₀,ⱼ(X₁)` have a Lebesgue
density `f_j` continuous at every point of `[a_j, b_j]`, and for each `h₀ ∈ ⋃ 𝒦` (acting
through `ev h₀`, essentially bounded) let the conditional law `κ_{h₀,j}` of `ev_j h₀(X₁)` given
`η₀,ⱼ(X₁) = s` be weakly continuous at every point of `[a_j, b_j]`. Let the local parameters
`ĥₙ` be asymptotically concentrated on the compacta `𝒦`. Then
`sup_θ |𝔾ₙ(θ(η₀ + n^{-1/2}ĥₙ) − θ(η₀))| → 0` in outer probability.

This is `tendsto_measure_sup_empProc_survival_pi` with `hi` proved by
`tendsto_measure_sup_empProc_survival_pi_comp_sub` and `hii` by the case `d = 1`,
`tendsto_measure_sup_empProc_survival_window`, applied to each coordinate and its marginals.

The coordinatewise densities and coordinatewise weakly continuous conditional laws above are
made in place of the joint hypotheses of the book (a density of `η₀(X₁)` on `ℝ^d`, stated only
in the text before the lemma; continuity of the conditional law of `h₀(X₁)` given
`η₀(X₁) = s ∈ ℝ^d`), and are not implied by them in general. There are a degenerate coordinate,
a single survival function and local parameters (with `h₀ = 0 ∈ K`) for which condition (iii)
of Theorem 3.13.9 fails for every envelope
(`tendsto_sqrt_mul_integral_envelope_atTop_of_degenerate`). Other deviations as for
`tendsto_measure_sup_empProc_survival_pi` and the case `d = 1`
(`tendsto_measure_sup_empProc_survival_of_iid`). -/
theorem tendsto_measure_sup_empProc_survival_pi_of_iid [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {η₀ : 𝒳 → ι → ℝ}
    (hη₀ : Measurable η₀) {f : ι → ℝ → ℝ} (hfm : ∀ j, Measurable (f j))
    (hf0 : ∀ j s, 0 ≤ f j s) {a b : ι → ℝ}
    (hfK : ∀ j, ∀ s ∈ Icc (a j) (b j), ContinuousAt (f j) s) {H : Type*} [PseudoMetricSpace H]
    {ev : H → 𝒳 → ι → ℝ} (hevm : ∀ h, Measurable (ev h))
    (hevL : ∀ h h' z j, |ev h z j - ev h' z j| ≤ dist h h')
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K)
    (hevb : ∀ h ∈ ⋃₀ 𝒦, ∃ M, ∀ᵐ z ∂(μ.map (X 0)), ∀ j, |ev h z j| ≤ M)
    (κ : H → ι → Kernel ℝ ℝ) [∀ h j, IsMarkovKernel (κ h j)]
    (hlaw : ∀ h ∈ ⋃₀ 𝒦, ∀ j, (μ.map (X 0)).map (fun z ↦ (η₀ z j, ev h z j)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (f j s)) ⊗ₘ κ h j)
    (hκ : ∀ h ∈ ⋃₀ 𝒦, ∀ j, ∀ s ∈ Icc (a j) (b j), IsWeaklyContinuousAt (κ h j) s)
    {Θ : Type*} (ν : Θ → Measure (ι → ℝ)) [∀ θ, IsFiniteMeasure (ν θ)]
    (hν1 : ∀ θ, ν θ univ ≤ 1) (hνab : ∀ θ, ν θ (Icc a b)ᶜ = 0) {hh : ℕ → Ω → H}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ,
      x < |empProc (μ.map (X 0)) ((fun z ↦ (ν θ).real (Ici fun j => η₀ z j +
        (Real.sqrt n)⁻¹ * ev (hh n ω) z j)) - fun z ↦ (ν θ).real (Ici (η₀ z)))
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (X 0)) := inferInstance
  have hs0 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hcoord : ∀ j, Measurable fun z => η₀ z j := fun j => (measurable_pi_apply j).comp hη₀
  have hevj : ∀ h j, Measurable fun z => ev h z j :=
    fun h j => (measurable_pi_apply j).comp (hevm h)
  have hac : ∀ h₀ ∈ ⋃₀ 𝒦, ∀ j, (μ.map (X 0)).map (fun z => η₀ z j) ≪ volume :=
    fun h₀ hh₀ j => map_absolutelyContinuous_of_map_prod_eq_compProd (hcoord j) (hevj h₀ j)
      (hlaw h₀ hh₀ j)
  have hshift : ∀ h₀ ∈ ⋃₀ 𝒦, ∃ M, ∀ n : ℕ, ∀ᵐ z ∂(μ.map (X 0)), ∀ j,
      |(η₀ z j + (Real.sqrt n)⁻¹ * ev h₀ z j) - η₀ z j| ≤ (Real.sqrt n)⁻¹ * M := by
    intro h₀ hh₀
    obtain ⟨M, hM⟩ := hevb h₀ hh₀
    refine ⟨M, fun n => hM.mono fun z hz j => ?_⟩
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hz j) (inv_nonneg.2 (Real.sqrt_nonneg _))
  refine tendsto_measure_sup_empProc_survival_pi hη₀ hfm hf0 hfK hevm hevL h𝒦 hevb κ hlaw hκ
    ν hν1 hνab htight (fun h₀ hh₀ x hx => ?_) (fun h₀ hh₀ j δ hδ x hx => ?_) hx
  · obtain ⟨M, hM⟩ := hshift h₀ hh₀
    have hc : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * M) atTop (𝓝 0) := by
      simpa using hs0.mul_const M
    exact tendsto_measure_sup_empProc_survival_pi_comp_sub hX hind hid hη₀ (hac h₀ hh₀)
      (g := fun n z j => η₀ z j + (Real.sqrt n)⁻¹ * ev h₀ z j)
      (fun n => measurable_pi_iff.2 fun j => (hcoord j).add
        (measurable_const.mul (hevj h₀ j))) hc hM ν hν1 hx
  · obtain ⟨M, hM⟩ := hshift h₀ hh₀
    have hc : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * M) atTop (𝓝 0) := by
      simpa using hs0.mul_const M
    have he : Tendsto (fun n : ℕ => δ * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      simpa using hs0.const_mul δ
    have key := tendsto_measure_sup_empProc_survival_window hX hind hid
      (η₀ := fun z => η₀ z j) (hcoord j) (hac h₀ hh₀ j)
      (U := fun n z => η₀ z j + (Real.sqrt n)⁻¹ * ev h₀ z j)
      (fun n => (hcoord j).add (measurable_const.mul (hevj h₀ j))) hc
      (fun n => (hM n).mono fun z hz => hz j) he (Θ := Θ) (fun θ => (ν θ).map fun s => s j)
      (fun θ => (map_eval_univ_le _ j).trans (hν1 θ)) hx
    exact key

end Lemma

/-! ### The book's box envelope fails for `d = 2` -/

section BookError

variable {ι : Type*} [Fintype ι]

/-- The multivariate survival function of a Dirac measure: `δ_c{s : u ≤ s} = 1{u ≤ c}`. -/
theorem measureReal_dirac_Ici_pi (c u : ι → ℝ) :
    (Measure.dirac c).real (Ici u) = (Iic c).indicator (1 : (ι → ℝ) → ℝ) u := by
  rw [measureReal_def]
  by_cases h : u ≤ c
  · rw [Measure.dirac_apply_of_mem (show c ∈ Ici u from h),
      indicator_of_mem (show u ∈ Iic c from h)]
    rfl
  · rw [Measure.dirac_apply' _ measurableSet_Ici, indicator_of_notMem (show c ∉ Ici u from h),
      indicator_of_notMem (show u ∉ Iic c from h)]
    rfl

/-- **The displayed identity in the proof of Lemma 3.13.17 fails for `d = 2`** (van der Vaart
and Wellner (2023), p. 578): the proof uses `θ(u − δ) − θ(u + δ) = ∫ 1{s − δ ≤ u ≤ s + δ} dθ(s)`,
i.e. that the increment of the survival function `θ(u) = ν{s ≥ u}` across the box
`[u − δ, u + δ]` is the `ν`-mass of that box. For `ν = δ_{(0, 10)}` on `ℝ²`, `u = 0`, `δ = 1`
the box has mass `0` while the increment is `1` (first conjunct): the increment is the mass of
`{s ≥ u − δ} \ {s ≥ u + δ}`, which contains points far outside the box. Hence the envelope
`ν[u − δ, u + δ]` does not dominate the increments of `θ` over `‖u' − u‖_∞ ≤ δ`: at `u' = u + δ`
the increment `θ(u) − θ(u')` is `1` while the box has mass `0` (second conjunct). The slab
envelope of `abs_measureReal_Ici_pi_sub_le` does dominate them. -/
theorem measureReal_Icc_lt_measureReal_Ici_sub_Ici_dirac :
    (Measure.dirac (![0, 10] : Fin 2 → ℝ)).real (Icc (0 - 1) (0 + 1)) <
        (Measure.dirac (![0, 10] : Fin 2 → ℝ)).real (Ici (0 - 1)) -
          (Measure.dirac (![0, 10] : Fin 2 → ℝ)).real (Ici (0 + 1)) ∧
      (Measure.dirac (![0, 10] : Fin 2 → ℝ)).real (Icc (0 - 1) (0 + 1)) <
        (Measure.dirac (![0, 10] : Fin 2 → ℝ)).real (Ici 0) -
          (Measure.dirac (![0, 10] : Fin 2 → ℝ)).real (Ici (0 + 1)) := by
  have h0 : (0 : Fin 2 → ℝ) ≤ ![0, 10] := fun j => by
    fin_cases j <;> norm_num
  have h1 : (0 - 1 : Fin 2 → ℝ) ≤ ![0, 10] := fun j => by
    fin_cases j <;> norm_num
  have h2 : ¬ (0 + 1 : Fin 2 → ℝ) ≤ ![0, 10] := fun h => by
    have := h 0
    norm_num at this
  have h3 : (![0, 10] : Fin 2 → ℝ) ∉ Icc (0 - 1) (0 + 1) := fun h => by
    have := h.2 1
    norm_num at this
  rw [measureReal_dirac_Ici_pi, measureReal_dirac_Ici_pi, measureReal_dirac_Ici_pi,
    indicator_of_mem (show (0 - 1 : Fin 2 → ℝ) ∈ Iic ![0, 10] from h1),
    indicator_of_mem (show (0 : Fin 2 → ℝ) ∈ Iic ![0, 10] from h0),
    indicator_of_notMem (show (0 + 1 : Fin 2 → ℝ) ∉ Iic ![0, 10] from h2), measureReal_def,
    Measure.dirac_apply' _ measurableSet_Icc, indicator_of_notMem h3]
  norm_num

end BookError

/-! ### A degenerate coordinate makes condition (iii) of Theorem 3.13.9 fail -/

section Necessity

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **A degenerate coordinate of `η₀(X₁)` defeats condition (iii)** in the route of
Lemma 3.13.17 through Theorem 3.13.9 (van der Vaart and Wellner (2023), pp. 572–573, 577–578).
There are a degenerate coordinate, a single survival function and local parameters (with
`h₀ = 0 ∈ K`) for which condition (iii) fails for every envelope.
Take `d = 2`, `η₀ = (η₁, 0)` with a degenerate second coordinate, local parameters `h ∈ ℝ`
acting as `ev h = (0, h)`, the single survival function `θ(u) = δ_{(c₀, 0)}{s ≥ u}`, and
`h₀ = 0`. If `F_n` is any envelope of the increments, `|θ(η₀ + h/√n) − θ(η₀ + h₀/√n)| ≤ F_n` for
all `|h| < δ` (as in Theorem 3.13.9), and `P(η₁ ≤ c₀) > 0`, then `√n P F_n → ∞`: condition (iii)
of Theorem 3.13.9 fails for every `δ > 0` and every envelope, however smooth the law of
`η₁(X₁)`; so a hypothesis on `η₁` alone does not make the route through Theorem 3.13.9
work. -/
theorem tendsto_sqrt_mul_integral_envelope_atTop_of_degenerate {P : Measure 𝒳}
    [IsFiniteMeasure P] {η₁ : 𝒳 → ℝ} (hη₁ : Measurable η₁) {c₀ : ℝ}
    (hp : 0 < P {z | η₁ z ≤ c₀}) {δ : ℝ} (hδ : 0 < δ) {F : ℕ → 𝒳 → ℝ}
    (hFi : ∀ n, Integrable (F n) P)
    (hF : ∀ n : ℕ, ∀ h : ℝ, dist h 0 < δ → ∀ z,
      |(Measure.dirac (![c₀, 0] : Fin 2 → ℝ)).real
          (Ici fun j => (![η₁ z, 0] : Fin 2 → ℝ) j + (Real.sqrt n)⁻¹ * (![0, h] : Fin 2 → ℝ) j) -
        (Measure.dirac (![c₀, 0] : Fin 2 → ℝ)).real
          (Ici fun j => (![η₁ z, 0] : Fin 2 → ℝ) j + (Real.sqrt n)⁻¹ * (![0, 0] : Fin 2 → ℝ) j)|
        ≤ F n z) :
    Tendsto (fun n : ℕ => Real.sqrt n * ∫ z, F n z ∂P) atTop atTop := by
  set A : Set 𝒳 := {z | η₁ z ≤ c₀} with hA
  have hAm : MeasurableSet A := measurableSet_le hη₁ measurable_const
  have hpr : 0 < P.real A := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
  have hkey : ∀ n : ℕ, 1 ≤ n → ∀ z, A.indicator (1 : 𝒳 → ℝ) z ≤ F n z := by
    intro n hn z
    have hF' := hF n (δ / 2) hdist z
    have hsq : 0 < (Real.sqrt n)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, Pi.one_apply]
      have hne : ¬ (fun j => (![η₁ z, 0] : Fin 2 → ℝ) j +
          (Real.sqrt n)⁻¹ * (![0, δ / 2] : Fin 2 → ℝ) j) ≤ ![c₀, 0] := fun h => by
        have := h 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
        nlinarith
      have hle : (fun j => (![η₁ z, 0] : Fin 2 → ℝ) j +
          (Real.sqrt n)⁻¹ * (![0, 0] : Fin 2 → ℝ) j) ≤ ![c₀, 0] := fun j => by
        fin_cases j
        · simpa [hA] using hz
        · simp
      rw [measureReal_dirac_Ici_pi, measureReal_dirac_Ici_pi, indicator_of_notMem hne,
        indicator_of_mem hle] at hF'
      simpa using hF'
    · rw [indicator_of_notMem hz]
      exact (abs_nonneg _).trans hF'
  have hint : ∀ n : ℕ, 1 ≤ n → P.real A ≤ ∫ z, F n z ∂P := fun n hn => by
    rw [← integral_indicator_one hAm]
    exact integral_mono ((integrable_const (1 : ℝ)).indicator hAm) (hFi n) (hkey n hn)
  have hlim : Tendsto (fun n : ℕ => Real.sqrt n * P.real A) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hpr
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact mul_le_mul_of_nonneg_left (hint n hn) (Real.sqrt_nonneg _)

end Necessity

/-! ### Non-vacuity for `d = 2` -/

section Examples

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The coordinate law of `(Z_j, h c(Z_j))` for `Z` uniform on `[0, 1]²` and the clamp
`c(u) = max 0 (min 1 u)`: Lebesgue density `1_{[0,1]}` and conditional law `δ_{h c(s)}`. -/
theorem map_coord_uniform_sq_eq_compProd (h : ℝ) (j : Fin 2) :
    (Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)).map
        (fun z : Fin 2 → ℝ ↦ (z j, h * max 0 (min 1 (z j)))) =
      (volume.withDensity fun s ↦ ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator 1 s)) ⊗ₘ
        (Kernel.deterministic id measurable_id).map (fun z : ℝ => h * max 0 (min 1 z)) := by
  have := isProbabilityMeasure_restrict_Icc_zero_one
  have hev : (Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)).map
      (fun z : Fin 2 → ℝ => z j) = volume.restrict (Icc (0 : ℝ) 1) :=
    (measurePreserving_eval (μ := fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) j).map_eq
  have hcomp : (fun z : Fin 2 → ℝ ↦ (z j, h * max 0 (min 1 (z j)))) =
      (fun s : ℝ ↦ (s, h * max 0 (min 1 s))) ∘ fun z : Fin 2 → ℝ => z j := rfl
  rw [hcomp, ← Measure.map_map (g := fun s : ℝ ↦ (s, h * max 0 (min 1 s)))
    (measurable_id.prodMk (continuous_mul_clamp h).measurable) (measurable_pi_apply j), hev]
  exact map_prod_eq_compProd_map (η₀ := fun z : ℝ => z) measurable_id'
    map_diag_uniform_eq_compProd (continuous_mul_clamp h).measurable

/-- **Non-vacuity of Lemma 3.13.17 for `d = 2`**
(`tendsto_measure_sup_empProc_survival_pi_of_iid`): for an i.i.d. sample from the uniform law
on `[0, 1]²`, `η₀ = id`, the random local shift `ĥₙ(z) = (Ĥₙ c(z₁), Ĥₙ c(z₂))` with
`Ĥₙ = c(X₀,₁)` and the clamp `c(u) = max 0 (min 1 u)`, and the family of **all** survival
functions `θ(u) = ν{s ≥ u}` of probability measures `ν` on `ℝ²` concentrated on
`[1/4, 3/4]²`, `sup_θ |𝔾ₙ(θ(z + n^{-1/2} ĥₙ(z)) − θ(z))| → 0` in outer probability. -/
theorem tendsto_measure_sup_empProc_survival_pi_uniform [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Fin 2 → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hP : μ.map (X 0) = Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ ν : {ν : ProbabilityMeasure (Fin 2 → ℝ) //
        (ν : Measure (Fin 2 → ℝ)) (Icc (fun _ => 1 / 4) (fun _ => 3 / 4))ᶜ = 0},
      x < |empProc (μ.map (X 0))
        ((fun z ↦ (ν.1 : Measure (Fin 2 → ℝ)).real (Ici fun j => z j + (Real.sqrt n)⁻¹ *
          (max 0 (min 1 (X 0 ω 0)) * max 0 (min 1 (z j))))) -
          fun z ↦ (ν.1 : Measure (Fin 2 → ℝ)).real (Ici z)) (fun i : Fin n => X i ω)|})
      atTop (𝓝 0) := by
  have hmk : ∀ h : ℝ, IsMarkovKernel ((Kernel.deterministic (id : ℝ → ℝ)
      measurable_id).map (fun z : ℝ => h * max 0 (min 1 z))) := fun h =>
    Kernel.IsMarkovKernel.map _ (continuous_mul_clamp h).measurable
  exact tendsto_measure_sup_empProc_survival_pi_of_iid hX hind hid
    (η₀ := fun z : Fin 2 → ℝ => z) measurable_id'
    (f := fun _ => (Icc (0 : ℝ) 1).indicator 1)
    (fun _ => measurable_const.indicator measurableSet_Icc)
    (fun _ s => indicator_nonneg (fun _ _ => zero_le_one) s)
    (a := fun _ => 1 / 4) (b := fun _ => 3 / 4)
    (fun _ s hs => continuousAt_indicator_Icc_zero_one
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (H := ℝ) (ev := fun h z j => h * max 0 (min 1 (z j)))
    (fun h => measurable_pi_iff.2 fun j =>
      (continuous_mul_clamp h).measurable.comp (measurable_pi_apply j))
    (fun h h' z j => abs_mul_clamp_sub_le h h' (z j)) (𝒦 := {Icc 0 1})
    (fun K hK => by rw [mem_singleton_iff.1 hK]; exact isCompact_Icc)
    (fun h _ => ⟨|h|, Eventually.of_forall fun z j => abs_mul_clamp_le h (z j)⟩)
    (fun h _ => (Kernel.deterministic id measurable_id).map
      (fun z : ℝ => h * max 0 (min 1 z)))
    (fun h _ j => by rw [hP]; exact map_coord_uniform_sq_eq_compProd h j)
    (fun h _ _ s _ => ((isWeaklyContinuous_deterministic measurable_id continuous_id) s).map
      (continuous_mul_clamp h).measurable (continuous_mul_clamp h))
    (Θ := {ν : ProbabilityMeasure (Fin 2 → ℝ) //
      (ν : Measure (Fin 2 → ℝ)) (Icc (fun _ => 1 / 4) (fun _ => 3 / 4))ᶜ = 0})
    (fun ν => (ν.1 : Measure (Fin 2 → ℝ))) (fun ν => prob_le_one) (fun ν => ν.2)
    (hh := fun _ ω => max 0 (min 1 (X 0 ω 0)))
    (fun ε hε => ⟨Icc 0 1, rfl, fun δ hδ => by
      rw [limsup_measure_clamp_notMem_thickening (X₀ := fun ω => X 0 ω 0) hδ]
      exact zero_le⟩) hx

end Examples

end EmpiricalProcess
