/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GaussianDominatedConstructions
import EmpiricalProcess.Donsker.MonotoneProcessDonsker
import EmpiricalProcess.Donsker.Unions
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelope

/-!
# Example 2.11.15: the weighted empirical distribution function

van der Vaart and Wellner (2023), §2.11.2, **Example 2.11.15** (p. 305). For `q : (0, 1/2] → ℝ₊`
with `1/q` decreasing, consider the class
`𝓕 = {1_{(0,t]} / q(t) : 0 < t ≤ 1/2}` under the uniform law on `[0, 1]`. The book quotes the
Chibisov–O'Reilly theorem for the equivalence of (i) `𝓕` is Donsker, (ii) `𝓕` is pre-Gaussian and
`1/q(t) = o(t^{-1/2})`, (iii) an integral test, and deduces (ii) ⇒ (i) from Theorem 2.11.11.
Here (i) ⇔ (ii) is proved; (ii) ⇒ (i) by the book's route, (i) ⇒ (ii) from the Donsker limit.

## Main declarations

* `scaledIocIndicator q t = 1_{(0,t]} / q(t)` and `scaledIocClass q`, the class `𝓕`.
* `abs_mul_sqrt_measure_le_eLpNorm`: `|a| P(A)^{1/2} ≤ ‖f‖_{P,2}` if `f = a` on `A`.
* `le_eLpNorm_scaledIocIndicator_sub`: the two lower bounds on `e_P(f_s, f_c)` that come from the
  book's formula for `ρ²(s, t)`.
* `abs_scaledIocIndicator_sub_le`: the pointwise majorant of `|f_s − f_c|` on an `e_P`-ball.
* `measurable_indicator_of_antitoneOn`, `hasWeakSecondMoment_indicator_of_tendsto`: the envelope
  `(1/q) 1_{(0,1/2]}` is measurable and has a weak second moment when `1/q = o(t^{-1/2})`.
* `isDonsker_scaledIocClass`: **Example 2.11.15, (ii) ⇒ (i)**.
* `IsDonsker.isPreGaussian_scaledIocClass`, `IsDonsker.tendsto_sqrt_mul_inv_scaledIocClass`:
  **(i) ⇒ (ii)**, the two halves.
* `isDonsker_scaledIocClass_iff`: **(i) ⇔ (ii)**.
* `isDonsker_scaledIocClass_one`: non-vacuity, `q ≡ 1`.

## Relation to the book

* The proof is the book's: Corollary 2.11.12 (here `isDonsker_of_isPreGaussian`) with `ρ` a
  multiple of the `L₂(P)` semimetric `e_P`, which is Gaussian-dominated by pre-Gaussianity. The
  book's "bounded by a multiple of `ε`" is made exact by taking `ρ = 7 e_P`
  (`IsGaussianDominatedBy.const_mul`): on a `ρ`-ball of radius `r` the majorant `D` of
  `|f − g|` has `x² P(D > x) ≤ 48 (r/7)² < r²`.
* The book's majorant `ε 1_{(s,1]}/√(· − s) + ε 1_{(0,s]}/√s` covers the members with `t > s`
  only (its `sup_{s < t}`). A ball about `f_c` also contains members with `t < c`; for those
  `|f_t − f_c| ≤ ε/√(c − y)` on `(t, c)` and `≤ ε/√y` on `(0, t]`. The majorant used here is
  `δ (y^{-1/2} + |y − c|^{-1/2}) + |1/q(c)| 1_{y = c}`, doubled for two members of the ball,
  and restricted to `(0, 1/2]`; the point `y = c` (a null set) needs the extra term.
* Only the uniform law on `(0, 1/2]` matters: `P` is any probability measure on `ℝ` whose
  restriction to `(0, 1/2]` is Lebesgue measure (`hP`), e.g. the uniform law on `[0, 1]`.
* `q ≥ 0` (the book's `ℝ₊`), and `1/q` is read as `(q t)⁻¹`, which is `0` where `q t = 0`.
  `1/q(t) = o(t^{-1/2})` is `√t / q(t) → 0` as `t ↓ 0` (`ho`).
* The book derives `‖P‖_𝓕 < ∞` from the weak second moment of the envelope (p. 305); the proof
  here does not need it (the mean bound used for pre-Gaussianity is `|P f| ≤ P G`).
* The book does not prove (i) ⇒ (ii) (it cites the Chibisov–O'Reilly theorem, Shorack and
  Wellner (1986), p. 462). Here pre-Gaussianity of a Donsker class is `IsDonsker.isPreGaussian`,
  and `1/q(t) = o(t^{-1/2})` follows from the weak second moment of `sup_f |f − Pf|` over a
  countable subclass (Lemma 2.3.9, p. 177, with Proposition A.2.3, p. 605, for the limit).

## Not covered

* The equivalence with (iii) is not in this file. In
  `EmpiricalProcess.Donsker.WeightedIocIntegralTest`, (iii) ⇒ `1/q(t) = o(t^{-1/2})` is proved
  and (iii) ⇔ (i), (ii) is derived from the Chibisov–O'Reilly theorem as an explicit
  hypothesis (`ChibisovOReillyCriterion`).
* Proposition 2.2.21 enters, as in Corollary 2.11.12, as the explicit hypothesis
  `GaussianContinuityMajorizingCriterion` (only for (ii) ⇒ (i)).

## Non-vacuity

`isDonsker_scaledIocClass_one`: for `q ≡ 1` and the uniform law on `[0, 1]` all hypotheses of
`isDonsker_scaledIocClass` hold, pre-Gaussianity through Example 2.11.16
(`isDonsker_of_monotoneOn`) and `IsDonsker.isPreGaussian`. The class
`{1_{(0,t]} : 0 < t ≤ 1/2}` is infinite, so this is also an infinite class satisfying the
hypotheses of `isDonsker_of_isPreGaussian`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Real ProbabilityTheory Metric
open scoped ENNReal NNReal Topology

section WeightedIoc

/-- `y ↦ 1_{(0,t]}(y) / q(t)`, a member of the class of Example 2.11.15 (van der Vaart and
Wellner (2023), p. 305). -/
noncomputable def scaledIocIndicator (q : ℝ → ℝ) (t : ℝ) : ℝ → ℝ :=
  (Ioc 0 t).indicator fun _ => (q t)⁻¹

/-- The class `{1_{(0,t]} / q(t) : 0 < t ≤ 1/2}` of Example 2.11.15 (van der Vaart and Wellner
(2023), p. 305). -/
noncomputable def scaledIocClass (q : ℝ → ℝ) : Set (ℝ → ℝ) :=
  range fun t : Ioc (0 : ℝ) (1 / 2) => scaledIocIndicator q t

theorem measurable_scaledIocIndicator (q : ℝ → ℝ) (t : ℝ) :
    Measurable (scaledIocIndicator q t) :=
  measurable_const.indicator measurableSet_Ioc

theorem abs_scaledIocIndicator_le (q : ℝ → ℝ) (t y : ℝ) :
    |scaledIocIndicator q t y| ≤ |(q t)⁻¹| := by
  unfold scaledIocIndicator
  by_cases h : y ∈ Ioc 0 t <;> simp [h]

theorem memLp_scaledIocIndicator (P : Measure ℝ) [IsFiniteMeasure P] (q : ℝ → ℝ) (t : ℝ) :
    MemLp (scaledIocIndicator q t) 2 P :=
  MemLp.of_bound (measurable_scaledIocIndicator q t).aestronglyMeasurable _
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_scaledIocIndicator_le q t y)

theorem scaledIocIndicator_eq_zero {q : ℝ → ℝ} {t y : ℝ} (ht : t ≤ 1 / 2)
    (hy : y ∉ Ioc (0 : ℝ) (1 / 2)) : scaledIocIndicator q t y = 0 :=
  indicator_of_notMem (show y ∉ Ioc 0 t from fun h => hy ⟨h.1, h.2.trans ht⟩) _

/-- `|a| P(A)^{1/2} ≤ ‖f‖_{P,2}` if `f = a` on a measurable set `A`. -/
theorem abs_mul_sqrt_measure_le_eLpNorm {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    {f : 𝒳 → ℝ} (hf : MemLp f 2 P) {A : Set 𝒳} (hA : MeasurableSet A) {a : ℝ}
    (hfa : ∀ y ∈ A, f y = a) : |a| * √(P A).toReal ≤ (eLpNorm f 2 P).toReal := by
  have h1 : A.indicator f = A.indicator fun _ => a := indicator_congr hfa
  have h2 : eLpNorm (A.indicator fun _ => a) 2 P ≤ eLpNorm f 2 P :=
    h1 ▸ eLpNorm_indicator_le f hA.nullMeasurableSet
  rw [eLpNorm_indicator_const hA.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top] at h2
  have h3 := ENNReal.toReal_mono hf.eLpNorm_ne_top h2
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg a)] at h3
  convert h3 using 2
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- On `(0, 1/2]` only Lebesgue measure matters. -/
theorem measure_eq_volume_of_subset {P : Measure ℝ}
    (hP : P.restrict (Ioc 0 (1 / 2)) = volume.restrict (Ioc 0 (1 / 2))) {A : Set ℝ}
    (hA : A ⊆ Ioc (0 : ℝ) (1 / 2)) : P A = volume A := by
  rw [← Measure.restrict_eq_self P hA, hP, Measure.restrict_eq_self _ hA]

/-- **The lower bounds behind the book's formula for `ρ²(s, t)`** (van der Vaart and Wellner
(2023), p. 305): for `0 < s ≤ t ≤ 1/2`, with `e = ‖f_s − f_t‖_{P,2}`,
`|1/q(t)| (t − s)^{1/2} ≤ e` and `|1/q(s) − 1/q(t)| s^{1/2} ≤ e`. (In fact
`e² = (t − s)/q(t)² + (1/q(t) − 1/q(s))² s`.) -/
theorem le_eLpNorm_scaledIocIndicator_sub {P : Measure ℝ} [IsFiniteMeasure P]
    (hP : P.restrict (Ioc 0 (1 / 2)) = volume.restrict (Ioc 0 (1 / 2))) (q : ℝ → ℝ) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1 / 2) :
    |(q t)⁻¹| * √(t - s) ≤
        (eLpNorm (scaledIocIndicator q s - scaledIocIndicator q t) 2 P).toReal ∧
      |(q s)⁻¹ - (q t)⁻¹| * √s ≤
        (eLpNorm (scaledIocIndicator q s - scaledIocIndicator q t) 2 P).toReal := by
  have hm := (memLp_scaledIocIndicator P q s).sub (memLp_scaledIocIndicator P q t)
  constructor
  · have h := abs_mul_sqrt_measure_le_eLpNorm hm measurableSet_Ioc (A := Ioc s t)
      (a := -(q t)⁻¹) fun y hy => by
        simp only [Pi.sub_apply, scaledIocIndicator]
        rw [indicator_of_notMem (show y ∉ Ioc 0 s from fun h => not_le.2 hy.1 h.2),
          indicator_of_mem (show y ∈ Ioc 0 t from ⟨hs.trans hy.1, hy.2⟩), zero_sub]
    rwa [abs_neg, measure_eq_volume_of_subset hP (A := Ioc s t) fun y hy => ⟨hs.trans hy.1, hy.2.trans ht⟩,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hst)] at h
  · have h := abs_mul_sqrt_measure_le_eLpNorm hm measurableSet_Ioc (A := Ioc 0 s)
      (a := (q s)⁻¹ - (q t)⁻¹) fun y hy => by
        simp only [Pi.sub_apply, scaledIocIndicator]
        rw [indicator_of_mem hy, indicator_of_mem (show y ∈ Ioc 0 t from ⟨hy.1, hy.2.trans hst⟩)]
    rwa [measure_eq_volume_of_subset hP (A := Ioc 0 s) fun y hy => ⟨hy.1, hy.2.trans (hst.trans ht)⟩,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hs.le] at h

/-- The lower bounds of `le_eLpNorm_scaledIocIndicator_sub` in symmetric form. -/
theorem le_eLpNorm_scaledIocIndicator_sub' {P : Measure ℝ} [IsFiniteMeasure P]
    (hP : P.restrict (Ioc 0 (1 / 2)) = volume.restrict (Ioc 0 (1 / 2))) (q : ℝ → ℝ) {s c : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) :
    |(q (max s c))⁻¹| * √|s - c| ≤
        (eLpNorm (scaledIocIndicator q s - scaledIocIndicator q c) 2 P).toReal ∧
      |(q s)⁻¹ - (q c)⁻¹| * √(min s c) ≤
        (eLpNorm (scaledIocIndicator q s - scaledIocIndicator q c) 2 P).toReal := by
  rcases le_total s c with h | h
  · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact le_eLpNorm_scaledIocIndicator_sub hP q hs.1 h hc.2
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm (q s)⁻¹,
      eLpNorm_sub_comm]
    exact le_eLpNorm_scaledIocIndicator_sub hP q hc.1 h hs.2

/-- `|a| ≤ δ u^{-1/2}` if `|a| v^{1/2} < δ` and `0 < u ≤ v`. -/
theorem abs_le_mul_inv_sqrt {a u v δ : ℝ} (hu : 0 < u) (huv : u ≤ v) (h : |a| * √v < δ) :
    |a| ≤ δ * (√u)⁻¹ := by
  have hsu : 0 < √u := Real.sqrt_pos.2 hu
  rw [← div_eq_mul_inv, le_div_iff₀ hsu]
  nlinarith [Real.sqrt_le_sqrt huv, abs_nonneg a]

/-- **The pointwise majorant on an `e_P`-ball** (proof of Example 2.11.15, van der Vaart and
Wellner (2023), p. 305): if `|1/q(s ∨ c)| |s − c|^{1/2} < δ` and
`|1/q(s) − 1/q(c)| (s ∧ c)^{1/2} < δ` (which holds when `‖f_s − f_c‖_{P,2} < δ`), then
`|f_s(y) − f_c(y)| ≤ δ (y^{-1/2} + |y − c|^{-1/2}) + |1/q(c)| 1{y = c}` (with `0^{-1/2} = 0`). The
book bounds only the case `s > c`. -/
theorem abs_scaledIocIndicator_sub_le {q : ℝ → ℝ} {s c δ : ℝ} (hc : 0 < c)
    (h1 : |(q (max s c))⁻¹| * √|s - c| < δ) (h2 : |(q s)⁻¹ - (q c)⁻¹| * √(min s c) < δ)
    (y : ℝ) :
    |scaledIocIndicator q s y - scaledIocIndicator q c y| ≤
      δ * ((√y)⁻¹ + (√|y - c|)⁻¹) + ({c} : Set ℝ).indicator (fun _ => |(q c)⁻¹|) y := by
  have hδ : 0 < δ := lt_of_le_of_lt (by positivity) h1
  have hA : 0 ≤ (√y)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hB : 0 ≤ (√|y - c|)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hI : 0 ≤ ({c} : Set ℝ).indicator (fun _ => |(q c)⁻¹|) y :=
    indicator_nonneg (fun _ _ => abs_nonneg _) y
  have hA' : δ * (√y)⁻¹ ≤ δ * ((√y)⁻¹ + (√|y - c|)⁻¹) +
      ({c} : Set ℝ).indicator (fun _ => |(q c)⁻¹|) y := by nlinarith
  have hB' : δ * (√|y - c|)⁻¹ ≤ δ * ((√y)⁻¹ + (√|y - c|)⁻¹) +
      ({c} : Set ℝ).indicator (fun _ => |(q c)⁻¹|) y := by nlinarith
  have h0 : 0 ≤ δ * ((√y)⁻¹ + (√|y - c|)⁻¹) +
      ({c} : Set ℝ).indicator (fun _ => |(q c)⁻¹|) y := by positivity
  unfold scaledIocIndicator
  rcases le_total c s with hcs | hsc
  · rw [max_eq_left hcs, abs_of_nonneg (sub_nonneg.2 hcs)] at h1
    rw [min_eq_right hcs] at h2
    by_cases hyc : y ∈ Ioc 0 c
    · rw [indicator_of_mem hyc, indicator_of_mem (show y ∈ Ioc 0 s from ⟨hyc.1, hyc.2.trans hcs⟩)]
      exact (abs_le_mul_inv_sqrt hyc.1 hyc.2 h2).trans hA'
    by_cases hys : y ∈ Ioc 0 s
    · rw [indicator_of_mem hys, indicator_of_notMem hyc, sub_zero]
      have hcy : c < y := by
        by_contra h
        exact hyc ⟨hys.1, not_lt.1 h⟩
      refine le_trans ?_ hB'
      rw [abs_of_pos (sub_pos.2 hcy)]
      exact abs_le_mul_inv_sqrt (sub_pos.2 hcy) (by linarith [hys.2]) h1
    · rw [indicator_of_notMem hys, indicator_of_notMem hyc, sub_zero, abs_zero]
      exact h0
  · rw [max_eq_right hsc, abs_of_nonpos (sub_nonpos.2 hsc), neg_sub] at h1
    rw [min_eq_left hsc] at h2
    by_cases hys : y ∈ Ioc 0 s
    · rw [indicator_of_mem hys, indicator_of_mem (show y ∈ Ioc 0 c from ⟨hys.1, hys.2.trans hsc⟩)]
      exact (abs_le_mul_inv_sqrt hys.1 hys.2 h2).trans hA'
    by_cases hyc : y ∈ Ioc 0 c
    · rw [indicator_of_notMem hys, indicator_of_mem hyc, zero_sub, abs_neg]
      have hsy : s < y := by
        by_contra h
        exact hys ⟨hyc.1, not_lt.1 h⟩
      rcases eq_or_lt_of_le hyc.2 with hyc' | hyc'
      · subst hyc'
        rw [indicator_of_mem (mem_singleton y)]
        linarith [mul_nonneg hδ.le (add_nonneg hA hB)]
      · refine le_trans ?_ hB'
        rw [abs_of_neg (sub_neg.2 hyc'), neg_sub]
        exact abs_le_mul_inv_sqrt (sub_pos.2 hyc') (by linarith) h1
    · rw [indicator_of_notMem hys, indicator_of_notMem hyc, sub_zero, abs_zero]
      exact h0

/-- An indicator `1_s w` with `w` antitone on a measurable `s ⊆ ℝ` is measurable. -/
theorem measurable_indicator_of_antitoneOn {w : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hw : AntitoneOn w s) : Measurable (s.indicator w) := by
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have h : (fun x : s => s.indicator w x) = fun x : s => w x :=
      funext fun x => indicator_of_mem x.2 w
    change Measurable (fun x : s => s.indicator w x)
    rw [h]
    exact Antitone.measurable fun x y hxy => hw x.2 y.2 hxy
  · have h : (fun x : (sᶜ : Set ℝ) => s.indicator w x) = fun _ => 0 :=
      funext fun x => indicator_of_notMem x.2 w
    change Measurable (fun x : (sᶜ : Set ℝ) => s.indicator w x)
    rw [h]
    exact measurable_const

/-- **The weak second moment of the envelope** (proof of Example 2.11.15, van der Vaart and
Wellner (2023), p. 305): if `w` is antitone on `(0, 1/2]` and `√t w(t) → 0` as `t ↓ 0`, then
`G = w 1_{(0,1/2]}` has `x² P(G > x) → 0`, for every `P` that is Lebesgue measure on
`(0, 1/2]`. -/
theorem hasWeakSecondMoment_indicator_of_tendsto {P : Measure ℝ}
    (hP : P.restrict (Ioc 0 (1 / 2)) = volume.restrict (Ioc 0 (1 / 2))) {w : ℝ → ℝ}
    (hanti : AntitoneOn w (Ioc 0 (1 / 2))) (ho : Tendsto (fun t => √t * w t) (𝓝[>] 0) (𝓝 0)) :
    HasWeakSecondMoment P ((Ioc (0 : ℝ) (1 / 2)).indicator w) := by
  rw [HasWeakSecondMoment, ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  set η := √ε.toReal with hηdef
  have hη : 0 < η := Real.sqrt_pos.2 (ENNReal.toReal_pos hε.ne' hεt)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (ho.eventually (Metric.ball_mem_nhds 0 hη))
  set t₁ := min (u / 2) (1 / 2) with ht₁def
  have hu0 : (0 : ℝ) < u := hu
  have ht₁ : t₁ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨lt_min (by linarith) (by norm_num), min_le_right _ _⟩
  filter_upwards [eventually_gt_atTop (Real.toNNReal (w t₁))] with x hx
  have hwx : w t₁ < x := lt_of_le_of_lt (Real.le_coe_toNNReal _) (by exact_mod_cast hx)
  have hx0 : (0 : ℝ) < x := lt_of_le_of_lt (Real.toNNReal (w t₁)).2 (by exact_mod_cast hx)
  have hS : {z | (x : ℝ) < (Ioc (0 : ℝ) (1 / 2)).indicator w z} ⊆
      Ioo 0 ((η / x) ^ 2) ∩ Ioc 0 (1 / 2) := by
    intro z hz
    simp only [mem_ofPred_eq] at hz
    by_cases hzI : z ∈ Ioc (0 : ℝ) (1 / 2)
    · rw [indicator_of_mem hzI] at hz
      have hzt : z < t₁ := by
        by_contra h
        exact absurd (hz.trans_le (hanti ht₁ hzI (not_lt.1 h))) (not_lt.2 hwx.le)
      have hzu : z ∈ Ioo 0 u := ⟨hzI.1, hzt.trans_le ((min_le_left _ _).trans (by linarith))⟩
      have hb := hsub hzu
      simp only [mem_ofPred_eq, Real.dist_eq, sub_zero] at hb
      have hsz : 0 < √z := Real.sqrt_pos.2 hzI.1
      have h1 : √z < η / x := by
        rw [lt_div_iff₀ hx0]
        nlinarith [le_abs_self (√z * w z), mul_lt_mul_of_pos_left hz hsz]
      refine ⟨⟨hzI.1, ?_⟩, hzI⟩
      calc z = √z ^ 2 := (Real.sq_sqrt hzI.1.le).symm
        _ < (η / x) ^ 2 := pow_lt_pow_left₀ h1 hsz.le two_ne_zero
    · rw [indicator_of_notMem hzI] at hz
      exact absurd hz (not_lt.2 hx0.le)
  calc (x : ℝ≥0∞) ^ 2 * P {z | (x : ℝ) < (Ioc (0 : ℝ) (1 / 2)).indicator w z}
      ≤ (x : ℝ≥0∞) ^ 2 * volume (Ioo 0 ((η / x) ^ 2)) := by
        refine mul_le_mul_right ?_ _
        calc P {z | (x : ℝ) < (Ioc (0 : ℝ) (1 / 2)).indicator w z}
            ≤ P (Ioo 0 ((η / x) ^ 2) ∩ Ioc 0 (1 / 2)) := measure_mono hS
          _ = volume (Ioo 0 ((η / x) ^ 2) ∩ Ioc 0 (1 / 2)) :=
              measure_eq_volume_of_subset hP inter_subset_right
          _ ≤ volume (Ioo 0 ((η / x) ^ 2)) := measure_mono inter_subset_left
    _ = ε := by
        rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow hx0.le,
          ← ENNReal.ofReal_mul (by positivity)]
        have : (x : ℝ) ^ 2 * (η / x) ^ 2 = ε.toReal := by
          rw [div_pow, mul_div_cancel₀ _ (by positivity), hηdef,
            Real.sq_sqrt ENNReal.toReal_nonneg]
        rw [this, ENNReal.ofReal_toReal hεt]

/-- `x/4 < δ u^{-1/2}` with `x, δ > 0` forces `0 < u < (4δ/x)²`. -/
theorem pos_and_lt_of_lt_mul_inv_sqrt {x δ u : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (h : x / 4 < δ * (√u)⁻¹) : 0 < u ∧ u < (4 * δ / x) ^ 2 := by
  have hinv : 0 < (√u)⁻¹ := by
    by_contra h'
    push Not at h'
    nlinarith
  have hsu : 0 < √u := inv_pos.1 hinv
  refine ⟨Real.sqrt_pos.1 hsu, ?_⟩
  have h1 : √u < 4 * δ / x := by
    rw [← div_eq_mul_inv, lt_div_iff₀ hsu] at h
    rw [lt_div_iff₀ hx]
    linarith
  calc u = √u ^ 2 := (Real.sq_sqrt (Real.sqrt_pos.1 hsu).le).symm
    _ < (4 * δ / x) ^ 2 := pow_lt_pow_left₀ h1 hsu.le two_ne_zero

/-- **Example 2.11.15, (ii) ⇒ (i)** (van der Vaart and Wellner (2023), p. 305; weighted empirical
distribution function). Let `P` be a probability measure on `ℝ` that is Lebesgue measure on
`(0, 1/2]` (e.g. the uniform law on `[0, 1]`), and let `q ≥ 0` on `(0, 1/2]` with `1/q`
nonincreasing there and `1/q(t) = o(t^{-1/2})` as `t ↓ 0`. If the class
`𝓕 = {1_{(0,t]} / q(t) : 0 < t ≤ 1/2}` is pre-Gaussian, then it is `P`-Donsker.

The proof is the book's, through Corollary 2.11.12 (`isDonsker_of_isPreGaussian`) with
`ρ = 7 e_P`; see the module docstring for the completed majorant (the book's covers only one
side of the ball) and the constant. Proposition 2.2.21 is the explicit hypothesis `hcrit`. -/
theorem isDonsker_scaledIocClass (hcrit : GaussianContinuityMajorizingCriterion)
    {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P.restrict (Ioc 0 (1 / 2)) = volume.restrict (Ioc 0 (1 / 2))) {q : ℝ → ℝ}
    (hq0 : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 ≤ q t)
    (hanti : AntitoneOn (fun t => (q t)⁻¹) (Ioc 0 (1 / 2)))
    (ho : Tendsto (fun t => √t * (q t)⁻¹) (𝓝[>] 0) (𝓝 0))
    (hpg : IsPreGaussian P (scaledIocClass q)) : IsDonsker P (scaledIocClass q) := by
  classical
  set G : ℝ → ℝ := (Ioc (0 : ℝ) (1 / 2)).indicator fun t => (q t)⁻¹ with hGdef
  have hGm : Measurable G := measurable_indicator_of_antitoneOn measurableSet_Ioc hanti
  have hGw : HasWeakSecondMoment P G := hasWeakSecondMoment_indicator_of_tendsto hP hanti ho
  have hG0 : ∀ y, 0 ≤ G y := fun y => indicator_nonneg (fun t ht => inv_nonneg.2 (hq0 t ht)) y
  have hFm : ∀ f ∈ scaledIocClass q, Measurable f := by
    rintro _ ⟨t, rfl⟩; exact measurable_scaledIocIndicator q t
  have hf2 : ∀ f ∈ scaledIocClass q, MemLp f 2 P := by
    rintro _ ⟨t, rfl⟩; exact memLp_scaledIocIndicator P q t
  have hG : ∀ f ∈ scaledIocClass q, ∀ z, |f z| ≤ G z := by
    rintro _ ⟨⟨t, ht⟩, rfl⟩ z
    by_cases hz : z ∈ Ioc (0 : ℝ) t
    · have hzI : z ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hz.1, hz.2.trans ht.2⟩
      simp only [scaledIocIndicator, indicator_of_mem hz, hGdef, indicator_of_mem hzI]
      rw [abs_of_nonneg (inv_nonneg.2 (hq0 t ht))]
      exact hanti hzI ht hz.2
    · simp only [scaledIocIndicator, indicator_of_notMem hz, abs_zero]
      exact hG0 z
  have hGi : Integrable G P := integrable_of_hasWeakSecondMoment hGm hG0 hGw
  have he := hpg.isGaussianDominatedBy hf2 (M := ∫ z, G z ∂P) fun f hf => by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hGi (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hG f hf z)
  refine isDonsker_of_isPreGaussian hcrit hFm hf2 hGm hG hGw hpg
    (fun f g => 7 * (eLpNorm ((f : ℝ → ℝ) - (g : ℝ → ℝ)) 2 P).toReal)
    (he.const_mul (by norm_num)) fun t r ε hr hrε => ?_
  obtain ⟨⟨c, hc⟩, hct⟩ := t.2
  set δ : ℝ := r / 7 with hδdef
  have hδ : 0 < δ := by positivity
  set D₀ : ℝ → ℝ := fun y =>
    δ * ((√y)⁻¹ + (√|y - c|)⁻¹) + ({c} : Set ℝ).indicator (fun _ => |(q c)⁻¹|) y with hD₀
  have hD₀0 : ∀ y, 0 ≤ D₀ y := fun y => by
    have := indicator_nonneg (fun _ _ => abs_nonneg (q c)⁻¹) (s := ({c} : Set ℝ)) y
    simp only [hD₀]
    positivity
  -- members of the ball are close to the centre, pointwise
  have hclose : ∀ f : scaledIocClass q,
      7 * (eLpNorm ((f : ℝ → ℝ) - (t : ℝ → ℝ)) 2 P).toReal < r →
      ∀ y, |(f : ℝ → ℝ) y - (t : ℝ → ℝ) y| ≤ D₀ y := by
    rintro ⟨_, ⟨s, hs⟩, rfl⟩ hf y
    have hct' : scaledIocIndicator q c = (t : ℝ → ℝ) := hct
    change 7 * (eLpNorm (scaledIocIndicator q s - (t : ℝ → ℝ)) 2 P).toReal < r at hf
    change |scaledIocIndicator q s y - (t : ℝ → ℝ) y| ≤ D₀ y
    rw [← hct'] at hf ⊢
    obtain ⟨b1, b2⟩ := le_eLpNorm_scaledIocIndicator_sub' hP q hs hc
    have hlt : (eLpNorm (scaledIocIndicator q s - scaledIocIndicator q c) 2 P).toReal < δ := by
      rw [hδdef, lt_div_iff₀ (by norm_num)]; linarith
    exact abs_scaledIocIndicator_sub_le hc.1 (b1.trans_lt hlt) (b2.trans_lt hlt) y
  -- the majorant
  refine ⟨(Ioc (0 : ℝ) (1 / 2)).indicator fun y => 2 * D₀ y, ?_, fun y f g hf hg => ?_,
    fun x hx => ?_⟩
  · refine Measurable.indicator ?_ measurableSet_Ioc
    refine measurable_const.mul (Measurable.add ?_ ?_)
    · exact measurable_const.mul ((Real.continuous_sqrt.measurable.inv).add
        (Real.continuous_sqrt.comp (continuous_abs.comp
          (continuous_id.sub continuous_const))).measurable.inv)
    · exact measurable_const.indicator (measurableSet_singleton c)
  · by_cases hy : y ∈ Ioc (0 : ℝ) (1 / 2)
    · rw [indicator_of_mem hy]
      have h1 := hclose f hf y
      have h2 := hclose g hg y
      calc |(f : ℝ → ℝ) y - (g : ℝ → ℝ) y|
          = |((f : ℝ → ℝ) y - (t : ℝ → ℝ) y) - ((g : ℝ → ℝ) y - (t : ℝ → ℝ) y)| := by ring_nf
        _ ≤ |(f : ℝ → ℝ) y - (t : ℝ → ℝ) y| + |(g : ℝ → ℝ) y - (t : ℝ → ℝ) y| := abs_sub _ _
        _ ≤ 2 * D₀ y := by linarith
    · rw [indicator_of_notMem hy]
      obtain ⟨⟨s₁, hs₁⟩, hf'⟩ := f.2
      obtain ⟨⟨s₂, hs₂⟩, hg'⟩ := g.2
      rw [← hf', ← hg']
      change |scaledIocIndicator q s₁ y - scaledIocIndicator q s₂ y| ≤ 0
      rw [scaledIocIndicator_eq_zero hs₁.2 hy, scaledIocIndicator_eq_zero hs₂.2 hy, sub_zero,
        abs_zero]
  · -- the weak `L₂` bound
    set R : ℝ := (4 * δ / x) ^ 2 with hR
    have hS : {y | x < (Ioc (0 : ℝ) (1 / 2)).indicator (fun y => 2 * D₀ y) y} ⊆
        ((Ioo 0 R ∪ Metric.ball c R) ∪ {c}) ∩ Ioc 0 (1 / 2) := by
      intro y hy
      simp only [mem_ofPred_eq] at hy
      by_cases hyI : y ∈ Ioc (0 : ℝ) (1 / 2)
      · refine ⟨?_, hyI⟩
        rw [indicator_of_mem hyI] at hy
        by_cases hyc : y = c
        · exact Or.inr hyc
        left
        have hind : ({c} : Set ℝ).indicator (fun _ => |(q c)⁻¹|) y = 0 :=
          indicator_of_notMem (show y ∉ ({c} : Set ℝ) from hyc) _
        simp only [hD₀, hind, add_zero] at hy
        by_cases hA : x / 4 < δ * (√y)⁻¹
        · exact Or.inl (pos_and_lt_of_lt_mul_inv_sqrt hx hδ hA)
        · have hB : x / 4 < δ * (√|y - c|)⁻¹ := by
            push Not at hA
            nlinarith
          right
          rw [Metric.mem_ball, Real.dist_eq]
          exact (pos_and_lt_of_lt_mul_inv_sqrt hx hδ hB).2
      · rw [indicator_of_notMem hyI] at hy
        exact absurd hy (not_lt.2 hx.le)
    calc ENNReal.ofReal (x ^ 2) * P {y | x < (Ioc (0 : ℝ) (1 / 2)).indicator (fun y => 2 * D₀ y) y}
        ≤ ENNReal.ofReal (x ^ 2) * ENNReal.ofReal (3 * R) := by
          refine mul_le_mul_right ?_ _
          calc P {y | x < (Ioc (0 : ℝ) (1 / 2)).indicator (fun y => 2 * D₀ y) y}
              ≤ P (((Ioo 0 R ∪ Metric.ball c R) ∪ {c}) ∩ Ioc 0 (1 / 2)) := measure_mono hS
            _ = volume (((Ioo 0 R ∪ Metric.ball c R) ∪ {c}) ∩ Ioc 0 (1 / 2)) :=
                measure_eq_volume_of_subset hP inter_subset_right
            _ ≤ volume ((Ioo 0 R ∪ Metric.ball c R) ∪ {c}) := measure_mono inter_subset_left
            _ ≤ volume (Ioo 0 R) + volume (Metric.ball c R) + volume ({c} : Set ℝ) :=
                (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
            _ = ENNReal.ofReal (3 * R) := by
                rw [Real.volume_Ioo, Real.volume_ball, Real.volume_singleton, add_zero, sub_zero,
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                ring_nf
      _ ≤ ENNReal.ofReal (ε ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : x ^ 2 * (3 * R) = 48 * δ ^ 2 := by
            rw [hR]; field_simp; ring
          rw [this, hδdef]
          nlinarith

/-- **Example 2.11.15, (i) ⇒ pre-Gaussianity** (van der Vaart and Wellner (2023), p. 305): if
`𝓕 = {1_{(0,t]} / q(t)}` is `P`-Donsker, it is pre-Gaussian (`IsDonsker.isPreGaussian`). The
other half of (ii), `1/q(t) = o(t^{-1/2})`, is `IsDonsker.tendsto_sqrt_mul_inv_scaledIocClass`. -/
theorem IsDonsker.isPreGaussian_scaledIocClass {P : Measure ℝ} [IsProbabilityMeasure P]
    {q : ℝ → ℝ} (h : IsDonsker P (scaledIocClass q)) : IsPreGaussian P (scaledIocClass q) :=
  h.isPreGaussian (by rintro _ ⟨t, rfl⟩; exact measurable_scaledIocIndicator q t)
    (by rintro _ ⟨t, rfl⟩; exact memLp_scaledIocIndicator P q t)

/-- **Example 2.11.15, (i) ⇒ `1/q(t) = o(t^{-1/2})`** (van der Vaart and Wellner (2023),
p. 305, the necessity half of the Chibisov–O'Reilly equivalence quoted there): if
`𝓕 = {1_{(0,t]} / q(t) : 0 < t ≤ 1/2}` is `P`-Donsker, with `q ≥ 0` and `1/q` nonincreasing on
`(0, 1/2]`, then `√t / q(t) → 0` as `t ↓ 0`.

Proof: by Lemma 2.3.9 (p. 177; `tendsto_sq_mul_measure_lt_supNorm_centeredEval_of_empProcLInfOf`)
and the Gaussian moment bound of the Donsker limit (Proposition A.2.3, p. 605;
`lintegral_enorm_sq_ne_top_of_weakConv_empProcLInfOf`), `V = sup_{f ∈ 𝓖} |f − Pf|` over the
countable subclass `𝓖` with rational `t` has `x² P(V > x) → 0`. For `0 < y < t ≤ 1/2` and
rational `s ∈ (y, t)`, `f_s(y) − P f_s = (1 − s)/q(s) ≥ 1/(2q(t))`, so
`P(V > 1/(4q(t))) ≥ t`, and `t/(16 q(t)²) → 0`. The book does not prove this direction (it cites
Shorack and Wellner (1986)). -/
theorem IsDonsker.tendsto_sqrt_mul_inv_scaledIocClass {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P.restrict (Ioc 0 (1 / 2)) = volume.restrict (Ioc 0 (1 / 2))) {q : ℝ → ℝ}
    (hq0 : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 ≤ q t)
    (hanti : AntitoneOn (fun t => (q t)⁻¹) (Ioc 0 (1 / 2)))
    (h : IsDonsker P (scaledIocClass q)) :
    Tendsto (fun t => √t * (q t)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  classical
  have hFm : ∀ f ∈ scaledIocClass q, Measurable f := by
    rintro _ ⟨t, rfl⟩; exact measurable_scaledIocIndicator q t
  have hf2 : ∀ f ∈ scaledIocClass q, MemLp f 2 P := by
    rintro _ ⟨t, rfl⟩; exact memLp_scaledIocIndicator P q t
  obtain ⟨hB, ν, hν, htight, hw⟩ := h
  have : IsProbabilityMeasure ν := hν
  set 𝓖 : Set (ℝ → ℝ) := range fun r : {r : ℚ // (r : ℝ) ∈ Ioc (0 : ℝ) (1 / 2)} =>
    scaledIocIndicator q r with h𝓖
  have h𝓖𝓕 : 𝓖 ⊆ scaledIocClass q := by
    rintro _ ⟨r, rfl⟩; exact ⟨⟨r, r.2⟩, rfl⟩
  have h𝓖c : 𝓖.Countable := countable_range _
  have : Countable 𝓖 := h𝓖c.to_subtype
  have hν2 := lintegral_enorm_sq_ne_top_of_weakConv_empProcLInfOf hB hFm hf2 htight hw
  have hwm := tendsto_sq_mul_measure_lt_supNorm_centeredEval_of_empProcLInfOf hB h𝓖𝓕 h𝓖c
    (fun f hf => hFm f (h𝓖𝓕 hf)) hw hν2
  set V : ℝ → ℝ≥0∞ := fun z => supNorm fun g : 𝓖 => (g : ℝ → ℝ) z - ∫ y, (g : ℝ → ℝ) y ∂P
    with hVdef
  have hVm : Measurable V :=
    Measurable.iSup fun g => ((hFm g (h𝓖𝓕 g.2)).sub_const _).eNorm
  have hwmP : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < V z}) atTop
      (𝓝 0) := by
    refine hwm.congr fun t => ?_
    congr 1
    rw [show P {z | (t : ℝ≥0∞) < V z} =
        ((canonLaw P).map (canonSample 0)) {z | (t : ℝ≥0∞) < V z} by rw [map_canonSample],
      Measure.map_apply (measurable_canonSample 0) (measurableSet_lt measurable_const hVm)]
    rfl
  -- the lower bound on `V` below `t`
  have hV : ∀ z t, 0 < z → z < t → t ≤ 1 / 2 → ENNReal.ofReal ((q t)⁻¹ / 2) ≤ V z := by
    intro z t hz hzt ht
    obtain ⟨s, hzs, hst⟩ := exists_rat_btwn hzt
    have hsI : (s : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hz.trans hzs, hst.le.trans ht⟩
    have htI : t ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hz.trans hzt, ht⟩
    have hws : (q t)⁻¹ ≤ (q s)⁻¹ := hanti hsI htI hst.le
    have hint : ∫ y, scaledIocIndicator q s y ∂P = s * (q s)⁻¹ := by
      rw [scaledIocIndicator, integral_indicator_const _ measurableSet_Ioc, measureReal_def,
        measure_eq_volume_of_subset hP (Ioc_subset_Ioc le_rfl hsI.2), Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal hsI.1.le, smul_eq_mul]
    have hval : scaledIocIndicator q s z = (q s)⁻¹ :=
      indicator_of_mem (show z ∈ Ioc 0 (s : ℝ) from ⟨hz, hzs.le⟩) _
    refine le_trans ?_ (le_iSup (fun g : 𝓖 => ‖(g : ℝ → ℝ) z - ∫ y, (g : ℝ → ℝ) y ∂P‖ₑ)
      ⟨_, ⟨s, hsI⟩, rfl⟩)
    show ENNReal.ofReal ((q t)⁻¹ / 2) ≤
      ‖scaledIocIndicator q s z - ∫ y, scaledIocIndicator q s y ∂P‖ₑ
    rw [hval, hint, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw0 : 0 ≤ (q s)⁻¹ := inv_nonneg.2 (hq0 s hsI)
    have he : (q s)⁻¹ - s * (q s)⁻¹ = (q s)⁻¹ * (1 - s) := by ring
    rw [he, abs_of_nonneg (mul_nonneg hw0 (by linarith [hsI.2]))]
    nlinarith [hsI.2]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    ((ENNReal.tendsto_nhds_zero.1 hwmP) (ENNReal.ofReal (η ^ 2 / 32)) (by positivity))
  refine ⟨min (1 / 2) ((η / (4 * ((T₀ : ℝ) + 1))) ^ 2), by positivity, fun t ht htδ => ?_⟩
  have ht0 : 0 < t := ht
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at htδ
  rw [Real.dist_eq, sub_zero]
  have htI : t ∈ Ioc (0 : ℝ) (1 / 2) := ⟨ht0, htδ.le.trans (min_le_left _ _)⟩
  have hw0 : 0 ≤ (q t)⁻¹ := inv_nonneg.2 (hq0 t htI)
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg t) hw0)]
  by_contra hcon
  push Not at hcon
  have hst : 0 < √t := Real.sqrt_pos.2 ht0
  have hwpos : 0 < (q t)⁻¹ := by
    by_contra h'
    push Not at h'
    nlinarith
  set x : ℝ≥0 := ⟨(q t)⁻¹ / 4, by positivity⟩ with hxdef
  have hxT : T₀ ≤ x := by
    have h1 : √t < η / (4 * ((T₀ : ℝ) + 1)) := by
      rw [Real.sqrt_lt' (by positivity)]
      exact htδ.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    have h3 : (T₀ : ℝ) ≤ (q t)⁻¹ / 4 := by nlinarith [T₀.2]
    exact NNReal.coe_le_coe.1 h3
  have hx : (x : ℝ≥0∞) = ENNReal.ofReal ((q t)⁻¹ / 4) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  have hsub : Ioo 0 t ⊆ {z | (x : ℝ≥0∞) < V z} := by
    intro z hz
    refine lt_of_lt_of_le ?_ (hV z t hz.1 hz.2 htI.2)
    rw [hx]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hge : ENNReal.ofReal (η ^ 2 / 16) ≤ (x : ℝ≥0∞) ^ 2 * P {z | (x : ℝ≥0∞) < V z} := by
    calc ENNReal.ofReal (η ^ 2 / 16) ≤ ENNReal.ofReal (((q t)⁻¹ / 4) ^ 2 * t) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : η ^ 2 ≤ (√t * (q t)⁻¹) ^ 2 := pow_le_pow_left₀ hη.le hcon 2
          have h2 : (√t * (q t)⁻¹) ^ 2 = t * (q t)⁻¹ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt ht0.le]
          nlinarith
      _ = (x : ℝ≥0∞) ^ 2 * volume (Ioo 0 t) := by
          rw [Real.volume_Ioo, sub_zero, hx, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
      _ = (x : ℝ≥0∞) ^ 2 * P (Ioo 0 t) := by
          rw [measure_eq_volume_of_subset hP (A := Ioo 0 t) fun z hz => ⟨hz.1, hz.2.le.trans htI.2⟩]
      _ ≤ (x : ℝ≥0∞) ^ 2 * P {z | (x : ℝ≥0∞) < V z} := mul_le_mul_right (measure_mono hsub) _
  have hfin := hge.trans (hT₀ x hxT)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  nlinarith [sq_pos_of_pos hη]

/-- **Example 2.11.15, (i) ⇔ (ii)** (van der Vaart and Wellner (2023), p. 305), for `q ≥ 0`
with `1/q` nonincreasing on `(0, 1/2]` and `P` Lebesgue measure on `(0, 1/2]`: the class
`{1_{(0,t]} / q(t) : 0 < t ≤ 1/2}` is `P`-Donsker iff it is pre-Gaussian and
`1/q(t) = o(t^{-1/2})`. The direction (ii) ⇒ (i) uses Proposition 2.2.21 (`hcrit`), as
Corollary 2.11.12 does. -/
theorem isDonsker_scaledIocClass_iff (hcrit : GaussianContinuityMajorizingCriterion)
    {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P.restrict (Ioc 0 (1 / 2)) = volume.restrict (Ioc 0 (1 / 2))) {q : ℝ → ℝ}
    (hq0 : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 ≤ q t)
    (hanti : AntitoneOn (fun t => (q t)⁻¹) (Ioc 0 (1 / 2))) :
    IsDonsker P (scaledIocClass q) ↔
      IsPreGaussian P (scaledIocClass q) ∧ Tendsto (fun t => √t * (q t)⁻¹) (𝓝[>] 0) (𝓝 0) :=
  ⟨fun h => ⟨h.isPreGaussian_scaledIocClass, h.tendsto_sqrt_mul_inv_scaledIocClass hP hq0 hanti⟩,
    fun h => isDonsker_scaledIocClass hcrit hP hq0 hanti h.2 h.1⟩

/-- **Non-vacuity of Example 2.11.15, (ii) ⇒ (i)** (`isDonsker_scaledIocClass`): for `q ≡ 1`
and the uniform law on `[0, 1]`, all hypotheses hold. The class is the infinite class
`{1_{(0,t]} : 0 < t ≤ 1/2}`; its pre-Gaussianity is obtained from Example 2.11.16
(`isDonsker_of_monotoneOn`, monotone paths `t ↦ 1_{(0,t]}(y)`) and `IsDonsker.isPreGaussian`, so
the conclusion is not new here: the example only shows that the hypotheses are consistent, for
an infinite class, also for `isDonsker_of_isPreGaussian`. Proposition 2.2.21 is taken as a
hypothesis, as in the theorem. -/
theorem isDonsker_scaledIocClass_one (hcrit : GaussianContinuityMajorizingCriterion) :
    ∃ (_ : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1))),
      IsDonsker (volume.restrict (Icc (0 : ℝ) 1)) (scaledIocClass fun _ => 1) := by
  have hprob : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
  refine ⟨hprob, isDonsker_scaledIocClass hcrit ?_ (fun _ _ => zero_le_one)
    (fun _ _ _ _ _ => le_rfl) ?_ ?_⟩
  · rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num)))]
  · simp only [inv_one, mul_one]
    have h := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · refine IsDonsker.isPreGaussian_scaledIocClass ?_
    have hbd : ∀ t : ℝ, MemLp (fun y : ℝ => (Ioc (0 : ℝ) t).indicator (fun _ => (1 : ℝ)) y) 2
        (volume.restrict (Icc (0 : ℝ) 1)) := fun t =>
      MemLp.of_bound ((measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable) 1
        (ae_of_all _ fun y => by by_cases hy : y ∈ Ioc (0 : ℝ) t <;> simp [hy])
    have hD := isDonsker_of_monotoneOn (P := volume.restrict (Icc (0 : ℝ) 1))
      (Z := fun y t => (Ioc (0 : ℝ) t).indicator (fun _ => (1 : ℝ)) y) (a := 0) (b := 1 / 2)
      (by norm_num) (fun t => measurable_const.indicator measurableSet_Ioc)
      (fun y s _ t _ hst => ?_) (hbd 0) (hbd (1 / 2))
    · refine hD.mono ?_
      rintro _ ⟨⟨t, ht⟩, rfl⟩
      refine ⟨⟨t, ht.1.le, ht.2⟩, ?_⟩
      funext y
      simp [scaledIocIndicator]
    · by_cases hy : y ∈ Ioc (0 : ℝ) s
      · simp [indicator_of_mem hy, indicator_of_mem (show y ∈ Ioc (0 : ℝ) t from
          ⟨hy.1, hy.2.trans hst⟩)]
      · simp only [indicator_of_notMem hy]
        exact indicator_nonneg (fun _ _ => zero_le_one) y

end WeightedIoc

end EmpiricalProcess
