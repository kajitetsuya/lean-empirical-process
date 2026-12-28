/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ProductMeasurability
import EmpiricalProcess.Outer.ExtendedOuter

/-!
# Theorem 1.11.3 for signed functions

van der Vaart and Wellner (2023), Theorem 1.11.3 (convergence of means, p. 68), for a real
function `f` of either sign, with the book's extended-real outer expectation `E* f(Xα)`
(`erealOuterExp` of `EmpiricalProcess.Outer.ExtendedOuter`). The case `f ≥ 0` with `[0, ∞]`-valued
outer expectations is in `EmpiricalProcess.Weak.ExtendedContinuousMapping`.

## Main declarations

* `ereal_toENNReal_add_coe_ennreal`, `erealIntegral_add_coe_ennreal_le`: `E(U + W) ≤ E U + E W`
  for measurable `U` whose expectation exists and measurable `W ≥ 0` with `E W < ∞`.
* `erealOuterExp_le_outerExp_add`, `outerExp_sub_le_erealOuterExp`: for a real map `T` and a
  bounded real map `S`, `E* T` lies within `E*|T − S|` of the real outer expectation `E* S`.
* `outerLIntegral_sub_le`: `E*(|T| − B) ≤ E*|T| − (E_* B − η)` for `0 ≤ B ≤ |T|` bounded.
* **Theorem 1.11.3 (ii)**: `tendsto_erealOuterExp_of_limsup_le`.
* **Theorem 1.11.3 (i)**: `tendsto_erealOuterExp_of_unifIntegrable`.

## Deviations from the book

* `E f(X)` is the Bochner integral `∫ f(Z) dP` of the limit variable `Z` (finite under the
  hypotheses), coerced to `EReal`; `E*|f(Xα)|` and `E|f(X)|` are `[0, ∞]`-valued, as in the
  nonnegative case. The limit law is `P ∘ Z⁻¹` with `Z` Borel measurable and `D0`-valued.
* The book's proof of (ii) bounds `|E* f(Xα) − E* f^M(Xα)|` by `E*| |f(Xα)| − |f^M(Xα)| |` and
  uses `lim E_*|f^M(Xα)| = E|f^M(X)|`; here the first bound is proved for the extended-real outer
  integral directly from measurable majorants (it needs `E*|f(Xα) − f^M(Xα)| < ∞`, which holds
  eventually), and the second through `outerLIntegral_sub_le`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Additivity of the extended-real integral -/

section Additivity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Pointwise identity: `(u + w)⁺ + u⁻ = u⁺ + w + (u + w)⁻` for `u ∈ [−∞, ∞]`, `w ∈ [0, ∞]`. -/
theorem ereal_toENNReal_add_coe_ennreal (u : EReal) (w : ℝ≥0∞) :
    (u + w).toENNReal + (-u).toENNReal = u.toENNReal + w + (-(u + w)).toENNReal := by
  induction u using EReal.rec with
  | bot => simp
  | top => simp [EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot w)]
  | coe x =>
    rcases eq_or_ne w ⊤ with rfl | hw
    · simp
    · obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ w = ENNReal.ofReal r :=
        ⟨w.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hw).symm⟩
      rw [EReal.coe_ennreal_ofReal, max_eq_left hr, ← EReal.coe_add, ← EReal.coe_neg,
        ← EReal.coe_neg, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
        EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
        EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
        EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe, EReal.toReal_coe,
        EReal.toReal_coe, EReal.toReal_coe]
      rcases le_total 0 x with hx | hx
      · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 hx),
          ENNReal.ofReal_of_nonpos (by linarith : -(x + r) ≤ 0), add_zero, add_zero,
          ENNReal.ofReal_add hx hr]
      · rcases le_total 0 (x + r) with hxr | hxr
        · rw [ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_of_nonpos (by linarith : -(x + r) ≤ 0),
            add_zero, zero_add, ← ENNReal.ofReal_add hxr (by linarith : 0 ≤ -x)]
          congr 1
          ring
        · rw [ENNReal.ofReal_of_nonpos hxr, ENNReal.ofReal_of_nonpos hx, zero_add, zero_add,
            ← ENNReal.ofReal_add hr (by linarith : 0 ≤ -(x + r))]
          congr 1
          ring

/-- `E(U + W) ≤ E U + E W` for a measurable `U : Ω → EReal` whose expectation exists and a
measurable `W ≥ 0` with `E W < ∞` (Mathlib's conventions for `±∞`). -/
theorem erealIntegral_add_coe_ennreal_le {U : Ω → EReal} (hU : Measurable U) {W : Ω → ℝ≥0∞}
    (hW : Measurable W) (hWfin : ∫⁻ ω, W ω ∂μ ≠ ⊤) (hE : ErealIntegralExists μ U) :
    erealIntegral μ (fun ω => U ω + W ω) ≤
      erealIntegral μ U + ((∫⁻ ω, W ω ∂μ : ℝ≥0∞) : EReal) := by
  have hUW : Measurable fun ω => U ω + (W ω : EReal) :=
    hU.add (measurable_coe_ennreal_ereal.comp hW)
  have hid : ∫⁻ ω, (U ω + W ω).toENNReal ∂μ + ∫⁻ ω, (-U ω).toENNReal ∂μ =
      ∫⁻ ω, (U ω).toENNReal ∂μ + ∫⁻ ω, W ω ∂μ + ∫⁻ ω, (-(U ω + W ω)).toENNReal ∂μ := by
    calc ∫⁻ ω, (U ω + W ω).toENNReal ∂μ + ∫⁻ ω, (-U ω).toENNReal ∂μ
        = ∫⁻ ω, ((U ω + W ω).toENNReal + (-U ω).toENNReal) ∂μ :=
          (lintegral_add_left hUW.ereal_toENNReal _).symm
      _ = ∫⁻ ω, ((U ω).toENNReal + W ω + (-(U ω + W ω)).toENNReal) ∂μ :=
          lintegral_congr fun ω => ereal_toENNReal_add_coe_ennreal (U ω) (W ω)
      _ = ∫⁻ ω, ((U ω).toENNReal + W ω) ∂μ + ∫⁻ ω, (-(U ω + W ω)).toENNReal ∂μ :=
          lintegral_add_left (hU.ereal_toENNReal.add hW) _
      _ = _ := by rw [lintegral_add_left hU.ereal_toENNReal]
  unfold erealIntegral
  set P' := ∫⁻ ω, (U ω + W ω).toENNReal ∂μ
  set N := ∫⁻ ω, (-U ω).toENNReal ∂μ
  set P := ∫⁻ ω, (U ω).toENNReal ∂μ
  set w := ∫⁻ ω, W ω ∂μ
  set N' := ∫⁻ ω, (-(U ω + W ω)).toENNReal ∂μ
  have hbot : ∀ x : ℝ≥0∞, (x : EReal) - ((⊤ : ℝ≥0∞) : EReal) = ⊥ := fun x => by
    rw [EReal.coe_ennreal_top, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
  by_cases hN : N = ⊤
  · have hP : P ≠ ⊤ := hE.resolve_right (not_not.2 hN)
    have hN' : N' = ⊤ := by
      by_contra h
      rw [hN, add_top] at hid
      exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hP, hWfin⟩, h⟩ hid.symm
    rw [hN', hbot]
    exact bot_le
  · by_cases hN' : N' = ⊤
    · rw [hN', hbot]
      exact bot_le
    · by_cases hP : P = ⊤
      · rw [hP, EReal.coe_ennreal_top, EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.2 hN),
          EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot w)]
        exact le_top
      · have hP' : P' ≠ ⊤ := fun h => by
          rw [h, top_add] at hid
          exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hP, hWfin⟩, hN'⟩ hid.symm
        have hr := congrArg ENNReal.toReal hid
        rw [ENNReal.toReal_add hP' hN, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hP, hWfin⟩) hN',
          ENNReal.toReal_add hP hWfin] at hr
        rw [← EReal.coe_ennreal_toReal hP', ← EReal.coe_ennreal_toReal hN',
          ← EReal.coe_ennreal_toReal hP, ← EReal.coe_ennreal_toReal hN,
          ← EReal.coe_ennreal_toReal hWfin, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        linarith

end Additivity

/-! ### Comparison with a bounded map -/

section Compare

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- `T ≤ S + |T − S|`, with `|T − S|` replaced by its measurable cover. -/
theorem coe_le_coe_add_measurableCover (T S : Ω → ℝ) (ω : Ω) :
    (T ω : EReal) ≤ (S ω : EReal) +
      (measurableCover μ (fun ω => ENNReal.ofReal |T ω - S ω|) ω : EReal) := by
  have h1 : ((T ω - S ω : ℝ) : EReal) ≤
      (measurableCover μ (fun ω => ENNReal.ofReal |T ω - S ω|) ω : EReal) := by
    refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (le_measurableCover μ (fun ω => ENNReal.ofReal |T ω - S ω|) ω))
    rw [EReal.coe_ennreal_ofReal]
    exact EReal.coe_le_coe_iff.2 ((le_abs_self _).trans (le_max_left _ _))
  calc (T ω : EReal) = (S ω : EReal) + ((T ω - S ω : ℝ) : EReal) := by
        rw [← EReal.coe_add]; congr 1; ring
    _ ≤ _ := add_le_add le_rfl h1

/-- **Upper comparison** (proof of Theorem 1.11.3, p. 68): for a real map `T` and a bounded real
map `S` with `E*|T − S| < ∞`, `E* T ≤ E* S + E*|T − S|`. -/
theorem erealOuterExp_le_outerExp_add {T S : Ω → ℝ} {M : ℝ} (hS : ∀ ω, |S ω| ≤ M)
    (hw : outerLIntegral μ (fun ω => ENNReal.ofReal |T ω - S ω|) ≠ ⊤) :
    erealOuterExp μ (fun ω => (T ω : EReal)) ≤
      ((outerExp μ S + (outerLIntegral μ fun ω => ENNReal.ofReal |T ω - S ω|).toReal : ℝ) :
        EReal) := by
  set w := outerLIntegral μ fun ω => ENNReal.ofReal |T ω - S ω|
  set W := measurableCover μ fun ω => ENNReal.ofReal |T ω - S ω|
  have hWm : Measurable W := measurable_measurableCover _ _
  have hWint : ∫⁻ ω, W ω ∂μ = w := (outerLIntegral_eq_lintegral_measurableCover _).symm
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hq := EReal.coe_lt_coe_iff.1 h1
  set η := q - (outerExp μ S + w.toReal)
  have hη : 0 < η := by simp only [η]; linarith
  obtain ⟨U, hUm, hUi, hSU, hU⟩ := exists_measurable_majorant_lt (μ := μ) ⟨M, hS⟩ hη
  set U₂ : Ω → ℝ := fun ω => min (U ω) M
  have hU₂m : Measurable U₂ := hUm.min measurable_const
  have hSU₂ : ∀ ω, S ω ≤ U₂ ω := fun ω => le_min (hSU ω) (le_of_abs_le (hS ω))
  have hU₂b : ∀ ω, |U₂ ω| ≤ M := fun ω => abs_le.2
    ⟨(neg_le_of_abs_le (hS ω)).trans (hSU₂ ω), min_le_right _ _⟩
  have hU₂i : Integrable U₂ μ := integrable_of_forall_abs_le hU₂m hU₂b
  have hU₂U : ∫ ω, U₂ ω ∂μ ≤ ∫ ω, U ω ∂μ := integral_mono hU₂i hUi fun ω => min_le_left _ _
  have hge : ∀ ω, -(M : EReal) ≤ (U₂ ω : EReal) := fun ω => by
    rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.2 (neg_le_of_abs_le (hU₂b ω))
  have hE : ErealIntegralExists μ fun ω => (U₂ ω : EReal) := erealIntegralExists_of_ge hge
  have hU₂e : Measurable fun ω => (U₂ ω : EReal) := measurable_coe_real_ereal.comp hU₂m
  have hV : Measurable fun ω => (U₂ ω : EReal) + (W ω : EReal) :=
    hU₂e.add (measurable_coe_ennreal_ereal.comp hWm)
  have hTV : ∀ ω, (T ω : EReal) ≤ (U₂ ω : EReal) + (W ω : EReal) := fun ω =>
    (coe_le_coe_add_measurableCover (μ := μ) T S ω).trans
      (add_le_add (EReal.coe_le_coe_iff.2 (hSU₂ ω)) le_rfl)
  have hVE : ErealIntegralExists μ fun ω => (U₂ ω : EReal) + (W ω : EReal) :=
    erealIntegralExists_of_ge fun ω => (hge ω).trans
      (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))
  have hint : erealIntegral μ (fun ω => (U₂ ω : EReal)) = ((∫ ω, U₂ ω ∂μ : ℝ) : EReal) := by
    rw [erealIntegral_eq_integral_toReal (Eventually.of_forall fun ω =>
      ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩)]
    · simp only [EReal.toReal_coe]
    · simpa only [EReal.toReal_coe] using hU₂i
  have key := (erealOuterExp_le hV hTV hVE).trans
    (erealIntegral_add_coe_ennreal_le hU₂e hWm
      (hWint ▸ hw) hE)
  rw [hint, hWint, ← EReal.coe_ennreal_toReal hw, ← EReal.coe_add] at key
  have : ∫ ω, U₂ ω ∂μ + w.toReal < q := by simp only [η] at hU; linarith
  exact absurd (key.trans_lt (EReal.coe_lt_coe_iff.2 this)) (not_lt.2 h2.le)

/-- **Lower comparison** (proof of Theorem 1.11.3, p. 68): for a real map `T` and a bounded real
map `S` with `E*|T − S| < ∞`, `E* S − E*|T − S| ≤ E* T`. -/
theorem outerExp_sub_le_erealOuterExp {T S : Ω → ℝ} {M : ℝ} (hS : ∀ ω, |S ω| ≤ M)
    (hw : outerLIntegral μ (fun ω => ENNReal.ofReal |T ω - S ω|) ≠ ⊤) :
    ((outerExp μ S - (outerLIntegral μ fun ω => ENNReal.ofReal |T ω - S ω|).toReal : ℝ) :
        EReal) ≤ erealOuterExp μ (fun ω => (T ω : EReal)) := by
  set w := outerLIntegral μ fun ω => ENNReal.ofReal |T ω - S ω|
  set W := measurableCover μ fun ω => ENNReal.ofReal |S ω - T ω|
  have hWm : Measurable W := measurable_measurableCover _ _
  have hWw : outerLIntegral μ (fun ω => ENNReal.ofReal |S ω - T ω|) = w := by
    simp only [w, abs_sub_comm]
  have hWint : ∫⁻ ω, W ω ∂μ = w := by
    rw [← hWw]; exact (outerLIntegral_eq_lintegral_measurableCover _).symm
  refine le_erealOuterExp fun U hU hTU hE => ?_
  have hadd := erealIntegral_add_coe_ennreal_le hU hWm (hWint ▸ hw) hE
  have hSle : ∀ ω, (S ω : EReal) ≤ min (U ω + (W ω : EReal)) (M : EReal) := fun ω =>
    le_min ((coe_le_coe_add_measurableCover (μ := μ) S T ω).trans
      (add_le_add (hTU ω) le_rfl)) (EReal.coe_le_coe_iff.2 (le_of_abs_le (hS ω)))
  have hmeas : Measurable fun ω => min (U ω + (W ω : EReal)) (M : EReal) :=
    (hU.add (measurable_coe_ennreal_ereal.comp hWm)).min measurable_const
  have hge : ∀ ω, -(M : EReal) ≤ min (U ω + (W ω : EReal)) (M : EReal) := fun ω => by
    refine le_trans ?_ (hSle ω)
    rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.2 (neg_le_of_abs_le (hS ω))
  have h1 : ((outerExp μ S : ℝ) : EReal) ≤ erealIntegral μ U + (w : EReal) := by
    rw [← erealOuterExp_coe_eq_outerExp ⟨M, hS⟩, ← hWint]
    exact ((erealOuterExp_le hmeas hSle (erealIntegralExists_of_ge hge)).trans
      (erealIntegral_mono_ae (Eventually.of_forall fun ω => min_le_left _ _))).trans hadd
  rw [← EReal.coe_ennreal_toReal hw] at h1
  calc ((outerExp μ S - w.toReal : ℝ) : EReal)
      = ((outerExp μ S : ℝ) : EReal) + ((-w.toReal : ℝ) : EReal) := by
        rw [← EReal.coe_add, sub_eq_add_neg]
    _ ≤ (erealIntegral μ U + ((w.toReal : ℝ) : EReal)) + ((-w.toReal : ℝ) : EReal) :=
        add_le_add h1 le_rfl
    _ = erealIntegral μ U := by
        rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

/-- `E*(|T| − B) ≤ E*|T| − (E_* B − η)` in `[0, ∞]`, for `0 ≤ B ≤ min(|T|, M)` and `η > 0`. -/
theorem outerLIntegral_sub_le {T B : Ω → ℝ} {M : ℝ} (hB0 : ∀ ω, 0 ≤ B ω)
    (hBT : ∀ ω, B ω ≤ |T ω|) (hBM : ∀ ω, B ω ≤ M) {η : ℝ} (hη : 0 < η) :
    outerLIntegral μ (fun ω => ENNReal.ofReal (|T ω| - B ω)) ≤
      outerLIntegral μ (fun ω => ENNReal.ofReal |T ω|) - ENNReal.ofReal (innerExp μ B - η) := by
  obtain ⟨U, V, -, hVm, hBV, hV0, -, hV⟩ := exists_majorant_minorant (μ := μ) hB0 hBM hη
  set C := measurableCover μ fun ω => ENNReal.ofReal |T ω|
  have hCm : Measurable C := measurable_measurableCover _ _
  have hVb : ∀ ω, |V ω| ≤ M := fun ω => by
    rw [abs_of_nonneg (hV0 ω).1]; exact ((hBV ω).1).trans (hBM ω)
  have hVi : Integrable V μ := integrable_of_forall_abs_le hVm hVb
  have hVC : ∀ ω, ENNReal.ofReal (V ω) ≤ C ω := fun ω =>
    (ENNReal.ofReal_le_ofReal (((hBV ω).1).trans (hBT ω))).trans
      (le_measurableCover μ (fun ω => ENNReal.ofReal |T ω|) ω)
  have hVfin : ∫⁻ ω, ENNReal.ofReal (V ω) ∂μ ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hVi (Eventually.of_forall fun ω => (hV0 ω).1)]
    exact ENNReal.ofReal_ne_top
  calc outerLIntegral μ (fun ω => ENNReal.ofReal (|T ω| - B ω))
      ≤ ∫⁻ ω, (C ω - ENNReal.ofReal (V ω)) ∂μ := by
        refine outerLIntegral_le_lintegral (hCm.sub (ENNReal.measurable_ofReal.comp hVm))
          fun ω => ?_
        calc ENNReal.ofReal (|T ω| - B ω) ≤ ENNReal.ofReal (|T ω| - V ω) :=
              ENNReal.ofReal_le_ofReal (by linarith [(hBV ω).1])
          _ = ENNReal.ofReal |T ω| - ENNReal.ofReal (V ω) := ENNReal.ofReal_sub _ (hV0 ω).1
          _ ≤ C ω - ENNReal.ofReal (V ω) :=
              tsub_le_tsub_right (le_measurableCover μ (fun ω => ENNReal.ofReal |T ω|) ω) _
    _ = ∫⁻ ω, C ω ∂μ - ∫⁻ ω, ENNReal.ofReal (V ω) ∂μ :=
        lintegral_sub (ENNReal.measurable_ofReal.comp hVm) hVfin
          (Eventually.of_forall hVC)
    _ ≤ outerLIntegral μ (fun ω => ENNReal.ofReal |T ω|) - ENNReal.ofReal (innerExp μ B - η) := by
        rw [← outerLIntegral_eq_lintegral_measurableCover,
          ← ofReal_integral_eq_lintegral_ofReal hVi (Eventually.of_forall fun ω => (hV0 ω).1)]
        exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal hV.le) _

end Compare

/-! ### Theorem 1.11.3 -/

section Means

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  {X : ∀ i, Ω i → D} {D0 : Set D}
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P] {Z : Ω' → D}

/-- `|y − y^M| = |y| − min(|y|, M)` for the truncation `y^M = max(−M, min(y, M))`, `M ≥ 0`. -/
theorem abs_sub_clampM {y M : ℝ} (hM : 0 ≤ M) :
    |y - max (-M) (min y M)| = |y| - min |y| M := by
  rcases le_total y M with h1 | h1
  · rcases le_total (-M) y with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2, sub_self, abs_zero,
        min_eq_left (abs_le.2 ⟨h2, h1⟩), sub_self]
    · rw [min_eq_left h1, max_eq_left h2, abs_of_nonpos (by linarith : y - -M ≤ 0),
        abs_of_nonpos (by linarith : y ≤ 0), min_eq_right (by linarith : M ≤ -y)]
      ring
  · rw [min_eq_right h1, max_eq_right (by linarith : -M ≤ M),
      abs_of_nonneg (by linarith : 0 ≤ y - M), abs_of_nonneg (by linarith : 0 ≤ y),
      min_eq_right h1]

/-- **Theorem 1.11.3 (ii)** (p. 68), for real `f` of either sign: let `f : D → ℝ` be continuous at
every point of `D0`, and let `Xα ⇝ Z` with `Z` Borel measurable and taking values in `D0`. If
`limsup E*|f(Xα)| ≤ E|f(Z)| < ∞`, then `E* f(Xα) → E f(Z)`, with the extended-real outer
expectation `E*`. -/
theorem tendsto_erealOuterExp_of_limsup_le {f : D → ℝ} (hc : ∀ x ∈ D0, ContinuousAt f x)
    (hZ : Measurable Z) (hZ0 : ∀ ω, Z ω ∈ D0) (hX : WeakConv μ X l (P.map Z))
    (hlim : limsup (fun i => outerLIntegral (μ i) fun ω => ENNReal.ofReal |f (X i ω)|) l ≤
      ∫⁻ ω, ENNReal.ofReal |f (Z ω)| ∂P)
    (hfin : ∫⁻ ω, ENNReal.ofReal |f (Z ω)| ∂P ≠ ⊤) :
    Tendsto (fun i => erealOuterExp (μ i) fun ω => (f (X i ω) : EReal)) l
      (𝓝 ((∫ ω, f (Z ω) ∂P : ℝ) : EReal)) := by
  -- `E*|f(Xα)| → E|f(Z)|`
  have hca : ∀ x ∈ D0, ContinuousAt (fun x => |f x|) x := fun x hx => (hc x hx).abs
  have hF := tendsto_outerLIntegral_of_limsup_le (f := fun x => |f x|) (fun x => abs_nonneg _)
    hca hZ hZ0 hX (by simpa using hlim)
  have haem : ∀ {g : D → ℝ}, (∀ x ∈ D0, ContinuousAt g x) → AEMeasurable (fun ω => g (Z ω)) P :=
    fun {g} hg => aemeasurable_comp_of_continuousOn hZ hZ0 MeasurableSet.univ (by simp)
      fun x hx => (hg x hx.1).continuousWithinAt
  have hZi : Integrable (fun ω => f (Z ω)) P := by
    refine ⟨(haem hc).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp only [Real.eNorm_eq_ofReal_abs]
    exact hfin.lt_top
  have hZai : Integrable (fun ω => |f (Z ω)|) P := hZi.abs
  -- truncation levels with small tails
  have hmc : Tendsto (fun n : ℕ => ∫ ω, min |f (Z ω)| (n : ℝ) ∂P) atTop
      (𝓝 (∫ ω, |f (Z ω)| ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => |f (Z ω)|)
      (fun n => ((haem hca).min aemeasurable_const).aestronglyMeasurable) hZai
      (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))]
      exact min_le_left _ _
    · refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |f (Z ω)|) fun n hn => ?_
      exact min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
  have hclampb : ∀ M : ℝ, 0 ≤ M → ∀ y : ℝ, |max (-M) (min y M)| ≤ M := fun M hM y =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hclampc : ∀ M : ℝ, ∀ x ∈ D0, ContinuousAt (fun x => max (-M) (min (f x) M)) x :=
    fun M x hx => continuousAt_const.max ((hc x hx).min continuousAt_const)
  set r := ∫ ω, f (Z ω) ∂P with hr
  -- the main estimate: for every `ε > 0`, eventually `E* f(Xα)` is within `6ε` of `r`
  have main : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      ((r - 6 * ε : ℝ) : EReal) ≤ erealOuterExp (μ i) (fun ω => (f (X i ω) : EReal)) ∧
      erealOuterExp (μ i) (fun ω => (f (X i ω) : EReal)) ≤ ((r + 6 * ε : ℝ) : EReal) := by
    intro ε hε
    obtain ⟨n, hn⟩ := ((hmc.eventually (Metric.ball_mem_nhds _ hε))).exists
    set M : ℝ := (n : ℝ) with hMdef
    have hM : 0 ≤ M := Nat.cast_nonneg n
    rw [Real.dist_eq] at hn
    obtain ⟨hn1, hn2⟩ := abs_lt.1 hn
    have hmi : Integrable (fun ω => min |f (Z ω)| M) P :=
      (integrable_const M).mono' ((haem hca).min aemeasurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hM)]
          exact min_le_right _ _)
    -- `|E f^M(Z) − E f(Z)| < ε`
    have hclampZ : |∫ ω, max (-M) (min (f (Z ω)) M) ∂P - r| ≤
        ∫ ω, |f (Z ω)| ∂P - ∫ ω, min |f (Z ω)| M ∂P := by
      have hci : Integrable (fun ω => max (-M) (min (f (Z ω)) M)) P :=
        (integrable_const M).mono' (haem (hclampc M)).aestronglyMeasurable
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hclampb M hM _)
      rw [hr, ← integral_sub hci hZi, ← integral_sub hZai hmi]
      refine (abs_integral_le_integral_abs).trans (le_of_eq (integral_congr_ae
        (Eventually.of_forall fun ω => ?_)))
      simp only
      rw [abs_sub_comm, abs_sub_clampM hM]
    -- the three eventual estimates
    have hE1 : ∀ᶠ i in l, outerLIntegral (μ i) (fun ω => ENNReal.ofReal |f (X i ω)|) <
        ENNReal.ofReal (∫ ω, |f (Z ω)| ∂P + ε) := by
      refine hF.eventually (gt_mem_nhds ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal hZai (Eventually.of_forall fun ω => abs_nonneg _)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
    have hE2 : ∀ᶠ i in l, ∫ ω, min |f (Z ω)| M ∂P - ε <
        innerExp (μ i) (fun ω => min |f (X i ω)| M) := by
      have := tendsto_outerExp_of_continuousAt (h := fun x => -min |f x| M)
        ⟨M, fun x => show |-min |f x| M| ≤ M from (abs_neg _).trans_le
          ((abs_of_nonneg (le_min (abs_nonneg _) hM)).trans_le (min_le_right _ _))⟩
        (fun x hx => ((hc x hx).abs.min continuousAt_const).neg) hZ hZ0 hX
      have h' := this.neg
      rw [integral_neg, neg_neg] at h'
      refine (h'.eventually (lt_mem_nhds (sub_lt_self _ hε))).mono fun i hi => ?_
      simpa [innerExp] using hi
    have hE3 : ∀ᶠ i in l, |outerExp (μ i) (fun ω => max (-M) (min (f (X i ω)) M)) -
        ∫ ω, max (-M) (min (f (Z ω)) M) ∂P| < ε := by
      have := tendsto_outerExp_of_continuousAt (h := fun x => max (-M) (min (f x) M))
        ⟨M, fun x => hclampb M hM (f x)⟩ (hclampc M) hZ hZ0 hX
      exact (Metric.tendsto_nhds.1 this ε hε).mono fun i hi => by rwa [Real.dist_eq] at hi
    filter_upwards [hE1, hE2, hE3] with i h1 h2 h3
    set T : Ω i → ℝ := fun ω => f (X i ω)
    set S : Ω i → ℝ := fun ω => max (-M) (min (f (X i ω)) M)
    have hSb : ∀ ω, |S ω| ≤ M := fun ω => hclampb M hM _
    -- `w = E*|T − S| ≤ 4ε`
    have hwe : (fun ω => ENNReal.ofReal |T ω - S ω|) =
        fun ω => ENNReal.ofReal (|T ω| - min |T ω| M) := by
      funext ω; simp only [T, S]; rw [abs_sub_clampM hM]
    have hwle := outerLIntegral_sub_le (μ := μ i) (T := T) (B := fun ω => min |T ω| M)
      (fun ω => le_min (abs_nonneg _) hM) (fun ω => min_le_left _ _)
      (fun ω => min_le_right _ _) hε
    rw [← hwe] at hwle
    set A := outerLIntegral (μ i) fun ω => ENNReal.ofReal |T ω|
    set w := outerLIntegral (μ i) fun ω => ENNReal.ofReal |T ω - S ω|
    have hA : A ≠ ⊤ := ne_top_of_lt h1
    have hw : w ≠ ⊤ := ne_top_of_le_ne_top hA (hwle.trans tsub_le_self)
    have hAr : A.toReal < ∫ ω, |f (Z ω)| ∂P + ε := ENNReal.toReal_lt_of_lt_ofReal h1
    have hwr : w.toReal ≤ 4 * ε := by
      set I := innerExp (μ i) (fun ω => min |T ω| M) with hI
      have hsub : (A - ENNReal.ofReal (I - ε)).toReal ≤ max (A.toReal - (I - ε)) 0 := by
        rcases le_total (ENNReal.ofReal (I - ε)) A with hle | hle
        · rw [ENNReal.toReal_sub_of_le hle hA, ENNReal.toReal_ofReal']
          have := le_max_left (I - ε) 0
          exact le_max_of_le_left (by linarith)
        · rw [tsub_eq_zero_of_le hle, ENNReal.toReal_zero]
          exact le_max_right _ _
      have := (ENNReal.toReal_mono (ENNReal.sub_ne_top hA) hwle).trans hsub
      refine this.trans (max_le ?_ (by linarith))
      linarith
    refine ⟨?_, ?_⟩
    · refine le_trans (EReal.coe_le_coe_iff.2 ?_) (outerExp_sub_le_erealOuterExp hSb hw)
      have := abs_le.1 hclampZ
      have := abs_lt.1 h3
      linarith
    · refine (erealOuterExp_le_outerExp_add hSb hw).trans (EReal.coe_le_coe_iff.2 ?_)
      have := abs_le.1 hclampZ
      have := abs_lt.1 h3
      linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨a', haa', ha'r⟩ := EReal.lt_iff_exists_real_btwn.1 ha
    have hgap : a' < r := EReal.coe_lt_coe_iff.1 ha'r
    filter_upwards [main ((r - a') / 12) (by linarith)] with i hi
    exact haa'.trans_le ((EReal.coe_le_coe_iff.2 (by linarith)).trans hi.1)
  · intro b hb
    obtain ⟨b', hrb', hb'b⟩ := EReal.lt_iff_exists_real_btwn.1 hb
    have hgap : r < b' := EReal.coe_lt_coe_iff.1 hrb'
    filter_upwards [main ((b' - r) / 12) (by linarith)] with i hi
    exact (hi.2.trans (EReal.coe_le_coe_iff.2 (by linarith))).trans_lt hb'b

/-- **Theorem 1.11.3 (i)** (p. 68), for real `f` of either sign: if `f(Xα)` is asymptotically
uniformly integrable, then `E* f(Xα) → E f(Z)` with the extended-real outer expectation. -/
theorem tendsto_erealOuterExp_of_unifIntegrable {f : D → ℝ}
    (hc : ∀ x ∈ D0, ContinuousAt f x) (hZ : Measurable Z) (hZ0 : ∀ ω, Z ω ∈ D0)
    (hX : WeakConv μ X l (P.map Z))
    (hUI : Tendsto (fun M : ℝ => limsup (fun i => outerLIntegral (μ i) fun ω =>
      {ω' | M < |f (X i ω')|}.indicator (fun ω' => ENNReal.ofReal |f (X i ω')|) ω) l) atTop
      (𝓝 0)) :
    Tendsto (fun i => erealOuterExp (μ i) fun ω => (f (X i ω) : EReal)) l
      (𝓝 ((∫ ω, f (Z ω) ∂P : ℝ) : EReal)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hca : ∀ x ∈ D0, ContinuousAt (fun x => |f x|) x := fun x hx => (hc x hx).abs
  have hUI' : Tendsto (fun M : ℝ => limsup (fun i => outerLIntegral (μ i) fun ω =>
      {ω' | M < |(fun x => |f x|) (X i ω')|}.indicator
        (fun ω' => ENNReal.ofReal |(fun x => |f x|) (X i ω')|) ω) l) atTop (𝓝 0) := by
    simpa only [abs_abs] using hUI
  have hF := tendsto_outerLIntegral_of_unifIntegrable (f := fun x => |f x|)
    (fun x => abs_nonneg _) hca hZ hZ0 hX hUI'
  have hfin := lintegral_lt_top_of_unifIntegrable (f := fun x => |f x|)
    (fun x => abs_nonneg _) hca hZ hZ0 hX hUI'
  exact tendsto_erealOuterExp_of_limsup_le hc hZ hZ0 hX hF.limsup_eq.le hfin.ne

end Means

end EmpiricalProcess
