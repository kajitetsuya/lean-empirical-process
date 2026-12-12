/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.Contiguity
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-!
# Mutual contiguity through log likelihood ratios

van der Vaart and Wellner (2023), §3.11, Theorem 3.11.9 (p. 553): two nets `Pα, Qα` are mutually
contiguous iff every weak limit of the log likelihood ratios `log dPα/dQα` (under `Qα`) and
`log dQα/dPα` (under `Pα`) in the extended real line is concentrated on `ℝ`; equivalently iff
every weak limit `L` of `log dPα/dQα` under `Qα` satisfies `L(ℝ) = 1` and `∫ eˣ dL(x) = 1`.

The log likelihood ratio is `logLikelihoodRatio Q P = log (dQ/dP)` with values in `EReal`
(`[−∞, ∞]`), `log 0 = −∞`, built from the real likelihood ratio `likelihoodRatio Q P` of
`EmpiricalProcess.Statistics.Contiguity` through Mathlib's `ENNReal.log`. The extended
exponential `EReal.exp : [−∞, ∞] → [0, ∞]` has `exp(−∞) = 0`, `exp ∞ = ∞`.

## Main results

* `mutuallyContiguous_iff_logLikelihoodRatio_measure`: **Theorem 3.11.9, (i) ⇔ (ii).**
* `mutuallyContiguous_iff_logLikelihoodRatio_lintegral`: **Theorem 3.11.9, (i) ⇔ (iii).**
* One-sided forms: `Contiguous.logLikelihoodRatio_measure_range` (`Qα ◁ Pα` gives `L(ℝ) = 1`)
  and `Contiguous.logLikelihoodRatio_lintegral_exp` (`Pα ◁ Qα` gives `∫ eˣ dL = 1`).
* `mutuallyContiguous_const_logLikelihoodRatio`: non-vacuity, `Pα = Qα` with `log dP/dQ ⇝ δ₀`.

## Conventions and deviations

* Weak convergence in `[−∞, ∞]` is `WeakConv` for `EReal` with its order topology and Borel
  σ-field. Subnets are nontrivial filters `l' ≤ l` and the limits are probability measures, as in
  Theorem 3.11.2 (`EmpiricalProcess.Statistics.Contiguity`).
* `L(ℝ) = 1` is `L (range ((↑) : ℝ → EReal)) = 1`, and `∫ eˣ dL(x)` is the lower Lebesgue
  integral of `EReal.exp`. The book's convention `log 0 = −∞` is `ENNReal.log 0 = ⊥`.
* The proof follows the book (Theorem 3.11.2 (ii) and (iii) applied through the continuous map
  `x ↦ log x⁺` from `ℝ` to `[−∞, ∞]`); identifying an arbitrary limit in `[−∞, ∞]` with the
  image of a limit of the likelihood ratios uses Prohorov's theorem in `ℝ` along an ultrafilter
  below the subnet and uniqueness of weak limits in the metrizable space `[−∞, ∞]`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal

section LogLR

variable {α : Type*} [MeasurableSpace α]

/-- The map `x ↦ log x⁺` from `ℝ` to `[−∞, ∞]` (with `log 0 = −∞`). -/
noncomputable def erealLog (x : ℝ) : EReal := ENNReal.log (ENNReal.ofReal x)

/-- The log likelihood ratio `log (dQ/dP)` in `[−∞, ∞]`, with `log 0 = −∞` (p. 553). -/
noncomputable def logLikelihoodRatio (Q P : Measure α) (ω : α) : EReal :=
  erealLog (likelihoodRatio Q P ω)

theorem continuous_erealLog : Continuous erealLog :=
  ENNReal.continuous_log.comp ENNReal.continuous_ofReal

theorem measurable_erealLog : Measurable erealLog := continuous_erealLog.measurable

theorem logLikelihoodRatio_eq (Q P : Measure α) (ω : α) :
    logLikelihoodRatio Q P ω = erealLog (likelihoodRatio Q P ω) := rfl

theorem exp_erealLog (x : ℝ) : EReal.exp (erealLog x) = ENNReal.ofReal x :=
  ENNReal.exp_log _

theorem erealLog_mem_range_iff (x : ℝ) : erealLog x ∈ range ((↑) : ℝ → EReal) ↔ 0 < x := by
  unfold erealLog
  rw [ENNReal.log_ofReal]
  split_ifs with hx
  · simp only [mem_range, EReal.coe_ne_bot, exists_false, false_iff, not_lt]
    exact hx
  · exact ⟨fun _ => lt_of_not_ge hx, fun _ => mem_range_self _⟩

theorem erealLog_preimage_range : erealLog ⁻¹' range ((↑) : ℝ → EReal) = Ioi 0 := by
  ext x; exact erealLog_mem_range_iff x

theorem measurableSet_range_coe_ereal : MeasurableSet (range ((↑) : ℝ → EReal)) := by
  have : range ((↑) : ℝ → EReal) = ({⊥, ⊤} : Set EReal)ᶜ := by
    ext x
    induction x using EReal.rec <;> simp
  rw [this]
  exact (measurableSet_singleton _).insert _ |>.compl

end LogLR

section Main

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
  {l : Filter ι}

/-- The law of `log V` for a law `V` of a likelihood ratio: `(V.map erealLog)(ℝ) = V(0, ∞)`. -/
theorem map_erealLog_range (V : Measure ℝ) :
    V.map erealLog (range ((↑) : ℝ → EReal)) = V (Ioi 0) := by
  rw [Measure.map_apply measurable_erealLog measurableSet_range_coe_ereal, erealLog_preimage_range]

/-- `∫ eˣ d(V ∘ log⁻¹)(x) = ∫ v⁺ dV(v)`. -/
theorem lintegral_exp_map_erealLog (V : Measure ℝ) :
    ∫⁻ y, EReal.exp y ∂(V.map erealLog) = ∫⁻ x, ENNReal.ofReal x ∂V := by
  rw [lintegral_map EReal.measurable_exp measurable_erealLog]
  simp only [exp_erealLog]

/-- **Identification of a limit of the log likelihood ratios** (proof of Theorem 3.11.9, p. 553):
if `log dPα/dQα ⇝ L` in `[−∞, ∞]` under `Qα` along a nontrivial `l'`, then there are an
ultrafilter `U ≤ l'` and a probability law `V` on `ℝ` with `dPα/dQα ⇝ V` under `Qα` along `U`
and `L = V ∘ log⁻¹`. -/
theorem exists_weakConv_likelihoodRatio_of_logLikelihoodRatio {l' : Filter ι} [l'.NeBot]
    {L : Measure EReal} [IsProbabilityMeasure L]
    (hL : WeakConv Q (fun i => logLikelihoodRatio (P i) (Q i)) l' L) :
    ∃ U : Ultrafilter ι, (U : Filter ι) ≤ l' ∧ ∃ V : Measure ℝ, IsProbabilityMeasure V ∧
      WeakConv Q (fun i => likelihoodRatio (P i) (Q i)) (U : Filter ι) V ∧ L = V.map erealLog := by
  set U := Ultrafilter.of l'
  have hU : (U : Filter ι) ≤ l' := Ultrafilter.of_le l'
  obtain ⟨V, hV, hconv⟩ := exists_weakConv_ultrafilter (P := Q)
    (fun i => likelihoodRatio (P i) (Q i)) (fun i => measurable_likelihoodRatio _ _)
    (abs_likelihoodRatio_tail (P := Q) (Q := P)) U
  refine ⟨U, hU, V, hV, hconv, ?_⟩
  have h1 : WeakConv Q (fun i => logLikelihoodRatio (P i) (Q i)) (U : Filter ι) (V.map erealLog) :=
    hconv.map continuous_erealLog
  have h2 : WeakConv Q (fun i => logLikelihoodRatio (P i) (Q i)) (U : Filter ι) L :=
    fun f => (hL f).mono_left hU
  exact h2.unique h1

/-- **Theorem 3.11.9, one half of (i) ⇒ (ii)** (p. 553): if `Qα ◁ Pα` and `log dPα/dQα ⇝ L` in
`[−∞, ∞]` under `Qα` along a subnet, then `L(ℝ) = 1`. -/
theorem Contiguous.logLikelihoodRatio_measure_range (h : Contiguous Q P l) {l' : Filter ι}
    (hl' : l' ≤ l) [l'.NeBot] {L : Measure EReal} [IsProbabilityMeasure L]
    (hL : WeakConv Q (fun i => logLikelihoodRatio (P i) (Q i)) l' L) :
    L (range ((↑) : ℝ → EReal)) = 1 := by
  obtain ⟨U, hU, V, hV, hconv, rfl⟩ := exists_weakConv_likelihoodRatio_of_logLikelihoodRatio hL
  rw [map_erealLog_range]
  exact h.measure_Ioi_eq_one (hU.trans hl') hconv

/-- **Theorem 3.11.9, the integral half of (i) ⇒ (iii)** (p. 553): if `Pα ◁ Qα` and
`log dPα/dQα ⇝ L` in `[−∞, ∞]` under `Qα` along a subnet, then `∫ eˣ dL(x) = 1`. -/
theorem Contiguous.logLikelihoodRatio_lintegral_exp (h : Contiguous P Q l) {l' : Filter ι}
    (hl' : l' ≤ l) [l'.NeBot] {L : Measure EReal} [IsProbabilityMeasure L]
    (hL : WeakConv Q (fun i => logLikelihoodRatio (P i) (Q i)) l' L) :
    ∫⁻ y, EReal.exp y ∂L = 1 := by
  obtain ⟨U, hU, V, hV, hconv, rfl⟩ := exists_weakConv_likelihoodRatio_of_logLikelihoodRatio hL
  rw [lintegral_exp_map_erealLog]
  simpa using h.lintegral_ofReal_eq_one (hU.trans hl') continuous_id (fun _ _ => rfl) hconv

/-- The converse step for one direction: if every limit `L` of `log dPα/dQα` under `Qα` along a
subnet has `L(ℝ) = 1`, then `Qα ◁ Pα` (Theorem 3.11.2 (ii) ⇒ (i) through `x ↦ log x⁺`). -/
theorem contiguous_of_forall_logLikelihoodRatio_measure_range
    (h : ∀ l' ≤ l, l'.NeBot → ∀ L : Measure EReal, IsProbabilityMeasure L →
      WeakConv Q (fun i => logLikelihoodRatio (P i) (Q i)) l' L →
        L (range ((↑) : ℝ → EReal)) = 1) :
    Contiguous Q P l := by
  refine contiguous_of_forall_measure_Ioi fun l' hl' hne V hV hconv => ?_
  rw [← map_erealLog_range]
  exact h l' hl' hne _ inferInstance (hconv.map continuous_erealLog)

/-- The converse step for the other direction: if every limit `L` of `log dPα/dQα` under `Qα`
along a subnet has `∫ eˣ dL = 1`, then `Pα ◁ Qα` (Theorem 3.11.2 (iii) ⇒ (i)). -/
theorem contiguous_of_forall_logLikelihoodRatio_lintegral_exp
    (h : ∀ l' ≤ l, l'.NeBot → ∀ L : Measure EReal, IsProbabilityMeasure L →
      WeakConv Q (fun i => logLikelihoodRatio (P i) (Q i)) l' L → ∫⁻ y, EReal.exp y ∂L = 1) :
    Contiguous P Q l := by
  refine contiguous_iff_lintegral_eq_one.2 fun l' hl' hne V hV hconv => ?_
  rw [← lintegral_exp_map_erealLog]
  exact h l' hl' hne _ inferInstance (hconv.map continuous_erealLog)

/-- **Theorem 3.11.9, (i) ⇔ (iii)** (p. 553): `Pα ◁▷ Qα` iff every weak limit `L` in `[−∞, ∞]`
of `log dPα/dQα` under `Qα` along a subnet satisfies `L(ℝ) = 1` and `∫ eˣ dL(x) = 1`. -/
theorem mutuallyContiguous_iff_logLikelihoodRatio_lintegral :
    MutuallyContiguous P Q l ↔ ∀ l' ≤ l, l'.NeBot → ∀ L : Measure EReal,
      IsProbabilityMeasure L → WeakConv Q (fun i => logLikelihoodRatio (P i) (Q i)) l' L →
        L (range ((↑) : ℝ → EReal)) = 1 ∧ ∫⁻ y, EReal.exp y ∂L = 1 := by
  constructor
  · rintro ⟨hQP, hPQ⟩ l' hl' hne L hL hconv
    exact ⟨hQP.logLikelihoodRatio_measure_range hl' hconv,
      hPQ.logLikelihoodRatio_lintegral_exp hl' hconv⟩
  · intro h
    exact ⟨contiguous_of_forall_logLikelihoodRatio_measure_range fun l' hl' hne L hL hc =>
        (h l' hl' hne L hL hc).1,
      contiguous_of_forall_logLikelihoodRatio_lintegral_exp fun l' hl' hne L hL hc =>
        (h l' hl' hne L hL hc).2⟩

/-- In the converse of Theorem 3.11.9 (ii) ⇒ (i), the second log likelihood ratio can be made to
converge: from `dPα/dQα ⇝ V` under `Qα` along `l'`, pass to an ultrafilter `U ≤ l'` along which
`log dQα/dPα` also converges under `Pα`, and apply (ii) along `U`. -/
theorem contiguous_of_forall_logLikelihoodRatio_measure_range_pair
    (h : ∀ l' ≤ l, l'.NeBot → ∀ L M : Measure EReal, IsProbabilityMeasure L →
      IsProbabilityMeasure M → WeakConv Q (fun i => logLikelihoodRatio (P i) (Q i)) l' L →
      WeakConv P (fun i => logLikelihoodRatio (Q i) (P i)) l' M →
        L (range ((↑) : ℝ → EReal)) = 1) :
    Contiguous Q P l := by
  refine contiguous_of_forall_measure_Ioi fun l' hl' hne V hV hconv => ?_
  set U := Ultrafilter.of l'
  have hU : (U : Filter ι) ≤ l' := Ultrafilter.of_le l'
  obtain ⟨W, hW, hWconv⟩ := exists_weakConv_ultrafilter (P := P)
    (fun i => likelihoodRatio (Q i) (P i)) (fun i => measurable_likelihoodRatio _ _)
    (abs_likelihoodRatio_tail (P := P) (Q := Q)) U
  rw [← map_erealLog_range]
  exact h U (hU.trans hl') inferInstance _ _ inferInstance inferInstance
    (fun f => ((hconv.map continuous_erealLog) f).mono_left hU) (hWconv.map continuous_erealLog)

/-- **Theorem 3.11.9, (i) ⇔ (ii)** (p. 553): `Pα ◁▷ Qα` iff whenever `log dPα/dQα ⇝ L` under
`Qα` and `log dQα/dPα ⇝ M` under `Pα` in `[−∞, ∞]` along a common subnet, `L(ℝ) = M(ℝ) = 1`. -/
theorem mutuallyContiguous_iff_logLikelihoodRatio_measure :
    MutuallyContiguous P Q l ↔ ∀ l' ≤ l, l'.NeBot → ∀ L M : Measure EReal,
      IsProbabilityMeasure L → IsProbabilityMeasure M →
      WeakConv Q (fun i => logLikelihoodRatio (P i) (Q i)) l' L →
      WeakConv P (fun i => logLikelihoodRatio (Q i) (P i)) l' M →
        L (range ((↑) : ℝ → EReal)) = 1 ∧ M (range ((↑) : ℝ → EReal)) = 1 := by
  constructor
  · rintro ⟨hQP, hPQ⟩ l' hl' hne L M hL hM hcL hcM
    exact ⟨hQP.logLikelihoodRatio_measure_range hl' hcL,
      hPQ.logLikelihoodRatio_measure_range hl' hcM⟩
  · intro h
    exact ⟨contiguous_of_forall_logLikelihoodRatio_measure_range_pair
        fun l' hl' hne L M hL hM hcL hcM => (h l' hl' hne L M hL hM hcL hcM).1,
      contiguous_of_forall_logLikelihoodRatio_measure_range_pair
        fun l' hl' hne M L hM hL hcM hcL => (h l' hl' hne L M hL hM hcL hcM).2⟩

end Main

section Example

/-- **Non-vacuity of Theorem 3.11.9**: for a constant net `Pα = Qα = P`, the nets are mutually
contiguous and `log dPα/dQα ⇝ δ₀` in `[−∞, ∞]`. The limit `δ₀` has `L(ℝ) = 1` and
`∫ eˣ dL = 1`, as Theorem 3.11.9 requires; these two facts are immediate and not stated. -/
theorem mutuallyContiguous_const_logLikelihoodRatio {α ι : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (l : Filter ι) :
    MutuallyContiguous (fun _ : ι => P) (fun _ => P) l ∧
      WeakConv (fun _ : ι => P) (fun _ => logLikelihoodRatio P P) l (Measure.dirac 0) := by
  refine ⟨⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩, fun f => ?_⟩
  have hae : (fun ω => f (logLikelihoodRatio P P ω)) =ᵐ[P] fun _ => f 0 := by
    filter_upwards [Measure.rnDeriv_self P] with ω hω
    simp [logLikelihoodRatio, erealLog, likelihoodRatio, hω]
  have hm : Measurable fun ω => f (logLikelihoodRatio P P ω) :=
    f.continuous.measurable.comp (measurable_erealLog.comp (measurable_likelihoodRatio P P))
  rw [integral_dirac]
  refine tendsto_const_nhds.congr fun _ => ?_
  rw [outerExp_eq_integral (isBoundedMap_comp f _) hm, integral_congr_ae hae]
  simp

end Example

end EmpiricalProcess
