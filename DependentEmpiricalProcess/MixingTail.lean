/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.MixingMeasure
import Mathlib.Analysis.MeanInequalities

/-!
# Tails under the mixing measure

* `lagMeasure_apply_le`: the lag measures are at most twice the distribution of the observations.
* `exists_measureReal_mixingMeasure_le`: if `∑ k, k ^ s b k < ∞` and `θ > 1 / (1 + s)`, the mixing measure of a set is at
  most a multiple of the power `1 - θ` of its probability.
* `summable_two_pow_mul_sqrt_mixingMeasure`: for a function in `L_p` with `p > 2`, the condition
  `∑ k, k ^ s b k < ∞` with `s > 2 / (p - 2)` implies `∑ i, 2 ^ i √Q(F > 2 ^ i) < ∞`.
* `integrable_mixingMeasure_of_summable`: the last condition implies that `F` is integrable.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {b : ℕ → ℝ}

theorem crossMeasure_le_two_smul (hXm : ∀ i, Measurable (X i)) (hst : IsStationary μ X) (t k : ℕ) :
    crossMeasure μ X t k ≤ 2 • μ.map (X 0) := by
  have h1 : (jointLaw μ X t k).map nextValue = μ.map (X 0) := by
    rw [jointLaw, Measure.map_map measurable_nextValue ((measurable_pastTuple hXm t).prodMk (measurable_futurePath hXm _)),
      ← hst.map_eq hXm (t + k)]
    rfl
  have h2 : (productLaw μ X t k).map nextValue = μ.map (X 0) := by
    have := isProbabilityMeasure_map_pastTuple (μ := μ) hXm t
    have h3 : (nextValue : (Fin t → 𝒳) × (ℕ → 𝒳) → 𝒳) = (fun x : ℕ → 𝒳 => x 0) ∘ Prod.snd := rfl
    rw [productLaw, h3, ← Measure.map_map (measurable_pi_apply 0) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_map (measurable_pi_apply 0) (measurable_futurePath hXm _), ← hst.map_eq hXm (t + k)]
    rfl
  rw [crossMeasure, Measure.map_add _ _ measurable_nextValue, two_smul]
  exact add_le_add ((Measure.map_mono Measure.sub_le measurable_nextValue).trans h1.le)
    ((Measure.map_mono Measure.sub_le measurable_nextValue).trans h2.le)

/-- The lag measures are at most twice the distribution of the observations. -/
theorem lagMeasure_apply_le (hXm : ∀ i, Measurable (X i)) (hst : IsStationary μ X) (k : ℕ) {A : Set 𝒳} (hA : MeasurableSet A) :
    lagMeasure μ X k A ≤ 2 * μ.map (X 0) A := by
  rw [lagMeasure, _root_.add_apply, Measure.sum_apply _ hA, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine iSup_le fun T => ?_
  rw [← sum_apply, ← _root_.add_apply, crossMeasure_add_sum hXm hst]
  refine (crossMeasure_le_two_smul hXm hst T k A).trans (le_of_eq ?_)
  rw [two_smul, _root_.add_apply, two_mul]

/-- **The mixing measure and the distribution of the observations.** -/
theorem exists_measureReal_mixingMeasure_le (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X) {s θ : ℝ}
    (hs : 0 ≤ s) (hb : Summable fun k : ℕ => ((k : ℝ) + 1) ^ s * b k) (hθ1 : 1 / (1 + s) < θ) (hθ2 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Set 𝒳, MeasurableSet A →
      mixingMeasure μ X A ≤ ENNReal.ofReal (C * (μ.map (X 0)).real A ^ (1 - θ)) := by
  have hXm := hX.measurable
  have : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 inferInstance
  have hθ0 : 0 < θ := lt_trans (by positivity) hθ1
  have hθ' : 0 < 1 - θ := by linarith
  set r := s * θ / (1 - θ) with hr
  have hr1 : 1 < r := by
    rw [hr, lt_div_iff₀ hθ']
    rw [div_lt_iff₀ (by linarith)] at hθ1; linarith
  -- the powers of the coefficients are summable
  have hbθ : Summable fun k : ℕ => b (k + 1) ^ θ := by
    have h1 : Summable fun k : ℕ => θ * (((k : ℝ) + 1) ^ s * b k) + (1 - θ) * ((k : ℝ) + 1) ^ (-r) := by
      refine (hb.mul_left θ).add (Summable.mul_left _ ?_)
      have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show -r < -1 by linarith))
      exact this.congr fun k => by push_cast; rfl
    refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (hX.rate_nonneg _) _) (fun k => ?_) h1
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hbk := hX.rate_nonneg k
    have h2 := Real.geom_mean_le_arith_mean2_weighted hθ0.le hθ'.le (mul_nonneg (Real.rpow_nonneg hk.le s) hbk)
      (Real.rpow_nonneg hk.le (-r)) (by ring)
    refine le_trans ?_ h2
    have h3 : (((k : ℝ) + 1) ^ (-r)) ^ (1 - θ) = ((k : ℝ) + 1) ^ (-(s * θ)) := by
      rw [← Real.rpow_mul hk.le]; congr 1; rw [hr]; field_simp
    rw [Real.mul_rpow (Real.rpow_nonneg hk.le s) hbk, h3, ← Real.rpow_mul hk.le, mul_right_comm, ← Real.rpow_add hk,
      add_neg_cancel, Real.rpow_zero, one_mul]
    exact Real.rpow_le_rpow (hX.rate_nonneg _) (hX.rate_anti (Nat.le_succ k)) hθ0.le
  set D := ∑' k, b (k + 1) ^ θ with hD
  have hD0 : 0 ≤ D := tsum_nonneg fun k => Real.rpow_nonneg (hX.rate_nonneg _) _
  refine ⟨1 + 2 * D, by positivity, fun A hA => ?_⟩
  set u := (μ.map (X 0)).real A with hu
  have hu0 : 0 ≤ u := measureReal_nonneg
  have hu1 : u ≤ 1 := measureReal_le_one
  have hPA : μ.map (X 0) A = ENNReal.ofReal u := (ofReal_measureReal (measure_ne_top _ _)).symm
  have hlag : ∀ k, lagMeasure μ X k A ≤ ENNReal.ofReal (2 * (b (k + 1) ^ θ * u ^ (1 - θ))) := fun k => by
    have hbk := hX.rate_nonneg (k + 1)
    have h1 : lagMeasure μ X k A ≤ ENNReal.ofReal (2 * b (k + 1)) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      exact (measure_mono (subset_univ _)).trans (lagMeasure_univ_le hX hst k)
    have h2 : lagMeasure μ X k A ≤ ENNReal.ofReal (2 * u) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← hPA]
      exact lagMeasure_apply_le hXm hst k hA
    have h3 : min (b (k + 1)) u ≤ b (k + 1) ^ θ * u ^ (1 - θ) := by
      have hm0 : 0 ≤ min (b (k + 1)) u := le_min hbk hu0
      calc min (b (k + 1)) u = min (b (k + 1)) u ^ θ * min (b (k + 1)) u ^ (1 - θ) := by
            rw [← Real.rpow_add_of_nonneg hm0 hθ0.le hθ'.le, add_sub_cancel, Real.rpow_one]
        _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hm0 (min_le_left _ _) hθ0.le) (Real.rpow_le_rpow hm0 (min_le_right _ _) hθ'.le)
          (Real.rpow_nonneg hm0 _) (Real.rpow_nonneg hbk _)
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h3 zero_le_two))
    rcases min_choice (b (k + 1)) u with h | h <;> rw [h]
    · exact h1
    · exact h2
  have hs' : Summable fun k => 2 * (b (k + 1) ^ θ * u ^ (1 - θ)) := (hbθ.mul_right _).mul_left _
  have hup : 0 ≤ u ^ (1 - θ) := Real.rpow_nonneg hu0 _
  rw [mixingMeasure, _root_.add_apply, Measure.sum_apply _ hA]
  calc μ.map (X 0) A + ∑' k, lagMeasure μ X k A
      ≤ ENNReal.ofReal (u ^ (1 - θ)) + ∑' k, ENNReal.ofReal (2 * (b (k + 1) ^ θ * u ^ (1 - θ))) := by
        refine add_le_add ?_ (tsum_le_tsum hlag)
        rw [hPA]
        refine ENNReal.ofReal_le_ofReal ?_
        have := Real.rpow_le_rpow_of_exponent_ge' hu0 hu1 hθ'.le (show 1 - θ ≤ 1 by linarith)
        rwa [Real.rpow_one] at this
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg zero_le_two
            (mul_nonneg (Real.rpow_nonneg (hX.rate_nonneg _) _) hup)) hs', ← ENNReal.ofReal_add hup
          (tsum_nonneg fun k => mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg (hX.rate_nonneg _) _) hup)),
          tsum_mul_left, tsum_mul_right]
        congr 1; ring

/-- **The tail condition from moments and a rate of mixing.** -/
theorem summable_two_pow_mul_sqrt_mixingMeasure (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X) {F : 𝒳 → ℝ}
    (hF : Measurable F) {p s : ℝ} (hp : 2 < p) (hs : 2 / (p - 2) < s) (hFp : MemLp F (ENNReal.ofReal p) (μ.map (X 0)))
    (hb : Summable fun k : ℕ => ((k : ℝ) + 1) ^ s * b k) :
    Summable fun i : ℕ => 2 ^ i * √((mixingMeasure μ X).real {x | 2 ^ i < F x}) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hs0 : 0 < s := lt_trans (by positivity) hs
  have : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have h1 : 1 / (1 + s) < 1 - 2 / p := by
    rw [div_lt_iff₀ hp2] at hs
    rw [div_lt_iff₀ (by linarith), one_sub_div hp0.ne', div_mul_eq_mul_div, lt_div_iff₀ hp0]
    linarith
  obtain ⟨θ, hθ1, hθ2⟩ := exists_between h1
  have hθ3 : θ < 1 := hθ2.trans (by have : 0 < 2 / p := by positivity
                                    linarith)
  have hθ' : 0 < 1 - θ := by linarith
  obtain ⟨C, hC, hQ⟩ := exists_measureReal_mixingMeasure_le hX hst hs0.le hb hθ1 hθ3
  -- the tail under the distribution of the observations
  set D := (eLpNorm F (ENNReal.ofReal p) (μ.map (X 0))).toReal ^ p with hD
  have hD0 : 0 ≤ D := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hP : ∀ i : ℕ, (μ.map (X 0)).real {x | 2 ^ i < F x} ≤ D * (2 ^ i) ^ (-p) := fun i => by
    have h2 : (0 : ℝ) < 2 ^ i := by positivity
    have h3 := mul_meas_ge_le_pow_eLpNorm' (μ.map (X 0)) (p := ENNReal.ofReal p) (by simpa using hp0) ENNReal.ofReal_ne_top (f := F)
      (ENNReal.ofReal (2 ^ i))
    rw [ENNReal.toReal_ofReal hp0.le] at h3
    have h4 := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp0.le hFp.eLpNorm_ne_top) h3
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal h2.le] at h4
    have h5 : (μ.map (X 0)).real {x | 2 ^ i < F x} ≤ (μ.map (X 0)).real {x | ENNReal.ofReal (2 ^ i) ≤ ‖F x‖ₑ} :=
      measureReal_mono fun x hx => by
        rw [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hx.le.trans (le_abs_self _))
    refine h5.trans ?_
    rw [Real.rpow_neg h2.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h4
  -- the geometric bound
  set q : ℝ := 2 ^ (1 - p * (1 - θ) / 2) with hq
  have hq1 : q < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hp0] at hθ2
    linarith
  have hq0 : 0 ≤ q := by positivity
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left √(C * D ^ (1 - θ)))
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  have h3 : (mixingMeasure μ X).real {x | 2 ^ i < F x} ≤ C * D ^ (1 - θ) * (2 ^ i) ^ (-p * (1 - θ)) := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hQ _ (measurableSet_lt measurable_const hF))).trans ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg hC (Real.rpow_nonneg measureReal_nonneg _)), mul_assoc, Real.rpow_mul h2.le,
      ← Real.mul_rpow hD0 (Real.rpow_nonneg h2.le _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg (hP i) hθ'.le) hC
  calc 2 ^ i * √((mixingMeasure μ X).real {x | 2 ^ i < F x})
      ≤ 2 ^ i * √(C * D ^ (1 - θ) * (2 ^ i) ^ (-p * (1 - θ))) := by gcongr
    _ = √(C * D ^ (1 - θ)) * q ^ i := by
        rw [Real.sqrt_mul (mul_nonneg hC (Real.rpow_nonneg hD0 _)), Real.sqrt_eq_rpow ((2 ^ i) ^ (-p * (1 - θ))), ← Real.rpow_mul h2.le,
          mul_left_comm, hq, ← Real.rpow_natCast ((2 : ℝ) ^ (1 - p * (1 - θ) / 2)), ← Real.rpow_mul zero_le_two,
          mul_comm (1 - p * (1 - θ) / 2), Real.rpow_mul zero_le_two, Real.rpow_natCast, Real.rpow_sub h2, Real.rpow_one,
          show -p * (1 - θ) * (1 / 2) = -(p * (1 - θ) / 2) by ring, Real.rpow_neg h2.le]
        rfl

omit [IsProbabilityMeasure μ] in
/-- The tail condition implies integrability. -/
theorem integrable_mixingMeasure_of_summable [IsFiniteMeasure (mixingMeasure μ X)] {F : 𝒳 → ℝ} (hF : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (htail : Summable fun i : ℕ => 2 ^ i * √((mixingMeasure μ X).real {x | 2 ^ i < F x})) :
    Integrable F (mixingMeasure μ X) := by
  set Q := mixingMeasure μ X
  have hA : ∀ i : ℕ, MeasurableSet {x | 2 ^ i < F x} := fun i => measurableSet_lt measurable_const hF
  have hpt : ∀ x, ENNReal.ofReal (F x) ≤ 1 + ∑' i : ℕ, {x | 2 ^ i < F x}.indicator (fun _ => ENNReal.ofReal (2 ^ (i + 1))) x := fun x => by
    have hex : ∃ m : ℕ, F x ≤ 2 ^ m := (pow_unbounded_of_one_lt (F x) (one_lt_two (α := ℝ))).imp fun m hm => hm.le
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · refine le_trans ?_ le_self_add
      have := Nat.find_spec hex
      rw [h, pow_zero] at this
      exact ENNReal.ofReal_le_one.2 this
    · refine le_trans ?_ (le_add_left (le_tsum _ (Nat.find hex - 1)))
      have h1 := not_le.1 (Nat.find_min hex (m := Nat.find hex - 1) (by omega))
      rw [indicator_of_mem (show x ∈ {x | 2 ^ (Nat.find hex - 1) < F x} from h1), Nat.sub_add_cancel h]
      exact ENNReal.ofReal_le_ofReal (Nat.find_spec hex)
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall hF0)]
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_one, lintegral_tsum fun i => (measurable_const.indicator (hA i)).aemeasurable]
  refine ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, ?_⟩
  have h2 : ∀ i : ℕ, ∫⁻ x, {x | 2 ^ i < F x}.indicator (fun _ => ENNReal.ofReal (2 ^ (i + 1))) x ∂Q ≤
      ENNReal.ofReal (2 * √(Q.real univ) * (2 ^ i * √(Q.real {x | 2 ^ i < F x}))) := fun i => by
    rw [lintegral_indicator (hA i), setLIntegral_const, ← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Q.real {x | 2 ^ i < F x} ≤ √(Q.real univ) * √(Q.real {x | 2 ^ i < F x}) := by
      nth_rewrite 1 [← Real.mul_self_sqrt (measureReal_nonneg (μ := Q) (s := {x | 2 ^ i < F x}))]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (measureReal_mono (subset_univ _))) (Real.sqrt_nonneg _)
    calc 2 ^ (i + 1) * Q.real {x | 2 ^ i < F x} ≤ 2 ^ (i + 1) * (√(Q.real univ) * √(Q.real {x | 2 ^ i < F x})) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  exact (tsum_le_tsum h2).trans_lt (htail.mul_left _).tsum_ofReal_ne_top.lt_top

end DependentEmpiricalProcess
