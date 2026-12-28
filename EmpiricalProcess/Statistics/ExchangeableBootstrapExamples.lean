/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ExchangeableBootstrapRank

/-!
# Weight laws satisfying the library's form of the conditions (3.7.8)

van der Vaart and Wellner (2023), §3.7.2 (pp. 500–501): the conditions (3.7.8) on exchangeable
bootstrap weights, verified for the i.i.d. weights of Example 3.7.12 and for Efron's
multinomial weights of Example 3.7.10, with Theorem 3.7.13 (first assertion, p. 501) for these
weights as a consequence of the library's exchangeable bootstrap theorem
(`IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_unconditional`). Page numbers are printed
pages.

## Main results

* `lintegral_layerWeight_centeredWeights_le_of_tail_le`,
  `tendsto_lintegral_iSup_centeredWeights_of_tail_le`, `centeredWeights_conditions_of_tail_le`:
  if the tails of the shifted weights `Wₙᵢ − aₙ` are dominated, uniformly in `n` and `i`, by a
  measurable `q` with `∫₀^∞ q(t)^{1/2} dt < ∞`, then the layer condition `hlay` (with constant
  `2 ∫₀^∞ q^{1/2}`) and the maximum condition `hmax` of `tendsto_measure_dBL_exchCondLaw` hold.
* `tendsto_measure_abs_mean_sq_centeredWeights_sub`: the weak law of large numbers for
  `n⁻¹ ∑ (Wₙᵢ − W̄ₙ)²` from those for `n⁻¹ ∑ (Wₙᵢ − aₙ)²` and `n⁻¹ ∑ (Wₙᵢ − aₙ)`.
* `tendsto_measure_abs_mean_comp_pi_sub`: the weak law of large numbers under the product laws
  `Rⁿ` on `ℝⁿ`, from the strong law.
* `pi_exchangeableWeightConditions`: **Example 3.7.12**: i.i.d. weights with
  `‖W‖_{2,1} < ∞` satisfy the library's form of the conditions (the layer condition in place
  of the first condition) with `c² = E W² − (E W)²`;
  `IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_pi` is Theorem 3.7.13 for them,
  and `exists_tendsto_measure_dBL_pi_radLaw_ratHalfLine` a non-vacuity instance.
* `efronWeightLaw`, `efronWeightLaw_conditions`: **Example 3.7.10**: the multinomial
  `(n; 1/n, …, 1/n)` weights satisfy the library's form of the conditions with `c = 1`,
  through the exponential tail bound `efronWeightLaw_tail_le` and the second-moment
  bound `sum_efronOffSum_sq_le`;
  `exchCondLaw_efronWeightLaw` identifies the weighted bootstrap with Efron's bootstrap,
  `IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_efron` is Theorem 3.7.13 for these
  weights, and `exists_tendsto_measure_dBL_efron_ratHalfLine` a non-vacuity instance.

## Deviations from the book

* The first condition of (3.7.8), `supₙ ‖Wₙ₁ − W̄ₙ‖_{2,1} < ∞`, is not verified literally: as in
  `tendsto_measure_dBL_exchCondLaw`, it enters only through the layer condition it implies, and
  here the layer condition and the second condition (in expectation,
  `n^{-1/2} E maxᵢ |Wₙᵢ − W̄ₙ| → 0`) are derived from a tail domination
  `Q n (|Wₙᵢ − aₙ| > t) ≤ q(t)` of the uncentred weights, which needs no exchangeability. The
  shift `aₙ` is arbitrary since the centered weights do not depend on it.
* Nonnegative weights and `c > 0` are not assumed; `c² = 0` gives the degenerate limit.
* For i.i.d. weights the library also has Theorem 3.7.13 by a separate route
  (`tendsto_measure_dBL_wildCondLaw`), and for Efron's weights the bootstrap theorems of
  `Bootstrap/InProbability.lean`; here both follow from the exchangeable bootstrap theorem.

## Not formalized here

* Example 3.7.9 (the Bayesian bootstrap, `Wᵢ = Yᵢ/Ȳ`) as an instance of (3.7.8): since
  `Wᵢ ≤ n`, the tail-domination route needs the lower-tail bound `P(Ȳ ≤ E Y/2) ≤ e^{−κn}`;
  both are in `Statistics/ExchangeableBootstrapWeightLaws.lean` (`bayesWeightLaw_conditions`).
  Theorem 3.7.13 for these weights is also proved separately as
  `tendsto_measure_dBL_bayesCondLaw`.
* Example 3.7.11 (`√(n/k)` times multinomial `(k; 1/n, …, 1/n)` weights, `k → ∞`): when
  `k/n → 0` the tail of `Wₙ₁ − aₙ` at `t ≈ √(n/k)` is of order `k/n ≈ t⁻²`, so in general no
  single `q` with `∫₀^∞ q^{1/2} < ∞` dominates all `n`. Tail bounds depending on `n` give the
  conditions in `Statistics/ExchangeableBootstrapWeightLaws.lean`
  (`subsampleWeightLaw_conditions`).
* Lemma 3.7.16, the Glivenko–Cantelli analogue for exchangeable weights: in probability, in
  `Statistics/ExchangeableBootstrapWeightLaws.lean`
  (`tendsto_measure_measure_wSup_centeredClass_gt`).
* The measurability and almost sure clauses of Theorem 3.7.13 are proved in
  `Statistics/ExchangeableBootstrapAS.lean` (`ae_tendsto_dBL_exchCondLaw`, in the form of a
  null exceptional set of sample sequences; `condAsymptoticallyMeasurableAS_exchProc`,
  `condAsymptoticallyMeasurableOuterProb_exchProc`).
-/
namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Tail domination gives the layer and maximum conditions -/

section TailDomination

/-- **Translating the weights changes the layer weight by at most `√n |c|`**:
`∫₀^∞ √#{i : |vᵢ − c| > t} dt ≤ ∫₀^∞ √#{i : |vᵢ| > t} dt + √n |c|`. -/
theorem layerWeight_sub_const_le {ι : Type*} [Fintype ι] (v : ι → ℝ) (c : ℝ) :
    layerWeight (fun i => v i - c) ≤
      layerWeight v + ENNReal.ofReal √(Fintype.card ι : ℝ) * ENNReal.ofReal |c| := by
  set g : ℝ → ℝ≥0∞ :=
    (Ioi (0 : ℝ)).indicator fun s => ENNReal.ofReal √(levelCount v s : ℝ) with hg
  set A : ℝ → ℝ≥0∞ :=
    (Ioc (0 : ℝ) |c|).indicator fun _ => ENNReal.ofReal √(Fintype.card ι : ℝ) with hA
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal √(levelCount (fun i => v i - c) t : ℝ) ≤ A t + g (t - |c|) := by
    intro t ht
    by_cases htc : t ≤ |c|
    · refine le_add_right ?_
      rw [hA, Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) |c| from ⟨ht, htc⟩)]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by exact_mod_cast levelCount_le _ t))
    · push Not at htc
      refine le_add_left ?_
      rw [hg, Set.indicator_of_mem (show t - |c| ∈ Ioi (0 : ℝ) from sub_pos.2 htc)]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
      exact_mod_cast Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have := abs_sub (v i) c
        linarith
  calc layerWeight (fun i => v i - c)
      = ∫⁻ t in Ioi 0, ENNReal.ofReal √(levelCount (fun i => v i - c) t : ℝ) := rfl
    _ ≤ ∫⁻ t in Ioi 0, (A t + g (t - |c|)) := setLIntegral_mono' measurableSet_Ioi hpt
    _ = (∫⁻ t in Ioi 0, A t) + ∫⁻ t in Ioi 0, g (t - |c|) :=
        lintegral_add_left (measurable_const.indicator measurableSet_Ioc) _
    _ ≤ ENNReal.ofReal √(Fintype.card ι : ℝ) * ENNReal.ofReal |c| + ∫⁻ t, g (t - |c|) := by
        gcongr ?_ + ?_
        · rw [hA, lintegral_indicator_const measurableSet_Ioc,
            Measure.restrict_apply measurableSet_Ioc]
          gcongr
          calc volume (Ioc 0 |c| ∩ Ioi 0) ≤ volume (Ioc (0 : ℝ) |c|) :=
                measure_mono inter_subset_left
            _ = ENNReal.ofReal |c| := by rw [Real.volume_Ioc, sub_zero]
        · exact setLIntegral_le_lintegral _ _
    _ = _ := by
        rw [lintegral_sub_right_eq_self g |c|, hg, lintegral_indicator measurableSet_Ioi,
          add_comm]
        rfl

variable {n : ℕ}

/-- The centered weights in terms of the weights shifted by any constant `a`. -/
theorem centeredWeights_eq_sub (w : Fin n → ℝ) (a : ℝ) :
    centeredWeights w = fun i => (w i - a) - (n : ℝ)⁻¹ * ∑ j, (w j - a) := by
  funext i
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  simp only [centeredWeights, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  ring

/-- `ofReal |n⁻¹ ∑ vⱼ| ≤ n⁻¹ ∑ ‖vⱼ‖`. -/
theorem ofReal_abs_mean_le (v : Fin n → ℝ) :
    ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, v j| ≤ ENNReal.ofReal (n : ℝ)⁻¹ * ∑ j, ‖v j‖ₑ := by
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)),
    ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n))]
  gcongr
  calc ENNReal.ofReal |∑ j, v j| ≤ ENNReal.ofReal (∑ j, |v j|) :=
        ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j, ‖v j‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
        simp_rw [Real.eNorm_eq_ofReal_abs]

/-- `ofReal (n⁻¹) * n ≤ 1`. -/
theorem ofReal_inv_natCast_mul_le_one (n : ℕ) : ENNReal.ofReal (n : ℝ)⁻¹ * n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n)),
    inv_mul_cancel₀ (by exact_mod_cast hn.ne'), ENNReal.ofReal_one]

variable (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q] (a : ℝ) {q : ℝ → ℝ≥0∞}

/-- **Tail domination bounds the first absolute moment**: if `Q(|wᵢ − a| > t) ≤ q(t)` for
`t > 0`, then `E|wᵢ − a| ≤ ∫₀^∞ q(t)^{1/2} dt`. -/
theorem lintegral_enorm_sub_le_of_tail_le {i : Fin n}
    (hq : ∀ t, 0 < t → Q {w | t < |w i - a|} ≤ q t) :
    ∫⁻ w, ‖w i - a‖ₑ ∂Q ≤ ∫⁻ t in Ioi 0, q t ^ (2⁻¹ : ℝ) := by
  have hf : Measurable fun w : Fin n → ℝ => |w i - a| :=
    continuous_abs.measurable.comp (by fun_prop)
  have h := lintegral_eq_lintegral_meas_lt Q (f := fun w => |w i - a|)
    (Eventually.of_forall fun w => abs_nonneg _) hf.aemeasurable
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [h]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  exact (le_min prob_le_one (hq t ht)).trans (min_one_le_rpow_inv_two _)

/-- **Tail domination bounds the layer weight** (the method of the proof of Lemma 2.9.1, used in
Lemma 3.7.7, pp. 268, 500): if
`Q(|ξᵢ(w)| > t) ≤ q(t)` for all `i` and `t > 0`, then
`E ∫₀^∞ √#{i : |ξᵢ(w)| > t} dt ≤ √n ∫₀^∞ q(t)^{1/2} dt`, by Jensen's inequality. -/
theorem lintegral_layerWeight_le_of_tail_le {ξ : (Fin n → ℝ) → Fin n → ℝ} (hξ : Measurable ξ)
    (hq : ∀ i t, 0 < t → Q {w | t < |ξ w i|} ≤ q t) :
    ∫⁻ w, layerWeight (ξ w) ∂Q ≤ ENNReal.ofReal √(n : ℝ) * ∫⁻ t in Ioi 0, q t ^ (2⁻¹ : ℝ) := by
  have hm : Measurable fun p : (Fin n → ℝ) × ℝ =>
      ENNReal.ofReal √(levelCount (ξ p.1) p.2 : ℝ) :=
    (measurable_from_nat (f := fun k : ℕ => ENNReal.ofReal √(k : ℝ))).comp
      (measurable_levelCount_uncurry.comp ((hξ.comp measurable_fst).prodMk measurable_snd))
  simp only [layerWeight]
  rw [lintegral_lintegral_swap (f := fun w t => ENNReal.ofReal √(levelCount (ξ w) t : ℝ))
    hm.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have hs : MeasurableSet {x : ℝ | t < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hcount : ∫⁻ w, (levelCount (ξ w) t : ℝ≥0∞) ∂Q ≤ n * q t := by
    have hc : ∀ w, (levelCount (ξ w) t : ℝ≥0∞) =
        ∑ i, {x : ℝ | t < |x|}.indicator 1 (ξ w i) := by
      intro w
      rw [levelCount, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : t < |ξ w i| <;> simp [h, Set.indicator]
    simp_rw [hc]
    rw [lintegral_finsetSum (f := fun i w => {x : ℝ | t < |x|}.indicator 1 (ξ w i))
      Finset.univ fun i _ => (measurable_one.indicator hs).comp
        ((measurable_pi_apply i).comp hξ)]
    have : ∀ i : Fin n, ∫⁻ w, {x : ℝ | t < |x|}.indicator 1 (ξ w i) ∂Q =
        Q {w | t < |ξ w i|} := by
      intro i
      have hi : Measurable fun w => ξ w i := (measurable_pi_apply i).comp hξ
      exact lintegral_indicator_one (hs.preimage hi)
    simp_rw [this]
    calc ∑ i, Q {w | t < |ξ w i|} ≤ ∑ _i : Fin n, q t := Finset.sum_le_sum fun i _ => hq i t ht
      _ = n * q t := by simp
  calc ∫⁻ w, ENNReal.ofReal √(levelCount (ξ w) t : ℝ) ∂Q
      = ∫⁻ w, (levelCount (ξ w) t : ℝ≥0∞) ^ (2⁻¹ : ℝ) ∂Q := by simp_rw [ofReal_sqrt_natCast]
    _ ≤ (∫⁻ w, (levelCount (ξ w) t : ℝ≥0∞) ∂Q) ^ (2⁻¹ : ℝ) :=
        lintegral_rpow_inv_two_le Q ((measurable_from_nat.comp
          (measurable_levelCount_uncurry.comp (hξ.prodMk measurable_const))).aemeasurable)
    _ ≤ ((n : ℝ≥0∞) * q t) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow hcount (by norm_num)
    _ = ENNReal.ofReal √(n : ℝ) * q t ^ (2⁻¹ : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ofReal_sqrt_natCast]

/-- `E ofReal |n⁻¹ ∑ⱼ (wⱼ − a)| ≤ ∫₀^∞ q(t)^{1/2} dt` under tail domination. -/
theorem lintegral_ofReal_abs_mean_sub_le_of_tail_le
    (hq : ∀ i t, 0 < t → Q {w | t < |w i - a|} ≤ q t) :
    ∫⁻ w, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, (w j - a)| ∂Q ≤ ∫⁻ t in Ioi 0, q t ^ (2⁻¹ : ℝ) :=
  calc ∫⁻ w, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, (w j - a)| ∂Q
      ≤ ∫⁻ w, ENNReal.ofReal (n : ℝ)⁻¹ * ∑ j, ‖w j - a‖ₑ ∂Q :=
        lintegral_mono fun w => ofReal_abs_mean_le _
    _ = ENNReal.ofReal (n : ℝ)⁻¹ * ∑ j, ∫⁻ w, ‖w j - a‖ₑ ∂Q := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum _ fun j _ => by fun_prop]
    _ ≤ ENNReal.ofReal (n : ℝ)⁻¹ * ∑ _j : Fin n, ∫⁻ t in Ioi 0, q t ^ (2⁻¹ : ℝ) := by
        gcongr with j
        exact lintegral_enorm_sub_le_of_tail_le Q a fun t ht => hq j t ht
    _ = (ENNReal.ofReal (n : ℝ)⁻¹ * n) * ∫⁻ t in Ioi 0, q t ^ (2⁻¹ : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ 1 * ∫⁻ t in Ioi 0, q t ^ (2⁻¹ : ℝ) := by gcongr; exact ofReal_inv_natCast_mul_le_one n
    _ = _ := one_mul _

/-- **Tail domination gives the layer condition**: if `Q(|wᵢ − a| > t) ≤ q(t)` for all `i` and
`t > 0`, then `E ∫₀^∞ √#{i : |wᵢ − w̄| > t} dt ≤ 2 √n ∫₀^∞ q(t)^{1/2} dt`. For an exchangeable
law and `q` the tail of `w₁ − a` this is the bound of the first condition of (3.7.8)
(p. 500) by `2 ‖w₁ − a‖_{2,1}` instead of `‖w₁ − w̄‖_{2,1}`. -/
theorem lintegral_layerWeight_centeredWeights_le_of_tail_le
    (hq : ∀ i t, 0 < t → Q {w | t < |w i - a|} ≤ q t) :
    ∫⁻ w, layerWeight (centeredWeights w) ∂Q ≤
      ENNReal.ofReal √(n : ℝ) * (2 * ∫⁻ t in Ioi 0, q t ^ (2⁻¹ : ℝ)) := by
  set L := ∫⁻ t in Ioi 0, q t ^ (2⁻¹ : ℝ)
  have hpt : ∀ w : Fin n → ℝ, layerWeight (centeredWeights w) ≤
      layerWeight (fun i => w i - a) +
        ENNReal.ofReal √(n : ℝ) * ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, (w j - a)| := by
    intro w
    rw [centeredWeights_eq_sub w a]
    simpa using layerWeight_sub_const_le (fun i => w i - a) ((n : ℝ)⁻¹ * ∑ j, (w j - a))
  calc ∫⁻ w, layerWeight (centeredWeights w) ∂Q
      ≤ ∫⁻ w, (layerWeight (fun i => w i - a) +
          ENNReal.ofReal √(n : ℝ) * ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, (w j - a)|) ∂Q :=
        lintegral_mono hpt
    _ = ∫⁻ w, layerWeight (fun i => w i - a) ∂Q +
          ENNReal.ofReal √(n : ℝ) * ∫⁻ w, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, (w j - a)| ∂Q := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_add_left (measurable_layerWeight.comp
          (by fun_prop : Measurable fun w : Fin n → ℝ => fun i => w i - a)) _
    _ ≤ ENNReal.ofReal √(n : ℝ) * L + ENNReal.ofReal √(n : ℝ) * L := by
        gcongr
        · exact lintegral_layerWeight_le_of_tail_le Q (by fun_prop) hq
        · exact lintegral_ofReal_abs_mean_sub_le_of_tail_le Q a hq
    _ = _ := by ring

/-- **Tail domination bounds the expected maximum**: if `Q(|wᵢ − a| > t) ≤ q(t)` for all `i`
and `t > 0`, then `E maxᵢ |wᵢ − w̄| ≤ ∫₀^∞ min(1, n q(t)) dt + ∫₀^∞ q(t)^{1/2} dt`. -/
theorem lintegral_iSup_enorm_centeredWeights_le_of_tail_le
    (hq : ∀ i t, 0 < t → Q {w | t < |w i - a|} ≤ q t) :
    ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q ≤
      (∫⁻ t in Ioi 0, min 1 (n * q t)) + ∫⁻ t in Ioi 0, q t ^ (2⁻¹ : ℝ) := by
  set A : Set ((Fin n → ℝ) × ℝ) := ⋃ i, {p | p.2 < |p.1 i - a|} with hA
  have hAm : MeasurableSet A := MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_snd (by fun_prop)
  have hsup : ∀ w : Fin n → ℝ, ⨆ i, ‖w i - a‖ₑ ≤ ∫⁻ t in Ioi 0, A.indicator 1 (w, t) := by
    intro w
    refine iSup_le fun i => ?_
    have hmeas : MeasurableSet {t : ℝ | (w, t) ∈ A} := measurable_prodMk_left hAm
    have : ∫⁻ t in Ioi 0, A.indicator 1 (w, t) = volume ({t : ℝ | (w, t) ∈ A} ∩ Ioi 0) := by
      rw [← Measure.restrict_apply hmeas, ← lintegral_indicator_one hmeas]
      rfl
    rw [this, Real.eNorm_eq_ofReal_abs, ← sub_zero |w i - a|, ← Real.volume_Ioo]
    refine measure_mono fun t ht => ⟨?_, ht.1⟩
    exact Set.mem_iUnion.2 ⟨i, ht.2⟩
  have hmax : ∫⁻ w, ⨆ i, ‖w i - a‖ₑ ∂Q ≤ ∫⁻ t in Ioi 0, min 1 (n * q t) := by
    calc ∫⁻ w, ⨆ i, ‖w i - a‖ₑ ∂Q ≤ ∫⁻ w, (∫⁻ t in Ioi 0, A.indicator 1 (w, t)) ∂Q :=
          lintegral_mono hsup
      _ = ∫⁻ t in Ioi 0, ∫⁻ w, A.indicator 1 (w, t) ∂Q := lintegral_lintegral_swap
          (f := fun w t => A.indicator (1 : (Fin n → ℝ) × ℝ → ℝ≥0∞) (w, t))
          (measurable_one.indicator hAm).aemeasurable
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          have hmeas : MeasurableSet {w : Fin n → ℝ | (w, t) ∈ A} :=
            measurable_prodMk_right hAm
          have : ∫⁻ w, A.indicator 1 (w, t) ∂Q = Q {w | (w, t) ∈ A} := by
            rw [← lintegral_indicator_one hmeas]
            rfl
          rw [this]
          refine le_min prob_le_one ?_
          calc Q {w | (w, t) ∈ A} = Q (⋃ i, {w : Fin n → ℝ | t < |w i - a|}) := by
                congr 1
                ext w
                simp [hA]
            _ ≤ ∑ i, Q {w : Fin n → ℝ | t < |w i - a|} := measure_iUnion_fintype_le _ _
            _ ≤ ∑ _i : Fin n, q t := Finset.sum_le_sum fun i _ => hq i t ht
            _ = n * q t := by simp
  have hpt : ∀ w : Fin n → ℝ, ⨆ i, ‖centeredWeights w i‖ₑ ≤
      (⨆ i, ‖w i - a‖ₑ) + ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, (w j - a)| := by
    intro w
    refine iSup_le fun i => ?_
    rw [centeredWeights_eq_sub w a]
    calc ‖(w i - a) - (n : ℝ)⁻¹ * ∑ j, (w j - a)‖ₑ
        ≤ ‖w i - a‖ₑ + ‖(n : ℝ)⁻¹ * ∑ j, (w j - a)‖ₑ := eNorm_sub_le
      _ ≤ _ := by
          rw [Real.eNorm_eq_ofReal_abs ((n : ℝ)⁻¹ * _)]
          gcongr
          exact le_iSup (fun i => ‖w i - a‖ₑ) i
  calc ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q
      ≤ ∫⁻ w, ((⨆ i, ‖w i - a‖ₑ) + ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, (w j - a)|) ∂Q :=
        lintegral_mono hpt
    _ = ∫⁻ w, ⨆ i, ‖w i - a‖ₑ ∂Q +
          ∫⁻ w, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, (w j - a)| ∂Q :=
        lintegral_add_left (Measurable.iSup fun i => by fun_prop) _
    _ ≤ _ := by
        gcongr
        exact lintegral_ofReal_abs_mean_sub_le_of_tail_le Q a hq

end TailDomination

section TailDominationLimit

/-- **Tail domination gives the maximum condition** `n^{-1/2} E maxᵢ |Wₙᵢ − W̄ₙ| → 0` (the
second condition of (3.7.8), p. 500, in expectation): if `Q n (|wᵢ − aₙ| > t) ≤ q(t)` for all
`n`, `i` and `t > 0`, with `q` measurable and `∫₀^∞ q(t)^{1/2} dt < ∞`. -/
theorem tendsto_lintegral_iSup_centeredWeights_of_tail_le (Q : ∀ n : ℕ, Measure (Fin n → ℝ))
    [∀ n, IsProbabilityMeasure (Q n)] (a : ℕ → ℝ) {q : ℝ → ℝ≥0∞} (hqm : Measurable q)
    (hq : ∀ n (i : Fin n) t, 0 < t → Q n {w | t < |w i - a n|} ≤ q t)
    (hL : ∫⁻ t in Ioi 0, q t ^ (2⁻¹ : ℝ) ≠ ∞) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) atTop (𝓝 0) := by
  set L := ∫⁻ t in Ioi 0, q t ^ (2⁻¹ : ℝ)
  set F : ℕ → ℝ → ℝ≥0∞ := fun n t => (ENNReal.ofReal √(n : ℝ))⁻¹ * min 1 (n * q t) with hF
  have hbound : ∀ n t, F n t ≤ q t ^ (2⁻¹ : ℝ) := by
    intro n t
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF]
    have ha0 : ENNReal.ofReal √(n : ℝ) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact Real.sqrt_pos.2 (by exact_mod_cast hn)
    calc F n t ≤ (ENNReal.ofReal √(n : ℝ))⁻¹ * (n * q t) ^ (2⁻¹ : ℝ) :=
          mul_le_mul_right (min_one_le_rpow_inv_two _) _
      _ = q t ^ (2⁻¹ : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ofReal_sqrt_natCast, ← mul_assoc,
            ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_mul]
  have hlim : Tendsto (fun n => ∫⁻ t in Ioi (0 : ℝ), F n t) atTop
      (𝓝 (∫⁻ t in Ioi (0 : ℝ), (0 : ℝ≥0∞))) := by
    refine tendsto_lintegral_of_dominated_convergence (F := F) (f := fun _ => 0)
      (fun t => q t ^ (2⁻¹ : ℝ))
      (fun n => ((measurable_const.min (hqm.const_mul _)).const_mul _))
      (fun n => Eventually.of_forall (hbound n)) hL (Eventually.of_forall fun t => ?_)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_ofReal_sqrt_inv
      (fun n => bot_le) (fun n => ?_)
    calc F n t ≤ (ENNReal.ofReal √(n : ℝ))⁻¹ * 1 := mul_le_mul_right (min_le_left _ _) _
      _ = _ := mul_one _
  rw [lintegral_zero] at hlim
  have hlim2 : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ * L) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const tendsto_ofReal_sqrt_inv (Or.inr hL)
  have hsum := hlim.add hlim2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => bot_le) (fun n => ?_)
  calc (ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n
      ≤ (ENNReal.ofReal √(n : ℝ))⁻¹ * ((∫⁻ t in Ioi 0, min 1 (n * q t)) + L) :=
        mul_le_mul_right (lintegral_iSup_enorm_centeredWeights_le_of_tail_le (Q n) (a n)
          (hq n)) _
    _ = (∫⁻ t in Ioi 0, F n t) + (ENNReal.ofReal √(n : ℝ))⁻¹ * L := by
        rw [mul_add, hF, lintegral_const_mul _ (measurable_const.min (hqm.const_mul _))]

/-- **Tail domination gives the first two conditions of (3.7.8)** (p. 500) in the form used by
`tendsto_measure_dBL_exchCondLaw`: the layer condition with constant
`2 ∫₀^∞ q(t)^{1/2} dt` and the maximum condition, whenever
`Q n (|wᵢ − aₙ| > t) ≤ q(t)` for all `n`, `i` and `t > 0`, `q` is measurable and
`∫₀^∞ q(t)^{1/2} dt < ∞`. Exchangeability is not needed. -/
theorem centeredWeights_conditions_of_tail_le (Q : ∀ n : ℕ, Measure (Fin n → ℝ))
    [∀ n, IsProbabilityMeasure (Q n)] (a : ℕ → ℝ) {q : ℝ → ℝ≥0∞} (hqm : Measurable q)
    (hq : ∀ n (i : Fin n) t, 0 < t → Q n {w | t < |w i - a n|} ≤ q t)
    (hL : ∫⁻ t in Ioi 0, q t ^ (2⁻¹ : ℝ) ≠ ∞) :
    2 * ∫⁻ t in Ioi 0, q t ^ (2⁻¹ : ℝ) ≠ ∞ ∧
    (∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂Q n ≤
      ENNReal.ofReal √(n : ℝ) * (2 * ∫⁻ t in Ioi 0, q t ^ (2⁻¹ : ℝ))) ∧
    Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) atTop (𝓝 0) :=
  ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hL,
    fun n => lintegral_layerWeight_centeredWeights_le_of_tail_le (Q n) (a n) (hq n),
    tendsto_lintegral_iSup_centeredWeights_of_tail_le Q a hqm hq hL⟩

end TailDominationLimit

/-! ### Weak laws of large numbers for the centered weights -/

section WeakLaw

/-- `n⁻¹ ∑ (wᵢ − w̄)² = n⁻¹ ∑ (wᵢ − a)² − (n⁻¹ ∑ (wᵢ − a))²` for every shift `a`. -/
theorem mean_sq_centeredWeights {n : ℕ} (w : Fin n → ℝ) (a : ℝ) :
    (n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 =
      (n : ℝ)⁻¹ * ∑ i, (w i - a) ^ 2 - ((n : ℝ)⁻¹ * ∑ i, (w i - a)) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [centeredWeights_eq_sub w a]
  set m := (n : ℝ)⁻¹ * ∑ j, (w j - a) with hm
  have hsum : ∑ i, (w i - a) = n * m := by
    rw [hm, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]
  have hexp : ∑ i, ((w i - a) - m) ^ 2 =
      ∑ i, (w i - a) ^ 2 - 2 * m * ∑ i, (w i - a) + n * m ^ 2 := by
    rw [show ∑ i, ((w i - a) - m) ^ 2 = ∑ i, ((w i - a) ^ 2 - 2 * m * (w i - a) + m ^ 2) from
      Finset.sum_congr rfl fun i _ => by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexp, hsum]
  field_simp
  ring

/-- **The weak law of large numbers for `n⁻¹ ∑ (Wₙᵢ − W̄ₙ)²`** (the third condition of
(3.7.8), p. 500) from the weak laws `n⁻¹ ∑ (Wₙᵢ − aₙ)² → s` and `n⁻¹ ∑ (Wₙᵢ − aₙ) → m` in
probability, with limit `s − m²`. -/
theorem tendsto_measure_abs_mean_sq_centeredWeights_sub (Q : ∀ n : ℕ, Measure (Fin n → ℝ))
    (a : ℕ → ℝ) {s m : ℝ}
    (hs : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, (w i - a n) ^ 2 - s|}) atTop (𝓝 0))
    (hm : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, (w i - a n) - m|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - (s - m ^ 2)|}) atTop (𝓝 0) := by
  intro ε hε
  have hc : 0 < 2 * |m| + 2 := by positivity
  set δ := min 1 (ε / (2 * |m| + 2)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε hc)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (2 * |m| + 2) ≤ ε := (le_div_iff₀ hc).1 (min_le_right _ _)
  have hsum := (hs δ hδ0).add (hm δ hδ0)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => bot_le)
    (fun n => (measure_mono ?_).trans (measure_union_le _ _))
  intro w hw
  simp only [mem_ofPred_eq, mem_union] at hw ⊢
  rw [mean_sq_centeredWeights w (a n)] at hw
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  set A := (n : ℝ)⁻¹ * ∑ i, (w i - a n) ^ 2
  set B := (n : ℝ)⁻¹ * ∑ i, (w i - a n)
  have hBm : |B + m| ≤ 1 + 2 * |m| := by
    calc |B + m| = |(B - m) + 2 * m| := by ring_nf
      _ ≤ |B - m| + |2 * m| := abs_add_le _ _
      _ ≤ 1 + 2 * |m| := by rw [abs_mul, abs_two]; linarith
  have key : |A - B ^ 2 - (s - m ^ 2)| ≤ |A - s| + |B - m| * |B + m| := by
    have : A - B ^ 2 - (s - m ^ 2) = (A - s) - (B - m) * (B + m) := by ring
    rw [this, ← abs_mul]
    exact abs_sub _ _
  have hprod : |B - m| * |B + m| ≤ δ * (1 + 2 * |m|) :=
    mul_le_mul h2 hBm (abs_nonneg _) hδ0.le
  have : |A - B ^ 2 - (s - m ^ 2)| ≤ ε := by nlinarith
  linarith

/-- **The weak law of large numbers under product laws**: for `g` integrable under `R`,
`Rⁿ(|n⁻¹ ∑ᵢ g(wᵢ) − ∫ g dR| > ε) → 0`. This follows from the strong law on the canonical
sequence space. -/
theorem tendsto_measure_abs_mean_comp_pi_sub (R : Measure ℝ) [IsProbabilityMeasure R]
    {g : ℝ → ℝ} (hg : Measurable g) (hgi : Integrable g R) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => R)
      {w | ε < |(n : ℝ)⁻¹ * ∑ i, g (w i) - ∫ x, g x ∂R|}) atTop (𝓝 0) := by
  set μ := canonLaw R
  set Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω => g (canonSample i ω) with hY
  have hind : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) Y) := fun i j hij =>
    ((iIndepFun_canonSample R).comp (fun _ => g) (fun _ => hg)).indepFun hij
  have hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i => (identDistrib_canonSample R i).comp hg
  have hint : Integrable (Y 0) μ := by
    have : Integrable g (μ.map (canonSample 0)) := by rw [map_canonSample]; exact hgi
    exact this.comp_measurable (measurable_canonSample 0)
  have hmean : μ[Y 0] = ∫ x, g x ∂R := by
    have h := integral_map (μ := μ) (measurable_canonSample 0).aemeasurable
      hg.aestronglyMeasurable
    rw [map_canonSample] at h
    exact h.symm
  have hslln := strong_law_ae_real Y hint hind hid
  rw [hmean] at hslln
  have hYm : ∀ n, Measurable fun ω => (∑ i ∈ Finset.range n, Y i ω) / n := fun n =>
    (Finset.measurable_sum _ fun i _ => hg.comp (measurable_canonSample i)).div_const _
  have htim := tendstoInMeasure_of_tendsto_ae (fun n => (hYm n).aestronglyMeasurable) hslln
  have hlim := htim (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => bot_le)
    (fun n => ?_)
  have hSm : MeasurableSet {w : Fin n → ℝ |
      ε < |(n : ℝ)⁻¹ * ∑ i, g (w i) - ∫ x, g x ∂R|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (((Finset.measurable_sum _ fun i _ => hg.comp (measurable_pi_apply i)).const_mul
        _).sub_const _))
  rw [← map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample R) (map_canonSample R) n,
    Measure.map_apply (f := fun ω (i : Fin n) => canonSample (i : ℕ) ω)
      (measurable_pi_iff.2 fun i => measurable_canonSample _) hSm]
  refine measure_mono fun ω hω => ?_
  simp only [mem_preimage, mem_ofPred_eq] at hω ⊢
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal (le_of_lt ?_)
  convert hω using 3
  rw [hY, div_eq_inv_mul]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => g (canonSample i ω)) n).symm

end WeakLaw

/-! ### Example 3.7.12: i.i.d. weights -/

section IIDWeights

/-- **i.i.d. weights satisfy the library's form of (3.7.8)** (the layer condition in place of
the first condition; Example 3.7.12, p. 501): for a law `R` on `ℝ` with
`‖W‖_{2,1} < ∞`, the product laws `Q n = Rⁿ` are exchangeable, satisfy the layer condition
with constant `2 ‖W‖_{2,1}`, the maximum condition, and the weak law
`n⁻¹ ∑ (Wₙᵢ − W̄ₙ)² → c² = E W² − (E W)² = var W`. Neither nonnegativity nor `c > 0` is
needed. -/
theorem pi_exchangeableWeightConditions (R : Measure ℝ) [IsProbabilityMeasure R]
    (hR : lorentzNorm R 2 ≠ ∞) :
    (∀ n, IsExchangeableLaw (Measure.pi fun _ : Fin n => R)) ∧ 2 * lorentzNorm R 2 ≠ ∞ ∧
    (∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂(Measure.pi fun _ : Fin n => R) ≤
      ENNReal.ofReal √(n : ℝ) * (2 * lorentzNorm R 2)) ∧
    Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂(Measure.pi fun _ : Fin n => R)) atTop (𝓝 0) ∧
    ∀ ε > 0, Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => R)
      {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 -
        (∫ x, x ^ 2 ∂R - (∫ x, x ∂R) ^ 2)|}) atTop (𝓝 0) := by
  set q : ℝ → ℝ≥0∞ := fun t => R {x | t < |x|} with hq
  have hqm : Measurable q := by
    refine Antitone.measurable fun s t hst => measure_mono fun x hx => ?_
    exact lt_of_le_of_lt hst hx
  have htail : ∀ n (i : Fin n) t, 0 < t →
      (Measure.pi fun _ : Fin n => R) {w | t < |w i - (fun _ : ℕ => (0 : ℝ)) n|} ≤ q t := by
    intro n i t _
    simp only [sub_zero]
    exact ((measurePreserving_eval (fun _ : Fin n => R) i).measure_preimage
      (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet).le
  obtain ⟨hL2, hlay, hmax⟩ := centeredWeights_conditions_of_tail_le
    (fun n => Measure.pi fun _ : Fin n => R) (fun _ => 0) hqm htail hR
  refine ⟨fun n => isExchangeableLaw_pi R, hL2, hlay, hmax, ?_⟩
  have h2 := memLp_id_two_of_lorentzNorm_ne_top R hR
  have hs : ∀ ε > 0, Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => R)
      {w | ε < |(n : ℝ)⁻¹ * ∑ i, (w i - 0) ^ 2 - ∫ x, x ^ 2 ∂R|}) atTop (𝓝 0) := by
    intro ε hε
    have := tendsto_measure_abs_mean_comp_pi_sub R (g := fun x => x ^ 2) (by fun_prop)
      h2.integrable_sq hε
    simpa using this
  have hm : ∀ ε > 0, Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => R)
      {w | ε < |(n : ℝ)⁻¹ * ∑ i, (w i - 0) - ∫ x, x ∂R|}) atTop (𝓝 0) := by
    intro ε hε
    have := tendsto_measure_abs_mean_comp_pi_sub R (g := fun x => x) measurable_id
      (integrable_of_lorentzNorm_ne_top R hR) hε
    simpa using this
  exact tendsto_measure_abs_mean_sq_centeredWeights_sub _ (fun _ => 0) hs hm

end IIDWeights

/-! ### Example 3.7.10: Efron's multinomial weights -/

section Efron

variable {n : ℕ}

/-- The resampling counts `Mᵢ = #{j : I j = i}` of an index vector `I : Fin n → Fin n`. -/
noncomputable def resampleCounts (I : Fin n → Fin n) : Fin n → ℝ :=
  fun i => ((Finset.univ.filter fun j => I j = i).card : ℝ)

theorem resampleCounts_eq_sum (I : Fin n → Fin n) (i : Fin n) :
    resampleCounts I i = ∑ j, if I j = i then (1 : ℝ) else 0 := by
  rw [resampleCounts, Finset.card_filter, Nat.cast_sum]
  push_cast
  rfl

theorem resampleCounts_nonneg (I : Fin n → Fin n) (i : Fin n) : 0 ≤ resampleCounts I i :=
  Nat.cast_nonneg _

/-- The counts add up to `n`. -/
theorem sum_resampleCounts (I : Fin n → Fin n) : ∑ i, resampleCounts I i = n := by
  simp_rw [resampleCounts_eq_sum]
  rw [Finset.sum_comm]
  simp

/-- Permuting the counts is resampling with permuted indices. -/
theorem resampleCounts_comp_perm (I : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    resampleCounts I ∘ σ = resampleCounts (σ.symm ∘ I) := by
  funext i
  simp only [Function.comp_apply, resampleCounts]
  congr 2
  ext j
  simp [Equiv.symm_apply_eq]

/-- **Efron's multinomial weights** (Example 3.7.10, p. 501): the law on `ℝⁿ` of the counts
`(M₁, …, Mₙ)` for an index vector uniform on `Fin n → Fin n`, i.e. the multinomial
`(n; 1/n, …, 1/n)` law. -/
noncomputable def efronWeightLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  unifLaw (resampleCounts (n := n))

instance (n : ℕ) : IsProbabilityMeasure (efronWeightLaw n) :=
  haveI : Nonempty (Fin n → Fin n) := ⟨id⟩
  isProbabilityMeasure_unifLaw _

theorem efronWeightLaw_apply {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    efronWeightLaw n S = ((n : ℝ≥0∞) ^ n)⁻¹ *
      ∑ I : Fin n → Fin n, S.indicator 1 (resampleCounts I) := by
  rw [efronWeightLaw, ← lintegral_indicator_one hS, lintegral_unifLaw, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]

/-- Efron's multinomial weights are exchangeable. -/
theorem isExchangeableLaw_efronWeightLaw (n : ℕ) : IsExchangeableLaw (efronWeightLaw n) := by
  intro σ
  have hm : Measurable fun w : Fin n → ℝ => w ∘ σ :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  rw [efronWeightLaw, map_unifLaw _ hm]
  have : ((fun w : Fin n → ℝ => w ∘ σ) ∘ resampleCounts) =
      resampleCounts ∘ fun I : Fin n → Fin n => σ.symm ∘ I := by
    funext I
    exact resampleCounts_comp_perm I σ
  rw [this]
  unfold unifLaw
  congr 1
  exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) σ.symm) _ _ fun I => rfl

/-- `∑_I exp(Mᵢ(I)) = (n − 1 + e)ⁿ`: the exponential moment of a multinomial count. -/
theorem sum_exp_resampleCounts (i : Fin n) :
    ∑ I : Fin n → Fin n, Real.exp (resampleCounts I i) = ((n : ℝ) - 1 + Real.exp 1) ^ n := by
  simp_rw [resampleCounts_eq_sum, Real.exp_sum]
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin n)))
    (fun _ v => Real.exp (if v = i then (1 : ℝ) else 0))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  have hv : ∑ v : Fin n, Real.exp (if v = i then (1 : ℝ) else 0) = (n : ℝ) - 1 + Real.exp 1 := by
    have : ∀ v : Fin n, Real.exp (if v = i then (1 : ℝ) else 0) =
        1 + if v = i then Real.exp 1 - 1 else 0 := by
      intro v
      split_ifs <;> simp
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
    ring
  rw [Finset.prod_congr rfl fun j _ => hv, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Exponential tails of the multinomial counts**: `P(Mᵢ > t) ≤ e^{e − 1} e^{−t}`. -/
theorem efronWeightLaw_tail_le (i : Fin n) (t : ℝ) :
    efronWeightLaw n {w | t < |w i - 0|} ≤
      ENNReal.ofReal (Real.exp (Real.exp 1 - 1) * Real.exp (-t)) := by
  have hn : 0 < n := Fin.pos i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : MeasurableSet {w : Fin n → ℝ | t < |w i - 0|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (by fun_prop))
  rw [efronWeightLaw_apply hS]
  have hind : ∀ I : Fin n → Fin n, {w : Fin n → ℝ | t < |w i - 0|}.indicator 1
      (resampleCounts I) ≤ ENNReal.ofReal (Real.exp (resampleCounts I i - t)) := by
    intro I
    by_cases h : t < |resampleCounts I i - 0|
    · rw [Set.indicator_of_mem (show resampleCounts I ∈ {w : Fin n → ℝ | t < |w i - 0|} from h),
        Pi.one_apply, ← ENNReal.ofReal_one]
      rw [sub_zero, abs_of_nonneg (resampleCounts_nonneg I i)] at h
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
    · rw [Set.indicator_of_notMem (show resampleCounts I ∉ {w : Fin n → ℝ | t < |w i - 0|}
        from h)]
      exact bot_le
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have key : ((n : ℝ) - 1 + Real.exp 1) ^ n ≤ (n : ℝ) ^ n * Real.exp (Real.exp 1 - 1) := by
    have : (n : ℝ) - 1 + Real.exp 1 = n * (1 + (Real.exp 1 - 1) / n) := by
      field_simp
      ring
    rw [this, mul_pow]
    gcongr
    calc (1 + (Real.exp 1 - 1) / n) ^ n ≤ (Real.exp ((Real.exp 1 - 1) / n)) ^ n :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp ((Real.exp 1 - 1) / n)]) n
      _ = Real.exp (Real.exp 1 - 1) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          field_simp
  calc ((n : ℝ≥0∞) ^ n)⁻¹ * ∑ I : Fin n → Fin n,
        {w : Fin n → ℝ | t < |w i - 0|}.indicator 1 (resampleCounts I)
      ≤ ((n : ℝ≥0∞) ^ n)⁻¹ * ∑ I : Fin n → Fin n,
          ENNReal.ofReal (Real.exp (resampleCounts I i - t)) := by
        gcongr with I
        exact hind I
    _ = ENNReal.ofReal (((n : ℝ) ^ n)⁻¹ *
          ∑ I : Fin n → Fin n, Real.exp (resampleCounts I i - t)) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le,
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hn'.le,
          ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Finset.sum_congr rfl fun I _ => Real.exp_sub (resampleCounts I i) t,
          ← Finset.sum_div, sum_exp_resampleCounts, Real.exp_neg]
        have hN : (0 : ℝ) < (n : ℝ) ^ n := by positivity
        calc ((n : ℝ) ^ n)⁻¹ * (((n : ℝ) - 1 + Real.exp 1) ^ n / Real.exp t)
            = ((n : ℝ) ^ n)⁻¹ * ((n : ℝ) - 1 + Real.exp 1) ^ n * (Real.exp t)⁻¹ := by ring
          _ ≤ ((n : ℝ) ^ n)⁻¹ * ((n : ℝ) ^ n * Real.exp (Real.exp 1 - 1)) *
                (Real.exp t)⁻¹ := by gcongr
          _ = Real.exp (Real.exp 1 - 1) * (Real.exp t)⁻¹ := by
              rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]

/-- The tail bound of the multinomial counts has `∫₀^∞ q(t)^{1/2} dt < ∞`. -/
theorem lintegral_efronTail_ne_top :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (Real.exp 1 - 1) * Real.exp (-t)) ^ (2⁻¹ : ℝ)
      ≠ ∞ := by
  set C := Real.exp (Real.exp 1 - 1)
  have heq : ∀ t, ENNReal.ofReal (C * Real.exp (-t)) ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal (C ^ (2⁻¹ : ℝ) * Real.exp (-2⁻¹ * t)) := by
    intro t
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow (by positivity) (Real.exp_pos _).le]
    congr 2
    rw [← Real.exp_mul]
    ring_nf
  simp_rw [heq]
  exact (((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 2⁻¹)).const_mul
    (C ^ (2⁻¹ : ℝ))).lintegral_lt_top).ne

/-- The centered indicator `1{I j = I l} − 1/n` of a coincidence of two resampled indices. -/
noncomputable def efronPairDev (I : Fin n → Fin n) (j l : Fin n) : ℝ :=
  (if I j = I l then (1 : ℝ) else 0) - (n : ℝ)⁻¹

theorem efronPairDev_comm (I : Fin n → Fin n) (j l : Fin n) :
    efronPairDev I j l = efronPairDev I l j := by
  simp only [efronPairDev, eq_comm]

/-- **Coincidence indicators are uncorrelated with functions not involving one of the two
indices**: for `j ≠ l` and `F` not depending on `I l`, `∑_I (1{I j = I l} − 1/n) F(I) = 0`. -/
theorem sum_efronPairDev_mul_eq_zero {j l : Fin n} (hjl : j ≠ l) (F : (Fin n → Fin n) → ℝ)
    (hF : ∀ I v, F (Function.update I l v) = F I) :
    ∑ I : Fin n → Fin n, efronPairDev I j l * F I = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos j).ne'
  set e := Equiv.piSplitAt l (fun _ : Fin n => Fin n)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hl : ∀ v, e.symm (v, r) l = v := fun v => by simp [e]
  have hj : ∀ v, e.symm (v, r) j = r ⟨j, hjl⟩ := fun v => by simp [e, hjl]
  have hFv : ∀ v, F (e.symm (v, r)) = F (e.symm (r ⟨j, hjl⟩, r)) := by
    intro v
    have : e.symm (v, r) = Function.update (e.symm (r ⟨j, hjl⟩, r)) l v := by
      funext k
      by_cases hk : k = l
      · subst hk
        simp [e]
      · rw [Function.update_of_ne hk]
        simp [e, hk]
    rw [this, hF]
  simp_rw [efronPairDev, hl, hj, hFv]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp [hn]

/-- `∑_I (1{I j = I l} − 1/n)² ≤ 2 nⁿ / n` for `j ≠ l`. -/
theorem sum_efronPairDev_sq_le {j l : Fin n} (hjl : j ≠ l) :
    ∑ I : Fin n → Fin n, efronPairDev I j l ^ 2 ≤ 2 * (n : ℝ) ^ n / n := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos j
  have hn0 : (0 : ℝ) < n := by linarith
  have hp : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have h0 := sum_efronPairDev_mul_eq_zero hjl (fun _ => 1) fun _ _ => rfl
  simp only [mul_one, efronPairDev, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at h0
  have hpt : ∀ I : Fin n → Fin n, efronPairDev I j l ^ 2 ≤
      (if I j = I l then (1 : ℝ) else 0) + (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
    intro I
    simp only [efronPairDev]
    split_ifs <;> nlinarith [inv_pos.2 hn0]
  calc ∑ I : Fin n → Fin n, efronPairDev I j l ^ 2
      ≤ ∑ I : Fin n → Fin n, ((if I j = I l then (1 : ℝ) else 0) + (n : ℝ)⁻¹ * (n : ℝ)⁻¹) :=
        Finset.sum_le_sum fun I _ => hpt I
    _ = (n : ℝ) ^ n * (n : ℝ)⁻¹ + (n : ℝ) ^ n * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
        rw [Finset.sum_add_distrib, sub_eq_zero.1 h0]
        simp
    _ ≤ (n : ℝ) ^ n * (n : ℝ)⁻¹ + (n : ℝ) ^ n * (n : ℝ)⁻¹ := by
        gcongr
        calc (n : ℝ)⁻¹ * (n : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ * 1 := by gcongr
          _ = _ := mul_one _
    _ = 2 * (n : ℝ) ^ n / n := by ring

/-- The off-diagonal coincidence deviations `1{j ≠ l} (1{I j = I l} − 1/n)`. -/
noncomputable def efronOffDev (I : Fin n → Fin n) (p : Fin n × Fin n) : ℝ :=
  if p.1 = p.2 then 0 else efronPairDev I p.1 p.2

/-- **The second moment of a product of two off-diagonal deviations**: it vanishes unless the
two pairs agree as unordered pairs. -/
theorem sum_efronOffDev_mul_le (p p' : Fin n × Fin n) :
    ∑ I : Fin n → Fin n, efronOffDev I p * efronOffDev I p' ≤
      ((if p' = p then (1 : ℝ) else 0) + (if p' = p.swap then (1 : ℝ) else 0)) *
        (2 * (n : ℝ) ^ n / n) := by
  obtain ⟨j, l⟩ := p
  obtain ⟨j', l'⟩ := p'
  have hB : 0 ≤ 2 * (n : ℝ) ^ n / n := by positivity
  have hB' : 0 ≤ ((if (j', l') = (j, l) then (1 : ℝ) else 0) +
      (if (j', l') = (j, l).swap then (1 : ℝ) else 0)) * (2 * (n : ℝ) ^ n / n) :=
    mul_nonneg (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) hB
  by_cases hjl : j = l
  · rw [Finset.sum_eq_zero fun I _ => by simp [efronOffDev, hjl]]
    exact hB'
  by_cases hjl' : j' = l'
  · rw [Finset.sum_eq_zero fun I _ => by simp [efronOffDev, hjl']]
    exact hB'
  simp only [efronOffDev, hjl, hjl', ite_false]
  by_cases h1 : l ≠ j' ∧ l ≠ l'
  · rw [sum_efronPairDev_mul_eq_zero hjl (fun I => efronPairDev I j' l') fun I v => by
      simp only [efronPairDev, Function.update_of_ne (Ne.symm h1.1),
        Function.update_of_ne (Ne.symm h1.2)]]
    exact hB'
  by_cases h2 : j ≠ j' ∧ j ≠ l'
  · simp_rw [efronPairDev_comm _ j l]
    rw [sum_efronPairDev_mul_eq_zero (Ne.symm hjl) (fun I => efronPairDev I j' l') fun I v => by
      simp only [efronPairDev, Function.update_of_ne (Ne.symm h2.1),
        Function.update_of_ne (Ne.symm h2.2)]]
    exact hB'
  have hsq := sum_efronPairDev_sq_le hjl
  rw [not_and_or, not_ne_iff, not_ne_iff] at h1 h2
  rcases h1 with rfl | rfl
  · -- `l = j'`, hence `j = l'`
    have hj : j = l' := h2.resolve_left hjl
    subst hj
    simp_rw [efronPairDev_comm _ l j, ← sq]
    calc ∑ I : Fin n → Fin n, efronPairDev I j l ^ 2 ≤ 2 * (n : ℝ) ^ n / n := hsq
      _ ≤ _ := by
          have : (if (l, j) = (j, l).swap then (1 : ℝ) else 0) = 1 := by simp
          rw [this]
          nlinarith [show (0 : ℝ) ≤ if (l, j) = (j, l) then 1 else 0 by split_ifs <;> norm_num]
  · -- `l = l'`, hence `j = j'`
    have hj : j = j' := h2.resolve_right (fun h => hjl (by simp_all))
    subst hj
    simp_rw [← sq]
    calc ∑ I : Fin n → Fin n, efronPairDev I j l ^ 2 ≤ 2 * (n : ℝ) ^ n / n := hsq
      _ ≤ _ := by
          simp only [ite_true]
          nlinarith [show (0 : ℝ) ≤ if (j, l) = (j, l).swap then 1 else 0 by
            split_ifs <;> norm_num]

/-- The sum of the off-diagonal deviations. -/
noncomputable def efronOffSum (I : Fin n → Fin n) : ℝ := ∑ p : Fin n × Fin n, efronOffDev I p

/-- `∑_I (∑_{j ≠ l} (1{I j = I l} − 1/n))² ≤ 4 n · nⁿ`. -/
theorem sum_efronOffSum_sq_le : ∑ I : Fin n → Fin n, efronOffSum I ^ 2 ≤ 4 * n * (n : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [efronOffSum]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc ∑ I : Fin n → Fin n, efronOffSum I ^ 2
      = ∑ p : Fin n × Fin n, ∑ p' : Fin n × Fin n, ∑ I : Fin n → Fin n,
          efronOffDev I p * efronOffDev I p' := by
        simp_rw [efronOffSum, sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ ≤ ∑ p : Fin n × Fin n, ∑ p' : Fin n × Fin n,
          ((if p' = p then (1 : ℝ) else 0) + (if p' = p.swap then (1 : ℝ) else 0)) *
            (2 * (n : ℝ) ^ n / n) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => sum_efronOffDev_mul_le p p'
    _ = ∑ _p : Fin n × Fin n, 2 * (2 * (n : ℝ) ^ n / n) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]
        ring
    _ = 4 * n * (n : ℝ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        field_simp
        ring

/-- `n⁻¹ ∑ Mᵢ² − 2 = n⁻¹ (∑_{j ≠ l} (1{I j = I l} − 1/n) − 1)`. -/
theorem mean_sq_resampleCounts_sub_two (hn : 0 < n) (I : Fin n → Fin n) :
    (n : ℝ)⁻¹ * ∑ i, resampleCounts I i ^ 2 - 2 = (n : ℝ)⁻¹ * (efronOffSum I - 1) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsq : ∑ i, resampleCounts I i ^ 2 =
      ∑ p : Fin n × Fin n, if I p.1 = I p.2 then (1 : ℝ) else 0 := by
    simp_rw [resampleCounts_eq_sum, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [eq_comm]
  have hpt : ∀ p : Fin n × Fin n, (if I p.1 = I p.2 then (1 : ℝ) else 0) =
      (if p.1 = p.2 then (1 : ℝ) else 0) + efronOffDev I p + (n : ℝ)⁻¹ -
        (if p.1 = p.2 then (n : ℝ)⁻¹ else 0) := by
    intro p
    by_cases h : p.1 = p.2
    · simp [efronOffDev, h]
    · simp [efronOffDev, efronPairDev, h]
  have hdiag : ∀ c : ℝ, ∑ p : Fin n × Fin n, (if p.1 = p.2 then c else 0) = n * c := by
    intro c
    rw [Fintype.sum_prod_type]
    simp
  rw [hsq, Finset.sum_congr rfl fun p _ => hpt p, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hdiag, hdiag, ← efronOffSum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The weak law for the multinomial counts**: `n⁻¹ ∑ Mₙᵢ² → 2` in probability, with
`P(|n⁻¹ ∑ Mᵢ² − 2| > ε) ≤ 16 / (ε² n)` once `n ≥ 2/ε` (Chebyshev's inequality and the
second moment of `efronOffSum`). -/
theorem tendsto_efronWeightLaw_mean_sq {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => efronWeightLaw n
      {w | ε < |(n : ℝ)⁻¹ * ∑ i, (w i - 0) ^ 2 - 2|}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (16 / (ε ^ 2 * n))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hnN
  have hn : 0 < n := lt_of_lt_of_le one_pos (le_of_max_le_right hnN)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2n : 2 / ε < n := hN.trans_le (by exact_mod_cast le_of_max_le_left hnN)
  have hinv : (n : ℝ)⁻¹ ≤ ε / 2 := by
    rw [inv_le_comm₀ hn' (by positivity), inv_div]
    exact h2n.le
  set c := ε ^ 2 * (n : ℝ) ^ 2 / 4 with hc
  have hc0 : 0 < c := by positivity
  have hS : MeasurableSet {w : Fin n → ℝ | ε < |(n : ℝ)⁻¹ * ∑ i, (w i - 0) ^ 2 - 2|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (by fun_prop))
  rw [efronWeightLaw_apply hS]
  have hind : ∀ I : Fin n → Fin n, {w : Fin n → ℝ |
      ε < |(n : ℝ)⁻¹ * ∑ i, (w i - 0) ^ 2 - 2|}.indicator 1 (resampleCounts I) ≤
      ENNReal.ofReal (efronOffSum I ^ 2 / c) := by
    intro I
    by_cases h : ε < |(n : ℝ)⁻¹ * ∑ i, (resampleCounts I i - 0) ^ 2 - 2|
    · rw [Set.indicator_of_mem (show resampleCounts I ∈ {w : Fin n → ℝ |
          ε < |(n : ℝ)⁻¹ * ∑ i, (w i - 0) ^ 2 - 2|} from h), Pi.one_apply,
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [sub_zero] at h
      rw [mean_sq_resampleCounts_sub_two hn I, abs_mul,
        abs_of_pos (inv_pos.2 hn')] at h
      have h1 : ε * n < |efronOffSum I - 1| := by
        have := mul_lt_mul_of_pos_right h hn'
        rwa [mul_comm ((n : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hn'.ne', mul_one] at this
      have h2 : ε * n / 2 < |efronOffSum I| := by
        have := abs_sub (efronOffSum I) 1
        rw [abs_one] at this
        have : (1 : ℝ) ≤ ε * n / 2 := by
          rw [le_div_iff₀ two_pos]
          have := (div_lt_iff₀ hε).1 h2n
          linarith
        linarith
      rw [le_div_iff₀ hc0, one_mul, hc]
      have h3 : (ε * n / 2) ^ 2 ≤ |efronOffSum I| ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2.le 2
      rw [sq_abs] at h3
      nlinarith
    · rw [Set.indicator_of_notMem (show resampleCounts I ∉ {w : Fin n → ℝ |
          ε < |(n : ℝ)⁻¹ * ∑ i, (w i - 0) ^ 2 - 2|} from h)]
      exact bot_le
  calc ((n : ℝ≥0∞) ^ n)⁻¹ * ∑ I : Fin n → Fin n, {w : Fin n → ℝ |
        ε < |(n : ℝ)⁻¹ * ∑ i, (w i - 0) ^ 2 - 2|}.indicator 1 (resampleCounts I)
      ≤ ((n : ℝ≥0∞) ^ n)⁻¹ * ∑ I : Fin n → Fin n, ENNReal.ofReal (efronOffSum I ^ 2 / c) := by
        gcongr with I
        exact hind I
    _ = ENNReal.ofReal (((n : ℝ) ^ n)⁻¹ * ∑ I : Fin n → Fin n, efronOffSum I ^ 2 / c) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hn'.le,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (16 / (ε ^ 2 * n)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_div]
        have hN : (0 : ℝ) < (n : ℝ) ^ n := by positivity
        calc ((n : ℝ) ^ n)⁻¹ * ((∑ I : Fin n → Fin n, efronOffSum I ^ 2) / c)
            ≤ ((n : ℝ) ^ n)⁻¹ * (4 * n * (n : ℝ) ^ n / c) := by
              gcongr
              exact sum_efronOffSum_sq_le
          _ = 16 / (ε ^ 2 * n) := by
              rw [hc]
              field_simp
              ring

/-- **Efron's multinomial weights satisfy the library's form of (3.7.8)** (the layer condition
in place of the first condition; Example 3.7.10, p. 501): the laws
`efronWeightLaw n` are exchangeable, satisfy the layer condition (through the exponential tail
bound `P(Mᵢ > t) ≤ e^{e − 1} e^{−t}`), the maximum condition, and
`n⁻¹ ∑ (Mₙᵢ − 1)² → 1` in probability, so `c = 1`. -/
theorem efronWeightLaw_conditions :
    (∀ n, IsExchangeableLaw (efronWeightLaw n)) ∧
    2 * ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (Real.exp 1 - 1) * Real.exp (-t)) ^ (2⁻¹ : ℝ)
      ≠ ∞ ∧
    (∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂efronWeightLaw n ≤
      ENNReal.ofReal √(n : ℝ) * (2 * ∫⁻ t in Ioi 0,
        ENNReal.ofReal (Real.exp (Real.exp 1 - 1) * Real.exp (-t)) ^ (2⁻¹ : ℝ))) ∧
    Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂efronWeightLaw n) atTop (𝓝 0) ∧
    ∀ ε > 0, Tendsto (fun n : ℕ => efronWeightLaw n
      {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - 1|}) atTop (𝓝 0) := by
  have hqm : Measurable fun t : ℝ =>
      ENNReal.ofReal (Real.exp (Real.exp 1 - 1) * Real.exp (-t)) :=
    (by fun_prop : Measurable fun t : ℝ => Real.exp (Real.exp 1 - 1) * Real.exp (-t)).ennreal_ofReal
  obtain ⟨hL2, hlay, hmax⟩ := centeredWeights_conditions_of_tail_le efronWeightLaw (fun _ => 0)
    hqm (fun n i t _ => efronWeightLaw_tail_le i t) lintegral_efronTail_ne_top
  refine ⟨isExchangeableLaw_efronWeightLaw, hL2, hlay, hmax, ?_⟩
  have hm : ∀ ε > 0, Tendsto (fun n : ℕ => efronWeightLaw n
      {w | ε < |(n : ℝ)⁻¹ * ∑ i, (w i - (fun _ : ℕ => (0 : ℝ)) n) - 1|}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hS : MeasurableSet {w : Fin n → ℝ |
        ε < |(n : ℝ)⁻¹ * ∑ i, (w i - (fun _ : ℕ => (0 : ℝ)) n) - 1|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (by fun_prop))
    rw [efronWeightLaw_apply hS, Finset.sum_eq_zero fun I _ => ?_, mul_zero]
    refine Set.indicator_of_notMem ?_ _
    simp only [Set.mem_ofPred_eq, not_lt, sub_zero, sum_resampleCounts]
    rw [inv_mul_cancel₀ (by exact_mod_cast hn.ne'), sub_self, abs_zero]
    exact hε.le
  have h := tendsto_measure_abs_mean_sq_centeredWeights_sub efronWeightLaw (fun _ => 0)
    (fun ε hε => tendsto_efronWeightLaw_mean_sq hε) hm
  norm_num at h
  exact h

end Efron

/-! ### Theorem 3.7.13 for these weights -/

section Theorem

/-- **Efron's bootstrap is the exchangeable bootstrap with multinomial weights**: the conditional
law of `n^{-1/2} ∑ᵢ (Mᵢ − 1) δ_{xᵢ}` under `efronWeightLaw n` is the conditional law
`bootLawLInf` of the empirical bootstrap process `n^{-1/2} ∑ⱼ (δ_{x_{I j}} − ℙₙ)` (§3.7.1 and
Example 3.7.10, pp. 492, 501). -/
theorem exchCondLaw_efronWeightLaw {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳) :
    exchCondLaw hG (efronWeightLaw n) x = bootLawLInf hG x := by
  rw [exchCondLaw, efronWeightLaw, map_unifLaw _ (continuous_exchProc hG x).measurable,
    bootLawLInf]
  congr 1
  funext I
  ext f
  simp only [Function.comp_apply, exchProc_apply, bootProcLInf_apply]
  congr 1
  rw [Finset.sum_sub_distrib]
  have hfib : ∑ j, (f : 𝒳 → ℝ) (x (I j)) = ∑ i, resampleCounts I i * (f : 𝒳 → ℝ) (x i) := by
    simp_rw [resampleCounts_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp
  rw [hfib, centeredWeights_eq_sub (resampleCounts I) 1]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmean : (n : ℝ)⁻¹ * ∑ j, (resampleCounts I j - 1) = 0 := by
    rw [Finset.sum_sub_distrib, sum_resampleCounts]
    simp
  rw [hmean]
  simp only [sub_zero, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul]

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Theorem 3.7.13 for i.i.d. weights** (Example 3.7.12, p. 501), through the conditions
(3.7.8) (`pi_exchangeableWeightConditions`) and the exchangeable bootstrap theorem: for an
`L₂`-Donsker class with the hypotheses of
`IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_unconditional` and i.i.d. weights
with a law `R` with `‖W‖_{2,1} < ∞`, the conditional law of
`n^{-1/2} ∑ (Wᵢ − W̄) δ_{Xᵢ}` converges to the law of `c 𝔾`, `c² = var W`, in the bounded
Lipschitz distance in outer probability. Neither nonnegative weights nor `c > 0` is needed.
The library also proves this by a separate route (`tendsto_measure_dBL_wildCondLaw`). -/
theorem IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_pi {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (R : Measure ℝ) [IsProbabilityMeasure R]
    (hR : lorentzNorm R 2 ≠ ∞) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInf P (hG2.integrable one_le_two)
        hG (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (exchCondLaw hG
        (Measure.pi fun _ : Fin n => R) (fun i : Fin n => canonSample i ω))
        (ν.map fun z => √(∫ x, x ^ 2 ∂R - (∫ x, x ∂R) ^ 2) • z)}) atTop (𝓝 0) := by
  obtain ⟨hQ, hL, hlay, hmax, hW2⟩ := pi_exchangeableWeightConditions R hR
  exact hD.exists_tendsto_measure_dBL_exchCondLaw_unconditional hpm hG2 hG
    (fun n => Measure.pi fun _ : Fin n => R) hQ hL hlay hmax hW2

/-- **Theorem 3.7.13 for Efron's multinomial weights** (Example 3.7.10, p. 501), through the
conditions (3.7.8) (`efronWeightLaw_conditions`) and the exchangeable bootstrap theorem, with
`c = 1`: the conditional law of the empirical bootstrap process converges to the limit `ν` of
the empirical process. By `exchCondLaw_efronWeightLaw` this is the conditional law
`bootLawLInf` of Efron's bootstrap; the library also proves this by a separate route
(`tendsto_measure_dBL_bootLawLInf`). -/
theorem IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_efron {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInf P (hG2.integrable one_le_two)
        hG (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (exchCondLaw hG
        (efronWeightLaw n) (fun i : Fin n => canonSample i ω)) ν}) atTop (𝓝 0) := by
  obtain ⟨hQ, hL, hlay, hmax, hW2⟩ := efronWeightLaw_conditions
  have h := hD.exists_tendsto_measure_dBL_exchCondLaw_unconditional hpm hG2 hG
    efronWeightLaw hQ hL hlay hmax hW2
  simp only [Real.sqrt_one, one_smul, Measure.map_id'] at h
  exact h

/-- **Non-vacuity for Efron's multinomial weights**: for every law `P` on `ℝ` and the rational
half-line indicators, all hypotheses of
`IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_efron` hold; the limit is the law of the
`P`-Brownian bridge. -/
theorem exists_tendsto_measure_dBL_efron_ratHalfLine (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (exchCondLaw ratHalfLineClass_le_one
        (efronWeightLaw n) (fun i : Fin n => canonSample i ω)) ν}) atTop (𝓝 0) := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have hJ : l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ :=
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  exact (isDonskerL2_of_l2Bracketing hm hJ).exists_tendsto_measure_dBL_exchCondLaw_efron hpm
    (memLp_const 1) ratHalfLineClass_le_one

/-- **Non-vacuity for i.i.d. weights**: for every law `P` on `ℝ`, the rational half-line
indicators and i.i.d. Rademacher weights (`radLaw`, `c² = 1`), all hypotheses of
`IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw_pi` hold; the limit is the law of the
`P`-Brownian bridge. -/
theorem exists_tendsto_measure_dBL_pi_radLaw_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (exchCondLaw ratHalfLineClass_le_one
        (Measure.pi fun _ : Fin n => radLaw) (fun i : Fin n => canonSample i ω)) ν}) atTop
        (𝓝 0) := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have hJ : l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ :=
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  have hL : lorentzNorm radLaw 2 ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (lorentzNorm_le_one ?_)
    filter_upwards [radLaw_abs_eq_one] with x hx
    rw [hx]
  have h := (isDonskerL2_of_l2Bracketing hm hJ).exists_tendsto_measure_dBL_exchCondLaw_pi hpm
    (memLp_const 1) ratHalfLineClass_le_one radLaw hL
  rw [integral_sq_radLaw, integral_radLaw] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one,
    one_smul, Measure.map_id'] at h
  exact h

end Theorem

end EmpiricalProcess
