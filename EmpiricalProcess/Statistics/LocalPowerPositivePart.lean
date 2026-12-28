/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LocalPowerExamples
import EmpiricalProcess.Donsker.LipschitzPointwise
import EmpiricalProcess.Donsker.CharacterizationSufficiency

/-!
# Local asymptotic power of the test based on `Aₙ⁺` (Problem 3.11.5)

van der Vaart and Wellner (2023), §3.11, Problems and Complements 5 (p. 558): for i.i.d.
observations with distribution function `F` on `[0, 1]`, testing `F = F₀` (uniform) against
`F ≥ F₀` with strict inequality somewhere, investigate the local asymptotic power of the tests
based on `Aₙ⁺ = ∫₀¹ (√n(𝔽ₙ − F₀))⁺ dt` and `Bₙ = ∫₀¹ √n(𝔽ₙ − F₀) dt`. The statistic `Bₙ` is
treated in `EmpiricalProcess.Statistics.LocalPowerExamples`; this file treats `Aₙ⁺`.

## Main results

* `posPartStat_localPower_of_differentiableInQuadraticMean`: for alternatives `Pₙ` satisfying
  (3.11.10) at the uniform law with score `h`, `Pₙⁿ(Aₙ⁺ > c) → L_h(c, ∞)` for every `c` outside
  a countable set, where `L_h` is the law of `∫₀¹ (𝔾(t) + ∫₀ᵗ h)⁺ dt` for a uniform Brownian
  bridge `𝔾`; and if `∫₀ᵗ h ≥ 0` on `[0, 1]`, then `L_h(c, ∞) ≥ L_0(c, ∞)` for every `c`: the
  limit law under the alternatives stochastically dominates the null limit `L_0`, so that,
  with the first part, the limit power is at least the asymptotic size for every `c` outside
  the atoms of `L_h` and `L_0`. The book only asks to "investigate the local asymptotic power";
  both the limit and this comparison are the library's readings.
* `posPartIntegral`: the functional `z ↦ ∫₀¹ z(1{· < t})⁺ dt` on `ℓ^∞` of the lower half-line
  indicators, defined through the lower Lebesgue integral; it is `1`-Lipschitz on the whole
  space (`lipschitzWith_posPartIntegral`) and monotone (`posPartIntegral_mono`), and it equals
  `Aₙ⁺` on the sample paths of the empirical process (`posPartIntegral_empProcLInfOf`).
* Non-vacuity `example`s: the alternatives `dPₙ = (1 + g/√n) dx` with
  `g = 2·𝟙_{(−∞, 1/2]} − 1`, for which also `∫₀ᵗ g ≥ 0` on `[0, 1]`.

## Deviations

* The empirical process is indexed by the lower half-line indicators `1{· < t}`, so its paths
  are `√n(𝔽ₙ(t−) − t)`; these differ from `√n(𝔽ₙ(t) − t)` only at the observations, which does
  not change `Aₙ⁺`.
* Convergence of the power is stated off the (countable) set of atoms of `L_h`; whether `L_h`
  has atoms in `(0, ∞)` is not settled here. The limit `L_h` has no closed form.
* The level-`α` critical value is the upper `α`-quantile of `L_0`, the null limit law; the
  results above apply with `c` that value when it is not an atom of `L_h`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

section Functional

/-- The lower half-line indicator `1{· < t}` as an element of `realLowerHalfLineClass`. -/
noncomputable def lowerHalfLine (t : ℝ) : realLowerHalfLineClass :=
  ⟨(Iio t).indicator fun _ => 1, ⟨t, rfl⟩⟩

/-- The functional `z ↦ ∫₀¹ z(1{· < t})⁺ dt` on `ℓ^∞` of the lower half-line indicators,
defined through the lower Lebesgue integral of `t ↦ z(1{· < t})⁺`, so that it makes sense (and
is `1`-Lipschitz, `lipschitzWith_posPartIntegral`) for every bounded `z`, measurable in `t` or
not. -/
noncomputable def posPartIntegral (z : LInf realLowerHalfLineClass) : ℝ :=
  (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (z (lowerHalfLine t))).toReal

/-- A coordinate of an element of `ℓ^∞(T)` is bounded by its norm. -/
theorem abs_apply_le_norm_linf {T : Type*} (z : LInf T) (f : T) : |z f| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero z f

theorem lintegral_ofReal_apply_lowerHalfLine_le (z : LInf realLowerHalfLineClass) :
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (z (lowerHalfLine t)) ≤ ENNReal.ofReal ‖z‖ := by
  calc ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (z (lowerHalfLine t))
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ‖z‖ :=
        lintegral_mono fun t => ENNReal.ofReal_le_ofReal
          ((le_abs_self _).trans (abs_apply_le_norm_linf z _))
    _ = ENNReal.ofReal ‖z‖ := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]

theorem lintegral_ofReal_apply_lowerHalfLine_ne_top (z : LInf realLowerHalfLineClass) :
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (z (lowerHalfLine t)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_ofReal_apply_lowerHalfLine_le z)

/-- `posPartIntegral` is monotone along `[0, 1]`: if `z(1{· < t}) ≤ z'(1{· < t})` for
`t ∈ [0, 1]`, then `∫₀¹ z⁺ ≤ ∫₀¹ z'⁺`. -/
theorem posPartIntegral_mono {z z' : LInf realLowerHalfLineClass}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, z (lowerHalfLine t) ≤ z' (lowerHalfLine t)) :
    posPartIntegral z ≤ posPartIntegral z' := by
  refine ENNReal.toReal_mono (lintegral_ofReal_apply_lowerHalfLine_ne_top z') (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ENNReal.ofReal_le_ofReal (h t ht)

theorem posPartIntegral_le_add (z z' : LInf realLowerHalfLineClass) :
    posPartIntegral z ≤ posPartIntegral z' + dist z z' := by
  have hd : ∀ t, z (lowerHalfLine t) ≤ z' (lowerHalfLine t) + dist z z' := fun t => by
    have h1 := abs_apply_le_norm_linf (z - z') (lowerHalfLine t)
    rw [FunLike.coe_sub, Pi.sub_apply, abs_le] at h1
    rw [dist_eq_norm]
    linarith [h1.2]
  have hle : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (z (lowerHalfLine t)) ≤
      (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (z' (lowerHalfLine t))) +
        ENNReal.ofReal (dist z z') := by
    calc _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, (ENNReal.ofReal (z' (lowerHalfLine t)) +
          ENNReal.ofReal (dist z z')) :=
          lintegral_mono fun t => (ENNReal.ofReal_le_ofReal (hd t)).trans ENNReal.ofReal_add_le
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc,
            sub_zero, ENNReal.ofReal_one, mul_one]
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨lintegral_ofReal_apply_lowerHalfLine_ne_top z',
    ENNReal.ofReal_ne_top⟩) hle
  rwa [ENNReal.toReal_add (lintegral_ofReal_apply_lowerHalfLine_ne_top z') ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal dist_nonneg] at this

/-- `z ↦ ∫₀¹ z(1{· < t})⁺ dt` is `1`-Lipschitz on `ℓ^∞`, hence continuous. -/
theorem lipschitzWith_posPartIntegral : LipschitzWith 1 posPartIntegral :=
  LipschitzWith.of_le_add posPartIntegral_le_add

theorem continuous_posPartIntegral : Continuous posPartIntegral :=
  lipschitzWith_posPartIntegral.continuous

end Functional

section Statistic

/-- The statistic `Aₙ⁺ = ∫₀¹ (√n(𝔽ₙ(t) − t))⁺ dt` of Problem 3.11.5. -/
noncomputable def posPartStat {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, max (Real.sqrt n * (empDistFun y t - t)) 0

theorem empDistFun_eq_sum_indicator {n : ℕ} (y : Fin n → ℝ) :
    empDistFun y = fun t => (n : ℝ)⁻¹ * ∑ i, (Ici (y i)).indicator (fun _ => (1 : ℝ)) t := by
  funext t
  simp only [empDistFun]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  by_cases h : y i ≤ t
  · rw [indicator_of_mem (show y i ∈ Iic t from h), indicator_of_mem (show t ∈ Ici (y i) from h)]
  · rw [indicator_of_notMem (show y i ∉ Iic t from h),
      indicator_of_notMem (show t ∉ Ici (y i) from h)]

theorem measurable_empDistFun {n : ℕ} (y : Fin n → ℝ) : Measurable (empDistFun y) := by
  rw [empDistFun_eq_sum_indicator]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
    measurable_const.indicator (measurableSet_Ici (a := y i)))

/-- Under the uniform law on `[0, 1]`, `P(1{· < t}) = t` for `t ∈ [0, 1]`. -/
theorem integral_lowerHalfLine_unitInterval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ x, (Iio t).indicator (fun _ => (1 : ℝ)) x ∂(volume.restrict (Icc (0 : ℝ) 1)) = t := by
  rw [integral_indicator_const _ measurableSet_Iio, measureReal_restrict_apply measurableSet_Iio]
  have hset : Iio t ∩ Icc (0 : ℝ) 1 = Ico 0 t := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith [ht.2]⟩
  rw [hset, Real.volume_real_Ico_of_le ht.1, smul_eq_mul, mul_one, sub_zero]

/-- For a sample `y`, `posPartIntegral` of the empirical process `𝔾ₙ` (under the uniform law
on `[0, 1]`, indexed by the lower half-line indicators) is `Aₙ⁺(y)`: the process is
`√n(𝔽ₙ(t−) − t)`, which differs from `√n(𝔽ₙ(t) − t)` only at the finitely many `t = yᵢ`. -/
theorem posPartIntegral_empProcLInfOf {hB : IsPointwiseCenteredBounded
    (volume.restrict (Icc (0 : ℝ) 1)) realLowerHalfLineClass} {n : ℕ} (y : Fin n → ℝ) :
    posPartIntegral (empProcLInfOf (volume.restrict (Icc (0 : ℝ) 1)) hB y) = posPartStat y := by
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ range y →
      empProcLInfOf (volume.restrict (Icc (0 : ℝ) 1)) hB y (lowerHalfLine t) =
        Real.sqrt n * (empDistFun y t - t) := by
    intro t ht hty
    rw [empProcLInfOf_apply]
    simp only [empProc, lowerHalfLine, empDistFun]
    rw [integral_lowerHalfLine_unitInterval ht]
    have hi : ∀ i, (Iio t).indicator (fun _ => (1 : ℝ)) (y i) =
        (Iic t).indicator (fun _ => (1 : ℝ)) (y i) := by
      intro i
      have hne : y i ≠ t := fun h => hty ⟨i, h⟩
      by_cases h : y i < t
      · rw [indicator_of_mem (show y i ∈ Iio t from h),
          indicator_of_mem (show y i ∈ Iic t from h.le)]
      · rw [indicator_of_notMem (show y i ∉ Iio t from h),
          indicator_of_notMem (show y i ∉ Iic t from fun h' => h (lt_of_le_of_ne h' hne))]
    simp only [hi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hnn : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
      (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
    have e : (n : ℝ)⁻¹ = (Real.sqrt n * Real.sqrt n)⁻¹ := by rw [← hnn]
    have key : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
      rw [e, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    rw [← key]
    linear_combination (-(Real.sqrt n * t)) * inv_mul_cancel₀ hn0
  have hae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      ENNReal.ofReal (empProcLInfOf (volume.restrict (Icc (0 : ℝ) 1)) hB y (lowerHalfLine t)) =
      ENNReal.ofReal (max (Real.sqrt n * (empDistFun y t - t)) 0) := by
    have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ range y :=
      (finite_range y).countable.ae_notMem volume
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h1] with t ht hty
    rw [hval t ht hty, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  have hm : Measurable fun t => max (Real.sqrt n * (empDistFun y t - t)) 0 :=
    ((measurable_const.mul ((measurable_empDistFun y).sub measurable_id)).max measurable_const)
  rw [posPartIntegral, posPartStat, lintegral_congr_ae hae,
    integral_eq_lintegral_of_nonneg_ae
      (f := fun t => max (Real.sqrt n * (empDistFun y t - t)) 0)
      (Eventually.of_forall fun t => le_max_right _ _) hm.aestronglyMeasurable]

end Statistic

section LocalPower

/-- The lower half-line indicators under the uniform law on `[0, 1]`: measurable, bounded by
`1`, and `P`-Donsker. -/
theorem lowerHalfLine_isDonsker_and_bounded :
    (∀ f ∈ realLowerHalfLineClass, Measurable f) ∧
      (∀ f ∈ realLowerHalfLineClass, MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1))) ∧
      (∀ f ∈ realLowerHalfLineClass, |∫ x, f x ∂(volume.restrict (Icc (0 : ℝ) 1))| ≤ 1) ∧
      IsDonsker (volume.restrict (Icc (0 : ℝ) 1)) realLowerHalfLineClass := by
  set P := volume.restrict (Icc (0 : ℝ) 1) with hP
  have : IsProbabilityMeasure P := ⟨by simp [hP]⟩
  have hFm : ∀ f ∈ realLowerHalfLineClass, Measurable f := by
    rintro _ ⟨t, rfl⟩
    exact measurable_const.indicator measurableSet_Iio
  have hb : ∀ f ∈ realLowerHalfLineClass, ∀ x, ‖f x‖ ≤ 1 := fun f hf x => by
    rw [Real.norm_eq_abs]
    exact realLowerHalfLineClass_le_one f hf x
  have hF2 : ∀ f ∈ realLowerHalfLineClass, MemLp f 2 P := fun f hf =>
    MemLp.of_bound (hFm f hf).aestronglyMeasurable 1 (ae_of_all _ (hb f hf))
  have hM : ∀ f ∈ realLowerHalfLineClass, |∫ x, f x ∂P| ≤ 1 := fun f hf => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ (hb f hf))).trans ?_
    simp
  have hB : IsPointwiseCenteredBounded P realLowerHalfLineClass := fun x => by
    refine ⟨2, ?_⟩
    rintro _ ⟨f, rfl⟩
    have h1 := realLowerHalfLineClass_le_one f.1 f.2 x
    have h2 := hM f.1 f.2
    calc |(f : ℝ → ℝ) x - ∫ z, (f : ℝ → ℝ) z ∂P| ≤ |(f : ℝ → ℝ) x| + |∫ z, (f : ℝ → ℝ) z ∂P| :=
          abs_sub _ _
      _ ≤ 2 := by linarith
  exact ⟨hFm, hF2, hM, (isDonsker_iff_isDonskerL2_and_pointwiseCenteredBounded hFm hF2 hM).2
    ⟨isDonskerL2_realLowerHalfLineClass P, hB⟩⟩

/-- **Problem 3.11.5, the statistic `Aₙ⁺`** (p. 558): let `X₁, …, Xₙ` be i.i.d. from
alternatives `Pₙ` satisfying (3.11.10) at the uniform law `F₀` on `[0, 1]` with a measurable
score `h`, and let `Aₙ⁺ = ∫₀¹ (√n(𝔽ₙ(t) − t))⁺ dt` (`posPartStat`). Let `ν` be the limit law of
the empirical process `𝔾ₙ` under the null hypothesis, indexed by the lower half-line
indicators `1{· < t}` (the law of a uniform Brownian bridge `𝔾`), and
`cv(1{· < t}) = ∫ 1{x < t} h(x) dF₀(x) = ∫₀ᵗ h` (the drift of Theorem 3.11.12). Then, with
`Φ(z) = ∫₀¹ z(1{· < t})⁺ dt` (`posPartIntegral`):

* the local power converges, `Pₙⁿ(Aₙ⁺ > c) → L_h(c, ∞)` with `L_h` the law of
  `Φ(𝔾 + cv) = ∫₀¹ (𝔾(t) + ∫₀ᵗ h)⁺ dt`, for every `c` outside a countable set (the atoms of
  `L_h`);
* if `∫₀ᵗ h ≥ 0` for every `t ∈ [0, 1]` (the alternatives `F ≥ F₀` of the problem, to first
  order), then `L_h(c, ∞) ≥ L_0(c, ∞)` for every `c`, where `L_0` is the null limit law of
  `Aₙ⁺`: the limit law under the alternatives stochastically dominates the null limit; with the
  first part, the limit power is at least the asymptotic size for every `c` outside the atoms
  of `L_h` and `L_0`.

The problem only asks to "investigate the local asymptotic power"; both the limit and the
comparison are the library's readings.

The limit `L_h` has no closed form. The functional `Φ` is defined through a lower Lebesgue
integral so that it is `1`-Lipschitz on all of `ℓ^∞` (`lipschitzWith_posPartIntegral`); on
the sample paths of `𝔾ₙ` it is `Aₙ⁺` (`posPartIntegral_empProcLInfOf`). The proof applies the
continuous mapping theorem to the limit under the alternatives given by Theorem 3.11.12
(`weakConv_empProc_of_differentiableInQuadraticMean`). -/
theorem posPartStat_localPower_of_differentiableInQuadraticMean {Pn : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (Pn n)] {h : ℝ → ℝ} (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean (volume.restrict (Icc (0 : ℝ) 1)) Pn h) :
    ∃ (hB : IsPointwiseCenteredBounded (volume.restrict (Icc (0 : ℝ) 1)) realLowerHalfLineClass)
      (ν : Measure (LInf realLowerHalfLineClass)), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1))
        (fun _ y => empProcLInfOf (volume.restrict (Icc (0 : ℝ) 1)) hB y) atTop ν ∧
      ∃ cv : LInf realLowerHalfLineClass,
        (∀ f : realLowerHalfLineClass,
          cv f = ∫ x, (f : ℝ → ℝ) x * h x ∂(volume.restrict (Icc (0 : ℝ) 1))) ∧
        (∃ E : Set ℝ, E.Countable ∧ ∀ c ∉ E,
          Tendsto (fun n => (Measure.pi fun _ : Fin n => Pn n) {y | c < posPartStat y}) atTop
            (𝓝 (((ν.map (· + cv)).map posPartIntegral) (Ioi c)))) ∧
        ((∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ cv (lowerHalfLine t)) → ∀ c : ℝ,
          (ν.map posPartIntegral) (Ioi c) ≤ ((ν.map (· + cv)).map posPartIntegral) (Ioi c)) := by
  set P := volume.restrict (Icc (0 : ℝ) 1) with hP
  have : IsProbabilityMeasure P := ⟨by simp [hP]⟩
  obtain ⟨hFm, hF2, hM, hD⟩ := lowerHalfLine_isDonsker_and_bounded
  obtain ⟨hB, ν, hν, -, hnull, cv, hcv, -, halt⟩ :=
    weakConv_empProc_of_differentiableInQuadraticMean hhm hdqm hD hFm hF2 hM
  have hpi : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun _ y => empProcLInfOf P hB y) atTop ν :=
    (weakConv_canonLaw_seqTake_iff P (X := fun _ y => empProcLInfOf P hB y)).1 hnull
  have hadd : Continuous fun z : LInf realLowerHalfLineClass => z + cv :=
    continuous_id.add continuous_const
  have hΦm : Measurable posPartIntegral := continuous_posPartIntegral.measurable
  refine ⟨hB, ν, hν, hpi, cv, hcv, ?_, fun hcv0 c => ?_⟩
  · set Lh := (ν.map (· + cv)).map posPartIntegral with hLh
    have hLhp : IsProbabilityMeasure Lh := by
      rw [hLh]
      infer_instance
    refine ⟨{t | 0 < Lh {a | id a = t}}, Measure.countable_meas_level_set_pos measurable_id,
      fun c hc => ?_⟩
    have hc0 : Lh {c} = 0 := by
      simp only [mem_ofPred_eq, not_lt, nonpos_iff_eq_zero, id] at hc
      simpa using hc
    have hT := halt.map continuous_posPartIntegral
    have hlim := tendsto_measure_lt_of_weakConv_of_tendsto_crit (C := fun _ _ => c) hT
      (fun ε hε => by simp [not_lt.2 hε.le]) hc0
    refine hlim.congr fun n => ?_
    congr 1
    ext y
    simp only [mem_ofPred_eq]
    rw [posPartIntegral_empProcLInfOf]
  · rw [Measure.map_apply hΦm measurableSet_Ioi, Measure.map_apply hΦm measurableSet_Ioi,
      Measure.map_apply hadd.measurable (hΦm measurableSet_Ioi)]
    refine measure_mono fun z hz => ?_
    simp only [mem_preimage, mem_Ioi] at hz ⊢
    refine hz.trans_le (posPartIntegral_mono fun t ht => ?_)
    rw [FunLike.coe_add, Pi.add_apply]
    linarith [hcv0 t ht]

/-- Non-vacuity of `posPartStat_localPower_of_differentiableInQuadraticMean`: the
alternatives `dPₙ = (1 + g/√n) dx` on `[0, 1]` with `g = 2·𝟙_{(−∞, 1/2]} − 1` satisfy its
hypotheses. -/
example : ∃ E : Set ℝ, E.Countable ∧ ∃ L : Measure ℝ, ∀ c ∉ E,
    Tendsto (fun n => (Measure.pi fun _ : Fin n =>
      linPath (volume.restrict (Icc (0 : ℝ) 1))
        (fun x => 2 * (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) x - 1) n)
      {y | c < posPartStat y}) atTop (𝓝 (L (Ioi c))) := by
  set P := volume.restrict (Icc (0 : ℝ) 1) with hPdef
  have : IsProbabilityMeasure P := ⟨by simp [hPdef]⟩
  set g : ℝ → ℝ := fun x => 2 * (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) x - 1
  have hgm : Measurable g :=
    (measurable_const.mul (measurable_const.indicator measurableSet_Iic)).sub measurable_const
  have hg1 : ∀ x, |g x| ≤ 1 := fun x => by
    by_cases hx : x ∈ Iic (1 / 2 : ℝ)
    · simp only [g]; rw [indicator_of_mem hx]; norm_num
    · simp only [g]; rw [indicator_of_notMem hx]; norm_num
  have hg0 : ∫ x, g x ∂P = 0 := by
    have hI : P (Iic (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
      have hset : Iic (1 / 2 : ℝ) ∩ Icc 0 1 = Icc 0 (1 / 2) := by
        ext t
        simp only [mem_inter_iff, mem_Iic, mem_Icc]
        constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
      rw [hPdef, Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc]
      norm_num
    simp only [g]
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic |>.const_mul 2)
      (integrable_const 1), integral_const_mul, integral_indicator_const _ measurableSet_Iic,
      measureReal_def, hI, ENNReal.toReal_ofReal (by norm_num), integral_const]
    simp
  have := isProbabilityMeasure_linPath hgm hg1 hg0
  obtain ⟨-, ν, -, -, cv, -, ⟨E, hE, hlim⟩, -⟩ :=
    posPartStat_localPower_of_differentiableInQuadraticMean hgm
      (differentiableInQuadraticMean_linPath hgm hg1)
  exact ⟨E, hE, _, hlim⟩

/-- The premise of the unbiasedness part of
`posPartStat_localPower_of_differentiableInQuadraticMean` holds for the score
`g = 2·𝟙_{(−∞, 1/2]} − 1` of the preceding example: `∫₀ᵗ g = 2 min(t, 1/2) − t ≥ 0` on
`[0, 1]`. -/
example : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ∫ x, (Iio t).indicator (fun _ => (1 : ℝ)) x *
    (2 * (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) x - 1)
      ∂(volume.restrict (Icc (0 : ℝ) 1)) := by
  intro t ht
  have e : ∀ x : ℝ, (Iio t).indicator (fun _ => (1 : ℝ)) x *
      (2 * (Iic (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) x - 1) =
      2 * (Iio t ∩ Iic (1 / 2)).indicator (fun _ => (1 : ℝ)) x -
        (Iio t).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    simp only [indicator_apply, mem_inter_iff, mem_Iio, mem_Iic]
    split_ifs <;> first | (exfalso; tauto) | norm_num
  simp_rw [e]
  have hm : MeasurableSet (Iio t ∩ Iic (1 / 2 : ℝ)) := measurableSet_Iio.inter measurableSet_Iic
  rw [integral_sub (((integrable_const (1 : ℝ)).indicator hm).const_mul 2)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iio), integral_const_mul,
    integral_indicator_const _ hm, integral_lowerHalfLine_unitInterval ht, smul_eq_mul,
    mul_one, measureReal_restrict_apply hm]
  set m := min t (1 / 2 : ℝ) with hmdef
  have hm0 : 0 ≤ m := le_min ht.1 (by norm_num)
  have hsub : Ico 0 m ⊆ Iio t ∩ Iic (1 / 2 : ℝ) ∩ Icc 0 1 := by
    intro x hx
    refine ⟨⟨lt_of_lt_of_le hx.2 (min_le_left _ _), (lt_of_lt_of_le hx.2 (min_le_right _ _)).le⟩,
      hx.1, ?_⟩
    linarith [hx.2, min_le_right t (1 / 2 : ℝ)]
  have hfin : volume (Iio t ∩ Iic (1 / 2 : ℝ) ∩ Icc 0 1) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne
  have h1 := measureReal_mono hsub hfin
  rw [Real.volume_real_Ico_of_le hm0, sub_zero] at h1
  rcases le_total t (1 / 2) with h | h
  · rw [hmdef, min_eq_left h] at h1
    linarith [ht.1]
  · rw [hmdef, min_eq_right h] at h1
    linarith [ht.2]

end LocalPower

end EmpiricalProcess
