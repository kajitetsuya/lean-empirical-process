/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformDonskerCenteredBracketing
import EmpiricalProcess.Bracketing.Euclidean
import EmpiricalProcess.Statistics.UniformDonskerBracketing

/-!
# A changing-law class with divergent envelope moments

A nonvacuity model for corrected Theorem 2.8.10 (van der Vaart and Wellner
(2023), p. 265). Data are pairs (X,W), with X fair on one and three and W a
row-dependent deterministic shift. The common original class has a jump at
index zero, whereas its centered covariance is s*t for every shift. The
population limit law uses W=0, separately from the first row.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

/-- Fair two-point data law with deterministic second coordinate, used for
the changing-law example of corrected Theorem 2.8.10 (van der Vaart and
Wellner (2023), p. 265). -/
noncomputable def shiftedPairLaw (a : ℝ) : Measure (ℝ × ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1, a) + Measure.dirac (3, a))

/-- Probability structure of the shifted two-point model for Theorem 2.8.10
(van der Vaart and Wellner (2023), p. 265). -/
instance isProbabilityMeasure_shiftedPairLaw (a : ℝ) :
    IsProbabilityMeasure (shiftedPairLaw a) :=
  ⟨by
    rw [shiftedPairLaw, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ,
      smul_eq_mul, one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

private theorem integral_shiftedPairLaw (a : ℝ) (g : ℝ × ℝ → ℝ) :
    (∫ x, g x ∂shiftedPairLaw a) = (g (1, a) + g (3, a)) / 2 := by
  rw [shiftedPairLaw, integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private theorem memLp_shiftedPairLaw (a : ℝ) (g : ℝ × ℝ → ℝ) :
    MemLp g 2 (shiftedPairLaw a) := by
  exact ((memLp_dirac (by simp)).add_measure (memLp_dirac (by simp))).smul_measure
    (by norm_num)

private theorem variance_shiftedPairLaw (a : ℝ) {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Var[g; shiftedPairLaw a] = ((g (1, a) - g (3, a)) / 2) ^ 2 := by
  rw [variance_eq_integral hg.aemeasurable]
  simp only [integral_shiftedPairLaw]
  ring

/-- The common index interval for the changing-law nonvacuity example of
Theorem 2.8.10 (van der Vaart and Wellner (2023), p. 265). -/
abbrev shiftedPairIndex := Icc (0 : ℝ) 1

/-- The original, uncentered class: t*h(X) plus W at every nonzero index,
where h is the bounded clamp minus two. This is the discontinuous-mean
model for corrected Theorem 2.8.10 (van der Vaart and Wellner (2023), p. 265). -/
noncomputable def shiftedPairFunction (t : shiftedPairIndex) (x : ℝ × ℝ) : ℝ :=
  (t : ℝ) * (clampZeroFour x.1 - 2) + if (t : ℝ) = 0 then 0 else x.2

/-- The original envelope in the changing-law Theorem 2.8.10 example
(van der Vaart and Wellner (2023), p. 265). Its moments need not be bounded. -/
noncomputable def shiftedPairEnvelope (x : ℝ × ℝ) : ℝ := 2 + |x.2|

/-- Member measurability in the discontinuous-mean Theorem 2.8.10 model
(van der Vaart and Wellner (2023), p. 265). -/
theorem measurable_shiftedPairFunction (t : shiftedPairIndex) :
    Measurable (shiftedPairFunction t) := by
  unfold shiftedPairFunction clampZeroFour
  split_ifs <;> fun_prop

/-- Global envelope domination in the Theorem 2.8.10 model
(van der Vaart and Wellner (2023), p. 265). -/
theorem abs_shiftedPairFunction_le (t : shiftedPairIndex) (x : ℝ × ℝ) :
    |shiftedPairFunction t x| ≤ shiftedPairEnvelope x := by
  have hc0 : 0 ≤ clampZeroFour x.1 := le_max_left _ _
  have hc4 : clampZeroFour x.1 ≤ 4 := max_le (by norm_num) (min_le_right _ _)
  have hc : |clampZeroFour x.1 - 2| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hmul : |(t : ℝ) * (clampZeroFour x.1 - 2)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg ht0]
    exact (mul_le_mul_of_nonneg_left hc ht0).trans (by linarith)
  by_cases ht : (t : ℝ) = 0
  · have he : shiftedPairFunction t x = 0 := by
      unfold shiftedPairFunction
      rw [ht]
      norm_num
    rw [he]
    change |(0 : ℝ)| ≤ 2 + |x.2|
    rw [abs_zero]
    exact add_nonneg (by norm_num) (abs_nonneg _)
  · simp only [shiftedPairFunction, ht, ite_false]
    exact (abs_add_le _ _).trans (add_le_add hmul le_rfl)

/-- The original mean is a at every positive index and zero at index zero,
in the changing-law Theorem 2.8.10 model (van der Vaart and Wellner (2023),
p. 265). -/
theorem integral_shiftedPairFunction (a : ℝ) (t : shiftedPairIndex) :
    (∫ x, shiftedPairFunction t x ∂shiftedPairLaw a) =
      if (t : ℝ) = 0 then 0 else a := by
  rw [integral_shiftedPairLaw]
  norm_num [shiftedPairFunction, clampZeroFour]
  split_ifs <;> ring

/-- Every row and the separate population limit have the SAME nonzero
covariance s*t. This verifies (C) in the corrected Theorem 2.8.10 model
(van der Vaart and Wellner (2023), p. 265), even when means diverge. -/
theorem covariance_shiftedPairFunction (a : ℝ) (s t : shiftedPairIndex) :
    cov[shiftedPairFunction s, shiftedPairFunction t; shiftedPairLaw a] =
      (s : ℝ) * t := by
  rw [covariance]
  simp only [integral_shiftedPairLaw]
  norm_num [shiftedPairFunction, clampZeroFour]
  split_ifs <;> ring

/-- The intrinsic increment standard deviation equals the original interval
distance for EVERY row of the Theorem 2.8.10 model (van der Vaart and
Wellner (2023), p. 265). No mean equicontinuity is used. -/
theorem sqrt_variance_shiftedPairFunction (a : ℝ) (s t : shiftedPairIndex) :
    Real.sqrt Var[shiftedPairFunction s - shiftedPairFunction t; shiftedPairLaw a] =
      dist s t := by
  rw [variance_shiftedPairLaw a ((measurable_shiftedPairFunction s).sub
    (measurable_shiftedPairFunction t))]
  have he : ((shiftedPairFunction s - shiftedPairFunction t) (1, a) -
      (shiftedPairFunction s - shiftedPairFunction t) (3, a)) / 2 =
      -((s : ℝ) - t) := by
    norm_num [Pi.sub_apply, shiftedPairFunction, clampZeroFour]
    ring
  rw [he, Real.sqrt_sq_eq_abs, abs_neg]
  rfl

/-- The envelope mean is 2+|a| in the Theorem 2.8.10 example
(van der Vaart and Wellner (2023), p. 265). -/
theorem integral_shiftedPairEnvelope (a : ℝ) :
    (∫ x, shiftedPairEnvelope x ∂shiftedPairLaw a) = 2 + |a| := by
  rw [integral_shiftedPairLaw]
  simp only [shiftedPairEnvelope]
  ring

/-- The envelope second moment is (2+|a|)² in the Theorem 2.8.10 example
(van der Vaart and Wellner (2023), p. 265). -/
theorem integral_sq_shiftedPairEnvelope (a : ℝ) :
    (∫ x, shiftedPairEnvelope x ^ 2 ∂shiftedPairLaw a) = (2 + |a|) ^ 2 := by
  rw [integral_shiftedPairLaw]
  simp only [shiftedPairEnvelope]
  ring

/-- The deterministic shift grows at the fourth-root rate in the stronger
Theorem 2.8.10 nonvacuity model (van der Vaart and Wellner (2023), p. 265). -/
noncomputable def growingPairShift (n : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt ((n : ℝ) + 1))

/-- The fourth-root row shift diverges, giving divergent first and second
envelope moments in the Theorem 2.8.10 model (van der Vaart and Wellner
(2023), p. 265). -/
theorem growingPairShift_tendsto : Tendsto growingPairShift atTop atTop := by
  exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))

private theorem growingPairShift_div_sqrt :
    Tendsto (fun n : ℕ => growingPairShift n / Real.sqrt n) atTop (𝓝 0) := by
  have hu := (tendsto_inv_atTop_zero.comp growingPairShift_tendsto).const_mul 2
  simp only [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun n => div_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
    have ha : 0 < growingPairShift n := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity))
    have ha2 : growingPairShift n ^ 2 = Real.sqrt ((n : ℝ) + 1) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have hsq : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt n := by
      have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 := Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)
      have h2 := Real.sq_sqrt hn0.le
      nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1), Real.sqrt_nonneg (n : ℝ)]
    change growingPairShift n / Real.sqrt n ≤ 2 / growingPairShift n
    apply (div_le_div_iff₀ hs ha).2
    nlinarith

/-- Proper envelope Lindeberg holds despite divergent moments, for the
fourth-root-shift model of Theorem 2.8.10 (van der Vaart and Wellner (2023),
p. 265). In fact every positive-threshold tail is eventually exactly zero. -/
theorem lindeberg_shiftedPairEnvelope : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
    ∫ x, {y : ℝ | η * Real.sqrt n < y}.indicator (fun y => y ^ 2)
      (shiftedPairEnvelope x) ∂shiftedPairLaw (growingPairShift n)) atTop (𝓝 0) := by
  intro η hη
  have hs : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hEnv := (hs.const_mul 2).add growingPairShift_div_sqrt
  simp only [mul_zero, add_zero] at hEnv
  have he : Tendsto (fun n : ℕ => (2 + growingPairShift n) / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [add_div, div_eq_mul_inv, add_mul] using hEnv
  apply tendsto_const_nhds.congr'
  filter_upwards [he.eventually (gt_mem_nhds hη), eventually_gt_atTop 0] with n hn hn0
  have hnR : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have ht : 2 + growingPairShift n < η * Real.sqrt n := (div_lt_iff₀ hnR).1 hn
  rw [integral_shiftedPairLaw]
  have ha : 0 ≤ growingPairShift n := Real.sqrt_nonneg _
  simp [shiftedPairEnvelope, abs_of_nonneg ha, Set.indicator, not_lt_of_ge ht.le]

private theorem shiftedPairIndex_net {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : Finset shiftedPairIndex, (S.card : ℝ) ≤ 4 / ε ∧
      ∀ t, ∃ s ∈ S, dist t s ≤ ε := by
  classical
  let A : Set (Fin 1 → ℝ) := {v | v 0 ∈ Icc (0 : ℝ) 1}
  let e : A → shiftedPairIndex := fun v => ⟨v.1 0, v.2⟩
  let v : shiftedPairIndex → A := fun t => ⟨fun _ => (t : ℝ), t.2⟩
  have hA : ∀ x ∈ A, ∀ i, |x i| ≤ (1 : ℝ) := by
    intro x hx i
    change x 0 ∈ Icc (0 : ℝ) 1 at hx
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact abs_le.2 ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨R, hRc, hR⟩ := exists_net_of_subset_box_le (d := 1) (A := A)
    (by norm_num : (0 : ℝ) ≤ 1) hA hε hε1
  refine ⟨R.image e, ?_, fun t => ?_⟩
  · norm_num at hRc
    exact (Nat.cast_le.2 Finset.card_image_le).trans hRc
  · obtain ⟨r, hr, hvr⟩ := hR (v t)
    refine ⟨e r, Finset.mem_image_of_mem e hr, ?_⟩
    exact (dist_pi_le_iff hε.le).1 hvr 0

private theorem shiftedPair_bracket_count (a : ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ N : ℕ, (N : ℝ) ≤ 33 / η ∧
      l2BracketingNumber (shiftedPairLaw a) (ENNReal.ofReal η)
        (range shiftedPairFunction) ≤ N := by
  classical
  let ε : ℝ := η / 8
  have hε : 0 < ε := by positivity
  obtain ⟨S, hSc, hS⟩ := shiftedPairIndex_net hε (by dsimp [ε]; linarith)
  let b : shiftedPairIndex → ((ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) := fun s =>
    ((fun x => x.2 + (s : ℝ) * (clampZeroFour x.1 - 2) - 2 * ε),
      (fun x => x.2 + (s : ℝ) * (clampZeroFour x.1 - 2) + 2 * ε))
  let z : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) := (fun _ => 0, fun _ => 0)
  let B := insert z (S.image b)
  let e := B.equivFin
  have hBc : (B.card : ℝ) ≤ 33 / η := by
    have hImage : (S.image b).card ≤ S.card := Finset.card_image_le
    have h1 : B.card ≤ 1 + S.card := (Finset.card_insert_le _ _).trans
      (by simpa only [add_comm] using Nat.add_le_add_right hImage 1)
    have h1R : (B.card : ℝ) ≤ 1 + S.card := by exact_mod_cast h1
    have hE : 4 / ε = 32 / η := by dsimp [ε]; ring
    have hOne : (1 : ℝ) ≤ 1 / η := (one_le_div hη).2 hη1
    rw [hE] at hSc
    calc (B.card : ℝ) ≤ 1 + S.card := h1R
      _ ≤ 1 / η + 32 / η := add_le_add hOne hSc
      _ = 33 / η := by ring
  refine ⟨B.card, hBc, iInf₂_le_of_le B.card ⟨(fun i => (e.symm i).1), ?_⟩ le_rfl⟩
  constructor
  · intro i
    dsimp only
    have hi : (e.symm i).1 ∈ B := (e.symm i).2
    rcases Finset.mem_insert.1 hi with hz | hb
    · rw [hz]
      refine ⟨⟨measurable_const, measurable_const, memLp_const _, memLp_const _⟩,
        le_rfl, ?_⟩
      simpa [z, l2BracketSize] using ENNReal.ofReal_pos.2 hη
    · obtain ⟨s, _hs, he⟩ := Finset.mem_image.1 hb
      rw [← he]
      have hm : Measurable (fun x : ℝ × ℝ => x.2 + (s : ℝ) *
          (clampZeroFour x.1 - 2)) := measurable_snd.add
        (((measurable_const.max (measurable_fst.min measurable_const)).sub_const 2).const_mul _)
      refine ⟨⟨hm.sub_const _, hm.add_const _, memLp_shiftedPairLaw a _,
        memLp_shiftedPairLaw a _⟩, (fun x => by dsimp [b]; linarith), ?_⟩
      change eLpNorm ((b s).2 - (b s).1) 2 (shiftedPairLaw a) < ENNReal.ofReal η
      have hw : (b s).2 - (b s).1 = fun _ => 4 * ε := by
        funext x
        simp only [b, Pi.sub_apply]
        ring
      rw [hw, eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _),
        measure_univ, ENNReal.one_rpow, mul_one,
        Real.eNorm_eq_ofReal (by positivity)]
      apply (ENNReal.ofReal_lt_ofReal_iff hη).2
      dsimp [ε]
      linarith
  · rintro _ ⟨t, rfl⟩
    by_cases ht : (t : ℝ) = 0
    · have hz : z ∈ B := Finset.mem_insert_self _ _
      refine ⟨e ⟨z, hz⟩, ?_, ?_⟩
      all_goals
        intro x
        simp only [Equiv.symm_apply_apply]
        simp [z, shiftedPairFunction, ht]
    · obtain ⟨s, hs, hts⟩ := hS t
      have hbs : b s ∈ B := Finset.mem_insert_of_mem (Finset.mem_image_of_mem b hs)
      refine ⟨e ⟨b s, hbs⟩, ?_, ?_⟩
      all_goals
        intro x
        have hc0 : 0 ≤ clampZeroFour x.1 := le_max_left _ _
        have hc4 : clampZeroFour x.1 ≤ 4 := max_le (by norm_num) (min_le_right _ _)
        have hc : |clampZeroFour x.1 - 2| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
        have hts' : |(t : ℝ) - s| ≤ ε := hts
        have hd : |((t : ℝ) - s) * (clampZeroFour x.1 - 2)| ≤ 2 * ε := by
          rw [abs_mul]
          exact (mul_le_mul hts' hc (abs_nonneg _) hε.le).trans_eq (mul_comm _ _)
        have hlow := (abs_le.1 hd).1
        have hupp := (abs_le.1 hd).2
        simp only [Equiv.symm_apply_apply, shiftedPairFunction, ht, ite_false, b]
        nlinarith

private theorem shiftedPair_entropy_bound (a : ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    entropyIntegrand (l2BracketingNumber (shiftedPairLaw a) (ENNReal.ofReal η)
      (range shiftedPairFunction)) ≤
        1 + ENNReal.ofReal (Real.sqrt 33) * ENNReal.ofReal (η ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨N, hNc, hN⟩ := shiftedPair_bracket_count a hη hη1
  refine (entropyIntegrand_mono hN).trans ?_
  simp only [entropyIntegrand, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
  have hlog : Real.log (N : ℝ) ≤ 33 / η := by
    rcases Nat.eq_zero_or_pos N with rfl | hn
    · simp only [Nat.cast_zero, Real.log_zero]
      positivity
    · exact ((Real.log_le_sub_one_of_pos (by exact_mod_cast hn)).trans
        (by linarith : (N : ℝ) - 1 ≤ N)).trans hNc
  have hrpow : η ^ (-(1 / 2 : ℝ)) = (Real.sqrt η)⁻¹ := by
    rw [Real.rpow_neg hη.le, ← Real.sqrt_eq_rpow]
  rw [hrpow, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_add zero_le_one (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.sqrt 33 * (Real.sqrt η)⁻¹ = Real.sqrt (33 / η) := by
    rw [Real.sqrt_div' _ hη.le, div_eq_mul_inv]
  rw [he]
  calc Real.sqrt (1 + Real.log (N : ℝ)) ≤ Real.sqrt (1 + 33 / η) :=
        Real.sqrt_le_sqrt (by linarith)
    _ ≤ Real.sqrt 1 + Real.sqrt (33 / η) :=
        sqrt_add_le_add_sqrt zero_le_one (by positivity)
    _ = 1 + Real.sqrt (33 / η) := by rw [Real.sqrt_one]

/-- The original discontinuous-mean class satisfies uniform shrinking
bracketing entropy over ALL shifts, including divergent fourth-root rows.
This discharges the entropy hypothesis of corrected Theorem 2.8.10
(van der Vaart and Wellner (2023), p. 265); brackets retain the common W
shift on the positive branch and separate the singleton zero function. -/
theorem tendsto_l2BracketingIntegral_shiftedPair (δ : ℕ → ℝ≥0)
    (hδ0 : Tendsto δ atTop (𝓝 0)) (a : ℕ → ℝ) :
    Tendsto (fun n => l2BracketingIntegral (shiftedPairLaw (a n)) (δ n)
      (range shiftedPairFunction)) atTop (𝓝 0) := by
  have hInt : (∫⁻ η in Ioc (0 : ℝ) 1, ⨆ a : ℝ,
      entropyIntegrand (l2BracketingNumber (shiftedPairLaw a) (ENNReal.ofReal η)
        (range shiftedPairFunction))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc fun η hη =>
      iSup_le fun a => shiftedPair_entropy_bound a hη.1 hη.2)
    rw [lintegral_add_left measurable_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ioc_rpow_neg_half zero_le_one]
    simp only [setLIntegral_const, Real.volume_Ioc, sub_zero, Real.sqrt_one, mul_one,
      ENNReal.ofReal_one]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  refine tendsto_zero_of_forall_eventually_le_ofReal fun ε hε => ?_
  obtain ⟨r, hr, hJr⟩ := exists_l2BracketingIntegral_le_of_lintegral_iSup
    (P := shiftedPairLaw) zero_lt_one hInt hε
  have hδ := (NNReal.tendsto_coe.2 hδ0).eventually (gt_mem_nhds hr)
  filter_upwards [hδ] with n hn
  exact (bracketingIntegral_mono_radius _ hn.le).trans (hJr (a n))

/-- The envelope means diverge in the proper-Lindeberg Theorem 2.8.10
model (van der Vaart and Wellner (2023), p. 265). Thus even a uniform first
moment bound would exclude this instance. -/
theorem integral_shiftedPairEnvelope_tendsto :
    Tendsto (fun n => ∫ x, shiftedPairEnvelope x ∂shiftedPairLaw (growingPairShift n))
      atTop atTop := by
  have h := tendsto_atTop_add_const_left _ 2 growingPairShift_tendsto
  apply h.congr
  intro n
  rw [integral_shiftedPairEnvelope,
    abs_of_nonneg (show 0 ≤ growingPairShift n from Real.sqrt_nonneg _)]

/-- The envelope second moments diverge in the Theorem 2.8.10 model
(van der Vaart and Wellner (2023), p. 265), so P_nF²=O(1) does not hold. -/
theorem integral_sq_shiftedPairEnvelope_tendsto :
    Tendsto (fun n => ∫ x, shiftedPairEnvelope x ^ 2 ∂shiftedPairLaw (growingPairShift n))
      atTop atTop := by
  have h := tendsto_atTop_add_const_left _ 2 growingPairShift_tendsto
  have h2 := (tendsto_pow_atTop two_ne_zero).comp h
  apply h2.congr
  intro n
  rw [integral_sq_shiftedPairEnvelope,
    abs_of_nonneg (show 0 ≤ growingPairShift n from Real.sqrt_nonneg _)]
  rfl

/-- Mean equicontinuity (M) fails in the Theorem 2.8.10 model
(van der Vaart and Wellner (2023), p. 265): the positive-index mean jumps
by the diverging row shift at zero, at arbitrarily small index distances. -/
theorem not_mean_equicontinuous_shiftedPair :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∀ s t : shiftedPairIndex, dist s t < δ →
        |∫ x, shiftedPairFunction s x ∂shiftedPairLaw (growingPairShift n) -
          ∫ x, shiftedPairFunction t x ∂shiftedPairLaw (growingPairShift n)| ≤ ε) := by
  intro hM
  obtain ⟨δ, hδ, hn⟩ := hM (1 / 2) (by norm_num)
  let t : shiftedPairIndex := ⟨min (δ / 2) 1,
    ⟨le_of_lt (lt_min (by positivity) zero_lt_one), min_le_right _ _⟩⟩
  let z : shiftedPairIndex := ⟨0, by norm_num⟩
  have ht : (0 : ℝ) < t := lt_min (by positivity) zero_lt_one
  have htz : dist t z < δ := by
    change |(t : ℝ) - 0| < δ
    rw [sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨n, hrow, hlarge⟩ := (hn.and (growingPairShift_tendsto.eventually
    (eventually_gt_atTop 1))).exists
  have hb := hrow t z htz
  rw [integral_shiftedPairFunction, integral_shiftedPairFunction] at hb
  simp only [ne_of_gt ht, ite_false, z, ite_true, sub_zero] at hb
  have ha : 0 ≤ growingPairShift n := Real.sqrt_nonneg _
  rw [abs_of_nonneg ha] at hb
  linarith

end EmpiricalProcess
