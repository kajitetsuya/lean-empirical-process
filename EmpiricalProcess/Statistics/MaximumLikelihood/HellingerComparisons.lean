/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MaximumLikelihood.HellingerGeometry
import EmpiricalProcess.Statistics.MaximumLikelihood.KLComparator

/-!
# Likelihood-ratio classes controlled by Hellinger distance and tails

Adapted from Tetsuya Kaji's lean-hellinger (1889f9a), Apache 2.0. The scalar
arguments come from KLScalar, KLDensityScalar, BernsteinScalar and Sharp.Bernstein.
The integrated comparisons use TailIntegration, KLBounds and BernsteinBounds.
The family statements extend Kaji (2026), Theorems 1 and 2(i), PDF pp. 5 and 8,
to the fixed cutoffs discussed on PDF p. 7. The upper bound uses the improved
quadratic coefficient. All divergences retain their extended values.
-/

namespace EmpiricalProcess.MaximumLikelihood
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

section Definitions
variable {α : Type*} {mα : MeasurableSpace α}

private noncomputable def kl (μ ν : Measure α) : ℝ≥0∞ := InformationTheory.klDiv μ ν

private noncomputable def tailEvent (μ ν : Measure α) (c : ℝ) : Set α :=
  {x | Real.log c < llr μ ν x}

private theorem measurableSet_tailEvent (μ ν : Measure α) (c : ℝ) :
    MeasurableSet (tailEvent μ ν c) :=
  measurableSet_lt measurable_const (measurable_llr μ ν)

private noncomputable def logBernsteinKernel (δ l : ℝ) : ℝ :=
  2 * (Real.exp (|δ * l|) - 1 - |δ * l|)

private theorem logBernsteinKernel_nonneg (δ l : ℝ) : 0 ≤ logBernsteinKernel δ l := by
  have h := Real.add_one_le_exp (|δ * l|)
  dsimp [logBernsteinKernel]
  linarith

/-- Extended squared Bernstein functional at scale δ (Kaji 2026, Theorem 1, PDF p. 5).
It is infinite without forward absolute continuity. -/
noncomputable def bernsteinSq (μ ν : Measure α) (δ : ℝ) : ℝ≥0∞ := by
  classical
  exact if μ ≪ ν then
    ∫⁻ x, ENNReal.ofReal (logBernsteinKernel δ (llr μ ν x)) ∂μ
  else ∞

/-- Power tail on the strict likelihood-ratio event of Kaji (2026), Theorem 1,
PDF p. 5, at the fixed cutoff c > 1 discussed on PDF p. 7. -/
noncomputable def tailPower (μ ν : Measure α) (c δ : ℝ) : ℝ≥0∞ := by
  classical
  exact if μ ≪ ν then
    ∫⁻ x in {z | Real.log c < llr μ ν z}, ENNReal.ofReal (Real.exp (δ * llr μ ν x)) ∂μ
  else ∞

/-- Log tail moment of Kaji (2026), Theorem 2(i), PDF p. 8, with threshold c.
For positive k the intended domain is c > 1. -/
noncomputable def tailLogMoment (μ ν : Measure α) (c k : ℝ) : ℝ≥0∞ := by
  classical
  exact if μ ≪ ν then
    ∫⁻ x in {z | Real.log c < llr μ ν z}, ENNReal.ofReal ((llr μ ν x) ^ k) ∂μ
  else ∞

private theorem bernsteinSq_of_ac {μ ν : Measure α} (h : μ ≪ ν) (δ : ℝ) :
    bernsteinSq μ ν δ = ∫⁻ x, ENNReal.ofReal (logBernsteinKernel δ (llr μ ν x)) ∂μ := by
  simp [bernsteinSq, h]

private theorem tailPower_of_ac {μ ν : Measure α} (h : μ ≪ ν) (c δ : ℝ) :
    tailPower μ ν c δ =
      ∫⁻ x in tailEvent μ ν c, ENNReal.ofReal (Real.exp (δ * llr μ ν x)) ∂μ := by
  simp [tailPower, tailEvent, h]

private theorem tailLogMoment_of_ac {μ ν : Measure α} (h : μ ≪ ν) (c k : ℝ) :
    tailLogMoment μ ν c k =
      ∫⁻ x in tailEvent μ ν c, ENNReal.ofReal ((llr μ ν x) ^ k) ∂μ := by
  simp [tailLogMoment, tailEvent, h]

@[simp] private theorem bernsteinSq_of_not_ac {μ ν : Measure α} (h : ¬ μ ≪ ν) (δ : ℝ) :
    bernsteinSq μ ν δ = ∞ := by simp [bernsteinSq, h]

@[simp] private theorem tailPower_of_not_ac {μ ν : Measure α} (h : ¬ μ ≪ ν) (c δ : ℝ) :
    tailPower μ ν c δ = ∞ := by simp [tailPower, h]

@[simp] private theorem tailLogMoment_of_not_ac {μ ν : Measure α} (h : ¬ μ ≪ ν) (c k : ℝ) :
    tailLogMoment μ ν c k = ∞ := by simp [tailLogMoment, h]

end Definitions

section Density
variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

private theorem hellingerSq_eq_lintegral_of_ac [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) :
    hellingerSq μ ν =
      ∫⁻ x, ENNReal.ofReal ((Real.sqrt ((μ.rnDeriv ν x).toReal) - 1) ^ 2) ∂ν := by
  rw [hellingerSq_reference hμν Measure.AbsolutelyContinuous.rfl]
  apply lintegral_congr_ae
  filter_upwards [ν.rnDeriv_self] with x hx
  simp [hx]

end Density

section Tails
variable {α : Type*} {mα : MeasurableSpace α}
variable {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem lintegral_ofReal_eq_lintegral_density (h : μ ≪ ν) {f : α → ℝ}
    (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) =
      ∫⁻ x, ENNReal.ofReal ((μ.rnDeriv ν x).toReal * f x) ∂ν := by
  calc
    _ = ∫⁻ x, μ.rnDeriv ν x * ENNReal.ofReal (f x) ∂ν :=
      (lintegral_rnDeriv_mul h hf.ennreal_ofReal.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]

private theorem setLIntegral_ofReal_eq_lintegral_density (h : μ ≪ ν) {f : α → ℝ}
    (hf : Measurable f) {s : Set α} (hs : MeasurableSet s) :
    (∫⁻ x in s, ENNReal.ofReal (f x) ∂μ) =
      ∫⁻ x, s.indicator (fun y ↦ ENNReal.ofReal ((μ.rnDeriv ν y).toReal * f y)) x ∂ν := by
  classical
  calc
    _ = ∫⁻ x in s, μ.rnDeriv ν x * ENNReal.ofReal (f x) ∂ν :=
      (setLIntegral_rnDeriv_mul h hf.ennreal_ofReal.aemeasurable hs).symm
    _ = ∫⁻ x in s, ENNReal.ofReal ((μ.rnDeriv ν x).toReal * f x) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top μ ν)] with x hx
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
    _ = _ := (lintegral_indicator hs
      (fun x ↦ ENNReal.ofReal ((μ.rnDeriv ν x).toReal * f x))).symm

private theorem tailLogMoment_eq_lintegral_density (h : μ ≪ ν) (c k : ℝ) :
    tailLogMoment μ ν c k =
      ∫⁻ x, if Real.log c < llr μ ν x then
        ENNReal.ofReal ((μ.rnDeriv ν x).toReal * (llr μ ν x) ^ k) else 0 ∂ν := by
  rw [tailLogMoment_of_ac h]
  simpa only [Set.indicator_apply, tailEvent, Set.mem_ofPred_eq, Pi.mul_apply] using
    (setLIntegral_ofReal_eq_lintegral_density h ((measurable_llr μ ν).pow_const k)
      (measurableSet_tailEvent μ ν c))

private theorem tailPower_eq_lintegral_density (h : μ ≪ ν) (c δ : ℝ) :
    tailPower μ ν c δ =
      ∫⁻ x, if Real.log c < llr μ ν x then
        ENNReal.ofReal ((μ.rnDeriv ν x).toReal * Real.exp (δ * llr μ ν x)) else 0 ∂ν := by
  rw [tailPower_of_ac h]
  simpa only [Set.indicator_apply, tailEvent, Set.mem_ofPred_eq, Pi.mul_apply] using
    (setLIntegral_ofReal_eq_lintegral_density h
      (measurable_const.mul (measurable_llr μ ν)).exp (measurableSet_tailEvent μ ν c))

private theorem bernsteinSq_eq_lintegral_density (h : μ ≪ ν) (δ : ℝ) :
    bernsteinSq μ ν δ =
      ∫⁻ x, ENNReal.ofReal
        ((μ.rnDeriv ν x).toReal * logBernsteinKernel δ (llr μ ν x)) ∂ν := by
  rw [bernsteinSq_of_ac h]
  apply lintegral_ofReal_eq_lintegral_density h
  unfold logBernsteinKernel
  fun_prop

end Tails

/-! ## Scalar comparisons -/

private noncomputable def klUpperCoeff (c : ℝ) : ℝ := 1 + Real.sqrt c

private noncomputable def klTailLowerCoeff (c : ℝ) : ℝ := min (1 / 3) ((1 - 1 / c) / 2)

private theorem klUpperCoeff_pos (c : ℝ) : 0 < klUpperCoeff c := by
  unfold klUpperCoeff
  linarith [Real.sqrt_nonneg c]

private theorem one_le_klUpperCoeff (c : ℝ) : 1 ≤ klUpperCoeff c := by
  unfold klUpperCoeff
  linarith [Real.sqrt_nonneg c]

private theorem klTailLowerCoeff_pos {c : ℝ} (hc : 1 < c) : 0 < klTailLowerCoeff c := by
  unfold klTailLowerCoeff
  apply lt_min (by norm_num)
  apply div_pos
  · have hi : 1 / c < (1 : ℝ) := by
      simpa using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hc
    exact sub_pos.mpr hi
  · norm_num

private theorem hasDerivAt_neg_log_sub_ratio {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ -Real.log y - 2 * (1 - y) / (1 + y))
      (-((1 - x) ^ 2) / (x * (1 + x) ^ 2)) x := by
  have hden : 1 + x ≠ 0 := ne_of_gt (by linarith)
  have hd := (Real.hasDerivAt_log hx.ne').neg.sub
    ((((hasDerivAt_id x).const_sub 1).const_mul 2).div
      ((hasDerivAt_id x).const_add 1) hden)
  change HasDerivAt (fun y : ℝ ↦ -Real.log y - 2 * (1 - y) / (1 + y))
    (-x⁻¹ - (2 * (-1) * (1 + x) - 2 * (1 - x) * 1) / (1 + x) ^ 2) x at hd
  convert hd using 1
  field_simp [hx.ne', hden]
  ring

private theorem two_mul_one_sub_div_le_neg_log {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    2 * (1 - x) / (1 + x) ≤ -Real.log x := by
  let q : ℝ → ℝ := fun y ↦ -Real.log y - 2 * (1 - y) / (1 + y)
  have hd (y : ℝ) (hy : y ∈ Set.Icc x 1) :
      HasDerivAt q (-((1 - y) ^ 2) / (y * (1 + y) ^ 2)) y :=
    hasDerivAt_neg_log_sub_ratio (lt_of_lt_of_le hx hy.1)
  have hanti : AntitoneOn q (Set.Icc x 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x 1)
      (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hd y (interior_subset hy)).hasDerivWithinAt)
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hx (interior_subset hy).1
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (mul_nonneg hy0.le (sq_nonneg _))
  have hq := hanti (show x ∈ Set.Icc x 1 from ⟨le_rfl, hx1⟩)
    (show (1 : ℝ) ∈ Set.Icc x 1 from ⟨hx1, le_rfl⟩) hx1
  have hzero : 0 ≤ q x := by simpa [q] using hq
  dsimp [q] at hzero
  linarith

private theorem klTailLowerCoeff_mul_neg_log_le_reverseKL {c x : ℝ}
    (hc : 1 < c) (hx : 0 < x) (hxc : x < 1 / c) :
    klTailLowerCoeff c * (-Real.log x) ≤ x - 1 - Real.log x := by
  have hc0 : 0 < c := lt_trans (by norm_num) hc
  have hinv : 1 / c < (1 : ℝ) := (div_lt_one hc0).mpr hc
  have hx1 : x ≤ 1 := (hxc.trans hinv).le
  have hL : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.le hx1)
  have hlog := two_mul_one_sub_div_le_neg_log hx hx1
  have hcross : 2 * (1 - x) ≤ (-Real.log x) * (1 + x) :=
    (div_le_iff₀ (show 0 < 1 + x by linarith)).mp hlog
  have hphi : ((1 - x) / 2) * (-Real.log x) ≤ x - 1 - Real.log x := by
    nlinarith
  have hcoeff : klTailLowerCoeff c ≤ (1 - x) / 2 := by
    unfold klTailLowerCoeff
    exact (min_le_right _ _).trans (by linarith)
  exact (mul_le_mul_of_nonneg_right hcoeff hL).trans hphi

private theorem hasDerivAt_klUpper_gap (a : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt
      (fun v : ℝ ↦ (1 + a) * (v - 1) ^ 2 - (v ^ 2 - 1 - 2 * Real.log v))
      (2 * (a * u - 1) * (u - 1) / u) u := by
  have hd : HasDerivAt
      (fun v : ℝ ↦ (1 + a) * (v - 1) ^ 2 - (v ^ 2 - 1 - 2 * Real.log v))
      ((1 + a) * (2 * (u - 1) ^ 1 * 1) - (2 * u ^ 1 - 2 * u⁻¹)) u :=
    ((((hasDerivAt_id u).sub_const 1).pow 2).const_mul (1 + a)).sub
      (((hasDerivAt_pow 2 u).sub_const 1).sub ((Real.hasDerivAt_log hu.ne').const_mul 2))
  convert hd using 1
  field_simp [hu.ne']
  ring

private theorem reverseKL_sq_le_mul_sq_sub_one {a u : ℝ}
    (ha : 1 ≤ a) (hu : 0 < u) (hau : 1 ≤ a * u) :
    u ^ 2 - 1 - 2 * Real.log u ≤ (1 + a) * (u - 1) ^ 2 := by
  let D : ℝ → ℝ := fun v ↦
    (1 + a) * (v - 1) ^ 2 - (v ^ 2 - 1 - 2 * Real.log v)
  have hd (v : ℝ) (hv : 0 < v) :
      HasDerivAt D (2 * (a * v - 1) * (v - 1) / v) v :=
    hasDerivAt_klUpper_gap a hv
  have hD1 : D 1 = 0 := by simp [D]
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  have hmin : 0 ≤ D u := by
    rcases le_total u 1 with hu1 | h1u
    · have hanti : AntitoneOn D (Set.Icc u 1) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u 1)
          (fun v hv ↦ (hd v (lt_of_lt_of_le hu hv.1)).continuousAt.continuousWithinAt)
          (fun v hv ↦ (hd v (lt_of_lt_of_le hu (interior_subset hv).1)).hasDerivWithinAt)
        intro v hv
        have hvI := interior_subset hv
        have hv0 : 0 < v := lt_of_lt_of_le hu hvI.1
        have hav : 0 ≤ a * v - 1 := by
          have hmul := mul_le_mul_of_nonneg_left hvI.1 ha0
          linarith
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (by norm_num) hav) (sub_nonpos.mpr hvI.2)) hv0.le
      have h := hanti (show u ∈ Set.Icc u 1 from ⟨le_rfl, hu1⟩)
        (show (1 : ℝ) ∈ Set.Icc u 1 from ⟨hu1, le_rfl⟩) hu1
      simpa only [hD1] using h
    · have hmono : MonotoneOn D (Set.Icc 1 u) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 u)
          (fun v hv ↦ (hd v (lt_of_lt_of_le (by norm_num) hv.1)).continuousAt.continuousWithinAt)
          (fun v hv ↦ (hd v (lt_of_lt_of_le (by norm_num) (interior_subset hv).1)).hasDerivWithinAt)
        intro v hv
        have hvI := interior_subset hv
        have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hvI.1
        have hav : 0 ≤ a * v - 1 := by
          have hmul := mul_le_mul_of_nonneg_left hvI.1 ha0
          nlinarith
        exact div_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) hav) (sub_nonneg.mpr hvI.1)) hv0.le
      have h := hmono (show (1 : ℝ) ∈ Set.Icc 1 u from ⟨le_rfl, h1u⟩)
        (show u ∈ Set.Icc 1 u from ⟨h1u, le_rfl⟩) h1u
      simpa only [hD1] using h
  dsimp [D] at hmin
  linarith

private theorem reverseKL_le_klUpperCoeff {c x : ℝ} (hc : 1 < c) (hxc : 1 / c ≤ x) :
    x - 1 - Real.log x ≤ klUpperCoeff c * (Real.sqrt x - 1) ^ 2 := by
  have hc0 : 0 < c := lt_trans (by norm_num) hc
  have hx0 : 0 < x := lt_of_lt_of_le (one_div_pos.mpr hc0) hxc
  have ha : 1 ≤ Real.sqrt c := by
    nlinarith [Real.sq_sqrt hc0.le, Real.sqrt_nonneg c]
  have hcx : 1 ≤ c * x := by
    have h := (div_le_iff₀ hc0).mp hxc
    nlinarith
  have hsquare : (Real.sqrt c * Real.sqrt x) ^ 2 = c * x := by
    rw [mul_pow, Real.sq_sqrt hc0.le, Real.sq_sqrt hx0.le]
  have hau : 1 ≤ Real.sqrt c * Real.sqrt x := by
    have hnonneg := mul_nonneg (Real.sqrt_nonneg c) (Real.sqrt_nonneg x)
    nlinarith
  have h := reverseKL_sq_le_mul_sq_sub_one ha (Real.sqrt_pos.mpr hx0) hau
  rw [Real.sq_sqrt hx0.le, Real.log_sqrt hx0.le] at h
  unfold klUpperCoeff
  nlinarith

private theorem sqrt_sub_sqrt_sq_homogeneous {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    t * (Real.sqrt a - Real.sqrt b) ^ 2 =
      (Real.sqrt (a * t) - Real.sqrt (b * t)) ^ 2 := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb, ← sub_mul, mul_pow, Real.sq_sqrt ht]
  exact mul_comm _ _

private noncomputable def logTailDensityKernel (c x : ℝ) : ℝ :=
  if Real.log c < Real.log x then x * Real.log x else 0

private theorem logTailDensityKernel_nonneg {c x : ℝ} (hc : 1 < c) (hx : 0 ≤ x) :
    0 ≤ logTailDensityKernel c x := by
  unfold logTailDensityKernel
  split_ifs with ht
  · exact mul_nonneg hx ((Real.log_pos hc).trans ht).le
  · exact le_rfl

private theorem klFun_eq_mul_reverseKL {x : ℝ} (hx : 0 < x) :
    InformationTheory.klFun x = x * (x⁻¹ - 1 - Real.log x⁻¹) := by
  unfold InformationTheory.klFun
  rw [Real.log_inv]
  field_simp [hx.ne']
  ring

private theorem mul_inverse_hellinger_kernel {x : ℝ} (hx : 0 < x) :
    x * (Real.sqrt x⁻¹ - 1) ^ 2 = (Real.sqrt x - 1) ^ 2 := by
  have h := sqrt_sub_sqrt_sq_homogeneous (inv_nonneg.mpr hx.le)
    (by norm_num : (0 : ℝ) ≤ 1) hx.le
  simp only [inv_mul_cancel₀ hx.ne', one_mul, Real.sqrt_one] at h
  calc
    x * (Real.sqrt x⁻¹ - 1) ^ 2 = (1 - Real.sqrt x) ^ 2 := h
    _ = (Real.sqrt x - 1) ^ 2 := by ring

private theorem klFun_le_klUpperCoeff_mul_hellinger {c x : ℝ}
    (hc : 1 < c) (hx : 0 < x) (hxc : x ≤ c) :
    InformationTheory.klFun x ≤ klUpperCoeff c * (Real.sqrt x - 1) ^ 2 := by
  have hinv : 1 / c ≤ x⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hx hxc
  have h := reverseKL_le_klUpperCoeff hc hinv
  calc
    InformationTheory.klFun x = x * (x⁻¹ - 1 - Real.log x⁻¹) := klFun_eq_mul_reverseKL hx
    _ ≤ x * (klUpperCoeff c * (Real.sqrt x⁻¹ - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left h hx.le
    _ = klUpperCoeff c * (x * (Real.sqrt x⁻¹ - 1) ^ 2) := by ring
    _ = klUpperCoeff c * (Real.sqrt x - 1) ^ 2 := by rw [mul_inverse_hellinger_kernel hx]

private theorem klFun_le_hellinger_add_logTail {c x : ℝ} (hc : 1 < c) (hx : 0 ≤ x) :
    InformationTheory.klFun x ≤
      klUpperCoeff c * (Real.sqrt x - 1) ^ 2 + logTailDensityKernel c x := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simpa [InformationTheory.klFun, logTailDensityKernel] using one_le_klUpperCoeff c
  · by_cases ht : Real.log c < Real.log x
    · have hcx : c < x := (Real.log_lt_log_iff (by linarith : 0 < c) hx).mp ht
      have hnonneg := mul_nonneg (klUpperCoeff_pos c).le (sq_nonneg (Real.sqrt x - 1))
      simp only [logTailDensityKernel, ite_eq_left ht]
      unfold InformationTheory.klFun
      linarith
    · have hxc : x ≤ c := (Real.log_le_log_iff hx (by linarith : 0 < c)).mp (not_lt.mp ht)
      simpa only [logTailDensityKernel, ite_eq_right ht, add_zero] using
        klFun_le_klUpperCoeff_mul_hellinger hc hx hxc

private theorem klTailLowerCoeff_mul_logTail_le_klFun {c x : ℝ}
    (hc : 1 < c) (hx : 0 ≤ x) :
    klTailLowerCoeff c * logTailDensityKernel c x ≤ InformationTheory.klFun x := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [logTailDensityKernel, InformationTheory.klFun]
  · by_cases ht : Real.log c < Real.log x
    · have hc0 : 0 < c := by linarith
      have hcx : c < x := (Real.log_lt_log_iff hc0 hx).mp ht
      have hinv : x⁻¹ < 1 / c := by
        simpa only [one_div] using one_div_lt_one_div_of_lt hc0 hcx
      have h := klTailLowerCoeff_mul_neg_log_le_reverseKL hc (inv_pos.mpr hx) hinv
      calc
        klTailLowerCoeff c * logTailDensityKernel c x =
            x * (klTailLowerCoeff c * (-Real.log x⁻¹)) := by
          simp only [logTailDensityKernel, ite_eq_left ht, Real.log_inv, neg_neg]
          ring
        _ ≤ x * (x⁻¹ - 1 - Real.log x⁻¹) := mul_le_mul_of_nonneg_left h hx.le
        _ = InformationTheory.klFun x := (klFun_eq_mul_reverseKL hx).symm
    · simpa only [logTailDensityKernel, ite_eq_right ht, mul_zero] using
        InformationTheory.klFun_nonneg hx.le

section KL
variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem tailLogMoment_one_eq_densityKernel (h : μ ≪ ν) (c : ℝ) :
    tailLogMoment μ ν c 1 =
      ∫⁻ x, ENNReal.ofReal (logTailDensityKernel c ((μ.rnDeriv ν x).toReal)) ∂ν := by
  rw [tailLogMoment_eq_lintegral_density h]
  apply lintegral_congr
  intro x
  by_cases ht : Real.log c < Real.log ((μ.rnDeriv ν x).toReal)
  · simp [logTailDensityKernel, llr, ht]
  · simp [logTailDensityKernel, llr, ht]

private theorem klTailLowerCoeff_mul_tailLogMoment_le_kl {c : ℝ} (hc : 1 < c) :
    ENNReal.ofReal (klTailLowerCoeff c) * tailLogMoment μ ν c 1 ≤ kl μ ν := by
  by_cases h : μ ≪ ν
  · rw [tailLogMoment_one_eq_densityKernel h]
    unfold kl
    rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac h]
    calc
      ENNReal.ofReal (klTailLowerCoeff c) *
          (∫⁻ x, ENNReal.ofReal (logTailDensityKernel c ((μ.rnDeriv ν x).toReal)) ∂ν)
          = ∫⁻ x, ENNReal.ofReal (klTailLowerCoeff c) *
              ENNReal.ofReal (logTailDensityKernel c ((μ.rnDeriv ν x).toReal)) ∂ν :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun ((μ.rnDeriv ν x).toReal)) ∂ν := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [← ENNReal.ofReal_mul (klTailLowerCoeff_pos hc).le]
        exact ENNReal.ofReal_le_ofReal
          (klTailLowerCoeff_mul_logTail_le_klFun hc ENNReal.toReal_nonneg)
  · simp [kl, InformationTheory.klDiv_of_not_ac h]

private theorem kl_le_hellinger_add_tailLogMoment {c : ℝ} (hc : 1 < c) :
    kl μ ν ≤ ENNReal.ofReal (klUpperCoeff c) * hellingerSq μ ν +
      tailLogMoment μ ν c 1 := by
  by_cases h : μ ≪ ν
  · unfold kl
    rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac h]
    have hg : Measurable (fun x ↦ ENNReal.ofReal
        ((Real.sqrt ((μ.rnDeriv ν x).toReal) - 1) ^ 2)) := by fun_prop
    calc
      (∫⁻ x, ENNReal.ofReal (InformationTheory.klFun ((μ.rnDeriv ν x).toReal)) ∂ν)
          ≤ ∫⁻ x, ENNReal.ofReal (klUpperCoeff c) *
              ENNReal.ofReal ((Real.sqrt ((μ.rnDeriv ν x).toReal) - 1) ^ 2) +
              ENNReal.ofReal (logTailDensityKernel c ((μ.rnDeriv ν x).toReal)) ∂ν := by
        apply lintegral_mono
        intro x
        have hp := ENNReal.ofReal_le_ofReal
          (klFun_le_hellinger_add_logTail hc (x := (μ.rnDeriv ν x).toReal)
            ENNReal.toReal_nonneg)
        rwa [ENNReal.ofReal_add
          (mul_nonneg (klUpperCoeff_pos c).le (sq_nonneg _))
          (logTailDensityKernel_nonneg hc ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (klUpperCoeff_pos c).le] at hp
      _ = ENNReal.ofReal (klUpperCoeff c) *
            (∫⁻ x, ENNReal.ofReal ((Real.sqrt ((μ.rnDeriv ν x).toReal) - 1) ^ 2) ∂ν) +
            (∫⁻ x, ENNReal.ofReal (logTailDensityKernel c ((μ.rnDeriv ν x).toReal)) ∂ν) := by
        calc
          _ = (∫⁻ x, ENNReal.ofReal (klUpperCoeff c) *
                ENNReal.ofReal ((Real.sqrt ((μ.rnDeriv ν x).toReal) - 1) ^ 2) ∂ν) +
                (∫⁻ x, ENNReal.ofReal
                  (logTailDensityKernel c ((μ.rnDeriv ν x).toReal)) ∂ν) := by
            simpa only [Pi.mul_apply] using
              (lintegral_add_left (measurable_const.mul hg)
                (fun x ↦ ENNReal.ofReal (logTailDensityKernel c ((μ.rnDeriv ν x).toReal))))
          _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (klUpperCoeff c) * hellingerSq μ ν + tailLogMoment μ ν c 1 := by
        rw [← hellingerSq_eq_lintegral_of_ac h, ← tailLogMoment_one_eq_densityKernel h]
  · simp [kl, InformationTheory.klDiv_of_not_ac h, tailLogMoment_of_not_ac h]

end KL

/-! ## Bernstein comparisons -/

private noncomputable def expSymmKernel (t : ℝ) : ℝ := Real.exp t + Real.exp (-t) - 2

private noncomputable def powerTailDensityKernel (c δ x : ℝ) : ℝ :=
  if Real.log c < Real.log x then x * Real.exp (δ * Real.log x) else 0

@[simp] private theorem expSymmKernel_abs (t : ℝ) : expSymmKernel |t| = expSymmKernel t := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht)]
    unfold expSymmKernel
    rw [neg_neg]
    ring

private theorem logBernsteinKernel_le_two_mul_expSymmKernel (δ t : ℝ) :
    logBernsteinKernel δ t ≤ 2 * expSymmKernel (δ * t) := by
  have h := Real.add_one_le_exp (-|δ * t|)
  rw [← expSymmKernel_abs (δ * t)]
  unfold expSymmKernel logBernsteinKernel
  linarith

private theorem mul_expSymmKernel_log {x : ℝ} (hx : 0 < x) :
    x * expSymmKernel (Real.log x) = (x - 1) ^ 2 := by
  unfold expSymmKernel
  rw [Real.exp_neg, Real.exp_log hx]
  field_simp [hx.ne']
  ring

private theorem sq_sub_one_eq_sqrt_factor {x : ℝ} (hx : 0 ≤ x) :
    (x - 1) ^ 2 = (Real.sqrt x - 1) ^ 2 * (Real.sqrt x + 1) ^ 2 := by
  rw [← mul_pow]
  congr 1
  nlinarith [Real.sq_sqrt hx]

private theorem logBernsteinKernel_le_two_mul_exp {δ t : ℝ} (ht : 0 ≤ δ * t) :
    logBernsteinKernel δ t ≤ 2 * Real.exp (δ * t) := by
  unfold logBernsteinKernel
  rw [abs_of_nonneg ht]
  linarith

private noncomputable def bernsteinLowerSharpCoeff (c δ : ℝ) : ℝ :=
  2 * (1 - c ^ (-δ) * (1 + δ * Real.log c))

private noncomputable def bernsteinUpperSqCoeff (c δ : ℝ) : ℝ := 2 * δ ^ 2 * (1 + Real.sqrt c) ^ 2

private theorem one_add_le_exp_sub_mul {u₀ u : ℝ} (hu₀ : 0 ≤ u₀) (hu : u₀ ≤ u) :
    1 + u ≤ Real.exp (u - u₀) * (1 + u₀) := by
  have he := Real.add_one_le_exp (u - u₀)
  nlinarith [mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + u₀),
    mul_nonneg hu₀ (sub_nonneg.mpr hu)]

private theorem rpow_neg_eq_exp {c δ : ℝ} (hc : 0 < c) :
    c ^ (-δ) = Real.exp (-(δ * Real.log c)) := by
  rw [Real.rpow_def_of_pos hc]
  congr 1
  ring

private theorem bernsteinLowerSharpCoeff_pos {c δ : ℝ} (hc : 1 < c) (hδ : 0 < δ) :
    0 < bernsteinLowerSharpCoeff c δ := by
  have hc0 : 0 < c := lt_trans (by norm_num) hc
  have hu : 0 < δ * Real.log c := mul_pos hδ (Real.log_pos hc)
  have hlt := Real.add_one_lt_exp hu.ne'
  have hE : Real.exp (-(δ * Real.log c)) * Real.exp (δ * Real.log c) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hEpos := Real.exp_pos (-(δ * Real.log c))
  unfold bernsteinLowerSharpCoeff
  rw [rpow_neg_eq_exp hc0]
  nlinarith [mul_lt_mul_of_pos_left hlt hEpos]

private theorem bernsteinLowerSharpCoeff_mul_exp_le_logBernsteinKernel {c δ t : ℝ}
    (hc : 1 < c) (hδ : 0 < δ) (ht : Real.log c < t) :
    bernsteinLowerSharpCoeff c δ * Real.exp (δ * t) ≤ logBernsteinKernel δ t := by
  have hc0 : 0 < c := lt_trans (by norm_num) hc
  have hlog : 0 < Real.log c := Real.log_pos hc
  set u₀ := δ * Real.log c with hu₀def
  set u := δ * t with hudef
  have hu₀ : 0 ≤ u₀ := (mul_pos hδ hlog).le
  have hu₀u : u₀ ≤ u := by
    rw [hu₀def, hudef]; exact mul_le_mul_of_nonneg_left ht.le hδ.le
  have hu : 0 ≤ u := hu₀.trans hu₀u
  have hmono := one_add_le_exp_sub_mul hu₀ hu₀u
  have hsplit : Real.exp (u - u₀) = Real.exp u * Real.exp (-u₀) := by
    rw [← Real.exp_add]; ring_nf
  unfold bernsteinLowerSharpCoeff logBernsteinKernel
  rw [rpow_neg_eq_exp hc0, ← hu₀def, ← hudef, abs_of_nonneg hu]
  rw [hsplit] at hmono
  nlinarith

private theorem bernstein_density_lower_sharp {c δ x : ℝ} (hc : 1 < c) (hδ : 0 < δ) (hx : 0 ≤ x) :
    bernsteinLowerSharpCoeff c δ * powerTailDensityKernel c δ x ≤
      x * logBernsteinKernel δ (Real.log x) := by
  by_cases htail : Real.log c < Real.log x
  · rw [powerTailDensityKernel, ite_eq_left htail]
    calc
      _ = x * (bernsteinLowerSharpCoeff c δ * Real.exp (δ * Real.log x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (bernsteinLowerSharpCoeff_mul_exp_le_logBernsteinKernel hc hδ htail) hx
  · rw [powerTailDensityKernel, ite_eq_right htail, mul_zero]
    exact mul_nonneg hx (logBernsteinKernel_nonneg _ _)

private theorem sinh_mul_le_mul_sinh {δ u : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu : 0 ≤ u) :
    Real.sinh (δ * u) ≤ δ * Real.sinh u := by
  let F : ℝ → ℝ := fun v ↦ δ * Real.sinh v - Real.sinh (δ * v)
  have hF : ∀ v, HasDerivAt F (δ * Real.cosh v - Real.cosh (δ * v) * δ) v := by
    intro v
    have h1 := (Real.hasDerivAt_sinh v).const_mul δ
    have h2 := (Real.hasDerivAt_sinh (δ * v)).comp v ((hasDerivAt_id v).const_mul δ)
    simp only [mul_one] at h2
    exact h1.sub h2
  have hmono : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 fun v ↦ (hF v).continuousAt).continuousOn
    · exact fun v _ ↦ (hF v).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Ici] at hv
      have hv0 : 0 < v := hv
      rw [(hF v).deriv]
      have hcosh : Real.cosh (δ * v) ≤ Real.cosh v := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hδ hv0.le), abs_of_pos hv0]
        nlinarith
      nlinarith
  have h := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  simp only [F, mul_zero, Real.sinh_zero, sub_zero] at h
  linarith

private theorem expSymmKernel_two_mul (s : ℝ) : expSymmKernel (2 * s) = 4 * Real.sinh s ^ 2 := by
  have h1 : expSymmKernel (2 * s) = 2 * Real.cosh (2 * s) - 2 := by
    unfold expSymmKernel; rw [Real.cosh_eq]; ring
  rw [h1, Real.cosh_two_mul, Real.cosh_sq]
  ring

private theorem expSymmKernel_mul_le_sq_mul {δ t : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    expSymmKernel (δ * t) ≤ δ ^ 2 * expSymmKernel t := by
  set s := |t| / 2 with hs
  have hs0 : 0 ≤ s := div_nonneg (abs_nonneg _) (by norm_num)
  have ht : expSymmKernel t = 4 * Real.sinh s ^ 2 := by
    rw [← expSymmKernel_abs t, ← expSymmKernel_two_mul]; congr 1; rw [hs]; ring
  have hδt : expSymmKernel (δ * t) = 4 * Real.sinh (δ * s) ^ 2 := by
    rw [← expSymmKernel_abs (δ * t), ← expSymmKernel_two_mul]
    congr 1; rw [hs, abs_mul, abs_of_nonneg hδ]; ring
  have h0 : 0 ≤ Real.sinh (δ * s) := Real.sinh_nonneg_iff.2 (mul_nonneg hδ hs0)
  have hle := pow_le_pow_left₀ h0 (sinh_mul_le_mul_sinh hδ hδ1 hs0) 2
  rw [ht, hδt]
  nlinarith

private theorem bernstein_density_regular_upper_sq {c δ x : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hx : 0 < x) (hxc : x ≤ c) :
    x * logBernsteinKernel δ (Real.log x) ≤
      bernsteinUpperSqCoeff c δ * (Real.sqrt x - 1) ^ 2 := by
  have hsand := logBernsteinKernel_le_two_mul_expSymmKernel δ (Real.log x)
  have hscale := expSymmKernel_mul_le_sq_mul (t := Real.log x) hδ hδ1
  have hb : logBernsteinKernel δ (Real.log x) ≤ 2 * δ ^ 2 * expSymmKernel (Real.log x) := by
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hxc
  have hsquare : (Real.sqrt x + 1) ^ 2 ≤ (Real.sqrt c + 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg x]) (by linarith) 2
  calc
    _ ≤ x * (2 * δ ^ 2 * expSymmKernel (Real.log x)) := mul_le_mul_of_nonneg_left hb hx.le
    _ = (2 * δ ^ 2 * (Real.sqrt x - 1) ^ 2) * (Real.sqrt x + 1) ^ 2 := by
      calc
        _ = 2 * δ ^ 2 * (x * expSymmKernel (Real.log x)) := by ring
        _ = _ := by rw [mul_expSymmKernel_log hx, sq_sub_one_eq_sqrt_factor hx.le]; ring
    _ ≤ (2 * δ ^ 2 * (Real.sqrt x - 1) ^ 2) * (Real.sqrt c + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hsquare
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
    _ = _ := by unfold bernsteinUpperSqCoeff; ring

private theorem bernsteinUpperSqCoeff_nonneg (c δ : ℝ) : 0 ≤ bernsteinUpperSqCoeff c δ := by
  unfold bernsteinUpperSqCoeff; positivity

private theorem bernstein_density_upper_sq {c δ x : ℝ} (hc : 1 < c) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hx : 0 ≤ x) :
    x * logBernsteinKernel δ (Real.log x) ≤
      bernsteinUpperSqCoeff c δ * (Real.sqrt x - 1) ^ 2 +
        2 * powerTailDensityKernel c δ x := by
  by_cases hx0 : x = 0
  · subst x
    simpa [powerTailDensityKernel] using bernsteinUpperSqCoeff_nonneg c δ
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    by_cases htail : Real.log c < Real.log x
    · have harg : 0 ≤ δ * Real.log x :=
        mul_nonneg hδ.le ((Real.log_pos hc).trans htail).le
      have hb := mul_le_mul_of_nonneg_left (logBernsteinKernel_le_two_mul_exp harg) hx
      have hregular : 0 ≤ bernsteinUpperSqCoeff c δ * (Real.sqrt x - 1) ^ 2 :=
        mul_nonneg (bernsteinUpperSqCoeff_nonneg c δ) (sq_nonneg _)
      rw [powerTailDensityKernel, ite_eq_left htail]
      calc
        _ ≤ 2 * (x * Real.exp (δ * Real.log x)) := by nlinarith
        _ ≤ _ := le_add_of_nonneg_left hregular
    · have hc0 : 0 < c := lt_trans (by norm_num) hc
      have hxc : x ≤ c := (Real.log_le_log_iff hxpos hc0).mp (le_of_not_gt htail)
      simpa only [powerTailDensityKernel, ite_eq_right htail, mul_zero, add_zero] using
        bernstein_density_regular_upper_sq hδ.le hδ1 hxpos hxc

section Bernstein
variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem powerTailDensityKernel_nonneg {c δ x : ℝ} (hx : 0 ≤ x) :
    0 ≤ powerTailDensityKernel c δ x := by
  unfold powerTailDensityKernel
  split_ifs
  · exact mul_nonneg hx (Real.exp_pos _).le
  · exact le_rfl

private theorem tailPower_eq_lintegral_densityKernel (h : μ ≪ ν) (c δ : ℝ) :
    tailPower μ ν c δ =
      ∫⁻ x, ENNReal.ofReal (powerTailDensityKernel c δ ((μ.rnDeriv ν x).toReal)) ∂ν := by
  rw [tailPower_eq_lintegral_density h]
  apply lintegral_congr
  intro x
  by_cases ht : Real.log c < Real.log ((μ.rnDeriv ν x).toReal)
  · simp [powerTailDensityKernel, llr, ht]
  · simp [powerTailDensityKernel, llr, ht]

end Bernstein

variable {α : Type*} [MeasurableSpace α]

/-- Lower comparison for every positive δ, extending Kaji (2026), Theorem 1,
PDF p. 5, using the sharp scalar coefficient of Hellinger.Sharp.Bernstein. -/
theorem mul_tailPower_le_bernsteinSq {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {c δ : ℝ} (hc : 1 < c) (hδ : 0 < δ) :
    ENNReal.ofReal (2 * (1 - c ^ (-δ) * (1 + δ * Real.log c))) * tailPower μ ν c δ ≤
      bernsteinSq μ ν δ := by
  change ENNReal.ofReal (bernsteinLowerSharpCoeff c δ) * _ ≤ _
  by_cases h : μ ≪ ν
  · rw [tailPower_eq_lintegral_densityKernel h, bernsteinSq_eq_lintegral_density h]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    dsimp only
    rw [← ENNReal.ofReal_mul (bernsteinLowerSharpCoeff_pos hc hδ).le]
    exact ENNReal.ofReal_le_ofReal
      (bernstein_density_lower_sharp hc hδ ENNReal.toReal_nonneg)
  · simp [tailPower_of_not_ac h, bernsteinSq_of_not_ac h]

/-- Upper comparison with quadratic dependence on the scale, refining Kaji
(2026), Theorem 1, PDF p. 5, for 0 < δ ≤ 1. -/
theorem bernsteinSq_le_hellingerSq_add_tailPower {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {c δ : ℝ} (hc : 1 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    bernsteinSq μ ν δ ≤ ENNReal.ofReal (2 * δ ^ 2 * (1 + Real.sqrt c) ^ 2) * hellingerSq μ ν +
      2 * tailPower μ ν c δ := by
  change _ ≤ ENNReal.ofReal (bernsteinUpperSqCoeff c δ) * _ + _
  by_cases h : μ ≪ ν
  · rw [bernsteinSq_eq_lintegral_density h]
    have hg : Measurable (fun x ↦ ENNReal.ofReal
        ((Real.sqrt ((μ.rnDeriv ν x).toReal) - 1) ^ 2)) := by fun_prop
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (bernsteinUpperSqCoeff c δ) *
            ENNReal.ofReal ((Real.sqrt ((μ.rnDeriv ν x).toReal) - 1) ^ 2) +
            (2 : ℝ≥0∞) * ENNReal.ofReal
              (powerTailDensityKernel c δ ((μ.rnDeriv ν x).toReal)) ∂ν := by
        apply lintegral_mono
        intro x
        have hp := ENNReal.ofReal_le_ofReal
          (bernstein_density_upper_sq hc hδ hδ1 (x := (μ.rnDeriv ν x).toReal)
            ENNReal.toReal_nonneg)
        rwa [ENNReal.ofReal_add
          (mul_nonneg (bernsteinUpperSqCoeff_nonneg c δ) (sq_nonneg _))
          (mul_nonneg (by norm_num) (powerTailDensityKernel_nonneg ENNReal.toReal_nonneg)),
          ENNReal.ofReal_mul (bernsteinUpperSqCoeff_nonneg c δ),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at hp
      _ = ENNReal.ofReal (bernsteinUpperSqCoeff c δ) *
            (∫⁻ x, ENNReal.ofReal ((Real.sqrt ((μ.rnDeriv ν x).toReal) - 1) ^ 2) ∂ν) +
            2 * (∫⁻ x, ENNReal.ofReal
              (powerTailDensityKernel c δ ((μ.rnDeriv ν x).toReal)) ∂ν) := by
        calc
          _ = (∫⁻ x, ENNReal.ofReal (bernsteinUpperSqCoeff c δ) *
                ENNReal.ofReal ((Real.sqrt ((μ.rnDeriv ν x).toReal) - 1) ^ 2) ∂ν) +
              (∫⁻ x, (2 : ℝ≥0∞) * ENNReal.ofReal
                (powerTailDensityKernel c δ ((μ.rnDeriv ν x).toReal)) ∂ν) := by
            simpa only [Pi.mul_apply] using
              (lintegral_add_left (measurable_const.mul hg)
                (fun x ↦ (2 : ℝ≥0∞) * ENNReal.ofReal
                  (powerTailDensityKernel c δ ((μ.rnDeriv ν x).toReal))))
          _ = _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
      _ = _ := by
        rw [← hellingerSq_eq_lintegral_of_ac h, ← tailPower_eq_lintegral_densityKernel h]
  · simp [bernsteinSq_of_not_ac h, tailPower_of_not_ac h]

/-- One finite multiplier for the whole family (Kaji 2026, Theorems 1 and 2(i),
PDF pp. 5 and 8), with no common dominating law required. -/
def UniformHellingerBound (μ : Measure α) (F : Set (Measure α))
    (d : Measure α → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ ν ∈ F, d ν ≤ (C : ℝ≥0∞) * hellingerSq μ ν

private theorem UniformHellingerBound.of_mul_le {μ : Measure α} {F : Set (Measure α)}
    {f g : Measure α → ℝ≥0∞} {a : ℝ≥0} (hg : UniformHellingerBound μ F g)
    (ha : a ≠ 0) (hfg : ∀ ν ∈ F, (a : ℝ≥0∞) * f ν ≤ g ν) :
    UniformHellingerBound μ F f := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨a⁻¹ * C, ?_⟩
  intro ν hν
  have ha0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha
  have h := mul_le_mul_right ((hfg ν hν).trans (hC ν hν)) (a : ℝ≥0∞)⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 ENNReal.coe_ne_top, one_mul] at h
  simpa only [ENNReal.coe_mul, ENNReal.coe_inv ha, mul_assoc] using h

private theorem uniformHellingerBound_iff_of_comparisons (μ : Measure α) (F : Set (Measure α))
    (f g : Measure α → ℝ≥0∞) (a b : ℝ≥0) (ha : a ≠ 0)
    (hlower : ∀ ν ∈ F, (a : ℝ≥0∞) * f ν ≤ g ν)
    (hupper : ∀ ν ∈ F, g ν ≤ (b : ℝ≥0∞) * hellingerSq μ ν + f ν) :
    UniformHellingerBound μ F g ↔ UniformHellingerBound μ F f := by
  constructor
  · intro hg
    exact hg.of_mul_le ha hlower
  · rintro ⟨M, hM⟩
    refine ⟨b + M, ?_⟩
    intro ν hν
    calc
      g ν ≤ (b : ℝ≥0∞) * hellingerSq μ ν + f ν := hupper ν hν
      _ ≤ (b : ℝ≥0∞) * hellingerSq μ ν + (M : ℝ≥0∞) * hellingerSq μ ν :=
        add_le_add_right (hM ν hν) _
      _ = ((b + M : ℝ≥0) : ℝ≥0∞) * hellingerSq μ ν := by
        rw [ENNReal.coe_add, add_mul]

/-- Uniform KL control by the unhalved Hellinger square iff the first log tail
is controlled (Kaji 2026, Theorem 2(i), PDF p. 8, with the cutoff extension on p. 7). -/
theorem uniformHellingerBound_klDiv_iff_tailLogMoment (μ : Measure α) [IsProbabilityMeasure μ]
    (F : Set (Measure α)) (hF : ∀ ν ∈ F, IsProbabilityMeasure ν)
    {c : ℝ} (hc : 1 < c) :
    UniformHellingerBound μ F (fun ν ↦ InformationTheory.klDiv μ ν) ↔
      UniformHellingerBound μ F (fun ν ↦ tailLogMoment μ ν c 1) := by
  let a : ℝ≥0 := Real.toNNReal (klTailLowerCoeff c)
  let b : ℝ≥0 := Real.toNNReal (klUpperCoeff c)
  have ha : a ≠ 0 := (Real.toNNReal_pos.mpr (klTailLowerCoeff_pos hc)).ne'
  apply uniformHellingerBound_iff_of_comparisons μ F _ _ a b ha
  · intro ν hν
    let : IsProbabilityMeasure ν := hF ν hν
    simpa only [a, kl, ENNReal.ofReal] using
      (klTailLowerCoeff_mul_tailLogMoment_le_kl (μ := μ) (ν := ν) hc)
  · intro ν hν
    let : IsProbabilityMeasure ν := hF ν hν
    simpa only [b, kl, ENNReal.ofReal] using
      (kl_le_hellinger_add_tailLogMoment (μ := μ) (ν := ν) hc)

/-- Uniform Bernstein control iff the power tail is controlled (Kaji 2026,
Theorem 1, PDF p. 5, with the cutoff extension on p. 7). -/
theorem uniformHellingerBound_bernsteinSq_iff_tailPower (μ : Measure α) [IsProbabilityMeasure μ]
    (F : Set (Measure α)) (hF : ∀ ν ∈ F, IsProbabilityMeasure ν)
    {c δ : ℝ} (hc : 1 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    UniformHellingerBound μ F (fun ν ↦ bernsteinSq μ ν δ) ↔
      UniformHellingerBound μ F (fun ν ↦ tailPower μ ν c δ) := by
  let a : ℝ≥0 := Real.toNNReal (bernsteinLowerSharpCoeff c δ)
  let b : ℝ≥0 := Real.toNNReal (bernsteinUpperSqCoeff c δ)
  constructor
  · intro hB
    apply hB.of_mul_le ((Real.toNNReal_pos.mpr (bernsteinLowerSharpCoeff_pos hc hδ)).ne' : a ≠ 0)
    intro ν hν
    let : IsProbabilityMeasure ν := hF ν hν
    simpa only [a, ENNReal.ofReal, bernsteinLowerSharpCoeff] using
      (mul_tailPower_le_bernsteinSq (μ := μ) (ν := ν) hc hδ)
  · rintro ⟨M, hM⟩
    refine ⟨b + 2 * M, ?_⟩
    intro ν hν
    let : IsProbabilityMeasure ν := hF ν hν
    calc
      bernsteinSq μ ν δ ≤ ENNReal.ofReal (bernsteinUpperSqCoeff c δ) * hellingerSq μ ν +
          2 * tailPower μ ν c δ := bernsteinSq_le_hellingerSq_add_tailPower hc hδ hδ1
      _ ≤ ENNReal.ofReal (bernsteinUpperSqCoeff c δ) * hellingerSq μ ν +
          2 * ((M : ℝ≥0∞) * hellingerSq μ ν) :=
        add_le_add_right (mul_le_mul_right (hM ν hν) 2) _
      _ = _ := by
        simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat, b, ENNReal.ofReal]
        rw [add_mul, mul_assoc]


/-- On the absolutely continuous branch the extended functional is the
empirical-process Bernstein square of the scaled log ratio (Kaji 2026,
Theorem 1, PDF p. 5 and VW 2023, p. 338). -/
theorem bernsteinSq_eq_bernsteinFunSq {P Q : Measure α} (hac : P ≪ Q) (δ : ℝ) :
    bernsteinSq P Q δ = bernsteinFunSq P (δ • llr P Q) := by
  rw [bernsteinSq_of_ac hac]
  simp only [bernsteinFunSq, logBernsteinKernel, bernsteinKernel, Pi.smul_apply,
    smul_eq_mul, one_mul]

/-- Applying VW (2023), Theorem 2.14.18′, p. 339, to log-likelihood ratios
using Kaji (2026), Theorem 1, PDF p. 5. The primitive Hellinger and power
tail bounds imply absolute continuity and a common Bernstein radius.
The bracketing integral is still the complexity of the actual class. -/
theorem outerLIntegral_logLikelihoodRatio_le {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {P : Measure α} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} (hm : ∀ i, Measurable (X i))
    (hi : ProbabilityTheory.iIndepFun X Pr) (hl : ∀ i, Pr.map (X i) = P)
    (F : Set (Measure α)) (hF : ∀ Q ∈ F, IsProbabilityMeasure Q)
    {c δ r : ℝ} (hc : 1 < c) (hd : 0 < δ) (hd1 : δ ≤ 1) (hr : 0 < r)
    (hb : ∀ Q ∈ F, ENNReal.ofReal (2 * δ ^ 2 * (1 + Real.sqrt c) ^ 2) * hellingerSq P Q +
      2 * tailPower P Q c δ ≤ ENNReal.ofReal (r ^ 2))
    {n : ℕ} (hn : 0 < n) :
    let G := (fun Q => δ • llr P Q) '' F
    outerLIntegral Pr (fun ω => empProcSup P G fun i : Fin n => X i ω) ≤
      ((80 : ℝ≥0) : ℝ≥0∞) * bBracketingIntegral P r G *
        (1 + bBracketingIntegral P r G / ENNReal.ofReal (r ^ 2 * Real.sqrt n)) := by
  intro G
  refine outerLIntegral_sample_empProcSup_le hm hi hl G hn hr ?_
  rintro _ ⟨Q,hQ,rfl⟩
  have : IsProbabilityMeasure Q := hF Q hQ
  have hle := (bernsteinSq_le_hellingerSq_add_tailPower (μ := P) (ν := Q) hc hd hd1).trans (hb Q hQ)
  have hac : P ≪ Q := by
    by_contra h
    exact ENNReal.ofReal_ne_top (top_unique ((bernsteinSq_of_not_ac h δ).symm.le.trans hle))
  rw [bernsteinSq_eq_bernsteinFunSq hac] at hle
  exact ⟨measurable_const.smul (measurable_llr P Q), (bernsteinFun_le_ofReal_iff P _ hr.le).mpr hle⟩

end EmpiricalProcess.MaximumLikelihood
