/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.Exchangeable
import EmpiricalProcess.Donsker.LipschitzGaussian

/-!
# Gaussianization steps for Theorem 2.10.8: Lemma 2.10.16 and inequality (2.10.20)

van der Vaart and Wellner (2023), §2.10.3, pp. 285–288 (printed pages; PDF page − 16), and
Problem 2.10.2 (p. 295). Further pieces of the proof of Theorem 2.10.8, after
`EmpiricalProcess.Donsker.LipschitzGaussian` (Lemma 2.10.18, Slepian step) and
`EmpiricalProcess.Donsker.LipschitzDonsker` (Lemma 2.10.17, first assertion).

## Main results

* `mul_abs_sub_le_dBL_map_sqrt_mul`, `mul_min_abs_sub_le_dBL_map_sqrt_mul`: **Problem 2.10.2**
  for an arbitrary scale family `ρ ∘ (√s ·)⁻¹`: `(c_M(ρ)/2) |s − t| ≤ d_BL` for `s, t ∈ [0, M]`,
  and `(c_{M+1}(ρ)/2) min(|s − t|, 1) ≤ d_BL` when only `s ≤ M`, with
  `c_M(ρ) = ∫ z² 1{M z² < 1} dρ` (`truncSecondMoment`).
* `gaussDBLConst_mul_abs_sub_le_dBL`, `gaussDBLConst_mul_min_le_dBL`, `gaussDBLConst_pos`: the
  Gaussian case `K_M |a − b| ≤ d_BL(N(0, a), N(0, b))`, `K_M > 0` for every `M`.
* `map_sum_mul_gaussPi`, `map_inv_sqrt_mul_sum_gaussPi`, `map_mulVec_gaussPi`: the conditional
  law of `n^{-1/2} ∑ ξᵢ f(xᵢ)` given the data is `N(0, ℙₙ f²)` (p. 285), and the vector version
  `Aξ ~ N(0, A Aᵀ)` (covariance `ℙₙ f g`).
* `map_eval_multCondLaw_gaussianReal`, `gaussDBLConst_mul_min_le_dBL_multCondLaw`: the
  conditional law of the centered Gaussian multiplier process at one coordinate, and the pathwise
  inequality of the proof of Lemma 2.10.16.
* `tendsto_measure_abs_sub_centeredSq`, `tendsto_measure_abs_mean_sq_sub`: **Lemma 2.10.16**
  (first assertion) from the conditional multiplier CLT, in an abstract form (any limit `ν` with
  Brownian-bridge marginals; `d_BL(L(𝔾'ₙ | X), ν) → 0` and `‖ℙₙ − P‖_𝓕 → 0` in outer
  probability as hypotheses).
* `tendsto_measure_abs_mean_sq_sub_of_multiplierCLT`, `tendsto_measure_abs_mean_sq_sub_of_donsker`,
  `tendsto_measure_abs_mean_sq_sub_of_isDonskerL2`: **Lemma 2.10.16** under the hypotheses of
  the library's Theorem 2.9.6 (`tendsto_measure_dBL_multCondLaw`), and for Donsker classes in the
  library's form: `𝓕²` is Glivenko–Cantelli in outer probability.
* `lorentzNorm_two_ne_top_of_integrable_rpow`, `lorentzNorm_gaussianReal_ne_top`: a finite
  moment of order `r > 2` gives `‖ξ‖_{2,1} < ∞`; in particular for standard normal multipliers.
* `exists_lintegral_sup_vmax_le_of_nonneg`: Lemma 2.10.18 (finite Gaussian vectors) with scale
  bounds `σᵢ ≥ 0` instead of `σᵢ > 0`.
* `exists_lintegral_sup_vmax_abs_sub_le`: **inequality (2.10.20)** (p. 288) for finite index
  sets, and `exists_lintegral_sup_vmax_abs_sub_le_slepian`: (2.10.20) combined with the Slepian
  step (the display after it), `E maxᵢ ‖Hₙ − Hₙ(hᵢ)‖_{Hᵢ} ≲ maxᵢ 2 E ‖Gₙ − Gₙ(hᵢ)‖_{Hᵢ} +
  √(log m) maxᵢ σᵢ` (blocks are indexed by `i`; the book writes `j`).

## Deviations (the library's own)

* Problem 2.10.2: the book bounds `d_BL(N(0, σ²), N(0, τ²))` below by `|σ − τ| g(1 ∧ τ⁻¹ ∧ σ⁻¹)`,
  `g(t) = t² φ(t)`, with the tent function `(c − |x|) ∨ 0`; the proof of Lemma 2.10.16 uses it
  as `K_M |σ² − τ²|`. Here the bound is proved directly in the variances, with the test function
  `h(x) = min(x², 1)/2` (`halfMinSq`) and the constant `K_M = E[Z² 1{M Z² < 1}]/2`
  (`gaussDBLConst`), for any scale family. The one-sided form (only one variance bounded) is the
  library's addition.
* Lemma 2.10.16: the book applies the conditional multiplier theorem to the uncentred process
  `n^{-1/2} ∑ ξᵢ δ_{Xᵢ}` (limit variance `P f²`) and first shows `ℙₙ f² ≤ M` with high
  probability (via Theorem 2.9.2 and Lemma 2.3.11). Here the library's Theorem 2.9.6 is for the
  centered process `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` (limit variance `Var_P f`), so the proof gives
  `ℙₙ(f − Pf)² → Var_P f` uniformly and then uncentres with `‖ℙₙ − P‖_𝓕 → 0`; the one-sided
  bound of Problem 2.10.2 removes the need for `ℙₙ f² ≤ M`. The Donsker property enters in the
  library's form (finite `L₂(P)`-nets, `haec`, pointwise measurability).
* Lemma 2.10.16, moment hypothesis: the corollaries (`…_of_multiplierCLT`, `…_of_donsker`,
  `…_of_isDonskerL2`) prove the first assertion under an envelope `G ∈ L₂(P)`, i.e. under the
  moment condition `P* F² < ∞` of the lemma's second sentence. This is stronger than the book's
  hypothesis "Donsker with `‖P‖_𝓕 < ∞`" for the first assertion; the library's Theorem 2.9.6 and
  Donsker theorem require it. The abstract `tendsto_measure_abs_mean_sq_sub` needs only
  `sup_f P f² < ∞` and an integrable envelope.
* (2.10.20): finite index sets `Hᵢ`, Gaussian processes given as `Aξ` with `ξ ~ N(0, I)`; the
  sup-norm `‖·‖_{Hᵢ}` is the maximum of the stacked increment vector (`stackNeg (incrMatrix …)`).
  The universal constant is that of the library's Lemma 2.10.18. The number `m` of blocks is
  `I.card`. For arbitrary (uncountable) index sets see
  `exists_lintegral_iSup_abs_sub_center_le_self` and `exists_lintegral_iSup_abs_sub_center_le`
  in `EmpiricalProcess.Donsker.GaussianBlockMaxima`.

## Not formalized

* The almost sure assertion of Lemma 2.10.16 under `P* F² < ∞` is not in this file; it is
  `IsDonskerL2.isGlivenkoCantelli_sq_of_memLp` in
  `EmpiricalProcess.Donsker.LipschitzEmpiricalNorm` (with the in-mean assertion
  `IsDonskerL2.tendsto_lintegral_iSup_abs_mean_sq_sub_of_memLp`). The in-mean assertion for
  `𝓖 − 𝓖`, for countable `IsDonskerL2` classes with `L₂(P)` envelopes, is
  `IsDonskerL2.isSqDevGCMean` in `EmpiricalProcess.Donsker.LipschitzHypotheses`. The first
  assertion without a square-integrable envelope is
  `IsDonsker.tendsto_measure_exists_abs_mean_sq_sub` in
  `EmpiricalProcess.Donsker.LipschitzEmpiricalNorm`.
* The remaining steps of the proof of Theorem 2.10.8 are in
  `EmpiricalProcess.Donsker.LipschitzTheorem` and `EmpiricalProcess.Donsker.LipschitzHypotheses`
  (`isDonsker_compClass_of_isDonskerL2`, countable `IsDonskerL2` classes with `L₂(P)`
  envelopes); Donsker classes without square-integrable envelopes are treated in
  `EmpiricalProcess.Donsker.LipschitzDonskerGeneral`. Classes that are neither countable nor
  dense closures of countable subclasses (Theorem 2.3.15) remain open.
-/

namespace EmpiricalProcess
namespace LipschitzGaussianization

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### Problem 2.10.2: a lower bound for `d_BL` between centered normal laws -/

section LowerBound

/-- The test function `h(x) = min(x², 1) / 2` used for the lower bound of Problem 2.10.2 (the
library's choice; the book's hint uses the tent `(c − |x|) ∨ 0`). -/
noncomputable def halfMinSq (x : ℝ) : ℝ := min (x ^ 2) 1 / 2

theorem min_sq_one_eq (x : ℝ) : min (x ^ 2) 1 = min |x| 1 ^ 2 := by
  rcases le_total |x| 1 with h | h
  · rw [min_eq_left h, min_eq_left (by rw [← sq_abs]; nlinarith [abs_nonneg x])]
    exact (sq_abs x).symm
  · rw [min_eq_right h, min_eq_right (by rw [← sq_abs]; nlinarith [abs_nonneg x]), one_pow]

theorem halfMinSq_mem_BL1 : halfMinSq ∈ BL1 ℝ := by
  refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · have h0 : 0 ≤ min (x ^ 2) 1 := le_min (sq_nonneg x) zero_le_one
    have h1 : min (x ^ 2) 1 ≤ 1 := min_le_right _ _
    rw [halfMinSq, abs_of_nonneg (by positivity)]
    linarith
  · simp only [halfMinSq, Real.dist_eq, NNReal.coe_one, one_mul]
    rw [min_sq_one_eq, min_sq_one_eq]
    set u := min |x| 1
    set v := min |y| 1
    have hu0 : 0 ≤ u := le_min (abs_nonneg x) zero_le_one
    have hv0 : 0 ≤ v := le_min (abs_nonneg y) zero_le_one
    have hu1 : u ≤ 1 := min_le_right _ _
    have hv1 : v ≤ 1 := min_le_right _ _
    have huv : |u - v| ≤ |x - y| := by
      have h1 : |u - v| ≤ abs (|x| - |y|) := by
        have := abs_min_sub_min_le_max (|x|) 1 (|y|) 1
        simpa using this
      exact h1.trans (abs_abs_sub_abs_le_abs_sub x y)
    rw [← sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
    have : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
    rw [this, abs_mul, abs_of_nonneg (add_nonneg hu0 hv0)]
    calc |u - v| * (u + v) ≤ |x - y| * 2 :=
          mul_le_mul huv (by linarith) (add_nonneg hu0 hv0) (abs_nonneg _)
      _ = |x - y| * 2 := rfl

/-- The truncated second moment `∫ z² 1{M z² < 1} dρ` behind the constant of Problem 2.10.2. -/
noncomputable def truncSecondMoment (ρ : Measure ℝ) (M : ℝ) : ℝ :=
  ∫ z, (if M * z ^ 2 < 1 then z ^ 2 else 0) ∂ρ

theorem measurable_truncSq (M : ℝ) :
    Measurable fun z : ℝ => if M * z ^ 2 < 1 then z ^ 2 else 0 :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

theorem integrable_truncSq {ρ : Measure ℝ} [IsFiniteMeasure ρ] {M : ℝ} (hM : 0 < M) :
    Integrable (fun z : ℝ => if M * z ^ 2 < 1 then z ^ 2 else 0) ρ := by
  refine (integrable_const (1 / M)).mono' (measurable_truncSq M).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  split_ifs with h
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg z), le_div_iff₀ hM]; linarith
  · simp only [norm_zero]; positivity

/-- Pointwise comparison: for `0 ≤ s ≤ t ≤ M`,
`min(t z², 1) − min(s z², 1) ≥ (t − s) z² 1{M z² < 1}`. -/
theorem sub_mul_truncSq_le {s t M : ℝ} (hst : s ≤ t) (htM : t ≤ M) (z : ℝ) :
    (t - s) * (if M * z ^ 2 < 1 then z ^ 2 else 0) ≤ min (t * z ^ 2) 1 - min (s * z ^ 2) 1 := by
  have hz := sq_nonneg z
  split_ifs with h
  · have ht1 : t * z ^ 2 ≤ 1 := by nlinarith
    have hs1 : s * z ^ 2 ≤ 1 := by nlinarith
    rw [min_eq_left ht1, min_eq_left hs1]; ring_nf; rfl
  · rw [mul_zero, sub_nonneg]
    exact min_le_min_right _ (mul_le_mul_of_nonneg_right hst hz)

theorem integral_halfMinSq_map_sqrt_mul (ρ : Measure ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, halfMinSq x ∂(ρ.map (fun z => √s * z)) = ∫ z, min (s * z ^ 2) 1 / 2 ∂ρ := by
  rw [integral_map (measurable_const_mul _).aemeasurable
    halfMinSq_mem_BL1.2.continuous.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [halfMinSq, mul_pow, Real.sq_sqrt hs]

theorem integrable_min_mul_sq_one {ρ : Measure ℝ} [IsFiniteMeasure ρ] {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun z : ℝ => min (s * z ^ 2) 1 / 2) ρ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  have h0 : 0 ≤ min (s * z ^ 2) 1 := le_min (by positivity) zero_le_one
  have h1 := min_le_right (s * z ^ 2) 1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  linarith

theorem truncSecondMoment_nonneg (ρ : Measure ℝ) (M : ℝ) : 0 ≤ truncSecondMoment ρ M :=
  integral_nonneg fun z => by dsimp only; split_ifs <;> positivity

/-- The one-sided bound for scale families: for `0 ≤ s ≤ t ≤ M`,
`∫ h d(ρ ∘ (√t ·)⁻¹) − ∫ h d(ρ ∘ (√s ·)⁻¹) ≥ (t − s) c_M(ρ) / 2` for `h = halfMinSq`. -/
theorem sub_mul_le_integral_halfMinSq_sub (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {s t M : ℝ}
    (hM : 0 < M) (hs : 0 ≤ s) (hst : s ≤ t) (htM : t ≤ M) :
    (t - s) * (truncSecondMoment ρ M / 2) ≤
      ∫ x, halfMinSq x ∂(ρ.map (fun z => √t * z)) -
        ∫ x, halfMinSq x ∂(ρ.map (fun z => √s * z)) := by
  have ht : 0 ≤ t := hs.trans hst
  rw [integral_halfMinSq_map_sqrt_mul ρ ht, integral_halfMinSq_map_sqrt_mul ρ hs,
    ← integral_sub (integrable_min_mul_sq_one ht) (integrable_min_mul_sq_one hs),
    truncSecondMoment, ← integral_div, ← integral_const_mul]
  refine integral_mono ((integrable_truncSq hM).div_const 2 |>.const_mul _)
    ((integrable_min_mul_sq_one ht).sub (integrable_min_mul_sq_one hs)) fun z => ?_
  have := sub_mul_truncSq_le hst htM z
  dsimp only
  linarith

/-- **Problem 2.10.2 for scale families** (the library's general form). For a Borel probability
measure `ρ` on `ℝ`, `0 < M` and `s, t ∈ [0, M]`,
`(c_M(ρ) / 2) |s − t| ≤ d_BL(ρ ∘ (√s ·)⁻¹, ρ ∘ (√t ·)⁻¹)`, where
`c_M(ρ) = ∫ z² 1{M z² < 1} dρ` (`truncSecondMoment`). The test function is
`h(x) = min(x², 1) / 2`. -/
theorem mul_abs_sub_le_dBL_map_sqrt_mul (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {s t M : ℝ}
    (hM : 0 < M) (hs : 0 ≤ s) (ht : 0 ≤ t) (hsM : s ≤ M) (htM : t ≤ M) :
    truncSecondMoment ρ M / 2 * |s - t| ≤
      dBL (ρ.map (fun z => √s * z)) (ρ.map (fun z => √t * z)) := by
  have hp : ∀ r, IsProbabilityMeasure (ρ.map (fun z => √r * z)) := fun r =>
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).2 inferInstance
  rcases le_total s t with hst | hts
  · have h1 := sub_mul_le_integral_halfMinSq_sub ρ hM hs hst htM
    have h2 := abs_integral_sub_le_dBL (μ := ρ.map (fun z => √t * z))
      (ν := ρ.map (fun z => √s * z)) halfMinSq_mem_BL1
    rw [dBL_comm, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 hst), mul_comm]
    exact h1.trans ((le_abs_self _).trans h2)
  · have h1 := sub_mul_le_integral_halfMinSq_sub ρ hM ht hts hsM
    have h2 := abs_integral_sub_le_dBL (μ := ρ.map (fun z => √s * z))
      (ν := ρ.map (fun z => √t * z)) halfMinSq_mem_BL1
    rw [abs_of_nonneg (sub_nonneg.2 hts), mul_comm]
    exact h1.trans ((le_abs_self _).trans h2)

/-- **Problem 2.10.2, one-sided boundedness** (the library's strengthening): only `s` needs to be
bounded. For `0 ≤ s ≤ M` and any `t ≥ 0`,
`(c_{M+1}(ρ) / 2) min(|s − t|, 1) ≤ d_BL(ρ ∘ (√s ·)⁻¹, ρ ∘ (√t ·)⁻¹)`. For `t > M + 1` the
integral of `h = min(x², 1)/2` is monotone in the scale, so the bound at `t = M + 1` applies. -/
theorem mul_min_abs_sub_le_dBL_map_sqrt_mul (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {s t M : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (ht : 0 ≤ t) (hsM : s ≤ M) :
    truncSecondMoment ρ (M + 1) / 2 * min |s - t| 1 ≤
      dBL (ρ.map (fun z => √s * z)) (ρ.map (fun z => √t * z)) := by
  have hM1 : 0 < M + 1 := by linarith
  have hc := truncSecondMoment_nonneg ρ (M + 1)
  rcases le_or_gt t (M + 1) with htM | htM
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      (mul_abs_sub_le_dBL_map_sqrt_mul ρ hM1 hs ht (by linarith) htM)
  · have hp : ∀ r, IsProbabilityMeasure (ρ.map (fun z => √r * z)) := fun r =>
      (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).2 inferInstance
    have h1 := sub_mul_le_integral_halfMinSq_sub ρ hM1 hs (by linarith : s ≤ M + 1) le_rfl
    have hmono : ∫ x, halfMinSq x ∂(ρ.map (fun z => √(M + 1) * z))
        ≤ ∫ x, halfMinSq x ∂(ρ.map (fun z => √t * z)) := by
      rw [integral_halfMinSq_map_sqrt_mul ρ hM1.le, integral_halfMinSq_map_sqrt_mul ρ ht]
      refine integral_mono (integrable_min_mul_sq_one hM1.le) (integrable_min_mul_sq_one ht)
        fun z => ?_
      dsimp only
      have := min_le_min_right 1 (mul_le_mul_of_nonneg_right htM.le (sq_nonneg z))
      linarith
    have h2 := abs_integral_sub_le_dBL (μ := ρ.map (fun z => √t * z))
      (ν := ρ.map (fun z => √s * z)) halfMinSq_mem_BL1
    rw [dBL_comm]
    calc truncSecondMoment ρ (M + 1) / 2 * min |s - t| 1
        ≤ (M + 1 - s) * (truncSecondMoment ρ (M + 1) / 2) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by linarith))
            (by positivity)
      _ ≤ _ := h1.trans (by linarith [le_abs_self (∫ x, halfMinSq x ∂(ρ.map (fun z => √t * z)) -
            ∫ x, halfMinSq x ∂(ρ.map (fun z => √s * z)))])

/-- `N(0, v)` is the image of `N(0, 1)` under `z ↦ √v z`. -/
theorem gaussianReal_eq_map_sqrt_mul (v : ℝ≥0) :
    gaussianReal 0 v = (gaussianReal 0 1).map (fun z => √(v : ℝ) * z) := by
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp

/-- The constant of Problem 2.10.2 in the library's form: `K_M = E[Z² 1{M Z² < 1}] / 2` for
`Z ~ N(0, 1)`. -/
noncomputable def gaussDBLConst (M : ℝ) : ℝ := truncSecondMoment (gaussianReal 0 1) M / 2

/-- `K_M > 0` for every real `M`. -/
theorem gaussDBLConst_pos (M : ℝ) : 0 < gaussDBLConst M := by
  have hsq : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have hint : Integrable (fun z : ℝ => if M * z ^ 2 < 1 then z ^ 2 else 0) (gaussianReal 0 1) := by
    refine hsq.mono' (measurable_truncSq M).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg z)]
    · simp only [norm_zero]; positivity
  have hnn : 0 ≤ fun z : ℝ => if M * z ^ 2 < 1 then z ^ 2 else 0 := fun z => by
    dsimp only; split_ifs <;> positivity
  rw [gaussDBLConst, truncSecondMoment]
  refine div_pos ((integral_pos_iff_support_of_nonneg hnn hint).2 ?_) two_pos
  set r : ℝ := 1 / (|M| + 1)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [abs_nonneg M]
  have hsub : Ioo 0 r ⊆ Function.support fun z : ℝ => if M * z ^ 2 < 1 then z ^ 2 else 0 := by
    intro z ⟨hz0, hzr⟩
    have hz1 : z < 1 := hzr.trans_le hr1
    have hMz : M * z ^ 2 < 1 := by
      have h1 : M * z ^ 2 ≤ |M| * z := by
        calc M * z ^ 2 ≤ |M| * z ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg z)
          _ ≤ |M| * z := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg M)
      have h2 : |M| * z < 1 := by
        have : |M| * r < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]; linarith
        calc |M| * z ≤ |M| * r := mul_le_mul_of_nonneg_left hzr.le (abs_nonneg M)
          _ < 1 := this
      linarith
    simp only [Function.mem_support, hMz, ↓reduceIte]
    positivity
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [pos_iff_ne_zero]
  intro h0
  have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h0
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at this
  linarith

/-- **Problem 2.10.2** (vdV&W (2023), p. 295) in variance form: for `a, b ∈ [0, M]`,
`K_M |a − b| ≤ d_BL(N(0, a), N(0, b))` with `K_M = gaussDBLConst M > 0`. The book states
`d_BL ≥ |σ − τ| g(1 ∧ τ⁻¹ ∧ σ⁻¹)` in the standard deviations, and the proof of Lemma 2.10.16
(p. 286) uses it in the present form `K |σ² − τ²|`; the constant and the test function
`h(x) = min(x², 1)/2` are the library's own. -/
theorem gaussDBLConst_mul_abs_sub_le_dBL {M : ℝ} (hM : 0 < M) {a b : ℝ≥0} (ha : (a : ℝ) ≤ M)
    (hb : (b : ℝ) ≤ M) :
    gaussDBLConst M * |(a : ℝ) - b| ≤ dBL (gaussianReal 0 a) (gaussianReal 0 b) := by
  rw [gaussianReal_eq_map_sqrt_mul a, gaussianReal_eq_map_sqrt_mul b]
  exact mul_abs_sub_le_dBL_map_sqrt_mul _ hM a.2 b.2 ha hb

/-- **Problem 2.10.2 with only one variance bounded** (the library's strengthening): for
`a ≤ M` and any `b`, `K_{M+1} min(|a − b|, 1) ≤ d_BL(N(0, a), N(0, b))`. -/
theorem gaussDBLConst_mul_min_le_dBL {M : ℝ} (hM : 0 ≤ M) {a b : ℝ≥0} (ha : (a : ℝ) ≤ M) :
    gaussDBLConst (M + 1) * min |(a : ℝ) - b| 1 ≤ dBL (gaussianReal 0 a) (gaussianReal 0 b) := by
  rw [gaussianReal_eq_map_sqrt_mul a, gaussianReal_eq_map_sqrt_mul b]
  exact mul_min_abs_sub_le_dBL_map_sqrt_mul _ hM a.2 b.2 ha

end LowerBound

/-! ### The conditional law of the Gaussian multiplier process -/

section CondLaw

open GaussianComparison WithLp
open scoped Matrix InnerProductSpace

variable {κ : Type*} [Fintype κ]

/-- **A linear combination of i.i.d. standard normals**: `∑ₖ aₖ ξₖ ~ N(0, ∑ₖ aₖ²)`. -/
theorem map_sum_mul_gaussPi (a : κ → ℝ) :
    (gaussPi κ).map (fun ξ => ∑ k, ξ k * a k) = gaussianReal 0 (∑ k, a k ^ 2).toNNReal := by
  set L : StrongDual ℝ (EuclideanSpace ℝ κ) := innerSL ℝ (toLp 2 a)
  have hL : (fun ξ : κ → ℝ => ∑ k, ξ k * a k) = (L : EuclideanSpace ℝ κ → ℝ) ∘ toLp 2 := by
    funext ξ
    simp [L, PiLp.inner_apply, mul_comm]
  rw [hL, ← Measure.map_map L.continuous.measurable (by fun_prop), map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq]

/-- **The conditional law of `n^{-1/2} ∑ ξᵢ f(xᵢ)`** (vdV&W (2023), p. 285 and proof of
Lemma 2.10.16, p. 286): for fixed `x₁, …, xₙ` and i.i.d. standard normal `ξᵢ`, the variable
`n^{-1/2} ∑ ξᵢ f(xᵢ)` is `N(0, ℙₙ f²)`. -/
theorem map_inv_sqrt_mul_sum_gaussPi {𝒳 : Type*} {n : ℕ} (f : 𝒳 → ℝ) (x : Fin n → 𝒳) :
    (gaussPi (Fin n)).map (fun ξ => (√(n : ℝ))⁻¹ * ∑ i, ξ i * f (x i)) =
      gaussianReal 0 ((n : ℝ)⁻¹ * ∑ i, f (x i) ^ 2).toNNReal := by
  have h : (fun ξ : Fin n → ℝ => (√(n : ℝ))⁻¹ * ∑ i, ξ i * f (x i)) =
      fun ξ => ∑ i, ξ i * ((√(n : ℝ))⁻¹ * f (x i)) := by
    funext ξ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, map_sum_mul_gaussPi]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- **Vector version**: `(∑ₖ Aⱼₖ ξₖ)ⱼ ~ N(0, A Aᵀ)` for i.i.d. standard normal `ξ`. With
`Aⱼᵢ = n^{-1/2} fⱼ(xᵢ)` this is the conditional law of `(n^{-1/2} ∑ ξᵢ fⱼ(xᵢ))ⱼ`, with
covariance matrix `(ℙₙ fⱼ fₗ)ⱼₗ`. -/
theorem map_mulVec_gaussPi {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι κ ℝ) :
    (gaussPi κ).map (fun ξ => toLp 2 (A *ᵥ ξ)) = multivariateGaussian 0 (A * Aᵀ) := by
  have hS : (A * Aᵀ).PosSemidef := by
    have := Matrix.posSemidef_self_mul_conjTranspose A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hm : Measurable fun ξ : κ → ℝ => toLp 2 (A *ᵥ ξ) := by fun_prop
  have : IsProbabilityMeasure ((gaussPi κ).map fun ξ => toLp 2 (A *ᵥ ξ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_eq_charFun_map_inner_one hm.aemeasurable, charFun_multivariateGaussian hS]
  have hfun : (fun ξ : κ → ℝ => ⟪toLp 2 (A *ᵥ ξ), t⟫_ℝ) =
      fun ξ => ∑ k, ξ k * (Aᵀ *ᵥ ofLp t) k := by
    funext ξ
    simp only [PiLp.inner_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hq : (ofLp t) ⬝ᵥ (A * Aᵀ) *ᵥ (ofLp t) = ∑ k, (Aᵀ *ᵥ ofLp t) k ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [dotProduct, sq]
  rw [hfun, map_sum_mul_gaussPi, charFun_gaussianReal]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [hq, Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ => sq_nonneg _)]
  congr 1
  push_cast
  ring

end CondLaw

/-! ### Lemma 2.10.16 -/

section Lemma21016

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- Evaluation at a coordinate does not increase the bounded Lipschitz distance on `ℓ^∞(T)` (the
case `K = 1` of `dBL_map_le_of_lipschitzWith`). -/
theorem dBL_map_eval_le {T : Type*} (μ ν : Measure (LInf T)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (t : T) :
    dBL (μ.map fun z => z t) (ν.map fun z => z t) ≤ dBL μ ν := by
  have hlip : LipschitzWith 1 fun z : LInf T => z t := LipschitzWith.of_dist_le_mul fun z w => by
    have := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) t
    simpa [dist_eq_norm] using this
  have h := dBL_map_le_of_lipschitzWith (μ := μ) (ν := ν) hlip
    (continuous_lInf_eval t).measurable
  rwa [NNReal.coe_one, max_self, one_mul] at h

/-- **The conditional law of the Gaussian multiplier process at one coordinate**: for standard
normal multipliers and data `x`, `𝔾'ₙ f = n^{-1/2} ∑ ξᵢ (f(xᵢ) − P f)` is
`N(0, ℙₙ (f − P f)²)` (the centered form of the observation on p. 285). -/
theorem map_eval_multCondLaw_gaussianReal (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳) (f : 𝓕) :
    (multCondLaw P hGi hG (gaussianReal 0 1) x).map (fun z => z f) =
      gaussianReal 0 ((n : ℝ)⁻¹ *
        ∑ i, ((f : 𝒳 → ℝ) (x i) - ∫ y, (f : 𝒳 → ℝ) y ∂P) ^ 2).toNNReal := by
  rw [multCondLaw, Measure.map_map (continuous_lInf_eval f).measurable
    (continuous_multProcCenteredLInf_weights hGi hG x).measurable]
  have : ((fun z : LInf 𝓕 => z f) ∘ fun ξ : Fin n → ℝ =>
      multProcCenteredLInf P hGi hG (fun i => (ξ i, x i))) =
      fun ξ => (√(n : ℝ))⁻¹ *
        ∑ i, ξ i * ((fun y => (f : 𝒳 → ℝ) y - ∫ y, (f : 𝒳 → ℝ) y ∂P) (x i)) := by
    funext ξ
    simp only [Function.comp_apply, multProcCenteredLInf_apply]
  rw [this]
  exact map_inv_sqrt_mul_sum_gaussPi (fun y => (f : 𝒳 → ℝ) y - ∫ y, (f : 𝒳 → ℝ) y ∂P) x

/-- **The pathwise inequality in the proof of Lemma 2.10.16** (p. 286), centered form: if the
marginals of `ν` are `N(0, v(f))` with `v ≤ M`, then for all data `x` and `f ∈ 𝓕`,
`K_{M+1} min(|v(f) − ℙₙ(f − Pf)²|, 1) ≤ d_BL(L(𝔾'ₙ | x), ν)` for standard normal multipliers. -/
theorem gaussDBLConst_mul_min_le_dBL_multCondLaw (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (v : 𝓕 → ℝ≥0) (hν : ∀ f : 𝓕, ν.map (fun z => z f) = gaussianReal 0 (v f)) {M : ℝ}
    (hM : 0 ≤ M) (hvM : ∀ f, (v f : ℝ) ≤ M) {n : ℕ} (x : Fin n → 𝒳) (f : 𝓕) :
    gaussDBLConst (M + 1) * min |(v f : ℝ) -
        (n : ℝ)⁻¹ * ∑ i, ((f : 𝒳 → ℝ) (x i) - ∫ y, (f : 𝒳 → ℝ) y ∂P) ^ 2| 1
      ≤ dBL (multCondLaw P hGi hG (gaussianReal 0 1) x) ν := by
  have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ i, ((f : 𝒳 → ℝ) (x i) - ∫ y, (f : 𝒳 → ℝ) y ∂P) ^ 2 := by
    positivity
  have h1 := gaussDBLConst_mul_min_le_dBL hM (a := v f)
    (b := ((n : ℝ)⁻¹ * ∑ i, ((f : 𝒳 → ℝ) (x i) - ∫ y, (f : 𝒳 → ℝ) y ∂P) ^ 2).toNNReal) (hvM f)
  rw [Real.coe_toNNReal _ hnn, ← hν f, ← map_eval_multCondLaw_gaussianReal hGi hG x f,
    dBL_comm] at h1
  exact h1.trans (dBL_map_eval_le _ _ f)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

/-- **Lemma 2.10.16, centered form, from the conditional multiplier CLT** (the library's general
form of the argument on p. 286). If the conditional laws `L(𝔾'ₙ | X)` of the Gaussian multiplier
process converge in `d_BL` in outer probability to a law `ν` on `ℓ^∞(𝓕)` with marginals
`N(0, v(f))`, `v ≤ M`, then `sup_f |v(f) − ℙₙ(f − Pf)²| → 0` in outer probability. Unlike the
book, no bound on `ℙₙ f²` (and hence no use of Theorem 2.9.2 and Lemma 2.3.11) is needed, by the
one-sided bound `gaussDBLConst_mul_min_le_dBL`. -/
theorem tendsto_measure_abs_sub_centeredSq (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (v : 𝓕 → ℝ≥0) (hν : ∀ f : 𝓕, ν.map (fun z => z f) = gaussianReal 0 (v f)) {M : ℝ}
    (hM : 0 ≤ M) (hvM : ∀ f, (v f : ℝ) ≤ M)
    (hdBL : ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (multCondLaw P hGi hG (gaussianReal 0 1)
      (fun i : Fin n => X i ω)) ν}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ => μ {ω | ∃ f : 𝓕, ε < |(v f : ℝ) - (n : ℝ)⁻¹ *
      ∑ i : Fin n, ((f : 𝒳 → ℝ) (X i ω) - ∫ y, (f : 𝒳 → ℝ) y ∂P) ^ 2|}) atTop (𝓝 0) := by
  intro ε hε
  have hK := gaussDBLConst_pos (M + 1)
  have hm : 0 < min ε 1 := lt_min hε one_pos
  have hη : 0 < gaussDBLConst (M + 1) * min ε 1 / 2 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hdBL _ hη)
    (fun n => zero_le) (fun n => measure_mono ?_)
  rintro ω ⟨f, hf⟩
  have h1 := gaussDBLConst_mul_min_le_dBL_multCondLaw hGi hG v hν hM hvM
    (fun i : Fin n => X i ω) f
  have h2 := mul_le_mul_of_nonneg_left (min_le_min_right 1 hf.le) hK.le
  have h3 : gaussDBLConst (M + 1) * min ε 1 / 2 < gaussDBLConst (M + 1) * min ε 1 := by
    have := mul_pos hK hm; linarith
  simp only [Set.mem_ofPred_eq]
  linarith

/-- The algebra behind the uncentring: with `a = ℙₙ f²`, `b = ℙₙ f`, `m = Pf`,
`s = Pf²`, `|a − s| ≤ |(s − m²) − ℙₙ(f − m)²| + 2 |m| |b − m|`. -/
theorem abs_mean_sq_sub_le {n : ℕ} (y : Fin n → ℝ) (m s : ℝ) :
    |(n : ℝ)⁻¹ * ∑ i, y i ^ 2 - s| ≤
      |(s - m ^ 2) - (n : ℝ)⁻¹ * ∑ i, (y i - m) ^ 2| +
        2 * |m| * |(n : ℝ)⁻¹ * ∑ i, y i - m| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, inv_zero, zero_mul, zero_sub, sub_zero, abs_neg]
    have h1 : |s| ≤ |s - m ^ 2| + |m ^ 2| := by
      calc |s| = |(s - m ^ 2) + m ^ 2| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h2 : |m ^ 2| = |m| * |m| := by rw [abs_pow, sq]
    nlinarith [abs_nonneg m]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hc : (n : ℝ)⁻¹ * ∑ i, (y i - m) ^ 2 =
      (n : ℝ)⁻¹ * ∑ i, y i ^ 2 - 2 * m * ((n : ℝ)⁻¹ * ∑ i, y i) + m ^ 2 := by
    have : ∑ i, (y i - m) ^ 2 = ∑ i, y i ^ 2 - 2 * m * ∑ i, y i + n * m ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      exact congrArg₂ _ (congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => by ring)) rfl
    rw [this]
    field_simp
  rw [hc]
  have e : (n : ℝ)⁻¹ * ∑ i, y i ^ 2 - s =
      -((s - m ^ 2) - ((n : ℝ)⁻¹ * ∑ i, y i ^ 2 - 2 * m * ((n : ℝ)⁻¹ * ∑ i, y i) + m ^ 2)) +
        2 * m * ((n : ℝ)⁻¹ * ∑ i, y i - m) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_two]

/-- **Lemma 2.10.16** (vdV&W (2023), p. 286, first assertion), in the library's general form:
`‖ℙₙ − P‖_{𝓕²} → 0` in outer probability. Hypotheses: `𝓕 ⊆ L₂(P)` with `P f² ≤ M` for all `f`
and an integrable envelope `G` (needed to define the multiplier process in `ℓ^∞(𝓕)`); `ν` is a
law on `ℓ^∞(𝓕)` with marginals `N(0, Var_P f)` (e.g. the `P`-Brownian bridge); the conditional
laws of the Gaussian multiplier process
`𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` converge to `ν` in `d_BL` in outer probability (Theorem 2.9.6,
`tendsto_measure_dBL_multCondLaw`); and `𝓕` is Glivenko–Cantelli in outer probability.

The book's proof uses the uncentred process `n^{-1/2} ∑ ξᵢ δ_{Xᵢ}` and its limit (Brownian motion,
variance `P f²`); here the centered process of the library's Theorem 2.9.6 is used, giving
`ℙₙ(f − Pf)² → Var_P f` uniformly (`tendsto_measure_abs_sub_centeredSq`), and the uncentring
`ℙₙ f² − P f² = (ℙₙ(f − Pf)² − Var_P f) + 2 Pf (ℙₙ f − P f)` costs the Glivenko–Cantelli
hypothesis `hGC` (a consequence of the Donsker property). The bound `ℙₙ f² ≤ M` with high
probability of the book is not needed. The almost sure assertion under `P* F² < ∞` (second
sentence of the lemma) is not formalized; the in-mean assertion for `𝓖 − 𝓖` (countable
`IsDonskerL2` classes with `L₂(P)` envelopes) is `IsDonskerL2.isSqDevGCMean`
(`EmpiricalProcess.Donsker.LipschitzHypotheses`). -/
theorem tendsto_measure_abs_mean_sq_sub [IsProbabilityMeasure P]
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ} (hfM : ∀ f ∈ 𝓕, ∫ y, f y ^ 2 ∂P ≤ M)
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : ∀ f : 𝓕, ν.map (fun z => z f) = gaussianReal 0 (Var[(f : 𝒳 → ℝ); P]).toNNReal)
    (hdBL : ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (multCondLaw P hGi hG (gaussianReal 0 1)
      (fun i : Fin n => X i ω)) ν}) atTop (𝓝 0))
    (hGC : ∀ ε > 0, Tendsto (fun n : ℕ => μ {ω | ∃ f : 𝓕,
      ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, (f : 𝒳 → ℝ) (X i ω) - ∫ y, (f : 𝒳 → ℝ) y ∂P|}) atTop
      (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ => μ {ω | ∃ f : 𝓕,
      ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, (f : 𝒳 → ℝ) (X i ω) ^ 2 - ∫ y, (f : 𝒳 → ℝ) y ^ 2 ∂P|})
      atTop (𝓝 0) := by
  intro ε hε
  set M' := max M 0
  set B := ∫ y, |G y| ∂P
  have hM : 0 ≤ M' := le_max_right _ _
  have hB : 0 ≤ B := integral_nonneg fun y => abs_nonneg _
  have hvar : ∀ f : 𝓕, (Var[(f : 𝒳 → ℝ); P].toNNReal : ℝ) =
      ∫ y, (f : 𝒳 → ℝ) y ^ 2 ∂P - (∫ y, (f : 𝒳 → ℝ) y ∂P) ^ 2 := fun f => by
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), variance_eq_sub (hf2 f f.2)]
    rfl
  have hvM : ∀ f : 𝓕, (Var[(f : 𝒳 → ℝ); P].toNNReal : ℝ) ≤ M' := fun f => by
    rw [hvar f]
    linarith [hfM f f.2, sq_nonneg (∫ y, (f : 𝒳 → ℝ) y ∂P), le_max_left M 0]
  have hmB : ∀ f : 𝓕, |∫ y, (f : 𝒳 → ℝ) y ∂P| ≤ B := fun f =>
    (abs_integral_le_integral_abs).trans (integral_mono ((hf2 f f.2).integrable one_le_two).abs
      hGi.abs fun y => (hG f f.2 y).trans (le_abs_self _))
  have hc := tendsto_measure_abs_sub_centeredSq (X := X) (μ := μ) hGi hG
    (fun f : 𝓕 => Var[(f : 𝒳 → ℝ); P].toNNReal) hν hM hvM hdBL (ε / 2) (by positivity)
  have hB1 : 0 < 4 * (B + 1) := by positivity
  have hg := hGC (ε / (4 * (B + 1))) (by positivity)
  have hsum := hc.add hg
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n => zero_le) ?_
  refine Eventually.of_forall fun n => (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨f, hf⟩
  set m := ∫ y, (f : 𝒳 → ℝ) y ∂P
  set b := (n : ℝ)⁻¹ * ∑ i : Fin n, (f : 𝒳 → ℝ) (X i ω)
  have key := abs_mean_sq_sub_le (fun i : Fin n => (f : 𝒳 → ℝ) (X i ω)) m
    (∫ y, (f : 𝒳 → ℝ) y ^ 2 ∂P)
  rw [← hvar f] at key
  by_cases hA : ε / 2 < |(Var[(f : 𝒳 → ℝ); P].toNNReal : ℝ) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((f : 𝒳 → ℝ) (X i ω) - m) ^ 2|
  · exact Or.inl ⟨f, hA⟩
  · refine Or.inr ⟨f, ?_⟩
    push Not at hA
    have h1 : ε / 2 < 2 * |m| * |b - m| := by linarith
    have h2 : 2 * |m| * |b - m| ≤ 2 * (B + 1) * |b - m| :=
      mul_le_mul_of_nonneg_right (by linarith [hmB f]) (abs_nonneg _)
    rw [div_lt_iff₀ hB1]
    nlinarith

end Lemma21016

/-! ### Standard normal multipliers satisfy the hypotheses of Theorem 2.9.6 -/

section NormalMultipliers

/-- A law with a finite moment of order `r > 2` has `‖ξ‖_{2,1} < ∞` (Markov's inequality
`Q(|ξ| > t) ≤ E|ξ|^r / t^r` for `t > 1`). -/
theorem lorentzNorm_two_ne_top_of_integrable_rpow {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {r : ℝ} (hr : 2 < r) (hQ : Integrable (fun x : ℝ => |x| ^ r) Q) : lorentzNorm Q 2 ≠ ∞ := by
  set m := ∫ x, |x| ^ r ∂Q
  have hr0 : 0 < r := by linarith
  have hm : 0 ≤ m := integral_nonneg fun x => by positivity
  set g : ℝ → ℝ≥0∞ := fun t => (Ioc 0 1).indicator 1 t +
    ENNReal.ofReal √m * (Ioi 1).indicator (fun t : ℝ => ‖t ^ (-(r / 2))‖ₑ) t with hg
  have hgm : Measurable g := by
    refine (measurable_one.indicator measurableSet_Ioc).add
      (measurable_const.mul (Measurable.indicator ?_ measurableSet_Ioi))
    exact (measurable_id.pow_const _).eNorm
  have hpt : ∀ t ∈ Ioi (0 : ℝ), Q {x | t < |x|} ^ (2 : ℝ)⁻¹ ≤ g t := by
    intro t ht
    have ht0 : 0 < t := ht
    rcases le_or_gt t 1 with h1 | h1
    · refine (ENNReal.rpow_le_one prob_le_one (by norm_num)).trans (le_add_right ?_)
      rw [Set.indicator_of_mem (show t ∈ Ioc 0 1 from ⟨ht0, h1⟩), Pi.one_apply]
    · refine le_trans ?_ (le_add_left le_rfl)
      rw [Set.indicator_of_mem (show t ∈ Ioi 1 from h1),
        Real.eNorm_eq_ofReal (Real.rpow_nonneg ht0.le _)]
      have htr : 0 < t ^ r := Real.rpow_pos_of_pos ht0 r
      have hmk : Q.real {x | t ^ r ≤ |x| ^ r} ≤ m / t ^ r := by
        rw [le_div_iff₀ htr, mul_comm]
        exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x => by positivity)
          hQ _
      have hsub : {x : ℝ | t < |x|} ⊆ {x | t ^ r ≤ |x| ^ r} := fun x hx =>
        Real.rpow_le_rpow ht0.le (le_of_lt (show t < |x| from hx)) hr0.le
      have h2 : Q.real {x | t < |x|} ≤ m / t ^ r := (measureReal_mono hsub).trans hmk
      rw [← ofReal_measureReal (measure_ne_top _ _),
        ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num),
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc Q.real {x | t < |x|} ^ (2 : ℝ)⁻¹ ≤ (m / t ^ r) ^ (2 : ℝ)⁻¹ :=
            Real.rpow_le_rpow measureReal_nonneg h2 (by norm_num)
        _ = √m * t ^ (-(r / 2)) := by
            rw [Real.div_rpow hm htr.le, ← Real.rpow_mul ht0.le, Real.rpow_neg ht0.le,
              div_eq_mul_inv, Real.sqrt_eq_rpow, show (1 : ℝ) / 2 = 2⁻¹ by norm_num,
              show r * 2⁻¹ = r / 2 by ring]
  have hfin : ∫⁻ t in Ioi (1 : ℝ), ‖t ^ (-(r / 2))‖ₑ < ∞ :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(r / 2) < -1) one_pos).2
  refine ne_top_of_le_ne_top ?_
    ((setLIntegral_mono hgm hpt).trans (setLIntegral_le_lintegral _ _))
  rw [hg, lintegral_add_left (measurable_one.indicator measurableSet_Ioc),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator measurableSet_Ioi, lintegral_indicator_one measurableSet_Ioc,
    Real.volume_Ioc]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne⟩

/-- Standard normal multipliers satisfy `‖ξ‖_{2,1} < ∞` (the moment hypothesis of the library's
Theorem 2.9.6). -/
theorem lorentzNorm_gaussianReal_ne_top : lorentzNorm (gaussianReal 0 1) 2 ≠ ∞ := by
  refine lorentzNorm_two_ne_top_of_integrable_rpow (r := 4) (by norm_num) ?_
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)).integrable_norm_rpow
    (by norm_num) (by norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp

end NormalMultipliers

/-! ### Lemma 2.10.16 under the hypotheses of the library's Theorem 2.9.6 -/

section Corollary

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- A law on `ℓ^∞(𝓕)` whose finite-dimensional marginals are `N(0, cov(f(X₀), g(X₀)))` has
one-dimensional marginals `N(0, Var_P f)`. -/
theorem map_eval_eq_gaussianReal_of_marginals (hX0 : Measurable (X 0)) {P : Measure 𝒳}
    (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)} (hf2 : ∀ f ∈ 𝓕, MemLp (f ∘ X 0) 2 μ)
    (hfm : ∀ f ∈ 𝓕, Measurable f) {ν : Measure (LInf 𝓕)}
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (f : 𝓕) : ν.map (fun z => z f) = gaussianReal 0 (Var[(f : 𝒳 → ℝ); P]).toNNReal := by
  set φ : Fin 1 → 𝓕 := fun _ => f
  have hS : (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)).PosSemidef :=
    posSemidef_empiricalCovMatrix fun _ => hf2 f f.2
  have hcomp : (fun z : LInf 𝓕 => z f) =
      (fun v : EuclideanSpace ℝ (Fin 1) => v 0) ∘ coordVec φ := by
    funext z; simp [coordVec, φ]
  rw [hcomp, ← Measure.map_map (by fun_prop) (continuous_coordVec φ).measurable, hνm 1 φ,
    (measurePreserving_eval_multivariateGaussian hS).map_eq]
  have h00 : (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)) 0 0 = Var[(f : 𝒳 → ℝ); P] := by
    simp only [empiricalCovMatrix, Matrix.of_apply, φ]
    rw [covariance_self ((hfm f f.2).comp hX0).aemeasurable, ← hP,
      variance_map (hfm f f.2).aemeasurable hX0.aemeasurable]
  rw [h00]
  rfl

omit [IsProbabilityMeasure μ] in
/-- The Glivenko–Cantelli hypothesis in the norm form `n^{-1/2} ‖𝔾ₙ‖_𝓕 → 0` (as supplied by
`tendsto_measure_inv_sqrt_mul_norm_lt` from asymptotic tightness) gives the coordinatewise form
`sup_f |ℙₙ f − P f| → 0` used in `tendsto_measure_abs_mean_sq_sub`. -/
theorem tendsto_measure_exists_abs_mean_sub {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hGC : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ => μ {ω | a < (√(n : ℝ))⁻¹ *
      ‖empProcLInf P hGi hG (fun i : Fin n => X i ω)‖}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ => μ {ω | ∃ f : 𝓕,
      ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, (f : 𝒳 → ℝ) (X i ω) - ∫ y, (f : 𝒳 → ℝ) y ∂P|}) atTop
      (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hGC ε hε)
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measure_mono fun ω ⟨f, hf⟩ => ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (√(n : ℝ))⁻¹ * empProcLInf P hGi hG (fun i : Fin n => X i ω) f =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (f : 𝒳 → ℝ) (X i ω) - ∫ y, (f : 𝒳 → ℝ) y ∂P := by
    rw [empProcLInf_apply, empProc, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hn0.le,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
  have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero
    (empProcLInf P hGi hG (fun i : Fin n => X i ω)) f
  rw [Real.norm_eq_abs] at hle
  show ε < _
  calc ε < |(√(n : ℝ))⁻¹ * empProcLInf P hGi hG (fun i : Fin n => X i ω) f| := by rwa [he]
    _ ≤ (√(n : ℝ))⁻¹ * ‖empProcLInf P hGi hG (fun i : Fin n => X i ω)‖ := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- **Lemma 2.10.16** (vdV&W (2023), p. 286, first assertion) under the hypotheses of the
library's conditional multiplier CLT (`tendsto_measure_dBL_multCondLaw`, Theorem 2.9.6, with
standard normal multipliers): i.i.d. data with law `P`, a pointwise measurable class with an
envelope `G ∈ L₂(P)`, finite `L₂(P)`-nets, the Rademacher equicontinuity `hrad`, a limit law `ν`
with the Brownian-bridge marginals and uniformly continuous paths, and the Glivenko–Cantelli
property `n^{-1/2} ‖𝔾ₙ‖_𝓕 → 0` in outer probability. Then `‖ℙₙ − P‖_{𝓕²} → 0` in outer
probability. All these hypotheses follow from the Donsker property of `𝓕` (see
`exists_weakConv_and_tendsto_measure_dBL_multCondLaw`), except the envelope `G ∈ L₂(P)`: this is
the moment condition of the lemma's second sentence, stronger than the book's `‖P‖_𝓕 < ∞`. -/
theorem tendsto_measure_abs_mean_sq_sub_of_multiplierCLT (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε)
    (hGC : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ => μ {ω | a < (√(n : ℝ))⁻¹ *
      ‖empProcLInf P (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)‖}) atTop
      (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ => μ {ω | ∃ f : 𝓕,
      ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, (f : 𝒳 → ℝ) (X i ω) ^ 2 - ∫ y, (f : 𝒳 → ℝ) y ^ 2 ∂P|})
      atTop (𝓝 0) := by
  have hf2 : ∀ f ∈ 𝓕, MemLp (f ∘ X 0) 2 μ := fun f hf => by
    subst hP
    exact (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 f hf) (hG f hf)).2
  have hνm' : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ x, x ^ 2 ∂gaussianReal 0 1) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)) := by
    intro k φ
    have h2 : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
    have h1 := variance_eq_sub h2
    have h0 : ∫ x, id x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
    rw [variance_id_gaussianReal, h0] at h1
    have h3 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using h1.symm
    rw [h3, one_smul, hνm]
  have hdBL := tendsto_measure_dBL_multCondLaw hX hind hid hP hpm hG2 hG hnet hrad
    (gaussianReal 0 1) integral_id_gaussianReal lorentzNorm_gaussianReal_ne_top hνm' hνc
  have hf2P : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hG2.of_le (hpm.1 f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  have hfM : ∀ f ∈ 𝓕, ∫ y, f y ^ 2 ∂P ≤ ∫ y, G y ^ 2 ∂P := fun f hf =>
    integral_mono (hf2P f hf).integrable_sq hG2.integrable_sq fun y => by
      have h0 := abs_nonneg (f y)
      dsimp only
      rw [← sq_abs]
      exact pow_le_pow_left₀ h0 (hG f hf y) 2
  exact tendsto_measure_abs_mean_sq_sub hf2P hfM (hG2.integrable one_le_two) hG
    (map_eval_eq_gaussianReal_of_marginals (hX 0) hP hf2 hpm.1 hνm) hdBL
    (tendsto_measure_exists_abs_mean_sub _ hG hGC)

/-- **Lemma 2.10.16** (vdV&W (2023), p. 286, first assertion) **for Donsker classes** in the
library's form (as in `exists_weakConv_and_tendsto_measure_dBL_multCondLaw`): i.i.d. data with
law `P`, `𝓕` pointwise measurable with an envelope `G ∈ L₂(P)`, finite `L₂(P)`-nets at every
radius and asymptotically equicontinuous empirical process (`haec`). Then `𝓕² = {f² : f ∈ 𝓕}`
is Glivenko–Cantelli in outer probability: `P*(‖ℙₙ − P‖_{𝓕²} > ε) → 0`. The envelope
`G ∈ L₂(P)` (the moment condition of the lemma's second sentence) is stronger than the book's
hypothesis `‖P‖_𝓕 < ∞` for the first assertion. -/
theorem tendsto_measure_abs_mean_sq_sub_of_donsker (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    ∀ ε > 0, Tendsto (fun n : ℕ => μ {ω | ∃ f : 𝓕,
      ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, (f : 𝒳 → ℝ) (X i ω) ^ 2 - ∫ y, (f : 𝒳 → ℝ) y ^ 2 ∂P|})
      atTop (𝓝 0) := by
  subst hP
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)) := fun f hf =>
    (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 f hf) (hG f hf)).1
  obtain ⟨ν, hνp, -, hw, hmarg⟩ := exists_weakConv_empProcLInf hX hind hid hpm.1
    (hG2.integrable one_le_two) hG hf2 hnet haec
  have : IsProbabilityMeasure ν := hνp
  have hradΩ := exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hind hid hpm hG2 hG haec
  have hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) y
        ∂(Measure.pi fun _ : Fin k => μ.map (X 0)) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, K₀, hK⟩ := hradΩ ε hε
    refine ⟨δ, hδ, K₀, fun k hk => le_trans ?_ (hK k hk)⟩
    rw [← map_fun_eq_pi hX hind hid (g := fun i : Fin k => (i : ℕ)) Fin.val_injective]
    exact lintegral_map_le _ (measurable_pi_iff.2 fun i : Fin k => hX i).aemeasurable
  have hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)) :=
    fun k φ => map_coordVec_eq (hmarg k φ)
  have hνc := ae_uniformContinuous_empProcLInf_limit (hG2.integrable one_le_two) hG hf2 haec hw
  have hat := asymptoticallyTight_empProcLInf hX hind hid hpm.1 (hG2.integrable one_le_two) hG
    hf2 hnet haec
  exact tendsto_measure_abs_mean_sq_sub_of_multiplierCLT hX hind hid rfl hpm hG2 hG hnet hrad
    hνm hνc (fun a ha => tendsto_measure_inv_sqrt_mul_norm_lt hat ha)

/-- **Lemma 2.10.16 for `L₂`-Donsker classes** on the canonical space `(𝒳^∞, P^∞)`: if
`IsDonskerL2 P 𝓕`, `𝓕` is pointwise measurable and has an envelope in `L₂(P)`, then `𝓕²` is
Glivenko–Cantelli in outer probability. -/
theorem tendsto_measure_abs_mean_sq_sub_of_isDonskerL2 {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∀ ε > 0, Tendsto (fun n : ℕ => canonLaw P {ω | ∃ f : 𝓕,
      ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, (f : 𝒳 → ℝ) (canonSample i ω) ^ 2 -
        ∫ y, (f : 𝒳 → ℝ) y ^ 2 ∂P|}) atTop (𝓝 0) :=
  tendsto_measure_abs_mean_sq_sub_of_donsker measurable_canonSample (iIndepFun_canonSample P)
    (identDistrib_canonSample P) (map_canonSample P 0) hpm hG2 hG hD.2.1 hD.2.2

end Corollary

/-! ### Inequality (2.10.20) for finite index sets -/

section Ineq21020

open GaussianApprox GaussianComparison GaussianConcentration LipschitzGaussian
open scoped Matrix

variable {κ : Type*} [Fintype κ] {p : ℕ}

/-- The increment matrix `(Aⱼₖ − A_{i₀ k})ⱼₖ`, whose Gaussian vector is `(Aξ)ⱼ − (Aξ)_{i₀}`. -/
def incrMatrix (A : Matrix (Fin p) κ ℝ) (i₀ : Fin p) : Matrix (Fin p) κ ℝ :=
  Matrix.of fun j k => A j k - A i₀ k

theorem incrMatrix_mulVec (A : Matrix (Fin p) κ ℝ) (i₀ : Fin p) (x : κ → ℝ) (j : Fin p) :
    (incrMatrix A i₀ *ᵥ x) j = (A *ᵥ x) j - (A *ᵥ x) i₀ := by
  simp only [incrMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib]

/-- `maxⱼ |(Aξ)ⱼ − (Aξ)_{i₀}|` as the maximum of the Gaussian vector of the stacked increment
matrix. -/
theorem vmax_stackNeg_incrMatrix_mulVec [NeZero p] (A : Matrix (Fin p) κ ℝ) (i₀ : Fin p)
    (x : κ → ℝ) :
    vmax (stackNeg (incrMatrix A i₀) *ᵥ x) = vmax fun j => |(A *ᵥ x) j - (A *ᵥ x) i₀| := by
  rw [vmax_stackNeg_mulVec]
  simp only [incrMatrix_mulVec]

/-- **Lemma 2.10.18** for finite Gaussian vectors with **nonnegative** scale bounds `σᵢ ≥ 0`
(the library's `exists_lintegral_sup_vmax_le` assumes `σᵢ > 0`): apply it with `σᵢ + ε` and let
`ε ↓ 0`. The constant `K` is the one of `exists_lintegral_sup_vmax_le`. -/
theorem exists_lintegral_sup_vmax_le_of_nonneg :
    ∃ K : ℝ≥0, ∀ {κ : Type*} [Fintype κ] {ι : Type*} (I : Finset ι) (p : ι → ℕ)
      [∀ i, NeZero (p i)] (A : (i : ι) → Matrix (Fin (p i)) κ ℝ) (σ : ι → ℝ),
      (∀ i ∈ I, 0 ≤ σ i) → (∀ i ∈ I, ∀ j, ∑ k, A i j k ^ 2 ≤ σ i ^ 2) →
      ∫⁻ ω, I.sup (fun i => ENNReal.ofReal (vmax (A i *ᵥ ω))) ∂gaussPi κ ≤
        K * (I.sup (fun i => ∫⁻ ω, ENNReal.ofReal (vmax (A i *ᵥ ω)) ∂gaussPi κ) +
          ENNReal.ofReal (Real.sqrt (Real.log I.card)) *
            I.sup (fun i => ENNReal.ofReal (σ i))) := by
  obtain ⟨K, hK⟩ := exists_lintegral_sup_vmax_le
  refine ⟨K, fun {κ} _ {ι} I p _ A σ hσ hA => ?_⟩
  set E := I.sup (fun i => ∫⁻ ω, ENNReal.ofReal (vmax (A i *ᵥ ω)) ∂gaussPi κ)
  set S := I.sup (fun i => ENNReal.ofReal (σ i))
  set s := ENNReal.ofReal (Real.sqrt (Real.log I.card))
  set c : ℝ := ((K : ℝ≥0∞) * s).toReal
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hcs : (K : ℝ≥0∞) * s = ENNReal.ofReal c :=
    (ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)).symm
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  set ε : ℝ := δ / (c + 1)
  have hε : 0 < ε := div_pos (by exact_mod_cast hδ) (by linarith)
  have h := hK I p A (fun i => σ i + ε) (fun i hi => by linarith [hσ i hi])
    (fun i hi j => (hA i hi j).trans (pow_le_pow_left₀ (hσ i hi) (by linarith) 2))
  have hS : I.sup (fun i => ENNReal.ofReal (σ i + ε)) ≤ S + ENNReal.ofReal ε := by
    refine Finset.sup_le fun i hi => ?_
    rw [ENNReal.ofReal_add (hσ i hi) hε.le]
    exact add_le_add (Finset.le_sup (f := fun i => ENNReal.ofReal (σ i)) hi) le_rfl
  have hcε : ENNReal.ofReal c * ENNReal.ofReal ε ≤ δ := by
    rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [(NNReal.coe_pos.2 hδ).le]
  calc _ ≤ (K : ℝ≥0∞) * (E + s * I.sup (fun i => ENNReal.ofReal (σ i + ε))) := h
    _ ≤ (K : ℝ≥0∞) * (E + s * (S + ENNReal.ofReal ε)) := by gcongr
    _ = (K : ℝ≥0∞) * (E + s * S) + (K : ℝ≥0∞) * s * ENNReal.ofReal ε := by ring
    _ ≤ (K : ℝ≥0∞) * (E + s * S) + δ := by rw [hcs]; gcongr

/-- **Inequality (2.10.20)** (vdV&W (2023), p. 288) for finite index sets: there is a universal
`K` such that for finitely many blocks `i ∈ I` of a Gaussian process `Hₙ(f) = (A⁽ⁱ⁾ ξ)_f`
(`f` ranging over a finite set `Fin pᵢ` with anchor `hᵢ = i₀ᵢ`, `ξ ~ N(0, I)`) whose increments
`Hₙ(f) − Hₙ(hᵢ)` have standard deviations at most `σᵢ ≥ 0`,
`E maxᵢ max_f |Hₙ(f) − Hₙ(hᵢ)| ≤ K (maxᵢ E max_f |Hₙ(f) − Hₙ(hᵢ)| + √(log |I|) maxᵢ σᵢ)`.
It is Lemma 2.10.18 (`exists_lintegral_sup_vmax_le_of_nonneg`) for the stacked increment matrices
`(A⁽ⁱ⁾ − A⁽ⁱ⁾_{hᵢ}; −(A⁽ⁱ⁾ − A⁽ⁱ⁾_{hᵢ}))`. In the book `σᵢ = sup_{f ∈ Hᵢ} ‖φ∘f − φ∘hᵢ‖ₙ`. -/
theorem exists_lintegral_sup_vmax_abs_sub_le :
    ∃ K : ℝ≥0, ∀ {κ : Type*} [Fintype κ] {ι : Type*} (I : Finset ι) (p : ι → ℕ)
      [∀ i, NeZero (p i)] (A : (i : ι) → Matrix (Fin (p i)) κ ℝ) (i₀ : (i : ι) → Fin (p i))
      (σ : ι → ℝ),
      (∀ i ∈ I, 0 ≤ σ i) → (∀ i ∈ I, ∀ j, ∑ k, (A i j k - A i (i₀ i) k) ^ 2 ≤ σ i ^ 2) →
      ∫⁻ ω, I.sup (fun i => ENNReal.ofReal
          (vmax fun j => |(A i *ᵥ ω) j - (A i *ᵥ ω) (i₀ i)|)) ∂gaussPi κ ≤
        K * (I.sup (fun i => ∫⁻ ω, ENNReal.ofReal
            (vmax fun j => |(A i *ᵥ ω) j - (A i *ᵥ ω) (i₀ i)|) ∂gaussPi κ) +
          ENNReal.ofReal (Real.sqrt (Real.log I.card)) *
            I.sup (fun i => ENNReal.ofReal (σ i))) := by
  obtain ⟨K, hK⟩ := exists_lintegral_sup_vmax_le_of_nonneg
  refine ⟨K, fun {κ} _ {ι} I p _ A i₀ σ hσ hA => ?_⟩
  have : ∀ i, NeZero (p i + p i) := fun i => ⟨by have := NeZero.ne (p i); omega⟩
  have h := hK I (fun i => p i + p i) (fun i => stackNeg (incrMatrix (A i) (i₀ i))) σ hσ
    (fun i hi j => sum_stackNeg_sq_le _ (fun j => by
      simpa only [incrMatrix, Matrix.of_apply] using hA i hi j) j)
  simp only [vmax_stackNeg_incrMatrix_mulVec] at h
  exact h

/-- **Inequality (2.10.20) combined with the Slepian step** (vdV&W (2023), p. 288, the display
after "Make this substitution"), for finite index sets: if moreover the increments of each
block are dominated by those of a second Gaussian process `Gₙ(f) = (B⁽ⁱ⁾ η)_f`
(`E(Hₙ(f) − Hₙ(g))² ≤ E(Gₙ(f) − Gₙ(g))²`, as given by the Lipschitz condition (2.10.7)), then
`E maxᵢ max_f |Hₙ(f) − Hₙ(hᵢ)| ≤ K (maxᵢ 2 E max_f |Gₙ(f) − Gₙ(hᵢ)| + √(log |I|) maxᵢ σᵢ)`,
with the universal `K` of `exists_lintegral_sup_vmax_abs_sub_le`. -/
theorem exists_lintegral_sup_vmax_abs_sub_le_slepian :
    ∃ K : ℝ≥0, ∀ {κ : Type*} [Fintype κ] {κ' : Type*} [Fintype κ'] {ι : Type*} (I : Finset ι)
      (p : ι → ℕ) [∀ i, NeZero (p i)] (A : (i : ι) → Matrix (Fin (p i)) κ ℝ)
      (B : (i : ι) → Matrix (Fin (p i)) κ' ℝ) (i₀ : (i : ι) → Fin (p i)) (σ : ι → ℝ),
      (∀ i ∈ I, 0 ≤ σ i) → (∀ i ∈ I, ∀ j, ∑ k, (A i j k - A i (i₀ i) k) ^ 2 ≤ σ i ^ 2) →
      (∀ i ∈ I, ∀ j l, ∑ k, (A i j k - A i l k) ^ 2 ≤ ∑ k, (B i j k - B i l k) ^ 2) →
      ∫⁻ ω, I.sup (fun i => ENNReal.ofReal
          (vmax fun j => |(A i *ᵥ ω) j - (A i *ᵥ ω) (i₀ i)|)) ∂gaussPi κ ≤
        K * (I.sup (fun i => ENNReal.ofReal (2 * ∫ η, vmax
            (fun j => |(B i *ᵥ η) j - (B i *ᵥ η) (i₀ i)|) ∂gaussPi κ')) +
          ENNReal.ofReal (Real.sqrt (Real.log I.card)) *
            I.sup (fun i => ENNReal.ofReal (σ i))) := by
  obtain ⟨K, hK⟩ := exists_lintegral_sup_vmax_abs_sub_le
  refine ⟨K, fun {κ} _ {κ'} _ {ι} I p _ A B i₀ σ hσ hA hAB => ?_⟩
  refine (hK I p A i₀ σ hσ hA).trans ?_
  gcongr with i hi
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_vmax_abs_sub (A i) (i₀ i))
    (ae_of_all _ fun ω => (abs_nonneg ((A i *ᵥ ω) (i₀ i) - (A i *ᵥ ω) (i₀ i))).trans
      (le_vmax (fun j => |(A i *ᵥ ω) j - (A i *ᵥ ω) (i₀ i)|) (i₀ i)))]
  exact ENNReal.ofReal_le_ofReal (integral_vmax_abs_sub_le (A i) (B i) (hAB i hi) (i₀ i))

end Ineq21020

/-! ### Non-vacuity checks -/

section Examples

open GaussianApprox GaussianComparison
open scoped Matrix

/-- Problem 2.10.2 gives a positive lower bound: `d_BL(N(0, 1), N(0, 0)) ≥ K₁ > 0`. -/
example : 0 < dBL (gaussianReal 0 1) (gaussianReal 0 0) := by
  have h := gaussDBLConst_mul_abs_sub_le_dBL (M := 1) one_pos (a := 1) (b := 0)
    (by norm_num) (by norm_num)
  have hK := gaussDBLConst_pos 1
  simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, abs_one, mul_one] at h
  linarith

/-- Lemma 2.10.16 applies to the rational half-line indicators `1{x ≥ q}` under any law `P` on
`ℝ` (an `L₂`-Donsker class by the bracketing theorem). -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∀ ε > 0, Tendsto (fun n : ℕ => canonLaw P {ω | ∃ f : ratHalfLineClass,
      ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, (f : ℝ → ℝ) (canonSample i ω) ^ 2 -
        ∫ y, (f : ℝ → ℝ) y ^ 2 ∂P|}) atTop (𝓝 0) := by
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
  exact tendsto_measure_abs_mean_sq_sub_of_isDonskerL2 (isDonskerL2_of_l2Bracketing hm hJ) hpm
    (memLp_const 1) ratHalfLineClass_le_one

/-- The one-sided bound of Problem 2.10.2 with an unbounded second variance:
`d_BL(N(0, 1), N(0, 100)) ≥ K₂ min(99, 1) = K₂ > 0`. -/
example : 0 < dBL (gaussianReal 0 1) (gaussianReal 0 100) := by
  have h := gaussDBLConst_mul_min_le_dBL (M := 1) zero_le_one (a := 1) (b := 100) (by norm_num)
  have hK := gaussDBLConst_pos (1 + 1)
  have h1 : min |((1 : ℝ≥0) : ℝ) - ((100 : ℝ≥0) : ℝ)| 1 = 1 := by norm_num
  rw [h1, mul_one] at h
  linarith

/-- Lemma 2.10.16 for a class with `f² ≠ f`: the ramps `x ↦ min(max(x − q, 0), 1)`, `q ∈ ℚ`,
under any law `P` on `ℝ` (bounded monotone, hence `L₂`-Donsker by the bracketing theorem). -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∀ ε > 0, Tendsto (fun n : ℕ => canonLaw P {ω | ∃ f : range (fun q : ℚ =>
      fun x : ℝ => min (max (x - q) 0) 1),
      ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, (f : ℝ → ℝ) (canonSample i ω) ^ 2 -
        ∫ y, (f : ℝ → ℝ) y ^ 2 ∂P|}) atTop (𝓝 0) := by
  set C := range (fun q : ℚ => fun x : ℝ => min (max (x - q) 0) 1)
  have hm : ∀ f ∈ C, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact (by fun_prop : Continuous fun x : ℝ => min (max (x - q) 0) 1).measurable
  have hpm : IsPointwiseMeasurable C :=
    ⟨hm, C, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have hsub : C ⊆ monotoneUnitClass := by
    rintro _ ⟨q, rfl⟩
    refine ⟨Or.inl fun a b hab => ?_, fun x => ⟨le_min (le_max_right _ _) zero_le_one,
      min_le_right _ _⟩⟩
    exact min_le_min_right 1 (max_le_max_right 0 (by linarith))
  have hG : ∀ f ∈ C, ∀ z, |f z| ≤ (fun _ => (1 : ℝ)) z := by
    rintro _ ⟨q, rfl⟩ z
    rw [abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
    exact min_le_right _ _
  have hJ : l2BracketingIntegral P 1 C ≠ ⊤ :=
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set hsub)
  have : Nonempty C := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  exact tendsto_measure_abs_mean_sq_sub_of_isDonskerL2 (isDonskerL2_of_l2Bracketing hm hJ) hpm
    (memLp_const 1) hG

/-- Satisfiability check for (2.10.20) with the Slepian step (it only checks that the
hypotheses can be met): two blocks, each the process `(1/2) Z` on three i.i.d. normals anchored
at `0`, compared with `Z`. -/
example : ∃ K : ℝ≥0,
    ∫⁻ ω, (Finset.univ : Finset (Fin 2)).sup (fun _ => ENNReal.ofReal
        (vmax fun j => |(((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ω) j -
          (((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ω) 0|)) ∂gaussPi (Fin 3) ≤
      K * ((Finset.univ : Finset (Fin 2)).sup (fun _ => ENNReal.ofReal (2 * ∫ η, vmax
          (fun j => |((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ η) j -
            ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ η) 0|) ∂gaussPi (Fin 3))) +
        ENNReal.ofReal (Real.sqrt (Real.log (Finset.univ : Finset (Fin 2)).card)) *
          (Finset.univ : Finset (Fin 2)).sup (fun _ => ENNReal.ofReal 1)) := by
  obtain ⟨K, hK⟩ := exists_lintegral_sup_vmax_abs_sub_le_slepian
  refine ⟨K, hK (κ := Fin 3) (κ' := Fin 3) Finset.univ (fun _ => 3)
    (fun _ => (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (fun _ => 1) (fun _ => 0)
    (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ j => ?_) (fun _ _ j l => ?_)⟩
  · fin_cases j <;> simp [Matrix.one_apply, Fin.sum_univ_three] <;> norm_num
  · by_cases hjl : j = l
    · subst hjl; simp
    · rw [sum_sq_sub_smul_one _ hjl]
      have := sum_sq_sub_smul_one (N := 3) 1 hjl
      simp only [one_smul] at this
      rw [this]; norm_num

end Examples

end LipschitzGaussianization
end EmpiricalProcess
