/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.LpSemimetric
import EmpiricalProcess.Weak.TightnessSemimetric
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian limits in `ℓ^∞(T)`: Example 1.5.10

van der Vaart and Wellner (2023), Example 1.5.10 (pp. 39–40). For a Gaussian process `X` with
intrinsic semimetrics `ρ_p(s, t) = (E|X(s) − X(t)|^p)^{1/(p ∨ 1)}` (`lpSemimetric`, p. 37), a net
`Xα` in `ℓ^∞(T)` converges weakly to (a tight version of) `X` iff, for some (and then all)
`p > 0`, the marginals converge, `Xα` is asymptotically uniformly `ρ_p`-equicontinuous in
probability and `T` is `ρ_p`-totally bounded. The book reduces the necessity to the claim that
a Gaussian process in `ℓ^∞(T)` is tight iff `T` is `ρ_p`-totally bounded and almost all paths
are uniformly `ρ_p`-continuous, and that to the fact that for a Gaussian process with uniformly
`ρ`-continuous paths `t ↦ X(t)` is uniformly `ρ`-continuous in `p`-th mean.

## Main declarations

* `tendsto_lintegral_enorm_rpow_gaussianReal`: if `N(mᵢ, vᵢ)(|x| ≥ η) → 0` for every `η > 0`
  (along any filter), then `∫ |x|^p dN(mᵢ, vᵢ) → 0` for every `p > 0`
  (with `tendsto_mean_of_gaussianReal`, `tendsto_sqrt_var_of_gaussianReal`).
* `HasGaussianIncrements`: the law of every increment `z(s) − z(t)` is normal.
* `HasGaussianIncrements.meanUCForPathUC`: **the key step of Example 1.5.10** (condition (ii) of
  Lemma 1.5.9), without tightness.
* `HasGaussianIncrements.totallyBoundedLpPaths`, `HasGaussianIncrements.isTight_iff`: **the
  tightness criterion of Example 1.5.10**, for each fixed `p > 0`.
* `HasGaussianIncrements.weakConv_iff`: **Example 1.5.10**, the weak convergence criterion.
* `isSeparable_setOf_uniformContinuous_of_nets`, `isTight_of_nets_of_ae_uniformContinuous`,
  `TotallyBoundedLpPaths.isTight`: tightness from finite nets and uniformly continuous paths, for
  an arbitrary `d : T → T → [0, ∞]` (the "if" half of the criterion; no Gaussianity).
* `asymptoticallyEquicontinuous_of_weakConv_of_ae`: Addendum 1.5.8, second statement, for an
  arbitrary `d : T → T → [0, ∞]`.
* `gaussianLine`, `hasGaussianIncrements_gaussianLine`, `isTight_gaussianLine`,
  `totallyBoundedLpPaths_gaussianLine`: the law of `x • a`, `x ∼ N(0, 1)`, satisfies the
  hypotheses (non-vacuity).

## Deviations

* The Gaussian hypothesis is only that every increment `z(s) − z(t)` has a (possibly degenerate)
  normal law (`HasGaussianIncrements`); the law of a Gaussian process has this property.
* The limit is a tight Borel law `ν` on `ℓ^∞(T)`; the book starts from a Gaussian process and
  asserts the existence of a tight version. **The existence of a tight version is not
  formalized**: `HasGaussianIncrements.weakConv_iff` and `HasGaussianIncrements.isTight_iff`
  assume a Borel law on `ℓ^∞(T)` (tight, for `weakConv_iff`). By
  `HasGaussianIncrements.isTight_iff`, a law with Gaussian increments is tight exactly when
  condition (i) of Lemma 1.5.9 holds for one (equivalently, every) `p > 0`, which is the
  book's displayed tightness claim.
* The book shows `E|X(sₙ) − X(tₙ)|^p → 0` through characteristic functions ("the mean and
  variance of `X(sₙ) − X(tₙ)` converge to zero"). Here convergence in probability of normal
  variables to zero is shown to force the means and standard deviations to zero by two
  elementary mass bounds (`gaussianReal_abs_lt_le_half`, `gaussianReal_abs_lt_le`), and the
  moments are bounded by `2^p (|m|^p + σ^p E|N(0, 1)|^p)`. No tightness and no total boundedness
  is needed for this step (`HasGaussianIncrements.meanUCForPathUC`).
* The weak convergence criterion is stated for each fixed `p > 0`, with `T` nonempty and the
  index filter nontrivial; the semimetric `ρ_p` is `[0, ∞]`-valued, so equicontinuity and total
  boundedness are stated with `[0, ∞]`-valued radii.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### Real Gaussian laws that concentrate near zero -/

section RealGaussian

/-- A real Gaussian law is the image of the standard normal law under `y ↦ m + √v · y`. -/
theorem gaussianReal_eq_map_std (m : ℝ) (v : ℝ≥0) :
    gaussianReal m v = (gaussianReal 0 1).map (fun y => m + Real.sqrt v * y) := by
  have h1 : (gaussianReal 0 1).map (fun y => Real.sqrt v * y) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      simp [Real.sq_sqrt v.coe_nonneg]
  have h2 : (fun y => m + Real.sqrt v * y) = (fun x => m + x) ∘ (fun y => Real.sqrt v * y) := rfl
  rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), h1, gaussianReal_map_const_add,
    zero_add]

/-- Half of the standard normal mass lies on each side of zero: `N(0, 1)((−∞, 0)) ≤ 1/2`. -/
theorem gaussianReal_Iio_zero_le : gaussianReal 0 1 (Iio 0) ≤ 2⁻¹ := by
  have hsymm : gaussianReal 0 1 (Ioi 0) = gaussianReal 0 1 (Iio 0) := by
    have h := congrArg (fun ν : Measure ℝ => ν (Iio 0)) (gaussianReal_map_neg (μ := 0) (v := 1))
    simp only [neg_zero] at h
    rw [← h, Measure.map_apply (by fun_prop) measurableSet_Iio]
    congr 1
    ext x
    simp
  have hsum : gaussianReal 0 1 (Iio 0) + gaussianReal 0 1 (Ioi 0) ≤ 1 := by
    rw [← measure_union (s₁ := Iio (0 : ℝ)) (s₂ := Ioi 0)
      (Set.disjoint_left.2 fun x (hx : x < 0) (hx' : 0 < x) => (lt_asymm hx hx').elim)
      measurableSet_Ioi]
    exact prob_le_one
  rw [hsymm, ← two_mul] at hsum
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  exact hsum

/-- The standard normal density is at most one. -/
theorem gaussianPDF_zero_one_le (y : ℝ) : gaussianPDF 0 1 y ≤ 1 := by
  rw [gaussianPDF_def, ENNReal.ofReal_le_one, gaussianPDFReal_def]
  have h1 : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
    simp only [NNReal.coe_one, mul_one]
    linarith [Real.two_le_pi]
  have h2 : Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (y - 0) ^ 2 := sq_nonneg _
    simp only [NNReal.coe_one, mul_one]
    linarith
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

/-- The standard normal law of a set is at most its Lebesgue measure. -/
theorem gaussianReal_zero_one_le_volume (s : Set ℝ) : gaussianReal 0 1 s ≤ volume s := by
  rw [gaussianReal_apply 0 one_ne_zero s]
  calc ∫⁻ x in s, gaussianPDF 0 1 x ≤ ∫⁻ _ in s, 1 := lintegral_mono gaussianPDF_zero_one_le
    _ = volume s := by rw [setLIntegral_const, one_mul]

/-- A Gaussian law whose mean is at least `η` in absolute value gives mass at most `1/2` to
`{|x| < η}`. -/
theorem gaussianReal_abs_lt_le_half {m η : ℝ} (v : ℝ≥0) (hm : η ≤ |m|) :
    gaussianReal m v {x | |x| < η} ≤ 2⁻¹ := by
  rw [gaussianReal_eq_map_std, Measure.map_apply (by fun_prop)
    (measurableSet_lt (by fun_prop) measurable_const)]
  set σ := Real.sqrt v
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  rcases le_total 0 m with h0 | h0
  · rw [abs_of_nonneg h0] at hm
    refine (measure_mono fun y hy => ?_).trans gaussianReal_Iio_zero_le
    simp only [mem_preimage, mem_ofPred_eq] at hy
    have := (abs_lt.1 hy).2
    show y < 0
    by_contra hy0
    push Not at hy0
    nlinarith [mul_nonneg hσ hy0]
  · rw [abs_of_nonpos h0] at hm
    have hneg := gaussianReal_Iio_zero_le
    have hsymm : gaussianReal 0 1 (Ioi 0) = gaussianReal 0 1 (Iio 0) := by
      have h := congrArg (fun ν : Measure ℝ => ν (Iio 0))
        (gaussianReal_map_neg (μ := 0) (v := 1))
      simp only [neg_zero] at h
      rw [← h, Measure.map_apply (by fun_prop) measurableSet_Iio]
      congr 1
      ext x
      simp
    refine (measure_mono fun y hy => ?_).trans (hsymm ▸ hneg)
    simp only [mem_preimage, mem_ofPred_eq] at hy
    have := (abs_lt.1 hy).1
    show 0 < y
    by_contra hy0
    push Not at hy0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hσ hy0]

/-- A Gaussian law with standard deviation `σ = √v > 0` gives mass at most `2η/σ` to
`{|x| < η}`. -/
theorem gaussianReal_abs_lt_le {m η : ℝ} {v : ℝ≥0} (hv : 0 < Real.sqrt v) :
    gaussianReal m v {x | |x| < η} ≤ ENNReal.ofReal (2 * η / Real.sqrt v) := by
  rw [gaussianReal_eq_map_std, Measure.map_apply (by fun_prop)
    (measurableSet_lt (by fun_prop) measurable_const)]
  set σ := Real.sqrt v
  refine (gaussianReal_zero_one_le_volume _).trans ?_
  calc volume ((fun y => m + σ * y) ⁻¹' {x | |x| < η})
      ≤ volume (Ioo ((-η - m) / σ) ((η - m) / σ)) := by
        refine measure_mono fun y hy => ?_
        simp only [mem_preimage, mem_ofPred_eq] at hy
        obtain ⟨h1, h2⟩ := abs_lt.1 hy
        constructor
        · rw [div_lt_iff₀ hv]; linarith
        · rw [lt_div_iff₀ hv]; linarith
    _ = ENNReal.ofReal (2 * η / σ) := by
        rw [Real.volume_Ioo]
        congr 1
        field_simp
        ring

/-- The `p`-th absolute moment of `N(m, v)` through the standard normal law. -/
theorem lintegral_enorm_rpow_gaussianReal (m : ℝ) (v : ℝ≥0) (p : ℝ) :
    ∫⁻ x, ‖x‖ₑ ^ p ∂gaussianReal m v =
      ∫⁻ y, ‖m + Real.sqrt v * y‖ₑ ^ p ∂gaussianReal 0 1 := by
  rw [gaussianReal_eq_map_std, lintegral_map (by fun_prop) (by fun_prop)]

/-- The standard normal law has finite absolute moments of every order `p ≥ 0`. -/
theorem lintegral_enorm_rpow_gaussianReal_lt_top {p : ℝ} (hp : 0 ≤ p) (m : ℝ) (v : ℝ≥0) :
    ∫⁻ x, ‖x‖ₑ ^ p ∂gaussianReal m v < ∞ := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have h := (memLp_id_gaussianReal (μ := m) (v := v) p.toNNReal).eLpNorm_lt_top
  have h' := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hp) (by simp) h
  simpa [Real.coe_toNNReal _ hp.le] using h'

variable {ι : Type*} {l : Filter ι} {m : ι → ℝ} {v : ι → ℝ≥0}

/-- Mass more than `1/2` near zero, eventually, from convergence to zero in probability. -/
theorem eventually_half_lt_gaussianReal_abs_lt
    (h : ∀ η : ℝ, 0 < η → Tendsto (fun i => gaussianReal (m i) (v i) {x | η ≤ |x|}) l (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ i in l, 2⁻¹ < gaussianReal (m i) (v i) {x | |x| < η} := by
  filter_upwards [(h η hη).eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 2⁻¹ by simp))] with i hi
  have hc : {x : ℝ | |x| < η} = {x | η ≤ |x|}ᶜ := by ext; simp
  rw [hc]
  by_contra hle
  push Not at hle
  have h1 := measure_add_measure_compl (μ := gaussianReal (m i) (v i))
    (measurableSet_le measurable_const (by fun_prop) : MeasurableSet {x : ℝ | η ≤ |x|})
  rw [measure_univ] at h1
  have h2 := ENNReal.add_lt_add_of_lt_of_le (by simp) hi hle
  rw [h1, ENNReal.inv_two_add_inv_two] at h2
  exact lt_irrefl _ h2

/-- **Gaussian laws converging to zero in probability have vanishing means.** -/
theorem tendsto_mean_of_gaussianReal
    (h : ∀ η : ℝ, 0 < η → Tendsto (fun i => gaussianReal (m i) (v i) {x | η ≤ |x|}) l (𝓝 0)) :
    Tendsto m l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [eventually_half_lt_gaussianReal_abs_lt h hη] with i hi
  rw [Real.dist_eq, sub_zero]
  by_contra hle
  push Not at hle
  exact absurd (gaussianReal_abs_lt_le_half (v i) hle) (not_le.2 hi)

/-- **Gaussian laws converging to zero in probability have vanishing standard deviations.** -/
theorem tendsto_sqrt_var_of_gaussianReal
    (h : ∀ η : ℝ, 0 < η → Tendsto (fun i => gaussianReal (m i) (v i) {x | η ≤ |x|}) l (𝓝 0)) :
    Tendsto (fun i => Real.sqrt (v i)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_half_lt_gaussianReal_abs_lt h (show 0 < ε / 4 by positivity)]
    with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
  by_contra hle
  push Not at hle
  have hpos : 0 < Real.sqrt (v i) := hε.trans_le hle
  have hb := gaussianReal_abs_lt_le (m := m i) (η := ε / 4) hpos
  have : ENNReal.ofReal (2 * (ε / 4) / Real.sqrt (v i)) ≤ 2⁻¹ := by
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
    rw [h2, ENNReal.ofReal_le_ofReal_iff (by norm_num), div_le_iff₀ hpos]
    linarith
  exact absurd (hb.trans this) (not_le.2 hi)

/-- **Gaussian laws converging to zero in probability converge in `p`-th mean** (the key step of
Example 1.5.10, p. 39, where the book argues through characteristic functions): if
`N(mᵢ, vᵢ)({|x| ≥ η}) → 0` for every `η > 0`, then `∫ |x|^p dN(mᵢ, vᵢ) → 0` for every `p > 0`.
Here the means and standard deviations are shown to vanish directly (a Gaussian with mean at
least `η` in absolute value puts mass at most `1/2` on `(−η, η)`, and one with standard
deviation `σ` puts mass at most `2η/σ` there). The filter is arbitrary. -/
theorem tendsto_lintegral_enorm_rpow_gaussianReal
    (h : ∀ η : ℝ, 0 < η → Tendsto (fun i => gaussianReal (m i) (v i) {x | η ≤ |x|}) l (𝓝 0))
    {p : ℝ} (hp : 0 < p) :
    Tendsto (fun i => ∫⁻ x, ‖x‖ₑ ^ p ∂gaussianReal (m i) (v i)) l (𝓝 0) := by
  set C := ∫⁻ y, ‖y‖ₑ ^ p ∂gaussianReal 0 1
  have hC : C ≠ ∞ := (lintegral_enorm_rpow_gaussianReal_lt_top hp.le 0 1).ne
  have hbound : ∀ i, ∫⁻ x, ‖x‖ₑ ^ p ∂gaussianReal (m i) (v i) ≤
      2 ^ p * (‖m i‖ₑ ^ p + ‖Real.sqrt (v i)‖ₑ ^ p * C) := by
    intro i
    rw [lintegral_enorm_rpow_gaussianReal]
    calc ∫⁻ y, ‖m i + Real.sqrt (v i) * y‖ₑ ^ p ∂gaussianReal 0 1
        ≤ ∫⁻ y, 2 ^ p * (‖m i‖ₑ ^ p + ‖Real.sqrt (v i)‖ₑ ^ p * ‖y‖ₑ ^ p) ∂gaussianReal 0 1 := by
          refine lintegral_mono fun y => ?_
          refine (enorm_add_rpow_le _ _ hp.le).trans_eq ?_
          rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      _ = 2 ^ p * (‖m i‖ₑ ^ p + ‖Real.sqrt (v i)‖ₑ ^ p * C) := by
          rw [lintegral_const_mul' _ _ (by simp [ENNReal.rpow_eq_top_iff]),
            lintegral_add_left' (by fun_prop), lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ (by simp [ENNReal.rpow_eq_top_iff, hp.le])]
  have hrp : ∀ {a : ι → ℝ}, Tendsto a l (𝓝 0) → Tendsto (fun i => ‖a i‖ₑ ^ p) l (𝓝 0) := by
    intro a ha
    have h1 : Tendsto (fun i => ‖a i‖ₑ) l (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : ℝ)).comp ha
    simpa [ENNReal.zero_rpow_of_pos hp, Function.comp_def] using
      ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp h1
  have hlim : Tendsto (fun i => 2 ^ p * (‖m i‖ₑ ^ p + ‖Real.sqrt (v i)‖ₑ ^ p * C)) l (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul ((hrp (tendsto_mean_of_gaussianReal h)).add
      (ENNReal.Tendsto.mul_const (hrp (tendsto_sqrt_var_of_gaussianReal h)) (Or.inr hC)))
      (Or.inr (by simp [ENNReal.rpow_eq_top_iff] : (2 : ℝ≥0∞) ^ p ≠ ∞))
    simpa using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    hbound

end RealGaussian

/-! ### Tightness from finite nets and uniformly continuous paths -/

section Tightness

variable {T : Type*}

/-- **The uniformly continuous paths form a separable set** (the library's own lemma, used for
the "if" half of the tightness criterion in Example 1.5.10, p. 39). Let `d : T → T → [0, ∞]` be
any function for which `T` has finite `d`-nets at every positive radius (no triangle
inequality or symmetry is needed). Then the set of `z ∈ ℓ^∞(T)` that are uniformly
`d`-continuous (for every `ε > 0` some `δ > 0` gives `|z(s) − z(t)| < ε` whenever
`d(s, t) < δ`) is separable. -/
theorem isSeparable_setOf_uniformContinuous_of_nets (d : T → T → ℝ≥0∞)
    (hnet : ∀ δ : ℝ≥0∞, 0 < δ → ∃ F : Set T, F.Finite ∧ ∀ t, ∃ a ∈ F, d t a < δ) :
    TopologicalSpace.IsSeparable {z : LInf T | ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s t, d s t < δ → |z s - z t| < ε} := by
  classical
  have hδpos : ∀ j : ℕ, (0 : ℝ≥0∞) < ((j : ℝ≥0∞) + 1)⁻¹ := fun j =>
    ENNReal.inv_pos.2 (by simp)
  choose F hFfin hFnet using fun j : ℕ => hnet _ (hδpos j)
  -- the pieces `E k j R` and their finite sets of centres
  let E : ℕ → ℕ → ℕ → Set (LInf T) := fun k j R => {z | ‖z‖ ≤ R ∧
    ∀ s t, d s t < ((j : ℝ≥0∞) + 1)⁻¹ → |z s - z t| < ((k : ℝ) + 1)⁻¹}
  have hcent : ∀ k j R, ∃ S : Set (LInf T), S.Countable ∧ S ⊆ E k j R ∧
      ∀ z ∈ E k j R, ∃ b ∈ S, ∀ c ∈ F j, |z c - b c| < ((k : ℝ) + 1)⁻¹ := by
    intro k j R
    have := (hFfin j).fintype
    obtain ⟨S, hS, hnear⟩ := exists_finite_near_of_bounded
      (fun (a : E k j R) (c : F j) => (a : LInf T) c) (R := R)
      (fun a c => (abs_apply_le_norm _ _).trans a.2.1)
      (show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity)
    refine ⟨Subtype.val '' S, (hS.image _).countable, by
      rintro _ ⟨a, -, rfl⟩; exact a.2, fun z hz => ?_⟩
    obtain ⟨b, hb, hzb⟩ := hnear ⟨z, hz⟩
    exact ⟨b, mem_image_of_mem _ hb, fun c hc => hzb ⟨c, hc⟩⟩
  choose S hScount hSE hSnear using hcent
  refine ⟨⋃ k, ⋃ j, ⋃ R, S k j R,
    countable_iUnion fun k => countable_iUnion fun j => countable_iUnion fun R => hScount k j R,
    fun z hz => Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  obtain ⟨δ, hδ, hδz⟩ := hz ((k : ℝ) + 1)⁻¹ (by positivity)
  obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
  have hj' : ((j : ℝ≥0∞) + 1)⁻¹ ≤ δ :=
    (ENNReal.inv_le_inv.2 le_self_add).trans hj.le
  obtain ⟨R, hR⟩ := exists_nat_ge ‖z‖
  have hzE : z ∈ E k j R := ⟨hR, fun s t hst => hδz s t (hst.trans_le hj')⟩
  obtain ⟨b, hb, hzb⟩ := hSnear k j R z hzE
  refine ⟨b, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨R, hb⟩⟩⟩, ?_⟩
  have hbE := hSE k j R hb
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (C := 3 * ((k : ℝ) + 1)⁻¹) (by positivity)
    fun t => ?_) ?_
  · obtain ⟨c, hc, htc⟩ := hFnet j t
    have h1 := hzE.2 t c htc
    have h2 := hbE.2 t c htc
    have h3 := hzb c hc
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
    calc |z t - b t| ≤ |z t - z c| + |z c - b c| + |b c - b t| := by
          have := abs_sub_le (z t) (z c) (b t)
          have := abs_sub_le (z c) (b c) (b t)
          linarith
      _ ≤ 3 * ((k : ℝ) + 1)⁻¹ := by
          rw [abs_sub_comm (b c)]
          linarith
  · rw [← one_div]
    linarith

/-- **Tightness from finite nets and uniformly continuous paths** (the "if" half of the
tightness criterion in Example 1.5.10, p. 39, in general form): a Borel probability measure
`ν` on `ℓ^∞(T)` is tight if `T` has finite `d`-nets at every positive radius for some
`d : T → T → [0, ∞]` and `ν`-almost every path is uniformly `d`-continuous. No Gaussianity, no
triangle inequality and no symmetry of `d` is needed. -/
theorem isTight_of_nets_of_ae_uniformContinuous {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (d : T → T → ℝ≥0∞)
    (hnet : ∀ δ : ℝ≥0∞, 0 < δ → ∃ F : Set T, F.Finite ∧ ∀ t, ∃ a ∈ F, d t a < δ)
    (hpath : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s t, d s t < δ → |z s - z t| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K :=
  isTight_of_isSeparable ν (isSeparable_setOf_uniformContinuous_of_nets d hnet)
    (ae_iff.1 hpath)

/-- **Condition (i) of Lemma 1.5.9 implies tightness** (p. 38; the library's addition, used in
Example 1.5.10, p. 39): if `T` is totally bounded for `ρ_p` and almost all paths are uniformly
`ρ_p`-continuous, then `ν` is tight. -/
theorem TotallyBoundedLpPaths.isTight {ν : Measure (LInf T)} [IsProbabilityMeasure ν] {p : ℝ}
    (h : TotallyBoundedLpPaths ν p) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K :=
  isTight_of_nets_of_ae_uniformContinuous (lpSemimetric ν p) h.1 h.2

end Tightness

/-! ### Asymptotic equicontinuity for semimetrics given as functions -/

section Equicontinuity

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {T : Type*} {X : ∀ i, Ω i → LInf T}

/-- **Addendum 1.5.8, second statement, for an arbitrary `d : T → T → [0, ∞]`** (p. 36; the
library's generalization): if `Xα ⇝ ν` with `ν` a tight Borel probability measure on `ℓ^∞(T)`
and `ν`-almost all paths are uniformly `d`-continuous, then `Xα` is asymptotically uniformly
`d`-equicontinuous in probability: for all `ε, η > 0` some `δ > 0` has
`limsup_α P*(sup_{d(s, t) < δ} |Xα(s) − Xα(t)| > ε) < η`. No property of `d` is used; for
`d = ρ_p` the hypothesis on the paths holds for every tight `ν`
(`ae_uniformContinuous_lpSemimetric`). -/
theorem asymptoticallyEquicontinuous_of_weakConv_of_ae {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν] (d : T → T → ℝ≥0∞)
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : WeakConv μ X l ν)
    (hpath : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s t, d s t < δ → |z s - z t| < ε) :
    ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧
      limsup (fun i => μ i {ω | ∃ s t, d s t < δ ∧ ε < |X i ω s - X i ω t|}) l <
        ENNReal.ofReal η := by
  classical
  intro ε η hε hη
  obtain ⟨K, hK, hKν⟩ := hν (η / 2) (half_pos hη)
  set U := {z : LInf T | ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s t, d s t < δ → |z s - z t| < ε}
  have hUc : ν Uᶜ = 0 := ae_iff.1 hpath
  obtain ⟨F, hFsub, hFfin, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (hK.totallyBounded.subset inter_subset_left : TotallyBounded (K ∩ U)) (ε / 3)
    (by positivity)
  have hδf : ∀ f : LInf T, ∃ δ : ℝ≥0∞, 0 < δ ∧
      (f ∈ U → ∀ s t, d s t < δ → |f s - f t| < ε / 3) := by
    intro f
    by_cases hf : f ∈ U
    · obtain ⟨δ, hδ, h'⟩ := hf (ε / 3) (by positivity)
      exact ⟨δ, hδ, fun _ => h'⟩
    · exact ⟨1, one_pos, fun h' => (hf h').elim⟩
  choose δf hδfpos hδfU using hδf
  set δ := hFfin.toFinset.inf δf
  have hδ : 0 < δ := (Finset.lt_inf_iff (by simp)).2 fun f _ => hδfpos f
  refine ⟨δ, hδ, ?_⟩
  set C := ⋃ f ∈ F, ball f (ε / 3)
  have hCc : IsClosed Cᶜ := (isOpen_biUnion fun f _ => isOpen_ball).isClosed_compl
  have hlt : ENNReal.ofReal (η / 2) < ENNReal.ofReal η :=
    (ENNReal.ofReal_lt_ofReal_iff hη).2 (half_lt_self hη)
  refine lt_of_le_of_lt ?_ hlt
  refine (limsup_mono_ennreal fun i => measure_mono ?_).trans
    ((h.limsup_measure_le_of_isClosed hCc).trans ?_)
  · rintro ω ⟨s, t, hst, hgt⟩ hin
    obtain ⟨f, hf, hdf⟩ := mem_iUnion₂.1 hin
    have hfU := (hFsub hf).2
    have hδle : δ ≤ δf f := Finset.inf_le (hFfin.mem_toFinset.2 hf)
    have h3 := hδfU f hfU s t (hst.trans_le hδle)
    have h1 := abs_apply_sub_le (X i ω) f s
    have h2 := abs_apply_sub_le (X i ω) f t
    rw [← dist_eq_norm] at h1 h2
    have hd : dist (X i ω) f < ε / 3 := hdf
    have : |X i ω s - X i ω t| ≤ |X i ω s - f s| + |f s - f t| + |f t - X i ω t| := by
      have := abs_sub_le (X i ω s) (f s) (X i ω t)
      have := abs_sub_le (f s) (f t) (X i ω t)
      linarith
    rw [abs_sub_comm (f t)] at this
    linarith
  · calc ν Cᶜ ≤ ν (K ∩ U)ᶜ := measure_mono (compl_subset_compl.2 hcov)
      _ ≤ ν Kᶜ + ν Uᶜ := by rw [compl_inter]; exact measure_union_le _ _
      _ = ν Kᶜ := by rw [hUc, add_zero]
      _ ≤ ENNReal.ofReal (η / 2) :=
          measure_compl_le_of_ofReal_one_sub_le hK.isClosed.measurableSet hKν

end Equicontinuity

/-! ### Example 1.5.10: Gaussian limits -/

section Gaussian

variable {T : Type*}

/-- A Borel probability measure `ν` on `ℓ^∞(T)` **has Gaussian increments** if, for all
`s, t ∈ T`, the law of `z(s) − z(t)` under `ν` is a (possibly degenerate) normal law
`N(a, v)`. The law of a Gaussian process (Example 1.5.10, p. 39: all finite-dimensional
marginals multivariate normal) has this property; it is all that the results below use. -/
def HasGaussianIncrements (ν : Measure (LInf T)) : Prop :=
  ∀ s t : T, ∃ (a : ℝ) (v : ℝ≥0), ν.map (fun z : LInf T => z s - z t) = gaussianReal a v

theorem measurable_apply_sub_apply (s t : T) : Measurable fun z : LInf T => z s - z t :=
  ((continuous_apply_linf s).sub (continuous_apply_linf t)).measurable

theorem incMoment_eq_lintegral_map (ν : Measure (LInf T)) (p : ℝ) (s t : T) :
    incMoment ν p s t = ∫⁻ x, ‖x‖ₑ ^ p ∂(ν.map fun z : LInf T => z s - z t) := by
  rw [incMoment, lintegral_map (measurable_eNorm.pow_const p) (measurable_apply_sub_apply s t)]

/-- Gaussian increments have finite absolute moments of every order `p ≥ 0`. -/
theorem HasGaussianIncrements.incMoment_ne_top {ν : Measure (LInf T)}
    (hG : HasGaussianIncrements ν) {p : ℝ} (hp : 0 ≤ p) (s t : T) : incMoment ν p s t ≠ ∞ := by
  obtain ⟨a, v, h⟩ := hG s t
  rw [incMoment_eq_lintegral_map, h]
  exact (lintegral_enorm_rpow_gaussianReal_lt_top hp a v).ne

/-- **Example 1.5.10, the key step** (p. 39): for a probability measure `ν` on `ℓ^∞(T)` with
Gaussian increments and `p > 0`, condition (ii) of Lemma 1.5.9 holds: for every semimetric `ρ`
for which almost all paths are uniformly `ρ`-continuous, `t ↦ X(t)` is uniformly
`ρ`-continuous in `p`-th mean. The book assumes `X` tight and `T` totally bounded for `ρ`;
neither is used. The book's argument through characteristic functions is replaced by
`tendsto_lintegral_enorm_rpow_gaussianReal`. -/
theorem HasGaussianIncrements.meanUCForPathUC {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (hG : HasGaussianIncrements ν) {p : ℝ} (hp : 0 < p) : MeanUCForPathUC ν p := by
  intro m hUC ε hε
  by_contra hcon
  push Not at hcon
  choose s t hst hge using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose a v hav using fun n => hG (s n) (t n)
  have hdist : Tendsto (fun n => m.dist (s n) (t n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => @dist_nonneg _ m _ _) (fun n => (hst n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hae : ∀ᵐ z ∂ν, Tendsto (fun n => z (s n) - z (t n)) atTop (𝓝 0) := by
    filter_upwards [hUC] with z hz
    let _ := m
    rw [Metric.uniformContinuous_iff] at hz
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ, hδ, hzδ⟩ := hz η hη
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hdist) δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
    have h2 := hzδ h1
    rwa [Real.dist_eq, sub_zero, ← Real.dist_eq]
  have hmeas := tendstoInMeasure_of_tendsto_ae
    (fun n => (measurable_apply_sub_apply (s n) (t n)).aestronglyMeasurable) hae
  have hprob : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => gaussianReal (a n) (v n) {x | η ≤ |x|}) atTop (𝓝 0) := by
    intro η hη
    refine (hmeas (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)).congr fun n => ?_
    rw [← hav n, Measure.map_apply (measurable_apply_sub_apply _ _)
      (measurableSet_le measurable_const (by fun_prop))]
    congr 1
    ext z
    simp only [mem_ofPred_eq, mem_preimage, edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)
  have hlim : Tendsto (fun n => incMoment ν p (s n) (t n)) atTop (𝓝 0) := by
    refine (tendsto_lintegral_enorm_rpow_gaussianReal hprob hp).congr fun n => ?_
    rw [incMoment_eq_lintegral_map, hav n]
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact absurd (hge n) (not_le.2 hn)

/-- **Example 1.5.10, tightness gives the intrinsic semimetrics** (p. 39): if `ν` is a tight
Borel probability measure on `ℓ^∞(T)` with Gaussian increments, then for every `p > 0` the set
`T` is totally bounded for `ρ_p` and almost all paths are uniformly `ρ_p`-continuous
(condition (i) of Lemma 1.5.9). -/
theorem HasGaussianIncrements.totallyBoundedLpPaths {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hG : HasGaussianIncrements ν) {p : ℝ} (hp : 0 < p) : TotallyBoundedLpPaths ν p :=
  ExistsTotallyBoundedMeanUC.totallyBoundedLpPaths hν
    (MeanUCForPathUC.existsTotallyBoundedMeanUC hν (hG.meanUCForPathUC hp))

/-- **Example 1.5.10, the tightness criterion** (p. 39): a Borel probability measure `ν` on
`ℓ^∞(T)` with Gaussian increments is tight if and only if `T` is totally bounded for `ρ_p` and
almost all paths are uniformly `ρ_p`-continuous, for any fixed `p > 0` (so the condition for
one `p` implies it for all). The "if" half holds without Gaussianity
(`TotallyBoundedLpPaths.isTight`). -/
theorem HasGaussianIncrements.isTight_iff {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (hG : HasGaussianIncrements ν) {p : ℝ} (hp : 0 < p) :
    (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ↔
      TotallyBoundedLpPaths ν p :=
  ⟨fun hν => hG.totallyBoundedLpPaths hν hp, TotallyBoundedLpPaths.isTight⟩

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {X : ∀ i, Ω i → LInf T}

/-- **Example 1.5.10 (Gaussian limit)** (p. 39). Let `ν` be a tight Borel probability measure on
`ℓ^∞(T)` with Gaussian increments (for instance the law of a tight Gaussian process), `p > 0`
and `ρ_p(s, t) = (E|X(s) − X(t)|^p)^{1/(p ∨ 1)}` (`lpSemimetric`). A net
`Xα : Ωα → ℓ^∞(T)` converges weakly to `ν` if and only if
* the finite-dimensional marginals of `Xα` converge weakly to those of `ν`;
* `Xα` is asymptotically uniformly `ρ_p`-equicontinuous in probability: for all `ε, η > 0` some
  `δ > 0` has `limsup_α P*(sup_{ρ_p(s, t) < δ} |Xα(s) − Xα(t)| > ε) < η`;
* `T` is totally bounded for `ρ_p`.

Deviations: the limit is given as a tight Borel law `ν` on `ℓ^∞(T)`. The book starts from a
Gaussian process and asserts that it has a tight version; that existence statement is not
formalized (by `HasGaussianIncrements.isTight_iff`, a law with Gaussian increments is tight
exactly when condition (i) of Lemma 1.5.9 holds). Only the
one-dimensional laws of the increments are assumed normal.
The third condition always holds for such `ν` (`HasGaussianIncrements.totallyBoundedLpPaths`),
as the book's proof shows. `T` is assumed nonempty and the filter nontrivial. -/
theorem HasGaussianIncrements.weakConv_iff [Nonempty T] [l.NeBot] {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hG : HasGaussianIncrements ν) {p : ℝ} (hp : 0 < p) :
    WeakConv μ X l ν ↔
      (∀ k (c : Fin k → T),
        WeakConv μ (fun i ω => coordVec c (X i ω)) l (ν.map (coordVec c))) ∧
      (∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧
        limsup (fun i => μ i {ω | ∃ s t, lpSemimetric ν p s t < δ ∧
          ε < |X i ω s - X i ω t|}) l < ENNReal.ofReal η) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ F : Set T, F.Finite ∧ ∀ t, ∃ a ∈ F, lpSemimetric ν p t a < ε) := by
  constructor
  · intro h
    exact ⟨fun k c => h.map (continuous_coordVec c),
      asymptoticallyEquicontinuous_of_weakConv_of_ae _ hν h
        (ae_uniformContinuous_lpSemimetric hν p),
      (hG.totallyBoundedLpPaths hν hp).1⟩
  rintro ⟨hmarg, haec, htb⟩
  have hfin := fun s t => hG.incMoment_ne_top hp.le s t
  set d : T → T → ℝ := fun s t => (incMoment ν p s t).toReal with hd
  have h2p : (2 : ℝ≥0∞) ^ p ≠ ∞ := by simp [ENNReal.rpow_eq_top_iff]
  have htri : ∀ s t u, d s u ≤ 2 ^ p * (d s t + d u t) := by
    intro s t u
    have h1 := incMoment_le ν hp.le s t u
    rw [incMoment_comm ν p t u] at h1
    have hne : (2 : ℝ≥0∞) ^ p * (incMoment ν p s t + incMoment ν p u t) ≠ ∞ :=
      ENNReal.mul_ne_top h2p (ENNReal.add_ne_top.2 ⟨hfin _ _, hfin _ _⟩)
    have h3 := ENNReal.toReal_mono hne h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add (hfin _ _) (hfin _ _), ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofNat] at h3
  have hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset T, ∀ t, ∃ s ∈ S, d t s < ε := by
    intro ε hε
    obtain ⟨ε', hε', hε'eq⟩ := exists_rpow_max_eq (ENNReal.ofReal_pos.2 hε) p
    obtain ⟨F, hF, hcov⟩ := htb ε' hε'
    refine ⟨hF.toFinset, fun t => ?_⟩
    obtain ⟨a, ha, hta⟩ := hcov t
    refine ⟨a, hF.mem_toFinset.2 ha, ?_⟩
    have := (lpSemimetric_lt_iff ν p t a ε').1 hta
    rw [hε'eq] at this
    exact ENNReal.toReal_lt_of_lt_ofReal this
  have hcoord : ∀ t, AsymptoticallyTight μ (fun i ω => X i ω t) l := by
    intro t
    have h2 := (hmarg 1 ![t]).asymptoticallyTight_of_isTight (isTight_of_polishSpace _)
    have h3 := h2.comp_continuous (EuclideanSpace.proj (0 : Fin 1)).continuous
    simpa [coordVec] using h3
  have haec' : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      limsup (fun i => μ i {ω | ∃ s t, d s t < δ ∧ ε < |X i ω s - X i ω t|}) l <
        ENNReal.ofReal η := by
    intro ε η hε hη
    obtain ⟨δ', hδ', hlim⟩ := haec ε η hε hη
    have hδ''pos : 0 < min δ' 1 := lt_min hδ' one_pos
    have hne : min δ' 1 ^ max p 1 ≠ ∞ :=
      ((ENNReal.rpow_le_one (min_le_right _ _) (le_max_of_le_right zero_le_one)).trans_lt
        ENNReal.one_lt_top).ne
    refine ⟨(min δ' 1 ^ max p 1).toReal,
      ENNReal.toReal_pos (rpow_max_pos hδ''pos p).ne' hne,
      lt_of_le_of_lt (limsup_mono_ennreal fun i => measure_mono ?_) hlim⟩
    rintro ω ⟨s, t, hst, hgt⟩
    refine ⟨s, t, ?_, hgt⟩
    have h1 : incMoment ν p s t < min δ' 1 ^ max p 1 :=
      (ENNReal.toReal_lt_toReal (hfin s t) hne).1 hst
    exact ((lpSemimetric_lt_iff ν p s t _).2 h1).trans_le (min_le_left _ _)
  have htight := asymptoticallyTight_of_net_equicontinuous d (C := 2 ^ p) (by positivity) htri
    hnet hcoord haec'
  obtain ⟨ν', hν'prob, hν'tight, hν', -⟩ :=
    exists_weakConv_of_asymptoticallyTight (fun k c => ν.map (coordVec c)) htight hmarg
  have heq : ν' = ν := by
    refine measure_eq_of_map_coordVec_eq_of_isTight hν'tight hν fun k c => ?_
    exact (hν'.map (continuous_coordVec c)).unique (hmarg k c)
  rwa [heq] at hν'

/-- The law of `x • a` for `x ∼ N(0, 1)` and a fixed `a ∈ ℓ^∞(T)`: a Gaussian law on `ℓ^∞(T)`
(used to show that the hypotheses of Example 1.5.10 can hold). -/
noncomputable def gaussianLine (a : LInf T) : Measure (LInf T) :=
  (gaussianReal 0 1).map fun x : ℝ => x • a

instance (a : LInf T) : IsProbabilityMeasure (gaussianLine a) := by
  unfold gaussianLine; infer_instance

/-- `gaussianLine a` has Gaussian increments: `z(s) − z(t) ∼ N(0, (a(s) − a(t))²)`. -/
theorem hasGaussianIncrements_gaussianLine (a : LInf T) :
    HasGaussianIncrements (gaussianLine a) := by
  intro s t
  refine ⟨(a s - a t) * 0, ⟨(a s - a t) ^ 2, sq_nonneg _⟩ * 1, ?_⟩
  have hc : Continuous fun x : ℝ => x • a := by fun_prop
  rw [gaussianLine, Measure.map_map (measurable_apply_sub_apply s t) hc.measurable]
  have : ((fun z : LInf T => z s - z t) ∘ fun x : ℝ => x • a) = fun x => (a s - a t) * x := by
    ext x
    simp only [Function.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this]
  exact gaussianReal_map_const_mul _

/-- `gaussianLine a` is tight: it is concentrated on the separable closure of the line through
`a`. -/
theorem isTight_gaussianLine (a : LInf T) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ gaussianLine a K := by
  have hc : Continuous fun x : ℝ => x • a := by fun_prop
  refine isTight_of_isSeparable _ (TopologicalSpace.isSeparable_range hc).closure ?_
  rw [gaussianLine, Measure.map_apply hc.measurable isClosed_closure.measurableSet.compl]
  convert measure_empty (μ := gaussianReal 0 1)
  ext x
  simpa using subset_closure (mem_range_self x)

/-- **Non-vacuity of Example 1.5.10**: for every `a ∈ ℓ^∞(T)` the law `gaussianLine a` satisfies
the hypotheses of `HasGaussianIncrements.weakConv_iff`, and hence, for every `p > 0`, `T` is
totally bounded for its `ρ_p` (for `T = ℕ` and `a(n) = 1/(n + 1)` this is an infinite totally
bounded index set). -/
theorem totallyBoundedLpPaths_gaussianLine (a : LInf T) {p : ℝ} (hp : 0 < p) :
    TotallyBoundedLpPaths (gaussianLine a) p :=
  (hasGaussianIncrements_gaussianLine a).totallyBoundedLpPaths (isTight_gaussianLine a) hp

end Gaussian

end EmpiricalProcess
