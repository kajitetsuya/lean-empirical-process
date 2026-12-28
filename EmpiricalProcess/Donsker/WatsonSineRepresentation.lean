/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.EllipticalExamples

/-!
# A second elliptical representation of the Watson statistic (Problem 2.13.2)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.13,
Problem 2.13.2 (p. 328). Under the uniform law `P` on `[0, 1]`, with `𝔾ₙ(t) = 𝔾ₙ(1_{(-∞, t]})`,
the Watson statistic `∫₀¹ (𝔾ₙ(t) − ∫₀¹ 𝔾ₙ)² dt` equals `‖𝔾ₙ‖²_𝓕` for the class
`𝓕 = {∑_{j≥1} cⱼ √2 sin(π j t) : ∑_{j≥1} cⱼ² π² j² ≤ 1}`. The functions `√2 sin(π j ·)` do not
have mean zero (`P √2 sin(π j ·) = √2 (1 − (−1)ʲ)/(π j)`), which is why the book remarks that the
terms of this series representation are not asymptotically independent.

## Main results

* `watsonSineFun j = (π (j + 1))⁻¹ √2 sin(π (j + 1) ·)`; the class is
  `ellipticalClass watsonSineFun`, the book's class in the coordinates `cⱼ = dⱼ/(π j)`.
* `hasSum_watsonSineFun_mul`: `∑ⱼ fⱼ(a) fⱼ(b) = min(a, b) − a b` on `[0, 1]²` (the covariance of
  the Brownian bridge), from the Fourier series of the Bernoulli polynomial `B₂`.
* `hasSum_watsonSineFun_mul_integral`, `hasSum_integral_watsonSineFun_sq`: the series of
  `fⱼ(a) P fⱼ` and `(P fⱼ)²`, by dominated convergence.
* `isDonsker_watsonSineClass`: the class is Donsker (Theorem 2.13.2).
* `integral_empProc_sub_sq_eq_tsum_watsonSine`, `isGreatest_empProc_sq_watsonSineClass`:
  **Problem 2.13.2**: the Watson statistic equals `∑ⱼ 𝔾ₙ(fⱼ)² = ‖𝔾ₙ‖²_𝓕` at every sample in
  `[0, 1]`, with the supremum attained. The printed weight `π² j²` is correct here (compare the
  correction of Example 2.13.4 in `isGreatest_empProc_sq_watsonClass`).
* `integral_watsonSineFun_zero`: `P f₀ = 2√2/π² ≠ 0`, so the functions are not centered.

## Proof route (deviation)

The book's hint uses Parseval's identity for the cosine basis `√2 cos(π j ·)` of the mean-zero
functions in `L₂[0, 1]`. Here, as for Examples 2.13.3–2.13.4, both sides are written as
`n⁻¹ ∑ᵢ ∑ₖ W(yᵢ, yₖ)` with the explicit Watson kernel
`W(a, b) = ((a − b)² − |a − b|)/2 + 1/12`: on the right, after centring `gⱼ = fⱼ − P fⱼ`
(which does not change `𝔾ₙ`), `∑ⱼ gⱼ(a) gⱼ(b) = (min(a, b) − ab) − (a − a²)/2 − (b − b²)/2 + 1/12`,
which is `W(a, b)`. No completeness of a trigonometric system is used.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real

attribute [local instance] isProbabilityMeasure_volume_restrict_unitIcc

/-- The functions `fⱼ(x) = (π (j + 1))⁻¹ √2 sin(π (j + 1) x)`, `j ∈ ℕ`, whose elliptical class
is the class of Problem 2.13.2 (p. 328). -/
noncomputable def watsonSineFun (j : ℕ) (x : ℝ) : ℝ :=
  (π * ((j : ℝ) + 1))⁻¹ * (√2 * sin (π * ((j : ℝ) + 1) * x))

theorem measurable_watsonSineFun (j : ℕ) : Measurable (watsonSineFun j) := by
  unfold watsonSineFun
  fun_prop

/-- `|fⱼ| ≤ (π (j + 1))⁻¹ √2`. -/
theorem abs_watsonSineFun_le (j : ℕ) (x : ℝ) :
    |watsonSineFun j x| ≤ (π * ((j : ℝ) + 1))⁻¹ * √2 := by
  unfold watsonSineFun
  rw [abs_mul, abs_of_pos (inv_pos.2 (by positivity))]
  exact mul_le_mul_of_nonneg_left (abs_sqrt_two_mul_sin_le _) (by positivity)

theorem summable_watsonSineBound_sq :
    Summable fun j : ℕ => ((π * ((j : ℝ) + 1))⁻¹ * √2) ^ 2 := by
  simp_rw [mul_pow, Real.sq_sqrt zero_le_two]
  exact summable_inv_mul_succ_sq.mul_right 2

/-- The integrability hypotheses of the series representation for `watsonSineFun`. -/
theorem watsonSine_hypotheses :
    (∀ i, MemLp (watsonSineFun i) 2 (volume.restrict (Icc (0 : ℝ) 1))) ∧
      Summable (fun i => ∫ x, watsonSineFun i x ^ 2 ∂(volume.restrict (Icc (0 : ℝ) 1))) ∧
      ∀ x, Summable fun i => watsonSineFun i x ^ 2 :=
  ellipticalHypotheses_of_bounded (ψ := fun j x => √2 * sin (π * ((j : ℝ) + 1) * x))
    (fun j => by fun_prop) (M := √2) (fun j x => abs_sqrt_two_mul_sin_le _)
    summable_inv_mul_succ_sq

/-- Orthogonality of the sines: `∫₀¹ sin(π (i+1) x) sin(π (j+1) x) dx = 0` for `i ≠ j`. -/
theorem integral_sin_pi_succ_mul_sin (i j : ℕ) (hij : i ≠ j) :
    ∫ x in (0 : ℝ)..1, sin (π * ((i : ℝ) + 1) * x) * sin (π * ((j : ℝ) + 1) * x) = 0 := by
  have heq : ∀ x, sin (π * ((i : ℝ) + 1) * x) * sin (π * ((j : ℝ) + 1) * x) =
      (cos (π * (((i : ℤ) - j : ℤ) : ℝ) * x) - cos (π * (((i : ℤ) + j + 2 : ℤ) : ℝ) * x)) / 2 := by
    intro x
    push_cast
    rw [show π * ((i : ℝ) - j) * x = π * ((i : ℝ) + 1) * x - π * ((j : ℝ) + 1) * x by ring,
      show π * ((i : ℝ) + j + 2) * x = π * ((i : ℝ) + 1) * x + π * ((j : ℝ) + 1) * x by ring,
      cos_sub, cos_add]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    integral_cos_pi_int_mul, integral_cos_pi_int_mul]
  split_ifs <;> first | omega | simp

/-- **Problem 2.13.2** (p. 328), Donsker part: under the uniform law on `[0, 1]` the elliptical
class `{∑ⱼ cⱼ √2 sin(π j t) : ∑ⱼ cⱼ² π² j² ≤ 1}` (`ellipticalClass watsonSineFun`) is Donsker
(Theorem 2.13.2 for a bounded orthogonal system). -/
theorem isDonsker_watsonSineClass :
    IsDonsker (volume.restrict (Icc (0 : ℝ) 1)) (ellipticalClass watsonSineFun) := by
  refine isDonsker_ellipticalClass_of_orthogonal_bounded
    (ψ := fun j x => √2 * sin (π * ((j : ℝ) + 1) * x)) (fun j => by fun_prop) (M := √2)
    (fun j x => abs_sqrt_two_mul_sin_le _) (fun i j hij => ?_) summable_inv_mul_succ_sq
  rw [integral_restrict_unitIcc]
  have : ∀ x, √2 * sin (π * ((i : ℝ) + 1) * x) * (√2 * sin (π * ((j : ℝ) + 1) * x)) =
      2 * (sin (π * ((i : ℝ) + 1) * x) * sin (π * ((j : ℝ) + 1) * x)) := fun x => by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt zero_le_two]
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul, integral_sin_pi_succ_mul_sin i j hij, mul_zero]

/-! ### The kernels -/

/-- The kernel of the sine series: for `a, b ∈ [0, 1]`, `∑ⱼ fⱼ(a) fⱼ(b) = min(a, b) − a b`, from
the Fourier series of the Bernoulli polynomial `B₂`. -/
theorem hasSum_watsonSineFun_mul {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j => watsonSineFun j a * watsonSineFun j b) (min a b - a * b) := by
  have hd : |a - b| / 2 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have : |a - b| ≤ 1 := abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    linarith
  have hs : (a + b) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have h := ((hasSum_cos_two_pi_succ_mul_div_sq hd).sub
    (hasSum_cos_two_pi_succ_mul_div_sq hs)).div_const (π ^ 2)
  convert h using 1
  · funext j
    have hM : (0 : ℝ) < π * ((j : ℝ) + 1) := by positivity
    have e1 : cos (π * ((j : ℝ) + 1) * a - π * ((j : ℝ) + 1) * b) =
        cos (2 * π * ((j : ℝ) + 1) * (|a - b| / 2)) := by
      rw [show 2 * π * ((j : ℝ) + 1) * (|a - b| / 2) = |π * ((j : ℝ) + 1) * a -
          π * ((j : ℝ) + 1) * b| by rw [← mul_sub, abs_mul, abs_of_pos hM]; ring, cos_abs]
    have e2 : cos (π * ((j : ℝ) + 1) * a + π * ((j : ℝ) + 1) * b) =
        cos (2 * π * ((j : ℝ) + 1) * ((a + b) / 2)) := by ring_nf
    rw [← e1, ← e2, cos_sub, cos_add]
    simp only [watsonSineFun]
    have hπ : π ≠ 0 := pi_ne_zero
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    rw [show √2 ^ 2 = 2 from Real.sq_sqrt zero_le_two]
    ring
  · have hπ : π ^ 2 ≠ 0 := pow_ne_zero 2 pi_ne_zero
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.2 hab)]
      field_simp
      ring
    · rw [min_eq_right hab, abs_of_nonneg (sub_nonneg.2 hab)]
      field_simp
      ring

/-- `∫₀¹ (min(a, u) − a u) du = (a − a²)/2` for `a ∈ [0, 1]`. -/
theorem integral_min_sub_mul {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∫ u in (0 : ℝ)..1, (min a u - a * u) = (a - a ^ 2) / 2 := by
  have hi : ∀ c d : ℝ, IntervalIntegrable (fun u => min a u - a * u) volume c d := fun c d => by
    apply Continuous.intervalIntegrable; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a 1)]
  have h1 : ∫ u in (0 : ℝ)..a, (min a u - a * u) = ∫ u in (0 : ℝ)..a, (u - a * u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ha.1] at hu
    simp only [min_eq_right hu.2]
  have h2 : ∫ u in a..1, (min a u - a * u) = ∫ u in a..1, (a - a * u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ha.2] at hu
    simp only [min_eq_left hu.1]
  rw [h1, h2, intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
      (intervalIntegral.intervalIntegrable_id.const_mul a),
    intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_id.const_mul a),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- `|P fⱼ| ≤ (π (j + 1))⁻¹ √2`. -/
theorem abs_integral_watsonSineFun_le (j : ℕ) :
    |∫ x, watsonSineFun j x ∂(volume.restrict (Icc (0 : ℝ) 1))| ≤
      (π * ((j : ℝ) + 1))⁻¹ * √2 := by
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict (Icc (0 : ℝ) 1))
    (C := (π * ((j : ℝ) + 1))⁻¹ * √2) (f := watsonSineFun j)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_watsonSineFun_le j x)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

/-- `∑ⱼ fⱼ(a) P fⱼ = (a − a²)/2` for `a ∈ [0, 1]`: integrate `hasSum_watsonSineFun_mul` in `b`
(dominated convergence). -/
theorem hasSum_watsonSineFun_mul_integral {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j => watsonSineFun j a * ∫ x, watsonSineFun j x ∂(volume.restrict (Icc (0 : ℝ) 1)))
      ((a - a ^ 2) / 2) := by
  have key := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Icc (0 : ℝ) 1))
    (F := fun j u => watsonSineFun j a * watsonSineFun j u) (f := fun u => min a u - a * u)
    (fun j _ => ((π * ((j : ℝ) + 1))⁻¹ * √2) ^ 2)
    (fun j => (measurable_const.mul (measurable_watsonSineFun j)).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (abs_watsonSineFun_le j a) (abs_watsonSineFun_le j u) (abs_nonneg _)
        (by positivity))
    (Eventually.of_forall fun _ => summable_watsonSineBound_sq) (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact hasSum_watsonSineFun_mul ha hu)
  rw [integral_restrict_unitIcc, integral_min_sub_mul ha] at key
  convert key using 1
  funext j
  rw [integral_const_mul]

/-- `∑ⱼ (P fⱼ)² = 1/12`: integrate `hasSum_watsonSineFun_mul_integral` (dominated convergence). -/
theorem hasSum_integral_watsonSineFun_sq :
    HasSum (fun j => (∫ x, watsonSineFun j x ∂(volume.restrict (Icc (0 : ℝ) 1))) *
      ∫ x, watsonSineFun j x ∂(volume.restrict (Icc (0 : ℝ) 1))) (1 / 12) := by
  set m : ℕ → ℝ := fun j => ∫ x, watsonSineFun j x ∂(volume.restrict (Icc (0 : ℝ) 1))
    with hmdef
  have key := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Icc (0 : ℝ) 1))
    (F := fun j u => watsonSineFun j u * m j) (f := fun u => (u - u ^ 2) / 2)
    (fun j _ => ((π * ((j : ℝ) + 1))⁻¹ * √2) ^ 2)
    (fun j => ((measurable_watsonSineFun j).mul measurable_const).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (abs_watsonSineFun_le j u) (abs_integral_watsonSineFun_le j)
        (abs_nonneg _) (by positivity))
    (Eventually.of_forall fun _ => summable_watsonSineBound_sq) (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact hasSum_watsonSineFun_mul_integral hu)
  have hval : ∫ u in (0 : ℝ)..1, (u - u ^ 2) / 2 = 1 / 12 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      intervalIntegral.intervalIntegrable_id (intervalIntegral.intervalIntegrable_pow 2),
      integral_id, integral_pow]
    norm_num
  rw [integral_restrict_unitIcc, hval] at key
  convert key using 1
  funext j
  rw [integral_mul_const]

/-- The centered functions `gⱼ = fⱼ − P fⱼ`. -/
noncomputable def watsonSineCentered (j : ℕ) (x : ℝ) : ℝ :=
  watsonSineFun j x - ∫ z, watsonSineFun j z ∂(volume.restrict (Icc (0 : ℝ) 1))

theorem integrable_watsonSineFun (j : ℕ) :
    Integrable (watsonSineFun j) (volume.restrict (Icc (0 : ℝ) 1)) :=
  (watsonSine_hypotheses.1 j).integrable one_le_two

theorem integral_watsonSineCentered (j : ℕ) :
    ∫ x, watsonSineCentered j x ∂(volume.restrict (Icc (0 : ℝ) 1)) = 0 := by
  unfold watsonSineCentered
  rw [integral_sub (integrable_watsonSineFun j) (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self]

/-- Centring does not change the empirical process: `𝔾ₙ gⱼ = 𝔾ₙ fⱼ`. -/
theorem empProc_watsonSineCentered {n : ℕ} (y : Fin n → ℝ) (j : ℕ) :
    empProc (volume.restrict (Icc (0 : ℝ) 1)) (watsonSineCentered j) y =
      empProc (volume.restrict (Icc (0 : ℝ) 1)) (watsonSineFun j) y := by
  unfold empProc
  rw [integral_watsonSineCentered]
  simp only [watsonSineCentered, sub_zero]

/-- The kernel of the centered sine series is the Watson kernel: for `a, b ∈ [0, 1]`,
`∑ⱼ gⱼ(a) gⱼ(b) = ((a − b)² − |a − b|)/2 + 1/12`. -/
theorem hasSum_watsonSineCentered_mul {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j => watsonSineCentered j a * watsonSineCentered j b)
      (((a - b) ^ 2 - |a - b|) / 2 + 1 / 12) := by
  have h := (((hasSum_watsonSineFun_mul ha hb).sub
    (hasSum_watsonSineFun_mul_integral ha)).sub
    (hasSum_watsonSineFun_mul_integral hb)).add hasSum_integral_watsonSineFun_sq
  convert h using 1
  · funext j
    simp only [watsonSineCentered]
    ring
  · rcases le_total a b with hab | hab
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.2 hab)]; ring
    · rw [min_eq_right hab, abs_of_nonneg (sub_nonneg.2 hab)]; ring

/-! ### Problem 2.13.2 -/

/-- **Problem 2.13.2** (p. 328), the identity
`∫₀¹ (𝔾ₙ(t) − ∫₀¹ 𝔾ₙ(s) ds)² dt = ∑ⱼ 𝔾ₙ(fⱼ)²` at every sample in `[0, 1]`, for
`fⱼ = (π (j+1))⁻¹ √2 sin(π (j+1) ·)`. Here `𝔾ₙ(t) = 𝔾ₙ(1_{(-∞, t]})`. Both sides equal
`n⁻¹ ∑ᵢ ∑ₖ W(yᵢ, yₖ)` with the Watson kernel `W` (see the module docstring). -/
theorem integral_empProc_sub_sq_eq_tsum_watsonSine {n : ℕ} (y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, (empProc (volume.restrict (Icc (0 : ℝ) 1))
        ((Iic t).indicator fun _ => (1 : ℝ)) y - ∫ s in (0 : ℝ)..1,
          empProc (volume.restrict (Icc (0 : ℝ) 1)) ((Iic s).indicator fun _ => (1 : ℝ)) y) ^ 2 =
      ∑' j, empProc (volume.restrict (Icc (0 : ℝ) 1)) (watsonSineFun j) y ^ 2 := by
  rw [integral_empProc_sub_sq_eq_tsum_watson y hy,
    (hasSum_empProc_sq_of_hasSum integral_watsonFun y
      (fun i k => hasSum_watsonFun_mul (hy i) (hy k))).tsum_eq]
  simp_rw [← empProc_watsonSineCentered y]
  exact ((hasSum_empProc_sq_of_hasSum integral_watsonSineCentered y
    (fun i k => hasSum_watsonSineCentered_mul (hy i) (hy k))).tsum_eq).symm

/-- **Problem 2.13.2** (p. 328): the Watson statistic `∫₀¹ (𝔾ₙ(t) − ∫₀¹ 𝔾ₙ(s) ds)² dt` equals
`‖𝔾ₙ‖²_𝓕` for the elliptical class `𝓕 = {∑ⱼ cⱼ √2 sin(π j t) : ∑ⱼ cⱼ² π² j² ≤ 1}`
(`ellipticalClass watsonSineFun`), at every sample in `[0, 1]` (so almost surely under the
uniform law); the supremum is attained. The book's hint (Parseval for the cosine basis) is
replaced by the explicit Watson kernel; see the module docstring. -/
theorem isGreatest_empProc_sq_watsonSineClass {n : ℕ} (y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) :
    IsGreatest ((fun h => empProc (volume.restrict (Icc (0 : ℝ) 1)) h y ^ 2) ''
        ellipticalClass watsonSineFun)
      (∫ t in (0 : ℝ)..1, (empProc (volume.restrict (Icc (0 : ℝ) 1))
        ((Iic t).indicator fun _ => (1 : ℝ)) y - ∫ s in (0 : ℝ)..1,
          empProc (volume.restrict (Icc (0 : ℝ) 1))
            ((Iic s).indicator fun _ => (1 : ℝ)) y) ^ 2) := by
  obtain ⟨h2, hs, hpt⟩ := watsonSine_hypotheses
  rw [integral_empProc_sub_sq_eq_tsum_watsonSine y hy]
  exact isGreatest_empProc_sq_ellipticalClass h2 hs hpt y

/-- The functions of Problem 2.13.2 are not centered: `P f₀ = 2√2/π²`. This is why the
coordinates `𝔾(fⱼ)` of the limit are correlated (the book's remark on p. 328). -/
theorem integral_watsonSineFun_zero :
    ∫ x, watsonSineFun 0 x ∂(volume.restrict (Icc (0 : ℝ) 1)) = 2 * √2 / π ^ 2 := by
  rw [integral_restrict_unitIcc]
  simp only [watsonSineFun, Nat.cast_zero, zero_add, mul_one]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => sin x) pi_ne_zero, integral_sin,
    mul_zero, cos_zero, mul_one, cos_pi]
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring_nf
  rw [mul_inv_cancel₀ hπ, one_mul]

/-- **A check of Problem 2.13.2**: for one observation at `1/2`, `∑ⱼ 𝔾₁(fⱼ)² = 1/12`, the value of
the Watson statistic (`watsonStatistic_single_half`). -/
example : ∑' j, empProc (volume.restrict (Icc (0 : ℝ) 1)) (watsonSineFun j) ![(1 / 2 : ℝ)] ^ 2 =
    1 / 12 := by
  have hy : ∀ i, (![(1 / 2 : ℝ)] : Fin 1 → ℝ) i ∈ Icc (0 : ℝ) 1 := fun i => by
    fin_cases i; norm_num
  rw [← integral_empProc_sub_sq_eq_tsum_watsonSine _ hy, watsonStatistic_single_half]

end EmpiricalProcess
