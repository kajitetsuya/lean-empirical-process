/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.RandomProjectionLimit
import EmpiricalProcess.Weak.HilbertCLT

/-!
# Random projections onto `p ≥ 1` directions: the law of large numbers for `n⁻¹ Zₙᵗ Zₙ`

van der Vaart and Wellner (2023), Example 1.13.5 (random projection, p. 80), the step
"by the law of large numbers the sequence `n⁻¹ Zₙᵗ Zₙ` tends in probability to the identity
matrix `I_p`" for general `p`. The matrix `Zₙ` has `p` independent standard Gaussian columns
`z₁, …, z_p` in a finite-dimensional inner product space `Eₙ` of dimension `dₙ → ∞` (the book:
`Eₙ = ℝⁿ`, `dₙ = n`), and `Zₙᵗ Zₙ` is their Gram matrix `(⟨z_i, z_j⟩)_{i,j}`.

## Main declarations

* `integral_inner_sq_stdGaussian`: `E⟨W, z⟩² = ‖z‖²` for `W` standard Gaussian.
* `integral_norm_sq_stdGaussian`: `E‖W‖² = dim E`.
* `integral_exp_inner_pi_stdGaussian`: given `x, y`, the `2p`-vector `(Zᵗx, Zᵗy)` is centered
  Gaussian with covariance `[[‖x‖² I_p, ⟨x, y⟩ I_p], [⟨x, y⟩ I_p, ‖y‖² I_p]]` (the book's
  covariance display, p. 80), through its characteristic function.
* `measure_inner_gt_le_stdGaussian_prod`: Chebyshev's bound
  `P(|⟨W, W̃⟩| / d > ε) ≤ 1/(ε² d)` for independent standard Gaussian `W, W̃` in dimension `d`.
* `tendsto_measure_gram_stdGaussian`: **the law of large numbers of Example 1.13.5 for general
  `p`**: `⟨z_i, z_j⟩ / dₙ → δ_{ij}` in probability for every `i, j`, i.e.
  `dₙ⁻¹ Zₙᵗ Zₙ → I_p` in probability entrywise.

## Deviations

* The diagonal entries use the strong law of large numbers
  (`tendsto_measure_normSq_stdGaussian`); the off-diagonal entries use Chebyshev's inequality,
  which suffices because `E⟨z_i, z_j⟩² = dₙ` for `i ≠ j`.
* Example 1.13.5 for `p ≥ 1` beyond this step is `condWeakConv_projCoordLaw_iff` in
  `Weak.RandomProjectionGeneral`, which uses the entrywise form
  `tendsto_measure_entryDistOne_gram` of this law of large numbers
  (`Weak.RandomProjectionMatrix`). The case `p = 1` is also proved directly in
  `Weak.RandomProjectionLimit` (`condWeakConv_projLaw_iff`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal

section Gaussian

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem memLp_inner_stdGaussian (z : F) : MemLp (fun w => ⟪w, z⟫) 2 (stdGaussian F) :=
  memLp_inner_of_memLp_norm (Y := id) measurable_id IsGaussian.memLp_two_id.norm z

/-- `E⟨W, z⟩² = ‖z‖²` for a standard Gaussian vector `W` (the covariance of `W` is the
identity). -/
theorem integral_inner_sq_stdGaussian (z : F) : ∫ w, ⟪w, z⟫ ^ 2 ∂stdGaussian F = ‖z‖ ^ 2 := by
  have hv := variance_dual_stdGaussian (E := F) (innerSL ℝ z)
  have h0 : (stdGaussian F)[innerSL ℝ z] = 0 := integral_strongDual_stdGaussian _
  rw [variance_of_integral_eq_zero (innerSL ℝ z).continuous.aemeasurable h0,
    innerSL_apply_norm] at hv
  rw [← hv]
  congr 1
  ext w
  rw [innerSL_apply_apply, real_inner_comm]

theorem lintegral_inner_sq_stdGaussian (z : F) :
    ∫⁻ w, ENNReal.ofReal (⟪w, z⟫ ^ 2) ∂stdGaussian F = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (memLp_inner_stdGaussian z).integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _), integral_inner_sq_stdGaussian]

/-- `E‖W‖² = dim F` for a standard Gaussian vector `W`. -/
theorem integral_norm_sq_stdGaussian :
    ∫ w, ‖w‖ ^ 2 ∂stdGaussian F = (Module.finrank ℝ F : ℝ) := by
  set b := stdOrthonormalBasis ℝ F
  have hsum : ∀ w : F, ‖w‖ ^ 2 = ∑ i, ⟪w, b i⟫ ^ 2 := fun w => by
    rw [← b.sum_sq_inner_right w]
    congr 1
    ext i
    rw [real_inner_comm]
  simp_rw [hsum]
  rw [integral_finsetSum _ fun i _ => (memLp_inner_stdGaussian (b i)).integrable_sq]
  simp_rw [integral_inner_sq_stdGaussian, b.orthonormal.1, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Chebyshev's bound for the inner product of two independent standard Gaussian vectors**:
`P(ε < |⟨W, W̃⟩| / d) ≤ 1/(ε² d)` for `d = dim F > 0`, since `E⟨W, W̃⟩² = E‖W‖² = d`. -/
theorem measure_inner_gt_le_stdGaussian_prod {ε : ℝ} (hε : 0 < ε)
    (hd : 0 < Module.finrank ℝ F) :
    ((stdGaussian F).prod (stdGaussian F))
        {q | ε < |⟪q.1, q.2⟫ / Module.finrank ℝ F|} ≤
      ENNReal.ofReal (1 / (ε ^ 2 * Module.finrank ℝ F)) := by
  set d : ℝ := (Module.finrank ℝ F : ℝ) with hdd
  have hd' : 0 < d := Nat.cast_pos.2 hd
  have hm : Measurable fun q : F × F => ENNReal.ofReal (⟪q.1, q.2⟫ ^ 2) := by fun_prop
  have hint : ∫⁻ q, ENNReal.ofReal (⟪q.1, q.2⟫ ^ 2) ∂(stdGaussian F).prod (stdGaussian F) =
      ENNReal.ofReal d := by
    have hx : ∀ x : F, ∫⁻ y, ENNReal.ofReal (⟪x, y⟫ ^ 2) ∂stdGaussian F =
        ENNReal.ofReal (‖x‖ ^ 2) := fun x => by
      simp_rw [real_inner_comm _ x]
      exact lintegral_inner_sq_stdGaussian x
    have hI : Integrable (fun x : F => ‖x‖ ^ 2) (stdGaussian F) :=
      (IsGaussian.memLp_two_id (μ := stdGaussian F)).norm.integrable_sq
    rw [lintegral_prod _ hm.aemeasurable]
    simp only [hx]
    rw [← ofReal_integral_eq_lintegral_ofReal
      hI (Eventually.of_forall fun _ => sq_nonneg _),
      integral_norm_sq_stdGaussian]
  have hpos : (0 : ℝ) < (ε * d) ^ 2 := by positivity
  calc ((stdGaussian F).prod (stdGaussian F)) {q | ε < |⟪q.1, q.2⟫ / d|}
      ≤ ((stdGaussian F).prod (stdGaussian F))
          {q | ENNReal.ofReal ((ε * d) ^ 2) ≤ ENNReal.ofReal (⟪q.1, q.2⟫ ^ 2)} := by
        refine measure_mono fun q hq => ?_
        simp only [mem_ofPred_eq] at hq ⊢
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_div, abs_of_pos hd', lt_div_iff₀ hd'] at hq
        rw [← sq_abs ⟪q.1, q.2⟫]
        exact pow_le_pow_left₀ (by positivity) hq.le 2
    _ ≤ (∫⁻ q, ENNReal.ofReal (⟪q.1, q.2⟫ ^ 2) ∂(stdGaussian F).prod (stdGaussian F)) /
          ENNReal.ofReal ((ε * d) ^ 2) :=
        meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.ofReal_pos.2 hpos).ne'
          ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (1 / (ε ^ 2 * d)) := by
        rw [hint, ← ENNReal.ofReal_div_of_pos hpos]
        congr 1
        field_simp

/-- **The conditional characteristic function for `p` directions** (Example 1.13.5, p. 80): for
independent standard Gaussian `z₁, …, z_p` and fixed `x, y`, the `2p`-vector
`(Zᵗx, Zᵗy) = (⟨z_i, x⟩, ⟨z_i, y⟩)_{i ≤ p}` is centered Gaussian with covariance
`[[‖x‖² I_p, ⟨x, y⟩ I_p], [⟨x, y⟩ I_p, ‖y‖² I_p]]` (the book's display, before scaling by
`n⁻¹`): `E exp(i ∑_i (s_i⟨z_i, x⟩ + t_i⟨z_i, y⟩)) =
exp(−(‖s‖²‖x‖² + 2⟨s, t⟩⟨x, y⟩ + ‖t‖²‖y‖²)/2)`. -/
theorem integral_exp_inner_pi_stdGaussian {p : ℕ} (x y : F) (s t : Fin p → ℝ) :
    ∫ z, Complex.exp (((∑ i, (s i * ⟪z i, x⟫ + t i * ⟪z i, y⟫) : ℝ) : ℂ) * Complex.I)
      ∂(Measure.pi fun _ : Fin p => stdGaussian F) =
      Complex.exp ((-((∑ i, s i ^ 2) * ‖x‖ ^ 2 + 2 * (∑ i, s i * t i) * ⟪x, y⟫ +
        (∑ i, t i ^ 2) * ‖y‖ ^ 2) / 2 : ℝ)) := by
  have h1 : ∀ z : Fin p → F,
      Complex.exp (((∑ i, (s i * ⟪z i, x⟫ + t i * ⟪z i, y⟫) : ℝ) : ℂ) * Complex.I) =
        ∏ i, Complex.exp (((s i * ⟪z i, x⟫ + t i * ⟪z i, y⟫ : ℝ) : ℂ) * Complex.I) := by
    intro z
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod (f := fun i (w : F) =>
    Complex.exp (((s i * ⟪w, x⟫ + t i * ⟪w, y⟫ : ℝ) : ℂ) * Complex.I))]
  simp_rw [integral_exp_inner_stdGaussian]
  rw [← Complex.exp_sum]
  congr 1
  have hi : ∀ i, ‖s i • x + t i • y‖ ^ 2 =
      s i ^ 2 * ‖x‖ ^ 2 + 2 * (s i * t i) * ⟪x, y⟫ + t i ^ 2 * ‖y‖ ^ 2 := by
    intro i
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have key : ∑ i, -‖s i • x + t i • y‖ ^ 2 / 2 =
      -((∑ i, s i ^ 2) * ‖x‖ ^ 2 + 2 * (∑ i, s i * t i) * ⟪x, y⟫ +
        (∑ i, t i ^ 2) * ‖y‖ ^ 2) / 2 := by
    simp_rw [hi]
    rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum]
  rw [← key]
  push_cast
  rfl

end Gaussian

section Gram

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]

/-- **The law of large numbers of Example 1.13.5 for general `p`** (p. 80): let
`Zₙ = (z₁, …, z_p)` have independent standard Gaussian columns in `Eₙ`, `dₙ = dim Eₙ → ∞`.
Then `dₙ⁻¹ Zₙᵗ Zₙ → I_p` in probability: for all `i, j` and `ε > 0`,
`P(|⟨z_i, z_j⟩ / dₙ − δ_{ij}| > ε) → 0`. -/
theorem tendsto_measure_gram_stdGaussian {p : ℕ}
    (hd : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop) (i j : Fin p) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin p => stdGaussian (E n))
      {z | ε < |⟪z i, z j⟫ / Module.finrank ℝ (E n) - if i = j then 1 else 0|}) atTop
      (𝓝 0) := by
  by_cases hij : i = j
  · subst hij
    refine (tendsto_measure_normSq_stdGaussian hd hε).congr fun n => ?_
    have hset : {z : Fin p → E n | ε < |⟪z i, z i⟫ / Module.finrank ℝ (E n) -
        if i = i then 1 else 0|} =
        (fun z : Fin p → E n => z i) ⁻¹' {w | ε < |‖w‖ ^ 2 / Module.finrank ℝ (E n) - 1|} := by
      ext z
      simp
    rw [hset, ← Measure.map_apply (measurable_pi_apply i)
      (measurableSet_lt measurable_const (by fun_prop)),
      (measurePreserving_eval (fun _ : Fin p => stdGaussian (E n)) i).map_eq]
  · -- off-diagonal entries: Chebyshev
    have hpair : ∀ n, (Measure.pi fun _ : Fin p => stdGaussian (E n)).map
        (fun z => (z i, z j)) = (stdGaussian (E n)).prod (stdGaussian (E n)) := by
      intro n
      have hind := (iIndepFun_pi (μ := fun _ : Fin p => stdGaussian (E n))
        (X := fun _ => id) fun _ => aemeasurable_id).indepFun hij
      rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable).1 hind,
        (measurePreserving_eval (fun _ : Fin p => stdGaussian (E n)) i).map_eq,
        (measurePreserving_eval (fun _ : Fin p => stdGaussian (E n)) j).map_eq]
    have hlim : Tendsto (fun n => ENNReal.ofReal (1 / (ε ^ 2 * Module.finrank ℝ (E n))))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have h1 : Tendsto (fun n => ε ^ 2 * (Module.finrank ℝ (E n) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hd).const_mul_atTop (by positivity)
      simp only [one_div]
      exact h1.inv_tendsto_atTop
    have hev : ∀ᶠ n in atTop, 0 < Module.finrank ℝ (E n) := hd.eventually_gt_atTop 0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hev] with n hn
    have hset : {z : Fin p → E n | ε < |⟪z i, z j⟫ / Module.finrank ℝ (E n) -
        if i = j then 1 else 0|} = (fun z : Fin p → E n => (z i, z j)) ⁻¹'
          {q | ε < |⟪q.1, q.2⟫ / Module.finrank ℝ (E n)|} := by
      ext z
      simp [hij]
    rw [hset, ← Measure.map_apply (by fun_prop)
      (measurableSet_lt measurable_const (by fun_prop)), hpair n]
    exact measure_inner_gt_le_stdGaussian_prod hε hn

end Gram

/-- **Non-vacuity of `tendsto_measure_gram_stdGaussian`**: `Eₙ = ℝⁿ` (the book's setting) with
`p = 2`. -/
example (i j : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin 2 => stdGaussian (EuclideanSpace ℝ (Fin n)))
      {z | ε < |⟪z i, z j⟫ / Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
        if i = j then 1 else 0|}) atTop (𝓝 0) :=
  tendsto_measure_gram_stdGaussian (E := fun n => EuclideanSpace ℝ (Fin n))
    (by simp only [finrank_euclideanSpace_fin]; exact tendsto_id) i j hε

end EmpiricalProcess
