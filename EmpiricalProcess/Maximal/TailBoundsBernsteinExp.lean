/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.TailBoundsBernsteinPoly
import EmpiricalProcess.Maximal.TailBoundsHoeffdingExp

/-!
# Bernstein-type tail bounds for `‖𝔾ₙ‖_F` under exponential uniform entropy

van der Vaart and Wellner (2023), §2.14.6, **Theorem 2.14.37** (printed p. 349) and its proof
(pp. 355–356): for a pointwise separable class `F` of measurable functions `f : 𝒳 → [0, 1]`
with `sup_Q log N(ε, F, L₂(Q)) ≤ K (1/ε)^W` (2.14.27), `0 < W < 2`, `σ_F² ≤ σ² ≤ 1`,
`0 < u < 1` and `δ > 0`, with `p = W(6 − W)/(2 − W)` and `x = t/σ`,
`P(‖𝔾ₙ‖_F > t) ≤ C exp(D σ^{−W} x^{p(1−u)+δ} + 5x^{2u}) exp(−(1/2) t²/(σ² + (3x^u + t)/√n))`
for every `t > 0`, with `C`, `D` depending on `K`, `W` and `δ` only (the book; here they also
depend on `u`, see below).

## Main results

* `measure_lt_iSup_abs_empProc_le_expCovering_bernstein`: the bound with the exponent
  `p(1 − u) + δ` replaced by any `e > 3W(1 − u)`.
* `measure_lt_iSup_abs_empProc_le_expCovering_bernstein'`: **Theorem 2.14.37** in the book's
  form (`3W ≤ p` for `0 ≤ W < 2`), except that `C` and `D` may depend on `u`.

## Deviations from the book

* The constants `C` and `D` depend on `u` as well as on `K`, `W` and `δ` (the book: `K`, `W`
  and `δ` only). The threshold beyond which the chaining argument applies involves
  `6^{1/(2−2u)}`, `4^{1/(2u)}` and `x^{2e/W − 3(2−2u)}`, which degenerate as `u → 0` or
  `u → 1`; uniformity in `u` is not proved. (For the book's tuning the factor of
  Lemma 2.14.41 is about `1 − (t/σ)^{−2u}`, which tends to `0` as `u → 0`.)
* The tuning constants are the library's own: with `X = x^{2−2u}`, `m = ⌈X⌉ + 1`,
  `a = b = 1 − 1/X`, `s = 3x^u/√n`, geometric nets `ε_q = σ x^{−e/W} 2^{−q}` and geometric
  weights `η_q = X^{−1}((1 − ς)/2)((1 + ς)/2)^q` with `ς = 2^{W/2−1}`, in place of the book's
  polynomial choices; the series is summed as a geometric series.
* The coarsest net is taken inside the class, so that the variance bound on the event `C_n`
  applies to the net element itself (the book applies it to `π_{q₀} f` without comment).
* The case `D σ^{−W} x^e ≥ x²/2`, in which the bound exceeds `1`, is treated separately; in the
  other case the entropy `K σ^{−W} ε^{−W}` is at most a multiple of `x²` and the chaining series
  is summed. (The book's condition `t^{2−Wr/2} ≥ C σ^{2−Wr/2−W}` (p. 355) plays this role.)
* `P*(C_n)` is bounded by Theorem 2.14.29 in the form proved in the library, applied at sample
  size `N = mn` to the countable classes `G` and `G²` (the latter with `2^W K` in place of `K`).
* The book's hypothesis `0 < p(1 − u) < 2` is not needed, nor is `σ ≤ 1`; `K ≥ 0`.
  (2.14.27) is needed only for the empirical measures of finite populations
  (`HasExpEmpiricalCovering`).

## Non-vacuity

The example at the end of the file applies the theorem to a single measurable
`[0, 1]`-valued function (`K = 0`, `W = 1/10`, `u = 2/5`, `e = 1/2`); for fixed `σ` and `n`
the bound tends to `0` as `t → ∞`.
-/

namespace EmpiricalProcess.SamplingWithoutReplacement

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Squares under exponential entropy -/

omit [MeasurableSpace 𝒳] in
/-- The squares of a `[0, 1]`-valued class with exponential empirical covering numbers
`exp(K (1/ε)^W)` have exponential empirical covering numbers `exp(2^W K (1/ε)^W)` (p. 355). -/
theorem hasExpEmpiricalCovering_sq {F : Set (𝒳 → ℝ)}
    (hF01 : ∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) {K W : ℝ} (hcov : HasExpEmpiricalCovering F K W) :
    HasExpEmpiricalCovering ((fun f : 𝒳 → ℝ => fun x => f x ^ 2) '' F) (2 ^ W * K) W := by
  classical
  intro N z ε hε
  obtain ⟨T, hTc, hT⟩ := hcov N z (ε / 2) (by positivity)
  refine ⟨T.image fun g => fun i => clipUnit g i ^ 2, ?_, exists_net_sq hF01 hT⟩
  refine (Nat.cast_le.2 Finset.card_image_le).trans (hTc.trans (le_of_eq ?_))
  congr 1
  rw [show 1 / (ε / 2) = 2 * (1 / ε) by field_simp, Real.mul_rpow zero_le_two (by positivity)]
  ring

/-! ### The tuning constants -/

/-- The population multiple `m = ⌈X⌉ + 1`. -/
noncomputable def bernExpM (X : ℝ) : ℕ := ⌈X⌉₊ + 1

/-- The link weights `η_q = X^{−1}((1 − ς)/2)((1 + ς)/2)^q`, `ς = 2^{W/2 − 1}`. -/
noncomputable def bernExpEta (X W : ℝ) (q : ℕ) : ℝ :=
  1 / X * ((1 - expS W) / 2) * ((1 + expS W) / 2) ^ q

/-- The covering radii `σ/(2Γ) 2^{−q}`; the chaining radii are twice these. -/
noncomputable def bernExpRad (σ Γ : ℝ) (q : ℕ) : ℝ := σ / (2 * Γ) * (1 / 2) ^ q

theorem one_lt_bernExpM {X : ℝ} (hX : 0 < X) : 1 < bernExpM X := by
  have : 0 < ⌈X⌉₊ := Nat.ceil_pos.2 hX
  unfold bernExpM; omega

theorem bernExpM_bounds {X : ℝ} (hX : 2 ≤ X) :
    X ≤ (bernExpM X : ℝ) - 1 ∧ (bernExpM X : ℝ) ≤ 2 * X := by
  have hmr : (bernExpM X : ℝ) = ⌈X⌉₊ + 1 := by unfold bernExpM; push_cast; ring
  refine ⟨by rw [hmr]; simp [Nat.le_ceil], ?_⟩
  rw [hmr]
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ X by linarith)
  linarith

theorem bernExp_rho_bounds {X : ℝ} (hX : 4 ≤ X) :
    1 - 1 / X ≤ ((bernExpM X : ℝ) - 1) / bernExpM X ∧
      3 / 4 ≤ ((bernExpM X : ℝ) - 1) / bernExpM X := by
  obtain ⟨hmlo, -⟩ := bernExpM_bounds (by linarith : (2 : ℝ) ≤ X)
  have hm0 : (0 : ℝ) < bernExpM X := by linarith
  have hx4 : 1 / X ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h : 1 - 1 / X ≤ ((bernExpM X : ℝ) - 1) / bernExpM X := by
    rw [sub_div, div_self hm0.ne', sub_le_sub_iff_left]
    apply one_div_le_one_div_of_le (by linarith); linarith
  exact ⟨h, by linarith⟩

private theorem one_sub_inv_bounds {X : ℝ} (hX : 4 ≤ X) : 3 / 4 ≤ 1 - 1 / X ∧ 1 - 1 / X < 1 := by
  have hx4 : 1 / X ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have : 0 < 1 / X := by have : 0 < X := by linarith
                         positivity
  constructor <;> linarith

theorem one_sub_inv_add_sum_bernExpEta_le {X W : ℝ} (hX : 0 < X) (hW : W < 2) (Q : ℕ) :
    1 - 1 / X + ∑ q ∈ range Q, bernExpEta X W q ≤ 1 := by
  have hs0 := expS_pos W
  have hs1 := expS_lt_one hW
  have hg : ((1 - expS W) / 2) * ∑ q ∈ range Q, ((1 + expS W) / 2) ^ q ≤ 1 := by
    rw [geom_sum_eq (by linarith)]
    have : (0 : ℝ) ≤ ((1 + expS W) / 2) ^ Q := by positivity
    have hd : (1 + expS W) / 2 - 1 = -((1 - expS W) / 2) := by ring
    rw [hd, mul_div_assoc', div_neg, mul_comm, ← neg_div, div_le_one (by linarith)]
    nlinarith
  simp only [bernExpEta, mul_assoc, ← Finset.mul_sum]
  have h0 : 0 ≤ 1 / X := by positivity
  have := mul_le_mul_of_nonneg_left hg h0
  linarith

theorem bernExpEta_nonneg {X W : ℝ} (hX : 0 < X) (hW : W < 2) (q : ℕ) :
    0 ≤ bernExpEta X W q := by
  have := expS_lt_one hW; have := expS_pos W
  unfold bernExpEta
  exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (pow_nonneg (by linarith) _)

theorem bernExpRad_pos {σ Γ : ℝ} (hσ : 0 < σ) (hΓ : 0 < Γ) (q : ℕ) : 0 < bernExpRad σ Γ q := by
  unfold bernExpRad; positivity

theorem tendsto_two_mul_bernExpRad (σ Γ : ℝ) :
    Tendsto (fun q => 2 * bernExpRad σ Γ q) atTop (𝓝 0) := by
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (σ / (2 * Γ))).const_mul 2
  simpa only [bernExpRad, mul_zero] using this

/-- `(1/rad_q)^W = 2^W Γ^W (1/σ)^W (4ς²)^q`. -/
theorem one_div_bernExpRad_rpow {σ Γ : ℝ} (hσ : 0 < σ) (hΓ : 0 < Γ) (W : ℝ) (q : ℕ) :
    (1 / bernExpRad σ Γ q) ^ W = 2 ^ W * Γ ^ W * (1 / σ) ^ W * (4 * expS W ^ 2) ^ q := by
  have e : 1 / bernExpRad σ Γ q = 2 * Γ * (1 / σ) * 2 ^ q := by
    unfold bernExpRad; field_simp; rw [← mul_pow]; norm_num
  rw [e, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
    (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (2 : ℝ) q, ← Real.rpow_mul zero_le_two, mul_comm (q : ℝ) W,
    Real.rpow_mul zero_le_two, Real.rpow_natCast, two_rpow_eq_expS]

/-! ### The exponents -/

/-- `n u² = τ₀² a² ρ²` for `u = τ₀/√n · a · n'/N`, `ρ = (m − 1)/m`. -/
private theorem n_mul_sq_threshold {τ₀ a : ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n) :
    (n : ℝ) * (τ₀ / √n * a * (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ)) ^ 2 =
      τ₀ ^ 2 * a ^ 2 * (((m : ℝ) - 1) / m) ^ 2 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (((m - 1) * n : ℕ) : ℝ) = ((m : ℝ) - 1) * n := by
    rw [Nat.cast_mul, Nat.cast_sub hm]; push_cast; ring
  have hnn : (((m * n : ℕ)) : ℝ) = (m : ℝ) * n := by push_cast; ring
  rw [hn', hnn]
  field_simp
  rw [Real.sq_sqrt hnr.le]
  ring

/-- `0 ≤ u a ≤ τ₀/√n` for `0 ≤ a ≤ 1`. -/
private theorem threshold_mul_le {τ₀ a : ℝ} (hτ : 0 ≤ τ₀) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (m n : ℕ) :
    0 ≤ τ₀ / √n * a * (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) * a ∧
      τ₀ / √n * a * (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) * a ≤ τ₀ / √n := by
  set r := (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr]
    exact div_le_one_of_le₀ (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
      (Nat.cast_nonneg _)
  have e : τ₀ / √n * a * (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) * a =
      τ₀ / √n * (a * r * a) := by rw [hr]; ring
  have hp : a * r * a ≤ 1 := by
    have h1 : a * r ≤ 1 := by nlinarith
    have h2 : 0 ≤ a * r := by positivity
    nlinarith
  have h0 : 0 ≤ τ₀ / √n := by positivity
  rw [e]
  exact ⟨by positivity, mul_le_of_le_one_right h0 hp⟩

/-- The Devroye factor: `σ²/((1 − a)²τ²n') ≤ 1/4` for `a = 1 − 1/X`, `τ = σx/√n`, `m − 1 ≥ X`
and `x² ≥ 4X`. -/
theorem bernExp_devroye_le {σ x X : ℝ} (hσ : 0 < σ) (hx : 0 < x) (hX : 2 ≤ X)
    (hxX : 4 * X ≤ x ^ 2) {n : ℕ} (hn : 0 < n) :
    σ ^ 2 / ((1 - (1 - 1 / X)) ^ 2 * (σ * x / √n) ^ 2 *
      (((bernExpM X - 1) * n : ℕ) : ℝ)) ≤ 1 / 4 := by
  obtain ⟨hmlo, -⟩ := bernExpM_bounds hX
  have hm1 := one_lt_bernExpM (by linarith : (0 : ℝ) < X)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (((bernExpM X - 1) * n : ℕ) : ℝ) = ((bernExpM X : ℝ) - 1) * n := by
    rw [Nat.cast_mul, Nat.cast_sub hm1.le]; push_cast; ring
  have hX0 : 0 < X := by linarith
  rw [hn', div_pow, Real.sq_sqrt hnr.le, show 1 - (1 - 1 / X) = 1 / X by ring]
  have e : (1 / X) ^ 2 * ((σ * x) ^ 2 / n) * (((bernExpM X : ℝ) - 1) * n) =
      σ ^ 2 * (x ^ 2 * ((bernExpM X : ℝ) - 1) / X ^ 2) := by
    field_simp
  rw [e, div_mul_eq_div_div, div_self (by positivity)]
  have h4 : 4 ≤ x ^ 2 * ((bernExpM X : ℝ) - 1) / X ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul hxX hmlo hX0.le (by positivity)
    nlinarith
  exact one_div_le_one_div_of_le (by norm_num) h4

/-- The Bernstein exponent: with `a = b = 1 − 1/X` (`X ≥ 6`), `ρ = (m − 1)/m ≥ a`,
`v₀ = σ² + 3x^u/√n` and `ub ≤ σx/√n`, the exponent `nu²b²/(2v₀ + 2ub/3)` is at least
`T − 3x²/X` with `T = (1/2)(σx)²/(σ² + (3x^u + σx)/√n)`. -/
theorem bernExp_exponent_le {σ x X xu : ℝ} (hσ : 0 < σ) (hx : 0 < x) (hX : 6 ≤ X)
    (hxu : 0 ≤ xu) {n : ℕ} (hn : 0 < n) {m : ℕ} (hm : 1 ≤ m)
    (hρ : 1 - 1 / X ≤ ((m : ℝ) - 1) / m) {ρ' : ℝ} (hρ' : ρ' = xu / √n) :
    -(n * (σ * x / √n * (1 - 1 / X) * (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) *
        (1 - 1 / X)) ^ 2) /
      (2 * (σ ^ 2 + 3 * ρ') + 2 * (σ * x / √n * (1 - 1 / X) * (((m - 1) * n : ℕ) : ℝ) /
        ((m * n : ℕ) : ℝ) * (1 - 1 / X)) * 1 / 3) ≤
      3 * (x ^ 2 / X) + -(1 / 2 * (σ * x) ^ 2 / (σ ^ 2 + (3 * xu + σ * x) / √n)) := by
  have hX0 : 0 < X := by linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  set a := 1 - 1 / X with ha
  have hab := one_sub_inv_bounds (by linarith : (4 : ℝ) ≤ X)
  set U := σ * x / √n * a * (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) with hU
  obtain ⟨hUb0, hUb⟩ := threshold_mul_le (by positivity : 0 ≤ σ * x) (by linarith) hab.2.le m n
  rw [← hU] at hUb0 hUb
  have hnu : (n : ℝ) * U ^ 2 = (σ * x) ^ 2 * a ^ 2 * (((m : ℝ) - 1) / m) ^ 2 :=
    n_mul_sq_threshold hm hn
  set ρm := ((m : ℝ) - 1) / m
  set Num := (n : ℝ) * (U * a) ^ 2 with hNum
  have hNum' : Num = (σ * x) ^ 2 * (a ^ 4 * ρm ^ 2) := by
    rw [hNum, mul_pow, ← mul_assoc, hnu]; ring
  have h6 : 1 - 6 / X ≤ a ^ 4 * ρm ^ 2 := by
    have ha0 : 0 ≤ a := by linarith
    have hρ2 : a ^ 2 ≤ ρm ^ 2 := pow_le_pow_left₀ ha0 hρ 2
    have hb := one_add_mul_le_pow (a := -(1 / X)) (by
      have : 1 / X ≤ 1 / 6 := by rw [div_le_div_iff₀ hX0 (by norm_num)]; linarith
      linarith) 6
    have h6' : 1 - 6 * (1 / X) ≤ a ^ 6 := by
      rw [ha, sub_eq_add_neg]; push_cast at hb; linarith
    have : a ^ 6 ≤ a ^ 4 * ρm ^ 2 := by
      have : a ^ 6 = a ^ 4 * a ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hρ2 (by positivity)
    have e : 6 / X = 6 * (1 / X) := by ring
    linarith
  have hlow : (σ * x) ^ 2 * (1 - 6 / X) ≤ Num := by
    rw [hNum']; exact mul_le_mul_of_nonneg_left h6 (by positivity)
  have hlow0 : 0 ≤ (σ * x) ^ 2 * (1 - 6 / X) := by
    have : 6 / X ≤ 1 := by rw [div_le_one hX0]; linarith
    have : 0 ≤ 1 - 6 / X := by linarith
    positivity
  set D := 2 * (σ ^ 2 + 3 * ρ') + 2 * (U * a) * 1 / 3 with hD
  set DT := 2 * (σ ^ 2 + (3 * xu + σ * x) / √n) with hDT
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hD0 : 0 < D := by rw [hD, hρ']; positivity
  have hDDT : D ≤ DT := by
    have e1 : (3 * xu + σ * x) / √(n : ℝ) = 3 * (xu / √n) + σ * x / √n := by ring
    rw [hD, hDT, hρ', e1]
    linarith
  have hDT2 : 2 * σ ^ 2 ≤ DT := by
    rw [hDT]
    have : 0 ≤ (3 * xu + σ * x) / √(n : ℝ) := by positivity
    linarith
  have h1 : (σ * x) ^ 2 * (1 - 6 / X) / DT ≤ Num / D :=
    div_le_div₀ (hlow0.trans hlow) hlow hD0 hDDT
  have h2 : (σ * x) ^ 2 * (6 / X) / DT ≤ 3 * (x ^ 2 / X) := by
    rw [div_le_iff₀ (by linarith)]
    have e : 3 * (x ^ 2 / X) * DT = (σ * x) ^ 2 * (6 / X) + 3 * (x ^ 2 / X) * (DT - 2 * σ ^ 2) := by
      ring
    have : 0 ≤ 3 * (x ^ 2 / X) * (DT - 2 * σ ^ 2) := by
      have : 0 ≤ DT - 2 * σ ^ 2 := by linarith
      positivity
    linarith
  have e2 : 1 / 2 * (σ * x) ^ 2 / (σ ^ 2 + (3 * xu + σ * x) / √n) = (σ * x) ^ 2 / DT := by
    rw [hDT, one_div_mul_eq_div, div_div]
  have e3 : (σ * x) ^ 2 * (1 - 6 / X) / DT = (σ * x) ^ 2 / DT - (σ * x) ^ 2 * (6 / X) / DT := by
    ring
  rw [neg_div, e2]
  linarith

/-- The link exponent: `E_q ≥ (1 + ς)^{2q} A` with `A = x²Γ²(1 − ς)²/(80X³)`. -/
theorem bernExp_link_exponent_ge {σ x X Γ W : ℝ} (hσ : 0 < σ) (hx : 0 < x) (hX : 4 ≤ X)
    (hΓ : 0 < Γ) (hW : W < 2) {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m) (hm2 : (m : ℝ) ≤ 2 * X)
    (hρ : 3 / 4 ≤ ((m : ℝ) - 1) / m) (q : ℕ) :
    (1 + expS W) ^ (2 * q) * (x ^ 2 * Γ ^ 2 * (1 - expS W) ^ 2 / (80 * X ^ 3)) ≤
      n * (σ * x / √n * (1 - 1 / X) * (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) *
        bernExpEta X W q) ^ 2 /
      (m * (2 * ((2 * bernExpRad σ Γ (q + 1)) ^ 2 + (2 * bernExpRad σ Γ q) ^ 2))) := by
  have hX0 : 0 < X := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hnu := n_mul_sq_threshold (τ₀ := σ * x) (a := 1 - 1 / X) hm hn
  have hab := one_sub_inv_bounds hX
  have hs0 := expS_pos W
  have hs1 := expS_lt_one hW
  have hgh : ((1 + expS W) / 2) ^ q = (1 + expS W) ^ q * (1 / 2) ^ q := by
    rw [← mul_pow]; ring_nf
  have hp : ((1 : ℝ) / 2) ^ (q + 1) = (1 / 2) ^ q * (1 / 2) := by rw [pow_succ]
  have key : n * (σ * x / √n * (1 - 1 / X) * (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) *
        bernExpEta X W q) ^ 2 /
      (m * (2 * ((2 * bernExpRad σ Γ (q + 1)) ^ 2 + (2 * bernExpRad σ Γ q) ^ 2))) =
      (1 - 1 / X) ^ 2 * (((m : ℝ) - 1) / m) ^ 2 * (1 - expS W) ^ 2 *
        ((1 + expS W) ^ q) ^ 2 * x ^ 2 * Γ ^ 2 / (10 * m * X ^ 2) := by
    rw [mul_pow, ← mul_assoc, hnu]
    simp only [bernExpEta, bernExpRad, hp, hgh]
    field_simp
    ring
  rw [key, le_div_iff₀ (by positivity)]
  set a := 1 - 1 / X
  set ρ := ((m : ℝ) - 1) / m
  set s := expS W
  have haρ : (1 : ℝ) / 4 ≤ a ^ 2 * ρ ^ 2 := by
    have : (3 / 4 : ℝ) ^ 2 * (3 / 4) ^ 2 ≤ a ^ 2 * ρ ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) hab.1 2) (pow_le_pow_left₀ (by norm_num) hρ 2)
        (by positivity) (by positivity)
    norm_num at this; linarith
  have hpow : (1 + s) ^ (2 * q) = ((1 + s) ^ q) ^ 2 := by rw [pow_mul']
  rw [hpow]
  set Y := ((1 + s) ^ q) ^ 2 * (1 - s) ^ 2 * x ^ 2 * Γ ^ 2
  have hY : 0 ≤ Y := by positivity
  have e1 : ((1 + s) ^ q) ^ 2 * (x ^ 2 * Γ ^ 2 * (1 - s) ^ 2 / (80 * X ^ 3)) * (10 * m * X ^ 2) =
      Y * m / (8 * X) := by
    simp only [Y]; field_simp; norm_num
  have e2 : a ^ 2 * ρ ^ 2 * (1 - s) ^ 2 * ((1 + s) ^ q) ^ 2 * x ^ 2 * Γ ^ 2 =
      (a ^ 2 * ρ ^ 2) * Y := by simp only [Y]; ring
  rw [e1, e2]
  have h1 : Y * m / (8 * X) ≤ Y / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : Y / 4 ≤ (a ^ 2 * ρ ^ 2) * Y := by nlinarith
  linarith

/-- The link terms: if the log-cardinalities satisfy `K (1/rad_q)^W ≤ Λ (4ς²)^q` and
`10Λ ≤ A`, then `2 N_{q+1} N_q e^{−E_q} ≤ 2 e^{−A/2} (e^{−ςA})^q`. -/
theorem bernExp_link_term_le {σ x X Γ W K Λ : ℝ} (hσ : 0 < σ) (hx : 0 < x) (hX : 4 ≤ X)
    (hΓ : 0 < Γ) (hW : W < 2) {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m) (hm2 : (m : ℝ) ≤ 2 * X)
    (hρ : 3 / 4 ≤ ((m : ℝ) - 1) / m)
    (hlog : ∀ q : ℕ, K * (1 / bernExpRad σ Γ q) ^ W ≤ Λ * (4 * expS W ^ 2) ^ q)
    (hΛ : 0 ≤ Λ) (hA : 10 * Λ ≤ x ^ 2 * Γ ^ 2 * (1 - expS W) ^ 2 / (80 * X ^ 3)) (q : ℕ) :
    2 * (exp (K * (1 / bernExpRad σ Γ (q + 1)) ^ W) * exp (K * (1 / bernExpRad σ Γ q) ^ W)) *
        exp (-(n * (σ * x / √n * (1 - 1 / X) * (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) *
          bernExpEta X W q) ^ 2) /
          (m * (2 * ((2 * bernExpRad σ Γ (q + 1)) ^ 2 + (2 * bernExpRad σ Γ q) ^ 2)))) ≤
      2 * exp (-(x ^ 2 * Γ ^ 2 * (1 - expS W) ^ 2 / (80 * X ^ 3)) / 2) *
        exp (-(expS W * (x ^ 2 * Γ ^ 2 * (1 - expS W) ^ 2 / (80 * X ^ 3)))) ^ q := by
  have hs0 := expS_pos W
  have hs1 := expS_lt_one hW
  have hE := bernExp_link_exponent_ge hσ hx hX hΓ hW hn hm hm2 hρ q
  rw [neg_div]
  set s := expS W
  set A := x ^ 2 * Γ ^ 2 * (1 - s) ^ 2 / (80 * X ^ 3)
  set E := n * (σ * x / √n * (1 - 1 / X) * (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) *
    bernExpEta X W q) ^ 2 /
    (m * (2 * ((2 * bernExpRad σ Γ (q + 1)) ^ 2 + (2 * bernExpRad σ Γ q) ^ 2)))
  have h4 : (4 * s ^ 2) ^ q ≤ (1 + s) ^ (2 * q) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) q
  have hB : 1 + ((2 * q : ℕ) : ℝ) * s ≤ (1 + s) ^ (2 * q) := one_add_mul_le_pow (by linarith) _
  push_cast at hB
  set P := (1 + s) ^ (2 * q)
  have hP0 : 0 ≤ (4 * s ^ 2) ^ q := by positivity
  have hsum : K * (1 / bernExpRad σ Γ (q + 1)) ^ W + K * (1 / bernExpRad σ Γ q) ^ W ≤
      5 * Λ * P := by
    have h1 := hlog (q + 1)
    have h2 := hlog q
    rw [pow_succ] at h1
    have h44 : 4 * s ^ 2 ≤ 4 := by nlinarith
    have : (4 * s ^ 2) ^ q * (4 * s ^ 2) + (4 * s ^ 2) ^ q ≤ 5 * P := by
      nlinarith [mul_le_mul_of_nonneg_left h44 hP0]
    nlinarith [mul_le_mul_of_nonneg_left this hΛ]
  have hexp : K * (1 / bernExpRad σ Γ (q + 1)) ^ W + K * (1 / bernExpRad σ Γ q) ^ W + -E ≤
      -A / 2 + q * -(s * A) := by
    have hA0 : 0 ≤ A := by positivity
    have hP : 0 ≤ P := le_trans (by positivity) h4
    have : 5 * Λ * P ≤ P * A / 2 := by nlinarith [mul_le_mul_of_nonneg_left hA hP]
    nlinarith [mul_le_mul_of_nonneg_right hB hA0]
  calc 2 * (exp (K * (1 / bernExpRad σ Γ (q + 1)) ^ W) * exp (K * (1 / bernExpRad σ Γ q) ^ W)) *
        exp (-E) =
        2 * exp (K * (1 / bernExpRad σ Γ (q + 1)) ^ W + K * (1 / bernExpRad σ Γ q) ^ W + -E) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ 2 * exp (-A / 2 + q * -(s * A)) := by gcongr
    _ = _ := by rw [Real.exp_add, Real.exp_natCast_mul, neg_div]; ring

/-- The series of link terms is at most `4 e^{−A/2}` when `ςA ≥ 1`. -/
theorem bernExp_series_le {σ x X Γ W K Λ : ℝ} (hσ : 0 < σ) (hx : 0 < x) (hX : 4 ≤ X)
    (hΓ : 0 < Γ) (hW : W < 2) {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m) (hm2 : (m : ℝ) ≤ 2 * X)
    (hρ : 3 / 4 ≤ ((m : ℝ) - 1) / m)
    (hlog : ∀ q : ℕ, K * (1 / bernExpRad σ Γ q) ^ W ≤ Λ * (4 * expS W ^ 2) ^ q)
    (hΛ : 0 ≤ Λ) (hA : 10 * Λ ≤ x ^ 2 * Γ ^ 2 * (1 - expS W) ^ 2 / (80 * X ^ 3))
    (hA3 : 1 ≤ expS W * (x ^ 2 * Γ ^ 2 * (1 - expS W) ^ 2 / (80 * X ^ 3))) :
    ∑' q, ENNReal.ofReal (2 * (exp (K * (1 / bernExpRad σ Γ (q + 1)) ^ W) *
        exp (K * (1 / bernExpRad σ Γ q) ^ W)) *
        exp (-(n * (σ * x / √n * (1 - 1 / X) * (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) *
          bernExpEta X W q) ^ 2) /
          (m * (2 * ((2 * bernExpRad σ Γ (q + 1)) ^ 2 + (2 * bernExpRad σ Γ q) ^ 2))))) ≤
      ENNReal.ofReal (4 * exp (-(x ^ 2 * Γ ^ 2 * (1 - expS W) ^ 2 / (80 * X ^ 3)) / 2)) := by
  set A := x ^ 2 * Γ ^ 2 * (1 - expS W) ^ 2 / (80 * X ^ 3)
  set r := exp (-(expS W * A)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by
    have := Real.exp_one_gt_d9
    have h : exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]; norm_num; linarith
    exact (Real.exp_le_exp.2 (by linarith)).trans h
  have hsumm : Summable fun q : ℕ => (2 * exp (-A / 2)) * r ^ q :=
    (summable_geometric_of_lt_one hr0 (by linarith)).mul_left _
  refine (ENNReal.tsum_le_tsum fun q =>
    ENNReal.ofReal_le_ofReal (bernExp_link_term_le hσ hx hX hΓ hW hn hm hm2 hρ hlog hΛ hA
      q)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) hsumm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith)]
  have h1 : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  calc 2 * exp (-A / 2) * (1 - r)⁻¹ ≤ 2 * exp (-A / 2) * 2 := by gcongr
    _ = 4 * exp (-A / 2) := by ring

/-- `ς = 2^{W/2 − 1} ≥ 1/2` for `W ≥ 0`. -/
private theorem half_le_expS {W : ℝ} (hW : 0 ≤ W) : 1 / 2 ≤ expS W := by
  unfold expS
  have := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
    (show (-1 : ℝ) ≤ W / 2 - 1 by linarith)
  rwa [Real.rpow_neg_one, ← one_div] at this

/-- `3W ≤ W(6 − W)/(2 − W)` for `0 ≤ W < 2`. -/
private theorem three_mul_le_div {W : ℝ} (hW0 : 0 ≤ W) (hW : W < 2) :
    3 * W ≤ W * (6 - W) / (2 - W) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-! ### Theorem 2.14.37 -/

universe v

/-- **Theorem 2.14.37** (p. 349) with the exponent `p(1 − u) + δ` replaced by any `e > 3W(1 − u)`:
for `K ≥ 0`, `0 < W < 2`, `0 < u < 1` and `e > 3W(1 − u)` there are constants `C, D > 0`
(depending on `K`, `W`, `u`, `e` only) such that for every probability space `(𝒳, P)`, every
class `F` of measurable functions `f : 𝒳 → [0, 1]` that is pointwise separable (through some
countable `G ⊆ F`) and has exponential empirical covering numbers `exp(K (1/ε)^W)`
(`HasExpEmpiricalCovering`, the case `Q = ℙ_N` of (2.14.27)), every `σ > 0` with
`σ_F² = sup_{f ∈ F} Var_P f ≤ σ²`, every `n ≥ 1` and every `t > 0`, with `x = t/σ`,
`P(‖𝔾ₙ‖_F > t) ≤ C exp(D σ^{−W} x^e + 5x^{2u}) exp(−(1/2) t²/(σ² + (3x^u + t)/√n))`. -/
theorem measure_lt_iSup_abs_empProc_le_expCovering_bernstein {K W u e : ℝ} (hK : 0 ≤ K)
    (hW0 : 0 < W) (hW : W < 2) (hu0 : 0 < u) (hu1 : u < 1) (he : 3 * W * (1 - u) < e) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {𝒳 : Type v} [MeasurableSpace 𝒳] (P : Measure 𝒳)
      [IsProbabilityMeasure P] (F G : Set (𝒳 → ℝ)), IsPointwiseSeparable P F G →
      (∀ f ∈ F, Measurable f) → (∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      HasExpEmpiricalCovering F K W → ∀ σ : ℝ, 0 < σ →
      (∀ f ∈ F, variance f P ≤ σ ^ 2) → ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P) {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
        ENNReal.ofReal (C * exp (D * (1 / σ) ^ W * (t / σ) ^ e + 5 * (t / σ) ^ (2 * u)) *
          exp (-(1 / 2 * t ^ 2 / (σ ^ 2 + (3 * (t / σ) ^ u + t) / √n)))) := by
  -- constants
  set c0 := 3 * W / (1 + W) with hc0
  have hc02 : c0 < 2 := by rw [hc0, div_lt_iff₀ (by linarith)]; linarith
  set δ' := (2 - c0) / 2 with hδ'
  have hδ'0 : 0 < δ' := by rw [hδ']; linarith
  set c' := c0 + δ' with hc'
  have hc'2 : 0 < 2 - c' := by rw [hc', hδ']; linarith
  obtain ⟨C₁, D₁, hC₁, hD₁, h₁⟩ := measure_lt_iSup_abs_empProc_le_expCovering.{v} hK hW0 hW hδ'0
  obtain ⟨C₂, D₂, hC₂, hD₂, h₂⟩ := measure_lt_iSup_abs_empProc_le_expCovering.{v}
    (by positivity : 0 ≤ 2 ^ W * K) hW0 hW hδ'0
  set r := 2 - 2 * u with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hu2 : 0 < 2 * u := by linarith
  set γ := e / W with hγ
  set g := 2 * γ - 3 * r with hg
  have hg0 : 0 < g := by
    rw [hg, hγ, hr]
    have : 3 * W * (1 - u) * 2 / W < e * 2 / W :=
      div_lt_div_of_pos_right (by linarith) hW0
    have e1 : 3 * W * (1 - u) * 2 / W = 3 * (2 - 2 * u) := by field_simp
    have e2 : e * 2 / W = 2 * (e / W) := by ring
    linarith
  have hs0 := expS_pos W
  have hs1 := expS_lt_one hW
  have hsh := half_le_expS hW0.le
  set s := expS W with hs
  have hs2 : 0 < (1 - s) ^ 2 := by nlinarith
  set D := 2 ^ W * K + 1 with hD
  have hD0 : 0 < D := by positivity
  have hKD : 2 ^ W * K ≤ D := by linarith
  set x0 := max (max (max 1 (6 ^ r⁻¹)) (max (4 ^ (2 * u)⁻¹) ((400 / (1 - s) ^ 2) ^ g⁻¹)))
    (max (D₁ ^ (2 - c')⁻¹) (D₂ ^ (2 - c')⁻¹)) with hx0
  set B := 6 + C₁ + C₂ with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨max (4 / 3 * B) (exp (x0 ^ 2)), D, lt_max_of_lt_right (exp_pos _), hD0, ?_⟩
  intro 𝒳 _ P _ F G hFG hFm hF01 hcov σ hσ hvar n hn t ht
  have hCB : 4 / 3 * B ≤ max (4 / 3 * B) (exp (x0 ^ 2)) := le_max_left _ _
  have hCe : exp (x0 ^ 2) ≤ max (4 / 3 * B) (exp (x0 ^ 2)) := le_max_right _ _
  set C := max (4 / 3 * B) (exp (x0 ^ 2))
  have hC1 : 1 ≤ C := (Real.one_le_exp (sq_nonneg _)).trans hCe
  obtain ⟨x, rfl⟩ : ∃ x, t = σ * x := ⟨t / σ, by field_simp⟩
  have hx : 0 < x := by
    by_contra h; push Not at h
    have : σ * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hσ.le h
    linarith
  have hxσ : σ * x / σ = x := by field_simp
  rw [hxσ]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  set T := 1 / 2 * (σ * x) ^ 2 / (σ ^ 2 + (3 * x ^ u + σ * x) / √n) with hT
  have hTle : T ≤ x ^ 2 / 2 := by
    have hA : σ ^ 2 ≤ σ ^ 2 + (3 * x ^ u + σ * x) / √n := by
      have : 0 ≤ (3 * x ^ u + σ * x) / √(n : ℝ) := by positivity
      linarith
    calc T ≤ 1 / 2 * (σ * x) ^ 2 / σ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hA
      _ = x ^ 2 / 2 := by field_simp
  set Zσ := (1 / σ) ^ W * x ^ e with hZσ
  have hZσ0 : 0 ≤ Zσ := by positivity
  set Z := D * (1 / σ) ^ W * x ^ e + 5 * x ^ (2 * u) with hZ
  have hZ' : Z = D * Zσ + 5 * x ^ (2 * u) := by rw [hZ, hZσ]; ring
  have hZ0 : 0 ≤ Z := by rw [hZ']; positivity
  have hEZ : 1 ≤ exp Z := Real.one_le_exp hZ0
  have htriv : (1 : ℝ) ≤ C * exp Z * exp (-T) → (Measure.pi fun _ : Fin n => P)
      {y | σ * x < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
        ENNReal.ofReal (C * exp Z * exp (-T)) := by
    intro h1
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1
  by_cases hsmall : x < x0
  · apply htriv
    have h2 : 1 ≤ exp (x0 ^ 2) * exp (-T) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have : x ^ 2 ≤ x0 ^ 2 := pow_le_pow_left₀ hx.le hsmall.le 2
      have := sq_nonneg x
      linarith
    calc (1 : ℝ) ≤ exp (x0 ^ 2) * exp (-T) := h2
      _ ≤ C * exp (-T) := by gcongr
      _ = C * 1 * exp (-T) := by ring
      _ ≤ C * exp Z * exp (-T) := by gcongr
  push Not at hsmall
  by_cases hbig : x ^ 2 / 2 ≤ D * Zσ
  · apply htriv
    have : 1 ≤ exp Z * exp (-T) := by
      rw [← Real.exp_add, Real.one_le_exp_iff, hZ']
      have : 0 ≤ 5 * x ^ (2 * u) := by positivity
      linarith
    calc (1 : ℝ) ≤ 1 * (exp Z * exp (-T)) := by rw [one_mul]; exact this
      _ ≤ C * (exp Z * exp (-T)) := by gcongr
      _ = C * exp Z * exp (-T) := by ring
  push Not at hbig
  -- the large-`x` regime
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hsmall
  have hx2 : 6 ^ r⁻¹ ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hsmall
  have hx3 : 4 ^ (2 * u)⁻¹ ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans
    (le_max_right _ _) (le_max_left _ _))) hsmall
  have hx4 : (400 / (1 - s) ^ 2) ^ g⁻¹ ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans
    (le_max_right _ _) (le_max_left _ _))) hsmall
  have hx5 : D₁ ^ (2 - c')⁻¹ ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsmall
  have hx6 : D₂ ^ (2 - c')⁻¹ ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hsmall
  set X := x ^ r with hXdef
  have hX6 : 6 ≤ X := tail_le_rpow hr0 (by norm_num) hx2
  have hX0 : 0 < X := by linarith
  set Y := x ^ (2 * u) with hYdef
  have hY4 : 4 ≤ Y := tail_le_rpow hu2 (by norm_num) hx3
  have hXY : x ^ 2 = X * Y := by
    rw [hXdef, hYdef, ← Real.rpow_add hx, show r + 2 * u = (2 : ℕ) by rw [hr]; push_cast; ring,
      Real.rpow_natCast]
  have hx2X : x ^ 2 / X = Y := by rw [hXY]; field_simp
  set Γ := x ^ γ with hΓdef
  have hΓ : 0 < Γ := by positivity
  have hΓW : Γ ^ W = x ^ e := by
    rw [hΓdef, ← Real.rpow_mul hx.le, hγ, div_mul_cancel₀ _ hW0.ne']
  have hgx : 400 / (1 - s) ^ 2 ≤ x ^ g := tail_le_rpow hg0 (by positivity) hx4
  have hΓX : x ^ g = Γ ^ 2 / X ^ 3 := by
    rw [hΓdef, hXdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
      ← Real.rpow_mul hx.le, ← Real.rpow_sub hx, hg]
    congr 1; push_cast; ring
  set A := x ^ 2 * Γ ^ 2 * (1 - s) ^ 2 / (80 * X ^ 3) with hAdef
  have hA5 : 5 * x ^ 2 ≤ A := by
    rw [hΓX, div_le_iff₀ hs2] at hgx
    rw [hAdef, le_div_iff₀ (by positivity)]
    have e1 : x ^ 2 * Γ ^ 2 * (1 - s) ^ 2 = x ^ 2 * X ^ 3 * (Γ ^ 2 / X ^ 3 * (1 - s) ^ 2) := by
      field_simp
    rw [e1]
    have : 0 ≤ x ^ 2 * X ^ 3 := by positivity
    linarith [mul_le_mul_of_nonneg_left hgx this]
  have hx21 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have hA3 : 1 ≤ s * A := by
    have hA5' : 5 ≤ A := by linarith
    calc (1 : ℝ) ≤ 1 / 2 * 5 := by norm_num
      _ ≤ s * A := mul_le_mul hsh hA5' (by norm_num) hs0.le
  -- the countable class
  have hsep := measure_lt_iSup_abs_empProc_le_of_pointwiseSeparable P hFG
    (fun f hf => memLp_two_of_unit (hFm f hf) (hF01 f hf)) hn ht.le
  obtain ⟨hGF, hGc, -⟩ := hFG
  have hGm : ∀ g ∈ G, Measurable g := fun g hg => hFm g (hGF hg)
  have hG01 : ∀ g ∈ G, ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun g hg => hF01 g (hGF hg)
  have hGvar : ∀ g ∈ G, variance g P ≤ σ ^ 2 := fun g hg => hvar g (hGF hg)
  have hGcov : HasExpEmpiricalCovering G K W := fun N z ε h1 => by
    obtain ⟨T, hT, hTf⟩ := hcov N z ε h1
    exact ⟨T, hT, fun f hf => hTf f (hGF hf)⟩
  -- tuning constants
  set m := bernExpM X with hmdef
  have hm1 : 1 < m := one_lt_bernExpM hX0
  obtain ⟨hmlo, hmhi⟩ := bernExpM_bounds (by linarith : (2 : ℝ) ≤ X)
  obtain ⟨hρa, hρ34⟩ := bernExp_rho_bounds (by linarith : (4 : ℝ) ≤ X)
  have hN : 0 < m * n := Nat.mul_pos (by omega) hn
  have hab := one_sub_inv_bounds (by linarith : (4 : ℝ) ≤ X)
  set ε : ℕ → ℝ := fun q => 2 * bernExpRad σ Γ q with hεdef
  set Nc : ℕ → ℝ := fun q => exp (K * (1 / bernExpRad σ Γ q) ^ W) with hNcdef
  have hnet : ∀ (z : Fin (m * n) → 𝒳) (q : ℕ), ∃ T : Finset (Fin (m * n) → ℝ),
      (T.card : ℝ) ≤ Nc q ∧ ∀ f ∈ G, ∃ g ∈ T,
        ∑ i, (f (z i) - g i) ^ 2 ≤ (m * n : ℕ) * ε q ^ 2 := by
    intro z q
    obtain ⟨T, hTc, hTf⟩ := hGcov (m * n) z _ (bernExpRad_pos hσ hΓ q)
    refine ⟨T, hTc, fun f hf => ?_⟩
    obtain ⟨g, hg, hfg⟩ := hTf f hf
    refine ⟨g, hg, hfg.trans ?_⟩
    have : bernExpRad σ Γ q ^ 2 ≤ ε q ^ 2 := by
      have h := bernExpRad_pos hσ hΓ q
      exact pow_le_pow_left₀ h.le (by simp only [hεdef]; linarith) 2
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  have hnet0 : ∀ z : Fin (m * n) → 𝒳, ∃ T : Finset (Fin (m * n) → ℝ),
      (T.card : ℝ) ≤ Nc 0 ∧ (∀ g ∈ T, ∃ f ∈ G, g = fun i => f (z i)) ∧
        ∀ f ∈ G, ∃ g ∈ T, ∑ i, (f (z i) - g i) ^ 2 ≤ (m * n : ℕ) * ε 0 ^ 2 := by
    intro z
    obtain ⟨T, hTc, hTf⟩ := hGcov (m * n) z _ (bernExpRad_pos hσ hΓ 0)
    obtain ⟨T₀, hT₀c, hT₀F, hT₀f⟩ := exists_net_subset_restrict hTf
    exact ⟨T₀, (by exact_mod_cast hT₀c : (T₀.card : ℝ) ≤ T.card).trans hTc, hT₀F, hT₀f⟩
  set R := √(m : ℝ) * x ^ u with hRdef
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < m))
  have hR0 : 0 < R := by positivity
  have hRsq : R ^ 2 = m * Y := by
    rw [hRdef, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hYdef, ← Real.rpow_natCast,
      ← Real.rpow_mul hx.le]
    push_cast; ring_nf
  have hxR : x ≤ R := by
    have : x ^ 2 ≤ R ^ 2 := by
      rw [hRsq, hXY]
      have hY0 : 0 ≤ Y := by linarith
      exact mul_le_mul_of_nonneg_right (by linarith) hY0
    exact (pow_le_pow_iff_left₀ hx.le hR0.le two_ne_zero).1 this
  set ρ := R / √((m * n : ℕ) : ℝ) with hρdef
  have hρ : ρ = x ^ u / √n := by
    rw [hρdef, hRdef, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hv₀ : 0 < σ ^ 2 + 3 * ρ := by positivity
  have hmaster := one_sub_mul_measure_le_chaining_bernstein_of_mem P hGc hGm hG01 hGvar hn hm1
    (by positivity : 0 < σ * x / √n) (by linarith : (0 : ℝ) ≤ 1 - 1 / X) hab.2
    (by linarith : (0 : ℝ) ≤ 1 - 1 / X) (bernExpEta X W) (bernExpEta_nonneg hX0 hW)
    (one_sub_inv_add_sum_bernExpEta_le hX0 hW) ε (tendsto_two_mul_bernExpRad σ Γ) hv₀ Nc hnet
    hnet0
  -- the log-cardinalities
  have hlogK : ∀ q : ℕ, K * (1 / bernExpRad σ Γ q) ^ W =
      2 ^ W * K * Zσ * (4 * s ^ 2) ^ q := by
    intro q
    rw [one_div_bernExpRad_rpow hσ hΓ, hΓW, hZσ]; ring
  have hKZ : 2 ^ W * K * Zσ ≤ D * Zσ := mul_le_mul_of_nonneg_right hKD hZσ0
  have hlog : ∀ q : ℕ, K * (1 / bernExpRad σ Γ q) ^ W ≤ x ^ 2 / 2 * (4 * s ^ 2) ^ q := by
    intro q
    rw [hlogK]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  set E := exp (-T) with hE
  -- the Hoeffding–Bernstein term
  have hBern : 2 * Nc 0 * exp (-(n * (σ * x / √n * (1 - 1 / X) *
      (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) * (1 - 1 / X)) ^ 2) /
        (2 * (σ ^ 2 + 3 * ρ) + 2 * (σ * x / √n * (1 - 1 / X) *
          (((m - 1) * n : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) * (1 - 1 / X)) * 1 / 3)) ≤
      2 * exp Z * E := by
    have harg := bernExp_exponent_le hσ hx hX6 (by positivity : 0 ≤ x ^ u) hn hm1.le hρa hρ
    rw [hx2X] at harg
    have hN0 : Nc 0 ≤ exp (D * Zσ) := by
      simp only [hNcdef]
      rw [hlogK 0, pow_zero, mul_one]
      exact Real.exp_le_exp.2 hKZ
    calc _ ≤ 2 * Nc 0 * exp (3 * Y + -T) := by gcongr
      _ ≤ 2 * exp (D * Zσ) * exp (3 * Y + -T) := by gcongr
      _ = 2 * exp (D * Zσ + 3 * Y) * E := by rw [hE, Real.exp_add, Real.exp_add]; ring
      _ ≤ 2 * exp Z * E := by
          gcongr
          rw [hZ', hYdef]
          have : 0 ≤ x ^ (2 * u) := by positivity
          linarith
  -- the chaining series
  have hSer := bernExp_series_le (K := K) hσ hx (by linarith : (4 : ℝ) ≤ X) hΓ hW hn hm1.le
    hmhi hρ34 hlog (by positivity) (by linarith) hA3
  have hSer' : 4 * exp (-(x ^ 2 * Γ ^ 2 * (1 - s) ^ 2 / (80 * X ^ 3)) / 2) ≤ 4 * exp Z * E := by
    have : exp (-A / 2) ≤ E := Real.exp_le_exp.2 (by linarith)
    calc 4 * exp (-A / 2) ≤ 4 * E := by gcongr
      _ = 4 * 1 * E := by ring
      _ ≤ 4 * exp Z * E := by gcongr
  -- the event `Cᶜ`
  set H := (fun f : 𝒳 → ℝ => fun x => f x ^ 2) '' G with hH
  have hHm : ∀ f ∈ H, Measurable f := by
    rintro _ ⟨f, hf, rfl⟩; exact (hGm f hf).pow_const 2
  have hH01 : ∀ f ∈ H, ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
    rintro _ ⟨f, hf, rfl⟩ x
    exact ⟨by positivity, pow_le_one₀ (hG01 f hf x).1 (hG01 f hf x).2⟩
  have hsepH : IsPointwiseSeparable P H H :=
    isPointwiseSeparable_of_forall subset_rfl (hGc.image _)
      fun g hg => ⟨fun _ => g, fun _ => hg, by simp, fun z => tendsto_const_nhds⟩
  have hsepG : IsPointwiseSeparable P G G :=
    isPointwiseSeparable_of_forall subset_rfl hGc
      fun g hg => ⟨fun _ => g, fun _ => hg, by simp, fun z => tendsto_const_nhds⟩
  have hR1 : 1 ≤ R := hx1.trans hxR
  have hCreal : ∀ C' D' : ℝ, 0 < C' → D' ^ (2 - c')⁻¹ ≤ x → 0 < D' →
      C' * exp (D' * max 1 R ^ c') * exp (-(2 * R ^ 2)) ≤ C' * exp Z * E := by
    intro C' D' hC' hxD hD'
    rw [max_eq_right hR1]
    have hD'x : D' ≤ x ^ (2 - c') := tail_le_rpow hc'2 hD'.le hxD
    have hxR' : x ^ (2 - c') ≤ R ^ (2 - c') := Real.rpow_le_rpow hx.le hxR hc'2.le
    have hsplit : R ^ 2 = R ^ c' * R ^ (2 - c') := by
      rw [← Real.rpow_add hR0, show c' + (2 - c') = ((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hRc : 0 ≤ R ^ c' := by positivity
    have h1 : D' * R ^ c' ≤ R ^ 2 := by
      rw [hsplit, mul_comm D']
      exact mul_le_mul_of_nonneg_left (hD'x.trans hxR') hRc
    have h2 : exp (D' * R ^ c') * exp (-(2 * R ^ 2)) ≤ E := by
      rw [← Real.exp_add, hE, Real.exp_le_exp]
      have : x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hx.le hxR 2
      linarith
    calc C' * exp (D' * R ^ c') * exp (-(2 * R ^ 2))
        = C' * (exp (D' * R ^ c') * exp (-(2 * R ^ 2))) := by ring
      _ ≤ C' * E := by gcongr
      _ = C' * 1 * E := by ring
      _ ≤ C' * exp Z * E := by gcongr
  have hCc : (Measure.pi fun _ : Fin (m * n) => P)
      {z | ∃ f ∈ G, σ ^ 2 + 3 * ρ < popVar (fun i => f (z i))} ≤
      ENNReal.ofReal (C₂ * exp Z * E) + ENNReal.ofReal (C₁ * exp Z * E) := by
    refine (measure_exists_popVar_gt_le_three P hGm hG01 hGvar).trans (add_le_add ?_ ?_)
    · refine (measure_exists_lt_abs_le_measure_lt_iSup P hHm hH01 hN R).trans ?_
      refine (h₂ P H H hsepH hHm hH01 (hasExpEmpiricalCovering_sq hG01 hGcov) (m * n) hN
        R hR0).trans (ENNReal.ofReal_le_ofReal (hCreal C₂ D₂ hC₂ hx6 hD₂))
    · refine (measure_exists_lt_abs_le_measure_lt_iSup P hGm hG01 hN R).trans ?_
      refine (h₁ P G G hsepG hGm hG01 hGcov (m * n) hN R hR0).trans
        (ENNReal.ofReal_le_ofReal (hCreal C₁ D₁ hC₁ hx5 hD₁))
  -- assembly
  have h34 : ENNReal.ofReal (3 / 4) * (Measure.pi fun _ : Fin n => P)
      {x' | ∃ f ∈ G, σ * x / √n < |(∑ k, f (x' k)) / n - ∫ z, f z ∂P|} ≤
      ENNReal.ofReal (B * exp Z * E) := by
    refine le_trans ?_ (hmaster.trans ?_)
    · gcongr
      rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, ENNReal.ofReal_sub _ (by norm_num),
        ENNReal.ofReal_one]
      refine tsub_le_tsub_left (ENNReal.ofReal_le_ofReal ?_) 1
      exact bernExp_devroye_le hσ hx (by linarith) (by
        rw [hXY]; have := mul_le_mul_of_nonneg_left hY4 hX0.le; linarith) hn
    · refine (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hBern)
        (hSer.trans (ENNReal.ofReal_le_ofReal hSer'))) hCc).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [hB]; ring
  refine hsep.trans ((le_ofReal_of_three_quarters_mul_le h34).trans
    (ENNReal.ofReal_le_ofReal ?_))
  have : 0 ≤ exp Z * E := by positivity
  calc 4 / 3 * (B * exp Z * E) = 4 / 3 * B * (exp Z * E) := by ring
    _ ≤ C * (exp Z * E) := by gcongr
    _ = C * exp Z * E := by ring

/-- **Theorem 2.14.37** (p. 349), with constants that may depend on `u`: for `K ≥ 0`,
`0 < W < 2`, `0 < u < 1` and `δ > 0` there are constants `C, D > 0` (depending on `K`, `W`,
`u`, `δ` only; the book has `K`, `W`, `δ` only) such that, under the hypotheses of
`measure_lt_iSup_abs_empProc_le_expCovering_bernstein`, with `p = W(6 − W)/(2 − W)`,
`P(‖𝔾ₙ‖_F > t) ≤ C exp(D σ^{−W} (t/σ)^{p(1−u)+δ} + 5(t/σ)^{2u})
  · exp(−(1/2) t²/(σ² + (3(t/σ)^u + t)/√n))` for every `t > 0`. The book's additional
hypotheses `p(1 − u) < 2` and `σ ≤ 1` are not needed. -/
theorem measure_lt_iSup_abs_empProc_le_expCovering_bernstein' {K W u δ : ℝ} (hK : 0 ≤ K)
    (hW0 : 0 < W) (hW : W < 2) (hu0 : 0 < u) (hu1 : u < 1) (hδ : 0 < δ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {𝒳 : Type v} [MeasurableSpace 𝒳] (P : Measure 𝒳)
      [IsProbabilityMeasure P] (F G : Set (𝒳 → ℝ)), IsPointwiseSeparable P F G →
      (∀ f ∈ F, Measurable f) → (∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      HasExpEmpiricalCovering F K W → ∀ σ : ℝ, 0 < σ →
      (∀ f ∈ F, variance f P ≤ σ ^ 2) → ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P) {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
        ENNReal.ofReal (C * exp (D * (1 / σ) ^ W *
            (t / σ) ^ (W * (6 - W) / (2 - W) * (1 - u) + δ) + 5 * (t / σ) ^ (2 * u)) *
          exp (-(1 / 2 * t ^ 2 / (σ ^ 2 + (3 * (t / σ) ^ u + t) / √n)))) := by
  refine measure_lt_iSup_abs_empProc_le_expCovering_bernstein.{v} hK hW0 hW hu0 hu1 ?_
  have h3 := three_mul_le_div hW0.le hW
  have : 3 * W * (1 - u) ≤ W * (6 - W) / (2 - W) * (1 - u) :=
    mul_le_mul_of_nonneg_right h3 (by linarith)
  linarith

/-- Non-vacuity of **Theorem 2.14.37**: for a single measurable function `f : 𝒳 → [0, 1]`
(`K = 0`, `W = 1/10`, `u = 2/5`, exponent `e = 1/2 > 3W(1 − u) = 9/50`), every `σ > 0` with
`Var_P f ≤ σ²` (for instance `σ = 1/2`), every `n ≥ 1` and every `t > 0`,
`P(|𝔾ₙ f| > t) ≤ C exp(D σ^{−1/10} (t/σ)^{1/2} + 5(t/σ)^{4/5})
  · exp(−(1/2) t²/(σ² + (3(t/σ)^{2/5} + t)/√n))`. For fixed `σ` and `n` the last exponent
grows linearly in `t` while the first grows like `t^{4/5}`, so the bound tends to `0` as
`t → ∞`. The class is a single function with `K = 0`, so (2.14.27) is used only trivially. -/
example {𝒳 : Type} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {f : 𝒳 → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ σ : ℝ, 0 < σ → variance f P ≤ σ ^ 2 →
      ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P)
          {y | t < ⨆ g : ({f} : Set (𝒳 → ℝ)), |empProc P (g : 𝒳 → ℝ) y|} ≤
        ENNReal.ofReal (C * exp (D * (1 / σ) ^ (1 / 10 : ℝ) * (t / σ) ^ (1 / 2 : ℝ) +
            5 * (t / σ) ^ (2 * (2 / 5 : ℝ))) *
          exp (-(1 / 2 * t ^ 2 / (σ ^ 2 + (3 * (t / σ) ^ (2 / 5 : ℝ) + t) / √n)))) := by
  obtain ⟨C, D, hC, hD, h⟩ := measure_lt_iSup_abs_empProc_le_expCovering_bernstein (K := 0)
    (W := 1 / 10) (u := 2 / 5) (e := 1 / 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨C, D, hC, hD, fun σ hσ hvar n hn t ht => h P {f} {f} ?_ (by simpa using hf)
    (by simpa using hb) (hasExpEmpiricalCovering_singleton f _) σ hσ (by simpa using hvar)
    n hn t ht⟩
  exact isPointwiseSeparable_of_forall subset_rfl (Set.countable_singleton f)
    fun g hg => ⟨fun _ => g, fun _ => hg, by simp, fun z => tendsto_const_nhds⟩

end EmpiricalProcess.SamplingWithoutReplacement
