/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.TailBoundsHoeffding

/-!
# Hoeffding-type tail bounds for `‖𝔾ₙ‖_F` under exponential uniform entropy

van der Vaart and Wellner (2023), §2.14.6, **Theorem 2.14.29** (printed p. 347): for a pointwise
separable class `F` of measurable functions `f : 𝒳 → [0, 1]` with
`sup_Q log N(ε, F, L₂(Q)) ≤ K (1/ε)^W` for every `ε > 0` (2.14.27), `0 < W < 2`,
`P(‖𝔾ₙ‖_F > t) ≤ C e^{D t^{U + δ}} e^{−2t²}` for every `δ > 0` and `t > 0`, with
`U = W(6 − W)/(2 + W)` and `C`, `D` depending on `K`, `W`, `δ` only.

## Main results

* `HasExpEmpiricalCovering`: (2.14.27) for the empirical measures `ℙ_N` of finite populations,
  with centers anywhere in `ℝ^N`.
* `measure_lt_iSup_abs_empProc_le_expCovering`: the bound with the smaller exponent
  `U' = 3W/(1 + W)` (and `max(1, t)` in place of `t`).
* `measure_lt_iSup_abs_empProc_le_expCovering'`: **Theorem 2.14.29** as stated, with
  `U = W(6 − W)/(2 + W) ≥ U'`.

## Deviations from the book

* The proof follows the book's (pp. 353–354: Lemma 2.14.41, (2.14.43), (2.14.44)) with the library's
  own tuning constants: `m = ⌈t²⌉ + 1`, `a = 1 − t^{−2}`, `b = 1 − t^{−r}` with
  `r = (2 − W)/(1 + W)`, geometric nets `ε_q = t^{−(1 + r + κ)} 2^{−q}` (`κ = δ/(W + 1)`) and
  geometric weights `η_q = t^{−r} ((1 − s)/2) ((1 + s)/2)^q` with `s = 2^{W/2 − 1}`. These give the
  exponent `U' = 3W/(1 + W)`, which is at most the book's `U = W(6 − W)/(2 + W)` for
  `0 ≤ W ≤ 2` (`U − U' = W²(2 − W)/((1 + W)(2 + W))`), so the result is stronger than stated.
* (2.14.27) is needed only for the empirical measures of finite populations, with arbitrary
  centers; `K > 0`.
-/

namespace EmpiricalProcess.SamplingWithoutReplacement

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Exponential `L₂(ℙ_N)` covering numbers of a class at every finite population
(condition (2.14.27), p. 346, for the empirical measures `Q = ℙ_N`): for every `N`, every
population `z : Fin N → 𝒳` and every `ε > 0` there is a set of at most `exp(K (1/ε)^W)`
vectors `g ∈ ℝ^N` such that every `f ∈ F` satisfies `ℙ_N(f − g)² ≤ ε²` for one of them. -/
def HasExpEmpiricalCovering (F : Set (𝒳 → ℝ)) (K W : ℝ) : Prop :=
  ∀ (N : ℕ) (z : Fin N → 𝒳) (ε : ℝ), 0 < ε →
    ∃ T : Finset (Fin N → ℝ), (T.card : ℝ) ≤ exp (K * (1 / ε) ^ W) ∧
      ∀ f ∈ F, ∃ g ∈ T, ∑ i, (f (z i) - g i) ^ 2 ≤ N * ε ^ 2

/-! ### The tuning constants -/

/-- `s = 2^{W/2 − 1}`, so that `2^W = 4s²`. -/
noncomputable def expS (W : ℝ) : ℝ := (2 : ℝ) ^ (W / 2 - 1)

/-- `r = (2 − W)/(1 + W)`. -/
noncomputable def expR (W : ℝ) : ℝ := (2 - W) / (1 + W)

/-- The net radii `ε_q = t^{−(1 + r + κ)} 2^{−q}`. -/
noncomputable def expEps (t W κ : ℝ) (q : ℕ) : ℝ := 1 / t ^ (1 + expR W + κ) * (1 / 2) ^ q

/-- The weight `b = 1 − t^{−r}`. -/
noncomputable def expB (t W : ℝ) : ℝ := 1 - 1 / t ^ expR W

/-- The link weights `η_q = t^{−r} ((1 − s)/2) ((1 + s)/2)^q`. -/
noncomputable def expEta (t W : ℝ) (q : ℕ) : ℝ :=
  1 / t ^ expR W * ((1 - expS W) / 2) * ((1 + expS W) / 2) ^ q

theorem expS_pos (W : ℝ) : 0 < expS W := by unfold expS; positivity

theorem expS_lt_one {W : ℝ} (hW : W < 2) : expS W < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem two_rpow_eq_expS (W : ℝ) : (2 : ℝ) ^ W = 4 * expS W ^ 2 := by
  unfold expS
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]
  congr 1; push_cast; ring

theorem expR_pos {W : ℝ} (hW0 : 0 < W) (hW : W < 2) : 0 < expR W := by
  unfold expR; apply div_pos <;> linarith

/-- `(1 + r) W = 2 − r`. -/
theorem one_add_expR_mul {W : ℝ} (hW0 : 0 < W) : (1 + expR W) * W = 2 - expR W := by
  unfold expR; field_simp; ring

theorem expB_add_sum_expEta_le {t W : ℝ} (ht : 0 < t) (hW : W < 2) (Q : ℕ) :
    expB t W + ∑ q ∈ range Q, expEta t W q ≤ 1 := by
  have hs0 := expS_pos W
  have hs1 := expS_lt_one hW
  have hg : ((1 - expS W) / 2) * ∑ q ∈ range Q, ((1 + expS W) / 2) ^ q ≤ 1 := by
    rw [geom_sum_eq (by linarith)]
    have : (0 : ℝ) ≤ ((1 + expS W) / 2) ^ Q := by positivity
    have hd : (1 + expS W) / 2 - 1 = -((1 - expS W) / 2) := by ring
    rw [hd, mul_div_assoc', div_neg, mul_comm, ← neg_div, div_le_one (by linarith)]
    nlinarith
  simp only [expEta, mul_assoc, ← Finset.mul_sum]
  have h0 : 0 ≤ 1 / t ^ expR W := by positivity
  have := mul_le_mul_of_nonneg_left hg h0
  unfold expB; linarith

theorem tendsto_expEps (t W κ : ℝ) : Tendsto (expEps t W κ) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (1 / t ^ (1 + expR W + κ))
  rw [show expEps t W κ = fun q => 1 / t ^ (1 + expR W + κ) * (1 / 2) ^ q from rfl]
  simpa only [mul_zero] using this

theorem expEps_pos {t : ℝ} (ht : 0 < t) (W κ : ℝ) (q : ℕ) : 0 < expEps t W κ q := by
  unfold expEps; positivity

theorem one_div_expEps_rpow {t : ℝ} (ht : 0 < t) (W κ : ℝ) (q : ℕ) :
    (1 / expEps t W κ q) ^ W = (t ^ (1 + expR W + κ)) ^ W * (4 * expS W ^ 2) ^ q := by
  have : 1 / expEps t W κ q = t ^ (1 + expR W + κ) * 2 ^ q := by
    unfold expEps; field_simp; rw [← mul_pow]; norm_num
  rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) q,
    ← Real.rpow_mul zero_le_two, mul_comm (q : ℝ) W, Real.rpow_mul zero_le_two,
    Real.rpow_natCast, two_rpow_eq_expS]

/-! ### The exponents -/

/-- The Hoeffding exponent: `2nu²b² ≥ 2t² − 8 − 4t^{2−r}` for `t ≥ 2`. -/
theorem exp_hoeffding_exponent_ge {t W : ℝ} (ht : 2 ≤ t) (hr : 0 ≤ expR W) {n : ℕ}
    (hn : 0 < n) :
    2 * t ^ 2 - 8 - 4 * (t ^ 2 / t ^ expR W) ≤ 2 * n * (tailU t n * expB t W) ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hnu := n_mul_tailU_sq ht0 hn
  obtain ⟨hρ, -⟩ := tail_rho_bounds ht
  set ρ := ((tailM t : ℝ) - 1) / tailM t
  have hx4 : 1 / t ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hx0 : 0 < 1 / t ^ 2 := by positivity
  have hy1 : 1 / t ^ expR W ≤ 1 := by
    rw [div_le_one (by positivity)]; exact Real.one_le_rpow (by linarith) hr
  have hy0 : 0 < 1 / t ^ expR W := by positivity
  set x := 1 / t ^ 2
  set y := 1 / t ^ expR W
  have ha : tailA t = 1 - x := rfl
  have hb : expB t W = 1 - y := rfl
  -- `a²ρ² ≥ (1 − x)⁴ ≥ 1 − 4x`
  have haρ : 1 - 4 * x ≤ tailA t ^ 2 * ρ ^ 2 := by
    have h1 : (1 - x) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by linarith) hρ 2
    have h2 : 1 - 4 * x ≤ (1 - x) ^ 4 := by
      have := one_add_mul_le_pow (a := -x) (by linarith) 4
      push_cast at this; linarith
    rw [ha]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - x))]
  have hb2 : 1 - 2 * y ≤ (1 - y) ^ 2 := by nlinarith
  have e : 2 * (n : ℝ) * (tailU t n * expB t W) ^ 2 =
      2 * t ^ 2 * (tailA t ^ 2 * ρ ^ 2) * expB t W ^ 2 := by
    rw [mul_pow, ← mul_assoc, mul_assoc 2, hnu]; ring
  rw [e, hb]
  have hprod : (1 - 4 * x) * (1 - 2 * y) ≤ (tailA t ^ 2 * ρ ^ 2) * (1 - y) ^ 2 := by
    rcases le_total 0 (1 - 2 * y) with h | h
    · exact mul_le_mul haρ hb2 h (by positivity)
    · have : (1 - 4 * x) * (1 - 2 * y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) h
      exact this.trans (by positivity)
  have hfin : 2 * t ^ 2 * ((1 - 4 * x) * (1 - 2 * y)) ≥
      2 * t ^ 2 - 8 - 4 * (t ^ 2 / t ^ expR W) := by
    have e1 : t ^ 2 * x = 1 := by simp only [x]; field_simp
    have e2 : t ^ 2 * y = t ^ 2 / t ^ expR W := by simp only [y]; field_simp
    have : 0 ≤ x * y := by positivity
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 2 * t ^ 2)]

/-- The link exponent: `E_q ≥ (1 + s)^{2q} A` with `A = (1 − s)² t^{2 + 2κ}/80`. -/
theorem exp_link_exponent_ge {t W κ : ℝ} (ht : 2 ≤ t) (hW : W < 2) {n : ℕ} (hn : 0 < n)
    (q : ℕ) :
    (1 + expS W) ^ (2 * q) * ((1 - expS W) ^ 2 * t ^ (2 + 2 * κ) / 80) ≤
      n * (tailU t n * expEta t W q) ^ 2 /
        (tailM t * (2 * (expEps t W κ (q + 1) ^ 2 + expEps t W κ q ^ 2))) := by
  have ht0 : 0 < t := by linarith
  have hnu := n_mul_tailU_sq ht0 hn
  obtain ⟨-, hρ⟩ := tail_rho_bounds ht
  obtain ⟨hmlo, hmhi⟩ := tailM_bounds ht
  have hm0 : (0 : ℝ) < tailM t := by nlinarith [sq_nonneg t]
  have hs0 := expS_pos W
  have hs1 := expS_lt_one hW
  have ha := (tailA_bounds ht).1
  have hLR : (t ^ (1 + expR W + κ)) ^ 2 / (t ^ expR W) ^ 2 = t ^ (2 + 2 * κ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le,
      ← Real.rpow_mul ht0.le, ← Real.rpow_sub ht0]
    congr 1; push_cast; ring
  have hgh : ((1 + expS W) / 2) ^ q = (1 + expS W) ^ q * (1 / 2) ^ q := by
    rw [← mul_pow]; ring_nf
  have hp : ((1 : ℝ) / 2) ^ (q + 1) = (1 / 2) ^ q * (1 / 2) := by rw [pow_succ]
  have key : n * (tailU t n * expEta t W q) ^ 2 /
      (tailM t * (2 * (expEps t W κ (q + 1) ^ 2 + expEps t W κ q ^ 2))) =
      tailA t ^ 2 * (((tailM t : ℝ) - 1) / tailM t) ^ 2 * (1 - expS W) ^ 2 *
        ((1 + expS W) ^ q) ^ 2 * t ^ 2 *
        ((t ^ (1 + expR W + κ)) ^ 2 / (t ^ expR W) ^ 2) / (10 * tailM t) := by
    rw [mul_pow, ← mul_assoc, hnu]
    simp only [expEta, expEps, hp, hgh]
    have : (0 : ℝ) < t ^ expR W := by positivity
    have : (0 : ℝ) < t ^ (1 + expR W + κ) := by positivity
    field_simp
    ring
  rw [key, hLR, le_div_iff₀ (by positivity)]
  set a := tailA t
  set ρ := ((tailM t : ℝ) - 1) / tailM t
  set s := expS W
  have haρ : (1 : ℝ) / 4 ≤ a ^ 2 * ρ ^ 2 := by
    have : (3 / 4 : ℝ) ^ 2 * (3 / 4) ^ 2 ≤ a ^ 2 * ρ ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) ha 2) (pow_le_pow_left₀ (by norm_num) hρ 2)
        (by positivity) (by positivity)
    norm_num at this; linarith
  have hpow : (1 + s) ^ (2 * q) = ((1 + s) ^ q) ^ 2 := by rw [pow_mul']
  rw [hpow]
  set X := ((1 + s) ^ q) ^ 2 * (1 - s) ^ 2 * t ^ (2 + 2 * κ)
  have hX : 0 ≤ X := by positivity
  have e1 : ((1 + s) ^ q) ^ 2 * ((1 - s) ^ 2 * t ^ (2 + 2 * κ) / 80) * (10 * tailM t) =
      X * tailM t / 8 := by simp only [X]; ring
  have e2 : a ^ 2 * ρ ^ 2 * (1 - s) ^ 2 * ((1 + s) ^ q) ^ 2 * t ^ 2 * t ^ (2 + 2 * κ) =
      (a ^ 2 * ρ ^ 2) * X * t ^ 2 := by simp only [X]; ring
  rw [e1, e2]
  have h1 : X * tailM t / 8 ≤ X * t ^ 2 / 4 := by nlinarith
  have h2 : X * t ^ 2 / 4 ≤ (a ^ 2 * ρ ^ 2) * X * t ^ 2 := by
    have := mul_le_mul_of_nonneg_right haρ (by positivity : (0 : ℝ) ≤ X * t ^ 2)
    nlinarith
  linarith

/-- The link terms: if `10 K L^W ≤ A` (`L = t^{1 + r + κ}`, `A = (1 − s)² t^{2 + 2κ}/80`), then
`2 N_{q+1} N_q e^{−E_q} ≤ 2 e^{−A/2} (e^{−sA})^q`. -/
theorem exp_link_term_le {t W κ K : ℝ} (ht : 2 ≤ t) (hW : W < 2) (hK : 0 ≤ K) {n : ℕ}
    (hn : 0 < n)
    (hA : 10 * K * (t ^ (1 + expR W + κ)) ^ W ≤ (1 - expS W) ^ 2 * t ^ (2 + 2 * κ) / 80)
    (q : ℕ) :
    2 * (exp (K * (1 / expEps t W κ (q + 1)) ^ W) * exp (K * (1 / expEps t W κ q) ^ W)) *
        exp (-(n * (tailU t n * expEta t W q) ^ 2) /
          (tailM t * (2 * (expEps t W κ (q + 1) ^ 2 + expEps t W κ q ^ 2)))) ≤
      2 * exp (-((1 - expS W) ^ 2 * t ^ (2 + 2 * κ) / 80) / 2) *
        exp (-(expS W * ((1 - expS W) ^ 2 * t ^ (2 + 2 * κ) / 80))) ^ q := by
  have ht0 : 0 < t := by linarith
  have hs0 := expS_pos W
  have hs1 := expS_lt_one hW
  have hE := exp_link_exponent_ge (κ := κ) ht hW hn q
  rw [one_div_expEps_rpow ht0, one_div_expEps_rpow ht0, neg_div]
  set LW := (t ^ (1 + expR W + κ)) ^ W
  set s := expS W
  set A := (1 - s) ^ 2 * t ^ (2 + 2 * κ) / 80
  set E := n * (tailU t n * expEta t W q) ^ 2 /
    (tailM t * (2 * (expEps t W κ (q + 1) ^ 2 + expEps t W κ q ^ 2)))
  have hLW : 0 ≤ LW := by positivity
  have h4 : (4 * s ^ 2) ^ q ≤ (1 + s) ^ (2 * q) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) q
  have hB : 1 + ((2 * q : ℕ) : ℝ) * s ≤ (1 + s) ^ (2 * q) := one_add_mul_le_pow (by linarith) _
  push_cast at hB
  set P := (1 + s) ^ (2 * q)
  have hP0 : 0 ≤ (4 * s ^ 2) ^ q := by positivity
  have hsum : K * (LW * (4 * s ^ 2) ^ (q + 1)) + K * (LW * (4 * s ^ 2) ^ q) ≤
      5 * K * LW * P := by
    rw [pow_succ]
    have h44 : 4 * s ^ 2 ≤ 4 := by nlinarith
    have : (4 * s ^ 2) ^ q * (4 * s ^ 2) + (4 * s ^ 2) ^ q ≤ 5 * P := by
      nlinarith [mul_le_mul_of_nonneg_left h44 hP0]
    have hKL : 0 ≤ K * LW := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hKL]
  have hexp : K * (LW * (4 * s ^ 2) ^ (q + 1)) + K * (LW * (4 * s ^ 2) ^ q) + -E ≤
      -A / 2 + q * -(s * A) := by
    have hA0 : 0 ≤ A := by positivity
    have hP : 0 ≤ P := le_trans (by positivity) h4
    have : 5 * K * LW * P ≤ P * A / 2 := by nlinarith [mul_le_mul_of_nonneg_left hA hP]
    nlinarith [mul_le_mul_of_nonneg_right hB hA0]
  calc 2 * (exp (K * (LW * (4 * s ^ 2) ^ (q + 1))) * exp (K * (LW * (4 * s ^ 2) ^ q))) *
        exp (-E) =
        2 * exp (K * (LW * (4 * s ^ 2) ^ (q + 1)) + K * (LW * (4 * s ^ 2) ^ q) + -E) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ 2 * exp (-A / 2 + q * -(s * A)) := by gcongr
    _ = _ := by rw [Real.exp_add, Real.exp_natCast_mul, neg_div]; ring

/-- The series of link terms is at most `4 e^{−2t²}` when `A ≥ 4t²` and `sA ≥ 1`. -/
theorem exp_series_le {t W κ K : ℝ} (ht : 2 ≤ t) (hW : W < 2) (hK : 0 ≤ K) {n : ℕ}
    (hn : 0 < n)
    (hA : 10 * K * (t ^ (1 + expR W + κ)) ^ W ≤ (1 - expS W) ^ 2 * t ^ (2 + 2 * κ) / 80)
    (hA2 : 4 * t ^ 2 ≤ (1 - expS W) ^ 2 * t ^ (2 + 2 * κ) / 80)
    (hA3 : 1 ≤ expS W * ((1 - expS W) ^ 2 * t ^ (2 + 2 * κ) / 80)) :
    ∑' q, ENNReal.ofReal (2 * (exp (K * (1 / expEps t W κ (q + 1)) ^ W) *
        exp (K * (1 / expEps t W κ q) ^ W)) *
        exp (-(n * (tailU t n * expEta t W q) ^ 2) /
          (tailM t * (2 * (expEps t W κ (q + 1) ^ 2 + expEps t W κ q ^ 2))))) ≤
      ENNReal.ofReal (4 * exp (-(2 * t ^ 2))) := by
  set A := (1 - expS W) ^ 2 * t ^ (2 + 2 * κ) / 80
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
    ENNReal.ofReal_le_ofReal (exp_link_term_le ht hW hK hn hA q)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) hsumm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith)]
  have h1 : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have h2 : exp (-A / 2) ≤ exp (-(2 * t ^ 2)) := Real.exp_le_exp.2 (by linarith)
  calc 2 * exp (-A / 2) * (1 - r)⁻¹ ≤ 2 * exp (-A / 2) * 2 := by gcongr
    _ ≤ 4 * exp (-(2 * t ^ 2)) := by linarith

/-- The Hoeffding term: `2 N₀ e^{−2nu²b²} ≤ 2 e⁸ exp((K + 4) t^p) e^{−2t²}` with
`p = 2 − r + δ` when `κW ≤ δ`. -/
theorem exp_hoeffding_term_le {t W κ K δ : ℝ} (ht : 2 ≤ t) (hW0 : 0 < W) (hW : W < 2)
    (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hκδ : κ * W ≤ δ) {n : ℕ} (hn : 0 < n) :
    2 * exp (K * (1 / expEps t W κ 0) ^ W) * exp (-(2 * n * (tailU t n * expB t W) ^ 2)) ≤
      2 * exp 8 * exp ((K + 4) * t ^ (2 - expR W + δ)) * exp (-(2 * t ^ 2)) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hr := expR_pos hW0 hW
  have hH := exp_hoeffding_exponent_ge ht hr.le hn
  rw [one_div_expEps_rpow ht0, pow_zero, mul_one]
  have hLW : (t ^ (1 + expR W + κ)) ^ W ≤ t ^ (2 - expR W + δ) := by
    rw [← Real.rpow_mul ht0.le]
    apply Real.rpow_le_rpow_of_exponent_le ht1
    have := one_add_expR_mul hW0
    nlinarith
  have htr : t ^ 2 / t ^ expR W ≤ t ^ (2 - expR W + δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub ht0]
    apply Real.rpow_le_rpow_of_exponent_le ht1
    push_cast; have : 0 ≤ κ * W := by positivity
    linarith
  have hfin : K * (t ^ (1 + expR W + κ)) ^ W + -(2 * n * (tailU t n * expB t W) ^ 2) ≤
      8 + (K + 4) * t ^ (2 - expR W + δ) + -(2 * t ^ 2) := by nlinarith
  calc 2 * exp (K * (t ^ (1 + expR W + κ)) ^ W) * exp (-(2 * n * (tailU t n * expB t W) ^ 2))
      = 2 * exp (K * (t ^ (1 + expR W + κ)) ^ W + -(2 * n * (tailU t n * expB t W) ^ 2)) := by
        rw [Real.exp_add]; ring
    _ ≤ 2 * exp (8 + (K + 4) * t ^ (2 - expR W + δ) + -(2 * t ^ 2)) := by gcongr
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

/-- The large-`t` bound for a countable class under (2.14.27). -/
theorem exp_large_le (P : Measure 𝒳) [IsProbabilityMeasure P] {G : Set (𝒳 → ℝ)}
    (hGc : G.Countable) (hGm : ∀ g ∈ G, Measurable g) (hG01 : ∀ g ∈ G, ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    {K W κ δ : ℝ} (hK : 0 ≤ K) (hW0 : 0 < W) (hW : W < 2) (hκ : 0 ≤ κ) (hκδ : κ * W ≤ δ)
    (hcov : HasExpEmpiricalCovering G K W) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 2 ≤ t)
    (hA : 10 * K * (t ^ (1 + expR W + κ)) ^ W ≤ (1 - expS W) ^ 2 * t ^ (2 + 2 * κ) / 80)
    (hA2 : 4 * t ^ 2 ≤ (1 - expS W) ^ 2 * t ^ (2 + 2 * κ) / 80)
    (hA3 : 1 ≤ expS W * ((1 - expS W) ^ 2 * t ^ (2 + 2 * κ) / 80)) :
    ENNReal.ofReal (3 / 4) * (Measure.pi fun _ : Fin n => P)
        {x | ∃ f ∈ G, t / √n < |(∑ k, f (x k)) / n - ∫ z, f z ∂P|} ≤
      ENNReal.ofReal (2 * exp 8 * exp ((K + 4) * t ^ (2 - expR W + δ)) * exp (-(2 * t ^ 2)) +
        4 * exp (-(2 * t ^ 2))) := by
  have ht0 : 0 < t := by linarith
  have hnet : ∀ (z : Fin (tailM t * n) → 𝒳) (q : ℕ), ∃ T : Finset (Fin (tailM t * n) → ℝ),
      (T.card : ℝ) ≤ exp (K * (1 / expEps t W κ q) ^ W) ∧
        ∀ f ∈ G, ∃ g ∈ T, ∑ i, (f (z i) - g i) ^ 2 ≤
          (tailM t * n : ℕ) * expEps t W κ q ^ 2 := fun z q =>
    hcov _ z _ (expEps_pos ht0 W κ q)
  have hAt := tailA_bounds ht
  have hb0 : 0 ≤ expB t W := by
    unfold expB
    have : 1 ≤ t ^ expR W := Real.one_le_rpow (by linarith) (expR_pos hW0 hW).le
    rw [sub_nonneg, div_le_one (by positivity)]; exact this
  have hη : ∀ q, 0 ≤ expEta t W q := fun q => by
    have := expS_lt_one hW; have := expS_pos W
    unfold expEta
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (pow_nonneg (by linarith) _)
  have hmaster := one_sub_mul_measure_le_chaining P hGc hGm hG01 hn (one_lt_tailM ht0)
    (by positivity : 0 < t / √n) (by linarith : (0 : ℝ) ≤ tailA t) hAt.2 hb0 (expEta t W) hη
    (expB_add_sum_expEta_le ht0 hW) (expEps t W κ) (tendsto_expEps t W κ)
    (fun q => exp (K * (1 / expEps t W κ q) ^ W)) hnet
  refine le_trans ?_ (hmaster.trans ?_)
  · gcongr
    rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, ENNReal.ofReal_sub _ (by norm_num),
      ENNReal.ofReal_one]
    exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (tail_devroye_le ht hn)) 1
  · rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (ENNReal.ofReal_le_ofReal (exp_hoeffding_term_le ht hW0 hW hK hκ hκδ hn))
      (exp_series_le ht hW hK hn hA hA2 hA3)

/-! ### Theorem 2.14.29 -/

universe u

theorem two_sub_expR {W : ℝ} (hW0 : 0 < W) : 2 - expR W = 3 * W / (1 + W) := by
  unfold expR; field_simp; ring

/-- The small-`t` regime for the exponential form. -/
theorem exp_small_le (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ} (S : Set (Fin n → 𝒳))
    {t t0 C D p : ℝ} (ht : 0 < t) (hsmall : t < t0) (hC : exp (2 * t0 ^ 2) ≤ C) (hD : 0 ≤ D) :
    (Measure.pi fun _ : Fin n => P) S ≤
      ENNReal.ofReal (C * exp (D * max 1 t ^ p) * exp (-(2 * t ^ 2))) := by
  refine (tail_small_le P S ht hsmall hC (p := 0) le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
  have hC0 : 0 ≤ C := (exp_pos _).le.trans hC
  rw [Real.rpow_zero, mul_one]
  have : 1 ≤ exp (D * max 1 t ^ p) := Real.one_le_exp (by positivity)
  have he := exp_pos (-(2 * t ^ 2))
  nlinarith [mul_le_mul_of_nonneg_left this hC0]

/-- Assembling the large-`t` bound for the exponential form. -/
theorem exp_assemble {μ1 μ2 : ℝ≥0∞} {D p t C : ℝ} (h1 : μ1 ≤ μ2)
    (h2 : ENNReal.ofReal (3 / 4) * μ2 ≤
      ENNReal.ofReal (2 * exp 8 * exp (D * t ^ p) * exp (-(2 * t ^ 2)) + 4 * exp (-(2 * t ^ 2))))
    (hD : 0 ≤ D) (ht : 1 ≤ t) (hC : 2 * (2 * exp 8 + 4) ≤ C) :
    μ1 ≤ ENNReal.ofReal (C * exp (D * max 1 t ^ p) * exp (-(2 * t ^ 2))) := by
  rw [max_eq_right ht]
  set X := 2 * exp 8 * exp (D * t ^ p) * exp (-(2 * t ^ 2)) + 4 * exp (-(2 * t ^ 2))
  have hX0 : 0 ≤ X := by positivity
  have hμ2 : μ2 ≤ ENNReal.ofReal (4 / 3 * X) := by
    have : μ2 = ENNReal.ofReal (4 / 3) * (ENNReal.ofReal (3 / 4) * μ2) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [this, ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right h2 _
  refine h1.trans (hμ2.trans (ENNReal.ofReal_le_ofReal ?_))
  have hE1 : 1 ≤ exp (D * t ^ p) := Real.one_le_exp (mul_nonneg hD (by positivity))
  have he := exp_pos (-(2 * t ^ 2))
  have he8 := exp_pos 8
  set E := exp (D * t ^ p)
  set e := exp (-(2 * t ^ 2))
  have hX : X ≤ (2 * exp 8 + 4) * E * e := by
    have : 4 * e ≤ 4 * E * e := by nlinarith
    simp only [X]; nlinarith
  have hCE : 2 * (2 * exp 8 + 4) * (E * e) ≤ C * (E * e) :=
    mul_le_mul_of_nonneg_right hC (by positivity)
  nlinarith

/-- **Theorem 2.14.29** (p. 347) with the exponent `U' = 3W/(1 + W)`: for `K ≥ 0`, `0 < W < 2` and
`δ > 0` there are constants `C, D > 0` (depending on `K`, `W`, `δ` only) such that for every
probability space `(𝒳, P)`, every class `F` of measurable functions `f : 𝒳 → [0, 1]` that is
pointwise separable (through some countable `G ⊆ F`) and has exponential empirical covering
numbers `exp(K (1/ε)^W)` (`HasExpEmpiricalCovering`, the case `Q = ℙ_N` of (2.14.27)), every
`n ≥ 1` and every `t > 0`, `P(‖𝔾ₙ‖_F > t) ≤ C exp(D (1 ∨ t)^{U' + δ}) e^{−2t²}`. Since
`U' ≤ U = W(6 − W)/(2 + W)`, this implies the book's statement
(`measure_lt_iSup_abs_empProc_le_expCovering'`). -/
theorem measure_lt_iSup_abs_empProc_le_expCovering {K W δ : ℝ} (hK : 0 ≤ K) (hW0 : 0 < W)
    (hW : W < 2) (hδ : 0 < δ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {𝒳 : Type u} [MeasurableSpace 𝒳] (P : Measure 𝒳)
      [IsProbabilityMeasure P] (F G : Set (𝒳 → ℝ)), IsPointwiseSeparable P F G →
      (∀ f ∈ F, Measurable f) → (∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      HasExpEmpiricalCovering F K W → ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P) {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
        ENNReal.ofReal (C * exp (D * max 1 t ^ (3 * W / (1 + W) + δ)) *
          exp (-(2 * t ^ 2))) := by
  set κ := δ / (W + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκδ : κ * W ≤ δ := by
    rw [hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have hs0 := expS_pos W
  have hs1 := expS_lt_one hW
  set s := expS W with hs
  have hr := expR_pos hW0 hW
  set e1 := expR W + κ * (2 - W) with he1
  have he10 : 0 < e1 := by have : 0 < κ * (2 - W) := mul_pos hκ0 (by linarith)
                           linarith
  set X1 := 800 * K / (1 - s) ^ 2 with hX1
  set X2 := max (320 / (1 - s) ^ 2) (80 / (s * (1 - s) ^ 2)) with hX2
  have hX10 : 0 ≤ X1 := by have : 0 < (1 - s) ^ 2 := by nlinarith
                           positivity
  have hX20 : 0 ≤ X2 := le_max_of_le_left (by have : 0 < (1 - s) ^ 2 := by nlinarith
                                              positivity)
  set t0 := max (max 2 (X1 ^ e1⁻¹)) (X2 ^ (2 * κ)⁻¹) with ht0
  refine ⟨max (2 * (2 * exp 8 + 4)) (exp (2 * t0 ^ 2)), K + 4,
    lt_max_of_lt_left (by positivity), by linarith, ?_⟩
  intro 𝒳 _ P _ F G hFG hFm hF01 hcov n hn t ht
  by_cases hsmall : t < t0
  · exact exp_small_le P _ ht hsmall (le_max_right _ _) (by linarith)
  push Not at hsmall
  have ht2 : 2 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall
  have ht0' : 0 < t := by linarith
  have h1 : X1 ≤ t ^ e1 :=
    tail_le_rpow he10 hX10 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsmall)
  have h2 : X2 ≤ t ^ (2 * κ) :=
    tail_le_rpow (by positivity) hX20 (le_trans (le_max_right _ _) hsmall)
  have hsq : 0 < (1 - s) ^ 2 := by nlinarith
  have hsplit1 : t ^ (2 + 2 * κ) = t ^ e1 * (t ^ (1 + expR W + κ)) ^ W := by
    rw [← Real.rpow_mul ht0'.le, ← Real.rpow_add ht0']
    congr 1
    have := one_add_expR_mul hW0
    simp only [he1]; nlinarith
  have hsplit2 : t ^ (2 + 2 * κ) = t ^ 2 * t ^ (2 * κ) := by
    rw [Real.rpow_add ht0', Real.rpow_two]
  set LW := (t ^ (1 + expR W + κ)) ^ W
  have hLW : 0 ≤ LW := by positivity
  have hA : 10 * K * LW ≤ (1 - s) ^ 2 * t ^ (2 + 2 * κ) / 80 := by
    rw [hsplit1]
    have : 800 * K ≤ (1 - s) ^ 2 * t ^ e1 := by
      rw [hX1, div_le_iff₀ hsq] at h1; linarith
    nlinarith [mul_le_mul_of_nonneg_right this hLW]
  have hA2 : 4 * t ^ 2 ≤ (1 - s) ^ 2 * t ^ (2 + 2 * κ) / 80 := by
    rw [hsplit2]
    have h' : 320 / (1 - s) ^ 2 ≤ t ^ (2 * κ) := (le_max_left _ _).trans h2
    rw [div_le_iff₀ hsq] at h'
    have := mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ t ^ 2)
    nlinarith
  have hA3 : 1 ≤ s * ((1 - s) ^ 2 * t ^ (2 + 2 * κ) / 80) := by
    rw [hsplit2]
    have h' : 80 / (s * (1 - s) ^ 2) ≤ t ^ (2 * κ) := (le_max_right _ _).trans h2
    rw [div_le_iff₀ (by positivity)] at h'
    have ht1 : 1 ≤ t ^ 2 := by nlinarith
    have hp : 0 ≤ s * (1 - s) ^ 2 * t ^ (2 * κ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right ht1 hp]
  have hlarge := exp_large_le P hFG.2.1 (fun g hg => hFm g (hFG.1 hg))
    (fun g hg => hF01 g (hFG.1 hg)) hK hW0 hW hκ0.le hκδ
    (fun N z ε hε => by
      obtain ⟨T, hT, hTf⟩ := hcov N z ε hε
      exact ⟨T, hT, fun f hf => hTf f (hFG.1 hf)⟩) hn ht2 hA hA2 hA3
  rw [two_sub_expR hW0] at hlarge
  have hsep := measure_lt_iSup_abs_empProc_le_of_pointwiseSeparable P hFG
    (fun f hf => memLp_two_of_unit (hFm f hf) (hF01 f hf)) hn ht.le
  exact exp_assemble hsep hlarge (by linarith) (by linarith) (le_max_left _ _)

/-- `3W/(1 + W) ≤ W(6 − W)/(2 + W)` for `0 ≤ W ≤ 2`. -/
theorem three_mul_div_le {W : ℝ} (hW0 : 0 ≤ W) (hW : W ≤ 2) :
    3 * W / (1 + W) ≤ W * (6 - W) / (2 + W) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hW0 (mul_nonneg hW0 (by linarith : (0 : ℝ) ≤ 2 - W))]

/-- **Theorem 2.14.29** (p. 347) as stated: for `K ≥ 0`, `0 < W < 2` and `δ > 0` there are
constants `C, D > 0` (depending on `K`, `W`, `δ` only) such that, under the hypotheses of
`measure_lt_iSup_abs_empProc_le_expCovering`, `P(‖𝔾ₙ‖_F > t) ≤ C e^{D t^{U + δ}} e^{−2t²}` for
every `t > 0`, with `U = W(6 − W)/(2 + W)`. -/
theorem measure_lt_iSup_abs_empProc_le_expCovering' {K W δ : ℝ} (hK : 0 ≤ K)
    (hW0 : 0 < W) (hW : W < 2) (hδ : 0 < δ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {𝒳 : Type u} [MeasurableSpace 𝒳] (P : Measure 𝒳)
      [IsProbabilityMeasure P] (F G : Set (𝒳 → ℝ)), IsPointwiseSeparable P F G →
      (∀ f ∈ F, Measurable f) → (∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      HasExpEmpiricalCovering F K W → ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P) {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
        ENNReal.ofReal (C * exp (D * t ^ (W * (6 - W) / (2 + W) + δ)) *
          exp (-(2 * t ^ 2))) := by
  obtain ⟨C, D, hC, hD, h⟩ := measure_lt_iSup_abs_empProc_le_expCovering.{u} hK hW0 hW hδ
  refine ⟨C * exp D, D, by positivity, hD, ?_⟩
  intro 𝒳 _ P _ F G hFG hFm hF01 hcov n hn t ht
  refine (h P F G hFG hFm hF01 hcov n hn t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have hU := three_mul_div_le hW0.le hW.le
  have hle : max 1 t ^ (3 * W / (1 + W) + δ) ≤ 1 + t ^ (W * (6 - W) / (2 + W) + δ) := by
    rcases le_total t 1 with h1 | h1
    · rw [max_eq_left h1, Real.one_rpow]; have : 0 ≤ t ^ (W * (6 - W) / (2 + W) + δ) := by
        positivity
      linarith
    · rw [max_eq_right h1]
      have := Real.rpow_le_rpow_of_exponent_le h1 (by linarith : 3 * W / (1 + W) + δ ≤
        W * (6 - W) / (2 + W) + δ)
      linarith
  have hexp : exp (D * max 1 t ^ (3 * W / (1 + W) + δ)) ≤
      exp D * exp (D * t ^ (W * (6 - W) / (2 + W) + δ)) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  have he := exp_pos (-(2 * t ^ 2))
  calc C * exp (D * max 1 t ^ (3 * W / (1 + W) + δ)) * exp (-(2 * t ^ 2))
      ≤ C * (exp D * exp (D * t ^ (W * (6 - W) / (2 + W) + δ))) * exp (-(2 * t ^ 2)) := by
        gcongr
    _ = _ := by ring

omit [MeasurableSpace 𝒳] in
/-- A single function has exponential empirical covering numbers with `K = 0` (any `W`). -/
theorem hasExpEmpiricalCovering_singleton (f : 𝒳 → ℝ) (W : ℝ) :
    HasExpEmpiricalCovering ({f} : Set (𝒳 → ℝ)) 0 W := by
  intro N z ε hε
  refine ⟨{fun i => f (z i)}, by simp, fun g hg => ⟨fun i => f (z i),
    Finset.mem_singleton_self _, ?_⟩⟩
  rw [Set.mem_singleton_iff] at hg
  subst hg
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero]
  positivity

/-- Non-vacuity of **Theorem 2.14.29**: for a single measurable function `f : 𝒳 → [0, 1]`
(`K = 0`, `W = 1`, `δ = 1/4`), `P(|𝔾ₙ f| > t) ≤ C e^{D(1 ∨ t)^{7/4}} e^{−2t²}`, which tends to
`0` as `t → ∞`. The class is a single function with `K = 0`, so (2.14.27) is used only
trivially. -/
example {𝒳 : Type} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {f : 𝒳 → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P)
          {y | t < ⨆ g : ({f} : Set (𝒳 → ℝ)), |empProc P (g : 𝒳 → ℝ) y|} ≤
        ENNReal.ofReal (C * exp (D * max 1 t ^ (3 * (1 : ℝ) / (1 + 1) + 1 / 4)) *
          exp (-(2 * t ^ 2))) := by
  obtain ⟨C, D, hC, hD, h⟩ := measure_lt_iSup_abs_empProc_le_expCovering (K := 0) (W := 1)
    (δ := 1 / 4) le_rfl one_pos (by norm_num) (by norm_num)
  refine ⟨C, D, hC, hD, fun n hn t ht => h P {f} {f} ?_ (by simpa using hf) (by simpa using hb)
    (hasExpEmpiricalCovering_singleton f 1) n hn t ht⟩
  exact isPointwiseSeparable_of_forall subset_rfl (Set.countable_singleton f)
    fun g hg => ⟨fun _ => g, fun _ => hg, by simp, fun z => tendsto_const_nhds⟩

end EmpiricalProcess.SamplingWithoutReplacement
