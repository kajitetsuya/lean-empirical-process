/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLNonlinearCLT
import EmpiricalProcess.Donsker.ParametricVCType

/-!
# Double machine learning with a non-linear score: an example with all hypotheses

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

This file shows that the hypotheses of Lemma 6.3 with the maximal inequality
(`tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal`) and of Theorem 3.3 for the
DML1 estimator (`tendstoInDistribution_dml1_nonlinear`) can all hold at once, with explicit
level sequences, and with infinite score classes whose VC-type bounds come from
`isVCType_of_lipschitz_param` (classes Lipschitz in a parameter, van der Vaart and Wellner
(2023), Theorem 2.7.17, p. 246).

## The example

* Data: `d = 1`, observations `W ∈ ℝ¹` with the two-point law `(δ₁ + δ₋₁)/2`
  (`signLawPi 1`), `K` folds of size `n`; the nuisance is trivial (`𝒵 = Unit`).
* Score `ψ(w; θ, η) = w − θ`, `θ₀ = 0`, `J₀ = −1`, `Θ = [−1, 1]`, `T = {()}`.
* Fold estimates: the fold means clamped to `[−1, 1]`, which minimize `‖E_{n,k} ψ(W; θ)‖`
  over `Θ` exactly (`ε_N = 0`) at every sample point.
* Levels, with `s = n^{1/32}` (`nonlinearExampleScale`): `tₙ = s⁴`, `γₙ = s⁻⁴`,
  `τₙ = s⁻⁸ = n^{-1/4}` (`nonlinearExampleRadius`), `R_N = 1`, `r_N = λ_N = λ′_N = 0`,
  `ι_N = b₁ₙ/√n` and `Δ_N = b₂ₙ`, where `b₁ₙ`, `b₂ₙ` are the deviation levels
  `vcMaximalDevBound` of the maximal inequality for the two classes, with `q = 4` there.
* Score class `{w ↦ w − θ : |θ| ≤ 1}`: envelope `|w| + 1`, VC-type with `(6, 1)`, `σ = 2`,
  `m_q = 16`. Difference class `{w ↦ −θ : |θ| ≤ τₙ}`: envelope and `σ` both `τₙ`, VC-type
  with `(6, 1)`, `m_q = 1`. The level computation is `vcMaximalDevBound_scale_eq`:
  `b₁ₙ = O(√tₙ) = O(n^{1/16})`, so `4 ι_N ≤ τ_N`, and `b₂ₙ = O(n^{-3/32}) → 0`.

## Main statements

* `vcMaximalDevBound_scale_eq`: the deviation level of the maximal inequality at
  `n = s^{32}`, `t = s⁴`, `γ = s⁻⁴`, `q = 4`, in closed form.
* `tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal_example`: Lemma 6.3 with the
  maximal inequality, all hypotheses discharged: for every fold,
  `√n |E_{n,k} W − θ̌ₖ| ≤ 2Δ_N` with probability tending to one.
* `tendstoInDistribution_dml1_nonlinear_example`: Theorem 3.3 (DML1) with all hypotheses
  discharged: `√(Kn) θ̃ ⇝ N(0, 1)` for the average `θ̃` of the clamped fold means.

The example is linear in `θ` (the class `ψ(·; θ)` is Lipschitz in `θ` with constant envelope
`1`), the nuisance is trivial, and the data are bounded; it exercises the entropy, envelope,
moment and rate conditions of the maximal inequality with infinite classes, a shrinking
difference class (`σ₂ₙ → 0`) and growing `tₙ`, not the orthogonality conditions.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal
open CCKModuli CCKUnboundedEnvelope

/-! ### Level sequences -/

/-- The scale `s = max(n, 1)^{1/32}` of the example's level sequences. -/
noncomputable def nonlinearExampleScale (n : ℕ) : ℝ := (max (n : ℝ) 1) ^ (1 / 32 : ℝ)

/-- The radius `τₙ = s⁻⁸` (`= n^{-1/4}` for `n ≥ 1`) of the example. -/
noncomputable def nonlinearExampleRadius (n : ℕ) : ℝ := (nonlinearExampleScale n)⁻¹ ^ 8

lemma one_le_nonlinearExampleScale (n : ℕ) : 1 ≤ nonlinearExampleScale n :=
  Real.one_le_rpow (le_max_right _ _) (by norm_num)

lemma nonlinearExampleScale_pos (n : ℕ) : 0 < nonlinearExampleScale n :=
  zero_lt_one.trans_le (one_le_nonlinearExampleScale n)

lemma nonlinearExampleScale_pow (n : ℕ) (hn : 1 ≤ n) : nonlinearExampleScale n ^ 32 = n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [nonlinearExampleScale, max_eq_left h1, show (1 / 32 : ℝ) = ((32 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by norm_num)]

lemma tendsto_nonlinearExampleScale : Tendsto nonlinearExampleScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp
    (tendsto_atTop_mono (fun n => le_max_left _ _) tendsto_natCast_atTop_atTop)

lemma tendsto_inv_nonlinearExampleScale :
    Tendsto (fun n => (nonlinearExampleScale n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_nonlinearExampleScale

lemma nonlinearExampleRadius_pos (n : ℕ) : 0 < nonlinearExampleRadius n :=
  pow_pos (inv_pos.2 (nonlinearExampleScale_pos n)) _

lemma nonlinearExampleRadius_le_one (n : ℕ) : nonlinearExampleRadius n ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 (nonlinearExampleScale_pos n).le)
    (inv_le_one_of_one_le₀ (one_le_nonlinearExampleScale n))

/-- `(x⁴)^{1/4} = x` for `x ≥ 0`. -/
private lemma rpow_one_div_four_of_pow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ 4) ^ (1 / 4 : ℝ) = x := by
  rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hx (by norm_num)]

/-- **The deviation level of the maximal inequality on the example's scale**: for `s > 0` and
`n = s^{32}`, with `q = 4`, `t = s⁴`, `γ = s⁻⁴`, `L = vcMaximalFactor A v (a/σ)` and
`M = m_q^{1/4}`,
`vcMaximalDevBound A v a σ m_q 4 n t γ = 8Lσ + 2(64L² + 2) M s⁻⁸ + √2 σ s² +
((8/3) s⁻³ + 5 s⁻¹¹) M`. -/
theorem vcMaximalDevBound_scale_eq (A v a σ : ℝ) {mq : ℝ} (hmq : 0 ≤ mq) {s : ℝ} (hs : 0 < s)
    {n : ℕ} (hn : (n : ℝ) = s ^ 32) :
    vcMaximalDevBound A v a σ mq 4 n (s ^ 4) (s ^ 4)⁻¹ =
      8 * vcMaximalFactor A v (a / σ) * σ +
        2 * (64 * vcMaximalFactor A v (a / σ) ^ 2 + 2) * mq ^ (1 / 4 : ℝ) * s⁻¹ ^ 8 +
        Real.sqrt 2 * σ * s ^ 2 + ((8 / 3) * s⁻¹ ^ 3 + 5 * s⁻¹ ^ 11) * mq ^ (1 / 4 : ℝ) := by
  have hs0 : s ≠ 0 := hs.ne'
  have h1 : Real.sqrt n = s ^ 16 := by
    rw [hn, show s ^ 32 = (s ^ 16) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h2 : ((n : ℝ) * mq / 1) ^ (1 / 4 : ℝ) = s ^ 8 * mq ^ (1 / 4 : ℝ) := by
    rw [div_one, hn, show s ^ 32 = (s ^ 8) ^ 4 by ring,
      Real.mul_rpow (by positivity) hmq, rpow_one_div_four_of_pow_four (by positivity)]
  have h3 : ((n : ℝ) * mq / (s ^ 4)⁻¹) ^ (1 / 4 : ℝ) = s ^ 9 * mq ^ (1 / 4 : ℝ) := by
    rw [div_inv_eq_mul, hn, show s ^ 32 * mq * s ^ 4 = (s ^ 9) ^ 4 * mq by ring,
      Real.mul_rpow (by positivity) hmq, rpow_one_div_four_of_pow_four (by positivity)]
  have h4 : Real.sqrt (2 * s ^ 4) = Real.sqrt 2 * s ^ 2 := by
    rw [Real.sqrt_mul (by norm_num), show s ^ 4 = (s ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  unfold vcMaximalDevBound vcMaximalMeanBound momentLevel
  rw [h1, h2, h3, h4]
  field_simp
  ring

lemma sqrt_natCast_eq_nonlinearExampleScale_pow {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n = nonlinearExampleScale n ^ 16 := by
  rw [← nonlinearExampleScale_pow n hn, show nonlinearExampleScale n ^ 32 =
    (nonlinearExampleScale n ^ 16) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg (nonlinearExampleScale_pos n).le _)]

/-- The level of the score class: `4 b₁ₙ/√n ≤ τₙ` eventually, where `b₁ₙ` is the deviation
level of the maximal inequality with `σ = 2` and `t = s⁴`, `γ = s⁻⁴`, `q = 4` (for any `A`, `v`,
`a` and `m_q ≥ 0`): `b₁ₙ = O(s²)` and `τₙ √n = s⁸`. -/
lemma eventually_four_mul_vcMaximalDevBound_div_le_nonlinearExampleRadius (A v a : ℝ) {mq : ℝ}
    (hmq : 0 ≤ mq) :
    ∀ᶠ n : ℕ in atTop, 4 * (vcMaximalDevBound A v a 2 mq 4 n (nonlinearExampleScale n ^ 4)
      (nonlinearExampleScale n ^ 4)⁻¹ / Real.sqrt n) ≤ nonlinearExampleRadius n := by
  set L := vcMaximalFactor A v (a / 2)
  set M := mq ^ (1 / 4 : ℝ)
  have hL : 1 ≤ L := one_le_vcMaximalFactor _ _ _
  have hM : 0 ≤ M := Real.rpow_nonneg hmq _
  set K := 16 * L + 2 * (64 * L ^ 2 + 2) * M + (8 / 3 + 5) * M
  have hK : 0 ≤ K := by positivity
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hev := (tendsto_pow_atTop (n := 6) (by norm_num)).comp tendsto_nonlinearExampleScale
  filter_upwards [hev.eventually_ge_atTop (4 * K + 12), eventually_ge_atTop 1] with n hn6 hn1
  set s := nonlinearExampleScale n
  have hs1 : 1 ≤ s := one_le_nonlinearExampleScale n
  have hs0 : 0 < s := nonlinearExampleScale_pos n
  have hu0 : 0 ≤ s⁻¹ := inv_nonneg.2 hs0.le
  have hu1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hB := vcMaximalDevBound_scale_eq A v a 2 hmq hs0 (nonlinearExampleScale_pow n hn1).symm
  rw [sqrt_natCast_eq_nonlinearExampleScale_pow hn1, hB]
  simp only [Function.comp_apply] at hn6
  have h8 : s⁻¹ ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
  have h3 : s⁻¹ ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
  have h11 : s⁻¹ ^ 11 ≤ 1 := pow_le_one₀ hu0 hu1
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
  -- the level is at most `K + 3 s²`
  have hBle : 8 * L * 2 + 2 * (64 * L ^ 2 + 2) * M * s⁻¹ ^ 8 + Real.sqrt 2 * 2 * s ^ 2 +
      ((8 / 3) * s⁻¹ ^ 3 + 5 * s⁻¹ ^ 11) * M ≤ K + 3 * s ^ 2 := by
    have e1 : 2 * (64 * L ^ 2 + 2) * M * s⁻¹ ^ 8 ≤ 2 * (64 * L ^ 2 + 2) * M :=
      mul_le_of_le_one_right (by positivity) h8
    have e2 : ((8 / 3) * s⁻¹ ^ 3 + 5 * s⁻¹ ^ 11) * M ≤ (8 / 3 + 5) * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM
    have e3 : Real.sqrt 2 * 2 * s ^ 2 ≤ 3 * s ^ 2 := by nlinarith
    simp only [K]
    linarith
  have hmain : 4 * (K + 3 * s ^ 2) ≤ s ^ 8 := by
    have : 4 * K + 12 * s ^ 2 ≤ (4 * K + 12) * s ^ 2 := by nlinarith
    have e : s ^ 8 = s ^ 6 * s ^ 2 := by ring
    nlinarith
  have hs8 : 0 < s ^ 8 := by positivity
  have hτs : nonlinearExampleRadius n * s ^ 16 = s ^ 8 := by
    show s⁻¹ ^ 8 * s ^ 16 = s ^ 8
    rw [inv_pow, inv_mul_eq_div, div_eq_iff (by positivity)]
    ring
  rw [mul_div_assoc', div_le_iff₀ (by positivity), hτs]
  linarith

/-- The level of the difference class tends to zero: with `a = σ = τₙ`, `m_q = 1`, `t = s⁴`,
`γ = s⁻⁴`, `q = 4`, the deviation level of the maximal inequality is
`(8L + 2(64L² + 2)) s⁻⁸ + √2 s⁻⁶ + (8/3) s⁻³ + 5 s⁻¹¹ → 0`, `L = vcMaximalFactor A v 1`. -/
lemma tendsto_vcMaximalDevBound_nonlinearExampleRadius (A v : ℝ) :
    Tendsto (fun n : ℕ => vcMaximalDevBound A v (nonlinearExampleRadius n)
      (nonlinearExampleRadius n) 1 4 n (nonlinearExampleScale n ^ 4)
      (nonlinearExampleScale n ^ 4)⁻¹) atTop (𝓝 0) := by
  set L := vcMaximalFactor A v 1
  set h : ℝ → ℝ := fun x => (8 * L + 2 * (64 * L ^ 2 + 2)) * x ^ 8 + Real.sqrt 2 * x ^ 6 +
    (8 / 3) * x ^ 3 + 5 * x ^ 11 with hdef
  have hc : Continuous h := by fun_prop
  have hlim : Tendsto (fun n => h (nonlinearExampleScale n)⁻¹) atTop (𝓝 0) := by
    have := (hc.tendsto 0).comp tendsto_inv_nonlinearExampleScale
    rw [show h 0 = 0 by simp [hdef]] at this
    exact this
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  set s := nonlinearExampleScale n
  have hs0 : 0 < s := nonlinearExampleScale_pos n
  have hτ : nonlinearExampleRadius n ≠ 0 := (nonlinearExampleRadius_pos n).ne'
  rw [vcMaximalDevBound_scale_eq A v _ _ zero_le_one hs0 (nonlinearExampleScale_pow n hn1).symm,
    div_self hτ, Real.one_rpow, nonlinearExampleRadius]
  simp only [hdef, s]
  field_simp
  ring

/-- `√n min(τₙ, 1) = s⁸ → ∞`. -/
lemma tendsto_sqrt_mul_min_nonlinearExampleRadius :
    Tendsto (fun n : ℕ => Real.sqrt n * min (nonlinearExampleRadius n) 1) atTop atTop := by
  refine ((tendsto_pow_atTop (n := 8) (by norm_num)).comp tendsto_nonlinearExampleScale).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hs0 : 0 < nonlinearExampleScale n := nonlinearExampleScale_pos n
  rw [Function.comp_apply, min_eq_left (nonlinearExampleRadius_le_one n),
    sqrt_natCast_eq_nonlinearExampleScale_pow hn1, nonlinearExampleRadius]
  field_simp

lemma eventually_nonlinearExampleRadius_lt_one :
    ∀ᶠ n : ℕ in atTop, nonlinearExampleRadius n < 1 := by
  filter_upwards [tendsto_nonlinearExampleScale.eventually_gt_atTop 1] with n hn
  exact pow_lt_one₀ (inv_nonneg.2 (nonlinearExampleScale_pos n).le) (inv_lt_one_of_one_lt₀ hn)
    (by norm_num)

lemma tendsto_nonlinearExampleScale_pow_four :
    Tendsto (fun n => nonlinearExampleScale n ^ 4) atTop atTop :=
  (tendsto_pow_atTop (by norm_num)).comp tendsto_nonlinearExampleScale

/-! ### The score `ψ(w; θ) = w − θ` -/

section Score

/-- `P ψ(·; θ) = −θ` under `signLawPi d`. -/
lemma popMoment_signLawPi_sub {d : ℕ} (θ : Fin d → ℝ) (z : Unit) :
    popMoment (signLawPi d) (fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) => w - θ) θ z =
      -θ := by
  funext i
  simp only [popMoment, Pi.sub_apply, Pi.neg_apply]
  rw [integral_comp_eval_signLawPi (f := fun x => x - θ i) (measurable_id.sub measurable_const)]
  ring

/-- `E_n ψ(W; θ) = E_n W − θ` for `n ≥ 1`. -/
lemma empMoment_sub_eq {d n : ℕ} (hn : 0 < n) (y : Fin n → Fin d → ℝ) (θ : Fin d → ℝ)
    (z : Unit) :
    empMoment (fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) => w - θ) y θ z =
      (fun r => (n : ℝ)⁻¹ * ∑ i, y i r) - θ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  funext r
  simp only [empMoment, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Clamping to `[−1, 1]` is a nearest point: `|a − clamp a| ≤ |a − c|` for `|c| ≤ 1`. -/
lemma abs_sub_max_min_le {a c : ℝ} (hc : |c| ≤ 1) : |a - max (-1) (min 1 a)| ≤ |a - c| := by
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  rcases le_total a 1 with ha | ha
  · rw [min_eq_right ha]
    rcases le_total (-1) a with ha' | ha'
    · rw [max_eq_right ha', sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left ha', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_left ha, max_eq_right (by norm_num), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith

/-- Coordinatewise clamping to `[−1, 1]^d` is a nearest point of the unit ball of the sup
norm. -/
lemma norm_sub_clamp_le {d : ℕ} (x θ : Fin d → ℝ) (hθ : ‖θ‖ ≤ 1) :
    ‖x - fun r => max (-1) (min 1 (x r))‖ ≤ ‖x - θ‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun r => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hr := norm_le_pi_norm θ r
  rw [Real.norm_eq_abs] at hr
  refine (abs_sub_max_min_le (hr.trans hθ)).trans ?_
  have := norm_le_pi_norm (x - θ) r
  rwa [Real.norm_eq_abs, Pi.sub_apply] at this

lemma norm_clamp_le_one {d : ℕ} (x : Fin d → ℝ) : ‖fun r => max (-1) (min 1 (x r))‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun r => by
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The clamped mean minimizes `‖E_n ψ(W; θ)‖` over the unit ball exactly. -/
lemma norm_empMoment_clamp_le {d n : ℕ} (y : Fin n → Fin d → ℝ) (z : Unit) (θ : Fin d → ℝ)
    (hθ : θ ∈ Metric.closedBall (0 : Fin d → ℝ) 1) :
    ‖empMoment (fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) => w - θ) y
        (fun r => max (-1) (min 1 ((n : ℝ)⁻¹ * ∑ i, y i r))) z‖ ≤
      ‖empMoment (fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) => w - θ) y θ z‖ + 0 := by
  rw [add_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ θ' : Fin d → ℝ, empMoment (fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) =>
        w - θ) y θ' z = 0 := fun θ' => by
      funext i
      simp [empMoment]
    rw [h0, h0]
  rw [empMoment_sub_eq hn, empMoment_sub_eq hn]
  exact norm_sub_clamp_le _ θ (mem_closedBall_zero_iff.1 hθ)

end Score

/-! ### The two score classes -/

lemma measurable_abs_eval_add_one : Measurable fun w : Fin 1 → ℝ => |w 0| + 1 := by fun_prop

/-- **The score class `{w ↦ w − θ : |θ| ≤ 1}` satisfies `ScoreClassConditions`**, with envelope
`|w| + 1`, VC-type constants `(6, 1)` (`isVCType_of_lipschitz_param`), `σ = 2`, `q = 4`,
`m_q = 16`. -/
theorem scoreClassConditions_signLawPi_sub :
    ScoreClassConditions (fun _ => signLawPi 1)
      (fun _ (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ)
      (fun _ => Metric.closedBall 0 1) (fun _ => univ) (fun _ _ w => |w 0| + 1) 6 1 4 16
      (fun _ => (eLpNorm (fun w : Fin 1 → ℝ => |w 0| + 1) 2 (signLawPi 1)).toReal)
      (fun _ => 2) where
  measurable_score n θ j := ((measurable_pi_apply j).comp measurable_snd).sub measurable_const
  separable n := scoreSeparable_of_continuousOn fun _ _ _ =>
    (continuous_const.sub continuous_id).continuousOn
  measurable_envelope n z := measurable_abs_eval_add_one
  memLp_envelope n z _ := (memLp_two_iff_integrable_sq
    measurable_abs_eval_add_one.aestronglyMeasurable).2
      (integrable_comp_eval_signLawPi (fun x => (|x| + 1) ^ 2) 0)
  envelope n z _ θ hθ w j := by
    rw [Subsingleton.elim j 0, Pi.sub_apply]
    have h0 := norm_le_pi_norm θ 0
    rw [Real.norm_eq_abs] at h0
    have h1 := h0.trans (mem_closedBall_zero_iff.1 hθ)
    have h2 := abs_sub (w 0) (θ 0)
    linarith
  A_nonneg := by norm_num
  v_nonneg := by norm_num
  vcType n z _ := by
    have h := isVCType_of_lipschitz_param (𝒳 := Fin 1 → ℝ)
      (Θ := Metric.closedBall (0 : Fin 1 → ℝ) 1) (θ₀ := 0) (R := 1)
      (fun θ hθ => mem_closedBall_iff_norm.1 hθ) (f := fun θ w => w 0 - θ 0)
      (fun _ _ => (measurable_pi_apply 0).sub measurable_const) (F := fun _ => 1)
      measurable_const (fun θ _ θ' _ w => by
        have hi := norm_le_pi_norm (θ - θ') 0
        rw [Real.norm_eq_abs, Pi.sub_apply] at hi
        have e : w 0 - θ 0 - (w 0 - θ' 0) = -(θ 0 - θ' 0) := by ring
        rw [e, abs_neg, mul_one]
        exact hi)
      (G := fun w => |w 0| + 1)
      measurable_abs_eval_add_one
      (fun w => by
        rw [abs_one, mul_one, abs_of_nonneg (by positivity)]
        linarith [abs_nonneg (w 0)])
    rw [Nat.cast_one] at h
    refine h.mono ?_
    rintro _ ⟨θ, hθ, j, rfl⟩
    refine ⟨θ, hθ, ?_⟩
    funext w
    rw [Subsingleton.elim j 0]
    rfl
  σ_pos n := two_pos
  norm_envelope_le n z _ := le_rfl
  variance_le n z _ θ hθ j := by
    rw [Subsingleton.elim j 0]
    simp only [Pi.sub_apply]
    rw [integral_comp_eval_signLawPi (f := fun x => (x - θ 0) ^ 2)
      ((measurable_id.sub measurable_const).pow_const 2)]
    have h0 := norm_le_pi_norm θ 0
    rw [Real.norm_eq_abs] at h0
    have h1 := abs_le.1 (h0.trans (mem_closedBall_zero_iff.1 hθ))
    nlinarith [h1.1, h1.2]
  one_le_q := by norm_num
  integrable_envelope_rpow n z _ :=
    integrable_comp_eval_signLawPi (fun x => |(|x| + 1)| ^ (4 : ℝ)) 0
  mq_pos := by norm_num
  moment_envelope n z _ := by
    rw [integral_comp_eval_signLawPi (f := fun x => |(|x| + 1)| ^ (4 : ℝ))
      ((continuous_abs.measurable.comp (continuous_abs.measurable.add_const 1)).pow_const _)]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    norm_num

/-- **The difference class `{w ↦ −θ : |θ| ≤ τₙ}` satisfies `ScoreClassConditions`**, with
envelope and `σ` equal to `τₙ`, VC-type constants `(6, 1)` (`isVCType_of_lipschitz_param` with
`R = τₙ`), `q = 4`, `m_q = 1`. -/
theorem scoreClassConditions_signLawPi_sub_sub :
    ScoreClassConditions (fun _ => signLawPi 1)
      (fun _ (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => (w - θ) - (w - 0))
      (fun n => Metric.closedBall 0 1 ∩ {θ | ‖θ - 0‖ ≤ nonlinearExampleRadius n})
      (fun _ => univ) (fun n _ _ => nonlinearExampleRadius n) 6 1 4 1 nonlinearExampleRadius
      nonlinearExampleRadius where
  measurable_score n θ j :=
    (((measurable_pi_apply j).comp measurable_snd).sub measurable_const).sub
      (((measurable_pi_apply j).comp measurable_snd).sub measurable_const)
  separable n := scoreSeparable_of_continuousOn fun _ _ _ =>
    ((continuous_const.sub continuous_id).sub continuous_const).continuousOn
  measurable_envelope n z := measurable_const
  memLp_envelope n z _ := memLp_const _
  envelope n z _ θ hθ w j := by
    have h0 := norm_le_pi_norm θ j
    rw [Real.norm_eq_abs] at h0
    have h1 : ‖θ - 0‖ ≤ nonlinearExampleRadius n := hθ.2
    rw [sub_zero] at h1
    have e : (w - θ - (w - 0)) j = -θ j := by simp
    rw [e, abs_neg]
    exact h0.trans h1
  A_nonneg := by norm_num
  v_nonneg := by norm_num
  vcType n z _ := by
    have hτ := nonlinearExampleRadius_pos n
    have h := isVCType_of_lipschitz_param (𝒳 := Fin 1 → ℝ)
      (Θ := Metric.closedBall 0 1 ∩ {θ | ‖θ - 0‖ ≤ nonlinearExampleRadius n}) (θ₀ := 0)
      (R := nonlinearExampleRadius n) (fun θ hθ => hθ.2)
      (f := fun (θ : Fin 1 → ℝ) (_ : Fin 1 → ℝ) => -θ 0)
      (fun _ _ => measurable_const) (F := fun _ => 1) measurable_const
      (fun θ _ θ' _ w => by
        have hi := norm_le_pi_norm (θ - θ') 0
        rw [Real.norm_eq_abs, Pi.sub_apply] at hi
        have e : -θ 0 - -θ' 0 = -(θ 0 - θ' 0) := by ring
        rw [e, abs_neg, mul_one]
        exact hi)
      (G := fun _ => nonlinearExampleRadius n) measurable_const
      (fun _ => by rw [abs_one, mul_one, abs_of_pos hτ])
    rw [Nat.cast_one] at h
    refine h.mono ?_
    rintro _ ⟨θ, hθ, j, rfl⟩
    refine ⟨θ, hθ, ?_⟩
    funext w
    rw [Subsingleton.elim j 0]
    simp
  σ_pos n := nonlinearExampleRadius_pos n
  norm_envelope_le n z _ := by
    rw [eLpNorm_const _ two_ne_zero (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one,
      toReal_enorm, Real.norm_eq_abs, abs_of_pos (nonlinearExampleRadius_pos n)]
  variance_le n z _ θ hθ j := by
    have h0 := norm_le_pi_norm θ j
    rw [Real.norm_eq_abs] at h0
    have h1 : ‖θ - 0‖ ≤ nonlinearExampleRadius n := hθ.2
    rw [sub_zero] at h1
    have e : ∀ w : Fin 1 → ℝ, (w - θ - (w - 0)) j ^ 2 = θ j ^ 2 := fun w => by simp
    simp only [e, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← sq_abs (θ j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h0.trans h1) 2
  one_le_q := by norm_num
  integrable_envelope_rpow n z _ := integrable_const _
  mq_pos := one_pos
  moment_envelope n z _ := by
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact Real.rpow_le_one (abs_nonneg _) (by
      rw [abs_of_pos (nonlinearExampleRadius_pos n)]; exact nonlinearExampleRadius_le_one n)
      (by norm_num)

/-! ### Population-level hypotheses -/

section Population

lemma one_mul_norm_le_norm_neg_one_mulVec {d : ℕ} (v : Fin d → ℝ) :
    1 * ‖v‖ ≤ ‖(-1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v‖ := by
  rw [neg_mulVec, one_mulVec, norm_neg, one_mul]

lemma min_norm_le_two_mul_norm_popMoment_signLawPi_sub {d : ℕ} (θ : Fin d → ℝ) :
    min ‖(-1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (θ - 0)‖ 1 ≤
      2 * ‖popMoment (signLawPi d) (fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) => w - θ)
        θ ()‖ := by
  rw [popMoment_signLawPi_sub, neg_mulVec, one_mulVec, sub_zero, norm_neg]
  exact (min_le_left _ _).trans (by linarith [norm_nonneg θ])

lemma norm_popMoment_signLawPi_sub_sub_mulVec {d : ℕ} (θ : Fin d → ℝ) (z : Unit) :
    ‖popMoment (signLawPi d) (fun (θ : Fin d → ℝ) (_ : Unit) (w : Fin d → ℝ) => w - θ) θ z -
      (-1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (θ - 0)‖ ≤ 0 + 0 := by
  rw [popMoment_signLawPi_sub, neg_mulVec, one_mulVec, sub_zero, sub_self, norm_zero, add_zero]

lemma integral_sq_signLawPi_one (j : Fin 1) :
    ∫ w, (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) 0 () w j ^ 2
      ∂(signLawPi 1) ≤ 1 := by
  simp only [sub_zero]
  rw [integral_comp_eval_signLawPi (f := fun x => x ^ 2) (measurable_id.pow_const 2)]
  norm_num

end Population

/-! ### The examples -/

section Examples

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Non-vacuity of Lemma 6.3 with the maximal inequality**
(`tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal`, p. C60), with every
hypothesis discharged: for a main sample `Sₙ ∼ Pⁿ`, `P` the two-point law on `ℝ¹`, the score
`ψ(w; θ) = w − θ` on `Θ = [−1, 1]`, the clamped mean `θ̌ₙ` as estimate, the trivial nuisance,
and the level sequences of the module docstring (`τₙ = s⁻⁸`, `tₙ = s⁴`, `γₙ = s⁻⁴`,
`ι_N = b₁ₙ/√n`, `Δ_N = b₂ₙ`, `s = n^{1/32}`),
`Pr(2Δ_N < √n ‖E_n ψ(W; 0) − (θ̌ₙ − 0)‖) → 0`. The score classes satisfy
`ScoreClassConditions` through `isVCType_of_lipschitz_param` (`scoreClassConditions_signLawPi_sub`,
`scoreClassConditions_signLawPi_sub_sub`).

Here `θ̌ₙ` equals the sample mean almost surely, so the event is null; the content of the
example is that all hypotheses of the lemma hold together. A nontrivial conclusion is in
`tendstoInDistribution_dml1_nonlinear_example`. -/
theorem tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal_example
    {S : (n : ℕ) → Ω → Fin n → Fin 1 → ℝ} (hS : ∀ n, Measurable (S n))
    (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => signLawPi 1) :
    Tendsto (fun n : ℕ => μ {ω | 2 * vcMaximalDevBound 6 1 (nonlinearExampleRadius n)
        (nonlinearExampleRadius n) 1 4 n (nonlinearExampleScale n ^ 4)
        (nonlinearExampleScale n ^ 4)⁻¹ + Real.sqrt n * (2 * (0 + 0) + 0) <
      Real.sqrt n * ‖empMoment (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ)
        (S n ω) 0 () + (-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
          ((fun r => max (-1) (min 1 ((n : ℝ)⁻¹ * ∑ i, S n ω i r))) - 0)‖}) atTop (𝓝 0) := by
  set a₁ : ℝ := (eLpNorm (fun w : Fin 1 → ℝ => |w 0| + 1) 2 (signLawPi 1)).toReal
  have hsmall := eventually_four_mul_vcMaximalDevBound_div_le_nonlinearExampleRadius 6 1 a₁
    (show (0 : ℝ) ≤ 16 by norm_num)
  refine tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal
    (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) (S := S) (Zh := fun _ _ => ())
    (θ₀ := fun _ => 0) (η₀ := fun _ => ()) (Θ := fun _ => Metric.closedBall 0 1)
    (T := fun _ => univ) (J := fun _ => -1) (c₀ := 1) (ε := fun _ => 0) (r := fun _ => 0)
    (ι := fun n => vcMaximalDevBound 6 1 a₁ 2 16 4 n (nonlinearExampleScale n ^ 4)
      (nonlinearExampleScale n ^ 4)⁻¹ / Real.sqrt n)
    (τ := nonlinearExampleRadius) (lam := fun _ => 0) (lam' := fun _ => 0) (R := fun _ => 1)
    (θc := fun n ω r => max (-1) (min 1 ((n : ℝ)⁻¹ * ∑ i, S n ω i r)))
    one_pos (fun _ v => one_mul_norm_le_norm_neg_one_mulVec v)
    (fun _ => by rw [popMoment_signLawPi_sub, neg_zero])
    (fun _ θ h => mem_closedBall_iff_norm.2 h)
    (fun _ θ _ => min_norm_le_two_mul_norm_popMoment_signLawPi_sub θ)
    (fun _ θ _ z _ => by rw [sub_self, norm_zero])
    (fun _ θ _ _ z _ => norm_popMoment_signLawPi_sub_sub_mulVec θ z)
    (fun _ _ => mem_closedBall_zero_iff.2 (norm_clamp_le_one _))
    (fun n ω θ hθ => norm_empMoment_clamp_le (S n ω) () θ hθ)
    (by simp) tendsto_sqrt_mul_min_nonlinearExampleRadius
    (hsmall.mono fun n hn => by linarith) eventually_nonlinearExampleRadius_lt_one hS hlaw
    (fun _ => measurable_const) (fun _ => indepFun_const_left () _)
    (fun _ => MeasurableSet.univ) (fun _ => mem_univ _)
    (fun _ => Metric.mem_closedBall_self zero_le_one)
    scoreClassConditions_signLawPi_sub scoreClassConditions_signLawPi_sub_sub
    (C := 1) (fun _ j => integral_sq_signLawPi_one j)
    (fun n => pow_nonneg (nonlinearExampleScale_pos n).le 4)
    tendsto_nonlinearExampleScale_pow_four
    (fun n => inv_pos.2 (pow_pos (nonlinearExampleScale_pos n) 4))
    (tendsto_inv_atTop_zero.comp tendsto_nonlinearExampleScale_pow_four) ?_
    (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [mul_div_cancel₀ _ hs.ne']

/-- **Non-vacuity of Theorem 3.3 for the DML1 estimator with a non-linear-score proof**
(`tendstoInDistribution_dml1_nonlinear`, p. C29), with every hypothesis discharged and a
nontrivial conclusion: under the cross-fitting scheme with i.i.d. observations from the
two-point law on `ℝ¹`, the score `ψ(w; θ) = w − θ` on `Θ = [−1, 1]`, the clamped fold means
`θ̌ₖ` as fold estimates, `J₀ = −1`, `E ψ² = 1`, `σ = 1`, `c₀ = c₁ = 1`, `q = 3`, and the
level sequences of the module docstring, the DML1 estimator `θ̃ = K⁻¹ ∑ₖ θ̌ₖ` satisfies
`√(Kn) θ̃ ⇝ N(0, 1)`. The maximal-inequality hypotheses are discharged with the VC-type bounds
of `isVCType_of_lipschitz_param` for the infinite classes `{w ↦ w − θ : |θ| ≤ 1}` and
`{w ↦ −θ : |θ| ≤ τₙ}`. -/
theorem tendstoInDistribution_dml1_nonlinear_example {Y : ℕ × ℕ × ℕ → Ω → Fin 1 → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLawPi 1)
    {K : ℕ} (hK : 0 < K) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt (K * n) •
      ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ ((K : ℝ)⁻¹ • ∑ k : Fin K,
        (fun r => max (-1) (min 1 ((n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r))) - 0))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) := by
  set a₁ : ℝ := (eLpNorm (fun w : Fin 1 → ℝ => |w 0| + 1) 2 (signLawPi 1)).toReal
  have hsmall := eventually_four_mul_vcMaximalDevBound_div_le_nonlinearExampleRadius 6 1 a₁
    (show (0 : ℝ) ≤ 16 by norm_num)
  have hcov : ∀ n, nonlinearScoreCov (fun _ => signLawPi 1)
      (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ) (fun _ => 0) (fun _ => ()) n =
        1 := fun n => by
    funext i l
    simp only [nonlinearScoreCov, sub_zero]
    rw [integral_mul_eval_signLawPi, Matrix.one_apply]
  have hΔ := tendsto_vcMaximalDevBound_nonlinearExampleRadius 6 1
  refine tendstoInDistribution_dml1_nonlinear hK (crossFitSample_of_iid hY hind hlaw K)
    (fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ)
    (θ₀ := fun _ => 0) (η₀ := fun _ => ()) (Θ := fun _ => Metric.closedBall 0 1)
    (T := fun _ => univ) (J := fun _ => -1) (c₀ := 1) (c₁ := 1) (q := 3)
    (ε := fun _ => 0) (r := fun _ => 0)
    (ι := fun n => vcMaximalDevBound 6 1 a₁ 2 16 4 n (nonlinearExampleScale n ^ 4)
      (nonlinearExampleScale n ^ 4)⁻¹ / Real.sqrt n)
    (τ := nonlinearExampleRadius) (lam := fun _ => 0) (lam' := fun _ => 0)
    (Δ := fun n => vcMaximalDevBound 6 1 (nonlinearExampleRadius n) (nonlinearExampleRadius n)
      1 4 n (nonlinearExampleScale n ^ 4) (nonlinearExampleScale n ^ 4)⁻¹) (R := fun _ => 1)
    (θc := fun n ω k r => max (-1) (min 1 ((n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω r)))
    one_pos (fun _ v => one_mul_norm_le_norm_neg_one_mulVec v)
    (fun n i l => by by_cases h : i = l <;> simp [Matrix.neg_apply, h])
    (fun _ => by rw [popMoment_signLawPi_sub, neg_zero])
    (fun _ θ h => mem_closedBall_iff_norm.2 h)
    (fun _ θ _ => min_norm_le_two_mul_norm_popMoment_signLawPi_sub θ)
    (fun _ θ _ z _ => by rw [sub_self, norm_zero])
    (fun _ θ _ _ z _ => norm_popMoment_signLawPi_sub_sub_mulVec θ z)
    (fun _ _ _ => mem_closedBall_zero_iff.2 (norm_clamp_le_one _))
    (fun n k => measurable_pi_iff.2 fun r => measurable_const.max (measurable_const.min
      (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
        (measurable_pi_apply r).comp (hY (n, k, i))))))
    (fun n ω k θ hθ => norm_empMoment_clamp_le _ () θ hθ)
    (fun _ => by simp) tendsto_sqrt_mul_min_nonlinearExampleRadius
    (hsmall.mono fun n hn => by linarith) eventually_nonlinearExampleRadius_lt_one
    (fun _ => MeasurableSet.univ) (fun _ => mem_univ _)
    (fun _ => Metric.mem_closedBall_self zero_le_one)
    scoreClassConditions_signLawPi_sub scoreClassConditions_signLawPi_sub_sub
    (C := 1) (fun _ j => integral_sq_signLawPi_one j)
    (fun n => pow_nonneg (nonlinearExampleScale_pos n).le 4)
    tendsto_nonlinearExampleScale_pow_four
    (fun n => inv_pos.2 (pow_pos (nonlinearExampleScale_pos n) 4))
    (tendsto_inv_atTop_zero.comp tendsto_nonlinearExampleScale_pow_four) ?_
    (Eventually.of_forall fun _ => le_rfl) ?_ (by norm_num)
    (fun n i => by simpa using integrable_comp_eval_signLawPi (fun x => |x| ^ (3 : ℝ)) i)
    (fun n i => by
      simp only [sub_zero]
      rw [integral_comp_eval_signLawPi (f := fun x => |x| ^ (3 : ℝ))
        ((continuous_abs.measurable).pow_const _)]
      norm_num)
    (fun n v => by rw [hcov, one_mulVec, one_mul]) (σ := fun _ => 1) (fun n => ?_)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [mul_div_cancel₀ _ hs.ne']
  · simpa using hΔ.const_mul 2
  · rw [hcov, Matrix.inv_eq_left_inv (B := -1) (by simp)]
    simp

end Examples

end EmpiricalProcess.DoubleML
