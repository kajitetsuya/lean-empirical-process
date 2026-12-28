/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.DoubleML.NonlinearRemainderRateExample
import EmpiricalProcess.DoubleML.VarianceSharpness

/-!
# Double/debiased machine learning: Theorem 3.3 needs `r′_N → 0`

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Assumption 3.4(c) (p. C28) bounds the rate
`r′_N = sup_{η ∈ T_N, ‖θ − θ₀‖ ≤ τ_N} (E_P ‖ψ(W; θ, η) − ψ(W; θ₀, η₀)‖²)^{1/2}` only through
`r′_N log^{1/2}(1/r′_N) ≤ δ_N`, `δ_N → 0`. Since `x log^{1/2}(1/x) → 0` also as `x ↑ 1` and
vanishes at `x = 1`, this allows `r′_N → 1`, and `r′_N = 1`. Theorem 3.3 (p. C29) then fails:
this file gives an example satisfying every assumption of Theorem 3.3 as printed, with
`r′_N = 1`, in which the remainder of the asserted expansion
`√N σ⁻¹ (θ̃₀ − θ₀) = N^{-1/2} ∑ᵢ ψ̄(Wᵢ) + O_P(ρ_N)` is not `o_P(1)`, although
`ρ_N = N^{-1/2+1/q} log N + r′_N log^{1/2}(1/r′_N) + N^{1/2} λ_N + N^{1/2} λ′_N → 0`.

## The example

* Data: `N = K n` i.i.d. observations with the two-point law `(δ₁ + δ₋₁)/2`, `K` folds of
  size `n`; `d = 1`, `q = 4`, `c₀ = 1`, `c₁ = 8`.
* Score `ψ(w; θ, η) = (1 + η) w − θ` (`rPrimeScore`), `θ₀ = 0`, `η₀ = 0`, `Θ = [−6, 6]`.
  Then `E ψ(W; θ, η) = −θ` for every `η`: the moment map is affine, `J₀ = −1`, the score is
  exactly Neyman orthogonal, and `r_N = λ_N = λ′_N = 0`; `E ψ(W; θ₀, η₀)² = 1`, `σ = 1`,
  `ψ̄(w) = w`.
* `τ_N = max(n^{-1/4}, N^{-1/2} log N)`, `δ_N = max(τ_N, N^{-1/4} log N)` (both `→ 0`),
  `T_N = {0, c_N}` with `c_N = (1 − τ_N²)^{1/2}`, and the nuisance estimate `η̂_{0,k} = c_N`
  (constant, so it lies in `T_N` with probability one and is independent of the data).
* `E ‖ψ(W; θ, η) − ψ(W; θ₀, η₀)‖² = η² + θ²`, so `r′_N = (c_N² + τ_N²)^{1/2} = 1` and
  `r′_N log^{1/2}(1/r′_N) = 0 ≤ δ_N`.
* DML1 fold estimates `θ̌ₖ = clamp_{[−6, 6]}((1 + c_N) E_{n,k} W)`, exact minimizers of
  `|E_{n,k} ψ(W; θ, c_N)|` over `Θ`. Almost surely `θ̃₀ = (1 + c_N) E_N W`, so the remainder is
  `√N (θ̃₀ − θ₀) − N^{-1/2} ∑ᵢ Wᵢ = c_N √N E_N W ⇝ N(0, 1)` (as `c_N → 1`), and
  `√N (θ̃₀ − θ₀) ⇝ N(0, 4)`, not `N(0, 1)`. (The DML2 estimate is the same here; only DML1 is
  formalized.)

## Main statements

* `nonlinearScoreAssumptions_rPrimeScore`: the sequence conditions of Theorem 3.3
  (`δ_N ≥ N^{-1/2+1/q} log N`, `N^{-1/2} log N ≤ τ_N ≤ δ_N`, `τ_N, δ_N → 0`) and Assumptions
  3.3(a)–(d), 3.4(c)–(d) in the paper's form, with `r′_N = 1` attained;
  `scoreClassConditions_rPrimeScore` is Assumption 3.4(b) in the library's form
  (`ScoreClassConditions`, envelope `2|w| + 6` with `‖F‖_{P,4} = 8 = c₁`, VC-type constants
  `(6, 1)`).
* `not_isBigOInProbability_rPrime_remainder`: for nuisance estimates `cₙ ∈ [0, 1]` with
  `cₙ ≥ 1/2` eventually, the remainder is not `O_P(ρₙ)` for any `ρₙ ≥ 0`, `ρₙ → 0`.
* `DML1NonlinearRateWithoutRPrimeLimit`, `not_dml1NonlinearRateWithoutRPrimeLimit`: the
  library's Theorem 3.3 (`isBigOInProbability_dml1_nonlinear_dmlNonlinearRate`) with the
  hypothesis `r′ₙ → 0` removed is false; every other hypothesis is discharged in the example.

## Paper error (checked against the source)

Theorem 3.3 (p. C29) does not hold under Assumptions 3.3–3.4 as printed: Assumption 3.4(c)
(p. C28) does not force `r′_N → 0`. The proof uses `r′_N → 0` in Step 3 of the proof of
Lemma 6.3 (p. C62, display (A.37)): Lemma 6.2 (p. C50) applied to the difference class with
`σ = C r′_N` gives a bound of order `σ (v log(a ‖F‖_{P,2}/σ))^{1/2}` with `a ≥ e` (and
`a ≥ n` in the form (A.1) used there, so at least of order `(log n)^{1/2}`), which is at least
of order one, hence not `o(1)` and not `O(r′_N log^{1/2}(1/r′_N))`, when `r′_N` is bounded away
from zero. The discussion after Assumption 3.4 (p. C29) describes `T_N` as a shrinking
neighbourhood of `η₀` that contracts at the rates `r_N`, `r′_N`, `λ′_N`, and the corresponding
assumption for linear scores, Assumption 3.2(c) (p. C25), imposes `r′_N ≤ δ_N` directly, so
`r′_N → 0` was presumably intended; with `r′_N → 0` added (for instance `r′_N ≤ δ_N`), the
library proves the theorem
(`isBigOInProbability_dml1_nonlinear_dmlNonlinearRate`,
`isBigOInProbability_dml2_nonlinear_dmlNonlinearRate`).

## Not formalized

The twice continuous Gateaux differentiability of Assumption 3.3(b) is represented by the
identity `E ψ(W; θ, η) = −θ` (an affine map); the entropy condition (3.12) by the library's
`IsVCType` (packing numbers over empirical measures) inside `ScoreClassConditions`.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal
open SupremumCoupling

/-! ### Elementary bounds -/

section Elementary

/-- `log x ≤ (3/4) √x` for `x ≥ 0` (the maximum of `log x / √x` is `2/e`). -/
lemma log_le_three_quarters_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log x ≤ 3 / 4 * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hy : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x / Real.exp 1 := by
    have := Real.add_one_le_exp (Real.log (Real.sqrt x) - 1)
    rw [Real.exp_sub, Real.exp_log hy] at this
    linarith
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  have he : (8 : ℝ) / 3 < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have h3 : Real.sqrt x / Real.exp 1 ≤ 3 / 8 * Real.sqrt x := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    nlinarith [mul_pos hy (sub_pos.2 he)]
  linarith

/-- `x^{-1/2} log x ≤ 3/4` for `x ≥ 0`. -/
lemma inv_sqrt_mul_log_le {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x)⁻¹ * Real.log x ≤ 3 / 4 := by
  rcases hx.eq_or_lt with rfl | hx
  · norm_num
  have hy : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  rw [inv_mul_le_iff₀ hy]
  linarith [log_le_three_quarters_mul_sqrt hx.le]

/-- `N^{-1/4} log N → 0`, written `N^{1/4}/√N · log N` as in `dmlNonlinearRate` with `q = 4`. -/
lemma tendsto_rpow_quarter_div_sqrt_mul_log {K : ℕ} (hK : 0 < K) :
    Tendsto (fun n : ℕ => ((K * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt ((K * n : ℕ) : ℝ) *
      Real.log ((K * n : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hlo := (isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).tendsto_div_nhds_zero
  have hN : Tendsto (fun n : ℕ => ((K * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hK) tendsto_id)
  refine (hlo.comp hN).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx : (0 : ℝ) < ((K * n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hK hn
  simp only [Function.comp_apply]
  generalize ((K * n : ℕ) : ℝ) = x at hx ⊢
  have h4 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have hs : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num
  rw [hs]
  field_simp

end Elementary

/-! ### The sequences of the example -/

section Sequences

/-- The radius `τ_N = max(n^{-1/4}, N^{-1/2} log N)`, `N = K n`, `n` the fold size. -/
noncomputable def rPrimeRadius (K n : ℕ) : ℝ :=
  max (nonlinearExampleRadius n)
    ((Real.sqrt ((K * n : ℕ) : ℝ))⁻¹ * Real.log ((K * n : ℕ) : ℝ))

/-- The sequence `δ_N = max(τ_N, N^{-1/2+1/4} log N)`. -/
noncomputable def rPrimeDelta (K n : ℕ) : ℝ :=
  max (rPrimeRadius K n)
    (((K * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt ((K * n : ℕ) : ℝ) * Real.log ((K * n : ℕ) : ℝ))

/-- The value `c_N = (1 − τ_N²)^{1/2}` of the nuisance estimate, so that `c_N² + τ_N² = 1`. -/
noncomputable def rPrimeNuisance (K n : ℕ) : ℝ := Real.sqrt (1 - rPrimeRadius K n ^ 2)

/-- The nuisance realization set `T_N = {0, c_N}`. -/
noncomputable def rPrimeNuisanceSet (K n : ℕ) : Set ℝ := {0, rPrimeNuisance K n}

lemma rPrimeRadius_pos (K n : ℕ) : 0 < rPrimeRadius K n :=
  lt_max_of_lt_left (nonlinearExampleRadius_pos n)

lemma rPrimeRadius_le_one (K n : ℕ) : rPrimeRadius K n ≤ 1 :=
  max_le (nonlinearExampleRadius_le_one n)
    ((inv_sqrt_mul_log_le (Nat.cast_nonneg _)).trans (by norm_num))

lemma nonlinearExampleRadius_le_rPrimeRadius (K n : ℕ) :
    nonlinearExampleRadius n ≤ rPrimeRadius K n := le_max_left _ _

lemma tendsto_rPrimeRadius {K : ℕ} (hK : 0 < K) :
    Tendsto (rPrimeRadius K) atTop (𝓝 0) := by
  have hmax := tendsto_nonlinearExampleRadius.max (tendsto_rpow_quarter_div_sqrt_mul_log hK)
  rw [max_self] at hmax
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax
    (Eventually.of_forall fun n => (rPrimeRadius_pos K n).le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine max_le_max le_rfl ?_
  have hx : (1 : ℝ) ≤ ((K * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hK hn
  set x : ℝ := ((K * n : ℕ) : ℝ)
  have h0 : 0 ≤ (Real.sqrt x)⁻¹ * Real.log x :=
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.log_nonneg hx)
  have h1 : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have e : x ^ (1 / 4 : ℝ) / Real.sqrt x * Real.log x =
      x ^ (1 / 4 : ℝ) * ((Real.sqrt x)⁻¹ * Real.log x) := by ring
  rw [e]
  exact le_mul_of_one_le_left h0 h1

lemma tendsto_rPrimeDelta {K : ℕ} (hK : 0 < K) : Tendsto (rPrimeDelta K) atTop (𝓝 0) := by
  have h := (tendsto_rPrimeRadius hK).max (tendsto_rpow_quarter_div_sqrt_mul_log hK)
  rwa [max_self] at h

lemma rPrimeNuisance_nonneg (K n : ℕ) : 0 ≤ rPrimeNuisance K n := Real.sqrt_nonneg _

lemma rPrimeNuisance_le_one (K n : ℕ) : rPrimeNuisance K n ≤ 1 := by
  exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (rPrimeRadius K n)] :
    1 - rPrimeRadius K n ^ 2 ≤ 1)).trans_eq Real.sqrt_one

lemma rPrimeNuisance_sq_add (K n : ℕ) : rPrimeNuisance K n ^ 2 + rPrimeRadius K n ^ 2 = 1 := by
  have h0 := (rPrimeRadius_pos K n).le
  have h1 := rPrimeRadius_le_one K n
  rw [rPrimeNuisance, Real.sq_sqrt (by nlinarith)]
  ring

lemma eventually_half_le_rPrimeNuisance {K : ℕ} (hK : 0 < K) :
    ∀ᶠ n in atTop, 1 / 2 ≤ rPrimeNuisance K n := by
  filter_upwards [(tendsto_rPrimeRadius hK).eventually (Iic_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 2))] with n hn
  have h0 := (rPrimeRadius_pos K n).le
  have hsq : (1 : ℝ) / 4 ≤ 1 - rPrimeRadius K n ^ 2 := by
    have hn' : rPrimeRadius K n ≤ 1 / 2 := hn
    nlinarith
  have := Real.sqrt_le_sqrt hsq
  rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this

lemma mem_rPrimeNuisanceSet {K n : ℕ} {z : ℝ} (hz : z ∈ rPrimeNuisanceSet K n) :
    0 ≤ z ∧ z ≤ 1 := by
  rcases hz with rfl | hz
  · norm_num
  · rw [Set.mem_singleton_iff.1 hz]
    exact ⟨rPrimeNuisance_nonneg K n, rPrimeNuisance_le_one K n⟩

end Sequences

/-! ### The score `ψ(w; θ, η) = (1 + η) w − θ` -/

section Score

/-- The score `ψ(w; θ, η) = (1 + η) w − θ` (`d = 1`, scalar data and nuisance). -/
def rPrimeScore (θ : Fin 1 → ℝ) (z w : ℝ) : Fin 1 → ℝ := fun j => (1 + z) * w - θ j

/-- `E ψ(W; θ, η) = −θ` under the two-point law, for every `η`. -/
lemma popMoment_rPrimeScore (θ : Fin 1 → ℝ) (z : ℝ) :
    popMoment signLaw rPrimeScore θ z = -θ := by
  funext i
  simp only [popMoment, rPrimeScore, Pi.neg_apply, integral_signLaw]
  ring

/-- `E ‖ψ(W; θ, η) − ψ(W; 0, 0)‖² = η² + θ²` under the two-point law. -/
lemma integral_sum_sq_rPrimeScore_sub (θ : Fin 1 → ℝ) (z : ℝ) :
    ∫ w, ∑ j, (rPrimeScore θ z w j - rPrimeScore 0 0 w j) ^ 2 ∂signLaw = z ^ 2 + θ 0 ^ 2 := by
  simp only [rPrimeScore, integral_signLaw, Fin.sum_univ_one, Pi.zero_apply]
  ring

lemma integral_rPrimeScore_sq (j : Fin 1) : ∫ w, rPrimeScore 0 0 w j ^ 2 ∂signLaw = 1 := by
  simp only [rPrimeScore, integral_signLaw, Pi.zero_apply]
  norm_num

lemma nonlinearScoreCov_rPrimeScore (n : ℕ) :
    nonlinearScoreCov (fun _ => signLaw) rPrimeScore (fun _ => 0) (fun _ => 0) n = 1 := by
  funext i l
  rw [Subsingleton.elim i 0, Subsingleton.elim l 0]
  simp only [nonlinearScoreCov, rPrimeScore, integral_signLaw, Pi.zero_apply, Matrix.one_apply]
  norm_num

/-- `E_n ψ(W; θ, η) = (1 + η) E_n W − θ` for `n ≥ 1`. -/
lemma empMoment_rPrimeScore {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (θ : Fin 1 → ℝ) (z : ℝ) :
    empMoment rPrimeScore y θ z = fun i => (1 + z) * ((n : ℝ)⁻¹ * ∑ j, y j) - θ i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  funext i
  simp only [empMoment, rPrimeScore, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

/-- Clamping to `[−b, b]` is a nearest point: `|a − clamp a| ≤ |a − x|` for `|x| ≤ b`. -/
lemma abs_sub_max_neg_min_le {a x b : ℝ} (hx : |x| ≤ b) : |a - max (-b) (min b a)| ≤ |a - x| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rcases le_total a b with ha | ha
  · rw [min_eq_right ha]
    rcases le_total (-b) a with ha' | ha'
    · rw [max_eq_right ha', sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left ha', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_left ha, max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith

/-- The clamped estimate `clamp_{[−6, 6]}((1 + η) E_n W)` minimizes `‖E_n ψ(W; θ, η)‖` over
`Θ = [−6, 6]` exactly. -/
lemma norm_empMoment_rPrimeScore_clamp_le {n : ℕ} (y : Fin n → ℝ) (z : ℝ) (θ : Fin 1 → ℝ)
    (hθ : θ ∈ Metric.closedBall (0 : Fin 1 → ℝ) 6) :
    ‖empMoment rPrimeScore y (fun _ => max (-6) (min 6 ((1 + z) * ((n : ℝ)⁻¹ * ∑ i, y i)))) z‖ ≤
      ‖empMoment rPrimeScore y θ z‖ + 0 := by
  rw [add_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ θ' : Fin 1 → ℝ, empMoment rPrimeScore y θ' z = 0 := fun θ' => by
      funext i
      simp [empMoment]
    rw [h0, h0]
  rw [empMoment_rPrimeScore hn, empMoment_rPrimeScore hn]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun r => ?_
  rw [Real.norm_eq_abs]
  have hr := norm_le_pi_norm θ r
  rw [Real.norm_eq_abs] at hr
  refine (abs_sub_max_neg_min_le (hr.trans (mem_closedBall_zero_iff.1 hθ))).trans ?_
  have := norm_le_pi_norm (fun i => (1 + z) * ((n : ℝ)⁻¹ * ∑ j, y j) - θ i) r
  rwa [Real.norm_eq_abs] at this

lemma norm_clamp_six_le (a : ℝ) : ‖(fun _ => max (-6) (min 6 a) : Fin 1 → ℝ)‖ ≤ 6 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun _ => by
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- **Assumption 3.4(b) for the score class** `{w ↦ (1 + η) w − θ : |θ| ≤ 6}`, `η ∈ Tₙ ⊆ [0, 1]`,
in the form `ScoreClassConditions`: envelope `2|w| + 6`, VC-type constants `(6, 1)`
(`isVCType_of_lipschitz_param`), `σ = 7`, `q = 4`, `m_q = 8⁴ = 4096` (so `‖F‖_{P,4} = 8`). -/
theorem scoreClassConditions_rPrimeScore {T : ℕ → Set ℝ}
    (hT : ∀ n, ∀ z ∈ T n, 0 ≤ z ∧ z ≤ 1) :
    ScoreClassConditions (fun _ => signLaw) (fun _ => rPrimeScore)
      (fun _ => Metric.closedBall (0 : Fin 1 → ℝ) 6) T (fun _ _ w => 2 * |w| + 6) 6 1 4 4096
      (fun _ => (eLpNorm (fun w : ℝ => 2 * |w| + 6) 2 signLaw).toReal) (fun _ => 7) where
  measurable_score n θ j := by
    show Measurable fun p : ℝ × ℝ => (1 + p.1) * p.2 - θ j
    fun_prop
  separable n := scoreSeparable_of_continuousOn fun _ _ _ =>
    (continuous_pi fun j => continuous_const.sub (continuous_apply j)).continuousOn
  measurable_envelope n z := by fun_prop
  memLp_envelope n z _ := (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_signLaw _)
  envelope n z hz θ hθ w j := by
    obtain ⟨hz0, hz1⟩ := hT n z hz
    have h0 := norm_le_pi_norm θ j
    rw [Real.norm_eq_abs] at h0
    have h1 := h0.trans (mem_closedBall_zero_iff.1 hθ)
    have h2 : |(1 + z) * w| ≤ 2 * |w| := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg w]
    calc |rPrimeScore θ z w j| = |(1 + z) * w - θ j| := rfl
      _ ≤ |(1 + z) * w| + |θ j| := abs_sub _ _
      _ ≤ 2 * |w| + 6 := by linarith
  A_nonneg := by norm_num
  v_nonneg := by norm_num
  vcType n z _ := by
    have h := isVCType_of_lipschitz_param (𝒳 := ℝ)
      (Θ := Metric.closedBall (0 : Fin 1 → ℝ) 6) (θ₀ := 0) (R := 6)
      (fun θ hθ => mem_closedBall_iff_norm.1 hθ) (f := fun θ w => (1 + z) * w - θ 0)
      (fun _ _ => by fun_prop) (F := fun _ => 1) measurable_const (fun θ _ θ' _ w => by
        have hi := norm_le_pi_norm (θ - θ') 0
        rw [Real.norm_eq_abs, Pi.sub_apply] at hi
        have e : (1 + z) * w - θ 0 - ((1 + z) * w - θ' 0) = -(θ 0 - θ' 0) := by ring
        rw [e, abs_neg, mul_one]
        exact hi)
      (G := fun w => 2 * |w| + 6) (by fun_prop)
      (fun w => by
        rw [abs_one, mul_one, abs_of_nonneg (by positivity)]
        linarith [abs_nonneg w])
    rw [Nat.cast_one] at h
    refine h.mono ?_
    rintro _ ⟨θ, hθ, j, rfl⟩
    refine ⟨θ, hθ, ?_⟩
    funext w
    rw [Subsingleton.elim j 0]
    rfl
  σ_pos n := by norm_num
  norm_envelope_le n z _ := le_rfl
  variance_le n z hz θ hθ j := by
    obtain ⟨hz0, hz1⟩ := hT n z hz
    have h0 := norm_le_pi_norm θ j
    rw [Real.norm_eq_abs] at h0
    have h1 := abs_le.1 (h0.trans (mem_closedBall_zero_iff.1 hθ))
    simp only [rPrimeScore, integral_signLaw]
    nlinarith [h1.1, h1.2]
  one_le_q := by norm_num
  integrable_envelope_rpow n z _ := integrable_signLaw _
  mq_pos := by norm_num
  moment_envelope n z _ := by
    have h8 : (8 : ℝ) ^ (4 : ℝ) = 4096 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    simp only [integral_signLaw]
    norm_num [h8]

end Score

/-! ### The level of the score class -/

/-- The level of the score class with a general `σ ≥ 0`: `4 b₁ₙ/√n ≤ n^{-1/4}` eventually, where
`b₁ₙ` is the deviation level of the maximal inequality with `t = s⁴`, `γ = s⁻⁴`, `q = 4`
(`s = n^{1/32}`). -/
lemma eventually_four_mul_vcMaximalDevBound_div_le_nonlinearExampleRadius_of_nonneg
    (A v a : ℝ) {σ mq : ℝ} (hσ : 0 ≤ σ) (hmq : 0 ≤ mq) :
    ∀ᶠ n : ℕ in atTop, 4 * (vcMaximalDevBound A v a σ mq 4 n (nonlinearExampleScale n ^ 4)
      (nonlinearExampleScale n ^ 4)⁻¹ / Real.sqrt n) ≤ nonlinearExampleRadius n := by
  set L := vcMaximalFactor A v (a / σ)
  set M := mq ^ (1 / 4 : ℝ)
  have hL : 1 ≤ L := one_le_vcMaximalFactor _ _ _
  have hM : 0 ≤ M := Real.rpow_nonneg hmq _
  set K := 8 * L * σ + 2 * (64 * L ^ 2 + 2) * M + (8 / 3 + 5) * M
  have hK : 0 ≤ K := by positivity
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hev := (tendsto_pow_atTop (n := 6) (by norm_num)).comp tendsto_nonlinearExampleScale
  filter_upwards [hev.eventually_ge_atTop (4 * K + 8 * σ), eventually_ge_atTop 1] with n hn6 hn1
  set s := nonlinearExampleScale n
  have hs1 : 1 ≤ s := one_le_nonlinearExampleScale n
  have hs0 : 0 < s := nonlinearExampleScale_pos n
  have hu0 : 0 ≤ s⁻¹ := inv_nonneg.2 hs0.le
  have hu1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hB := vcMaximalDevBound_scale_eq A v a σ hmq hs0 (nonlinearExampleScale_pow n hn1).symm
  rw [sqrt_natCast_eq_nonlinearExampleScale_pow hn1, hB]
  simp only [Function.comp_apply] at hn6
  have h8 : s⁻¹ ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
  have h3 : s⁻¹ ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
  have h11 : s⁻¹ ^ 11 ≤ 1 := pow_le_one₀ hu0 hu1
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
  have hBle : 8 * L * σ + 2 * (64 * L ^ 2 + 2) * M * s⁻¹ ^ 8 + Real.sqrt 2 * σ * s ^ 2 +
      ((8 / 3) * s⁻¹ ^ 3 + 5 * s⁻¹ ^ 11) * M ≤ K + 2 * σ * s ^ 2 := by
    have e1 : 2 * (64 * L ^ 2 + 2) * M * s⁻¹ ^ 8 ≤ 2 * (64 * L ^ 2 + 2) * M :=
      mul_le_of_le_one_right (by positivity) h8
    have e2 : ((8 / 3) * s⁻¹ ^ 3 + 5 * s⁻¹ ^ 11) * M ≤ (8 / 3 + 5) * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM
    have e3 : Real.sqrt 2 * σ * s ^ 2 ≤ 2 * σ * s ^ 2 := by
      have : 0 ≤ σ * s ^ 2 := by positivity
      nlinarith
    simp only [K]
    linarith
  have hmain : 4 * (K + 2 * σ * s ^ 2) ≤ s ^ 8 := by
    have : 4 * K + 8 * σ * s ^ 2 ≤ (4 * K + 8 * σ) * s ^ 2 := by nlinarith
    have e : s ^ 8 = s ^ 6 * s ^ 2 := by ring
    nlinarith
  have hτs : nonlinearExampleRadius n * s ^ 16 = s ^ 8 := by
    show s⁻¹ ^ 8 * s ^ 16 = s ^ 8
    rw [inv_pow, inv_mul_eq_div, div_eq_iff (by positivity)]
    ring
  rw [mul_div_assoc', div_le_iff₀ (by positivity), hτs]
  linarith

/-! ### The assumptions of Theorem 3.3 in the paper's form -/

section PaperConditions

/-- **The example satisfies the assumptions of Theorem 3.3 as printed, with `r′_N = 1`**
(pp. C28–C29; `N = K n`, `n` the fold size, `q = 4`, `c₀ = 1`, `c₁ = 8`):

1. `τ_N > 0`, `N^{-1/2} log N ≤ τ_N ≤ δ_N`, `δ_N ≥ N^{-1/2+1/q} log N`, `τ_N → 0`, `δ_N → 0`;
2. Assumption 3.3(a): `Θ = [−6, 6]` contains the ball of radius `c₁ N^{-1/2} log N` around
   `θ₀ = 0`;
3. Assumption 3.3(b)–(d) and the rates `r_N`, `λ_N`, `λ′_N`: `E ψ(W; θ, η) = −θ` for all
   `θ`, `η`, so the map `(θ, η) ↦ E ψ(W; θ, η)` is affine, `J₀ = −1`, the identification
   relation holds, and all derivatives in `η` vanish (`r_N = λ_N = λ′_N = 0`);
4. Assumption 3.4(c), `r′_N`: `E ‖ψ(W; θ, η) − ψ(W; θ₀, η₀)‖² ≤ 1` for `η ∈ T_N`,
   `‖θ − θ₀‖ ≤ τ_N`, with equality at `η = c_N`, `θ = τ_N`, so `r′_N = 1` exactly, and
   `r′_N log^{1/2}(1/r′_N) = 0 ≤ δ_N`;
5. Assumption 3.4(d): `E ψ(W; θ₀, η₀)² = 1 ≥ c₀`.

Assumption 3.4(a) holds since `η̂₀ = c_N ∈ T_N` always, and Assumption 3.4(b) is
`scoreClassConditions_rPrimeScore` (`‖F‖_{P,4} = 8 = c₁`). -/
theorem nonlinearScoreAssumptions_rPrimeScore {K : ℕ} (hK : 0 < K) :
    (∀ n, 0 < rPrimeRadius K n) ∧ (∀ n, rPrimeRadius K n ≤ rPrimeDelta K n) ∧
    (∀ n, (Real.sqrt ((K * n : ℕ) : ℝ))⁻¹ * Real.log ((K * n : ℕ) : ℝ) ≤ rPrimeRadius K n) ∧
    (∀ n, ((K * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt ((K * n : ℕ) : ℝ) *
      Real.log ((K * n : ℕ) : ℝ) ≤ rPrimeDelta K n) ∧
    Tendsto (rPrimeRadius K) atTop (𝓝 0) ∧ Tendsto (rPrimeDelta K) atTop (𝓝 0) ∧
    (∀ n, Metric.closedBall (0 : Fin 1 → ℝ)
      (8 * ((Real.sqrt ((K * n : ℕ) : ℝ))⁻¹ * Real.log ((K * n : ℕ) : ℝ))) ⊆
        Metric.closedBall 0 6) ∧
    (∀ θ z, popMoment signLaw rPrimeScore θ z = -θ) ∧
    (∀ n, ∀ z ∈ rPrimeNuisanceSet K n, ∀ θ : Fin 1 → ℝ, ‖θ - 0‖ ≤ rPrimeRadius K n →
      ∫ w, ∑ j, (rPrimeScore θ z w j - rPrimeScore 0 0 w j) ^ 2 ∂signLaw ≤ 1 ^ 2) ∧
    (∀ n, ∃ z ∈ rPrimeNuisanceSet K n, ∃ θ : Fin 1 → ℝ, ‖θ - 0‖ ≤ rPrimeRadius K n ∧
      ∫ w, ∑ j, (rPrimeScore θ z w j - rPrimeScore 0 0 w j) ^ 2 ∂signLaw = 1 ^ 2) ∧
    (∀ n, (1 : ℝ) * Real.sqrt (Real.log 1⁻¹) ≤ rPrimeDelta K n) ∧
    ∫ w, rPrimeScore 0 0 w 0 ^ 2 ∂signLaw = 1 := by
  refine ⟨rPrimeRadius_pos K, fun n => le_max_left _ _, fun n => le_max_right _ _,
    fun n => le_max_right _ _, tendsto_rPrimeRadius hK, tendsto_rPrimeDelta hK, fun n => ?_,
    popMoment_rPrimeScore, fun n z hz θ hθ => ?_, fun n => ?_, fun n => ?_,
    integral_rPrimeScore_sq 0⟩
  · refine Metric.closedBall_subset_closedBall ?_
    linarith [inv_sqrt_mul_log_le (Nat.cast_nonneg (α := ℝ) (K * n))]
  · rw [integral_sum_sq_rPrimeScore_sub, one_pow, ← rPrimeNuisance_sq_add K n]
    rw [sub_zero] at hθ
    have hθ0 : |θ 0| ≤ rPrimeRadius K n := by
      have := norm_le_pi_norm θ 0
      rw [Real.norm_eq_abs] at this
      exact this.trans hθ
    have hz2 : z ^ 2 ≤ rPrimeNuisance K n ^ 2 := by
      rcases hz with rfl | hz
      · rw [sq (0 : ℝ), mul_zero]
        exact sq_nonneg _
      · rw [Set.mem_singleton_iff.1 hz]
    have : θ 0 ^ 2 ≤ rPrimeRadius K n ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hθ0 2
    linarith
  · refine ⟨rPrimeNuisance K n, Set.mem_insert_of_mem _ rfl, fun _ => rPrimeRadius K n, ?_, ?_⟩
    · rw [sub_zero, pi_norm_const, Real.norm_eq_abs, abs_of_pos (rPrimeRadius_pos K n)]
    · rw [integral_sum_sq_rPrimeScore_sub, rPrimeNuisance_sq_add, one_pow]
  · rw [inv_one, Real.log_one, Real.sqrt_zero, mul_zero]
    exact (rPrimeRadius_pos K n).le.trans (le_max_left _ _)

end PaperConditions

/-! ### Failure of the conclusion -/

section Failure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The fold estimate `θ̌ₖ = clamp_{[−6, 6]}((1 + cₙ) E_{n,k} W)` with nuisance estimate `cₙ`. -/
noncomputable def rPrimeFoldEst (c : ℕ → ℝ) (Y : ℕ × ℕ × ℕ → Ω → ℝ) (K n : ℕ) (ω : Ω)
    (k : Fin K) : Fin 1 → ℝ :=
  fun _ => max (-6) (min 6 ((1 + c n) * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω)))

/-- **The remainder of Theorem 3.3 is not `o_P(1)` in the example.** For i.i.d. observations
with the two-point law, the score `ψ(w; θ, η) = (1 + η) w − θ`, `θ₀ = 0`, `η₀ = 0`, `J₀ = −1`,
`σ = 1`, and nuisance estimates `cₙ ∈ [0, 1]` with `cₙ ≥ 1/2` eventually, the DML1 remainder
`√N σ⁻¹ (θ̃ − θ₀) − N^{-1/2} ∑ⱼ ψ̄(Wⱼ)`, `ψ̄ = −σ⁻¹ J₀⁻¹ ψ(·; θ₀, η₀)`, equals
`cₙ √N E_N W` almost surely, so it is not `O_P(ρₙ)` for any `ρₙ ≥ 0` with `ρₙ → 0`: otherwise
`√N E_N W → 0` in probability, contradicting `√N E_N W ⇝ N(0, 1)`. -/
theorem not_isBigOInProbability_rPrime_remainder {Y : ℕ × ℕ × ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLaw)
    {K : ℕ} (hK : 0 < K) {c : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n) (hc1 : ∀ n, c n ≤ 1)
    (hc : ∀ᶠ n in atTop, 1 / 2 ≤ c n) {ρ : ℕ → ℝ} (hρ0 : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hρ : Tendsto ρ atTop (𝓝 0)) :
    ¬ IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ
        ((K : ℝ)⁻¹ • ∑ k, rPrimeFoldEst c Y K n ω k - 0)) 0 -
        (Real.sqrt (K * n))⁻¹ * ∑ j : Fin K × Fin n,
          ((-((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * (-1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)) *ᵥ
            rPrimeScore 0 0 (Y (n, j.1, j.2) ω)) 0) ρ := by
  intro hO
  have hR := hO.tendstoInMeasure hρ0 hρ
  set m : ℕ → Ω → ℝ := fun n ω => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ *
    ∑ i : Fin n, Y (n, k, i) ω with hmdef
  have hX := tendstoInDistribution_sqrt_mul_mean_signLaw hY hind hlaw hK
  have hmeas : ∀ n, Measurable (m n) := fun n =>
    measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin K)) fun k _ =>
      measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ => hY (n, k, i)))
  have hgood := ae_forall_eq_one_or_eq_neg_one hY hlaw
  set G : Set Ω := {ω | ∀ i, Y i ω = 1 ∨ Y i ω = -1} with hG
  have hGc : μ Gᶜ = 0 := ae_iff.1 hgood
  have hJinv : (-1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = -1 :=
    Matrix.inv_eq_left_inv (by simp)
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hXm : TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt (K * n) * m n ω) atTop 0 := by
    have hA : Tendsto (fun _ : ℕ => μ Gᶜ) atTop (𝓝 0) := by
      simp only [hGc]; exact tendsto_const_nhds
    refine tendstoInMeasure_zero_of_abs_le_on (A := fun _ => G) hA
      (tendstoInMeasure_zero_const_mul hR (c := fun _ => 2) (C := 2) fun _ => by norm_num) ?_
    filter_upwards [hc, eventually_ge_atTop 1] with n hcn hn ω hω
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hy : ∀ (k : Fin K) (i : Fin n), |Y (n, k, i) ω| ≤ 1 := fun k i => by
      rcases hω (n, k, i) with h | h <;> simp [h]
    have hmean : ∀ k : Fin K, |(1 + c n) * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω)| ≤ 2 :=
      fun k => by
        have hs : |∑ i : Fin n, Y (n, k, i) ω| ≤ n := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hy k i
        have h1 : |(n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω| ≤ 1 := by
          rw [abs_mul, abs_inv, abs_of_pos hn', inv_mul_le_iff₀ hn', mul_one]
          exact hs
        rw [abs_mul, abs_of_nonneg (by linarith [hc0 n])]
        have := hc1 n
        nlinarith [abs_nonneg ((n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω)]
    have hclamp : ∀ k : Fin K, rPrimeFoldEst c Y K n ω k =
        fun _ => (1 + c n) * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω) := fun k => by
      funext r
      obtain ⟨h1, h2⟩ := abs_le.1 (hmean k)
      simp only [rPrimeFoldEst]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have hsq : Real.sqrt (K * n) * Real.sqrt (K * n) = K * n :=
      Real.mul_self_sqrt (by positivity)
    have hinv : (Real.sqrt (K * n))⁻¹ = Real.sqrt (K * n) * ((K : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
      have h1 : Real.sqrt (K * n) * (Real.sqrt (K * n) * ((K : ℝ)⁻¹ * (n : ℝ)⁻¹)) = 1 := by
        rw [← mul_assoc, hsq]; field_simp
      exact (eq_inv_of_mul_eq_one_right h1).symm
    have heq : Real.sqrt (K * n) * ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ
        ((K : ℝ)⁻¹ • ∑ k, rPrimeFoldEst c Y K n ω k - 0)) 0 -
        (Real.sqrt (K * n))⁻¹ * ∑ j : Fin K × Fin n,
          ((-((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * (-1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)) *ᵥ
            rPrimeScore 0 0 (Y (n, j.1, j.2) ω)) 0 = c n * (Real.sqrt (K * n) * m n ω) := by
      simp only [hclamp, inv_one, hJinv, neg_neg, Matrix.one_mulVec, sub_zero,
        Pi.smul_apply, Finset.sum_apply, smul_eq_mul, rPrimeScore, Pi.zero_apply, add_zero,
        one_mul, Fintype.sum_prod_type, hmdef, hinv]
      simp only [← Finset.mul_sum]
      ring
    show |Real.sqrt (K * n) * m n ω| ≤ |2 * _|
    rw [heq, abs_mul 2, abs_mul (c n), abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (hc0 n)]
    nlinarith [abs_nonneg (Real.sqrt (K * n) * m n ω)]
  have hXd := hXm.tendstoInDistribution (fun n =>
    (measurable_const.mul (hmeas n)).aemeasurable)
  have huniq := tendstoInDistribution_unique _ hX hXd
  have h1 : (gaussianReal 0 1).map id {0} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [Measure.map_id]
    exact measure_singleton 0
  have h2 : μ.map (0 : Ω → ℝ) {0} = 1 := by
    rw [show (0 : Ω → ℝ) = fun _ => (0 : ℝ) from rfl, Measure.map_const, measure_univ,
      one_smul, Measure.dirac_apply_of_mem (Set.mem_singleton 0)]
  rw [huniq, h2] at h1
  exact one_ne_zero h1

end Failure

/-! ### The library form of Theorem 3.3 is false without `r′ₙ → 0` -/

section WithoutLimit

/-- The statement of `isBigOInProbability_dml1_nonlinear_dmlNonlinearRate` (Theorem 3.3, DML1,
with the paper's rate `ρ_N`) with the hypothesis `r′ₙ → 0` removed and every other hypothesis
kept, for types in `Type`. `not_dml1NonlinearRateWithoutRPrimeLimit` shows it is false. -/
def DML1NonlinearRateWithoutRPrimeLimit : Prop :=
  ∀ {d : ℕ} {Ω 𝒲 𝒵 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
    {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵},
    0 < K → CrossFitSample μ K X P Z →
    ∀ (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
      {Θ : ℕ → Set (Fin d → ℝ)} {T : ℕ → Set 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ}
      {c₀ c₁ q : ℝ} {ε r ι τ lam lam' R : ℕ → ℝ} {θc : ℕ → Ω → Fin K → Fin d → ℝ},
    0 < c₀ → (∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) → (∀ n i l, |J n i l| ≤ c₁) →
    (∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0) →
    (∀ n θ, ‖θ - θ₀ n‖ ≤ R n → θ ∈ Θ n) →
    (∀ n, ∀ θ ∈ Θ n, min ‖J n *ᵥ (θ - θ₀ n)‖ c₀ ≤ 2 * ‖popMoment (P n) ψ θ (η₀ n)‖) →
    (∀ n, ∀ θ ∈ Θ n, ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - popMoment (P n) ψ θ (η₀ n)‖ ≤ r n) →
    (∀ n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n → ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - J n *ᵥ (θ - θ₀ n)‖ ≤ lam n + lam' n) →
    (∀ n ω k, θc n ω k ∈ Θ n) →
    (∀ n ω k, ∀ θ ∈ Θ n,
      ‖empMoment ψ (foldSample (fun j => X n j ω) k) (θc n ω k) (Z n k ω)‖ ≤
        ‖empMoment ψ (foldSample (fun j => X n j ω) k) θ (Z n k ω)‖ + ε n) →
    (∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) →
    Tendsto (fun n : ℕ => Real.sqrt n * min (τ n) (R n)) atTop atTop →
    (∀ᶠ n in atTop, 2 * (ε n + 2 * r n + 2 * ι n) ≤ c₀ * τ n) →
    (∀ᶠ n in atTop, τ n < 1) →
    (∀ n, MeasurableSet (T n)) → (∀ n, η₀ n ∈ T n) → (∀ n, θ₀ n ∈ Θ n) →
    ∀ {F₁ : ℕ → 𝒵 → 𝒲 → ℝ} {A₁ v₁ q₁ m₁ : ℝ} {a₁ σ₁ : ℕ → ℝ},
    ScoreClassConditions P (fun _ => ψ) Θ T F₁ A₁ v₁ q₁ m₁ a₁ σ₁ →
    ∀ {F₂ : ℕ → 𝒵 → 𝒲 → ℝ} {A₂ v₂ q₂ m₂ : ℝ} {a₂ σ₂ : ℕ → ℝ},
    ScoreClassConditions P (fun n θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (fun n => Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) T F₂ A₂ v₂ q₂ m₂ a₂ σ₂ →
    ∀ {C : ℝ}, (∀ n j, ∫ w, ψ (θ₀ n) (η₀ n) w j ^ 2 ∂(P n) ≤ C) →
    ∀ {t γ : ℕ → ℝ}, (∀ n, 0 ≤ t n) → Tendsto t atTop atTop → (∀ n, 0 < γ n) →
    Tendsto γ atTop (𝓝 0) →
    (∀ᶠ n in atTop,
      vcMaximalDevBound A₁ v₁ (a₁ n) (σ₁ n) m₁ q₁ n (t n) (γ n) ≤ Real.sqrt n * ι n) →
    ∀ {r' : ℕ → ℝ}, (∀ n, 0 ≤ r' n) →
    (∀ᶠ n in atTop, σ₂ n = max (r' n) (Real.sqrt n)⁻¹) → ∀ {abar : ℝ}, (∀ n, a₂ n ≤ abar) →
    (∀ n, 0 ≤ lam n + lam' n) → (∀ n, 0 ≤ ε n) →
    2 < q → (∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n)) →
    (∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q) →
    (∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v)) →
    ∀ {σ : ℕ → Matrix (Fin d) (Fin d) ℝ},
    (∀ n, σ n * (σ n)ᵀ = (J n)⁻¹ * nonlinearScoreCov P ψ θ₀ η₀ n * ((J n)⁻¹)ᵀ) →
    ∀ i : Fin d,
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((σ n)⁻¹ *ᵥ ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n)) i -
        (Real.sqrt (K * n))⁻¹ * ∑ j, ((-((σ n)⁻¹ * (J n)⁻¹)) *ᵥ
          ψ (θ₀ n) (η₀ n) (X n j ω)) i)
      (fun n => dmlNonlinearRate q₂ (K * n) (r' n) (lam n + lam' n + ε n))

lemma dmlNonlinearRate_four_one_zero (N : ℕ) :
    dmlNonlinearRate 4 N 1 (0 + 0 + 0) =
      (N : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt N * Real.log N := by
  simp only [dmlNonlinearRate, inv_one, Real.log_one, Real.sqrt_zero, mul_zero, add_zero]

/-- **Theorem 3.3 (DML1, rate `ρ_N`) fails without `r′ₙ → 0`.** The statement
`DML1NonlinearRateWithoutRPrimeLimit` (all hypotheses of
`isBigOInProbability_dml1_nonlinear_dmlNonlinearRate` except `r′ₙ → 0`) is false. Instance:
`K = 2` folds of i.i.d. two-point observations, `ψ(w; θ, η) = (1 + η) w − θ`, `θ₀ = 0`,
`η₀ = 0`, `Tₙ = {0, cₙ}`, `η̂_{0,k} = cₙ = (1 − τₙ²)^{1/2}`, `Θ = [−6, 6]`, `J = −1`, `σ = 1`,
`c₀ = 1`, `c₁ = 8`, `q = 4`, `r = λ = λ′ = ε = 0`, `τₙ = rPrimeRadius 2 n`, `r′ₙ = 1`,
`σ₂ₙ = max(1, n^{-1/2})`, and the levels of `DoubleML.Example`. The rate is
`ρ_N = N^{-1/4} log N → 0`, but the remainder equals `cₙ √N E_N W` almost surely and is not
`O_P(ρ_N)` (`not_isBigOInProbability_rPrime_remainder`). -/
theorem not_dml1NonlinearRateWithoutRPrimeLimit : ¬ DML1NonlinearRateWithoutRPrimeLimit := by
  intro h
  unfold DML1NonlinearRateWithoutRPrimeLimit at h
  obtain ⟨Ω, mΩ, μ, Y, hY, hlaw, hind, hμ⟩ := exists_iid_signLaw
  have hlaw' : ∀ i, μ.map (Y i) = signLaw := fun i => (hlaw i).map_eq
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = 2 := ⟨2, rfl⟩
  have hK : 0 < K := by rw [hKdef]; norm_num
  have hS0 := crossFitSample_of_iid hY hind hlaw' K
  have hS : CrossFitSample μ K (fun n (j : Fin K × Fin n) => Y (n, j.1, j.2))
      (fun _ => signLaw) (fun n _ _ => rPrimeNuisance K n) :=
    { measurable_sample := hS0.measurable_sample
      iIndepFun_sample := hS0.iIndepFun_sample
      map_sample := hS0.map_sample
      measurable_nuisance := fun _ _ => measurable_const
      indepFun_nuisance := fun n _ => indepFun_const_left _ _ }
  set a₁ : ℝ := (eLpNorm (fun w : ℝ => 2 * |w| + 6) 2 signLaw).toReal with ha₁
  obtain ⟨-, -, -, -, -, -, -, -, hvar, -, -, -⟩ := nonlinearScoreAssumptions_rPrimeScore hK
  have hC₁ := scoreClassConditions_rPrimeScore (T := rPrimeNuisanceSet K)
    fun n z hz => mem_rPrimeNuisanceSet hz
  have hC₂ := hC₁.diffClass_of_rate (by norm_num) (by norm_num) (fun _ _ w => by positivity)
    (θ₀ := fun _ => 0) (η₀ := fun _ => 0) (fun n => Set.mem_insert _ _)
    (fun n => Metric.mem_closedBall_self (by norm_num)) (τ := rPrimeRadius K)
    (r' := fun _ => 1) (σ₂ := fun n => max 1 (Real.sqrt n)⁻¹)
    (fun n => scoreSeparable_of_continuousOn fun _ _ _ =>
      (continuous_pi fun j => continuous_const.sub (continuous_apply j)).continuousOn)
    (fun _ => zero_le_one) (fun n z hz θ _ hθ => hvar n z hz θ hθ)
    (fun n => lt_max_of_lt_left one_pos) (fun n => le_max_left _ _)
  have hcov := nonlinearScoreCov_rPrimeScore
  have h8 : (8 : ℝ) ^ (4 : ℝ) = 4096 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hO := h hK hS rPrimeScore (θ₀ := fun _ => 0) (η₀ := fun _ => 0)
    (Θ := fun _ => Metric.closedBall 0 6) (T := rPrimeNuisanceSet K) (J := fun _ => -1)
    (c₀ := 1) (c₁ := 8) (q := 4) (ε := fun _ => 0) (r := fun _ => 0)
    (ι := fun n => vcMaximalDevBound 6 1 a₁ 7 4096 4 n (nonlinearExampleScale n ^ 4)
      (nonlinearExampleScale n ^ 4)⁻¹ / Real.sqrt n)
    (τ := rPrimeRadius K) (lam := fun _ => 0) (lam' := fun _ => 0) (R := fun _ => 1)
    (θc := rPrimeFoldEst (rPrimeNuisance K) Y K)
    one_pos (fun _ v => one_mul_norm_le_norm_neg_one_mulVec v)
    (fun n i l => by
      rw [Subsingleton.elim i 0, Subsingleton.elim l 0]
      norm_num)
    (fun _ => by
      show popMoment signLaw rPrimeScore 0 0 = 0
      rw [popMoment_rPrimeScore, neg_zero])
    (fun _ θ hθ => mem_closedBall_iff_norm.2 (by linarith [show ‖θ - 0‖ ≤ 1 from hθ]))
    (fun _ θ _ => by
      show min ‖(-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (θ - 0)‖ 1 ≤
        2 * ‖popMoment signLaw rPrimeScore θ 0‖
      rw [popMoment_rPrimeScore, neg_mulVec, one_mulVec, sub_zero, norm_neg]
      exact (min_le_left _ _).trans (by linarith [norm_nonneg θ]))
    (fun _ θ _ z _ => by
      show ‖popMoment signLaw rPrimeScore θ z - popMoment signLaw rPrimeScore θ 0‖ ≤ 0
      rw [popMoment_rPrimeScore, popMoment_rPrimeScore, sub_self, norm_zero])
    (fun _ θ _ _ z _ => by
      show ‖popMoment signLaw rPrimeScore θ z - (-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (θ - 0)‖ ≤
        0 + 0
      rw [popMoment_rPrimeScore, neg_mulVec, one_mulVec, sub_zero, sub_neg_eq_add,
        neg_add_cancel, norm_zero, add_zero])
    (fun n ω k => mem_closedBall_zero_iff.2 (norm_clamp_six_le _))
    (fun n ω k θ hθ => norm_empMoment_rPrimeScore_clamp_le
      (foldSample (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) k) (rPrimeNuisance K n) θ hθ)
    (fun k => by simp [rPrimeNuisanceSet])
    (by
      refine tendsto_atTop_mono (fun n => ?_) tendsto_sqrt_mul_min_nonlinearExampleRadius
      exact mul_le_mul_of_nonneg_left
        (min_le_min_right _ (nonlinearExampleRadius_le_rPrimeRadius K n)) (Real.sqrt_nonneg _))
    ((eventually_four_mul_vcMaximalDevBound_div_le_nonlinearExampleRadius_of_nonneg 6 1 a₁
      (σ := 7) (by norm_num) (by norm_num : (0 : ℝ) ≤ 4096)).mono fun n hn => by
        have := nonlinearExampleRadius_le_rPrimeRadius K n
        linarith)
    ((tendsto_rPrimeRadius hK).eventually (gt_mem_nhds one_pos))
    (fun n => (measurableSet_singleton _).insert 0) (fun n => Set.mem_insert _ _)
    (fun n => Metric.mem_closedBall_self (by norm_num)) hC₁ hC₂ (C := 1)
    (fun n j => (integral_rPrimeScore_sq j).le)
    (t := fun n => nonlinearExampleScale n ^ 4) (γ := fun n => (nonlinearExampleScale n ^ 4)⁻¹)
    (fun n => pow_nonneg (nonlinearExampleScale_pos n).le 4)
    tendsto_nonlinearExampleScale_pow_four
    (fun n => inv_pos.2 (pow_pos (nonlinearExampleScale_pos n) 4))
    (tendsto_inv_atTop_zero.comp tendsto_nonlinearExampleScale_pow_four)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      rw [mul_div_cancel₀ _ hs.ne'])
    (r' := fun _ => 1) (fun _ => zero_le_one) (Eventually.of_forall fun n => rfl)
    (abar := 2 * a₁) (fun n => le_rfl) (fun n => by norm_num) (fun n => le_rfl) (by norm_num)
    (fun n i => integrable_signLaw _)
    (fun n i => by
      show ∫ w, |rPrimeScore 0 0 w i| ^ (4 : ℝ) ∂signLaw ≤ 8 ^ (4 : ℝ)
      simp only [rPrimeScore, integral_signLaw, Pi.zero_apply]
      norm_num [h8])
    (fun n v => by rw [hcov, one_mulVec, one_mul]) (σ := fun _ => 1)
    (fun n => by
      rw [hcov, Matrix.inv_eq_left_inv (B := -1) (by simp)]
      simp) 0
  have hρ : Tendsto (fun n : ℕ => dmlNonlinearRate 4 (K * n) 1 (0 + 0 + 0)) atTop (𝓝 0) := by
    simp only [dmlNonlinearRate_four_one_zero]
    exact tendsto_rpow_quarter_div_sqrt_mul_log hK
  have hρ0 : ∀ᶠ n : ℕ in atTop, 0 ≤ dmlNonlinearRate 4 (K * n) 1 (0 + 0 + 0) :=
    Eventually.of_forall fun n => by
      rw [dmlNonlinearRate_four_one_zero]
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.sqrt_nonneg _)) (Real.log_natCast_nonneg _)
  exact not_isBigOInProbability_rPrime_remainder hY hind hlaw' hK
    (c := rPrimeNuisance K) (rPrimeNuisance_nonneg K) (rPrimeNuisance_le_one K)
    (eventually_half_le_rPrimeNuisance hK) hρ0 hρ hO

end WithoutLimit

end EmpiricalProcess.DoubleML
