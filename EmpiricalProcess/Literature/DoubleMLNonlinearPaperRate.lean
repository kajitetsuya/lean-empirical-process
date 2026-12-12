/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLNonlinearDML2
import EmpiricalProcess.Literature.DoubleMLDifferenceClass

/-!
# Double/debiased machine learning with a non-linear score: the rate `ρ_N` of Theorem 3.3

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Theorem 3.3 (p. C29) states that the DML1 and DML2 estimators for a non-linear score satisfy
`√N σ⁻¹ (θ̃ − θ₀) = N^{-1/2} ∑ᵢ ψ̄(Wᵢ) + O_P(ρ_N)` with
`ρ_N = N^{-1/2+1/q} log N + r′_N log^{1/2}(1/r′_N) + N^{1/2} λ_N + N^{1/2} λ′_N`.
The statements `isBigOInProbability_dml2_nonlinear` and `isBigOInProbability_dml1_nonlinear`
(`EmpiricalProcess.Literature.DoubleMLNonlinearDML2`) give the remainder
`O_P(Δₙ + √n (λₙ + λ′ₙ + εₙ))`, where `Δₙ` bounds the deviation level `vcMaximalDevBound` of
the maximal inequality (Lemma 6.2) for the difference class at parameters `tₙ → ∞`, `γₙ → 0`;
that level carries the factors `√tₙ` and `tₙ γₙ^{-1/q}`. This file removes them and proves the
paper's rate.

## The argument

With `σ₂ₙ = max(r′ₙ, n^{-1/2})`, `tₙ = max(0, min(sₙ, log n))` and `γₙ = (1 + tₙ)⁻¹`, the
deviation level is at most `C sₙ (n^{-1/2+1/q} log n + r′ₙ log^{1/2}(1/r′ₙ))` for a constant
`C` (`vcMaximalDevBound_slowDevLevel_le`): the entropy factor is
`L ≲ √(log(1/σ₂ₙ)) ≤ √(log n)`, the term `σ₂ₙ √(log(1/σ₂ₙ))` is `r′ₙ log^{1/2}(1/r′ₙ)` when
`σ₂ₙ = r′ₙ` and at most `n^{-1/2+1/q} log n` otherwise, `√(2tₙ) ≤ 2sₙ` and
`tₙ γₙ^{-1/q} ≤ (1 + tₙ)² ≤ 4 sₙ log n`. Hence the remainder is `O_P(sₙ ρ_N)` for every
`sₙ → ∞`, which gives `O_P(ρ_N)` (`IsBigOInProbability.of_forall_tendsto_atTop_mul`, from the
characterization `X = O_P(ρ)` iff `Pr(|Xₙ| ≥ ℓₙ ρₙ) → 0` for every `ℓₙ → ∞`). The bound on
`I₂` keeps its own deviation parameters (`..._of_maximal_twoLevel`).

## Main statements

* `IsBigOInProbability.of_forall_tendsto_atTop_mul`: `O_P(sₙ ρₙ)` for every `sₙ → ∞` implies
  `O_P(ρₙ)`.
* `vcMaximalDevBound_slowDevLevel_le`, `eventually_vcMaximalDevBound_slowDevLevel_le`: the
  deviation level of Lemma 6.2 for the difference class is of the order of the paper's
  `N^{-1/2+1/q} log N + r′_N log^{1/2}(1/r′_N)` up to the factor `sₙ`.
* `dmlNonlinearRate`: the rate `ρ_N`, with the optimization error.
* `isBigOInProbability_dml2_nonlinear_dmlNonlinearRate`,
  `isBigOInProbability_dml1_nonlinear_dmlNonlinearRate`: **Theorem 3.3 with the remainder
  `O_P(ρ_N)`**, DML2 and DML1, `ρ_N = dmlNonlinearRate q (K n) r′ₙ (λₙ + λ′ₙ + εₙ)`.
* `ScoreClassConditions.diffClass_of_rate`: the conditions on the difference class
  `{ψⱼ(·; θ, z) − ψⱼ(·; θ₀, η₀) : ‖θ − θ₀‖ ≤ τₙ}` derived from those on the score class
  (Assumption 3.4(b)), the definition of `r′_N` (Assumption 3.4(c)) and the separability of the
  localized score class (`ScoreSeparable.sub_const`), for any `σ₂ₙ ≥ r′ₙ`; this discharges the
  variance and separability hypotheses of `ScoreClassConditions.diffClass`.
* Non-vacuity: `EmpiricalProcess.Literature.DoubleMLNonlinearPaperRateExample`
  (`isBigOInProbability_dml2_nonlinear_dmlNonlinearRate_example`,
  `isBigOInProbability_dml1_nonlinear_dmlNonlinearRate_example`,
  `scoreClassConditions_diffClass_of_rate_signLawPi`).

## Deviations from the paper

* **Optimization error.** `ρ_N` here contains `√N ε_N`. The paper's `ρ_N` omits it, but under
  `ε_N = o(δ_N N^{-1/2})` the term `√N ε_N` need not be `O(ρ_N)` (the finding recorded for
  (A.28) in `EmpiricalProcess.Literature.DoubleMLNonlinear`); it vanishes for exact solutions.
* **`r′_N → 0`.** `x log^{1/2}(1/x) → 0` also as `x ↑ 1` (it is undefined for `x > 1`), so
  `r′_N log^{1/2}(1/r′_N) ≤ δ_N → 0` (Assumption 3.4(c)) alone allows `r′_N → 1`; then the
  bound of Lemma 6.2 for the difference class is at least of order one, so (A.37) uses
  `r′_N → 0`. The linear-score Assumption 3.2(c) (p. C25) imposes `r′_N ≤ δ_N` directly, which
  makes the intended `r′_N → 0` concrete. The formal statements assume `r′ₙ → 0` and take
  `σ₂ₙ = max(r′ₙ, n^{-1/2})` for the difference class. The hypothesis cannot be dropped:
  Theorem 3.3 as printed is false, and so is the DML1 statement below without `r′ₙ → 0`
  (`EmpiricalProcess.Literature.DoubleMLNonlinearRPrime`:
  `rPrime_paperConditions`, `not_dml1NonlinearRateWithoutRPrimeLimit`; score
  `ψ(w; θ, η) = (1 + η) w − θ`, `T_N = {0, c_N}`, `η̂ ≡ c_N = (1 − τ_N²)^{1/2}`,
  `r_N = λ_N = λ′_N = 0`, `r′_N = 1`, remainder `c_N √N E_N W`, not `o_P(1)`).
* **Moment exponent.** The exponent `q` in `N^{-1/2+1/q}` is that of the envelope of the
  difference class (`q₂`); under `ScoreClassConditions.diffClass_of_rate` it equals the `q` of
  Assumption 3.4(b).
* **Envelope norms.** The `L₂` norms `a₂ₙ` of the envelopes of the difference class are bounded
  by a constant `ā` (under Assumption 3.4(b), `‖F_{1,η}‖_{P,q} ≤ c₁` with `q > 2` gives
  `ā = 2c₁`).
* **Fold size.** The proof works with the fold size `n = N/K`; the rate is stated in `N = K n`
  as in the paper (the fold-size form is at most `√K` times the full-sample form,
  `fold_rate_le_sqrt_mul_dmlNonlinearRate`).
* The remaining hypotheses and their forms are those of `isBigOInProbability_dml2_nonlinear`
  and `isBigOInProbability_dml1_nonlinear` (sup norms, `c₀/√d` for the singular-value bounds,
  explicit levels `ιₙ` for the bound on `I₂`).

## Variance estimation for non-linear scores

Theorem 3.3 allows `σ²` to be replaced by "a consistent estimator `σ̂²`" but does not define
one for non-linear scores: the estimator of Theorem 3.2 (p. C27) uses
`Ĵ₀ = K⁻¹ ∑ₖ E_{n,k}[ψᵃ(W; η̂₀,ₖ)]`, which exists only for scores linear in `θ`. No concrete
`σ̂²` or `Ĵ₀` for non-linear scores is formalized; the variance part is stated for any
consistent `σ̂²` in `EmpiricalProcess.Literature.DoubleMLNonlinearVariance`.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal
open CCKUnboundedEnvelope

/-! ### Rates that hold up to an arbitrarily slowly diverging factor -/

section SlowFactor

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Removing an arbitrarily slowly diverging factor from a rate**: if `ρₙ > 0` eventually and
`Xₙ = O_P(sₙ ρₙ)` for every sequence `sₙ → ∞`, then `Xₙ = O_P(ρₙ)`. This is the converse half of
the characterization `X = O_P(ρ)` iff `Pr(|Xₙ| ≥ ℓₙ ρₙ) → 0` for every `ℓₙ → ∞`
(`isBigOInProbability_iff_forall_tendsto`), applied with `sₙ = √ℓₙ`. -/
theorem IsBigOInProbability.of_forall_tendsto_atTop_mul [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    {ρ : ℕ → ℝ} (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (h : ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
      IsBigOInProbability μ X (fun n => s n * ρ n)) :
    IsBigOInProbability μ X ρ := by
  set ρ' : ℕ → ℝ := fun n => if 0 < ρ n then ρ n else 1 with hρ'
  have hρ'pos : ∀ n, 0 < ρ' n := fun n => by
    simp only [hρ']
    split_ifs with h
    exacts [h, one_pos]
  have heq : ∀ᶠ n in atTop, ρ' n = ρ n := hρ.mono fun n hn => by simp [hρ', hn]
  refine IsBigOInProbability.congr_rate ?_ heq
  rw [isBigOInProbability_iff_forall_tendsto hρ'pos]
  intro ℓ hℓ
  set s : ℕ → ℝ := fun n => Real.sqrt (max (ℓ n) 1) with hs_def
  have hs : Tendsto s atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun n => le_max_left _ _) hℓ)
  have hspos : ∀ n, 0 < s n := fun n =>
    Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  have h1 := (isBigOInProbability_iff_forall_tendsto
    (fun n => mul_pos (hspos n) (hρ'pos n))).1
    ((h s hs).congr_rate (heq.mono fun n hn => by rw [hn])) s hs
  refine h1.congr' ?_
  filter_upwards [hℓ.eventually_ge_atTop 1] with n hn
  have e : s n * (s n * ρ' n) = ℓ n * ρ' n := by
    rw [← mul_assoc, hs_def, Real.mul_self_sqrt (by positivity), max_eq_left hn]
  simp only [e]

end SlowFactor

/-! ### The deviation level of the maximal inequality with slowly growing parameters -/

section DevBound

/-- The slowly growing deviation parameter `t = max(0, min(s, log n))` used to remove the
factors `√t` and `t γ^{-1/q}` from the deviation level of the maximal inequality; the
companion probability level is `γ = (1 + t)⁻¹`. -/
noncomputable def slowDevLevel (s : ℝ) (n : ℕ) : ℝ := max 0 (min s (Real.log n))

lemma slowDevLevel_nonneg (s : ℝ) (n : ℕ) : 0 ≤ slowDevLevel s n := le_max_left _ _

lemma tendsto_slowDevLevel {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => slowDevLevel (s n) n) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hs.eventually_ge_atTop b, hlog.eventually_ge_atTop b] with n h1 h2
  exact (le_min h1 h2).trans (le_max_right _ _)

lemma tendsto_inv_one_add_slowDevLevel {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => (1 + slowDevLevel (s n) n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ (tendsto_slowDevLevel hs))

/-- `1 ≤ log n` for `n ≥ 3`. -/
lemma one_le_log_natCast_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)

/-- The scale `σ = max(r′, n^{-1/2}) ≤ e^{-1}` of the difference class: with `g = log(1/σ)`,
`1 ≤ g ≤ log n` and `σ √g ≤ n^{1/q}/√n · log n + r′ log^{1/2}(1/r′)`. -/
lemma max_inv_sqrt_scale_bounds {n : ℕ} (hn : 3 ≤ n) {q r' : ℝ} (hq : 1 ≤ q) (hr' : 0 ≤ r')
    (hσe : max r' (Real.sqrt n)⁻¹ ≤ Real.exp (-1)) :
    1 ≤ Real.log (max r' (Real.sqrt n)⁻¹)⁻¹ ∧
      Real.log (max r' (Real.sqrt n)⁻¹)⁻¹ ≤ Real.log n ∧
      max r' (Real.sqrt n)⁻¹ * Real.sqrt (Real.log (max r' (Real.sqrt n)⁻¹)⁻¹) ≤
        (n : ℝ) ^ (1 / q) / Real.sqrt n * Real.log n + r' * Real.sqrt (Real.log r'⁻¹) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hlogn := one_le_log_natCast_of_three_le hn
  have hσlow : (Real.sqrt n)⁻¹ ≤ max r' (Real.sqrt n)⁻¹ := le_max_right _ _
  have hσpos : 0 < max r' (Real.sqrt n)⁻¹ := lt_of_lt_of_le (inv_pos.2 hsqrt) hσlow
  have hnq : 1 ≤ (n : ℝ) ^ (1 / q) := Real.one_le_rpow hn1 (by positivity)
  have he0 : 0 ≤ (n : ℝ) ^ (1 / q) / Real.sqrt n * Real.log n := by positivity
  have hr'term : 0 ≤ r' * Real.sqrt (Real.log r'⁻¹) := mul_nonneg hr' (Real.sqrt_nonneg _)
  have hg1 : 1 ≤ Real.log (max r' (Real.sqrt n)⁻¹)⁻¹ := by
    have : Real.log (max r' (Real.sqrt n)⁻¹) ≤ -1 := by
      rw [← Real.log_exp (-1)]; exact Real.log_le_log hσpos hσe
    rw [Real.log_inv]; linarith
  have hglog : Real.log (max r' (Real.sqrt n)⁻¹)⁻¹ ≤ Real.log n := by
    have h1 : (max r' (Real.sqrt n)⁻¹)⁻¹ ≤ Real.sqrt n := by
      rw [inv_le_comm₀ hσpos hsqrt]; exact hσlow
    have h2 := Real.log_le_log (inv_pos.2 hσpos) h1
    rw [Real.log_sqrt (by linarith)] at h2
    have := Real.log_nonneg hn1
    linarith
  refine ⟨hg1, hglog, ?_⟩
  rcases max_choice r' (Real.sqrt n)⁻¹ with h | h
  · rw [h]; linarith
  · rw [h]
    have h1 : Real.sqrt (Real.log ((Real.sqrt n)⁻¹)⁻¹) ≤ Real.log n := by
      rw [← h, Real.sqrt_le_left (by linarith)]
      nlinarith
    have h2 : (Real.sqrt n)⁻¹ ≤ (n : ℝ) ^ (1 / q) / Real.sqrt n := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hnq hsqrt.le
    have := mul_le_mul h2 h1 (Real.sqrt_nonneg _) (by positivity)
    linarith

/-- The factor `L = vcMaximalFactor A v (a/σ)` of the maximal inequality is at most
`c_L √(log(1/σ))` when `a ≤ ā`, `0 < σ ≤ e^{-1}`, `v ≥ 0`, with
`c_L = 1 + 2K(√(log(1 + A^v)) + 2√v) + 2K √v √(log(ā ∨ 1) + 1)`. -/
lemma vcMaximalFactor_le_mul_sqrt_log {A v abar a σ : ℝ} (hv : 0 ≤ v) (ha : a ≤ abar)
    (hσpos : 0 < σ) (hσe : σ ≤ Real.exp (-1)) :
    vcMaximalFactor A v (a / σ) ≤
      (1 + 2 * rademacherConst * (Real.sqrt (Real.log (1 + A ^ v)) + 2 * Real.sqrt v) +
        2 * rademacherConst * Real.sqrt v * Real.sqrt (Real.log (max abar 1) + 1)) *
        Real.sqrt (Real.log σ⁻¹) := by
  have hK0n : 0 ≤ (rademacherConst : ℝ) := NNReal.coe_nonneg _
  have hg1 : 1 ≤ Real.log σ⁻¹ := by
    have : Real.log σ ≤ -1 := by
      rw [← Real.log_exp (-1)]; exact Real.log_le_log hσpos hσe
    rw [Real.log_inv]; linarith
  have hsg1 : 1 ≤ Real.sqrt (Real.log σ⁻¹) := Real.one_le_sqrt.2 hg1
  have hM1 : 1 ≤ max abar 1 := le_max_right _ _
  have hσinv1 : 1 ≤ σ⁻¹ := by
    rw [one_le_inv₀ hσpos]
    exact hσe.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hℓ : Real.log (max (a / σ) 1) ≤
      (Real.log (max abar 1) + 1) * Real.log σ⁻¹ := by
    have hle : max (a / σ) 1 ≤ max abar 1 * σ⁻¹ := by
      refine max_le ?_ (one_le_mul_of_one_le_of_one_le hM1 hσinv1)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (ha.trans (le_max_left _ _)) (inv_pos.2 hσpos).le
    have h1 := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) hle
    rw [Real.log_mul (by positivity) (inv_pos.2 hσpos).ne'] at h1
    have h2 : Real.log (max abar 1) ≤ Real.log (max abar 1) * Real.log σ⁻¹ :=
      le_mul_of_one_le_right (Real.log_nonneg hM1) hg1
    have h3 : (Real.log (max abar 1) + 1) * Real.log σ⁻¹ =
        Real.log (max abar 1) * Real.log σ⁻¹ + Real.log σ⁻¹ := by ring
    rw [h3]
    linarith
  have hsq : Real.sqrt (v * Real.log (max (a / σ) 1)) ≤
      Real.sqrt v * Real.sqrt (Real.log (max abar 1) + 1) * Real.sqrt (Real.log σ⁻¹) := by
    rw [← Real.sqrt_mul hv,
      ← Real.sqrt_mul (mul_nonneg hv (by have := Real.log_nonneg hM1; linarith))]
    exact Real.sqrt_le_sqrt (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hℓ hv)
  set b := 1 + 2 * (rademacherConst : ℝ) *
    (Real.sqrt (Real.log (1 + A ^ v)) + 2 * Real.sqrt v) with hb
  have hbase : 0 ≤ b := by positivity
  have hL' : vcMaximalFactor A v (a / σ) =
      b + 2 * rademacherConst * Real.sqrt (v * Real.log (max (a / σ) 1)) := by
    rw [vcMaximalFactor, hb]; ring
  rw [hL']
  have e1 : b ≤ b * Real.sqrt (Real.log σ⁻¹) := le_mul_of_one_le_right hbase hsg1
  have e2 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 * rademacherConst by positivity)
  have e3 : (b + 2 * (rademacherConst : ℝ) * Real.sqrt v *
      Real.sqrt (Real.log (max abar 1) + 1)) * Real.sqrt (Real.log σ⁻¹) =
      b * Real.sqrt (Real.log σ⁻¹) + 2 * rademacherConst *
        (Real.sqrt v * Real.sqrt (Real.log (max abar 1) + 1) *
          Real.sqrt (Real.log σ⁻¹)) := by ring
  rw [e3]
  linarith

/-- The moment level of the maximal inequality at probability level `γ = (1 + t)⁻¹`:
`(n m_q (1 + t))^{1/q}/√n ≤ m_q^{1/q} (n^{1/q}/√n) (1 + t)` for `q ≥ 1`, `t ≥ 0`. -/
lemma momentLevel_inv_one_add_div_le {n : ℕ} {mq q t : ℝ} (hmq : 0 ≤ mq) (hq : 1 ≤ q)
    (ht : 0 ≤ t) :
    momentLevel n mq (1 + t)⁻¹ q / Real.sqrt n ≤
      mq ^ (1 / q) * ((n : ℝ) ^ (1 / q) / Real.sqrt n) * (1 + t) := by
  rw [momentLevel, div_inv_eq_mul, Real.mul_rpow (by positivity) (by linarith),
    Real.mul_rpow (by positivity) hmq]
  have h1 : (1 + t) ^ (1 / q) ≤ 1 + t := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 1 + t) (by linarith)
      (show 1 / q ≤ 1 by rw [div_le_one (by linarith)]; exact hq)
    rwa [Real.rpow_one] at this
  have h2 : (n : ℝ) ^ (1 / q) * mq ^ (1 / q) * (1 + t) ^ (1 / q) / Real.sqrt n =
      mq ^ (1 / q) * ((n : ℝ) ^ (1 / q) / Real.sqrt n) * (1 + t) ^ (1 / q) := by ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The constant of `vcMaximalDevBound_slowDevLevel_le`. -/
noncomputable def slowDevConst (A v abar mq q : ℝ) : ℝ :=
  8 * (1 + 2 * rademacherConst * (Real.sqrt (Real.log (1 + A ^ v)) + 2 * Real.sqrt v) +
      2 * rademacherConst * Real.sqrt v * Real.sqrt (Real.log (max abar 1) + 1)) +
    2 * (64 * (1 + 2 * rademacherConst * (Real.sqrt (Real.log (1 + A ^ v)) + 2 * Real.sqrt v) +
      2 * rademacherConst * Real.sqrt v * Real.sqrt (Real.log (max abar 1) + 1)) ^ 2 + 2) *
      mq ^ (1 / q) + 2 + 20 * mq ^ (1 / q)

/-- The assembly step of `vcMaximalDevBound_slowDevLevel_le`, in terms of the bounds on its
ingredients. -/
private lemma slow_assembly {L cL σ g R e logn mm s t Mγ : ℝ} (hcL : 1 ≤ cL) (hσ : 0 < σ)
    (hg1 : 1 ≤ g) (hglog : g ≤ logn) (hσR : σ * Real.sqrt g ≤ R) (heR : e * logn ≤ R)
    (he : 0 ≤ e) (hmm : 0 ≤ mm) (hs : 1 ≤ s) (ht0 : 0 ≤ t) (hts : t ≤ s)
    (htlog : t ≤ logn) (hL1 : 1 ≤ L) (hL : L ≤ cL * Real.sqrt g)
    (hMγ : Mγ ≤ mm * e * (1 + t)) (hMγ0 : 0 ≤ Mγ) :
    2 * (4 * L * σ + (64 * L ^ 2 + 2) * (mm * e)) + σ * Real.sqrt (2 * t) +
        ((8 / 3) * t + 5 * (1 + t)⁻¹) * Mγ ≤
      (8 * cL + 2 * (64 * cL ^ 2 + 2) * mm + 2 + 20 * mm) * s * R := by
  have hsg1 : 1 ≤ Real.sqrt g := Real.one_le_sqrt.2 hg1
  have hR0 : 0 ≤ R := le_trans (by positivity) hσR
  have hσleR : σ ≤ R := le_trans (le_mul_of_one_le_right hσ.le hsg1) hσR
  have hγ1 : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hL2 : L ^ 2 ≤ cL ^ 2 * logn := by
    have h1 : L ^ 2 ≤ (cL * Real.sqrt g) ^ 2 := pow_le_pow_left₀ (by linarith) hL 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hglog (by positivity))
  have hsqt : Real.sqrt (2 * t) ≤ 2 * s := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have T1 : L * σ ≤ cL * R :=
    calc L * σ ≤ cL * Real.sqrt g * σ := mul_le_mul_of_nonneg_right hL hσ.le
      _ = cL * (σ * Real.sqrt g) := by ring
      _ ≤ cL * R := mul_le_mul_of_nonneg_left hσR (by linarith)
  have T2 : (64 * L ^ 2 + 2) * (mm * e) ≤ (64 * cL ^ 2 + 2) * mm * R := by
    have h1 : 64 * L ^ 2 + 2 ≤ (64 * cL ^ 2 + 2) * logn := by nlinarith
    calc (64 * L ^ 2 + 2) * (mm * e) ≤ (64 * cL ^ 2 + 2) * logn * (mm * e) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (64 * cL ^ 2 + 2) * mm * (e * logn) := by ring
      _ ≤ (64 * cL ^ 2 + 2) * mm * R := mul_le_mul_of_nonneg_left heR (by positivity)
  have T3 : σ * Real.sqrt (2 * t) ≤ 2 * s * R :=
    calc σ * Real.sqrt (2 * t) ≤ R * (2 * s) :=
          mul_le_mul hσleR hsqt (Real.sqrt_nonneg _) hR0
      _ = 2 * s * R := by ring
  have T4 : ((8 / 3) * t + 5 * (1 + t)⁻¹) * Mγ ≤ 20 * mm * s * R := by
    have h1 : (8 / 3) * t + 5 * (1 + t)⁻¹ ≤ 5 * (1 + t) := by linarith
    have h2 : (1 + t) * (1 + t) ≤ 4 * s * logn := by nlinarith
    calc ((8 / 3) * t + 5 * (1 + t)⁻¹) * Mγ
        ≤ 5 * (1 + t) * (mm * e * (1 + t)) := mul_le_mul h1 hMγ hMγ0 (by linarith)
      _ = 5 * mm * e * ((1 + t) * (1 + t)) := by ring
      _ ≤ 5 * mm * e * (4 * s * logn) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 20 * mm * s * (e * logn) := by ring
      _ ≤ 20 * mm * s * R := mul_le_mul_of_nonneg_left heR (by positivity)
  have k1 : cL * R ≤ cL * s * R := by
    have := mul_le_mul_of_nonneg_left hs (show 0 ≤ cL * R by positivity)
    linarith
  have k2 : (64 * cL ^ 2 + 2) * mm * R ≤ (64 * cL ^ 2 + 2) * mm * s * R := by
    have := mul_le_mul_of_nonneg_left hs (show 0 ≤ (64 * cL ^ 2 + 2) * mm * R by positivity)
    linarith
  have e1 : (8 * cL + 2 * (64 * cL ^ 2 + 2) * mm + 2 + 20 * mm) * s * R =
      8 * (cL * s * R) + 2 * ((64 * cL ^ 2 + 2) * mm * s * R) + 2 * s * R +
        20 * mm * s * R := by ring
  rw [e1]
  linarith

/-- **The deviation level of the maximal inequality is of the paper's order up to a slowly
diverging factor.** For `n ≥ 3`, `s ≥ 1`, `a ≤ ā`, `σ = max(r′, n^{-1/2}) ≤ e^{-1}` (`r′ ≥ 0`),
`t = max(0, min(s, log n))` and `γ = (1 + t)⁻¹`,
`vcMaximalDevBound A v a σ m_q q n t γ ≤ C s (n^{1/q}/√n · log n + r′ log^{1/2}(1/r′))`,
with `C = slowDevConst A v ā m_q q` depending only on `A, v, ā, m_q, q` (`v, m_q ≥ 0`,
`q ≥ 1`). The bracket is the term `N^{-1/2+1/q} log N + r′_N log^{1/2}(1/r′_N)` of the rate
`ρ_N` of Theorem 3.3 (p. C29). -/
theorem vcMaximalDevBound_slowDevLevel_le {A v abar mq q : ℝ} (hv : 0 ≤ v) (hmq : 0 ≤ mq)
    (hq : 1 ≤ q) {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (hs : 1 ≤ s) {a r' : ℝ} (ha : a ≤ abar)
    (hr' : 0 ≤ r') (hσe : max r' (Real.sqrt n)⁻¹ ≤ Real.exp (-1)) :
    vcMaximalDevBound A v a (max r' (Real.sqrt n)⁻¹) mq q n (slowDevLevel s n)
        (1 + slowDevLevel s n)⁻¹ ≤
      slowDevConst A v abar mq q * s *
        ((n : ℝ) ^ (1 / q) / Real.sqrt n * Real.log n + r' * Real.sqrt (Real.log r'⁻¹)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hσpos : 0 < max r' (Real.sqrt n)⁻¹ :=
    lt_of_lt_of_le (inv_pos.2 hsqrt) (le_max_right _ _)
  obtain ⟨hg1, hglog, hσR⟩ := max_inv_sqrt_scale_bounds hn hq hr' hσe
  have hL := vcMaximalFactor_le_mul_sqrt_log (A := A) hv ha hσpos hσe
  have hM1 : momentLevel n mq 1 q / Real.sqrt n =
      mq ^ (1 / q) * ((n : ℝ) ^ (1 / q) / Real.sqrt n) := by
    rw [momentLevel, div_one, Real.mul_rpow (by positivity) hmq]
    ring
  have hMγ := momentLevel_inv_one_add_div_le (n := n) hmq hq (slowDevLevel_nonneg s n)
  have hMγ0 : 0 ≤ momentLevel n mq (1 + slowDevLevel s n)⁻¹ q / Real.sqrt n := by
    have := slowDevLevel_nonneg s n
    unfold momentLevel; positivity
  have hcL1 : 1 ≤ 1 + 2 * (rademacherConst : ℝ) *
      (Real.sqrt (Real.log (1 + A ^ v)) + 2 * Real.sqrt v) +
      2 * rademacherConst * Real.sqrt v * Real.sqrt (Real.log (max abar 1) + 1) := by
    have : (0 : ℝ) ≤ rademacherConst := NNReal.coe_nonneg _
    have : 0 ≤ 2 * (rademacherConst : ℝ) *
        (Real.sqrt (Real.log (1 + A ^ v)) + 2 * Real.sqrt v) := by positivity
    have : 0 ≤ 2 * (rademacherConst : ℝ) * Real.sqrt v *
        Real.sqrt (Real.log (max abar 1) + 1) := by positivity
    linarith
  rw [vcMaximalDevBound, vcMaximalMeanBound, hM1, slowDevConst]
  exact slow_assembly hcL1 hσpos hg1 hglog hσR
    (le_add_of_nonneg_right (mul_nonneg hr' (Real.sqrt_nonneg _))) (by positivity)
    (Real.rpow_nonneg hmq _) hs (slowDevLevel_nonneg s n)
    (max_le (by linarith) (min_le_left _ _))
    (max_le (by linarith [one_le_log_natCast_of_three_le hn])
      (min_le_right _ _)) (one_le_vcMaximalFactor _ _ _) hL hMγ hMγ0

/-- **Eventual form of `vcMaximalDevBound_slowDevLevel_le`**: for `sₙ → ∞`, `aₙ ≤ ā`,
`r′ₙ ≥ 0` with `r′ₙ → 0`, eventually the deviation level with `σₙ = max(r′ₙ, n^{-1/2})`,
`tₙ = max(0, min(sₙ, log n))` and `γₙ = (1 + tₙ)⁻¹` is at most
`C sₙ (n^{1/q}/√n · log n + r′ₙ log^{1/2}(1/r′ₙ))`, `C = slowDevConst A v ā m_q q`. -/
theorem eventually_vcMaximalDevBound_slowDevLevel_le {A v abar mq q : ℝ} (hv : 0 ≤ v)
    (hmq : 0 ≤ mq) (hq : 1 ≤ q) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {a r' : ℕ → ℝ}
    (ha : ∀ n, a n ≤ abar) (hr'0 : ∀ n, 0 ≤ r' n) (hr' : Tendsto r' atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, vcMaximalDevBound A v (a n) (max (r' n) (Real.sqrt n)⁻¹) mq q n
        (slowDevLevel (s n) n) (1 + slowDevLevel (s n) n)⁻¹ ≤
      slowDevConst A v abar mq q * s n *
        ((n : ℝ) ^ (1 / q) / Real.sqrt n * Real.log n +
          r' n * Real.sqrt (Real.log (r' n)⁻¹)) := by
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3, hs.eventually_ge_atTop 1,
    hr'.eventually (Iic_mem_nhds (Real.exp_pos (-1))),
    hinv.eventually (Iic_mem_nhds (Real.exp_pos (-1)))] with n hn hsn hr'n hinvn
  exact vcMaximalDevBound_slowDevLevel_le hv hmq hq hn hsn (ha n) (hr'0 n) (max_le hr'n hinvn)

end DevBound

/-! ### The rate `ρ_N` of Theorem 3.3 -/

section PaperRate

/-- **The rate `ρ_N` of Theorem 3.3** (p. C29), with the optimization error:
`N^{-1/2+1/q} log N + r′ log^{1/2}(1/r′) + N^{1/2} l`, where `N^{-1/2+1/q}` is written
`N^{1/q}/√N`. In Theorem 3.3, `l = λ_N + λ′_N + ε_N`; the paper's `ρ_N` has `l = λ_N + λ′_N`
(it omits the optimization error `ε_N` of the estimating equation). -/
noncomputable def dmlNonlinearRate (q : ℝ) (N : ℕ) (r' l : ℝ) : ℝ :=
  (N : ℝ) ^ (1 / q) / Real.sqrt N * Real.log N + r' * Real.sqrt (Real.log r'⁻¹) +
    Real.sqrt N * l

lemma dmlNonlinearRate_pos (q : ℝ) {N : ℕ} (hN : 2 ≤ N) {r' l : ℝ} (hr' : 0 ≤ r')
    (hl : 0 ≤ l) : 0 < dmlNonlinearRate q N r' l := by
  unfold dmlNonlinearRate
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have h1 : 0 < Real.log N := Real.log_pos hN'
  have h2 : 0 < (N : ℝ) ^ (1 / q) := Real.rpow_pos_of_pos (by linarith) _
  have h3 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
  have : 0 ≤ r' * Real.sqrt (Real.log r'⁻¹) := by positivity
  have : 0 ≤ Real.sqrt N * l := by positivity
  have : 0 < (N : ℝ) ^ (1 / q) / Real.sqrt N * Real.log N := by positivity
  linarith

/-- The rate in the fold size `n` is at most `√K` times the rate in the full sample size
`N = K n`. -/
lemma fold_rate_le_sqrt_mul_dmlNonlinearRate {K : ℕ} (hK : 0 < K) (n : ℕ) {q r' l : ℝ}
    (hq : 0 ≤ q) (hr' : 0 ≤ r') (hl : 0 ≤ l) :
    (n : ℝ) ^ (1 / q) / Real.sqrt n * Real.log n + r' * Real.sqrt (Real.log r'⁻¹) +
        Real.sqrt n * l ≤
      Real.sqrt K * dmlNonlinearRate q (K * n) r' l := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hsK : 1 ≤ Real.sqrt K := Real.one_le_sqrt.2 hK1
  have hr'term : 0 ≤ r' * Real.sqrt (Real.log r'⁻¹) := by positivity
  unfold dmlNonlinearRate
  push_cast
  rw [Real.sqrt_mul (by positivity)]
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp only [Nat.cast_zero, Real.sqrt_zero, div_zero, zero_mul, mul_zero, zero_add,
      Real.log_zero]
    nlinarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hsK0 : 0 < Real.sqrt K := by linarith
  have h1 : (n : ℝ) ^ (1 / q) ≤ ((K : ℝ) * n) ^ (1 / q) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
  have h2 : Real.log n ≤ Real.log (K * n) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have e1 : Real.sqrt K * (((K : ℝ) * n) ^ (1 / q) / (Real.sqrt K * Real.sqrt n) *
      Real.log (K * n)) = ((K : ℝ) * n) ^ (1 / q) / Real.sqrt n * Real.log (K * n) := by
    field_simp
  have t1 : (n : ℝ) ^ (1 / q) / Real.sqrt n * Real.log n ≤
      ((K : ℝ) * n) ^ (1 / q) / Real.sqrt n * Real.log (K * n) :=
    mul_le_mul (div_le_div_of_nonneg_right h1 hsn.le) h2 hlogn (by positivity)
  have t2 : r' * Real.sqrt (Real.log r'⁻¹) ≤ Real.sqrt K * (r' * Real.sqrt (Real.log r'⁻¹)) :=
    le_mul_of_one_le_left hr'term hsK
  have t3 : Real.sqrt n * l ≤ Real.sqrt K * (Real.sqrt K * Real.sqrt n * l) := by
    have : 0 ≤ Real.sqrt n * l := by positivity
    have e : Real.sqrt K * (Real.sqrt K * Real.sqrt n * l) =
        (Real.sqrt K * Real.sqrt K) * (Real.sqrt n * l) := by ring
    rw [e]
    exact le_mul_of_one_le_left this (by nlinarith)
  have e2 : Real.sqrt K * (((K : ℝ) * n) ^ (1 / q) / (Real.sqrt K * Real.sqrt n) *
      Real.log (K * n) + r' * Real.sqrt (Real.log r'⁻¹) + Real.sqrt K * Real.sqrt n * l) =
      Real.sqrt K * (((K : ℝ) * n) ^ (1 / q) / (Real.sqrt K * Real.sqrt n) *
        Real.log (K * n)) + Real.sqrt K * (r' * Real.sqrt (Real.log r'⁻¹)) +
        Real.sqrt K * (Real.sqrt K * Real.sqrt n * l) := by ring
  rw [e2, e1]
  linarith

/-- The final comparison in the proofs of the rate theorems: if `Δ ≤ C₀ s E`, `s ≥ 1`,
`E, B ≥ 0` (`B = √n l`) and `E + B ≤ √K ρ`, then
`2Δ + √n (2(λ + λ′) + ε) ≤ 2 max(C₀, 1) √K (s ρ)` for `l = λ + λ′ + ε`, `ε ≥ 0`. -/
lemma two_mul_add_le_of_slowDevBound {Δ C₀ s E sn lam ε sK ρ : ℝ} (hΔ : Δ ≤ C₀ * s * E) (hs : 1 ≤ s)
    (hE : 0 ≤ E) (hsn : 0 ≤ sn) (hlam : 0 ≤ lam) (hε : 0 ≤ ε)
    (hcmp : E + sn * (lam + ε) ≤ sK * ρ) :
    2 * Δ + sn * (2 * lam + ε) ≤ 2 * max C₀ 1 * sK * (s * ρ) := by
  have hM1 : 1 ≤ max C₀ 1 := le_max_right _ _
  have hB : 0 ≤ sn * (lam + ε) := by positivity
  have h1 : sn * (2 * lam + ε) ≤ 2 * (sn * (lam + ε)) := by nlinarith
  have h2 : C₀ * s * E ≤ max C₀ 1 * s * E :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hE
  have h3 : sn * (lam + ε) ≤ max C₀ 1 * s * (sn * (lam + ε)) :=
    le_mul_of_one_le_left hB (by nlinarith)
  have h4 : max C₀ 1 * s * (E + sn * (lam + ε)) ≤ max C₀ 1 * s * (sK * ρ) :=
    mul_le_mul_of_nonneg_left hcmp (by positivity)
  have e : 2 * max C₀ 1 * sK * (s * ρ) = 2 * (max C₀ 1 * s * (sK * ρ)) := by ring
  rw [e]
  nlinarith

end PaperRate

/-! ### Lemma 6.3 with separate deviation parameters for `I₂` and `I₅` -/

section TwoLevel

variable {d K : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ]


/-- **Lemma 6.3 for the DML2 estimator with the maximal inequality, separate deviation
parameters**: `tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal` with one
pair `(tₙ, γₙ)` for the bound on `I₂` (the score class) and another pair `(t₂ₙ, γ₂ₙ)` for the
bound on `I₅` (the difference class), so that the level `Δₙ` can be tuned without changing the
hypothesis on `ιₙ`. Non-vacuity: through
`isBigOInProbability_dml2_nonlinear_dmlNonlinearRate_example`
(`EmpiricalProcess.Literature.DoubleMLNonlinearPaperRateExample`). -/
theorem tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal_twoLevel
    (hK : 0 < K)
    {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲} {Z : ℕ → Fin K → Ω → 𝒵}
    (hS : CrossFitSample μ K X P Z) (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ)
    {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵} {Θ : ℕ → Set (Fin d → ℝ)}
    {T : ℕ → Set 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ : ℝ}
    {ε r ι τ lam lam' Δ R : ℕ → ℝ} {θh : ℕ → Ω → Fin d → ℝ}
    (hc₀ : 0 < c₀) (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0)
    (hΘ : ∀ n θ, ‖θ - θ₀ n‖ ≤ R n → θ ∈ Θ n)
    (hident : ∀ n, ∀ θ ∈ Θ n,
      min ‖J n *ᵥ (θ - θ₀ n)‖ c₀ ≤ 2 * ‖popMoment (P n) ψ θ (η₀ n)‖)
    (hI1 : ∀ n, ∀ θ ∈ Θ n, ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - popMoment (P n) ψ θ (η₀ n)‖ ≤ r n)
    (hlin : ∀ n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n → ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - J n *ᵥ (θ - θ₀ n)‖ ≤ lam n + lam' n)
    (hθh : ∀ n ω, θh n ω ∈ Θ n)
    (hopt : ∀ n ω, ∀ θ ∈ Θ n,
      ‖pooledEmpMoment ψ (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)‖ ≤
        ‖pooledEmpMoment ψ (fun j => X n j ω) (fun k => Z n k ω) θ‖ + ε n)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    (hτR : Tendsto (fun n : ℕ => Real.sqrt n * min (τ n) (R n)) atTop atTop)
    (hsmall : ∀ᶠ n in atTop, 2 * (ε n + 2 * r n + 2 * ι n) ≤ c₀ * τ n)
    (hτ1 : ∀ᶠ n in atTop, τ n < 1)
    (hTm : ∀ n, MeasurableSet (T n)) (hη₀T : ∀ n, η₀ n ∈ T n) (hθ₀Θ : ∀ n, θ₀ n ∈ Θ n)
    {F₁ : ℕ → 𝒵 → 𝒲 → ℝ} {A₁ v₁ q₁ m₁ : ℝ} {a₁ σ₁ : ℕ → ℝ}
    (hC₁ : ScoreClassConditions P (fun _ => ψ) Θ T F₁ A₁ v₁ q₁ m₁ a₁ σ₁)
    {F₂ : ℕ → 𝒵 → 𝒲 → ℝ} {A₂ v₂ q₂ m₂ : ℝ} {a₂ σ₂ : ℕ → ℝ}
    (hC₂ : ScoreClassConditions P (fun n θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (fun n => Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) T F₂ A₂ v₂ q₂ m₂ a₂ σ₂)
    {C : ℝ} (hψ0 : ∀ n j, ∫ w, ψ (θ₀ n) (η₀ n) w j ^ 2 ∂(P n) ≤ C)
    {t γ : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop) (hγ0 : ∀ n, 0 < γ n)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hι : ∀ᶠ n in atTop,
      vcMaximalDevBound A₁ v₁ (a₁ n) (σ₁ n) m₁ q₁ n (t n) (γ n) ≤ Real.sqrt n * ι n)
    {t₂ γ₂ : ℕ → ℝ} (ht₂0 : ∀ n, 0 ≤ t₂ n) (ht₂ : Tendsto t₂ atTop atTop)
    (hγ₂0 : ∀ n, 0 < γ₂ n) (hγ₂ : Tendsto γ₂ atTop (𝓝 0))
    (hΔ : ∀ᶠ n in atTop, vcMaximalDevBound A₂ v₂ (a₂ n) (σ₂ n) m₂ q₂ n (t₂ n) (γ₂ n) ≤ Δ n) :
    Tendsto (fun n => μ {ω | 2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) + ε n) <
      Real.sqrt n * ‖pooledEmpMoment ψ (fun j => X n j ω) (fun _ => η₀ n) (θ₀ n) +
        J n *ᵥ (θh n ω - θ₀ n)‖}) atTop (𝓝 0) := by
  have hmeas : ∀ n θ z j, Measurable fun w => ψ θ z w j := fun n θ z j =>
    (hC₁.measurable_score n θ j).comp (measurable_const.prodMk measurable_id)
  have hL2 : ∀ n, ∀ z ∈ T n, ∀ θ ∈ Θ n, ∀ j, MemLp (fun w => ψ θ z w j) 2 (P n) :=
    fun n z hz θ hθ j => (hC₁.memLp_envelope n z hz).of_le (hmeas n θ z j).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact (hC₁.envelope n z hz θ hθ w j).trans (le_abs_self _))
  have hint : ∀ n, ∀ z ∈ T n, ∀ θ ∈ Θ n, ∀ j, Integrable (fun w => ψ θ z w j) (P n) :=
    fun n z hz θ hθ j => (hL2 n z hz θ hθ j).integrable one_le_two
  have hSk : ∀ k n, Measurable fun ω => foldSample (fun j => X n j ω) k := fun k n =>
    measurable_foldSample (hS.measurable_sample n) k
  have hlawk : ∀ k n, μ.map (fun ω => foldSample (fun j => X n j ω) k) =
      Measure.pi fun _ => P n := fun k n =>
    map_foldSample_eq_pi (hS.measurable_sample n) (hS.iIndepFun_sample n) (hS.map_sample n) k
  refine tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt hK ψ hc₀ hJ hm0 hΘ hident
    hI1 hlin hθh hopt hZT (fun k => ?_) (fun k => ?_) (fun k i => ?_) hτR hsmall hτ1
  · exact tendsto_measure_exists_lt_norm_empMoment_sub_popMoment
      (S := fun n ω => foldSample (fun j => X n j ω) k) (Z := fun n ω => Z n k ω) (hSk k)
      (hlawk k) (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k) hTm
      (hZT k) hC₁ ht0 ht hγ0 hγ hι
  · exact tendsto_measure_exists_lt_sqrt_mul_norm_empMoment_sub_sub
      (S := fun n ω => foldSample (fun j => X n j ω) k) (Z := fun n ω => Z n k ω) (hSk k)
      (hlawk k) (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k) hTm
      (hZT k) hm0 hint (fun n j => hint n _ (hη₀T n) _ (hθ₀Θ n) j) hC₂ ht₂0 ht₂ hγ₂0 hγ₂ hΔ
  · have h := isBoundedInProbability_empProc_of_map_eq (hSk k) (hlawk k)
      (fun n => hL2 n _ (hη₀T n) _ (hθ₀Θ n) i) (fun n => hψ0 n i)
    simpa only [sqrt_mul_empMoment_apply_of_popMoment_eq_zero _ ψ (hm0 _)] using h


/-- **Lemma 6.3 with the maximal inequality, separate deviation parameters**:
`tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal` with one pair `(tₙ, γₙ)` for
the bound on `I₂` and another pair `(t₂ₙ, γ₂ₙ)` for the bound on `I₅`. Non-vacuity: through
`isBigOInProbability_dml1_nonlinear_dmlNonlinearRate_example`
(`EmpiricalProcess.Literature.DoubleMLNonlinearPaperRateExample`). -/
theorem tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal_twoLevel
    {P : ℕ → Measure 𝒲}
    [∀ n, IsProbabilityMeasure (P n)]
    (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) {S : (n : ℕ) → Ω → Fin n → 𝒲}
    {Zh : ℕ → Ω → 𝒵} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵} {Θ : ℕ → Set (Fin d → ℝ)}
    {T : ℕ → Set 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ : ℝ}
    {ε r ι τ lam lam' Δ R : ℕ → ℝ} {θc : ℕ → Ω → Fin d → ℝ}
    (hc₀ : 0 < c₀) (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0)
    (hΘ : ∀ n θ, ‖θ - θ₀ n‖ ≤ R n → θ ∈ Θ n)
    (hident : ∀ n, ∀ θ ∈ Θ n,
      min ‖J n *ᵥ (θ - θ₀ n)‖ c₀ ≤ 2 * ‖popMoment (P n) ψ θ (η₀ n)‖)
    (hI1 : ∀ n, ∀ θ ∈ Θ n, ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - popMoment (P n) ψ θ (η₀ n)‖ ≤ r n)
    (hlin : ∀ n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n → ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - J n *ᵥ (θ - θ₀ n)‖ ≤ lam n + lam' n)
    (hθc : ∀ n ω, θc n ω ∈ Θ n)
    (hopt : ∀ n ω, ∀ θ ∈ Θ n, ‖empMoment ψ (S n ω) (θc n ω) (Zh n ω)‖ ≤
      ‖empMoment ψ (S n ω) θ (Zh n ω)‖ + ε n)
    (hZT : Tendsto (fun n => μ {ω | Zh n ω ∉ T n}) atTop (𝓝 0))
    (hτR : Tendsto (fun n : ℕ => Real.sqrt n * min (τ n) (R n)) atTop atTop)
    (hsmall : ∀ᶠ n in atTop, 2 * (ε n + 2 * r n + 2 * ι n) ≤ c₀ * τ n)
    (hτ1 : ∀ᶠ n in atTop, τ n < 1)
    -- sampling
    (hS : ∀ n, Measurable (S n)) (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n)
    (hZh : ∀ n, Measurable (Zh n)) (hind : ∀ n, IndepFun (Zh n) (S n) μ)
    (hTm : ∀ n, MeasurableSet (T n)) (hη₀T : ∀ n, η₀ n ∈ T n) (hθ₀Θ : ∀ n, θ₀ n ∈ Θ n)
    -- the two score classes
    {F₁ : ℕ → 𝒵 → 𝒲 → ℝ} {A₁ v₁ q₁ m₁ : ℝ} {a₁ σ₁ : ℕ → ℝ}
    (hC₁ : ScoreClassConditions P (fun _ => ψ) Θ T F₁ A₁ v₁ q₁ m₁ a₁ σ₁)
    {F₂ : ℕ → 𝒵 → 𝒲 → ℝ} {A₂ v₂ q₂ m₂ : ℝ} {a₂ σ₂ : ℕ → ℝ}
    (hC₂ : ScoreClassConditions P (fun n θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (fun n => Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) T F₂ A₂ v₂ q₂ m₂ a₂ σ₂)
    {C : ℝ} (hψ0 : ∀ n j, ∫ w, ψ (θ₀ n) (η₀ n) w j ^ 2 ∂(P n) ≤ C)
    -- levels
    {t γ : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop) (hγ0 : ∀ n, 0 < γ n)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hι : ∀ᶠ n in atTop,
      vcMaximalDevBound A₁ v₁ (a₁ n) (σ₁ n) m₁ q₁ n (t n) (γ n) ≤ Real.sqrt n * ι n)
    {t₂ γ₂ : ℕ → ℝ} (ht₂0 : ∀ n, 0 ≤ t₂ n) (ht₂ : Tendsto t₂ atTop atTop)
    (hγ₂0 : ∀ n, 0 < γ₂ n) (hγ₂ : Tendsto γ₂ atTop (𝓝 0))
    (hΔ : ∀ᶠ n in atTop, vcMaximalDevBound A₂ v₂ (a₂ n) (σ₂ n) m₂ q₂ n (t₂ n) (γ₂ n) ≤ Δ n) :
    Tendsto (fun n => μ {ω | 2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) + ε n) <
      Real.sqrt n * ‖empMoment ψ (S n ω) (θ₀ n) (η₀ n) + J n *ᵥ (θc n ω - θ₀ n)‖})
      atTop (𝓝 0) := by
  have hmeas : ∀ n θ z j, Measurable fun w => ψ θ z w j := fun n θ z j =>
    (hC₁.measurable_score n θ j).comp (measurable_const.prodMk measurable_id)
  have hL2 : ∀ n, ∀ z ∈ T n, ∀ θ ∈ Θ n, ∀ j, MemLp (fun w => ψ θ z w j) 2 (P n) :=
    fun n z hz θ hθ j => (hC₁.memLp_envelope n z hz).of_le (hmeas n θ z j).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact (hC₁.envelope n z hz θ hθ w j).trans (le_abs_self _))
  have hint : ∀ n, ∀ z ∈ T n, ∀ θ ∈ Θ n, ∀ j, Integrable (fun w => ψ θ z w j) (P n) :=
    fun n z hz θ hθ j => (hL2 n z hz θ hθ j).integrable one_le_two
  have hI2 := tendsto_measure_exists_lt_norm_empMoment_sub_popMoment hS hlaw hZh hind hTm hZT
    hC₁ ht0 ht hγ0 hγ hι
  have hI5 := tendsto_measure_exists_lt_sqrt_mul_norm_empMoment_sub_sub hS hlaw hZh hind hTm hZT
    hm0 hint (fun n j => hint n _ (hη₀T n) _ (hθ₀Θ n) j) hC₂ ht₂0 ht₂ hγ₂0 hγ₂ hΔ
  have hΨ0 : ∀ j, IsBoundedInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt n * empMoment ψ (S n ω) (θ₀ n) (η₀ n) j) := fun j => by
    have h := isBoundedInProbability_empProc_of_map_eq hS hlaw
      (fun n => hL2 n _ (hη₀T n) _ (hθ₀Θ n) j) (fun n => hψ0 n j)
    simpa only [sqrt_mul_empMoment_apply_of_popMoment_eq_zero _ ψ (hm0 _)] using h
  exact tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt ψ hc₀ hJ hm0 hΘ hident hI1 hlin
    hθc hopt hZT hI2 hI5 hΨ0 hτR hsmall hτ1

end TwoLevel

/-! ### The difference class from the paper's assumptions -/

section DiffClass

variable {d : ℕ} {𝒲 𝒵 : Type*}

/-- Subtracting a function of `w` alone preserves pointwise separability. -/
theorem ScoreSeparable.sub_const {g : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ}
    {U : Set (Fin d → ℝ)} {T : Set 𝒵} {D : Set (Fin d → ℝ)} (h : ScoreSeparable g U T D)
    (c : 𝒲 → Fin d → ℝ) : ScoreSeparable (fun θ z w => g θ z w - c w) U T D := by
  refine ⟨h.1, h.2.1, fun z hz θ hθ => ?_⟩
  obtain ⟨u, hu, hconv⟩ := h.2.2 z hz θ hθ
  exact ⟨u, hu, fun w => (hconv w).sub tendsto_const_nhds⟩

variable [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]

/-- **`ScoreClassConditions` for the difference class from Assumption 3.4** (p. C28; Step 3 of
the proof of Lemma 6.3, pp. C61–C62): `ScoreClassConditions.diffClass` with its two remaining
hypotheses discharged.

* **Variance.** The variance bound is derived from the definition of `r′_N` in
  Assumption 3.4(c), `(E_P ‖ψ(W; θ, η) − ψ(W; θ₀, η₀)‖²)^{1/2} ≤ r′_N` for `η ∈ T_N`,
  `‖θ − θ₀‖ ≤ τ_N` (hypothesis `hvar`; Euclidean norm for `ψ`, while the `θ`-ball uses the sup
  norm as elsewhere in the library, so `hvar` is stronger than the paper's condition by a
  constant factor in `τ_N`), for any `σ₂ₙ ≥ r′ₙ` with `σ₂ₙ > 0`;
  the choice `σ₂ₙ = max(r′ₙ, n^{-1/2})` is the one used in
  `isBigOInProbability_dml2_nonlinear_dmlNonlinearRate`.
* **Separability.** The pointwise separability of the difference class is derived from that of
  the localized score class `{ψⱼ(·; θ, z) : θ ∈ Θₙ, ‖θ − θ₀‖ ≤ τₙ}` (the "suitably measurable"
  condition of Assumption 3.4(b), imposed on the localized class), since subtracting
  `ψ(·; θ₀, η₀)` preserves pointwise convergence. It holds when `θ ↦ ψ(w; θ, z)` is
  continuous on `Θₙ` (`scoreSeparable_of_continuousOn`). Pointwise separability of `𝓕_{1,η}`
  over all of `Θₙ` need not give it for the localized class, since the countable approximating
  subset may lie outside the `τₙ`-ball. For example (not formalized): `U = [0, 2]`, localized
  set `[0, 1]`, `g(θ) = 1{w = θ}` for `θ ∈ [0, 1]`, and countably many `θ ∈ (1, 2]` carrying
  the functions `1{|w − q| < ε}` (`q`, `ε` rational), the other `θ ∈ (1, 2]` repeating them;
  the class over `U` is pointwise separable, the class over `[0, 1]` is not.

Non-vacuity: `scoreClassConditions_diffClass_of_rate_signLawPi`
(`EmpiricalProcess.Literature.DoubleMLNonlinearPaperRateExample`). -/
theorem ScoreClassConditions.diffClass_of_rate {P : ℕ → Measure 𝒲}
    [∀ n, IsProbabilityMeasure (P n)]
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {Θ : ℕ → Set (Fin d → ℝ)} {T : ℕ → Set 𝒵}
    {F : ℕ → 𝒵 → 𝒲 → ℝ} {A v q mq : ℝ} {a σ : ℕ → ℝ}
    (hC : ScoreClassConditions P (fun _ => ψ) Θ T F A v q mq a σ) (hA : 1 ≤ A) (hv : 0 < v)
    (hF0 : ∀ n z w, 0 ≤ F n z w) {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    (hη₀T : ∀ n, η₀ n ∈ T n) (hθ₀Θ : ∀ n, θ₀ n ∈ Θ n) {τ r' σ₂ : ℕ → ℝ}
    (hsep : ∀ n, ∃ D, ScoreSeparable ψ (Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) (T n) D)
    (hr'0 : ∀ n, 0 ≤ r' n)
    (hvar : ∀ n, ∀ z ∈ T n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n →
      ∫ w, ∑ j, (ψ θ z w j - ψ (θ₀ n) (η₀ n) w j) ^ 2 ∂(P n) ≤ r' n ^ 2)
    (hσ₂ : ∀ n, 0 < σ₂ n) (hr'σ₂ : ∀ n, r' n ≤ σ₂ n) :
    ScoreClassConditions P (fun n θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (fun n => Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) T (fun n z w => F n z w + F n (η₀ n) w)
      ((d : ℝ) ^ (1 / v) * A) v q (2 ^ q * mq) (fun n => 2 * a n) σ₂ := by
  have hmeas : ∀ n θ z j, Measurable fun w => ψ θ z w j := fun n θ z j =>
    (hC.measurable_score n θ j).comp (measurable_const.prodMk measurable_id)
  have hL2 : ∀ n, ∀ z ∈ T n, ∀ θ ∈ Θ n, ∀ j, MemLp (fun w => ψ θ z w j) 2 (P n) :=
    fun n z hz θ hθ j => (hC.memLp_envelope n z hz).of_le (hmeas n θ z j).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact (hC.envelope n z hz θ hθ w j).trans (le_abs_self _))
  refine hC.diffClass hA hv hF0 hη₀T hθ₀Θ (fun n => (hsep n).imp fun D hD => hD.sub_const _)
    hσ₂ fun n z hz θ hθ j => ?_
  have hint : ∀ k, Integrable (fun w => (ψ θ z w k - ψ (θ₀ n) (η₀ n) w k) ^ 2) (P n) :=
    fun k => ((hL2 n z hz θ hθ.1 k).sub (hL2 n _ (hη₀T n) _ (hθ₀Θ n) k)).integrable_sq
  calc ∫ w, (ψ θ z w j - ψ (θ₀ n) (η₀ n) w j) ^ 2 ∂(P n)
      ≤ ∫ w, ∑ k, (ψ θ z w k - ψ (θ₀ n) (η₀ n) w k) ^ 2 ∂(P n) :=
        integral_mono (hint j) (integrable_finsetSum _ fun k _ => hint k) fun w =>
          Finset.single_le_sum (f := fun k => (ψ θ z w k - ψ (θ₀ n) (η₀ n) w k) ^ 2)
            (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ r' n ^ 2 := hvar n z hz θ hθ.1 hθ.2
    _ ≤ σ₂ n ^ 2 := pow_le_pow_left₀ (hr'0 n) (hr'σ₂ n) 2

end DiffClass

/-! ### Theorem 3.3 with the paper's rate `ρ_N` -/

section Theorem33Rate

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}

/-- **Theorem 3.3, DML2, with the paper's rate `ρ_N`** (p. C29): in the paper's normalization,
coordinate `i`,
`(√N σₙ⁻¹ (θ̃ − θ₀))ᵢ − N^{-1/2} ∑ⱼ ψ̄ᵢ(Wⱼ) = O_P(ρ_N)`, `N = K n`, with
`ρ_N = N^{-1/2+1/q} log N + r′_N log^{1/2}(1/r′_N) + N^{1/2}(λ_N + λ′_N + ε_N)`
(`dmlNonlinearRate`), `ψ̄ = −σₙ⁻¹ J₀⁻¹ ψ(·; θ₀, η₀)`.

The hypotheses are those of `isBigOInProbability_dml2_nonlinear`, except that the level `Δₙ`
and its deviation parameters are not given: the difference class satisfies
`ScoreClassConditions` with `σ₂ₙ = max(r′ₙ, n^{-1/2})` (eventually), envelope norms
`a₂ₙ ≤ ā` and moment exponent `q = q₂`, where `r′ₙ ≥ 0`, `r′ₙ → 0` (the reading of
Assumption 3.4(c) used in (A.37); see the module docstring). The pair `(tₙ, γₙ)` is chosen by
the user and enters only the bound on `I₂` (the hypothesis on `ιₙ`), which is used only for the
consistency step `‖θ̃ − θ₀‖ ≤ τₙ`; for example, with `σ₁ₙ`, `a₁ₙ` bounded and
`τₙ ≥ n^{-1/2} log n`, any `tₙ = o(log² n)` with `tₙ γₙ^{-1/q₁} n^{-1/2+1/q₁} = o(log n)`
works. The proof applies `isBigOInProbability_dml2_nonlinear`'s argument with
`tₙ = max(0, min(sₙ, log n))`, `γₙ = (1 + tₙ)⁻¹` for the difference class, for an arbitrary
`sₙ → ∞` (`vcMaximalDevBound_slowDevLevel_le`), and removes the factor `sₙ`
(`IsBigOInProbability.of_forall_tendsto_atTop_mul`).

Deviations: `√N εₙ` is included (the paper's `ρ_N` omits the optimization error, which need not
be `O(ρ_N)` under `ε_N = o(δ_N N^{-1/2})`; it vanishes for exact solutions); the sample size in
the rate is `N = K n` as in the paper, the fold size `n` entering the proof only through
constants. Non-vacuity: `isBigOInProbability_dml2_nonlinear_dmlNonlinearRate_example` (joint
satisfiability of the hypotheses only; the remainder vanishes almost surely there). -/
theorem isBigOInProbability_dml2_nonlinear_dmlNonlinearRate (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z)
    (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {Θ : ℕ → Set (Fin d → ℝ)} {T : ℕ → Set 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ}
    {ε r ι τ lam lam' R : ℕ → ℝ} {θh : ℕ → Ω → Fin d → ℝ}
    (hc₀ : 0 < c₀) (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0)
    (hΘ : ∀ n θ, ‖θ - θ₀ n‖ ≤ R n → θ ∈ Θ n)
    (hident : ∀ n, ∀ θ ∈ Θ n,
      min ‖J n *ᵥ (θ - θ₀ n)‖ c₀ ≤ 2 * ‖popMoment (P n) ψ θ (η₀ n)‖)
    (hI1 : ∀ n, ∀ θ ∈ Θ n, ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - popMoment (P n) ψ θ (η₀ n)‖ ≤ r n)
    (hlin : ∀ n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n → ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - J n *ᵥ (θ - θ₀ n)‖ ≤ lam n + lam' n)
    (hθh : ∀ n ω, θh n ω ∈ Θ n)
    (hopt : ∀ n ω, ∀ θ ∈ Θ n,
      ‖pooledEmpMoment ψ (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)‖ ≤
        ‖pooledEmpMoment ψ (fun j => X n j ω) (fun k => Z n k ω) θ‖ + ε n)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    (hτR : Tendsto (fun n : ℕ => Real.sqrt n * min (τ n) (R n)) atTop atTop)
    (hsmall : ∀ᶠ n in atTop, 2 * (ε n + 2 * r n + 2 * ι n) ≤ c₀ * τ n)
    (hτ1 : ∀ᶠ n in atTop, τ n < 1)
    (hTm : ∀ n, MeasurableSet (T n)) (hη₀T : ∀ n, η₀ n ∈ T n) (hθ₀Θ : ∀ n, θ₀ n ∈ Θ n)
    {F₁ : ℕ → 𝒵 → 𝒲 → ℝ} {A₁ v₁ q₁ m₁ : ℝ} {a₁ σ₁ : ℕ → ℝ}
    (hC₁ : ScoreClassConditions P (fun _ => ψ) Θ T F₁ A₁ v₁ q₁ m₁ a₁ σ₁)
    {F₂ : ℕ → 𝒵 → 𝒲 → ℝ} {A₂ v₂ q₂ m₂ : ℝ} {a₂ σ₂ : ℕ → ℝ}
    (hC₂ : ScoreClassConditions P (fun n θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (fun n => Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) T F₂ A₂ v₂ q₂ m₂ a₂ σ₂)
    {C : ℝ} (hψ0 : ∀ n j, ∫ w, ψ (θ₀ n) (η₀ n) w j ^ 2 ∂(P n) ≤ C)
    {t γ : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop) (hγ0 : ∀ n, 0 < γ n)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hι : ∀ᶠ n in atTop,
      vcMaximalDevBound A₁ v₁ (a₁ n) (σ₁ n) m₁ q₁ n (t n) (γ n) ≤ Real.sqrt n * ι n)
    {r' : ℕ → ℝ} (hr'0 : ∀ n, 0 ≤ r' n) (hr' : Tendsto r' atTop (𝓝 0))
    (hσ₂ : ∀ᶠ n in atTop, σ₂ n = max (r' n) (Real.sqrt n)⁻¹) {abar : ℝ}
    (ha₂ : ∀ n, a₂ n ≤ abar)
    (hlam0 : ∀ n, 0 ≤ lam n + lam' n) (hε0 : ∀ n, 0 ≤ ε n)
    (hq : 2 < q) (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ n, σ n * (σ n)ᵀ = (J n)⁻¹ * nonlinearScoreCov P ψ θ₀ η₀ n * ((J n)⁻¹)ᵀ)
    (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((σ n)⁻¹ *ᵥ (θh n ω - θ₀ n)) i -
        (Real.sqrt (K * n))⁻¹ * ∑ j, ((-((σ n)⁻¹ * (J n)⁻¹)) *ᵥ
          ψ (θ₀ n) (η₀ n) (X n j ω)) i)
      (fun n => dmlNonlinearRate q₂ (K * n) (r' n) (lam n + lam' n + ε n)) := by
  have hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i := fun n i =>
    (hC₁.measurable_score n (θ₀ n) i).comp (measurable_const.prodMk measurable_id)
  have hl0 : ∀ n, 0 ≤ lam n + lam' n + ε n := fun n => by linarith [hlam0 n, hε0 n]
  refine IsBigOInProbability.of_forall_tendsto_atTop_mul ?_ fun s hs => ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact dmlNonlinearRate_pos _ (le_trans hn (Nat.le_mul_of_pos_left n hK)) (hr'0 n) (hl0 n)
  obtain ⟨t₂, ht₂def⟩ : ∃ t₂ : ℕ → ℝ, t₂ = fun n => slowDevLevel (s n) n := ⟨_, rfl⟩
  have ht₂0 : ∀ n, 0 ≤ t₂ n := fun n => by rw [ht₂def]; exact slowDevLevel_nonneg _ _
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℕ → ℝ,
      Δ = fun n => vcMaximalDevBound A₂ v₂ (a₂ n) (σ₂ n) m₂ q₂ n (t₂ n) (1 + t₂ n)⁻¹ :=
    ⟨_, rfl⟩
  have hpool := tendsto_measure_sqrt_mul_norm_pooledEmpMoment_add_mulVec_gt_of_maximal_twoLevel
    hK hS ψ (Δ := Δ) (t₂ := t₂) (γ₂ := fun n => (1 + t₂ n)⁻¹) hc₀ hJ hm0 hΘ hident hI1 hlin
    hθh hopt hZT hτR hsmall hτ1 hTm hη₀T hθ₀Θ
    hC₁ hC₂ hψ0 ht0 ht hγ0 hγ hι ht₂0 (by rw [ht₂def]; exact tendsto_slowDevLevel hs)
    (fun n => inv_pos.2 (by linarith [ht₂0 n]))
    (by rw [ht₂def]; exact tendsto_inv_one_add_slowDevLevel hs)
    (Eventually.of_forall fun n => by rw [hΔdef])
  have hΔ0 : ∀ n, 0 ≤ Δ n := fun n => by
    rw [hΔdef]
    exact vcMaximalDevBound_nonneg _ _ _ (hC₂.σ_pos n).le hC₂.mq_pos.le _ _ (ht₂0 n)
      (inv_nonneg.2 (by linarith [ht₂0 n]))
  have hρ0 : ∀ n, 0 ≤ 2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) + ε n) := fun n => by
    have := hΔ0 n; have := hlam0 n; have := hε0 n; positivity
  have h := isBigOInProbability_studentized_nonlinear_of_expansion hc₀ hJ hJ1 hψm hm0 hq hψq
    hψqC hΩ hρ0 (fun l => isBigOInProbability_mulVec_dml2_add_of_pooled_bound hK hpool
      (Eventually.of_forall hρ0) l) hσ i
  refine h.mono (Eventually.of_forall hρ0)
    (C := 2 * max (slowDevConst A₂ v₂ abar m₂ q₂) 1 * Real.sqrt K) ?_
  have hdev := eventually_vcMaximalDevBound_slowDevLevel_le (A := A₂) hC₂.v_nonneg
    hC₂.mq_pos.le hC₂.one_le_q hs ha₂ hr'0 hr'
  filter_upwards [hdev, hσ₂, hs.eventually_ge_atTop 1] with n hdevn hσn hsn
  have hΔn : Δ n ≤ slowDevConst A₂ v₂ abar m₂ q₂ * s n *
      ((n : ℝ) ^ (1 / q₂) / Real.sqrt n * Real.log n +
        r' n * Real.sqrt (Real.log (r' n)⁻¹)) := by
    rw [hΔdef, ht₂def]
    simp only
    rw [hσn]
    exact hdevn
  have hcmp := fold_rate_le_sqrt_mul_dmlNonlinearRate hK n (q := q₂) (r' := r' n)
    (l := lam n + lam' n + ε n) (by linarith [hC₂.one_le_q]) (hr'0 n) (hl0 n)
  have hE : 0 ≤ (n : ℝ) ^ (1 / q₂) / Real.sqrt n * Real.log n +
      r' n * Real.sqrt (Real.log (r' n)⁻¹) := by
    have := Real.log_natCast_nonneg n
    have := hr'0 n
    positivity
  exact two_mul_add_le_of_slowDevBound hΔn hsn hE (Real.sqrt_nonneg n) (hlam0 n) (hε0 n) hcmp

/-- **Theorem 3.3, DML1, with the paper's rate `ρ_N`** (p. C29): the DML1 estimator
`θ̃ = K⁻¹ ∑ₖ θ̌ₖ` satisfies, coordinatewise,
`(√N σₙ⁻¹ (θ̃ − θ₀))ᵢ − N^{-1/2} ∑ⱼ ψ̄ᵢ(Wⱼ) = O_P(ρ_N)` with
`ρ_N = N^{-1/2+1/q} log N + r′_N log^{1/2}(1/r′_N) + N^{1/2}(λ_N + λ′_N + ε_N)`
(`dmlNonlinearRate`), under the hypotheses of `isBigOInProbability_dml1_nonlinear` with the
level `Δₙ` replaced as in `isBigOInProbability_dml2_nonlinear_dmlNonlinearRate`
(`σ₂ₙ = max(r′ₙ, n^{-1/2})` eventually, `r′ₙ → 0`, `a₂ₙ ≤ ā`); the deviations are those
listed there. Non-vacuity: `isBigOInProbability_dml1_nonlinear_dmlNonlinearRate_example` (joint
satisfiability of the hypotheses only; the remainder vanishes almost surely there). -/
theorem isBigOInProbability_dml1_nonlinear_dmlNonlinearRate (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z)
    (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    {Θ : ℕ → Set (Fin d → ℝ)} {T : ℕ → Set 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ c₁ q : ℝ}
    {ε r ι τ lam lam' R : ℕ → ℝ} {θc : ℕ → Ω → Fin K → Fin d → ℝ}
    (hc₀ : 0 < c₀) (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖) (hJ1 : ∀ n i l, |J n i l| ≤ c₁)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0)
    (hΘ : ∀ n θ, ‖θ - θ₀ n‖ ≤ R n → θ ∈ Θ n)
    (hident : ∀ n, ∀ θ ∈ Θ n,
      min ‖J n *ᵥ (θ - θ₀ n)‖ c₀ ≤ 2 * ‖popMoment (P n) ψ θ (η₀ n)‖)
    (hI1 : ∀ n, ∀ θ ∈ Θ n, ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - popMoment (P n) ψ θ (η₀ n)‖ ≤ r n)
    (hlin : ∀ n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n → ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - J n *ᵥ (θ - θ₀ n)‖ ≤ lam n + lam' n)
    (hθc : ∀ n ω k, θc n ω k ∈ Θ n)
    (hopt : ∀ n ω k, ∀ θ ∈ Θ n,
      ‖empMoment ψ (foldSample (fun j => X n j ω) k) (θc n ω k) (Z n k ω)‖ ≤
        ‖empMoment ψ (foldSample (fun j => X n j ω) k) θ (Z n k ω)‖ + ε n)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    (hτR : Tendsto (fun n : ℕ => Real.sqrt n * min (τ n) (R n)) atTop atTop)
    (hsmall : ∀ᶠ n in atTop, 2 * (ε n + 2 * r n + 2 * ι n) ≤ c₀ * τ n)
    (hτ1 : ∀ᶠ n in atTop, τ n < 1)
    (hTm : ∀ n, MeasurableSet (T n)) (hη₀T : ∀ n, η₀ n ∈ T n) (hθ₀Θ : ∀ n, θ₀ n ∈ Θ n)
    {F₁ : ℕ → 𝒵 → 𝒲 → ℝ} {A₁ v₁ q₁ m₁ : ℝ} {a₁ σ₁ : ℕ → ℝ}
    (hC₁ : ScoreClassConditions P (fun _ => ψ) Θ T F₁ A₁ v₁ q₁ m₁ a₁ σ₁)
    {F₂ : ℕ → 𝒵 → 𝒲 → ℝ} {A₂ v₂ q₂ m₂ : ℝ} {a₂ σ₂ : ℕ → ℝ}
    (hC₂ : ScoreClassConditions P (fun n θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (fun n => Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) T F₂ A₂ v₂ q₂ m₂ a₂ σ₂)
    {C : ℝ} (hψ0 : ∀ n j, ∫ w, ψ (θ₀ n) (η₀ n) w j ^ 2 ∂(P n) ≤ C)
    {t γ : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop) (hγ0 : ∀ n, 0 < γ n)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hι : ∀ᶠ n in atTop,
      vcMaximalDevBound A₁ v₁ (a₁ n) (σ₁ n) m₁ q₁ n (t n) (γ n) ≤ Real.sqrt n * ι n)
    {r' : ℕ → ℝ} (hr'0 : ∀ n, 0 ≤ r' n) (hr' : Tendsto r' atTop (𝓝 0))
    (hσ₂ : ∀ᶠ n in atTop, σ₂ n = max (r' n) (Real.sqrt n)⁻¹) {abar : ℝ}
    (ha₂ : ∀ n, a₂ n ≤ abar)
    (hlam0 : ∀ n, 0 ≤ lam n + lam' n) (hε0 : ∀ n, 0 ≤ ε n)
    (hq : 2 < q) (hψq : ∀ n i, Integrable (fun w => |ψ (θ₀ n) (η₀ n) w i| ^ q) (P n))
    (hψqC : ∀ n i, ∫ w, |ψ (θ₀ n) (η₀ n) w i| ^ q ∂(P n) ≤ c₁ ^ q)
    (hΩ : ∀ n v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nonlinearScoreCov P ψ θ₀ η₀ n *ᵥ v))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ n, σ n * (σ n)ᵀ = (J n)⁻¹ * nonlinearScoreCov P ψ θ₀ η₀ n * ((J n)⁻¹)ᵀ)
    (i : Fin d) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * ((σ n)⁻¹ *ᵥ ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n)) i -
        (Real.sqrt (K * n))⁻¹ * ∑ j, ((-((σ n)⁻¹ * (J n)⁻¹)) *ᵥ
          ψ (θ₀ n) (η₀ n) (X n j ω)) i)
      (fun n => dmlNonlinearRate q₂ (K * n) (r' n) (lam n + lam' n + ε n)) := by
  have hψm : ∀ n i, Measurable fun w => ψ (θ₀ n) (η₀ n) w i := fun n i =>
    (hC₁.measurable_score n (θ₀ n) i).comp (measurable_const.prodMk measurable_id)
  have hl0 : ∀ n, 0 ≤ lam n + lam' n + ε n := fun n => by linarith [hlam0 n, hε0 n]
  refine IsBigOInProbability.of_forall_tendsto_atTop_mul ?_ fun s hs => ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact dmlNonlinearRate_pos _ (le_trans hn (Nat.le_mul_of_pos_left n hK)) (hr'0 n) (hl0 n)
  obtain ⟨t₂, ht₂def⟩ : ∃ t₂ : ℕ → ℝ, t₂ = fun n => slowDevLevel (s n) n := ⟨_, rfl⟩
  have ht₂0 : ∀ n, 0 ≤ t₂ n := fun n => by rw [ht₂def]; exact slowDevLevel_nonneg _ _
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℕ → ℝ,
      Δ = fun n => vcMaximalDevBound A₂ v₂ (a₂ n) (σ₂ n) m₂ q₂ n (t₂ n) (1 + t₂ n)⁻¹ :=
    ⟨_, rfl⟩
  have hfold : ∀ k, Tendsto (fun n => μ {ω | 2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) +
      ε n) < Real.sqrt n * ‖empMoment ψ (foldSample (fun j => X n j ω) k) (θ₀ n) (η₀ n) +
        J n *ᵥ (θc n ω k - θ₀ n)‖}) atTop (𝓝 0) := fun k =>
    tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal_twoLevel ψ
      (S := fun n ω => foldSample (fun j => X n j ω) k) (Zh := fun n ω => Z n k ω)
      (θc := fun n ω => θc n ω k) (Δ := Δ) (t₂ := t₂)
      (γ₂ := fun n => (1 + t₂ n)⁻¹) hc₀ hJ hm0 hΘ hident hI1 hlin
      (fun n ω => hθc n ω k) (fun n ω => hopt n ω k) (hZT k) hτR hsmall hτ1
      (fun n => measurable_foldSample (hS.measurable_sample n) k)
      (fun n => map_foldSample_eq_pi (hS.measurable_sample n) (hS.iIndepFun_sample n)
        (hS.map_sample n) k)
      (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k) hTm hη₀T hθ₀Θ
      hC₁ hC₂ hψ0 ht0 ht hγ0 hγ hι ht₂0 (by rw [ht₂def]; exact tendsto_slowDevLevel hs)
      (fun n => inv_pos.2 (by linarith [ht₂0 n]))
      (by rw [ht₂def]; exact tendsto_inv_one_add_slowDevLevel hs)
      (Eventually.of_forall fun n => by rw [hΔdef])
  have hΔ0 : ∀ n, 0 ≤ Δ n := fun n => by
    rw [hΔdef]
    exact vcMaximalDevBound_nonneg _ _ _ (hC₂.σ_pos n).le hC₂.mq_pos.le _ _ (ht₂0 n)
      (inv_nonneg.2 (by linarith [ht₂0 n]))
  have hρ0 : ∀ n, 0 ≤ 2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) + ε n) := fun n => by
    have := hΔ0 n; have := hlam0 n; have := hε0 n; positivity
  have h := isBigOInProbability_studentized_nonlinear_of_expansion
    (θh := fun n ω => (K : ℝ)⁻¹ • ∑ k, θc n ω k) hc₀ hJ hJ1 hψm hm0 hq hψq hψqC hΩ hρ0
    (fun l => isBigOInProbability_mulVec_dml1_add_of_fold_bound hK hfold
      (Eventually.of_forall hρ0) l) hσ i
  refine h.mono (Eventually.of_forall hρ0)
    (C := 2 * max (slowDevConst A₂ v₂ abar m₂ q₂) 1 * Real.sqrt K) ?_
  have hdev := eventually_vcMaximalDevBound_slowDevLevel_le (A := A₂) hC₂.v_nonneg
    hC₂.mq_pos.le hC₂.one_le_q hs ha₂ hr'0 hr'
  filter_upwards [hdev, hσ₂, hs.eventually_ge_atTop 1] with n hdevn hσn hsn
  have hΔn : Δ n ≤ slowDevConst A₂ v₂ abar m₂ q₂ * s n *
      ((n : ℝ) ^ (1 / q₂) / Real.sqrt n * Real.log n +
        r' n * Real.sqrt (Real.log (r' n)⁻¹)) := by
    rw [hΔdef, ht₂def]
    simp only
    rw [hσn]
    exact hdevn
  have hcmp := fold_rate_le_sqrt_mul_dmlNonlinearRate hK n (q := q₂) (r' := r' n)
    (l := lam n + lam' n + ε n) (by linarith [hC₂.one_le_q]) (hr'0 n) (hl0 n)
  have hE : 0 ≤ (n : ℝ) ^ (1 / q₂) / Real.sqrt n * Real.log n +
      r' n * Real.sqrt (Real.log (r' n)⁻¹) := by
    have := Real.log_natCast_nonneg n
    have := hr'0 n
    positivity
  exact two_mul_add_le_of_slowDevBound hΔn hsn hE (Real.sqrt_nonneg n) (hlam0 n) (hε0 n) hcmp

end Theorem33Rate

end EmpiricalProcess.DoubleML
