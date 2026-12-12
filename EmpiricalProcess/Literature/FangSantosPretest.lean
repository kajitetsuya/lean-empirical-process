/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosBootstrap
import EmpiricalProcess.Statistics.ZEstimators

/-!
# Fang and Santos (2019): the pre-test estimator of the directional derivative

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Example 2.1 (cont.), display (26), p. 391.

For `φ(θ) = max{θ, 0}` (Example 2.1, p. 381) the directional derivative at `θ₀` is (12)
(p. 384): `h` if `θ₀ > 0`, `max{h, 0}` if `θ₀ = 0`, `0` if `θ₀ < 0` (`maxZeroDeriv θ₀`). The
paper estimates it by the pre-test estimator (26)

  `φ̂'_n(h) = h` if `√n X̄_n/σ̂_n > κ_n`, `max{h, 0}` if `|√n X̄_n/σ̂_n| ≤ κ_n`,
  `0` if `√n X̄_n/σ̂_n < −κ_n`,

and states that it satisfies Assumption 4 provided `κ_n → ∞` and `κ_n/√n → 0`.

## Main declarations

* `pretestDeriv κ T` — the estimator (26) as a function of the threshold `κ` and the
  studentized statistic `T`.
* `tendsto_measure_pretestDeriv_ne` — the strong uniform form: the estimator equals the true
  derivative on all of `ℝ` with outer probability tending to one.
* `derivEstConsistent_pretest` — Assumption 4 (display (23), p. 389) for (26), derived from the
  strong form.
* `derivEstConsistent_pretest_of_weakConv` — the paper's form: `r_n(θ̂_n − θ₀) ⇝ L` and a
  consistent scale estimate `σ̂_n → σ > 0`.
* `derivEstConsistent_pretest_example` — non-vacuity at `θ₀ = 0`, where the derivative is
  nonlinear.

## Generality and deviations

* The sample mean is replaced by any estimator `θ̂_n` with `r_n(θ̂_n − θ₀) = O_P(1)` and any rate
  `r_n > 0` (eventually) with `κ_n/r_n → 0` (the paper: `r_n = √n`); `r_n → ∞` is not assumed
  (it follows from `κ_n → ∞`, `κ_n/r_n → 0`).
* The sample standard deviation is replaced by any scale estimate `σ̂_n` that is bounded and
  bounded away from `0` in outer probability (in particular, any `σ̂_n → σ > 0`); the paper's
  normal-quantile choice `κ_n = Φ^{-1}(1 − α_n)` (p. 392) is in
  `Literature/FangSantosNormalThreshold.lean`.
* No measurability is needed: probabilities are outer probabilities.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

/-- The **pre-test estimator** (26) of Fang and Santos (2019, p. 391) of the derivative (12) of
`θ ↦ max{θ, 0}`: with threshold `κ` and studentized statistic `T` (the paper's
`√n X̄_n/σ̂_n`), it is `h` if `T > κ`, `0` if `T < −κ`, and `max{h, 0}` otherwise. -/
noncomputable def pretestDeriv (κ T : ℝ) (h : ℝ) : ℝ :=
  if κ < T then h else if T < -κ then 0 else max h 0

/-- On the event where the pre-test selects the right regime, the pre-test estimator (26) is
the derivative (12) (Fang and Santos (2019), pp. 384 and 391). -/
theorem pretestDeriv_eq_maxZeroDeriv {κ T θ₀ : ℝ} (hκ : 0 ≤ κ)
    (h : (0 < θ₀ ∧ κ < T) ∨ (θ₀ = 0 ∧ |T| ≤ κ) ∨ (θ₀ < 0 ∧ T < -κ)) :
    pretestDeriv κ T = maxZeroDeriv θ₀ := by
  funext x
  unfold pretestDeriv maxZeroDeriv
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · obtain ⟨h3, h4⟩ := abs_le.1 h2
    simp [h1, not_lt.2 h4, not_lt.2 h3]
  · have : ¬ κ < T := fun h' => by linarith
    simp [h1.not_gt, h1.ne, this, h2]

section Consistency

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **The pre-test selects the right regime** (Fang and Santos (2019), p. 391): if
`r_n(θ̂_n − θ₀) = O_P(1)`, the scale estimate `σ̂_n` is bounded and bounded away from zero in
outer probability, `κ_n → ∞`, `r_n > 0` eventually and `κ_n/r_n → 0`, then the pre-test
estimator (26) with `T_n = r_n θ̂_n/σ̂_n` equals the derivative (12) at `θ₀` (as a function on
all of `ℝ`) with outer probability tending to one. -/
theorem tendsto_measure_pretestDeriv_ne {θ₀ : ℝ} {r κ : ℕ → ℝ} {θh σh : ∀ n, Ω n → ℝ}
    (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      μ n {ω | M < |r n * (θh n ω - θ₀)|} ≤ ENNReal.ofReal η)
    (hσ : ∀ η : ℝ, 0 < η → ∃ s > 0, ∃ S : ℝ, ∀ᶠ n in atTop,
      μ n {ω | σh n ω < s ∨ S < σh n ω} ≤ ENNReal.ofReal η)
    (hκ : Tendsto κ atTop atTop) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hκr : Tendsto (fun n => κ n / r n) atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | pretestDeriv (κ n) (r n * θh n ω / σh n ω) ≠
      maxZeroDeriv θ₀}) atTop (𝓝 0) := by
  -- `r_n → ∞`, from `κ_n → ∞` and `κ_n/r_n → 0`.
  have hrinf : Tendsto r atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hκ
    filter_upwards [hr, hκ.eventually_gt_atTop 0,
      hκr.eventually (gt_mem_nhds one_pos)] with n hrn hκn hq
    rw [div_lt_one hrn] at hq
    exact hq.le
  refine ENNReal.tendsto_nhds_zero.2 fun η' hη' => ?_
  -- Reduce to a real `η > 0` with `ofReal η ≤ η'`.
  obtain ⟨η, hη, hηη'⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ η' := by
    rcases eq_or_ne η' ⊤ with h | h
    · exact ⟨1, one_pos, h ▸ le_top⟩
    · refine ⟨η'.toReal, ENNReal.toReal_pos hη'.ne' h, (ENNReal.ofReal_toReal h).le⟩
  obtain ⟨M, hM⟩ := hO (η / 2) (by positivity)
  obtain ⟨s, hs, S, hS⟩ := hσ (η / 2) (by positivity)
  set S' : ℝ := max S 1 with hS'
  have hS'0 : 0 < S' := lt_max_of_lt_right one_pos
  -- The deterministic eventual conditions on `κ_n` and `r_n`.
  have hdet : ∀ᶠ n in atTop, 0 < κ n ∧ 0 < r n ∧ M / s ≤ κ n ∧
      (θ₀ ≠ 0 → κ n * S' < r n * |θ₀| / 2 ∧ M < r n * |θ₀| / 2) := by
    by_cases h0 : θ₀ = 0
    · filter_upwards [hκ.eventually_gt_atTop 0, hr, hκ.eventually_ge_atTop (M / s)]
        with n h1 h2 h3
      exact ⟨h1, h2, h3, fun h => absurd h0 h⟩
    · have hθ : 0 < |θ₀| := abs_pos.2 h0
      have hq : ∀ᶠ n in atTop, κ n / r n < |θ₀| / (2 * S') :=
        hκr.eventually (gt_mem_nhds (by positivity))
      have hrM : ∀ᶠ n in atTop, 2 * M / |θ₀| < r n := hrinf.eventually_gt_atTop _
      filter_upwards [hκ.eventually_gt_atTop 0, hr, hκ.eventually_ge_atTop (M / s), hq, hrM]
        with n h1 h2 h3 h4 h5
      refine ⟨h1, h2, h3, fun _ => ⟨?_, ?_⟩⟩
      · rw [div_lt_div_iff₀ h2 (by positivity)] at h4
        nlinarith
      · rw [div_lt_iff₀ hθ] at h5
        linarith
  filter_upwards [hM, hS, hdet] with n hMn hSn ⟨hκn, hrn, hMs, hne⟩
  refine (measure_mono (t := {ω | M < |r n * (θh n ω - θ₀)|} ∪
    {ω | σh n ω < s ∨ S < σh n ω}) fun ω hω => ?_).trans
    ((measure_union_le _ _).trans ?_)
  · by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨hZ, hσs, hσS⟩ := hcon
    apply hω
    have hσ0 : 0 < σh n ω := lt_of_lt_of_le hs hσs
    have hσS' : σh n ω ≤ S' := hσS.trans (le_max_left _ _)
    have hZ' := abs_le.1 hZ
    refine pretestDeriv_eq_maxZeroDeriv hκn.le ?_
    rcases lt_trichotomy θ₀ 0 with hneg | hzero | hpos
    · obtain ⟨h1, h2⟩ := hne hneg.ne
      rw [abs_of_neg hneg] at h1 h2
      refine Or.inr (Or.inr ⟨hneg, ?_⟩)
      rw [div_lt_iff₀ hσ0]
      have : κ n * σh n ω ≤ κ n * S' := mul_le_mul_of_nonneg_left hσS' hκn.le
      nlinarith
    · subst hzero
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rw [abs_div, abs_of_pos hσ0, div_le_iff₀ hσ0]
      simp only [sub_zero] at hZ
      have : M / s * s ≤ κ n * σh n ω := by
        rw [div_mul_cancel₀ _ hs.ne']
        have hM0 : 0 ≤ M := (abs_nonneg _).trans hZ
        calc M = M / s * s := by rw [div_mul_cancel₀ _ hs.ne']
          _ ≤ κ n * σh n ω := mul_le_mul hMs hσs hs.le hκn.le
      rw [div_mul_cancel₀ _ hs.ne'] at this
      linarith
    · obtain ⟨h1, h2⟩ := hne hpos.ne'
      rw [abs_of_pos hpos] at h1 h2
      refine Or.inl ⟨hpos, ?_⟩
      rw [lt_div_iff₀ hσ0]
      have : κ n * σh n ω ≤ κ n * S' := mul_le_mul_of_nonneg_left hσS' hκn.le
      nlinarith
  · calc μ n {ω | M < |r n * (θh n ω - θ₀)|} + μ n {ω | σh n ω < s ∨ S < σh n ω}
        ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hMn hSn
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      _ ≤ η' := hηη'

/-- **Example 2.1 (cont.)**, the pre-test estimator (26) satisfies Assumption 4 (Fang and Santos
(2019), p. 391; Assumption 4, display (23), p. 389): under the hypotheses of
`tendsto_measure_pretestDeriv_ne` (`r_n(θ̂_n − θ₀) = O_P(1)`, `σ̂_n` bounded and bounded away
from `0` in outer probability, `κ_n → ∞`, `κ_n/r_n → 0`), the estimator
`h ↦ pretestDeriv κ_n (r_n θ̂_n/σ̂_n) h` satisfies `DerivEstConsistent` for the derivative (12)
tangentially to `D₀ = ℝ`. The proof gives more: the estimator is exactly the derivative on all of
`ℝ` with outer probability tending to one. -/
theorem derivEstConsistent_pretest {θ₀ : ℝ} {r κ : ℕ → ℝ} {θh σh : ∀ n, Ω n → ℝ}
    (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      μ n {ω | M < |r n * (θh n ω - θ₀)|} ≤ ENNReal.ofReal η)
    (hσ : ∀ η : ℝ, 0 < η → ∃ s > 0, ∃ S : ℝ, ∀ᶠ n in atTop,
      μ n {ω | σh n ω < s ∨ S < σh n ω} ≤ ENNReal.ofReal η)
    (hκ : Tendsto κ atTop atTop) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hκr : Tendsto (fun n => κ n / r n) atTop (𝓝 0)) :
    DerivEstConsistent μ (fun n ω h => pretestDeriv (κ n) (r n * θh n ω / σh n ω) h)
      (maxZeroDeriv θ₀) univ := by
  intro K _ _ ε hε η hη
  refine ⟨1, one_pos, ?_⟩
  have := (ENNReal.tendsto_nhds_zero.1 (tendsto_measure_pretestDeriv_ne hO hσ hκ hr hκr))
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
  refine this.mono fun n hn => (measure_mono fun ω hω => ?_).trans hn
  obtain ⟨h, _, hlt⟩ := hω
  intro heq
  have e : pretestDeriv (κ n) (r n * θh n ω / σh n ω) h = maxZeroDeriv θ₀ h := congrFun heq h
  simp only [e, dist_self] at hlt
  exact absurd hlt (not_lt.2 hε.le)

/-- **Example 2.1 (cont.)** in the paper's form (Fang and Santos (2019), p. 391): if
`r_n(θ̂_n − θ₀) ⇝ L` (e.g. `√n(X̄_n − E[X])` by the central limit theorem), the scale estimate
`σ̂_n` converges in outer probability to some `σ > 0` (e.g. the sample standard deviation),
`κ_n → ∞`, `r_n > 0` eventually and `κ_n/r_n → 0`, then the pre-test estimator (26) satisfies
Assumption 4. -/
theorem derivEstConsistent_pretest_of_weakConv [∀ n, IsProbabilityMeasure (μ n)] {θ₀ : ℝ}
    {r κ : ℕ → ℝ} {θh σh : ∀ n, Ω n → ℝ} {L : Measure ℝ} [IsFiniteMeasure L]
    (hconv : WeakConv μ (fun n ω => r n * (θh n ω - θ₀)) atTop L)
    {σ : ℝ} (hσ0 : 0 < σ)
    (hσ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < |σh n ω - σ|}) atTop (𝓝 0))
    (hκ : Tendsto κ atTop atTop) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hκr : Tendsto (fun n => κ n / r n) atTop (𝓝 0)) :
    DerivEstConsistent μ (fun n ω h => pretestDeriv (κ n) (r n * θh n ω / σh n ω) h)
      (maxZeroDeriv θ₀) univ := by
  refine derivEstConsistent_pretest (fun η hη => ?_) (fun η hη => ?_) hκ hr hκr
  · obtain ⟨M, hM⟩ := hconv.exists_eventually_measure_norm_gt_le hη
    exact ⟨M, hM.mono fun n hn => by simpa only [Real.norm_eq_abs] using hn⟩
  · refine ⟨σ / 2, by positivity, 2 * σ, ?_⟩
    have := (ENNReal.tendsto_nhds_zero.1 (hσ (σ / 2) (by positivity)))
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
    refine this.mono fun n hn => (measure_mono fun ω hω => ?_).trans hn
    show σ / 2 < |σh n ω - σ|
    rcases hω with h | h
    · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

end Consistency

/-- **Non-vacuity** of `derivEstConsistent_pretest` at the kink `θ₀ = 0`, where the derivative
`h ↦ max{h, 0}` is nonlinear: a degenerate estimator `θ̂_n = 0`, scale `σ̂_n = 1`, rate
`r_n = (n + 1)²` and threshold `κ_n = n + 1`. -/
theorem derivEstConsistent_pretest_example :
    DerivEstConsistent (fun _ : ℕ => Measure.dirac ())
      (fun n (_ : Unit) h => pretestDeriv ((n : ℝ) + 1) (((n : ℝ) + 1) ^ 2 * 0 / 1) h)
      (fun h => max h 0) univ := by
  rw [← maxZeroDeriv_zero]
  refine derivEstConsistent_pretest (r := fun n => ((n : ℝ) + 1) ^ 2)
    (κ := fun n => (n : ℝ) + 1) (θh := fun _ _ => 0) (σh := fun _ _ => 1)
    (fun η _ => ⟨0, Eventually.of_forall fun n => by simp⟩)
    (fun η _ => ⟨1, one_pos, 1, Eventually.of_forall fun n => by simp⟩)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun n => by positivity) ?_
  have : (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) =
      fun n : ℕ => 1 / ((n : ℝ) + 1) := by
    funext n
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [this]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end EmpiricalProcess
