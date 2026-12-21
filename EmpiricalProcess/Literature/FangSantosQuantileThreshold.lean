/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosProjection
import EmpiricalProcess.Literature.FangSantosRandomThreshold

/-!
# Fang and Santos (2019): bootstrap-quantile thresholds `κ_n`

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Example 2.2 (cont.), p. 392 ("we may set `κ_n` to equal the conditional
`1 − α_n` quantile of `‖G*_{b,n}‖` … for some `α_n ↓ 0`"), Remark 4.1 (p. 402: select `κ_n` as
the conditional `1 − α_n` quantile of `‖r_n(θ̂*_n − θ̂_n)‖`), and display (45) (p. 403).

## Main results

For a bootstrap statistic `S_n(data, w)` with conditional law `ξ_n ∘ S_n⁻¹` and
`κ̂_n = genInv F̂_n (1 − α_n)`, `F̂_n` the conditional cdf:

* `tendsto_measure_genInv_le_of_dBL` — `κ̂_n → ∞` in outer probability, if the conditional law
  of `S_n` is consistent (bounded Lipschitz distance) for a law with support unbounded above and
  `0 < α_n → 0`.
* `tendsto_measure_mul_lt_genInv` — `κ̂_n = o_P(r_n)`, if `α_n r_n² → ∞` and the conditional
  second moment of `S_n` is `O_P(1)` (Markov's inequality).
* `derivEstConsistent_projDerivEst_bootQuantile` — **Proposition 4.3 with the threshold of
  Remark 4.1**: the estimator (43) with `κ̂_n` the conditional `1 − α_n` quantile of
  `‖r_n(θ̂*_n − θ̂_n)‖` satisfies Assumption 4. Non-vacuity:
  `derivEstConsistent_projDerivEst_bootQuantile_example` (Example 4.1, `d = 1`).
* `derivEstConsistent_polySelected_of_random`, `derivEstConsistent_polySelected_bootQuantile`
  — **Remark 4.2 with the quantile choice (45)**.
* `derivEstConsistent_intervalRegDerivEst_bootQuantile` — **the estimator (28) of Example 2.2
  with the quantile threshold of p. 392** satisfies Assumption 4.

## Relation to the paper

* The paper asks only `α_n ↓ 0`. The two conditions above (`κ̂_n → ∞`, `κ̂_n/r_n → 0`) are what
  Proposition 4.3 and Lemma S.4.4 need; the first follows from `α_n → 0` and the bootstrap
  consistency (with unbounded support of the limit), the second needs in addition a rate for
  `α_n`; `α_n r_n² → ∞` with conditionally bounded second moments is sufficient. Whether
  `α_n ↓ 0` alone suffices is not settled here (no counterexample is formalized), so no paper
  error is claimed.
* **Display (45)**: `derivEstConsistent_polySelected_of_random` extends Remark 4.2 to a random
  threshold, and `derivEstConsistent_polySelected_bootQuantile` takes `κ̂_n` the conditional
  `1 − α_n` quantile of a statistic `S_n` (the paper's `max_j r_n⟨a_j, θ̂_n − θ̂*_n⟩/σ̂_j`). The
  consistency of the conditional law of that `S_n` (which would follow from Assumption 3 (ii)
  and consistency of `σ̂_j`) is a hypothesis, as is `r_n → ∞`.
* Probabilities are outer probabilities; the statistic need only be a.e. measurable in the
  bootstrap weights.

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open ZEstimator (linfEval evalContSubmodule)
open scoped ENNReal NNReal

section Cdf

/-- Convergence to `0` in `ℝ≥0∞` from eventual bounds `ofReal η` for every `η > 0`. -/
private theorem tendsto_zero_of_eventually_le_ofReal {f : ℕ → ℝ≥0∞}
    (hf : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal η) :
    Tendsto f atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨η, -, hη, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  exact (hf η (ENNReal.ofReal_pos.1 hη)).mono fun n hn => hn.trans hηε.le

/-- For a probability measure on `ℝ` and `0 < p < 1`, the set `{x : p ≤ F(x)}` is nonempty. -/
theorem nonempty_le_measureReal_Iic (ν : Measure ℝ) [IsProbabilityMeasure ν] {p : ℝ}
    (hp : p < 1) : {x | p ≤ ν.real (Iic x)}.Nonempty := by
  have h := tendsto_measure_Iic_atTop ν
  rw [measure_univ] at h
  obtain ⟨x, hx⟩ := (h.eventually (lt_mem_nhds (show ENNReal.ofReal p < 1 by
    rw [ENNReal.ofReal_lt_one]; exact hp))).exists
  refine ⟨x, ?_⟩
  show p ≤ ν.real (Iic x)
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hx.le

/-- For a probability measure on `ℝ` and `p > 0`, `F(x) < p` far to the left. -/
theorem exists_forall_measureReal_Iic_lt (ν : Measure ℝ) [IsProbabilityMeasure ν] {p : ℝ}
    (hp : 0 < p) : ∃ m, ∀ x, x < m → ν.real (Iic x) < p := by
  obtain ⟨m, hm⟩ := eventually_atBot.1 ((tendsto_order.1 (tendsto_cdf_atBot ν)).2 p hp)
  exact ⟨m, fun x hx => by rw [← cdf_eq_real]; exact hm x hx.le⟩

/-- If the `p`-quantile (`0 < p < 1`) is at most `C`, then `F(C') ≥ p` for every `C' > C`. -/
theorem le_measureReal_Iic_of_genInv_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {p : ℝ}
    (hp1 : p < 1) {C C' : ℝ} (hC : genInv (fun x => ν.real (Iic x)) p ≤ C) (hCC' : C < C') :
    p ≤ ν.real (Iic C') := by
  obtain ⟨a, ha, haC⟩ := exists_lt_of_csInf_lt (nonempty_le_measureReal_Iic ν hp1)
    (hC.trans_lt hCC')
  exact (show p ≤ ν.real (Iic a) from ha).trans (measureReal_mono (Iic_subset_Iic.2 haC.le))

end Cdf

section Threshold

variable {Ω W : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (W n)]
  {μ : ∀ n, Measure (Ω n)} {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]

/-- **The bootstrap-quantile threshold diverges** (Fang and Santos (2019), Remark 4.1, p. 402;
Example 2.2 (cont.), p. 392): let `κ̂_n` be the conditional `1 − α_n` quantile of a bootstrap
statistic `S_n`. If the conditional law of `S_n` is consistent in the bounded Lipschitz distance
(outer probability) for a law `Q` whose support is unbounded above (`Q((C, ∞)) > 0` for every
`C`), and `0 < α_n → 0`, then `κ̂_n → ∞` in outer probability. -/
theorem tendsto_measure_genInv_le_of_dBL {S : ∀ n, Ω n → W n → ℝ}
    (hSm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (S n ω) (ξ n)) {Q : Measure ℝ}
    [IsProbabilityMeasure Q] (hQ : ∀ C : ℝ, 0 < Q (Ioi C))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (S n ω)) Q}) atTop (𝓝 0))
    {α : ℕ → ℝ} (hα0 : ∀ᶠ n in atTop, 0 < α n) (hα : Tendsto α atTop (𝓝 0)) (C : ℝ) :
    Tendsto (fun n => μ n {ω |
      genInv (fun x => ((ξ n).map (S n ω)).real (Iic x)) (1 - α n) ≤ C}) atTop (𝓝 0) := by
  set q := Q.real (Iic (C + 1)) with hqdef
  have hq1 : q < 1 := by
    have h := hQ (C + 1)
    have e : Q.real (Iic (C + 1)) = 1 - Q.real (Ioi (C + 1)) := by
      rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
      ring
    rw [hqdef, e]
    have : 0 < Q.real (Ioi (C + 1)) :=
      ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
    linarith
  set g := (1 - q) / 4 with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hboot g hg0)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hSm, hα0, (tendsto_order.1 hα).2 _ hg0] with n hSn hαn hαg
  refine measure_mono fun ω hω => ?_
  have : IsProbabilityMeasure ((ξ n).map (S n ω)) := inferInstance
  have hle := le_measureReal_Iic_of_genInv_le ((ξ n).map (S n ω)) (by linarith) hω
    (show C < C + 1 / 2 by norm_num)
  have h2 := measureReal_le_measureReal_thickening_add_dBL ((ξ n).map (S n ω)) Q
    (isClosed_Iic (a := C + 1 / 2)) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hsub : thickening (1 / 2) (Iic (C + 1 / 2)) ⊆ Iic (C + 1) := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 hy
    rw [Real.dist_eq] at hyz
    have := (abs_lt.1 hyz).2
    show y ≤ C + 1
    linarith [show z ≤ C + 1 / 2 from hz]
  have h3 := measureReal_mono (μ := Q) hsub
  show g < dBL ((ξ n).map (S n ω)) Q
  have h4 : 1 - α n ≤ q + dBL ((ξ n).map (S n ω)) Q / (1 / 2) := by
    rw [hqdef]; linarith
  rw [div_div_eq_mul_div, div_one] at h4
  rw [hg]
  linarith

/-- **The bootstrap-quantile threshold is `o(r_n)`** (Fang and Santos (2019), Remark 4.1,
p. 402; Example 2.2 (cont.), p. 392), under a condition on `α_n` that the paper does not state:
if the conditional second moment `E[S_n² | data]` is bounded in outer probability, `r_n > 0`
eventually, `α_n < 1` eventually and `α_n r_n² → ∞`, then the conditional `1 − α_n` quantile
`κ̂_n` of `S_n` satisfies `P*(κ̂_n > δ r_n) → 0` for every `δ > 0` (by Markov's inequality,
`κ̂_n ≤ (E[S_n² | data]/α_n)^{1/2}`). -/
theorem tendsto_measure_mul_lt_genInv {S : ∀ n, Ω n → W n → ℝ}
    (hSm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (S n ω) (ξ n)) {r α : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 < r n) (hα1 : ∀ᶠ n in atTop, α n < 1)
    (hαr : Tendsto (fun n => α n * r n ^ 2) atTop atTop)
    (hmom : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      μ n {ω | ENNReal.ofReal M < ∫⁻ w, ENNReal.ofReal (S n ω w ^ 2) ∂ξ n} ≤ ENNReal.ofReal η)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => μ n {ω |
      δ * r n < genInv (fun x => ((ξ n).map (S n ω)).real (Iic x)) (1 - α n)}) atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_le_ofReal fun η hη => ?_
  obtain ⟨M₀, hM₀⟩ := hmom η hη
  set M := max M₀ 1 with hMdef
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [hM₀, hSm, hr, hα1, hαr.eventually_gt_atTop (M / δ ^ 2)] with n hn hSn hrn hα1n
    hαn
  refine (measure_mono fun ω hω => ?_).trans hn
  show ENNReal.ofReal M₀ < ∫⁻ w, ENNReal.ofReal (S n ω w ^ 2) ∂ξ n
  by_contra hcon
  rw [not_lt] at hcon
  have hcon' : ∫⁻ w, ENNReal.ofReal (S n ω w ^ 2) ∂ξ n ≤ ENNReal.ofReal M :=
    hcon.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hP : IsProbabilityMeasure ((ξ n).map (S n ω)) := inferInstance
  set x := δ * r n with hx
  have hx0 : 0 < x := mul_pos hδ hrn
  have hαpos : 0 < α n := by
    by_contra h
    rw [not_lt] at h
    have : α n * r n ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
    have : 0 < M / δ ^ 2 := by positivity
    linarith
  -- Markov: `P(S > x | data) ≤ M/x² ≤ α_n`
  have hmk : (ξ n).map (S n ω) (Ioi x) ≤ ENNReal.ofReal (M / x ^ 2) := by
    rw [Measure.map_apply_of_aemeasurable (hSn ω) measurableSet_Ioi]
    have hsub : S n ω ⁻¹' Ioi x ⊆
        {w | ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (S n ω w ^ 2)} := by
      intro w (hw : x < S n ω w)
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
      ((hSn ω).pow_const 2).ennreal_ofReal (by simp [hx0.ne'] ) ENNReal.ofReal_ne_top).trans ?_)
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.div_le_div_right hcon' _
  have hMx : M / x ^ 2 < α n := by
    rw [hx, mul_pow, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hαn
    linarith
  have hF : 1 - α n ≤ ((ξ n).map (S n ω)).real (Iic x) := by
    have e : ((ξ n).map (S n ω)).real (Iic x) = 1 - ((ξ n).map (S n ω)).real (Ioi x) := by
      rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
    have : ((ξ n).map (S n ω)).real (Ioi x) ≤ M / x ^ 2 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmk
    rw [e]
    linarith
  obtain ⟨m, hm⟩ := exists_forall_measureReal_Iic_lt ((ξ n).map (S n ω)) (p := 1 - α n)
    (by linarith)
  have hle := genInv_le (genInv_bddBelow_of_lt hm) hF
  exact absurd hω (not_lt.2 hle)

end Threshold

section Remark41

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  {Ω W : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (W n)]
  {μ : ∀ n, Measure (Ω n)} {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]

/-- **Proposition 4.3 with the threshold of Remark 4.1** (Fang and Santos (2019), pp. 401–402):
the estimator (43) with `κ̂_n` the conditional `1 − α_n` quantile of `‖G*_n‖`,
`G*_n = r_n(θ̂*_n − θ̂_n)`, satisfies Assumption 4 tangentially to all of `D`, provided the
bootstrap is consistent for the law `L` of `G₀` (Assumption 3 (ii)), `‖G₀‖` has support unbounded
above (`L(‖G₀‖ > C) > 0` for every `C`; true for a non-degenerate centred Gaussian `G₀`), the
centre satisfies `r_n‖θ̃_n − θ₀‖ = O_P(1)`, `0 < α_n → 0`, and — beyond the remark, which asks
only `α_n ↓ 0` — `α_n r_n² → ∞` with the conditional second moment `E[‖G*_n‖² | data]` bounded
in outer probability. -/
theorem derivEstConsistent_projDerivEst_bootQuantile {Λ : Set D} {θ₀ : D} (hθ₀ : θ₀ ∈ Λ)
    {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {θc : ∀ n, Ω n → D}
    (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      μ n {ω | M < r n * ‖θc n ω - θ₀‖} ≤ ENNReal.ofReal η)
    {Gs : ∀ n, Ω n → W n → D} (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    {L : Measure D} [IsProbabilityMeasure L] (hL : ∀ C : ℝ, 0 < L {h | C < ‖h‖})
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    {α : ℕ → ℝ} (hα0 : ∀ᶠ n in atTop, 0 < α n) (hα : Tendsto α atTop (𝓝 0))
    (hαr : Tendsto (fun n => α n * r n ^ 2) atTop atTop)
    (hmom : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop, μ n {ω | ENNReal.ofReal M <
      ∫⁻ w, ENNReal.ofReal (‖Gs n ω w‖ ^ 2) ∂ξ n} ≤ ENNReal.ofReal η) :
    DerivEstConsistent μ (fun n ω h => projDerivEst Λ (r n)
        (genInv (fun x => ((ξ n).map fun w => ‖Gs n ω w‖).real (Iic x)) (1 - α n))
        (θc n ω) h)
      (fun h => infDist h (convexTangentCone Λ θ₀)) univ := by
  have hSm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => ‖Gs n ω w‖) (ξ n) :=
    hGm.mono fun n hn ω => continuous_norm.measurable.comp_aemeasurable (hn ω)
  have hQ : IsProbabilityMeasure (L.map fun h : D => ‖h‖) := inferInstance
  have hQC : ∀ C : ℝ, 0 < (L.map fun h : D => ‖h‖) (Ioi C) := fun C => by
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Ioi]
    exact hL C
  have hbootS : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω |
      ε < dBL ((ξ n).map fun w => ‖Gs n ω w‖) (L.map fun h : D => ‖h‖)}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hboot ε hε)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hGm] with n hn
    refine measure_mono fun ω hω => ?_
    have : IsProbabilityMeasure ((ξ n).map (Gs n ω)) := inferInstance
    have e : (ξ n).map (fun w => ‖Gs n ω w‖) = ((ξ n).map (Gs n ω)).map fun h : D => ‖h‖ := by
      rw [AEMeasurable.map_map_of_aemeasurable continuous_norm.measurable.aemeasurable (hn ω)]
      rfl
    have hle := dBL_map_le_of_lipschitzWith (μ := (ξ n).map (Gs n ω)) (ν := L)
      lipschitzWith_one_norm continuous_norm.measurable
    simp only [NNReal.coe_one, max_self, one_mul] at hle
    show ε < dBL ((ξ n).map (Gs n ω)) L
    have h' : ε < dBL ((ξ n).map fun w => ‖Gs n ω w‖) (L.map fun h : D => ‖h‖) := hω
    rw [e] at h'
    linarith
  have hA := tendsto_measure_genInv_le_of_dBL hSm hQC hbootS hα0 hα
  refine derivEstConsistent_projDerivEst_of_tendsto hθ₀ hr ?_ fun δ hδ =>
    tendsto_measure_mul_lt_genInv hSm hr ((tendsto_order.1 hα).2 1 one_pos) hαr hmom hδ
  refine tendsto_zero_of_eventually_le_ofReal fun η hη => ?_
  obtain ⟨M, hM⟩ := hO (η / 2) (half_pos hη)
  have hAM := (ENNReal.tendsto_nhds_zero.1 (hA M)) _ (ENNReal.ofReal_pos.2 (half_pos hη))
  filter_upwards [hM, hAM] with n hn hAn
  calc μ n {ω | genInv (fun x => ((ξ n).map fun w => ‖Gs n ω w‖).real (Iic x)) (1 - α n) <
        r n * ‖θc n ω - θ₀‖}
      ≤ μ n ({ω | genInv (fun x => ((ξ n).map fun w => ‖Gs n ω w‖).real (Iic x)) (1 - α n) ≤
          M} ∪ {ω | M < r n * ‖θc n ω - θ₀‖}) := by
        refine measure_mono fun ω hω => ?_
        by_cases h : genInv (fun x => ((ξ n).map fun w => ‖Gs n ω w‖).real (Iic x))
          (1 - α n) ≤ M
        · exact Or.inl h
        · exact Or.inr (lt_of_lt_of_le (not_le.1 h) (le_of_lt hω))
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hAn hn
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]

/-- **Non-vacuity of `derivEstConsistent_projDerivEst_bootQuantile`**, in Example 4.1 with
`d = 1` (`Λ = (−∞, 0]`, `θ₀ = 0` on the boundary, `φ'(h) = max{h, 0}`): data `x ∼ N(0, 1)`,
`r_n = n + 1`, centre `θ̃_n = x/(n + 1)`, bootstrap draws `G*_n = w ∼ N(0, 1)` (an exactly
consistent bootstrap for `G₀ ∼ N(0, 1)`), `α_n = 1/(n + 1)`; the threshold `κ̂_n` is the
`1 − 1/(n + 1)` quantile of `|N(0, 1)|`, which diverges while `κ̂_n/r_n → 0`. Every hypothesis
is discharged. The conditional law of the bootstrap draws does not depend on the data, so
`κ̂_n` is deterministic here: the example checks the quantile and rate hypotheses only, not a
data-dependent threshold. -/
theorem derivEstConsistent_projDerivEst_bootQuantile_example :
    DerivEstConsistent (fun _ : ℕ => gaussianReal 0 1)
      (fun n x h => projDerivEst (Iic (0 : ℝ)) ((n : ℝ) + 1)
        (genInv (fun t => ((gaussianReal 0 1).map fun w : ℝ => ‖w‖).real (Iic t))
          (1 - ((n : ℝ) + 1)⁻¹)) (x / ((n : ℝ) + 1)) h)
      (fun h => max h 0) univ := by
  have h := derivEstConsistent_projDerivEst_bootQuantile (D := ℝ) (Λ := Iic 0) (θ₀ := 0)
    (μ := fun _ : ℕ => gaussianReal 0 1) (ξ := fun _ : ℕ => gaussianReal 0 1)
    (W := fun _ => ℝ) self_mem_Iic (r := fun n => (n : ℝ) + 1)
    (Eventually.of_forall fun n => by positivity) (θc := fun n x => x / ((n : ℝ) + 1)) ?_
    (Gs := fun _ _ w => w) (Eventually.of_forall fun _ _ => aemeasurable_id)
    (L := gaussianReal 0 1) ?_
    (fun ε hε => tendsto_measure_dBL_map_id_self (gaussianReal 0 1) _ ε hε)
    (α := fun n => ((n : ℝ) + 1)⁻¹) (Eventually.of_forall fun n => by positivity)
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    ?_ ?_
  · rwa [infDist_convexTangentCone_Iic_zero] at h
  · intro η hη
    obtain ⟨K, hK, hKη⟩ := exists_isCompact_measure_compl_le_ofReal (gaussianReal 0 1) η hη
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨R, Eventually.of_forall fun n => le_trans (measure_mono ?_) hKη⟩
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    intro hxK
    have h1 := hR hxK
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : ((n : ℝ) + 1) * ‖x / ((n : ℝ) + 1) - 0‖ = ‖x‖ := by
      rw [sub_zero, norm_div, Real.norm_of_nonneg hn.le]
      field_simp
    rw [e] at hx
    linarith
  · intro C
    refine lt_of_lt_of_le (gaussianReal_pos_of_volume_ne_zero (s := Ioi |C|) (by simp))
      (measure_mono fun h (hh : |C| < h) => ?_)
    show C < ‖h‖
    rw [Real.norm_eq_abs]
    exact (le_abs_self C).trans_lt (hh.trans_le (le_abs_self h))
  · refine (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).congr fun n => ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · intro η hη
    refine ⟨1, Eventually.of_forall fun n => ?_⟩
    have hint : ∫⁻ w, ENNReal.ofReal (‖w‖ ^ 2) ∂gaussianReal 0 1 = ENNReal.ofReal 1 := by
      have h2 : Integrable (fun w : ℝ => ‖w‖ ^ 2) (gaussianReal 0 1) := by
        simpa using (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun w => by positivity)]
      congr 1
      simp only [Real.norm_eq_abs, sq_abs]
      simpa using integral_sq_gaussianReal 1
    simp only [Real.norm_eq_abs, sq_abs] at hint
    simp [hint]

end Remark41

section Polyhedron

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {ι : Type*}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **Remark 4.2 with a random threshold** (Fang and Santos (2019), p. 402, display (44)): the
estimated tangent cone (44) gives an estimator satisfying Assumption 4 when the deterministic
`κ_n` of `derivEstConsistent_polySelected` is replaced by a random `κ̂_n` with `κ̂_n → ∞` and
`κ̂_n/r_n → 0` in outer probability (as for the quantile choice (45),
`derivEstConsistent_polySelected_bootQuantile`). -/
theorem derivEstConsistent_polySelected_of_random [Finite ι] (ℓ : ι → StrongDual ℝ D)
    (b : ι → ℝ) {θ₀ : D} (hθ₀ : ∀ j, ℓ j θ₀ ≤ b j) {r : ℕ → ℝ} (hrinf : Tendsto r atTop atTop)
    {κ : ∀ n, Ω n → ℝ} (hκ : ∀ C : ℝ, Tendsto (fun n => μ n {ω | κ n ω ≤ C}) atTop (𝓝 0))
    (hκr : ∀ τ : ℝ, 0 < τ → Tendsto (fun n => μ n {ω | τ * r n < κ n ω}) atTop (𝓝 0))
    {θh : ∀ n, Ω n → D} (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      μ n {ω | M < r n * ‖θh n ω - θ₀‖} ≤ ENNReal.ofReal η)
    {σh : ∀ n, Ω n → ι → ℝ}
    (hσ : ∃ s > 0, ∃ S : ℝ, Tendsto (fun n => μ n {ω | ∃ j, σh n ω j < s ∨ S < σh n ω j})
      atTop (𝓝 0)) (D₀ : Set D) :
    DerivEstConsistent μ
      (fun n ω h => infDist h (polyCone ℓ (polySelected ℓ b (r n) (κ n ω) (θh n ω) (σh n ω))))
      (fun h => infDist h (polyCone ℓ (polyBinding ℓ b θ₀))) D₀ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨s, hs, S, hσS⟩ := hσ
  obtain ⟨C₀, hC₀⟩ := (Set.finite_range fun j => ‖ℓ j‖).bddAbove
  set C := max C₀ 0 with hCdef
  have hC : ∀ j, ‖ℓ j‖ ≤ C := fun j => (hC₀ ⟨j, rfl⟩).trans (le_max_left _ _)
  have hC0 : 0 ≤ C := le_max_right _ _
  have hbd : ∀ j (x : D) n, 0 < r n → |r n * ℓ j (x - θ₀)| ≤ C * (r n * ‖x - θ₀‖) := by
    intro j x n hrn
    rw [abs_mul, abs_of_pos hrn, ← Real.norm_eq_abs]
    calc r n * ‖ℓ j (x - θ₀)‖ ≤ r n * (‖ℓ j‖ * ‖x - θ₀‖) :=
          mul_le_mul_of_nonneg_left ((ℓ j).le_opNorm _) hrn.le
      _ ≤ r n * (C * ‖x - θ₀‖) := by gcongr; exact hC j
      _ = C * (r n * ‖x - θ₀‖) := by ring
  set S' := max S 1 with hS'
  have hS'0 : 0 < S' := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- the per-constraint upper rate for the threshold
  set τ : ι → ℝ := fun j => if ℓ j θ₀ = b j then 1 else (b j - ℓ j θ₀) / (2 * S') with hτ
  have hτ0 : ∀ j, 0 < τ j := fun j => by
    simp only [hτ]
    split_ifs with hj
    · exact one_pos
    · exact div_pos (sub_pos.2 (lt_of_le_of_ne (hθ₀ j) hj)) (mul_pos two_pos hS'0)
  refine derivEstConsistent_of_tendsto_measure_ne D₀ ?_
  refine tendsto_zero_of_eventually_le_ofReal fun η hη => ?_
  obtain ⟨M₀, hM₀⟩ := hO (η / 4) (by positivity)
  set M := max M₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ᶠ n in atTop, μ n {ω | M < r n * ‖θh n ω - θ₀‖} ≤ ENNReal.ofReal (η / 4) :=
    hM₀.mono fun n hn => by
      refine le_trans (measure_mono ?_) hn
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact lt_of_le_of_lt (le_max_left _ _) hω
  set K0 := C * M / s with hK0
  have hK00 : 0 ≤ K0 := div_nonneg (mul_nonneg hC0 hM0) hs.le
  have hev := fun (t : ℝ≥0∞) (ht : 0 < t) (f : ℕ → ℝ≥0∞) (hf : Tendsto f atTop (𝓝 0)) =>
    (ENNReal.tendsto_nhds_zero.1 hf) t ht
  have hσn := hev _ (ENNReal.ofReal_pos.2 (by positivity : 0 < η / 4)) _ hσS
  have hκn := hev _ (ENNReal.ofReal_pos.2 (by positivity : 0 < η / 4)) _ (hκ K0)
  have hsum : Tendsto (fun n => ∑ j, μ n {ω | τ j * r n < κ n ω}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => hκr (τ j) (hτ0 j)
  have hκrn := hev _ (ENNReal.ofReal_pos.2 (by positivity : 0 < η / 4)) _ hsum
  have hrinf' : ∀ j, ∀ᶠ n in atTop, ℓ j θ₀ ≠ b j → 2 * C * M / (b j - ℓ j θ₀) < r n :=
    fun j => (hrinf.eventually_gt_atTop _).mono fun _ hn _ => hn
  -- deterministic selection consistency on the good event
  have hsel : ∀ j, ∀ n, 0 < r n → (ℓ j θ₀ ≠ b j → 2 * C * M / (b j - ℓ j θ₀) < r n) →
      ∀ x : D, ∀ σ k : ℝ, r n * ‖x - θ₀‖ ≤ M → s ≤ σ → σ ≤ S → K0 < k → k ≤ τ j * r n →
      (-k ≤ r n * (ℓ j x - b j) / σ ↔ ℓ j θ₀ = b j) := by
    intro j n hrn hrM x σ k hx hsσ hσS' hk hkτ
    have hσ0 : 0 < σ := hs.trans_le hsσ
    by_cases hj : ℓ j θ₀ = b j
    · simp only [hj, iff_true]
      have e : r n * (ℓ j x - b j) = r n * ℓ j (x - θ₀) := by rw [map_sub, hj]
      rw [e, le_div_iff₀ hσ0]
      have h1 := neg_abs_le (r n * ℓ j (x - θ₀))
      have h2 := hbd j x n hrn
      have h3 : C * (r n * ‖x - θ₀‖) ≤ C * M := mul_le_mul_of_nonneg_left hx hC0
      have h4 : C * M ≤ k * s := by
        have := hk.le; rw [hK0, div_le_iff₀ hs] at this; exact this
      have h5 : k * s ≤ k * σ := mul_le_mul_of_nonneg_left hsσ (hK00.trans hk.le)
      linarith
    · have hg : 0 < b j - ℓ j θ₀ := sub_pos.2 (lt_of_le_of_ne (hθ₀ j) hj)
      simp only [hj, iff_false, not_le]
      rw [div_lt_iff₀ hσ0]
      have hτj : τ j = (b j - ℓ j θ₀) / (2 * S') := by simp only [hτ, hj, ite_false]
      have e : r n * (ℓ j x - b j) = -(r n * (b j - ℓ j θ₀)) + r n * ℓ j (x - θ₀) := by
        rw [map_sub]; ring
      have h1 := le_abs_self (r n * ℓ j (x - θ₀))
      have h2 := hbd j x n hrn
      have h3 : C * (r n * ‖x - θ₀‖) ≤ C * M := mul_le_mul_of_nonneg_left hx hC0
      have h4 : k * S' ≤ r n * (b j - ℓ j θ₀) / 2 := by
        rw [hτj] at hkτ
        have := mul_le_mul_of_nonneg_right hkτ hS'0.le
        have e2 : (b j - ℓ j θ₀) / (2 * S') * r n * S' = r n * (b j - ℓ j θ₀) / 2 := by
          field_simp
        linarith
      have h5 : C * M < r n * (b j - ℓ j θ₀) / 2 := by
        have := hrM hj
        rw [div_lt_iff₀ hg] at this
        linarith
      have h6 : k * σ ≤ k * S' :=
        mul_le_mul_of_nonneg_left (hσS'.trans (le_max_left _ _)) (hK00.trans hk.le)
      rw [e]
      linarith
  filter_upwards [hM, hσn, hκn, hκrn, hrinf.eventually_gt_atTop 0, eventually_all.2 hrinf']
    with n hMn hσn' hκn' hκrn' hrn hrMn
  calc μ n {ω | (fun h => infDist h (polyCone ℓ (polySelected ℓ b (r n) (κ n ω) (θh n ω)
        (σh n ω)))) ≠ fun h => infDist h (polyCone ℓ (polyBinding ℓ b θ₀))}
      ≤ μ n ((({ω | M < r n * ‖θh n ω - θ₀‖} ∪ {ω | ∃ j, σh n ω j < s ∨ S < σh n ω j}) ∪
          {ω | κ n ω ≤ K0}) ∪ ⋃ j, {ω | τ j * r n < κ n ω}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hc
        simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_lt, not_exists,
          not_le] at hc
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
        apply hω
        have : polySelected ℓ b (r n) (κ n ω) (θh n ω) (σh n ω) = polyBinding ℓ b θ₀ := by
          ext j
          exact hsel j n hrn (hrMn j) (θh n ω) (σh n ω j) (κ n ω) h1 (h2 j).1 (h2 j).2 h3
            (h4 j)
        rw [this]
    _ ≤ μ n {ω | M < r n * ‖θh n ω - θ₀‖} + μ n {ω | ∃ j, σh n ω j < s ∨ S < σh n ω j} +
          μ n {ω | κ n ω ≤ K0} + ∑ j, μ n {ω | τ j * r n < κ n ω} := by
        refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl)) (measure_iUnion_fintype_le _ _))
    _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) +
          ENNReal.ofReal (η / 4) := by gcongr
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Remark 4.2 with the quantile choice (45)** (Fang and Santos (2019), p. 403): the estimated
tangent cone (44) with `κ̂_n` the conditional `1 − α_n` quantile of a bootstrap statistic `S_n`
(in (45), `S_n = max_j r_n⟨a_j, θ̂_n − θ̂*_n⟩/σ̂_j`) gives an estimator satisfying Assumption 4,
provided the conditional law of `S_n` is consistent for a law `Q` with support unbounded above,
`0 < α_n → 0`, and (not stated in the paper) `α_n r_n² → ∞` with `E[S_n² | data] = O_P(1)`. -/
theorem derivEstConsistent_polySelected_bootQuantile [Finite ι] (ℓ : ι → StrongDual ℝ D)
    (b : ι → ℝ) {θ₀ : D} (hθ₀ : ∀ j, ℓ j θ₀ ≤ b j) {r : ℕ → ℝ} (hrinf : Tendsto r atTop atTop)
    {θh : ∀ n, Ω n → D} (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      μ n {ω | M < r n * ‖θh n ω - θ₀‖} ≤ ENNReal.ofReal η)
    {σh : ∀ n, Ω n → ι → ℝ}
    (hσ : ∃ s > 0, ∃ S : ℝ, Tendsto (fun n => μ n {ω | ∃ j, σh n ω j < s ∨ S < σh n ω j})
      atTop (𝓝 0))
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Sb : ∀ n, Ω n → W n → ℝ}
    (hSm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Sb n ω) (ξ n)) {Q : Measure ℝ}
    [IsProbabilityMeasure Q] (hQ : ∀ C : ℝ, 0 < Q (Ioi C))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Sb n ω)) Q}) atTop (𝓝 0))
    {α : ℕ → ℝ} (hα0 : ∀ᶠ n in atTop, 0 < α n) (hα : Tendsto α atTop (𝓝 0))
    (hαr : Tendsto (fun n => α n * r n ^ 2) atTop atTop)
    (hmom : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop, μ n {ω | ENNReal.ofReal M <
      ∫⁻ w, ENNReal.ofReal (Sb n ω w ^ 2) ∂ξ n} ≤ ENNReal.ofReal η) (D₀ : Set D) :
    DerivEstConsistent μ
      (fun n ω h => infDist h (polyCone ℓ (polySelected ℓ b (r n)
        (genInv (fun x => ((ξ n).map (Sb n ω)).real (Iic x)) (1 - α n)) (θh n ω) (σh n ω))))
      (fun h => infDist h (polyCone ℓ (polyBinding ℓ b θ₀))) D₀ :=
  derivEstConsistent_polySelected_of_random ℓ b hθ₀ hrinf
    (tendsto_measure_genInv_le_of_dBL hSm hQ hboot hα0 hα)
    (fun _ hτ => tendsto_measure_mul_lt_genInv hSm (hrinf.eventually_gt_atTop 0)
      ((tendsto_order.1 hα).2 1 one_pos) hαr hmom hτ) hO hσ D₀

end Polyhedron

section Example22

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The derivative estimator (28) of Example 2.2 with the bootstrap-quantile threshold**
(Fang and Santos (2019), p. 392: "we may set `κ_n` to equal the conditional `1 − α_n` quantile
of `‖G*_{b,n}‖`"): Assumption 4 holds for (28) with `κ̂_n` the conditional `1 − α_n` quantile of a
bootstrap statistic `S_n` (the paper: `S_n = ‖√n(b̂*_n − b̂_n)‖`), under the hypotheses of
`derivEstConsistent_intervalRegDerivEst_of_random` other than those on the threshold, and:
the conditional law of `S_n` is consistent for a law `Q` with support unbounded above,
`0 < α_n → 0`, `α_n r_n² → ∞`, and `E[S_n² | data]` is bounded in outer probability. The last
two are not stated in the paper. -/
theorem derivEstConsistent_intervalRegDerivEst_bootQuantile {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {zf : 𝒳 → F} {ylf yuf : 𝒳 → ℝ} (hzf : Measurable zf)
    (hylf : Measurable ylf) (hyuf : Measurable yuf) {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hw : Integrable (fun ω => intervalRegEnvelope zf ylf yuf (X 0 ω)) P)
    {B : Set F} {b₀ : F} (hb₀ : b₀ ∈ interior B) {r : ℕ → ℝ} {bh : ℕ → Ω → F}
    (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | M < r n * ‖bh n ω - b₀‖} ≤ ENNReal.ofReal η)
    (hrinf : Tendsto r atTop atTop) {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
    {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)] {S : ∀ n, Ω → W n → ℝ}
    (hSm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (S n ω) (ξ n)) {Q : Measure ℝ}
    [IsProbabilityMeasure Q] (hQ : ∀ C : ℝ, 0 < Q (Ioi C))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ε < dBL ((ξ n).map (S n ω)) Q}) atTop (𝓝 0))
    {α : ℕ → ℝ} (hα0 : ∀ᶠ n in atTop, 0 < α n) (hα : Tendsto α atTop (𝓝 0))
    (hαr : Tendsto (fun n => α n * r n ^ 2) atTop atTop)
    (hmom : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | ENNReal.ofReal M < ∫⁻ w, ENNReal.ofReal (S n ω w ^ 2) ∂ξ n} ≤ ENNReal.ofReal η) :
    DerivEstConsistent (fun _ : ℕ => P)
      (fun n ω h => intervalRegDerivEst (fun i => zf (X i ω)) (fun i => ylf (X i ω))
        (fun i => yuf (X i ω)) B n
        (genInv (fun x => ((ξ n).map (S n ω)).real (Iic x)) (1 - α n)) (r n) (bh n ω) h)
      (intervalRegFullDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
        (fun ω => yuf (X 0 ω)) B b₀)
      ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
        Set (F × LInf B)) :=
  derivEstConsistent_intervalRegDerivEst_of_random hzf hylf hyuf hX hind hid hw hb₀ hO hrinf
    (tendsto_measure_genInv_le_of_dBL (μ := fun _ => P) hSm hQ hboot hα0 hα)
    (fun _ hτ => tendsto_measure_mul_lt_genInv (μ := fun _ => P) hSm
      (hrinf.eventually_gt_atTop 0) ((tendsto_order.1 hα).2 1 one_pos) hαr hmom hτ)

end Example22

end EmpiricalProcess
