/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosIntervalDonsker
import EmpiricalProcess.Literature.FangSantosEfronPretest

/-!
# Fang and Santos (2019), Example 2.2: linearisation of `b̂_n`, its bootstrap, and Theorem 3.3

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Example 2.2 (pp. 382, 385, 392, 397) and Theorem 3.3 (pp. 394–395);
Supplementary Appendix, §S.4.2: Assumption S.2 (p. 29), Lemma S.4.3 (p. 29, proof pp. 31–32,
display (S.148)) and Lemma S.4.4 (p. 30, proof pp. 32–34).

## Setting

An i.i.d. sample `y ∈ 𝒳ⁿ` from `P`, with regressor `Z = zf(x) ∈ ℝ^{d_z}`
(`EuclideanSpace ℝ (Fin d)`) and bounds `Y_l = ylf(x)`, `Y_u = yuf(x)`. With
`Σ = E[ZZ']`, `Σ̂_n = ∑ ZᵢZᵢ'/n` (`regGram`, `regSampleGram`), the parameter and estimator are
`θ₀ = (Σ⁻¹p, ψ₀)` and `θ̂_n = (Σ̂_n⁻¹p, ψ̂_n)` in `ℝ^{d_z} × ℓ^∞(B)` (`intervalRegCoef`,
`intervalRegSampleCrit`, `intervalRegEstimator`; `Σ̂_n⁻¹` is the nonsingular inverse, `0` when
`Σ̂_n` is singular). The Efron bootstrap is `θ̂*_n = θ̂_n(y ∘ I)` for resampling indices `I`
uniform on `Fin n → Fin n` (the paper's multinomial weights `W_{ni}`). The class
`𝓕 = {z_j z_k} ∪ {f_b : b ∈ B}` is `intervalRegClass`, and
`A(z) = (−Σ⁻¹M(z)Σ⁻¹p, b ↦ z(f_b))` (`intervalRegLinear`), `M(z) = (z(z_j z_k))_{j,k}`.

## Main results

* `exists_norm_smul_ringInverse_sub_add_le`, `exists_norm_intervalRegCoef_remainder_le` — the
  second-order expansion of the inverse at a unit: `s((S + M/s)⁻¹ − S⁻¹)p + S⁻¹MS⁻¹p =
  O(‖M‖²/s)`. This is the (Fréchet, hence Hadamard) derivative of matrix inversion that the
  paper takes from Henderson and Searle (1981) for the Moore–Penrose inverse.
* `tendsto_measure_intervalRegEstimator_sub_linear` — **`hlin` for Example 2.2**:
  `√n(θ̂_n − θ₀) = A(𝔾ₙ) + o_P(1)` (display (S.148) and Lemma S.4.3); the `ψ`-component is exact.
* `tendsto_measure_dBL_intervalRegEstimator_efron` — **the bootstrap half of Lemma S.4.4**
  (Assumption 3 (ii)): `√n(θ̂*_n − θ̂_n) = A(Ĝₙ) + o_P(1)` conditionally (the remainder `hrem`
  is derived), so the conditional law of `√n(θ̂*_n − θ̂_n)` is consistent for the law of `A(𝔾)`.
* `derivEstConsistent_intervalRegDerivEst_pi` — Assumption 4 for the estimator (28) on
  `(𝒳ⁿ, Pⁿ)`, transported from the sequence space.
* `isPointwiseMeasurable_intervalRegClass`, `exists_envelope_intervalRegClass`,
  `ae_mem_evalContSubmodule_intervalRegClass`, `exists_isCompact_map_intervalRegLinear_compl_le`
  — the measurability, envelope and support (`G_ψ ∈ C(B)` a.s.) conditions.
* `intervalRegression_rejection_local_efron` — **Theorem 3.3 (display (32)) for Example 2.2
  with the Efron bootstrap and the derivative estimator (28), every hypothesis derived from
  Assumption S.2, the path (29) and the paper's remaining assumptions**.
* Non-vacuity: `intervalRegression_rejection_local_efron_example` (`Z = x ∼ N(λ/√n, 1)`,
  `Y_l = Y_u = 1`, `d_z = 1`; the limit law `N(λ, 1)` is identified, so the conclusion is
  explicit). It is an `ℓ^∞` instance of Theorem 3.3 along the path (29) with every hypothesis
  discharged. Its derivative `φ'` is linear (the identified set is a point), so no kink is
  exercised.
* Tools: `tendsto_measure_lt_of_le_mul_sq_div`, `tendsto_measure_cond_lt_of_le_mul_sq_div`
  (remainders of order `X²/s` with `X = O_P(1)`), `exists_tendsto_measure_cond_norm_gt_of_dBL`
  (bootstrap consistency gives conditional `O_P(1)`), `linfPrecompCLM`,
  `HadamardDirDiff.univ_of_mem_nhds`, `IsDonsker.isTight_of_weakConv_pi`.

## Relation to the paper

* Assumption S.2 (i) asks `E[(Y_u² + Y_l²)(1 + ‖Z‖²)] ∨ E‖Z‖⁴ < ∞`. Used here: `E‖Z‖⁴ < ∞` and
  `E[‖Z‖²(|Y_l| + |Y_u − Y_l|)²] < ∞`, which S.2 (i) implies. S.2 (ii) (`E[ZZ']` invertible) is
  `hS`; S.2 (iii) asks `B` compact with `b₀` interior; here `B` need only be bounded. `d_z ≥ 1`.
  `Y_l ≤ Y_u` is not used.
* The paper's proof of Lemma S.4.4 applies the functional delta method and its bootstrap
  version to the Moore–Penrose inverse. Here the expansion of the inverse is used directly;
  `Σ̂*_n − Σ̂_n = n^{-1/2}Ĝₙ(z_j z_k)` is conditionally `O_P(1)` by the bootstrap Donsker theorem
  (`tendsto_measure_dBL_bootLawLInf_pi`), which is the conditional consistency of `Σ̂*_n`.
* `φ(b, ψ) = ψ(b)` is taken on all of `ℝ^{d_z} × ℓ^∞(B)` (`0` off `b ∈ B`, as in (S.142)), so
  `b̂_n ∉ B` needs no separate treatment.
* Assumption 5 (ii) is derived from the pathwise-derivative condition `hpd`
  (`HadamardDirDiff.rejection_local_of_qmdPath_of_empProcLInf`), which also fixes `θ'`;
  of Assumption 5 (i) only `θ' ∈ D₀` is used, since (32) does not involve the local
  parameters. The Donsker limit `ν` is named by the hypothesis `hν`
  (it exists by `IsDonsker.exists_weakConv_pi`), and the Borel structure of
  `ℝ^{d_z} × ℓ^∞(B)` is an instance argument, as in `Literature/FangSantosDerivEstimator.lean`.
* The threshold `κ_n` is deterministic; the paper's quantile choice for Example 2.2 (the
  conditional `1 − α_n` quantile of `‖G*_{b,n}‖`) is treated in
  `Literature/FangSantosQuantileThreshold.lean`
  (`derivEstConsistent_intervalRegDerivEst_bootQuantile`), under added sufficient conditions
  (`α_n r_n² → ∞`, conditional second moments `O_P(1)`, unbounded limit support).
* Corollary 3.2 for Example 2.2 is `intervalRegression_limsup_rejection_local_le_efron` in
  `Literature/FangSantosIntervalConvex.lean`. Not formalized: the estimation of the critical
  value `c*` (p. 397; Supplementary Appendix p. 31), whose definition takes a supremum over sets
  `A`; the Supplementary Appendix (p. 31) only says that a consistent estimator of `c*` may be
  obtained by appropriately modifying the estimator (28).

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open ZEstimator (linfEval evalContSubmodule linfEval_apply_of_mem norm_linfEval_le)
open scoped ENNReal NNReal

section InverseExpansion

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [HasSummableGeomSeries R]

/-- **Second-order expansion of the inverse at a unit, scaled**: there are `C ≥ 0` and `δ > 0`
with `‖s((u + Δ/s)⁻¹ − u⁻¹) + u⁻¹Δu⁻¹‖ ≤ C‖Δ‖²/s` whenever `s > 0` and `‖Δ‖ < sδ`
(`Ring.inverse` is the inverse on units and `0` elsewhere). From
`NormedRing.inverse_add_norm_diff_second_order`. -/
theorem exists_norm_smul_ringInverse_sub_add_le (u : Rˣ) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ s : ℝ, 0 < s → ∀ Δ : R, ‖Δ‖ < s * δ →
      ‖s • (Ring.inverse (↑u + s⁻¹ • Δ) - ↑u⁻¹) + ↑u⁻¹ * Δ * ↑u⁻¹‖ ≤ C * ‖Δ‖ ^ 2 / s := by
  obtain ⟨c, hc⟩ := (NormedRing.inverse_add_norm_diff_second_order u).bound
  obtain ⟨δ, hδ, hδc⟩ := Metric.eventually_nhds_iff.1 hc
  refine ⟨max c 0, δ, le_max_right _ _, hδ, fun s hs Δ hΔ => ?_⟩
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  have hh : dist (s⁻¹ • Δ) 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hsi, inv_mul_lt_iff₀ hs]
    exact hΔ
  have key := hδc hh
  have he : s • (Ring.inverse (↑u + s⁻¹ • Δ) - ↑u⁻¹) + ↑u⁻¹ * Δ * ↑u⁻¹ =
      s • (Ring.inverse (↑u + s⁻¹ • Δ) - ↑u⁻¹ + ↑u⁻¹ * (s⁻¹ • Δ) * ↑u⁻¹) := by
    rw [mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have hn : ‖s⁻¹ • Δ‖ = s⁻¹ * ‖Δ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsi]
  calc s * ‖Ring.inverse (↑u + s⁻¹ • Δ) - ↑u⁻¹ + ↑u⁻¹ * (s⁻¹ • Δ) * ↑u⁻¹‖
      ≤ s * (c * ‖‖s⁻¹ • Δ‖ ^ 2‖) := mul_le_mul_of_nonneg_left key hs.le
    _ ≤ s * (max c 0 * (s⁻¹ * ‖Δ‖) ^ 2) := by
        rw [norm_pow, norm_norm, hn]
        gcongr
        exact le_max_left _ _
    _ = max c 0 * ‖Δ‖ ^ 2 / s := by field_simp

end InverseExpansion

section Remainders

/-- `ENNReal` form of a real `ε`-criterion for convergence to `0`. -/
private theorem tendsto_zero_of_eventually_le_ofReal' {u : ℕ → ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal ε) :
    Tendsto u atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  filter_upwards [h r (ENNReal.ofReal_pos.1 hr0)] with n hn
  exact hn.trans hrε.le

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **A remainder of order `X²/s` vanishes in outer probability** when `X = O_P(1)` and
`s_n → ∞`: if `R_n ≤ C X_n²/s_n` whenever `X_n < s_n δ`, then `μ_n*(R_n > ε) → 0`. -/
theorem tendsto_measure_lt_of_le_mul_sq_div {X R : ∀ n, Ω n → ℝ} {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) {C δ : ℝ} (hδ : 0 < δ) (hX0 : ∀ n ω, 0 ≤ X n ω)
    (hR : ∀ n ω, 0 < s n → X n ω < s n * δ → R n ω ≤ C * X n ω ^ 2 / s n)
    (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop, μ n {ω | M < X n ω} ≤ ENNReal.ofReal η) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < R n ω}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_zero_of_eventually_le_ofReal' fun η hη => ?_
  obtain ⟨M, hM⟩ := hO η hη
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  filter_upwards [hM, hs.eventually_gt_atTop (M' / δ),
    hs.eventually_gt_atTop (|C| * M' ^ 2 / ε), hs.eventually_gt_atTop 0] with n hn h1 h2 h3
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  change ε < R n ω at hω
  show M < X n ω
  by_contra hle
  push Not at hle
  have hXM : X n ω ≤ M' := hle.trans (le_max_left _ _)
  have hXs : X n ω < s n * δ := by
    rw [div_lt_iff₀ hδ] at h1
    linarith
  have hb := hR n ω h3 hXs
  have hsq : X n ω ^ 2 ≤ M' ^ 2 := pow_le_pow_left₀ (hX0 n ω) hXM 2
  have hC : C * X n ω ^ 2 ≤ |C| * M' ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsq (abs_nonneg C))
  have h4 : |C| * M' ^ 2 / s n < ε := by
    rw [div_lt_iff₀ h3]
    rw [div_lt_iff₀ hε] at h2
    linarith
  have h5 : C * X n ω ^ 2 / s n ≤ |C| * M' ^ 2 / s n := div_le_div_of_nonneg_right hC h3.le
  linarith

variable {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}

/-- **Conditional form**: if `R_n(ω, w) ≤ C (X_n(ω) + Y_n(ω, w))²/s_n` whenever
`X_n + Y_n < s_n δ`, with `X_n = O_P(1)` (outer `μ_n`-probability) and `Y_n` conditionally
`O_P(1)` (given `ω`, under `ξ_n`) in outer `μ_n`-probability, then `R_n → 0` conditionally in
outer probability. -/
theorem tendsto_measure_cond_lt_of_le_mul_sq_div {X : ∀ n, Ω n → ℝ} {Y R : ∀ n, Ω n → W n → ℝ}
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {C δ : ℝ} (hδ : 0 < δ) (hX0 : ∀ n ω, 0 ≤ X n ω)
    (hY0 : ∀ n ω w, 0 ≤ Y n ω w)
    (hR : ∀ n ω w, 0 < s n → X n ω + Y n ω w < s n * δ →
      R n ω w ≤ C * (X n ω + Y n ω w) ^ 2 / s n)
    (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop, μ n {ω | M < X n ω} ≤ ENNReal.ofReal η)
    (hOY : ∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun n => μ n {ω | ENNReal.ofReal η <
      ξ n {w | M < Y n ω w}}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {ω | ENNReal.ofReal η <
      ξ n {w | ε < R n ω w}}) atTop (𝓝 0) := by
  intro ε hε η hη
  refine tendsto_zero_of_eventually_le_ofReal' fun θ hθ => ?_
  obtain ⟨M1, hM1⟩ := hO (θ / 2) (by positivity)
  obtain ⟨M2, hM2⟩ := hOY η hη
  set M' := max M1 0 + max M2 0 with hM'
  have hM'0 : 0 ≤ M' := by positivity
  have hY2 := (ENNReal.tendsto_nhds_zero.1 hM2) (ENNReal.ofReal (θ / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [hM1, hY2, hs.eventually_gt_atTop (M' / δ),
    hs.eventually_gt_atTop (|C| * M' ^ 2 / ε), hs.eventually_gt_atTop 0] with n hn1 hn2 h1 h2 h3
  calc μ n {ω | ENNReal.ofReal η < ξ n {w | ε < R n ω w}}
      ≤ μ n ({ω | M1 < X n ω} ∪ {ω | ENNReal.ofReal η < ξ n {w | M2 < Y n ω w}}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hc
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
        obtain ⟨hX, hξ⟩ := hc
        have hsub : {w | ε < R n ω w} ⊆ {w | M2 < Y n ω w} := by
          intro w (hw : ε < R n ω w)
          show M2 < Y n ω w
          by_contra hYle
          push Not at hYle
          have hXY : X n ω + Y n ω w ≤ M' := add_le_add (hX.trans (le_max_left _ _))
            (hYle.trans (le_max_left _ _))
          have hXYs : X n ω + Y n ω w < s n * δ := by
            rw [div_lt_iff₀ hδ] at h1
            linarith
          have hb := hR n ω w h3 hXYs
          have hsq : (X n ω + Y n ω w) ^ 2 ≤ M' ^ 2 :=
            pow_le_pow_left₀ (add_nonneg (hX0 n ω) (hY0 n ω w)) hXY 2
          have hC : C * (X n ω + Y n ω w) ^ 2 ≤ |C| * M' ^ 2 :=
            (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hsq (abs_nonneg C))
          have h4 : |C| * M' ^ 2 / s n < ε := by
            rw [div_lt_iff₀ h3]
            rw [div_lt_iff₀ hε] at h2
            linarith
          have h5 : C * (X n ω + Y n ω w) ^ 2 / s n ≤ |C| * M' ^ 2 / s n :=
            div_le_div_of_nonneg_right hC h3.le
          linarith
        exact absurd ((measure_mono hsub).trans hξ) (not_le.2 hω)
    _ ≤ μ n {ω | M1 < X n ω} + μ n {ω | ENNReal.ofReal η < ξ n {w | M2 < Y n ω w}} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (θ / 2) + ENNReal.ofReal (θ / 2) := add_le_add hn1 hn2
    _ = ENNReal.ofReal θ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end Remainders

section CondBounded

variable {Ω W : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (W n)]
  {μ : ∀ n, Measure (Ω n)} {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]
  {D : Type*} [SeminormedAddCommGroup D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- **Bootstrap consistency gives conditional boundedness in probability**: if the
conditional laws `ξ_n ∘ G_n(ω, ·)⁻¹` converge to a probability law `ν` in bounded Lipschitz
distance, in outer `μ_n`-probability, then for every `η > 0` there is `M` with
`μ_n*(ξ_n(‖G_n‖ > M) > η) → 0`. -/
theorem exists_tendsto_measure_cond_norm_gt_of_dBL {ν : Measure D} [IsProbabilityMeasure ν]
    {G : ∀ n, Ω n → W n → D} (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (G n ω) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (G n ω)) ν}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, Tendsto (fun n => μ n {ω | ENNReal.ofReal η < ξ n {w | M < ‖G n ω w‖}}) atTop
      (𝓝 0) := by
  obtain ⟨M0, hM0⟩ := EmpiricalProcess.WeakConv.exists_eventually_measure_norm_gt_le
    (weakConv_id_of_eq ν) (half_pos hη)
  obtain ⟨-, hN⟩ := hM0.exists
  set f : D → ℝ := fun x => min 1 (max 0 (‖x‖ - M0)) with hfdef
  have hfBL : f ∈ BL1 D := by
    refine ⟨fun x => ?_, ?_⟩
    · rw [abs_le]; constructor
      · exact le_min (by norm_num) (le_max_left _ _) |>.trans' (by norm_num)
      · exact min_le_left _ _
    · have hl : LipschitzWith 1 fun x : D => ‖x‖ - M0 := LipschitzWith.of_dist_le_mul
        fun x y => by
          rw [Real.dist_eq, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul, dist_eq_norm]
          exact abs_norm_sub_norm_le x y
      exact (hl.const_max 0).const_min 1
  have hfc : Continuous f := hfBL.2.continuous
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_min zero_le_one (le_max_left _ _)
  have hf1 : ∀ x, f x ≤ 1 := fun x => min_le_left _ _
  refine ⟨M0 + 1, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hboot (η / 2)
    (half_pos hη)) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hGm] with n hn
  refine measure_mono ?_
  intro ω hω
  change ENNReal.ofReal η < _ at hω
  show η / 2 < dBL ((ξ n).map (G n ω)) ν
  have : IsProbabilityMeasure ((ξ n).map (G n ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hn ω)).2 inferInstance
  have hint : ∀ (m : Measure D) [IsProbabilityMeasure m], Integrable f m := fun m _ =>
    Integrable.of_bound hfc.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
  -- `ν`-side: `∫ f dν ≤ ν(‖x‖ > M0) ≤ η/2`
  have hν : ∫ x, f x ∂ν ≤ η / 2 := by
    have hle : ∀ x, f x ≤ {x : D | M0 < ‖x‖}.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      by_cases hx : M0 < ‖x‖
      · rw [indicator_of_mem (show x ∈ {x : D | M0 < ‖x‖} from hx)]; exact hf1 x
      · rw [indicator_of_notMem (show x ∉ {x : D | M0 < ‖x‖} from hx)]
        push Not at hx
        rw [hfdef]
        simp only
        rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    have hm : MeasurableSet {x : D | M0 < ‖x‖} := measurableSet_lt measurable_const
      continuous_norm.measurable
    calc ∫ x, f x ∂ν ≤ ∫ x, {x : D | M0 < ‖x‖}.indicator (fun _ => (1 : ℝ)) x ∂ν :=
          integral_mono (hint ν) ((integrable_const 1).indicator hm) hle
      _ = ν.real {x : D | M0 < ‖x‖} := integral_indicator_one hm
      _ ≤ η / 2 := by
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) hN
  -- `ξ`-side: `ξ(‖G‖ > M0 + 1) ≤ ∫ f d(law of G)`
  have hξ : η < ∫ x, f x ∂((ξ n).map (G n ω)) := by
    have hm : MeasurableSet {x : D | M0 + 1 < ‖x‖} := measurableSet_lt measurable_const
      continuous_norm.measurable
    have hle : ∀ x, {x : D | M0 + 1 < ‖x‖}.indicator (fun _ => (1 : ℝ)) x ≤ f x := by
      intro x
      by_cases hx : M0 + 1 < ‖x‖
      · rw [indicator_of_mem (show x ∈ {x : D | M0 + 1 < ‖x‖} from hx)]
        exact le_of_eq (by
          rw [hfdef]; simp only
          rw [max_eq_right (by linarith), min_eq_left (by linarith)])
      · rw [indicator_of_notMem (show x ∉ {x : D | M0 + 1 < ‖x‖} from hx)]; exact hf0 x
    have h1 : ((ξ n).map (G n ω)).real {x : D | M0 + 1 < ‖x‖} =
        (ξ n {w | M0 + 1 < ‖G n ω w‖}).toReal := by
      rw [Measure.real, Measure.map_apply_of_aemeasurable (hn ω) hm]
      rfl
    have h2 : η < (ξ n {w | M0 + 1 < ‖G n ω w‖}).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hη.le (measure_ne_top _ _)).1 hω
    calc η < ((ξ n).map (G n ω)).real {x : D | M0 + 1 < ‖x‖} := by rw [h1]; exact h2
      _ = ∫ x, {x : D | M0 + 1 < ‖x‖}.indicator (fun _ => (1 : ℝ)) x ∂((ξ n).map (G n ω)) :=
          (integral_indicator_one hm).symm
      _ ≤ ∫ x, f x ∂((ξ n).map (G n ω)) :=
          integral_mono ((integrable_const 1).indicator hm) (hint _) hle
  have hd := abs_integral_sub_le_dBL (μ := (ξ n).map (G n ω)) (ν := ν) hfBL
  have := le_abs_self (∫ x, f x ∂((ξ n).map (G n ω)) - ∫ x, f x ∂ν)
  linarith

end CondBounded

section LInfPrecomp

/-- Precomposition `z ↦ z ∘ g` as a continuous linear map `ℓ^∞(α) → ℓ^∞(β)` (of norm at most
`1`). -/
noncomputable def linfPrecompCLM {α β : Type*} (g : β → α) : LInf α →L[ℝ] LInf β :=
  LinearMap.mkContinuous
    { toFun := fun z => ⟨fun b => z (g b), memℓp_infty_iff.2 ⟨‖z‖, by
        rintro _ ⟨b, rfl⟩
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero z (g b)⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun z => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg z) fun b =>
      lp.norm_apply_le_norm ENNReal.top_ne_zero z (g b)

@[simp]
theorem linfPrecompCLM_apply {α β : Type*} (g : β → α) (z : LInf α) (b : β) :
    linfPrecompCLM g z b = z (g b) := rfl

end LInfPrecomp

section Definitions

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}

/-- The class `𝓕 = {z ↦ z_j z_k} ∪ {(y_l, y_u, z) ↦ b'z y_l + max{b'z, 0}(y_u − y_l) : b ∈ B}`
of Example 2.2 (`isDonsker_intervalRegClass`). -/
noncomputable def intervalRegClass (zf : 𝒳 → EuclideanSpace ℝ (Fin d)) (ylf yuf : 𝒳 → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) : Set (𝒳 → ℝ) :=
  regProductClass zf ∪ (fun b => intervalRegIntegrand zf ylf yuf b) '' B

variable {zf : 𝒳 → EuclideanSpace ℝ (Fin d)} {ylf yuf : 𝒳 → ℝ}
  {B : Set (EuclideanSpace ℝ (Fin d))}

omit [MeasurableSpace 𝒳] in
theorem regProd_mem_intervalRegClass (j k : Fin d) :
    (fun x => zf x j * zf x k) ∈ intervalRegClass zf ylf yuf B := Or.inl ⟨(j, k), rfl⟩

omit [MeasurableSpace 𝒳] in
theorem intervalRegIntegrand_mem_intervalRegClass {b : EuclideanSpace ℝ (Fin d)} (hb : b ∈ B) :
    intervalRegIntegrand zf ylf yuf b ∈ intervalRegClass zf ylf yuf B := Or.inr ⟨b, hb, rfl⟩

variable (zf ylf yuf B)

/-- The sample second-moment matrix `Σ̂_n = ∑ ZᵢZᵢ'/n` (Fang and Santos (2019), p. 385). -/
noncomputable def regSampleGram {n : ℕ} (y : Fin n → 𝒳) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k => (n : ℝ)⁻¹ * ∑ i, zf (y i) j * zf (y i) k

/-- The second-moment matrix `E[ZZ']`. -/
noncomputable def regGram (P : Measure 𝒳) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k => ∫ x, zf x j * zf x k ∂P

/-- `b(S) = S⁻¹p` (the nonsingular inverse; `0` when `S` is singular): `b₀ = (E[ZZ'])⁻¹p` and
`b̂_n = Σ̂_n⁻¹p` of Fang and Santos (2019), pp. 382 and 385. -/
noncomputable def intervalRegCoef (S : Matrix (Fin d) (Fin d) ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ p

/-- The sample criterion `ψ̂_n(b) = n⁻¹ ∑ [b'Zᵢ Y_{l,i} + max{b'Zᵢ, 0}(Y_{u,i} − Y_{l,i})]` on a
bounded `B`, as an element of `ℓ^∞(B)` (Fang and Santos (2019), p. 385). -/
noncomputable def intervalRegSampleCrit (hB : Bornology.IsBounded B) {n : ℕ} (y : Fin n → 𝒳) :
    LInf B :=
  ⟨fun b => (n : ℝ)⁻¹ * ∑ i, intervalRegIntegrand zf ylf yuf b (y i), by
    obtain ⟨R, hR⟩ := hB.subset_closedBall 0
    refine memℓp_infty_iff.2 ⟨R * ((n : ℝ)⁻¹ * ∑ i, intervalRegEnvelope zf ylf yuf (y i)), ?_⟩
    rintro _ ⟨b, rfl⟩
    have hb : ‖(b : EuclideanSpace ℝ (Fin d))‖ ≤ R := by simpa using hR b.2
    show |(n : ℝ)⁻¹ * ∑ i, intervalRegIntegrand zf ylf yuf b (y i)| ≤ _
    calc |(n : ℝ)⁻¹ * ∑ i, intervalRegIntegrand zf ylf yuf b (y i)|
        = (n : ℝ)⁻¹ * |∑ i, intervalRegIntegrand zf ylf yuf b (y i)| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
      _ ≤ (n : ℝ)⁻¹ * ∑ i, R * intervalRegEnvelope zf ylf yuf (y i) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact (abs_intervalRegIntegrand_le _ _).trans
            (mul_le_mul_of_nonneg_right hb (intervalRegEnvelope_nonneg _))
      _ = R * ((n : ℝ)⁻¹ * ∑ i, intervalRegEnvelope zf ylf yuf (y i)) := by
          rw [← Finset.mul_sum]; ring⟩

omit [MeasurableSpace 𝒳] in
theorem intervalRegSampleCrit_apply (hB : Bornology.IsBounded B) {n : ℕ} (y : Fin n → 𝒳)
    (b : B) :
    intervalRegSampleCrit zf ylf yuf B hB y b =
      (n : ℝ)⁻¹ * ∑ i, intervalRegIntegrand zf ylf yuf b (y i) := rfl

/-- The estimator `θ̂_n = (b̂_n, ψ̂_n)` of Example 2.2 (Fang and Santos (2019), p. 385). -/
noncomputable def intervalRegEstimator (hB : Bornology.IsBounded B) (p : EuclideanSpace ℝ (Fin d))
    {n : ℕ} (y : Fin n → 𝒳) : EuclideanSpace ℝ (Fin d) × LInf B :=
  (intervalRegCoef (regSampleGram zf y) p, intervalRegSampleCrit zf ylf yuf B hB y)

/-- Matrices as operators on `ℝ^d`, as a continuous linear map. -/
noncomputable def matrixOpCLM (d : ℕ) :
    (Fin d → Fin d → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of m)
      map_add' := fun m m' => by rw [← map_add]; rfl
      map_smul' := fun c m => by simp only [RingHom.id_apply]; rw [← map_smul]; rfl }

/-- The evaluations `z ↦ (z(z_j z_k))_{j,k}` on `ℓ^∞(𝓕)`. -/
noncomputable def regProductEval :
    LInf (intervalRegClass zf ylf yuf B) →L[ℝ] (Fin d → Fin d → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun k =>
    lp.evalCLM ℝ (fun _ : intervalRegClass zf ylf yuf B => ℝ) ∞
      ⟨_, regProd_mem_intervalRegClass j k⟩

/-- The `b`-component of the derivative: `z ↦ −S⁻¹ M(z) S⁻¹p`, with `M(z)` the matrix of the
values of `z` at the products `z_j z_k`. -/
noncomputable def intervalRegCoefDeriv (S : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    LInf (intervalRegClass zf ylf yuf B) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((-(Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹)).comp
    (ContinuousLinearMap.apply ℝ _ (intervalRegCoef S p))).comp
    ((matrixOpCLM d).comp (regProductEval zf ylf yuf B))

/-- **The linear map `A` of Example 2.2**: `A(z) = (−S⁻¹ M(z) S⁻¹p, b ↦ z(f_b))` from
`ℓ^∞(𝓕)` to `ℝ^{d_z} × ℓ^∞(B)`; with `S = E[ZZ']`, `√n(θ̂_n − θ₀) = A(𝔾ₙ) + o_P(1)`. -/
noncomputable def intervalRegLinear (S : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    LInf (intervalRegClass zf ylf yuf B) →L[ℝ] EuclideanSpace ℝ (Fin d) × LInf B :=
  (intervalRegCoefDeriv zf ylf yuf B S p).prod (linfPrecompCLM fun b : B =>
    (⟨intervalRegIntegrand zf ylf yuf b, intervalRegIntegrand_mem_intervalRegClass b.2⟩ :
      intervalRegClass zf ylf yuf B))

end Definitions

section Algebra

variable {d : ℕ}

theorem toEuclideanCLM_nonsing_inv (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ = Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℝ) S) := by
  rw [Matrix.nonsing_inv_eq_ringInverse, map_ringInverse]

/-- **The remainder of the linearisation of `S ↦ S⁻¹p`** (the Hadamard, indeed Fréchet,
derivative of matrix inversion used in the Supplementary Appendix, p. 32): for an invertible
`S` there are `C ≥ 0`, `δ > 0` with
`‖s(b(S + M/s) − b(S)) + S⁻¹MS⁻¹p‖ ≤ C‖M‖²/s` whenever `s > 0` and `‖M‖ < sδ` (operator
norms). -/
theorem exists_norm_intervalRegCoef_remainder_le {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S)
    (p : EuclideanSpace ℝ (Fin d)) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ s : ℝ, 0 < s → ∀ M : Matrix (Fin d) (Fin d) ℝ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ < s * δ →
      ‖s • (intervalRegCoef (S + s⁻¹ • M) p - intervalRegCoef S p) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
          (Matrix.toEuclideanCLM (𝕜 := ℝ) M (intervalRegCoef S p))‖ ≤
        C * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 / s := by
  set u := (hS.map (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ))).unit with hudef
  have hu : (u : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) S := IsUnit.unit_spec _
  obtain ⟨C, δ, hC, hδ, h⟩ := exists_norm_smul_ringInverse_sub_add_le u
  refine ⟨C * ‖p‖, δ, by positivity, hδ, fun s hs M hM => ?_⟩
  have hinv : Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ = ↑u⁻¹ := by
    rw [toEuclideanCLM_nonsing_inv, ← hu, Ring.inverse_unit]
  have h2 : Matrix.toEuclideanCLM (𝕜 := ℝ) (S + s⁻¹ • M)⁻¹ =
      Ring.inverse (↑u + s⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
    rw [toEuclideanCLM_nonsing_inv, map_add, map_smul, hu]
  have he : s • (intervalRegCoef (S + s⁻¹ • M) p - intervalRegCoef S p) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M (intervalRegCoef S p)) =
      (s • (Ring.inverse (↑u + s⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) M) - ↑u⁻¹) +
        ↑u⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) M * ↑u⁻¹) p := by
    unfold intervalRegCoef
    rw [h2, hinv]
    simp only [add_apply, smul_apply, sub_apply]
    rfl
  rw [he]
  calc _ ≤ ‖s • (Ring.inverse (↑u + s⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) M) - ↑u⁻¹) +
        ↑u⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) M * ↑u⁻¹‖ * ‖p‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 / s * ‖p‖ :=
        mul_le_mul_of_nonneg_right (h s hs _ hM) (norm_nonneg p)
    _ = C * ‖p‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 / s := by ring

end Algebra

section Identities

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ} {zf : 𝒳 → EuclideanSpace ℝ (Fin d)}
  {ylf yuf : 𝒳 → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}

theorem inv_mul_sum_eq_add_inv_sqrt_mul (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ) (c : ℝ) :
    (n : ℝ)⁻¹ * ∑ i, a i = c + (Real.sqrt n)⁻¹ * ((Real.sqrt n)⁻¹ * ∑ i, (a i - c)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  rw [← mul_assoc, ← mul_inv, key, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- `Σ̂_n = E[ZZ'] + n^{-1/2} 𝔾ₙ(z_j z_k)` (`n ≥ 1`). -/
theorem regSampleGram_eq_add (P : Measure 𝒳) {n : ℕ} (hn : 0 < n) (y : Fin n → 𝒳) :
    regSampleGram zf y = regGram zf P +
      (Real.sqrt n)⁻¹ • Matrix.of fun j k => empProc P (fun x => zf x j * zf x k) y := by
  ext j k
  simp only [regSampleGram, regGram, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, empProc]
  exact inv_mul_sum_eq_add_inv_sqrt_mul n hn _ _

omit [MeasurableSpace 𝒳] in
/-- `Σ̂*_n = Σ̂_n + n^{-1/2} Ĝₙ(z_j z_k)` for the resample `y ∘ I` (`n ≥ 1`). -/
theorem regSampleGram_comp_eq_add {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ intervalRegClass zf ylf yuf B, ∀ z, |f z| ≤ G z) {n : ℕ} (hn : 0 < n)
    (y : Fin n → 𝒳) (I : Fin n → Fin n) :
    regSampleGram zf (y ∘ I) = regSampleGram zf y +
      (Real.sqrt n)⁻¹ • Matrix.of fun j k =>
        bootProcLInf hG y I ⟨_, regProd_mem_intervalRegClass j k⟩ := by
  ext j k
  simp only [regSampleGram, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, bootProcLInf_apply, Function.comp_apply]
  exact inv_mul_sum_eq_add_inv_sqrt_mul n hn _ _

end Identities

section Linearisation

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {d : ℕ}
  {zf : 𝒳 → EuclideanSpace ℝ (Fin d)} {ylf yuf : 𝒳 → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}

omit [IsProbabilityMeasure P] in
/-- **The linearisation of `ψ̂_n` is exact**: `√n(ψ̂_n − ψ₀) = (b ↦ 𝔾ₙ f_b)` in `ℓ^∞(B)`. -/
theorem sqrt_smul_intervalRegSampleCrit_sub (hB : Bornology.IsBounded B)
    (hw : Integrable (intervalRegEnvelope zf ylf yuf) P)
    (hBd : IsPointwiseCentredBounded P (intervalRegClass zf ylf yuf B)) {n : ℕ}
    (y : Fin n → 𝒳) :
    Real.sqrt n • (intervalRegSampleCrit zf ylf yuf B hB y -
        intervalRegCritLInf P zf ylf yuf B hB hw) =
      linfPrecompCLM (fun b : B => (⟨_, intervalRegIntegrand_mem_intervalRegClass b.2⟩ :
        intervalRegClass zf ylf yuf B)) (empProcLInfOf P hBd y) := by
  ext b
  have h1 : (Real.sqrt n • (intervalRegSampleCrit zf ylf yuf B hB y -
      intervalRegCritLInf P zf ylf yuf B hB hw)) b = Real.sqrt n * ((n : ℝ)⁻¹ *
        ∑ i, intervalRegIntegrand zf ylf yuf b (y i) - intervalRegCrit P zf ylf yuf b) := rfl
  have h2 : linfPrecompCLM (fun b : B => (⟨_, intervalRegIntegrand_mem_intervalRegClass b.2⟩ :
      intervalRegClass zf ylf yuf B)) (empProcLInfOf P hBd y) b =
      empProc P (intervalRegIntegrand zf ylf yuf b) y := rfl
  rw [h1, h2]
  exact empProc_intervalRegIntegrand y (b : EuclideanSpace ℝ (Fin d))

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure P] in
/-- **The bootstrap linearisation of `ψ̂_n` is exact**: `√n(ψ̂*_n − ψ̂_n) = (b ↦ Ĝₙ f_b)` for
the resample `y ∘ I` (`n ≥ 1`). -/
theorem sqrt_smul_intervalRegSampleCrit_comp_sub (hB : Bornology.IsBounded B) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ intervalRegClass zf ylf yuf B, ∀ z, |f z| ≤ G z) {n : ℕ} (hn : 0 < n)
    (y : Fin n → 𝒳) (I : Fin n → Fin n) :
    Real.sqrt n • (intervalRegSampleCrit zf ylf yuf B hB (y ∘ I) -
        intervalRegSampleCrit zf ylf yuf B hB y) =
      linfPrecompCLM (fun b : B => (⟨_, intervalRegIntegrand_mem_intervalRegClass b.2⟩ :
        intervalRegClass zf ylf yuf B)) (bootProcLInf hG y I) := by
  ext b
  have h1 : (Real.sqrt n • (intervalRegSampleCrit zf ylf yuf B hB (y ∘ I) -
      intervalRegSampleCrit zf ylf yuf B hB y)) b = Real.sqrt n * ((n : ℝ)⁻¹ *
        ∑ i, intervalRegIntegrand zf ylf yuf b (y (I i)) -
        (n : ℝ)⁻¹ * ∑ i, intervalRegIntegrand zf ylf yuf b (y i)) := rfl
  have h2 : linfPrecompCLM (fun b : B => (⟨_, intervalRegIntegrand_mem_intervalRegClass b.2⟩ :
      intervalRegClass zf ylf yuf B)) (bootProcLInf hG y I) b =
      (√(n : ℝ))⁻¹ * ∑ j, (intervalRegIntegrand zf ylf yuf b (y (I j)) -
        (n : ℝ)⁻¹ * ∑ i, intervalRegIntegrand zf ylf yuf b (y i)) := rfl
  rw [h1, h2, inv_mul_sum_eq_add_inv_sqrt_mul n hn _ ((n : ℝ)⁻¹ * ∑ i,
    intervalRegIntegrand zf ylf yuf b (y i)), add_sub_cancel_left, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne', one_mul]

omit [IsProbabilityMeasure P] in
/-- The first component of `√n(θ̂_n − θ₀) − A(𝔾ₙ)`. -/
theorem fst_sqrt_smul_intervalRegEstimator_sub_linear (hB : Bornology.IsBounded B)
    (hw : Integrable (intervalRegEnvelope zf ylf yuf) P) (p : EuclideanSpace ℝ (Fin d))
    (hBd : IsPointwiseCentredBounded P (intervalRegClass zf ylf yuf B)) {n : ℕ} (hn : 0 < n)
    (y : Fin n → 𝒳) :
    (Real.sqrt n • (intervalRegEstimator zf ylf yuf B hB p y -
        (intervalRegCoef (regGram zf P) p, intervalRegCritLInf P zf ylf yuf B hB hw)) -
        intervalRegLinear zf ylf yuf B (regGram zf P) p (empProcLInfOf P hBd y)).1 =
      Real.sqrt n • (intervalRegCoef (regGram zf P + (Real.sqrt n)⁻¹ •
          Matrix.of fun j k => empProc P (fun x => zf x j * zf x k) y) p -
        intervalRegCoef (regGram zf P) p) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (regGram zf P)⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun j k => empProc P (fun x => zf x j * zf x k) y)
        (intervalRegCoef (regGram zf P) p)) := by
  rw [Prod.fst_sub, Prod.smul_fst, sub_eq_add_neg]
  simp only [intervalRegEstimator, intervalRegLinear, ContinuousLinearMap.prod_apply,
    intervalRegCoefDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    neg_apply, neg_neg]
  rw [regSampleGram_eq_add P hn y]
  rfl

/-- **The linearisation `hlin` of Example 2.2** (Fang and Santos (2019), p. 385; Supplementary
Appendix, Lemma S.4.3 and display (S.148), p. 31): with `Σ = E[ZZ']` invertible, `B` bounded and
`𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)`, `𝓕 = intervalRegClass`,
`√n(θ̂_n − θ₀) = A(𝔾ₙ) + o_P(1)` in `ℝ^{d_z} × ℓ^∞(B)`, where `θ̂_n = (Σ̂_n⁻¹p, ψ̂_n)`,
`θ₀ = (Σ⁻¹p, ψ₀)` and `A = intervalRegLinear` (`A(z) = (−Σ⁻¹M(z)Σ⁻¹p, b ↦ z(f_b))`). The
`ψ`-component is exact; the `b`-component is the second-order expansion of matrix inversion
(`exists_norm_intervalRegCoef_remainder_le`), with remainder `O(‖𝔾ₙ‖²/√n)`. -/
theorem tendsto_measure_intervalRegEstimator_sub_linear (hB : Bornology.IsBounded B)
    (hw : Integrable (intervalRegEnvelope zf ylf yuf) P) (hS : IsUnit (regGram zf P))
    (p : EuclideanSpace ℝ (Fin d))
    (hBd : IsPointwiseCentredBounded P (intervalRegClass zf ylf yuf B))
    {ν : Measure (LInf (intervalRegClass zf ylf yuf B))} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hBd y) atTop ν) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {y | ε <
      ‖Real.sqrt n • (intervalRegEstimator zf ylf yuf B hB p y -
        (intervalRegCoef (regGram zf P) p, intervalRegCritLInf P zf ylf yuf B hB hw)) -
        intervalRegLinear zf ylf yuf B (regGram zf P) p (empProcLInfOf P hBd y)‖}) atTop
      (𝓝 0) := by
  obtain ⟨C, δ, hC, hδ, hrem⟩ := exists_norm_intervalRegCoef_remainder_le hS p
  set T := (matrixOpCLM d).comp (regProductEval zf ylf yuf B) with hT
  set K := ‖T‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  refine tendsto_measure_lt_of_le_mul_sq_div (X := fun n y => ‖empProcLInfOf P hBd y‖)
    (s := fun n => Real.sqrt n) tendsto_sqrt_natCast_atTop (C := C * K ^ 2) (δ := δ / K)
    (div_pos hδ hK0) (fun _ _ => norm_nonneg _) ?_
    (fun η hη => EmpiricalProcess.WeakConv.exists_eventually_measure_norm_gt_le hν hη)
  intro n y hs hX
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hs
    · exact h
  set M := Matrix.of fun j k => empProc P (fun x => zf x j * zf x k) y with hM
  have hTM : T (empProcLInfOf P hBd y) = Matrix.toEuclideanCLM (𝕜 := ℝ) M := rfl
  have hMn : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ K * ‖empProcLInfOf P hBd y‖ := by
    rw [← hTM]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hMs : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ < Real.sqrt n * δ := by
    calc _ ≤ K * ‖empProcLInfOf P hBd y‖ := hMn
      _ < K * (Real.sqrt n * (δ / K)) := mul_lt_mul_of_pos_left hX hK0
      _ = Real.sqrt n * δ := by field_simp
  have hb := hrem (Real.sqrt n) hs M hMs
  have hsnd : (Real.sqrt n • (intervalRegEstimator zf ylf yuf B hB p y -
        (intervalRegCoef (regGram zf P) p, intervalRegCritLInf P zf ylf yuf B hB hw)) -
        intervalRegLinear zf ylf yuf B (regGram zf P) p (empProcLInfOf P hBd y)).2 = 0 := by
    simp only [intervalRegEstimator, intervalRegLinear, ContinuousLinearMap.prod_apply,
      Prod.snd_sub, Prod.smul_snd]
    rw [sqrt_smul_intervalRegSampleCrit_sub hB hw hBd y, sub_self]
  rw [Prod.norm_def, fst_sqrt_smul_intervalRegEstimator_sub_linear hB hw p hBd hn y, hsnd,
    norm_zero, max_eq_left (norm_nonneg _)]
  calc _ ≤ C * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 / Real.sqrt n := hb
    _ ≤ C * (K * ‖empProcLInfOf P hBd y‖) ^ 2 / Real.sqrt n := by
        gcongr
    _ = C * K ^ 2 * ‖empProcLInfOf P hBd y‖ ^ 2 / Real.sqrt n := by ring

end Linearisation

section Bootstrap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {d : ℕ}
  {zf : 𝒳 → EuclideanSpace ℝ (Fin d)} {ylf yuf : 𝒳 → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure P] in
/-- The first component of `√n(θ̂*_n − θ̂_n) − A(Ĝₙ)` for the resample `y ∘ I`, as a difference
of two remainders of the expansion of `S ↦ S⁻¹p`. -/
theorem fst_sqrt_smul_intervalRegEstimator_comp_sub_linear (hB : Bornology.IsBounded B)
    (p : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ intervalRegClass zf ylf yuf B, ∀ z, |f z| ≤ G z) {n : ℕ} (hn : 0 < n)
    (y : Fin n → 𝒳) (I : Fin n → Fin n) (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : regSampleGram zf y = S + (Real.sqrt n)⁻¹ • M) :
    (Real.sqrt n • (intervalRegEstimator zf ylf yuf B hB p (y ∘ I) -
        intervalRegEstimator zf ylf yuf B hB p y) -
        intervalRegLinear zf ylf yuf B S p (bootProcLInf hG y I)).1 =
      (Real.sqrt n • (intervalRegCoef (S + (Real.sqrt n)⁻¹ • (M + Matrix.of fun j k =>
          bootProcLInf hG y I ⟨_, regProd_mem_intervalRegClass j k⟩)) p -
          intervalRegCoef S p) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (M + Matrix.of fun j k => bootProcLInf hG y I ⟨_, regProd_mem_intervalRegClass j k⟩)
          (intervalRegCoef S p))) -
      (Real.sqrt n • (intervalRegCoef (S + (Real.sqrt n)⁻¹ • M) p - intervalRegCoef S p) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) M
          (intervalRegCoef S p))) := by
  set M' : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j k =>
    bootProcLInf hG y I ⟨_, regProd_mem_intervalRegClass j k⟩ with hM'
  have hT : (matrixOpCLM d).comp (regProductEval zf ylf yuf B) (bootProcLInf hG y I) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M' := rfl
  rw [Prod.fst_sub, Prod.smul_fst, Prod.fst_sub]
  simp only [intervalRegEstimator, intervalRegLinear, ContinuousLinearMap.prod_apply,
    intervalRegCoefDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    neg_apply]
  rw [regSampleGram_comp_eq_add hG hn y I, hM, ← hM', add_assoc, ← smul_add]
  have h2 : (matrixOpCLM d) ((regProductEval zf ylf yuf B) (bootProcLInf hG y I)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M' := hT
  rw [h2, map_add, add_apply, map_add]
  simp only [smul_sub]
  abel

/-- **Assumption 3 (ii) for Example 2.2, the bootstrap half of Lemma S.4.4** (Fang and Santos
(2019), Supplementary Appendix, Lemma S.4.4, p. 30, proof pp. 32–34): for the Efron bootstrap
`θ̂*_n = θ̂_n(y ∘ I)` (resampling indices `I` uniform on `Fin n → Fin n`; the multinomial
weights `W_{ni}` of the paper), the conditional law of `√n(θ̂*_n − θ̂_n)` given the data is
consistent for the law of `A(𝔾)`, `𝔾 ∼ ν` the Donsker limit, in bounded Lipschitz distance and
outer `Pⁿ`-probability. The linearisation of `b̂*_n = (Σ̂*_n)⁻¹p` is derived from the
second-order expansion of matrix inversion, with `Σ̂*_n − Σ̂_n = n^{-1/2}Ĝₙ(z_j z_k)`
conditionally `O_P(1)` (from the bootstrap Donsker theorem) and `Σ̂_n − Σ = n^{-1/2}𝔾ₙ(z_j z_k)`;
the `ψ`-component is exact. The paper uses the delta method for the Moore–Penrose inverse
instead. -/
theorem tendsto_measure_dBL_intervalRegEstimator_efron [NeZero d]
    [MeasurableSpace (EuclideanSpace ℝ (Fin d) × LInf B)]
    [BorelSpace (EuclideanSpace ℝ (Fin d) × LInf B)]
    (hD : IsDonsker P (intervalRegClass zf ylf yuf B))
    (hpm : IsPointwiseMeasurable (intervalRegClass zf ylf yuf B)) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ intervalRegClass zf ylf yuf B, ∀ z, |f z| ≤ G z)
    (hB : Bornology.IsBounded B) (hS : IsUnit (regGram zf P)) (p : EuclideanSpace ℝ (Fin d))
    (hBd : IsPointwiseCentredBounded P (intervalRegClass zf ylf yuf B))
    {ν : Measure (LInf (intervalRegClass zf ylf yuf B))} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hBd y) atTop ν) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {y | ε <
      dBL ((unifLaw (id : (Fin n → Fin n) → _)).map fun I => Real.sqrt n •
        (intervalRegEstimator zf ylf yuf B hB p (y ∘ I) -
          intervalRegEstimator zf ylf yuf B hB p y))
        (ν.map (intervalRegLinear zf ylf yuf B (regGram zf P) p))}) atTop (𝓝 0) := by
  have : Nonempty (intervalRegClass zf ylf yuf B) := ⟨⟨_, regProd_mem_intervalRegClass 0 0⟩⟩
  refine tendsto_measure_dBL_efron_of_lipschitzWith hD hpm hG hBd hν
    (intervalRegLinear zf ylf yuf B (regGram zf P) p).lipschitzWith ?_
  obtain ⟨C, δ, hC, hδ, hrem⟩ := exists_norm_intervalRegCoef_remainder_le hS p
  set T := (matrixOpCLM d).comp (regProductEval zf ylf yuf B) with hT
  set K := ‖T‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  refine tendsto_measure_cond_lt_of_le_mul_sq_div (X := fun n y => ‖empProcLInfOf P hBd y‖)
    (Y := fun n y I => ‖bootProcLInf hG y I‖) (s := fun n => Real.sqrt n)
    tendsto_sqrt_natCast_atTop (C := 2 * C * K ^ 2) (δ := δ / K) (div_pos hδ hK0)
    (fun _ _ => norm_nonneg _) (fun _ _ _ => norm_nonneg _) ?_
    (fun η hη => EmpiricalProcess.WeakConv.exists_eventually_measure_norm_gt_le hν hη)
    (fun η hη => exists_tendsto_measure_cond_norm_gt_of_dBL
      (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
      (tendsto_measure_dBL_bootLawLInf_pi hD hpm hG hBd hν) hη)
  intro n y I hs hXY
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hs
    · exact h
  set M := Matrix.of fun j k => empProc P (fun x => zf x j * zf x k) y with hM
  set M' : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j k =>
    bootProcLInf hG y I ⟨_, regProd_mem_intervalRegClass j k⟩ with hM'
  have hTM : T (empProcLInfOf P hBd y) = Matrix.toEuclideanCLM (𝕜 := ℝ) M := rfl
  have hTM' : T (bootProcLInf hG y I) = Matrix.toEuclideanCLM (𝕜 := ℝ) M' := rfl
  have hX0 := norm_nonneg (empProcLInfOf P hBd y)
  have hY0 := norm_nonneg (bootProcLInf hG y I)
  have hMn : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤
      K * (‖empProcLInfOf P hBd y‖ + ‖bootProcLInf hG y I‖) := by
    rw [← hTM]
    refine (T.le_opNorm _).trans ?_
    nlinarith [norm_nonneg T]
  have hMn' : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M + M')‖ ≤
      K * (‖empProcLInfOf P hBd y‖ + ‖bootProcLInf hG y I‖) := by
    rw [map_add, ← hTM, ← hTM', ← map_add]
    refine (T.le_opNorm _).trans ?_
    have := norm_add_le (empProcLInfOf P hBd y) (bootProcLInf hG y I)
    nlinarith [norm_nonneg T]
  have hlt : K * (‖empProcLInfOf P hBd y‖ + ‖bootProcLInf hG y I‖) < Real.sqrt n * δ := by
    calc _ < K * (Real.sqrt n * (δ / K)) := mul_lt_mul_of_pos_left hXY hK0
      _ = Real.sqrt n * δ := by field_simp
  have hb1 := hrem (Real.sqrt n) hs (M + M') (hMn'.trans_lt hlt)
  have hb2 := hrem (Real.sqrt n) hs M (hMn.trans_lt hlt)
  have hsnd : (Real.sqrt n • (intervalRegEstimator zf ylf yuf B hB p (y ∘ I) -
        intervalRegEstimator zf ylf yuf B hB p y) -
        intervalRegLinear zf ylf yuf B (regGram zf P) p (bootProcLInf hG y I)).2 = 0 := by
    simp only [intervalRegEstimator, intervalRegLinear, ContinuousLinearMap.prod_apply,
      Prod.snd_sub, Prod.smul_snd]
    rw [sqrt_smul_intervalRegSampleCrit_comp_sub hB hG hn y I, sub_self]
  rw [dist_eq_norm, Prod.norm_def, fst_sqrt_smul_intervalRegEstimator_comp_sub_linear hB p
    (regGram zf P) hG hn y I M (regSampleGram_eq_add P hn y), hsnd, norm_zero,
    max_eq_left (norm_nonneg _)]
  have hsq1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M + M')‖ ^ 2 ≤
      (K * (‖empProcLInfOf P hBd y‖ + ‖bootProcLInf hG y I‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hMn' 2
  have hsq2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 ≤
      (K * (‖empProcLInfOf P hBd y‖ + ‖bootProcLInf hG y I‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hMn 2
  refine (norm_sub_le _ _).trans ?_
  calc _ ≤ C * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M + M')‖ ^ 2 / Real.sqrt n +
        C * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 / Real.sqrt n := add_le_add hb1 hb2
    _ ≤ C * (K * (‖empProcLInfOf P hBd y‖ + ‖bootProcLInf hG y I‖)) ^ 2 / Real.sqrt n +
        C * (K * (‖empProcLInfOf P hBd y‖ + ‖bootProcLInf hG y I‖)) ^ 2 / Real.sqrt n := by
        gcongr
    _ = 2 * C * K ^ 2 * (‖empProcLInfOf P hBd y‖ + ‖bootProcLInf hG y I‖) ^ 2 /
        Real.sqrt n := by ring

end Bootstrap

section DerivEstimator

/-- A finite sample `v : Fin n → α` as a sequence, `0` beyond `n`. -/
def finSeqExtend {α : Type*} [Zero α] {n : ℕ} (v : Fin n → α) : ℕ → α :=
  fun i => if h : i < n then v ⟨i, h⟩ else 0

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The estimator (28) uses only the first `n` observations. -/
theorem intervalRegDerivEst_congr {Z Z' : ℕ → F} {Yl Yl' Yu Yu' : ℕ → ℝ} (B : Set F) {n : ℕ}
    (hZ : ∀ i < n, Z i = Z' i) (hl : ∀ i < n, Yl i = Yl' i) (hu : ∀ i < n, Yu i = Yu' i)
    (κ r : ℝ) (b : F) (h : F × LInf B) :
    intervalRegDerivEst Z Yl Yu B n κ r b h = intervalRegDerivEst Z' Yl' Yu' B n κ r b h := by
  unfold intervalRegDerivEst
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [hZ i hi, hl i hi, hu i hi]

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {d : ℕ}
  {zf : 𝒳 → EuclideanSpace ℝ (Fin d)} {ylf yuf : 𝒳 → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}

/-- **Assumption 4 for the estimator (28) on `(𝒳ⁿ, Pⁿ)`** (Fang and Santos (2019), p. 392;
Lemma S.4.4, Supplementary Appendix p. 30): `derivEstConsistent_intervalRegDerivEst` for an
i.i.d. sample `y ∈ 𝒳ⁿ` from `P`, with `r_n = √n`, any `b̂_n(y)` with `√n(b̂_n − b₀) = O_P(1)`
under `Pⁿ`, and any `κ_n → ∞` with `κ_n/√n → 0`. Transported from the canonical sequence
space `(𝒳^∞, P^∞)` (`canonLaw_preimage_seqTake`). -/
theorem derivEstConsistent_intervalRegDerivEst_pi (hzf : Measurable zf) (hylf : Measurable ylf)
    (hyuf : Measurable yuf) (hw : Integrable (intervalRegEnvelope zf ylf yuf) P)
    {b₀ : EuclideanSpace ℝ (Fin d)} (hb₀ : b₀ ∈ interior B) {κ : ℕ → ℝ}
    {bh : ∀ n, (Fin n → 𝒳) → EuclideanSpace ℝ (Fin d)}
    (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n => P) {y | M < Real.sqrt n * ‖bh n y - b₀‖} ≤
        ENNReal.ofReal η)
    (hκ : Tendsto κ atTop atTop) (hκr : Tendsto (fun n => κ n / Real.sqrt n) atTop (𝓝 0)) :
    DerivEstConsistent (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y h => intervalRegDerivEst (finSeqExtend fun i => zf (y i))
        (finSeqExtend fun i => ylf (y i)) (finSeqExtend fun i => yuf (y i)) B n (κ n)
        (Real.sqrt n) (bh n y) h)
      (intervalRegFullDeriv P zf ylf yuf B b₀)
      ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))).prod
        (evalContSubmodule (linfEval ℝ B) B b₀) : Set (EuclideanSpace ℝ (Fin d) × LInf B)) := by
  have hw' : Integrable (fun ω => intervalRegEnvelope zf ylf yuf (canonSample 0 ω))
      (canonLaw P) := by
    have : Integrable (intervalRegEnvelope zf ylf yuf) ((canonLaw P).map (canonSample 0)) := by
      rw [map_canonSample]; exact hw
    exact this.comp_measurable (measurable_canonSample 0)
  have hO' : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      canonLaw P {ω | M < Real.sqrt n * ‖bh n (seqTake n ω) - b₀‖} ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨M, hM⟩ := hO η hη
    refine ⟨M, hM.mono fun n hn => ?_⟩
    show canonLaw P {ω | seqTake n ω ∈ {y | M < Real.sqrt n * ‖bh n y - b₀‖}} ≤ _
    rw [canonLaw_preimage_seqTake P n]
    exact hn
  have hr : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hc := derivEstConsistent_intervalRegDerivEst (P := canonLaw P) hzf hylf hyuf
    (X := canonSample) measurable_canonSample
    (fun i j hij => (iIndepFun_canonSample P).indepFun hij) (identDistrib_canonSample P) hw'
    hb₀ (r := fun n : ℕ => Real.sqrt n) (bh := fun (n : ℕ) ω => bh n (seqTake n ω)) hO' hκ hr hκr
  have hderiv : intervalRegFullDeriv (canonLaw P) (fun ω => zf (canonSample 0 ω))
      (fun ω => ylf (canonSample 0 ω)) (fun ω => yuf (canonSample 0 ω)) B b₀ =
      intervalRegFullDeriv P zf ylf yuf B b₀ := by
    funext h
    unfold intervalRegFullDeriv intervalRegDeriv
    congr 1
    have hm := measurable_intervalRegDerivIntegrand hzf hylf hyuf b₀ h.1
    have := integral_map (μ := canonLaw P) (measurable_canonSample 0).aemeasurable
      hm.aestronglyMeasurable
    rw [map_canonSample] at this
    exact this.symm
  rw [hderiv] at hc
  intro K hK hKD ε hε η hη
  obtain ⟨δ, hδ, hev⟩ := hc K hK hKD ε hε η hη
  refine ⟨δ, hδ, hev.mono fun n hn => ?_⟩
  rw [← canonLaw_preimage_seqTake P n]
  refine le_of_eq_of_le ?_ hn
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  rw [intervalRegDerivEst_congr B (Z' := fun i => zf (canonSample i ω))
    (Yl' := fun i => ylf (canonSample i ω)) (Yu' := fun i => yuf (canonSample i ω))
    (fun i hi => by simp [finSeqExtend, hi, seqTake, canonSample])
    (fun i hi => by simp [finSeqExtend, hi, seqTake, canonSample])
    (fun i hi => by simp [finSeqExtend, hi, seqTake, canonSample])]

end DerivEstimator

section ClassProperties

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {d : ℕ}
  {zf : 𝒳 → EuclideanSpace ℝ (Fin d)} {ylf yuf : 𝒳 → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}

omit [MeasurableSpace 𝒳] in
/-- An envelope of the class of Example 2.2: `‖Z‖² + R‖Z‖(|Y_l| + |Y_u − Y_l|)`, `B ⊆ B(0, R)`. -/
theorem exists_envelope_intervalRegClass (hB : Bornology.IsBounded B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ f ∈ intervalRegClass zf ylf yuf B, ∀ x,
      |f x| ≤ ‖zf x‖ ^ 2 + R * intervalRegEnvelope zf ylf yuf x := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  refine ⟨|R|, abs_nonneg R, ?_⟩
  rintro f (hf | ⟨b, hb, rfl⟩) x
  · have h1 := abs_mem_regProductClass_le hf x
    have h2 := mul_nonneg (abs_nonneg R) (intervalRegEnvelope_nonneg (Z := zf) (Yl := ylf)
      (Yu := yuf) x)
    linarith
  · have hb' : ‖b‖ ≤ |R| := by
      have := hR hb
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_abs_self R)
    have h1 := abs_intervalRegIntegrand_le (Z := zf) (Yl := ylf) (Yu := yuf) b x
    have h2 := mul_le_mul_of_nonneg_right hb' (intervalRegEnvelope_nonneg (Z := zf) (Yl := ylf)
      (Yu := yuf) x)
    nlinarith [sq_nonneg ‖zf x‖]

omit [MeasurableSpace 𝒳] in
theorem continuous_intervalRegIntegrand_param (x : 𝒳) :
    Continuous fun b : EuclideanSpace ℝ (Fin d) => intervalRegIntegrand zf ylf yuf b x := by
  unfold intervalRegIntegrand
  have hi : Continuous fun b : EuclideanSpace ℝ (Fin d) => inner ℝ b (zf x) :=
    continuous_id.inner continuous_const
  exact (hi.mul continuous_const).add ((hi.max continuous_const).mul continuous_const)

/-- **The class of Example 2.2 is pointwise measurable** (Example 2.3.4 of van der Vaart and
Wellner (2023), p. 174): the products and `{f_b : b ∈ S}`, `S` a countable dense subset of `B`,
form a countable subclass approximating every member pointwise (`b ↦ f_b(x)` is
continuous). -/
theorem isPointwiseMeasurable_intervalRegClass (hzf : Measurable zf) (hylf : Measurable ylf)
    (hyuf : Measurable yuf) : IsPointwiseMeasurable (intervalRegClass zf ylf yuf B) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense B
  refine ⟨?_, regProductClass zf ∪ (fun b : B => intervalRegIntegrand zf ylf yuf b) '' S,
    union_subset_union_right _ ?_, ?_, ?_⟩
  · rintro f (hf | ⟨b, -, rfl⟩)
    · exact measurable_of_mem_regProductClass hzf hf
    · exact measurable_intervalRegIntegrand hzf hylf hyuf b
  · rintro _ ⟨b, -, rfl⟩
    exact ⟨b, b.2, rfl⟩
  · exact (finite_range _).countable.union (hSc.image _)
  · rintro f (hf | ⟨b, hb, rfl⟩)
    · exact ⟨fun _ => f, fun _ => Or.inl hf, fun x => tendsto_const_nhds⟩
    · obtain ⟨u, huS, hu⟩ := mem_closure_iff_seq_limit.1
        (hSd.closure_eq ▸ mem_univ (⟨b, hb⟩ : B))
      refine ⟨fun m => intervalRegIntegrand zf ylf yuf (u m) , fun m => Or.inr ⟨u m, huS m, rfl⟩,
        fun x => ?_⟩
      exact ((continuous_intervalRegIntegrand_param x).tendsto b).comp
        ((continuous_subtypeVal.tendsto _).comp hu)

end ClassProperties

section SamplePaths

/-- The set of `ψ ∈ ℓ^∞(B)` continuous at `b₀` within `B` is closed. -/
theorem isClosed_evalContSubmodule_linfEval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : Set E) (b₀ : E) :
    IsClosed (evalContSubmodule (linfEval ℝ B) B b₀ : Set (LInf B)) := by
  refine isClosed_of_closure_subset fun ψ hψ => ?_
  show ContinuousWithinAt (fun b => linfEval ℝ B b ψ) B b₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨ψ', hψ', hd⟩ := Metric.mem_closure_iff.1 hψ (ε / 3) (by positivity)
  have hc : ContinuousWithinAt (fun b => linfEval ℝ B b ψ') B b₀ := hψ'
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 hc (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {b} hb hbd => ?_⟩
  have h1 := abs_linfEval_le b (ψ - ψ')
  have h2 := abs_linfEval_le b₀ (ψ - ψ')
  have h3 := h hb hbd
  rw [dist_eq_norm] at hd
  rw [Real.dist_eq] at h3 ⊢
  rw [map_sub] at h1 h2
  calc |linfEval ℝ B b ψ - linfEval ℝ B b₀ ψ|
      ≤ |linfEval ℝ B b ψ - linfEval ℝ B b ψ'| + |linfEval ℝ B b ψ' - linfEval ℝ B b₀ ψ'| +
        |linfEval ℝ B b₀ ψ - linfEval ℝ B b₀ ψ'| := by
        have := abs_sub_le (linfEval ℝ B b ψ) (linfEval ℝ B b ψ') (linfEval ℝ B b₀ ψ)
        have := abs_sub_le (linfEval ℝ B b ψ') (linfEval ℝ B b₀ ψ') (linfEval ℝ B b₀ ψ)
        rw [abs_sub_comm (linfEval ℝ B b₀ ψ') (linfEval ℝ B b₀ ψ)] at this
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {d : ℕ}
  {zf : 𝒳 → EuclideanSpace ℝ (Fin d)} {ylf yuf : 𝒳 → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}

/-- **The Donsker limit of Example 2.2 has `b ↦ 𝔾(f_b)` continuous almost surely** (the step
"`𝔾_ψ ∈ C(B)`" of the proof of Lemma S.4.3, Fang and Santos (2019), Supplementary Appendix
pp. 31–32, through Example 1.5.10 of van der Vaart and Wellner): if `𝓕` is `P`-Donsker and
`𝔾ₙ ⇝ ν`, then for `ν`-almost every `z`, `b ↦ z(f_b)` is continuous on `B` at every
`b₀ ∈ B`, under `E[‖Z‖²(|Y_l| + |Y_u − Y_l|)²] < ∞`. Here through the truncated `L₁`
semimetric of the tight limit (`totallyBounded_and_ae_uniformContinuous_truncDist`) and the
Gaussian increments `z(f_b) − z(f_{b₀}) ∼ N(0, Var(f_b − f_{b₀}))`. -/
theorem ae_mem_evalContSubmodule_intervalRegClass (hzf : Measurable zf)
    (hylf : Measurable ylf) (hyuf : Measurable yuf)
    (hw2 : MemLp (intervalRegEnvelope zf ylf yuf) 2 P)
    (hD : IsDonsker P (intervalRegClass zf ylf yuf B))
    (hBd : IsPointwiseCentredBounded P (intervalRegClass zf ylf yuf B))
    {ν : Measure (LInf (intervalRegClass zf ylf yuf B))} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hBd y) atTop ν) {b₀ : EuclideanSpace ℝ (Fin d)}
    (hb₀ : b₀ ∈ B) :
    ∀ᵐ z ∂ν, linfPrecompCLM (fun b : B => (⟨_, intervalRegIntegrand_mem_intervalRegClass b.2⟩ :
      intervalRegClass zf ylf yuf B)) z ∈ evalContSubmodule (linfEval ℝ B) B b₀ := by
  -- tightness of `ν`
  obtain ⟨hB', ν', hν'p, ht', hw'⟩ := hD
  have hw'' : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hBd y) atTop ν' :=
    (weakConv_canonLaw_seqTake_iff P (X := fun n (y : Fin n → 𝒳) => empProcLInfOf P hBd y)).1
      hw'
  have heq : ν' = ν := WeakConv.unique hw'' hν
  subst heq
  have hwc := (weakConv_canonLaw_seqTake_iff P
    (X := fun n (y : Fin n → 𝒳) => empProcLInfOf P hBd y)).2 hν
  obtain ⟨-, hU⟩ := totallyBounded_and_ae_uniformContinuous_truncDist ht'
  filter_upwards [hU] with z hz
  let _ := truncPseudoMetric ν'
  show ContinuousWithinAt (fun b => linfEval ℝ B b (linfPrecompCLM _ z)) B b₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨ρ, hρ, hρz⟩ := Metric.uniformContinuous_iff.1 hz ε hε
  set E2 := ∫ x, intervalRegEnvelope zf ylf yuf x ^ 2 ∂P with hE2
  have hE20 : 0 ≤ E2 := integral_nonneg fun x => sq_nonneg _
  set δ := min 1 (ρ ^ 2 / (4 * (E2 + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨δ, hδ0, fun {b} hb hbd => ?_⟩
  have hmem : ∀ c ∈ B, MemLp (intervalRegIntegrand zf ylf yuf c) 2 P := fun c _ =>
    (hw2.const_mul ‖c‖).of_le (measurable_intervalRegIntegrand hzf hylf hyuf c).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_norm,
          abs_of_nonneg (intervalRegEnvelope_nonneg x)]
        exact abs_intervalRegIntegrand_le c x)
  -- the variance of the increment
  have hvar : Var[intervalRegIntegrand zf ylf yuf b - intervalRegIntegrand zf ylf yuf b₀; P] ≤
      ‖b - b₀‖ ^ 2 * E2 := by
    refine (variance_le_expectation_sq ((measurable_intervalRegIntegrand hzf hylf hyuf b).sub
      (measurable_intervalRegIntegrand hzf hylf hyuf b₀)).aestronglyMeasurable).trans ?_
    rw [hE2, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
      (hw2.integrable_sq.const_mul _) (Eventually.of_forall fun x => ?_)
    have h := abs_intervalRegIntegrand_sub_le zf ylf yuf b b₀ x
    simp only [Pi.sub_apply, Pi.pow_apply]
    calc (intervalRegIntegrand zf ylf yuf b x - intervalRegIntegrand zf ylf yuf b₀ x) ^ 2
        = |intervalRegIntegrand zf ylf yuf b x - intervalRegIntegrand zf ylf yuf b₀ x| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (‖b - b₀‖ * intervalRegEnvelope zf ylf yuf x) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = ‖b - b₀‖ ^ 2 * intervalRegEnvelope zf ylf yuf x ^ 2 := by ring
  have hbb : ‖b - b₀‖ < δ := by rw [← dist_eq_norm]; exact hbd
  have hsmall : ‖b - b₀‖ ^ 2 * E2 < ρ ^ 2 / 4 := by
    have h1 : ‖b - b₀‖ ^ 2 ≤ ‖b - b₀‖ := by
      have : ‖b - b₀‖ ≤ 1 := (hbb.trans_le (min_le_left _ _)).le
      nlinarith [norm_nonneg (b - b₀)]
    have h2 : ‖b - b₀‖ < ρ ^ 2 / (4 * (E2 + 1)) := hbb.trans_le (min_le_right _ _)
    have h3 : ‖b - b₀‖ ^ 2 * E2 ≤ ‖b - b₀‖ * (E2 + 1) := by nlinarith [norm_nonneg (b - b₀)]
    have h4 : ‖b - b₀‖ * (E2 + 1) < ρ ^ 2 / 4 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (E2 + 1))] at h2
      nlinarith
    linarith
  -- the truncated distance
  have htd : dist (⟨_, intervalRegIntegrand_mem_intervalRegClass hb⟩ :
      intervalRegClass zf ylf yuf B) ⟨_, intervalRegIntegrand_mem_intervalRegClass hb₀⟩ < ρ := by
    show truncDist ν' _ _ < ρ
    rw [truncDist_eq_gaussTrunc_of_weakConv hBd hwc
      (measurable_intervalRegIntegrand hzf hylf hyuf b)
      (measurable_intervalRegIntegrand hzf hylf hyuf b₀) (hmem b hb) (hmem b₀ hb₀)]
    refine (gaussTrunc_le _ (half_pos hρ)).trans_lt ?_
    have hv : ((Var[intervalRegIntegrand zf ylf yuf b - intervalRegIntegrand zf ylf yuf b₀;
        P]).toNNReal : ℝ) < ρ ^ 2 / 4 := by
      rw [Real.coe_toNNReal']
      exact max_lt (hvar.trans_lt hsmall) (by positivity)
    have : ((Var[intervalRegIntegrand zf ylf yuf b - intervalRegIntegrand zf ylf yuf b₀;
        P]).toNNReal : ℝ) / (ρ / 2) < ρ / 2 := by
      rw [div_lt_iff₀ (half_pos hρ)]; nlinarith
    linarith
  have := hρz htd
  rw [linfEval_apply_of_mem hb, linfEval_apply_of_mem hb₀]
  exact this

end SamplePaths

section Theorem33

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {d : ℕ}
  {zf : 𝒳 → EuclideanSpace ℝ (Fin d)} {ylf yuf : 𝒳 → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}

/-- The Donsker limit is tight: a law `ν` with `𝔾ₙ ⇝ ν` under `Pⁿ` is the tight limit in the
definition of a `P`-Donsker class (uniqueness of weak limits). -/
theorem IsDonsker.isTight_of_weakConv_pi {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hBd : IsPointwiseCentredBounded P 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hBd y) atTop ν) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K := by
  obtain ⟨hB', ν', hν'p, ht', hw'⟩ := hD
  have hw'' : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hBd y) atTop ν' :=
    (weakConv_canonLaw_seqTake_iff P (X := fun n (y : Fin n → 𝒳) => empProcLInfOf P hBd y)).1
      hw'
  rw [← WeakConv.unique hw'' hν]
  exact ht'

/-- **Assumption 2 (ii) / Assumption 5 (iii) for Example 2.2** (the support condition; Lemma S.4.3,
Supplementary Appendix p. 29, `D₀ = ℝ^{d_z} × C(B)`): the law of `A(𝔾)` is concentrated on
compact subsets of `D₀ = ℝ^{d_z} × {h_ψ continuous at b₀ within B}`. -/
theorem exists_isCompact_map_intervalRegLinear_compl_le (hzf : Measurable zf)
    (hylf : Measurable ylf) (hyuf : Measurable yuf)
    (hw2 : MemLp (intervalRegEnvelope zf ylf yuf) 2 P)
    (hD : IsDonsker P (intervalRegClass zf ylf yuf B))
    (hBd : IsPointwiseCentredBounded P (intervalRegClass zf ylf yuf B))
    {ν : Measure (LInf (intervalRegClass zf ylf yuf B))} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hBd y) atTop ν) {b₀ : EuclideanSpace ℝ (Fin d)}
    (hb₀ : b₀ ∈ B) (S : Matrix (Fin d) (Fin d) ℝ) (p : EuclideanSpace ℝ (Fin d))
    [MeasurableSpace (EuclideanSpace ℝ (Fin d) × LInf B)]
    [BorelSpace (EuclideanSpace ℝ (Fin d) × LInf B)] :
    ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧
      K ⊆ ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))).prod
        (evalContSubmodule (linfEval ℝ B) B b₀) : Set (EuclideanSpace ℝ (Fin d) × LInf B)) ∧
      ν.map (intervalRegLinear zf ylf yuf B S p) Kᶜ ≤ ENNReal.ofReal η := by
  intro η hη
  set A := intervalRegLinear zf ylf yuf B S p with hA
  set D₀ : Set (EuclideanSpace ℝ (Fin d) × LInf B) :=
    ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))).prod
      (evalContSubmodule (linfEval ℝ B) B b₀) : Set (EuclideanSpace ℝ (Fin d) × LInf B))
    with hD₀
  have hD₀c : IsClosed D₀ := by
    rw [hD₀, Submodule.prod_coe, Submodule.top_coe]
    exact isClosed_univ.prod (isClosed_evalContSubmodule_linfEval B b₀)
  have hC : IsClosed (A ⁻¹' D₀) := hD₀c.preimage A.continuous
  have hae : ν (A ⁻¹' D₀)ᶜ = 0 := by
    have h := ae_mem_evalContSubmodule_intervalRegClass hzf hylf hyuf hw2 hD hBd hν hb₀
    rw [ae_iff] at h
    refine le_antisymm ((measure_mono fun z hz => ?_).trans h.le) bot_le
    intro hz2
    exact hz (Submodule.mem_prod.2 ⟨Submodule.mem_top, hz2⟩)
  obtain ⟨K₀, hK₀, hνK₀⟩ := hD.isTight_of_weakConv_pi hBd hν η hη
  refine ⟨A '' (K₀ ∩ A ⁻¹' D₀), (hK₀.inter_right hC).image A.continuous,
    fun _ ⟨z, hz, hze⟩ => hze ▸ hz.2, ?_⟩
  have hKc : IsCompact (A '' (K₀ ∩ A ⁻¹' D₀)) := (hK₀.inter_right hC).image A.continuous
  rw [Measure.map_apply A.continuous.measurable hKc.isClosed.measurableSet.compl]
  calc ν (A ⁻¹' (A '' (K₀ ∩ A ⁻¹' D₀))ᶜ) ≤ ν (K₀ᶜ ∪ (A ⁻¹' D₀)ᶜ) :=
        measure_mono fun z hz => by
          by_contra hc
          simp only [mem_union, mem_compl_iff, not_or, not_not] at hc
          exact hz (mem_image_of_mem A ⟨hc.1, hc.2⟩)
    _ ≤ ν K₀ᶜ + ν (A ⁻¹' D₀)ᶜ := measure_union_le _ _
    _ = ν K₀ᶜ := by rw [hae, add_zero]
    _ = 1 - ν K₀ := prob_compl_eq_one_sub hK₀.isClosed.measurableSet
    _ ≤ 1 - ENNReal.ofReal (1 - η) := tsub_le_tsub_left hνK₀ 1
    _ ≤ ENNReal.ofReal η := by
        rw [tsub_le_iff_right]
        calc (1 : ℝ≥0∞) = ENNReal.ofReal (η + (1 - η)) := by simp
          _ ≤ ENNReal.ofReal η + ENNReal.ofReal (1 - η) := ENNReal.ofReal_add_le

/-- `φ(b, ψ) = ψ(b)` is Hadamard directionally differentiable on all of `ℝ^{d_z} × ℓ^∞(B)`
(`φ = 0` off `b ∈ B`) at `(b₀, ψ₀)` when `b₀` is interior to `B`: the domain restriction of
`hadamardDirDiff_intervalRegression` is eventually satisfied. -/
theorem HadamardDirDiff.univ_of_mem_nhds {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : X → Y} {Dφ : Set X}
    {θ : X} {D₀ : Set X} {φ' : X → Y} (hφ : HadamardDirDiff φ Dφ θ D₀ φ') (hD : Dφ ∈ 𝓝 θ) :
    HadamardDirDiff φ univ θ D₀ φ' where
  continuousOn := hφ.continuousOn
  tendsto := fun t h h₀ hh₀ ht ht0 hh _ => by
    refine hφ.tendsto_of_eventually hh₀ (Eventually.of_forall ht) ht0 hh ?_
    have : Tendsto (fun n => θ + t n • h n) atTop (𝓝 θ) := by
      simpa using tendsto_const_nhds.add (ht0.smul hh)
    exact this hD

/-- **Theorem 3.3 of Fang and Santos (2019) for Example 2.2, with every hypothesis derived from
Assumption S.2 and the path (29)** (pp. 382, 385, 392, 394–395; Supplementary Appendix
Assumption S.2 and Lemmas S.4.3–S.4.4, pp. 29–34). Data: an i.i.d. sample
`y ∈ 𝒳ⁿ` with regressor `Z = zf(x) ∈ ℝ^{d_z}` and bounds `Y_l = ylf(x)`, `Y_u = yuf(x)`, from
the local laws `P_{λ/√n}` of a path `t ↦ P_t` differentiable in quadratic mean at `0` with
score `g`, `P₀ = P`. Estimator `θ̂_n = (b̂_n, ψ̂_n) = (Σ̂_n⁻¹p, ψ̂_n)`
(`intervalRegEstimator`), `θ₀ = ((E[ZZ'])⁻¹p, ψ₀)`, `φ(b, ψ) = ψ(b)`, the Efron bootstrap
`θ̂*_n = θ̂_n(y ∘ I)`, and the derivative estimator (28) with `r_n = √n` and a threshold
`κ_n → ∞`, `κ_n/√n → 0`. The test rejects when `√n φ(θ̂_n)` exceeds the conditional
`1 − α` quantile of `φ̂'_n(√n(θ̂*_n − θ̂_n))`. Conclusion (display (32)):
`P(φ'(A(𝔾) + θ') > c) ≤ liminf` and `limsup ≤ P(φ'(A(𝔾) + θ') ≥ c)` of its rejection
probability under `P_{λ/√n}ⁿ`, where `𝔾 ∼ ν` is the Donsker limit of the class
`intervalRegClass` and `A = intervalRegLinear` (`A(𝔾)` is the paper's `G₀ = (G_b, G_ψ)`).

Hypotheses:
* Assumption S.2 (i)–(iii) in the weaker form `E‖Z‖⁴ < ∞`,
  `E[‖Z‖²(|Y_l| + |Y_u − Y_l|)²] < ∞` (implied by S.2 (i)), `E[ZZ']` invertible, `B` bounded
  (the paper: compact) with `b₀ = (E[ZZ'])⁻¹p` interior; `d_z ≥ 1`;
* `φ(θ₀) = 0`, i.e. `ψ₀(b₀) = 0`;
* the path (29) and `θ' ∈ D₀`; `θ'` is fixed by the pathwise-derivative condition `hpd`,
  which, with the asymptotic linearity derived here, gives Assumption 5 (ii). The convergence
  `r_n(θ(P_{λ/√n}) − θ₀) → θ'` of Assumption 5 (i) is not needed for (32), whose statement
  does not involve the local parameters;
* `κ_n → ∞`, `κ_n/√n → 0` (Lemma S.4.4);
* the quantile condition at `c` for the law of `φ'(A(𝔾))` (Theorem 3.3): its cdf is strictly
  increasing through `1 − α` at `c`; continuity of the cdf at `c`, which the paper assumes, is
  not required (weaker than the paper);
* `hν` names the Donsker limit (it exists: `IsDonsker.exists_weakConv_pi` with
  `isDonsker_intervalRegClass`), and `hBd` the pointwise finiteness (it holds by the envelope
  `exists_envelope_intervalRegClass`).

Derived: `hlin` (`tendsto_measure_intervalRegEstimator_sub_linear`), bootstrap consistency
(`tendsto_measure_dBL_intervalRegEstimator_efron`), Assumption 4 for (28)
(`derivEstConsistent_intervalRegDerivEst_pi`, with `√n(b̂_n − b₀) = O_P(1)` from `hlin`), the
support conditions (`exists_isCompact_map_intervalRegLinear_compl_le`), contiguity and
Assumption 5 (ii) (`HadamardDirDiff.rejection_local_of_qmdPath_of_empProcLInf`). -/
theorem intervalRegression_rejection_local_efron [NeZero d]
    [MeasurableSpace (EuclideanSpace ℝ (Fin d) × LInf B)]
    [BorelSpace (EuclideanSpace ℝ (Fin d) × LInf B)]
    (hzf : Measurable zf) (hylf : Measurable ylf) (hyuf : Measurable yuf)
    (hZ4 : MemLp (fun x => ‖zf x‖ ^ 2) 2 P) (hw2 : MemLp (intervalRegEnvelope zf ylf yuf) 2 P)
    (hS : IsUnit (regGram zf P)) (hB : Bornology.IsBounded B) (p : EuclideanSpace ℝ (Fin d))
    (hb₀ : intervalRegCoef (regGram zf P) p ∈ interior B)
    (hφ0 : intervalRegCrit P zf ylf yuf (intervalRegCoef (regGram zf P) p) = 0)
    {Pt : ℝ → Measure 𝒳} [∀ t, IsProbabilityMeasure (Pt t)] {g : 𝒳 → ℝ} (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P) (cl : ℝ)
    (hBd : IsPointwiseCentredBounded P (intervalRegClass zf ylf yuf B))
    {ν : Measure (LInf (intervalRegClass zf ylf yuf B))} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hBd y) atTop ν)
    {θ' : EuclideanSpace ℝ (Fin d) × LInf B}
    (hθ' : θ' ∈ ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))).prod
      (evalContSubmodule (linfEval ℝ B) B (intervalRegCoef (regGram zf P) p)) :
        Set (EuclideanSpace ℝ (Fin d) × LInf B)))
    (hpd : ∀ cv : LInf (intervalRegClass zf ylf yuf B),
      (∀ f : intervalRegClass zf ylf yuf B, cv f = cl * ∫ x, (f : 𝒳 → ℝ) x * g x ∂P) →
        intervalRegLinear zf ylf yuf B (regGram zf P) p cv = θ')
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop)
    (hκr : Tendsto (fun n => κ n / Real.sqrt n) atTop (𝓝 0)) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε →
      ((ν.map (intervalRegLinear zf ylf yuf B (regGram zf P) p)).map
        (intervalRegFullDeriv P zf ylf yuf B (intervalRegCoef (regGram zf P) p))).real
          (Iic (c - ε)) < 1 - α ∧
      1 - α < ((ν.map (intervalRegLinear zf ylf yuf B (regGram zf P) p)).map
        (intervalRegFullDeriv P zf ylf yuf B (intervalRegCoef (regGram zf P) p))).real
          (Iic (c + ε))) :
    ((ν.map (intervalRegLinear zf ylf yuf B (regGram zf P) p)).map fun h =>
        intervalRegFullDeriv P zf ylf yuf B (intervalRegCoef (regGram zf P) p) (h + θ'))
        (Ioi c) ≤
      liminf (fun n => (Measure.pi fun _ : Fin n => Pt (cl / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          intervalRegDerivEst (finSeqExtend fun i => zf (y i))
            (finSeqExtend fun i => ylf (y i)) (finSeqExtend fun i => yuf (y i)) B n (κ n)
            (Real.sqrt n) (intervalRegCoef (regSampleGram zf y) p)
            (Real.sqrt n • (intervalRegEstimator zf ylf yuf B hB p (y ∘ I) -
              intervalRegEstimator zf ylf yuf B hB p y))).real (Iic x)) (1 - α) <
          Real.sqrt n * linfEval ℝ B (intervalRegEstimator zf ylf yuf B hB p y).1
            (intervalRegEstimator zf ylf yuf B hB p y).2}) atTop ∧
    limsup (fun n => (Measure.pi fun _ : Fin n => Pt (cl / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          intervalRegDerivEst (finSeqExtend fun i => zf (y i))
            (finSeqExtend fun i => ylf (y i)) (finSeqExtend fun i => yuf (y i)) B n (κ n)
            (Real.sqrt n) (intervalRegCoef (regSampleGram zf y) p)
            (Real.sqrt n • (intervalRegEstimator zf ylf yuf B hB p (y ∘ I) -
              intervalRegEstimator zf ylf yuf B hB p y))).real (Iic x)) (1 - α) <
          Real.sqrt n * linfEval ℝ B (intervalRegEstimator zf ylf yuf B hB p y).1
            (intervalRegEstimator zf ylf yuf B hB p y).2}) atTop ≤
      ((ν.map (intervalRegLinear zf ylf yuf B (regGram zf P) p)).map fun h =>
        intervalRegFullDeriv P zf ylf yuf B (intervalRegCoef (regGram zf P) p) (h + θ'))
        (Ici c) := by
  set b₀ := intervalRegCoef (regGram zf P) p with hb₀def
  have hw : Integrable (intervalRegEnvelope zf ylf yuf) P := hw2.integrable one_le_two
  set A := intervalRegLinear zf ylf yuf B (regGram zf P) p with hA
  -- the class: Donsker, envelope, pointwise measurable
  have hD : IsDonsker P (intervalRegClass zf ylf yuf B) :=
    isDonsker_intervalRegClass hzf hylf hyuf hZ4 hw2 hB
  obtain ⟨R, hR0, hG⟩ := exists_envelope_intervalRegClass (zf := zf) (ylf := ylf) (yuf := yuf)
    hB
  have hGi : Integrable (fun x => ‖zf x‖ ^ 2 + R * intervalRegEnvelope zf ylf yuf x) P :=
    (hZ4.integrable one_le_two).add (hw.const_mul R)
  have hpm := isPointwiseMeasurable_intervalRegClass (B := B) hzf hylf hyuf
  -- Hadamard directional differentiability on all of `ℝ^{d_z} × ℓ^∞(B)`
  have hφ := (hadamardDirDiff_intervalRegression hzf.aestronglyMeasurable
    hylf.aestronglyMeasurable hyuf.aestronglyMeasurable hw hB
    (interior_subset hb₀)).univ_of_mem_nhds
    (continuous_fst.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hb₀))
  have hφ' := continuous_intervalRegFullDeriv hzf.aestronglyMeasurable
    hylf.aestronglyMeasurable hyuf.aestronglyMeasurable hw B b₀
  have hφ00 : linfEval ℝ B (b₀, intervalRegCritLInf P zf ylf yuf B hB hw).1
      (b₀, intervalRegCritLInf P zf ylf yuf B hB hw).2 = 0 := by
    rw [linfEval_intervalRegCritLInf hB hw (interior_subset hb₀)]
    exact hφ0
  -- the linearisation and its consequence `√n(b̂_n − b₀) = O_P(1)`
  have hlin := tendsto_measure_intervalRegEstimator_sub_linear hB hw hS p hBd hν
  have hconv := weakConv_smul_sub_of_empProcLInf hBd hν A hlin
  have hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n => P) {y | M < Real.sqrt n *
        ‖intervalRegCoef (regSampleGram zf y) p - b₀‖} ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨M, hM⟩ := EmpiricalProcess.WeakConv.exists_eventually_measure_norm_gt_le hconv hη
    refine ⟨M, hM.mono fun n hn => le_trans (measure_mono ?_) hn⟩
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    show M < ‖Real.sqrt n • (intervalRegEstimator zf ylf yuf B hB p y -
      (b₀, intervalRegCritLInf P zf ylf yuf B hB hw))‖
    refine hy.trans_le (le_of_eq_of_le ?_ (norm_fst_le _))
    rw [Prod.smul_fst, Prod.fst_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  -- the support conditions
  have hcpt := exists_isCompact_map_intervalRegLinear_compl_le hzf hylf hyuf hw2 hD hBd hν
    (interior_subset hb₀) (regGram zf P) p
  have hcptθ := exists_isCompact_map_add_compl_le (fun x hx => Submodule.add_mem _ hx hθ') hcpt
  exact hφ.rejection_local_of_qmdPath_of_empProcLInf hφ' hφ00 hgm hpath hP0 cl hD
    (fun f hf => (hpm.1 f hf)) (M := ∫ x, (‖zf x‖ ^ 2 + R * intervalRegEnvelope zf ylf yuf x) ∂P)
    (fun f hf => abs_integral_le_integral_of_envelope hGi hG hf) hBd hν A
    tendsto_sqrt_natCast_atTop
    (tendsto_sqrt_smul_add_inv_sqrt_smul_sub (b₀, intervalRegCritLInf P zf ylf yuf B hB hw) θ')
    hpd (fun _ _ => trivial) hlin hcpt hcptθ
    (W := fun n => Fin n → Fin n) (ξ := fun n => unifLaw (id : (Fin n → Fin n) → _))
    (Gs := fun n y I => Real.sqrt n • (intervalRegEstimator zf ylf yuf B hB p (y ∘ I) -
      intervalRegEstimator zf ylf yuf B hB p y))
    (φh := fun n y h => intervalRegDerivEst (finSeqExtend fun i => zf (y i))
      (finSeqExtend fun i => ylf (y i)) (finSeqExtend fun i => yuf (y i)) B n (κ n)
      (Real.sqrt n) (intervalRegCoef (regSampleGram zf y) p) h)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (tendsto_measure_dBL_intervalRegEstimator_efron hD hpm hG hB hS p hBd hν)
    (derivEstConsistent_intervalRegDerivEst_pi hzf hylf hyuf hw hb₀ hO hκ hκr) hq

end Theorem33

section Example

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

/-- The scalar regressor `Z = x` as an element of `ℝ¹` (`d_z = 1`). -/
noncomputable def intervalRegExampleRegressor (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 x

theorem intervalRegExampleRegressor_apply (x : ℝ) (j : Fin 1) :
    intervalRegExampleRegressor x j = x := by
  rw [Subsingleton.elim j 0]
  simp [intervalRegExampleRegressor]

theorem intervalRegExampleRegressor_eq_smul (x : ℝ) :
    intervalRegExampleRegressor x = x • EuclideanSpace.single 0 1 := by
  ext j
  rw [Subsingleton.elim j 0]
  simp [intervalRegExampleRegressor]

theorem norm_intervalRegExampleRegressor (x : ℝ) : ‖intervalRegExampleRegressor x‖ = |x| := by
  rw [intervalRegExampleRegressor_eq_smul, norm_smul, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs]

theorem inner_intervalRegExampleRegressor (b : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    inner ℝ b (intervalRegExampleRegressor x) = b 0 * x := by
  simp [intervalRegExampleRegressor, EuclideanSpace.inner_single_right, mul_comm]

theorem intervalRegIntegrand_example (b : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    intervalRegIntegrand intervalRegExampleRegressor (fun _ => 1) (fun _ => 1) b x = b 0 * x := by
  unfold intervalRegIntegrand
  rw [inner_intervalRegExampleRegressor]
  ring

theorem intervalRegEnvelope_example (x : ℝ) :
    intervalRegEnvelope intervalRegExampleRegressor (fun _ => (1 : ℝ)) (fun _ => 1) x = |x| := by
  unfold intervalRegEnvelope
  simp [norm_intervalRegExampleRegressor]

theorem regGram_example : regGram intervalRegExampleRegressor (gaussianReal 0 1) = 1 := by
  ext j k
  rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
  simp only [regGram, Matrix.of_apply, intervalRegExampleRegressor_apply, Matrix.one_apply_eq]
  have := integral_sq_gaussianReal 1
  simp only [NNReal.coe_one] at this
  rw [← this]
  congr 1
  funext x
  ring

theorem intervalRegCoef_one {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) : intervalRegCoef 1 p = p := by
  simp [intervalRegCoef]

/-- **Non-vacuity of `intervalRegression_rejection_local_efron`: Theorem 3.3 for Example 2.2
with every hypothesis discharged.** The model: `x ∼ N(λ/√n, 1)` i.i.d. (the normal location path,
score `g(x) = x`), regressor `Z = x ∈ ℝ¹`, bounds `Y_l = Y_u = 1`, `p = 1`, `B = [−2, 2]` (the
closed ball of radius `2` in `ℝ¹`), threshold `κ_n = n^{1/4}`. Then `E[ZZ'] = 1`, `b₀ = 1`,
`ψ₀ = 0` (so `φ(θ₀) = 0`), `b̂_n = (∑xᵢ²/n)⁻¹` is random (as is its Efron bootstrap), and
`φ'(A(𝔾)) ∼ N(0, 1)`. With `α = 1 − Φ(1)` (critical level `c = 1`), the rejection probability of
the bootstrap test under `N(λ/√n, 1)ⁿ` has `P(Z + λ > 1) ≤ liminf` and
`limsup ≤ P(Z + λ ≥ 1)`, `Z ∼ N(0, 1)`. Here the derivative is linear (the identified set is a
point), so the example exercises the derivation of every hypothesis (linearisation of the matrix
inverse, Efron bootstrap, derivative estimator (28), Donsker and support conditions,
contiguity), not the directional nonlinearity. -/
theorem intervalRegression_rejection_local_efron_example (cl : ℝ) :
    ((gaussianReal 0 1).map fun h => h + cl) (Ioi 1) ≤
      liminf (fun n => (Measure.pi fun _ : Fin n => gaussShift (cl / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          intervalRegDerivEst (finSeqExtend fun i => intervalRegExampleRegressor (y i))
            (finSeqExtend fun _ : Fin n => (1 : ℝ)) (finSeqExtend fun _ : Fin n => (1 : ℝ))
            (Metric.closedBall 0 2) n (Real.sqrt (Real.sqrt n)) (Real.sqrt n)
            (intervalRegCoef (regSampleGram intervalRegExampleRegressor y)
              (EuclideanSpace.single 0 1))
            (Real.sqrt n • (intervalRegEstimator intervalRegExampleRegressor (fun _ => 1)
              (fun _ => 1) (Metric.closedBall 0 2) Metric.isBounded_closedBall
              (EuclideanSpace.single 0 1) (y ∘ I) -
              intervalRegEstimator intervalRegExampleRegressor (fun _ => 1) (fun _ => 1)
                (Metric.closedBall 0 2) Metric.isBounded_closedBall
                (EuclideanSpace.single 0 1) y))).real (Iic x))
            (1 - (1 - (gaussianReal 0 1).real (Iic 1))) <
          Real.sqrt n * linfEval ℝ (Metric.closedBall 0 2)
            (intervalRegEstimator intervalRegExampleRegressor (fun _ => 1) (fun _ => 1)
              (Metric.closedBall 0 2) Metric.isBounded_closedBall
              (EuclideanSpace.single 0 1) y).1
            (intervalRegEstimator intervalRegExampleRegressor (fun _ => 1) (fun _ => 1)
              (Metric.closedBall 0 2) Metric.isBounded_closedBall
              (EuclideanSpace.single 0 1) y).2}) atTop ∧
    limsup (fun n => (Measure.pi fun _ : Fin n => gaussShift (cl / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          intervalRegDerivEst (finSeqExtend fun i => intervalRegExampleRegressor (y i))
            (finSeqExtend fun _ : Fin n => (1 : ℝ)) (finSeqExtend fun _ : Fin n => (1 : ℝ))
            (Metric.closedBall 0 2) n (Real.sqrt (Real.sqrt n)) (Real.sqrt n)
            (intervalRegCoef (regSampleGram intervalRegExampleRegressor y)
              (EuclideanSpace.single 0 1))
            (Real.sqrt n • (intervalRegEstimator intervalRegExampleRegressor (fun _ => 1)
              (fun _ => 1) (Metric.closedBall 0 2) Metric.isBounded_closedBall
              (EuclideanSpace.single 0 1) (y ∘ I) -
              intervalRegEstimator intervalRegExampleRegressor (fun _ => 1) (fun _ => 1)
                (Metric.closedBall 0 2) Metric.isBounded_closedBall
                (EuclideanSpace.single 0 1) y))).real (Iic x))
            (1 - (1 - (gaussianReal 0 1).real (Iic 1))) <
          Real.sqrt n * linfEval ℝ (Metric.closedBall 0 2)
            (intervalRegEstimator intervalRegExampleRegressor (fun _ => 1) (fun _ => 1)
              (Metric.closedBall 0 2) Metric.isBounded_closedBall
              (EuclideanSpace.single 0 1) y).1
            (intervalRegEstimator intervalRegExampleRegressor (fun _ => 1) (fun _ => 1)
              (Metric.closedBall 0 2) Metric.isBounded_closedBall
              (EuclideanSpace.single 0 1) y).2}) atTop ≤
      ((gaussianReal 0 1).map fun h => h + cl) (Ici 1) := by
  set P := gaussianReal 0 1 with hP
  set zf := intervalRegExampleRegressor with hzfdef
  set ylf : ℝ → ℝ := fun _ => 1 with hylfdef
  set B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2 with hBdef
  set p : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with hpdef
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 1) × LInf B) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin 1) × LInf B) := ⟨rfl⟩
  have hzf : Measurable zf := by
    rw [hzfdef, show intervalRegExampleRegressor = fun x => x • EuclideanSpace.single 0 1 from
      funext intervalRegExampleRegressor_eq_smul]
    exact measurable_id.smul_const _
  have hylf : Measurable ylf := measurable_const
  have hB : Bornology.IsBounded B := Metric.isBounded_closedBall
  have hS : IsUnit (regGram zf P) := by rw [regGram_example]; exact isUnit_one
  have hcoef : intervalRegCoef (regGram zf P) p = p := by
    rw [regGram_example, intervalRegCoef_one]
  have hp0 : p 0 = 1 := by simp [hpdef]
  have hb₀ : intervalRegCoef (regGram zf P) p ∈ interior B := by
    rw [hcoef, hBdef, interior_closedBall _ two_ne_zero, Metric.mem_ball, dist_zero_right,
      hpdef, ← one_smul ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)),
      ← intervalRegExampleRegressor_eq_smul, norm_intervalRegExampleRegressor, abs_one]
    norm_num
  have hint : ∀ b : EuclideanSpace ℝ (Fin 1), intervalRegCrit P zf ylf ylf b = 0 := by
    intro b
    unfold intervalRegCrit
    simp_rw [hzfdef, hylfdef, intervalRegIntegrand_example]
    rw [integral_const_mul, hP, integral_id_gaussianReal, mul_zero]
  have hφ0 : intervalRegCrit P zf ylf ylf (intervalRegCoef (regGram zf P) p) = 0 := hint _
  have hmid : MemLp id 2 P := memLp_id_gaussianReal' 2 (by norm_num)
  have hZ4 : MemLp (fun x => ‖zf x‖ ^ 2) 2 P := by
    have h4 : Integrable (fun x : ℝ => ‖id x‖ ^ 4) P :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 (h4.congr (Eventually.of_forall
      fun x => ?_))
    simp only [hzfdef, norm_intervalRegExampleRegressor, id, Real.norm_eq_abs]
    rw [← sq_abs (|x| ^ 2), abs_pow, abs_abs]
    ring
  have hw2 : MemLp (intervalRegEnvelope zf ylf ylf) 2 P := by
    have : intervalRegEnvelope zf ylf ylf = fun x => ‖id x‖ := by
      funext x; rw [hzfdef, hylfdef, intervalRegEnvelope_example]; rfl
    rw [this]; exact hmid.norm
  have hw : Integrable (intervalRegEnvelope zf ylf ylf) P := hw2.integrable one_le_two
  have hD : IsDonsker P (intervalRegClass zf ylf ylf B) :=
    isDonsker_intervalRegClass hzf hylf hylf hZ4 hw2 hB
  obtain ⟨R, hR0, hG⟩ := exists_envelope_intervalRegClass (zf := zf) (ylf := ylf) (yuf := ylf) hB
  have hGi : Integrable (fun x => ‖zf x‖ ^ 2 + R * intervalRegEnvelope zf ylf ylf x) P :=
    (hZ4.integrable one_le_two).add (hw.const_mul R)
  have hBd : IsPointwiseCentredBounded P (intervalRegClass zf ylf ylf B) :=
    isPointwiseCentredBounded_of_envelope hGi hG
  obtain ⟨ν, hνp, -, hν⟩ := hD.exists_weakConv_pi hBd
  -- the centring direction `cv₀ f = λ ∫ f(x) x dP`
  have hGx : Integrable (fun x => (‖zf x‖ ^ 2 + R * intervalRegEnvelope zf ylf ylf x) * |x|) P := by
    have h3 : Integrable (fun x : ℝ => ‖id x‖ ^ 3) P :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 3).integrable_norm_pow (by norm_num)
    have h2 : Integrable (fun x : ℝ => x ^ 2) P := hmid.integrable_sq
    refine (h3.add (h2.const_mul R)).congr (Eventually.of_forall fun x => ?_)
    simp only [id, Real.norm_eq_abs]
    rw [hzfdef, hylfdef, intervalRegEnvelope_example, norm_intervalRegExampleRegressor]
    simp only [Pi.add_apply]
    rw [← sq_abs x]
    ring
  let cv₀ : LInf (intervalRegClass zf ylf ylf B) :=
    ⟨fun f => cl * ∫ x, (f : ℝ → ℝ) x * x ∂P, memℓp_infty_iff.2
      ⟨|cl| * ∫ x, (‖zf x‖ ^ 2 + R * intervalRegEnvelope zf ylf ylf x) * |x| ∂P, by
        rintro _ ⟨f, rfl⟩
        show ‖cl * ∫ x, (f : ℝ → ℝ) x * x ∂P‖ ≤ _
        rw [norm_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hGx
          (Eventually.of_forall fun x => ?_)) (abs_nonneg cl)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hG f f.2 x) (abs_nonneg x)⟩⟩
  set A := intervalRegLinear zf ylf ylf B (regGram zf P) p with hA
  set θ' := A cv₀ with hθ'def
  have hcvb : ∀ b (hb : b ∈ B), cv₀ ⟨_, intervalRegIntegrand_mem_intervalRegClass hb⟩ =
      cl * b 0 := by
    intro b hb
    show cl * ∫ x, intervalRegIntegrand zf ylf ylf b x * x ∂P = cl * b 0
    simp_rw [hzfdef, hylfdef, intervalRegIntegrand_example]
    congr 1
    have := integral_sq_gaussianReal 1
    simp only [NNReal.coe_one] at this
    calc ∫ x, b 0 * x * x ∂P = b 0 * ∫ x, x ^ 2 ∂P := by
          rw [← integral_const_mul]; congr 1; funext x; ring
      _ = b 0 := by rw [hP, this, mul_one]
  have hθ' : θ' ∈ ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))).prod
      (evalContSubmodule (linfEval ℝ B) B (intervalRegCoef (regGram zf P) p)) :
        Set (EuclideanSpace ℝ (Fin 1) × LInf B)) := by
    refine Submodule.mem_prod.2 ⟨Submodule.mem_top, ?_⟩
    show ContinuousWithinAt (fun b => linfEval ℝ B b θ'.2) B _
    have hc : Continuous fun b : EuclideanSpace ℝ (Fin 1) => cl * b 0 :=
      continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    refine hc.continuousWithinAt.congr (fun b hb => ?_) ?_
    · rw [linfEval_apply_of_mem hb]; exact hcvb b hb
    · rw [linfEval_apply_of_mem (interior_subset hb₀)]; exact hcvb _ (interior_subset hb₀)
  have hpd : ∀ cv : LInf (intervalRegClass zf ylf ylf B),
      (∀ f : intervalRegClass zf ylf ylf B, cv f = cl * ∫ x, (f : ℝ → ℝ) x * id x ∂P) →
        A cv = θ' := by
    intro cv hcv
    rw [hθ'def]
    congr 1
    ext f
    exact hcv f
  -- the limit law of `φ'(A(𝔾))` is `N(0, 1)`
  set φ' := intervalRegFullDeriv P zf ylf ylf B (intervalRegCoef (regGram zf P) p) with hφ'def
  have hderiv0 : ∀ h : EuclideanSpace ℝ (Fin 1), intervalRegDeriv P zf ylf ylf p h = 0 := by
    intro h
    unfold intervalRegDeriv intervalRegDerivIntegrand
    simp only [hzfdef, hylfdef, inner_intervalRegExampleRegressor, sub_self, mul_zero, add_zero,
      mul_one]
    rw [integral_const_mul, hP, integral_id_gaussianReal, mul_zero]
  have hpB : p ∈ B := by rw [← hcoef]; exact interior_subset hb₀
  have hφ'lin : ∀ h, φ' h = linfEval ℝ B p h.2 := by
    intro h
    rw [hφ'def, hcoef]
    unfold intervalRegFullDeriv
    rw [hderiv0, add_zero]
  set fp : intervalRegClass zf ylf ylf B := ⟨_, intervalRegIntegrand_mem_intervalRegClass hpB⟩
    with hfp
  have h0B : (0 : EuclideanSpace ℝ (Fin 1)) ∈ B := by
    rw [hBdef]; exact Metric.mem_closedBall_self (by norm_num)
  set f0 : intervalRegClass zf ylf ylf B := ⟨_, intervalRegIntegrand_mem_intervalRegClass h0B⟩
    with hf0
  have hφ'A : ∀ z, φ' (A z) = z fp := by
    intro z
    rw [hφ'lin, linfEval_apply_of_mem hpB]
    rfl
  have hf0v : ∀ x, (f0 : ℝ → ℝ) x = 0 := fun x => by
    show intervalRegIntegrand zf ylf ylf 0 x = 0
    rw [hzfdef, hylfdef, intervalRegIntegrand_example]; simp
  have hfpv : ∀ x, (fp : ℝ → ℝ) x = x := fun x => by
    show intervalRegIntegrand zf ylf ylf p x = x
    rw [hzfdef, hylfdef, intervalRegIntegrand_example, hp0, one_mul]
  have hz0 : ∀ᵐ z ∂ν, z f0 = 0 := by
    have h1 := hν.map (continuous_apply_linf f0)
    have h2 : (fun n (y : Fin n → ℝ) => (empProcLInfOf P hBd y) f0) = fun _ _ => (0 : ℝ) := by
      funext n y
      simp [empProcLInfOf_apply, empProc, hf0v]
    rw [h2] at h1
    have h3 := WeakConv.unique h1 (weakConv_const_dirac (μ := fun n : ℕ =>
      Measure.pi fun _ : Fin n => P) (l := atTop) (0 : ℝ))
    have h4 : (ν.map fun z => z f0) ({0}ᶜ : Set ℝ) = 0 := by
      rw [h3, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
      simp
    rw [Measure.map_apply (continuous_apply_linf f0).measurable
      (measurableSet_singleton 0).compl] at h4
    exact measure_eq_zero_iff_ae_notMem.1 h4 |>.mono fun z hz => by simpa using hz
  have hfm : ∀ f ∈ intervalRegClass zf ylf ylf B, Measurable f := fun f hf =>
    (isPointwiseMeasurable_intervalRegClass (B := B) hzf hylf hylf).1 f hf
  have hlaw : (ν.map A).map φ' = gaussianReal 0 1 := by
    rw [Measure.map_map (continuous_intervalRegFullDeriv hzf.aestronglyMeasurable
      hylf.aestronglyMeasurable hylf.aestronglyMeasurable hw B _).measurable
      A.continuous.measurable]
    have hwc := (weakConv_canonLaw_seqTake_iff P
      (X := fun n (y : Fin n → ℝ) => empProcLInfOf P hBd y)).2 hν
    have hfp2 : MemLp (fp : ℝ → ℝ) 2 P :=
      hmid.ae_eq (Eventually.of_forall fun x => by simp [hfpv])
    have hf02 : MemLp (f0 : ℝ → ℝ) 2 P :=
      (memLp_const (0 : ℝ)).ae_eq (Eventually.of_forall fun x => by simp [hf0v])
    have hg := map_sub_eq_gaussianReal_of_weakConv hBd hwc (f := fp) (g := f0)
      (hfm _ fp.2) (hfm _ f0.2) hfp2 hf02
    have hvar : Var[(fp : ℝ → ℝ) - (f0 : ℝ → ℝ); P] = 1 := by
      have : (fp : ℝ → ℝ) - (f0 : ℝ → ℝ) = id := by
        funext x; simp [hfpv, hf0v]
      rw [this, hP, variance_id_gaussianReal]; rfl
    rw [hvar] at hg
    simp only [Real.toNNReal_one] at hg
    rw [← hg]
    refine Measure.map_congr ?_
    filter_upwards [hz0] with z hz
    show φ' (A z) = z fp - z f0
    rw [hφ'A, hz, sub_zero]
  have hshift : ((ν.map A).map fun h => φ' (h + θ')) = (gaussianReal 0 1).map fun h => h + cl := by
    have hθ'v : φ' θ' = cl := by
      rw [hφ'lin, hθ'def]
      rw [linfEval_apply_of_mem hpB]
      show cv₀ fp = cl
      rw [hfp, hcvb p hpB, hp0, mul_one]
    have hadd : ∀ h, φ' (h + θ') = φ' h + cl := by
      intro h
      rw [hφ'lin, hφ'lin, Prod.snd_add, map_add, ← hθ'v, hφ'lin]
    simp_rw [hadd]
    rw [← hlaw, Measure.map_map (measurable_add_const cl)
      (continuous_intervalRegFullDeriv hzf.aestronglyMeasurable
        hylf.aestronglyMeasurable hylf.aestronglyMeasurable hw B _).measurable]
    rfl
  have hq : ∀ ε : ℝ, 0 < ε →
      ((ν.map A).map φ').real (Iic (1 - ε)) < 1 - (1 - (gaussianReal 0 1).real (Iic 1)) ∧
      1 - (1 - (gaussianReal 0 1).real (Iic 1)) < ((ν.map A).map φ').real (Iic (1 + ε)) := by
    intro ε hε
    rw [hlaw, sub_sub_cancel]
    exact ⟨measureReal_gaussianReal_Iic_lt (by linarith),
      measureReal_gaussianReal_Iic_lt (by linarith)⟩
  have key := intervalRegression_rejection_local_efron (P := P) (zf := zf) (ylf := ylf)
    (yuf := ylf) (B := B) hzf hylf hylf hZ4 hw2 hS hB p hb₀ hφ0 (Pt := gaussShift)
    measurable_id differentiableInQuadraticMeanPath_gaussShift gaussShift_zero cl hBd hν hθ'
    hpd tendsto_sqrt_sqrt_atTop
    tendsto_sqrt_sqrt_div_sqrt hq
  rw [hshift] at key
  exact key

end Example

end EmpiricalProcess
