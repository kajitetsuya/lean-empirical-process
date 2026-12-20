/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosOpen
import EmpiricalProcess.Literature.FangSantosPretest

/-!
# Fang and Santos (2019): the analytic derivative estimator (28)

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Example 2.2 (cont.), display (28) (p. 392), and Supplementary Appendix,
§S.4.2, Lemma S.4.4 (p. 30; proof pp. 32–34).

## Setting

In the interval outcome regression (Example 2.2), `φ(b, ψ) = ψ(b)` on `ℝ^{d_z} × ℓ^∞(B)` has at
`θ₀ = (b₀, ψ₀)` the directional derivative (15)
`φ'(h) = h_ψ(b₀) + E[h_b'Z Y_l + τ_{b₀'Z}(h_b'Z)(Y_u − Y_l)]`, with `τ_c` the derivative (12)
of `max{·, 0}` at `c` (`intervalRegFullDeriv`, `maxZeroDeriv`). The paper estimates it by (28):
plug in `b̂_n` for `b₀`, the empirical measure for `E`, and decide the regime of `τ` at each
observation by the pre-test (26) applied to the studentized index `T_i = √n b̂_n'Z_i/‖Z_i‖`
with threshold `κ_n` (`intervalRegDerivEst`), and states that this estimator satisfies
Assumption 4 provided `κ_n → ∞` and `κ_n/√n → 0`, which by Theorem 3.2 makes the bootstrap
`φ̂'_n(√n(θ̂*_n − θ̂_n))` consistent.

## Main results

* `intervalRegDerivEst`, `intervalRegDerivEst_eq` — the estimator (28), in the paper's
  indicator form.
* `derivEstConsistent_intervalRegDerivEst` — **(28) satisfies Assumption 4**, for any estimator
  `b̂_n` with `r_n(b̂_n − b₀) = O_P(1)` and any `κ_n → ∞`, `κ_n/r_n → 0`.
* `tendsto_measure_dBL_intervalRegDerivEst_bootstrap` — Theorem 3.2 with (28): the bootstrap
  of p. 392 is consistent for the law of `φ'(G₀)`, given bootstrap consistency for
  `(G_b, G_ψ)` (`hboot`).
* Non-vacuity: `derivEstConsistent_intervalRegDerivEst_example` (a kink at `b₀ = 0` with
  `P(b₀'Z = 0) = 1`, every hypothesis discharged).

The proof splits `φ̂'_n(h) − φ'(h)` into three parts. (i) `h_ψ(b̂_n) − h_ψ(b₀)`: a compact
subset of `ℝ^{d_z} × {h_ψ continuous at b₀}` is equicontinuous at `b₀`
(`eventually_forall_abs_linfEval_sub_lt`). (ii) Misclassification by the pre-test: on
`{r_n‖b̂_n − b₀‖ ≤ M}` with `M < κ_n`, the pre-test picks the right regime except at
observations with `0 < |b₀'Z_i| ≤ ((κ_n + M)/r_n)‖Z_i‖`
(`abs_pretestDeriv_sub_maxZeroDeriv_le`), whose weighted frequency has mean
`E[‖Z‖|Y_u − Y_l| 1{0 < |b₀'Z| ≤ δ_n‖Z‖}] → 0` (`tendsto_integral_intervalRegMisclassWeight`)
and is small by Markov's inequality (`measure_lt_avg_le`). (iii) Empirical minus population
average of the integrand of (15), uniformly over bounded `h_b`: a uniform law of large numbers
for families Lipschitz in a finite-dimensional parameter
(`eventually_measure_exists_lt_abs_avg_sub_le`, from Etemadi's strong law in Mathlib).

## Generality and deviations

* Lemma S.4.4 assumes Assumption S.2 (the statement of Lemma S.4.4 prints S.3, a typo; the
  proof uses S.2 (i), (iii)): an i.i.d. sample with
  `E[(Y_u² + Y_l²)(1 + ‖Z‖²)] ∨ E‖Z‖⁴ < ∞`, `E[ZZ']` invertible, `B` compact with
  `b₀ = (E[ZZ'])⁻¹p` interior; also `r_n = √n` and `b̂_n = (∑ Z_iZ_i'/n)⁻¹p`. Here: a pairwise
  independent, identically distributed sample with values in any measurable space; the single
  moment condition `E[‖Z‖(|Y_l| + |Y_u − Y_l|)] < ∞`; any `b̂_n` with
  `r_n(b̂_n − b₀) = O_P(1)` (outer probability) at any rate with `κ_n/r_n → 0`; `b₀` interior to
  an arbitrary `B`; `Y_l ≤ Y_u` is not used. `ℝ^{d_z}` is any finite-dimensional real inner
  product space.
* Assumption 4 is checked tangentially to `ℝ^{d_z} × {h_ψ continuous at b₀}`, which contains
  the paper's `ℝ^{d_z} × C(B)`.
* The bootstrap corollary takes the consistency of the nonparametric bootstrap for
  `√n(θ̂_n − θ₀)` in `ℝ^{d_z} × ℓ^∞(B)` (the Assumption 3 part of Lemma S.4.4) as the hypothesis
  `hboot`, and the measurability of the bootstrap draws as hypotheses, as in
  `tendsto_measure_dBL_derivBootstrap_weights`. For estimators linear in a Donsker empirical
  process, `hboot` is derived in `Literature/FangSantosDonskerBootstrap.lean`
  (`tendsto_measure_dBL_efron_of_lipschitzWith`); the Donsker property of the class of
  Example 2.2 is `isDonsker_intervalRegClass` (`Literature/FangSantosIntervalDonsker.lean`), and
  the linearization of `b̂_n`, `hboot` for Example 2.2 and Theorem 3.3 for Example 2.2 are in
  `Literature/FangSantosIntervalLinear.lean`.
* `κ_n` is deterministic here. A data-driven threshold (any `κ̂_n` with `κ̂_n → ∞` and
  `κ̂_n/r_n → 0` in outer probability) is treated in `Literature/FangSantosRandomThreshold.lean`;
  that the paper's choice (the conditional `1 − α_n` quantile of `‖G*_{b,n}‖`, p. 392)
  satisfies these conditions is not formalized.

## Paper findings

* The statement of Lemma S.4.4 (Supplementary Appendix p. 30) assumes "Assumption S.3", which
  is the assumption of the later stochastic dominance example; the assumption for Example 2.2,
  and the one its proof uses (parts (i) and (iii)), is Assumption S.2 (p. 29). A typo, with no
  mathematical consequence.

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric ProbabilityTheory Finset
open ZEstimator (linfEval evalContSubmodule linfEval_apply_of_mem norm_linfEval_le)
open scoped ENNReal

section SampleAverages

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳}

/-- The weak law of large numbers in outer probability, from Etemadi's strong law (Mathlib's
`strong_law_ae_real`): for a pairwise independent, identically distributed sequence `X_i` and a
measurable `f` with `E|f(X_0)| < ∞`, `P(|n⁻¹ ∑_{i<n} f(X_i) − E f(X_0)| > ε) → 0`. -/
theorem tendsto_measure_lt_abs_avg_sub (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    {f : 𝒳 → ℝ} (hf : Measurable f) (hint : Integrable (fun ω => f (X 0 ω)) P) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => P {ω | ε < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i ω) -
      ∫ ω, f (X 0 ω) ∂P|}) atTop (𝓝 0) := by
  have hs := strong_law_ae_real (fun i ω => f (X i ω)) hint
    (fun i j hij => (hind hij).comp hf hf) (fun i => (hid i).comp hf)
  have hm := tendstoInMeasure_of_tendsto_ae
    (f := fun (n : ℕ) ω => (∑ i ∈ Finset.range n, f (X i ω)) / n)
    (g := fun _ => ∫ ω, f (X 0 ω) ∂P)
    (fun n => ((Finset.measurable_sum _ fun i _ => hf.comp (hX i)).div_const _
      ).aestronglyMeasurable) hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hm (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)) (fun n => zero_le)
    (fun n => measure_mono fun ω (hω : ε < _) => ?_)
  show ENNReal.ofReal ε ≤ edist _ _
  simp only [edist_dist, Real.dist_eq, div_eq_inv_mul]
  exact ENNReal.ofReal_le_ofReal hω.le

/-- Markov's inequality for a sample average of identically distributed nonnegative terms:
`P(n⁻¹ ∑_{i<n} w(X_i) > t) ≤ E w(X_0)/t`. -/
theorem measure_lt_avg_le (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    {w : 𝒳 → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hint : Integrable (fun ω => w (X 0 ω)) P) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    P {ω | t < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w (X i ω)} ≤
      ENNReal.ofReal ((∫ ω, w (X 0 ω) ∂P) / t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : {ω | t < ((0 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range 0, w (X i ω)} = ∅ := by
      ext ω; simp [not_lt.2 ht.le]
    rw [this, measure_empty]; exact zero_le
  have hi : ∀ i, Integrable (fun ω => w (X i ω)) P := fun i =>
    ((hid i).comp hw).integrable_iff.2 hint
  have havg : Integrable (fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w (X i ω)) P :=
    (integrable_finsetSum _ fun i _ => hi i).const_mul _
  have hE : ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w (X i ω) ∂P = ∫ ω, w (X 0 ω) ∂P := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
    have : ∀ i ∈ Finset.range n, ∫ ω, w (X i ω) ∂P = ∫ ω, w (X 0 ω) ∂P := fun i _ =>
      ((hid i).comp hw).integral_eq
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_range, nsmul_eq_mul]
    field_simp
  have hM := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => mul_nonneg (inv_nonneg.2 n.cast_nonneg)
      (Finset.sum_nonneg fun i _ => hw0 (X i ω))) havg t
  rw [hE] at hM
  calc P {ω | t < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w (X i ω)}
      ≤ P {ω | t ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w (X i ω)} :=
        measure_mono fun ω (h : t < _) => h.le
    _ = ENNReal.ofReal (P.real {ω | t ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w (X i ω)}) :=
        (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal ((∫ ω, w (X 0 ω) ∂P) / t) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ ht]; linarith

/-- `|n⁻¹ ∑ a_i − n⁻¹ ∑ b_i| ≤ n⁻¹ ∑ |a_i − b_i|`. -/
theorem abs_avg_sub_avg_le (n : ℕ) (a b : ℕ → ℝ) :
    |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, b i| ≤
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |a i - b i| := by
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.2 n.cast_nonneg)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.2 n.cast_nonneg)

/-- **A uniform law of large numbers over a closed ball** for a family `g_v`, `v ∈ F`, that is
Lipschitz in the parameter with an integrable envelope (`|g_v − g_u| ≤ ‖v − u‖ e`), for a
pairwise independent, identically distributed sequence and `F` a proper normed space (e.g.
finite-dimensional): `P(∃ v, ‖v‖ ≤ R, |n⁻¹ ∑_{i<n} g_v(X_i) − E g_v(X_0)| > ε) → 0`. (A
finite net of the ball, the weak law at the net points and Markov's inequality for the
envelope; compare van der Vaart and Wellner (2023), Theorem 2.4.1.) -/
theorem eventually_measure_exists_lt_abs_avg_sub_le {F : Type*} [NormedAddCommGroup F]
    [ProperSpace F] (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : F → 𝒳 → ℝ} (hg : ∀ v, Measurable (g v))
    (hgi : ∀ v, Integrable (fun ω => g v (X 0 ω)) P) {e : 𝒳 → ℝ} (he : Measurable e)
    (he0 : ∀ x, 0 ≤ e x) (hei : Integrable (fun ω => e (X 0 ω)) P)
    (hlip : ∀ v u x, |g v x - g u x| ≤ ‖v - u‖ * e x) (R : ℝ) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, P {ω | ∃ v ∈ closedBall (0 : F) R, ε < |(n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, g v (X i ω) - ∫ ω, g v (X 0 ω) ∂P|} ≤ ENNReal.ofReal η := by
  set Ee := ∫ ω, e (X 0 ω) ∂P with hEe
  have hEe0 : 0 ≤ Ee := integral_nonneg fun ω => he0 _
  set T := 2 * Ee / η + 1 with hT
  have hT0 : 0 < T := by positivity
  set τ := ε / (2 * (T + Ee) + 1) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτT : τ * T + τ * Ee < ε / 2 := by
    rw [← mul_add, hτ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : F) R) hτ0
  have hlim : Tendsto (fun n : ℕ => ∑ u ∈ htf.toFinset, P {ω | ε / 2 < |(n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, g u (X i ω) - ∫ ω, g u (X 0 ω) ∂P|}) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ u ∈ htf.toFinset, (0 : ℝ≥0∞) by simp]
    exact tendsto_finsetSum _ fun u _ =>
      tendsto_measure_lt_abs_avg_sub hX hind hid (hg u) (hgi u) (by positivity)
  have hev := (tendsto_order.1 hlim).2 (ENNReal.ofReal (η / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [hev] with n hn
  have hMk : P {ω | T < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, e (X i ω)} ≤ ENNReal.ofReal (η / 2) := by
    refine (measure_lt_avg_le hid he he0 hei n hT0).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ hT0, hT]
    field_simp
    linarith
  calc P {ω | ∃ v ∈ closedBall (0 : F) R, ε < |(n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, g v (X i ω) - ∫ ω, g v (X 0 ω) ∂P|}
      ≤ P ({ω | T < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, e (X i ω)} ∪
          ⋃ u ∈ htf.toFinset, {ω | ε / 2 < |(n : ℝ)⁻¹ *
            ∑ i ∈ Finset.range n, g u (X i ω) - ∫ ω, g u (X 0 ω) ∂P|}) := by
        refine measure_mono fun ω ⟨v, hv, hlt⟩ => ?_
        by_contra hnot
        simp only [mem_union, mem_ofPred_eq, mem_iUnion, Set.Finite.mem_toFinset, not_or,
          not_exists, not_lt] at hnot
        obtain ⟨hTe, hnet⟩ := hnot
        obtain ⟨u, hut, hvu⟩ := mem_iUnion₂.1 (hcov hv)
        have hvu' : ‖v - u‖ < τ := by rw [← dist_eq_norm]; exact hvu
        have h1 : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g v (X i ω) -
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g u (X i ω)| ≤ τ * T := by
          refine (abs_avg_sub_avg_le n _ _).trans ?_
          calc (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |g v (X i ω) - g u (X i ω)|
              ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖v - u‖ * e (X i ω) :=
                mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hlip _ _ _)
                  (inv_nonneg.2 n.cast_nonneg)
            _ = ‖v - u‖ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, e (X i ω)) := by
                rw [← mul_sum]; ring
            _ ≤ τ * T := mul_le_mul hvu'.le hTe
                (mul_nonneg (inv_nonneg.2 n.cast_nonneg) (sum_nonneg fun i _ => he0 _))
                hτ0.le
        have h2 : |∫ ω, g v (X 0 ω) ∂P - ∫ ω, g u (X 0 ω) ∂P| ≤ τ * Ee := by
          rw [← integral_sub (hgi v) (hgi u), ← Real.norm_eq_abs]
          refine (norm_integral_le_of_norm_le (hei.const_mul ‖v - u‖)
            (Eventually.of_forall fun ω => ?_)).trans ?_
          · rw [Real.norm_eq_abs]; exact hlip _ _ _
          · rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_right hvu'.le hEe0
        have h3 := hnet u hut
        have : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g v (X i ω) - ∫ ω, g v (X 0 ω) ∂P| ≤
            τ * T + ε / 2 + τ * Ee := by
          have e1 := abs_le.1 h1
          have e2 := abs_le.1 h2
          have e3 := abs_le.1 h3
          rw [abs_le]; constructor <;> linarith
        linarith
    _ ≤ P {ω | T < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, e (X i ω)} +
          ∑ u ∈ htf.toFinset, P {ω | ε / 2 < |(n : ℝ)⁻¹ *
            ∑ i ∈ Finset.range n, g u (X i ω) - ∫ ω, g u (X 0 ω) ∂P|} :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hMk hn.le
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end SampleAverages

section Pretest

/-- The pre-test estimator (26) never exceeds its argument in absolute value. -/
theorem abs_pretestDeriv_le (κ T x : ℝ) : |pretestDeriv κ T x| ≤ |x| := by
  unfold pretestDeriv
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg x
  · rcases le_total x 0 with h | h
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg x
    · rw [max_eq_left h]

/-- The indicator form of the pre-test estimator used in (28) of Fang and Santos (2019, p. 392):
`pretestDeriv κ T x = x 1{T > κ} + max{x, 0} 1{|T| ≤ κ}`. -/
theorem pretestDeriv_eq_indicator (κ T x : ℝ) :
    pretestDeriv κ T x = x * (if κ < T then 1 else 0) + max x 0 * (if |T| ≤ κ then 1 else 0) := by
  unfold pretestDeriv
  by_cases h1 : κ < T
  · have : ¬ |T| ≤ κ := fun h => absurd ((le_abs_self T).trans h) (not_le.2 h1)
    simp [h1, this]
  · by_cases h2 : T < -κ
    · have : ¬ |T| ≤ κ := fun h => by have := neg_abs_le T; linarith
      simp [h1, h2, this]
    · have : |T| ≤ κ := abs_le.2 ⟨by linarith, not_lt.1 h1⟩
      simp [h1, h2, this]

/-- The derivative (12) of `max{·, 0}` is `1`-Lipschitz in the direction. -/
theorem abs_maxZeroDeriv_sub_le (c x y : ℝ) :
    |maxZeroDeriv c x - maxZeroDeriv c y| ≤ |x - y| := by
  unfold maxZeroDeriv
  split_ifs
  · exact le_rfl
  · exact abs_max_sub_max_le_abs x y 0
  · simp

/-- The derivative (12) of `max{·, 0}` is jointly measurable in the point and the direction. -/
theorem measurable_maxZeroDeriv : Measurable fun p : ℝ × ℝ => maxZeroDeriv p.1 p.2 := by
  have : (fun p : ℝ × ℝ => maxZeroDeriv p.1 p.2) = fun p =>
      p.2 * (if 0 < p.1 then 1 else 0) + max p.2 0 * (if p.1 = 0 then 1 else 0) :=
    funext fun p => maxZeroDeriv_eq_indicator p.1 p.2
  rw [this]
  have h1 : Measurable fun t : ℝ => if 0 < t then (1 : ℝ) else 0 :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have h2 : Measurable fun t : ℝ => if t = 0 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  exact (measurable_snd.mul (h1.comp measurable_fst)).add
    ((measurable_snd.max measurable_const).mul (h2.comp measurable_fst))

/-- **Misclassification by the pre-test of (28)**, pointwise. Write the studentized statistic of
(28) as `T = r(c + e)/s`, with `c = b₀'z` (the population index), `e = (b̂ − b₀)'z`, `s = ‖z‖`.
If `r > 0`, `0 ≤ M < κ` and `|r e| ≤ M s` (true when `r‖b̂ − b₀‖ ≤ M`), the pre-test estimator
picks the regime of the true derivative (12) except when `0 < |c| ≤ ((κ + M)/r) s`, and the error
is at most `2|x|`. -/
theorem abs_pretestDeriv_sub_maxZeroDeriv_le {κ M r s c e x : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hMκ : M < κ) (hs : 0 ≤ s) (he : |r * e| ≤ M * s) (hs0 : s = 0 → c = 0 ∧ x = 0) :
    |pretestDeriv κ (r * (c + e) / s) x - maxZeroDeriv c x| ≤
      2 * |x| * (if 0 < |c| ∧ |c| ≤ (κ + M) / r * s then 1 else 0) := by
  rcases hs.eq_or_lt with hs' | hs'
  · obtain ⟨rfl, rfl⟩ := hs0 hs'.symm
    simp [pretestDeriv, maxZeroDeriv]
  by_cases hcond : 0 < |c| ∧ |c| ≤ (κ + M) / r * s
  · simp only [hcond, and_self, ↓reduceIte, mul_one]
    calc _ ≤ |pretestDeriv κ (r * (c + e) / s) x| + |maxZeroDeriv c x| := abs_sub _ _
      _ ≤ |x| + |x| := add_le_add (abs_pretestDeriv_le _ _ _) (abs_maxZeroDeriv_le _ _)
      _ = 2 * |x| := by ring
  · simp only [hcond, ↓reduceIte, mul_zero]
    suffices pretestDeriv κ (r * (c + e) / s) x = maxZeroDeriv c x by
      rw [this, sub_self, abs_zero]
    have hre := abs_le.1 he
    have hκ0 : 0 < κ := hM.trans_lt hMκ
    have hexp : r * (c + e) = r * c + r * e := by ring
    have hMs : M * s < κ * s := mul_lt_mul_of_pos_right hMκ hs'
    rcases lt_trichotomy c 0 with hc | hc | hc
    · have hbig : (κ + M) / r * s < -c := by
        have := not_and.1 hcond (abs_pos.2 hc.ne)
        rw [abs_of_neg hc] at this
        exact lt_of_not_ge this
      have hbig' : (κ + M) * s < -c * r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hr] at hbig; linarith
      have hT : r * (c + e) / s < -κ := by
        rw [div_lt_iff₀ hs', hexp]; nlinarith
      have hT' : ¬ κ < r * (c + e) / s := fun h => by linarith
      simp [pretestDeriv, maxZeroDeriv, hT, hT', not_lt.2 hc.le, hc.ne]
    · subst hc
      have hT1 : ¬ κ < r * (0 + e) / s := by
        rw [lt_div_iff₀ hs']; nlinarith
      have hT2 : ¬ r * (0 + e) / s < -κ := by
        rw [div_lt_iff₀ hs']; nlinarith
      simp only [pretestDeriv, maxZeroDeriv, hT1, hT2, lt_irrefl, ite_false, ite_true]
    · have hbig : (κ + M) / r * s < c := by
        have := not_and.1 hcond (abs_pos.2 hc.ne')
        rw [abs_of_pos hc] at this
        exact lt_of_not_ge this
      have hbig' : (κ + M) * s < c * r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hr] at hbig; linarith
      have hT : κ < r * (c + e) / s := by
        rw [lt_div_iff₀ hs', hexp]; nlinarith
      simp [pretestDeriv, maxZeroDeriv, hT, hc]

end Pretest

section Estimator

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The analytic derivative estimator (28)** of Fang and Santos (2019, p. 392; Supplementary
Appendix p. 30) for the interval outcome regression (Example 2.2): from a sample
`(Z_i, Y_{l,i}, Y_{u,i})`, `i < n`, a threshold `κ`, a rate `r` (the paper's `√n`) and the
estimate `b̂` of `b₀`,
`φ̂'_n(h) = h_ψ(b̂) + n⁻¹ ∑_{i<n} [h_b'Z_i Y_{l,i} + τ̂_i(h_b'Z_i)(Y_{u,i} − Y_{l,i})]`,
with `τ̂_i` the pre-test estimator (26) at the studentized index `T_i = r b̂'Z_i/‖Z_i‖`
(`pretestDeriv`; `z/‖z‖ = 0` when `z = 0`, as in the supplement). This is (28)
(`intervalRegDerivEst_eq`). -/
noncomputable def intervalRegDerivEst (Z : ℕ → F) (Yl Yu : ℕ → ℝ) (B : Set F) (n : ℕ)
    (κ r : ℝ) (b : F) (h : F × LInf B) : ℝ :=
  linfEval ℝ B b h.2 + (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (inner ℝ h.1 (Z i) * Yl i +
    pretestDeriv κ (r * inner ℝ b (Z i) / ‖Z i‖) (inner ℝ h.1 (Z i)) * (Yu i - Yl i))

/-- `intervalRegDerivEst` is display (28) of Fang and Santos (2019, p. 392):
`h_ψ(b̂) + n⁻¹ ∑ h_b'Z_i(Y_{l,i} + (Y_{u,i} − Y_{l,i})1{T_i > κ}) +
n⁻¹ ∑ max{h_b'Z_i, 0}(Y_{u,i} − Y_{l,i})1{|T_i| ≤ κ}`, `T_i = r b̂'Z_i/‖Z_i‖`. -/
theorem intervalRegDerivEst_eq (Z : ℕ → F) (Yl Yu : ℕ → ℝ) (B : Set F) (n : ℕ) (κ r : ℝ)
    (b : F) (h : F × LInf B) :
    intervalRegDerivEst Z Yl Yu B n κ r b h = linfEval ℝ B b h.2 +
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, inner ℝ h.1 (Z i) * (Yl i + (Yu i - Yl i) *
        (if κ < r * inner ℝ b (Z i) / ‖Z i‖ then 1 else 0)) +
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, max (inner ℝ h.1 (Z i)) 0 * (Yu i - Yl i) *
        (if |r * inner ℝ b (Z i) / ‖Z i‖| ≤ κ then 1 else 0) := by
  unfold intervalRegDerivEst
  rw [add_assoc, ← mul_add, ← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [pretestDeriv_eq_indicator]
  ring

/-- The weight `‖z‖ |d| 1{0 < |b₀'z| ≤ δ‖z‖}` bounding the misclassification error of the
pre-test in (28) at a sample point `z` with `d = y_u − y_l`. -/
noncomputable def intervalRegMisclassWeight (b₀ : F) (δ : ℝ) (z : F) (d : ℝ) : ℝ :=
  ‖z‖ * |d| * (if 0 < |inner ℝ b₀ z| ∧ |inner ℝ b₀ z| ≤ δ * ‖z‖ then 1 else 0)

theorem intervalRegMisclassWeight_nonneg (b₀ : F) (δ : ℝ) (z : F) (d : ℝ) :
    0 ≤ intervalRegMisclassWeight b₀ δ z d := by
  unfold intervalRegMisclassWeight; split_ifs <;> positivity

/-- **The estimation error of the kink part of (28)**: on the event `r‖b̂ − b₀‖ ≤ M`, with
`0 ≤ M < κ`, the sample part of (28) differs from the sample average of the integrand of (15)
at the true `b₀` by at most `2‖h_b‖ n⁻¹ ∑ ‖Z_i‖ |Y_{u,i} − Y_{l,i}| 1{0 < |b₀'Z_i| ≤ δ‖Z_i‖}`
with `δ = (κ + M)/r`. -/
theorem abs_intervalRegDerivEst_sub_avg_le (Z : ℕ → F) (Yl Yu : ℕ → ℝ) {B : Set F} (n : ℕ)
    {κ r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hMκ : M < κ) {b b₀ : F} (hb : r * ‖b - b₀‖ ≤ M)
    (h : F × LInf B) :
    |(intervalRegDerivEst Z Yl Yu B n κ r b h - linfEval ℝ B b h.2) -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intervalRegDerivIntegrand Z Yl Yu b₀ h.1 i| ≤
      2 * ‖h.1‖ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        intervalRegMisclassWeight b₀ ((κ + M) / r) (Z i) (Yu i - Yl i)) := by
  unfold intervalRegDerivEst
  rw [add_sub_cancel_left]
  refine (abs_avg_sub_avg_le n _ _).trans ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 n.cast_nonneg)
  have hbZ : inner ℝ b (Z i) = inner ℝ b₀ (Z i) + inner ℝ (b - b₀) (Z i) := by
    rw [inner_sub_left]; ring
  have he : |r * inner ℝ (b - b₀) (Z i)| ≤ M * ‖Z i‖ := by
    rw [abs_mul, abs_of_pos hr]
    calc r * |inner ℝ (b - b₀) (Z i)| ≤ r * (‖b - b₀‖ * ‖Z i‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hr.le
      _ = (r * ‖b - b₀‖) * ‖Z i‖ := by ring
      _ ≤ M * ‖Z i‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hs0 : ‖Z i‖ = 0 → inner ℝ b₀ (Z i) = 0 ∧ inner ℝ h.1 (Z i) = 0 := fun h0 => by
    rw [norm_eq_zero.1 h0]; simp
  have key := abs_pretestDeriv_sub_maxZeroDeriv_le (x := inner ℝ h.1 (Z i)) hr hM hMκ
    (norm_nonneg _) he hs0
  rw [← hbZ] at key
  unfold intervalRegDerivIntegrand intervalRegMisclassWeight
  have hdiff : inner ℝ h.1 (Z i) * Yl i + pretestDeriv κ (r * inner ℝ b (Z i) / ‖Z i‖)
      (inner ℝ h.1 (Z i)) * (Yu i - Yl i) - (inner ℝ h.1 (Z i) * Yl i +
        maxZeroDeriv (inner ℝ b₀ (Z i)) (inner ℝ h.1 (Z i)) * (Yu i - Yl i)) =
      (pretestDeriv κ (r * inner ℝ b (Z i) / ‖Z i‖) (inner ℝ h.1 (Z i)) -
        maxZeroDeriv (inner ℝ b₀ (Z i)) (inner ℝ h.1 (Z i))) * (Yu i - Yl i) := by ring
  rw [hdiff, abs_mul]
  have hx := abs_real_inner_le_norm h.1 (Z i)
  set ind := (if 0 < |inner ℝ b₀ (Z i)| ∧ |inner ℝ b₀ (Z i)| ≤ (κ + M) / r * ‖Z i‖
    then (1 : ℝ) else 0)
  have hind : 0 ≤ ind := by simp only [ind]; split_ifs <;> norm_num
  calc _ ≤ 2 * |inner ℝ h.1 (Z i)| * ind * |Yu i - Yl i| :=
        mul_le_mul_of_nonneg_right key (abs_nonneg _)
    _ ≤ 2 * (‖h.1‖ * ‖Z i‖) * ind * |Yu i - Yl i| := by gcongr
    _ = _ := by ring

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
/-- Evaluation at a point is bounded by the sup norm: `|h(b)| ≤ ‖h‖_∞`. -/
theorem abs_linfEval_le {B : Set F} (b : F) (f : LInf B) : |linfEval ℝ B b f| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  exact ((linfEval ℝ B b).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_linfEval_le B b))

omit [InnerProductSpace ℝ F] in
/-- A compact set `K ⊆ F × ℓ^∞(B)` whose `ℓ^∞` components are all continuous at `b₀` (within
`B`) is equicontinuous at `b₀`. -/
theorem eventually_forall_abs_linfEval_sub_lt {B : Set F} {b₀ : F} {K : Set (F × LInf B)}
    (hK : IsCompact K) (hKc : ∀ k ∈ K, ContinuousWithinAt (fun b => linfEval ℝ B b k.2) B b₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[B] b₀, ∀ k ∈ K, |linfEval ℝ B b k.2 - linfEval ℝ B b₀ k.2| < ε := by
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK (by positivity : 0 < ε / 3)
  have hev : ∀ᶠ b in 𝓝[B] b₀, ∀ x ∈ t,
      |linfEval ℝ B b x.2 - linfEval ℝ B b₀ x.2| < ε / 3 := by
    refine (eventually_all_finite htf).2 fun x hx => ?_
    filter_upwards [(hKc x (htK hx)).tendsto (Metric.ball_mem_nhds _ (by positivity :
      0 < ε / 3))] with b hb
    rw [Set.mem_preimage, mem_ball, Real.dist_eq] at hb
    exact hb
  filter_upwards [hev] with b hb k hk
  obtain ⟨x, hxt, hkx⟩ := mem_iUnion₂.1 (hcov hk)
  have hd : ‖k.2 - x.2‖ < ε / 3 := by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) (mem_ball.1 hkx)
  have h1 : |linfEval ℝ B b k.2 - linfEval ℝ B b x.2| < ε / 3 := by
    rw [← map_sub]; exact (abs_linfEval_le b _).trans_lt hd
  have h2 : |linfEval ℝ B b₀ x.2 - linfEval ℝ B b₀ k.2| < ε / 3 := by
    rw [← map_sub]; exact (abs_linfEval_le b₀ _).trans_lt (by rwa [norm_sub_rev])
  have h3 := hb x hxt
  rw [abs_lt] at h1 h2 h3 ⊢
  constructor <;> linarith

/-- `κ_n → ∞`, `r_n > 0` eventually and `κ_n/r_n → 0` force `r_n → ∞`. -/
theorem tendsto_atTop_of_tendsto_div {r κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hκr : Tendsto (fun n => κ n / r n) atTop (𝓝 0)) :
    Tendsto r atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ hκ
  filter_upwards [hr, (tendsto_order.1 hκr).2 1 one_pos] with n hrn h1
  exact ((div_lt_one hrn).1 h1).le

section Measurability

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {Ω : Type*}
  [MeasurableSpace Ω] {Z : Ω → F} {Yl Yu : Ω → ℝ}

/-- Measurability of the misclassification weight at a measurable sample point. -/
theorem measurable_intervalRegMisclassWeight (hZ : Measurable Z) (hYl : Measurable Yl)
    (hYu : Measurable Yu) (b₀ : F) (δ : ℝ) :
    Measurable fun ω => intervalRegMisclassWeight b₀ δ (Z ω) (Yu ω - Yl ω) := by
  unfold intervalRegMisclassWeight
  have hc : Measurable fun ω => |inner ℝ b₀ (Z ω)| :=
    continuous_abs.measurable.comp hZ.const_inner
  exact (hZ.norm.mul (continuous_abs.measurable.comp (hYu.sub hYl))).mul
    (Measurable.ite ((measurableSet_lt (measurable_const (a := 0)) hc).inter
      (measurableSet_le hc (hZ.norm.const_mul δ))) measurable_const measurable_const)

/-- Measurability of the integrand of (15). -/
theorem measurable_intervalRegDerivIntegrand (hZ : Measurable Z) (hYl : Measurable Yl)
    (hYu : Measurable Yu) (b₀ h : F) : Measurable (intervalRegDerivIntegrand Z Yl Yu b₀ h) := by
  unfold intervalRegDerivIntegrand
  exact (hZ.const_inner.mul hYl).add ((measurable_maxZeroDeriv.comp
    (hZ.const_inner.prodMk hZ.const_inner)).mul (hYu.sub hYl))

omit [InnerProductSpace ℝ F] [SecondCountableTopology F] in
/-- Measurability of the envelope `‖Z‖(|Y_l| + |Y_u − Y_l|)`. -/
theorem measurable_intervalRegEnvelope (hZ : Measurable Z) (hYl : Measurable Yl)
    (hYu : Measurable Yu) : Measurable (intervalRegEnvelope Z Yl Yu) := by
  unfold intervalRegEnvelope
  exact hZ.norm.mul ((continuous_abs.measurable.comp hYl).add
    (continuous_abs.measurable.comp (hYu.sub hYl)))

/-- The expected misclassification weight vanishes as the band shrinks: if `δ_n → 0` and
`E[‖Z‖(|Y_l| + |Y_u − Y_l|)] < ∞`, then `E[‖Z‖ |Y_u − Y_l| 1{0 < |b₀'Z| ≤ δ_n‖Z‖}] → 0`
(dominated convergence). -/
theorem tendsto_integral_intervalRegMisclassWeight {P : Measure Ω} (hZ : Measurable Z)
    (hYl : Measurable Yl) (hYu : Measurable Yu) (hw : Integrable (intervalRegEnvelope Z Yl Yu) P)
    (b₀ : F) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, intervalRegMisclassWeight b₀ (δ n) (Z ω) (Yu ω - Yl ω) ∂P) atTop
      (𝓝 0) := by
  rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P by simp]
  refine tendsto_integral_of_dominated_convergence (intervalRegEnvelope Z Yl Yu)
    (fun n => (measurable_intervalRegMisclassWeight hZ hYl hYu b₀ (δ n)).aestronglyMeasurable)
    hw (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (intervalRegMisclassWeight_nonneg _ _ _ _)]
    unfold intervalRegMisclassWeight intervalRegEnvelope
    have h0 : 0 ≤ ‖Z ω‖ * |Yu ω - Yl ω| := by positivity
    have h1 : 0 ≤ ‖Z ω‖ * |Yl ω| := by positivity
    split_ifs <;> nlinarith
  · by_cases hc : inner ℝ b₀ (Z ω) = 0
    · refine tendsto_const_nhds.congr fun n => ?_
      simp [intervalRegMisclassWeight, hc]
    · have hpos : 0 < |inner ℝ b₀ (Z ω)| := abs_pos.2 hc
      have hlim : Tendsto (fun n => δ n * ‖Z ω‖) atTop (𝓝 0) := by
        simpa using hδ.mul_const ‖Z ω‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.1 hlim).2 _ hpos] with n hn
      have : ¬ (0 < |inner ℝ b₀ (Z ω)| ∧ |inner ℝ b₀ (Z ω)| ≤ δ n * ‖Z ω‖) :=
        fun h => absurd h.2 (not_le.2 hn)
      unfold intervalRegMisclassWeight
      rw [ite_eq_right_of_eq_false _ _ (eq_false this), mul_zero]

end Measurability

/-- **Example 2.2 (cont.), the derivative estimator (28) satisfies Assumption 4** (Fang and
Santos (2019), p. 392; Supplementary Appendix, Lemma S.4.4, p. 30, proof pp. 32–34; Assumption 4,
display (23), p. 389).

Setting: an i.i.d. sample `X_i` on `(Ω, P)` with values in a measurable space `𝒳`, and
measurable `Z = z(X)`, `Y_l = y_l(X)`, `Y_u = y_u(X)`, `Z ∈ F` (the paper's `ℝ^{d_z}`); `b₀` in
the interior of `B ⊆ F`; an estimator `b̂_n` with `r_n(b̂_n − b₀) = O_P(1)` (in outer
probability); thresholds `κ_n → ∞` with `κ_n/r_n → 0`. Then the estimator (28),
`φ̂'_n = intervalRegDerivEst` with `T_i = r_n b̂_n'Z_i/‖Z_i‖`, satisfies `DerivEstConsistent` for
the derivative (15) (`intervalRegFullDeriv`) tangentially to `F × {h_ψ continuous at b₀}`, which
contains the paper's `ℝ^{d_z} × C(B)`.

Generality, compared with Lemma S.4.4 (which assumes Assumption S.2; its statement prints S.3,
a typo, and the proof uses S.2 (i), (iii): an i.i.d. sample with
`E[(Y_u² + Y_l²)(1 + ‖Z‖²)] ∨ E‖Z‖⁴ < ∞`, `E[ZZ']` invertible, `B` compact, `b₀ = (E[ZZ'])⁻¹p`
interior, `r_n = √n` and `b̂_n = (∑ Z_iZ_i'/n)⁻¹p`):
* the sample need only be pairwise independent and identically distributed (Etemadi's strong
  law), and the only moment condition is `E[‖Z‖(|Y_l| + |Y_u − Y_l|)] < ∞`;
* `b̂_n` is any estimator with `r_n(b̂_n − b₀) = O_P(1)`, at any rate `r_n > 0` with
  `κ_n/r_n → 0` (the paper: `r_n = √n`); `E[ZZ']` and the form `b₀ = (E[ZZ'])⁻¹p` play no role;
* `B` need not be compact or bounded, and `Y_l ≤ Y_u` is not used. -/
theorem derivEstConsistent_intervalRegDerivEst {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {zf : 𝒳 → F} {ylf yuf : 𝒳 → ℝ} (hzf : Measurable zf)
    (hylf : Measurable ylf) (hyuf : Measurable yuf) {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hw : Integrable (fun ω => intervalRegEnvelope zf ylf yuf (X 0 ω)) P)
    {B : Set F} {b₀ : F} (hb₀ : b₀ ∈ interior B) {r κ : ℕ → ℝ} {bh : ℕ → Ω → F}
    (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | M < r n * ‖bh n ω - b₀‖} ≤ ENNReal.ofReal η)
    (hκ : Tendsto κ atTop atTop) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hκr : Tendsto (fun n => κ n / r n) atTop (𝓝 0)) :
    DerivEstConsistent (fun _ : ℕ => P)
      (fun n ω h => intervalRegDerivEst (fun i => zf (X i ω)) (fun i => ylf (X i ω))
        (fun i => yuf (X i ω)) B n (κ n) (r n) (bh n ω) h)
      (intervalRegFullDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
        (fun ω => yuf (X 0 ω)) B b₀)
      ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
        Set (F × LInf B)) := by
  intro K hK hKD ε hε η hη
  have hrinf := tendsto_atTop_of_tendsto_div hκ hr hκr
  have hZ0 : Measurable fun ω => zf (X 0 ω) := hzf.comp (hX 0)
  have hYl0 : Measurable fun ω => ylf (X 0 ω) := hylf.comp (hX 0)
  have hYu0 : Measurable fun ω => yuf (X 0 ω) := hyuf.comp (hX 0)
  -- a bound on the directions
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  set R := max R0 0 + 1 with hRdef
  have hR : 0 < R := by positivity
  -- equicontinuity of the `ℓ^∞` components at `b₀`
  have hKc : ∀ k ∈ K, ContinuousWithinAt (fun b => linfEval ℝ B b k.2) B b₀ := fun k hk =>
    (Submodule.mem_prod.1 (hKD hk)).2
  have hev := eventually_forall_abs_linfEval_sub_lt hK hKc (by positivity : 0 < ε / 4)
  rw [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hb₀)] at hev
  obtain ⟨ρ, hρ, hρK⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min 1 (ε / 8) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ8 : δ ≤ ε / 8 := min_le_right _ _
  refine ⟨δ, hδ0, ?_⟩
  -- (1) `b̂_n` is close to `b₀`
  obtain ⟨M1, hM1⟩ := hO (η / 4) (by positivity)
  have E1 : ∀ᶠ n in atTop, P {ω | ρ ≤ ‖bh n ω - b₀‖} ≤ ENNReal.ofReal (η / 4) := by
    filter_upwards [hM1, hrinf.eventually_gt_atTop (max (M1 / ρ) 0)] with n hn hrn
    refine le_trans (measure_mono ?_) hn
    intro ω hω
    change ρ ≤ _ at hω
    show M1 < r n * ‖bh n ω - b₀‖
    have h1 : M1 / ρ < r n := (le_max_left _ _).trans_lt hrn
    have h0 : 0 < r n := (le_max_right _ _).trans_lt hrn
    rw [div_lt_iff₀ hρ] at h1
    nlinarith
  -- (2) `r_n(b̂_n − b₀) = O_P(1)`
  obtain ⟨M0, hM0⟩ := hO (η / 4) (by positivity)
  set M := max M0 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have E2 : ∀ᶠ n in atTop, P {ω | M < r n * ‖bh n ω - b₀‖} ≤ ENNReal.ofReal (η / 4) :=
    hM0.mono fun n hn =>
      le_trans (measure_mono (by
        intro ω h
        simp only [Set.mem_ofPred_eq] at h ⊢
        exact (le_max_left M0 0).trans_lt h)) hn
  -- (3) the misclassification weights are small
  set t := ε / (8 * R) with htdef
  have ht : 0 < t := by positivity
  have hδn : Tendsto (fun n => (κ n + M) / r n) atTop (𝓝 0) := by
    have := hκr.add ((tendsto_const_nhds (x := M)).div_atTop hrinf)
    rw [add_zero] at this
    exact this.congr fun n => (add_div _ _ _).symm
  have hEw := tendsto_integral_intervalRegMisclassWeight hZ0 hYl0 hYu0 hw b₀ hδn
  have E3 : ∀ᶠ n : ℕ in atTop, P {ω | t < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      intervalRegMisclassWeight b₀ ((κ n + M) / r n) (zf (X i ω)) (yuf (X i ω) - ylf (X i ω))} ≤
        ENNReal.ofReal (η / 4) := by
    have hlim := hEw.div_const t
    rw [zero_div] at hlim
    filter_upwards [(tendsto_order.1 hlim).2 (η / 4) (by positivity)] with n hn
    have hwm : Measurable fun x =>
        intervalRegMisclassWeight b₀ ((κ n + M) / r n) (zf x) (yuf x - ylf x) :=
      measurable_intervalRegMisclassWeight hzf hylf hyuf b₀ _
    refine (measure_lt_avg_le hid hwm (fun x => intervalRegMisclassWeight_nonneg _ _ _ _)
      (Integrable.mono' hw (hwm.comp (hX 0)).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)) n ht).trans (ENNReal.ofReal_le_ofReal hn.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalRegMisclassWeight_nonneg _ _ _ _)]
    simp only [intervalRegMisclassWeight, intervalRegEnvelope]
    have h0 : 0 ≤ ‖zf (X 0 ω)‖ * |yuf (X 0 ω) - ylf (X 0 ω)| := by positivity
    have h1 : 0 ≤ ‖zf (X 0 ω)‖ * |ylf (X 0 ω)| := by positivity
    split_ifs <;> nlinarith
  -- (4) uniform law of large numbers for the integrand of (15)
  have E4 := eventually_measure_exists_lt_abs_avg_sub_le hX hind hid
    (g := fun v x => intervalRegDerivIntegrand zf ylf yuf b₀ v x)
    (fun v => measurable_intervalRegDerivIntegrand hzf hylf hyuf b₀ v)
    (fun v => integrable_intervalRegDerivIntegrand hZ0.aestronglyMeasurable
      hYl0.aestronglyMeasurable hYu0.aestronglyMeasurable hw b₀ v)
    (measurable_intervalRegEnvelope hzf hylf hyuf) (fun x => intervalRegEnvelope_nonneg x) hw
    (fun v u x => ?lip) R (by positivity : 0 < ε / 4) (by positivity : 0 < η / 4)
  case lip =>
    unfold intervalRegDerivIntegrand intervalRegEnvelope
    have hd := abs_maxZeroDeriv_sub_le (inner ℝ b₀ (zf x)) (inner ℝ v (zf x))
      (inner ℝ u (zf x))
    have hvu : |inner ℝ v (zf x) - inner ℝ u (zf x)| ≤ ‖v - u‖ * ‖zf x‖ := by
      rw [← inner_sub_left]; exact abs_real_inner_le_norm _ _
    have e1 : inner ℝ v (zf x) * ylf x + maxZeroDeriv (inner ℝ b₀ (zf x)) (inner ℝ v (zf x)) *
        (yuf x - ylf x) - (inner ℝ u (zf x) * ylf x +
          maxZeroDeriv (inner ℝ b₀ (zf x)) (inner ℝ u (zf x)) * (yuf x - ylf x)) =
        (inner ℝ v (zf x) - inner ℝ u (zf x)) * ylf x +
          (maxZeroDeriv (inner ℝ b₀ (zf x)) (inner ℝ v (zf x)) -
            maxZeroDeriv (inner ℝ b₀ (zf x)) (inner ℝ u (zf x))) * (yuf x - ylf x) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h0 : 0 ≤ |ylf x| := abs_nonneg _
    have h0' : 0 ≤ |yuf x - ylf x| := abs_nonneg _
    calc _ ≤ (‖v - u‖ * ‖zf x‖) * |ylf x| + (‖v - u‖ * ‖zf x‖) * |yuf x - ylf x| :=
          add_le_add (mul_le_mul_of_nonneg_right hvu h0)
            (mul_le_mul_of_nonneg_right (hd.trans hvu) h0')
      _ = _ := by ring
  filter_upwards [E1, E2, E3, E4, hκ.eventually_gt_atTop M, hr] with n h1 h2 h3 h4 hκn hrn
  calc P {ω | ∃ h ∈ thickening δ K, ε < dist (intervalRegDerivEst (fun i => zf (X i ω))
        (fun i => ylf (X i ω)) (fun i => yuf (X i ω)) B n (κ n) (r n) (bh n ω) h)
        (intervalRegFullDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
          (fun ω => yuf (X 0 ω)) B b₀ h)}
      ≤ P ({ω | ρ ≤ ‖bh n ω - b₀‖} ∪ {ω | M < r n * ‖bh n ω - b₀‖} ∪
          {ω | t < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intervalRegMisclassWeight b₀
            ((κ n + M) / r n) (zf (X i ω)) (yuf (X i ω) - ylf (X i ω))} ∪
          {ω | ∃ v ∈ closedBall (0 : F) R, ε / 4 < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            intervalRegDerivIntegrand zf ylf yuf b₀ v (X i ω) -
              ∫ ω, intervalRegDerivIntegrand zf ylf yuf b₀ v (X 0 ω) ∂P|}) := by
        refine measure_mono fun ω ⟨h, hh, hlt⟩ => ?_
        by_contra hnot
        simp only [Set.mem_union, mem_ofPred_eq, not_or, not_le, not_lt, not_exists, not_and]
          at hnot
        obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hnot
        obtain ⟨k, hk, hhk⟩ := mem_thickening_iff.1 hh
        have hhk' : ‖h - k‖ < δ := by rw [← dist_eq_norm]; exact hhk
        have hh1 : ‖h.1‖ ≤ R := by
          have := norm_sub_norm_le h k
          have := norm_fst_le h
          have := hR0 k hk
          have : R0 ≤ max R0 0 := le_max_left _ _
          linarith
        have hh2 : ‖h.2 - k.2‖ < δ :=
          lt_of_le_of_lt (by rw [← Prod.snd_sub]; exact norm_snd_le _) hhk'
        -- the `h_ψ` part
        have hT1 : |linfEval ℝ B (bh n ω) h.2 - linfEval ℝ B b₀ h.2| ≤ ε / 2 := by
          have hk2 := hρK (by rw [dist_eq_norm]; exact n1) k hk
          have a1 : |linfEval ℝ B (bh n ω) h.2 - linfEval ℝ B (bh n ω) k.2| < δ := by
            rw [← map_sub]; exact (abs_linfEval_le _ _).trans_lt hh2
          have a2 : |linfEval ℝ B b₀ k.2 - linfEval ℝ B b₀ h.2| < δ := by
            rw [← map_sub]; exact (abs_linfEval_le _ _).trans_lt (by rwa [norm_sub_rev])
          rw [abs_lt] at a1 a2 hk2
          rw [abs_le]; constructor <;> linarith
        -- the pre-test part
        have hT2 := abs_intervalRegDerivEst_sub_avg_le (fun i => zf (X i ω))
          (fun i => ylf (X i ω)) (fun i => yuf (X i ω)) (B := B) n hrn hM hκn n2 h
        have hT2' : |(intervalRegDerivEst (fun i => zf (X i ω)) (fun i => ylf (X i ω))
            (fun i => yuf (X i ω)) B n (κ n) (r n) (bh n ω) h - linfEval ℝ B (bh n ω) h.2) -
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              intervalRegDerivIntegrand zf ylf yuf b₀ h.1 (X i ω)| ≤ ε / 4 := by
          refine hT2.trans ?_
          have hw0 : 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intervalRegMisclassWeight b₀
              ((κ n + M) / r n) (zf (X i ω)) (yuf (X i ω) - ylf (X i ω)) :=
            mul_nonneg (inv_nonneg.2 n.cast_nonneg)
              (sum_nonneg fun i _ => intervalRegMisclassWeight_nonneg _ _ _ _)
          calc 2 * ‖h.1‖ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intervalRegMisclassWeight b₀
                ((κ n + M) / r n) (zf (X i ω)) (yuf (X i ω) - ylf (X i ω)))
              ≤ 2 * R * t := by gcongr
            _ = ε / 4 := by rw [htdef]; field_simp; ring
        -- the law of large numbers part
        have hT3 := n4 h.1 (mem_closedBall_zero_iff.2 hh1)
        have hfin : |intervalRegDerivEst (fun i => zf (X i ω)) (fun i => ylf (X i ω))
            (fun i => yuf (X i ω)) B n (κ n) (r n) (bh n ω) h -
            intervalRegFullDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
              (fun ω => yuf (X 0 ω)) B b₀ h| ≤ ε := by
          have e : intervalRegFullDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
              (fun ω => yuf (X 0 ω)) B b₀ h = linfEval ℝ B b₀ h.2 +
                ∫ ω, intervalRegDerivIntegrand zf ylf yuf b₀ h.1 (X 0 ω) ∂P := rfl
          rw [e]
          rw [abs_le] at hT1 hT2' hT3 ⊢
          constructor <;> linarith
        rw [Real.dist_eq] at hlt
        linarith
    _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) +
          ENNReal.ofReal (η / 4) :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) h3)) h4)
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf


/-- **Example 2.2 (cont.), the bootstrap with the estimator (28)** (Fang and Santos (2019),
p. 392: the conditional law of `φ̂'_n((𝔾*_{b,n}, 𝔾*_{ψ,n}))` given the data is consistent for
the law of `φ'_{θ₀}(𝔾₀)`). Under the hypotheses of `derivEstConsistent_intervalRegDerivEst`, if
the law `L` of `𝔾₀` is concentrated on compacts inside `F × {h_ψ continuous at b₀}` and the
bootstrap process `𝔾*_n(ω, ·)` (on weights `W_n` with law `ξ_n`) is consistent for `L` in outer
probability (Assumption 3 (ii)), then the conditional law of `φ̂'_n(𝔾*_n)` is consistent for the
law of `φ'(𝔾₀)` (`φ'` the derivative (15)), in bounded-Lipschitz distance and outer
probability (Theorem 3.2, `tendsto_measure_dBL_derivBootstrap_weights`). The consistency of
the nonparametric bootstrap for `(√n(b̂_n − b₀), √n(ψ̂_n − ψ₀))` in `ℝ^{d_z} × ℓ^∞(B)` (part of
the paper's Lemma S.4.4) is the hypothesis `hboot`. No non-vacuity example is given: one
would need a bootstrap law `ξ_n` and draws `𝔾*_n` satisfying `hboot`, i.e. a bootstrap central
limit theorem in `ℝ^{d_z} × ℓ^∞(B)`; the derivative-estimator hypotheses are witnessed by
`derivEstConsistent_intervalRegDerivEst_example`. -/
theorem tendsto_measure_dBL_intervalRegDerivEst_bootstrap {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {zf : 𝒳 → F} {ylf yuf : 𝒳 → ℝ} (hzf : Measurable zf)
    (hylf : Measurable ylf) (hyuf : Measurable yuf) {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hw : Integrable (fun ω => intervalRegEnvelope zf ylf yuf (X 0 ω)) P)
    {B : Set F} [MeasurableSpace (F × LInf B)] [BorelSpace (F × LInf B)] {b₀ : F}
    (hb₀ : b₀ ∈ interior B) {r κ : ℕ → ℝ} {bh : ℕ → Ω → F}
    (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | M < r n * ‖bh n ω - b₀‖} ≤ ENNReal.ofReal η)
    (hκ : Tendsto κ atTop atTop) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hκr : Tendsto (fun n => κ n / r n) atTop (𝓝 0))
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω → W n → F × LInf B}
    {L : Measure (F × LInf B)} [IsProbabilityMeasure L]
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => intervalRegDerivEst (fun i => zf (X i ω))
      (fun i => ylf (X i ω)) (fun i => yuf (X i ω)) B n (κ n) (r n) (bh n ω) (Gs n ω w)) (ξ n))
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧
      K ⊆ ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
        Set (F × LInf B)) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε < dBL ((ξ n).map fun w =>
      intervalRegDerivEst (fun i => zf (X i ω)) (fun i => ylf (X i ω)) (fun i => yuf (X i ω))
        B n (κ n) (r n) (bh n ω) (Gs n ω w))
      (L.map (intervalRegFullDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
        (fun ω => yuf (X 0 ω)) B b₀))}) atTop (𝓝 0) :=
  tendsto_measure_dBL_derivBootstrap_weights (μ := fun _ : ℕ => P)
    (continuous_intervalRegFullDeriv (hzf.comp (hX 0)).aestronglyMeasurable
      (hylf.comp (hX 0)).aestronglyMeasurable (hyuf.comp (hX 0)).aestronglyMeasurable hw B b₀)
    hGm hφm hcpt hboot
    (derivEstConsistent_intervalRegDerivEst hzf hylf hyuf hX hind hid hw hb₀ hO hκ hr hκr)

end Estimator

/-- **Non-vacuity of `derivEstConsistent_intervalRegDerivEst`** at a kink: `F = ℝ`, the
one-point design `Z = 1`, `Y_l = 0`, `Y_u = 1` (a constant, hence i.i.d., sample), `b₀ = 0`
(so `P(b₀'Z = 0) = 1` and the derivative (15), `h ↦ h_ψ(0) + max{h_b, 0}`, is not linear),
`B = [−1, 1]`, a random estimator `b̂_n = x/(n + 1)²` with `x ∼ N(0, 1)`, `r_n = (n + 1)²` and
`κ_n = n + 1`. Every hypothesis is discharged; `r_n(b̂_n − b₀) = x` is tight but not
degenerate, so the pre-test statistic `T = x` is random and the pre-test misclassifies with
probability `P(|x| > n + 1) > 0` for every `n`. -/
theorem derivEstConsistent_intervalRegDerivEst_example :
    DerivEstConsistent (fun _ : ℕ => gaussianReal 0 1)
      (fun n x h => intervalRegDerivEst (fun _ => (1 : ℝ)) (fun _ => 0) (fun _ => 1)
        (Icc (-1 : ℝ) 1) n ((n : ℝ) + 1) (((n : ℝ) + 1) ^ 2) (x / ((n : ℝ) + 1) ^ 2) h)
      (intervalRegFullDeriv (gaussianReal 0 1) (fun _ : ℝ => (1 : ℝ)) (fun _ => 0)
        (fun _ => 1) (Icc (-1 : ℝ) 1) 0)
      ((⊤ : Submodule ℝ ℝ).prod (evalContSubmodule (linfEval ℝ (Icc (-1 : ℝ) 1))
        (Icc (-1 : ℝ) 1) 0) : Set (ℝ × LInf (Icc (-1 : ℝ) 1))) := by
  have h := derivEstConsistent_intervalRegDerivEst (P := gaussianReal 0 1)
    (zf := fun _ : Unit => (1 : ℝ)) (ylf := fun _ => 0) (yuf := fun _ => 1)
    (X := fun _ (_ : ℝ) => ()) measurable_const measurable_const measurable_const
    (fun _ => measurable_const) (fun _ _ _ => indepFun_const_left () _)
    (fun _ => IdentDistrib.refl aemeasurable_const) (integrable_const _)
    (B := Icc (-1 : ℝ) 1) (b₀ := 0) (by rw [interior_Icc]; constructor <;> norm_num)
    (r := fun n : ℕ => ((n : ℝ) + 1) ^ 2) (κ := fun n : ℕ => (n : ℝ) + 1)
    (bh := fun n x => x / ((n : ℝ) + 1) ^ 2) (fun η hη => ?_)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun n => by positivity) ?_
  · exact h
  · obtain ⟨K, hK, hLK⟩ := exists_isCompact_measure_compl_le_ofReal (gaussianReal 0 1) η hη
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    refine ⟨M, Eventually.of_forall fun n => (measure_mono fun x hx => ?_).trans hLK⟩
    intro hxK
    have hx : M < ((n : ℝ) + 1) ^ 2 * ‖x / ((n : ℝ) + 1) ^ 2 - 0‖ := hx
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    rw [sub_zero, norm_div, Real.norm_of_nonneg hpos.le, mul_div_cancel₀ _ hpos.ne'] at hx
    exact absurd (hM x hxK) (not_le.2 hx)
  · refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => ?_
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

end EmpiricalProcess
