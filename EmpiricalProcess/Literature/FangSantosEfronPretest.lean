/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosDonskerBootstrap
import EmpiricalProcess.Literature.FangSantosPretest

/-!
# Fang and Santos (2019): Theorem 3.3 with the Efron bootstrap and the pre-test estimator

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Theorem 3.3 (pp. 394–395, display (32)), Corollary 3.2 (p. 396), for
Example 2.1 (`φ(θ) = max{θ, 0}`, p. 381) with the pre-test estimator (26) of the directional
derivative (p. 391) and the nonparametric (Efron) bootstrap.

## Setting

The data are an i.i.d. sample `y = (y₁, …, yₙ)` from the normal location path
`Pₜ = N(t, 1)` (`gaussShift`), differentiable in quadratic mean at `0` with score `g(x) = x`
(display (29)); the local laws are `N(λ/√n, 1)ⁿ` and the null law is `N(0, 1)ⁿ`. The parameter
is `θ(Pₜ) = t`, the estimator the sample mean `ȳ` (`finMean`), `r_n = √n`, and
`φ(θ) = max{θ, 0}` at `θ₀ = 0`, where `φ'(h) = max{h, 0}` is not linear. The test rejects when
`√n max{ȳ, 0}` exceeds the critical value `ĉ_{1−α}` of p. 394, the conditional `1 − α`
quantile (`genInv`) given the data of `φ̂'_n(√n(ȳ* − ȳ))`, where

* `ȳ* = ȳ ∘ I` is the mean of a resample drawn with replacement (resampling indices
  `I : Fin n → Fin n`, uniform: the Efron bootstrap), and
* `φ̂'_n(h) = pretestDeriv κ_n (√n ȳ) h` is the pre-test estimator (26) with threshold `κ_n`
  and the known scale `σ = 1` of the model.

Every ingredient of this test is computed from the data: neither the bootstrap law nor the
derivative estimator is an oracle.

## Main results

* `tendsto_measure_dBL_efron_finMean` — **Assumption 3 (ii)** (p. 387) for the Efron bootstrap
  of the sample mean, for any law `P` on `ℝ` with a finite second moment: the conditional law of
  `√n(ȳ* − ȳ)` given the data tends to `N(0, Var_P)` in bounded Lipschitz distance, in outer
  `Pⁿ`-probability. It is derived from the bootstrap Donsker theorem for the class `{id}`
  (`tendsto_measure_dBL_efron_of_lipschitzWith`) and the central limit theorem.
* `derivEstConsistent_pretest_finMean` — **Assumption 4** (p. 389) for (26) under `N(0, 1)ⁿ`,
  for any `κ_n → ∞` with `κ_n/√n → 0`.
* `rejection_local_max_zero_efron_pretest` — **Theorem 3.3** for this test, with every
  hypothesis discharged: `P(max{Z + λ, 0} > cα) ≤ liminf` and `limsup ≤ P(max{Z + λ, 0} ≥ cα)`
  for the rejection probability under `N(λ/√n, 1)ⁿ`, `Z ∼ N(0, 1)`, where `cα > 0` is the
  `1 − α` quantile of `max{Z, 0}` (so `α < 1/2`).
* `tendsto_rejection_local_max_zero_efron_pretest` — Theorem 3.3 (i): the limit exists and
  equals `P(max{Z + λ, 0} > cα)`.
* `tendsto_rejection_max_zero_efron_pretest` — Theorem 3.3 (ii): under `N(0, 1)ⁿ` the rejection
  probability tends to `α`.
* `limsup_rejection_local_max_zero_efron_pretest` — Corollary 3.2: local size at most `α` along
  the null paths `λ ≤ 0`.
* Non-vacuity of the threshold conditions: `tendsto_sqrt_sqrt_atTop` and
  `tendsto_sqrt_sqrt_div_sqrt` (the threshold `κ_n = n^{1/4}`), used in
  `rejection_local_max_zero_efron_pretest_example`.

## Relation to the paper

* The paper's (26) studentizes by the sample standard deviation `σ̂_n`. In the normal location
  model the variance is known, and the scale `σ̂_n = 1` is used; the general pre-test with any
  consistent `σ̂_n` is `derivEstConsistent_pretest_of_weakConv`.
* Any deterministic `κ_n → ∞` with `κ_n/√n → 0` is allowed. The paper's suggested threshold
  `κ_n = Φ^{-1}(1 − α_n)`, `α_n ↓ 0` (p. 392), is in `Literature/FangSantosNormalThreshold.lean`
  (which needs also `log(1/α_n)/n → 0`).
* The quantile condition of Theorem 3.3 (cdf of `φ'(G₀)` continuous and increasing at its
  `1 − α` quantile) holds for `max{Z, 0}` at every `cα > 0`
  (`measureReal_map_max_zero_gaussianReal_Iic`); Theorem 3.3 (i) uses that `cα` is not an atom of
  `max{Z + λ, 0}`.

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

section EfronMean

/-- The evaluation `z ↦ z(id)` on `ℓ^∞` of the singleton class `{id}` of functions on `ℝ`. -/
noncomputable def idClassEval : LInf ({id} : Set (ℝ → ℝ)) →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : ({id} : Set (ℝ → ℝ)) => ℝ) ∞ ⟨id, mem_singleton _⟩

theorem idClassEval_apply (z : LInf ({id} : Set (ℝ → ℝ))) :
    idClassEval z = z ⟨id, mem_singleton _⟩ := rfl

/-- The Efron bootstrap of the sample mean is the bootstrap empirical process at `id`:
`√n(ȳ* − ȳ) = n^{-1/2} ∑ⱼ (y_{I j} − ȳ)`. -/
theorem sqrt_mul_finMean_comp_sub (n : ℕ) (y : Fin n → ℝ) (I : Fin n → Fin n) :
    Real.sqrt n * (finMean (y ∘ I) - finMean y) =
      (Real.sqrt n)⁻¹ * ∑ j, (y (I j) - (n : ℝ)⁻¹ * ∑ i, y i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [finMean]
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    have key : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [finMean, Function.comp]
    field_simp
    linear_combination (∑ i, y (I i) - ∑ i, y i) * key

/-- **Assumption 3 (ii) of Fang and Santos (2019) for the Efron bootstrap of the sample mean**
(p. 387): for any law `P` on `ℝ` with `E X² < ∞`, the conditional law of `√n(ȳ* − ȳ)` given the
data (resampling indices uniform on `Fin n → Fin n`) is consistent for `N(0, Var_P(X))` in
bounded Lipschitz distance and outer `Pⁿ`-probability. The bootstrap Donsker theorem for the
class `{id}` (van der Vaart and Wellner (2023), Theorem 3.7.1, p. 494, through
`tendsto_measure_dBL_efron_of_lipschitzWith`), with the Donsker limit identified by the central
limit theorem. -/
theorem tendsto_measure_dBL_efron_finMean (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < dBL ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
        Real.sqrt n * (finMean (y ∘ I) - finMean y)) (gaussianReal 0 (Var[id; P]).toNNReal)})
      atTop (𝓝 0) := by
  have hG : ∀ f ∈ ({id} : Set (ℝ → ℝ)), ∀ z, |f z| ≤ |z| := by
    intro f hf z
    rw [mem_singleton_iff.1 hf]
    exact le_rfl
  have hGi : Integrable (fun z : ℝ => |z|) P := (hP.integrable one_le_two).abs
  have hD : IsDonsker P ({id} : Set (ℝ → ℝ)) := isDonsker_singleton measurable_id hP
  have hB : IsPointwiseCentredBounded P ({id} : Set (ℝ → ℝ)) :=
    isPointwiseCentredBounded_of_envelope hGi hG
  have hpm : IsPointwiseMeasurable ({id} : Set (ℝ → ℝ)) :=
    isPointwiseMeasurable_of_countable (countable_singleton _)
      fun f hf => by rw [mem_singleton_iff.1 hf]; exact measurable_id
  have : Nonempty ({id} : Set (ℝ → ℝ)) := ⟨⟨id, mem_singleton _⟩⟩
  obtain ⟨ν, hν, -, hw⟩ := hD.exists_weakConv_pi hB
  have := hν
  have : IsProbabilityMeasure (ν.map idClassEval) :=
    (Measure.isProbabilityMeasure_map_iff idClassEval.continuous.aemeasurable).2 inferInstance
  have hlim : ν.map idClassEval = gaussianReal 0 (Var[id; P]).toNNReal :=
    (hw.map idClassEval.continuous).unique (weakConv_pi_empProc_gaussianReal measurable_id hP)
  have hzero : ∀ (n : ℕ) (y : Fin n → ℝ) (ε' : ℝ), 0 < ε' →
      {I : Fin n → Fin n | ε' < dist (Real.sqrt n * (finMean (y ∘ I) - finMean y))
        (idClassEval (bootProcLInf hG y I))} = ∅ := by
    intro n y ε' hε'
    refine eq_empty_of_forall_notMem fun I hI => ?_
    simp only [mem_ofPred_eq] at hI
    rw [idClassEval_apply, sqrt_mul_finMean_comp_sub] at hI
    exact absurd hI (by
      show ¬ ε' < dist ((Real.sqrt n)⁻¹ * ∑ j, (y (I j) - (n : ℝ)⁻¹ * ∑ i, y i))
        ((Real.sqrt n)⁻¹ * ∑ j, (id (y (I j)) - (n : ℝ)⁻¹ * ∑ i, id (y i)))
      simp only [id, dist_self, not_lt]
      exact hε'.le)
  intro ε hε
  have h := tendsto_measure_dBL_efron_of_lipschitzWith hD hpm hG hB hw idClassEval.lipschitzWith
    (Gs := fun n y I => Real.sqrt n * (finMean (y ∘ I) - finMean y)) (fun ε' hε' η hη => by
      refine tendsto_const_nhds.congr fun n => ?_
      symm
      refine Eq.trans (congrArg (fun s => (Measure.pi fun _ : Fin n => P) s) ?_)
        (measure_empty (μ := Measure.pi fun _ : Fin n => P))
      refine eq_empty_of_forall_notMem fun y hy => ?_
      simp only [mem_ofPred_eq, hzero n y ε' hε', measure_empty] at hy
      exact absurd hy (not_lt.2 bot_le)) ε hε
  rwa [hlim] at h

/-- `tendsto_measure_dBL_efron_finMean` under `N(0, 1)`: the limit is `N(0, 1)`. -/
theorem tendsto_measure_dBL_efron_finMean_gaussianReal :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => gaussianReal 0 1)
      {y | ε < dBL ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
        Real.sqrt n * (finMean (y ∘ I) - finMean y)) (gaussianReal 0 1)}) atTop (𝓝 0) := by
  have h := tendsto_measure_dBL_efron_finMean (gaussianReal 0 1)
    (memLp_id_gaussianReal' 2 (by simp))
  rw [variance_id_gaussianReal] at h
  simpa only [NNReal.coe_one, Real.toNNReal_one] using h

end EfronMean

section PretestMean

/-- **Assumption 4 of Fang and Santos (2019) for the pre-test estimator (26) of the derivative of
`max{·, 0}` at `0`** (pp. 389 and 391), in the normal location model under `N(0, 1)ⁿ`, with the
sample mean, `r_n = √n`, the known scale `1` and any threshold `κ_n → ∞` with `κ_n/√n → 0`:
`φ̂'_n(h) = pretestDeriv κ_n (√n ȳ) h` is consistent for `φ'(h) = max{h, 0}` on all of `ℝ`. -/
theorem derivEstConsistent_pretest_finMean {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop)
    (hκr : Tendsto (fun n => κ n / Real.sqrt n) atTop (𝓝 0)) :
    DerivEstConsistent (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y h => pretestDeriv (κ n) (Real.sqrt n * finMean y) h) (fun h => max h 0) univ := by
  have hconv : WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y => Real.sqrt n * (finMean y - 0)) atTop (gaussianReal 0 1) := by
    have h := weakConv_finMean_score.map continuous_fst
    rw [map_fst_gaussPair] at h
    exact h
  have hr : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h := derivEstConsistent_pretest_of_weakConv (θh := fun n (y : Fin n → ℝ) => finMean y)
    (σh := fun _ _ => 1) hconv one_pos (fun ε hε => by simp [hε.not_gt]) hκ hr hκr
  simpa only [div_one, maxZeroDeriv_zero] using h

end PretestMean

section Theorem33

/-- **Theorem 3.3 of Fang and Santos (2019) for Example 2.1 with the Efron bootstrap and the
pre-test estimator (26), every hypothesis discharged** (pp. 394–395, display (32)). In the
normal location model `N(λ/√n, 1)ⁿ` (the Lean `c` is `λ`), the test that rejects when
`√n max{ȳ, 0}` exceeds the conditional `1 − α` quantile of `pretestDeriv κ_n (√n ȳ)(√n(ȳ* − ȳ))`
under Efron resampling has `P(max{Z + λ, 0} > cα) ≤ liminf` and `limsup ≤ P(max{Z + λ, 0} ≥ cα)`
of its rejection probabilities, `Z ∼ N(0, 1)`, where `cα > 0` is the `1 − α` quantile of
`max{Z, 0}`. The threshold is any `κ_n → ∞` with `κ_n/√n → 0`. -/
theorem rejection_local_max_zero_efron_pretest {cα α : ℝ} (hc : 0 < cα)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) (c : ℝ) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) (hκr : Tendsto (fun n => κ n / Real.sqrt n) atTop (𝓝 0)) :
    ((gaussianReal 0 1).map fun h : ℝ => max (h + c) 0) (Ioi cα) ≤ liminf (fun n : ℕ =>
      (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          pretestDeriv (κ n) (Real.sqrt n * finMean y)
            (Real.sqrt n * (finMean (y ∘ I) - finMean y))).real (Iic x)) (1 - α) <
          Real.sqrt n * max (finMean y) 0}) atTop ∧
    limsup (fun n : ℕ =>
      (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          pretestDeriv (κ n) (Real.sqrt n * finMean y)
            (Real.sqrt n * (finMean (y ∘ I) - finMean y))).real (Iic x)) (1 - α) <
          Real.sqrt n * max (finMean y) 0}) atTop ≤
      ((gaussianReal 0 1).map fun h : ℝ => max (h + c) 0) (Ici cα) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have h := hφ.rejection_local_of_qmdPath (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) (by simp) measurable_id
    differentiableInQuadraticMeanPath_gaussShift gaussShift_zero c tendsto_sqrt_natCast_atTop
    (tendsto_sqrt_smul_div_sqrt c) (fun _ _ => trivial) (gaussPair 1) (integral_gaussPair 1)
    (mul_covariance_gaussPair_one c) weakConv_finMean_score
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (W := fun n => Fin n → Fin n) (ξ := fun n => unifLaw (id : (Fin n → Fin n) → _))
    (Gs := fun n y I => Real.sqrt n * (finMean (y ∘ I) - finMean y))
    (φh := fun n y h => pretestDeriv (κ n) (Real.sqrt n * finMean y) h)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (by rw [map_fst_gaussPair]; exact tendsto_measure_dBL_efron_finMean_gaussianReal)
    (derivEstConsistent_pretest_finMean hκ hκr)
    (by rw [map_fst_gaussPair]; exact measureReal_map_max_zero_gaussianReal_Iic hc hα)
  rwa [map_fst_gaussPair] at h

/-- **Theorem 3.3 (i) of Fang and Santos (2019)** (p. 395) for the test of
`rejection_local_max_zero_efron_pretest`: the local rejection probability converges to
`P(max{Z + λ, 0} > cα)`. -/
theorem tendsto_rejection_local_max_zero_efron_pretest {cα α : ℝ} (hc : 0 < cα)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) (c : ℝ) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) (hκr : Tendsto (fun n => κ n / Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          pretestDeriv (κ n) (Real.sqrt n * finMean y)
            (Real.sqrt n * (finMean (y ∘ I) - finMean y))).real (Iic x)) (1 - α) <
          Real.sqrt n * max (finMean y) 0}) atTop
      (𝓝 (((gaussianReal 0 1).map fun h : ℝ => max (h + c) 0) (Ioi cα))) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have h := hφ.tendsto_rejection_local_of_qmdPath (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) (by simp) measurable_id
    differentiableInQuadraticMeanPath_gaussShift gaussShift_zero c tendsto_sqrt_natCast_atTop
    (tendsto_sqrt_smul_div_sqrt c) (fun _ _ => trivial) (gaussPair 1) (integral_gaussPair 1)
    (mul_covariance_gaussPair_one c) weakConv_finMean_score
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (W := fun n => Fin n → Fin n) (ξ := fun n => unifLaw (id : (Fin n → Fin n) → _))
    (Gs := fun n y I => Real.sqrt n * (finMean (y ∘ I) - finMean y))
    (φh := fun n y h => pretestDeriv (κ n) (Real.sqrt n * finMean y) h)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (by rw [map_fst_gaussPair]; exact tendsto_measure_dBL_efron_finMean_gaussianReal)
    (derivEstConsistent_pretest_finMean hκ hκr)
    (by rw [map_fst_gaussPair]; exact measureReal_map_max_zero_gaussianReal_Iic hc hα)
    (by rw [map_fst_gaussPair]; exact map_max_add_zero_gaussianReal_singleton hc c)
  rwa [map_fst_gaussPair] at h

/-- **Theorem 3.3 (ii) of Fang and Santos (2019)** (p. 395) for the test of
`rejection_local_max_zero_efron_pretest`: under the null `N(0, 1)ⁿ` (`λ = 0`) the rejection
probability tends to `α`. -/
theorem tendsto_rejection_max_zero_efron_pretest {cα α : ℝ} (hc : 0 < cα)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) (hκr : Tendsto (fun n => κ n / Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussianReal 0 1) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          pretestDeriv (κ n) (Real.sqrt n * finMean y)
            (Real.sqrt n * (finMean (y ∘ I) - finMean y))).real (Iic x)) (1 - α) <
          Real.sqrt n * max (finMean y) 0}) atTop (𝓝 (ENNReal.ofReal α)) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  exact hφ.tendsto_rejection_local_zero_of_qmdPath (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) (by simp) measurable_id
    differentiableInQuadraticMeanPath_gaussShift gaussShift_zero tendsto_sqrt_natCast_atTop
    (θs := fun _ => (0 : ℝ)) (by simp) (fun _ _ => trivial) (gaussPair 1)
    (integral_gaussPair 1) weakConv_finMean_score
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (W := fun n => Fin n → Fin n) (ξ := fun n => unifLaw (id : (Fin n → Fin n) → _))
    (Gs := fun n y I => Real.sqrt n * (finMean (y ∘ I) - finMean y))
    (φh := fun n y h => pretestDeriv (κ n) (Real.sqrt n * finMean y) h)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (by rw [map_fst_gaussPair]; exact tendsto_measure_dBL_efron_finMean_gaussianReal)
    (derivEstConsistent_pretest_finMean hκ hκr)
    (by rw [map_fst_gaussPair]; exact measureReal_map_max_zero_gaussianReal_Iic hc hα)
    (by rw [map_fst_gaussPair]; exact map_max_zero_gaussianReal_singleton hc)

/-- **Corollary 3.2 of Fang and Santos (2019)** (p. 396) for the test of
`rejection_local_max_zero_efron_pretest`: along the null paths `N(λ/√n, 1)`, `λ ≤ 0`, the
asymptotic rejection probability is at most `α` (the derivative `max{·, 0}` is convex). -/
theorem limsup_rejection_local_max_zero_efron_pretest {cα α : ℝ} (hc : 0 < cα)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) {c : ℝ} (hc0 : c ≤ 0) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) (hκr : Tendsto (fun n => κ n / Real.sqrt n) atTop (𝓝 0)) :
    limsup (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          pretestDeriv (κ n) (Real.sqrt n * finMean y)
            (Real.sqrt n * (finMean (y ∘ I) - finMean y))).real (Iic x)) (1 - α) <
          Real.sqrt n * max (finMean y) 0}) atTop ≤ ENNReal.ofReal α := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have hcvx : ConvexOn ℝ univ fun h : ℝ => max h 0 :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have hhom : ∀ x ∈ (univ : Set ℝ), max ((2 : ℝ) • x) 0 = 2 * max x 0 := by
    intro x _
    rw [smul_eq_mul]
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
  have hnull : ∀ᶠ n : ℕ in atTop, max (c / Real.sqrt n) 0 ≤ 0 :=
    Eventually.of_forall fun n => max_le (div_nonpos_of_nonpos_of_nonneg hc0 (Real.sqrt_nonneg _))
      le_rfl
  exact hφ.limsup_rejection_local_le_of_qmdPath (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) (by simp) measurable_id
    differentiableInQuadraticMeanPath_gaussShift gaussShift_zero c tendsto_sqrt_natCast_atTop
    (Eventually.of_forall fun _ => trivial) hnull trivial
    (tendsto_sqrt_smul_div_sqrt c) (fun _ _ => trivial) (gaussPair 1) (integral_gaussPair 1)
    (mul_covariance_gaussPair_one c) weakConv_finMean_score
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (W := fun n => Fin n → Fin n) (ξ := fun n => unifLaw (id : (Fin n → Fin n) → _))
    (Gs := fun n y I => Real.sqrt n * (finMean (y ∘ I) - finMean y))
    (φh := fun n y h => pretestDeriv (κ n) (Real.sqrt n * finMean y) h)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (by rw [map_fst_gaussPair]; exact tendsto_measure_dBL_efron_finMean_gaussianReal)
    (derivEstConsistent_pretest_finMean hκ hκr)
    (by rw [map_fst_gaussPair]; exact measureReal_map_max_zero_gaussianReal_Iic hc hα)
    (by rw [map_fst_gaussPair]; exact map_max_zero_gaussianReal_singleton hc) hcvx hhom

end Theorem33

section Threshold

/-- The threshold `κ_n = n^{1/4} = √√n` tends to infinity. -/
theorem tendsto_sqrt_sqrt_atTop :
    Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_sqrt_natCast_atTop

/-- `κ_n/√n = n^{-1/4} → 0` for `κ_n = √√n`. -/
theorem tendsto_sqrt_sqrt_div_sqrt :
    Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt n) / Real.sqrt n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (Real.sqrt (Real.sqrt n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_sqrt_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : 0 < Real.sqrt (Real.sqrt n) :=
    Real.sqrt_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))
  have key : Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n) = Real.sqrt n :=
    Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [eq_div_iff hsn.ne']
  calc (Real.sqrt (Real.sqrt n))⁻¹ * Real.sqrt n =
        (Real.sqrt (Real.sqrt n))⁻¹ * (Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n)) := by
        rw [key]
    _ = Real.sqrt (Real.sqrt n) := inv_mul_cancel_left₀ hs.ne' _

/-- **Non-vacuity of `rejection_local_max_zero_efron_pretest`** with the threshold
`κ_n = n^{1/4}` and `α = 1 − Φ(1)` (`cα = 1`), for every local parameter `λ`: Theorem 3.3 holds
for the fully data-driven test. The quantile `cα = 1 > 0` makes `α = 1 − Φ(1) < 1/2`. -/
theorem rejection_local_max_zero_efron_pretest_example (c : ℝ) :
    ((gaussianReal 0 1).map fun h : ℝ => max (h + c) 0) (Ioi 1) ≤ liminf (fun n : ℕ =>
      (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          pretestDeriv (Real.sqrt (Real.sqrt n)) (Real.sqrt n * finMean y)
            (Real.sqrt n * (finMean (y ∘ I) - finMean y))).real (Iic x))
            (1 - (1 - (gaussianReal 0 1).real (Iic 1))) <
          Real.sqrt n * max (finMean y) 0}) atTop :=
  (rejection_local_max_zero_efron_pretest one_pos (by ring) c tendsto_sqrt_sqrt_atTop
    tendsto_sqrt_sqrt_div_sqrt).1

end Threshold

end EmpiricalProcess
