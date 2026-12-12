/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosIntervalConvex
import EmpiricalProcess.Statistics.ConvolutionIID

/-!
# Fang and Santos (2019), Example 2.2: an instance at the kink

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Example 2.2 (pp. 382, 385, 392, 397) and Theorem 3.3 (pp. 394–395).

## Purpose

The non-vacuity instances `intervalRegression_rejection_local_efron_example`
(`Literature/FangSantosIntervalLinear.lean`) and
`intervalRegression_limsup_rejection_local_le_efron_example`
(`Literature/FangSantosIntervalConvex.lean`, for
`intervalRegression_limsup_rejection_local_le_efron`) have `Y_l = Y_u`, so their derivative (15)
is linear. Here the kink of (15) is exercised: `P(b₀'Z = 0, Z ≠ 0, Y_l < Y_u) = 1/2`, the
derivative is nonlinear, the limit law of `φ'(G₀)` is non-degenerate and non-Gaussian, and
every hypothesis of `intervalRegression_rejection_local_efron` is discharged.

## Design

Data `x` uniform on `Fin 4`; `Z = (1, X) ∈ ℝ²` with `X ∈ {−√2, 0, 0, √2}`
(`intervalRegKinkRegressor`), `Y_l = 0`, `Y_u = 2·1{X = 0}` (`intervalRegKinkUpper`),
`p = (0, 1)`, `B` the closed ball of radius `2`. Then `E[ZZ'] = I`, `b₀ = p`, `b₀'Z = X`,
`ψ₀(b₀) = 0`, and (15) reads `φ'(h) = h_ψ(b₀) + max{h_{b,1}, 0}`
(`intervalRegDeriv_intervalRegKink`).

## Main results

* `intervalRegression_tendsto_rejection_kink_efron` — Theorem 3.3 (display (32)) in this design
  under the null (constant path), with the Efron bootstrap and the estimator (28): the limit law
  of `φ'(G₀)` is identified as that of `max{N, 0}`, `N ∼ N(0, 1)`, and for `c > 0` and
  `α = 1 − Φ(c)` the rejection probability converges to `α`.
* Helpers: `regGram_intervalRegKink`, `intervalRegIntegrand_intervalRegKink`,
  `intervalRegCoefDeriv_one_apply`, `memLp_of_fintype_discrete`.

## Relation to the paper

The local alternatives are trivial (`λ = 0`), so the statement is about the null law (genuine
local alternatives in this design are in `Literature/FangSantosKinkLocal.lean`); the
derivation of every hypothesis (linearisation of the matrix inverse, Efron bootstrap, (28),
Donsker and support conditions, contiguity) runs through the general theorem. The threshold is
deterministic, `κ_n = n^{1/4}`.

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open ZEstimator (linfEval evalContSubmodule linfEval_apply_of_mem)
open scoped ENNReal NNReal

section Design

/-- The second regressor of the kink design: `X` takes the values `−√2, 0, 0, √2` on the four
points of `Fin 4`. -/
noncomputable def intervalRegKinkX : Fin 4 → ℝ := ![-Real.sqrt 2, 0, 0, Real.sqrt 2]

/-- The regressor `Z = (1, X) ∈ ℝ²` of the kink design. -/
noncomputable def intervalRegKinkRegressor (x : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1 + intervalRegKinkX x • EuclideanSpace.single 1 1

/-- The upper bound `Y_u = 2·1{X = 0}` of the kink design (the lower bound is `Y_l = 0`). -/
def intervalRegKinkUpper : Fin 4 → ℝ := ![0, 2, 2, 0]

/-- The data law of the kink design: uniform on `Fin 4`. -/
noncomputable abbrev intervalRegKinkLaw : Measure (Fin 4) := unifLaw (id : Fin 4 → Fin 4)

instance isProbabilityMeasure_intervalRegKinkLaw : IsProbabilityMeasure intervalRegKinkLaw :=
  isProbabilityMeasure_unifLaw _

theorem integral_intervalRegKinkLaw (g : Fin 4 → ℝ) :
    ∫ x, g x ∂intervalRegKinkLaw = (g 0 + g 1 + g 2 + g 3) / 4 := by
  rw [integral_unifLaw, Fin.sum_univ_four]
  simp only [Fintype.card_fin, id, smul_eq_mul]
  ring

theorem intervalRegKinkRegressor_zero (x : Fin 4) : intervalRegKinkRegressor x 0 = 1 := by
  simp [intervalRegKinkRegressor]

theorem intervalRegKinkRegressor_one (x : Fin 4) :
    intervalRegKinkRegressor x 1 = intervalRegKinkX x := by
  simp [intervalRegKinkRegressor]

theorem inner_intervalRegKinkRegressor (b : EuclideanSpace ℝ (Fin 2)) (x : Fin 4) :
    inner ℝ b (intervalRegKinkRegressor x) = b 0 + intervalRegKinkX x * b 1 := by
  simp [intervalRegKinkRegressor, inner_add_right, inner_smul_right,
    EuclideanSpace.inner_single_right]

theorem regGram_intervalRegKink :
    regGram intervalRegKinkRegressor intervalRegKinkLaw = 1 := by
  ext j k
  simp only [regGram, Matrix.of_apply]
  rw [integral_intervalRegKinkLaw]
  fin_cases j <;> fin_cases k <;>
    simp [intervalRegKinkRegressor_zero, intervalRegKinkRegressor_one, intervalRegKinkX]
      <;> norm_num

/-- The coefficient vector `p = (0, 1)`; since `E[ZZ'] = I`, `b₀ = p`. -/
noncomputable abbrev intervalRegKinkP : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

theorem intervalRegCoef_intervalRegKink :
    intervalRegCoef (regGram intervalRegKinkRegressor intervalRegKinkLaw) intervalRegKinkP =
      intervalRegKinkP := by
  rw [regGram_intervalRegKink, intervalRegCoef_one]

/-- At `b₀ = (0, 1)` the integrand of (7) vanishes identically: `b₀'Z = X`, and
`max{X, 0}(Y_u − Y_l) = 0` at every point. -/
theorem intervalRegIntegrand_intervalRegKink (x : Fin 4) :
    intervalRegIntegrand intervalRegKinkRegressor (fun _ => 0) intervalRegKinkUpper
      intervalRegKinkP x = 0 := by
  unfold intervalRegIntegrand
  rw [inner_intervalRegKinkRegressor]
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  fin_cases x <;> simp [intervalRegKinkX, intervalRegKinkUpper]

/-- The derivative (15) of the criterion at `b₀` in this design: `E[max{h'Z, 0}(Y_u − Y_l)
1{b₀'Z = 0}] = max{h₁, 0}`, a genuinely nonlinear function of `h` (the kink). -/
theorem intervalRegDeriv_intervalRegKink (h : EuclideanSpace ℝ (Fin 2)) :
    intervalRegDeriv intervalRegKinkLaw intervalRegKinkRegressor (fun _ => 0)
      intervalRegKinkUpper intervalRegKinkP h = max (h 0) 0 := by
  unfold intervalRegDeriv intervalRegDerivIntegrand
  rw [integral_intervalRegKinkLaw]
  simp only [inner_intervalRegKinkRegressor, intervalRegKinkX, intervalRegKinkUpper]
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  simp [maxZeroDeriv, h2]
  ring

/-- Every real function on a finite discrete space is in `L^p` of a finite measure. -/
theorem memLp_of_fintype_discrete {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] (f : α → ℝ) (q : ℝ≥0∞) :
    MemLp f q μ :=
  MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable (∑ x, ‖f x‖)
    (Eventually.of_forall fun x => Finset.single_le_sum (fun y _ => norm_nonneg (f y))
      (Finset.mem_univ x))

/-- The `b`-component `−S⁻¹M(z)S⁻¹p` of the linear map `A` at `S = I`. -/
theorem intervalRegCoefDeriv_one_apply {𝒳 : Type*} {d : ℕ} (zf : 𝒳 → EuclideanSpace ℝ (Fin d))
    (ylf yuf : 𝒳 → ℝ) (B : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d))
    (z : LInf (intervalRegClass zf ylf yuf B)) (j : Fin d) :
    intervalRegCoefDeriv zf ylf yuf B 1 p z j =
      -∑ k, z ⟨_, regProd_mem_intervalRegClass j k⟩ * p k := by
  simp only [intervalRegCoefDeriv, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.apply_apply, inv_one, intervalRegCoef_one, map_one, one_apply_eq_self]
  rfl

end Design

section KinkInstance

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

/-- **Theorem 3.3 for Example 2.2 at a kink, with every hypothesis discharged** (Fang and
Santos (2019), Example 2.2, pp. 382, 385, 392, 397, and Theorem 3.3, pp. 394–395). The design:
`Z = (1, X) ∈ ℝ²` with `X` uniform on `{−√2, 0, 0, √2}` (four equally likely points),
`Y_l = 0`, `Y_u = 2·1{X = 0}`, `p = (0, 1)`, `B` the closed ball of radius `2`, data i.i.d.
from this law (the constant path, `λ = 0`), the Efron bootstrap, the derivative estimator (28)
with `κ_n = n^{1/4}`. Then `E[ZZ'] = I`, `b₀ = (0, 1)`, `P(b₀'Z = 0) = 1/2` with `Z = (1, 0) ≠ 0`
and `Y_u − Y_l = 2` there, so the derivative (15) is
`φ'(h) = h_ψ(b₀) + max{h_{b,1}, 0}`, genuinely nonlinear, and `φ'(G₀) = max{N, 0}` with
`N ∼ N(0, 1)`: the limit law has an atom of mass `1/2` at `0` (`G_ψ(b₀) = 0` since the
integrand of (7) vanishes at `b₀`, and `G_{b,1} = −𝔾(X)`). For `c > 0` and
`α = 1 − Φ(c)`, the rejection probability of the bootstrap test (reject when `√n φ(θ̂_n)`
exceeds the conditional `1 − α` quantile of `φ̂'_n(√n(θ̂*_n − θ̂_n))`) converges to `α`. -/
theorem intervalRegression_tendsto_rejection_kink_efron {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => intervalRegKinkLaw) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          intervalRegDerivEst (finSeqExtend fun i => intervalRegKinkRegressor (y i))
            (finSeqExtend fun _ : Fin n => (0 : ℝ))
            (finSeqExtend fun i => intervalRegKinkUpper (y i))
            (Metric.closedBall 0 2) n (Real.sqrt (Real.sqrt n)) (Real.sqrt n)
            (intervalRegCoef (regSampleGram intervalRegKinkRegressor y) intervalRegKinkP)
            (Real.sqrt n • (intervalRegEstimator intervalRegKinkRegressor (fun _ => 0)
              intervalRegKinkUpper (Metric.closedBall 0 2) Metric.isBounded_closedBall
              intervalRegKinkP (y ∘ I) -
              intervalRegEstimator intervalRegKinkRegressor (fun _ => 0) intervalRegKinkUpper
                (Metric.closedBall 0 2) Metric.isBounded_closedBall intervalRegKinkP y))).real
              (Iic x))
            (1 - (1 - (gaussianReal 0 1).real (Iic c))) <
          Real.sqrt n * linfEval ℝ (Metric.closedBall 0 2)
            (intervalRegEstimator intervalRegKinkRegressor (fun _ => 0) intervalRegKinkUpper
              (Metric.closedBall 0 2) Metric.isBounded_closedBall intervalRegKinkP y).1
            (intervalRegEstimator intervalRegKinkRegressor (fun _ => 0) intervalRegKinkUpper
              (Metric.closedBall 0 2) Metric.isBounded_closedBall intervalRegKinkP y).2})
      atTop (𝓝 (ENNReal.ofReal (1 - (gaussianReal 0 1).real (Iic c)))) := by
  set P := intervalRegKinkLaw with hP
  set zf := intervalRegKinkRegressor with hzfdef
  set ylf : Fin 4 → ℝ := fun _ => 0 with hylfdef
  set yuf := intervalRegKinkUpper with hyufdef
  set B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2 with hBdef
  set p := intervalRegKinkP with hpdef
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 2) × LInf B) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin 2) × LInf B) := ⟨rfl⟩
  have hzf : Measurable zf := Measurable.of_discrete
  have hylf : Measurable ylf := measurable_const
  have hyuf : Measurable yuf := Measurable.of_discrete
  have hB : Bornology.IsBounded B := Metric.isBounded_closedBall
  have hS : IsUnit (regGram zf P) := by rw [regGram_intervalRegKink]; exact isUnit_one
  have hcoef : intervalRegCoef (regGram zf P) p = p := intervalRegCoef_intervalRegKink
  have hp0 : p 0 = 0 := by simp [hpdef]
  have hp1 : p 1 = 1 := by simp [hpdef]
  have hpB : p ∈ B := by
    rw [hBdef, Metric.mem_closedBall, dist_zero_right, hpdef]
    simp [intervalRegKinkP, PiLp.norm_single]
  have hb₀ : intervalRegCoef (regGram zf P) p ∈ interior B := by
    rw [hcoef, hBdef, interior_closedBall _ two_ne_zero, Metric.mem_ball, dist_zero_right,
      hpdef]
    simp [intervalRegKinkP, PiLp.norm_single]
  have hφ0 : intervalRegCrit P zf ylf yuf (intervalRegCoef (regGram zf P) p) = 0 := by
    rw [hcoef]
    unfold intervalRegCrit
    simp_rw [hzfdef, hylfdef, hyufdef, hpdef, intervalRegIntegrand_intervalRegKink]
    exact integral_zero _ _
  have hZ4 : MemLp (fun x => ‖zf x‖ ^ 2) 2 P := memLp_of_fintype_discrete _ _
  have hw2 : MemLp (intervalRegEnvelope zf ylf yuf) 2 P := memLp_of_fintype_discrete _ _
  have hw : Integrable (intervalRegEnvelope zf ylf yuf) P := hw2.integrable one_le_two
  have hD : IsDonsker P (intervalRegClass zf ylf yuf B) :=
    isDonsker_intervalRegClass hzf hylf hyuf hZ4 hw2 hB
  obtain ⟨R, hR0, hG⟩ := exists_envelope_intervalRegClass (zf := zf) (ylf := ylf) (yuf := yuf) hB
  have hGi : Integrable (fun x => ‖zf x‖ ^ 2 + R * intervalRegEnvelope zf ylf yuf x) P :=
    (hZ4.integrable one_le_two).add (hw.const_mul R)
  have hBd : IsPointwiseCentredBounded P (intervalRegClass zf ylf yuf B) :=
    isPointwiseCentredBounded_of_envelope hGi hG
  obtain ⟨ν, hνp, -, hν⟩ := hD.exists_weakConv_pi hBd
  set A := intervalRegLinear zf ylf yuf B (regGram zf P) p with hA
  have hθ' : (0 : EuclideanSpace ℝ (Fin 2) × LInf B) ∈
      ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).prod
        (evalContSubmodule (linfEval ℝ B) B (intervalRegCoef (regGram zf P) p)) :
          Set (EuclideanSpace ℝ (Fin 2) × LInf B)) := Submodule.zero_mem _
  have hpd : ∀ cv : LInf (intervalRegClass zf ylf yuf B),
      (∀ f : intervalRegClass zf ylf yuf B, cv f = 0 * ∫ x, (f : Fin 4 → ℝ) x * 0 ∂P) →
        A cv = 0 := by
    intro cv hcv
    have : cv = 0 := by
      ext f
      rw [hcv f]
      simp
    rw [this, map_zero]
  -- the two elements of the class that carry the limit
  set fb : intervalRegClass zf ylf yuf B := ⟨_, intervalRegIntegrand_mem_intervalRegClass hpB⟩
    with hfb
  set fX : intervalRegClass zf ylf yuf B := ⟨_, regProd_mem_intervalRegClass 0 1⟩ with hfX
  have hfbv : ∀ x, (fb : Fin 4 → ℝ) x = 0 := fun x => intervalRegIntegrand_intervalRegKink x
  have hfXv : ∀ x, (fX : Fin 4 → ℝ) x = intervalRegKinkX x := fun x => by
    show zf x 0 * zf x 1 = _
    rw [hzfdef, intervalRegKinkRegressor_zero, intervalRegKinkRegressor_one, one_mul]
  set φ' := intervalRegFullDeriv P zf ylf yuf B (intervalRegCoef (regGram zf P) p) with hφ'def
  have hφ'A : ∀ z, φ' (A z) = z fb + max (-z fX) 0 := by
    intro z
    rw [hφ'def, hcoef]
    unfold intervalRegFullDeriv
    have hd : intervalRegDeriv P zf ylf yuf p (A z).1 = max ((A z).1 0) 0 :=
      intervalRegDeriv_intervalRegKink _
    rw [hd, linfEval_apply_of_mem hpB]
    congr 1
    show max (intervalRegCoefDeriv zf ylf yuf B (regGram zf P) p z 0) 0 = _
    rw [regGram_intervalRegKink, intervalRegCoefDeriv_one_apply, Fin.sum_univ_two, hp0, hp1]
    simp only [mul_zero, mul_one, zero_add]
    rfl
  have hz0 : ∀ᵐ z ∂ν, z fb = 0 := by
    have h1 := hν.map (continuous_apply_linf fb)
    have h2 : (fun n (y : Fin n → Fin 4) => (empProcLInfOf P hBd y) fb) =
        fun _ _ => (0 : ℝ) := by
      funext n y
      simp [empProcLInfOf_apply, empProc, hfbv]
    rw [h2] at h1
    have h3 := WeakConv.unique h1 (weakConv_const_dirac (μ := fun n : ℕ =>
      Measure.pi fun _ : Fin n => P) (l := atTop) (0 : ℝ))
    have h4 : (ν.map fun z => z fb) ({0}ᶜ : Set ℝ) = 0 := by
      rw [h3, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
      simp
    rw [Measure.map_apply (continuous_apply_linf fb).measurable
      (measurableSet_singleton 0).compl] at h4
    exact measure_eq_zero_iff_ae_notMem.1 h4 |>.mono fun z hz => by simpa using hz
  -- the limit law of `φ'(A(𝔾))` is that of `max{N, 0}`
  have hlaw : (ν.map A).map φ' = (gaussianReal 0 1).map fun h => max h 0 := by
    rw [Measure.map_map (continuous_intervalRegFullDeriv hzf.aestronglyMeasurable
      hylf.aestronglyMeasurable hyuf.aestronglyMeasurable hw B _).measurable
      A.continuous.measurable]
    have hwc := (weakConv_canonLaw_seqTake_iff P
      (X := fun n (y : Fin n → Fin 4) => empProcLInfOf P hBd y)).2 hν
    have hg := map_sub_eq_gaussianReal_of_weakConv hBd hwc (f := fb) (g := fX)
      Measurable.of_discrete Measurable.of_discrete (memLp_of_fintype_discrete _ _)
      (memLp_of_fintype_discrete _ _)
    have hvar : Var[(fb : Fin 4 → ℝ) - (fX : Fin 4 → ℝ); P] = 1 := by
      have e : (fb : Fin 4 → ℝ) - (fX : Fin 4 → ℝ) = fun x => -intervalRegKinkX x := by
        funext x; simp [hfbv, hfXv]
      rw [e, variance_eq_sub (memLp_of_fintype_discrete _ _)]
      simp only [Pi.pow_apply]
      rw [integral_intervalRegKinkLaw, integral_intervalRegKinkLaw]
      simp [intervalRegKinkX, sq]
      norm_num
    rw [hvar] at hg
    simp only [Real.toNNReal_one] at hg
    have hmeas : Measurable fun z : LInf (intervalRegClass zf ylf yuf B) => z fb - z fX :=
      (continuous_apply_linf fb).measurable.sub (continuous_apply_linf fX).measurable
    have hmax : Measurable fun h : ℝ => max h 0 := measurable_id.max measurable_const
    rw [← hg, Measure.map_map hmax hmeas]
    refine Measure.map_congr ?_
    filter_upwards [hz0] with z hz
    simp only [Function.comp_apply]
    refine (hφ'A z).trans ?_
    rw [hz, zero_add, zero_sub]
  have hq : ∀ ε : ℝ, 0 < ε →
      ((ν.map A).map φ').real (Iic (c - ε)) < 1 - (1 - (gaussianReal 0 1).real (Iic c)) ∧
      1 - (1 - (gaussianReal 0 1).real (Iic c)) < ((ν.map A).map φ').real (Iic (c + ε)) := by
    rw [hlaw]
    exact measureReal_map_max_zero_gaussianReal_Iic hc (by ring)
  have hshift : ((ν.map A).map fun h => φ' (h + 0)) =
      (gaussianReal 0 1).map fun h => max h 0 := by
    simp_rw [add_zero]
    exact hlaw
  have key := intervalRegression_rejection_local_efron (P := P) (zf := zf) (ylf := ylf)
    (yuf := yuf) (B := B) hzf hylf hyuf hZ4 hw2 hS hB p hb₀ hφ0 (Pt := fun _ => P)
    (g := fun _ => 0) measurable_const (differentiableInQuadraticMeanPath_const P) rfl 0 hBd hν
    hθ' hpd tendsto_sqrt_sqrt_atTop tendsto_sqrt_sqrt_div_sqrt hq
  rw [hshift] at key
  -- the two bounds of (32) coincide: `max{N, 0}` has no atom at `c > 0`
  have hM : ((gaussianReal 0 1).map fun h : ℝ => max h 0) {c} = 0 :=
    map_max_zero_gaussianReal_singleton hc
  have hprob : IsProbabilityMeasure ((gaussianReal 0 1).map fun h : ℝ => max h 0) :=
    inferInstance
  have hq2 := measureReal_map_max_zero_gaussianReal_Iic hc
    (α := 1 - (gaussianReal 0 1).real (Iic c)) (by ring)
  simp only [sub_sub_cancel] at hq2
  have hIoi : ((gaussianReal 0 1).map fun h : ℝ => max h 0) (Ioi c) =
      ENNReal.ofReal (1 - (gaussianReal 0 1).real (Iic c)) :=
    measure_Ioi_eq_ofReal_one_sub hq2 hM
  have hIci : ((gaussianReal 0 1).map fun h : ℝ => max h 0) (Ici c) =
      ((gaussianReal 0 1).map fun h : ℝ => max h 0) (Ioi c) :=
    measure_congr (Ioi_ae_eq_Ici' hM).symm
  rw [hIci, hIoi] at key
  exact tendsto_of_le_liminf_of_limsup_le key.1 key.2

end KinkInstance

end EmpiricalProcess
