/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosIntervalKink

/-!
# Fang and Santos (2019), Example 2.2 at the kink: local alternatives

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Example 2.2 (pp. 382, 385, 392, 397), the quadratic-mean-differentiable path
(29) (p. 393) and Theorem 3.3 (pp. 394–395).

## Purpose

`intervalRegression_tendsto_rejection_kink_efron` (`Literature/FangSantosIntervalKink.lean`)
discharges every hypothesis of Theorem 3.3 for Example 2.2 in a design where the derivative (15)
has a genuine kink, but only under the null law (the constant path, `λ = 0`). Here the same
design is run under genuine local alternatives `P_{λ/√n}`, `λ ∈ ℝ`, along a path that is
differentiable in quadratic mean with a non-zero score, so that the local parameter `θ'` of
Assumption 5 is non-zero and the kink of `φ'` is evaluated off the origin.

## Design

As in the null instance: `Z = (1, X) ∈ ℝ²` with `X` uniform on `{−√2, 0, 0, √2}`, `Y_l = 0`,
`Y_u = 2·1{X = 0}`, `p = (0, 1)`, `B` the closed ball of radius `2`, the Efron bootstrap and the
derivative estimator (28) with `κ_n = n^{1/4}`. The local laws are `P_t = (1 + s(t) g) · P` with
score `g = −X` (`intervalRegKinkPath`), where `s(t) = t` for `|t|` small and `s` is clamped
otherwise so that every `P_t` is a probability measure.

## Main results

* `fintypeTiltPath`, `differentiableInQuadraticMeanPath_fintypeTiltPath`,
  `isProbabilityMeasure_fintypeTiltPath`, `fintypeTiltPath_zero` — on any finite discrete
  space and for any score `g` with `E_P g = 0`, the linearly tilted path is a path of
  probability measures through `P`, differentiable in quadratic mean at `0` with score `g`
  (display (29)).
* `intervalRegression_tendsto_rejection_kink_local_efron` — **Theorem 3.3 at the kink under
  local alternatives**: for `c > 0` and every `λ`, the rejection probability of the bootstrap
  test at level `α = 1 − Φ(c)` under `P_{λ/√n}ⁿ` converges to `1 − Φ(c − λ)`; the local limit
  of the statistic is `φ'(G₀ + θ') = max{N + λ, 0}`, `N ∼ N(0, 1)`.
* `intervalRegression_tendsto_rejection_kink_local_efron_le_iff` — the limit is at most `α`
  iff `λ ≤ 0`, i.e. iff `φ'(θ') = max{λ, 0} = 0` (the local paths that satisfy the null to
  first order): local size control along the null paths and nontrivial local power along the
  alternatives.

## Relation to the paper

* The rejection region and critical value are those of Theorem 3.3 with the estimator (28);
  every hypothesis of `intervalRegression_rejection_local_efron` (Assumption S.2 moments, the
  Donsker class, the path (29) and its pathwise derivative, the support condition `θ' ∈ D₀`,
  the quantile condition) is discharged. The two bounds of (32) coincide here because the
  limit law `max{N + λ, 0}` has no atom at `c > 0`.
* The value `φ'(θ') = max{λ, 0}` is recorded in the docstrings (it is the computation
  `θ' = A(λ E[f g])`, `E[f_{b₀} g] = 0`, `E[X g] = −1` inside the proof); it is not a separate
  theorem.

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open ZEstimator (linfEval evalContSubmodule linfEval_apply_of_mem)
open scoped ENNReal NNReal

section TiltPath

variable {𝒳 : Type*} [Fintype 𝒳]

/-- The step bound `δ = (1 + ∑ₓ |g(x)|)⁻¹` of the tilted path: `1 + s g > 0` for `|s| ≤ δ`. -/
noncomputable def fintypeTiltStep (g : 𝒳 → ℝ) : ℝ := (1 + ∑ x, |g x|)⁻¹

/-- The clamped parameter `s(t) = max{−δ, min{t, δ}}` of the tilted path (`s(t) = t` for
`|t| ≤ δ`). -/
noncomputable def fintypeTiltParam (g : 𝒳 → ℝ) (t : ℝ) : ℝ :=
  max (-fintypeTiltStep g) (min t (fintypeTiltStep g))

theorem fintypeTiltStep_pos (g : 𝒳 → ℝ) : 0 < fintypeTiltStep g :=
  inv_pos.2 (by positivity)

theorem abs_fintypeTiltParam_le (g : 𝒳 → ℝ) (t : ℝ) :
    |fintypeTiltParam g t| ≤ fintypeTiltStep g := by
  have hδ := fintypeTiltStep_pos g
  unfold fintypeTiltParam
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

theorem fintypeTiltParam_eq {g : 𝒳 → ℝ} {t : ℝ} (ht : |t| ≤ fintypeTiltStep g) :
    fintypeTiltParam g t = t := by
  rw [abs_le] at ht
  unfold fintypeTiltParam
  rw [min_eq_left ht.2, max_eq_right ht.1]

theorem one_add_fintypeTiltParam_mul_pos (g : 𝒳 → ℝ) (t : ℝ) (x : 𝒳) :
    0 < 1 + fintypeTiltParam g t * g x := by
  have hδ := fintypeTiltStep_pos g
  have hsum : |g x| ≤ ∑ y, |g y| :=
    Finset.single_le_sum (f := fun y => |g y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  have h1 : fintypeTiltStep g * |g x| < 1 := by
    unfold fintypeTiltStep
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  have h2 : |fintypeTiltParam g t * g x| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_fintypeTiltParam_le g t)
      (abs_nonneg _)) h1
  linarith [neg_abs_le (fintypeTiltParam g t * g x)]

theorem fintypeTiltParam_zero (g : 𝒳 → ℝ) : fintypeTiltParam g 0 = 0 :=
  fintypeTiltParam_eq (by rw [abs_zero]; exact (fintypeTiltStep_pos g).le)

variable [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]

/-- **The linearly tilted path** on a finite space: `P_t = (1 + s(t) g) · P`, with the clamped
parameter `s(t)` (equal to `t` near `0`), so that the density is positive for every `t`. For a
probability measure `P` and `E_P g = 0`, every `P_t` is a probability measure
(`isProbabilityMeasure_fintypeTiltPath`) and the path is differentiable in quadratic mean at `0`
with score `g` (`differentiableInQuadraticMeanPath_fintypeTiltPath`). -/
noncomputable def fintypeTiltPath (P : Measure 𝒳) (g : 𝒳 → ℝ) (t : ℝ) : Measure 𝒳 :=
  P.withDensity fun x => ENNReal.ofReal (1 + fintypeTiltParam g t * g x)

omit [DiscreteMeasurableSpace 𝒳] in
theorem fintypeTiltPath_zero (P : Measure 𝒳) (g : 𝒳 → ℝ) : fintypeTiltPath P g 0 = P := by
  unfold fintypeTiltPath
  simp only [fintypeTiltParam_zero, zero_mul, add_zero, ENNReal.ofReal_one]
  exact withDensity_one

theorem isProbabilityMeasure_fintypeTiltPath {P : Measure 𝒳} [IsProbabilityMeasure P]
    {g : 𝒳 → ℝ} (hg : ∫ x, g x ∂P = 0) (t : ℝ) : IsProbabilityMeasure (fintypeTiltPath P g t) := by
  constructor
  unfold fintypeTiltPath
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((memLp_of_fintype_discrete _ 1).integrable le_rfl)
      (Eventually.of_forall fun x => (one_add_fintypeTiltParam_mul_pos g t x).le),
    integral_add (integrable_const 1)
      ((memLp_of_fintype_discrete _ 1).integrable le_rfl), integral_const_mul, hg]
  simp

theorem isFiniteMeasure_fintypeTiltPath (P : Measure 𝒳) [IsFiniteMeasure P] (g : 𝒳 → ℝ)
    (t : ℝ) : IsFiniteMeasure (fintypeTiltPath P g t) :=
  isFiniteMeasure_withDensity_ofReal ((memLp_of_fintype_discrete _ 1).integrable le_rfl).2

/-- `(√(1 + t a) − 1)/t → a/2` as `t → 0`, `t ≠ 0`. -/
private theorem tendsto_sqrt_one_add_slope (a : ℝ) :
    Tendsto (fun t : ℝ => (Real.sqrt (1 + t * a) - 1) / t) (𝓝[≠] 0) (𝓝 (a / 2)) := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1
  have h2 := h1.sqrt (by simp)
  have h3 := h2.tendsto_slope_zero
  simp only [zero_add, zero_mul, add_zero, Real.sqrt_one, mul_one, smul_eq_mul] at h3
  refine h3.congr fun t => ?_
  rw [div_eq_inv_mul]

/-- **The tilted path is differentiable in quadratic mean** at `0` with score `g` (display (29)
of Fang and Santos (2019)), for any finite measure `P` on a finite discrete space. -/
theorem differentiableInQuadraticMeanPath_fintypeTiltPath (P : Measure 𝒳) [IsFiniteMeasure P]
    (g : 𝒳 → ℝ) : DifferentiableInQuadraticMeanPath P (fintypeTiltPath P g) g := by
  have : ∀ t, IsFiniteMeasure (fintypeTiltPath P g t) := isFiniteMeasure_fintypeTiltPath P g
  rw [differentiableInQuadraticMeanPath_withDensity_iff (P := P) (Pt := fintypeTiltPath P g)
    (p := fun t x =>
    1 + fintypeTiltParam g t * g x) (fun _ => Measurable.of_discrete)
    (fun t x => (one_add_fintypeTiltParam_mul_pos g t x).le) (fun _ => rfl) Measurable.of_discrete]
  simp_rw [lintegral_fintype]
  rw [show (0 : ℝ≥0∞) = ∑ x : 𝒳, 0 * P {x} by simp]
  refine tendsto_finsetSum _ fun x _ => ENNReal.Tendsto.mul_const ?_
    (Or.inr (measure_ne_top P _))
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal ?_
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ((Real.sqrt (1 + t * g x) - 1) / t - g x / 2) ^ 2 =
      ((Real.sqrt (1 + fintypeTiltParam g t * g x) - 1) / t - g x / 2) ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ)
      (fintypeTiltStep_pos g))] with t ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    rw [fintypeTiltParam_eq ht]
  refine Tendsto.congr' hev ?_
  have := ((tendsto_sqrt_one_add_slope (g x)).sub_const (g x / 2)).pow 2
  simpa using this

end TiltPath


section KinkLocal

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

/-- The score of the local path in the kink design: `g = −X`. -/
noncomputable def intervalRegKinkScore (x : Fin 4) : ℝ := -intervalRegKinkX x

theorem integral_intervalRegKinkScore :
    ∫ x, intervalRegKinkScore x ∂intervalRegKinkLaw = 0 := by
  rw [integral_intervalRegKinkLaw]
  simp [intervalRegKinkScore, intervalRegKinkX]

/-- The local path of the kink design: `P_t = (1 + s(t) g) · P` with `g = −X` and `s(t) = t` for
small `|t|` (`fintypeTiltPath`). -/
noncomputable def intervalRegKinkPath (t : ℝ) : Measure (Fin 4) :=
  fintypeTiltPath intervalRegKinkLaw intervalRegKinkScore t

instance isProbabilityMeasure_intervalRegKinkPath (t : ℝ) :
    IsProbabilityMeasure (intervalRegKinkPath t) :=
  isProbabilityMeasure_fintypeTiltPath integral_intervalRegKinkScore t

/-- For `c > 0`, `P(max{N + λ, 0} > c) = 1 − Φ(c − λ)`, `N ∼ N(0, 1)`. -/
private theorem map_max_add_gaussianReal_Ioi {c : ℝ} (hc : 0 < c) (cl : ℝ) :
    ((gaussianReal 0 1).map fun h => max (h + cl) 0) (Ioi c) =
      ENNReal.ofReal (1 - (gaussianReal 0 1).real (Iic (c - cl))) := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have hpre : (fun h : ℝ => max (h + cl) 0) ⁻¹' Ioi c = (Iic (c - cl))ᶜ := by
    ext h
    simp only [mem_preimage, mem_Ioi, lt_max_iff, mem_compl_iff, mem_Iic, not_le]
    constructor
    · rintro (h1 | h1)
      · linarith
      · linarith
    · intro h1
      left
      linarith
  rw [hpre, prob_compl_eq_one_sub measurableSet_Iic, ENNReal.ofReal_sub _ measureReal_nonneg,
    ENNReal.ofReal_one, ofReal_measureReal]

/-- For `c > 0`, `P(max{N + λ, 0} = c) = 0`, `N ∼ N(0, 1)`. -/
private theorem map_max_add_gaussianReal_singleton {c : ℝ} (hc : 0 < c) (cl : ℝ) :
    ((gaussianReal 0 1).map fun h => max (h + cl) 0) {c} = 0 := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton c)]
  have hpre : (fun h : ℝ => max (h + cl) 0) ⁻¹' {c} = {c - cl} := by
    ext h
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hh
      rcases le_total (h + cl) 0 with h' | h'
      · rw [max_eq_right h'] at hh; linarith
      · rw [max_eq_left h'] at hh; linarith
    · rintro rfl
      rw [sub_add_cancel]
      exact max_eq_left hc.le
  rw [hpre]
  exact gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton

/-- **Theorem 3.3 for Example 2.2 at a kink, under local alternatives, with every hypothesis
discharged** (Fang and Santos (2019), Example 2.2, pp. 382, 385, 392, 397, the path (29),
p. 393, and Theorem 3.3, pp. 394–395). The design of
`intervalRegression_tendsto_rejection_kink_efron` (`Z = (1, X)`, `X` uniform on
`{−√2, 0, 0, √2}`, `Y_l = 0`, `Y_u = 2·1{X = 0}`, `p = (0, 1)`, `B` the closed ball of radius
`2`, the Efron bootstrap, the derivative estimator (28) with `κ_n = n^{1/4}`), with data i.i.d.
from the local laws `P_{λ/√n}` of the path `P_t = (1 − t X) · P` for small `|t|`
(`intervalRegKinkPath`, score `g = −X`). For `c > 0` and every `λ ∈ ℝ`,
the rejection probability of the bootstrap test at level `α = 1 − Φ(c)` converges to
`1 − Φ(c − λ)`: the limit `φ'(G₀ + θ')` of the statistic is `max{N + λ, 0}`, `N ∼ N(0, 1)`,
since the local parameter is `θ' = A(λ E[f g])` with `φ'(θ') = max{λ, 0}`. For `λ ≤ 0`
(`φ'(θ') = 0`, local null to first order) the limit is at most `α`
(`intervalRegression_tendsto_rejection_kink_local_efron_le_iff`); for `λ > 0` it exceeds `α`. -/
theorem intervalRegression_tendsto_rejection_kink_local_efron {c : ℝ} (hc : 0 < c) (cl : ℝ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => intervalRegKinkPath (cl / Real.sqrt n)) {y |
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
      atTop (𝓝 (ENNReal.ofReal (1 - (gaussianReal 0 1).real (Iic (c - cl))))) := by
  set P := intervalRegKinkLaw with hP
  set zf := intervalRegKinkRegressor with hzfdef
  set ylf : Fin 4 → ℝ := fun _ => 0 with hylfdef
  set yuf := intervalRegKinkUpper with hyufdef
  set B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2 with hBdef
  set p := intervalRegKinkP with hpdef
  set g := intervalRegKinkScore with hgdef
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
  -- the centring direction `cv₀ f = λ E[f g]` and the local parameter `θ' = A cv₀`
  have hGx : Integrable (fun x => (‖zf x‖ ^ 2 + R * intervalRegEnvelope zf ylf yuf x) * |g x|)
      P := (memLp_of_fintype_discrete _ 1).integrable le_rfl
  let cv₀ : LInf (intervalRegClass zf ylf yuf B) :=
    ⟨fun f => cl * ∫ x, (f : Fin 4 → ℝ) x * g x ∂P, memℓp_infty_iff.2
      ⟨|cl| * ∫ x, (‖zf x‖ ^ 2 + R * intervalRegEnvelope zf ylf yuf x) * |g x| ∂P, by
        rintro _ ⟨f, rfl⟩
        show ‖cl * ∫ x, (f : Fin 4 → ℝ) x * g x ∂P‖ ≤ _
        rw [norm_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hGx
          (Eventually.of_forall fun x => ?_)) (abs_nonneg cl)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hG f f.2 x) (abs_nonneg _)⟩⟩
  set θ' := A cv₀ with hθ'def
  have hci : ∀ x, Continuous fun b : EuclideanSpace ℝ (Fin 2) =>
      intervalRegIntegrand zf ylf yuf b x := fun x => by
    unfold intervalRegIntegrand
    exact ((continuous_id.inner continuous_const).mul continuous_const).add
      (((continuous_id.inner continuous_const).max continuous_const).mul continuous_const)
  have hcont : Continuous fun b : EuclideanSpace ℝ (Fin 2) =>
      cl * ∫ x, intervalRegIntegrand zf ylf yuf b x * g x ∂P := by
    have e : (fun b : EuclideanSpace ℝ (Fin 2) =>
        cl * ∫ x, intervalRegIntegrand zf ylf yuf b x * g x ∂P) = fun b =>
        cl * ((intervalRegIntegrand zf ylf yuf b 0 * g 0 + intervalRegIntegrand zf ylf yuf b 1 * g 1
          + intervalRegIntegrand zf ylf yuf b 2 * g 2 + intervalRegIntegrand zf ylf yuf b 3 * g 3)
          / 4) := funext fun b => by rw [hP, integral_intervalRegKinkLaw]
    rw [e]
    have h0 := hci 0
    have h1 := hci 1
    have h2 := hci 2
    have h3 := hci 3
    fun_prop
  have hθ' : θ' ∈ ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).prod
      (evalContSubmodule (linfEval ℝ B) B (intervalRegCoef (regGram zf P) p)) :
        Set (EuclideanSpace ℝ (Fin 2) × LInf B)) := by
    refine Submodule.mem_prod.2 ⟨Submodule.mem_top, ?_⟩
    show ContinuousWithinAt (fun b => linfEval ℝ B b θ'.2) B _
    refine hcont.continuousWithinAt.congr (fun b hb => ?_) ?_
    · rw [linfEval_apply_of_mem hb]; rfl
    · rw [linfEval_apply_of_mem (interior_subset hb₀)]; rfl
  have hpd : ∀ cv : LInf (intervalRegClass zf ylf yuf B),
      (∀ f : intervalRegClass zf ylf yuf B, cv f = cl * ∫ x, (f : Fin 4 → ℝ) x * g x ∂P) →
        A cv = θ' := by
    intro cv hcv
    rw [hθ'def]
    congr 1
    ext f
    exact hcv f
  -- the two elements of the class that carry the limit
  set fb : intervalRegClass zf ylf yuf B := ⟨_, intervalRegIntegrand_mem_intervalRegClass hpB⟩
    with hfb
  set fX : intervalRegClass zf ylf yuf B := ⟨_, regProd_mem_intervalRegClass 0 1⟩ with hfX
  have hfbv : ∀ x, (fb : Fin 4 → ℝ) x = 0 := fun x => intervalRegIntegrand_intervalRegKink x
  have hfXv : ∀ x, (fX : Fin 4 → ℝ) x = intervalRegKinkX x := fun x => by
    show zf x 0 * zf x 1 = _
    rw [hzfdef, intervalRegKinkRegressor_zero, intervalRegKinkRegressor_one, one_mul]
  set φ' := intervalRegFullDeriv P zf ylf yuf B (intervalRegCoef (regGram zf P) p) with hφ'def
  have hφ'c : Continuous φ' := continuous_intervalRegFullDeriv hzf.aestronglyMeasurable
    hylf.aestronglyMeasurable hyuf.aestronglyMeasurable hw B _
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
  have hcvfb : cv₀ fb = 0 := by
    show cl * ∫ x, (fb : Fin 4 → ℝ) x * g x ∂P = 0
    simp [hfbv]
  have hcvfX : cv₀ fX = -cl := by
    show cl * ∫ x, (fX : Fin 4 → ℝ) x * g x ∂P = -cl
    simp_rw [hfXv, hgdef, intervalRegKinkScore]
    rw [hP, integral_intervalRegKinkLaw]
    simp only [intervalRegKinkX]
    simp
    ring
  have hshiftA : ∀ z, φ' (A z + θ') = max (-z fX + cl) 0 + z fb := by
    intro z
    rw [hθ'def, ← map_add, hφ'A]
    show (z fb + cv₀ fb) + max (-(z fX + cv₀ fX)) 0 = _
    rw [hcvfb, hcvfX]
    ring_nf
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
  -- `𝔾(f_b) − 𝔾(X) ∼ N(0, 1)`
  have hg : ν.map (fun z => z fb - z fX) = gaussianReal 0 1 := by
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
    exact hg
  have hmeas : Measurable fun z : LInf (intervalRegClass zf ylf yuf B) => z fb - z fX :=
    (continuous_apply_linf fb).measurable.sub (continuous_apply_linf fX).measurable
  -- the null limit law (for the critical value) and the local limit law
  have hlaw : (ν.map A).map φ' = (gaussianReal 0 1).map fun h => max h 0 := by
    rw [Measure.map_map hφ'c.measurable A.continuous.measurable]
    have hmax : Measurable fun h : ℝ => max h 0 := measurable_id.max measurable_const
    rw [← hg, Measure.map_map hmax hmeas]
    refine Measure.map_congr ?_
    filter_upwards [hz0] with z hz
    simp only [Function.comp_apply]
    refine (hφ'A z).trans ?_
    rw [hz, zero_add, zero_sub]
  have hshift : ((ν.map A).map fun h => φ' (h + θ')) =
      (gaussianReal 0 1).map fun h => max (h + cl) 0 := by
    have hm : Measurable fun h => φ' (h + θ') :=
      (hφ'c.comp (continuous_id.add continuous_const)).measurable
    rw [Measure.map_map hm A.continuous.measurable]
    have hmax : Measurable fun h : ℝ => max (h + cl) 0 :=
      (measurable_id.add_const cl).max measurable_const
    rw [← hg, Measure.map_map hmax hmeas]
    refine Measure.map_congr ?_
    filter_upwards [hz0] with z hz
    simp only [Function.comp_apply]
    rw [hshiftA z, hz, add_zero, zero_sub]
  have hq : ∀ ε : ℝ, 0 < ε →
      ((ν.map A).map φ').real (Iic (c - ε)) < 1 - (1 - (gaussianReal 0 1).real (Iic c)) ∧
      1 - (1 - (gaussianReal 0 1).real (Iic c)) < ((ν.map A).map φ').real (Iic (c + ε)) := by
    rw [hlaw]
    exact measureReal_map_max_zero_gaussianReal_Iic hc (by ring)
  have key := intervalRegression_rejection_local_efron (P := P) (zf := zf) (ylf := ylf)
    (yuf := yuf) (B := B) hzf hylf hyuf hZ4 hw2 hS hB p hb₀ hφ0 (Pt := intervalRegKinkPath)
    (g := g) Measurable.of_discrete (differentiableInQuadraticMeanPath_fintypeTiltPath P g)
    (fintypeTiltPath_zero P g) cl hBd hν hθ' hpd tendsto_sqrt_sqrt_atTop
    tendsto_sqrt_sqrt_div_sqrt hq
  rw [hshift] at key
  have hM : ((gaussianReal 0 1).map fun h : ℝ => max (h + cl) 0) {c} = 0 :=
    map_max_add_gaussianReal_singleton hc cl
  have hIci : ((gaussianReal 0 1).map fun h : ℝ => max (h + cl) 0) (Ici c) =
      ((gaussianReal 0 1).map fun h : ℝ => max (h + cl) 0) (Ioi c) :=
    measure_congr (Ioi_ae_eq_Ici' hM).symm
  rw [hIci, map_max_add_gaussianReal_Ioi hc cl] at key
  exact tendsto_of_le_liminf_of_limsup_le key.1 key.2

/-- **Local size and power at the kink**: the limit `1 − Φ(c − λ)` of the rejection probability
in `intervalRegression_tendsto_rejection_kink_local_efron` is at most the nominal level
`α = 1 − Φ(c)` exactly when `λ ≤ 0`, i.e. exactly along the local paths with `φ'(θ') = 0`. -/
theorem intervalRegression_tendsto_rejection_kink_local_efron_le_iff {c cl : ℝ} :
    ENNReal.ofReal (1 - (gaussianReal 0 1).real (Iic (c - cl))) ≤
      ENNReal.ofReal (1 - (gaussianReal 0 1).real (Iic c)) ↔ cl ≤ 0 := by
  constructor
  · intro h
    by_contra hpos
    push Not at hpos
    have hlt := measureReal_gaussianReal_Iic_lt (show c - cl < c by linarith)
    have h1 : 0 ≤ 1 - (gaussianReal 0 1).real (Iic c) := sub_nonneg.2 measureReal_le_one
    rw [ENNReal.ofReal_le_ofReal_iff h1] at h
    linarith
  · intro h
    apply ENNReal.ofReal_le_ofReal
    have := measureReal_mono (μ := gaussianReal 0 1)
      (Iic_subset_Iic.2 (show c ≤ c - cl by linarith))
    linarith

end KinkLocal

end EmpiricalProcess
