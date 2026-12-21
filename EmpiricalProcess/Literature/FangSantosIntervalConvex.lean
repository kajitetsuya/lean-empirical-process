/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosIntervalLinear

/-!
# Fang and Santos (2019): Corollary 3.2 for Example 2.2

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Corollary 3.2 (p. 396) for the interval outcome regression of Example 2.2
(pp. 382, 385, 392), as stated in Example 2.2 (cont.) of Section 3.4.3 (p. 397): "It is
straightforward to verify that `φ'`, as characterized in (15), is convex and therefore
Corollary 3.2 provides us with a test of (31) that delivers local size control."

## Main results

* `convexOn_maxZeroDeriv` — the derivative (12) of `max{·, 0}` is convex at every point.
* `convexOn_intervalRegDeriv`, `convexOn_intervalRegFullDeriv` — **convexity of the derivative
  (15)** on all of `ℝ^{d_z} × ℓ^∞(B)` (in fact on `F × ℓ^∞(B)` for any real inner product space
  `F`), under `Y_l ≤ Y_u` almost surely and the integrability `E[‖Z‖(|Y_l| + |Y_u − Y_l|)] < ∞`.
  The paper leaves the verification to the reader; it uses `Y_u − Y_l ≥ 0`, which holds in the
  model (`Y_l ≤ Y ≤ Y_u`, p. 382).
* `intervalRegression_limsup_rejection_local_le_efron` — **Corollary 3.2 for Example 2.2** with
  the hypotheses of Theorem 3.3 derived as in `intervalRegression_rejection_local_efron`
  (Assumption S.2 in a weaker form, the path (29), the Efron bootstrap, the derivative estimator
  (28)): the test of (31) that rejects when `√n φ(θ̂_n)` exceeds the bootstrap `1 − α` quantile
  has asymptotic local size at most `α`.
* `intervalRegression_limsup_rejection_local_le_efron_example` — non-vacuity, in the design of
  `intervalRegression_rejection_local_efron_example`.

## Generality and deviations

* Gaussianity of `G₀` (an assumption of Corollary 3.2, true here) is not used; the continuity of
  the cdf of `φ'(G₀)` at the critical level `c`, which the paper obtains from Gaussianity and
  convexity, is the hypothesis `hcont`, and the quantile condition `hq` is that of Theorem 3.3.
* The null is required along some sequence `θ_n` with `√n(θ_n − θ₀) → θ'`, `φ(θ_n) ≤ 0`
  eventually, where `θ'` is the local drift fixed by the pathwise-derivative condition `hpd`.
  The paper's `θ(P_{λ/√n})` is such a sequence whenever Assumption 5 (i) holds; the conclusion
  does not involve the sequence (only `φ'(θ') ≤ 0` is used, the paper's footnote 10).
* The homogeneity `φ'(2h) = 2φ'(h)` needed by `HadamardDirDiff.limsup_rejection_local_le` is
  derived from the Hadamard directional differentiability (`HadamardDirDiff.map_smul_of_pos`).
* The non-vacuity example has `Y_l = Y_u`, so the derivative is linear there: it exercises the
  derivation of every hypothesis, not the kink of (15). An instance with
  `P(b₀'Z = 0, Y_l < Y_u) > 0` and a non-degenerate limit law of `φ'(G₀)` is
  `intervalRegression_tendsto_rejection_kink_efron` in `Literature/FangSantosIntervalKink.lean`
  (Theorem 3.3 under the null (`λ = 0`), whose limit there is exactly `α`).

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open ZEstimator (linfEval evalContSubmodule linfEval_apply_of_mem norm_linfEval_le)
open scoped ENNReal NNReal

section Convexity

/-- The derivative (12) of `max{·, 0}` (Fang and Santos (2019), p. 384) at any `c` is
convex: it is `h`, `max{h, 0}` or `0`. -/
theorem convexOn_maxZeroDeriv (c : ℝ) : ConvexOn ℝ univ (maxZeroDeriv c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  simp only [smul_eq_mul, maxZeroDeriv]
  split_ifs
  · exact le_rfl
  · refine max_le ?_ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  · simp

variable {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {P : Measure Ω} {Z : Ω → F} {Yl Yu : Ω → ℝ}

omit [MeasurableSpace Ω] in
/-- Pointwise convexity of the integrand of (15) when `Y_l ≤ Y_u`. -/
theorem intervalRegDerivIntegrand_combo_le (b₀ : F) {ω : Ω} (hω : Yl ω ≤ Yu ω) (x y : F)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    intervalRegDerivIntegrand Z Yl Yu b₀ (a • x + b • y) ω ≤
      a * intervalRegDerivIntegrand Z Yl Yu b₀ x ω +
        b * intervalRegDerivIntegrand Z Yl Yu b₀ y ω := by
  unfold intervalRegDerivIntegrand
  have hi : inner ℝ (a • x + b • y) (Z ω) = a * inner ℝ x (Z ω) + b * inner ℝ y (Z ω) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hτ := (convexOn_maxZeroDeriv (inner ℝ b₀ (Z ω))).2 (mem_univ (inner ℝ x (Z ω)))
    (mem_univ (inner ℝ y (Z ω))) ha hb hab
  simp only [smul_eq_mul] at hτ
  rw [hi]
  have hd : 0 ≤ Yu ω - Yl ω := sub_nonneg.2 hω
  nlinarith [mul_le_mul_of_nonneg_right hτ hd]

variable (hZ : AEStronglyMeasurable Z P) (hYl : AEStronglyMeasurable Yl P)
  (hYu : AEStronglyMeasurable Yu P) (hw : Integrable (intervalRegEnvelope Z Yl Yu) P)
include hZ hYl hYu hw

/-- The `h_b` part of the derivative (15) of Example 2.2 (Fang and Santos (2019), p. 385),
`h ↦ E[h'Z Y_l + maxZeroDeriv(b₀'Z)(h'Z)(Y_u − Y_l)]`, is convex when `Y_l ≤ Y_u` a.s. -/
theorem convexOn_intervalRegDeriv (hYlu : ∀ᵐ ω ∂P, Yl ω ≤ Yu ω) (b₀ : F) :
    ConvexOn ℝ univ (intervalRegDeriv P Z Yl Yu b₀) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hint := integrable_intervalRegDerivIntegrand hZ hYl hYu hw b₀
  simp only [smul_eq_mul, intervalRegDeriv]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint x).const_mul a) ((hint y).const_mul b)]
  refine integral_mono_ae (hint _) (((hint x).const_mul a).add ((hint y).const_mul b)) ?_
  filter_upwards [hYlu] with ω hω
  exact intervalRegDerivIntegrand_combo_le b₀ hω x y ha hb hab

/-- **Convexity of the derivative (15)** (Fang and Santos (2019), Example 2.2 (cont.), p. 397:
"It is straightforward to verify that `φ'`, as characterized in (15), is convex"), on all of
`F × ℓ^∞(B)`, under `Y_l ≤ Y_u` a.s. -/
theorem convexOn_intervalRegFullDeriv (hYlu : ∀ᵐ ω ∂P, Yl ω ≤ Yu ω) (B : Set F) (b₀ : F) :
    ConvexOn ℝ univ (intervalRegFullDeriv P Z Yl Yu B b₀) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := (convexOn_intervalRegDeriv hZ hYl hYu hw hYlu b₀).2 (mem_univ x.1) (mem_univ y.1)
    ha hb hab
  simp only [smul_eq_mul] at h ⊢
  simp only [intervalRegFullDeriv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    map_add, map_smul, smul_eq_mul]
  linarith

end Convexity

section Corollary32

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {d : ℕ}
  {zf : 𝒳 → EuclideanSpace ℝ (Fin d)} {ylf yuf : 𝒳 → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}

/-- **Corollary 3.2 of Fang and Santos (2019) for Example 2.2** (p. 396; p. 397: "`φ'`, as
characterized in (15), is convex and therefore Corollary 3.2 provides us with a test of (31)
that delivers local size control"; Supplementary Appendix Assumption S.2 and Lemmas S.4.3–S.4.4,
pp. 29–34). Data, estimator, bootstrap, derivative estimator (28) and hypotheses as in
`intervalRegression_rejection_local_efron` (Assumption S.2 (i)–(iii) in the weaker form
`E‖Z‖⁴ < ∞`, `E[‖Z‖²(|Y_l| + |Y_u − Y_l|)²] < ∞`, `E[ZZ']` invertible, `B` bounded with
`b₀ = (E[ZZ'])⁻¹p` interior; `φ(θ₀) = 0`; the path (29) with drift `θ'`; `κ_n → ∞`,
`κ_n/√n → 0`; the quantile condition at `c`), together with `Y_l ≤ Y_u` a.s. (for the convexity
of (15)), local parameters in the null `φ(θ_n) ≤ 0` with `√n(θ_n − θ₀) → θ'`, and continuity of
the cdf of `φ'(A(𝔾))` at `c`. Conclusion: `limsup P_{λ/√n}ⁿ(√n φ(θ̂_n) > ĉ_n) ≤ α`. -/
theorem intervalRegression_limsup_rejection_local_le_efron [NeZero d]
    [MeasurableSpace (EuclideanSpace ℝ (Fin d) × LInf B)]
    [BorelSpace (EuclideanSpace ℝ (Fin d) × LInf B)]
    (hzf : Measurable zf) (hylf : Measurable ylf) (hyuf : Measurable yuf)
    (hZ4 : MemLp (fun x => ‖zf x‖ ^ 2) 2 P) (hw2 : MemLp (intervalRegEnvelope zf ylf yuf) 2 P)
    (hYlu : ∀ᵐ x ∂P, ylf x ≤ yuf x)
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
    {θs : ℕ → EuclideanSpace ℝ (Fin d) × LInf B}
    (hnull : ∀ᶠ n in atTop, linfEval ℝ B (θs n).1 (θs n).2 ≤ 0)
    (hlim : Tendsto (fun n : ℕ => Real.sqrt n • (θs n - (intervalRegCoef (regGram zf P) p,
      intervalRegCritLInf P zf ylf yuf B hB (hw2.integrable one_le_two)))) atTop (𝓝 θ'))
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop)
    (hκr : Tendsto (fun n => κ n / Real.sqrt n) atTop (𝓝 0)) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε →
      ((ν.map (intervalRegLinear zf ylf yuf B (regGram zf P) p)).map
        (intervalRegFullDeriv P zf ylf yuf B (intervalRegCoef (regGram zf P) p))).real
          (Iic (c - ε)) < 1 - α ∧
      1 - α < ((ν.map (intervalRegLinear zf ylf yuf B (regGram zf P) p)).map
        (intervalRegFullDeriv P zf ylf yuf B (intervalRegCoef (regGram zf P) p))).real
          (Iic (c + ε)))
    (hcont : ((ν.map (intervalRegLinear zf ylf yuf B (regGram zf P) p)).map
        (intervalRegFullDeriv P zf ylf yuf B (intervalRegCoef (regGram zf P) p))) {c} = 0) :
    limsup (fun n => (Measure.pi fun _ : Fin n => Pt (cl / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          intervalRegDerivEst (finSeqExtend fun i => zf (y i))
            (finSeqExtend fun i => ylf (y i)) (finSeqExtend fun i => yuf (y i)) B n (κ n)
            (Real.sqrt n) (intervalRegCoef (regSampleGram zf y) p)
            (Real.sqrt n • (intervalRegEstimator zf ylf yuf B hB p (y ∘ I) -
              intervalRegEstimator zf ylf yuf B hB p y))).real (Iic x)) (1 - α) <
          Real.sqrt n * linfEval ℝ B (intervalRegEstimator zf ylf yuf B hB p y).1
            (intervalRegEstimator zf ylf yuf B hB p y).2}) atTop ≤ ENNReal.ofReal α := by
  set b₀ := intervalRegCoef (regGram zf P) p with hb₀def
  have hw : Integrable (intervalRegEnvelope zf ylf yuf) P := hw2.integrable one_le_two
  set A := intervalRegLinear zf ylf yuf B (regGram zf P) p with hA
  have hD : IsDonsker P (intervalRegClass zf ylf yuf B) :=
    isDonsker_intervalRegClass hzf hylf hyuf hZ4 hw2 hB
  obtain ⟨R, hR0, hG⟩ := exists_envelope_intervalRegClass (zf := zf) (ylf := ylf) (yuf := yuf)
    hB
  have hGi : Integrable (fun x => ‖zf x‖ ^ 2 + R * intervalRegEnvelope zf ylf yuf x) P :=
    (hZ4.integrable one_le_two).add (hw.const_mul R)
  have hpm := isPointwiseMeasurable_intervalRegClass (B := B) hzf hylf hyuf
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
  have hcpt := exists_isCompact_map_intervalRegLinear_compl_le hzf hylf hyuf hw2 hD hBd hν
    (interior_subset hb₀) (regGram zf P) p
  have hcptθ := exists_isCompact_map_add_compl_le (fun x hx => Submodule.add_mem _ hx hθ') hcpt
  -- convexity (p. 397) and positive homogeneity of the derivative (15)
  have hcvx := (convexOn_intervalRegFullDeriv hzf.aestronglyMeasurable
    hylf.aestronglyMeasurable hyuf.aestronglyMeasurable hw hYlu B b₀).subset (subset_univ _)
    (Submodule.convex ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))).prod
      (evalContSubmodule (linfEval ℝ B) B b₀)))
  have hhom : ∀ x ∈ ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))).prod
      (evalContSubmodule (linfEval ℝ B) B b₀) : Set (EuclideanSpace ℝ (Fin d) × LInf B)),
      intervalRegFullDeriv P zf ylf yuf B b₀ ((2 : ℝ) • x) =
        2 * intervalRegFullDeriv P zf ylf yuf B b₀ x := fun x hx => by
    have := hφ.map_smul_of_pos two_pos hx (Submodule.smul_mem _ 2 hx)
      (Eventually.of_forall fun _ => trivial)
    rwa [smul_eq_mul] at this
  exact hφ.limsup_rejection_local_le_of_qmdPath_of_empProcLInf hφ' hφ00 hgm hpath hP0 cl hD
    (fun f hf => (hpm.1 f hf)) (M := ∫ x, (‖zf x‖ ^ 2 + R * intervalRegEnvelope zf ylf yuf x) ∂P)
    (fun f hf => abs_integral_le_integral_of_envelope hGi hG hf) hBd hν A
    tendsto_sqrt_natCast_atTop hθ' (Eventually.of_forall fun _ => trivial) hnull hlim hpd
    (fun _ _ => trivial) hlin hcpt hcptθ
    (W := fun n => Fin n → Fin n) (ξ := fun n => unifLaw (id : (Fin n → Fin n) → _))
    (Gs := fun n y I => Real.sqrt n • (intervalRegEstimator zf ylf yuf B hB p (y ∘ I) -
      intervalRegEstimator zf ylf yuf B hB p y))
    (φh := fun n y h => intervalRegDerivEst (finSeqExtend fun i => zf (y i))
      (finSeqExtend fun i => ylf (y i)) (finSeqExtend fun i => yuf (y i)) B n (κ n)
      (Real.sqrt n) (intervalRegCoef (regSampleGram zf y) p) h)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (tendsto_measure_dBL_intervalRegEstimator_efron hD hpm hG hB hS p hBd hν)
    (derivEstConsistent_intervalRegDerivEst_pi hzf hylf hyuf hw hb₀ hO hκ hκr) hq hcont hcvx hhom

end Corollary32

section Example

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

/-- **Non-vacuity of `intervalRegression_limsup_rejection_local_le_efron`** (Corollary 3.2 for
Example 2.2): the design of `intervalRegression_rejection_local_efron_example` (`x ∼ N(λ/√n, 1)`,
`Z = x ∈ ℝ¹`, `Y_l = Y_u = 1`, `p = 1`, `B = [−2, 2]`, `κ_n = n^{1/4}`, `α = 1 − Φ(1)`) with
`λ ≤ 0`, where the null `φ(θ) ≤ 0` holds along `θ₀ + n^{-1/2}θ'` (`φ(θ₀ + n^{-1/2}θ')` has the
sign of `λ`): the asymptotic local size is at most `α`. The derivative is linear in this design
(the identified set is a point), so the kink of (15) is not exercised. -/
theorem intervalRegression_limsup_rejection_local_le_efron_example {cl : ℝ} (hcl : cl ≤ 0) :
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
      ENNReal.ofReal (1 - (gaussianReal 0 1).real (Iic 1)) := by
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
  have hcont : ((ν.map A).map φ') {1} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [hlaw]; exact measure_singleton 1
  set θ₀ : EuclideanSpace ℝ (Fin 1) × LInf B :=
    (intervalRegCoef (regGram zf P) p, intervalRegCritLInf P zf ylf ylf B hB hw) with hθ₀
  have hbn : Tendsto (fun n : ℕ => intervalRegCoef (regGram zf P) p + (Real.sqrt n)⁻¹ • θ'.1)
      atTop (𝓝 (intervalRegCoef (regGram zf P) p)) := by
    have := tendsto_const_nhds (x := intervalRegCoef (regGram zf P) p) |>.add
      ((tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop).smul_const θ'.1)
    simpa only [zero_smul, add_zero, Function.comp_def] using this
  have hb0 : Tendsto (fun n : ℕ => (intervalRegCoef (regGram zf P) p + (Real.sqrt n)⁻¹ • θ'.1) 0)
      atTop (𝓝 1) := by
    have hc : Continuous fun b : EuclideanSpace ℝ (Fin 1) => b 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    have e1 : (intervalRegCoef (regGram zf P) p) 0 = 1 := by rw [hcoef, hp0]
    have := (hc.tendsto _).comp hbn
    rw [e1] at this
    exact this
  have hnull : ∀ᶠ n : ℕ in atTop,
      linfEval ℝ B (θ₀ + (Real.sqrt n)⁻¹ • θ').1 (θ₀ + (Real.sqrt n)⁻¹ • θ').2 ≤ 0 := by
    filter_upwards [hbn.eventually (isOpen_interior.mem_nhds hb₀),
      hb0.eventually (eventually_gt_nhds one_pos)] with n hn hn0
    have hnB := interior_subset hn
    have hv : linfEval ℝ B (intervalRegCoef (regGram zf P) p + (Real.sqrt n)⁻¹ • θ'.1) θ'.2 =
        cl * (intervalRegCoef (regGram zf P) p + (Real.sqrt n)⁻¹ • θ'.1) 0 := by
      rw [linfEval_apply_of_mem hnB]; exact hcvb _ hnB
    simp only [hθ₀, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul,
      smul_eq_mul]
    rw [linfEval_intervalRegCritLInf hB hw hnB, hint, zero_add, hv]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Real.sqrt_nonneg _))
      (mul_nonpos_of_nonpos_of_nonneg hcl hn0.le)
  exact intervalRegression_limsup_rejection_local_le_efron (P := P) (zf := zf) (ylf := ylf)
    (yuf := ylf) (B := B) hzf hylf hylf hZ4 hw2 (Eventually.of_forall fun _ => le_rfl) hS hB p
    hb₀ hφ0 (Pt := gaussShift) measurable_id differentiableInQuadraticMeanPath_gaussShift
    gaussShift_zero cl hBd hν hθ' hpd (θs := fun n => θ₀ + (Real.sqrt n)⁻¹ • θ') hnull
    (tendsto_sqrt_smul_add_inv_sqrt_smul_sub θ₀ θ') tendsto_sqrt_sqrt_atTop
    tendsto_sqrt_sqrt_div_sqrt hq hcont

end Example

end EmpiricalProcess
