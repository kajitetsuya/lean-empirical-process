/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBootstrapA10

/-!
# Cattaneo, Jansson and Nagasawa (2020): display (10) from Condition CRA, and Lemma A.10

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, and its Supplemental Material (online appendix;
Lemmas A.2, A.5, A.9–A.10 on pp. 2, 5, 8–11). Condition CRA is stated on p. 2209.

`EmpiricalProcess.Literature.CubeRootBootstrapA10` proves Theorem 1, display (10), for the
nonparametric bootstrap under two further hypotheses: stationarity of the increments of the
Gaussian limit `𝒢₀` (`hstat`) and `sup_{‖v‖ ≤ R} |Ĝₙ(v) + Qₙ(v)| = o_P(√n)` (`hGQ`). Here both
are derived from Condition CRA, and Lemma A.10 is obtained in the paper's unconditional form.

## Main declarations

* `LocallyUniformCovariance`: the covariance display of Condition CRA (iv), locally uniform in
  `θ`.
* `map_shiftIncr_eq_of_covariance`: a tight law on `ℓ^∞(K')` with centred Gaussian
  finite-dimensional laws of kernel `C₀` has stationary increments (in law, on `ℓ^∞(K)`) when
  `C₀(u + s, u + t) − C₀(u + s, u) − C₀(u, u + t) + C₀(u, u) = C₀(s, t)`; finite-dimensional laws
  determine tight laws (van der Vaart and Wellner (2023), Lemma 1.5.3).
* `covariance_shift_eq_of_locallyUniformCovariance`: that identity from Condition CRA (iv);
  `posSemidef_of_CRA`: positive semidefiniteness of `C₀`.
* `tendsto_measure_abs_localize_sampleMean_gt_of_CRA`: `sup_{‖v‖ ≤ R}|Ĝₙ(v) + Qₙ(v)| = o_P(√n)`
  from Lemmas A.4–A.5 and boundedness of `Qₙ` on balls (`exists_eventually_abs_localize_le_of_CRA`,
  from Lemma A.2 under Condition CRA (ii)).
* `condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance`:
  **Theorem 1, display (10)**, for the nonparametric bootstrap, without `hstat` and `hGQ`.
* `condWeakConvOuterProb_bootLocProc_of_CRA_of_locallyUniformCovariance`: Lemmas A.9–A.10 in the
  conditional form, without `hstat` and `hGQ`.
* `exists_tendsto_measure_condModulus_bootLocProc_of_CRA` and
  `tendsto_measure_prod_modulus_bootLocProc_of_CRA`: **Lemma A.10**, stochastic equicontinuity of
  the bootstrap process, conditionally on the data and in the paper's unconditional form.

## Route compared with the paper

The paper obtains the covariance of the bootstrap process at `θ̂ₙ` directly from the local
uniformity in `θ` of Condition CRA (iv) (proof of Lemma A.9, pp. 8–9). The formal proof of
Lemmas A.9–A.10 (`condWeakConvOuterProb_bootLocProc_of_CRA`) instead recentres the bootstrap
process from `θ₀` to `θ̂ₙ`, which needs the increments of `𝒢₀` to be stationary in law. That
stationarity is the covariance identity above, derived here from the same local uniformity along
`θₙ = θ₀ + u/rₙ` with `δₙ = (‖u‖ + 1)/rₙ`, which also gives the homogeneity
`C₀(s/c, t/c) = C₀(s, t)/c`. Lemma A.9 takes `hGQ` as a hypothesis; the paper does not derive
it separately, but it is implicit in the proof of Theorem 1 (Lemma A.2 and Lemmas A.4–A.5 give
`Ĝₙ + Qₙ = O_P(1)` on compacta). Here it is derived that way, from `Ĝₙ ⇝ 𝒢₀` in `ℓ^∞` of balls
(Lemmas A.4–A.5) and Lemma A.2.

The paper proves Lemma A.10 directly, by the argument of Kim and Pollard (1990), Lemma 4.6, with
Pollard's maximal inequality applied to the bootstrap sample, under Conditions CRA (iii), (v) and
`rₙ(θ̂ₙ − θ₀) = O_P(1)`. Here it is derived from the conditional weak convergence of the
bootstrap process (Lemmas A.9–A.10 in the conditional form) and the equicontinuity of the limit
(from Lemma A.5 and the portmanteau theorem), through a bounded Lipschitz function of the
oscillation; the unconditional form then follows by Fubini's theorem.

## Hypotheses and deviations

* Condition CRA (iv) enters through `LocallyUniformCovariance`, with `δₙ > 0` and `δₙ = O(rₙ⁻¹)`
  required for large `n` only (equivalent, since the conclusion concerns large `n`). Its
  positivity condition `C₀(s, s) + C₀(t, t) − 2C₀(s, t) > 0` is not used.
* `H̃ₙ →_P H` for any `H` with `2κ‖h‖² ≤ H(h, h)` (the paper: `H = H₀`).
* Lemma A.10 here uses more than the paper's hypotheses: Conditions CRA (ii) and (iv) and a limit
  `𝒢₀` with tight laws on compacta and centred Gaussian marginals (all present in Theorem 1), and,
  for the unconditional form, measurability of the joint events (`hmodm`), which the paper leaves
  implicit. It needs no bootstrap maximal inequality.
* Literature inputs that remain explicit hypotheses are those of
  `condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid`: Pollard's maximal inequality for the
  bootstrap process (D. Pollard, *Asymptotics via empirical processes*, Statist. Sci. 4 (1989),
  341–354, Theorem 4.2) as `hmax0`, `hmax`, and the consistency, rate, Hessian, near-maximization,
  measurability and argmax conditions listed there.

## Not formalized

* A hypothesis-free nondegenerate example in this file: the examples here are degenerate (zero
  criterion); such an example is provided elsewhere, see below.
  Display (10) for empirical risk minimization from primitive conditions is
  `condWeakConvOuterProb_ermBootstrap_argmax`; in its concrete instance
  `condWeakConvOuterProb_ermExample_bootstrap_argmax`
  (`EmpiricalProcess.Literature.CubeRootExamplesBootstrap`) all non-literature hypotheses except
  the data model are discharged, and
  `condWeakConvOuterProb_ermExample_bootstrap_argmax_of_pollard`
  (`EmpiricalProcess.Literature.CubeRootExamplesBootstrapBM`) also constructs the limit process,
  leaving only Pollard's maximal inequality. That inequality is proved in
  `exists_pollard_ermCrit` (`EmpiricalProcess.Literature.CubeRootPollard`), and
  `condWeakConvOuterProb_ermExample_bootstrap_argmax_unconditional` there is display (10) for
  `ermExample` with no hypotheses.
* Lemma A.10 from the paper's hypotheses alone (Conditions CRA (iii), (v) and the rate).
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### Stationary increments of the Gaussian limit -/

section GaussianShift

open Matrix

/-- A measure on `ℓ^∞(T)` with one finite-dimensional law a probability measure is a probability
measure. -/
theorem isProbabilityMeasure_of_map_coordVec {T : Type*} {ν : Measure (LInf T)} {k : ℕ}
    (c : Fin k → T) [IsProbabilityMeasure (ν.map (coordVec c))] : IsProbabilityMeasure ν := by
  constructor
  have h := measure_univ (μ := ν.map (coordVec c))
  rwa [Measure.map_apply (continuous_coordVec c).measurable MeasurableSet.univ,
    preimage_univ] at h

/-- The image of a centred Gaussian law under a linear map of `ℝ^ι` to `ℝ^κ`:
`N(0, S) ∘ (v ↦ A v)⁻¹ = N(0, A S Aᵀ)`, for positive semidefinite `S`. -/
-- Local copy of `map_multivariateGaussian_mulVec` (Statistics/IndependenceBootstrapZ).
private theorem map_multivariateGaussian_mulVec' {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (A : Matrix κ ι ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) C).map
        (fun v => (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ κ)) =
      multivariateGaussian 0 (A * C * Aᵀ) := by
  have hC' : (A * C * Aᵀ).PosSemidef := by
    have := hC.mul_mul_conjTranspose_same A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hm : Continuous fun v : EuclideanSpace ℝ ι =>
      (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ κ) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian hC', charFun_apply, integral_map hm.aemeasurable
    (by fun_prop)]
  have hin : ∀ v : EuclideanSpace ℝ ι,
      inner ℝ (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ κ) t =
        inner ℝ v (WithLp.toLp 2 (Aᵀ *ᵥ t.ofLp) : EuclideanSpace ℝ ι) := fun v => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
  simp_rw [hin]
  rw [← charFun_apply, charFun_multivariateGaussian hC]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec t.ofLp A]

variable {E : Type*} [NormedAddCommGroup E]

/-- **Stationary increments of a tight centred Gaussian process from its covariance kernel.**
Let `ν'` and `ν` be laws on `ℓ^∞(K')` and `ℓ^∞(K)` that are tight (concentrated up to `ε` on a
compact set, for every `ε > 0`) and whose finite-dimensional laws are the centred Gaussian laws
`N(0, (C₀(sⱼ, sₗ))ⱼₗ)` of one kernel `C₀` with positive semidefinite matrices. If `u ∈ K'`,
`u + K ⊆ K'` and `C₀(u + s, u + t) − C₀(u + s, u) − C₀(u, u + t) + C₀(u, u) = C₀(s, t)` for
`s, t ∈ K`, then the law of the increment process `s ↦ z(u + s) − z(u)` under `ν'` is `ν`.

The proof: both laws are tight, and the finite-dimensional laws of the increment process are
linear images of those of `ν'`, hence centred Gaussian with the kernel of the left-hand side of
the identity; tight laws on `ℓ^∞` are determined by their finite-dimensional laws (van der Vaart
and Wellner (2023), Lemma 1.5.3, p. 34, `measure_eq_of_map_coordVec_eq_of_isTight`).

Non-vacuity: only a degenerate instance is given (`C₀ = 0`, point masses at `0`), through
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_locallyUniformCovariance_example`. For finite
`K'` a nondegenerate instance is a pushforward of a multivariate Gaussian law (tightness is then
automatic); for infinite `K'`, a tight Gaussian law on `ℓ^∞(K')` with the two-sided Brownian
kernel is constructed in
`exists_twoSidedBrownianMotion_limit` (`EmpiricalProcess.Probability.BrownianContinuous`). -/
theorem map_shiftIncr_eq_of_covariance {K K' : Set E} {u : E} (hu : u ∈ K')
    (hK : ∀ s ∈ K, u + s ∈ K') {C0 : E → E → ℝ}
    (hpsd : ∀ k (c : Fin k → E), (Matrix.of fun j l => C0 (c j) (c l)).PosSemidef)
    (hshift : ∀ s ∈ K, ∀ t ∈ K, C0 (u + s) (u + t) - C0 (u + s) u - C0 u (u + t) + C0 u u =
      C0 s t)
    {ν' : Measure (LInf K')} {ν : Measure (LInf K)}
    (h'tight : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K'), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν' C)
    (h'marg : ∀ k (c : Fin k → K'), ν'.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C)
    (hmarg : ∀ k (c : Fin k → K), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l))) :
    ν'.map (shiftIncr hu hK) = ν := by
  have h0' := h'marg 0 Fin.elim0
  have h0 := hmarg 0 Fin.elim0
  have : IsProbabilityMeasure (ν'.map (coordVec (Fin.elim0 : Fin 0 → K'))) := by
    rw [h0']; infer_instance
  have : IsProbabilityMeasure (ν.map (coordVec (Fin.elim0 : Fin 0 → K))) := by
    rw [h0]; infer_instance
  have := isProbabilityMeasure_of_map_coordVec (ν := ν') Fin.elim0
  have := isProbabilityMeasure_of_map_coordVec (ν := ν) Fin.elim0
  set Φ := shiftIncr hu hK with hΦdef
  have hΦ : Continuous Φ := (lipschitzWith_shiftIncr hu hK).continuous
  refine measure_eq_of_map_coordVec_eq_of_isTight (fun ε hε => ?_) htight fun k c => ?_
  · obtain ⟨C, hC, hνC⟩ := h'tight ε hε
    refine ⟨Φ '' C, hC.image hΦ, hνC.trans ?_⟩
    rw [Measure.map_apply hΦ.measurable (hC.image hΦ).isClosed.measurableSet]
    exact measure_mono (subset_preimage_image _ _)
  rw [Measure.map_map (continuous_coordVec c).measurable hΦ.measurable, hmarg k c]
  set c' : Fin (k + 1) → K' := Fin.snoc (α := fun _ => K')
    (fun j => (⟨u + c j, hK _ (c j).2⟩ : K')) ⟨u, hu⟩ with hc'
  set A : Matrix (Fin k) (Fin (k + 1)) ℝ := Matrix.of fun j a =>
    (if a = Fin.castSucc j then 1 else 0) - (if a = Fin.last k then 1 else 0) with hA
  have hL : Continuous fun v : EuclideanSpace ℝ (Fin (k + 1)) =>
      (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin k)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))
  have hcomp : coordVec c ∘ Φ =
      (fun v : EuclideanSpace ℝ (Fin (k + 1)) =>
        (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin k))) ∘ coordVec c' := by
    funext z
    ext j
    simp [coordVec, hΦdef, hA, hc', Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
      ite_mul]
  rw [hcomp, ← Measure.map_map hL.measurable (continuous_coordVec c').measurable, h'marg,
    map_multivariateGaussian_mulVec' (hpsd _ fun a => (c' a : E)) A]
  congr 1
  ext j l
  simp [Matrix.mul_apply, hA, hc', sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite]
  rw [← hshift _ (c j).2 _ (c l).2]
  ring

end GaussianShift

/-! ### The covariance kernel under Condition CRA (iv) -/

section Kernel

open Matrix

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The covariance display of Condition CRA (iv)** (p. 2209): for every `δₙ > 0` with
`δₙ = O(rₙ⁻¹)` and all `s, t`,
`sup_{θ ∈ Θ, ‖θ − θ₀‖ ≤ δₙ} |(qₙ/δₙ) E[(mₙ(z, θ + δₙs) − mₙ(z, θ))(mₙ(z, θ + δₙt) − mₙ(z, θ))]
− C₀(s, t)| → 0`. Positivity of `δₙ` and the bound `δₙ ≤ C/rₙ` are required for large `n` only,
which is equivalent since the conclusion concerns large `n`. The positivity condition of the paper
on `C₀` is not part of this definition. -/
def LocallyUniformCovariance (P : Measure 𝒳) (Θ : Set E) (θ0 : E) (r q : ℕ → ℝ)
    (m : ℕ → E → 𝒳 → ℝ) (C0 : E → E → ℝ) : Prop :=
  ∀ δ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < δ n) → (∃ C : ℝ, ∀ᶠ n in atTop, δ n ≤ C / r n) →
    ∀ s t : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ n →
      |q n / δ n * ∫ z, (m n (θ + δ n • s) z - m n θ z) * (m n (θ + δ n • t) z - m n θ z) ∂P -
        C0 s t| ≤ ε

-- Local copy of the private `eventually_add_inv_smul_mem_ball` (CubeRootBootstrapFidi).
private theorem eventually_add_inv_smul_mem_ball' {θ0 : E} {η : ℝ} (hη : 0 < η) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (s : E) : ∀ᶠ n in atTop, θ0 + (r n)⁻¹ • s ∈ ball θ0 η := by
  have h : Tendsto (fun n => ‖s‖ / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
  filter_upwards [h.eventually (gt_mem_nhds hη), hr.eventually_gt_atTop 0] with n hn hrn
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hrn, inv_mul_eq_div]
  exact hn

/-- The covariance display along points `θₙ` with `‖θₙ − θ₀‖ ≤ c/rₙ`, rescaled to the
increments `s/rₙ`: `(qₙrₙ/c) E[(mₙ(θₙ + a/rₙ) − mₙ(θₙ))(mₙ(θₙ + b/rₙ) − mₙ(θₙ))] →
C₀(c⁻¹a, c⁻¹b)`. -/
theorem tendsto_of_locallyUniformCovariance {P : Measure 𝒳} {Θ : Set E} {θ0 : E}
    {r q : ℕ → ℝ} {m : ℕ → E → 𝒳 → ℝ} {C0 : E → E → ℝ}
    (h : LocallyUniformCovariance P Θ θ0 r q m C0) (hr : Tendsto r atTop atTop) {c : ℝ}
    (hc : 0 < c) {θn : ℕ → E} (hθn : ∀ᶠ n in atTop, θn n ∈ Θ ∧ ‖θn n - θ0‖ ≤ c / r n)
    (a b : E) :
    Tendsto (fun n => q n * r n / c * ∫ z, (m n (θn n + (r n)⁻¹ • a) z - m n (θn n) z) *
      (m n (θn n + (r n)⁻¹ • b) z - m n (θn n) z) ∂P) atTop (𝓝 (C0 (c⁻¹ • a) (c⁻¹ • b))) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hδ := h (fun n => c / r n) ((hr.eventually_gt_atTop 0).mono fun n hn => div_pos hc hn)
    ⟨c, Eventually.of_forall fun n => le_rfl⟩ (c⁻¹ • a) (c⁻¹ • b) (ε / 2) (half_pos hε)
  filter_upwards [hδ, hθn, hr.eventually_gt_atTop 0] with n hn hθ hrn
  have hsm : ∀ v : E, (c / r n) • c⁻¹ • v = (r n)⁻¹ • v := fun v => by
    rw [smul_smul]
    congr 1
    field_simp
  have hq : q n / (c / r n) = q n * r n / c := by field_simp
  have h1 := hn (θn n) hθ.1 hθ.2
  rw [hsm, hsm, hq] at h1
  rw [Real.dist_eq]
  linarith

/-- Condition CRA (iv) contains the covariance hypothesis `hcov` of Lemma A.4 (the case
`θ = θ₀`, `δₙ = rₙ⁻¹`). -/
theorem tendsto_cov_of_locallyUniformCovariance {P : Measure 𝒳} {Θ : Set E} {θ0 : E}
    {r q : ℕ → ℝ} {m : ℕ → E → 𝒳 → ℝ} {C0 : E → E → ℝ}
    (h : LocallyUniformCovariance P Θ θ0 r q m C0) (hr : Tendsto r atTop atTop) (hθ0 : θ0 ∈ Θ)
    (s t : E) :
    Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z - m n θ0 z) *
      (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)) := by
  have h1 := tendsto_of_locallyUniformCovariance h hr one_pos (θn := fun _ => θ0)
    ((hr.eventually_gt_atTop 0).mono fun n hn => ⟨hθ0, by
      rw [sub_self, norm_zero]; exact (div_pos one_pos hn).le⟩) s t
  simp only [inv_one, one_smul, div_one] at h1
  refine h1.congr fun n => ?_
  ring

/-- **The increment identity for the covariance kernel from Condition CRA (iv)**:
`C₀(u + s, u + t) − C₀(u + s, u) − C₀(u, u + t) + C₀(u, u) = C₀(s, t)` for all `u, s, t`.

The paper does not state this identity; it is what the recentring of the bootstrap process from
`θ₀` to `θ̂ₙ` in the proof of Lemmas A.9–A.10 needs (see the module docstring). Proof: the
covariance display of Condition CRA (iv) with `δₙ = c/rₙ`, `c = ‖u‖ + 1`, gives both the homogeneity
`C₀(c⁻¹a, c⁻¹b) = C₀(a, b)/c` (at `θ = θ₀`) and, along `θₙ = θ₀ + u/rₙ`, the convergence of the
covariance of the increments at `θₙ` to `C₀(s, t)`; expanding the increments at `θₙ` into
increments at `θ₀` gives the left-hand side as the same limit. Square integrability of the
envelopes (`hd`, `hd2`) makes the expansion legitimate.

Non-vacuity: only degenerate (`mₙ = 0`, `C₀ = 0`), through
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_locallyUniformCovariance_example`. -/
theorem covariance_shift_eq_of_locallyUniformCovariance (P : Measure 𝒳)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    {dbar : ℕ → ℝ → 𝒳 → ℝ}
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P) {C0 : E → E → ℝ}
    (h : LocallyUniformCovariance P Θ θ0 r q m C0) (u s t : E) :
    C0 (u + s) (u + t) - C0 (u + s) u - C0 u (u + t) + C0 u u = C0 s t := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  set F : ℕ → E → E → E → ℝ := fun n θ a b => ∫ z, (m n (θ + (r n)⁻¹ • a) z - m n θ z) *
    (m n (θ + (r n)⁻¹ • b) z - m n θ z) ∂P with hF
  have h0 : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, θ0 ∈ Θ ∧ ‖θ0 - θ0‖ ≤ c / r n := fun c hc =>
    (hr.eventually_gt_atTop 0).mono fun n hn => ⟨hθ0, by
      rw [sub_self, norm_zero]; exact (div_pos hc hn).le⟩
  have hbase : ∀ a b, Tendsto (fun n => q n * r n * F n θ0 a b) atTop (𝓝 (C0 a b)) :=
    fun a b => (tendsto_cov_of_locallyUniformCovariance h hr hθ0 a b).congr fun n => by
      simp only [hF]; ring
  set c : ℝ := ‖u‖ + 1 with hcdef
  have hc : 0 < c := by positivity
  have hhom : ∀ a b, C0 (c⁻¹ • a) (c⁻¹ • b) = C0 a b / c := fun a b =>
    tendsto_nhds_unique (tendsto_of_locallyUniformCovariance h hr hc (h0 c hc) a b)
      (((hbase a b).div_const c).congr fun n => by simp only [hF]; ring)
  set θn : ℕ → E := fun n => θ0 + (r n)⁻¹ • u with hθn
  have hθnΘ : ∀ᶠ n in atTop, θn n ∈ Θ ∧ ‖θn n - θ0‖ ≤ c / r n := by
    filter_upwards [eventually_add_inv_smul_mem_ball' hη hr u, hr.eventually_gt_atTop 0]
      with n hn hrn
    refine ⟨hint hn, ?_⟩
    rw [hθn, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrn,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith) hrn.le
  have h1 := tendsto_of_locallyUniformCovariance h hr hc hθnΘ s t
  rw [hhom] at h1
  -- the expansion of the increments at `θₙ` into increments at `θ₀`
  have hmem : ∀ v : E, ∀ᶠ n in atTop,
      MemLp (fun z => m n (θ0 + (r n)⁻¹ • v) z - m n θ0 z) 2 P := fun v =>
    (eventually_add_inv_smul_mem_ball' hη hr v).mono fun n hn =>
      (hd2 n ‖θ0 + (r n)⁻¹ • v - θ0‖).of_le ((hm n _).sub (hm n θ0)).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          exact (hd n _ _ (hint hn) le_rfl z).trans (le_abs_self _))
  have hexp : ∀ᶠ n in atTop, F n (θn n) s t = F n θ0 (u + s) (u + t) - F n θ0 (u + s) u -
      F n θ0 u (u + t) + F n θ0 u u := by
    filter_upwards [hmem (u + s), hmem (u + t), hmem u] with n hs ht hu
    set fs := fun z => m n (θ0 + (r n)⁻¹ • (u + s)) z - m n θ0 z
    set ft := fun z => m n (θ0 + (r n)⁻¹ • (u + t)) z - m n θ0 z
    set fu := fun z => m n (θ0 + (r n)⁻¹ • u) z - m n θ0 z
    have hpt : ∀ z, (m n (θn n + (r n)⁻¹ • s) z - m n (θn n) z) *
        (m n (θn n + (r n)⁻¹ • t) z - m n (θn n) z) =
        fs z * ft z - fs z * fu z - fu z * ft z + fu z * fu z := fun z => by
      simp only [hθn, fs, ft, fu, smul_add, add_assoc]
      ring
    have e1 : F n (θn n) s t = ∫ z, (fs z * ft z - fs z * fu z - fu z * ft z + fu z * fu z) ∂P :=
      integral_congr_ae (ae_of_all _ hpt)
    have i12 : Integrable (fun z => fs z * ft z - fs z * fu z) P :=
      (hs.integrable_mul ht).sub (hs.integrable_mul hu)
    have i123 : Integrable (fun z => fs z * ft z - fs z * fu z - fu z * ft z) P :=
      i12.sub (hu.integrable_mul ht)
    have e2 : ∫ z, (fs z * ft z - fs z * fu z - fu z * ft z + fu z * fu z) ∂P =
        ∫ z, (fs z * ft z - fs z * fu z - fu z * ft z) ∂P + ∫ z, fu z * fu z ∂P :=
      integral_add i123 (hu.integrable_mul hu)
    have e3 : ∫ z, (fs z * ft z - fs z * fu z - fu z * ft z) ∂P =
        ∫ z, (fs z * ft z - fs z * fu z) ∂P - ∫ z, fu z * ft z ∂P :=
      integral_sub i12 (hu.integrable_mul ht)
    have e4 : ∫ z, (fs z * ft z - fs z * fu z) ∂P =
        ∫ z, fs z * ft z ∂P - ∫ z, fs z * fu z ∂P :=
      integral_sub (hs.integrable_mul ht) (hs.integrable_mul hu)
    rw [e1, e2, e3, e4]
  have h2 : Tendsto (fun n => q n * r n / c * F n (θn n) s t) atTop
      (𝓝 ((C0 (u + s) (u + t) - C0 (u + s) u - C0 u (u + t) + C0 u u) / c)) := by
    refine (((((hbase (u + s) (u + t)).sub (hbase (u + s) u)).sub (hbase u (u + t))).add
      (hbase u u)).div_const c).congr' ?_
    filter_upwards [hexp] with n hn
    rw [hn]
    ring
  exact (div_left_inj₀ hc.ne').1 (tendsto_nhds_unique h2 h1)

/-- An entrywise limit of positive semidefinite matrices is positive semidefinite. -/
-- Local copy of `posSemidef_of_tendsto` (Statistics/ChangePointSequential).
private theorem posSemidef_of_tendsto' {ι : Type*} [Fintype ι] {A : ℕ → Matrix ι ι ℝ}
    (hA : ∀ n, (A n).PosSemidef) {B : Matrix ι ι ℝ}
    (hB : ∀ j l, Tendsto (fun n => A n j l) atTop (𝓝 (B j l))) : B.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun j l => ?_)
    fun x => ?_
  · have h1 : ∀ n, A n l j = A n j l := fun n => by
      have := congrFun (congrFun (hA n).1 j) l
      simpa [Matrix.conjTranspose_apply] using this
    simp only [star_trivial]
    exact tendsto_nhds_unique ((hB l j).congr h1) (hB j l)
  · have hlim : Tendsto (fun n => star x ⬝ᵥ (A n *ᵥ x)) atTop (𝓝 (star x ⬝ᵥ (B *ᵥ x))) := by
      simp only [dotProduct, Matrix.mulVec]
      exact tendsto_finsetSum _ fun j _ => (tendsto_finsetSum _ fun l _ =>
        (hB j l).mul tendsto_const_nhds).const_mul _
    exact ge_of_tendsto' hlim fun n => (hA n).dotProduct_mulVec_nonneg x

/-- **The kernel `C₀` is positive semidefinite** under the hypotheses of Lemma A.4 (Condition
CRA (iv) at `θ₀` and `Qₙ(s) = o(√n)`): every matrix `(C₀(sⱼ, sₗ))ⱼₗ` is a limit of covariance
matrices of the localized classes.

Non-vacuity: only degenerate (`C₀ = 0`), through
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_locallyUniformCovariance_example`. -/
theorem posSemidef_of_CRA (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {dbar : ℕ → ℝ → 𝒳 → ℝ}
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P) {C0 : E → E → ℝ}
    (hcov : ∀ s t : E, Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z -
      m n θ0 z) * (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)))
    (hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0))
    (k : ℕ) (c : Fin k → E) : (Matrix.of fun j l => C0 (c j) (c l)).PosSemidef := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  set K : Set E := range c with hKdef
  have hK : IsCompact K := (finite_range c).isCompact
  set c' : Fin k → K := fun j => ⟨c j, j, rfl⟩ with hc'
  refine posSemidef_of_tendsto' (A := fun n => Matrix.of fun j l =>
    cov[cubeRootClass Θ r θ0 m K n (c' j), cubeRootClass Θ r θ0 m K n (c' l); P])
    (fun n => posSemidef_empiricalCovMatrix (μ := P) (X := fun _ : ℕ => (id : 𝒳 → 𝒳))
      (f := fun j => cubeRootClass Θ r θ0 m K n (c' j))
      fun j => memLp_cubeRootClass P hθ0 hm hd hd2 hK n (c' j)) fun j l => ?_
  exact tendsto_covariance_cubeRootClass P hη hint hr hrq hm hmint hd hd2 hcov hQ K (c' j) (c' l)

end Kernel

/-! ### `sup_{‖v‖ ≤ R} |Ĝₙ(v) + Qₙ(v)| = o_P(√n)` -/

section GQ

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The localized centred criterion `Ĝₙ` is bounded on bounded sets of directions, when the
increments of the criterion have square-integrable envelopes. -/
theorem bddAbove_localize_empirical (P : Measure 𝒳) [IsProbabilityMeasure P] {Θ : Set E}
    {θ0 : E} (hθ0 : θ0 ∈ Θ) {m : ℕ → E → 𝒳 → ℝ} (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {dbar : ℕ → ℝ → 𝒳 → ℝ}
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P) {n : ℕ} (r : ℝ) {K : Set E} {R : ℝ}
    (hKR : ∀ s ∈ K, ‖s‖ ≤ R) (x : Fin n → 𝒳) :
    BddAbove (range fun s : K => ‖localize Θ r θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s‖) := by
  set δ := |r⁻¹| * |R| with hδ
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hdb0 : ∀ z, 0 ≤ dbar n δ z := fun z =>
    (abs_nonneg _).trans (hd n δ θ0 hθ0 (by rw [sub_self, norm_zero]; positivity) z)
  have hint : Integrable (dbar n δ) P := (hd2 n δ).integrable one_le_two
  refine ⟨r ^ 2 * ((n : ℝ)⁻¹ * ∑ i, dbar n δ (x i) + ∫ z, dbar n δ z ∂P), ?_⟩
  rintro _ ⟨s, rfl⟩
  simp only [localize]
  by_cases h : θ0 + r⁻¹ • (s : E) ∈ Θ
  · rw [indicator_of_mem h, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
    have hθδ : ‖θ0 + r⁻¹ • (s : E) - θ0‖ ≤ δ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hδ]
      gcongr
      exact (hKR s s.2).trans (le_abs_self R)
    have e : ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P)
          (θ0 + r⁻¹ • (s : E)) -
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) θ0 =
        (n : ℝ)⁻¹ * ∑ i, (m n (θ0 + r⁻¹ • (s : E)) (x i) - m n θ0 (x i)) -
          ∫ z, (m n (θ0 + r⁻¹ • (s : E)) z - m n θ0 z) ∂P := by
      simp only [Pi.sub_apply]
      rw [integral_sub (hmint n _ h) (hmint n _ hθ0), Finset.sum_sub_distrib]
      ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hn0]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => hd n δ _ h hθδ _)) hn0
    · exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (ae_of_all _ fun z => abs_nonneg _) hint (ae_of_all _ fun z => hd n δ _ h hθδ z))
  · rw [indicator_of_notMem h, norm_zero]
    exact mul_nonneg (sq_nonneg r) (add_nonneg (mul_nonneg hn0
      (Finset.sum_nonneg fun i _ => hdb0 _)) (integral_nonneg hdb0))

/-- `uₙ/√n → 0` when `uₙ` is eventually bounded. -/
-- Local copy of the private `tendsto_div_sqrt_of_eventually_abs_le` (CubeRootBootstrapFidi).
private theorem tendsto_div_sqrt_of_eventually_abs_le' {u : ℕ → ℝ} {B : ℝ}
    (h : ∀ᶠ n in atTop, |u n| ≤ B) : Tendsto (fun n => u n / Real.sqrt n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := B)).div_atTop hs)
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _)

/-- **`sup_{‖v‖ ≤ R} |Ĝₙ(v) + Qₙ(v)| = o_P(√n)`** (the hypothesis of Lemma A.9, online appendix,
p. 8), for i.i.d. data, from Lemmas A.4–A.5 (`Ĝₙ ⇝ 𝒢₀` in `ℓ^∞` of every closed ball, so
`sup_{‖v‖ ≤ R}|Ĝₙ(v)| = O*_P(1)`) and boundedness of `Qₙ` on balls (`hQbdd`; by Lemma A.2 it
holds under Condition CRA (ii), `exists_eventually_abs_localize_le_of_CRA`). Here
`Ĝₙ + Qₙ = rₙ²(M̂ₙ(θ₀ + v/rₙ) − M̂ₙ(θ₀))1{θ₀ + v/rₙ ∈ Θ}`. Lemma A.9 takes this as a
hypothesis; the paper does not derive it separately, but it is implicit in the proof of
Theorem 1 (Lemma A.2 and Lemmas A.4–A.5 give `Ĝₙ + Qₙ = O_P(1)` on compacta).

Hypotheses: those of `weakConv_localize_of_CRA` for every compact set (with `Qₙ(s) = o(√n)`
replaced by the stronger `hQbdd`), and a limit `G₀` with tight laws and centred Gaussian
marginals of covariance `C₀` on compacta; only the consequence `sup_{‖v‖ ≤ R}|Ĝₙ(v)| = O*_P(1)`
of the weak convergence is used.

Non-vacuity: `condWeakConvOuterProb_reshapedBootstrap_argmax_of_locallyUniformCovariance_example`
applies the composed display (10), which uses this theorem, in a degenerate model (zero
criterion); a nondegenerate instance needs the entropy and measurability conditions of Lemma A.5
for a concrete class, which the library does not verify. -/
theorem tendsto_measure_abs_localize_sampleMean_gt_of_CRA (P : Measure 𝒳)
    [IsProbabilityMeasure P] [ProperSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ}
    (hcov : ∀ s t : E, Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z -
      m n θ0 z) * (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)))
    (hQbdd : ∀ R : ℝ, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ s : E, ‖s‖ ≤ R →
      |localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s| ≤ B)
    (hsep : ∀ K : Set E, IsCompact K → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧ ∀ s, ∃ g : ℕ → 𝒳 → ℝ,
        (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z)))
    (hmeas : ∀ K : Set E, IsCompact K → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x =>
        indepSignedSup (closePairIncr (changingClassArray (cubeRootClass Θ r θ0 m K) n) δ) (x, e))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    (R ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ∃ v : E, ‖v‖ ≤ R ∧
      ε * √(n : ℝ) < |localize Θ (r n) θ0
        (sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω) v|}) atTop (𝓝 0) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  set K : Set E := closedBall 0 R with hKdef
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hKR : ∀ s ∈ K, ‖s‖ ≤ R := fun s hs => mem_closedBall_zero_iff.1 hs
  set GK : ∀ n, (Fin n → 𝒳) → LInf K := fun n x => toLInf fun s : K => localize Θ (r n) θ0
    ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s with hGKdef
  have hGK : ∀ n x (s : K), GK n x s = localize Θ (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s := fun n x s =>
    toLInf_apply (bddAbove_localize_empirical P hθ0 hmint hd hd2 (r n) hKR x) s
  have hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0) := fun s => by
    obtain ⟨B, hB⟩ := hQbdd ‖s‖
    exact tendsto_div_sqrt_of_eventually_abs_le' (hB.mono fun n hn => hn s le_rfl)
  have hW := weakConv_localize_of_CRA P hη hint hr hrq hq hm hmint hdm hd hd2 hmom hJ0 hent htail
    hlip hcov hQ hK (hsep K hK) (hmeas K hK) hGK (hG0Km K hK) (hG0Ktight K hK) (hG0Kmarg K hK)
  obtain ⟨BQ, hBQ⟩ := hQbdd R
  refine tendsto_zero_of_forall_le_ofReal_add fun ρ hρ => ⟨0, tendsto_const_nhds, ?_⟩
  obtain ⟨C, hC, hLC⟩ := hG0Ktight K hK (ρ / 2) (half_pos hρ)
  obtain ⟨B0, hB0⟩ := hC.isBounded.exists_norm_le
  set F : Set (LInf K) := {z | B0 + 1 ≤ ‖z‖} with hFdef
  have hF : IsClosed F := isClosed_le continuous_const continuous_norm
  have hLF : P'.map (G0K K) F ≤ ENNReal.ofReal (ρ / 2) := by
    have hFC : F ⊆ Cᶜ := fun z hz hzC => by
      have h1 := hB0 z hzC
      simp only [hFdef, mem_ofPred_eq] at hz
      linarith
    exact (measure_mono hFC).trans
      (measure_compl_le_of_ofReal_one_sub_le hC.isClosed.measurableSet hLC)
  have hlim := hW.limsup_measure_le_of_isClosed hF
  have hev : ∀ᶠ n in atTop, (Measure.pi fun _ : Fin n => P) {x | GK n x ∈ F} <
      ENNReal.ofReal ρ :=
    eventually_lt_of_limsup_lt (hlim.trans_lt (hLF.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (half_lt_self hρ))))
  have hsq : Tendsto (fun n : ℕ => ε * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
  filter_upwards [hev, hBQ, hsq.eventually_gt_atTop (B0 + 1 + BQ)] with n hn hBn hεn
  simp only [Pi.zero_apply, add_zero]
  refine le_trans ?_ hn.le
  have hXm : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX i
  have hincl : {ω | ∃ v : E, ‖v‖ ≤ R ∧ ε * √(n : ℝ) < |localize Θ (r n) θ0
      (sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω) v|} ⊆
      (fun ω (i : Fin n) => X i ω) ⁻¹' {x | GK n x ∈ F} := by
    rintro ω ⟨v, hv, hlt⟩
    have hvK : v ∈ K := mem_closedBall_zero_iff.2 hv
    set x : Fin n → 𝒳 := fun i => X i ω with hx
    have hsplit : localize Θ (r n) θ0 (sampleMean (fun z θ => m n θ z) x) v =
        GK n x ⟨v, hvK⟩ + localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) v := by
      rw [hGK, ← localize_add]
      congr 1
      funext θ
      simp [sampleMean]
    have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (GK n x) ⟨v, hvK⟩
    have h2 := hBn v hv
    rw [hsplit] at hlt
    have h3 := abs_add_le (GK n x ⟨v, hvK⟩) (localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) v)
    rw [Real.norm_eq_abs] at h1
    show B0 + 1 ≤ ‖GK n x‖
    linarith
  calc _ ≤ μ ((fun ω (i : Fin n) => X i ω) ⁻¹' {x | GK n x ∈ F}) := measure_mono hincl
    _ ≤ (μ.map fun ω (i : Fin n) => X i ω) {x | GK n x ∈ F} :=
        Measure.le_map_apply hXm.aemeasurable _
    _ = _ := by rw [hlawn n]

/-- **Boundedness of `Qₙ` on balls from Condition CRA (ii)** (Lemma A.2, online appendix,
p. 2): under the hypotheses of `eventually_abs_localize_sub_quad_le`, with `D²Mₙ → D²M₀`
uniformly near `θ₀` and `D²M₀` continuous at `θ₀`, for every `R` there is `B` with
`|Qₙ(s)| ≤ B` for `‖s‖ ≤ R` and all large `n`. -/
theorem exists_eventually_abs_localize_le_of_CRA {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {M : ℕ → E → ℝ} {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (M n) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0)) (R : ℝ) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ s : E, ‖s‖ ≤ R → |localize Θ (r n) θ0 (M n) s| ≤ B := by
  have hosc := exists_eventually_norm_sub_le_of_uniform hη hD2unif hD2cont
  have hH := tendsto_norm_add_neg_of_tendstoUniformly hη hD2unif
  refine ⟨1 / 2 * ‖-D2M0 θ0‖ * R ^ 2 + 1, ?_⟩
  filter_upwards [eventually_abs_localize_sub_quad_le hη hint hr hDM hD2M hosc hH hD1 R one_pos]
    with n hn s hs
  have h1 := hn s hs
  have h2 := abs_quad_le (-D2M0 θ0) s
  have h3 := abs_sub_abs_le_abs_sub (localize Θ (r n) θ0 (M n) s) (-(1 / 2) * (-D2M0 θ0) s s)
  have h4 : ‖s‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have h5 : 1 / 2 * ‖-D2M0 θ0‖ * ‖s‖ ^ 2 ≤ 1 / 2 * ‖-D2M0 θ0‖ * R ^ 2 := by gcongr
  linarith

end GQ

/-! ### Display (10) from Condition CRA -/

section Display10

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Theorem 1, display (10)** (p. 2210) **for the nonparametric bootstrap from Condition CRA**,
with the stationarity of the increments of `𝒢₀` and `sup_{‖v‖ ≤ R}|Ĝₙ(v) + Qₙ(v)| = o_P(√n)`
derived rather than assumed: for i.i.d. data `X i ∼ P`, `M̂ₙ(θ) = n⁻¹∑ᵢ mₙ(Xᵢ, θ)`, Efron's
resampling `w ∼ efronMeasure n` and `M̂*ₙ(θ) = n⁻¹∑ⱼ mₙ(X_{w j}, θ)`,
`rₙ(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) − ½ s′Hs}`, `H` the limit of `H̃ₙ`.

This is `condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid` with
* its covariance hypothesis `hcov` and the stationarity hypothesis `hstat` replaced by the
  covariance display of Condition CRA (iv) (`LocallyUniformCovariance`): it gives `hcov`
  (`tendsto_cov_of_locallyUniformCovariance`), positive semidefiniteness of `C₀`
  (`posSemidef_of_CRA`) and the increment identity of `C₀`
  (`covariance_shift_eq_of_locallyUniformCovariance`), hence `hstat` for the tight Gaussian
  limit (`map_shiftIncr_eq_of_covariance`);
* its hypotheses `hQ` and `hGQ` replaced by Condition CRA (ii) for `Mₙ(θ) = E mₙ(z, θ)`
  (`hDM`, `hD2M`, `hD2unif`, `hD2cont`, `hD1`): Lemma A.2 bounds `Qₙ` on balls
  (`exists_eventually_abs_localize_le_of_CRA`), and with Lemmas A.4–A.5 this gives `hGQ`
  (`tendsto_measure_abs_localize_sampleMean_gt_of_CRA`).

The remaining hypotheses are those of `condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid`:
Condition CRA (iii) and (v) and the measurability conditions of Lemma A.5 for every compact set;
Pollard's maximal inequality for the bootstrap process (`hmax0`, `hmax`; literature input,
D. Pollard, *Asymptotics via empirical processes*, Statist. Sci. 4 (1989), 341–354,
Theorem 4.2, in the form used in the online appendix); the consistency `hθhat` (Lemma A.1),
the rate `hrate` (Lemma A.3) and `H̃ₙ →_P H`; near maximization (`hnear`); the measurability
conditions `hθhatm`, `hθtm`; and on the limit `G₀`: tight laws on compacta with centred
Gaussian marginals of covariance `C₀` and the argmax conditions `hpath`, `hltight`. The
positivity condition on `C₀` in Condition CRA (iv) is not used. `H` is any limit of `H̃ₙ` with
`2κ‖h‖² ≤ H(h, h)`; the paper takes `H = H₀ = −∂²M₀(θ₀)`.

Non-vacuity:
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_locallyUniformCovariance_example`
(degenerate). -/
theorem condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance
    (P : Measure 𝒳) [IsProbabilityMeasure P] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmomA : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ} (hcovU : LocallyUniformCovariance P Θ θ0 r q m C0)
    (hsep : ∀ K : Set E, IsCompact K → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧ ∀ s, ∃ g : ℕ → 𝒳 → ℝ,
        (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z)))
    (hmeas : ∀ K : Set E, IsCompact K → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x =>
        indepSignedSup (closePairIncr (changingClassArray (cubeRootClass Θ r θ0 m K) n) δ) (x, e))
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n))
    (hθhat : TendstoOuterProb μ θhat atTop fun _ => θ0) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : TendstoOuterProb μ Ht atTop fun _ => H)
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ H h h)
    {K0 A0 C A' : ℝ} {e0 : ℕ → ℝ} {e : ℕ → ℝ → ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (μ.prod (efronMeasure n))
      (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1) θ|) ≤
        ENNReal.ofReal (K0 * Real.sqrt (e0 n / n)))
    (hmom0 : ∀ᶠ n in atTop, q n * e0 n ≤ A0)
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (μ.prod (efronMeasure n)) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1) θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤ ENNReal.ofReal (C * Real.sqrt (e n δ / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * e n δ ≤ A' * δ)
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω' (s : K), G0K K ω' s = G0 ω' s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) (θt n p.1 p.2) + ε / r n ^ 2 <
        reshape (sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) θ}) atTop (𝓝 0))
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω' ∂P', UpperSemicontinuous (fun s => G0 ω' s + -(1 / 2) * H s s) ∧
      ∀ s, s ≠ sl ω' →
        G0 ω' s + -(1 / 2) * H s s < G0 ω' (sl ω') + -(1 / 2) * H (sl ω') (sl ω'))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω' | sl ω' ∉ K} ≤ ENNReal.ofReal ε) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun w => r n • (θt n ω w - θhat n ω)) atTop
      (P'.map sl) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hcov := tendsto_cov_of_locallyUniformCovariance hcovU hr hθ0
  have hQbdd := exists_eventually_abs_localize_le_of_CRA hη hint hr hDM hD2M hD2unif hD2cont hD1
  have hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0) := fun s => by
    obtain ⟨B, hB⟩ := hQbdd ‖s‖
    exact tendsto_div_sqrt_of_eventually_abs_le' (hB.mono fun n hn => hn s le_rfl)
  have hpsd := posSemidef_of_CRA P hη hint hr hrq hm hmint hd hd2 hcov hQ
  have hshift := covariance_shift_eq_of_locallyUniformCovariance P hη hint hr hm hd hd2 hcovU
  exact condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid P hX hlawn hη hint hr hrq hq hm
    hmint hdm hd hd2 hmomA hJ0 hent htail hlip hcov hQ hsep hmeas
    (fun R ε hε => tendsto_measure_abs_localize_sampleMean_gt_of_CRA P hX hlawn hη hint hr hrq hq
      hm hmint hdm hd hd2 hmomA hJ0 hent htail hlip hcov hQbdd hsep hmeas hG0Km hG0Ktight
      hG0Kmarg R ε hε)
    hθhatm hθhat hθhatΘ hrate hH hκ hcoer hmax0 hmom0 hmax hmom hG0K hG0Km hG0Ktight hG0Kmarg
    (fun K K' hK hK' u hu hKu => map_shiftIncr_eq_of_covariance hu hKu hpsd
      (fun s _ t _ => hshift u s t) (hG0Ktight K' hK') (hG0Kmarg K' hK') (hG0Ktight K hK)
      (hG0Kmarg K hK))
    hθtm hθtΘ hnear hslm hpath hltight

end Display10

/-! ### Lemma A.10: stochastic equicontinuity of the bootstrap process -/

section ModulusTools

variable {T : Type*} [PseudoMetricSpace T]

/-- The paths whose oscillation over some pair of points at distance `< δ` exceeds `ε` form an
open subset of `ℓ^∞(T)`. -/
theorem isOpen_setOf_exists_dist_lt_lt_abs_sub (δ ε : ℝ) :
    IsOpen {z : LInf T | ∃ s t : T, dist s t < δ ∧ ε < |z s - z t|} := by
  have h1 : ∀ u : T, Continuous fun z : LInf T => z u := fun u =>
    LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun z w => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, Real.norm_eq_abs]
      exact abs_apply_sub_le z w u)
  have : {z : LInf T | ∃ s t : T, dist s t < δ ∧ ε < |z s - z t|} =
      ⋃ s : T, ⋃ t : T, ⋃ (_ : dist s t < δ), {z : LInf T | ε < |z s - z t|} := by
    ext z
    simp
  rw [this]
  exact isOpen_iUnion fun s => isOpen_iUnion fun t => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const ((h1 s).sub (h1 t)).abs

/-- **Equicontinuity of a weak limit** (from the portmanteau theorem, van der Vaart and Wellner
(2023), Theorem 1.3.4 (ii), p. 17): if `Xᵢ ⇝ L` in `ℓ^∞(T)` and
`limsup P*(∃ s, t: d(s, t) < δ, |Xᵢ(s) − Xᵢ(t)| > ε) ≤ η`, then `L` gives the open set of
paths with such an oscillation mass at most `η`. -/
theorem measure_setOf_exists_dist_lt_lt_abs_sub_le_of_weakConv {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter ι} [l.NeBot] {X : ∀ i, Ω i → LInf T} {L : Measure (LInf T)}
    [IsProbabilityMeasure L] (hW : WeakConv μ X l L) {δ ε : ℝ} {η : ℝ≥0∞}
    (hlim : limsup (fun i => μ i {ω | ∃ s t : T, dist s t < δ ∧ ε < |X i ω s - X i ω t|}) l ≤
      η) :
    L {z | ∃ s t : T, dist s t < δ ∧ ε < |z s - z t|} ≤ η := by
  set G : Set (LInf T) := {z | ∃ s t : T, dist s t < δ ∧ ε < |z s - z t|} with hGdef
  refine (hW.le_liminf_one_sub_measure_of_isOpen
    (isOpen_setOf_exists_dist_lt_lt_abs_sub δ ε)).trans ?_
  refine (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
    (le_trans (limsup_le_limsup
    (Eventually.of_forall fun i => ?_)) hlim)
  show 1 - μ i {ω | X i ω ∉ G} ≤ μ i {ω | X i ω ∈ G}
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = μ i univ := measure_univ.symm
    _ ≤ μ i ({ω | X i ω ∈ G} ∪ {ω | X i ω ∉ G}) :=
        measure_mono fun ω _ => by by_cases h : X i ω ∈ G <;> simp [h]
    _ ≤ _ := measure_union_le _ _

/-- **Conditional equicontinuity from conditional weak convergence**: if the random laws `κᵢ`
on `ℓ^∞(T)` converge conditionally in outer probability to `L` (bounded Lipschitz distance) and
`L` gives mass at most `η` to the paths oscillating by more than `ε` over a pair at distance
`< δ`, then the outer probability that `κᵢ` gives mass more than `η + τ` to the paths
oscillating by more than `3ε` over such a pair tends to `0`.

The proof applies van der Vaart and Wellner (2023), Theorem 1.13.1, (i) ⇒ (ii)
(`CondWeakConvOuterProb.tendstoOuterProb_integral`), to the bounded Lipschitz function
`z ↦ min(ε⁻¹ d(z, Gᶜ), 1)`, `G` the open set of paths oscillating by more than `ε`, which
vanishes off `G` and equals `1` on the paths oscillating by more than `3ε`. -/
theorem tendsto_measure_lt_condModulus_of_condWeakConvOuterProb {ι : Type*} {l : Filter ι}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {κ : ι → Ω → Measure (LInf T)}
    [∀ i ω, IsProbabilityMeasure (κ i ω)] {L : Measure (LInf T)} [IsProbabilityMeasure L]
    (hcond : CondWeakConvOuterProb μ κ l L) {δ ε η τ : ℝ} (hε : 0 < ε) (hη : 0 ≤ η)
    (hτ : 0 < τ) (hL : L {z | ∃ s t : T, dist s t < δ ∧ ε < |z s - z t|} ≤ ENNReal.ofReal η) :
    Tendsto (fun i => μ {ω | ENNReal.ofReal (η + τ) <
      κ i ω {z | ∃ s t : T, dist s t < δ ∧ 3 * ε < |z s - z t|}}) l (𝓝 0) := by
  set G : Set (LInf T) := {z | ∃ s t : T, dist s t < δ ∧ ε < |z s - z t|} with hGdef
  have hGo : IsOpen G := isOpen_setOf_exists_dist_lt_lt_abs_sub δ ε
  have hGc : (Gᶜ).Nonempty := ⟨0, fun h0 => by
    obtain ⟨s, t, -, hst⟩ := h0
    simp only [FunLike.coe_zero, Pi.zero_apply, sub_zero, abs_zero] at hst
    linarith⟩
  have hεi : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
  set g : LInf T → ℝ := fun z => min (ε⁻¹ * infDist z Gᶜ) 1 with hgdef
  have hg0 : ∀ z, 0 ≤ g z := fun z => le_min (mul_nonneg hεi infDist_nonneg) zero_le_one
  have hg1 : ∀ z, g z ≤ 1 := fun z => min_le_right _ _
  have hlip : LipschitzWith (Real.toNNReal ε⁻¹) g := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.coe_toNNReal _ hεi]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← mul_sub, abs_mul, abs_of_nonneg hεi]
    gcongr
    have := (lipschitz_infDist_pt Gᶜ).dist_le_mul x y
    rwa [NNReal.coe_one, one_mul, Real.dist_eq] at this
  have hgint : ∀ ν : Measure (LInf T), IsFiniteMeasure ν → Integrable g ν := fun ν _ =>
    Integrable.of_bound hlip.continuous.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 z)]; exact hg1 z)
  have hgG : ∀ z, g z ≤ G.indicator 1 z := fun z => by
    by_cases hz : z ∈ G
    · rw [indicator_of_mem hz, Pi.one_apply]; exact hg1 z
    · rw [indicator_of_notMem hz]
      simp [hgdef, infDist_zero_of_mem (show z ∈ Gᶜ from hz)]
  have hLg : ∫ z, g z ∂L ≤ η := by
    calc ∫ z, g z ∂L ≤ ∫ z, G.indicator 1 z ∂L :=
          integral_mono (hgint L inferInstance)
            ((integrable_const (μ := L) (1 : ℝ)).indicator hGo.measurableSet) hgG
      _ = L.real G := integral_indicator_one hGo.measurableSet
      _ ≤ η := by rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hη hL
  have hT := hcond.tendstoOuterProb_integral ⟨1, fun z => by
    rw [abs_of_nonneg (hg0 z)]; exact hg1 z⟩ ⟨_, hlip⟩ τ hτ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le)
    fun i => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hcon
  rw [not_lt, Real.dist_eq, abs_le] at hcon
  have hA3 : {z : LInf T | ∃ s t : T, dist s t < δ ∧ 3 * ε < |z s - z t|} ⊆ {z | 1 ≤ g z} := by
    rintro z ⟨s, t, hst, hz⟩
    have hd : ε ≤ infDist z Gᶜ := (le_infDist hGc).2 fun y hy => by
      simp only [mem_compl_iff, hGdef, mem_ofPred_eq, not_exists, not_and, not_lt] at hy
      have h1 := hy s t hst
      have h2 := abs_apply_sub_le z y s
      have h3 := abs_apply_sub_le z y t
      rw [dist_eq_norm]
      have h4 : |z s - z t| ≤ |y s - y t| + |z s - y s| + |z t - y t| := by
        calc |z s - z t| = |(y s - y t) + (z s - y s) - (z t - y t)| := by ring_nf
          _ ≤ |(y s - y t) + (z s - y s)| + |z t - y t| := abs_sub _ _
          _ ≤ |y s - y t| + |z s - y s| + |z t - y t| := by
              gcongr; exact abs_add_le _ _
      linarith
    show 1 ≤ min (ε⁻¹ * infDist z Gᶜ) 1
    refine le_min ?_ le_rfl
    rw [← inv_mul_cancel₀ hε.ne']
    exact mul_le_mul_of_nonneg_left hd hεi
  have hk : κ i ω {z | 1 ≤ g z} ≤ ENNReal.ofReal (∫ z, g z ∂κ i ω) := by
    have := mul_meas_ge_le_integral_of_nonneg (μ := κ i ω) (ae_of_all _ hg0)
      (hgint (κ i ω) inferInstance) 1
    rw [one_mul, measureReal_def] at this
    rw [← ENNReal.ofReal_toReal (measure_ne_top (κ i ω) _)]
    exact ENNReal.ofReal_le_ofReal this
  have hint : ∫ z, g z ∂κ i ω ≤ η + τ := by linarith [hcon.2]
  exact absurd hω (not_lt.2 ((measure_mono hA3).trans (hk.trans (ENNReal.ofReal_le_ofReal hint))))

end ModulusTools

section LemmaA10

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemmas A.9–A.10, conditional form, from Condition CRA**: the conditional convergence of the
bootstrap process `G̃*ₙ` on every compact `K` (`condWeakConvOuterProb_bootLocProc_of_CRA`) with
its hypotheses `hcov`, `hQ`, `hGQ` and `hstat` derived from the covariance display of Condition
CRA (iv) (`LocallyUniformCovariance`) and Condition CRA (ii) (see
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance`).

Non-vacuity: the hypotheses are among those of
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance`, whose
degenerate example satisfies them. -/
theorem condWeakConvOuterProb_bootLocProc_of_CRA_of_locallyUniformCovariance (P : Measure 𝒳)
    [IsProbabilityMeasure P] [ProperSpace E] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ} (hcovU : LocallyUniformCovariance P Θ θ0 r q m C0)
    (hsep : ∀ K : Set E, IsCompact K → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧ ∀ s, ∃ g : ℕ → 𝒳 → ℝ,
        (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z)))
    (hmeas : ∀ K : Set E, IsCompact K → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x =>
        indepSignedSup (closePairIncr (changingClassArray (cubeRootClass Θ r θ0 m K) n) δ) (x, e))
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    {K : Set E} (hK : IsCompact K) :
    CondWeakConvOuterProb μ (fun n ω => (efronMeasure n).map fun w =>
      toLInf fun s : K => bootLocProc Θ (r n) (θhat n ω) (m n) (fun i : Fin n => X i ω) w s)
      atTop (P'.map (G0K K)) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hcov := tendsto_cov_of_locallyUniformCovariance hcovU hr hθ0
  have hQbdd := exists_eventually_abs_localize_le_of_CRA hη hint hr hDM hD2M hD2unif hD2cont hD1
  have hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0) := fun s => by
    obtain ⟨B, hB⟩ := hQbdd ‖s‖
    exact tendsto_div_sqrt_of_eventually_abs_le' (hB.mono fun n hn => hn s le_rfl)
  have hpsd := posSemidef_of_CRA P hη hint hr hrq hm hmint hd hd2 hcov hQ
  have hshift := covariance_shift_eq_of_locallyUniformCovariance P hη hint hr hm hd hd2 hcovU
  exact condWeakConvOuterProb_bootLocProc_of_CRA P hX hlawn hη hint hr hrq hq hm hmint hdm hd hd2
    hmom hJ0 hent htail hlip hcov hQ hsep hmeas
    (fun R ε hε => tendsto_measure_abs_localize_sampleMean_gt_of_CRA P hX hlawn hη hint hr hrq hq
      hm hmint hdm hd hd2 hmom hJ0 hent htail hlip hcov hQbdd hsep hmeas hG0Km hG0Ktight
      hG0Kmarg R ε hε)
    hrate hG0Ktight hG0Kmarg
    (fun K K' hK hK' u hu hKu => map_shiftIncr_eq_of_covariance hu hKu hpsd
      (fun s _ t _ => hshift u s t) (hG0Ktight K' hK') (hG0Kmarg K' hK') (hG0Ktight K hK)
      (hG0Kmarg K hK)) hK

/-- **Lemma A.10, conditional form** (online appendix, p. 9): conditional stochastic
equicontinuity of the bootstrap process `G̃*ₙ(s) = localize Θ rₙ θ̂ₙ (M̂*ₙ − M̂ₙ) s` on a compact
`K`: for all `ε, η > 0` there is `δ > 0` such that the outer probability (over the data) that the
bootstrap probability of `sup_{s, t ∈ K, ‖s − t‖ < δ} |G̃*ₙ(s) − G̃*ₙ(t)| > ε` exceeds `η`
tends to `0`.

Hypotheses: those of `condWeakConvOuterProb_bootLocProc_of_CRA_of_locallyUniformCovariance` and
`θ̂ₙ ∈ Θ`. Deviation from the paper: the paper assumes only Conditions CRA (iii) and (v) and
`rₙ(θ̂ₙ − θ₀) = O_P(1)` and argues by Pollard's maximal inequality for the bootstrap sample (Kim
and Pollard (1990), Lemma 4.6); here the statement is derived from the conditional weak
convergence of `G̃*ₙ` (Lemmas A.9–A.10 in the conditional form, which use Conditions CRA (ii) and
(iv) and a tight Gaussian limit) together with the equicontinuity of the limit, which follows from
Lemma A.5 and the weak convergence `Ĝₙ ⇝ 𝒢₀`
(`measure_setOf_exists_dist_lt_lt_abs_sub_le_of_weakConv`).
No bootstrap maximal inequality is assumed.

Non-vacuity: applied in `tendsto_measure_prod_modulus_bootLocProc_of_CRA_example`
(degenerate). -/
theorem exists_tendsto_measure_condModulus_bootLocProc_of_CRA (P : Measure 𝒳)
    [IsProbabilityMeasure P] [ProperSpace E] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ} (hcovU : LocallyUniformCovariance P Θ θ0 r q m C0)
    (hsep : ∀ K : Set E, IsCompact K → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧ ∀ s, ∃ g : ℕ → 𝒳 → ℝ,
        (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z)))
    (hmeas : ∀ K : Set E, IsCompact K → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x =>
        indepSignedSup (closePairIncr (changingClassArray (cubeRootClass Θ r θ0 m K) n) δ) (x, e))
    {θhat : ℕ → Ω → E} (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    {K : Set E} (hK : IsCompact K) (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ δ > 0, Tendsto (fun n => μ {ω | ENNReal.ofReal ρ < efronMeasure n {w | ∃ s t : K,
      dist s t < δ ∧ ε < |bootLocProc Θ (r n) (θhat n ω) (m n) (fun i : Fin n => X i ω) w s -
        bootLocProc Θ (r n) (θhat n ω) (m n) (fun i : Fin n => X i ω) w t|}}) atTop (𝓝 0) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hcov := tendsto_cov_of_locallyUniformCovariance hcovU hr hθ0
  have hQbdd := exists_eventually_abs_localize_le_of_CRA hη hint hr hDM hD2M hD2unif hD2cont hD1
  have hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0) := fun s => by
    obtain ⟨B, hB⟩ := hQbdd ‖s‖
    exact tendsto_div_sqrt_of_eventually_abs_le' (hB.mono fun n hn => hn s le_rfl)
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  set GK : ∀ n, (Fin n → 𝒳) → LInf K := fun n x => toLInf fun s : K => localize Θ (r n) θ0
    ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s with hGKdef
  have hGK : ∀ n x (s : K), GK n x s = localize Θ (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s := fun n x s =>
    toLInf_apply (bddAbove_localize_empirical P hθ0 hmint hd hd2 (r n) hR0 x) s
  obtain ⟨δ, hδ, hlim⟩ := asymptoticallyEquicontinuous_localize_of_CRA P hη hint hr hrq hq hm
    hmint hdm hd hd2 hmom hJ0 hent htail hlip hK (hsep K hK) (hmeas K hK) hGK (ε / 3) (ρ / 2)
    (by positivity) (by positivity)
  have hW := weakConv_localize_of_CRA P hη hint hr hrq hq hm hmint hdm hd hd2 hmom hJ0 hent htail
    hlip hcov hQ hK (hsep K hK) (hmeas K hK) hGK (hG0Km K hK) (hG0Ktight K hK) (hG0Kmarg K hK)
  have hL := measure_setOf_exists_dist_lt_lt_abs_sub_le_of_weakConv hW hlim.le
  have hcond := condWeakConvOuterProb_bootLocProc_of_CRA_of_locallyUniformCovariance P hX hlawn hη
    hint hr hrq hq hm hmint hDM hD2M hD2unif hD2cont hD1 hdm hd hd2 hmom hJ0 hent htail hlip
    hcovU hsep hmeas hrate hG0Km hG0Ktight hG0Kmarg (θhat := θhat) hK
  have hmain := tendsto_measure_lt_condModulus_of_condWeakConvOuterProb hcond
    (ε := ε / 3) (η := ρ / 2) (τ := ρ / 2) (by positivity) (by positivity) (by positivity) hL
  refine ⟨δ, hδ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmain
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_⟩
  simp only [mem_ofPred_eq] at hω ⊢
  rw [show ρ / 2 + ρ / 2 = ρ by ring, show 3 * (ε / 3) = ε by ring]
  refine hω.trans_le ((measure_mono ?_).trans
    (Measure.le_map_apply (measurable_of_finite _).aemeasurable _))
  rintro w ⟨s, t, hst, hlt⟩
  refine ⟨s, t, hst, ?_⟩
  show ε < |toLInf (fun s : K => bootLocProc Θ (r n) (θhat n ω) (m n) (fun i : Fin n => X i ω) w s)
      s - toLInf (fun s : K => bootLocProc Θ (r n) (θhat n ω) (m n) (fun i : Fin n => X i ω) w s) t|
  rw [toLInf_apply (bddAbove_bootLocProc hd (hθhatΘ n ω) hR0 _ w) s,
    toLInf_apply (bddAbove_bootLocProc hd (hθhatΘ n ω) hR0 _ w) t]
  exact hlt

/-- **Lemma A.10** (online appendix, p. 9) **in the paper's unconditional form**: for a compact
`K` and every `Δₙ → 0`, `sup_{s, t ∈ K, ‖s − t‖ ≤ Δₙ} |G̃*ₙ(s) − G̃*ₙ(t)| → 0` in probability under
the joint law of the data and the bootstrap weights (`μ ⊗ efronMeasure n`).

Hypotheses: those of `exists_tendsto_measure_condModulus_bootLocProc_of_CRA` and measurability of
the events `{sup_{s, t ∈ K, ‖s − t‖ ≤ Δ} |G̃*ₙ(s) − G̃*ₙ(t)| > ε}` in the product space (`hmodm`;
the paper leaves measurability implicit). The paper's statement is for the balls
`{‖s‖ ≤ K}`; here `K` is any compact set. For the deviations from the paper's hypotheses (Conditions
CRA (ii) and (iv) and a tight Gaussian limit are used, Pollard's maximal inequality is not), see
`exists_tendsto_measure_condModulus_bootLocProc_of_CRA`; the joint statement follows from the
conditional one by Fubini's theorem.

Non-vacuity: `tendsto_measure_prod_modulus_bootLocProc_of_CRA_example` (degenerate). -/
theorem tendsto_measure_prod_modulus_bootLocProc_of_CRA (P : Measure 𝒳)
    [IsProbabilityMeasure P] [ProperSpace E] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ} (hcovU : LocallyUniformCovariance P Θ θ0 r q m C0)
    (hsep : ∀ K : Set E, IsCompact K → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m K n) ∧ 𝓖.Countable ∧ ∀ s, ∃ g : ℕ → 𝒳 → ℝ,
        (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m K n s z)))
    (hmeas : ∀ K : Set E, IsCompact K → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x =>
        indepSignedSup (closePairIncr (changingClassArray (cubeRootClass Θ r θ0 m K) n) δ) (x, e))
    {θhat : ℕ → Ω → E} (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    {K : Set E} (hK : IsCompact K)
    (hmodm : ∀ n (Δ ε : ℝ), MeasurableSet {p : Ω × (Fin n → Fin n) | ∃ s ∈ K, ∃ t ∈ K,
      ‖s - t‖ ≤ Δ ∧ ε < |bootLocProc Θ (r n) (θhat n p.1) (m n) (fun i : Fin n => X i p.1) p.2 s -
        bootLocProc Θ (r n) (θhat n p.1) (m n) (fun i : Fin n => X i p.1) p.2 t|})
    {Δ : ℕ → ℝ} (hΔ : Tendsto Δ atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (μ.prod (efronMeasure n)) {p | ∃ s ∈ K, ∃ t ∈ K, ‖s - t‖ ≤ Δ n ∧
      ε < |bootLocProc Θ (r n) (θhat n p.1) (m n) (fun i : Fin n => X i p.1) p.2 s -
        bootLocProc Θ (r n) (θhat n p.1) (m n) (fun i : Fin n => X i p.1) p.2 t|})
      atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_le_ofReal_add fun ρ hρ => ?_
  obtain ⟨δ, hδ, hc⟩ := exists_tendsto_measure_condModulus_bootLocProc_of_CRA P hX hlawn hη hint
    hr hrq hq hm hmint hDM hD2M hD2unif hD2cont hD1 hdm hd hd2 hmom hJ0 hent htail hlip hcovU hsep
    hmeas hθhatΘ hrate hG0Km hG0Ktight hG0Kmarg hK ε (ρ / 2) hε (half_pos hρ)
  refine ⟨_, hc, ?_⟩
  filter_upwards [hΔ.eventually (gt_mem_nhds hδ)] with n hn
  set S : Set Ω := {ω | ENNReal.ofReal (ρ / 2) < efronMeasure n {w | ∃ s t : K,
      dist s t < δ ∧ ε < |bootLocProc Θ (r n) (θhat n ω) (m n) (fun i : Fin n => X i ω) w s -
        bootLocProc Θ (r n) (θhat n ω) (m n) (fun i : Fin n => X i ω) w t|}} with hSdef
  rw [Measure.prod_apply (hmodm n (Δ n) ε)]
  calc ∫⁻ ω, efronMeasure n (Prod.mk ω ⁻¹' {p : Ω × (Fin n → Fin n) | ∃ s ∈ K, ∃ t ∈ K,
        ‖s - t‖ ≤ Δ n ∧ ε < |bootLocProc Θ (r n) (θhat n p.1) (m n)
          (fun i : Fin n => X i p.1) p.2 s - bootLocProc Θ (r n) (θhat n p.1) (m n)
          (fun i : Fin n => X i p.1) p.2 t|}) ∂μ
      ≤ ∫⁻ ω, ((toMeasurable μ S).indicator 1 ω + ENNReal.ofReal (ρ / 2)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ toMeasurable μ S
        · rw [indicator_of_mem hω, Pi.one_apply]
          exact prob_le_one.trans le_self_add
        · have hωS : ω ∉ S := fun h => hω (subset_toMeasurable μ S h)
          simp only [hSdef, mem_ofPred_eq, not_lt] at hωS
          rw [indicator_of_notMem hω, zero_add]
          refine (measure_mono ?_).trans hωS
          rintro w ⟨s, hs, t, ht, hst, hlt⟩
          refine ⟨⟨s, hs⟩, ⟨t, ht⟩, ?_, hlt⟩
          rw [Subtype.dist_eq, dist_eq_norm]
          exact hst.trans_lt hn
    _ = μ S + ENNReal.ofReal (ρ / 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one
          (measurableSet_toMeasurable _ _), lintegral_const, measure_univ, mul_one,
          measure_toMeasurable]
    _ ≤ ENNReal.ofReal ρ + μ S := by
        rw [add_comm]
        gcongr
        linarith

end LemmaA10

/-! ### Non-vacuity (degenerate) -/

section Example

/-- **Non-vacuity of display (10) from Condition CRA**
(`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance`,
degenerate): the zero criterion `mₙ = 0` on `ℝ` (data `z ∼ δ₀`, `Θ = ℝ`, `θ₀ = θ̂ₙ = θ̃*ₙ = 0`,
`rₙ = n`, `qₙ = n²`, `d̄ = 0`, `C₀ = 0`, `G₀ = 0`, `Mₙ = 0` with zero derivatives,
`H̃ₙ = H = (s, t) ↦ st`, limit maximizer `0`): all hypotheses, including Condition CRA (ii),
the covariance display of Condition CRA (iv), the entropy, measurability, maximal-inequality
and argmax conditions, hold, and the conditional limit is the point mass at `0`. -/
theorem condWeakConvOuterProb_reshapedBootstrap_argmax_of_locallyUniformCovariance_example :
    CondWeakConvOuterProb (Measure.dirac (0 : ℝ))
      (fun n (_ : ℝ) => (efronMeasure n).map fun _ => (n : ℝ) • ((0 : ℝ) - 0)) atTop
      ((Measure.dirac ()).map fun _ => (0 : ℝ)) := by
  have hH : ∀ s : ℝ, ContinuousLinearMap.mul ℝ ℝ s s = s * s := fun _ => rfl
  have hS : ∀ (n : ℕ) (x : Fin n → ℝ) (θ : ℝ),
      sampleMean (fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)) x θ = 0 := fun n x θ => by simp [sampleMean]
  exact condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance
    (Measure.dirac (0 : ℝ))
    (μ := Measure.dirac (0 : ℝ)) (X := fun _ => id) (fun _ => measurable_id)
    (fun n => by
      have hm : Measurable fun (ω : ℝ) (_ : Fin n) => id ω :=
        measurable_pi_iff.2 fun _ => measurable_id
      rw [pi_dirac_zero]
      ext S hS
      rw [Measure.map_apply hm hS, Measure.dirac_apply' _ (hm hS), Measure.dirac_apply' _ hS]
      rfl)
    (θ0 := (0 : ℝ)) one_pos (subset_univ _) (r := fun n => (n : ℝ)) (q := fun n => (n : ℝ) ^ 2)
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun n => by ring)
    (by filter_upwards [eventually_gt_atTop 0] with n hn; exact pow_pos (Nat.cast_pos.2 hn) 2)
    (m := fun _ _ _ => (0 : ℝ)) (fun _ _ => measurable_const) (fun _ _ _ => integrable_const _)
    (DM := fun _ _ => 0) (D2M := fun _ _ => 0) (D2M0 := fun _ => 0)
    (fun _ θ _ => by simp only [integral_zero]; exact hasFDerivAt_const 0 θ)
    (fun _ θ _ => hasFDerivAt_const _ θ)
    (fun ε hε => Eventually.of_forall fun _ _ _ => by simp [hε.le]) continuousAt_const
    (by simp)
    (dbar := fun _ _ _ => 0) (fun _ _ => measurable_const) (fun _ _ _ _ _ _ => by simp)
    (fun _ _ => memLp_const _) (A := 0) (Eventually.of_forall fun _ _ _ _ => by simp)
    (J0 := fun _ => 0) tendsto_const_nhds
    (Eventually.of_forall fun _ _ _ _ x => iSup_le fun _ => iSup_le fun _ => iSup_le fun hy =>
      absurd (by simp) hy)
    (fun _ _ ε hε => ⟨0, Eventually.of_forall fun _ => by simp [hε.le]⟩)
    (fun _ _ => ⟨0, Eventually.of_forall fun _ _ _ _ _ => by simp⟩) (C0 := fun _ _ => 0)
    (fun _ _ _ _ _ ε hε => Eventually.of_forall fun _ _ _ _ => by simp [hε.le])
    (fun K' _ n => ⟨range (cubeRootClass (univ : Set ℝ) (fun n => (n : ℝ)) 0
      (fun _ _ _ => (0 : ℝ)) K' n), subset_rfl,
      (countable_singleton (0 : ℝ → ℝ)).mono (by rintro _ ⟨s, rfl⟩; exact cubeRootClass_zero n s),
      fun s => ⟨fun _ => _, fun _ => ⟨s, rfl⟩, fun z => tendsto_const_nhds⟩⟩)
    (fun K' _ n δ _ e => by
      convert (measurable_const (a := (0 : ℝ≥0∞))) using 1
      funext x
      simp [indepSignedSup, closePairIncr, changingClassArray, cubeRootClass_zero])
    (θhat := fun _ _ => 0) (fun _ => measurable_const)
    (fun ε hε => by simp [not_lt.2 hε.le]) (fun _ _ => mem_univ _)
    (fun ε hε => ⟨0, Eventually.of_forall fun _ => by simp⟩)
    (Ht := fun _ _ => ContinuousLinearMap.mul ℝ ℝ) (H := ContinuousLinearMap.mul ℝ ℝ)
    (fun ε hε => by simp [not_lt.2 hε.le]) (κ := 1 / 2) one_half_pos
    (fun h => by rw [hH, Real.norm_eq_abs, sq_abs]; nlinarith)
    (K0 := 0) (A0 := 0) (C := 0) (A' := 0) (e0 := fun _ => 0) (e := fun _ _ => 0)
    (Eventually.of_forall fun n => (outerLIntegral_le_lintegral (U := fun _ => 0)
      measurable_const fun p => by simp [hS]).trans (by simp))
    (Eventually.of_forall fun _ => by simp)
    (Eventually.of_forall fun n δ _ _ => (outerLIntegral_le_lintegral (U := fun _ => 0)
      measurable_const fun p => by simp [hS, MEstimators.locSup]).trans (by simp))
    (Eventually.of_forall fun _ _ _ _ => by simp)
    (P' := Measure.dirac ()) (G0 := fun _ _ => 0) (G0K := fun K' _ => 0)
    (fun _ _ _ _ => rfl) (fun _ _ => aemeasurable_const)
    (fun K' _ ε hε => ⟨{0}, isCompact_singleton, by simp [hε.le]⟩)
    (fun K' _ k c => by
      simp only [Measure.map_const, measure_univ, one_smul]
      rw [show (Matrix.of fun (_ _ : Fin k) => (0 : ℝ)) = 0 from rfl,
        multivariateGaussian_zero_zero]
      have h0 : coordVec c (0 : LInf K') = 0 := by ext j; simp [coordVec]
      ext S hS
      rw [Measure.map_apply (continuous_coordVec c).measurable hS,
        Measure.dirac_apply' _ ((continuous_coordVec c).measurable hS),
        Measure.dirac_apply' _ hS]
      simp only [Set.indicator]
      split_ifs with h1 h2 h2 <;> simp_all [Set.mem_preimage])
    (θt := fun _ _ _ => 0) (fun _ => measurable_const) (fun _ _ _ => mem_univ _)
    (fun ε hε => by
      refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun n => ?_
      symm
      refine measure_mono_null (fun p hp => ?_) measure_empty
      exfalso
      obtain ⟨θ, -, hθ⟩ := hp
      simp only [reshape, quadDrift, hS, sub_zero, sub_self, hH, zero_add] at hθ
      have : 0 ≤ ε / (n : ℝ) ^ 2 := div_nonneg hε.le (sq_nonneg _)
      nlinarith [sq_nonneg θ])
    (sl := fun _ => 0) measurable_const
    (by
      refine Eventually.of_forall fun _ => ⟨?_, fun s hs => ?_⟩
      · exact (continuous_const.add (continuous_const.mul
          ((ContinuousLinearMap.mul ℝ ℝ).continuous₂.comp
            (continuous_id.prodMk continuous_id)))).upperSemicontinuous
      · simp only [hH]
        have : 0 < s * s := mul_self_pos.2 hs
        linarith)
    (fun ε hε => ⟨{0}, isCompact_singleton, by simp⟩)

/-- The bootstrap process of the zero criterion vanishes. -/
theorem bootLocProc_zero (r θh : ℝ) {n : ℕ} (x : Fin n → ℝ) (w : Fin n → Fin n) (s : ℝ) :
    bootLocProc (univ : Set ℝ) r θh (fun _ _ => (0 : ℝ)) x w s = 0 := by
  simp [bootLocProc, localize, sampleMean]

/-- **Non-vacuity of Lemma A.10 in the unconditional form**
(`tendsto_measure_prod_modulus_bootLocProc_of_CRA`, degenerate): the zero criterion of
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_locallyUniformCovariance_example`
on `K = [−1, 1]`, with `Δₙ = 1/(n + 1)` and `ε = 1`; all hypotheses, including the
measurability of the joint events, hold. -/
theorem tendsto_measure_prod_modulus_bootLocProc_of_CRA_example :
    Tendsto (fun n => ((Measure.dirac (0 : ℝ)).prod (efronMeasure n))
      {p | ∃ s ∈ closedBall (0 : ℝ) 1, ∃ t ∈ closedBall (0 : ℝ) 1,
        ‖s - t‖ ≤ 1 / ((n : ℝ) + 1) ∧
        1 < |bootLocProc (univ : Set ℝ) (n : ℝ) 0 (fun _ _ => (0 : ℝ))
            (fun _ : Fin n => p.1) p.2 s -
          bootLocProc (univ : Set ℝ) (n : ℝ) 0 (fun _ _ => (0 : ℝ))
            (fun _ : Fin n => p.1) p.2 t|}) atTop (𝓝 0) := by
  exact tendsto_measure_prod_modulus_bootLocProc_of_CRA (Measure.dirac (0 : ℝ))
    (μ := Measure.dirac (0 : ℝ)) (X := fun _ => id) (fun _ => measurable_id)
    (fun n => by
      have hm : Measurable fun (ω : ℝ) (_ : Fin n) => id ω :=
        measurable_pi_iff.2 fun _ => measurable_id
      rw [pi_dirac_zero]
      ext S hS
      rw [Measure.map_apply hm hS, Measure.dirac_apply' _ (hm hS), Measure.dirac_apply' _ hS]
      rfl)
    (θ0 := (0 : ℝ)) one_pos (subset_univ _) (r := fun n => (n : ℝ)) (q := fun n => (n : ℝ) ^ 2)
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun n => by ring)
    (by filter_upwards [eventually_gt_atTop 0] with n hn; exact pow_pos (Nat.cast_pos.2 hn) 2)
    (m := fun _ _ _ => (0 : ℝ)) (fun _ _ => measurable_const) (fun _ _ _ => integrable_const _)
    (DM := fun _ _ => 0) (D2M := fun _ _ => 0) (D2M0 := fun _ => 0)
    (fun _ θ _ => by simp only [integral_zero]; exact hasFDerivAt_const 0 θ)
    (fun _ θ _ => hasFDerivAt_const _ θ)
    (fun ε hε => Eventually.of_forall fun _ _ _ => by simp [hε.le]) continuousAt_const
    (by simp)
    (dbar := fun _ _ _ => 0) (fun _ _ => measurable_const) (fun _ _ _ _ _ _ => by simp)
    (fun _ _ => memLp_const _) (A := 0) (Eventually.of_forall fun _ _ _ _ => by simp)
    (J0 := fun _ => 0) tendsto_const_nhds
    (Eventually.of_forall fun _ _ _ _ x => iSup_le fun _ => iSup_le fun _ => iSup_le fun hy =>
      absurd (by simp) hy)
    (fun _ _ ε hε => ⟨0, Eventually.of_forall fun _ => by simp [hε.le]⟩)
    (fun _ _ => ⟨0, Eventually.of_forall fun _ _ _ _ _ => by simp⟩) (C0 := fun _ _ => 0)
    (fun _ _ _ _ _ ε hε => Eventually.of_forall fun _ _ _ _ => by simp [hε.le])
    (fun K' _ n => ⟨range (cubeRootClass (univ : Set ℝ) (fun n => (n : ℝ)) 0
      (fun _ _ _ => (0 : ℝ)) K' n), subset_rfl,
      (countable_singleton (0 : ℝ → ℝ)).mono (by rintro _ ⟨s, rfl⟩; exact cubeRootClass_zero n s),
      fun s => ⟨fun _ => _, fun _ => ⟨s, rfl⟩, fun z => tendsto_const_nhds⟩⟩)
    (fun K' _ n δ _ e => by
      convert (measurable_const (a := (0 : ℝ≥0∞))) using 1
      funext x
      simp [indepSignedSup, closePairIncr, changingClassArray, cubeRootClass_zero])
    (θhat := fun _ _ => 0) (fun _ _ => mem_univ _)
    (fun ε hε => ⟨0, Eventually.of_forall fun _ => by simp⟩)
    (P' := Measure.dirac ()) (G0K := fun K' _ => 0) (fun _ _ => aemeasurable_const)
    (fun K' _ ε hε => ⟨{0}, isCompact_singleton, by simp [hε.le]⟩)
    (fun K' _ k c => by
      simp only [Measure.map_const, measure_univ, one_smul]
      rw [show (Matrix.of fun (_ _ : Fin k) => (0 : ℝ)) = 0 from rfl,
        multivariateGaussian_zero_zero]
      have h0 : coordVec c (0 : LInf K') = 0 := by ext j; simp [coordVec]
      ext S hS
      rw [Measure.map_apply (continuous_coordVec c).measurable hS,
        Measure.dirac_apply' _ ((continuous_coordVec c).measurable hS),
        Measure.dirac_apply' _ hS]
      simp only [Set.indicator]
      split_ifs with h1 h2 h2 <;> simp_all [Set.mem_preimage])
    (isCompact_closedBall 0 1)
    (fun n Δ ε => by
      simp only [bootLocProc_zero, sub_zero, abs_zero]
      exact MeasurableSet.const _)
    (Δ := fun n => 1 / ((n : ℝ) + 1)) tendsto_one_div_add_atTop_nhds_zero_nat 1 one_pos

end Example

end CubeRoot

end EmpiricalProcess
