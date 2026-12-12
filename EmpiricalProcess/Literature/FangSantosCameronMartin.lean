/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosContiguity

/-!
# Fang and Santos (2019): the Gaussian step of Theorem 3.1

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Theorem 3.1 (p. 388), and its Supplementary Appendix, proof of Theorem 3.1
(pp. 7–9, displays (S.31)–(S.40)). The rest of Theorem 3.1 is in
`Literature/FangSantosBootstrap.lean`: necessity of display (S.31)
(`HadamardDirDiff.map_translate_eq_of_standardBootstrap`) and the equivalence
`HadamardDirDiff.standardBootstrap_iff_hadamardDiff`, which takes the step proved here as its
hypothesis `hGauss`.

## The step

Let `G₀ ∼ L` be Gaussian on a separable Banach space `D` (Mathlib's `IsGaussian`), `m = E G₀`,
and let `φ' : D → E` be continuous and positively homogeneous on the support `D₀` of `L`, a
closed subspace. If `φ'(G₀ + a) − φ'(a) ∼ φ'(G₀)` for every `a ∈ D₀` (display (S.31)), then
`φ'` is linear on `D₀`. The argument follows the supplement:

* **Cameron–Martin formula** (display (S.35)) for the shifts
  `h_ℓ = E[ℓ(G₀ − m)(G₀ − m)]` (`cmShift`), `ℓ ∈ D*`: the law of `G₀ − m + h_ℓ` has density
  `exp(ℓ − σ²/2)`, `σ² = Var ℓ(G₀)`, with respect to the law of `G₀ − m`
  (`map_add_cmShift_eq_withDensity`). It is proved here, by comparing characteristic
  functionals (through `leCamLaw_map_logNormalTilt_eq` of `Literature/FangSantosContiguity.lean`).
* **Differentiation at `r = 0`** ((S.36)–(S.40)): along `r h_ℓ`, `r > 0`, (S.31), positive
  homogeneity and the Cameron–Martin formula give
  `g(h_ℓ) = E[g(G₀) (exp(r ℓ(G₀ − m) − r² σ²/2) − 1)/r]` for `g = e ∘ φ'`, `e ∈ E*`, and
  dominated convergence gives `e(φ'(h_ℓ)) = E[e(φ'(G₀)) ℓ(G₀ − m)]`
  (`apply_cmShift_eq_integral_mul`), which is linear in `ℓ`. Hence `φ'` is linear on
  `{h_ℓ : ℓ ∈ D*}` and, by continuity, on its closure (`isLinearOn_closure_range_cmShift`).
* **Density** of `{h_ℓ}` in the support (the step for which the supplement, p. 9, cites
  Davydov, Lifshits and Smorodina (1998), Proposition 7.4 (ii)): proved here as
  `subset_closure_range_cmShift_of_ball_pos`, by the Hahn–Banach theorem. A functional `ℓ`
  vanishing on `{h_ℓ}` has `E[ℓ(G₀ − m)²] = ℓ(h_ℓ) = 0`, so it is constant on the support.

No literature result enters as a hypothesis.

## Main declarations

* `cmShift`, `map_add_cmShift_eq_withDensity` — the Cameron–Martin formula (S.35) for the shifts
  `h_ℓ` (Davydov, Lifshits and Smorodina (1998), Theorem 7.1, as cited in the supplement p. 8;
  Bogachev (1998), Corollary 2.4.3, p. 61); `integral_add_cmShift`, `integrable_add_cmShift_iff`.
* `apply_cmShift_eq_integral_mul` — (S.36)–(S.40) for real-valued `g`.
* `isLinearOn_closure_range_cmShift` — linearity on the closure of `{h_ℓ}`.
* `subset_closure_range_cmShift_of_ball_pos` — a subspace inside the support lies in the
  closure of `{h_ℓ}`.
* `isLinearOn_of_map_translate_eq` — **the Gaussian step**, in the form of the hypothesis
  `hGauss` of `HadamardDirDiff.standardBootstrap_iff_hadamardDiff`.
* `HadamardDirDiff.standardBootstrap_iff_hadamardDiff_of_isGaussian` — **Theorem 3.1** with the
  Gaussian step proved; `HadamardDirDiff.not_standardBootstrap_of_not_isGaussian_of_isGaussian` —
  **Corollary 3.1** likewise.
* Non-vacuity, on `D = ℝ` with `G₀ ∼ N(0, 1)` (`cmShift_gaussianReal`: `h_ℓ = ℓ(1)`):
  `not_forall_map_translate_eq_max_zero` ((S.31) fails for `φ'(h) = max{h, 0}`),
  `isLinearOn_two_mul_gaussianReal` (the linear case), and
  `not_standardBootstrap_max_zero_of_isGaussian` (Example 2.1 (cont.), p. 391, at `θ₀ = 0`:
  Theorem 3.1 with every hypothesis on `φ`, `L` and `D₀` discharged; the data hypotheses
  `hconv`, `hboot` remain, as in `not_standardBootstrap_max_zero`).

## Deviations from the paper

* **Separability.** `D` is a separable Banach space (`SecondCountableTopology`, `CompleteSpace`),
  which Mathlib's characteristic-functional uniqueness (`Measure.ext_of_charFunDual`) and
  Fernique's theorem require. The paper allows any Banach space `D` with a tight `G₀`, for
  example `ℓ^∞(T)`; there the support of `G₀` is separable (Lemma S.3.7), but this file does not
  pass to it, so non-separable `D` is not covered here. The non-separable case (any Banach
  space `D`) is in `Literature/FangSantosOpen.lean`, which passes to the separable support
  (`HadamardDirDiff.standardBootstrap_iff_hadamardDiff_of_isGaussian_of_completeSpace`).
* **Support.** The paper's `D₀` is the support of `G₀`, assumed a vector subspace. Here `D₀` is a
  closed subspace (`hD₀`) with `L(D₀ᶜ) = 0` and contained in the support (`hsupp`), which makes
  it the support; that the mean lies in `D₀` is derived. Lemma S.3.7 is not formalized.
* First moments in place of characteristic functions in (S.36)–(S.40): `e ∘ φ'` grows linearly on
  `D₀` (positive homogeneity and continuity at `0`, `exists_abs_le_mul_norm`) and `G₀` has a
  first moment (Fernique's theorem, Mathlib's `IsGaussian.integrable_id`), so `E e(φ'(G₀))` exists
  and the device `C(t₀) t₀ ≠ 0` is not needed. The majorant of (S.38)–(S.39) is replaced by
  `|e(φ'(G₀))| (1 + σ²/2)(e^{2ℓ} + e^{−2ℓ})`, integrable by the Cameron–Martin formula at `±2ℓ`.
* The Cameron–Martin formula is proved only for the shifts `h_ℓ`, `ℓ ∈ D*`, not for the whole
  Cameron–Martin space; these shifts suffice, since they are dense in the support.
* Linearity of `φ'` is obtained from linearity of every `e ∘ φ'` by the Hahn–Banach theorem
  (`SeparatingDual.eq_iff_forall_dual_eq`), in place of Lemma A.2 of van der Vaart (1991).
* Positive homogeneity of `φ'` on `D₀`, used in (S.36), is derived in Theorem 3.1 from the domain
  condition `P + t x ∈ D_φ` for small `t > 0` (`HadamardDirDiff.map_smul_of_pos`).
* As in `Literature/FangSantosBootstrap.lean`, Theorem 3.1 is stated for uniform bootstrap
  weights.

## Not formalized

* Lemma S.3.7 in full. Its separability part (stated there for Gaussian `G₀`; Gaussianity is
  not needed), which is what the non-separable case uses, is
  `isSeparable_of_isCompact_subset_compl_le` in `Literature/FangSantosOpen.lean`.
* The Cameron–Martin theorem for general shifts in the Cameron–Martin space (quasi-invariance),
  and the reverse inclusion "support ⊆ closure of the Cameron–Martin space".
* The application to AVaR with a flat distribution function (see
  `Literature/DistortionBootstrap.lean`), which needs the limit identified as a Gaussian law on
  the weighted space together with its support.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

section CameronMartin

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- The **Cameron–Martin element** of `ℓ ∈ D*` for a law `μ` with mean `m = ∫ x dμ`:
`h_ℓ = ∫ ℓ(x − m) (x − m) dμ(x)`, the image of `ℓ` under the covariance operator. For a centred
Gaussian `G₀ ∼ μ` it is `E[ℓ(G₀) G₀]`, and every `b ∈ D*` has `b(h_ℓ) = Cov(b(G₀), ℓ(G₀))`. -/
noncomputable def cmShift (μ : Measure D) (ℓ : StrongDual ℝ D) : D :=
  ∫ x, ℓ (x - ∫ y, y ∂μ) • (x - ∫ y, y ∂μ) ∂μ

omit [BorelSpace D] in
theorem cmShift_of_integral_eq_zero {μ : Measure D} (hμ : ∫ x, x ∂μ = 0) (ℓ : StrongDual ℝ D) :
    cmShift μ ℓ = ∫ x, ℓ x • x ∂μ := by
  simp [cmShift, hμ]

variable [CompleteSpace D] [SecondCountableTopology D] {μ : Measure D} [IsGaussian μ]

theorem integrable_smul_self (ℓ : StrongDual ℝ D) : Integrable (fun x => ℓ x • x) μ := by
  have h2 : Integrable (fun x => ‖x‖ ^ 2) μ :=
    (IsGaussian.memLp_two_id (μ := μ)).integrable_norm_pow (by norm_num)
  refine (h2.const_mul ‖ℓ‖).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ℓ.le_opNorm x) (norm_nonneg x)

theorem apply_cmShift (hμ : ∫ x, x ∂μ = 0) (ℓ b : StrongDual ℝ D) :
    b (cmShift μ ℓ) = ∫ x, b x * ℓ x ∂μ := by
  rw [cmShift_of_integral_eq_zero hμ, ← b.integral_comp_comm (integrable_smul_self ℓ)]
  simp [mul_comm]

theorem cmShift_add (hμ : ∫ x, x ∂μ = 0) (ℓ ℓ' : StrongDual ℝ D) :
    cmShift μ (ℓ + ℓ') = cmShift μ ℓ + cmShift μ ℓ' := by
  simp only [cmShift_of_integral_eq_zero hμ]
  rw [← integral_add (integrable_smul_self ℓ) (integrable_smul_self ℓ')]
  congr 1
  ext x
  simp [add_smul]

omit [BorelSpace D] [CompleteSpace D] [SecondCountableTopology D] [IsGaussian μ] in
theorem cmShift_smul (hμ : ∫ x, x ∂μ = 0) (c : ℝ) (ℓ : StrongDual ℝ D) :
    cmShift μ (c • ℓ) = c • cmShift μ ℓ := by
  simp only [cmShift_of_integral_eq_zero hμ]
  rw [← integral_smul]
  congr 1
  ext x
  simp [mul_smul]

theorem integral_strongDual_eq_zero_of_mean_zero (hμ : ∫ x, x ∂μ = 0) (ℓ : StrongDual ℝ D) :
    ∫ x, ℓ x ∂μ = 0 := by
  rw [IsGaussian.integral_dual, hμ, map_zero]

/-- **The Cameron–Martin formula** for the shifts `h_ℓ` (Fang and Santos (2019), Supplementary
Appendix display (S.35), p. 8, citing Davydov, Lifshits and Smorodina (1998), Theorem 7.1;
Bogachev (1998), Corollary 2.4.3, p. 61): for a centred Gaussian `μ` on a separable Banach
space and `ℓ ∈ D*` with `σ² = Var ℓ`, the law of `G₀ + h_ℓ` has density
`exp(ℓ − σ²/2)` with respect to `μ`. -/
theorem map_add_cmShift_eq_withDensity (hμ : ∫ x, x ∂μ = 0) (ℓ : StrongDual ℝ D) :
    μ.map (· + cmShift μ ℓ) =
      μ.withDensity fun x => ENNReal.ofReal (Real.exp (ℓ x - Var[ℓ; μ] / 2)) := by
  set T : D →L[ℝ] D × ℝ := (ContinuousLinearMap.id ℝ D).prod ℓ with hT
  have hTx : ∀ x, T x = (x, ℓ x) := fun x => rfl
  set N : Measure (D × ℝ) := μ.map T with hN
  have hTm : Measurable T := T.continuous.measurable
  have hcent : ∀ ℓ' : StrongDual ℝ (D × ℝ), ∫ p, ℓ' p ∂N = 0 := by
    intro ℓ'
    rw [hN, integral_map hTm.aemeasurable ℓ'.continuous.aestronglyMeasurable]
    exact integral_strongDual_eq_zero_of_mean_zero hμ (ℓ'.comp T)
  have hcov : ∀ b : StrongDual ℝ D, cov[fun p => b p.1, Prod.snd; N] = b (cmShift μ ℓ) := by
    intro b
    rw [hN, covariance_map (by fun_prop) (by fun_prop) hTm.aemeasurable, apply_cmShift hμ,
      covariance]
    simp only [Function.comp_apply, hTx]
    rw [integral_strongDual_eq_zero_of_mean_zero hμ b,
      integral_strongDual_eq_zero_of_mean_zero hμ ℓ]
    simp
  have hvar : Var[Prod.snd; N] = Var[ℓ; μ] := by
    rw [hN, variance_map (by fun_prop) hTm.aemeasurable]
    rfl
  have key := leCamLaw_map_logNormalTilt_eq N hcent hcov
  have hfst : N.map Prod.fst = μ := by
    rw [hN, Measure.map_map measurable_fst hTm]
    exact Measure.map_id
  rw [hfst, hvar] at key
  rw [← key]
  ext B hB
  have htm : Measurable (logNormalTilt (D := D) Var[ℓ; μ]) :=
    (continuous_logNormalTilt _).measurable
  rw [leCamLaw_apply _ hB, withDensity_apply _ hB,
    setLIntegral_map (measurable_fst hB) (by fun_prop) htm,
    hN, setLIntegral_map ((measurable_fst hB).preimage htm) (by fun_prop) hTm]
  rfl

/-- The Cameron–Martin formula in integral form: `E F(G₀ + h_ℓ) = E[exp(ℓ(G₀) − σ²/2) F(G₀)]`. -/
theorem integral_add_cmShift (hμ : ∫ x, x ∂μ = 0) (ℓ : StrongDual ℝ D) {F : D → ℝ}
    (hF : Measurable F) :
    ∫ x, F (x + cmShift μ ℓ) ∂μ = ∫ x, Real.exp (ℓ x - Var[ℓ; μ] / 2) * F x ∂μ := by
  rw [← integral_map (measurable_add_const _).aemeasurable hF.aestronglyMeasurable,
    map_add_cmShift_eq_withDensity hμ, integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The Cameron–Martin formula transfers integrability: `F(G₀ + h_ℓ)` is integrable iff
`exp(ℓ(G₀) − σ²/2) F(G₀)` is. -/
theorem integrable_add_cmShift_iff (hμ : ∫ x, x ∂μ = 0) (ℓ : StrongDual ℝ D) {F : D → ℝ}
    (hF : Measurable F) :
    Integrable (fun x => F (x + cmShift μ ℓ)) μ ↔
      Integrable (fun x => Real.exp (ℓ x - Var[ℓ; μ] / 2) * F x) μ := by
  refine (integrable_map_measure hF.aestronglyMeasurable
    (measurable_add_const _).aemeasurable).symm.trans ?_
  rw [map_add_cmShift_eq_withDensity hμ, integrable_withDensity_iff_integrable_smul'
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

end CameronMartin

section Elementary

/-- `|eᵃ − 1| ≤ |a| max(eᵃ, 1)`. -/
theorem abs_exp_sub_one_le_mul_max (a : ℝ) :
    |Real.exp a - 1| ≤ |a| * max (Real.exp a) 1 := by
  rcases le_total 0 a with ha | ha
  · have h1 := Real.add_one_le_exp (-a)
    have e : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have h2 : 1 ≤ Real.exp a := Real.one_le_exp ha
    rw [abs_of_nonneg (by linarith), abs_of_nonneg ha, max_eq_left h2]
    nlinarith [Real.exp_pos a]
  · have h1 := Real.add_one_le_exp a
    have h2 : Real.exp a ≤ 1 := Real.exp_le_one_iff.2 ha
    rw [abs_of_nonpos (by linarith), abs_of_nonpos ha, max_eq_right h2]
    linarith

/-- The domination used for (S.37)–(S.39): for `0 < r ≤ 1` and `s ≥ 0`,
`|(exp(r t − r² s) − 1)/r| ≤ (1 + s)(e^{2t} + e^{−2t})`. -/
theorem abs_exp_sub_one_div_le {r t s : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    |(Real.exp (r * t - r ^ 2 * s) - 1) / r| ≤
      (1 + s) * (Real.exp (2 * t) + Real.exp (-2 * t)) := by
  set a := r * t - r ^ 2 * s with ha
  have h1 := abs_exp_sub_one_le_mul_max a
  have hat : |a| ≤ r * (|t| + s) := by
    have e1 : r * t ≤ r * |t| := mul_le_mul_of_nonneg_left (le_abs_self t) hr.le
    have e2 : -(r * |t|) ≤ r * t := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le t) hr.le; linarith
    have e3 : r ^ 2 * s ≤ r * s := by
      have : r ^ 2 ≤ r := by nlinarith
      exact mul_le_mul_of_nonneg_right this hs
    have e4 : 0 ≤ r ^ 2 * s := by positivity
    rw [abs_le]; constructor <;> linarith
  have hmax : max (Real.exp a) 1 ≤ Real.exp |t| := by
    refine max_le (Real.exp_le_exp.2 ?_) (Real.one_le_exp (abs_nonneg t))
    nlinarith [le_abs_self t, abs_nonneg t, sq_nonneg r]
  have hE : Real.exp |t| * Real.exp |t| ≤ Real.exp (2 * t) + Real.exp (-2 * t) := by
    rw [← Real.exp_add]
    rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, show t + t = 2 * t by ring]; linarith [Real.exp_pos (-2 * t)]
    · rw [h, show -t + -t = -2 * t by ring]; linarith [Real.exp_pos (2 * t)]
  have ht1 : |t| + 1 ≤ Real.exp |t| := Real.add_one_le_exp _
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  have h3 : |Real.exp a - 1| ≤ r * (|t| + s) * Real.exp |t| :=
    h1.trans (mul_le_mul hat hmax (by positivity) (by positivity))
  have he1 : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
  have h5 : |t| + s ≤ (1 + s) * Real.exp |t| := by
    have := mul_le_mul_of_nonneg_left he1 hs; linarith
  have h4 : (|t| + s) * Real.exp |t| ≤ (1 + s) * (Real.exp |t| * Real.exp |t|) := by
    have := mul_le_mul_of_nonneg_right h5 (Real.exp_pos |t|).le; linarith
  have h6 : (1 + s) * (Real.exp |t| * Real.exp |t|) ≤
      (1 + s) * (Real.exp (2 * t) + Real.exp (-2 * t)) :=
    mul_le_mul_of_nonneg_left hE (by linarith)
  have h7 := mul_le_mul_of_nonneg_left (h4.trans h6) hr.le
  linarith

/-- `|t| ≤ e^{2t} + e^{−2t}`. -/
theorem abs_le_exp_add_exp (t : ℝ) : |t| ≤ Real.exp (2 * t) + Real.exp (-2 * t) := by
  have h1 : |t| + 1 ≤ Real.exp |t| := Real.add_one_le_exp _
  have h2 : Real.exp |t| ≤ Real.exp (2 * t) + Real.exp (-2 * t) := by
    rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
      have := Real.exp_le_exp.2 (show t ≤ 2 * t by linarith [h ▸ abs_nonneg t])
      linarith [Real.exp_pos (-2 * t)]
    · rw [h]
      have := Real.exp_le_exp.2 (show -t ≤ -2 * t by linarith [h ▸ abs_nonneg t])
      linarith [Real.exp_pos (2 * t)]
  linarith

/-- A positively homogeneous function continuous at `0` grows at most linearly on a subspace:
`|g(x)| ≤ C‖x‖` for `x ∈ D₀`. -/
theorem exists_abs_le_mul_norm {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {D₀ : Submodule ℝ D} {g : D → ℝ} (hg : ContinuousAt g 0)
    (hhom : ∀ x ∈ D₀, ∀ r : ℝ, 0 < r → g (r • x) = r * g x) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ D₀, |g x| ≤ C * ‖x‖ := by
  have hg0 : g 0 = 0 := by
    have := hhom 0 D₀.zero_mem 2 two_pos
    rw [smul_zero] at this
    linarith
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hg 1 one_pos
  refine ⟨2 / δ, by positivity, fun x hx => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [hg0]
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set r := δ / (2 * ‖x‖) with hr
  have hr0 : 0 < r := by positivity
  have hrx : ‖r • x‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hr]
    field_simp
    linarith
  have h1 := hδg (x := r • x) (by rwa [dist_zero_right])
  rw [hg0, dist_zero_right, Real.norm_eq_abs, hhom x hx r hr0, abs_mul, abs_of_pos hr0] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  have : r * |g x| * (2 * ‖x‖) < 2 * ‖x‖ := by nlinarith
  rw [show r * |g x| * (2 * ‖x‖) = δ * |g x| by rw [hr]; field_simp] at this
  linarith

end Elementary

section GaussianStep

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  [CompleteSpace D] [SecondCountableTopology D] {μ : Measure D} [IsGaussian μ]

omit [BorelSpace D] [CompleteSpace D] [SecondCountableTopology D] [IsGaussian μ] in
theorem variance_smul_strongDual (r : ℝ) (ℓ : StrongDual ℝ D) :
    Var[⇑(r • ℓ); μ] = r ^ 2 * Var[ℓ; μ] := by
  rw [show (⇑(r • ℓ) : D → ℝ) = fun x => r * ℓ x from funext fun x => by simp]
  exact variance_const_mul r ℓ μ

/-- Integrability of `g(G₀ + b)` for `b ∈ D₀` when `g` grows linearly on `D₀` (Fernique). -/
theorem integrable_comp_add_add {D₀ : Submodule ℝ D} (hμD₀ : ∀ᵐ x ∂μ, x ∈ D₀) {g : D → ℝ}
    (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x ∈ D₀, |g x| ≤ C * ‖x‖) {b : D}
    (hb : b ∈ D₀) : Integrable (fun x => g (x + b)) μ := by
  refine (((IsGaussian.integrable_id (μ := μ)).norm.add (integrable_const ‖b‖)).const_mul C
    ).mono' (by fun_prop) ?_
  filter_upwards [hμD₀] with x hx
  rw [Real.norm_eq_abs]
  refine (hC _ (D₀.add_mem hx hb)).trans ?_
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hC0

variable (hμ : ∫ x, x ∂μ = 0) {D₀ : Submodule ℝ D} (hμD₀ : ∀ᵐ x ∂μ, x ∈ D₀) {m : D}
  (hm : m ∈ D₀) {g : D → ℝ} (hg : Continuous g)
  (hhom : ∀ x ∈ D₀, ∀ r : ℝ, 0 < r → g (r • x) = r * g x) {ℓ : StrongDual ℝ D}
  (hℓ : cmShift μ ℓ ∈ D₀)
include hμ hμD₀ hm hg hhom hℓ

/-- `g(G₀ + m) e^{c ℓ(G₀)}` is integrable for every real `c` (through the Cameron–Martin
formula for the shift `h_{cℓ}`). -/
theorem integrable_comp_add_mul_exp (c : ℝ) :
    Integrable (fun x => g (x + m) * Real.exp (c * ℓ x)) μ := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_mul_norm hg.continuousAt hhom
  have hb : cmShift μ (c • ℓ) + m ∈ D₀ := by
    rw [cmShift_smul hμ]
    exact D₀.add_mem (D₀.smul_mem c hℓ) hm
  have h1 := integrable_comp_add_add hμD₀ hg hC0 hC hb
  have h2 : Integrable (fun x => g (x + cmShift μ (c • ℓ) + m)) μ := by
    simpa only [add_assoc] using h1
  have h3 := (integrable_add_cmShift_iff hμ (c • ℓ) (F := fun y => g (y + m))
    (by fun_prop)).1 h2
  refine (h3.const_mul (Real.exp (Var[⇑(c • ℓ); μ] / 2))).congr (ae_of_all _ fun x => ?_)
  have hcx : (c • ℓ) x = c * ℓ x := by simp
  dsimp only
  rw [hcx, ← mul_assoc, ← Real.exp_add, show Var[⇑(c • ℓ); μ] / 2 + (c * ℓ x - Var[⇑(c • ℓ); μ] / 2)
    = c * ℓ x by ring, mul_comm]

/-- The integrable majorant of (S.38)–(S.39). -/
theorem integrable_majorant :
    Integrable (fun x => (1 + Var[ℓ; μ] / 2) *
      (|g (x + m) * Real.exp (2 * ℓ x)| + |g (x + m) * Real.exp (-2 * ℓ x)|)) μ :=
  ((integrable_comp_add_mul_exp hμ hμD₀ hm hg hhom hℓ 2).abs.add
    (integrable_comp_add_mul_exp hμ hμD₀ hm hg hhom hℓ (-2)).abs).const_mul _

/-- `g(G₀ + m) ℓ(G₀)` is integrable. -/
theorem integrable_comp_add_mul_apply : Integrable (fun x => g (x + m) * ℓ x) μ := by
  refine (integrable_majorant hμ hμD₀ hm hg hhom hℓ).mono' (by fun_prop)
    (ae_of_all _ fun x => ?_)
  have hv : 0 ≤ Var[ℓ; μ] / 2 := by have := variance_nonneg ℓ μ; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _)]
  have := abs_le_exp_add_exp (ℓ x)
  have h0 := abs_nonneg (g (x + m))
  nlinarith [Real.exp_pos (2 * ℓ x), Real.exp_pos (-2 * ℓ x), mul_nonneg h0 hv]

/-- The identity behind (S.36)–(S.37): if (S.31) holds along `r h_ℓ`, `r > 0`, then
`g(h_ℓ) = E[g(G₀ + m) (exp(r ℓ(G₀) − r² σ²/2) − 1)/r]` for every `r > 0`. -/
theorem apply_cmShift_eq_integral_slope
    (hS : ∀ r : ℝ, 0 < r → μ.map (fun x => g (x + m + cmShift μ (r • ℓ)) - g (cmShift μ (r • ℓ)))
      = μ.map (fun x => g (x + m)))
    {r : ℝ} (hr : 0 < r) :
    g (cmShift μ ℓ) = ∫ x, g (x + m) *
      ((Real.exp (r * ℓ x - r ^ 2 * (Var[ℓ; μ] / 2)) - 1) / r) ∂μ := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_mul_norm hg.continuousAt hhom
  set h := cmShift μ ℓ with hh
  have hrh : cmShift μ (r • ℓ) = r • h := cmShift_smul hμ r ℓ
  have hI := congrArg (fun ν : Measure ℝ => ∫ y, y ∂ν) (hS r hr)
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    hrh] at hI
  have hb : m + r • h ∈ D₀ := D₀.add_mem hm (D₀.smul_mem r hℓ)
  have hi1 : Integrable (fun x => g (x + m + r • h)) μ := by
    simpa only [add_assoc] using integrable_comp_add_add hμD₀ hg hC0 hC hb
  rw [integral_sub hi1 (integrable_const _), integral_const, probReal_univ, one_smul,
    hhom h hℓ r hr] at hI
  have hT := integral_add_cmShift hμ (r • ℓ) (F := fun y => g (y + m)) (by fun_prop)
  rw [hrh, variance_smul_strongDual] at hT
  have hcx : ∀ x, (r • ℓ) x = r * ℓ x := fun x => by simp
  simp only [hcx] at hT
  have hT' : ∫ x, g (x + m + r • h) ∂μ =
      ∫ x, Real.exp (r * ℓ x - r ^ 2 * (Var[ℓ; μ] / 2)) * g (x + m) ∂μ := by
    have e1 : ∫ x, g (x + m + r • h) ∂μ = ∫ x, g (x + r • h + m) ∂μ := by
      congr 1; ext x; rw [add_right_comm]
    rw [e1, hT]
    congr 1; ext x; congr 2; ring
  have hi2 : Integrable
      (fun x => Real.exp (r * ℓ x - r ^ 2 * (Var[ℓ; μ] / 2)) * g (x + m)) μ := by
    have := (integrable_comp_add_mul_exp hμ hμD₀ hm hg hhom hℓ r).const_mul
      (Real.exp (-(r ^ 2 * (Var[ℓ; μ] / 2))))
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only
    rw [mul_comm (g (x + m)), ← mul_assoc, ← Real.exp_add]
    ring_nf
  have hi3 : Integrable (fun x => g (x + m)) μ :=
    integrable_comp_add_add hμD₀ hg hC0 hC hm
  have key : r * g h =
      ∫ x, g (x + m) * (Real.exp (r * ℓ x - r ^ 2 * (Var[ℓ; μ] / 2)) - 1) ∂μ := by
    have : ∫ x, g (x + m) * (Real.exp (r * ℓ x - r ^ 2 * (Var[ℓ; μ] / 2)) - 1) ∂μ =
        ∫ x, Real.exp (r * ℓ x - r ^ 2 * (Var[ℓ; μ] / 2)) * g (x + m) ∂μ -
          ∫ x, g (x + m) ∂μ := by
      rw [← integral_sub hi2 hi3]
      congr 1; ext x; ring
    rw [this, ← hT']
    linarith
  have : ∫ x, g (x + m) * ((Real.exp (r * ℓ x - r ^ 2 * (Var[ℓ; μ] / 2)) - 1) / r) ∂μ =
      (∫ x, g (x + m) * (Real.exp (r * ℓ x - r ^ 2 * (Var[ℓ; μ] / 2)) - 1) ∂μ) / r := by
    rw [← integral_div]
    congr 1; ext x; ring
  rw [this, ← key]
  field_simp

/-- **The Gaussian step, real-valued form** (Fang and Santos (2019), Supplementary Appendix
pp. 8–9, displays (S.36)–(S.40), with first moments in place of characteristic functions):
if `g` is continuous, positively homogeneous on `D₀`, and `g(G₀ + m + r h_ℓ) − g(r h_ℓ)` has the
law of `g(G₀ + m)` for every `r > 0`, then `g(h_ℓ) = E[g(G₀ + m) ℓ(G₀)]`. -/
theorem apply_cmShift_eq_integral_mul
    (hS : ∀ r : ℝ, 0 < r → μ.map (fun x => g (x + m + cmShift μ (r • ℓ)) - g (cmShift μ (r • ℓ)))
      = μ.map (fun x => g (x + m))) :
    g (cmShift μ ℓ) = ∫ x, g (x + m) * ℓ x ∂μ := by
  have hs0 : 0 ≤ Var[ℓ; μ] / 2 := by have := variance_nonneg ℓ μ; positivity
  have hlim : Tendsto (fun r => ∫ x, g (x + m) *
      ((Real.exp (r * ℓ x - r ^ 2 * (Var[ℓ; μ] / 2)) - 1) / r) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, g (x + m) * ℓ x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun r => by fun_prop) ?_
      (integrable_majorant hμ hμD₀ hm hg hhom hℓ) (ae_of_all _ fun x => ?_)
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := abs_exp_sub_one_div_le (t := ℓ x) hr.1 hr.2 hs0
      have h0 := abs_nonneg (g (x + m))
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.exp_pos (2 * ℓ x), Real.exp_pos (-2 * ℓ x), abs_nonneg
        ((Real.exp (r * ℓ x - r ^ 2 * (Var[ℓ; μ] / 2)) - 1) / r)]
    · have hd : HasDerivAt (fun r : ℝ => Real.exp (r * ℓ x - r ^ 2 * (Var[ℓ; μ] / 2)))
          (ℓ x) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).mul_const (ℓ x)).sub
          ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (Var[ℓ; μ] / 2))).exp
        simpa using this
      have := (hd.tendsto_slope_zero_right).const_mul (g (x + m))
      refine this.congr fun r => ?_
      simp [div_eq_inv_mul, smul_eq_mul]
  have hconst : Tendsto (fun r => ∫ x, g (x + m) *
      ((Real.exp (r * ℓ x - r ^ 2 * (Var[ℓ; μ] / 2)) - 1) / r) ∂μ)
      (𝓝[>] 0) (𝓝 (g (cmShift μ ℓ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact apply_cmShift_eq_integral_slope hμ hμD₀ hm hg hhom hℓ hS hr
  exact tendsto_nhds_unique hconst hlim

end GaussianStep

section Support

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  [CompleteSpace D] [SecondCountableTopology D]

/-- Centring a Gaussian law: `L ∘ (· − EG₀)⁻¹` has mean zero. -/
theorem integral_map_sub_integral (L : Measure D) [IsGaussian L] :
    ∫ x, x ∂(L.map fun x => x - ∫ y, y ∂L) = 0 := by
  have h1 : ∫ x, x ∂(L.map fun x => x - ∫ y, y ∂L) = ∫ x, (x - ∫ y, y ∂L) ∂L :=
    integral_map (measurable_sub_const _).aemeasurable aestronglyMeasurable_id
  rw [h1, integral_sub (IsGaussian.integrable_fun_id (μ := L)) (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_self]

/-- The Cameron–Martin elements of `L` are those of the centred law `L ∘ (· − EG₀)⁻¹`. -/
theorem cmShift_map_sub_integral (L : Measure D) [IsGaussian L] :
    cmShift (L.map fun x => x - ∫ y, y ∂L) = cmShift L := by
  funext ℓ
  rw [cmShift_of_integral_eq_zero (integral_map_sub_integral L),
    integral_map (measurable_sub_const _).aemeasurable (by fun_prop)]
  rfl

/-- **The Cameron–Martin elements are dense in the support.** If a subspace `D₀` lies in the
support of a Gaussian law `L` on a separable Banach space (`L(B(a, ρ)) > 0` for `a ∈ D₀`,
`ρ > 0`), then `D₀ ⊆ closure {h_ℓ : ℓ ∈ D*}`. This is the half of the description of the support
used in the proof of Theorem 3.1 of Fang and Santos (2019) (Supplementary Appendix p. 9, citing
Davydov, Lifshits and Smorodina (1998), Proposition 7.4 (ii); compare Bogachev (1998),
Theorem 3.6.1, p. 119). Proof: if `a ∉ V = closure {h_ℓ}`, a closed subspace, the Hahn–Banach
theorem gives `ℓ ∈ D*` vanishing on `V` with `ℓ(a) ≠ 0`; then
`0 = ℓ(h_ℓ) = E[ℓ(G₀ − EG₀)²]`, so `ℓ = ℓ(EG₀)` `L`-a.e., and since the support condition
holds at `a` and at `0`, `ℓ(a) = ℓ(EG₀) = ℓ(0) = 0`. -/
theorem subset_closure_range_cmShift_of_ball_pos {L : Measure D} [IsGaussian L]
    {D₀ : Submodule ℝ D} (hsupp : ∀ a ∈ D₀, ∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ)) :
    (D₀ : Set D) ⊆ closure (range (cmShift L)) := by
  rw [← cmShift_map_sub_integral L]
  have hμ := integral_map_sub_integral L
  set m : D := ∫ y, y ∂L with hmdef
  set μ : Measure D := L.map fun x => x - m with hμdef
  let T : StrongDual ℝ D →ₗ[ℝ] D :=
    { toFun := cmShift μ
      map_add' := cmShift_add hμ
      map_smul' := fun c ℓ => cmShift_smul hμ c ℓ }
  set W : Submodule ℝ D := (LinearMap.range T).topologicalClosure with hWdef
  have hW : (W : Set D) = closure (range (cmShift μ)) := by
    rw [hWdef, Submodule.topologicalClosure_coe]
    rfl
  -- a functional `f` with `f(b − m) = 0` for `L`-a.e. `b` is constant on the support
  have hconst : ∀ f : StrongDual ℝ D, (∀ᵐ x ∂μ, f x = 0) → ∀ b ∈ D₀, f b = f m := by
    intro f hf b hb
    have hL : ∀ᵐ y ∂L, f (y - m) = 0 :=
      (ae_map_iff (p := fun x => f x = 0) (measurable_sub_const m).aemeasurable
        (measurableSet_eq_fun f.continuous.measurable measurable_const)).1 hf
    by_contra hne
    have hU : IsOpen {y : D | f (y - m) ≠ 0} :=
      isOpen_ne_fun (f.continuous.comp (continuous_sub_right m)) continuous_const
    have hbU : b ∈ {y : D | f (y - m) ≠ 0} := by
      show f (b - m) ≠ 0
      rw [map_sub]; exact sub_ne_zero.2 hne
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU b hbU
    have h0 : L {y : D | f (y - m) ≠ 0} = 0 := ae_iff.1 hL
    exact (hsupp b hb ρ hρ).ne' (measure_mono_null hball h0)
  intro a ha
  rw [← hW]
  by_contra haW
  obtain ⟨f, u, hfa, hfW⟩ :=
    geometric_hahn_banach_point_closed W.convex
      (LinearMap.range T).isClosed_topologicalClosure haW
  have hu : u < 0 := by simpa using hfW 0 W.zero_mem
  have hfW0 : ∀ b ∈ W, f b = 0 := by
    intro b hb
    by_contra hne
    have := hfW (((u - 1) / f b) • b) (W.smul_mem _ hb)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  have hfh : f (cmShift μ f) = 0 :=
    hfW0 _ (Submodule.le_topologicalClosure _ (LinearMap.mem_range.2 ⟨f, rfl⟩))
  rw [apply_cmShift hμ] at hfh
  have hsq : ∀ᵐ x ∂μ, f x = 0 := by
    have hint : Integrable (fun x => f x ^ 2) μ :=
      (IsGaussian.memLp_dual μ f 2 (by simp)).integrable_sq
    have h2 : ∫ x, f x ^ 2 ∂μ = 0 := by simpa [sq] using hfh
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x)) hint).1 h2]
      with x hx
    simpa using hx
  have h1 := hconst f hsq a ha
  have h2 := hconst f hsq 0 D₀.zero_mem
  rw [map_zero] at h2
  linarith

end Support

section VectorStep

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [CompleteSpace D] [SecondCountableTopology D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ D] [CompleteSpace D] [SecondCountableTopology D] in
/-- (S.31) passes to the real-valued maps `e ∘ φ'`, `e ∈ E*`. -/
theorem map_strongDual_comp_eq {μ : Measure D} {φ' : D → E} (hφ' : Continuous φ') {m a : D}
    (e : StrongDual ℝ E)
    (h : μ.map (fun x => φ' (x + m + a) - φ' a) = μ.map (fun x => φ' (x + m))) :
    μ.map (fun x => e (φ' (x + m + a)) - e (φ' a)) = μ.map (fun x => e (φ' (x + m))) := by
  have := congrArg (Measure.map e) h
  rw [Measure.map_map e.continuous.measurable (by fun_prop),
    Measure.map_map e.continuous.measurable (by fun_prop)] at this
  simpa [Function.comp_def] using this

/-- **The Gaussian step on the Cameron–Martin space** (Fang and Santos (2019), Supplementary
Appendix pp. 8–9, (S.36)–(S.40)). Let `G₀ ∼ μ` be a centred Gaussian on a separable Banach space,
concentrated on a subspace `D₀` that contains `m` and every Cameron–Martin element `h_ℓ`, and let
`φ'` be continuous and positively homogeneous on `D₀`. If `φ'(G₀ + m + h_ℓ) − φ'(h_ℓ)` has the law
of `φ'(G₀ + m)` for every `ℓ ∈ D*` (display (S.31) at the points `h_ℓ`), then `φ'` is linear on
the closure of `{h_ℓ : ℓ ∈ D*}`. In fact `e(φ'(h_ℓ)) = E[e(φ'(G₀ + m)) ℓ(G₀)]` for `e ∈ E*`
(`apply_cmShift_eq_integral_mul`), which is linear in `ℓ`. -/
theorem isLinearOn_closure_range_cmShift {μ : Measure D} [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {D₀ : Submodule ℝ D} (hμD₀ : ∀ᵐ x ∂μ, x ∈ D₀) {m : D} (hm : m ∈ D₀)
    (hH : ∀ ℓ, cmShift μ ℓ ∈ D₀) {φ' : D → E} (hφ' : Continuous φ')
    (hhom : ∀ x ∈ D₀, ∀ r : ℝ, 0 < r → φ' (r • x) = r • φ' x)
    (hS : ∀ ℓ, μ.map (fun x => φ' (x + m + cmShift μ ℓ) - φ' (cmShift μ ℓ)) =
      μ.map (fun x => φ' (x + m))) :
    IsLinearOn φ' (closure (range (cmShift μ))) := by
  have hhom' : ∀ e : StrongDual ℝ E, ∀ x ∈ D₀, ∀ r : ℝ, 0 < r →
      e (φ' (r • x)) = r * e (φ' x) := fun e x hx r hr => by
    rw [hhom x hx r hr, map_smul, smul_eq_mul]
  have hreal : ∀ (e : StrongDual ℝ E) (ℓ : StrongDual ℝ D),
      e (φ' (cmShift μ ℓ)) = ∫ x, e (φ' (x + m)) * ℓ x ∂μ := fun e ℓ =>
    apply_cmShift_eq_integral_mul (g := fun y => e (φ' y)) hμ hμD₀ hm
      (e.continuous.comp hφ') (hhom' e) (hH ℓ)
      (fun r _ => map_strongDual_comp_eq hφ' e (hS (r • ℓ)))
  have hint : ∀ (e : StrongDual ℝ E) (ℓ : StrongDual ℝ D),
      Integrable (fun x => e (φ' (x + m)) * ℓ x) μ := fun e ℓ =>
    integrable_comp_add_mul_apply (g := fun y => e (φ' y)) hμ hμD₀ hm
      (e.continuous.comp hφ') (hhom' e) (hH ℓ)
  have hadd : ∀ ℓ ℓ' : StrongDual ℝ D,
      φ' (cmShift μ ℓ + cmShift μ ℓ') = φ' (cmShift μ ℓ) + φ' (cmShift μ ℓ') := by
    intro ℓ ℓ'
    rw [← cmShift_add hμ, SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
    intro e
    rw [map_add, hreal, hreal, hreal, ← integral_add (hint e ℓ) (hint e ℓ')]
    congr 1; ext x; simp [mul_add]
  have hsmul : ∀ (c : ℝ) (ℓ : StrongDual ℝ D),
      φ' (c • cmShift μ ℓ) = c • φ' (cmShift μ ℓ) := by
    intro c ℓ
    rw [← cmShift_smul hμ, SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
    intro e
    rw [map_smul, hreal, hreal, smul_eq_mul, ← integral_const_mul]
    congr 1; ext x; simp; ring
  refine ⟨fun x hx y hy => ?_, fun c x hx => ?_⟩
  · have hcl : IsClosed {p : D × D | φ' (p.1 + p.2) = φ' p.1 + φ' p.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have hsub : range (cmShift μ) ×ˢ range (cmShift μ) ⊆
        {p : D × D | φ' (p.1 + p.2) = φ' p.1 + φ' p.2} := by
      rintro ⟨_, _⟩ ⟨⟨ℓ, rfl⟩, ⟨ℓ', rfl⟩⟩
      exact hadd ℓ ℓ'
    have hxy : (x, y) ∈ closure (range (cmShift μ) ×ˢ range (cmShift μ)) := by
      rw [closure_prod_eq]; exact ⟨hx, hy⟩
    exact hcl.closure_subset_iff.2 hsub hxy
  · have hcl : IsClosed {x : D | φ' (c • x) = c • φ' x} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine hcl.closure_subset_iff.2 ?_ hx
    rintro _ ⟨ℓ, rfl⟩
    exact hsmul c ℓ

/-- **The Gaussian step of Theorem 3.1** (Fang and Santos (2019), p. 388; Supplementary Appendix
pp. 7–9: from (S.31) for all `a` in the support to linearity of `φ'` on the support). Let
`G₀ ∼ L` be Gaussian (Mathlib's `IsGaussian`, any mean) on a separable Banach space `D`, and let
`D₀` be a closed subspace with `L(D₀ᶜ) = 0` contained in the support of `L`; with these, `D₀` is
the support. Let `φ' : D → E` be continuous and positively homogeneous on `D₀`. If
`φ'(G₀ + a) − φ'(a) ∼ φ'(G₀)` for every `a ∈ D₀` in the support (display (S.31)), then `φ'` is
linear on `D₀`. The density of the Cameron–Martin elements `h_ℓ = E[ℓ(G₀ − EG₀)(G₀ − EG₀)]` in
`D₀` is derived from `hsupp` (`subset_closure_range_cmShift_of_ball_pos`). This is exactly the
shape of the hypothesis `hGauss` of `HadamardDirDiff.standardBootstrap_iff_hadamardDiff`.
Separability of `D` is a restriction relative to the paper (see the module docstring). -/
theorem isLinearOn_of_map_translate_eq {L : Measure D} [IsGaussian L] {D₀ : Submodule ℝ D}
    (hD₀ : IsClosed (D₀ : Set D)) (hL : L (D₀ : Set D)ᶜ = 0)
    (hsupp : ∀ a ∈ D₀, ∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ)) {φ' : D → E}
    (hφ' : Continuous φ') (hhom : ∀ x ∈ D₀, ∀ r : ℝ, 0 < r → φ' (r • x) = r • φ' x) :
    (∀ a ∈ D₀, (∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ)) →
      L.map (fun h => φ' (h + a) - φ' a) = L.map φ') → IsLinearOn φ' D₀ := by
  intro hpre
  have hdense := subset_closure_range_cmShift_of_ball_pos hsupp
  set m : D := ∫ x, x ∂L with hmdef
  have hsubm : Measurable fun x : D => x - m := measurable_sub_const m
  set μ : Measure D := L.map (fun x => x - m) with hμdef
  have hLae : ∀ᵐ x ∂L, x ∈ D₀ := ae_iff.2 hL
  have hmD : m ∈ D₀ :=
    D₀.convex.integral_mem hD₀ hLae (IsGaussian.integrable_id (μ := L))
  have hμ : ∫ x, x ∂μ = 0 := integral_map_sub_integral L
  have hμD₀ : ∀ᵐ x ∂μ, x ∈ D₀ := by
    rw [hμdef]
    refine (ae_map_iff (p := fun y => y ∈ D₀) hsubm.aemeasurable hD₀.measurableSet).2 ?_
    filter_upwards [hLae] with x hx using D₀.sub_mem hx hmD
  have hcm : cmShift L = cmShift μ := (cmShift_map_sub_integral L).symm
  have hH : ∀ ℓ, cmShift μ ℓ ∈ D₀ := by
    intro ℓ
    rw [cmShift_of_integral_eq_zero hμ]
    exact D₀.convex.integral_mem hD₀ (hμD₀.mono fun x hx => D₀.smul_mem _ hx)
      (integrable_smul_self ℓ)
  have hLμ : L = μ.map (fun x => x + m) := by
    rw [hμdef, Measure.map_map (measurable_add_const m) hsubm]
    simp [Function.comp_def]
  have hS : ∀ ℓ, μ.map (fun x => φ' (x + m + cmShift μ ℓ) - φ' (cmShift μ ℓ)) =
      μ.map (fun x => φ' (x + m)) := by
    intro ℓ
    have h1 := hpre (cmShift μ ℓ) (hH ℓ) (hsupp _ (hH ℓ))
    rw [hLμ, Measure.map_map (by fun_prop) (measurable_add_const m),
      Measure.map_map hφ'.measurable (measurable_add_const m)] at h1
    exact h1
  have hlin := isLinearOn_closure_range_cmShift hμ hμD₀ hmD hH hφ' hhom hS
  rw [← hcm] at hlin
  exact ⟨fun x hx y hy => hlin.1 x (hdense hx) y (hdense hy),
    fun c x hx => hlin.2 c x (hdense hx)⟩

end VectorStep

section Theorem31

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [CompleteSpace D] [SecondCountableTopology D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **Theorem 3.1** (Fang and Santos (2019), p. 388; proof in the Supplementary Appendix
pp. 7–9) for a Gaussian limit, with the Gaussian step proved (`isLinearOn_of_map_translate_eq`).
Let `φ` be Hadamard directionally differentiable at `P` tangentially to a closed subspace `D₀`,
with derivative `φ'` continuous on `D`, and let `G₀ ∼ L` be Gaussian with `D₀` its support
(`L` concentrated on compacts in `D₀`, `hcpt`; `D₀` inside the support, `hsupp`). In the
library's uniform bootstrap model (hypotheses as in
`HadamardDirDiff.standardBootstrap_iff_hadamardDiff`), the standard bootstrap is consistent iff
`φ` is Hadamard differentiable at `P` tangentially to `D₀`. No literature result enters as a
hypothesis. Added or restricted relative to the paper:
* `D` is a separable Banach space, whereas the paper allows any Banach space with a tight `G₀`
  (for example `ℓ^∞(T)`); the non-separable form is
  `HadamardDirDiff.standardBootstrap_iff_hadamardDiff_of_isGaussian_of_completeSpace`;
* `D₀` is closed (`hD₀`) and inside the support (`hsupp`), so that with `hcpt` it is the
  support, as in the paper;
* the domain condition `hdom` (`P + t x ∈ D_φ` for small `t > 0`, `x ∈ D₀`, e.g. `D_φ = D`),
  which gives the positive homogeneity of `φ'` on `D₀` used in (S.36)
  (`HadamardDirDiff.map_smul_of_pos`). -/
theorem HadamardDirDiff.standardBootstrap_iff_hadamardDiff_of_isGaussian {φ : D → E}
    {Dφ : Set D} {P : D} {D₀ : Submodule ℝ D} {φ' : D → E}
    (hφ : HadamardDirDiff φ Dφ P D₀ φ') (hφ' : Continuous φ')
    (hdom : ∀ x ∈ D₀, ∀ᶠ t in 𝓝[>] (0 : ℝ), P + t • x ∈ Dφ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
    {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ n ω, Pn n ω ∈ Dφ)
    (hPh : ∀ n ω w, Ph n ω w ∈ Dφ) {L : Measure D} [IsGaussian L]
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set D) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0))
    (hD₀ : IsClosed (D₀ : Set D)) (hsupp : ∀ a ∈ D₀, ∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ)) :
    HadamardDiff φ Dφ P D₀ φ' ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) :=
  hφ.standardBootstrap_iff_hadamardDiff hφ' hr hPn hPh hconv hcpt hboot
    (isLinearOn_of_map_translate_eq hD₀ (measure_compl_eq_zero_of_isCompact_subset hcpt) hsupp
      hφ' fun x hx c hc => hφ.map_smul_of_pos hc hx (D₀.smul_mem c hx) (hdom x hx))

/-- **Corollary 3.1** (Fang and Santos (2019), p. 388) with the Gaussian step proved: under the
hypotheses of `HadamardDirDiff.standardBootstrap_iff_hadamardDiff_of_isGaussian`, if the limit
law `L ∘ φ'⁻¹` of `r_n(φ(θ̂_n) − φ(θ₀))` is not Gaussian, the standard bootstrap is
inconsistent. -/
theorem HadamardDirDiff.not_standardBootstrap_of_not_isGaussian_of_isGaussian {φ : D → E}
    {Dφ : Set D} {P : D} {D₀ : Submodule ℝ D} {φ' : D → E}
    (hφ : HadamardDirDiff φ Dφ P D₀ φ') (hφ' : Continuous φ')
    (hdom : ∀ x ∈ D₀, ∀ᶠ t in 𝓝[>] (0 : ℝ), P + t • x ∈ Dφ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
    {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ n ω, Pn n ω ∈ Dφ)
    (hPh : ∀ n ω w, Ph n ω w ∈ Dφ) {L : Measure D} [IsGaussian L]
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set D) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0))
    (hD₀ : IsClosed (D₀ : Set D)) (hsupp : ∀ a ∈ D₀, ∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ))
    (hnot : ¬ IsGaussian (L.map φ')) :
    ¬ ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) :=
  hφ.not_standardBootstrap_of_not_isGaussian hφ' hr hPn hPh hconv hcpt hboot
    (isLinearOn_of_map_translate_eq hD₀ (measure_compl_eq_zero_of_isCompact_subset hcpt) hsupp
      hφ' fun x hx c hc => hφ.map_smul_of_pos hc hx (D₀.smul_mem c hx) (hdom x hx)) hnot

end Theorem31

section Examples

/-- The Cameron–Martin elements of `N(0, 1)` on `ℝ`: `h_ℓ = ℓ(1)`. -/
theorem cmShift_gaussianReal (ℓ : StrongDual ℝ ℝ) : cmShift (gaussianReal 0 1) ℓ = ℓ 1 := by
  have h0 : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  rw [cmShift_of_integral_eq_zero h0]
  have hvar : ∫ x, x * x ∂gaussianReal 0 1 = 1 := by
    have := covariance_self (X := id) (μ := gaussianReal 0 1) aemeasurable_id
    rw [variance_id_gaussianReal, covariance] at this
    simpa [h0] using this
  have hl : ∀ x : ℝ, ℓ x = x * ℓ 1 := fun x => by simpa using ℓ.map_smul x 1
  calc ∫ x, ℓ x • x ∂gaussianReal 0 1 = ∫ x, ℓ 1 * (x * x) ∂gaussianReal 0 1 := by
        congr 1; ext x; rw [hl, smul_eq_mul]; ring
    _ = ℓ 1 := by rw [integral_const_mul, hvar, mul_one]

/-- `N(0, 1)` charges every ball. -/
theorem gaussianReal_ball_pos (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < gaussianReal 0 1 (ball a ρ) := by
  refine gaussianReal_pos_of_volume_ne_zero ?_
  rw [Real.ball_eq_Ioo, Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  linarith

/-- For `N(0, 1)` on `ℝ` the Cameron–Martin elements are all of `ℝ`, a direct check of
`subset_closure_range_cmShift_of_ball_pos` in this case. -/
theorem top_subset_closure_range_cmShift_gaussianReal :
    ((⊤ : Submodule ℝ ℝ) : Set ℝ) ⊆ closure (range (cmShift (gaussianReal 0 1))) := by
  intro t _
  refine subset_closure ⟨t • ContinuousLinearMap.id ℝ ℝ, ?_⟩
  rw [cmShift_gaussianReal]
  simp

/-- **Non-vacuity of the Gaussian step** (`isLinearOn_of_map_translate_eq`): for `G₀ ∼ N(0, 1)`
on `D = ℝ` (`D₀ = ℝ`) every hypothesis is discharged, and for the non-linear, continuous,
positively homogeneous `φ'(h) = max{h, 0}` (the derivative of Example 2.1, p. 381, at `θ₀ = 0`) the
theorem shows that (S.31) fails at some `a`. -/
theorem not_forall_map_translate_eq_max_zero :
    ¬ ∀ a ∈ (⊤ : Submodule ℝ ℝ), (∀ ρ : ℝ, 0 < ρ → 0 < gaussianReal 0 1 (ball a ρ)) →
      (gaussianReal 0 1).map (fun h => max (h + a) 0 - max a 0) =
        (gaussianReal 0 1).map fun h => max h 0 := by
  intro h
  have hlin := isLinearOn_of_map_translate_eq (L := gaussianReal 0 1)
    (D₀ := ⊤) (by simp) (by simp) (fun a _ ρ hρ => gaussianReal_ball_pos a hρ)
    (φ' := fun h : ℝ => max h 0)
    (continuous_id.max continuous_const)
    (fun x _ r hr => by
      simp only [smul_eq_mul]
      rcases le_total 0 x with hx | hx
      · rw [max_eq_left hx, max_eq_left (mul_nonneg hr.le hx)]
      · rw [max_eq_right hx, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr.le hx),
          mul_zero]) h
  have := hlin.2 (-1) 1 Submodule.mem_top
  norm_num at this

/-- The positive counterpart: the linear `φ'(h) = 2h` satisfies (S.31) for `N(0, 1)`
(`map_translate_eq_of_additive`), and `isLinearOn_of_map_translate_eq` returns its linearity. -/
theorem isLinearOn_two_mul_gaussianReal :
    IsLinearOn (fun h : ℝ => 2 * h) ((⊤ : Submodule ℝ ℝ) : Set ℝ) := by
  refine isLinearOn_of_map_translate_eq (L := gaussianReal 0 1)
    (D₀ := ⊤) (by simp) (by simp) (fun a _ ρ hρ => gaussianReal_ball_pos a hρ) (by fun_prop)
    (fun x _ r _ => by simp only [smul_eq_mul]; ring) fun a ha _ => ?_
  exact map_translate_eq_of_additive (D₀ := univ) (fun x _ y _ => by ring) (by simp) trivial

/-- **Non-vacuity of Theorem 3.1 with the Gaussian step proved**
(`HadamardDirDiff.standardBootstrap_iff_hadamardDiff_of_isGaussian`; Example 2.1 (cont.),
p. 391): for `φ(θ) = max{θ, 0}` at `θ₀ = 0`, `D₀ = ℝ` and `G₀ ∼ N(0, 1)`, every hypothesis on
`φ`, `L` and `D₀` is discharged; the data hypotheses `hconv`, `hboot` remain, as in
`not_standardBootstrap_max_zero`. The theorem gives inconsistency of the standard bootstrap
since `max{·, 0}` is not linear. -/
theorem not_standardBootstrap_max_zero_of_isGaussian {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, Nonempty (W n)] {Pn : ∀ n, Ω n → ℝ} {Ph : ∀ n, Ω n → W n → ℝ}
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - 0)) atTop (gaussianReal 0 1))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) (gaussianReal 0 1)}) atTop (𝓝 0)) :
    ¬ ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < dBL (unifLaw fun w =>
      r n • (max (Ph n ω w) 0 - max (Pn n ω) 0))
        ((gaussianReal 0 1).map fun h => max h 0)}) atTop (𝓝 0) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have hφ' : HadamardDirDiff (fun θ : ℝ => max θ 0) univ 0 ((⊤ : Submodule ℝ ℝ) : Set ℝ)
      (fun h => max h 0) := by rw [Submodule.top_coe]; exact hφ
  rw [← hφ'.standardBootstrap_iff_hadamardDiff_of_isGaussian
    (continuous_id.max continuous_const) (fun _ _ => Eventually.of_forall fun _ => trivial) hr
    (fun _ _ => trivial) (fun _ _ _ => trivial) hconv
    (fun η hη => (exists_isCompact_measure_compl_le_ofReal _ η hη).imp fun K hK =>
      ⟨hK.1, fun _ _ => Submodule.mem_top, hK.2⟩) hboot (by simp)
    (fun a _ ρ hρ => gaussianReal_ball_pos a hρ)]
  intro hd
  have := hd.isLinearOn.2 (-1) 1 Submodule.mem_top
  norm_num at this

end Examples

end EmpiricalProcess
