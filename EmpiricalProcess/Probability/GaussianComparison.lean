/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gaussian comparison: Stein's identity, Slepian–Fernique, Sudakov

Finite-dimensional Gaussian tools from vdV&W (2023), Appendix A.2.1 (pp. 603–607), aimed at
the Gaussianization step of Theorem 2.10.8 (Lemmas 2.10.16–2.10.18, pp. 286–287).

A centered Gaussian vector is represented as `X = Aξ` with `A : Matrix ι κ ℝ` and `ξ` standard
normal on `ℝ^κ` (`gaussPi κ`, the product of `N(0,1)` laws); its covariance is `A Aᵀ` and
`E(Xᵢ − Xⱼ)² = ∑ₖ (Aᵢₖ − Aⱼₖ)²` (`mul_transpose_increment`). Every centered Gaussian vector in
`ℝ^ι` has this form (e.g. `A` a square root of the covariance), so nothing is lost; the
statements for laws (`multivariateGaussian`) are not restated here.

## Main results

* `integral_mul_eq_integral_deriv_gaussianReal`: **Stein's identity** `E[Z f(Z)] = E f'(Z)` for
  `Z ~ N(0,1)`, for differentiable `f` with `f(Z)`, `Z f(Z)`, `f'(Z)` integrable.
* `integral_coord_mul_eq_integral_partial`: **Gaussian integration by parts** on `ℝ^κ`,
  `E[ξₖ G(ξ)] = E[∂ₖG(ξ)]`.
* `BddSecondDeriv.integral_le_of_mul_transpose_eq_zero`, `BddSecondDeriv.integral_comp_mulVec_le`:
  the **Gaussian comparison (Kahane-type) inequality**: if `F` has bounded first and second
  partial derivatives (`BddSecondDeriv`) and `∑ᵢⱼ (Σʸ − Σˣ)ᵢⱼ ∂ᵢ∂ⱼF ≥ 0` everywhere, then
  `E F(X) ≤ E F(Y)`. Proof by the interpolation `cos θ · X + sin θ · Y`, `θ ∈ [0, π/2]`.
* `integral_vmax_mulVec_le`: the **Sudakov–Fernique inequality** (Proposition A.2.5, first
  assertion, p. 606, finite index set): `E(Xᵢ − Xⱼ)² ≤ E(Yᵢ − Yⱼ)²` for all `i, j` implies
  `E maxᵢ Xᵢ ≤ E maxᵢ Yᵢ`. Proved from the comparison inequality with the smooth maximum
  `F_β` of `EmpiricalProcess.GaussianApprox` (`softMaxBdd`, `sum_mul_softMaxW_nonneg`), `β → ∞`.
* `le_integral_vmax_gaussPi`, `le_integral_vmax_gaussPi_exp`: for i.i.d. `Z₀, …, Zₙ ~ N(0,1)`,
  `E maxᵢ Zᵢ ≥ t (1 − P(Z < t)ⁿ) ≥ t (1 − exp(−n φ(t+1)))`.
* `sudakov_reduction`, `sudakov_minoration_of_le`, `sudakov_minoration`: **Sudakov's
  minoration** (Proposition A.2.6, p. 607, finite form). If `E(Xᵢ − Xⱼ)² ≥ ε²` for `i ≠ j` on
  `n + 1` points, then `E maxᵢ Xᵢ ≥ (ε/√2) E maxᵢ Zᵢ`, and, for `n ≥ e√(2π)`,
  `E maxᵢ Xᵢ ≥ ((1 − e⁻¹)/√2) ε √(log (n / (e√(2π))))`.
* `BorellInequality`: Borell's inequality (Proposition A.2.1) for `maxᵢ Xᵢ`, stated as a `Prop`
  hypothesis; it is proved with the book's constant in
  `GaussianConcentrationSharp.borellInequality` (a form with `σ` replaced by `(π/2) σ` is
  `GaussianConcentration.borellInequalityWith_pi_div_two`).

## Deviations (the library's own)

* The book cites the Slepian–Fernique inequality to Fernique (1974) and proves the mean
  comparison through `E sup |Xₛ − Xₜ|`; here `E max X ≤ E max Y` is proved directly by Gaussian
  interpolation, and the comparison principle is stated for general smooth `F` and general
  covariance matrices (rectangular `A`, `B`, different `κ₁`, `κ₂`). `BddSecondDeriv` (bounded
  first and second partials) is the library's class of test functions.
* Sudakov: the book's proof uses the median bound of Corollary A.2.9 and the evaluation
  `Φ⁻¹(2^{−1/N}) ≥ (π log 2)^{−1/2} √(log N)`, giving `ε √(log N) ≤ √(2π log 2) E max X` for every
  `N`. Here the i.i.d. bound comes from `max Z ≥ Z₀ + (t − Z₀) 1{maxᵢ≥₁ Zᵢ ≥ t}` (the cross
  term vanishes by Gaussian integration by parts) and the crude tail bound
  `P(Z ≥ t) ≥ φ(t+1)` (`gaussianPDFReal_le_measureReal_Ici`); the constants `(1 − e⁻¹)/√2` and
  the shift `log (e√(2π))` are the library's own. This bound is weaker than the book's for
  every `n`, and is empty for `n < e√(2π)` (`N ≤ 7` points). The book's constant
  `√(2π log 2)`, for every `N`, is `SudakovSharp.sudakov_minoration_sharp` in
  `EmpiricalProcess.Probability.SudakovSharp`.
* Only finite index sets are treated here. Separable processes and suprema over infinite `T` are
  not stated; for a maximal `ε`-separated set of `N` points they reduce to the finite statements
  above. The covering-number form for Gaussian laws on `ℓ^∞(T)` is in
  `EmpiricalProcess.Donsker.SudakovEntropy` (library constants) and
  `EmpiricalProcess.Probability.SudakovEntropySharp` (the book's constant).

## Not formalized

* Proposition A.2.3 (the integrability of `exp(β ‖X‖²)` for some `β > 0`, for tight laws on
  `ℓ^∞(T)` with centered Gaussian marginals, is
  `exists_lintegral_exp_mul_sq_norm_lt_top_of_isGaussian` in
  `EmpiricalProcess.Symmetrization.DonskerEnvelopeTail`), Proposition A.2.4.
* Of the other assertions of Proposition A.2.5: continuity of sample paths. (For finite index
  sets, `Φ(x) = x`, `E‖X‖ ≤ 2 E‖Y‖` and Slepian's tail comparison are in
  `EmpiricalProcess.Probability.GaussianSlepian`, and the comparison `E Φ(sup |Xₛ − Xₜ|)` for
  every convex nondecreasing `Φ` is in `EmpiricalProcess.Probability.FerniqueConvex`.)

## Elsewhere in the library

* The median forms of Borell's inequality A.2.1 and Lemma A.2.2 are
  `GaussianIsoperimetry.stdGaussian_le_sub_median_le_half_exp` and
  `GaussianIsoperimetry.measure_le_abs_iSup_abs_sub_median_le_exp_of_isGaussianProcess` in
  `EmpiricalProcess.Probability.BobkovSets`; the forms about the mean with the book's constants
  are in `EmpiricalProcess.Probability.GaussianConcentrationSharp` and
  `EmpiricalProcess.Probability.BorellTISSharp`.
* Sudakov's inequality A.2.6 with the book's constant, `ε √(log N) ≤ √(2π log 2) E max X` for
  every `N`, is `SudakovSharp.sudakov_minoration_sharp` (via Corollary A.2.9,
  `GaussianConvexLevel.median_le_integral`, and the normal quantile bound
  `SudakovSharp.cdf_sqrt_log_pow_le_half`). The covering-number form with the library's
  constants, and the second assertion of Proposition A.2.6 (`ε √(log N(ε)) → 0` for uniformly
  continuous paths), are in `EmpiricalProcess.Donsker.SudakovEntropy`.

## Use for Theorem 2.10.8

The proof of Theorem 2.10.8 (p. 288, after (2.10.20)) compares, conditionally on the data,
the Gaussian processes `Hₙ` and `Gₙ` whose increment variances are ordered by (2.10.7), via
Slepian's lemma A.2.5. For finitely many functions the comparison of expected maxima is
`integral_vmax_mulVec_le`; the passage to `E sup |Hₙ(f) − Hₙ(hⱼ)|` uses
`sup |Xₛ − Xₜ| = sup X + sup (−X)`; for finite index sets this step is
`LipschitzGaussian.integral_vmax_abs_sub_le` in `EmpiricalProcess.Donsker.LipschitzGaussian`.
Lemma 2.10.17 needs Sudakov's
inequality in covering-number form, for which `sudakov_minoration` supplies the finite-point
bound (its shift is harmless for `ε √(log N(ε)) → 0`). Lemma 2.10.18 for finite Gaussian
vectors is `LipschitzGaussian.exists_lintegral_sup_vmax_le` (with the weaker Borell inequality
of `GaussianConcentration`); Lemma 2.10.16 needs the multiplier theorems, not supplied here.
-/

namespace EmpiricalProcess
namespace GaussianComparison

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Matrix

/-! ### Stein's identity for the standard normal law -/

/-- Integrability under `N(0,1)` is integrability of `φ · g` under Lebesgue measure. -/
lemma integrable_gaussianReal_iff {g : ℝ → ℝ} :
    Integrable g (gaussianReal 0 1) ↔ Integrable (fun x => gaussianPDFReal 0 1 x * g x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF]

lemma hasDerivAt_gaussianPDFReal_std (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(x * gaussianPDFReal 0 1 x)) x := by
  have hfun : gaussianPDFReal 0 1 = fun y => (√(2 * π))⁻¹ * rexp (-y ^ 2 / 2) := by
    ext y; simp [gaussianPDFReal_def]
  rw [hfun]
  have h := (((hasDerivAt_id x).pow 2).neg.div_const 2).exp.const_mul (√(2 * π))⁻¹
  convert h using 1
  · ext y; simp [Pi.neg_apply, Pi.pow_apply]
  · simp only [Pi.neg_apply, Pi.pow_apply, id]; ring

/-- **Stein's identity** for `Z ~ N(0,1)`: `E[Z f(Z)] = E f'(Z)` whenever `f` is differentiable
with derivative `f'` and `f(Z)`, `Z f(Z)`, `f'(Z)` are integrable. (vdV&W (2023), p. 604, proof
of Lemma A.2.2, use a related integration-by-parts formula, for the Ornstein–Uhlenbeck generator,
without proof; this form is the library's.) -/
theorem integral_mul_eq_integral_deriv_gaussianReal {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hi : Integrable f (gaussianReal 0 1))
    (hxi : Integrable (fun x => x * f x) (gaussianReal 0 1))
    (hi' : Integrable f' (gaussianReal 0 1)) :
    ∫ x, x * f x ∂gaussianReal 0 1 = ∫ x, f' x ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  rw [integrable_gaussianReal_iff] at hi hxi hi'
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (u' := f') (v := gaussianPDFReal 0 1)
    (v' := fun x => -(x * gaussianPDFReal 0 1 x))
    (fun x _ => hf x) (fun x _ => hasDerivAt_gaussianPDFReal_std x)
    (by
      refine (hxi.neg).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply, Pi.neg_apply]; ring)
    (by refine hi'.congr (ae_of_all _ fun x => ?_); simp only [Pi.mul_apply]; ring)
    (by refine hi.congr (ae_of_all _ fun x => ?_); simp only [Pi.mul_apply]; ring)
  simp only [smul_eq_mul]
  have e1 : ∫ x, gaussianPDFReal 0 1 x * (x * f x)
      = -∫ x, f x * -(x * gaussianPDFReal 0 1 x) := by
    rw [← integral_neg]; congr 1; ext x; ring
  have e2 : ∫ x, gaussianPDFReal 0 1 x * f' x = ∫ x, f' x * gaussianPDFReal 0 1 x := by
    congr 1; ext x; ring
  rw [e1, e2, key, neg_neg]

/-! ### Gaussian integration by parts on `ℝ^κ` -/

variable {κ : Type*} [Fintype κ]

/-- The standard normal law `N(0, I)` on `κ → ℝ`, as the product of `N(0,1)` laws. -/
noncomputable abbrev gaussPi (κ : Type*) [Fintype κ] : Measure (κ → ℝ) :=
  Measure.pi fun _ : κ => gaussianReal 0 1

/-- Splitting `ℝ^κ` at the coordinate `k`: `(a, z) ↦ x` with `x k = a` and `x j = z j` for
`j ≠ k`. -/
noncomputable def splitAt [DecidableEq κ] (k : κ) :
    ℝ × ({j : κ // ¬ j = k} → ℝ) ≃ᵐ (κ → ℝ) :=
  ((MeasurableEquiv.funUnique {j : κ // j = k} ℝ).symm.prodCongr (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (fun j => j = k)).symm

omit [Fintype κ] in
lemma splitAt_apply [DecidableEq κ] (k : κ) (a : ℝ) (z : {j : κ // ¬ j = k} → ℝ) :
    splitAt k (a, z) = fun j => if h : j = k then a else z ⟨j, h⟩ := by
  ext j
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (fun j => j = k)).symm
    ((MeasurableEquiv.funUnique {j : κ // j = k} ℝ).symm a, z) j = _
  change (if h : j = k then ((MeasurableEquiv.funUnique {j : κ // j = k} ℝ).symm a) ⟨j, h⟩
    else z ⟨j, h⟩) = _
  split_ifs with h
  · subst h; rfl
  · rfl

omit [Fintype κ] in
lemma splitAt_update [DecidableEq κ] (k : κ) (a : ℝ) (z : {j : κ // ¬ j = k} → ℝ) :
    splitAt k (a, z) = Function.update (splitAt k (0, z)) k a := by
  ext j
  rw [splitAt_apply, splitAt_apply]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

lemma measurePreserving_splitAt [DecidableEq κ] (k : κ) :
    MeasurePreserving (splitAt k)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : {j : κ // ¬ j = k} => gaussianReal 0 1))
      (gaussPi κ) := by
  have h1 := (measurePreserving_funUnique (gaussianReal 0 1) {j : κ // j = k}).symm
  have h2 := h1.prod (MeasurePreserving.id
    (Measure.pi fun _ : {j : κ // ¬ j = k} => gaussianReal 0 1))
  have h3 := (measurePreserving_piEquivPiSubtypeProd (fun _ : κ => gaussianReal 0 1)
    (fun j => j = k)).symm
  refine h3.comp ?_
  convert h2 using 2
  · ext p <;> rfl
  · exact congrArg (fun inst : Fintype {j : κ // j = k} =>
      letI := inst
      Measure.pi fun _ : {j : κ // j = k} => gaussianReal 0 1) (Subsingleton.elim _ _)

/-- **Gaussian integration by parts** in one coordinate: for `ξ ~ N(0, I)` on `ℝ^κ`,
`E[ξₖ G(ξ)] = E[∂ₖG(ξ)]`, where `G'` is the partial derivative of `G` in the `k`-th coordinate
(in the sense of `hG`), under integrability of `G(ξ)`, `ξₖ G(ξ)` and `G'(ξ)`. This is the
identity behind the interpolation proofs of the comparison results of vdV&W (2023),
Appendix A.2.1; the general form is the library's own. -/
theorem integral_coord_mul_eq_integral_partial [DecidableEq κ] (k : κ) {G G' : (κ → ℝ) → ℝ}
    (hG : ∀ x (a : ℝ), HasDerivAt (fun t => G (Function.update x k t))
      (G' (Function.update x k a)) a)
    (hi : Integrable G (gaussPi κ)) (hxi : Integrable (fun x => x k * G x) (gaussPi κ))
    (hi' : Integrable G' (gaussPi κ)) :
    ∫ x, x k * G x ∂gaussPi κ = ∫ x, G' x ∂gaussPi κ := by
  have mp := measurePreserving_splitAt (κ := κ) k
  set γr := Measure.pi fun _ : {j : κ // ¬ j = k} => gaussianReal 0 1
  have hk : ∀ a z, splitAt k (a, z) k = a := fun a z => by simp [splitAt_apply]
  rw [← mp.integral_comp' (fun x => x k * G x), ← mp.integral_comp' G']
  have hxi' : Integrable (fun p => splitAt k p k * G (splitAt k p))
      ((gaussianReal 0 1).prod γr) := mp.integrable_comp_emb (splitAt k).measurableEmbedding |>.2
    hxi
  have hi2 : Integrable (fun p => G (splitAt k p)) ((gaussianReal 0 1).prod γr) :=
    (mp.integrable_comp_emb (splitAt k).measurableEmbedding).2 hi
  have hi2' : Integrable (fun p => G' (splitAt k p)) ((gaussianReal 0 1).prod γr) :=
    (mp.integrable_comp_emb (splitAt k).measurableEmbedding).2 hi'
  rw [integral_prod_symm _ hxi', integral_prod_symm _ hi2']
  refine integral_congr_ae ?_
  filter_upwards [hxi'.prod_left_ae, hi2.prod_left_ae, hi2'.prod_left_ae] with z h1 h2 h3
  simp only [hk] at h1 ⊢
  refine integral_mul_eq_integral_deriv_gaussianReal (f := fun a => G (splitAt k (a, z)))
    (f' := fun a => G' (splitAt k (a, z))) (fun a => ?_) h2 h1 h3
  have := hG (splitAt k (0, z)) a
  simp only [← splitAt_update] at this
  exact this

lemma integrable_coord (k : κ) : Integrable (fun x : κ → ℝ => x k) (gaussPi κ) :=
  ((measurePreserving_eval (fun _ : κ => gaussianReal 0 1) k).integrable_comp
    aestronglyMeasurable_id).2 IsGaussian.integrable_id

lemma integrable_sum_mul_abs_coord (c : κ → ℝ) :
    Integrable (fun x : κ → ℝ => ∑ k, c k * |x k|) (gaussPi κ) :=
  integrable_finsetSum _ fun k _ => (integrable_coord k).abs.const_mul (c k)

/-! ### Test functions with bounded first and second partial derivatives -/

variable {ι : Type*} [Fintype ι]

/-- The coordinate projection `z ↦ zᵢ` on `ℝ^ι`. -/
abbrev prj (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i

/-- A function `F : ℝ^ι → ℝ` with partial derivatives `D1 i = ∂ᵢF` and `D2 i j = ∂ⱼ∂ᵢF`
everywhere, bounded by `C1` and `C2`. This is the class of test functions of the Gaussian
interpolation argument (the library's own packaging). -/
structure BddSecondDeriv (F : (ι → ℝ) → ℝ) where
  D1 : ι → (ι → ℝ) → ℝ
  D2 : ι → ι → (ι → ℝ) → ℝ
  C1 : ℝ
  C2 : ℝ
  hasFDerivAt : ∀ z, HasFDerivAt F (∑ i, D1 i z • prj i) z
  hasFDerivAt_D1 : ∀ i z, HasFDerivAt (D1 i) (∑ j, D2 i j z • prj j) z
  abs_D1_le : ∀ i z, |D1 i z| ≤ C1
  abs_D2_le : ∀ i j z, |D2 i j z| ≤ C2

lemma sum_smul_prj_apply (c v : ι → ℝ) :
    (∑ i, c i • prj i) v = ∑ i, c i * v i := by
  simp

namespace BddSecondDeriv

variable {F : (ι → ℝ) → ℝ} (h : BddSecondDeriv F)
include h

lemma continuous : Continuous F :=
  continuous_iff_continuousAt.2 fun z => (h.hasFDerivAt z).continuousAt

lemma continuous_D1 (i : ι) : Continuous (h.D1 i) :=
  continuous_iff_continuousAt.2 fun z => (h.hasFDerivAt_D1 i z).continuousAt

lemma measurable_D2 [DecidableEq ι] (i j : ι) : Measurable (h.D2 i j) := by
  have : h.D2 i j = fun z => fderiv ℝ (h.D1 i) z (Pi.single j 1) := by
    funext z
    rw [(h.hasFDerivAt_D1 i z).fderiv, sum_smul_prj_apply]
    simp [Pi.single_apply]
  rw [this]
  exact measurable_fderiv_apply_const ℝ (h.D1 i) _

/-- A bounded gradient gives the growth bound `|F z − F 0| ≤ C1 ∑ᵢ |zᵢ|`. -/
lemma abs_sub_le (z : ι → ℝ) : |F z - F 0| ≤ h.C1 * ∑ i, |z i| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (t • z)) (∑ i, h.D1 i (t • z) * z i) t := by
    intro t
    have := (h.hasFDerivAt (t • z)).comp_hasDerivAt t ((hasDerivAt_id t).smul_const z)
    exact this.congr_deriv (by simp)
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => F (t • z))
    (a := 0) (b := 1) (C := h.C1 * ∑ i, |z i|)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => by
      rw [Real.norm_eq_abs, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (h.abs_D1_le i _) (abs_nonneg _)) 1
    (by simp)
  simpa using key

end BddSecondDeriv

/-! ### Matrices acting on `ℝ^κ` -/

omit [Fintype ι] in
lemma continuous_mulVec (M : Matrix ι κ ℝ) : Continuous fun x : κ → ℝ => M *ᵥ x :=
  continuous_const.matrix_mulVec continuous_id

omit [Fintype ι] in
lemma mulVec_apply_eq_sum (M : Matrix ι κ ℝ) (x : κ → ℝ) (i : ι) :
    (M *ᵥ x) i = ∑ k, M i k * x k := rfl

omit [Fintype ι] in
lemma abs_mulVec_apply_le (M : Matrix ι κ ℝ) (x : κ → ℝ) (i : ι) :
    |(M *ᵥ x) i| ≤ ∑ k, |M i k| * |x k| := by
  rw [mulVec_apply_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [abs_mul]

omit [Fintype ι] in
lemma mulVec_update [DecidableEq κ] (M : Matrix ι κ ℝ) (x : κ → ℝ) (k : κ) (t : ℝ) :
    M *ᵥ Function.update x k t = M *ᵥ x + (t - x k) • fun j => M j k := by
  have : Function.update x k t = x + Pi.single k (t - x k) := by
    ext l
    by_cases hl : l = k
    · subst hl; simp
    · simp [hl]
  rw [this, Matrix.mulVec_add]
  ext j
  simp [Matrix.mulVec, mul_comm]

variable {F : (ι → ℝ) → ℝ}

lemma BddSecondDeriv.integrable_comp (h : BddSecondDeriv F) (M : Matrix ι κ ℝ) :
    Integrable (fun x => F (M *ᵥ x)) (gaussPi κ) := by
  refine Integrable.mono' ((integrable_const |F 0|).add (integrable_sum_mul_abs_coord
    (fun k => |h.C1| * ∑ i, |M i k|)))
    (h.continuous.comp (continuous_mulVec M)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h1 := h.abs_sub_le (M *ᵥ x)
  have h2 : h.C1 * ∑ i, |(M *ᵥ x) i| ≤ ∑ k, |h.C1| * (∑ i, |M i k|) * |x k| := by
    calc h.C1 * ∑ i, |(M *ᵥ x) i| ≤ |h.C1| * ∑ i, |(M *ᵥ x) i| :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ ≤ |h.C1| * ∑ i, ∑ k, |M i k| * |x k| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => abs_mulVec_apply_le M x i)
            (abs_nonneg _)
      _ = ∑ k, |h.C1| * (∑ i, |M i k|) * |x k| := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul]
          ring
  rw [Real.norm_eq_abs]
  have : |F (M *ᵥ x)| ≤ |F 0| + |F (M *ᵥ x) - F 0| := by
    have := abs_add_le (F 0) (F (M *ᵥ x) - F 0); simpa using this
  simp only [Pi.add_apply]
  linarith

/-- Gaussian integration by parts for the first partials along a linear image:
`E[∂ᵢF(Mξ) (Nξ)ᵢ] = ∑ⱼ (N Mᵀ)ᵢⱼ E[∂ⱼ∂ᵢF(Mξ)]` for `ξ ~ N(0, I)`. -/
lemma BddSecondDeriv.integral_D1_mul [DecidableEq ι] [DecidableEq κ] (h : BddSecondDeriv F)
    (M N : Matrix ι κ ℝ) (i : ι) :
    ∫ x, h.D1 i (M *ᵥ x) * (N *ᵥ x) i ∂gaussPi κ
      = ∑ j, (N * M.transpose) i j * ∫ x, h.D2 i j (M *ᵥ x) ∂gaussPi κ := by
  have hmeasG : ∀ j, AEStronglyMeasurable (fun x => h.D2 i j (M *ᵥ x)) (gaussPi κ) := fun j =>
    ((h.measurable_D2 i j).comp (continuous_mulVec M).measurable).aestronglyMeasurable
  have hintD2 : ∀ j, Integrable (fun x => h.D2 i j (M *ᵥ x)) (gaussPi κ) := fun j =>
    Integrable.of_bound (hmeasG j) h.C2 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact h.abs_D2_le i j _)
  have hmeas1 : AEStronglyMeasurable (fun x => h.D1 i (M *ᵥ x)) (gaussPi κ) :=
    ((h.continuous_D1 i).comp (continuous_mulVec M)).aestronglyMeasurable
  have hb1 : ∀ᵐ x ∂gaussPi κ, ‖h.D1 i (M *ᵥ x)‖ ≤ h.C1 :=
    ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h.abs_D1_le i _
  have hint1 : ∀ k, Integrable (fun x => x k * h.D1 i (M *ᵥ x)) (gaussPi κ) := fun k =>
    (integrable_coord k).mul_bdd hmeas1 hb1
  have ibp : ∀ k, ∫ x, x k * h.D1 i (M *ᵥ x) ∂gaussPi κ
      = ∑ j, M j k * ∫ x, h.D2 i j (M *ᵥ x) ∂gaussPi κ := by
    intro k
    rw [integral_coord_mul_eq_integral_partial k
      (G' := fun x => ∑ j, M j k * h.D2 i j (M *ᵥ x)) ?_
      (Integrable.of_bound hmeas1 h.C1 hb1) (hint1 k)
      (integrable_finsetSum _ fun j _ => (hintD2 j).const_mul _)]
    · rw [integral_finsetSum _ fun j _ => (hintD2 j).const_mul _]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    · intro x a
      have hfun : (fun t => h.D1 i (M *ᵥ Function.update x k t))
          = fun t => h.D1 i (M *ᵥ x + (t - x k) • fun j => M j k) := by
        funext t; rw [mulVec_update]
      rw [hfun]
      have hp : HasDerivAt (fun t : ℝ => M *ᵥ x + (t - x k) • fun j => M j k)
          (fun j => M j k) a := by
        simpa using (((hasDerivAt_id a).sub_const (x k)).smul_const
          (fun j => M j k)).const_add (M *ᵥ x)
      have := (h.hasFDerivAt_D1 i (M *ᵥ x + (a - x k) • fun j => M j k)).comp_hasDerivAt a hp
      rw [← mulVec_update] at this
      refine this.congr_deriv ?_
      rw [sum_smul_prj_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hexp : ∀ x, h.D1 i (M *ᵥ x) * (N *ᵥ x) i
      = ∑ k, N i k * (x k * h.D1 i (M *ᵥ x)) := by
    intro x
    rw [mulVec_apply_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ => (hint1 k).const_mul _]
  simp_rw [integral_const_mul, ibp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.transpose_apply]
  ring

lemma BddSecondDeriv.integrable_D2_comp [DecidableEq ι] (h : BddSecondDeriv F)
    (M : Matrix ι κ ℝ) (i j : ι) : Integrable (fun x => h.D2 i j (M *ᵥ x)) (gaussPi κ) :=
  Integrable.of_bound
    ((h.measurable_D2 i j).comp (continuous_mulVec M).measurable).aestronglyMeasurable h.C2
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h.abs_D2_le i j _)

omit [Fintype ι] in
lemma integrable_mulVec_apply (M : Matrix ι κ ℝ) (i : ι) :
    Integrable (fun x => (M *ᵥ x) i) (gaussPi κ) := by
  simp_rw [mulVec_apply_eq_sum]
  exact integrable_finsetSum _ fun k _ => (integrable_coord k).const_mul _

omit [Fintype ι] in
/-- A linear image of a standard Gaussian vector is centered: `E (Mξ)ᵢ = 0`. -/
lemma integral_mulVec_apply_eq_zero (M : Matrix ι κ ℝ) (i : ι) :
    ∫ x, (M *ᵥ x) i ∂gaussPi κ = 0 := by
  simp_rw [mulVec_apply_eq_sum]
  rw [integral_finsetSum _ fun k _ => (integrable_coord k).const_mul _]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_const_mul]
  have hmap := (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) k).map_eq
  have : ∫ x, x k ∂gaussPi κ = ∫ y, y ∂gaussianReal 0 1 := by
    have h : ∫ y, y ∂((gaussPi κ).map (fun f => f k)) = ∫ x, x k ∂gaussPi κ :=
      integral_map (measurable_pi_apply k).aemeasurable measurable_id'.aestronglyMeasurable
    rw [← h]
    exact congrArg (fun m => ∫ y, y ∂m) hmap
  rw [this, integral_id_gaussianReal, mul_zero]

omit [Fintype ι] in
lemma mul_transpose_rotation {A B : Matrix ι κ ℝ} (hAB : A * B.transpose = 0) (θ : ℝ) :
    ((-Real.sin θ) • A + Real.cos θ • B) * (Real.cos θ • A + Real.sin θ • B).transpose
      = (Real.sin θ * Real.cos θ) • (B * B.transpose - A * A.transpose) := by
  have hBA : B * A.transpose = 0 := by
    have := congrArg Matrix.transpose hAB
    simpa [Matrix.transpose_mul] using this
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, hAB, hBA, smul_zero, add_zero, zero_add, smul_smul]
  module

/-- **Gaussian interpolation (Kahane-type comparison) for independent representations.**
Let `ξ ~ N(0, I)` on `ℝ^κ` and let `X = Aξ`, `Y = Bξ` with `A Bᵀ = 0` (so `X` and `Y` are
independent centered Gaussian vectors with covariances `A Aᵀ` and `B Bᵀ`). If
`∑ᵢⱼ (B Bᵀ − A Aᵀ)ᵢⱼ ∂ᵢ∂ⱼF ≥ 0` everywhere, then `E F(X) ≤ E F(Y)`.

The proof differentiates `θ ↦ E F(cos θ · X + sin θ · Y)` on `[0, π/2]` and applies Gaussian
integration by parts; the derivative is `sin θ cos θ · E ∑ᵢⱼ (B Bᵀ − A Aᵀ)ᵢⱼ ∂ᵢ∂ⱼF(·)`. This is
the device behind vdV&W (2023), Proposition A.2.5, p. 606 (whose proof is only cited there). -/
theorem BddSecondDeriv.integral_le_of_mul_transpose_eq_zero [DecidableEq ι] [DecidableEq κ]
    (h : BddSecondDeriv F) {A B : Matrix ι κ ℝ} (hAB : A * B.transpose = 0)
    (hD : ∀ z, 0 ≤ ∑ i, ∑ j, (B * B.transpose - A * A.transpose) i j * h.D2 i j z) :
    ∫ x, F (A *ᵥ x) ∂gaussPi κ ≤ ∫ x, F (B *ᵥ x) ∂gaussPi κ := by
  set Δ := B * B.transpose - A * A.transpose
  let Mθ : ℝ → Matrix ι κ ℝ := fun θ => Real.cos θ • A + Real.sin θ • B
  let Nθ : ℝ → Matrix ι κ ℝ := fun θ => (-Real.sin θ) • A + Real.cos θ • B
  have hpath : ∀ x θ, HasDerivAt (fun θ => Mθ θ *ᵥ x) (Nθ θ *ᵥ x) θ := by
    intro x θ
    have e : ∀ θ, Mθ θ *ᵥ x = Real.cos θ • (A *ᵥ x) + Real.sin θ • (B *ᵥ x) := fun θ => by
      simp [Mθ, Matrix.add_mulVec, Matrix.smul_mulVec]
    have e' : Nθ θ *ᵥ x = (-Real.sin θ) • (A *ᵥ x) + Real.cos θ • (B *ᵥ x) := by
      simp [Nθ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec]
    simp only [e, e']
    exact ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)
  have hFpath : ∀ x θ, HasDerivAt (fun θ => F (Mθ θ *ᵥ x))
      (∑ i, h.D1 i (Mθ θ *ᵥ x) * (Nθ θ *ᵥ x) i) θ := fun x θ =>
    ((h.hasFDerivAt _).comp_hasDerivAt θ (hpath x θ)).congr_deriv (sum_smul_prj_apply _ _)
  have hC1 : ∀ i, 0 ≤ h.C1 := fun i => (abs_nonneg _).trans (h.abs_D1_le i 0)
  set bound : (κ → ℝ) → ℝ := fun x => ∑ i, h.C1 * ∑ k, (|A i k| + |B i k|) * |x k|
  have hbound_int : Integrable bound (gaussPi κ) :=
    integrable_finsetSum _ fun i _ =>
      (integrable_sum_mul_abs_coord (fun k => |A i k| + |B i k|)).const_mul _
  have hbound : ∀ x θ, ‖∑ i, h.D1 i (Mθ θ *ᵥ x) * (Nθ θ *ᵥ x) i‖ ≤ bound x := by
    intro x θ
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul (h.abs_D1_le i _) ?_ (abs_nonneg _) (hC1 i)
    refine (abs_mulVec_apply_le _ x i).trans (Finset.sum_le_sum fun k _ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    simp only [Nθ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)
  have hderiv : ∀ θ, HasDerivAt (fun θ => ∫ x, F (Mθ θ *ᵥ x) ∂gaussPi κ)
      (Real.sin θ * Real.cos θ * ∫ x, ∑ i, ∑ j, Δ i j * h.D2 i j (Mθ θ *ᵥ x) ∂gaussPi κ) θ := by
    intro θ
    have hmeasD : AEStronglyMeasurable
        (fun x => ∑ i, h.D1 i (Mθ θ *ᵥ x) * (Nθ θ *ᵥ x) i) (gaussPi κ) :=
      (continuous_finsetSum _ fun i _ =>
        ((h.continuous_D1 i).comp (continuous_mulVec _)).mul
          ((continuous_apply i).comp (continuous_mulVec _))).aestronglyMeasurable
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussPi κ)
      (F := fun θ x => F (Mθ θ *ᵥ x))
      (F' := fun θ x => ∑ i, h.D1 i (Mθ θ *ᵥ x) * (Nθ θ *ᵥ x) i) (x₀ := θ)
      (s := univ) Filter.univ_mem
      (Eventually.of_forall fun θ' =>
        (h.continuous.comp (continuous_mulVec _)).aestronglyMeasurable)
      (h.integrable_comp _) hmeasD (ae_of_all _ fun x θ' _ => hbound x θ') hbound_int
      (ae_of_all _ fun x θ' _ => hFpath x θ')
    refine this.2.congr_deriv ?_
    have hint : ∀ i, Integrable (fun x => h.D1 i (Mθ θ *ᵥ x) * (Nθ θ *ᵥ x) i) (gaussPi κ) :=
      fun i => (integrable_mulVec_apply _ i).bdd_mul
        ((h.continuous_D1 i).comp (continuous_mulVec _)).aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h.abs_D1_le i _)
    rw [integral_finsetSum _ fun i _ => hint i]
    have hrot : Nθ θ * (Mθ θ).transpose = (Real.sin θ * Real.cos θ) • Δ :=
      mul_transpose_rotation hAB θ
    simp_rw [h.integral_D1_mul, hrot]
    have hI : ∀ i, ∫ x, ∑ j, Δ i j * h.D2 i j (Mθ θ *ᵥ x) ∂gaussPi κ
        = ∑ j, Δ i j * ∫ x, h.D2 i j (Mθ θ *ᵥ x) ∂gaussPi κ := fun i => by
      rw [integral_finsetSum _ fun j _ => (h.integrable_D2_comp _ i j).const_mul _]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    have hI2 : ∫ x, ∑ i, ∑ j, Δ i j * h.D2 i j (Mθ θ *ᵥ x) ∂gaussPi κ
        = ∑ i, ∫ x, ∑ j, Δ i j * h.D2 i j (Mθ θ *ᵥ x) ∂gaussPi κ :=
      integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => (h.integrable_D2_comp _ i j).const_mul _
    rw [hI2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hI i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    ring
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hmono : MonotoneOn (fun θ => ∫ x, F (Mθ θ *ᵥ x) ∂gaussPi κ) (Icc 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
      (fun θ _ => (hderiv θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hderiv θ).differentiableAt.differentiableWithinAt) fun θ hθ => ?_
    rw [interior_Icc] at hθ
    rw [(hderiv θ).deriv]
    refine mul_nonneg (mul_nonneg ?_ ?_) (integral_nonneg fun x => hD _)
    · exact Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
    · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
  have := hmono (left_mem_Icc.2 hpi) (right_mem_Icc.2 hpi) hpi
  simpa [Mθ] using this

/-! ### Comparison for arbitrary representations -/

section TwoSpaces

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]

lemma measurePreserving_restrict_inl :
    MeasurePreserving (fun x : κ₁ ⊕ κ₂ → ℝ => fun k => x (Sum.inl k))
      (gaussPi (κ₁ ⊕ κ₂)) (gaussPi κ₁) :=
  measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi (fun _ => gaussianReal 0 1))

lemma measurePreserving_restrict_inr :
    MeasurePreserving (fun x : κ₁ ⊕ κ₂ → ℝ => fun k => x (Sum.inr k))
      (gaussPi (κ₁ ⊕ κ₂)) (gaussPi κ₂) :=
  measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi (fun _ => gaussianReal 0 1))

lemma integral_comp_restrict_inl {g : (κ₁ → ℝ) → ℝ} (hg : Continuous g) :
    ∫ x, g (fun k => x (Sum.inl k)) ∂gaussPi (κ₁ ⊕ κ₂) = ∫ y, g y ∂gaussPi κ₁ := by
  have mp := measurePreserving_restrict_inl (κ₁ := κ₁) (κ₂ := κ₂)
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable hg.aestronglyMeasurable]

lemma integral_comp_restrict_inr {g : (κ₂ → ℝ) → ℝ} (hg : Continuous g) :
    ∫ x, g (fun k => x (Sum.inr k)) ∂gaussPi (κ₁ ⊕ κ₂) = ∫ y, g y ∂gaussPi κ₂ := by
  have mp := measurePreserving_restrict_inr (κ₁ := κ₁) (κ₂ := κ₂)
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable hg.aestronglyMeasurable]

/-- **Gaussian comparison (Kahane-type inequality).** Let `X = Aξ` and `Y = Bη` be centered
Gaussian vectors in `ℝ^ι` with covariance matrices `A Aᵀ` and `B Bᵀ` (`ξ`, `η` standard normal
on `ℝ^κ₁`, `ℝ^κ₂`). If `F` has bounded first and second partial derivatives and
`∑ᵢⱼ (B Bᵀ − A Aᵀ)ᵢⱼ ∂ᵢ∂ⱼF ≥ 0` everywhere, then `E F(X) ≤ E F(Y)`. The library's general
form of the comparison principle behind vdV&W (2023), Proposition A.2.5, p. 606. -/
theorem BddSecondDeriv.integral_comp_mulVec_le [DecidableEq ι] [DecidableEq κ₁]
    [DecidableEq κ₂] (h : BddSecondDeriv F) (A : Matrix ι κ₁ ℝ) (B : Matrix ι κ₂ ℝ)
    (hD : ∀ z, 0 ≤ ∑ i, ∑ j, (B * B.transpose - A * A.transpose) i j * h.D2 i j z) :
    ∫ x, F (A *ᵥ x) ∂gaussPi κ₁ ≤ ∫ x, F (B *ᵥ x) ∂gaussPi κ₂ := by
  set A' : Matrix ι (κ₁ ⊕ κ₂) ℝ := Matrix.fromCols A 0
  set B' : Matrix ι (κ₁ ⊕ κ₂) ℝ := Matrix.fromCols 0 B
  have hA : ∀ x, A' *ᵥ x = A *ᵥ fun k => x (Sum.inl k) := fun x => by
    simp [A', Function.comp_def]
  have hB : ∀ x, B' *ᵥ x = B *ᵥ fun k => x (Sum.inr k) := fun x => by
    simp [B', Function.comp_def]
  have hAB : A' * B'.transpose = 0 := by
    simp [A', B', Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  have hAA : A' * A'.transpose = A * A.transpose := by
    simp [A', Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  have hBB : B' * B'.transpose = B * B.transpose := by
    simp [B', Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  have key := h.integral_le_of_mul_transpose_eq_zero hAB (by rw [hAA, hBB]; exact hD)
  simp only [hA, hB] at key
  rwa [integral_comp_restrict_inl (g := fun y => F (A *ᵥ y))
      (h.continuous.comp (continuous_mulVec A)),
    integral_comp_restrict_inr (g := fun y => F (B *ᵥ y))
      (h.continuous.comp (continuous_mulVec B))] at key

end TwoSpaces

/-! ### The smooth maximum as a test function -/

section SoftMax

open GaussianApprox

variable {p : ℕ}

lemma softMaxWeight_le_one [NeZero p] (β : ℝ) (x : Fin p → ℝ) (j : Fin p) :
    softMaxWeight β x j ≤ 1 := by
  rw [← sum_softMaxWeight β x]
  exact Finset.single_le_sum (fun k _ => softMaxWeight_nonneg β x k) (Finset.mem_univ j)

lemma abs_softMaxW_le_one {r : Fin p → ℝ} (h0 : ∀ j, 0 ≤ r j) (h1 : ∀ j, r j ≤ 1)
    (j k : Fin p) : |softMaxW r j k| ≤ 1 := by
  have := h0 j; have := h1 j; have := h0 k; have := h1 k
  unfold softMaxW
  split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith

/-- The smooth maximum `F_β` ([CCK14] notation, see `GaussianApprox.softMax`) has bounded first
and second partial derivatives: `∂ᵢF_β = πᵢ ∈ [0, 1]` and `∂ⱼ∂ᵢF_β = β wᵢⱼ` with `|wᵢⱼ| ≤ 1`. -/
noncomputable def softMaxBdd [NeZero p] {β : ℝ} (hβ : 0 < β) :
    BddSecondDeriv (softMax (p := p) β) where
  D1 i z := softMaxWeight β z i
  D2 i j z := β * softMaxW (softMaxWeight β z) i j
  C1 := 1
  C2 := β
  hasFDerivAt z := hasFDerivAt_softMax hβ.ne' z
  hasFDerivAt_D1 i z := by
    refine (hasFDerivAt_softMaxWeight hβ.ne' z i).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    rw [sum_smul_prj_apply]
    simp only [smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, softMaxW]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  abs_D1_le i z := by
    rw [abs_of_nonneg (softMaxWeight_nonneg β z i)]
    exact softMaxWeight_le_one β z i
  abs_D2_le i j z := by
    rw [abs_mul, abs_of_pos hβ]
    exact mul_le_of_le_one_right hβ.le (abs_softMaxW_le_one (softMaxWeight_nonneg β z)
      (softMaxWeight_le_one β z) i j)

/-- `∑ᵢⱼ Δᵢⱼ wᵢⱼ = ½ ∑ᵢⱼ rᵢ rⱼ (Δᵢᵢ + Δⱼⱼ − Δᵢⱼ − Δⱼᵢ)` for a probability vector `r`, hence it
is nonnegative when every `Δᵢᵢ + Δⱼⱼ − Δᵢⱼ − Δⱼᵢ` is. -/
lemma sum_mul_softMaxW_nonneg {Δ : Matrix (Fin p) (Fin p) ℝ} {r : Fin p → ℝ}
    (h0 : ∀ j, 0 ≤ r j) (h1 : ∑ j, r j = 1)
    (hΔ : ∀ i j, 0 ≤ Δ i i + Δ j j - Δ i j - Δ j i) :
    0 ≤ ∑ i, ∑ j, Δ i j * softMaxW r i j := by
  have e1 : ∑ i, ∑ j, Δ i j * softMaxW r i j
      = ∑ i, Δ i i * r i - ∑ i, ∑ j, Δ i j * (r i * r j) := by
    simp only [softMaxW, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsum : ∀ c : Fin p → ℝ, ∑ i, ∑ j, r i * r j * c i = ∑ i, c i * r i := fun c => by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, h1]; ring
  have e2 : ∑ i, ∑ j, r i * r j * (Δ i i + Δ j j - Δ i j - Δ j i)
      = 2 * (∑ i, Δ i i * r i - ∑ i, ∑ j, Δ i j * (r i * r j)) := by
    have a1 := hsum (fun i => Δ i i)
    have a2 : ∑ i, ∑ j, r i * r j * Δ j j = ∑ i, Δ i i * r i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, h1]; ring
    have a3 : ∑ i, ∑ j, r i * r j * Δ j i = ∑ i, ∑ j, Δ i j * (r i * r j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have a4 : ∑ i, ∑ j, r i * r j * Δ i j = ∑ i, ∑ j, Δ i j * (r i * r j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [a1, a2, a3, a4]; ring
  have : 0 ≤ ∑ i, ∑ j, r i * r j * (Δ i i + Δ j j - Δ i j - Δ j i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (h0 i) (h0 j)) (hΔ i j)
  rw [e1]; linarith

end SoftMax

omit [Fintype ι] in
/-- `(A Aᵀ)ᵢᵢ + (A Aᵀ)ⱼⱼ − (A Aᵀ)ᵢⱼ − (A Aᵀ)ⱼᵢ = ∑ₖ (Aᵢₖ − Aⱼₖ)²`, i.e.
`E(Xᵢ − Xⱼ)²` for `X = Aξ`. -/
lemma mul_transpose_increment (A : Matrix ι κ ℝ) (i j : ι) :
    (A * A.transpose) i i + (A * A.transpose) j j - (A * A.transpose) i j
      - (A * A.transpose) j i = ∑ k, (A i k - A j k) ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Sudakov–Fernique inequality for the maximum -/

section Maximum

open GaussianApprox

variable {p : ℕ}

lemma le_vmax [NeZero p] (x : Fin p → ℝ) (j : Fin p) : x j ≤ vmax x :=
  Finset.le_sup' x (Finset.mem_univ j)

lemma continuous_vmax [NeZero p] : Continuous (vmax : (Fin p → ℝ) → ℝ) :=
  Continuous.finset_sup'_apply (f := fun (j : Fin p) (x : Fin p → ℝ) => x j)
    Finset.univ_nonempty fun j _ => continuous_apply j

lemma abs_vmax_le [NeZero p] (x : Fin p → ℝ) : |vmax x| ≤ ∑ i, |x i| := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  change |Finset.univ.sup' Finset.univ_nonempty x| ≤ _
  rw [hj]
  exact Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)

lemma vmax_smul [NeZero p] {c : ℝ} (hc : 0 ≤ c) (x : Fin p → ℝ) : vmax (c • x) = c * vmax x := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun j _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_vmax x j) hc
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    change c * Finset.univ.sup' Finset.univ_nonempty x ≤ _
    rw [hj]
    simpa using le_vmax (c • x) j

lemma integrable_vmax_mulVec [NeZero p] (A : Matrix (Fin p) κ ℝ) :
    Integrable (fun x => vmax (A *ᵥ x)) (gaussPi κ) :=
  Integrable.mono' (integrable_finsetSum _ fun i _ => integrable_sum_mul_abs_coord
    (fun k => |A i k|)) (continuous_vmax.comp (continuous_mulVec A)).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_vmax_le _).trans (Finset.sum_le_sum fun i _ => abs_mulVec_apply_le A x i))

/-- `maxᵢ |(Aξ)ᵢ − (Aξ)_{i₀}|` is integrable. -/
lemma integrable_vmax_abs_sub [NeZero p] (A : Matrix (Fin p) κ ℝ) (i₀ : Fin p) :
    Integrable (fun x => vmax fun i => |(A *ᵥ x) i - (A *ᵥ x) i₀|) (gaussPi κ) := by
  refine Integrable.mono' (g := fun x => ∑ i, (|(A *ᵥ x) i| + |(A *ᵥ x) i₀|))
    (integrable_finsetSum Finset.univ fun i _ =>
    ((integrable_mulVec_apply A i).abs.add (integrable_mulVec_apply A i₀).abs))
    ((continuous_vmax.comp (continuous_pi fun i =>
      (((continuous_apply i).comp (continuous_mulVec A)).sub
        ((continuous_apply i₀).comp (continuous_mulVec A))).abs)).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_vmax_le _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_abs]
  exact abs_sub _ _

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]

/-- **Sudakov–Fernique inequality** (vdV&W (2023), Proposition A.2.5, first assertion, p. 606,
for a finite index set). Let `X = Aξ` and `Y = Bη` be centered Gaussian vectors indexed by
`Fin p` (`ξ`, `η` standard normal). If `E(Xᵢ − Xⱼ)² ≤ E(Yᵢ − Yⱼ)²` for all `i, j`, i.e.
`∑ₖ (Aᵢₖ − Aⱼₖ)² ≤ ∑ₖ (Bᵢₖ − Bⱼₖ)²`, then `E maxᵢ Xᵢ ≤ E maxᵢ Yᵢ`.

Deviation: the book cites Fernique (1974) and deduces this from the comparison of
`E sup |Xₛ − Xₜ|`; here it is proved directly by Gaussian interpolation applied to the smooth
maximum `F_β` and letting `β → ∞`. Separable processes over infinite index sets are not
treated; the passage by monotone limits along finite subsets is not formalized. -/
theorem integral_vmax_mulVec_le [NeZero p] (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2) :
    ∫ x, vmax (A *ᵥ x) ∂gaussPi κ₁ ≤ ∫ x, vmax (B *ᵥ x) ∂gaussPi κ₂ := by
  classical
  have hsoft : ∀ β, 0 < β →
      ∫ x, softMax β (A *ᵥ x) ∂gaussPi κ₁ ≤ ∫ x, softMax β (B *ᵥ x) ∂gaussPi κ₂ := by
    intro β hβ
    refine (softMaxBdd hβ).integral_comp_mulVec_le A B fun z => ?_
    have hw := sum_mul_softMaxW_nonneg (Δ := B * B.transpose - A * A.transpose)
      (r := softMaxWeight β z) (softMaxWeight_nonneg β z) (sum_softMaxWeight β z)
      (fun i j => by
        have h1 := mul_transpose_increment A i j
        have h2 := mul_transpose_increment B i j
        simp only [Matrix.sub_apply]
        linarith [hinc i j])
    change 0 ≤ ∑ i, ∑ j, (B * B.transpose - A * A.transpose) i j
      * (β * softMaxW (softMaxWeight β z) i j)
    have e : ∑ i, ∑ j, (B * B.transpose - A * A.transpose) i j
        * (β * softMaxW (softMaxWeight β z) i j)
        = β * ∑ i, ∑ j, (B * B.transpose - A * A.transpose) i j
          * softMaxW (softMaxWeight β z) i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact mul_nonneg hβ.le hw
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hL : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p))
  set β := (Real.log p + 1) / ε with hβdef
  have hβ : 0 < β := by positivity
  have hLβ : Real.log p / β ≤ ε := by
    rw [hβdef, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc ∫ x, vmax (A *ᵥ x) ∂gaussPi κ₁ ≤ ∫ x, softMax β (A *ᵥ x) ∂gaussPi κ₁ :=
        integral_mono (integrable_vmax_mulVec A) ((softMaxBdd hβ).integrable_comp A)
          fun x => vmax_le_softMax hβ _
    _ ≤ ∫ x, softMax β (B *ᵥ x) ∂gaussPi κ₂ := hsoft β hβ
    _ ≤ ∫ x, (vmax (B *ᵥ x) + Real.log p / β) ∂gaussPi κ₂ :=
        integral_mono ((softMaxBdd hβ).integrable_comp B)
          ((integrable_vmax_mulVec B).add (integrable_const _))
          fun x => softMax_le_vmax_add hβ _
    _ = ∫ x, vmax (B *ᵥ x) ∂gaussPi κ₂ + Real.log p / β := by
        rw [integral_add (integrable_vmax_mulVec B) (integrable_const _), integral_const]
        simp
    _ ≤ ∫ x, vmax (B *ᵥ x) ∂gaussPi κ₂ + ε := by linarith

/-! ### The maximum of i.i.d. standard normal variables -/

/-- The lower tail estimate `P(Z ≥ t) ≥ φ(t + 1)` for `Z ~ N(0,1)` and `t ≥ 0` (the library's
own crude bound: the density on `[t, t+1]` is at least `φ(t+1)`). -/
lemma gaussianPDFReal_le_measureReal_Ici {t : ℝ} (ht : 0 ≤ t) :
    gaussianPDFReal 0 1 (t + 1) ≤ (gaussianReal 0 1).real (Ici t) := by
  have hint : Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
  have hnn : ∀ x, 0 ≤ gaussianPDFReal 0 1 x := fun x => (gaussianPDFReal_pos 0 1 x one_ne_zero).le
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ => hnn x)]
  calc gaussianPDFReal 0 1 (t + 1)
        = volume.real (Icc t (t + 1)) • gaussianPDFReal 0 1 (t + 1) := by
          rw [volume_real_Icc_of_le (by linarith)]; simp
    _ ≤ ∫ x in Icc t (t + 1), gaussianPDFReal 0 1 x :=
        setIntegral_ge_of_const_le measurableSet_Icc (by simp) (fun x hx => by
          simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
          gcongr
          · exact ht.trans hx.1
          · exact hx.2) hint.integrableOn
    _ ≤ ∫ x in Ici t, gaussianPDFReal 0 1 x :=
        setIntegral_mono_set hint.integrableOn (ae_of_all _ fun x => hnn x)
          (ae_of_all _ fun _ hx => Icc_subset_Ici_self hx)

/-- **Lower bound for the expected maximum of i.i.d. standard normals.** For `Z₀, …, Zₙ`
i.i.d. `N(0,1)` and every real `t`, `E maxᵢ Zᵢ ≥ t (1 − P(Z₀ < t)ⁿ)`.

Proof: `max Z ≥ Z₀ + (t − Z₀) 1{maxᵢ≥₁ Zᵢ ≥ t}`, and `Z₀` is independent of the event; the
cross term vanishes by Gaussian integration by parts. The library's own route (the book,
p. 607, uses medians and Corollary A.2.9 instead; that route is
`SudakovSharp.stdGaussianQuantile_le_integral_vmax`). -/
theorem le_integral_vmax_gaussPi (n : ℕ) (t : ℝ) :
    t * (1 - (gaussianReal 0 1).real (Iio t) ^ n) ≤ ∫ z, vmax z ∂gaussPi (Fin (n + 1)) := by
  classical
  set γ := gaussPi (Fin (n + 1))
  set E : Set (Fin (n + 1) → ℝ) := {z | ∃ j : Fin n, t ≤ z j.succ} with hEdef
  have hE : MeasurableSet E := by
    simp only [hEdef, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_le measurable_const (measurable_pi_apply _)
  set G : (Fin (n + 1) → ℝ) → ℝ := E.indicator fun _ => 1
  have hGm : Measurable G := measurable_const.indicator hE
  have hGb : ∀ z, ‖G z‖ ≤ 1 := fun z => by
    simp only [G, Set.indicator]; split_ifs <;> simp
  have hGi : Integrable G γ := Integrable.of_bound hGm.aestronglyMeasurable 1 (ae_of_all _ hGb)
  have hz0 : Integrable (fun z : Fin (n + 1) → ℝ => z 0) γ := integrable_coord 0
  have hz0G : Integrable (fun z => z 0 * G z) γ :=
    hz0.mul_bdd hGm.aestronglyMeasurable (ae_of_all _ hGb)
  -- pointwise lower bound
  have hpt : ∀ z, z 0 + t * G z - z 0 * G z ≤ vmax z := by
    intro z
    by_cases hz : z ∈ E
    · obtain ⟨j, hj⟩ := hz
      have : G z = 1 := Set.indicator_of_mem (show z ∈ E from ⟨j, hj⟩) _
      rw [this]; linarith [le_vmax z j.succ]
    · have : G z = 0 := Set.indicator_of_notMem hz _
      rw [this]; simpa using le_vmax z 0
  -- the integrals
  have hI0 : ∫ z, z 0 ∂γ = 0 := by
    have := integral_comp_eval (μ := fun _ : Fin (n + 1) => gaussianReal 0 1) (i := 0)
      (f := fun a : ℝ => a) aestronglyMeasurable_id
    exact this.trans integral_id_gaussianReal
  have hIcross : ∫ z, z 0 * G z ∂γ = 0 := by
    rw [integral_coord_mul_eq_integral_partial 0 (G' := fun _ => 0) (fun x a => ?_) hGi hz0G
      (integrable_const _)]
    · simp
    · have : (fun s => G (Function.update x 0 s)) = fun _ => G x := by
        funext s
        simp [G, Set.indicator, hEdef, Fin.succ_ne_zero]
      rw [this]
      exact hasDerivAt_const a _
  have hIG : ∫ z, G z ∂γ = 1 - (gaussianReal 0 1).real (Iio t) ^ n := by
    have hG1 : G = E.indicator 1 := rfl
    rw [hG1, integral_indicator_one hE]
    have hcompl := probReal_compl_eq_one_sub (μ := γ) hE
    have hc : Eᶜ = Set.pi univ (Fin.cons univ fun _ : Fin n => Iio t) := by
      ext z
      simp [hEdef, Fin.forall_fin_succ]
    have hpi : γ.real Eᶜ = (gaussianReal 0 1).real (Iio t) ^ n := by
      rw [hc, measureReal_def, Measure.pi_pi, Fin.prod_univ_succ]
      simp [measureReal_def]
    linarith
  have hsum : Integrable (fun z => z 0 + t * G z) γ := hz0.add (hGi.const_mul t)
  have htG : Integrable (fun z => t * G z) γ := hGi.const_mul t
  have hall : Integrable (fun z => z 0 + t * G z - z 0 * G z) γ := hsum.sub hz0G
  have hvmax : Integrable (fun z => vmax z) γ :=
    Integrable.mono' (integrable_sum_mul_abs_coord fun _ => 1)
      continuous_vmax.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; simpa using abs_vmax_le z)
  calc t * (1 - (gaussianReal 0 1).real (Iio t) ^ n)
        = ∫ z, (z 0 + t * G z - z 0 * G z) ∂γ := by
          rw [integral_sub hsum hz0G, integral_add hz0 htG, integral_const_mul, hI0, hIcross,
            hIG]
          ring
    _ ≤ ∫ z, vmax z ∂γ := integral_mono hall hvmax hpt

/-- Explicit form: `E maxᵢ≤ₙ Zᵢ ≥ t (1 − exp(−n φ(t+1)))` for `t ≥ 0`, with `φ` the standard
normal density. -/
theorem le_integral_vmax_gaussPi_exp (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t * (1 - Real.exp (-(n * gaussianPDFReal 0 1 (t + 1))))
      ≤ ∫ z, vmax z ∂gaussPi (Fin (n + 1)) := by
  refine le_trans ?_ (le_integral_vmax_gaussPi n t)
  refine mul_le_mul_of_nonneg_left ?_ ht
  have hq : (gaussianReal 0 1).real (Iio t) ≤ 1 - gaussianPDFReal 0 1 (t + 1) := by
    have := gaussianPDFReal_le_measureReal_Ici ht
    rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
    linarith
  have h1 : (gaussianReal 0 1).real (Iio t) ^ n ≤ Real.exp (-gaussianPDFReal 0 1 (t + 1)) ^ n :=
    pow_le_pow_left₀ measureReal_nonneg (hq.trans (Real.one_sub_le_exp_neg _)) n
  rw [← Real.exp_natCast_mul] at h1
  have : (n : ℝ) * -gaussianPDFReal 0 1 (t + 1) = -(n * gaussianPDFReal 0 1 (t + 1)) := by ring
  rw [this] at h1
  linarith

end Maximum

/-! ### Sudakov's minoration -/

section Sudakov

open GaussianApprox

variable {n : ℕ}

lemma sum_sq_sub_smul_one {N : ℕ} (c : ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∑ k, ((c • (1 : Matrix (Fin N) (Fin N) ℝ)) i k - (c • (1 : Matrix (Fin N) (Fin N) ℝ)) j k) ^ 2
      = 2 * c ^ 2 := by
  have : ∀ k, ((c • (1 : Matrix (Fin N) (Fin N) ℝ)) i k
      - (c • (1 : Matrix (Fin N) (Fin N) ℝ)) j k) ^ 2
      = (if i = k then c ^ 2 else 0) + (if j = k then c ^ 2 else 0) := by
    intro k
    by_cases hik : i = k
    · subst hik; simp [Ne.symm hij]
    · by_cases hjk : j = k
      · subst hjk; simp [hik]
      · simp [hik, hjk]
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The identity matrix (i.i.d. standard normals) has unit row norms: `∑ₖ Iᵢₖ² ≤ 1²`. -/
lemma sum_one_apply_sq_le (N : ℕ) (i : Fin N) :
    ∑ k, (1 : Matrix (Fin N) (Fin N) ℝ) i k ^ 2 ≤ (1 : ℝ) ^ 2 := by
  simp [Matrix.one_apply]

/-- **Sudakov's minoration, reduction step** (vdV&W (2023), proof of Proposition A.2.6, p. 607).
If `X = Aξ` is a centered Gaussian vector indexed by `Fin (n+1)` with `E(Xᵢ − Xⱼ)² ≥ ε²` for
`i ≠ j`, then `E maxᵢ Xᵢ ≥ (ε/√2) E maxᵢ Zᵢ` for `Z₀, …, Zₙ` i.i.d. `N(0,1)`. -/
theorem sudakov_reduction {κ : Type*} [Fintype κ] (A : Matrix (Fin (n + 1)) κ ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hsep : ∀ i j, i ≠ j → ε ^ 2 ≤ ∑ k, (A i k - A j k) ^ 2) :
    ε / √2 * ∫ z, vmax z ∂gaussPi (Fin (n + 1)) ≤ ∫ x, vmax (A *ᵥ x) ∂gaussPi κ := by
  set c := ε / √2 with hcdef
  have hc : 0 ≤ c := by positivity
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := c • 1
  have hinc : ∀ i j, ∑ k, (B i k - B j k) ^ 2 ≤ ∑ k, (A i k - A j k) ^ 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [sub_self]; simp
    · rw [sum_sq_sub_smul_one c hij]
      have : 2 * c ^ 2 = ε ^ 2 := by
        rw [hcdef, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      rw [this]; exact hsep i j hij
  have key := integral_vmax_mulVec_le B A hinc
  have hB : ∀ z, vmax (B *ᵥ z) = c * vmax z := fun z => by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, vmax_smul hc]
  simp_rw [hB, integral_const_mul] at key
  exact key

/-- **Sudakov's minoration, explicit form.** Under the hypotheses of `sudakov_reduction`, for
every `t ≥ 0`, `E maxᵢ Xᵢ ≥ (ε/√2) · t · (1 − exp(−n φ(t+1)))`, `φ` the standard normal
density. (The library's own explicit constants.) -/
theorem sudakov_minoration_of_le {κ : Type*} [Fintype κ] (A : Matrix (Fin (n + 1)) κ ℝ)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hsep : ∀ i j, i ≠ j → ε ^ 2 ≤ ∑ k, (A i k - A j k) ^ 2) :
    ε / √2 * (t * (1 - Real.exp (-(n * gaussianPDFReal 0 1 (t + 1)))))
      ≤ ∫ x, vmax (A *ᵥ x) ∂gaussPi κ :=
  (mul_le_mul_of_nonneg_left (le_integral_vmax_gaussPi_exp n ht) (by positivity)).trans
    (sudakov_reduction A hε hsep)

/-- **Sudakov's minoration** (vdV&W (2023), Proposition A.2.6, p. 607, finite form). Let
`X = Aξ` be a centered Gaussian vector indexed by `N = n + 1` points that are `ε`-separated in
the standard-deviation semimetric, `E(Xᵢ − Xⱼ)² ≥ ε²` for `i ≠ j`. If `n ≥ e √(2π)`, then
`E maxᵢ Xᵢ ≥ ((1 − e⁻¹)/√2) · ε · √(log (n / (e √(2π))))`.

Deviation: the book states `ε √(log N) ≤ √(2π log 2) E sup X` for all `N`, through the median
bound of Corollary A.2.9 and the verification `Φ⁻¹(2^{-1/N}) ≥ (π log 2)^{-1/2} √(log N)`. Here
the constant `(1 − e⁻¹)/√2 ≈ 0.447` and the shift `log (e √(2π))` are the library's own,
obtained from the elementary tail bound `P(Z ≥ t) ≥ φ(t+1)`. This bound is weaker than the
book's for every `n`, and is empty for `n < e√(2π)` (`N ≤ 7` points). The book's constant
`√(2π log 2)` is `SudakovSharp.sudakov_minoration_sharp`. -/
theorem sudakov_minoration {κ : Type*} [Fintype κ] (A : Matrix (Fin (n + 1)) κ ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hsep : ∀ i j, i ≠ j → ε ^ 2 ≤ ∑ k, (A i k - A j k) ^ 2)
    (hn : Real.exp 1 * √(2 * π) ≤ n) :
    (1 - Real.exp (-1)) / √2 * ε * √(Real.log (n / (Real.exp 1 * √(2 * π))))
      ≤ ∫ x, vmax (A *ᵥ x) ∂gaussPi κ := by
  set c := Real.exp 1 * √(2 * π) with hcdef
  have hs : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have hc : 0 < c := by positivity
  have hnpos : (0 : ℝ) < n := hc.trans_le hn
  have hL : 0 ≤ Real.log (n / c) := Real.log_nonneg ((one_le_div hc).2 hn)
  set t := √(Real.log (n / c))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = Real.log (n / c) := Real.sq_sqrt hL
  have hφ : 1 ≤ n * gaussianPDFReal 0 1 (t + 1) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have h1 : Real.exp (-(t ^ 2 + 1)) ≤ Real.exp (-(t + 1) ^ 2 / 2) :=
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg (t - 1)])
    have h2 : Real.exp (-(t ^ 2 + 1)) = c / n * Real.exp (-1) := by
      rw [ht2, neg_add, Real.exp_add, Real.exp_neg (Real.log _),
        Real.exp_log (div_pos hnpos hc), inv_div]
    have h3 : (n : ℝ) * ((√(2 * π))⁻¹ * (c / n * Real.exp (-1))) = 1 := by
      rw [hcdef, Real.exp_neg]
      field_simp
    calc (1 : ℝ) = n * ((√(2 * π))⁻¹ * (c / n * Real.exp (-1))) := h3.symm
      _ ≤ n * ((√(2 * π))⁻¹ * Real.exp (-(t + 1) ^ 2 / 2)) := by
          rw [← h2]; gcongr
  have hexp : 1 - Real.exp (-1) ≤ 1 - Real.exp (-(n * gaussianPDFReal 0 1 (t + 1))) := by
    have := Real.exp_le_exp.2 (neg_le_neg hφ)
    linarith
  refine le_trans ?_ (sudakov_minoration_of_le A hε ht hsep)
  calc (1 - Real.exp (-1)) / √2 * ε * t = ε / √2 * (t * (1 - Real.exp (-1))) := by ring
    _ ≤ ε / √2 * (t * (1 - Real.exp (-(n * gaussianPDFReal 0 1 (t + 1))))) := by gcongr

end Sudakov

/-! ### Borell's inequality (stated here, proved in `GaussianConcentrationSharp`) -/

/-- The finite-dimensional form of **Borell's inequality** (vdV&W (2023), Proposition A.2.1,
second inequality, p. 603), stated as a hypothesis for later use: for a centered Gaussian vector
`X = Aξ` indexed by `Fin (n+1)` with maximal variance `σ² ≥ maxᵢ ∑ₖ Aᵢₖ²`,
`P(|maxᵢ Xᵢ − E maxᵢ Xᵢ| ≥ λ) ≤ 2 exp(−λ²/(2σ²))`. (The book states it for `‖X‖ = supₜ |Xₜ|`;
the form for `maxᵢ Xᵢ` follows from the same Lemma A.2.2, which rests on the Gaussian
isoperimetric inequality, Corollary A.2.12, or on the Ornstein–Uhlenbeck semigroup argument of
p. 604.) It is proved, with the book's constant, as
`GaussianConcentrationSharp.borellInequality` (Gaussian covariance identity and integration by
parts); the weaker form with `σ` replaced by `(π/2) σ` is
`GaussianConcentration.borellInequalityWith_pi_div_two` (Maurey–Pisier interpolation). -/
def BorellInequality : Prop :=
  ∀ (n m : ℕ) (A : Matrix (Fin (n + 1)) (Fin m) ℝ) (σ : ℝ), 0 < σ →
    (∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) → ∀ l : ℝ, 0 < l →
      (gaussPi (Fin m)).real {x | l ≤ |GaussianApprox.vmax (A *ᵥ x)
        - ∫ y, GaussianApprox.vmax (A *ᵥ y) ∂gaussPi (Fin m)|}
        ≤ 2 * Real.exp (-l ^ 2 / (2 * σ ^ 2))

/-! ### Non-vacuity checks -/

section Examples

open GaussianApprox

/-- The comparison applies: a degenerate vector (`X = 0`) against i.i.d. normals. -/
example : ∫ x, vmax ((0 : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ x) ∂gaussPi (Fin 1)
    ≤ ∫ x, vmax ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) ∂gaussPi (Fin 2) :=
  integral_vmax_mulVec_le _ _ fun i j => by simp; positivity

/-- The expected maximum of two i.i.d. standard normals is positive. -/
example : 0 < ∫ z, vmax z ∂gaussPi (Fin 2) := by
  refine lt_of_lt_of_le ?_ (le_integral_vmax_gaussPi_exp 1 zero_le_one)
  have : 0 < gaussianPDFReal 0 1 (1 + 1) := gaussianPDFReal_pos 0 1 _ one_ne_zero
  have : Real.exp (-((1 : ℕ) * gaussianPDFReal 0 1 (1 + 1))) < 1 :=
    Real.exp_lt_one_iff.2 (by simp; linarith)
  linarith

/-- The separation hypothesis of Sudakov's minoration is satisfiable: the identity matrix
(i.i.d. normals) is `1`-separated. -/
example : ∀ i j : Fin 3, i ≠ j →
    (1 : ℝ) ^ 2
      ≤ ∑ k, ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) j k) ^ 2 :=
  fun i j hij => by
    have := sum_sq_sub_smul_one (N := 3) 1 hij
    simp only [one_smul] at this
    rw [this]; norm_num

/-- A non-trivial Sudakov–Fernique comparison: `(1/2) Z` against `Z` on three i.i.d. normals. -/
example : ∫ x, vmax (((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x) ∂gaussPi (Fin 3)
    ≤ ∫ x, vmax ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) ∂gaussPi (Fin 3) := by
  refine integral_vmax_mulVec_le _ _ fun i j => ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [sum_sq_sub_smul_one _ hij]
    have := sum_sq_sub_smul_one (N := 3) 1 hij
    simp only [one_smul] at this
    rw [this]; norm_num

/-- The size condition of `sudakov_minoration` holds for `n = 7`. -/
example : Real.exp 1 * √(2 * π) ≤ (7 : ℕ) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hs : √(2 * π) ≤ 2.51 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have := Real.sqrt_nonneg (2 * π)
  push_cast
  nlinarith

end Examples

end GaussianComparison
end EmpiricalProcess
