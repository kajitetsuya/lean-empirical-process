/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianLipschitz
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Borell's inequality (Borell–Tsirelson–Ibragimov–Sudakov) for countable Gaussian processes

van der Vaart and Wellner (2023), Proposition A.2.1 (Borell's inequality, p. 603), second
inequality, for the supremum of a Gaussian process (Mathlib's `IsGaussianProcess`) on a
countable index set, with the Maurey–Pisier constant.

## Main results

* `map_toLp_eq_multivariateGaussian`: the law of a finite Gaussian vector `(Xᵢ)ᵢ` is
  `multivariateGaussian m C` with `C` the covariance matrix (which is positive semidefinite).
* `lintegral_exp_mul_iSup_sub_le_of_finite`: for a Gaussian process on a finite index set with
  `Var Xᵢ ≤ σ²`, `E exp(r (maxᵢ Xᵢ − E maxᵢ Xᵢ)) ≤ exp(π² r² σ² / 8)`.
* `lintegral_exp_mul_iSup_sub_le`: the same for `supₜ Xₜ` on a countable index set, when the
  sample paths are a.s. bounded above and the supremum is integrable (monotone limits along
  finite subsets and Fatou's lemma).
* `measure_le_iSup_sub_le`, `measure_iSup_sub_le_neg_le`, `measure_le_abs_iSup_sub_le`:
  `P(sup X − E sup X ≥ λ) ≤ exp(−2λ²/(π²σ²))`, the same for the lower tail, and
  `P(|sup X − E sup X| ≥ λ) ≤ 2 exp(−2λ²/(π²σ²))`; `hasSubgaussianMGF_iSup_sub`.
* `lintegral_exp_mul_iSup_abs_sub_le`, `measure_le_abs_iSup_abs_sub_le`: the same for
  `‖X‖ = supₜ |Xₜ|`.
* `integrable_iSup_of_ae_bddAbove`, `integrable_iSup_abs_of_ae_bddAbove`: an a.s. bounded
  (above) Gaussian process on a countable set has integrable `supₜ Xₜ` (resp. `‖X‖`).
* `measure_le_abs_iSup_abs_sub_le_of_ae_bddAbove`: **Proposition A.2.1, second inequality**,
  with the Maurey–Pisier constant: if `‖X‖ < ∞` a.s. and `Var Xₜ ≤ σ²`, then
  `P(|‖X‖ − E‖X‖| ≥ λ) ≤ 2 exp(−2λ²/(π²σ²))`; `measure_le_abs_iSup_sub_le_of_ae_bddAbove` is the
  form for `supₜ Xₜ`.
* `abs_median_sub_integral_iSup_le`: every median of `sup X` lies within
  `π σ √(log 2 / 2)` of `E sup X`.
* `integral_sq_iSup_sub_le`: `E (sup X − E sup X)² ≤ π² σ² / 4`.
* The `_of_ae_bddAbove` forms (`lintegral_exp_mul_iSup_sub_le_of_ae_bddAbove`,
  `measure_le_iSup_sub_le_of_ae_bddAbove`, `measure_iSup_sub_le_neg_le_of_ae_bddAbove`,
  `hasSubgaussianMGF_iSup_sub_of_ae_bddAbove`,
  `lintegral_exp_mul_iSup_abs_sub_le_of_ae_bddAbove`) need no integrability hypothesis; the
  median and second-moment results are stated in this form.

## Deviations from the book

* **Constant.** Every exponent `λ²/(2σ²)` of the book is replaced by `2λ²/(π²σ²)` (`σ` replaced
  by `(π/2) σ`), from the Maurey–Pisier form of Lemma A.2.2
  (`EmpiricalProcess.GaussianLipschitz.lintegral_exp_mul_sub_integral_le_of_lipschitzWith`).
  The forms with the book's sharp constant, and the third inequality of Proposition A.2.1, are
  in `EmpiricalProcess.Probability.BorellTISSharp`.
* **Hypotheses.** The book assumes a separable mean-zero process with finite median `M(‖X‖)`
  and deduces `σ²(X) < ∞` and `E‖X‖² < ∞`. Here the index set is countable; the book's proof
  uses separability to write `‖X‖` as an a.s. monotone limit of suprema over finite sets, which
  for countable `T` is done directly. The hypotheses are a.s. boundedness of the
  sample paths and a bound `σ² ≥ supₜ var Xₜ`; integrability of the supremum is then proved
  (`integrable_iSup_of_ae_bddAbove`), while finiteness of `σ²(X)` is not deduced. No centring is
  needed: the results hold for Gaussian processes with arbitrary means.
* **One-sided suprema.** Besides `‖X‖ = supₜ |Xₜ|`, the results are proved for `supₜ Xₜ`;
  the book's form is the special case of the process `(±Xₜ)` indexed by `T × Bool`.
* **Inequalities.** The tail events are `≥ λ` rather than the book's `> λ` (stronger).
* **Not in this file.** The first inequality of Proposition A.2.1 (about the median, which needs
  the Gaussian isoperimetric inequality) and the uniqueness of the median, both in
  `EmpiricalProcess.Probability.GaussianIsoperimetry` under the isoperimetric inequality as a
  hypothesis; the third inequality `P(‖X‖ > λ) ≤ 2 exp(−λ²/(8 E‖X‖²))` (proved in
  `EmpiricalProcess.Probability.BorellTISSharp`), where `E‖X‖²` is to be read as `E(‖X‖²)`:
  the proof uses `σ²(X) ≤ E‖X‖²`, which holds for `E(‖X‖²)` but not for `(E‖X‖)²` (a single
  `N(0, 1)` variable has `σ² = 1 > 2/π = (E|Z|)²`).
* **Not formalized.** The finiteness of `σ²(X)` and of `E‖X‖²` from a finite median; separable
  processes on uncountable index sets; Propositions A.2.3 and A.2.4.
-/

namespace EmpiricalProcess
namespace BorellTIS

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open GaussianConcentration GaussianLipschitz
open scoped ENNReal NNReal Topology MatrixOrder Matrix.Norms.L2Operator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Finite Gaussian vectors -/

section Finite

variable {ι : Type*} [Fintype ι]

/-- A Gaussian process on a finite index set gives a Gaussian vector in `EuclideanSpace ℝ ι`. -/
lemma hasGaussianLaw_toLp {X : ι → Ω → ℝ} (hX : IsGaussianProcess X P) :
    HasGaussianLaw (fun ω => toLp 2 (fun i => X i ω)) P := by
  classical
  let L : (↥(Finset.univ : Finset ι) → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨i, Finset.mem_univ i⟩
  convert (hX.hasGaussianLaw Finset.univ).map L using 1
  rfl

/-- **The law of a finite Gaussian vector.** If `(Xᵢ)_{i ∈ ι}` is a Gaussian process on a finite
index set, its covariance matrix `C = (cov(Xᵢ, Xⱼ))` is positive semidefinite and the law of
`(Xᵢ)ᵢ` on `EuclideanSpace ℝ ι` is `multivariateGaussian m C`, `m` the mean vector. -/
theorem map_toLp_eq_multivariateGaussian [DecidableEq ι] {X : ι → Ω → ℝ}
    (hX : IsGaussianProcess X P) :
    (Matrix.of fun i j => cov[X i, X j; P]).PosSemidef ∧
      P.map (fun ω => toLp 2 (fun i => X i ω)) =
        multivariateGaussian (P.map (fun ω => toLp 2 (fun i => X i ω)))[id]
          (Matrix.of fun i j => cov[X i, X j; P]) := by
  have := hX.isProbabilityMeasure
  set ν := P.map (fun ω => toLp 2 (fun i => X i ω))
  set C : Matrix ι ι ℝ := Matrix.of fun i j => cov[X i, X j; P]
  have : IsGaussian ν := (hasGaussianLaw_toLp hX).isGaussian_map
  have hm : ∀ i, MemLp (X i) 2 P := fun i => (hX.hasGaussianLaw_eval i).memLp_two
  have hcov : ∀ x y : EuclideanSpace ℝ ι,
      covarianceBilin ν x y = ∑ i, ∑ j, x i * y j * cov[X i, X j; P] :=
    covarianceBilin_apply_pi hm
  have hquad : ∀ x y : EuclideanSpace ℝ ι, x ⬝ᵥ C *ᵥ y = ∑ i, ∑ j, x i * y j * cov[X i, X j; P] :=
    fun x y => by
      simp only [dotProduct, mulVec, C, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hC : C.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j => by simp [C, covariance_comm]) fun x => ?_
    have h := covarianceBilin_self_nonneg (μ := ν) (toLp 2 x)
    rw [hcov] at h
    rw [star_trivial]
    have := hquad (toLp 2 x) (toLp 2 x)
    simpa using this.symm ▸ h
  refine ⟨hC, IsGaussian.ext (by simp) ?_⟩
  ext x y
  rw [hcov, covarianceBilin_multivariateGaussian hC, hquad]

/-- Cauchy–Schwarz for a row of a square matrix: `|(A v)ᵢ| ≤ |σ| ‖v‖` if `∑ₖ Aᵢₖ² ≤ σ²`. -/
lemma abs_mulVec_ofLp_le_abs (A : Matrix ι ι ℝ) {σ : ℝ} (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2)
    (v : EuclideanSpace ℝ ι) (i : ι) :
    |(A *ᵥ ofLp v) i| ≤ |σ| * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_abs, EuclideanSpace.real_norm_sq_eq]
  simp only [mulVec, dotProduct]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_right (hA i) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private lemma ciSup_le_ciSup_add [Nonempty ι] {a b : ι → ℝ} {c : ℝ} (h : ∀ i, a i ≤ b i + c) :
    ⨆ i, a i ≤ (⨆ i, b i) + c :=
  ciSup_le fun i => (h i).trans
    (add_le_add_left (le_ciSup (Set.finite_range b).bddAbove i) c)

/-- The maximum of an affine Gaussian vector `m + A x` is `|σ|`-Lipschitz in `x` if the rows of
`A` have Euclidean norms at most `|σ|`. -/
lemma lipschitzWith_iSup_add_toEuclideanCLM [Nonempty ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (m : EuclideanSpace ℝ ι) {σ : ℝ} (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) :
    LipschitzWith (Real.nnabs σ)
      (fun x : EuclideanSpace ℝ ι => ⨆ i, (m + toEuclideanCLM (𝕜 := ℝ) A x) i) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have key : ∀ u v : EuclideanSpace ℝ ι, ∀ i,
      (m + toEuclideanCLM (𝕜 := ℝ) A u) i ≤ (m + toEuclideanCLM (𝕜 := ℝ) A v) i
        + |σ| * dist u v := by
    intro u v i
    have h := abs_mulVec_ofLp_le_abs A hA (u - v) i
    rw [ofLp_sub, mulVec_sub, ← dist_eq_norm] at h
    simp only [PiLp.add_apply]
    have : (toEuclideanCLM (𝕜 := ℝ) A u) i - (toEuclideanCLM (𝕜 := ℝ) A v) i
        = (A *ᵥ ofLp u - A *ᵥ ofLp v) i := rfl
    linarith [le_abs_self ((A *ᵥ ofLp u - A *ᵥ ofLp v) i)]
  rw [Real.dist_eq, Real.coe_nnabs, abs_le]
  constructor
  · have := ciSup_le_ciSup_add (key y x)
    rw [dist_comm] at this
    linarith
  · have := ciSup_le_ciSup_add (key x y)
    linarith

/-- The law of the maximum of a finite Gaussian process with `Var Xᵢ ≤ σ²` is the image of the
standard Gaussian law under a `|σ|`-Lipschitz map. -/
theorem exists_lipschitzWith_map_iSup_eq [Nonempty ι] {X : ι → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ i, Var[X i; P] ≤ σ ^ 2) :
    ∃ h : EuclideanSpace ℝ ι → ℝ, LipschitzWith (Real.nnabs σ) h ∧
      P.map (fun ω => ⨆ i, X i ω) = (stdGaussian (EuclideanSpace ℝ ι)).map h := by
  classical
  obtain ⟨hC, hlaw⟩ := map_toLp_eq_multivariateGaussian hX
  set C : Matrix ι ι ℝ := Matrix.of fun i j => cov[X i, X j; P]
  set m := (P.map (fun ω => toLp 2 (fun i => X i ω)))[id]
  set A := CFC.sqrt C
  have hAA : A * A = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hAs : ∀ i k, A k i = A i k := by
    have h1 : star A = A := (CFC.sqrt_nonneg C).isSelfAdjoint
    intro i k
    have := congrFun (congrFun h1 i) k
    simpa [Matrix.star_apply] using this
  have hrow : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2 := by
    intro i
    have h1 : ∑ k, A i k ^ 2 = (A * A) i i := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [hAs i k, sq]
    rw [h1, hAA]
    simp only [C, Matrix.of_apply]
    rw [covariance_self (hX.aemeasurable i)]
    exact hσ i
  refine ⟨_, lipschitzWith_iSup_add_toEuclideanCLM A m hrow, ?_⟩
  have hY : AEMeasurable (fun ω => toLp 2 (fun i => X i ω)) P :=
    (hasGaussianLaw_toLp hX).aemeasurable
  have hg : Measurable fun v : EuclideanSpace ℝ ι => ⨆ i, v i :=
    Measurable.iSup fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have hφ : Measurable fun x : EuclideanSpace ℝ ι => m + toEuclideanCLM (𝕜 := ℝ) A x :=
    (continuous_const.add (toEuclideanCLM (𝕜 := ℝ) A).continuous).measurable
  calc P.map (fun ω => ⨆ i, X i ω)
      = (P.map (fun ω => toLp 2 (fun i => X i ω))).map (fun v => ⨆ i, v i) :=
        (AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hY).symm
    _ = ((stdGaussian (EuclideanSpace ℝ ι)).map
          (fun x => m + toEuclideanCLM (𝕜 := ℝ) A x)).map (fun v => ⨆ i, v i) := by
        rw [hlaw]; rfl
    _ = _ := by rw [Measure.map_map hg hφ]; rfl

/-- **Borell's inequality, moment generating function form, finite index set**
(vdV&W (2023), Proposition A.2.1, second inequality, p. 603, Maurey–Pisier constant): for a
Gaussian process `(Xᵢ)` on a finite nonempty index set with `Var Xᵢ ≤ σ²`,
`E exp(r (maxᵢ Xᵢ − E maxᵢ Xᵢ)) ≤ exp(π² r² σ² / 8)` for every real `r`. The process need not be
centered. -/
theorem lintegral_exp_mul_iSup_sub_le_of_finite [Nonempty ι] {X : ι → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ i, Var[X i; P] ≤ σ ^ 2) (r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (r * ((⨆ i, X i ω) - ∫ ω', ⨆ i, X i ω' ∂P))) ∂P
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * σ ^ 2 / 8)) := by
  obtain ⟨h, hh, hlaw⟩ := exists_lipschitzWith_map_iSup_eq hX hσ
  have hM : AEMeasurable (fun ω => ⨆ i, X i ω) P := AEMeasurable.iSup hX.aemeasurable
  have hint : ∫ ω, (⨆ i, X i ω) ∂P = ∫ x, h x ∂stdGaussian (EuclideanSpace ℝ ι) :=
    calc ∫ ω, (⨆ i, X i ω) ∂P = ∫ y, y ∂(P.map fun ω => ⨆ i, X i ω) :=
          (integral_map hM aestronglyMeasurable_id).symm
      _ = ∫ y, y ∂((stdGaussian (EuclideanSpace ℝ ι)).map h) := by rw [hlaw]
      _ = _ := integral_map hh.continuous.measurable.aemeasurable aestronglyMeasurable_id
  have hmeas : Measurable fun y : ℝ =>
      ENNReal.ofReal (Real.exp (r * (y - ∫ x, h x ∂stdGaussian (EuclideanSpace ℝ ι)))) := by
    fun_prop
  rw [hint, ← lintegral_map' hmeas.aemeasurable hM, hlaw,
    lintegral_map hmeas hh.continuous.measurable]
  have := lintegral_exp_mul_sub_integral_le_of_lipschitzWith hh r
  rwa [Real.coe_nnabs, sq_abs] at this

end Finite

/-! ### Tail bounds from the moment generating function bound -/

section Tails

variable {Y : Ω → ℝ} {σ : ℝ}

/-- Chernoff upper tail from `E exp(r Y) ≤ exp(π² r² σ² / 8)`:
`P(Y ≥ u) ≤ exp(−2u²/(π²σ²))`. -/
theorem measure_le_le_of_lintegral_exp_le_sigma (hY : AEMeasurable Y P)
    (h : ∀ r : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (r * Y ω)) ∂P
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * σ ^ 2 / 8))) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ Y ω} ≤ ENNReal.ofReal (Real.exp (-(2 * u ^ 2 / (π ^ 2 * σ ^ 2)))) := by
  have := measure_le_le_of_lintegral_exp_le hY (K := π ^ 2 * σ ^ 2 / 8) (by positivity)
    (fun r _ => by convert h r using 3; ring) hu
  convert this using 4
  ring

/-- Chernoff lower tail from `E exp(r Y) ≤ exp(π² r² σ² / 8)`:
`P(Y ≤ −u) ≤ exp(−2u²/(π²σ²))`. -/
theorem measure_le_neg_le_of_lintegral_exp_le_sigma (hY : AEMeasurable Y P)
    (h : ∀ r : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (r * Y ω)) ∂P
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * σ ^ 2 / 8))) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | Y ω ≤ -u} ≤ ENNReal.ofReal (Real.exp (-(2 * u ^ 2 / (π ^ 2 * σ ^ 2)))) := by
  have h' := measure_le_le_of_lintegral_exp_le_sigma (Y := fun ω => -Y ω) (σ := σ) hY.neg
    (fun r => by
      have := h (-r)
      simp only [neg_mul, mul_neg, neg_sq] at this ⊢
      exact this) hu
  refine le_of_eq_of_le (congrArg _ ?_) h'
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro hω <;> linarith

/-- Two-sided Chernoff bound from `E exp(r Y) ≤ exp(π² r² σ² / 8)`:
`P(|Y| ≥ u) ≤ 2 exp(−2u²/(π²σ²))`. -/
theorem measure_le_abs_le_of_lintegral_exp_le_sigma (hY : AEMeasurable Y P)
    (h : ∀ r : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (r * Y ω)) ∂P
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * σ ^ 2 / 8))) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ |Y ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(2 * u ^ 2 / (π ^ 2 * σ ^ 2)))) := by
  have := measure_le_abs_le_of_lintegral_exp_le hY (K := π ^ 2 * σ ^ 2 / 8) (by positivity)
    (fun r => by convert h r using 3; ring) hu
  convert this using 4
  ring

end Tails

/-! ### Countable index sets -/

section Countable

variable {T : Type*}

/-- **Borell's inequality, moment generating function form** (vdV&W (2023),
Proposition A.2.1, p. 603, Maurey–Pisier constant). Let `(Xₜ)_{t ∈ T}` be a Gaussian process
on a countable nonempty index set with `Var Xₜ ≤ σ²` for all `t`, whose sample paths are a.s.
bounded above and whose supremum `supₜ Xₜ` is integrable. Then for every real `r`,
`E exp(r (supₜ Xₜ − E supₜ Xₜ)) ≤ exp(π² r² σ² / 8)`.

The proof follows the book: the finite case (`lintegral_exp_mul_iSup_sub_le_of_finite`) along
an increasing sequence of finite subsets exhausting `T`, with monotone convergence for the means
and Fatou's lemma for the moment generating functions. The process need not be centered. -/
theorem lintegral_exp_mul_iSup_sub_le [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω))
    (hint : Integrable (fun ω => ⨆ t, X t ω) P) (r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (r * ((⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P))) ∂P
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * σ ^ 2 / 8)) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat T
  set I : ℕ → Finset T := fun n => (Finset.range (n + 1)).image e with hI
  have hmem : ∀ n, e n ∈ I n := fun n =>
    Finset.mem_image.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), rfl⟩
  have hmem0 : ∀ n, e 0 ∈ I n := fun n =>
    Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos n), rfl⟩
  have hIne : ∀ n, Nonempty (I n) := fun n => ⟨⟨e 0, hmem0 n⟩⟩
  have hImono : Monotone I := fun m n hmn =>
    Finset.image_subset_image (Finset.range_subset_range.2 (by omega))
  set M : Ω → ℝ := fun ω => ⨆ t, X t ω with hMdef
  set Mn : ℕ → Ω → ℝ := fun n ω => ⨆ t : I n, X t ω with hMndef
  have hmono : ∀ ω, Monotone fun n => Mn n ω := fun ω m n hmn => by
    have := hIne m
    exact ciSup_le fun t => le_ciSup_of_le (Set.finite_range _).bddAbove
      (⟨t, hImono hmn t.2⟩ : I n) le_rfl
  have hle : ∀ ω, BddAbove (range fun t => X t ω) → ∀ n, Mn n ω ≤ M ω := fun ω hb n => by
    have := hIne n
    exact ciSup_le fun t => le_ciSup hb t.1
  have hge : ∀ ω n, X (e 0) ω ≤ Mn n ω := fun ω n =>
    le_ciSup (Set.finite_range fun t : I n => X t ω).bddAbove (⟨e 0, hmem0 n⟩ : I n)
  have htend : ∀ ω, BddAbove (range fun t => X t ω) →
      Tendsto (fun n => Mn n ω) atTop (𝓝 (M ω)) := by
    intro ω hb
    have hb' : BddAbove (range fun n => Mn n ω) :=
      ⟨M ω, by rintro _ ⟨n, rfl⟩; exact hle ω hb n⟩
    convert tendsto_atTop_ciSup (hmono ω) hb' using 2
    refine le_antisymm (ciSup_le fun t => ?_) (ciSup_le fun n => hle ω hb n)
    obtain ⟨n, rfl⟩ := he t
    exact (le_ciSup (Set.finite_range fun t : I n => X t ω).bddAbove
      (⟨e n, hmem n⟩ : I n)).trans (le_ciSup hb' n)
  have hXm : ∀ t, AEMeasurable (X t) P := hX.aemeasurable
  have hMnm : ∀ n, AEMeasurable (Mn n) P := fun n => AEMeasurable.iSup fun t => hXm t.1
  have hX0 : Integrable (X (e 0)) P := (hX.hasGaussianLaw_eval _).integrable
  have hMni : ∀ n, Integrable (Mn n) P := fun n =>
    Integrable.mono' (hX0.abs.add hint.abs) (hMnm n).aestronglyMeasurable (by
      filter_upwards [hbdd] with ω hb
      have h1 := hge ω n
      have h2 := hle ω hb n
      rw [Real.norm_eq_abs]
      show |Mn n ω| ≤ |X (e 0) ω| + |M ω|
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (X (e 0) ω), abs_nonneg (M ω)]
      · linarith [le_abs_self (M ω), abs_nonneg (X (e 0) ω)])
  have hE : Tendsto (fun n => ∫ ω, Mn n ω ∂P) atTop (𝓝 (∫ ω, M ω ∂P)) :=
    integral_tendsto_of_tendsto_of_monotone hMni hint (ae_of_all _ hmono)
      (by filter_upwards [hbdd] with ω hb using htend ω hb)
  set f : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (Real.exp (r * (Mn n ω - ∫ ω', Mn n ω' ∂P))) with hf
  have hfm : ∀ n, AEMeasurable (f n) P := fun n =>
    ENNReal.measurable_ofReal.comp_aemeasurable (Real.measurable_exp.comp_aemeasurable
      (((hMnm n).sub aemeasurable_const).const_mul r))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (r * (M ω - ∫ ω', M ω' ∂P))))) := by
    filter_upwards [hbdd] with ω hb
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
      (((htend ω hb).sub hE).const_mul r))
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (r * (M ω - ∫ ω', M ω' ∂P))) ∂P
      = ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P :=
        lintegral_congr_ae (by filter_upwards [hlim] with ω h using h.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂P) atTop := lintegral_liminf_le' hfm
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun n => by
        have := hIne n
        exact lintegral_exp_mul_iSup_sub_le_of_finite (hX.comp_right (Subtype.val : I n → T))
          (fun t => hσ t.1) r)

/-- **Borell's inequality, upper tail** (vdV&W (2023), Proposition A.2.1, p. 603,
Maurey–Pisier constant): under the hypotheses of `lintegral_exp_mul_iSup_sub_le`, for `u ≥ 0`,
`P(supₜ Xₜ − E supₜ Xₜ ≥ u) ≤ exp(−2u²/(π²σ²))`. -/
theorem measure_le_iSup_sub_le [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω))
    (hint : Integrable (fun ω => ⨆ t, X t ω) P) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ (⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P}
      ≤ ENNReal.ofReal (Real.exp (-(2 * u ^ 2 / (π ^ 2 * σ ^ 2)))) :=
  measure_le_le_of_lintegral_exp_le_sigma (hint.aemeasurable.sub aemeasurable_const)
    (lintegral_exp_mul_iSup_sub_le hX hσ hbdd hint) hu

/-- **Borell's inequality, lower tail** (Maurey–Pisier constant): under the hypotheses of
`lintegral_exp_mul_iSup_sub_le`, `P(supₜ Xₜ − E supₜ Xₜ ≤ −u) ≤ exp(−2u²/(π²σ²))`. -/
theorem measure_iSup_sub_le_neg_le [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω))
    (hint : Integrable (fun ω => ⨆ t, X t ω) P) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | (⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P ≤ -u}
      ≤ ENNReal.ofReal (Real.exp (-(2 * u ^ 2 / (π ^ 2 * σ ^ 2)))) :=
  measure_le_neg_le_of_lintegral_exp_le_sigma (hint.aemeasurable.sub aemeasurable_const)
    (lintegral_exp_mul_iSup_sub_le hX hσ hbdd hint) hu

/-- **Borell's inequality, two-sided** (vdV&W (2023), Proposition A.2.1, second inequality,
p. 603, for `supₜ Xₜ`, Maurey–Pisier constant): under the hypotheses of
`lintegral_exp_mul_iSup_sub_le`, `P(|supₜ Xₜ − E supₜ Xₜ| ≥ u) ≤ 2 exp(−2u²/(π²σ²))`. -/
theorem measure_le_abs_iSup_sub_le [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω))
    (hint : Integrable (fun ω => ⨆ t, X t ω) P) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ |(⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * u ^ 2 / (π ^ 2 * σ ^ 2)))) :=
  measure_le_abs_le_of_lintegral_exp_le_sigma (hint.aemeasurable.sub aemeasurable_const)
    (lintegral_exp_mul_iSup_sub_le hX hσ hbdd hint) hu

/-- Borell's inequality in Mathlib's form: `supₜ Xₜ − E supₜ Xₜ` has a sub-Gaussian moment
generating function with parameter `π² σ² / 4`. In particular it has finite moments of all
orders (`ProbabilityTheory.HasSubgaussianMGF.memLp`). -/
theorem hasSubgaussianMGF_iSup_sub [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω))
    (hint : Integrable (fun ω => ⨆ t, X t ω) P) :
    HasSubgaussianMGF (fun ω => (⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P)
      ⟨π ^ 2 * σ ^ 2 / 4, by positivity⟩ P :=
  hasSubgaussianMGF_of_lintegral_exp_le (hint.aemeasurable.sub aemeasurable_const) _ fun r => by
    have h := lintegral_exp_mul_iSup_sub_le hX hσ hbdd hint r
    convert h using 3
    show π ^ 2 * σ ^ 2 / 4 * r ^ 2 / 2 = π ^ 2 * r ^ 2 * σ ^ 2 / 8
    ring

end Countable

/-! ### The supremum norm `‖X‖ = supₜ |Xₜ|` -/

section Norm

variable {T : Type*}

/-- For a path with `t ↦ |Xₜ|` bounded above, the process `(±Xₜ)` indexed by `T × Bool` is bounded
above and its supremum is `supₜ |Xₜ|`. -/
lemma bddAbove_and_iSup_signed_eq [Nonempty T] {x : T → ℝ} (hb : BddAbove (range fun t => |x t|)) :
    BddAbove (range fun p : T × Bool => (if p.2 then 1 else -1 : ℝ) * x p.1) ∧
      (⨆ p : T × Bool, (if p.2 then 1 else -1 : ℝ) * x p.1) = ⨆ t, |x t| := by
  have hle : ∀ p : T × Bool, (if p.2 then 1 else -1 : ℝ) * x p.1 ≤ |x p.1| := by
    rintro ⟨t, b⟩
    cases b
    · simpa using neg_le_abs (x t)
    · simpa using le_abs_self (x t)
  have hb' : BddAbove (range fun p : T × Bool => (if p.2 then 1 else -1 : ℝ) * x p.1) := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, by rintro _ ⟨p, rfl⟩; exact (hle p).trans (hB ⟨p.1, rfl⟩)⟩
  refine ⟨hb', le_antisymm (ciSup_le fun p => (hle p).trans (le_ciSup hb p.1))
    (ciSup_le fun t => ?_)⟩
  rcases le_total 0 (x t) with h | h
  · exact le_ciSup_of_le hb' (t, true) (by simp [abs_of_nonneg h])
  · exact le_ciSup_of_le hb' (t, false) (by simp [abs_of_nonpos h])

/-- **Borell's inequality for `‖X‖ = supₜ |Xₜ|`, moment generating function form**
(vdV&W (2023), Proposition A.2.1, p. 603, Maurey–Pisier constant): for a Gaussian process on a
countable nonempty index set with `Var Xₜ ≤ σ²`, a.s. bounded `t ↦ |Xₜ|` and integrable `‖X‖`,
`E exp(r (‖X‖ − E‖X‖)) ≤ exp(π² r² σ² / 8)` for every real `r`. Proof: the supremum of the
Gaussian process `(±Xₜ)` on `T × Bool` (`lintegral_exp_mul_iSup_sub_le`). -/
theorem lintegral_exp_mul_iSup_abs_sub_le [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|))
    (hint : Integrable (fun ω => ⨆ t, |X t ω|) P) (r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (r * ((⨆ t, |X t ω|) - ∫ ω', ⨆ t, |X t ω'| ∂P))) ∂P
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * σ ^ 2 / 8)) := by
  set Z : T × Bool → Ω → ℝ := fun p ω => (if p.2 then 1 else -1 : ℝ) * X p.1 ω with hZdef
  have hZ : IsGaussianProcess Z P :=
    (hX.comp_right Prod.fst).smul (fun p : T × Bool => if p.2 then (1 : ℝ) else -1)
  have hZσ : ∀ p, Var[Z p; P] ≤ σ ^ 2 := by
    rintro ⟨t, b⟩
    have h := variance_const_mul (if b then (1 : ℝ) else -1) (X t) P
    cases b <;> simp only [hZdef, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      rw [h] <;> simpa using hσ t
  have hpt := hbdd.mono fun ω hb => bddAbove_and_iSup_signed_eq hb
  have heq : ∀ᵐ ω ∂P, (⨆ p, Z p ω) = ⨆ t, |X t ω| := hpt.mono fun ω h => h.2
  have hZint : Integrable (fun ω => ⨆ p, Z p ω) P := hint.congr (heq.mono fun ω h => h.symm)
  have h := lintegral_exp_mul_iSup_sub_le hZ hZσ (hpt.mono fun ω h => h.1) hZint r
  rw [integral_congr_ae heq] at h
  refine le_of_eq_of_le (lintegral_congr_ae ?_) h
  filter_upwards [heq] with ω hω
  rw [hω]

/-- **Proposition A.2.1, second inequality** (vdV&W (2023), p. 603), for `‖X‖ = supₜ |Xₜ|` on a
countable index set, with the Maurey–Pisier constant: under the hypotheses of
`lintegral_exp_mul_iSup_abs_sub_le`, for `u ≥ 0`,
`P(|‖X‖ − E‖X‖| ≥ u) ≤ 2 exp(−2u²/(π²σ²))`. The book has `2 exp(−u²/(2σ²))` (for `> u`). -/
theorem measure_le_abs_iSup_abs_sub_le [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|))
    (hint : Integrable (fun ω => ⨆ t, |X t ω|) P) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ |(⨆ t, |X t ω|) - ∫ ω', ⨆ t, |X t ω'| ∂P|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * u ^ 2 / (π ^ 2 * σ ^ 2)))) :=
  measure_le_abs_le_of_lintegral_exp_le_sigma (hint.aemeasurable.sub aemeasurable_const)
    (lintegral_exp_mul_iSup_abs_sub_le hX hσ hbdd hint) hu

end Norm

/-! ### Medians and second moments -/

section Consequences

variable {Y : Ω → ℝ}

private lemma ofReal_half : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- If `exp(−2u²/(π²s²))` bounds both tails of `Y` and `s > 0`, then `P(Y ≥ u) < 1/2` (and the
same for the lower tail) as soon as `u > π s √(log 2 / 2)`. -/
lemma ofReal_exp_lt_half {s u : ℝ} (hs : 0 < s)
    (hu : π * s * √(Real.log 2 / 2) < u) :
    ENNReal.ofReal (Real.exp (-(2 * u ^ 2 / (π ^ 2 * s ^ 2)))) < 2⁻¹ := by
  rw [← ofReal_half, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  have hk0 : 0 ≤ π * s * √(Real.log 2 / 2) := by positivity
  have hk2 : (π * s * √(Real.log 2 / 2)) ^ 2 = π ^ 2 * s ^ 2 * (Real.log 2 / 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hsq : π ^ 2 * s ^ 2 * (Real.log 2 / 2) < u ^ 2 := by
    rw [← hk2]; exact pow_lt_pow_left₀ hu hk0 two_ne_zero
  have hpos : 0 < π ^ 2 * s ^ 2 := by positivity
  have hlog : Real.log 2 < 2 * u ^ 2 / (π ^ 2 * s ^ 2) := by
    rw [lt_div_iff₀ hpos]; nlinarith
  calc Real.exp (-(2 * u ^ 2 / (π ^ 2 * s ^ 2))) < Real.exp (-Real.log 2) :=
        Real.exp_lt_exp.2 (neg_lt_neg hlog)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]

/-- **A median is within `π s √(log 2 / 2)` of the mean** for a variable `Y` whose centered
version satisfies the two tail bounds of Borell's inequality with parameter `s > 0`. -/
theorem abs_sub_integral_le_of_tails {s : ℝ} (hs : 0 < s)
    (hup : ∀ u : ℝ, 0 ≤ u →
      P {ω | u ≤ Y ω - ∫ ω', Y ω' ∂P} ≤ ENNReal.ofReal (Real.exp (-(2 * u ^ 2 / (π ^ 2 * s ^ 2)))))
    (hlo : ∀ u : ℝ, 0 ≤ u →
      P {ω | Y ω - ∫ ω', Y ω' ∂P ≤ -u}
        ≤ ENNReal.ofReal (Real.exp (-(2 * u ^ 2 / (π ^ 2 * s ^ 2)))))
    {m : ℝ} (hm1 : 2⁻¹ ≤ P {ω | m ≤ Y ω}) (hm2 : 2⁻¹ ≤ P {ω | Y ω ≤ m}) :
    |m - ∫ ω, Y ω ∂P| ≤ π * s * √(Real.log 2 / 2) := by
  set EY := ∫ ω, Y ω ∂P
  by_contra hcon
  rw [not_le, lt_abs] at hcon
  rcases hcon with h | h
  · have h0 : 0 ≤ m - EY := le_trans (by positivity) h.le
    have hsub : {ω | m ≤ Y ω} ⊆ {ω | m - EY ≤ Y ω - EY} := fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    exact absurd ((hm1.trans (measure_mono hsub)).trans (hup _ h0))
      (not_le.2 (ofReal_exp_lt_half hs h))
  · have h0 : 0 ≤ -(m - EY) := le_trans (by positivity) h.le
    have hsub : {ω | Y ω ≤ m} ⊆ {ω | Y ω - EY ≤ -(-(m - EY))} := fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    exact absurd ((hm2.trans (measure_mono hsub)).trans (hlo _ h0))
      (not_le.2 (ofReal_exp_lt_half hs h))

/-- `x² ≤ eˣ + e⁻ˣ − 2` for all real `x`. -/
lemma sq_le_exp_add_exp_neg_sub_two (x : ℝ) : x ^ 2 ≤ Real.exp x + Real.exp (-x) - 2 := by
  have hc : Real.exp x + Real.exp (-x) = 2 * Real.cosh (2 * (x / 2)) := by
    rw [mul_div_cancel₀ x two_ne_zero, Real.cosh_eq]; ring
  have hs : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
    refine sq_le_sq.2 ?_
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  rw [hc, Real.cosh_two_mul, Real.cosh_sq]
  nlinarith

/-- **Second moment from a sub-Gaussian moment generating function**: if
`E exp(r Y) ≤ exp(π² r² s² / 8)` for all real `r`, then `Y²` is integrable and
`E Y² ≤ π² s² / 4` (the variance proxy of the moment generating function bound).

Proof: `t² Y² ≤ e^{tY} + e^{−tY} − 2` gives `t² E Y² ≤ 2 (e^{a t²} − 1) ≤ 2 a t² e^{a t²}`
with `a = π² s² / 8`, for every `t > 0`; let `t → 0`. -/
theorem integral_sq_le_of_lintegral_exp_le [IsProbabilityMeasure P] {s : ℝ}
    (hY : AEMeasurable Y P)
    (h : ∀ r : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (r * Y ω)) ∂P
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * s ^ 2 / 8))) :
    Integrable (fun ω => Y ω ^ 2) P ∧ ∫ ω, Y ω ^ 2 ∂P ≤ π ^ 2 * s ^ 2 / 4 := by
  have hi : ∀ r : ℝ, Integrable (fun ω => Real.exp (r * Y ω)) P := fun r => by
    refine ⟨(Real.measurable_exp.comp_aemeasurable (hY.const_mul r)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact (h r).trans_lt ENNReal.ofReal_lt_top
  have hle : ∀ r : ℝ, ∫ ω, Real.exp (r * Y ω) ∂P ≤ Real.exp (π ^ 2 * r ^ 2 * s ^ 2 / 8) :=
    fun r => by
      rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
        ofReal_integral_eq_lintegral_ofReal (hi r) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      exact h r
  have hsum : ∀ t : ℝ,
      Integrable (fun ω => (Real.exp (t * Y ω) + Real.exp (-t * Y ω) - 2) / t ^ 2) P :=
    fun t => (((hi t).add (hi (-t))).sub (integrable_const 2)).div_const _
  have hpt : ∀ t : ℝ, 0 < t →
      ∀ ω, Y ω ^ 2 ≤ (Real.exp (t * Y ω) + Real.exp (-t * Y ω) - 2) / t ^ 2 := by
    intro t ht ω
    rw [le_div_iff₀ (by positivity), neg_mul]
    have := sq_le_exp_add_exp_neg_sub_two (t * Y ω)
    rw [mul_pow] at this
    linarith
  have hYi : Integrable (fun ω => Y ω ^ 2) P :=
    Integrable.mono' (hsum 1) (hY.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt 1 one_pos ω)
  refine ⟨hYi, ?_⟩
  set a : ℝ := π ^ 2 * s ^ 2 / 8
  have ha : 0 ≤ a := by positivity
  have key : ∀ t : ℝ, 0 < t → ∫ ω, Y ω ^ 2 ∂P ≤ 2 * a * Real.exp (a * t ^ 2) := by
    intro t ht
    refine (integral_mono hYi (hsum t) (hpt t ht)).trans ?_
    have hadd : Integrable (fun ω => Real.exp (t * Y ω) + Real.exp (-t * Y ω)) P :=
      (hi t).add (hi (-t))
    rw [integral_div, integral_sub hadd (integrable_const 2),
      integral_add (hi t) (hi (-t)), integral_const, probReal_univ, one_smul,
      div_le_iff₀ (pow_pos ht 2)]
    have h1 := hle t
    have h2 := hle (-t)
    rw [neg_sq] at h2
    have e1 : π ^ 2 * t ^ 2 * s ^ 2 / 8 = a * t ^ 2 := by ring
    rw [e1] at h1 h2
    -- `e^y − 1 ≤ y e^y` for `y = a t²`
    have hy : Real.exp (a * t ^ 2) - 1 ≤ a * t ^ 2 * Real.exp (a * t ^ 2) := by
      have h3 := Real.add_one_le_exp (-(a * t ^ 2))
      have h4 : Real.exp (-(a * t ^ 2)) * Real.exp (a * t ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (a * t ^ 2)]
    nlinarith
  have hc : Continuous fun t : ℝ => 2 * a * Real.exp (a * t ^ 2) := by fun_prop
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have e2 : 2 * a * Real.exp (a * 0 ^ 2) = π ^ 2 * s ^ 2 / 4 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, a]
    ring
  rw [e2] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => key t ht)

end Consequences

/-! ### Integrability of the supremum -/

section Integrability

variable {T : Type*}

private lemma abs_ciSup_le_sum {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    |⨆ i, x i| ≤ ∑ i, |x i| := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hs : ∀ i, |x i| ≤ ∑ j, |x j| := fun i =>
    Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  rw [abs_le]
  constructor
  · have := le_ciSup (Set.finite_range x).bddAbove i₀
    linarith [neg_abs_le (x i₀), hs i₀]
  · exact ciSup_le fun i => (le_abs_self _).trans (hs i)

/-- **The supremum of an a.s. bounded Gaussian process is integrable** (vdV&W (2023),
Proposition A.2.1, p. 603, first assertion, in the weaker form `E sup X < ∞`). For a
Gaussian process on a countable nonempty index set with `Var Xₜ ≤ σ²` whose sample paths are
a.s. bounded above, `supₜ Xₜ` is integrable.

Proof: by the finite-dimensional Borell inequality, `P(maxₜ∈Iₙ Xₜ ≤ E maxₜ∈Iₙ Xₜ − u₀) < 1/2`
for a fixed `u₀` and all finite `Iₙ`; since `supₜ Xₜ` is a.s. finite, this bounds
`E maxₜ∈Iₙ Xₜ` uniformly in `n`, and monotone convergence gives `E supₜ Xₜ < ∞`. The book
deduces this from a finite median of `‖X‖`; here a.s. boundedness of `t ↦ Xₜ` from above is
assumed instead. -/
theorem integrable_iSup_of_ae_bddAbove [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) :
    Integrable (fun ω => ⨆ t, X t ω) P := by
  classical
  have := hX.isProbabilityMeasure
  obtain ⟨e, he⟩ := exists_surjective_nat T
  set I : ℕ → Finset T := fun n => (Finset.range (n + 1)).image e with hI
  have hmem : ∀ n, e n ∈ I n := fun n =>
    Finset.mem_image.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), rfl⟩
  have hmem0 : ∀ n, e 0 ∈ I n := fun n =>
    Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos n), rfl⟩
  have hIne : ∀ n, Nonempty (I n) := fun n => ⟨⟨e 0, hmem0 n⟩⟩
  have hImono : Monotone I := fun m n hmn =>
    Finset.image_subset_image (Finset.range_subset_range.2 (by omega))
  set M : Ω → ℝ := fun ω => ⨆ t, X t ω with hMdef
  set Mn : ℕ → Ω → ℝ := fun n ω => ⨆ t : I n, X t ω with hMndef
  have hmono : ∀ ω, Monotone fun n => Mn n ω := fun ω m n hmn => by
    have := hIne m
    exact ciSup_le fun t => le_ciSup_of_le (Set.finite_range _).bddAbove
      (⟨t, hImono hmn t.2⟩ : I n) le_rfl
  have hle : ∀ ω, BddAbove (range fun t => X t ω) → ∀ n, Mn n ω ≤ M ω := fun ω hb n => by
    have := hIne n
    exact ciSup_le fun t => le_ciSup hb t.1
  have hge : ∀ ω n, X (e 0) ω ≤ Mn n ω := fun ω n =>
    le_ciSup (Set.finite_range fun t : I n => X t ω).bddAbove (⟨e 0, hmem0 n⟩ : I n)
  have htend : ∀ ω, BddAbove (range fun t => X t ω) →
      Tendsto (fun n => Mn n ω) atTop (𝓝 (M ω)) := by
    intro ω hb
    have hb' : BddAbove (range fun n => Mn n ω) :=
      ⟨M ω, by rintro _ ⟨n, rfl⟩; exact hle ω hb n⟩
    convert tendsto_atTop_ciSup (hmono ω) hb' using 2
    refine le_antisymm (ciSup_le fun t => ?_) (ciSup_le fun n => hle ω hb n)
    obtain ⟨n, rfl⟩ := he t
    exact (le_ciSup (Set.finite_range fun t : I n => X t ω).bddAbove
      (⟨e n, hmem n⟩ : I n)).trans (le_ciSup hb' n)
  have hXm : ∀ t, AEMeasurable (X t) P := hX.aemeasurable
  have hMm : AEMeasurable M P := AEMeasurable.iSup hXm
  have hMnm : ∀ n, AEMeasurable (Mn n) P := fun n => AEMeasurable.iSup fun t => hXm t.1
  have hX0 : Integrable (X (e 0)) P := (hX.hasGaussianLaw_eval _).integrable
  have hMni : ∀ n, Integrable (Mn n) P := fun n => by
    have := hIne n
    refine Integrable.mono' (integrable_finsetSum (Finset.univ : Finset (I n)) fun t _ =>
      (hX.hasGaussianLaw_eval (t : T)).integrable.abs) (hMnm n).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    simpa using abs_ciSup_le_sum fun t : I n => X t ω
  -- a level `K` with `P(sup X ≤ K) > 1/2`
  obtain ⟨K, hK⟩ : ∃ K : ℝ, 2⁻¹ < P {ω | M ω ≤ K} := by
    have h := tendsto_measure_Iic_atTop (P.map M)
    rw [Measure.map_apply_of_aemeasurable hMm MeasurableSet.univ, preimage_univ,
      measure_univ] at h
    obtain ⟨K, hK⟩ := (h.eventually (lt_mem_nhds (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))).exists
    refine ⟨K, ?_⟩
    rwa [Measure.map_apply_of_aemeasurable hMm measurableSet_Iic] at hK
  -- a uniform bound on the means of the finite maxima
  set s : ℝ := |σ| + 1
  have hs : 0 < s := by positivity
  have hσ' : ∀ t, Var[X t; P] ≤ s ^ 2 := fun t => (hσ t).trans (by
    rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg σ) (by linarith) 2)
  set u₀ : ℝ := π * s * √(Real.log 2 / 2) + 1
  have hu₀ : 0 ≤ u₀ := by positivity
  have hEn : ∀ n, ∫ ω, Mn n ω ∂P ≤ K + u₀ := by
    intro n
    have := hIne n
    by_contra hcon
    rw [not_le] at hcon
    have htail := measure_le_neg_le_of_lintegral_exp_le_sigma
      ((hMnm n).sub aemeasurable_const)
      (lintegral_exp_mul_iSup_sub_le_of_finite (hX.comp_right (Subtype.val : I n → T))
        (fun t => hσ' t.1)) hu₀
    have hlt := ofReal_exp_lt_half hs (show π * s * √(Real.log 2 / 2) < u₀ by linarith)
    have hsub : {ω | M ω ≤ K} ≤ᵐ[P]
        {ω | (⨆ t : I n, X t ω) - ∫ ω', ⨆ t : I n, X t ω' ∂P ≤ -u₀} := by
      filter_upwards [hbdd] with ω hb hω
      have h1 := hle ω hb n
      have h2 : M ω ≤ K := hω
      show Mn n ω - ∫ ω', Mn n ω' ∂P ≤ -u₀
      linarith
    exact absurd ((hK.trans_le (measure_mono_ae hsub)).trans_le htail) (not_lt.2 hlt.le)
  -- monotone convergence for `sup X − X_{e 0} ≥ 0`
  have hlint : ∫⁻ ω, ENNReal.ofReal (M ω - X (e 0) ω) ∂P
      ≤ ENNReal.ofReal (K + u₀ - ∫ ω, X (e 0) ω ∂P) := by
    have hconv := lintegral_tendsto_of_tendsto_of_monotone
      (f := fun n ω => ENNReal.ofReal (Mn n ω - X (e 0) ω))
      (F := fun ω => ENNReal.ofReal (M ω - X (e 0) ω))
      (fun n => ((hMnm n).sub (hXm _)).ennreal_ofReal)
      (ae_of_all _ fun ω m n hmn => ENNReal.ofReal_le_ofReal (by linarith [hmono ω hmn]))
      (by
        filter_upwards [hbdd] with ω hb
        exact (ENNReal.continuous_ofReal.tendsto _).comp ((htend ω hb).sub tendsto_const_nhds))
    refine le_of_tendsto' hconv fun n => ?_
    have hdi : Integrable (fun ω => Mn n ω - X (e 0) ω) P := (hMni n).sub hX0
    rw [← ofReal_integral_eq_lintegral_ofReal hdi
      (ae_of_all _ fun ω => by have := hge ω n; simp only [Pi.zero_apply]; linarith),
      integral_sub (hMni n) hX0]
    exact ENNReal.ofReal_le_ofReal (by linarith [hEn n])
  have hdiff : Integrable (fun ω => M ω - X (e 0) ω) P := by
    refine ⟨(hMm.sub (hXm _)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (by
      filter_upwards [hbdd] with ω hb
      have h1 := hge ω 0
      have h2 := hle ω hb 0
      simp only [Pi.zero_apply]; linarith)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  exact (hdiff.add hX0).congr (ae_of_all _ fun ω => by simp)

end Integrability

/-! ### Borell's inequality under a.s. boundedness only -/

section Bounded

variable {T : Type*}

/-- `‖X‖ = supₜ |Xₜ|` is integrable when it is a.s. finite (vdV&W (2023), Proposition A.2.1,
p. 603, first assertion, in the form `E‖X‖ < ∞`), for a Gaussian process on a countable nonempty
index set with `Var Xₜ ≤ σ²`. -/
theorem integrable_iSup_abs_of_ae_bddAbove [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|)) :
    Integrable (fun ω => ⨆ t, |X t ω|) P := by
  set Z : T × Bool → Ω → ℝ := fun p ω => (if p.2 then 1 else -1 : ℝ) * X p.1 ω with hZdef
  have hZ : IsGaussianProcess Z P :=
    (hX.comp_right Prod.fst).smul (fun p : T × Bool => if p.2 then (1 : ℝ) else -1)
  have hZσ : ∀ p, Var[Z p; P] ≤ σ ^ 2 := by
    rintro ⟨t, b⟩
    have h := variance_const_mul (if b then (1 : ℝ) else -1) (X t) P
    cases b <;> simp only [hZdef, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      rw [h] <;> simpa using hσ t
  have hpt := hbdd.mono fun ω hb => bddAbove_and_iSup_signed_eq hb
  exact (integrable_iSup_of_ae_bddAbove hZ hZσ (hpt.mono fun ω h => h.1)).congr
    (hpt.mono fun ω h => h.2)

/-- **Borell's inequality** (vdV&W (2023), Proposition A.2.1, second inequality, p. 603), for a
Gaussian process on a countable nonempty index set whose sample paths are a.s. bounded, with
the Maurey–Pisier constant: if `Var Xₜ ≤ σ²` for all `t`, then `E‖X‖ < ∞`
(`integrable_iSup_abs_of_ae_bddAbove`) and for `u ≥ 0`,
`P(|‖X‖ − E‖X‖| ≥ u) ≤ 2 exp(−2u²/(π²σ²))`, `‖X‖ = supₜ |Xₜ|`. The book has
`2 exp(−u²/(2σ²))`, assumes a finite median and a centered process, and allows separable
processes on uncountable index sets. -/
theorem measure_le_abs_iSup_abs_sub_le_of_ae_bddAbove [Countable T] [Nonempty T]
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|)) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ |(⨆ t, |X t ω|) - ∫ ω', ⨆ t, |X t ω'| ∂P|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * u ^ 2 / (π ^ 2 * σ ^ 2)))) :=
  measure_le_abs_iSup_abs_sub_le hX hσ hbdd (integrable_iSup_abs_of_ae_bddAbove hX hσ hbdd) hu

/-- **Borell's inequality for `supₜ Xₜ` under a.s. boundedness** (Maurey–Pisier constant): for
a Gaussian process on a countable nonempty index set with `Var Xₜ ≤ σ²` whose sample paths are
a.s. bounded above, `P(|supₜ Xₜ − E supₜ Xₜ| ≥ u) ≤ 2 exp(−2u²/(π²σ²))` for `u ≥ 0`. -/
theorem measure_le_abs_iSup_sub_le_of_ae_bddAbove [Countable T] [Nonempty T]
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ |(⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * u ^ 2 / (π ^ 2 * σ ^ 2)))) :=
  measure_le_abs_iSup_sub_le hX hσ hbdd (integrable_iSup_of_ae_bddAbove hX hσ hbdd) hu

/-- **Borell's inequality, moment generating function form, under a.s. boundedness**: for a
Gaussian process on a countable nonempty index set with `Var Xₜ ≤ σ²` whose sample paths are
a.s. bounded above, `E exp(r (supₜ Xₜ − E supₜ Xₜ)) ≤ exp(π² r² σ² / 8)` for every real `r`
(`lintegral_exp_mul_iSup_sub_le` with `integrable_iSup_of_ae_bddAbove`). -/
theorem lintegral_exp_mul_iSup_sub_le_of_ae_bddAbove [Countable T] [Nonempty T]
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) (r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (r * ((⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P))) ∂P
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * σ ^ 2 / 8)) :=
  lintegral_exp_mul_iSup_sub_le hX hσ hbdd (integrable_iSup_of_ae_bddAbove hX hσ hbdd) r

/-- **Upper tail of `supₜ Xₜ` under a.s. boundedness** (Maurey–Pisier constant):
`P(supₜ Xₜ − E supₜ Xₜ ≥ u) ≤ exp(−2u²/(π²σ²))` for `u ≥ 0`. -/
theorem measure_le_iSup_sub_le_of_ae_bddAbove [Countable T] [Nonempty T]
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ (⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P}
      ≤ ENNReal.ofReal (Real.exp (-(2 * u ^ 2 / (π ^ 2 * σ ^ 2)))) :=
  measure_le_iSup_sub_le hX hσ hbdd (integrable_iSup_of_ae_bddAbove hX hσ hbdd) hu

/-- **Lower tail of `supₜ Xₜ` under a.s. boundedness** (Maurey–Pisier constant):
`P(supₜ Xₜ − E supₜ Xₜ ≤ −u) ≤ exp(−2u²/(π²σ²))` for `u ≥ 0`. -/
theorem measure_iSup_sub_le_neg_le_of_ae_bddAbove [Countable T] [Nonempty T]
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | (⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P ≤ -u}
      ≤ ENNReal.ofReal (Real.exp (-(2 * u ^ 2 / (π ^ 2 * σ ^ 2)))) :=
  measure_iSup_sub_le_neg_le hX hσ hbdd (integrable_iSup_of_ae_bddAbove hX hσ hbdd) hu

/-- `supₜ Xₜ − E supₜ Xₜ` has a sub-Gaussian moment generating function with parameter
`π² σ² / 4` when the sample paths are a.s. bounded above. -/
theorem hasSubgaussianMGF_iSup_sub_of_ae_bddAbove [Countable T] [Nonempty T]
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) :
    HasSubgaussianMGF (fun ω => (⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P)
      ⟨π ^ 2 * σ ^ 2 / 4, by positivity⟩ P :=
  hasSubgaussianMGF_iSup_sub hX hσ hbdd (integrable_iSup_of_ae_bddAbove hX hσ hbdd)

/-- **Moment generating function bound for `‖X‖ = supₜ |Xₜ|` under a.s. finiteness of `‖X‖`**:
`E exp(r (‖X‖ − E‖X‖)) ≤ exp(π² r² σ² / 8)` for every real `r`. -/
theorem lintegral_exp_mul_iSup_abs_sub_le_of_ae_bddAbove [Countable T] [Nonempty T]
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|)) (r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (r * ((⨆ t, |X t ω|) - ∫ ω', ⨆ t, |X t ω'| ∂P))) ∂P
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * σ ^ 2 / 8)) :=
  lintegral_exp_mul_iSup_abs_sub_le hX hσ hbdd (integrable_iSup_abs_of_ae_bddAbove hX hσ hbdd) r

end Bounded

/-! ### Medians and the second moment of the supremum -/

section ConsequencesProcess

variable {T : Type*}

/-- **A median of the supremum is within `O(σ)` of its mean** (implicit in vdV&W (2023),
Proposition A.2.1, p. 603, which bounds deviations from both the median and the mean). For a
Gaussian process on a countable nonempty index set with `Var Xₜ ≤ σ²` whose sample paths are
a.s. bounded above, every median `m` of `supₜ Xₜ` (`P(sup X ≥ m) ≥ 1/2` and
`P(sup X ≤ m) ≥ 1/2`) satisfies `|m − E supₜ Xₜ| ≤ π |σ| √(log 2 / 2)` (`≈ 1.85 |σ|`). -/
theorem abs_median_sub_integral_iSup_le [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) {m : ℝ}
    (hm1 : 2⁻¹ ≤ P {ω | m ≤ ⨆ t, X t ω}) (hm2 : 2⁻¹ ≤ P {ω | (⨆ t, X t ω) ≤ m}) :
    |m - ∫ ω, ⨆ t, X t ω ∂P| ≤ π * |σ| * √(Real.log 2 / 2) := by
  have hint := integrable_iSup_of_ae_bddAbove hX hσ hbdd
  have key : ∀ ε : ℝ, 0 < ε →
      |m - ∫ ω, ⨆ t, X t ω ∂P| ≤ π * (|σ| + ε) * √(Real.log 2 / 2) := fun ε hε => by
    have hs : 0 < |σ| + ε := by positivity
    have hσ' : ∀ t, Var[X t; P] ≤ (|σ| + ε) ^ 2 := fun t => (hσ t).trans (by
      rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg σ) (by linarith) 2)
    exact abs_sub_integral_le_of_tails (Y := fun ω => ⨆ t, X t ω) hs
      (fun u hu => measure_le_iSup_sub_le hX hσ' hbdd hint hu)
      (fun u hu => measure_iSup_sub_le_neg_le hX hσ' hbdd hint hu) hm1 hm2
  have hc : Continuous fun ε : ℝ => π * (|σ| + ε) * √(Real.log 2 / 2) := by fun_prop
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

/-- **Second moment of the supremum** (vdV&W (2023), p. 605, where it is noted after
Proposition A.2.1 that `‖X‖` has moments of all orders; quantitative form). For a Gaussian
process on a countable nonempty index set with `Var Xₜ ≤ σ²` whose sample paths are a.s. bounded
above, `(supₜ Xₜ − E supₜ Xₜ)²` is integrable and `E (supₜ Xₜ − E supₜ Xₜ)² ≤ π² σ² / 4`, the
variance proxy of the Maurey–Pisier moment generating function bound. (The sharper bound `σ²`
is `BorellTISSharp.integral_sq_iSup_sub_le_sharp`.) Moments of every order are finite by
`hasSubgaussianMGF_iSup_sub_of_ae_bddAbove` and `ProbabilityTheory.HasSubgaussianMGF.memLp`. -/
theorem integral_sq_iSup_sub_le [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) :
    Integrable (fun ω => ((⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P) ^ 2) P ∧
      ∫ ω, ((⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P) ^ 2 ∂P ≤ π ^ 2 * σ ^ 2 / 4 := by
  have := hX.isProbabilityMeasure
  have hint := integrable_iSup_of_ae_bddAbove hX hσ hbdd
  exact integral_sq_le_of_lintegral_exp_le (hint.aemeasurable.sub aemeasurable_const)
    (lintegral_exp_mul_iSup_sub_le hX hσ hbdd hint)

end ConsequencesProcess

/-! ### Non-vacuity -/

section Examples

/-- The constant-in-`t` process `Xₜ(ω) = ω` on `(ℝ, N(0, 1))`, indexed by `ℕ`, is Gaussian. -/
lemma isGaussianProcess_const_id :
    IsGaussianProcess (fun (_ : ℕ) (ω : ℝ) => ω) (gaussianReal 0 1) where
  hasGaussianLaw I := by
    have h : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 0 1) := IsGaussian.hasGaussianLaw_id
    convert h.map (ContinuousLinearMap.pi fun (_ : I) => ContinuousLinearMap.id ℝ ℝ) using 1
    rfl

lemma variance_const_id_le (t : ℕ) :
    Var[(fun (_ : ℕ) (ω : ℝ) => ω) t; gaussianReal 0 1] ≤ 1 ^ 2 := by
  simp [variance_fun_id_gaussianReal]

/-- The finite-index moment generating function bound applies to two copies of `ω`. -/
example (r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (r * ((⨆ _ : Fin 2, ω) -
        ∫ ω', ⨆ _ : Fin 2, ω' ∂gaussianReal 0 1))) ∂gaussianReal 0 1
      ≤ ENNReal.ofReal (Real.exp (π ^ 2 * r ^ 2 * 1 ^ 2 / 8)) :=
  lintegral_exp_mul_iSup_sub_le_of_finite
    (isGaussianProcess_const_id.comp_right (Fin.val : Fin 2 → ℕ))
    (fun i => variance_const_id_le i) r

/-- The second-moment bound applies to the process `Xₜ(ω) = ω` on `ℕ`. -/
example : ∫ ω, ((⨆ _ : ℕ, ω) - ∫ ω', ⨆ _ : ℕ, ω' ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1
    ≤ π ^ 2 * 1 ^ 2 / 4 :=
  (integral_sq_iSup_sub_le isGaussianProcess_const_id variance_const_id_le
    (ae_of_all _ fun ω => by simp)).2

/-- Borell's inequality (two-sided) applies to the process `Xₜ(ω) = ω` on `ℕ`: the hypotheses
hold with `σ = 1`, and the bound is below `1` for `u ≥ 3`. -/
example {u : ℝ} (hu : 0 ≤ u) :
    gaussianReal 0 1 {ω | u ≤ |(⨆ _ : ℕ, ω) - ∫ ω', ⨆ _ : ℕ, ω' ∂gaussianReal 0 1|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * u ^ 2 / (π ^ 2 * 1 ^ 2)))) := by
  refine measure_le_abs_iSup_sub_le isGaussianProcess_const_id variance_const_id_le
    (ae_of_all _ fun ω => by simp) ?_ hu
  simp only [ciSup_const]
  exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).integrable

/-- The norm form, with integrability derived from boundedness, applies to the same process
(`‖X‖ = |ω|`). -/
example {u : ℝ} (hu : 0 ≤ u) :
    gaussianReal 0 1 {ω | u ≤ |(⨆ _ : ℕ, |ω|) - ∫ ω', ⨆ _ : ℕ, |ω'| ∂gaussianReal 0 1|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * u ^ 2 / (π ^ 2 * 1 ^ 2)))) :=
  measure_le_abs_iSup_abs_sub_le_of_ae_bddAbove isGaussianProcess_const_id variance_const_id_le
    (ae_of_all _ fun ω => by simp) hu

/-- The median bound applies: `0` is a median of `supₜ Xₜ = ω` under `N(0, 1)`. -/
example : |0 - ∫ ω, ⨆ _ : ℕ, ω ∂gaussianReal 0 1| ≤ π * |1| * √(Real.log 2 / 2) := by
  have hsym : gaussianReal 0 1 {ω : ℝ | 0 ≤ ω} = gaussianReal 0 1 {ω : ℝ | ω ≤ 0} := by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [Measure.map_apply measurable_neg
      (measurableSet_le measurable_const measurable_id : MeasurableSet {ω : ℝ | 0 ≤ ω})]
    congr 1
    ext ω
    simp
  have hcover : (1 : ℝ≥0∞) ≤ gaussianReal 0 1 {ω : ℝ | 0 ≤ ω} + gaussianReal 0 1 {ω | ω ≤ 0} := by
    rw [← measure_univ (μ := gaussianReal 0 1)]
    refine (measure_mono fun ω _ => ?_).trans (measure_union_le _ _)
    rcases le_total 0 ω with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hhalf : 2⁻¹ ≤ gaussianReal 0 1 {ω : ℝ | 0 ≤ ω} := by
    rw [← hsym, ← two_mul] at hcover
    rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]
    simpa [mul_comm] using hcover
  refine abs_median_sub_integral_iSup_le isGaussianProcess_const_id variance_const_id_le
    (ae_of_all _ fun ω => by simp) ?_ ?_
  · simpa using hhalf
  · simpa [hsym] using hhalf

/-- An alternating process `Xₜ(ω) = (−1)ᵗ ω` on `(ℝ, N(0, 1))`, indexed by `ℕ`: a Gaussian
process whose supremum `supₜ Xₜ = |ω|` is not Gaussian. Borell's inequality applies with
`σ = 1`, with integrability of the supremum derived from boundedness. -/
lemma isGaussianProcess_alternating :
    IsGaussianProcess (fun (t : ℕ) (ω : ℝ) => (-1 : ℝ) ^ t * ω) (gaussianReal 0 1) :=
  isGaussianProcess_const_id.smul fun t => (-1 : ℝ) ^ t

lemma variance_alternating_le (t : ℕ) :
    Var[(fun (t : ℕ) (ω : ℝ) => (-1 : ℝ) ^ t * ω) t; gaussianReal 0 1] ≤ 1 ^ 2 := by
  have h := variance_const_mul ((-1 : ℝ) ^ t) (fun ω : ℝ => ω) (gaussianReal 0 1)
  have h1 : ((-1 : ℝ) ^ t) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  simp only at h ⊢
  rw [h, h1, variance_fun_id_gaussianReal]
  simp

example {u : ℝ} (hu : 0 ≤ u) :
    gaussianReal 0 1
        {ω | u ≤ |(⨆ t : ℕ, (-1 : ℝ) ^ t * ω) - ∫ ω', ⨆ t : ℕ, (-1 : ℝ) ^ t * ω' ∂gaussianReal 0 1|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * u ^ 2 / (π ^ 2 * 1 ^ 2)))) :=
  measure_le_abs_iSup_sub_le_of_ae_bddAbove isGaussianProcess_alternating
    variance_alternating_le
    (ae_of_all _ fun ω => ⟨|ω|, by
      rintro _ ⟨t, rfl⟩
      rcases neg_one_pow_eq_or ℝ t with h | h
      · simp [h, le_abs_self]
      · simp [h, neg_le_abs]⟩) hu

end Examples

end BorellTIS
end EmpiricalProcess
