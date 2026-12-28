/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.BorellTISSharp
import Mathlib.Probability.CDF

/-!
# Gaussian isoperimetry and concentration about the median

van der Vaart and Wellner (2023), Appendix A.2: the Gaussian isoperimetric inequality
(Corollary A.2.12, p. 611) and its consequences about the median, the first inequality of
Lemma A.2.2 (p. 604) and the first inequality of Proposition A.2.1 (Borell's inequality, p. 603).
Throughout `γ = N(0, I_E)` is the standard Gaussian measure on a finite-dimensional real inner
product space `E`, `Φ` is the distribution function of `N(0, 1)` and
`Aᵗ = {x : d(x, A) < t}` (`Metric.thickening t A`) is the open `t`-enlargement of `A`.

## Main results

* `GaussianIsoperimetricInequality E`: the statement of Corollary A.2.12 in the form of its
  proof, `γ(A) ≥ Φ(a) ⟹ γ(Aᵗ) ≥ Φ(a + t)` for Borel `A` and `t > 0`;
  `GaussianIsoperimetricInequalityEuclidean`: the same on `ℝⁿ` for every `n`, which gives it on
  every `E` (`GaussianIsoperimetricInequalityEuclidean.gaussianIsoperimetricInequality`, by
  rotation invariance, `GaussianIsoperimetricInequality.of_linearIsometryEquiv`).
* `gaussianIsoperimetricInequality_real`: the isoperimetric inequality **is proved on the line**
  (`d = 1`), and `gaussianIsoperimetricInequality_euclideanSpace_fin_one`,
  `gaussianIsoperimetricInequality_of_subsingleton` (`d ≤ 1`).
* `GaussianIsoperimetricInequality.halfSpace`: **Corollary A.2.12 as the book states it**,
  `γ(A) ≥ γ(H) ⟹ γ(Aᵗ) ≥ γ(Hᵗ)` for every half-space `H = {⟪x, u⟫ ≤ r}`;
  `GaussianIsoperimetricInequality.cdf_le_of_half_le`: `γ(A) ≥ 1/2 ⟹ γ(Aᵗ) ≥ Φ(t)`;
  `GaussianIsoperimetricInequality.le_of_le_closure`: arbitrary sets.
* `HasIsoperimetricConcentration μ L`: the property `μ(−∞, c] ≥ Φ(a) ⟹ μ(−∞, c + u) ≥
  Φ(a + u/L)` of a law on `ℝ`; it holds for `L`-Lipschitz images of `γ`
  (`GaussianIsoperimetricInequality.hasIsoperimetricConcentration_map`), passes to monotone
  limits (`HasIsoperimetricConcentration.of_tendsto`) and gives, for a median `m`,
  `P(Y ≥ m + u) ≤ 1 − Φ(u/L)`, `P(Y ≤ m − u) ≤ 1 − Φ(u/L)`, `P(|Y − m| ≥ u) ≤ 2(1 − Φ(u/L))
  ≤ exp(−u²/(2L²))` and the uniqueness of the median.
* **Lemma A.2.2, first inequality**: `measure_le_sub_median_le_half_exp_of_lipschitzWith`
  (`P(F(X) − m ≥ t) ≤ ½ exp(−t²/(2L²))`), the sharper `measure_le_sub_median_le_of_lipschitzWith`
  (`≤ 1 − Φ(t/L)`), the lower and two-sided forms and `median_unique_of_lipschitzWith`.
* **Proposition A.2.1, first inequality**: `measure_le_abs_iSup_abs_sub_median_le_exp`
  (`P(|‖X‖ − m| ≥ u) ≤ exp(−u²/(2σ²))` for a median `m` of `‖X‖ = supₜ |Xₜ|`),
  `measure_le_abs_iSup_sub_median_le_exp` (for `supₜ Xₜ`), the sharper forms with
  `2(1 − Φ(u/|σ|))`, and the uniqueness of the median, `median_iSup_abs_unique`,
  `median_iSup_unique`.
* `one_sub_cdf_stdGaussian_le`: `1 − Φ(s) ≤ ½ exp(−s²/2)` for `s ≥ 0`; continuity, strict
  monotonicity and symmetry of `Φ`.

## The hypothesis

In dimension at least `2` the isoperimetric inequality is not proved in this file: the results
here take the explicit hypothesis `GaussianIsoperimetricInequality E` (Lemma A.2.2) or
`GaussianIsoperimetricInequalityEuclidean` (Proposition A.2.1). Both are proved in every dimension
in `EmpiricalProcess.Probability.BobkovSets` (`gaussianIsoperimetricInequality`,
`gaussianIsoperimetricInequalityEuclidean`), from Bobkov's functional inequality, where the
unconditional forms of the consequences are also stated. The Gaussian
isoperimetric inequality is due to V. N. Sudakov and B. S. Tsirel'son, *Extremal properties of
half-spaces for spherically invariant measures*, Zap. Nauchn. Sem. LOMI 41 (1974), 14–24, and
C. Borell, *The Brunn–Minkowski inequality in Gauss space*, Invent. Math. 30 (1975), 207–216.
The book derives Corollary A.2.12 from the Ehrhard–Latała–Borell inequality (Proposition A.2.7,
pp. 607–609), which it proves by a maximum principle for a parabolic equation; that inequality
is proved in `EmpiricalProcess.Probability.Ehrhard`, but this file does not use it.

## Method

* **Consequences.** As in the book (proof of Lemma A.2.2, p. 604): for `F` `L`-Lipschitz the
  enlargement `{F ≤ c}^{u/L}` lies in `{F < c + u}`. The passage from finite to countable index
  sets (proof of Proposition A.2.1, p. 603) is done for the property
  `HasIsoperimetricConcentration` instead of for medians: with `Yₙ ↑ Y`, `P(Y ≤ c) ≤ P(Yₙ ≤ c)`
  and `⋂ₙ {Yₙ < c + v} ⊆ {Y ≤ c + v}`, then `v ↑ u`. The bound below the median uses
  `P(Y < m) ≤ 1/2` and the strict monotonicity of `Φ`.
* **Dimension one.** For `t ≥ 0` the density ratio `φ(s + t)/φ(s) = exp(−ts − t²/2)` is
  decreasing in `s`; comparing the masses of a set and of its shift gives chord inequalities for
  `u ↦ Φ(Φ⁻¹(u) + t)`, hence (without inverting `Φ`) the subadditivity
  `Φ(c) ≤ Φ(a) + Φ(b) ⟹ Φ(c + t) ≤ Φ(a + t) + Φ(b + t)` and the interval case
  `Φ(c) ≤ γ[a, b] ⟹ Φ(c + t) ≤ γ(a − t, b + t)`. For finitely many closed intervals, those
  whose enlargements meet are merged into their hull (same enlargement, larger mass); once the
  enlargements are disjoint the masses add. A Borel set is approximated from inside by a compact
  set, covered by finitely many intervals of length `ε` centered in it.

## Deviations from the book

* **Generality.** Any finite-dimensional real inner product space `E` (the book: `ℝ^d`) and any
  Lipschitz constant `L ≥ 0` (the book: `‖f‖_Lip ≤ 1`); the bound `1 − Φ(t/L)`, sharper than the
  book's `½ exp(−t²/(2L²))`, is also given. Tail events `≥ t` instead of `> t` (stronger), and
  `t > 0`: for the `≥` event the bound fails at `t = 0` (e.g. `F = max(0, x)`, `m = 0`); the
  book's strict form holds at `λ = 0` and fails for `λ < 0`. The one-sided bounds use only the
  half of the median condition they need (`P(F(X) ≤ m) ≥ 1/2` for the upper tail).
* **Corollary A.2.12.** Stated as the hypothesis `GaussianIsoperimetricInequality E` in
  `Φ`-form; the book's half-space form and its final statement are derived from it. In the
  half-space form every `u` is allowed (`u = 0` gives `H = ∅` or `H = E`).
* **Proposition A.2.1.** As in `EmpiricalProcess.Probability.BorellTISSharp`: a Gaussian
  process on a countable index set instead of a separable process; a.s. bounded sample paths
  and a bound `σ² ≥ supₜ Var Xₜ` instead of a finite median; no centring.

## Proved elsewhere

The isoperimetric inequality in dimension at least `2` is proved in
`EmpiricalProcess.Probability.BobkovSets`, by a different route. Proposition A.2.7 is proved in
`EmpiricalProcess.Probability.Ehrhard` and the Banach-space form (Proposition A.2.13) in
`EmpiricalProcess.Probability.GeometricBorell`, in finite dimension and for Gaussian series, and
for every Gaussian measure on a separable Banach space in
`EmpiricalProcess.Probability.GaussianBanachIsoperimetry`, through the series representation of
`EmpiricalProcess.Probability.GaussianSeriesRepresentation`.

## Not formalized

Separable processes on uncountable index sets.
-/

namespace EmpiricalProcess
namespace GaussianIsoperimetry

open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### The standard normal distribution function -/

/-- `Φ`, the distribution function of `N(0, 1)`. -/
local notation "Φ" => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

lemma gaussianPDFReal_zero_one (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]

lemma gaussianPDF_zero_one_le_one (x : ℝ) : gaussianPDF 0 1 x ≤ 1 := by
  rw [gaussianPDF, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal_zero_one]
  have h1 : rexp (-x ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  have h2 : (√(2 * π))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by nlinarith [pi_gt_three])
  calc (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) ≤ 1 * 1 :=
        mul_le_mul h2 h1 (exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

lemma cdf_stdGaussian_eq_real (x : ℝ) : Φ x = (gaussianReal 0 1).real (Iic x) :=
  cdf_eq_real _ x

/-- `Φ(y) − Φ(x) = P(x < Z ≤ y)`. -/
lemma cdf_stdGaussian_sub_eq {x y : ℝ} (hxy : x ≤ y) :
    Φ y - Φ x = (gaussianReal 0 1).real (Ioc x y) := by
  have hset : Iic y \ Iic x = Ioc x y := by
    ext z; simp only [Set.mem_sdiff, mem_Iic, mem_Ioc, not_le]; exact and_comm
  rw [cdf_stdGaussian_eq_real, cdf_stdGaussian_eq_real, ← hset,
    measureReal_sdiff (Iic_subset_Iic.2 hxy) measurableSet_Iic]

/-- `Φ` is `1`-Lipschitz (its density is at most `(2π)^{-1/2} ≤ 1`). -/
lemma cdf_stdGaussian_sub_le {x y : ℝ} (hxy : x ≤ y) : Φ y - Φ x ≤ y - x := by
  rw [cdf_stdGaussian_sub_eq hxy, measureReal_def]
  have h : gaussianReal 0 1 (Ioc x y) ≤ ENNReal.ofReal (y - x) := by
    rw [gaussianReal_apply 0 one_ne_zero]
    calc ∫⁻ z in Ioc x y, gaussianPDF 0 1 z ≤ ∫⁻ _ in Ioc x y, 1 :=
          lintegral_mono fun z => gaussianPDF_zero_one_le_one z
      _ = ENNReal.ofReal (y - x) := by simp
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) h

lemma lipschitzWith_cdf_stdGaussian : LipschitzWith 1 Φ := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [monotone_cdf (gaussianReal 0 1) h]),
      abs_sub_comm, abs_of_nonneg (by linarith)]
    exact cdf_stdGaussian_sub_le h
  · rw [abs_of_nonneg (by linarith [monotone_cdf (gaussianReal 0 1) h]),
      abs_of_nonneg (by linarith)]
    exact cdf_stdGaussian_sub_le h

lemma continuous_cdf_stdGaussian : Continuous Φ := lipschitzWith_cdf_stdGaussian.continuous

/-- `Φ` is strictly increasing. -/
lemma cdf_stdGaussian_lt_cdf {x y : ℝ} (hxy : x < y) : Φ x < Φ y := by
  have h := cdf_stdGaussian_sub_eq hxy.le
  have hpos : gaussianReal 0 1 (Ioc x y) ≠ 0 := by
    intro h0
    have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h0
    simp at this
    linarith
  have : 0 < (gaussianReal 0 1).real (Ioc x y) :=
    ENNReal.toReal_pos hpos (measure_ne_top _ _)
  linarith

lemma strictMono_cdf_stdGaussian : StrictMono Φ := fun _ _ h => cdf_stdGaussian_lt_cdf h

lemma gaussianReal_zero_one_singleton (x : ℝ) : gaussianReal 0 1 {x} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measure_singleton x

/-- `P(Z ≥ x) = P(Z > x) = 1 − Φ(x)`. -/
lemma gaussianReal_zero_one_real_Ioi (x : ℝ) : (gaussianReal 0 1).real (Ioi x) = 1 - Φ x := by
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_stdGaussian_eq_real]

lemma gaussianReal_zero_one_real_Ici (x : ℝ) : (gaussianReal 0 1).real (Ici x) = 1 - Φ x := by
  rw [← gaussianReal_zero_one_real_Ioi, measureReal_congr
    (Ioi_ae_eq_Ici' (gaussianReal_zero_one_singleton x)).symm]

lemma gaussianReal_zero_one_real_Iio (x : ℝ) : (gaussianReal 0 1).real (Iio x) = Φ x := by
  rw [cdf_stdGaussian_eq_real, measureReal_congr
    (Iio_ae_eq_Iic' (gaussianReal_zero_one_singleton x))]

/-- `Φ(−x) = 1 − Φ(x)`. -/
lemma cdf_stdGaussian_neg (x : ℝ) : Φ (-x) = 1 - Φ x := by
  have hmap : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have h1 : (gaussianReal 0 1).real (Iic (-x)) = (gaussianReal 0 1).real (Ici x) := by
    conv_lhs => rw [← hmap]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext z
    simp
  rw [cdf_stdGaussian_eq_real, h1, gaussianReal_zero_one_real_Ici]

lemma cdf_stdGaussian_zero : Φ 0 = 2⁻¹ := by
  have := cdf_stdGaussian_neg 0
  rw [neg_zero] at this
  linarith

lemma half_lt_cdf_stdGaussian {x : ℝ} (hx : 0 < x) : 2⁻¹ < Φ x :=
  cdf_stdGaussian_zero ▸ cdf_stdGaussian_lt_cdf hx

lemma cdf_stdGaussian_pos (x : ℝ) : 0 < Φ x :=
  (cdf_nonneg _ (x - 1)).trans_lt (cdf_stdGaussian_lt_cdf (by linarith))

lemma cdf_stdGaussian_lt_one (x : ℝ) : Φ x < 1 :=
  (cdf_stdGaussian_lt_cdf (lt_add_one x)).trans_le (cdf_le_one _ _)

/-- **Gaussian tail bound** `1 − Φ(s) ≤ ½ exp(−s²/2)` for `s ≥ 0` (used in vdV&W (2023),
proof of Lemma A.2.2, p. 604). -/
lemma one_sub_cdf_stdGaussian_le {s : ℝ} (hs : 0 ≤ s) : 1 - Φ s ≤ 2⁻¹ * rexp (-(s ^ 2 / 2)) := by
  have hhalf : (gaussianReal 0 1).real (Ioi 0) = 2⁻¹ := by
    rw [gaussianReal_zero_one_real_Ioi, cdf_stdGaussian_zero]; norm_num
  rw [← gaussianReal_zero_one_real_Ioi, ← hhalf, measureReal_def, measureReal_def,
    ← ENNReal.toReal_ofReal (exp_pos (-(s ^ 2 / 2))).le, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) ?_
  rw [gaussianReal_apply 0 one_ne_zero, gaussianReal_apply 0 one_ne_zero, mul_comm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmp := measurePreserving_add_right (volume : Measure ℝ) s
  rw [← hmp.setLIntegral_comp_preimage measurableSet_Ioi, preimage_add_const_Ioi, sub_self]
  refine setLIntegral_mono ((measurable_gaussianPDF 0 1).const_mul _) fun y hy => ?_
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← exp_add, exp_le_exp]
  have : 0 ≤ y * s := mul_nonneg (le_of_lt hy) hs
  nlinarith
  exact measurable_gaussianPDF 0 1

/-! ### The isoperimetric inequality as a hypothesis -/

section Isoperimetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Gaussian isoperimetric inequality on `E`** (vdV&W (2023), Corollary A.2.12, p. 611, in
the form of its proof): for every Borel set `A ⊆ E`, every real `a` and every `t > 0`, if
`γ(A) ≥ Φ(a)` then `γ(Aᵗ) ≥ Φ(a + t)`, where `γ = N(0, I_E)`, `Φ` is the standard normal
distribution function and `Aᵗ = {x : d(x, A) < t}` is the open `t`-enlargement of `A`.

This is a theorem (Sudakov and Tsirel'son 1974, Borell 1975); the book derives it from the
Ehrhard–Latała–Borell inequality (Proposition A.2.7, pp. 607–609), proved there by a
maximum-principle argument for a parabolic equation. In this file it enters as a hypothesis; it
is proved for every `E` as `gaussianIsoperimetricInequality` in
`EmpiricalProcess.Probability.BobkovSets`, from Bobkov's functional inequality. -/
def GaussianIsoperimetricInequality (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ ⦃A : Set E⦄, MeasurableSet A → ∀ ⦃a t : ℝ⦄, 0 < t →
    Φ a ≤ (stdGaussian E).real A → Φ (a + t) ≤ (stdGaussian E).real (thickening t A)

/-- **The Gaussian isoperimetric inequality in every dimension** (vdV&W (2023),
Corollary A.2.12, p. 611): `GaussianIsoperimetricInequality (EuclideanSpace ℝ (Fin n))` for all
`n`. By rotation invariance it gives the inequality on every finite-dimensional real inner
product space (`GaussianIsoperimetricInequalityEuclidean.gaussianIsoperimetricInequality`). It is
a true statement (Sudakov and Tsirel'son 1974; Borell 1975; the book's proof goes through
Proposition A.2.7), proved as `gaussianIsoperimetricInequalityEuclidean` in
`EmpiricalProcess.Probability.BobkovSets`. -/
def GaussianIsoperimetricInequalityEuclidean : Prop :=
  ∀ n : ℕ, GaussianIsoperimetricInequality (EuclideanSpace ℝ (Fin n))

/-- The isoperimetric inequality is invariant under linear isometries. -/
theorem GaussianIsoperimetricInequality.of_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (h : GaussianIsoperimetricInequality E) (f : E ≃ₗᵢ[ℝ] F) :
    GaussianIsoperimetricInequality F := by
  intro A hA a t ht ha
  have hmap : (stdGaussian E).map f = stdGaussian F := stdGaussian_map f
  have hf : Measurable f := f.continuous.measurable
  have hpre : ∀ B : Set F, MeasurableSet B →
      (stdGaussian F).real B = (stdGaussian E).real (f ⁻¹' B) := fun B hB => by
    rw [← hmap, map_measureReal_apply hf hB]
  have hth : f ⁻¹' thickening t A = thickening t (f ⁻¹' A) := by
    ext x
    simp only [mem_preimage, mem_thickening_iff]
    constructor
    · rintro ⟨z, hz, hd⟩
      refine ⟨f.symm z, by simpa using hz, ?_⟩
      rwa [← f.dist_map, f.apply_symm_apply]
    · rintro ⟨y, hy, hd⟩
      exact ⟨f y, hy, by rwa [f.dist_map]⟩
  rw [hpre _ isOpen_thickening.measurableSet, hth]
  exact h (hf hA) ht (by rwa [← hpre A hA])

/-- The isoperimetric inequality in every dimension gives it on every finite-dimensional real
inner product space. -/
theorem GaussianIsoperimetricInequalityEuclidean.gaussianIsoperimetricInequality
    (h : GaussianIsoperimetricInequalityEuclidean) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    GaussianIsoperimetricInequality E :=
  (h (Module.finrank ℝ E)).of_linearIsometryEquiv (stdOrthonormalBasis ℝ E).repr.symm

/-- The isoperimetric inequality for arbitrary (not necessarily measurable) sets: the hypothesis
`γ(A) ≥ Φ(a)` may be replaced by `γ(Ā) ≥ Φ(a)` for the closure `Ā`. -/
theorem GaussianIsoperimetricInequality.le_of_le_closure (h : GaussianIsoperimetricInequality E)
    (A : Set E) {a t : ℝ} (ht : 0 < t) (ha : Φ a ≤ (stdGaussian E).real (closure A)) :
    Φ (a + t) ≤ (stdGaussian E).real (thickening t A) := by
  rw [← thickening_closure]
  exact h isClosed_closure.measurableSet ht ha

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma thickening_univ_of_pos {t : ℝ} (ht : 0 < t) : thickening t (univ : Set E) = univ :=
  eq_univ_of_forall fun y => mem_thickening_iff.2 ⟨y, mem_univ _, by simpa using ht⟩

/-- In dimension `0` the isoperimetric inequality holds trivially. -/
theorem gaussianIsoperimetricInequality_of_subsingleton [Subsingleton E] :
    GaussianIsoperimetricInequality E := by
  intro A hA a t ht ha
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp only [measureReal_empty] at ha
    exact absurd ha (not_le.2 (cdf_stdGaussian_pos a))
  · have hA' : A = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    rw [hA', thickening_univ_of_pos ht, probReal_univ]
    exact cdf_le_one _ _

/-! ### Half-spaces -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The open `t`-enlargement of the half-space `{⟪x, u⟫ ≤ r}` is `{⟪x, u⟫ < r + t ‖u‖}`. -/
lemma thickening_setOf_inner_le {u : E} (hu : u ≠ 0) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    thickening t {x : E | ⟪x, u⟫_ℝ ≤ r} = {x | ⟪x, u⟫_ℝ < r + t * ‖u‖} := by
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  ext x
  simp only [mem_thickening_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, hd⟩
    have h1 : ⟪x - y, u⟫_ℝ ≤ ‖x - y‖ * ‖u‖ := real_inner_le_norm _ _
    rw [inner_sub_left] at h1
    rw [dist_eq_norm] at hd
    nlinarith
  · intro hx
    by_cases hxr : ⟪x, u⟫_ℝ ≤ r
    · exact ⟨x, hxr, by simpa using ht⟩
    · push Not at hxr
      set s := (⟪x, u⟫_ℝ - r) / ‖u‖ ^ 2 with hs
      have hs0 : 0 < s := div_pos (by linarith) (by positivity)
      refine ⟨x - s • u, ?_, ?_⟩
      · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hs,
          div_mul_cancel₀ _ (by positivity)]
        linarith
      · rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hs0.le, hs,
          pow_two, ← div_div, div_mul_cancel₀ _ hn.ne', div_lt_iff₀ hn]
        linarith

omit [FiniteDimensional ℝ E] in
/-- `γ{⟪x, u⟫ ≤ r} = Φ(r / ‖u‖)` for `u ≠ 0`. -/
lemma stdGaussian_real_setOf_inner_le [FiniteDimensional ℝ E] {u : E} (hu : u ≠ 0) (r : ℝ) :
    (stdGaussian E).real {x | ⟪x, u⟫_ℝ ≤ r} = Φ (r / ‖u‖) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  set e : E := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hn.ne'
  have hset : {x : E | ⟪x, u⟫_ℝ ≤ r} = (fun x => ⟪e, x⟫_ℝ) ⁻¹' Iic (r / ‖u‖) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_Iic, e, real_inner_smul_left, real_inner_comm u x,
      le_div_iff₀ hn]
    rw [inv_mul_eq_div, div_mul_cancel₀ _ hn.ne']
  rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Iic,
    GaussianConcentrationSharp.map_inner_stdGaussian he, cdf_stdGaussian_eq_real]

omit [FiniteDimensional ℝ E] in
/-- `γ{⟪x, u⟫ < r} = Φ(r / ‖u‖)` for `u ≠ 0`. -/
lemma stdGaussian_real_setOf_inner_lt [FiniteDimensional ℝ E] {u : E} (hu : u ≠ 0) (r : ℝ) :
    (stdGaussian E).real {x | ⟪x, u⟫_ℝ < r} = Φ (r / ‖u‖) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  set e : E := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hn.ne'
  have hset : {x : E | ⟪x, u⟫_ℝ < r} = (fun x => ⟪e, x⟫_ℝ) ⁻¹' Iio (r / ‖u‖) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_Iio, e, real_inner_smul_left, real_inner_comm u x,
      lt_div_iff₀ hn]
    rw [inv_mul_eq_div, div_mul_cancel₀ _ hn.ne']
  rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Iio,
    GaussianConcentrationSharp.map_inner_stdGaussian he, gaussianReal_zero_one_real_Iio]

/-- **Corollary A.2.12 as the book states it** (vdV&W (2023), p. 611): half-spaces minimize the
Gaussian measure of the `t`-enlargement among sets of no smaller measure. If `A` is Borel and
`H = {⟪x, u⟫ ≤ r}` is a half-space with `γ(A) ≥ γ(H)`, then `γ(Aᵗ) ≥ γ(Hᵗ)` for every
`t > 0`. Every `u ∈ E` is allowed (`u = 0` gives `H = ∅` or `H = E`). -/
theorem GaussianIsoperimetricInequality.halfSpace (h : GaussianIsoperimetricInequality E)
    {A : Set E} (hA : MeasurableSet A) (u : E) (r : ℝ)
    (hle : (stdGaussian E).real {x | ⟪x, u⟫_ℝ ≤ r} ≤ (stdGaussian E).real A) {t : ℝ}
    (ht : 0 < t) :
    (stdGaussian E).real (thickening t {x | ⟪x, u⟫_ℝ ≤ r})
      ≤ (stdGaussian E).real (thickening t A) := by
  by_cases hu : u = 0
  · subst hu
    simp only [inner_zero_right] at hle ⊢
    by_cases hr : 0 ≤ r
    · simp only [hr, ofPred_true, probReal_univ] at hle ⊢
      rw [thickening_univ_of_pos ht, probReal_univ]
      exact hle.trans (measureReal_mono (self_subset_thickening ht A))
    · simp only [hr, ofPred_false, thickening_empty, measureReal_empty]
      exact measureReal_nonneg
  · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    rw [stdGaussian_real_setOf_inner_le hu] at hle
    rw [thickening_setOf_inner_le hu r ht, stdGaussian_real_setOf_inner_lt hu,
      add_div, mul_div_cancel_right₀ _ hn.ne']
    exact h hA ht hle

/-- **Corollary A.2.12, final statement** (vdV&W (2023), p. 611): if `γ(A) ≥ 1/2` then
`γ(Aᵗ) ≥ Φ(t)` for every `t > 0`. -/
theorem GaussianIsoperimetricInequality.cdf_le_of_half_le (h : GaussianIsoperimetricInequality E)
    {A : Set E} (hA : MeasurableSet A) (hhalf : 2⁻¹ ≤ (stdGaussian E).real A) {t : ℝ}
    (ht : 0 < t) : Φ t ≤ (stdGaussian E).real (thickening t A) := by
  have := h hA ht (a := 0) (by rwa [cdf_stdGaussian_zero])
  rwa [zero_add] at this

end Isoperimetry

/-! ### Isoperimetric concentration of a law on `ℝ` -/

section Profile

/-- A law `μ` on `ℝ` has **isoperimetric concentration with constant `L`** if for all `c`, `a`
and `u > 0`, `μ(−∞, c] ≥ Φ(a)` implies `μ(−∞, c + u) ≥ Φ(a + u / L)`. This is what the
Gaussian isoperimetric inequality gives for the law of an `L`-Lipschitz function of a standard
Gaussian vector; it is the form in which the inequality is passed to limits and turned into
bounds about the median. For `L = 0` (where `u / L = 0`) it holds for every law. -/
def HasIsoperimetricConcentration (μ : Measure ℝ) (L : ℝ) : Prop :=
  ∀ ⦃c a u : ℝ⦄, 0 < u → Φ a ≤ μ.real (Iic c) → Φ (a + u / L) ≤ μ.real (Iio (c + u))

/-- Every finite law has isoperimetric concentration with constant `0`. -/
lemma hasIsoperimetricConcentration_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    HasIsoperimetricConcentration μ 0 := fun c a u hu ha => by
  rw [div_zero, add_zero]
  exact ha.trans (measureReal_mono (Iic_subset_Iio.2 (by linarith)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lipschitz images.** Under the Gaussian isoperimetric inequality on `E`, the law of an
`L`-Lipschitz function of `X ~ N(0, I_E)` has isoperimetric concentration with constant `L`
(the first step of the proof of Lemma A.2.2, vdV&W (2023), p. 604). -/
theorem GaussianIsoperimetricInequality.hasIsoperimetricConcentration_map
    (h : GaussianIsoperimetricInequality E) {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) :
    HasIsoperimetricConcentration ((stdGaussian E).map F) L := by
  rcases eq_zero_or_pos L with hL | hL
  · rw [hL, NNReal.coe_zero]
    exact hasIsoperimetricConcentration_zero _
  intro c a u hu ha
  have hFm : Measurable F := hF.continuous.measurable
  rw [map_measureReal_apply hFm measurableSet_Iic] at ha
  rw [map_measureReal_apply hFm measurableSet_Iio]
  have hL' : (0 : ℝ) < L := hL
  refine (h (hFm measurableSet_Iic) (div_pos hu hL') ha).trans (measureReal_mono ?_)
  intro x hx
  obtain ⟨y, hy, hd⟩ := mem_thickening_iff.1 hx
  have h1 : dist (F x) (F y) ≤ L * dist x y := hF.dist_le_mul x y
  have h2 : (L : ℝ) * dist x y < L * (u / L) := mul_lt_mul_of_pos_left hd hL'
  rw [mul_div_cancel₀ _ hL'.ne'] at h2
  have h3 : F x - F y ≤ dist (F x) (F y) := by rw [Real.dist_eq]; exact le_abs_self _
  simp only [mem_preimage, mem_Iic] at hy
  simp only [mem_preimage, mem_Iio]
  linarith

/-- Isoperimetric concentration depends only on the law. -/
lemma HasIsoperimetricConcentration.congr {μ ν : Measure ℝ} {L : ℝ}
    (h : HasIsoperimetricConcentration μ L) (hμν : μ = ν) : HasIsoperimetricConcentration ν L :=
  hμν ▸ h

/-- **Monotone limits.** If `Yₙ ↑ Z` a.s. (everywhere nondecreasing in `n`, converging a.s.) and
every `Yₙ` has isoperimetric concentration with constant `L`, so has `Z`. This is the passage
from finite to countable suprema in the proof of Proposition A.2.1 (vdV&W (2023), p. 603). -/
theorem HasIsoperimetricConcentration.of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {L : ℝ} (hY : ∀ n, AEMeasurable (Y n) P)
    (hZ : AEMeasurable Z P) (hmono : ∀ ω, Monotone fun n => Y n ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω)))
    (h : ∀ n, HasIsoperimetricConcentration (P.map (Y n)) L) :
    HasIsoperimetricConcentration (P.map Z) L := by
  intro c a u hu ha
  rw [map_measureReal_apply_of_aemeasurable hZ measurableSet_Iic] at ha
  rw [map_measureReal_apply_of_aemeasurable hZ measurableSet_Iio]
  -- `Yₙ ≤ Z` a.s.
  have hle : ∀ᵐ ω ∂P, ∀ n, Y n ω ≤ Z ω := by
    filter_upwards [hlim] with ω hω n
    exact (hmono ω).ge_of_tendsto hω n
  -- for `0 < v`, `Φ(a + v/L) ≤ P(Z ≤ c + v)`
  have key : ∀ v : ℝ, 0 < v → Φ (a + v / L) ≤ P.real (Z ⁻¹' Iic (c + v)) := by
    intro v hv
    set s : ℕ → Set Ω := fun n => Y n ⁻¹' Iio (c + v) with hs
    have hsn : ∀ n, Φ (a + v / L) ≤ P.real (s n) := by
      intro n
      have hn : Φ a ≤ (P.map (Y n)).real (Iic c) := by
        rw [map_measureReal_apply_of_aemeasurable (hY n) measurableSet_Iic]
        refine ha.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
        filter_upwards [hle] with ω hω hZc
        exact (hω n).trans hZc
      have := h n hv hn
      rwa [map_measureReal_apply_of_aemeasurable (hY n) measurableSet_Iio] at this
    have hanti : Antitone s := fun m n hmn ω hω => by
      simp only [hs, mem_preimage, mem_Iio] at hω ⊢
      exact lt_of_le_of_lt (hmono ω hmn) hω
    have hnull : ∀ n, NullMeasurableSet (s n) P := fun n =>
      (hY n).nullMeasurableSet_preimage measurableSet_Iio
    have hinter : P (⋂ n, s n) = ⨅ n, P (s n) :=
      hanti.measure_iInter hnull ⟨0, measure_ne_top _ _⟩
    have hsub : (⋂ n, s n) ≤ᵐ[P] Z ⁻¹' Iic (c + v) := by
      filter_upwards [hlim] with ω hω hmem
      simp only [mem_iInter, hs, mem_preimage, mem_Iio] at hmem
      exact le_of_tendsto' hω fun n => (hmem n).le
    have h1 : ENNReal.ofReal (Φ (a + v / L)) ≤ P (⋂ n, s n) := by
      rw [hinter]
      refine le_iInf fun n => ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (s n))]
      exact ENNReal.ofReal_le_ofReal (hsn n)
    have h2 := h1.trans (measure_mono_ae hsub)
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h2
  -- let `v ↑ u`
  have hcont : Tendsto (fun v => Φ (a + v / L)) (𝓝[<] u) (𝓝 (Φ (a + u / L))) :=
    ((continuous_cdf_stdGaussian.comp (continuous_const.add
      (continuous_id.div_const L))).tendsto u).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsLT hu] with v hv
  exact (key v hv.1).trans (measureReal_mono fun ω hω => by
    simp only [mem_preimage, mem_Iic, mem_Iio] at hω ⊢
    linarith [hv.2])

/-! #### Deviations from a median -/

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ}

/-- **Upper deviations from a median.** If `μ` has isoperimetric concentration with constant `L`
and `μ(−∞, m] ≥ 1/2`, then `μ[m + u, ∞) ≤ 1 − Φ(u / L)` for `u > 0`. -/
theorem HasIsoperimetricConcentration.measureReal_Ici_add_le
    (h : HasIsoperimetricConcentration μ L) {m u : ℝ} (hm : 2⁻¹ ≤ μ.real (Iic m)) (hu : 0 < u) :
    μ.real (Ici (m + u)) ≤ 1 - Φ (u / L) := by
  have h1 := h hu (a := 0) (by rwa [cdf_stdGaussian_zero])
  rw [zero_add] at h1
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  linarith

/-- **Lower deviations from a median.** If `μ` has isoperimetric concentration with constant `L`
and `μ[m, ∞) ≥ 1/2`, then `μ(−∞, m − u] ≤ 1 − Φ(u / L)` for `u > 0`. -/
theorem HasIsoperimetricConcentration.measureReal_Iic_sub_le
    (h : HasIsoperimetricConcentration μ L) {m u : ℝ} (hm : 2⁻¹ ≤ μ.real (Ici m)) (hu : 0 < u) :
    μ.real (Iic (m - u)) ≤ 1 - Φ (u / L) := by
  by_contra hlt
  push Not at hlt
  rw [← cdf_stdGaussian_neg] at hlt
  -- some `a > −u/L` still has `Φ(a) < μ(−∞, m − u]`
  have hev : ∀ᶠ x in 𝓝[>] (-(u / L)), Φ x < μ.real (Iic (m - u)) :=
    ((continuous_cdf_stdGaussian.tendsto _).mono_left nhdsWithin_le_nhds).eventually
      (eventually_lt_nhds hlt)
  obtain ⟨a, ha, hagt⟩ := (hev.and self_mem_nhdsWithin).exists
  have h1 := h hu ha.le
  rw [sub_add_cancel] at h1
  have h2 : μ.real (Iio m) ≤ 2⁻¹ := by
    rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
    linarith
  have h3 : 2⁻¹ < Φ (a + u / L) := half_lt_cdf_stdGaussian (by
    linarith [show -(u / L) < a from hagt])
  linarith

/-- **Two-sided deviations from a median**: `μ{x : |x − m| ≥ u} ≤ 2 (1 − Φ(u / L))`. -/
theorem HasIsoperimetricConcentration.measureReal_abs_sub_ge_le
    (h : HasIsoperimetricConcentration μ L) {m u : ℝ} (hm₁ : 2⁻¹ ≤ μ.real (Iic m))
    (hm₂ : 2⁻¹ ≤ μ.real (Ici m)) (hu : 0 < u) :
    μ.real {x | u ≤ |x - m|} ≤ 2 * (1 - Φ (u / L)) := by
  have hset : {x : ℝ | u ≤ |x - m|} = Ici (m + u) ∪ Iic (m - u) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Ici, mem_Iic, le_abs]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  rw [hset]
  calc μ.real (Ici (m + u) ∪ Iic (m - u)) ≤ μ.real (Ici (m + u)) + μ.real (Iic (m - u)) :=
        measureReal_union_le _ _
    _ ≤ (1 - Φ (u / L)) + (1 - Φ (u / L)) :=
        add_le_add (h.measureReal_Ici_add_le hm₁ hu) (h.measureReal_Iic_sub_le hm₂ hu)
    _ = 2 * (1 - Φ (u / L)) := by ring

/-- **Uniqueness of the median.** If `μ` has isoperimetric concentration with a constant
`L > 0`, `μ(−∞, m] ≥ 1/2` and `μ[m', ∞) ≥ 1/2`, then `m' ≤ m`; in particular `μ` has exactly
one median. -/
theorem HasIsoperimetricConcentration.le_of_half_le (h : HasIsoperimetricConcentration μ L)
    (hL : 0 < L) {m m' : ℝ} (hm : 2⁻¹ ≤ μ.real (Iic m)) (hm' : 2⁻¹ ≤ μ.real (Ici m')) :
    m' ≤ m := by
  by_contra hlt
  push Not at hlt
  have h1 := h.measureReal_Ici_add_le hm (sub_pos.2 hlt)
  rw [add_sub_cancel] at h1
  have h2 : 2⁻¹ < Φ ((m' - m) / L) := half_lt_cdf_stdGaussian (div_pos (sub_pos.2 hlt) hL)
  linarith

/-- The exponential form of the upper bound (vdV&W (2023), Lemma A.2.2, first inequality):
for `L ≥ 0`, `1 − Φ(u / L) ≤ ½ exp(−u²/(2L²))`. -/
lemma one_sub_cdf_div_le {u L : ℝ} (hu : 0 ≤ u) (hL : 0 ≤ L) :
    1 - Φ (u / L) ≤ 2⁻¹ * rexp (-(u ^ 2 / (2 * L ^ 2))) := by
  have := one_sub_cdf_stdGaussian_le (div_nonneg hu hL)
  convert this using 4
  rw [div_pow, div_div, mul_comm]

end Profile

/-! ### Random variables with isoperimetric concentration -/

section RandomVariable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → ℝ} {L : ℝ}

omit [IsProbabilityMeasure P] in
lemma half_le_measureReal_of_half_le [IsFiniteMeasure P] {s : Set Ω} (h : 2⁻¹ ≤ P s) :
    2⁻¹ ≤ P.real s := by
  have := ENNReal.toReal_mono (measure_ne_top P s) h
  simpa [measureReal_def] using this

omit [IsProbabilityMeasure P] in
lemma measure_le_ofReal_of_measureReal_le [IsFiniteMeasure P] {s : Set Ω} {r : ℝ}
    (h : P.real s ≤ r) : P s ≤ ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top P s)]
  exact ENNReal.ofReal_le_ofReal h

/-- Upper deviations of `Y` from a median `m`: `P(Y ≥ m + u) ≤ 1 − Φ(u / L)` for `u > 0`. -/
theorem HasIsoperimetricConcentration.measure_le_sub_le (h : HasIsoperimetricConcentration
    (P.map Y) L) (hY : AEMeasurable Y P) {m u : ℝ} (hm : 2⁻¹ ≤ P {ω | Y ω ≤ m}) (hu : 0 < u) :
    P {ω | m + u ≤ Y ω} ≤ ENNReal.ofReal (1 - Φ (u / L)) := by
  have hm' : 2⁻¹ ≤ (P.map Y).real (Iic m) := by
    rw [map_measureReal_apply_of_aemeasurable hY measurableSet_Iic]
    exact half_le_measureReal_of_half_le hm
  have h1 := h.measureReal_Ici_add_le hm' hu
  rw [map_measureReal_apply_of_aemeasurable hY measurableSet_Ici] at h1
  exact measure_le_ofReal_of_measureReal_le h1

/-- Lower deviations of `Y` from a median `m`: `P(Y ≤ m − u) ≤ 1 − Φ(u / L)` for `u > 0`. -/
theorem HasIsoperimetricConcentration.measure_le_median_sub_le (h : HasIsoperimetricConcentration
    (P.map Y) L) (hY : AEMeasurable Y P) {m u : ℝ} (hm : 2⁻¹ ≤ P {ω | m ≤ Y ω}) (hu : 0 < u) :
    P {ω | Y ω ≤ m - u} ≤ ENNReal.ofReal (1 - Φ (u / L)) := by
  have hm' : 2⁻¹ ≤ (P.map Y).real (Ici m) := by
    rw [map_measureReal_apply_of_aemeasurable hY measurableSet_Ici]
    exact half_le_measureReal_of_half_le hm
  have h1 := h.measureReal_Iic_sub_le hm' hu
  rw [map_measureReal_apply_of_aemeasurable hY measurableSet_Iic] at h1
  exact measure_le_ofReal_of_measureReal_le h1

/-- Two-sided deviations of `Y` from a median `m`: `P(|Y − m| ≥ u) ≤ 2 (1 − Φ(u / L))`. -/
theorem HasIsoperimetricConcentration.measure_le_abs_sub_le (h : HasIsoperimetricConcentration
    (P.map Y) L) (hY : AEMeasurable Y P) {m u : ℝ} (hm₁ : 2⁻¹ ≤ P {ω | Y ω ≤ m})
    (hm₂ : 2⁻¹ ≤ P {ω | m ≤ Y ω}) (hu : 0 < u) :
    P {ω | u ≤ |Y ω - m|} ≤ ENNReal.ofReal (2 * (1 - Φ (u / L))) := by
  have hm₁' : 2⁻¹ ≤ (P.map Y).real (Iic m) := by
    rw [map_measureReal_apply_of_aemeasurable hY measurableSet_Iic]
    exact half_le_measureReal_of_half_le hm₁
  have hm₂' : 2⁻¹ ≤ (P.map Y).real (Ici m) := by
    rw [map_measureReal_apply_of_aemeasurable hY measurableSet_Ici]
    exact half_le_measureReal_of_half_le hm₂
  have h1 := h.measureReal_abs_sub_ge_le hm₁' hm₂' hu
  rw [map_measureReal_apply_of_aemeasurable hY
    (measurableSet_le measurable_const (by fun_prop))] at h1
  exact measure_le_ofReal_of_measureReal_le h1

/-- The exponential form: `P(|Y − m| ≥ u) ≤ exp(−u²/(2L²))` for `L ≥ 0`, `u > 0`. -/
theorem HasIsoperimetricConcentration.measure_le_abs_sub_le_exp
    (h : HasIsoperimetricConcentration (P.map Y) L) (hY : AEMeasurable Y P) (hL : 0 ≤ L)
    {m u : ℝ} (hm₁ : 2⁻¹ ≤ P {ω | Y ω ≤ m}) (hm₂ : 2⁻¹ ≤ P {ω | m ≤ Y ω}) (hu : 0 < u) :
    P {ω | u ≤ |Y ω - m|} ≤ ENNReal.ofReal (rexp (-(u ^ 2 / (2 * L ^ 2)))) := by
  refine (h.measure_le_abs_sub_le hY hm₁ hm₂ hu).trans (ENNReal.ofReal_le_ofReal ?_)
  have := one_sub_cdf_div_le hu.le hL
  linarith

/-- A random variable with isoperimetric concentration for some `L > 0` has exactly one
median. -/
theorem HasIsoperimetricConcentration.median_unique (h : HasIsoperimetricConcentration
    (P.map Y) L) (hY : AEMeasurable Y P) (hL : 0 < L) {m m' : ℝ}
    (hm₁ : 2⁻¹ ≤ P {ω | Y ω ≤ m}) (hm₂ : 2⁻¹ ≤ P {ω | m ≤ Y ω})
    (hm₁' : 2⁻¹ ≤ P {ω | Y ω ≤ m'}) (hm₂' : 2⁻¹ ≤ P {ω | m' ≤ Y ω}) : m = m' := by
  have hI : ∀ c, 2⁻¹ ≤ P {ω | Y ω ≤ c} → 2⁻¹ ≤ (P.map Y).real (Iic c) := fun c hc => by
    rw [map_measureReal_apply_of_aemeasurable hY measurableSet_Iic]
    exact half_le_measureReal_of_half_le hc
  have hJ : ∀ c, 2⁻¹ ≤ P {ω | c ≤ Y ω} → 2⁻¹ ≤ (P.map Y).real (Ici c) := fun c hc => by
    rw [map_measureReal_apply_of_aemeasurable hY measurableSet_Ici]
    exact half_le_measureReal_of_half_le hc
  exact le_antisymm (h.le_of_half_le hL (hI m' hm₁') (hJ m hm₂))
    (h.le_of_half_le hL (hI m hm₁) (hJ m' hm₂'))

end RandomVariable

/-! ### Lemma A.2.2, first inequality -/

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : E → ℝ} {L : ℝ≥0}

/-- **Lemma A.2.2, first inequality, sharp form** (vdV&W (2023), p. 604). Under the Gaussian
isoperimetric inequality on `E`, for `F : E → ℝ` `L`-Lipschitz, `X ~ N(0, I_E)`, `m` with
`P(F(X) ≤ m) ≥ 1/2` and `t > 0`: `P(F(X) ≥ m + t) ≤ 1 − Φ(t / L)`. -/
theorem measure_le_sub_median_le_of_lipschitzWith (hiso : GaussianIsoperimetricInequality E)
    (hF : LipschitzWith L F) {m t : ℝ} (hm : 2⁻¹ ≤ stdGaussian E {x | F x ≤ m}) (ht : 0 < t) :
    stdGaussian E {x | m + t ≤ F x} ≤ ENNReal.ofReal (1 - Φ (t / L)) :=
  (hiso.hasIsoperimetricConcentration_map hF).measure_le_sub_le
    hF.continuous.measurable.aemeasurable hm ht

/-- **Lemma A.2.2, first inequality** (vdV&W (2023), p. 604): under the Gaussian isoperimetric
inequality on `E`, for `F` `L`-Lipschitz and `m` with `P(F(X) ≤ m) ≥ 1/2`,
`P(F(X) − m ≥ t) ≤ ½ exp(−t²/(2L²))` for every `t > 0`. The book has `‖F‖_Lip ≤ 1`, a median
`m` and the strict event `F(X) − m > t`. -/
theorem measure_le_sub_median_le_half_exp_of_lipschitzWith
    (hiso : GaussianIsoperimetricInequality E) (hF : LipschitzWith L F) {m t : ℝ}
    (hm : 2⁻¹ ≤ stdGaussian E {x | F x ≤ m}) (ht : 0 < t) :
    stdGaussian E {x | m + t ≤ F x} ≤ ENNReal.ofReal (2⁻¹ * rexp (-(t ^ 2 / (2 * L ^ 2)))) :=
  (measure_le_sub_median_le_of_lipschitzWith hiso hF hm ht).trans
    (ENNReal.ofReal_le_ofReal (one_sub_cdf_div_le ht.le L.2))

/-- Lower deviations: under the Gaussian isoperimetric inequality, for `F` `L`-Lipschitz and
`m` with `P(F(X) ≥ m) ≥ 1/2`, `P(F(X) ≤ m − t) ≤ 1 − Φ(t / L) ≤ ½ exp(−t²/(2L²))`. -/
theorem measure_le_median_sub_le_half_exp_of_lipschitzWith
    (hiso : GaussianIsoperimetricInequality E) (hF : LipschitzWith L F) {m t : ℝ}
    (hm : 2⁻¹ ≤ stdGaussian E {x | m ≤ F x}) (ht : 0 < t) :
    stdGaussian E {x | F x ≤ m - t} ≤ ENNReal.ofReal (2⁻¹ * rexp (-(t ^ 2 / (2 * L ^ 2)))) :=
  ((hiso.hasIsoperimetricConcentration_map hF).measure_le_median_sub_le
    hF.continuous.measurable.aemeasurable hm ht).trans
    (ENNReal.ofReal_le_ofReal (one_sub_cdf_div_le ht.le L.2))

/-- Two-sided form: for a median `m` of `F(X)`, `P(|F(X) − m| ≥ t) ≤ 2 (1 − Φ(t / L))`. -/
theorem measure_le_abs_sub_median_le_of_lipschitzWith (hiso : GaussianIsoperimetricInequality E)
    (hF : LipschitzWith L F) {m t : ℝ} (hm₁ : 2⁻¹ ≤ stdGaussian E {x | F x ≤ m})
    (hm₂ : 2⁻¹ ≤ stdGaussian E {x | m ≤ F x}) (ht : 0 < t) :
    stdGaussian E {x | t ≤ |F x - m|} ≤ ENNReal.ofReal (2 * (1 - Φ (t / L))) :=
  (hiso.hasIsoperimetricConcentration_map hF).measure_le_abs_sub_le
    hF.continuous.measurable.aemeasurable hm₁ hm₂ ht

/-- Two-sided exponential form: for a median `m` of `F(X)`,
`P(|F(X) − m| ≥ t) ≤ exp(−t²/(2L²))`. -/
theorem measure_le_abs_sub_median_le_exp_of_lipschitzWith
    (hiso : GaussianIsoperimetricInequality E) (hF : LipschitzWith L F) {m t : ℝ}
    (hm₁ : 2⁻¹ ≤ stdGaussian E {x | F x ≤ m}) (hm₂ : 2⁻¹ ≤ stdGaussian E {x | m ≤ F x})
    (ht : 0 < t) :
    stdGaussian E {x | t ≤ |F x - m|} ≤ ENNReal.ofReal (rexp (-(t ^ 2 / (2 * L ^ 2)))) :=
  (hiso.hasIsoperimetricConcentration_map hF).measure_le_abs_sub_le_exp
    hF.continuous.measurable.aemeasurable L.2 hm₁ hm₂ ht

/-- The median of a Lipschitz function of a standard Gaussian vector is unique (under the
isoperimetric inequality); for `L = 0` the function is constant. -/
theorem median_unique_of_lipschitzWith (hiso : GaussianIsoperimetricInequality E)
    (hF : LipschitzWith L F) {m m' : ℝ} (hm₁ : 2⁻¹ ≤ stdGaussian E {x | F x ≤ m})
    (hm₂ : 2⁻¹ ≤ stdGaussian E {x | m ≤ F x}) (hm₁' : 2⁻¹ ≤ stdGaussian E {x | F x ≤ m'})
    (hm₂' : 2⁻¹ ≤ stdGaussian E {x | m' ≤ F x}) : m = m' := by
  have hF' : LipschitzWith (L + 1) F := hF.weaken (le_add_of_nonneg_right zero_le_one)
  exact (hiso.hasIsoperimetricConcentration_map hF').median_unique
    hF.continuous.measurable.aemeasurable (by positivity) hm₁ hm₂ hm₁' hm₂'

end Lipschitz

/-! ### Proposition A.2.1, first inequality -/

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Finite index sets.** Under the Gaussian isoperimetric inequality on `ℝ^ι`, the maximum of a
Gaussian process on a finite nonempty index set with `Var Xᵢ ≤ σ²` has isoperimetric
concentration with constant `|σ|` (the law of the maximum is that of a `|σ|`-Lipschitz function
of a standard Gaussian vector, `BorellTIS.exists_lipschitzWith_map_iSup_eq`). -/
theorem hasIsoperimetricConcentration_map_iSup_of_finite {ι : Type*} [Fintype ι] [Nonempty ι]
    (hiso : GaussianIsoperimetricInequality (EuclideanSpace ℝ ι))
    {X : ι → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ i, Var[X i; P] ≤ σ ^ 2) :
    HasIsoperimetricConcentration (P.map fun ω => ⨆ i, X i ω) |σ| := by
  obtain ⟨h, hh, hlaw⟩ := BorellTIS.exists_lipschitzWith_map_iSup_eq hX hσ
  rw [hlaw]
  have := hiso.hasIsoperimetricConcentration_map hh
  rwa [Real.coe_nnabs] at this

variable {T : Type*}

/-- **Countable index sets.** Under the Gaussian isoperimetric inequality, the supremum of a
Gaussian process on a countable nonempty index set with `Var Xₜ ≤ σ²`, whose sample paths are
a.s. bounded above, has isoperimetric concentration with constant `|σ|`. The proof follows the
book (vdV&W (2023), p. 603): finite index sets `Iₙ` increasing to `T`, and the passage to the
monotone limit `maxₜ∈Iₙ Xₜ ↑ supₜ Xₜ` (`HasIsoperimetricConcentration.of_tendsto`). -/
theorem hasIsoperimetricConcentration_map_iSup [Countable T] [Nonempty T]
    (hiso : GaussianIsoperimetricInequalityEuclidean) {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) :
    HasIsoperimetricConcentration (P.map fun ω => ⨆ t, X t ω) |σ| := by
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
  have hMm : AEMeasurable M P := AEMeasurable.iSup hXm
  refine HasIsoperimetricConcentration.of_tendsto hMnm hMm hmono
    (by filter_upwards [hbdd] with ω hb using htend ω hb) fun n => ?_
  have := hIne n
  exact hasIsoperimetricConcentration_map_iSup_of_finite
    (hiso.gaussianIsoperimetricInequality _) (hX.comp_right (Subtype.val : I n → T))
    (fun t => hσ t.1)

/-- **Proposition A.2.1, first inequality, sharp form, for `supₜ Xₜ`** (vdV&W (2023), p. 603).
Under the Gaussian isoperimetric inequality, let `(Xₜ)_{t ∈ T}` be a Gaussian process on a
countable nonempty index set with `Var Xₜ ≤ σ²`, whose sample paths are a.s. bounded above, and
let `m` be a median of `supₜ Xₜ`. Then `P(|supₜ Xₜ − m| ≥ u) ≤ 2 (1 − Φ(u / |σ|))` for `u > 0`. -/
theorem measure_le_abs_iSup_sub_median_le [Countable T] [Nonempty T]
    (hiso : GaussianIsoperimetricInequalityEuclidean) {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) {m : ℝ}
    (hm₁ : 2⁻¹ ≤ P {ω | (⨆ t, X t ω) ≤ m}) (hm₂ : 2⁻¹ ≤ P {ω | m ≤ ⨆ t, X t ω}) {u : ℝ}
    (hu : 0 < u) :
    P {ω | u ≤ |(⨆ t, X t ω) - m|} ≤ ENNReal.ofReal (2 * (1 - Φ (u / |σ|))) := by
  have := hX.isProbabilityMeasure
  exact (hasIsoperimetricConcentration_map_iSup hiso hX hσ hbdd).measure_le_abs_sub_le
    (AEMeasurable.iSup hX.aemeasurable) hm₁ hm₂ hu

/-- **Proposition A.2.1, first inequality, for `supₜ Xₜ`** (vdV&W (2023), p. 603): under the
Gaussian isoperimetric inequality, for a median `m` of `supₜ Xₜ`,
`P(|supₜ Xₜ − m| ≥ u) ≤ exp(−u²/(2σ²))` for `u > 0`. -/
theorem measure_le_abs_iSup_sub_median_le_exp [Countable T] [Nonempty T]
    (hiso : GaussianIsoperimetricInequalityEuclidean) {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) {m : ℝ}
    (hm₁ : 2⁻¹ ≤ P {ω | (⨆ t, X t ω) ≤ m}) (hm₂ : 2⁻¹ ≤ P {ω | m ≤ ⨆ t, X t ω}) {u : ℝ}
    (hu : 0 < u) :
    P {ω | u ≤ |(⨆ t, X t ω) - m|} ≤ ENNReal.ofReal (rexp (-(u ^ 2 / (2 * σ ^ 2)))) := by
  have := hX.isProbabilityMeasure
  have h := (hasIsoperimetricConcentration_map_iSup hiso hX hσ hbdd).measure_le_abs_sub_le_exp
    (AEMeasurable.iSup hX.aemeasurable) (abs_nonneg σ) hm₁ hm₂ hu
  rwa [sq_abs] at h

/-- **Uniqueness of the median of `supₜ Xₜ`** (vdV&W (2023), proof of Proposition A.2.1,
p. 603): under the Gaussian isoperimetric inequality, the supremum of a Gaussian process on a
countable nonempty index set with bounded variances and sample paths a.s. bounded above has
exactly one median. -/
theorem median_iSup_unique [Countable T] [Nonempty T]
    (hiso : GaussianIsoperimetricInequalityEuclidean) {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) {m m' : ℝ}
    (hm₁ : 2⁻¹ ≤ P {ω | (⨆ t, X t ω) ≤ m}) (hm₂ : 2⁻¹ ≤ P {ω | m ≤ ⨆ t, X t ω})
    (hm₁' : 2⁻¹ ≤ P {ω | (⨆ t, X t ω) ≤ m'}) (hm₂' : 2⁻¹ ≤ P {ω | m' ≤ ⨆ t, X t ω}) :
    m = m' := by
  have := hX.isProbabilityMeasure
  have hσ' : ∀ t, Var[X t; P] ≤ (|σ| + 1) ^ 2 := fun t => (hσ t).trans (by
    rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg σ) (by linarith) 2)
  have h := hasIsoperimetricConcentration_map_iSup hiso hX hσ' hbdd
  exact h.median_unique (AEMeasurable.iSup hX.aemeasurable) (by positivity) hm₁ hm₂ hm₁' hm₂'

/-- The signed process `(±Xₜ)` on `T × Bool`, whose supremum is `‖X‖ = supₜ |Xₜ|`. -/
private lemma signed_process {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ}
    (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2) :
    IsGaussianProcess (fun (p : T × Bool) ω => (if p.2 then 1 else -1 : ℝ) * X p.1 ω) P ∧
      ∀ p : T × Bool, Var[fun ω => (if p.2 then 1 else -1 : ℝ) * X p.1 ω; P] ≤ σ ^ 2 := by
  refine ⟨(hX.comp_right Prod.fst).smul (fun p : T × Bool => if p.2 then (1 : ℝ) else -1), ?_⟩
  rintro ⟨t, b⟩
  have h := variance_const_mul (if b then (1 : ℝ) else -1) (X t) P
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> rw [h] <;> simpa using hσ t

/-- Under the Gaussian isoperimetric inequality, `‖X‖ = supₜ |Xₜ|` has isoperimetric
concentration with constant `|σ|` when `Var Xₜ ≤ σ²` and `‖X‖ < ∞` a.s. -/
theorem hasIsoperimetricConcentration_map_iSup_abs [Countable T] [Nonempty T]
    (hiso : GaussianIsoperimetricInequalityEuclidean) {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|)) :
    HasIsoperimetricConcentration (P.map fun ω => ⨆ t, |X t ω|) |σ| := by
  obtain ⟨hZ, hZσ⟩ := signed_process hX hσ
  have hpt := hbdd.mono fun ω hb => BorellTIS.bddAbove_and_iSup_signed_eq hb
  have h := hasIsoperimetricConcentration_map_iSup hiso hZ hZσ (hpt.mono fun ω h => h.1)
  refine h.congr (Measure.map_congr ?_)
  filter_upwards [hpt] with ω hω using hω.2

/-- **Proposition A.2.1, first inequality, sharp form** (vdV&W (2023), p. 603), for
`‖X‖ = supₜ |Xₜ|`: under the Gaussian isoperimetric inequality, for a Gaussian process on a
countable nonempty index set with `Var Xₜ ≤ σ²` and `‖X‖ < ∞` a.s., and a median `m` of `‖X‖`,
`P(|‖X‖ − m| ≥ u) ≤ 2 (1 − Φ(u / |σ|))` for `u > 0`. -/
theorem measure_le_abs_iSup_abs_sub_median_le [Countable T] [Nonempty T]
    (hiso : GaussianIsoperimetricInequalityEuclidean) {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|)) {m : ℝ}
    (hm₁ : 2⁻¹ ≤ P {ω | (⨆ t, |X t ω|) ≤ m}) (hm₂ : 2⁻¹ ≤ P {ω | m ≤ ⨆ t, |X t ω|}) {u : ℝ}
    (hu : 0 < u) :
    P {ω | u ≤ |(⨆ t, |X t ω|) - m|} ≤ ENNReal.ofReal (2 * (1 - Φ (u / |σ|))) := by
  have := hX.isProbabilityMeasure
  have hM : AEMeasurable (fun ω => ⨆ t, |X t ω|) P :=
    AEMeasurable.iSup fun t => continuous_abs.measurable.comp_aemeasurable (hX.aemeasurable t)
  exact (hasIsoperimetricConcentration_map_iSup_abs hiso hX hσ hbdd).measure_le_abs_sub_le
    hM hm₁ hm₂ hu

/-- **Proposition A.2.1, first inequality** (vdV&W (2023), p. 603): under the Gaussian
isoperimetric inequality, for a Gaussian process on a countable nonempty index set with
`Var Xₜ ≤ σ²` and `‖X‖ = supₜ |Xₜ| < ∞` a.s., and a median `m` of `‖X‖`,
`P(|‖X‖ − m| ≥ u) ≤ exp(−u²/(2σ²))` for `u > 0`. -/
theorem measure_le_abs_iSup_abs_sub_median_le_exp [Countable T] [Nonempty T]
    (hiso : GaussianIsoperimetricInequalityEuclidean) {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|)) {m : ℝ}
    (hm₁ : 2⁻¹ ≤ P {ω | (⨆ t, |X t ω|) ≤ m}) (hm₂ : 2⁻¹ ≤ P {ω | m ≤ ⨆ t, |X t ω|}) {u : ℝ}
    (hu : 0 < u) :
    P {ω | u ≤ |(⨆ t, |X t ω|) - m|} ≤ ENNReal.ofReal (rexp (-(u ^ 2 / (2 * σ ^ 2)))) := by
  have := hX.isProbabilityMeasure
  have hM : AEMeasurable (fun ω => ⨆ t, |X t ω|) P :=
    AEMeasurable.iSup fun t => continuous_abs.measurable.comp_aemeasurable (hX.aemeasurable t)
  have h := (hasIsoperimetricConcentration_map_iSup_abs hiso hX hσ hbdd).measure_le_abs_sub_le_exp
    hM (abs_nonneg σ) hm₁ hm₂ hu
  rwa [sq_abs] at h

/-- **Uniqueness of the median of `‖X‖`** (vdV&W (2023), proof of Proposition A.2.1, p. 603). -/
theorem median_iSup_abs_unique [Countable T] [Nonempty T]
    (hiso : GaussianIsoperimetricInequalityEuclidean) {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|)) {m m' : ℝ}
    (hm₁ : 2⁻¹ ≤ P {ω | (⨆ t, |X t ω|) ≤ m}) (hm₂ : 2⁻¹ ≤ P {ω | m ≤ ⨆ t, |X t ω|})
    (hm₁' : 2⁻¹ ≤ P {ω | (⨆ t, |X t ω|) ≤ m'}) (hm₂' : 2⁻¹ ≤ P {ω | m' ≤ ⨆ t, |X t ω|}) :
    m = m' := by
  have := hX.isProbabilityMeasure
  have hσ' : ∀ t, Var[X t; P] ≤ (|σ| + 1) ^ 2 := fun t => (hσ t).trans (by
    rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg σ) (by linarith) 2)
  have h := hasIsoperimetricConcentration_map_iSup_abs hiso hX hσ' hbdd
  have hM : AEMeasurable (fun ω => ⨆ t, |X t ω|) P :=
    AEMeasurable.iSup fun t => continuous_abs.measurable.comp_aemeasurable (hX.aemeasurable t)
  exact h.median_unique hM (by positivity) hm₁ hm₂ hm₁' hm₂'

end Process

/-! ### The isoperimetric inequality on the line -/

section Line

/-- The density ratio of a shift: `φ(s + t) = φ(s) exp(−ts − t²/2)`. -/
lemma gaussianPDFReal_zero_one_add (s t : ℝ) :
    gaussianPDFReal 0 1 (s + t) = gaussianPDFReal 0 1 s * rexp (-(t * s) - t ^ 2 / 2) := by
  rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, mul_assoc, ← exp_add]
  congr 2
  ring

/-- Translation: `γ(S + t) = ∫_S φ(s + t) ds`. -/
lemma gaussianReal_zero_one_preimage_sub {S : Set ℝ} (hS : MeasurableSet S) (t : ℝ) :
    gaussianReal 0 1 ((fun x => x - t) ⁻¹' S) = ∫⁻ s in S, gaussianPDF 0 1 (s + t) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  have hmp := measurePreserving_add_right (volume : Measure ℝ) t
  have hS' : MeasurableSet ((fun x => x - t) ⁻¹' S) := (measurable_sub_const t) hS
  have hpre : (fun x => x + t) ⁻¹' ((fun x => x - t) ⁻¹' S) = S := by ext x; simp
  rw [← hmp.setLIntegral_comp_preimage hS' (measurable_gaussianPDF 0 1), hpre]

/-- Shifting a set lying left of `y` by `t ≥ 0` multiplies its mass by at least
`exp(−ty − t²/2)`. -/
lemma mul_measureReal_le_preimage_sub {S : Set ℝ} (hS : MeasurableSet S) {y t : ℝ}
    (hSy : S ⊆ Iic y) (ht : 0 ≤ t) :
    rexp (-(t * y) - t ^ 2 / 2) * (gaussianReal 0 1).real S
      ≤ (gaussianReal 0 1).real ((fun x => x - t) ⁻¹' S) := by
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal (exp_pos _).le,
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [gaussianReal_zero_one_preimage_sub hS, gaussianReal_apply 0 one_ne_zero,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hS fun s hs => ?_
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (exp_pos _).le,
    gaussianPDFReal_zero_one_add, mul_comm]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg _ _ _))
  rw [exp_le_exp]
  nlinarith [hSy hs, mem_Iic.1 (hSy hs)]

/-- Shifting a set lying right of `y` by `t ≥ 0` multiplies its mass by at most
`exp(−ty − t²/2)`. -/
lemma measureReal_preimage_sub_le_mul {S : Set ℝ} (hS : MeasurableSet S) {y t : ℝ}
    (hSy : S ⊆ Ici y) (ht : 0 ≤ t) :
    (gaussianReal 0 1).real ((fun x => x - t) ⁻¹' S)
      ≤ rexp (-(t * y) - t ^ 2 / 2) * (gaussianReal 0 1).real S := by
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal (exp_pos _).le,
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_
  rw [gaussianReal_zero_one_preimage_sub hS, gaussianReal_apply 0 one_ne_zero,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono ((measurable_gaussianPDF 0 1).const_mul _) fun s hs => ?_
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (exp_pos _).le,
    gaussianPDFReal_zero_one_add, mul_comm (rexp _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg _ _ _))
  rw [exp_le_exp]
  nlinarith [mem_Ici.1 (hSy hs)]

lemma preimage_sub_Ioc (x y t : ℝ) :
    (fun z => z - t) ⁻¹' Ioc x y = Ioc (x + t) (y + t) := by
  ext z; simp only [mem_preimage, mem_Ioc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
    linarith

lemma preimage_sub_Iic (y t : ℝ) : (fun z => z - t) ⁻¹' Iic y = Iic (y + t) := by
  ext z; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith

lemma preimage_sub_Ioi (y t : ℝ) : (fun z => z - t) ⁻¹' Ioi y = Ioi (y + t) := by
  ext z; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith

variable {t : ℝ}

/-- Chord inequality, left part: `κ(y)(Φ(y) − Φ(x)) ≤ Φ(y + t) − Φ(x + t)` for `x ≤ y`, `t ≥ 0`,
with `κ(y) = exp(−ty − t²/2)`. -/
lemma mul_cdf_sub_le_cdf_add_sub {x y : ℝ} (hxy : x ≤ y) (ht : 0 ≤ t) :
    rexp (-(t * y) - t ^ 2 / 2) * (Φ y - Φ x) ≤ Φ (y + t) - Φ (x + t) := by
  have h := mul_measureReal_le_preimage_sub measurableSet_Ioc (Ioc_subset_Iic_self) ht
    (S := Ioc x y)
  rwa [preimage_sub_Ioc, ← cdf_stdGaussian_sub_eq hxy, ← cdf_stdGaussian_sub_eq (by linarith)]
    at h

lemma mul_cdf_le_cdf_add {y : ℝ} (ht : 0 ≤ t) :
    rexp (-(t * y) - t ^ 2 / 2) * Φ y ≤ Φ (y + t) := by
  have h := mul_measureReal_le_preimage_sub measurableSet_Iic le_rfl ht (S := Iic y)
  rwa [preimage_sub_Iic, ← cdf_stdGaussian_eq_real, ← cdf_stdGaussian_eq_real] at h

/-- Chord inequality, right part: `Φ(z + t) − Φ(y + t) ≤ κ(y)(Φ(z) − Φ(y))` for `y ≤ z`. -/
lemma cdf_add_sub_le_mul_cdf_sub {y z : ℝ} (hyz : y ≤ z) (ht : 0 ≤ t) :
    Φ (z + t) - Φ (y + t) ≤ rexp (-(t * y) - t ^ 2 / 2) * (Φ z - Φ y) := by
  have h := measureReal_preimage_sub_le_mul measurableSet_Ioc (fun x hx => mem_Ici.2 hx.1.le) ht
    (S := Ioc y z)
  rwa [preimage_sub_Ioc, ← cdf_stdGaussian_sub_eq hyz, ← cdf_stdGaussian_sub_eq (by linarith)]
    at h

lemma one_sub_cdf_add_le_mul {y : ℝ} (ht : 0 ≤ t) :
    1 - Φ (y + t) ≤ rexp (-(t * y) - t ^ 2 / 2) * (1 - Φ y) := by
  have h := measureReal_preimage_sub_le_mul measurableSet_Ioi Ioi_subset_Ici_self ht (S := Ioi y)
  rwa [preimage_sub_Ioi, gaussianReal_zero_one_real_Ioi, gaussianReal_zero_one_real_Ioi] at h

lemma exp_neg_mul_anti {x y : ℝ} (hxy : x ≤ y) (ht : 0 ≤ t) :
    rexp (-(t * y) - t ^ 2 / 2) ≤ rexp (-(t * x) - t ^ 2 / 2) :=
  exp_le_exp.2 (by nlinarith)

/-- **Subadditivity of the Gaussian profile** in `Φ`-coordinates: for `t ≥ 0`, if
`Φ(c) ≤ Φ(a) + Φ(b)` then `Φ(c + t) ≤ Φ(a + t) + Φ(b + t)`. -/
lemma cdf_add_le_add_of_cdf_le_add {a b c : ℝ} (ht : 0 ≤ t) (h : Φ c ≤ Φ a + Φ b) :
    Φ (c + t) ≤ Φ (a + t) + Φ (b + t) := by
  wlog hab : a ≤ b generalizing a b
  · have := this (by linarith) (le_of_not_ge hab)
    linarith
  rcases le_or_gt c b with hcb | hbc
  · have := monotone_cdf (gaussianReal 0 1) (by linarith : c + t ≤ b + t)
    linarith [cdf_nonneg (gaussianReal 0 1) (a + t)]
  · have h1 := cdf_add_sub_le_mul_cdf_sub hbc.le ht
    have h2 := mul_cdf_le_cdf_add (y := a) ht
    have h3 := exp_neg_mul_anti hab ht
    have h4 : Φ c - Φ b ≤ Φ a := by linarith
    have h5 : rexp (-(t * b) - t ^ 2 / 2) * (Φ c - Φ b) ≤ rexp (-(t * b) - t ^ 2 / 2) * Φ a :=
      mul_le_mul_of_nonneg_left h4 (exp_pos _).le
    have h6 : rexp (-(t * b) - t ^ 2 / 2) * Φ a ≤ rexp (-(t * a) - t ^ 2 / 2) * Φ a :=
      mul_le_mul_of_nonneg_right h3 (cdf_nonneg _ _)
    linarith

/-- **The profile of an interval** in `Φ`-coordinates: for `t ≥ 0`, if
`Φ(c) ≤ Φ(a) + Φ(b) − 1` then `Φ(c + t) ≤ Φ(a + t) + Φ(b + t) − 1`. -/
lemma cdf_add_le_add_sub_one {a b c : ℝ} (ht : 0 ≤ t) (h : Φ c ≤ Φ a + Φ b - 1) :
    Φ (c + t) ≤ Φ (a + t) + Φ (b + t) - 1 := by
  wlog hab : a ≤ b generalizing a b
  · have := this (by linarith) (le_of_not_ge hab)
    linarith
  have hca : c ≤ a := by
    by_contra hlt
    have := monotone_cdf (gaussianReal 0 1) (le_of_not_ge hlt)
    linarith [cdf_stdGaussian_lt_one b]
  have h1 := mul_cdf_sub_le_cdf_add_sub hca ht
  have h2 := one_sub_cdf_add_le_mul (y := b) ht
  have h3 := exp_neg_mul_anti hab ht
  have h4 : 1 - Φ b ≤ Φ a - Φ c := by linarith
  have h5 : rexp (-(t * b) - t ^ 2 / 2) * (1 - Φ b) ≤ rexp (-(t * a) - t ^ 2 / 2) * (1 - Φ b) :=
    mul_le_mul_of_nonneg_right h3 (by linarith [cdf_le_one (gaussianReal 0 1) b])
  have h6 : rexp (-(t * a) - t ^ 2 / 2) * (1 - Φ b) ≤ rexp (-(t * a) - t ^ 2 / 2) * (Φ a - Φ c) :=
    mul_le_mul_of_nonneg_left h4 (exp_pos _).le
  linarith

/-- Every `q ∈ (0, 1)` is a value of `Φ`. -/
lemma exists_cdf_stdGaussian_eq {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : ∃ x, Φ x = q := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds h1)).exists
  have := intermediate_value_univ a b continuous_cdf_stdGaussian
  exact this ⟨ha.le, hb.le⟩

/-- **Sums of profiles.** Let `qᵢ, eᵢ ≥ 0` (`i ∈ s`) be such that `Φ(c) ≤ qᵢ` implies
`Φ(c + t) ≤ eᵢ`. Then `Φ(c) ≤ ∑ qᵢ` implies `Φ(c + t) ≤ ∑ eᵢ`. -/
lemma cdf_add_le_sum {ι : Type*} [DecidableEq ι] (ht : 0 ≤ t) (q e : ι → ℝ) (s : Finset ι)
    (hq : ∀ i ∈ s, 0 ≤ q i) (he : ∀ i ∈ s, 0 ≤ e i)
    (hqe : ∀ i ∈ s, ∀ c, Φ c ≤ q i → Φ (c + t) ≤ e i) :
    ∀ c, Φ c ≤ ∑ i ∈ s, q i → Φ (c + t) ≤ ∑ i ∈ s, e i := by
  induction s using Finset.induction_on with
  | empty =>
    intro c hc
    simp only [Finset.sum_empty] at hc
    exact absurd hc (not_le.2 (cdf_stdGaussian_pos c))
  | insert i s hi ih =>
    intro c hc
    rw [Finset.sum_insert hi] at hc ⊢
    have hE : 0 ≤ ∑ j ∈ s, e j :=
      Finset.sum_nonneg fun j hj => he j (Finset.mem_insert_of_mem hj)
    have hei : 0 ≤ e i := he i (Finset.mem_insert_self i s)
    have ih' := ih (fun j hj => hq j (Finset.mem_insert_of_mem hj))
      (fun j hj => he j (Finset.mem_insert_of_mem hj))
      (fun j hj => hqe j (Finset.mem_insert_of_mem hj))
    by_cases h1 : Φ c ≤ q i
    · linarith [hqe i (Finset.mem_insert_self i s) c h1]
    by_cases h2 : Φ c ≤ ∑ j ∈ s, q j
    · linarith [ih' c h2]
    push Not at h1 h2
    have hc1 := cdf_stdGaussian_lt_one c
    obtain ⟨a, ha⟩ := exists_cdf_stdGaussian_eq (q := q i) (by linarith) (by linarith)
    obtain ⟨b, hb⟩ := exists_cdf_stdGaussian_eq (q := ∑ j ∈ s, q j) (by linarith) (by linarith)
    have := cdf_add_le_add_of_cdf_le_add (a := a) (b := b) (c := c) ht (by rw [ha, hb]; exact hc)
    linarith [hqe i (Finset.mem_insert_self i s) a ha.le, ih' b hb.le]

/-- The open `t`-enlargement of `[a, b]` is `(a − t, b + t)`. -/
lemma thickening_Icc {a b : ℝ} (hab : a ≤ b) (ht : 0 < t) :
    thickening t (Icc a b) = Ioo (a - t) (b + t) := by
  ext x
  simp only [mem_thickening_iff, mem_Icc, mem_Ioo, Real.dist_eq]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, hd⟩
    rw [abs_lt] at hd
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge x a with hxa | hxa
    · exact ⟨a, ⟨le_rfl, hab⟩, by rw [abs_lt]; constructor <;> linarith⟩
    rcases le_or_gt x b with hxb | hxb
    · exact ⟨x, ⟨hxa, hxb⟩, by simpa using ht⟩
    · exact ⟨b, ⟨hab, le_rfl⟩, by rw [abs_lt]; constructor <;> linarith⟩

/-- **One interval.** For `a ≤ b` and `t > 0`, `Φ(c) ≤ γ[a, b]` implies
`Φ(c + t) ≤ γ(a − t, b + t)`. -/
lemma cdf_add_le_measureReal_Ioo {a b c : ℝ} (hab : a ≤ b) (ht : 0 < t)
    (hc : Φ c ≤ (gaussianReal 0 1).real (Icc a b)) :
    Φ (c + t) ≤ (gaussianReal 0 1).real (Ioo (a - t) (b + t)) := by
  have hIcc : (gaussianReal 0 1).real (Icc a b) = Φ b + Φ (-a) - 1 := by
    rw [measureReal_congr (Ioc_ae_eq_Icc' (gaussianReal_zero_one_singleton a)).symm,
      ← cdf_stdGaussian_sub_eq hab, cdf_stdGaussian_neg]
    ring
  have hIoo : (gaussianReal 0 1).real (Ioo (a - t) (b + t)) = Φ (b + t) + Φ (-a + t) - 1 := by
    rw [measureReal_congr (Ioo_ae_eq_Ioc' (gaussianReal_zero_one_singleton (b + t))),
      ← cdf_stdGaussian_sub_eq (by linarith), show a - t = -(-a + t) by ring,
      cdf_stdGaussian_neg]
    ring
  rw [hIcc] at hc
  rw [hIoo]
  exact cdf_add_le_add_sub_one ht.le hc

/-- If the `t`-enlargements of `[p₁, p₂]` and `[q₁, q₂]` meet, the enlargement of their convex
hull is the union of the two enlargements. -/
lemma mem_Ioo_hull {p q : ℝ × ℝ} {x : ℝ} (h1 : q.1 < p.2 + 2 * t) (h2 : p.1 < q.2 + 2 * t)
    (hx : x ∈ Ioo (min p.1 q.1 - t) (max p.2 q.2 + t)) :
    x ∈ Ioo (p.1 - t) (p.2 + t) ∨ x ∈ Ioo (q.1 - t) (q.2 + t) := by
  obtain ⟨hx1, hx2⟩ := hx
  by_cases hA : p.1 - t < x ∧ x < p.2 + t
  · exact Or.inl hA
  right
  rw [not_and_or, not_lt, not_lt] at hA
  constructor
  · by_contra hq1
    push Not at hq1
    have : p.1 - t < x := by
      rcases min_cases p.1 q.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hx1 <;> linarith
    rcases hA with h | h <;> linarith
  · by_contra hq2
    push Not at hq2
    have : x < p.2 + t := by
      rcases max_cases p.2 q.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hx2 <;> linarith
    rcases hA with h | h <;> linarith

/-- The union `⋃_{p ∈ s} [p₁, p₂]` of finitely many closed intervals. -/
def iUnionIcc (s : Finset (ℝ × ℝ)) : Set ℝ := ⋃ p ∈ s, Icc p.1 p.2

/-- **Finite unions of intervals.** For `t > 0` and finitely many nonempty closed intervals with
union `J`, `Φ(c) ≤ γ(J)` implies `Φ(c + t) ≤ γ(Jᵗ)`. Intervals whose `t`-enlargements meet are
merged into their convex hull, which leaves `Jᵗ` unchanged and does not decrease `γ(J)`; when
all enlargements are disjoint, `cdf_add_le_sum` and `cdf_add_le_measureReal_Ioo` apply. -/
theorem cdf_add_le_measureReal_thickening_iUnionIcc (ht : 0 < t) :
    ∀ (n : ℕ) (s : Finset (ℝ × ℝ)), s.card = n → (∀ p ∈ s, p.1 ≤ p.2) → ∀ c,
      Φ c ≤ (gaussianReal 0 1).real (iUnionIcc s) →
      Φ (c + t) ≤ (gaussianReal 0 1).real (thickening t (iUnionIcc s)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs hne c hc
  have hth : thickening t (iUnionIcc s) = ⋃ p ∈ s, Ioo (p.1 - t) (p.2 + t) := by
    simp only [iUnionIcc, thickening_iUnion]
    exact iUnion₂_congr fun p hp => thickening_Icc (hne p hp) ht
  by_cases hfar : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 + 2 * t ≤ q.1 ∨ q.2 + 2 * t ≤ p.1
  · -- all enlargements disjoint
    have hdisj : (s : Set (ℝ × ℝ)).PairwiseDisjoint fun p => Ioo (p.1 - t) (p.2 + t) := by
      intro p hp q hq hpq
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hx'
      rcases hfar p hp q hq hpq with h | h
      · linarith [hx.2, hx'.1]
      · linarith [hx.1, hx'.2]
    have hdisj' : (s : Set (ℝ × ℝ)).PairwiseDisjoint fun p => Icc p.1 p.2 := by
      intro p hp q hq hpq
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hx'
      rcases hfar p hp q hq hpq with h | h
      · linarith [hx.2, hx'.1]
      · linarith [hx.1, hx'.2]
    rw [hth, measureReal_biUnion_finset hdisj (fun p _ => measurableSet_Ioo)]
    rw [iUnionIcc, measureReal_biUnion_finset hdisj' (fun p _ => measurableSet_Icc)] at hc
    exact cdf_add_le_sum ht.le _ _ s (fun p _ => measureReal_nonneg)
      (fun p _ => measureReal_nonneg)
      (fun p hp c hc => cdf_add_le_measureReal_Ioo (hne p hp) ht hc) c hc
  · -- merge two intervals whose enlargements meet
    push Not at hfar
    obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := hfar
    set r : ℝ × ℝ := (min p.1 q.1, max p.2 q.2) with hr
    set s' := insert r ((s.erase p).erase q) with hs'
    have hcard : s'.card < n := by
      have hq' : q ∈ s.erase p := Finset.mem_erase.2 ⟨hpq.symm, hq⟩
      have := Finset.card_insert_le r ((s.erase p).erase q)
      rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp] at this
      rw [hs']
      have hpos : 2 ≤ s.card := by
        have : ({p, q} : Finset (ℝ × ℝ)) ⊆ s := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 := Finset.card_le_card this
        rwa [Finset.card_pair hpq] at h2
      omega
    have hne' : ∀ x ∈ s', x.1 ≤ x.2 := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact (min_le_left _ _).trans ((hne p hp).trans (le_max_left _ _))
      · exact hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    have hsub : iUnionIcc s ⊆ iUnionIcc s' := by
      intro x hx
      simp only [iUnionIcc, mem_iUnion, exists_prop] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      by_cases hyp : y = p
      · subst hyp
        exact ⟨r, Finset.mem_insert_self _ _, ⟨(min_le_left _ _).trans hxy.1,
          hxy.2.trans (le_max_left _ _)⟩⟩
      by_cases hyq : y = q
      · subst hyq
        exact ⟨r, Finset.mem_insert_self _ _, ⟨(min_le_right _ _).trans hxy.1,
          hxy.2.trans (le_max_right _ _)⟩⟩
      exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hyq,
        Finset.mem_erase.2 ⟨hyp, hy⟩⟩), hxy⟩
    have hth' : thickening t (iUnionIcc s') = thickening t (iUnionIcc s) := by
      refine le_antisymm ?_ (thickening_subset_of_subset t hsub)
      rw [hth]
      simp only [iUnionIcc, thickening_iUnion]
      intro x hx
      simp only [mem_iUnion, exists_prop] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rw [thickening_Icc (hne' _ (Finset.mem_insert_self _ _)) ht] at hxy
        rcases mem_Ioo_hull h1 h2 hxy with hx | hx
        · exact ⟨p, hp, hx⟩
        · exact ⟨q, hq, hx⟩
      · exact ⟨y, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy), by
          rwa [thickening_Icc (hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))) ht]
            at hxy⟩
    rw [← hth']
    exact ih _ hcard s' rfl hne' c (hc.trans (measureReal_mono hsub))

/-- **The Gaussian isoperimetric inequality on the line** for `N(0, 1)`: for a Borel set
`A ⊆ ℝ`, `t > 0` and `Φ(a) ≤ γ(A)`, `Φ(a + t) ≤ γ(Aᵗ)`. Inner regularity reduces `A` to a compact
set, which is covered by finitely many short closed intervals centered in it
(`cdf_add_le_measureReal_thickening_iUnionIcc`). -/
theorem cdf_add_le_gaussianReal_thickening {A : Set ℝ} (hA : MeasurableSet A) {a t : ℝ}
    (ht : 0 < t) (ha : Φ a ≤ (gaussianReal 0 1).real A) :
    Φ (a + t) ≤ (gaussianReal 0 1).real (thickening t A) := by
  classical
  have key : ∀ ε, 0 < ε → ε < t →
      Φ (a - ε + (t - ε)) ≤ (gaussianReal 0 1).real (thickening t A) := by
    intro ε hε hεt
    have hlt : ENNReal.ofReal (Φ (a - ε)) < gaussianReal 0 1 A := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) A)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by
        rw [← measureReal_def]; exact (cdf_stdGaussian_pos _).trans_le ha)).2
        ((cdf_stdGaussian_lt_cdf (by linarith)).trans_le ha)
    obtain ⟨K, hKA, hK, hKμ⟩ := hA.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hlt
    obtain ⟨S, hSK, hcover⟩ := hK.elim_nhds_subcover (fun x => Icc (x - ε / 2) (x + ε / 2))
      (fun x _ => Icc_mem_nhds (by linarith) (by linarith))
    set s : Finset (ℝ × ℝ) := S.image fun x => (x - ε / 2, x + ε / 2) with hs
    have hne : ∀ p ∈ s, p.1 ≤ p.2 := by
      intro p hp
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
      dsimp only
      linarith
    have hKJ : K ⊆ iUnionIcc s := by
      intro y hy
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcover hy)
      exact mem_iUnion₂.2 ⟨(x - ε / 2, x + ε / 2), Finset.mem_image_of_mem _ hx, hyx⟩
    have hJA : thickening (t - ε) (iUnionIcc s) ⊆ thickening t A := by
      intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.1 hz
      obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      refine mem_thickening_iff.2 ⟨x, hKA (hSK x hx), ?_⟩
      have h1 : dist y x ≤ ε / 2 := by
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [hyp.1, hyp.2]
      linarith [dist_triangle z y x]
    have hc : Φ (a - ε) ≤ (gaussianReal 0 1).real (iUnionIcc s) :=
      ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hKμ.le).trans
        (measureReal_mono hKJ)
    exact (cdf_add_le_measureReal_thickening_iUnionIcc (by linarith : 0 < t - ε) _ s rfl hne _
      hc).trans (measureReal_mono hJA)
  have hcont : Tendsto (fun ε => Φ (a - ε + (t - ε))) (𝓝[>] 0) (𝓝 (Φ (a + t))) := by
    have hc : Continuous fun ε : ℝ => Φ (a - ε + (t - ε)) :=
      continuous_cdf_stdGaussian.comp (by fun_prop)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  refine le_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with ε hε using key ε hε.1 hε.2

/-- `N(0, I_ℝ)` is `N(0, 1)`. -/
lemma stdGaussian_real : stdGaussian ℝ = gaussianReal 0 1 := by
  have h := GaussianConcentrationSharp.map_inner_stdGaussian (E := ℝ) (e := 1) norm_one
  have hid : (fun u : ℝ => ⟪(1 : ℝ), u⟫_ℝ) = id := by
    funext u
    simp
  rwa [hid, Measure.map_id] at h

/-- **The Gaussian isoperimetric inequality holds on `ℝ`** (vdV&W (2023), Corollary A.2.12,
p. 611, for `d = 1`), proved from the density-ratio property `φ(s + t)/φ(s) = e^{−ts − t²/2}`
(decreasing in `s` for `t ≥ 0`) without the Ehrhard inequality. -/
theorem gaussianIsoperimetricInequality_real : GaussianIsoperimetricInequality ℝ := by
  intro A hA a t ht ha
  rw [stdGaussian_real] at ha ⊢
  exact cdf_add_le_gaussianReal_thickening hA ht ha

end Line

/-- The isoperimetric inequality on `ℝ¹ = EuclideanSpace ℝ (Fin 1)`. -/
theorem gaussianIsoperimetricInequality_euclideanSpace_fin_one :
    GaussianIsoperimetricInequality (EuclideanSpace ℝ (Fin 1)) :=
  gaussianIsoperimetricInequality_real.of_linearIsometryEquiv
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr

/-! ### Non-vacuity -/

section Examples

/-- `0` is a median of `N(0, 1)`: `P(Z ≤ 0) = 1/2`. -/
lemma gaussianReal_zero_one_Iic_zero : gaussianReal 0 1 (Iic 0) = 2⁻¹ := by
  rw [← ofReal_cdf, cdf_stdGaussian_zero, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- `P(Z ≥ 0) = 1/2`. -/
lemma gaussianReal_zero_one_Ici_zero : gaussianReal 0 1 (Ici 0) = 2⁻¹ := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    gaussianReal_zero_one_real_Ici, cdf_stdGaussian_zero, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- **Lemma A.2.2, first inequality, with no hypothesis, on the line**: for the nonlinear
`1`-Lipschitz function `F(x) = max(0, x)` of `Z ~ N(0, 1)`, whose median is `0`,
`P(F(Z) ≥ t) ≤ ½ exp(−t²/2)` for `t > 0`. -/
example {t : ℝ} (ht : 0 < t) :
    stdGaussian ℝ {x | 0 + t ≤ max 0 x} ≤ ENNReal.ofReal (2⁻¹ * rexp (-(t ^ 2 / (2 * 1 ^ 2)))) := by
  have hm : 2⁻¹ ≤ stdGaussian ℝ {x | max 0 x ≤ 0} := by
    have hset : {x : ℝ | max 0 x ≤ 0} = Iic 0 := by ext x; simp
    rw [hset, stdGaussian_real, gaussianReal_zero_one_Iic_zero]
  have h := measure_le_sub_median_le_half_exp_of_lipschitzWith
    gaussianIsoperimetricInequality_real (LipschitzWith.id.const_max 0) hm ht
  simpa using h

/-- The median of `max(0, Z)` is unique, with no hypothesis. -/
example {m : ℝ} (hm₁ : 2⁻¹ ≤ stdGaussian ℝ {x | max 0 x ≤ m})
    (hm₂ : 2⁻¹ ≤ stdGaussian ℝ {x | m ≤ max 0 x}) : m = 0 := by
  have h0₁ : 2⁻¹ ≤ stdGaussian ℝ {x | max 0 x ≤ 0} := by
    have hset : {x : ℝ | max 0 x ≤ 0} = Iic 0 := by ext x; simp
    rw [hset, stdGaussian_real, gaussianReal_zero_one_Iic_zero]
  have h0₂ : 2⁻¹ ≤ stdGaussian ℝ {x | 0 ≤ max 0 x} := by
    have hset : {x : ℝ | 0 ≤ max 0 x} = univ := by ext x; simp
    rw [hset, measure_univ]
    norm_num
  exact median_unique_of_lipschitzWith gaussianIsoperimetricInequality_real
    (LipschitzWith.id.const_max 0) hm₁ hm₂ h0₁ h0₂

/-- Corollary A.2.12 in the book's form holds on the line with no hypothesis: if
`γ(A) ≥ γ(−∞, r]` then `γ(Aᵗ) ≥ γ(−∞, r + t)`. -/
example {A : Set ℝ} (hA : MeasurableSet A) (r : ℝ)
    (hle : (stdGaussian ℝ).real {x | ⟪x, (1 : ℝ)⟫_ℝ ≤ r} ≤ (stdGaussian ℝ).real A) {t : ℝ}
    (ht : 0 < t) :
    (stdGaussian ℝ).real (thickening t {x | ⟪x, (1 : ℝ)⟫_ℝ ≤ r})
      ≤ (stdGaussian ℝ).real (thickening t A) :=
  gaussianIsoperimetricInequality_real.halfSpace hA 1 r hle ht

/-- **Proposition A.2.1, first inequality**, applied to the process `Xₜ(ω) = ω` on `ℕ` under
`N(0, 1)`, whose supremum `ω` has median `0`; the hypotheses other than the isoperimetric
inequality hold with `σ = 1`. -/
example (hiso : GaussianIsoperimetricInequalityEuclidean) {u : ℝ} (hu : 0 < u) :
    gaussianReal 0 1 {ω | u ≤ |(⨆ _ : ℕ, ω) - 0|}
      ≤ ENNReal.ofReal (rexp (-(u ^ 2 / (2 * 1 ^ 2)))) := by
  refine measure_le_abs_iSup_sub_median_le_exp hiso BorellTIS.isGaussianProcess_const_id
    BorellTIS.variance_const_id_le (ae_of_all _ fun ω => by simp) ?_ ?_ hu
  · simp only [ciSup_const]
    exact gaussianReal_zero_one_Iic_zero.ge
  · simp only [ciSup_const]
    exact gaussianReal_zero_one_Ici_zero.ge

/-- The finite-index step holds with no hypothesis for one coordinate: the maximum of the
one-point process `X(ω) = ω` has isoperimetric concentration with constant `1`. -/
example : HasIsoperimetricConcentration
    ((gaussianReal 0 1).map fun ω => ⨆ _ : Fin 1, ω) |1| :=
  hasIsoperimetricConcentration_map_iSup_of_finite
    gaussianIsoperimetricInequality_euclideanSpace_fin_one
    (BorellTIS.isGaussianProcess_const_id.comp_right (fun _ : Fin 1 => (0 : ℕ)))
    (fun _ => BorellTIS.variance_const_id_le 0)

/-- **Proposition A.2.1, first inequality, with no hypothesis, for a one-point index set**:
for `X(ω) = ω` under `N(0, 1)` (median `0`), `P(|maxᵢ Xᵢ − 0| ≥ u) ≤ exp(−u²/2)` for `u > 0`. -/
example {u : ℝ} (hu : 0 < u) :
    gaussianReal 0 1 {ω | u ≤ |(⨆ _ : Fin 1, ω) - 0|}
      ≤ ENNReal.ofReal (rexp (-(u ^ 2 / (2 * |(1 : ℝ)| ^ 2)))) := by
  have h : HasIsoperimetricConcentration
      ((gaussianReal 0 1).map fun ω => ⨆ _ : Fin 1, ω) |1| :=
    hasIsoperimetricConcentration_map_iSup_of_finite
      gaussianIsoperimetricInequality_euclideanSpace_fin_one
      (BorellTIS.isGaussianProcess_const_id.comp_right (fun _ : Fin 1 => (0 : ℕ)))
      (fun _ => BorellTIS.variance_const_id_le 0)
  refine h.measure_le_abs_sub_le_exp (by fun_prop) (abs_nonneg 1) ?_ ?_ hu
  · simp only [ciSup_const]
    exact gaussianReal_zero_one_Iic_zero.ge
  · simp only [ciSup_const]
    exact gaussianReal_zero_one_Ici_zero.ge

/-- `|Z|` has a positive median `m = Φ⁻¹(3/4)` under `N(0, 1)`. -/
lemma exists_median_abs_gaussianReal : ∃ m : ℝ, 0 < m ∧
    2⁻¹ ≤ gaussianReal 0 1 {x | |x| ≤ m} ∧ 2⁻¹ ≤ gaussianReal 0 1 {x | m ≤ |x|} := by
  obtain ⟨m, hm⟩ := exists_cdf_stdGaussian_eq (q := 3 / 4) (by norm_num) (by norm_num)
  have hm0 : 0 < m := by
    by_contra h
    push Not at h
    have := monotone_cdf (gaussianReal 0 1) h
    rw [hm, cdf_stdGaussian_zero] at this
    norm_num at this
  have hhalf : ENNReal.ofReal 2⁻¹ = 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  refine ⟨m, hm0, ?_, ?_⟩
  · have hset : {x : ℝ | |x| ≤ m} = Icc (-m) m := by ext x; simp [abs_le]
    have hreal : (gaussianReal 0 1).real (Icc (-m) m) = 2⁻¹ := by
      rw [measureReal_congr (Ioc_ae_eq_Icc' (gaussianReal_zero_one_singleton (-m))).symm,
        ← cdf_stdGaussian_sub_eq (by linarith), cdf_stdGaussian_neg, hm]
      norm_num
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hreal, hhalf]
  · have hset : {x : ℝ | m ≤ |x|} = Iic (-m) ∪ Ici m := by
      ext x; simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
      constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
    have hdisj : Disjoint (Iic (-m)) (Ici m) :=
      Set.disjoint_left.2 fun x h1 h2 => by simp only [mem_Iic, mem_Ici] at h1 h2; linarith
    have hreal : (gaussianReal 0 1).real (Iic (-m) ∪ Ici m) = 2⁻¹ := by
      rw [measureReal_union hdisj measurableSet_Ici, ← cdf_stdGaussian_eq_real,
        gaussianReal_zero_one_real_Ici, cdf_stdGaussian_neg, hm]
      norm_num
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hreal, hhalf]

/-- **Lemma A.2.2, two-sided median form, with no hypothesis, on the line**: for `F(x) = |x|`
and its median `m > 0`, `P(| |Z| − m | ≥ t) ≤ exp(−t²/2)` for `t > 0`. -/
example : ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, 0 < t →
    stdGaussian ℝ {x | t ≤ |(|x|) - m|} ≤ ENNReal.ofReal (rexp (-(t ^ 2 / (2 * 1 ^ 2)))) := by
  obtain ⟨m, hm0, hm₁, hm₂⟩ := exists_median_abs_gaussianReal
  refine ⟨m, hm0, fun t ht => ?_⟩
  rw [← stdGaussian_real] at hm₁ hm₂
  have hL : LipschitzWith 1 (fun x : ℝ => |x|) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_abs_sub_abs_le_abs_sub x y
  have h := measure_le_abs_sub_median_le_exp_of_lipschitzWith (F := fun x : ℝ => |x|)
    gaussianIsoperimetricInequality_real hL hm₁ hm₂ ht
  simpa using h

/-- **Proposition A.2.1, first inequality, for `‖X‖`**, applied to the process `Xₜ(ω) = ω` on
`ℕ` under `N(0, 1)`, with `‖X‖ = |ω|` and its median `m > 0`; the hypotheses other than the
isoperimetric inequality hold with `σ = 1`. -/
example (hiso : GaussianIsoperimetricInequalityEuclidean) : ∃ m : ℝ, 0 < m ∧ ∀ u : ℝ, 0 < u →
    gaussianReal 0 1 {ω | u ≤ |(⨆ _ : ℕ, |ω|) - m|}
      ≤ ENNReal.ofReal (rexp (-(u ^ 2 / (2 * 1 ^ 2)))) := by
  obtain ⟨m, hm0, hm₁, hm₂⟩ := exists_median_abs_gaussianReal
  refine ⟨m, hm0, fun u hu => ?_⟩
  refine measure_le_abs_iSup_abs_sub_median_le_exp hiso BorellTIS.isGaussianProcess_const_id
    BorellTIS.variance_const_id_le (ae_of_all _ fun ω => by simp) ?_ ?_ hu
  · simpa only [ciSup_const] using hm₁
  · simpa only [ciSup_const] using hm₂

end Examples

end GaussianIsoperimetry
end EmpiricalProcess
