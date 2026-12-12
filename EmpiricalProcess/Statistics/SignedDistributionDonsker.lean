/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SurvivalDonsker
import EmpiricalProcess.Donsker.ConvexHullDonsker
import EmpiricalProcess.Donsker.Unions
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# Distribution functions of signed measures form a universal Donsker class

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
Example 2.10.4 (p. 282): the class of all functions `x ↦ μ(−∞, x]` with `μ` ranging over the
signed measures on `ℝᵏ` of total variation at most `1` is universally Donsker.

## Setting

For a finite index set `ι`, `ℝ^ι = ι → ℝ` carries the coordinatewise order, so
`(−∞, x] = Iic x = {y : y ≤ x}`. A signed measure `s` on `ℝ^ι` has the Jordan decomposition
`s = s⁺ − s⁻` and total variation `|s| = s⁺ + s⁻`. The empirical process is on the canonical
i.i.d. space, and "universally Donsker" means `P`-Donsker for every probability measure `P` on
`ℝ^ι`.

## Main results

* `distributionClass_eq_image`: the distribution functions `x ↦ ν(−∞, x]` of the measures of
  mass at most one are the survival functions `x ↦ ν'[x, ∞)` composed with the reflection
  `x ↦ −x` (`ν'` the image of `ν` under the reflection).
* `isDonsker_distributionClass`, `isDonskerL2_distributionClass`: these distribution functions
  form a universal Donsker class (VC-hull of the cells `[t, ∞)`, by reflection of the survival
  form `isDonsker_survivalClass`).
* `signedDistributionClass_subset_sconv`: every `x ↦ s(−∞, x]` with `|s|(ℝ^ι) ≤ 1` is
  `a F₁ − b F₂` with `F₁, F₂` distribution functions of measures of mass at most one and
  `a + b ≤ 1` (Jordan decomposition and normalization).
* `isDonsker_signedDistributionClass`, `isDonskerL2_signedDistributionClass`:
  **Example 2.10.4** in the book's form, in every dimension, from the finite symmetric convex
  hull theorem (`IsDonsker.sconv`, the finite-combination case of Theorem 2.10.3 (ii), p. 281).
* `measureReal_Iic_mem_signedDistributionClass`: the class contains the distribution function of
  every finite measure of mass at most one, in particular of every probability measure.

## Deviations from the book

* The book's argument places the class in the convex hull of the distribution functions of
  probability measures. That wording is inaccurate: for `s = −δ₀` the function
  `x ↦ s(−∞, x] = −1{0 ≤ x}` takes the value `−1`, so it is not in the convex hull of the
  `[0, 1]`-valued distribution functions (`neg_measureReal_Iic_mem_signedDistributionClass`
  shows it belongs to the class). The class lies in the *symmetric* convex hull `sconv`
  (combinations `∑ aᵢ fᵢ` with `∑ |aᵢ| ≤ 1`), and the book's Theorem 2.10.3 is stated for
  `sconv`, so its argument goes through in this form, which is the one used here. Measures of
  mass below one are allowed in the generating class (this avoids treating the zero measure
  separately).
* The book approximates a distribution function uniformly by finitely discrete ones (the
  classical Glivenko–Cantelli theorem); here pointwise approximation on a grid suffices, together
  with an explicit countable pointwise-and-`L₂(P)` dense subclass for measurability.
* The case `k = 1` is also `isDonsker_signedCdfClass` in
  `EmpiricalProcess.Donsker.ConvexHullDonsker` (class `signedCdfClass`), proved there by
  bracketing.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Symmetric convex hulls along a map -/

section Comp

variable {α β : Type*}

/-- Composing a member of the symmetric convex hull of the indicators of `𝒞` with a map `T`
gives a member of the symmetric convex hull of the indicators of the preimages `T⁻¹ C`. -/
theorem comp_mem_sconv_indicatorClass_preimage {𝒞 : Set (Set α)} (T : β → α) {h : α → ℝ}
    (hh : h ∈ sconv (indicatorClass 𝒞)) :
    h ∘ T ∈ sconv (indicatorClass (preimage T '' 𝒞)) := by
  obtain ⟨m, a, f, hf, ha, rfl⟩ := hh
  refine ⟨m, a, fun i => f i ∘ T, fun i => ?_, ha, ?_⟩
  · obtain ⟨C, hC, hfC⟩ := hf i
    refine ⟨T ⁻¹' C, ⟨C, hC, rfl⟩, ?_⟩
    show (T ⁻¹' C).indicator 1 = f i ∘ T
    rw [← hfC]
    funext y
    by_cases hy : T y ∈ C <;> simp [hy]
  · funext y
    simp [Finset.sum_apply]

end Comp

/-! ### Distribution functions of measures -/

section DistributionClass

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- In an ordered additive group, `(−·)⁻¹ [−x, ∞) = (−∞, x]`. -/
theorem preimage_neg_Ici_neg_eq_Iic {α : Type*} [AddCommGroup α] [PartialOrder α]
    [IsOrderedAddMonoid α] (x : α) : Neg.neg ⁻¹' Ici (-x) = Iic x := by
  ext y
  simp

omit [Fintype ι] in
/-- In an ordered additive group, `(−·)⁻¹ (−∞, x] = [−x, ∞)`. -/
theorem preimage_neg_Iic_eq_Ici_neg {α : Type*} [AddCommGroup α] [PartialOrder α]
    [IsOrderedAddMonoid α] (x : α) : Neg.neg ⁻¹' Iic x = Ici (-x) := by
  ext y
  simp only [mem_preimage, mem_Iic, mem_Ici]
  exact neg_le.symm

variable (ι) in
/-- **The multivariate distribution functions** `x ↦ ν{y : y ≤ x} = ν(−∞, x]` of the finite
measures `ν` on `ℝ^ι` of total mass at most one (coordinatewise order). -/
def distributionClass : Set ((ι → ℝ) → ℝ) :=
  {f | ∃ ν : Measure (ι → ℝ), IsFiniteMeasure ν ∧ ν univ ≤ 1 ∧ f = fun x => ν.real (Iic x)}

/-- The distribution functions are the reflected survival functions:
`ν(−∞, x] = (ν ∘ (−·)⁻¹)[−x, ∞)`. -/
theorem distributionClass_eq_image :
    distributionClass ι = (fun g => g ∘ Neg.neg) '' survivalClass ι := by
  ext f
  constructor
  · rintro ⟨ν, hν, hν1, rfl⟩
    refine ⟨fun x => (ν.map Neg.neg).real (Ici x), ⟨ν.map Neg.neg, inferInstance, ?_, rfl⟩, ?_⟩
    · rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ]; exact hν1
    · funext x
      simp only [Function.comp_apply]
      rw [map_measureReal_apply measurable_neg measurableSet_Ici, preimage_neg_Ici_neg_eq_Iic]
  · rintro ⟨_, ⟨ν, hν, hν1, rfl⟩, rfl⟩
    refine ⟨ν.map Neg.neg, inferInstance, ?_, ?_⟩
    · rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ]; exact hν1
    · funext x
      simp only [Function.comp_apply]
      rw [map_measureReal_apply measurable_neg measurableSet_Iic, preimage_neg_Iic_eq_Ici_neg]

theorem distributionClass_bounds {f : (ι → ℝ) → ℝ} (hf : f ∈ distributionClass ι)
    (x : ι → ℝ) : 0 ≤ f x ∧ f x ≤ 1 := by
  rw [distributionClass_eq_image] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  exact survivalClass_bounds hg (-x)

theorem measurable_of_mem_distributionClass {f : (ι → ℝ) → ℝ}
    (hf : f ∈ distributionClass ι) : Measurable f := by
  rw [distributionClass_eq_image] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  exact (measurable_of_mem_survivalClass hg).comp measurable_neg

/-- The cells `[t, ∞) = (−·)⁻¹ (−∞, −t]` of `ℝ^ι` form a VC-class. -/
theorem isVCClass_preimage_neg_range_Iic :
    IsVCClass (preimage (Neg.neg : (ι → ℝ) → ι → ℝ) '' range Iic) :=
  isVCClass_range_Iic_pi.preimage _

/-- Every distribution function is the pointwise limit of a sequence in the symmetric convex
hull of the indicators of the cells `[t, ∞)`. -/
theorem exists_tendsto_sconv_of_mem_distributionClass {f : (ι → ℝ) → ℝ}
    (hf : f ∈ distributionClass ι) : ∃ u : ℕ → (ι → ℝ) → ℝ,
      (∀ m, u m ∈ sconv (indicatorClass
        (preimage (Neg.neg : (ι → ℝ) → ι → ℝ) '' range Iic))) ∧
      ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (f x)) := by
  rw [distributionClass_eq_image] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  obtain ⟨u, hu, hlim⟩ := exists_tendsto_sconv_of_mem_survivalClass hg
  exact ⟨fun m => u m ∘ Neg.neg, fun m => comp_mem_sconv_indicatorClass_preimage _ (hu m),
    fun x => hlim (-x)⟩

variable [DecidableEq ι]

/-- **The distribution functions are pointwise separable** under every finite measure, with the
countable subclass of reflected grid survival functions. -/
theorem isPointwiseSeparable_distributionClass (P : Measure (ι → ℝ)) [IsFiniteMeasure P] :
    IsPointwiseSeparable P (distributionClass ι)
      ((fun g => g ∘ Neg.neg) '' survivalClassDense ι) := by
  refine isPointwiseSeparable_of_forall ?_ (countable_survivalClassDense.image _) ?_
  · rw [distributionClass_eq_image]
    exact image_mono inter_subset_left
  · intro f hf
    rw [distributionClass_eq_image] at hf
    obtain ⟨S, hS, rfl⟩ := hf
    obtain ⟨g, hg, hL, hp⟩ := exists_seq_survivalClassDense_tendsto (P.map Neg.neg) hS
    refine ⟨fun m => g m ∘ Neg.neg, fun m => ⟨g m, hg m, rfl⟩, ?_, fun z => hp (-z)⟩
    refine hL.congr fun m => ?_
    have hm : Measurable (g m - S) :=
      (measurable_of_mem_survivalClass (hg m).1).sub (measurable_of_mem_survivalClass hS)
    rw [eLpNorm_map_measure hm.aestronglyMeasurable measurable_neg.aemeasurable]
    rfl

omit [Fintype ι] [DecidableEq ι] in
theorem nonempty_distributionClass : Nonempty (distributionClass ι) :=
  ⟨⟨_, 0, inferInstance, by simp, rfl⟩⟩

/-- **The multivariate distribution functions form a universal Donsker class, `L₂(P)` form**:
for every probability measure `P` on `ℝ^ι`, the distribution functions `x ↦ ν(−∞, x]` of the
measures `ν` of mass at most one satisfy `IsDonskerL2 P`. -/
theorem isDonskerL2_distributionClass (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] :
    IsDonskerL2 P (distributionClass ι) :=
  isDonskerL2_of_tendsto_sconv_indicator isVCClass_preimage_neg_range_Iic
    (by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact measurableSet_Iic.preimage measurable_neg)
    (fun _ hf => exists_tendsto_sconv_of_mem_distributionClass hf)
    (isPointwiseSeparable_distributionClass P)

/-- **The multivariate distribution functions form a universal Donsker class**: for every
probability measure `P` on `ℝ^ι`, the distribution functions `x ↦ ν(−∞, x]` of the measures `ν`
of mass at most one form a `P`-Donsker class (the positive part of Example 2.10.4, p. 282). -/
theorem isDonsker_distributionClass (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] :
    IsDonsker P (distributionClass ι) :=
  have := nonempty_distributionClass (ι := ι)
  isDonsker_of_tendsto_sconv_indicator isVCClass_preimage_neg_range_Iic
    (by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact measurableSet_Iic.preimage measurable_neg)
    (fun _ hf => exists_tendsto_sconv_of_mem_distributionClass hf)
    (isPointwiseSeparable_distributionClass P)

end DistributionClass

/-! ### Signed measures -/

section Signed

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- **The distribution functions of signed measures** `x ↦ s(−∞, x] = s{y : y ≤ x}`, `s` a
signed measure on `ℝ^ι` with total variation `|s|(ℝ^ι) ≤ 1` (the class of Example 2.10.4,
p. 282). -/
def signedDistributionClass : Set ((ι → ℝ) → ℝ) :=
  {f | ∃ s : SignedMeasure (ι → ℝ), s.totalVariation univ ≤ 1 ∧ f = fun x => s (Iic x)}

omit [Fintype ι] in
/-- A finite measure with real total mass at most one has total mass at most one. -/
theorem measure_univ_le_one_of_measureReal {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν]
    (h : ν.real univ ≤ 1) : ν univ ≤ 1 := by
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_one.2 h

omit [Fintype ι] in
/-- The normalized distribution function `x ↦ ν(ℝ^ι)⁻¹ ν(−∞, x]` of a finite measure (zero for
the zero measure) is a distribution function of a measure of mass at most one, and
`ν(−∞, x] = ν(ℝ^ι) · ν(ℝ^ι)⁻¹ ν(−∞, x]`. -/
theorem normalized_mem_distributionClass (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν] :
    (fun x => (ν.real univ)⁻¹ * ν.real (Iic x)) ∈ distributionClass ι ∧
      ∀ x, ν.real (Iic x) = ν.real univ * ((ν.real univ)⁻¹ * ν.real (Iic x)) := by
  set a := ν.real univ with hadef
  have ha0 : 0 ≤ a⁻¹ := inv_nonneg.2 measureReal_nonneg
  set c : ℝ≥0 := a⁻¹.toNNReal with hcdef
  have hc : (c : ℝ) = a⁻¹ := Real.coe_toNNReal _ ha0
  have hreal : ∀ A, (c • ν).real A = a⁻¹ * ν.real A := fun A => by
    rw [measureReal_nnreal_smul_apply, hc]
  refine ⟨⟨c • ν, inferInstance, measure_univ_le_one_of_measureReal ?_, ?_⟩, fun x => ?_⟩
  · rw [hreal]
    rcases eq_or_ne a 0 with h | h
    · rw [h]; simp
    · rw [inv_mul_cancel₀ h]
  · funext x; rw [hreal]
  · rcases eq_or_ne a 0 with h | h
    · have : ν.real (Iic x) = 0 :=
        le_antisymm (h ▸ measureReal_mono (subset_univ _)) measureReal_nonneg
      rw [this, mul_zero, mul_zero]
    · rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- **The signed distribution functions lie in the symmetric convex hull of the distribution
functions**: by the Jordan decomposition `s = s⁺ − s⁻`, `|s| = s⁺ + s⁻`,
`s(−∞, x] = a F₁(x) − b F₂(x)` with `a = s⁺(ℝ^ι)`, `b = s⁻(ℝ^ι)`, `a + b ≤ 1` and `F₁, F₂` the
normalized distribution functions of `s⁺, s⁻`. -/
theorem signedDistributionClass_subset_sconv :
    signedDistributionClass ι ⊆ sconv (distributionClass ι) := by
  rintro _ ⟨s, hs, rfl⟩
  set j := s.toJordanDecomposition with hjdef
  have := j.posPart_finite
  have := j.negPart_finite
  have hab : j.posPart.real univ + j.negPart.real univ ≤ 1 := by
    have h1 : (s.totalVariation).real univ ≤ 1 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hs)
    rw [SignedMeasure.totalVariation, measureReal_add_apply] at h1
    exact h1
  obtain ⟨h1, e1⟩ := normalized_mem_distributionClass j.posPart
  obtain ⟨h2, e2⟩ := normalized_mem_distributionClass j.negPart
  have hs_apply : ∀ x : ι → ℝ, s (Iic x) = j.posPart.real (Iic x) - j.negPart.real (Iic x) :=
    fun x => by
      conv_lhs => rw [← s.toSignedMeasure_toJordanDecomposition]
      exact Measure.toSignedMeasure_sub_apply measurableSet_Iic
  refine ⟨2, ![j.posPart.real univ, -j.negPart.real univ],
    ![fun x => (j.posPart.real univ)⁻¹ * j.posPart.real (Iic x),
      fun x => (j.negPart.real univ)⁻¹ * j.negPart.real (Iic x)], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact h1
    · exact h2
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
    rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
    exact hab
  · funext x
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hs_apply]
    linear_combination e1 x - e2 x

/-- The class of Example 2.10.4 contains the distribution function of every finite measure of
mass at most one (in particular of every probability measure on `ℝ^ι`). -/
theorem measureReal_Iic_mem_signedDistributionClass (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν]
    (hν : ν univ ≤ 1) : (fun x => ν.real (Iic x)) ∈ signedDistributionClass ι := by
  set j : JordanDecomposition (ι → ℝ) := ⟨ν, 0, Measure.MutuallySingular.zero_right⟩ with hj
  have hjs : ν.toSignedMeasure = j.toSignedMeasure := by
    rw [hj, JordanDecomposition.toSignedMeasure]
    simp
  have hjd : ν.toSignedMeasure.toJordanDecomposition = j :=
    SignedMeasure.toJordanDecomposition_eq hjs
  refine ⟨ν.toSignedMeasure, ?_, ?_⟩
  · rw [SignedMeasure.totalVariation, hjd, hj]
    simpa using hν
  · funext x
    exact (Measure.toSignedMeasure_apply_measurable measurableSet_Iic).symm

omit [Fintype ι] in
/-- The class of Example 2.10.4 is closed under negation (`|−s| = |s|`). -/
theorem neg_mem_signedDistributionClass {f : (ι → ℝ) → ℝ} (hf : f ∈ signedDistributionClass ι) :
    (fun x => -f x) ∈ signedDistributionClass ι := by
  obtain ⟨s, hs, rfl⟩ := hf
  exact ⟨-s, by rwa [SignedMeasure.totalVariation_neg], rfl⟩

/-- The negated distribution function `x ↦ −ν(−∞, x]` of a measure of mass at most one is in
the class of Example 2.10.4; for `ν = δ₀` it is `−1{0 ≤ x}`, which takes the value `−1`. -/
theorem neg_measureReal_Iic_mem_signedDistributionClass (ν : Measure (ι → ℝ))
    [IsFiniteMeasure ν] (hν : ν univ ≤ 1) :
    (fun x => -ν.real (Iic x)) ∈ signedDistributionClass ι :=
  neg_mem_signedDistributionClass (measureReal_Iic_mem_signedDistributionClass ν hν)

theorem integrable_of_mem_distributionClass (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    {f : (ι → ℝ) → ℝ} (hf : f ∈ distributionClass ι) : Integrable f P :=
  Integrable.of_bound (measurable_of_mem_distributionClass hf).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_le]
      have := distributionClass_bounds hf x
      constructor <;> linarith [this.1, this.2])

variable [DecidableEq ι]

/-- **Example 2.10.4** (van der Vaart and Wellner 2023, p. 282), in the book's form and every
dimension: for every probability measure `P` on `ℝ^ι`, the class of the functions
`x ↦ s(−∞, x]`, `s` a signed measure on `ℝ^ι` of total variation at most one, is `P`-Donsker
(universally Donsker). The class lies in the finite symmetric convex hull of the distribution
functions of measures of mass at most one (`signedDistributionClass_subset_sconv`; the book's
"convex hull" is inaccurate, since `x ↦ −1{0 ≤ x}`, from `s = −δ₀`, is negative), which is
Donsker by `IsDonsker.sconv` (the finite case of Theorem 2.10.3 (ii), p. 281) and
`isDonsker_distributionClass`. -/
theorem isDonsker_signedDistributionClass (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] :
    IsDonsker P (signedDistributionClass ι) :=
  ((isDonsker_distributionClass P).sconv fun _ hf =>
    integrable_of_mem_distributionClass P hf).mono signedDistributionClass_subset_sconv

/-- **Example 2.10.4, `L₂(P)` form**: the class of Example 2.10.4 satisfies `IsDonskerL2 P` for
every probability measure `P` on `ℝ^ι`. -/
theorem isDonskerL2_signedDistributionClass (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] :
    IsDonskerL2 P (signedDistributionClass ι) :=
  ((isDonskerL2_distributionClass P).sconv (fun _ hf => measurable_of_mem_distributionClass hf)
    (integrable_const (1 : ℝ)) fun _ hf x => by
      rw [abs_le]
      have := distributionClass_bounds hf x
      constructor <;> linarith [this.1, this.2]).mono signedDistributionClass_subset_sconv

/-- **Non-vacuity of Example 2.10.4**: on `ℝ²` under the point mass at the origin, the class is
Donsker and contains the distribution function of the point mass at `(1, 1)` and the genuinely
signed function `x ↦ −δ₀(−∞, x]` (from `s = −δ₀`, total variation one). -/
example : IsDonsker (Measure.dirac (0 : Fin 2 → ℝ)) (signedDistributionClass (Fin 2)) ∧
    (fun x => (Measure.dirac (1 : Fin 2 → ℝ)).real (Iic x)) ∈ signedDistributionClass (Fin 2) ∧
    (fun x => -(Measure.dirac (0 : Fin 2 → ℝ)).real (Iic x)) ∈ signedDistributionClass (Fin 2) :=
  ⟨isDonsker_signedDistributionClass _,
    measureReal_Iic_mem_signedDistributionClass _ (by simp),
    neg_measureReal_Iic_mem_signedDistributionClass _ (by simp)⟩

end Signed

end EmpiricalProcess
