/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaSeriesCountable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage

/-!
# Series on finite or infinite countable coordinate sets

Bednorz and Latała, *On the boundedness of Bernoulli processes*, Ann. Math. 180
(2014), pp. 1167–1169, use square-summable coefficients on a countable coordinate
set. A fixed injection into the natural numbers gives one series interface for
finite, infinite and empty coordinate sets. Coefficients vanish off its range.

The actual product law is transported by restricting a full natural-number
sample. The dummy-filled lift used to define the series is not asserted to
preserve the full natural-number product law.
-/

namespace EmpiricalProcess.BednorzLatala

open Finset Real MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {I : Type*}

/-- Extension by zero along a fixed coordinate injection, for the countable
series convention of Bednorz–Latała (2014), pp. 1168–1169. -/
noncomputable def seriesZeroPad (e : I ↪ ℕ) (t : I → ℝ) : ℕ → ℝ :=
  Function.extend e t 0

private theorem seriesZeroPad_apply (e : I ↪ ℕ) (t : I → ℝ) (i : I) :
    seriesZeroPad e t (e i) = t i :=
  e.injective.extend_apply t 0 i

private theorem seriesZeroPad_of_not_mem (e : I ↪ ℕ) (t : I → ℝ) {n : ℕ}
    (hn : n ∉ Set.range e) : seriesZeroPad e t n = 0 :=
  Function.extend_apply' (f := e) t 0 n hn

private theorem seriesZeroPad_sq (e : I ↪ ℕ) (t : I → ℝ) :
    (fun n ↦ seriesZeroPad e t n ^ 2) = seriesZeroPad e (fun i ↦ t i ^ 2) := by
  classical
  funext n
  by_cases hn : ∃ i, e i = n
  · obtain ⟨i, rfl⟩ := hn
    simp only [seriesZeroPad_apply]
  · simp only [seriesZeroPad_of_not_mem e _ hn, zero_pow (by decide : 2 ≠ 0)]

/-- Zero extension preserves square summability, including a finite or empty
coordinate set. This implements the ℓ² convention in Bednorz–Latała (2014), p. 1168. -/
theorem summable_seriesZeroPad_sq (e : I ↪ ℕ) (t : I → ℝ) :
    Summable (fun n ↦ seriesZeroPad e t n ^ 2) ↔ Summable (fun i ↦ t i ^ 2) := by
  rw [seriesZeroPad_sq]
  exact summable_extend_zero e.injective

/-- Zero extension preserves the square sum in the ℓ² convention of
Bednorz–Latała (2014), p. 1168. No absolute summability of `t` is required. -/
theorem tsum_seriesZeroPad_sq (e : I ↪ ℕ) (t : I → ℝ) :
    ∑' n, seriesZeroPad e t n ^ 2 = ∑' i, t i ^ 2 := by
  rw [seriesZeroPad_sq]
  exact tsum_extend_zero e.injective _

private theorem measurePreserving_restrict {B : Type*} [MeasurableSpace B]
    (ν : Measure B) [IsProbabilityMeasure ν] (e : I ↪ ℕ) :
    MeasurePreserving (fun ω : ℕ → B ↦ ω ∘ e) (Measure.infinitePi fun _ : ℕ ↦ ν)
      (Measure.infinitePi fun _ : I ↦ ν) := by
  refine ⟨measurable_pi_iff.2 (fun i ↦ measurable_pi_apply (e i)), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj e.injective

/-- Restriction along an injection carries the actual i.i.d. sign law to the
native coordinate law of Bednorz–Latała (2014), p. 1168, also for finite or empty `I`. -/
theorem measurePreserving_restrict_sign (e : I ↪ ℕ) :
    MeasurePreserving (fun ω : ℕ → Bool ↦ ω ∘ e) signSeqMeasure
      (signFamilyMeasure I) :=
  measurePreserving_restrict boolUniform e

/-- Restriction along an injection carries the actual i.i.d. Gaussian law to
the native coordinate law of Bednorz–Latała (2014), pp. 1167–1168. -/
theorem measurePreserving_restrict_gauss (e : I ↪ ℕ) :
    MeasurePreserving (fun ω : ℕ → ℝ ↦ ω ∘ e) GeometricBorell.gaussianSeq
      (gaussFamilyMeasure I) :=
  measurePreserving_restrict (gaussianReal 0 1) e

/-- The Bernoulli series on its native product space, ordered by a fixed
injection. This includes finite and empty coordinate sets in the countable
series convention of Bednorz–Latała (2014), p. 1168. -/
noncomputable def signSeriesOn (e : I ↪ ℕ) (t : I → ℝ) (ω : I → Bool) : ℝ :=
  signSeries (seriesZeroPad e t) (Function.extend e ω (fun _ ↦ false))

/-- The Gaussian series on its native product space, ordered by a fixed
injection, following Bednorz–Latała (2014), pp. 1167–1168. -/
noncomputable def gaussSeriesOn (e : I ↪ ℕ) (t : I → ℝ) (ω : I → ℝ) : ℝ :=
  gaussSeries (seriesZeroPad e t) (Function.extend e ω 0)

private theorem zeroPad_mul_extend {B : Type*} (e : I ↪ ℕ) (t : I → ℝ)
    (ω : ℕ → B) (dummy : ℕ → B) (φ : B → ℝ) (n : ℕ) :
    seriesZeroPad e t n * φ (Function.extend e (ω ∘ e) dummy n) =
      seriesZeroPad e t n * φ (ω n) := by
  classical
  by_cases hn : ∃ i, e i = n
  · obtain ⟨i, rfl⟩ := hn
    rw [e.injective.extend_apply]
    rfl
  · simp only [seriesZeroPad_of_not_mem e t hn, zero_mul]

private theorem partialSignSum_restrict (e : I ↪ ℕ) (t : I → ℝ)
    (ω : ℕ → Bool) (N : ℕ) :
    partialSignSum (seriesZeroPad e t) N
      (Function.extend e (ω ∘ e) (fun _ ↦ false)) =
        partialSignSum (seriesZeroPad e t) N ω := by
  apply Finset.sum_congr rfl
  intro n _
  exact zeroPad_mul_extend e t ω _ boolSign n

private theorem partialGaussSum_restrict (e : I ↪ ℕ) (t : I → ℝ)
    (ω : ℕ → ℝ) (N : ℕ) :
    partialGaussSum (seriesZeroPad e t) N (Function.extend e (ω ∘ e) 0) =
      partialGaussSum (seriesZeroPad e t) N ω := by
  apply Finset.sum_congr rfl
  intro n _
  exact zeroPad_mul_extend e t ω _ id n

/-- Pointwise factorization through restriction, including totalized
nonconvergent paths. This fixes the series convention of Bednorz–Latała (2014),
p. 1168; it asserts no reverse product-law preservation for a dummy lift. -/
theorem signSeriesOn_restrict (e : I ↪ ℕ) (t : I → ℝ) (ω : ℕ → Bool) :
    signSeriesOn e t (ω ∘ e) = signSeries (seriesZeroPad e t) ω := by
  unfold signSeriesOn signSeries
  congr 1
  funext N
  exact partialSignSum_restrict e t ω N

/-- Pointwise Gaussian series factorization under restriction, with the
countable series convention of Bednorz–Latała (2014), pp. 1167–1168. -/
theorem gaussSeriesOn_restrict (e : I ↪ ℕ) (t : I → ℝ) (ω : ℕ → ℝ) :
    gaussSeriesOn e t (ω ∘ e) = gaussSeries (seriesZeroPad e t) ω := by
  unfold gaussSeriesOn gaussSeries
  congr 1
  funext N
  exact partialGaussSum_restrict e t ω N

private theorem measurable_extend {B : Type*} [MeasurableSpace B] (e : I ↪ ℕ)
    (dummy : ℕ → B) : Measurable (fun ω : I → B ↦ Function.extend e ω dummy) := by
  classical
  apply measurable_pi_iff.2
  intro n
  by_cases hn : ∃ i, e i = n
  · obtain ⟨i, rfl⟩ := hn
    simpa only [e.injective.extend_apply] using (measurable_pi_apply i :
      Measurable (fun ω : I → B ↦ ω i))
  · convert (measurable_const : Measurable (fun _ : I → B ↦ dummy n)) using 1
    funext ω
    exact Function.extend_apply' ω dummy n hn

/-- Global measurability of the fixed-injection Bernoulli series convention
of Bednorz–Latała (2014), p. 1168, including totalized exceptional paths. -/
theorem measurable_signSeriesOn (e : I ↪ ℕ) (t : I → ℝ) :
    Measurable (signSeriesOn e t) :=
  (measurable_signSeries _).comp (measurable_extend e _)

/-- Global measurability of the Gaussian series convention of
Bednorz–Latała (2014), pp. 1167–1168, on the native coordinate space. -/
theorem measurable_gaussSeriesOn (e : I ↪ ℕ) (t : I → ℝ) :
    Measurable (gaussSeriesOn e t) :=
  (measurable_gaussSeries _).comp (measurable_extend e _)

/-- Active-coordinate Bernoulli partial sums for the fixed-injection series
convention of Bednorz–Latała (2014), p. 1168. -/
noncomputable def partialSignSumOn (e : I ↪ ℕ) (t : I → ℝ) (N : ℕ)
    (ω : I → Bool) : ℝ :=
  partialSignSum (seriesZeroPad e t) N (Function.extend e ω (fun _ ↦ false))

/-- Active-coordinate Gaussian partial sums for the series convention of
Bednorz–Latała (2014), pp. 1167–1168. -/
noncomputable def partialGaussSumOn (e : I ↪ ℕ) (t : I → ℝ) (N : ℕ)
    (ω : I → ℝ) : ℝ :=
  partialGaussSum (seriesZeroPad e t) N (Function.extend e ω 0)

private theorem measurable_partialSignSumOn (e : I ↪ ℕ) (t : I → ℝ) (N : ℕ) :
    Measurable (partialSignSumOn e t N) :=
  (measurable_partialSignSum _ _).comp (measurable_extend e _)

private theorem measurable_partialGaussSumOn (e : I ↪ ℕ) (t : I → ℝ) (N : ℕ) :
    Measurable (partialGaussSumOn e t N) :=
  (measurable_partialGaussSum _ _).comp (measurable_extend e _)

/-- Almost-sure convergence under the actual native sign law, with only
square summability, as in Bednorz–Latała (2014), p. 1168. The measurable
convergence event is transferred through restriction, including finite `I`. -/
theorem ae_tendsto_signSeriesOn (e : I ↪ ℕ) {t : I → ℝ}
    (ht : Summable fun i ↦ t i ^ 2) :
    ∀ᵐ ω ∂signFamilyMeasure I, Tendsto (fun N ↦ partialSignSumOn e t N ω)
      atTop (𝓝 (signSeriesOn e t ω)) := by
  have hp := measurePreserving_restrict_sign e
  rw [← hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable (measurableSet_tendsto_fun
    (fun N ↦ measurable_partialSignSumOn e t N) (measurable_signSeriesOn e t))).2
  simpa only [partialSignSumOn, partialSignSum_restrict, signSeriesOn_restrict] using
    ae_tendsto_partialSignSum ((summable_seriesZeroPad_sq e t).2 ht)

/-- Almost-sure Gaussian convergence under the actual native law, with only
square summability, as in Bednorz–Latała (2014), pp. 1167–1168. -/
theorem ae_tendsto_gaussSeriesOn (e : I ↪ ℕ) {t : I → ℝ}
    (ht : Summable fun i ↦ t i ^ 2) :
    ∀ᵐ ω ∂gaussFamilyMeasure I, Tendsto (fun N ↦ partialGaussSumOn e t N ω)
      atTop (𝓝 (gaussSeriesOn e t ω)) := by
  have hp := measurePreserving_restrict_gauss e
  rw [← hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable (measurableSet_tendsto_fun
    (fun N ↦ measurable_partialGaussSumOn e t N) (measurable_gaussSeriesOn e t))).2
  simpa only [partialGaussSumOn, partialGaussSum_restrict, gaussSeriesOn_restrict] using
    ae_tendsto_partialGaussSum ((summable_seriesZeroPad_sq e t).2 ht)

private noncomputable def activeCoordinates (e : I ↪ ℕ) (N : ℕ) : Finset I :=
  (Finset.range N).preimage e e.injective.injOn

private theorem activeCoordinates_tendsto (e : I ↪ ℕ) :
    Tendsto (activeCoordinates e) atTop atTop :=
  (tendsto_finset_preimage_atTop_atTop e.injective).comp tendsto_finset_range

private theorem zeroPad_sum_extend {B : Type*} (e : I ↪ ℕ) (t : I → ℝ)
    (ω : I → B) (dummy : ℕ → B) (φ : B → ℝ) (N : ℕ) :
    (∑ i ∈ activeCoordinates e N, t i * φ (ω i)) =
      ∑ n ∈ range N, seriesZeroPad e t n * φ (Function.extend e ω dummy n) := by
  classical
  have h := Finset.sum_preimage e (range N) e.injective.injOn
    (fun n ↦ seriesZeroPad e t n * φ (Function.extend e ω dummy n))
    (fun n _ hn ↦ by rw [seriesZeroPad_of_not_mem e t hn, zero_mul])
  simpa only [activeCoordinates, seriesZeroPad_apply, e.injective.extend_apply] using h

open Classical in
open scoped RealInnerProductSpace in
private theorem ae_eq_orthogonal_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hinner : ∀ i j, (∫ ω, X i ω * X j ω ∂μ) = if i = j then 1 else 0)
    {t : I → ℝ} (ht : Summable fun i ↦ t i ^ 2) (s : ℕ → Finset I)
    (hs : Tendsto s atTop atTop) {f : Ω → ℝ}
    (hf : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ ∑ i ∈ s N, t i * X i ω)
      atTop (𝓝 (f ω))) :
    f =ᵐ[μ] (∑' i, t i • (hX i).toLp (X i) : Lp ℝ 2 μ) := by
  classical
  let v : I → Lp ℝ 2 μ := fun i ↦ (hX i).toLp (X i)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def]
    calc
      (∫ ω, ⟪v i ω, v j ω⟫ ∂μ) = ∫ ω, X i ω * X j ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [(hX i).coeFn_toLp, (hX j).coeFn_toLp] with ω hi hj
        simp [v, hi, hj, mul_comm]
      _ = _ := hinner i j
  have hsum : Summable fun i ↦ t i • v i := by
    have h := (hv.orthogonalFamily.summable_iff_norm_sq_summable t).mpr
      (by simpa [Real.norm_eq_abs, sq_abs] using ht)
    simpa only [LinearIsometry.toSpanSingleton_apply] using h
  let z : Lp ℝ 2 μ := ∑' i, t i • v i
  have hL : Tendsto (fun N ↦ ∑ i ∈ s N, t i • v i) atTop (𝓝 z) :=
    hsum.hasSum.comp hs
  have hrep : ∀ N, (fun ω ↦ (∑ i ∈ s N, t i • v i) ω) =ᵐ[μ]
      (fun ω ↦ ∑ i ∈ s N, t i * X i ω) := by
    intro N
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have hterm : ∀ i ∈ s N, ⇑(t i • v i) =ᵐ[μ] (fun ω ↦ t i * X i ω) := by
      intro i _
      filter_upwards [Lp.coeFn_smul (t i) (v i), (hX i).coeFn_toLp] with ω hsm hx
      exact hsm.trans (congrArg (fun x ↦ t i * x) hx)
    filter_upwards [eventuallyEq_sum hterm] with ω hω
    simpa only [Finset.sum_apply] using hω
  have ha : ∀ᵐ ω ∂μ, Tendsto
      (fun N ↦ (∑ i ∈ s N, t i • v i) ω) atTop (𝓝 (f ω)) := by
    filter_upwards [ae_all_iff.mpr hrep, hf] with ω hω hfω
    exact hfω.congr' (Eventually.of_forall fun N ↦ (hω N).symm)
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae (fun N ↦ Lp.aestronglyMeasurable _) ha)
    (tendstoInMeasure_of_tendsto_Lp hL)

private theorem integral_eval_native {B : Type*} [MeasurableSpace B]
    (ν : Measure B) [IsProbabilityMeasure ν] (i : I) (g : B → ℝ)
    (hg : AEStronglyMeasurable g ν) :
    (∫ ω, g (ω i) ∂Measure.infinitePi (fun _ : I ↦ ν)) = ∫ x, g x ∂ν := by
  have hp := measurePreserving_eval_infinitePi (fun _ : I ↦ ν) i
  calc
    _ = ∫ x, g x ∂(Measure.infinitePi (fun _ : I ↦ ν)).map (Function.eval i) :=
      (integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hg)).symm
    _ = _ := by rw [hp.map_eq]

open Classical in
private theorem native_coordinate_moments {B : Type*} [MeasurableSpace B]
    (ν : Measure B) [IsProbabilityMeasure ν] (g : B → ℝ) (hg : Measurable g)
    (hg2 : MemLp g 2 ν) (hg0 : (∫ x, g x ∂ν) = 0)
    (hgsq : (∫ x, g x ^ 2 ∂ν) = 1) :
    (∀ i : I, MemLp (fun ω : I → B ↦ g (ω i)) 2 (Measure.infinitePi fun _ ↦ ν)) ∧
    ∀ i j : I, (∫ ω : I → B, g (ω i) * g (ω j) ∂Measure.infinitePi (fun _ ↦ ν)) =
      if i = j then 1 else 0 := by
  classical
  have hmem : ∀ i : I, MemLp (fun ω : I → B ↦ g (ω i)) 2
      (Measure.infinitePi fun _ ↦ ν) := fun i ↦
    hg2.comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ : I ↦ ν) i)
  refine ⟨hmem, fun i j ↦ ?_⟩
  have hind := iIndepFun_infinitePi (P := fun _ : I ↦ ν) (X := fun _ ↦ g) (fun _ ↦ hg)
  by_cases hij : i = j
  · subst j
    simpa [sq] using
      (integral_eval_native ν i (fun x ↦ g x ^ 2) (hg.pow_const 2).aestronglyMeasurable).trans
        hgsq
  · rw [ite_eq_right hij]
    have h := (hind.indepFun hij).integral_mul_eq_mul_integral
      (hmem i).aestronglyMeasurable (hmem j).aestronglyMeasurable
    simpa only [Pi.mul_apply, integral_eval_native ν i g hg.aestronglyMeasurable,
      integral_eval_native ν j g hg.aestronglyMeasurable, hg0, zero_mul] using h

/-- The native i.i.d. sign law in Bednorz–Latała (2014), p. 1168, is a
probability law for finite, infinite and empty coordinate sets. -/
instance isProbabilityMeasure_signFamilyMeasure : IsProbabilityMeasure (signFamilyMeasure I) := by
  unfold signFamilyMeasure
  infer_instance

/-- The native i.i.d. Gaussian law in Bednorz–Latała (2014), pp. 1167–1168,
is a probability law for finite, infinite and empty coordinate sets. -/
instance isProbabilityMeasure_gaussFamilyMeasure : IsProbabilityMeasure (gaussFamilyMeasure I) := by
  unfold gaussFamilyMeasure
  infer_instance

open Classical in
private theorem native_sign_moments :
    (∀ i : I, MemLp (fun ω : I → Bool ↦ boolSign (ω i)) 2 (signFamilyMeasure I)) ∧
    ∀ i j : I, (∫ ω : I → Bool, boolSign (ω i) * boolSign (ω j) ∂signFamilyMeasure I) =
      if i = j then 1 else 0 := by
  have hb : MemLp boolSign 2 boolUniform := MemLp.of_bound
    (measurable_of_countable boolSign).aestronglyMeasurable 1
    (ae_of_all _ fun b ↦ by cases b <;> norm_num [boolSign])
  have hb0 : (∫ b, boolSign b ∂boolUniform) = 0 := by
    simp [boolUniform, integral_count, boolSign]
  have hb2 : (∫ b, boolSign b ^ 2 ∂boolUniform) = 1 := by
    have heq : (fun b ↦ boolSign b ^ 2) = fun _ ↦ (1 : ℝ) := by
      funext b
      cases b <;> norm_num [boolSign]
    rw [heq]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact native_coordinate_moments boolUniform boolSign (measurable_of_countable _) hb hb0 hb2

open Classical in
private theorem native_gauss_moments :
    (∀ i : I, MemLp (fun ω : I → ℝ ↦ ω i) 2 (gaussFamilyMeasure I)) ∧
    ∀ i j : I, (∫ ω : I → ℝ, ω i * ω j ∂gaussFamilyMeasure I) =
      if i = j then 1 else 0 := by
  have hg2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hsq : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub hg2] at h
    simpa [Function.id_def, integral_id_gaussianReal] using h
  exact native_coordinate_moments (gaussianReal 0 1) id measurable_id hg2
    (integral_id_gaussianReal (μ := 0) (v := 1)) hsq

private theorem signSeriesOn_l2 (e : I ↪ ℕ) {t : I → ℝ}
    (ht : Summable fun i ↦ t i ^ 2) :
    signSeriesOn e t =ᵐ[signFamilyMeasure I]
      (∑' i, t i • (native_sign_moments.1 i).toLp (fun ω : I → Bool ↦ boolSign (ω i)) :
        Lp ℝ 2 (signFamilyMeasure I)) := by
  apply ae_eq_orthogonal_sum (signFamilyMeasure I) (fun i ω ↦ boolSign (ω i))
    native_sign_moments.1 native_sign_moments.2 ht (activeCoordinates e)
    (activeCoordinates_tendsto e)
  filter_upwards [ae_tendsto_signSeriesOn e ht] with ω hω
  convert hω using 1
  funext N
  exact zeroPad_sum_extend e t ω _ boolSign N

private theorem gaussSeriesOn_l2 (e : I ↪ ℕ) {t : I → ℝ}
    (ht : Summable fun i ↦ t i ^ 2) :
    gaussSeriesOn e t =ᵐ[gaussFamilyMeasure I]
      (∑' i, t i • (native_gauss_moments.1 i).toLp (fun ω : I → ℝ ↦ ω i) :
        Lp ℝ 2 (gaussFamilyMeasure I)) := by
  apply ae_eq_orthogonal_sum (gaussFamilyMeasure I) (fun i ω ↦ ω i)
    native_gauss_moments.1 native_gauss_moments.2 ht (activeCoordinates e)
    (activeCoordinates_tendsto e)
  filter_upwards [ae_tendsto_gaussSeriesOn e ht] with ω hω
  convert hω using 1
  funext N
  exact zeroPad_sum_extend e t ω _ id N

/-- Proper `L²` membership of the native Bernoulli series from square
summability alone, following Bednorz–Latała (2014), p. 1168. -/
theorem memLp_signSeriesOn (e : I ↪ ℕ) {t : I → ℝ}
    (ht : Summable fun i ↦ t i ^ 2) : MemLp (signSeriesOn e t) 2 (signFamilyMeasure I) :=
  (memLp_congr_ae (signSeriesOn_l2 e ht)).2 (Lp.memLp _)

/-- Proper `L²` membership of the native Gaussian series from square
summability alone, following Bednorz–Latała (2014), pp. 1167–1168. -/
theorem memLp_gaussSeriesOn (e : I ↪ ℕ) {t : I → ℝ}
    (ht : Summable fun i ↦ t i ^ 2) : MemLp (gaussSeriesOn e t) 2 (gaussFamilyMeasure I) :=
  (memLp_congr_ae (gaussSeriesOn_l2 e ht)).2 (Lp.memLp _)

/-- Two specified injections give the same Bernoulli series almost surely,
by unconditional `L²` summation. This implements Bednorz–Latała (2014), p. 1168,
without asserting one common event for every possible coordinate order. -/
theorem ae_signSeriesOn_eq (e e' : I ↪ ℕ) {t : I → ℝ}
    (ht : Summable fun i ↦ t i ^ 2) :
    signSeriesOn e t =ᵐ[signFamilyMeasure I] signSeriesOn e' t :=
  (signSeriesOn_l2 e ht).trans (signSeriesOn_l2 e' ht).symm

/-- Two specified injections give the same Gaussian series almost surely,
by unconditional `L²` summation, as in Bednorz–Latała (2014), pp. 1167–1168. -/
theorem ae_gaussSeriesOn_eq (e e' : I ↪ ℕ) {t : I → ℝ}
    (ht : Summable fun i ↦ t i ^ 2) :
    gaussSeriesOn e t =ᵐ[gaussFamilyMeasure I] gaussSeriesOn e' t :=
  (gaussSeriesOn_l2 e ht).trans (gaussSeriesOn_l2 e' ht).symm

/-- For a countable coefficient family, two fixed injections have one common
full-measure agreement event. Bednorz–Latała (2014), p. 1168; no simultaneous
claim over all coordinate orders or uncountable families is made. -/
theorem ae_signSeriesOn_family_eq {τ : Type*} [Countable τ] (e e' : I ↪ ℕ)
    (y : τ → I → ℝ) (hy : ∀ t, Summable fun i ↦ y t i ^ 2) :
    ∀ᵐ ω ∂signFamilyMeasure I, ∀ t, signSeriesOn e (y t) ω = signSeriesOn e' (y t) ω :=
  ae_all_iff.mpr fun t ↦ ae_signSeriesOn_eq e e' (hy t)

/-- Common almost-sure Gaussian agreement for a countable coefficient family
and two specified injections, in Bednorz–Latała's (2014), pp. 1167–1168, series convention. -/
theorem ae_gaussSeriesOn_family_eq {τ : Type*} [Countable τ] (e e' : I ↪ ℕ)
    (y : τ → I → ℝ) (hy : ∀ t, Summable fun i ↦ y t i ^ 2) :
    ∀ᵐ ω ∂gaussFamilyMeasure I, ∀ t, gaussSeriesOn e (y t) ω = gaussSeriesOn e' (y t) ω :=
  ae_all_iff.mpr fun t ↦ ae_gaussSeriesOn_eq e e' (hy t)

private theorem zeroPad_mul_extend_eq {B : Type*} (e : I ↪ ℕ) (t : I → ℝ)
    (ω : I → B) (dummy : ℕ → B) (φ : B → ℝ) :
    (fun n ↦ seriesZeroPad e t n * φ (Function.extend e ω dummy n)) =
      seriesZeroPad e (fun i ↦ t i * φ (ω i)) := by
  classical
  funext n
  by_cases hn : ∃ i, e i = n
  · obtain ⟨i, rfl⟩ := hn
    simp only [seriesZeroPad_apply, e.injective.extend_apply]
  · simp only [seriesZeroPad_of_not_mem e _ hn, zero_mul]

/-- On a finite coordinate set the native Bernoulli series is pointwise the
finite sum, including every exceptional path. Bednorz–Latała (2014), p. 1168. -/
theorem signSeriesOn_eq_sum [Fintype I] (e : I ↪ ℕ) (t : I → ℝ) (ω : I → Bool) :
    signSeriesOn e t ω = ∑ i, t i * boolSign (ω i) := by
  have hs : HasSum (seriesZeroPad e (fun i ↦ t i * boolSign (ω i)))
      (∑ i, t i * boolSign (ω i)) :=
    (hasSum_extend_zero e.injective).2 (hasSum_fintype _)
  have hl := hs.tendsto_sum_nat
  rw [← zeroPad_mul_extend_eq e t ω (fun _ ↦ false) boolSign] at hl
  exact hl.limUnder_eq

/-- On a finite coordinate set the native Gaussian series is pointwise the
finite sum, with the empty sum equal to zero. Bednorz–Latała (2014), pp. 1167–1168. -/
theorem gaussSeriesOn_eq_sum [Fintype I] (e : I ↪ ℕ) (t : I → ℝ) (ω : I → ℝ) :
    gaussSeriesOn e t ω = ∑ i, t i * ω i := by
  have hs : HasSum (seriesZeroPad e (fun i ↦ t i * ω i)) (∑ i, t i * ω i) :=
    (hasSum_extend_zero e.injective).2 (hasSum_fintype _)
  have hl := hs.tendsto_sum_nat
  have hpad := zeroPad_mul_extend_eq e t ω 0 id
  dsimp only [id] at hpad
  rw [← hpad] at hl
  exact hl.limUnder_eq

private theorem extend_equiv_symm {B : Type*} (d : ℕ ≃ I) (ω : I → B)
    (dummy : ℕ → B) : Function.extend d.symm ω dummy = ω ∘ d := by
  funext n
  have h := d.symm.injective.extend_apply ω dummy (d n)
  simpa only [d.symm_apply_apply, Function.comp_apply] using h

private theorem signSeriesOn_equiv (d : ℕ ≃ I) (t : I → ℝ) (ω : I → Bool) :
    signSeriesOn d.symm.toEmbedding t ω = signSeriesAlong d t ω := by
  unfold signSeriesOn signSeriesAlong seriesZeroPad
  change signSeries (Function.extend (⇑d.symm) t 0)
    (Function.extend (⇑d.symm) ω (fun _ ↦ false)) = _
  rw [extend_equiv_symm d t 0, extend_equiv_symm d ω (fun _ ↦ false)]

private theorem gaussSeriesOn_equiv (d : ℕ ≃ I) (t : I → ℝ) (ω : I → ℝ) :
    gaussSeriesOn d.symm.toEmbedding t ω = gaussSeriesAlong d t ω := by
  unfold gaussSeriesOn gaussSeriesAlong seriesZeroPad
  change gaussSeries (Function.extend (⇑d.symm) t 0) (Function.extend (⇑d.symm) ω 0) = _
  rw [extend_equiv_symm d t 0, extend_equiv_symm d ω 0]

/-- The native Bernoulli series agrees almost surely with any specified
enumeration on an infinite coordinate set. Bednorz–Latała (2014), p. 1168. -/
theorem ae_signSeriesOn_eq_along (e : I ↪ ℕ) (d : ℕ ≃ I) {t : I → ℝ}
    (ht : Summable fun i ↦ t i ^ 2) :
    signSeriesOn e t =ᵐ[signFamilyMeasure I] signSeriesAlong d t := by
  exact (ae_signSeriesOn_eq e d.symm.toEmbedding ht).trans
    (ae_of_all _ fun ω ↦ signSeriesOn_equiv d t ω)

/-- The native Gaussian series agrees almost surely with a specified
infinite enumeration. Bednorz–Latała (2014), pp. 1167–1168. -/
theorem ae_gaussSeriesOn_eq_along (e : I ↪ ℕ) (d : ℕ ≃ I) {t : I → ℝ}
    (ht : Summable fun i ↦ t i ^ 2) :
    gaussSeriesOn e t =ᵐ[gaussFamilyMeasure I] gaussSeriesAlong d t := by
  exact (ae_gaussSeriesOn_eq e d.symm.toEmbedding ht).trans
    (ae_of_all _ fun ω ↦ gaussSeriesOn_equiv d t ω)

end EmpiricalProcess.BednorzLatala
