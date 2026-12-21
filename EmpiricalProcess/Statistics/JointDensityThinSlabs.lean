/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalConditional
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Joint conditional laws and weighted face slabs

Analytic ingredients for the bounded-raw interpretation of van der Vaart and Wellner
(2023), Lemma 3.13.17, pp. 577–578. Conditioning remains on the WHOLE raw vector.
The small-window argument integrates over the rescaled offset and hence allows atoms
in every conditional output law. It does not manufacture coordinate-conditioned
continuity or replace an orthant increment by a small multivariate box.

The bounded-raw positive interpretation is distinct from the affine difference-space
interpretation with an unbounded raw baseline. These statements do not assert an
unqualified error in the printed lemma.
-/

namespace EmpiricalProcess.JointDensityThinSlabs

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

/-- The reference on real finite-coordinate vectors is the explicit product of scalar Lebesgue
measures. The empty-coordinate product retains its usual one-point mass.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
noncomputable def reference : Measure (ι → ℝ) := Measure.pi fun _ ↦ volume

/-- Coordinatewise clamp v_j to max(-M,min(M,v_j)). When applied to a kernel's output,
it leaves that kernel's conditioning variable unchanged.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
noncomputable def clip (M : ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun j ↦ max (-M) (min M (v j))

omit [Fintype ι] in
/-- The coordinatewise clamp is continuous for every real M.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem continuous_clip (M : ℝ) : Continuous (clip (ι := ι) M) := by
  exact continuous_pi fun j ↦ continuous_const.max
    (continuous_const.min (continuous_apply j))

omit [Fintype ι] in
/-- For M nonnegative, every coordinate of the clamped output has absolute value at most M,
uniformly over all input vectors.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem abs_clip_le {M : ℝ} (hM : 0 ≤ M) (v : ι → ℝ) (j : ι) :
    |clip M v j| ≤ M := by
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit [Fintype ι] in
/-- Clamping fixes any vector whose coordinates already have absolute value at most M. The statement
includes an empty coordinate type.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem clip_eq_self {M : ℝ} {v : ι → ℝ} (hv : ∀ j, |v j| ≤ M) : clip M v = v := by
  funext j
  simp only [clip, min_eq_right (abs_le.1 (hv j)).2,
    max_eq_right (abs_le.1 (hv j)).1]

/-- A continuous nonnegative density over an open-positive Borel measure vanishes pointwise off a
closed set carrying its weighted measure. This is a support argument, not an assumed
density-tail bound.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem density_eq_zero_off_closed {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} [Measure.IsOpenPosMeasure μ] {f : α → ℝ}
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {C : Set α} (hC : IsClosed C)
    (hm : μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) Cᶜ = 0) :
    ∀ x ∉ C, f x = 0 := by
  have hnull := (withDensity_apply_eq_zero hf.measurable.ennreal_ofReal).1 hm
  have hopen : IsOpen ({x | 0 < f x} ∩ Cᶜ) :=
    (isOpen_lt continuous_const hf).inter hC.isOpen_compl
  have heq : {x | ENNReal.ofReal (f x) ≠ 0} ∩ Cᶜ = {x | 0 < f x} ∩ Cᶜ := by
    ext x
    change (ENNReal.ofReal (f x) ≠ 0 ∧ x ∉ C) ↔ (0 < f x ∧ x ∉ C)
    simp only [ne_eq, ENNReal.ofReal_eq_zero]
    exact and_congr_left fun _ ↦ not_le
  rw [heq] at hnull
  intro x hx
  by_contra hfx
  have hp : 0 < f x := lt_of_le_of_ne (hf0 x) (Ne.symm hfx)
  have := hopen.measure_pos μ ⟨x, hp, hx⟩
  exact (ne_of_gt this) hnull

/-- A continuous real function that vanishes outside a compact set has a finite nonnegative global
absolute bound, including an empty compact set.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem exists_density_bound_of_compact {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} (hf : Continuous f) {C : Set α} (hC : IsCompact C)
    (hout : ∀ x ∉ C, f x = 0) : ∃ F ≥ 0, ∀ x, |f x| ≤ F := by
  obtain ⟨F, hF⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|F|, abs_nonneg _, fun x ↦ ?_⟩
  by_cases hx : x ∈ C
  · have hfx : |f x| ≤ F := by simpa [Real.norm_eq_abs] using hF x hx
    exact hfx.trans (le_abs_self F)
  · rw [hout x hx, abs_zero]
    exact abs_nonneg _

/-- An actual measurable probability pushforward represented by a density has nonnegative density
integral equal to one. Normalization is derived from the probability law.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem lintegral_density_eq_one {Data : Type*} [MeasurableSpace Data]
    {P : Measure Data} [IsProbabilityMeasure P] {U : Data → ι → ℝ}
    (hU : Measurable U) {f : (ι → ℝ) → ℝ}
    (hlaw : P.map U = (reference (ι := ι)).withDensity (fun v ↦ ENNReal.ofReal (f v))) :
    ∫⁻ v, ENNReal.ofReal (f v) ∂reference (ι := ι) = 1 := by
  have h := congrArg (fun μ : Measure (ι → ℝ) ↦ μ univ) hlaw
  simpa [withDensity_apply, Measure.map_apply hU MeasurableSet.univ] using h.symm

/-- A continuous nonnegative joint density of an actual probability pushforward has a finite global
bound when the RAW vector is coordinatewise bounded on one full data event. The density
conclusion is pointwise.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem exists_density_bound_of_raw_bound {Data : Type*} [MeasurableSpace Data]
    {P : Measure Data} [IsProbabilityMeasure P] {U : Data → ι → ℝ}
    (hU : Measurable U) {f : (ι → ℝ) → ℝ} (hf : Continuous f) (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map U = (reference (ι := ι)).withDensity (fun v ↦ ENNReal.ofReal (f v)))
    {B : ℝ} (hUb : ∀ᵐ x ∂P, ∀ j, |U x j| ≤ B) :
    ∃ F ≥ 0, ∀ v, |f v| ≤ F := by
  have : Measure.IsOpenPosMeasure (reference (ι := ι)) := by
    change Measure.IsOpenPosMeasure (Measure.pi (fun _ : ι ↦ (volume : Measure ℝ)))
    infer_instance
  let C : Set (ι → ℝ) := Icc (fun _ ↦ -B) (fun _ ↦ B)
  have hm : (reference (ι := ι)).withDensity (fun v ↦ ENNReal.ofReal (f v)) Cᶜ = 0 := by
    rw [← hlaw, Measure.map_apply hU isClosed_Icc.measurableSet.compl]
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hUb] with x hx
    have hxC : U x ∈ C := ⟨fun j ↦ (abs_le.1 (hx j)).1,
      fun j ↦ (abs_le.1 (hx j)).2⟩
    exact fun h ↦ h hxC
  exact exists_density_bound_of_compact hf isCompact_Icc
    (density_eq_zero_off_closed hf hf0 isClosed_Icc hm)

/-- Clipping a whole-conditioned output kernel at a common almost-everywhere coordinate bound
preserves the actual joint pushforward measure. The conditioning vector is unchanged.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem compProd_clip_eq_of_joint_law {Data : Type*} [MeasurableSpace Data]
    {P : Measure Data} [IsProbabilityMeasure P] {U Y : Data → ι → ℝ}
    (hU : Measurable U) (hY : Measurable Y) (κ : Kernel (ι → ℝ) (ι → ℝ))
    [IsMarkovKernel κ]
    (hlaw : P.map (fun x ↦ (U x, Y x)) = P.map U ⊗ₘ κ)
    {M : ℝ} (hYb : ∀ᵐ x ∂P, ∀ j, |Y x j| ≤ M) :
    P.map U ⊗ₘ (κ.map (clip M)) = P.map (fun x ↦ (U x, Y x)) := by
  have : IsProbabilityMeasure (P.map U) := inferInstance
  have hmap : Measurable (Prod.map (id : (ι → ℝ) → ι → ℝ) (clip M)) :=
    measurable_fst.prodMk ((continuous_clip (ι := ι) M).measurable.comp measurable_snd)
  rw [Measure.compProd_map (continuous_clip (ι := ι) M).measurable, ← hlaw,
    Measure.map_map hmap (hU.prodMk hY)]
  apply Measure.map_congr
  filter_upwards [hYb] with x hx
  exact Prod.ext rfl (clip_eq_self hx)

/-- Continuous output clipping preserves weak continuity at the stated whole conditioning point.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem isWeaklyContinuousAt_clip {κ : Kernel (ι → ℝ) (ι → ℝ)} {x : ι → ℝ}
    (hκ : IsWeaklyContinuousAt κ x) (M : ℝ) :
    IsWeaklyContinuousAt (κ.map (clip M)) x :=
  hκ.map (continuous_clip M).measurable (continuous_clip M)

/-- For a nonnegative clipping radius, every mapped kernel measure gives zero mass to the complement
of the closed coordinate box at every conditioning point. This is an output-support statement.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem clipped_kernel_compl_box (κ : Kernel (ι → ℝ) (ι → ℝ))
    {M : ℝ} (hM : 0 ≤ M) (x : ι → ℝ) :
    (κ.map (clip M)) x (Icc (fun _ ↦ -M) (fun _ ↦ M))ᶜ = 0 := by
  rw [Kernel.map_apply _ (continuous_clip M).measurable,
    Measure.map_apply (continuous_clip M).measurable isClosed_Icc.measurableSet.compl]
  have hempty : clip M ⁻¹' (Icc (fun _ : ι ↦ -M) (fun _ ↦ M))ᶜ = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro v hv
    apply hv
    exact ⟨fun j ↦ (abs_le.1 (abs_clip_le hM v j)).1,
      fun j ↦ (abs_le.1 (abs_clip_le hM v j)).2⟩
  rw [hempty, measure_empty]

/-! ## Shrinking closed windows and conditional atoms -/

/-- Weakly convergent scalar probability measures give vanishing mass to closed balls with radii
tending to zero around a point that is not an atom of the limiting law.

Local shrinking-window ingredient for van der Vaart and Wellner (2023), Lemmas 3.13.17 and
3.13.19, pp. 577–579. -/
theorem tendsto_measure_closedBall_of_weak_of_no_atom
    {ν : ℕ → ProbabilityMeasure ℝ} {L : ProbabilityMeasure ℝ}
    (hν : Tendsto ν atTop (𝓝 L)) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (z : ℝ) (hz : (L : Measure ℝ) {z} = 0) :
    Tendsto (fun n ↦ (ν n : Measure ℝ) (closedBall z (e n))) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun δ : ℝ ↦ (L : Measure ℝ) (cthickening δ {z}))
      (𝓝[>] 0) (𝓝 0) := by
    have ht := tendsto_measure_cthickening_of_isClosed
      (μ := (L : Measure ℝ)) ⟨1, zero_lt_one, measure_ne_top _ _⟩
      (isClosed_singleton (x := z))
    rw [hz] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hbound : ∀ δ > 0,
      limsup (fun n ↦ (ν n : Measure ℝ) (closedBall z (e n))) atTop ≤
        (L : Measure ℝ) (cthickening δ {z}) := by
    intro δ hδ
    rw [cthickening_singleton z hδ.le]
    refine (limsup_le_limsup ?_).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν isClosed_closedBall)
    filter_upwards [he.eventually (gt_mem_nhds hδ)] with n hn
    exact measure_mono (closedBall_subset_closedBall hn.le)
  have hs : limsup (fun n ↦ (ν n : Measure ℝ) (closedBall z (e n))) atTop ≤ 0 := by
    apply ge_of_tendsto hsmall
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hbound δ hδ
  exact tendsto_of_le_liminf_of_limsup_le bot_le hs

/-- For any finite scalar measure, the negative of Lebesgue-almost every offset is not an atom. The
scalar measure itself may have atoms.

Local shrinking-window ingredient for van der Vaart and Wellner (2023), Lemmas 3.13.17 and
3.13.19, pp. 577–579. -/
theorem ae_no_atom_neg (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ z ∂volume, μ {-z} = 0 := by
  have hc := (Measure.countable_meas_level_set_pos (μ := μ) measurable_id).preimage
    (f := fun z : ℝ ↦ -z) neg_injective
  filter_upwards [hc.ae_notMem volume] with z hz
  have hzero : μ {y : ℝ | y = -z} = 0 := le_antisymm (le_of_not_gt hz) bot_le
  simpa only [ofPred_eq_eq_singleton] using hzero

section WeightedFace

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- The real mass, under the kernel at the full base point, of a closed output ball centered at the
negative rescaled offset.

Local shrinking-window ingredient for van der Vaart and Wellner (2023), Lemmas 3.13.17 and
3.13.19, pp. 577–579. -/
noncomputable def windowMass (κ : Kernel (ℝ × Z) ℝ) (a : ℝ × Z) (z e : ℝ) : ℝ :=
  (κ a).real (closedBall (-z) e)

omit [TopologicalSpace Z] [BorelSpace Z] in
/-- For the stated measurable base and offset maps and a fixed radius, the conditional closed-ball
mass is measurable. The kernel retains both components of its base.

Local shrinking-window ingredient for van der Vaart and Wellner (2023), Lemmas 3.13.17 and
3.13.19, pp. 577–579. -/
theorem measurable_windowMass {A : Type*} [MeasurableSpace A]
    (κ : Kernel (ℝ × Z) ℝ) [IsMarkovKernel κ]
    (a : A → ℝ × Z) (ha : Measurable a) (z : A → ℝ) (hz : Measurable z) (e : ℝ) :
    Measurable fun p ↦ windowMass κ (a p) (z p) e := by
  classical
  let G : A × ℝ → ℝ := {p | dist p.2 (-z p.1) ≤ e}.indicator (fun _ ↦ 1)
  have hG : Measurable G := measurable_const.indicator
    (measurableSet_le (measurable_snd.dist (hz.comp measurable_fst).neg) measurable_const)
  have ht := (hG.stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ.comap a ha)).measurable
  convert ht using 1
  funext p
  rw [windowMass, ← integral_indicator_one measurableSet_closedBall]
  rfl

omit [TopologicalSpace Z] [BorelSpace Z] in
/-- The real conditional closed-ball mass is nonnegative.

Local shrinking-window ingredient for van der Vaart and Wellner (2023), Lemmas 3.13.17 and
3.13.19, pp. 577–579. -/
theorem windowMass_nonneg (κ : Kernel (ℝ × Z) ℝ) (a : ℝ × Z) (z e : ℝ) :
    0 ≤ windowMass κ a z e := measureReal_nonneg

omit [TopologicalSpace Z] [BorelSpace Z] in
/-- For a proper Markov kernel, the real conditional closed-ball mass is at most one.

Local shrinking-window ingredient for van der Vaart and Wellner (2023), Lemmas 3.13.17 and
3.13.19, pp. 577–579. -/
theorem windowMass_le_one (κ : Kernel (ℝ × Z) ℝ) [IsMarkovKernel κ]
    (a : ℝ × Z) (z e : ℝ) : windowMass κ a z e ≤ 1 := by
  exact (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := κ a))

omit [BorelSpace Z] in
/-- At a weakly continuous full base point, shrinking output windows have vanishing conditional mass
whenever the limiting center is not an atom.

Local shrinking-window ingredient for van der Vaart and Wellner (2023), Lemmas 3.13.17 and
3.13.19, pp. 577–579. -/
theorem tendsto_windowMass_of_no_atom (κ : Kernel (ℝ × Z) ℝ) [IsMarkovKernel κ]
    {a : ℕ → ℝ × Z} {x : ℝ × Z} (ha : Tendsto a atTop (𝓝 x))
    (hκ : IsWeaklyContinuousAt κ x) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (z : ℝ) (hz : κ x {-z} = 0) :
    Tendsto (fun n ↦ windowMass κ (a n) z (e n)) atTop (𝓝 0) := by
  let ν : (ℝ × Z) → ProbabilityMeasure ℝ := fun p ↦ ⟨κ p, inferInstance⟩
  have hν : ContinuousAt ν x :=
    (isWeaklyContinuousAt_iff_continuousAt κ ν (fun _ ↦ rfl) x).1 hκ
  have ht := tendsto_measure_closedBall_of_weak_of_no_atom (hν.tendsto.comp ha) he (-z) hz
  have hto := (ENNReal.continuousAt_toReal
    (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp ht
  change Tendsto (fun n ↦ ((κ (a n)) (closedBall (-z) (e n))).toReal) atTop (𝓝 0) at hto
  exact hto

/-- A bounded continuous weight times a shrinking conditional window has integral tending to zero
over a finite rest reference and bounded rescaled-offset interval. Almost-everywhere offsets
handle conditional atoms; the weight may be signed.

Local shrinking-window ingredient for van der Vaart and Wellner (2023), Lemmas 3.13.17 and
3.13.19, pp. 577–579. -/
theorem tendsto_integral_weighted_face_window
    (η : Measure Z) [IsFiniteMeasure η] (κ : Kernel (ℝ × Z) ℝ) [IsMarkovKernel κ]
    {f : ℝ × Z → ℝ} (hf : Continuous f) {F : ℝ} (hF : ∀ p, |f p| ≤ F)
    {s t e : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    (ht : Tendsto t atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (hκ : ∀ r, IsWeaklyContinuousAt κ (s₀, r)) (R : ℝ) :
    Tendsto (fun n ↦ ∫ p : Z × ℝ,
      f (s n + t n * p.2, p.1) * windowMass κ (s n + t n * p.2, p.1) p.2 (e n)
      ∂η.prod (volume.restrict (Icc (-R) R))) atTop (𝓝 0) := by
  let μ : Measure (Z × ℝ) := η.prod (volume.restrict (Icc (-R) R))
  have : IsFiniteMeasure μ := inferInstance
  have hmass0 : Measurable fun p : Z × ℝ ↦ windowMass κ (s₀, p.1) p.2 0 :=
    measurable_windowMass κ _ (measurable_const.prodMk measurable_fst) _ measurable_snd 0
  have hae : ∀ᵐ p ∂μ, κ (s₀, p.1) {-p.2} = 0 := by
    have hreal : ∀ᵐ p ∂μ, windowMass κ (s₀, p.1) p.2 0 = 0 := by
      apply (Measure.ae_prod_iff_ae_ae (hmass0 (measurableSet_singleton 0))).2
      refine Eventually.of_forall fun r ↦ ?_
      filter_upwards [ae_restrict_of_ae (ae_no_atom_neg (κ (s₀, r)))] with z hz
      simp only [windowMass, closedBall_zero, measureReal_def, hz, ENNReal.toReal_zero]
      simp
    filter_upwards [hreal] with p hp
    exact (measureReal_eq_zero_iff).1 (by simpa only [windowMass, closedBall_zero] using hp)
  have hbound : Integrable (fun _ : Z × ℝ ↦ max F 0) μ := integrable_const _
  have hlimit : Tendsto (fun n ↦ ∫ p : Z × ℝ,
      f (s n + t n * p.2, p.1) * windowMass κ (s n + t n * p.2, p.1) p.2 (e n) ∂μ)
      atTop (𝓝 (∫ _ : Z × ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : Z × ℝ ↦ max F 0)
      (fun n ↦ ?_) hbound (fun n ↦ ?_) (hae.mono fun p hp ↦ ?_)
    · have ha : Measurable fun p : Z × ℝ ↦ (s n + t n * p.2, p.1) := by fun_prop
      exact ((hf.measurable.comp ha).mul
        (measurable_windowMass κ _ ha _ measurable_snd (e n))).aestronglyMeasurable
    · refine Eventually.of_forall fun p ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (windowMass_nonneg _ _ _ _)]
      have hFp : |f (s n + t n * p.2, p.1)| ≤ F := hF (s n + t n * p.2, p.1)
      have hF0 : 0 ≤ F := (abs_nonneg (f (s n + t n * p.2, p.1))).trans hFp
      exact (mul_le_mul hFp (windowMass_le_one _ _ _ _)
        (windowMass_nonneg _ _ _ _) hF0).trans (by simp)
    · have ha : Tendsto (fun n ↦ (s n + t n * p.2, p.1)) atTop (𝓝 (s₀, p.1)) := by
        simpa using (hs.add (ht.mul_const p.2)).prodMk_nhds tendsto_const_nhds
      have hm := tendsto_windowMass_of_no_atom κ ha (hκ p.1) he p.2 hp
      simpa only [mul_zero, Function.comp_def] using (hf.continuousAt.tendsto.comp ha).mul hm
  simpa only [integral_zero] using hlimit

end WeightedFace


/-! ## Actual raw slab probabilities and product-reference transport -/

section ProductRepresentation

variable {Data Z : Type*} [MeasurableSpace Data] [TopologicalSpace Z]
  [MeasurableSpace Z] [BorelSpace Z]
  {P : Measure Data} [IsProbabilityMeasure P] {η : Measure Z} [IsFiniteMeasure η]
  {X Y : Data → ℝ} {R : Data → Z} {f : ℝ × Z → ℝ}
  {κ : Kernel (ℝ × Z) ℝ} [IsMarkovKernel κ]

omit [TopologicalSpace Z] [BorelSpace Z] in
/-- An actual measurable probability joint law with a proper Markov disintegration forces its
density-weighted base measure to be a probability measure. No separate mass-one input is needed.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem isProbabilityMeasure_base_of_joint_law
    (hX : Measurable X) (hR : Measurable R) (hY : Measurable Y)
    (_hf : Measurable f)
    (hlaw : P.map (fun ω ↦ ((X ω, R ω), Y ω)) =
      ((volume.prod η).withDensity (fun p ↦ ENNReal.ofReal (f p))) ⊗ₘ κ) :
    IsProbabilityMeasure ((volume.prod η).withDensity (fun p ↦ ENNReal.ofReal (f p))) := by
  have hm := congrArg (fun μ : Measure ((ℝ × Z) × ℝ) ↦ μ univ) hlaw
  rw [Measure.compProd_apply_univ] at hm
  exact ⟨by simpa [Measure.map_apply ((hX.prodMk hR).prodMk hY) MeasurableSet.univ]
    using hm.symm⟩

omit [TopologicalSpace Z] [BorelSpace Z] in
/-- At positive scale, the inverse-scale real probability of the actual scalar face slab equals the
iterated density-weighted conditional-window integral. All rest coordinates remain in the
conditioning base.

Local shrinking-window ingredient for van der Vaart and Wellner (2023), Lemmas 3.13.17 and
3.13.19, pp. 577–579. -/
theorem inv_mul_slabProbability_eq_integral_face
    (hX : Measurable X) (hR : Measurable R) (hY : Measurable Y)
    (hf : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    (hlaw : P.map (fun ω ↦ ((X ω, R ω), Y ω)) =
      ((volume.prod η).withDensity (fun p ↦ ENNReal.ofReal (f p))) ⊗ₘ κ)
    (s e : ℝ) {t : ℝ} (ht : 0 < t) :
    t⁻¹ * P.real {ω | |X ω + t * Y ω - s| ≤ t * e} =
      ∫ r, ∫ z, f (s + t * z, r) * windowMass κ (s + t * z, r) z e ∂volume ∂η := by
  classical
  let μ : Measure (ℝ × Z) :=
    (volume.prod η).withDensity (fun p ↦ ENNReal.ofReal (f p))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_base_of_joint_law hX hR hY hf hlaw
  let G : (ℝ × Z) × ℝ → ℝ :=
    {p | |p.1.1 + t * p.2 - s| ≤ t * e}.indicator (fun _ ↦ 1)
  have hG : Measurable G := measurable_const.indicator
    (measurableSet_le (by fun_prop) measurable_const)
  have hG0 : ∀ p, 0 ≤ G p := fun p ↦ by
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) p
  have hG1 : ∀ p, ‖G p‖ ≤ 1 := fun p ↦ by
    simp only [G, indicator_apply]
    split_ifs <;> norm_num
  have hGi : Integrable G (μ ⊗ₘ κ) :=
    Integrable.of_bound hG.aestronglyMeasurable 1 (Eventually.of_forall hG1)
  let A : ℝ × Z → ℝ := fun p ↦ f p * ∫ y, G (p, y) ∂κ p
  have hInner : Integrable (fun p ↦ ∫ y, G (p, y) ∂κ p) μ := by
    have hi := (Measure.integrable_compProd_iff hG.aestronglyMeasurable).1 hGi |>.2
    have hnorm : ∀ p, ‖G p‖ = G p := fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG0 p)]
    simpa only [hnorm] using hi
  have hAi : Integrable A (volume.prod η) := by
    have hi := (integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
      (Eventually.of_forall fun p ↦ ENNReal.ofReal_lt_top)).1 hInner
    simpa only [A, ENNReal.toReal_ofReal (hf0 _), smul_eq_mul] using hi
  have hRep : P.real {ω | |X ω + t * Y ω - s| ≤ t * e} =
      ∫ p, A p ∂volume.prod η := by
    rw [← integral_indicator_one (measurableSet_le (by fun_prop) measurable_const)]
    have hid : ∫ ω, {ω | |X ω + t * Y ω - s| ≤ t * e}.indicator 1 ω ∂P =
        ∫ ω, G ((X ω, R ω), Y ω) ∂P := rfl
    rw [hid, ← integral_map ((hX.prodMk hR).prodMk hY).aemeasurable
      hG.aestronglyMeasurable, hlaw, Measure.integral_compProd hGi,
      integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
        (Eventually.of_forall fun p ↦ ENNReal.ofReal_lt_top)]
    simp only [A, ENNReal.toReal_ofReal (hf0 _), smul_eq_mul]
  rw [hRep, integral_prod _ hAi, integral_integral_swap hAi, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun r ↦ ?_
  change t⁻¹ * (∫ x : ℝ, A (x, r)) =
    ∫ z : ℝ, f (s + t * z, r) * windowMass κ (s + t * z, r) z e
  rw [← integral_comp_add_mul_eq (fun x ↦ A (x, r)) s ht]
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  dsimp only [A]
  congr 1
  rw [windowMass, ← integral_indicator_one measurableSet_closedBall]
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  have hiff : |(s + t * z) + t * y - s| ≤ t * e ↔ y ∈ closedBall (-z) e := by
    rw [show (s + t * z) + t * y - s = t * (y + z) by ring,
      abs_mul, abs_of_pos ht, mul_le_mul_iff_right₀ ht]
    simp only [mem_closedBall, Real.dist_eq, sub_neg_eq_add]
  change (if |s + t * z + t * y - s| ≤ t * e then (1 : ℝ) else 0) =
    (if y ∈ closedBall (-z) e then (1 : ℝ) else 0)
  simp only [hiff]

omit [TopologicalSpace Z] [BorelSpace Z] [IsMarkovKernel κ] in
/-- An output kernel supported on the stated interval has zero window mass when the offset is
farther than M+1 and the window radius is at most one.

Local shrinking-window ingredient for van der Vaart and Wellner (2023), Lemmas 3.13.17 and
3.13.19, pp. 577–579. -/
theorem windowMass_eq_zero_outside_offset
    {M e z : ℝ} (he : e ≤ 1) (hz : M + 1 < |z|)
    (a : ℝ × Z) (hsupp : κ a (Icc (-M) M)ᶜ = 0) :
    windowMass κ a z e = 0 := by
  have hsub : closedBall (-z) e ⊆ (Icc (-M) M)ᶜ := by
    intro y hy hmem
    have hya : |y| ≤ M := abs_le.2 hmem
    have hsum : |z + y| ≤ e := by
      simpa only [mem_closedBall, Real.dist_eq, sub_neg_eq_add, add_comm] using hy
    have htri : |z| ≤ |z + y| + |y| := by
      simpa only [add_sub_cancel_right, abs_neg] using abs_sub (z + y) y
    linarith
  have hzero := measure_mono_null hsub hsupp
  simp only [windowMass, measureReal_def, hzero, ENNReal.toReal_zero]

end ProductRepresentation

section CoordinateSplit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Measurable coordinate recoding that joins the remaining coordinates and the selected scalar
coordinate into a full vector.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
noncomputable def joinCoordinate (j : ι) :
    ((({k : ι // k ≠ j} → ℝ) × ℝ) ≃ᵐ (ι → ℝ)) :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option {k : ι // k ≠ j} ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) (Equiv.optionSubtypeNe j))

/-- Joining the rest-coordinate product reference and scalar Lebesgue measure gives the explicit
full-coordinate reference.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem reference_map_joinCoordinate (j : ι) :
    ((reference (ι := {k : ι // k ≠ j})).prod volume).map (joinCoordinate j) =
      reference (ι := ι) := by
  rw [joinCoordinate, MeasurableEquiv.coe_trans, ← Measure.map_map
    (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ)
      (Equiv.optionSubtypeNe j)).measurable
    (MeasurableEquiv.piOptionEquivProd
      (fun _ : Option {k : ι // k ≠ j} ↦ ℝ)).symm.measurable]
  have hp := Measure.pi_map_piOptionEquivProd
    (β := fun _ : Option {k : ι // k ≠ j} ↦ ℝ)
    (fun _ : Option {k : ι // k ≠ j} ↦ (volume : Measure ℝ))
  have hc := Measure.pi_map_piCongrLeft (Equiv.optionSubtypeNe j)
    (β := fun _ : ι ↦ ℝ) (fun _ : ι ↦ (volume : Measure ℝ))
  dsimp only [reference]
  rw [hp, hc]

/-- The inverse joining map sends the full reference to the product in rest-then-scalar order. No
volume identification is implicit.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem reference_map_splitCoordinate (j : ι) :
    (reference (ι := ι)).map (joinCoordinate j).symm =
      (reference (ι := {k : ι // k ≠ j})).prod volume := by
  rw [← reference_map_joinCoordinate j, MeasurableEquiv.map_symm_map]

end CoordinateSplit


section ActualSlabLimit

variable {Data Z : Type*} [MeasurableSpace Data] [TopologicalSpace Z]
  [MeasurableSpace Z] [BorelSpace Z]
  {P : Measure Data} [IsProbabilityMeasure P] {η : Measure Z} [IsFiniteMeasure η]
  {X Y : Data → ℝ} {R : Data → Z} {f : ℝ × Z → ℝ}
  {κ : Kernel (ℝ × Z) ℝ} [IsMarkovKernel κ]

-- Fixed-radius cutoff converts the exact unbounded-offset representation into the
-- same bounded-offset integral treated by the atom-tolerant joint DCT theorem.
omit [TopologicalSpace Z] [BorelSpace Z] in
/-- For positive scale and window radius at most one, bounded conditional outputs restrict the exact
inverse-scale slab integral to a fixed compact offset interval.

Local shrinking-window ingredient for van der Vaart and Wellner (2023), Lemmas 3.13.17 and
3.13.19, pp. 577–579. -/
theorem inv_mul_slabProbability_eq_bounded_face
    (hX : Measurable X) (hR : Measurable R) (hY : Measurable Y)
    (hf : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {F : ℝ} (hF : ∀ p, |f p| ≤ F)
    (hlaw : P.map (fun ω ↦ ((X ω, R ω), Y ω)) =
      ((volume.prod η).withDensity (fun p ↦ ENNReal.ofReal (f p))) ⊗ₘ κ)
    {M : ℝ} (hsupp : ∀ a, κ a (Icc (-M) M)ᶜ = 0)
    (s e : ℝ) (he : e ≤ 1) {t : ℝ} (ht : 0 < t) :
    t⁻¹ * P.real {ω | |X ω + t * Y ω - s| ≤ t * e} =
      ∫ p : Z × ℝ, f (s + t * p.2, p.1) *
        windowMass κ (s + t * p.2, p.1) p.2 e
        ∂η.prod (volume.restrict (Icc (-(M + 1)) (M + 1))) := by
  let A : Z × ℝ → ℝ := fun p ↦ f (s + t * p.2, p.1) *
    windowMass κ (s + t * p.2, p.1) p.2 e
  have hAa : Measurable A := (hf.comp (by fun_prop)).mul
    (measurable_windowMass κ _ (by fun_prop) _ measurable_snd e)
  have hAb : ∀ p, ‖A p‖ ≤ max F 0 := by
    intro p
    rw [Real.norm_eq_abs]
    dsimp only [A]
    rw [abs_mul, abs_of_nonneg (windowMass_nonneg _ _ _ _)]
    have hFp : |f (s + t * p.2, p.1)| ≤ F := hF (s + t * p.2, p.1)
    have hF0 : 0 ≤ F := (abs_nonneg (f (s + t * p.2, p.1))).trans hFp
    exact (mul_le_mul hFp (windowMass_le_one _ _ _ _)
      (windowMass_nonneg _ _ _ _) hF0).trans (by simp)
  have hAi : Integrable A
      (η.prod (volume.restrict (Icc (-(M + 1)) (M + 1)))) :=
    Integrable.of_bound hAa.aestronglyMeasurable (max F 0) (Eventually.of_forall hAb)
  rw [inv_mul_slabProbability_eq_integral_face hX hR hY hf hf0 hlaw s e ht,
    integral_prod _ hAi]
  apply integral_congr_ae
  refine Eventually.of_forall fun r ↦ ?_
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
    have hza : M + 1 < |z| := by
      by_contra h
      exact hz (abs_le.1 (le_of_not_gt h))
    have hm := windowMass_eq_zero_outside_offset (κ := κ) he hza
      (s + t * z, r) (hsupp _)
    simp only [hm, mul_zero])).symm

-- This is an ACTUAL probability conclusion, not a restated integral-limit oracle.
-- Positivity is eventual via nhdsGT, so an initial t0=0 remains allowed.
/-- With bounded continuous nonnegative density and bounded proper conditional outputs, actual
inverse-scale slab probabilities tend to zero when scale and relative window width vanish and
the full-base kernel is weakly continuous along the limiting face.

Local shrinking-window ingredient for van der Vaart and Wellner (2023), Lemmas 3.13.17 and
3.13.19, pp. 577–579. -/
theorem tendsto_inv_mul_slabProbability_product
    (hX : Measurable X) (hR : Measurable R) (hY : Measurable Y)
    (hf : Continuous f) (hf0 : ∀ p, 0 ≤ f p) {F : ℝ} (hF : ∀ p, |f p| ≤ F)
    (hlaw : P.map (fun ω ↦ ((X ω, R ω), Y ω)) =
      ((volume.prod η).withDensity (fun p ↦ ENNReal.ofReal (f p))) ⊗ₘ κ)
    {M : ℝ} (hsupp : ∀ a, κ a (Icc (-M) M)ᶜ = 0)
    {s t e : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    (ht : Tendsto t atTop (𝓝[>] 0)) (he : Tendsto e atTop (𝓝 0))
    (hκ : ∀ r, IsWeaklyContinuousAt κ (s₀, r)) :
    Tendsto (fun n ↦ (t n)⁻¹ *
      P.real {ω | |X ω + t n * Y ω - s n| ≤ t n * e n}) atTop (𝓝 0) := by
  have hlim := tendsto_integral_weighted_face_window η κ hf hF hs
    (tendsto_nhds_of_tendsto_nhdsWithin ht) he hκ (M + 1)
  apply hlim.congr'
  filter_upwards [ht self_mem_nhdsWithin, he.eventually (gt_mem_nhds zero_lt_one)]
    with n htn hen
  exact (inv_mul_slabProbability_eq_bounded_face hX hR hY hf.measurable hf0 hF hlaw
    hsupp (s n) (e n) hen.le htn).symm

-- Uniform perturbation of the actual direction only enlarges the vanishing radius.
-- The one fixed whole-conditioned kernel of the limit direction is sufficient.
/-- Vanishing inverse-scale slab outer mass is preserved under actual pointwise uniform
approximation of scalar directions. Perturbing directions need not be measurable;
only the limiting direction uses its actual full-base conditional law. For measurable
events the outer mass is the usual probability.

Local shrinking-window ingredient for van der Vaart and Wellner (2023), Lemmas 3.13.17 and
3.13.19, pp. 577–579. -/
theorem tendsto_inv_mul_slabProbability_of_direction_perturbation
    (hX : Measurable X) (hR : Measurable R) (hY : Measurable Y)
    (hf : Continuous f) (hf0 : ∀ p, 0 ≤ f p) {F : ℝ} (hF : ∀ p, |f p| ≤ F)
    (hlaw : P.map (fun ω ↦ ((X ω, R ω), Y ω)) =
      ((volume.prod η).withDensity (fun p ↦ ENNReal.ofReal (f p))) ⊗ₘ κ)
    {M : ℝ} (hsupp : ∀ a, κ a (Icc (-M) M)ᶜ = 0)
    {Yn : ℕ → Data → ℝ} {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hYn : ∀ n ω, |Yn n ω - Y ω| ≤ d n)
    {s t e : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    (ht : Tendsto t atTop (𝓝[>] 0)) (he : Tendsto e atTop (𝓝 0))
    (hκ : ∀ r, IsWeaklyContinuousAt κ (s₀, r)) :
    Tendsto (fun n ↦ (t n)⁻¹ *
      P.real {ω | |X ω + t n * Yn n ω - s n| ≤ t n * e n}) atTop (𝓝 0) := by
  have hlim := tendsto_inv_mul_slabProbability_product hX hR hY hf hf0 hF hlaw
    hsupp hs ht (by simpa using he.add hd) hκ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [ht self_mem_nhdsWithin] with n htn
    change 0 < t n at htn
    exact mul_nonneg (inv_nonneg.2 htn.le) measureReal_nonneg
  · filter_upwards [ht self_mem_nhdsWithin] with n htn
    change 0 < t n at htn
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 htn.le)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    change |X ω + t n * Yn n ω - s n| ≤ t n * e n at hω
    change |X ω + t n * Y ω - s n| ≤ t n * (e n + d n)
    have htri : |X ω + t n * Y ω - s n| ≤
        |X ω + t n * Yn n ω - s n| + t n * |Yn n ω - Y ω| := by
      calc
        _ = |(X ω + t n * Yn n ω - s n) - t n * (Yn n ω - Y ω)| := by
          congr 1
          ring
        _ ≤ _ := by
          have hsub := abs_sub (X ω + t n * Yn n ω - s n) (t n * (Yn n ω - Y ω))
          simpa only [abs_mul, abs_of_pos htn] using hsub
    have hpert := mul_le_mul_of_nonneg_left (hYn n ω) htn.le
    exact htri.trans (by nlinarith [hω])


end ActualSlabLimit

-- Compactness device for uniform local bounds; only used after the sequential
-- statement has been derived from the actual joint law.
private theorem eventually_uniform_le_of_sequential_null
    {A : Type*} [MetricSpace A] {K : Set A} (hK : IsCompact K) (Q : ℕ → A → ℝ)
    (hseq : ∀ (ns : ℕ → ℕ), Tendsto ns atTop atTop →
      ∀ a ∈ K, ∀ p : ℕ → A, (∀ k, p k ∈ K) → Tendsto p atTop (𝓝 a) →
        Tendsto (fun k ↦ Q (ns k) (p k)) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ a ∈ K, Q n a ≤ ε := by
  intro ε hε
  classical
  by_contra h
  rw [Filter.not_eventually] at h
  have hf : ∃ᶠ n in atTop, ∃ a ∈ K, ε < Q n a := h.mono fun n hn ↦ by
    push Not at hn
    exact hn
  obtain ⟨ns, hns, hbad⟩ := subseq_forall_of_frequently
    (x := fun n : ℕ ↦ n) (p := fun n ↦ ∃ a ∈ K, ε < Q n a) (l := atTop)
    tendsto_id hf
  choose p hpK hpbad using hbad
  obtain ⟨a, haK, φ, hφ, hp⟩ := hK.tendsto_subseq hpK
  have hlim := hseq (fun k ↦ ns (φ k)) (hns.comp hφ.tendsto_atTop) a haK
    (p ∘ φ) (fun k ↦ hpK (φ k)) hp
  have hle : ε ≤ 0 := ge_of_tendsto' hlim fun k ↦ (hpbad (φ k)).le
  exact (not_le_of_gt hε) hle

-- A positive coefficient even for E=0; there is no E≠0/nonempty-coordinate premise.
private theorem operator_eval_sub_le
    {Data H ι : Type*} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞) (h k : H) (x : Data) (j : ι) :
    |(E h) x j - (E k) x j| ≤ max ‖E‖ 1 * ‖h - k‖ := by
  have heq : ((E (h - k)) x) j = (E h) x j - (E k) x j := by
    rw [map_sub, FunLike.coe_sub]
    rfl
  calc
    _ = ‖((E (h - k)) x) j‖ := by rw [heq, Real.norm_eq_abs]
    _ ≤ ‖(E (h - k)) x‖ := norm_le_pi_norm _ j
    _ ≤ ‖E (h - k)‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ x
    _ ≤ ‖E‖ * ‖h - k‖ := E.le_opNorm _
    _ ≤ max ‖E‖ 1 * ‖h - k‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)



/-! ## Whole-law coordinate reparameterization and compact rest support -/

section MeasurableTransport

variable {A B Y : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]

-- Density reparameterization by an ACTUAL measurable equivalence; no Jacobian or
-- implicit pair/Pi-volume identification is invoked.
/-- Under a measurable equivalence, a weighted measure pushes forward to the inverse-composed weight
over the pushed base measure. A Jacobian or a reference-volume identity is not assumed by this
identity.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem map_withDensity_equiv (μ : Measure A) (e : A ≃ᵐ B) (f : A → ℝ≥0∞) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun b ↦ f (e.symm b)) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS,
    withDensity_apply _ (hS.preimage e.measurable), withDensity_apply _ hS,
    Measure.restrict_map e.measurable hS, lintegral_map_equiv]
  simp only [e.symm_apply_apply]

-- This changes only the conditioning representation. It does not replace a whole
-- conditioning variable by a coordinate projection.
/-- An invertible measurable recoding of the first component transports the base measure and
composes the proper kernel with the inverse recoding. The output is left unchanged.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem map_compProd_first_equiv (μ : Measure A) [SFinite μ]
    (κ : Kernel A Y) [IsMarkovKernel κ] (e : A ≃ᵐ B) :
    (μ ⊗ₘ κ).map (Prod.map e (id : Y → Y)) =
      μ.map e ⊗ₘ κ.comap e.symm e.symm.measurable := by
  have hm : Measurable (Prod.map e (id : Y → Y)) :=
    (e.measurable.comp measurable_fst).prodMk measurable_snd
  ext S hS
  rw [Measure.map_apply hm hS, Measure.compProd_apply (hS.preimage hm),
    Measure.compProd_apply hS, lintegral_map_equiv]
  apply lintegral_congr
  intro a
  rw [Kernel.comap_apply]
  simp only [e.symm_apply_apply]
  congr 1

/-- Transport an actual joint pushforward through an invertible recoding of its whole conditioning
variable, keeping the same output and proper conditional kernel.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem map_joint_law_first_equiv
    {Data : Type*} [MeasurableSpace Data] (P : Measure Data)
    {U : Data → A} {W : Data → Y} (hU : Measurable U) (hW : Measurable W)
    (κ : Kernel A Y) [IsMarkovKernel κ] [SFinite (P.map U)]
    (hlaw : P.map (fun x ↦ (U x, W x)) = P.map U ⊗ₘ κ) (e : A ≃ᵐ B) :
    P.map (fun x ↦ (e (U x), W x)) =
      (P.map U).map e ⊗ₘ κ.comap e.symm e.symm.measurable := by
  have hm : Measurable (Prod.map e (id : Y → Y)) :=
    (e.measurable.comp measurable_fst).prodMk measurable_snd
  rw [← map_compProd_first_equiv (P.map U) κ e, ← hlaw,
    Measure.map_map hm (hU.prodMk hW)]
  rfl

-- A support restriction is an equality of the original density measure, not a
-- renormalized/reconditioned model.
/-- A weight that is pointwise zero outside a measurable set defines the same weighted measure after
restricting the base to that set.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem withDensity_eq_restrict_base_of_zero_off (μ : Measure A)
    (f : A → ℝ≥0∞) {C : Set A} (hC : MeasurableSet C)
    (hz : ∀ a ∉ C, f a = 0) :
    μ.withDensity f = (μ.restrict C).withDensity f := by
  have hnull : μ.withDensity f Cᶜ = 0 := by
    rw [withDensity_apply _ hC.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem hC.compl] with a ha
    exact hz a ha
  have hae : ∀ᵐ a ∂μ.withDensity f, a ∈ C := by
    rw [ae_iff]
    exact hnull
  rw [← restrict_withDensity hC]
  exact (Measure.restrict_eq_self_of_ae_mem hae).symm

end MeasurableTransport

section RestRestriction

variable {Z : Type*} [MeasurableSpace Z]

/-- If a product weight vanishes whenever the rest coordinate leaves a measurable set, restricting
only that rest reference preserves the weighted product measure.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem product_density_eq_restricted_rest
    (η : Measure Z) [SFinite η] (f : ℝ × Z → ℝ≥0∞) {C : Set Z} (hC : MeasurableSet C)
    (hz : ∀ p, p.2 ∉ C → f p = 0) :
    (volume.prod η).withDensity f = (volume.prod (η.restrict C)).withDensity f := by
  have h := withDensity_eq_restrict_base_of_zero_off (volume.prod η) f
    (MeasurableSet.univ.prod hC) (fun p hp ↦ hz p (by simpa only
      [mem_prod, mem_univ, true_and] using hp))
  simpa only [← Measure.prod_restrict, Measure.restrict_univ] using h

end RestRestriction

section ExplicitCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Measurable recoding of a full vector into the selected scalar coordinate first and all remaining
coordinates second.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
noncomputable def splitCoordinate (j : ι) :
    (ι → ℝ) ≃ᵐ (ℝ × ({k : ι // k ≠ j} → ℝ)) :=
  (joinCoordinate (ι := ι) j).symm.trans
    (MeasurableEquiv.prodComm : (({k : ι // k ≠ j} → ℝ) × ℝ) ≃ᵐ
      (ℝ × ({k : ι // k ≠ j} → ℝ)))

omit [Fintype ι] in
/-- The scalar-first recoding evaluates to the selected coordinate paired with the unchanged
remaining coordinates.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem splitCoordinate_apply (j : ι) (v : ι → ℝ) :
    splitCoordinate j v = (v j, fun k ↦ v k.1) := rfl

omit [Fintype ι] in
/-- The scalar-first finite-coordinate recoding is continuous.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem continuous_splitCoordinate (j : ι) : Continuous (splitCoordinate j) := by
  change Continuous (fun v : ι → ℝ ↦ (v j, fun k : {k : ι // k ≠ j} ↦ v k.1))
  exact (continuous_apply j).prodMk (continuous_pi fun k ↦ continuous_apply k.1)

omit [Fintype ι] in
/-- The inverse scalar-first coordinate recoding is continuous.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem continuous_splitCoordinate_symm (j : ι) :
    Continuous (splitCoordinate j).symm := by
  have hself (p : ℝ × ({k : ι // k ≠ j} → ℝ)) :
      ((splitCoordinate j).symm p) j = p.1 := by
    have h := congrArg Prod.fst ((splitCoordinate j).apply_symm_apply p)
    exact h
  have hother (p : ℝ × ({k : ι // k ≠ j} → ℝ)) (k : {k : ι // k ≠ j}) :
      ((splitCoordinate j).symm p) k.1 = p.2 k := by
    have h := congrFun (congrArg Prod.snd ((splitCoordinate j).apply_symm_apply p)) k
    exact h
  apply continuous_pi
  intro k
  by_cases hk : k = j
  · have heq : (fun p : ℝ × ({k : ι // k ≠ j} → ℝ) ↦
        ((splitCoordinate j).symm p) k) = fun p ↦ p.1 := by
      funext p
      rw [hk]
      exact hself p
    rw [heq]
    exact continuous_fst
  · have heq : (fun p : ℝ × ({k : ι // k ≠ j} → ℝ) ↦
        ((splitCoordinate j).symm p) k) = fun p ↦ p.2 ⟨k, hk⟩ := by
      funext p
      exact hother p ⟨k, hk⟩
    rw [heq]
    exact (continuous_apply (⟨k, hk⟩ : {k : ι // k ≠ j})).comp continuous_snd

end ExplicitCoordinates


section ScalarFirstLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Scalar-first splitting is inverse joining followed by interchange of the two product components.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem splitCoordinate_eq_join_symm_swap (j : ι) :
    splitCoordinate j = (joinCoordinate j).symm.trans MeasurableEquiv.prodComm := rfl

/-- Scalar-first splitting sends the explicit full product reference to scalar Lebesgue measure
times the rest-coordinate reference.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem reference_map_scalarFirst (j : ι) :
    (reference (ι := ι)).map (splitCoordinate j) =
      volume.prod (reference (ι := {k : ι // k ≠ j})) := by
  have : SFinite (reference (ι := {k : ι // k ≠ j})) := by
    change SFinite (Measure.pi (fun _ : {k : ι // k ≠ j} ↦ (volume : Measure ℝ)))
    infer_instance
  rw [splitCoordinate_eq_join_symm_swap, MeasurableEquiv.coe_trans,
    ← Measure.map_map MeasurableEquiv.prodComm.measurable (joinCoordinate j).symm.measurable,
    reference_map_splitCoordinate]
  exact Measure.prod_swap

/-- A joint density law transported to scalar-first coordinates has the inverse-composed density
over the explicitly transported product reference.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem densityLaw_map_scalarFirst (j : ι) (f : (ι → ℝ) → ℝ) :
    ((reference (ι := ι)).withDensity (fun v ↦ ENNReal.ofReal (f v))).map
      (splitCoordinate j) =
      (volume.prod (reference (ι := {k : ι // k ≠ j}))).withDensity
        (fun p ↦ ENNReal.ofReal (f ((splitCoordinate j).symm p))) := by
  rw [map_withDensity_equiv, reference_map_scalarFirst]

/-- Project only the OUTPUT to its selected coordinate, then recode the entire conditioning vector
as scalar plus rest. This construction does not condition on the scalar coordinate alone.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
noncomputable def scalarFirstKernel (j : ι) (κ : Kernel (ι → ℝ) (ι → ℝ)) :
    Kernel (ℝ × ({k : ι // k ≠ j} → ℝ)) ℝ :=
  (κ.map (fun y ↦ y j)).comap (splitCoordinate j).symm
    (splitCoordinate j).symm.measurable

omit [Fintype ι] in
/-- A proper whole-vector Markov kernel remains proper after scalar output projection and invertible
recoding of its whole base.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem scalarFirstKernel_isMarkov (j : ι)
    (κ : Kernel (ι → ℝ) (ι → ℝ)) [IsMarkovKernel κ] :
    IsMarkovKernel (scalarFirstKernel j κ) := by
  have : IsMarkovKernel (κ.map (fun y ↦ y j)) :=
    Kernel.IsMarkovKernel.map κ (measurable_pi_apply j)
  unfold scalarFirstKernel
  infer_instance

/-- Weak continuity of the whole-base kernel survives continuous scalar output projection and
continuous inverse recoding of the full base.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem scalarFirstKernel_weaklyContinuous (j : ι)
    (κ : Kernel (ι → ℝ) (ι → ℝ)) (hκ : IsWeaklyContinuous κ) :
    IsWeaklyContinuous (scalarFirstKernel j κ) := by
  intro p φ
  have h := (hκ ((splitCoordinate j).symm p)).map
    (measurable_pi_apply j) (continuous_apply j)
  change ContinuousAt (fun q ↦ ∫ y, φ y ∂(κ.map (fun y ↦ y j))
    ((splitCoordinate j).symm q)) p
  exact (h φ).comp' (continuous_splitCoordinate_symm j).continuousAt

omit [Fintype ι] in
/-- The actual law of the recoded RAW vector and selected direction coordinate has the recoded full
RAW base and scalar-output kernel. All RAW conditioning coordinates are retained.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem actual_joint_law_scalarFirst
    {Data : Type*} [MeasurableSpace Data] (P : Measure Data) [IsProbabilityMeasure P]
    {U W : Data → ι → ℝ} (hU : Measurable U) (hW : Measurable W)
    (κ : Kernel (ι → ℝ) (ι → ℝ)) [IsMarkovKernel κ]
    (hlaw : P.map (fun x ↦ (U x, W x)) = P.map U ⊗ₘ κ) (j : ι) :
    P.map (fun x ↦ ((U x j, fun k : {k : ι // k ≠ j} ↦ U x k.1), W x j)) =
      (P.map U).map (splitCoordinate j) ⊗ₘ scalarFirstKernel j κ := by
  have : IsMarkovKernel (κ.map (fun y ↦ y j)) :=
    Kernel.IsMarkovKernel.map κ (measurable_pi_apply j)
  have hmap : Measurable (Prod.map (id : (ι → ℝ) → ι → ℝ) (fun y : ι → ℝ ↦ y j)) :=
    measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
  have houtput : P.map (fun x ↦ (U x, W x j)) = P.map U ⊗ₘ κ.map (fun y ↦ y j) := by
    rw [Measure.compProd_map (measurable_pi_apply j), ← hlaw,
      Measure.map_map hmap (hU.prodMk hW)]
    rfl
  have he := map_joint_law_first_equiv P hU ((measurable_pi_apply j).comp hW)
    (κ.map (fun y ↦ y j)) houtput (splitCoordinate j)
  exact he

/-- When the recoded density vanishes outside the stated rest set, the actual scalar-output
disintegration uses a restricted rest reference without changing the whole conditioning
information.

Local measure-transport identity used for van der Vaart and Wellner (2023), Lemma 3.13.17, pp.
577–578. -/
theorem actual_joint_law_scalarFirst_restrict
    {Data : Type*} [MeasurableSpace Data] (P : Measure Data) [IsProbabilityMeasure P]
    {U W : Data → ι → ℝ} (hU : Measurable U) (hW : Measurable W)
    (κ : Kernel (ι → ℝ) (ι → ℝ)) [IsMarkovKernel κ]
    (hlaw : P.map (fun x ↦ (U x, W x)) = P.map U ⊗ₘ κ)
    (f : (ι → ℝ) → ℝ)
    (hUlaw : P.map U = (reference (ι := ι)).withDensity
      (fun v ↦ ENNReal.ofReal (f v)))
    (j : ι) {C : Set ({k : ι // k ≠ j} → ℝ)} (hC : MeasurableSet C)
    (hz : ∀ p : ℝ × ({k : ι // k ≠ j} → ℝ), p.2 ∉ C →
      f ((splitCoordinate j).symm p) = 0) :
    P.map (fun x ↦ ((U x j, fun k : {k : ι // k ≠ j} ↦ U x k.1), W x j)) =
      (volume.prod ((reference (ι := {k : ι // k ≠ j})).restrict C)).withDensity
        (fun p ↦ ENNReal.ofReal (f ((splitCoordinate j).symm p))) ⊗ₘ
          scalarFirstKernel j κ := by
  have : SFinite (reference (ι := {k : ι // k ≠ j})) := by
    change SFinite (Measure.pi (fun _ : {k : ι // k ≠ j} ↦ (volume : Measure ℝ)))
    infer_instance
  rw [actual_joint_law_scalarFirst P hU hW κ hlaw j, hUlaw,
    densityLaw_map_scalarFirst]
  congr 1
  exact product_density_eq_restricted_rest _ _ hC fun p hp ↦ by
    rw [hz p hp, ENNReal.ofReal_zero]


end ScalarFirstLaw


section ActualJointFace

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- Continuity and nonnegativity turn an almost-everywhere bound on the actual RAW vector into
pointwise vanishing of its density off the corresponding closed coordinate box.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem density_eq_zero_off_raw_box {Data : Type*} [MeasurableSpace Data]
    {P : Measure Data} [IsProbabilityMeasure P] {U : Data → ι → ℝ}
    (hU : Measurable U) {f : (ι → ℝ) → ℝ} (hf : Continuous f) (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map U = (reference (ι := ι)).withDensity (fun v ↦ ENNReal.ofReal (f v)))
    {B : ℝ} (hUb : ∀ᵐ x ∂P, ∀ j, |U x j| ≤ B) :
    ∀ v ∉ Icc (fun _ ↦ -B) (fun _ ↦ B), f v = 0 := by
  have : Measure.IsOpenPosMeasure (reference (ι := ι)) := by
    change Measure.IsOpenPosMeasure (Measure.pi (fun _ : ι ↦ (volume : Measure ℝ)))
    infer_instance
  apply density_eq_zero_off_closed (μ := reference (ι := ι))
    (C := Icc (fun _ ↦ -B) (fun _ ↦ B)) hf hf0 isClosed_Icc
  rw [← hlaw, Measure.map_apply hU isClosed_Icc.measurableSet.compl]
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [hUb] with x hx
  exact fun h ↦ h ⟨fun j ↦ (abs_le.1 (hx j)).1, fun j ↦ (abs_le.1 (hx j)).2⟩

omit [DecidableEq ι] in
/-- The explicit finite-product reference restricted to a compact coordinate box is finite. Empty
boxes and zero remaining coordinates retain their literal meanings.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem isFiniteMeasure_reference_restrict_box (B : ℝ) :
    IsFiniteMeasure ((reference (ι := ι)).restrict
      (Icc (fun _ ↦ -B) (fun _ ↦ B))) := by
  have : IsFiniteMeasureOnCompacts (reference (ι := ι)) := by
    change IsFiniteMeasureOnCompacts (Measure.pi (fun _ : ι ↦ (volume : Measure ℝ)))
    infer_instance
  constructor
  simpa only [Measure.restrict_apply_univ] using
    (isCompact_Icc.measure_lt_top (μ := reference (ι := ι)))

/-- Clipping the whole output vector at a nonnegative radius places its selected scalar output
inside the same closed interval at every scalar-plus-rest base point.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem scalarFirstKernel_clip_compl_interval
    (κ : Kernel (ι → ℝ) (ι → ℝ)) (j : ι) {M : ℝ} (hM : 0 ≤ M)
    (p : ℝ × ({k : ι // k ≠ j} → ℝ)) :
    (scalarFirstKernel j (κ.map (clip M))) p (Icc (-M) M)ᶜ = 0 := by
  rw [scalarFirstKernel, Kernel.comap_apply,
    Kernel.map_apply _ (measurable_pi_apply j),
    Measure.map_apply (measurable_pi_apply j) isClosed_Icc.measurableSet.compl]
  refine measure_mono_null ?_
    (clipped_kernel_compl_box κ hM ((splitCoordinate j).symm p))
  intro v hv hbox
  exact hv ⟨hbox.1 j, hbox.2 j⟩

/-- For bounded RAW vectors with continuous nonnegative joint density, original face
outer masses vanish after inverse-scale normalization when relative widths and uniform
direction perturbations tend to zero. Perturbing directions need not be measurable.
Only the limiting direction uses its proper weakly continuous WHOLE-conditioned kernel;
conditional atoms are allowed. Measurable face events have their ordinary probabilities.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem tendsto_inv_mul_joint_face_of_direction_perturbation
    {Data : Type*} [MeasurableSpace Data] {P : Measure Data} [IsProbabilityMeasure P]
    {U Y : Data → ι → ℝ} (hU : Measurable U) (hY : Measurable Y)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) (hf0 : ∀ v, 0 ≤ f v)
    (hUlaw : P.map U = (reference (ι := ι)).withDensity
      (fun v ↦ ENNReal.ofReal (f v)))
    {B : ℝ} (hUb : ∀ x j, |U x j| ≤ B)
    (κ : Kernel (ι → ℝ) (ι → ℝ)) [IsMarkovKernel κ]
    (hjoint : P.map (fun x ↦ (U x, Y x)) = P.map U ⊗ₘ κ)
    (hκ : IsWeaklyContinuous κ) {M : ℝ} (hM : 0 ≤ M)
    (hYb : ∀ x j, |Y x j| ≤ M)
    {Yn : ℕ → Data → ι → ℝ} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hYn : ∀ n x j, |Yn n x j - Y x j| ≤ d n)
    (j : ι) {s t e : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    (ht : Tendsto t atTop (𝓝[>] 0)) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n ↦ (t n)⁻¹ * P.real
      {x | |U x j + t n * Yn n x j - s n| ≤ t n * e n}) atTop (𝓝 0) := by
  classical
  let Kc : Kernel (ι → ℝ) (ι → ℝ) := κ.map (clip M)
  have : IsMarkovKernel Kc :=
    Kernel.IsMarkovKernel.map κ (continuous_clip (ι := ι) M).measurable
  have hPc : P.map (fun x ↦ (U x, Y x)) = P.map U ⊗ₘ Kc :=
    (compProd_clip_eq_of_joint_law hU hY κ hjoint
      (Eventually.of_forall hYb)).symm
  let C : Set ({k : ι // k ≠ j} → ℝ) := Icc (fun _ ↦ -B) (fun _ ↦ B)
  let η : Measure ({k : ι // k ≠ j} → ℝ) :=
    (reference (ι := {k : ι // k ≠ j})).restrict C
  have : IsFiniteMeasure η := isFiniteMeasure_reference_restrict_box B
  let fp : (ℝ × ({k : ι // k ≠ j} → ℝ)) → ℝ :=
    fun p ↦ f ((splitCoordinate j).symm p)
  have hzero := density_eq_zero_off_raw_box hU hf hf0 hUlaw
    (Eventually.of_forall hUb)
  have hz : ∀ p : ℝ × ({k : ι // k ≠ j} → ℝ), p.2 ∉ C → fp p = 0 := by
    intro p hp
    apply hzero ((splitCoordinate j).symm p)
    intro hv
    apply hp
    have hcoord : ∀ k : {k : ι // k ≠ j},
        ((splitCoordinate j).symm p) k.1 = p.2 k := fun k ↦ by
      have h := congrFun (congrArg Prod.snd ((splitCoordinate j).apply_symm_apply p)) k
      exact h
    exact ⟨fun k ↦ by rw [← hcoord k]; exact hv.1 k.1,
      fun k ↦ by rw [← hcoord k]; exact hv.2 k.1⟩
  have hprod := actual_joint_law_scalarFirst_restrict P hU hY Kc hPc f hUlaw j
    (C := C) isClosed_Icc.measurableSet hz
  have : IsMarkovKernel (scalarFirstKernel j Kc) := scalarFirstKernel_isMarkov j Kc
  obtain ⟨F, -, hF⟩ := exists_density_bound_of_raw_bound hU hf hf0 hUlaw
    (Eventually.of_forall hUb)
  have hweak : IsWeaklyContinuous (scalarFirstKernel j Kc) :=
    scalarFirstKernel_weaklyContinuous j Kc (fun v ↦ isWeaklyContinuousAt_clip (hκ v) M)
  have hXj : Measurable (fun x : Data ↦ U x j) :=
    (measurable_pi_apply j).comp hU
  have hRest : Measurable (fun x : Data ↦ fun k : {k : ι // k ≠ j} ↦ U x k.1) :=
    measurable_pi_iff.2 fun k : {k : ι // k ≠ j} ↦ (measurable_pi_apply k.1).comp hU
  have hYj : Measurable (fun x : Data ↦ Y x j) :=
    (measurable_pi_apply j).comp hY
  exact tendsto_inv_mul_slabProbability_of_direction_perturbation
    (P := P) (η := η) (X := fun x : Data ↦ U x j)
    (R := fun x : Data ↦ fun k : {k : ι // k ≠ j} ↦ U x k.1)
    (Y := fun x : Data ↦ Y x j) (f := fp) (κ := scalarFirstKernel j Kc)
    (Yn := fun n x ↦ Yn n x j) (d := d) (s := s) (t := t) (e := e) (s₀ := s₀)
    hXj hRest hYj
    (hf.comp (continuous_splitCoordinate_symm j))
    (fun p ↦ hf0 ((splitCoordinate j).symm p))
    (fun p ↦ hF ((splitCoordinate j).symm p)) hprod
    (fun p ↦ scalarFirstKernel_clip_compl_interval κ j hM p)
    hd (fun n x ↦ hYn n x j) hs ht he (fun r ↦ hweak (s₀, r))

end ActualJointFace

section CompactJointDirections

variable [DecidableEq ι]

/-- The joint shrinking-face bound is uniform over compact carrier directions and bounded scalar
thresholds. Carrier evaluations are measurable and have their own actual proper
whole-conditioned weakly continuous kernels; no joint choice or common kernel modulus in the
direction is required. Any null width path is allowed.

Local ingredient for van der Vaart and Wellner (2023), Lemma 3.13.17, pp. 577–578. -/
theorem eventually_uniform_sqrt_mul_joint_face_le
    {Data H : Type*} [MeasurableSpace Data] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P : Measure Data} [IsProbabilityMeasure P] {U : Data → ι → ℝ}
    (hU : Measurable U) {f : (ι → ℝ) → ℝ} (hf : Continuous f) (hf0 : ∀ v, 0 ≤ f v)
    (hUlaw : P.map U = (reference (ι := ι)).withDensity
      (fun v ↦ ENNReal.ofReal (f v)))
    {B : ℝ} (hUb : ∀ x j, |U x j| ≤ B)
    (E : H →L[ℝ] lp (fun _ : Data ↦ ι → ℝ) ∞)
    {K : Set H} (hK : IsCompact K) (hev : ∀ h ∈ K, Measurable fun x ↦ (E h) x)
    (κ : H → Kernel (ι → ℝ) (ι → ℝ))
    (hκM : ∀ h ∈ K, IsMarkovKernel (κ h))
    (hjoint : ∀ h ∈ K, P.map (fun x ↦ (U x, (E h) x)) = P.map U ⊗ₘ κ h)
    (hκ : ∀ h ∈ K, IsWeaklyContinuous (κ h))
    (j : ι) (a b : ℝ) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ (n : ℕ) in atTop, ∀ s ∈ Icc a b, ∀ h ∈ K,
      Real.sqrt n * P.real {x | |U x j + (Real.sqrt n)⁻¹ * (E h) x j - s| ≤
        δ n * (Real.sqrt n)⁻¹} ≤ ε := by
  let Q : ℕ → ℝ × H → ℝ := fun n p ↦ Real.sqrt n * P.real
    {x | |U x j + (Real.sqrt n)⁻¹ * (E p.2) x j - p.1| ≤ δ n * (Real.sqrt n)⁻¹}
  have hseq : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∀ q ∈ Icc a b ×ˢ K, ∀ p : ℕ → ℝ × H, (∀ k, p k ∈ Icc a b ×ˢ K) →
        Tendsto p atTop (𝓝 q) → Tendsto (fun k ↦ Q (ns k) (p k)) atTop (𝓝 0) := by
    intro ns hns q hq p _hpK hp
    have : IsMarkovKernel (κ q.2) := hκM q.2 hq.2
    let M : ℝ := ‖E‖ * ‖q.2‖ + 1
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hYb : ∀ x l, |(E q.2) x l| ≤ M := by
      intro x l
      rw [← Real.norm_eq_abs]
      calc
        _ ≤ ‖(E q.2) x‖ := norm_le_pi_norm _ l
        _ ≤ ‖E q.2‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ x
        _ ≤ ‖E‖ * ‖q.2‖ := E.le_opNorm _
        _ ≤ M := by dsimp [M]; linarith
    let d : ℕ → ℝ := fun k ↦ max ‖E‖ 1 * ‖(p k).2 - q.2‖
    have hd : Tendsto d atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ (p k).2 - q.2) atTop (𝓝 (q.2 - q.2)) :=
        hp.snd_nhds.sub tendsto_const_nhds
      have hh : Tendsto (fun k ↦ ‖(p k).2 - q.2‖) atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero] using hsub.norm
      simpa only [mul_zero] using hh.const_mul (max ‖E‖ 1)
    have hlim := tendsto_inv_mul_joint_face_of_direction_perturbation
      (P := P) (U := U) (Y := fun x ↦ (E q.2) x)
      (Yn := fun k x ↦ (E (p k).2) x) (d := d)
      (s := fun k ↦ (p k).1) (t := fun k ↦ (Real.sqrt (ns k))⁻¹)
      (e := fun k ↦ δ (ns k))
      hU (hev q.2 hq.2) hf hf0 hUlaw hUb (κ q.2) (hjoint q.2 hq.2)
      (hκ q.2 hq.2) hM hYb hd
      (fun k x l ↦ operator_eval_sub_le E (p k).2 q.2 x l) j hp.fst_nhds
      (tendsto_inv_sqrt_nhdsGT_zero.comp hns) (hδ.comp hns)
    apply hlim.congr'
    refine Eventually.of_forall fun k ↦ ?_
    dsimp only [Q]
    rw [inv_inv]
    exact congrArg (fun r : ℝ ↦ Real.sqrt (ns k) * P.real
      {x | |U x j + (Real.sqrt (ns k))⁻¹ * (E (p k).2) x j - (p k).1| ≤ r})
      (mul_comm ((Real.sqrt (ns k))⁻¹) (δ (ns k)))
  have hu := eventually_uniform_le_of_sequential_null (isCompact_Icc.prod hK) Q hseq
  intro ε hε
  filter_upwards [hu ε hε] with n hn s hs h hh
  exact hn (s, h) ⟨hs, hh⟩

end CompactJointDirections

end EmpiricalProcess.JointDensityThinSlabs
