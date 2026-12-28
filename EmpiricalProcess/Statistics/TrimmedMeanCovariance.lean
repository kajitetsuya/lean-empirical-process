/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethodExamplesStopped
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Double-integral covariance of the geometric trimmed mean

The polar derivative of the multivariate trimmed mean in van der Vaart and
Wellner (2023), Example 3.10.35, printed p. 543, expresses its influence function
as a weighted surface integral. Proper Fubini then reduces its covariance to
a double surface integral of the trimming covariance. This is a derived
reduction of that discussion, not a separately displayed formula in the source.
The surface measure is the actual Haar-induced `lam.toSphere`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

private theorem covariance_integrals_of_bounded_centered
    {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (μ : Measure X) [IsProbabilityMeasure μ] (σ : Measure U) [IsFiniteMeasure σ]
    (f g : X → U → ℝ) (hfm : Measurable (Function.uncurry f))
    (hgm : Measurable (Function.uncurry g)) {Cf Cg : ℝ}
    (hCf : 0 ≤ Cf)
    (hf : ∀ x u, ‖f x u‖ ≤ Cf) (hg : ∀ x u, ‖g x u‖ ≤ Cg)
    (hf0 : ∀ u, ∫ x, f x u ∂μ = 0) (hg0 : ∀ u, ∫ x, g x u ∂μ = 0) :
    cov[fun x => ∫ u, f x u ∂σ, fun x => ∫ u, g x u ∂σ; μ] =
      ∫ u, ∫ v, cov[fun x => f x u, fun x => g x v; μ] ∂σ ∂σ := by
  have hfi : Integrable (Function.uncurry f) (μ.prod σ) :=
    Integrable.of_bound hfm.aestronglyMeasurable Cf (Eventually.of_forall fun q => hf q.1 q.2)
  have hgi : Integrable (Function.uncurry g) (μ.prod σ) :=
    Integrable.of_bound hgm.aestronglyMeasurable Cg (Eventually.of_forall fun q => hg q.1 q.2)
  let K : X × (U × U) → ℝ := fun q => f q.1 q.2.1 * g q.1 q.2.2
  have hKm : Measurable K :=
    (hfm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hgm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hKi : Integrable K (μ.prod (σ.prod σ)) := by
    refine Integrable.of_bound hKm.aestronglyMeasurable (Cf * Cg)
      (Eventually.of_forall fun q => ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul (hf _ _) (hg _ _) (norm_nonneg _) hCf)
  have hF0 : ∫ x, ∫ u, f x u ∂σ ∂μ = 0 := by
    rw [integral_integral_swap hfi]
    simp only [hf0, integral_zero]
  have hG0 : ∫ x, ∫ u, g x u ∂σ ∂μ = 0 := by
    rw [integral_integral_swap hgi]
    simp only [hg0, integral_zero]
  simp only [covariance, hF0, hG0, hf0, hg0, sub_zero]
  calc
    (∫ x, (∫ u, f x u ∂σ) * ∫ u, g x u ∂σ ∂μ) =
        ∫ x, ∫ q : U × U, f x q.1 * g x q.2 ∂σ.prod σ ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (integral_prod_mul (f x) (g x)).symm
    _ = ∫ q : U × U, ∫ x, f x q.1 * g x q.2 ∂μ ∂σ.prod σ :=
      integral_integral_swap hKi
    _ = ∫ u, ∫ v, ∫ x, f x u * g x v ∂μ ∂σ ∂σ :=
      integral_prod _ hKi.integral_prod_right

private theorem integrable_pair_product_of_bounded
    {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (μ : Measure X) [IsFiniteMeasure μ] (σ : Measure U) [IsFiniteMeasure σ]
    (f g : X → U → ℝ) (hfm : Measurable (Function.uncurry f))
    (hgm : Measurable (Function.uncurry g)) {Cf Cg : ℝ} (hCf : 0 ≤ Cf)
    (hf : ∀ x u, ‖f x u‖ ≤ Cf) (hg : ∀ x u, ‖g x u‖ ≤ Cg) :
    Integrable (fun q : X × (U × U) => f q.1 q.2.1 * g q.1 q.2.2)
      (μ.prod (σ.prod σ)) := by
  have hmeas : Measurable fun q : X × (U × U) => f q.1 q.2.1 * g q.1 q.2.2 :=
    (hfm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hgm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Cf * Cg)
    (Eventually.of_forall fun q => ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul (hf _ _) (hg _ _) (norm_nonneg _) hCf)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option hygiene false in
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

variable (lam : Measure E) [lam.IsAddHaarMeasure]
  {μ : Measure E} [IsProbabilityMeasure μ] {α ε : ℝ}
  {V : 𝕊 → 𝕊} {p : 𝕊 → ℝ → ℝ}

omit [Nontrivial E] [lam.IsAddHaarMeasure] in
private theorem exists_trimMean_scalar_kernel_bound
    (H : TrimmingHyp μ α ε V p) (c : E) :
    ∃ C : ℝ, 0 ≤ C ∧
      Measurable (fun q : E × 𝕊 => trimInfl μ α V p q.2 q.1 *
        ⟪c, trimMeanWeight lam (trimMap α (halfSpaceCdf μ)) q.2⟫) ∧
      ∀ x u, ‖trimInfl μ α V p u x *
        ⟪c, trimMeanWeight lam (trimMap α (halfSpaceCdf μ)) u⟫‖ ≤ C := by
  obtain ⟨m, hm, hden⟩ := H.exists_denom_lower
  let R : LInf 𝕊 := trimMap α (halfSpaceCdf μ)
  let w : 𝕊 → E := trimMeanWeight lam R
  let B : ℝ := ‖R‖ ^ (Module.finrank ℝ E - 1) * (‖R‖ + ‖trimMeanMap lam R‖)
  have hR : Measurable ⇑R :=
    trimMap_mem_boundedMeasurable H.alpha_pos ⟨μ, inferInstance, rfl⟩
  have hw : Measurable w := (stronglyMeasurable_trimMeanWeight lam hR).measurable
  have hinner : Continuous (fun v : E => ⟪c, v⟫) := continuous_const.inner continuous_id
  have hmeas : Measurable (fun q : E × 𝕊 => trimInfl μ α V p q.2 q.1 * ⟪c, w q.2⟫) :=
    H.measurable_trimInfl_prod.mul (hinner.measurable.comp (hw.comp measurable_snd))
  refine ⟨(1 / m) * (‖c‖ * B), by dsimp only [B]; positivity, hmeas, ?_⟩
  intro x u
  have hwu : ‖w u‖ ≤ B := norm_trimMeanWeight_le lam R u
  have hi : ‖⟪c, w u⟫‖ ≤ ‖c‖ * B :=
    (norm_inner_le_norm c (w u)).trans (mul_le_mul_of_nonneg_left hwu (norm_nonneg c))
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (abs_trimInfl_le hm hden u x) hi (norm_nonneg _) (by positivity)

omit [Nontrivial E] in
/-- Proper triple-product integrability for the covariance reduction of the
geometric trimmed mean (Example 3.10.35, p. 543). The uniform denominator and
surface-weight bounds follow from the full existing `TrimmingHyp`; no extra
moment or integrability conclusion is assumed. -/
theorem TrimmingHyp.integrable_trimMeanCovariance_product
    (H : TrimmingHyp μ α ε V p) (a b : E) :
    Integrable (fun q : E × (𝕊 × 𝕊) =>
      (trimInfl μ α V p q.2.1 q.1 *
        ⟪a, trimMeanWeight lam (trimMap α (halfSpaceCdf μ)) q.2.1⟫) *
      (trimInfl μ α V p q.2.2 q.1 *
        ⟪b, trimMeanWeight lam (trimMap α (halfSpaceCdf μ)) q.2.2⟫))
      (μ.prod (lam.toSphere.prod lam.toSphere)) := by
  obtain ⟨Ca, hCa, hma, hba⟩ := exists_trimMean_scalar_kernel_bound lam H a
  obtain ⟨Cb, _hCb, hmb, hbb⟩ := exists_trimMean_scalar_kernel_bound lam H b
  exact integrable_pair_product_of_bounded μ lam.toSphere
    (fun x u => trimInfl μ α V p u x *
      ⟪a, trimMeanWeight lam (trimMap α (halfSpaceCdf μ)) u⟫)
    (fun x u => trimInfl μ α V p u x *
      ⟪b, trimMeanWeight lam (trimMap α (halfSpaceCdf μ)) u⟫) hma hmb hCa hba hbb

/-- The derived double-surface covariance of the geometric trimmed mean
(Example 3.10.35, p. 543). Its kernel uses the actual closed supporting
half-spaces and Haar-induced surface measure. -/
noncomputable def trimMeanCovariance (μ : Measure E) (α : ℝ)
    (V : 𝕊 → 𝕊) (p : 𝕊 → ℝ → ℝ) (a b : E) : ℝ :=
  let R := trimMap α (halfSpaceCdf μ)
  let d := fun u : 𝕊 => ⟪(V u : E), (u : E)⟫ *
    p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)
  let A := fun u : 𝕊 => trimHalfSpace (V u : E)
    (trimLevel (trimRadius α (halfSpaceProb μ)) V u)
  (trimMeanDen lam R)⁻¹ ^ 2 * ∫ u, ∫ v,
    ((μ.real (A u ∩ A v) - (1 - α) ^ 2) / (d u * d v)) *
      ⟪a, trimMeanWeight lam R u⟫ * ⟪b, trimMeanWeight lam R v⟫
      ∂lam.toSphere ∂lam.toSphere

omit [Nontrivial E] in
private theorem inner_trimMeanInfl_eq_integral
    (H : TrimmingHyp μ α ε V p) (c x : E) :
    ⟪c, trimMeanInfl lam μ α V p x⟫ =
      (trimMeanDen lam (trimMap α (halfSpaceCdf μ)))⁻¹ *
        ∫ u, trimInfl μ α V p u x *
          ⟪c, trimMeanWeight lam (trimMap α (halfSpaceCdf μ)) u⟫ ∂lam.toSphere := by
  obtain ⟨m, hm, hden⟩ := H.exists_denom_lower
  let R : LInf 𝕊 := trimMap α (halfSpaceCdf μ)
  let w : 𝕊 → E := trimMeanWeight lam R
  let C : ℝ := ‖R‖ ^ (Module.finrank ℝ E - 1) * (‖R‖ + ‖trimMeanMap lam R‖)
  have hR : Measurable ⇑R :=
    trimMap_mem_boundedMeasurable H.alpha_pos ⟨μ, inferInstance, rfl⟩
  have hw : StronglyMeasurable w := stronglyMeasurable_trimMeanWeight lam hR
  have hmeas : StronglyMeasurable (fun u : 𝕊 => trimInfl μ α V p u x • w u) :=
    (H.measurable_trimInfl_prod.comp measurable_prodMk_left).stronglyMeasurable.smul hw
  have hi : Integrable (fun u : 𝕊 => trimInfl μ α V p u x • w u) lam.toSphere := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((1 / m) * C)
      (Eventually.of_forall fun u => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_trimInfl_le hm hden u x) (norm_trimMeanWeight_le lam R u)
      (norm_nonneg _) (by positivity)
  rw [H.trimMeanInfl_eq lam x, inner_smul_right]
  congr 1
  rw [← integral_inner hi]
  simp only [inner_smul_right]
  rfl

omit [Nontrivial E] in
/-- Covariance of ALL scalar linear tests of the geometric trimmed-mean
influence function equals the double surface integral derived from the polar
derivative and trimming covariance on p. 543. Proper product integrability
and denominator bounds follow from `TrimmingHyp`. The actual Haar surface
measure need not have mass one. -/
theorem TrimmingHyp.covariance_inner_trimMeanInfl
    (H : TrimmingHyp μ α ε V p) (a b : E) :
    cov[fun x => ⟪a, trimMeanInfl lam μ α V p x⟫,
      fun x => ⟪b, trimMeanInfl lam μ α V p x⟫; μ] =
        trimMeanCovariance lam μ α V p a b := by
  let R : LInf 𝕊 := trimMap α (halfSpaceCdf μ)
  let w : 𝕊 → E := trimMeanWeight lam R
  let D : ℝ := trimMeanDen lam R
  obtain ⟨Ca, hCa, hma, hba⟩ := exists_trimMean_scalar_kernel_bound lam H a
  obtain ⟨Cb, _hCb, hmb, hbb⟩ := exists_trimMean_scalar_kernel_bound lam H b
  have hzero (c : E) (u : 𝕊) :
      ∫ x, trimInfl μ α V p u x * ⟪c, w u⟫ ∂μ = 0 := by
    rw [integral_mul_const, integral_trimInfl, zero_mul]
  have hc := covariance_integrals_of_bounded_centered μ lam.toSphere
    (fun x u => trimInfl μ α V p u x * ⟪a, w u⟫)
    (fun x u => trimInfl μ α V p u x * ⟪b, w u⟫)
    hma hmb hCa hba hbb (hzero a) (hzero b)
  rw [show (fun x => ⟪a, trimMeanInfl lam μ α V p x⟫) =
      (fun x => D⁻¹ * ∫ u, trimInfl μ α V p u x * ⟪a, w u⟫ ∂lam.toSphere)
      from funext (inner_trimMeanInfl_eq_integral lam H a),
    show (fun x => ⟪b, trimMeanInfl lam μ α V p x⟫) =
      (fun x => D⁻¹ * ∫ u, trimInfl μ α V p u x * ⟪b, w u⟫ ∂lam.toSphere)
      from funext (inner_trimMeanInfl_eq_integral lam H b),
    covariance_const_mul_left, covariance_const_mul_right, hc]
  have he : (∫ u, ∫ v,
      cov[fun x => trimInfl μ α V p u x * ⟪a, w u⟫,
        fun x => trimInfl μ α V p v x * ⟪b, w v⟫; μ] ∂lam.toSphere ∂lam.toSphere) =
      ∫ u, ∫ v,
        ((μ.real (trimHalfSpace (V u : E)
            (trimLevel (trimRadius α (halfSpaceProb μ)) V u) ∩
          trimHalfSpace (V v : E) (trimLevel (trimRadius α (halfSpaceProb μ)) V v)) -
          (1 - α) ^ 2) /
        ((⟪(V u : E), (u : E)⟫ *
          p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)) *
        (⟪(V v : E), (v : E)⟫ *
          p (V v) (trimLevel (trimRadius α (halfSpaceProb μ)) V v)))) *
        ⟪a, w u⟫ * ⟪b, w v⟫ ∂lam.toSphere ∂lam.toSphere := by
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    apply integral_congr_ae
    refine Eventually.of_forall fun v => ?_
    dsimp only
    rw [covariance_mul_const_left, covariance_mul_const_right, H.covariance_trimInfl]
    ring
  rw [he]
  change D⁻¹ * (D⁻¹ * _) = D⁻¹ ^ 2 * _
  ring

end EmpiricalProcess
