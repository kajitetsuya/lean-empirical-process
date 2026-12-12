/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.TrimmingDensity
import EmpiricalProcess.Statistics.TrimmedMeanCovarianceExample
import Mathlib.MeasureTheory.Group.Measure

/-!
# An actual projected-density client for geometric trimming

The uniform law on `[-1/2,1/2]` has the actual bounded indicator density
in both unit directions. That representative is discontinuous at the two
endpoints but continuous near the supporting level `1/4`, as required by
Lemma 3.10.34 (van der Vaart and Wellner (2023), pp. 540–543). Primitive
geometry and actual density laws construct the trimming interface and
instantiate the projected-density empirical covariance consumer.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace

/-- The actual projected density of the one-dimensional uniform trimming
model (pp. 540–543), with the closed-interval representative fixed. -/
noncomputable def uniformTrimmingDensity (_v : Metric.sphere (0 : ℝ) 1) (z : ℝ) : ℝ :=
  (Icc (-1 / 2 : ℝ) (1 / 2)).indicator 1 z

private theorem measurable_uniformTrimmingDensity (v : Metric.sphere (0 : ℝ) 1) :
    Measurable (uniformTrimmingDensity v) :=
  measurable_one.indicator measurableSet_Icc

private theorem uniformTrimmingDensity_nonneg (v : Metric.sphere (0 : ℝ) 1) (z : ℝ) :
    0 ≤ uniformTrimmingDensity v z := by
  exact Set.indicator_nonneg (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) z

private theorem uniformTrimmingDensity_le_one (v : Metric.sphere (0 : ℝ) 1) (z : ℝ) :
    uniformTrimmingDensity v z ≤ 1 := by
  exact Set.indicator_apply_le' (fun _ => (le_refl (1 : ℝ))) (fun _ => zero_le_one)

private theorem uniform_density_measure (v : Metric.sphere (0 : ℝ) 1) :
    volume.withDensity (fun z => ENNReal.ofReal (uniformTrimmingDensity v z)) =
      trimExampleMeasure := by
  have he : (fun z => ENNReal.ofReal (uniformTrimmingDensity v z)) =
      (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ≥0∞) := by
    funext z
    by_cases hz : z ∈ Icc (-1 / 2 : ℝ) (1 / 2)
    · simp only [uniformTrimmingDensity, indicator_of_mem hz, Pi.one_apply, ENNReal.ofReal_one]
    · simp only [uniformTrimmingDensity, indicator_of_notMem hz, ENNReal.ofReal_zero]
  change _ = volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))
  rw [he, withDensity_indicator_one measurableSet_Icc]

private theorem map_neg_uniformTrimming :
    trimExampleMeasure.map Neg.neg = trimExampleMeasure := by
  have hp : Neg.neg ⁻¹' Icc (-1 / 2 : ℝ) (1 / 2) = Icc (-1 / 2) (1 / 2) := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  unfold trimExampleMeasure
  calc
    _ = (volume.restrict (Neg.neg ⁻¹' Icc (-1 / 2 : ℝ) (1 / 2))).map Neg.neg := by rw [hp]
    _ = (volume.map Neg.neg).restrict (Icc (-1 / 2 : ℝ) (1 / 2)) :=
      (measurableEmbedding_neg.restrict_map volume _).symm
    _ = _ := by rw [Measure.map_neg_eq_self (volume : Measure ℝ)]

/-- Both actual unit-direction projected laws equal the measure with the
actual bounded indicator density; no CDF-derivative premise is supplied. -/
theorem map_uniformTrimmingDensity (v : Metric.sphere (0 : ℝ) 1) :
    trimExampleMeasure.map (fun x : ℝ => ⟪(v : ℝ), x⟫) =
      volume.withDensity (fun z => ENNReal.ofReal (uniformTrimmingDensity v z)) := by
  rw [uniform_density_measure]
  rcases trimExample_sphere v with hv | hv
  · have he : (fun x : ℝ => ⟪(v : ℝ), x⟫) = id := by
      funext x
      rw [trimExample_inner, hv, one_mul]
      rfl
    rw [he, Measure.map_id]
  · have he : (fun x : ℝ => ⟪(v : ℝ), x⟫) = Neg.neg := by
      funext x
      rw [trimExample_inner, hv, neg_one_mul]
    rw [he, map_neg_uniformTrimming]

/-- The chosen actual density is not globally continuous: its endpoint
jump is compatible with the source's LOCAL supporting-level continuity. -/
theorem uniformTrimmingDensity_not_continuous :
    ¬ Continuous (uniformTrimmingDensity trimExampleP) := by
  intro hc
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1
    (hc.continuousAt (x := (1 / 2 : ℝ))) (1 / 2) (by norm_num)
  let z : ℝ := 1 / 2 + δ / 2
  have hd : dist z (1 / 2 : ℝ) < δ := by
    rw [Real.dist_eq]
    have he : z - 1 / 2 = δ / 2 := by dsimp [z]; ring
    rw [he, abs_of_pos (by positivity)]
    linarith
  have hz : z ∉ Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro h
    have := h.2
    dsimp only [z] at this
    linarith
  have h := hclose hd
  have hzero : uniformTrimmingDensity trimExampleP z = 0 := by
    simp only [uniformTrimmingDensity, indicator_of_notMem hz]
  have hone : uniformTrimmingDensity trimExampleP (1 / 2) = 1 := by
    norm_num [uniformTrimmingDensity]
  rw [hzero, hone, Real.dist_eq] at h
  norm_num at h

private theorem uniform_trimming_ball :
    closedBall (0 : ℝ) (1 / 4) ⊆ trimRegion (1 / 4) (halfSpaceProb trimExampleMeasure) := by
  rw [trimExample_region]
  intro x hx
  rw [mem_closedBall, Real.dist_eq, sub_zero] at hx
  have h := abs_le.1 hx
  exact ⟨by linarith, by linarith⟩

private theorem uniform_trimming_regular :
    ∀ u v : Metric.sphere (0 : ℝ) 1,
      (∀ x ∈ trimRegion (1 / 4) (halfSpaceProb trimExampleMeasure),
        ⟪(v : ℝ), x⟫ ≤ trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure) u *
          ⟪(v : ℝ), (u : ℝ)⟫) → v = id u := by
  intro u v h
  have hx : (1 / 4 : ℝ) * v ∈ trimRegion (1 / 4) (halfSpaceProb trimExampleMeasure) := by
    rw [trimExample_region]
    rcases trimExample_sphere v with hv | hv <;> rw [hv] <;> norm_num
  have hs := h _ hx
  rw [trimExample_radius] at hs
  simp only [trimExample_inner] at hs
  apply Subtype.ext
  rcases trimExample_sphere v with hv | hv <;> rcases trimExample_sphere u with hu | hu <;>
    simp only [id, hv, hu] at hs ⊢ <;> norm_num at hs

private theorem uniform_density_at_level (u : Metric.sphere (0 : ℝ) 1) :
    uniformTrimmingDensity u
      (trimLevel (trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure)) id u) = 1 := by
  rw [trimExample_level]
  norm_num [uniformTrimmingDensity]

private theorem uniform_density_pullback (u : Metric.sphere (0 : ℝ) 1) :
    ContinuousAt (fun q : (Metric.sphere (0 : ℝ) 1) × ℝ =>
      uniformTrimmingDensity (id q.1) q.2)
      (u, trimLevel (trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure)) id u) := by
  rw [trimExample_level]
  refine Metric.continuousAt_iff.2 fun η hη => ⟨1 / 8, by norm_num, fun q hq => ?_⟩
  have hz : |q.2 - (1 / 4 : ℝ)| < 1 / 8 := by
    rw [Prod.dist_eq, Real.dist_eq] at hq
    exact lt_of_le_of_lt (le_max_right _ _) hq
  have hmem : q.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith [(abs_lt.1 hz).1], by linarith [(abs_lt.1 hz).2]⟩
  have hqval : uniformTrimmingDensity (id q.1) q.2 = 1 := by
    simp only [uniformTrimmingDensity, indicator_of_mem hmem, Pi.one_apply]
  have hbase : uniformTrimmingDensity (id u) (1 / 4) = 1 := by
    norm_num [uniformTrimmingDensity]
  change dist (uniformTrimmingDensity (id q.1) q.2)
    (uniformTrimmingDensity (id u) (1 / 4)) < η
  rw [hqval, hbase, dist_self]
  exact hη

/-- The actual density laws, primitive geometry and pullback continuity
construct the existing trimming interface via the density frontend. -/
theorem trimmingHyp_uniformTrimmingDensity :
    TrimmingHyp trimExampleMeasure (1 / 4) (1 / 4) id uniformTrimmingDensity :=
  trimmingHyp_of_projectedDensity (by norm_num) (by norm_num) uniform_trimming_ball
    uniform_trimming_regular continuous_id measurable_uniformTrimmingDensity
    uniformTrimmingDensity_nonneg map_uniformTrimmingDensity
    (fun u => by rw [id_eq, uniform_density_at_level]; norm_num) uniform_density_pullback

/-- The actual density representative yields the same explicit double
surface covariance `a*b/8`; only its values at the supporting levels enter. -/
theorem trimMeanCovariance_uniformTrimmingDensity (a b : ℝ) :
    trimMeanCovariance volume trimExampleMeasure (1 / 4) id uniformTrimmingDensity a b =
      a * b / 8 := by
  have he : trimMeanCovariance volume trimExampleMeasure (1 / 4) id
      uniformTrimmingDensity a b =
      trimMeanCovariance volume trimExampleMeasure (1 / 4) id (fun _ _ => 1) a b := by
    unfold trimMeanCovariance
    dsimp only
    simp only [id_eq, uniform_density_at_level]
  rw [he, trimMeanCovariance_uniform]

private theorem map_eval_uniform_density_gaussian {s : ℝ} (hs : 0 ≤ s) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
      (Matrix.of fun _ _ : Fin 1 => s)).map (fun z => z 0) = gaussianReal 0 s.toNNReal := by
  have he : (Matrix.of fun _ _ : Fin 1 => s) = Matrix.diagonal (fun _ : Fin 1 => s) := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp
  have hS : (Matrix.of fun _ _ : Fin 1 => s).PosSemidef := by
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun _ => hs)
  simpa only [PiLp.zero_apply, Matrix.of_apply] using
    (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
      hS (i := (0 : Fin 1))).map_eq

/-- The actual uniform density client invokes the primitive-density
empirical covariance consumer, giving the ORIGINAL geometric trimmed-mean
statistic its scalar `N(0,1/8)` limit (Example 3.10.35, p. 543). -/
theorem weakConv_trimmedMean_uniform_projectedDensity :
    WeakConv (fun _ : ℕ => canonLaw trimExampleMeasure)
      (fun n ω => Real.sqrt n •
        (trimmedMean volume (1 / 4) (empMeasureOr trimExampleMeasure n ω) -
          trimmedMean volume (1 / 4) trimExampleMeasure)) atTop
      (gaussianReal 0 (1 / 8 : ℝ).toNNReal) := by
  have hinterior : (0 : ℝ) ∈ interior
      (trimRegion (1 / 4) (halfSpaceProb trimExampleMeasure)) := by
    rw [trimExample_region, interior_Icc]
    norm_num
  have hR : Continuous (trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure)) := by
    have he : trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure) =
        fun _ : Metric.sphere (0 : ℝ) 1 => (1 / 4 : ℝ) := funext trimExample_radius
    rw [he]
    exact continuous_const
  obtain ⟨L, _hL, _hinput, hmean, hgauss⟩ :=
    weakConv_trimmedMean_empirical_of_projectedDensity volume (by norm_num) (by norm_num)
      hinterior uniform_trimming_regular hR continuous_id measurable_uniformTrimmingDensity
      uniformTrimmingDensity_nonneg map_uniformTrimmingDensity
      ⟨1, uniformTrimmingDensity_le_one⟩
      (fun u => by rw [id_eq, uniform_density_at_level]; norm_num) uniform_density_pullback
  let ν := L.map (trimMeanDeriv volume (trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure)) ∘
    trimDeriv (trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure)) id uniformTrimmingDensity)
  have hv : ν.map (fun y : ℝ => WithLp.toLp 2 fun _ : Fin 1 => ⟪(1 : ℝ), y⟫) =
      multivariateGaussian 0 (Matrix.of fun _ _ : Fin 1 => (1 / 8 : ℝ)) := by
    simpa only [trimMeanCovariance_uniformTrimmingDensity, one_mul] using
      hgauss 1 (fun _ => (1 : ℝ))
  have hν : ν = gaussianReal 0 (1 / 8 : ℝ).toNNReal := by
    have he := congrArg (fun M : Measure (EuclideanSpace ℝ (Fin 1)) =>
      M.map (fun z => z 0)) hv
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at he
    have hcomp : ((fun z : EuclideanSpace ℝ (Fin 1) => z 0) ∘
        fun y : ℝ => WithLp.toLp 2 fun _ : Fin 1 => ⟪(1 : ℝ), y⟫) = id := by
      funext y
      change ⟪(1 : ℝ), y⟫ = y
      rw [trimExample_inner, one_mul]
    rw [hcomp, Measure.map_id] at he
    exact he.trans (map_eval_uniform_density_gaussian (by norm_num))
  change WeakConv _ _ _ ν at hmean
  rw [hν] at hmean
  exact hmean

end EmpiricalProcess
