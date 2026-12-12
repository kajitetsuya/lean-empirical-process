/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.TrimmingDensityGeometry
import EmpiricalProcess.Statistics.TrimmedMeanCovarianceLimit
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Projected densities for geometric trimming

The primitive density condition of Lemma 3.10.34 (van der Vaart and
Wellner (2023), printed p. 541) is passed through actual projected-density
laws. Finite probability mass proves proper density integrability. CDF
increments then give the locally uniform slope by a finite-interval integral
bound. Derivatives at all neighboring levels are not assumed.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option hygiene false in
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

variable {μ : Measure E} [IsProbabilityMeasure μ] {p : 𝕊 → ℝ → ℝ}

private theorem integrable_projected_density (v : 𝕊)
    (hpm : Measurable (p v)) (hp0 : ∀ z, 0 ≤ p v z)
    (hpdf : μ.map (fun x : E => ⟪(v : E), x⟫) =
      volume.withDensity (fun z => ENNReal.ofReal (p v z))) :
    Integrable (p v) volume := by
  have hm : Measurable (fun x : E => ⟪(v : E), x⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hw : (volume.withDensity (fun z => ENNReal.ofReal (p v z))) univ =
      ∫⁻ z, ENNReal.ofReal (p v z) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have ht : (∫⁻ z, ENNReal.ofReal (p v z)) = 1 := by
    calc
      _ = (volume.withDensity (fun z => ENNReal.ofReal (p v z))) univ := hw.symm
      _ = (μ.map (fun x : E => ⟪(v : E), x⟫)) univ := by rw [hpdf]
      _ = 1 := by rw [Measure.map_apply hm MeasurableSet.univ]; simp
  refine ⟨hpm.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp0)).2
  rw [ht]
  norm_num

private theorem halfSpaceProb_eq_integral_density (v : 𝕊) (r : ℝ)
    (hpm : Measurable (p v)) (hp0 : ∀ z, 0 ≤ p v z)
    (hpdf : μ.map (fun x : E => ⟪(v : E), x⟫) =
      volume.withDensity (fun z => ENNReal.ofReal (p v z))) :
    halfSpaceProb μ (v, r) = ∫ z in Iic r, p v z := by
  have hi := integrable_projected_density v hpm hp0 hpdf
  have hm : Measurable (fun x : E => ⟪(v : E), x⟫) :=
    (continuous_const.inner continuous_id).measurable
  calc
    _ = (μ.map (fun x : E => ⟪(v : E), x⟫)).real (Iic r) := by
      rw [Measure.real, Measure.map_apply hm measurableSet_Iic]
      rfl
    _ = (∫⁻ z in Iic r, ENNReal.ofReal (p v z)).toReal := by
      rw [hpdf, withDensity_real_apply _ measurableSet_Iic]
    _ = ∫ z in Iic r, p v z :=
      (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp0)
        hi.aestronglyMeasurable.restrict).symm

private theorem halfSpaceProb_sub_eq_density_interval (v : 𝕊) (a b : ℝ)
    (hpm : Measurable (p v)) (hp0 : ∀ z, 0 ≤ p v z)
    (hpdf : μ.map (fun x : E => ⟪(v : E), x⟫) =
      volume.withDensity (fun z => ENNReal.ofReal (p v z))) :
    halfSpaceProb μ (v, b) - halfSpaceProb μ (v, a) = ∫ z in a..b, p v z := by
  have hi := integrable_projected_density v hpm hp0 hpdf
  rw [halfSpaceProb_eq_integral_density v b hpm hp0 hpdf,
    halfSpaceProb_eq_integral_density v a hpm hp0 hpdf]
  exact intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn

/-- Actual projected-density laws and joint continuity AT THE BASE point
give the two-endpoint locally uniform slope used in Lemma 3.10.34 (p. 541).
Density integrability follows from probability mass before CDF differences
and finite-interval integral algebra. Nearby CDF derivatives and global
density continuity are not input assumptions. -/
theorem hasDirSlopeAt_of_projectedDensity
    (hpm : ∀ v, Measurable (p v)) (hp0 : ∀ v z, 0 ≤ p v z)
    (hpdf : ∀ v : 𝕊, μ.map (fun x : E => ⟪(v : E), x⟫) =
      volume.withDensity (fun z => ENNReal.ofReal (p v z)))
    {v₀ : 𝕊} {r₀ : ℝ}
    (hc : ContinuousAt (fun q : 𝕊 × ℝ => p q.1 q.2) (v₀, r₀)) :
    HasDirSlopeAt (halfSpaceProb μ) v₀ r₀ (p v₀ r₀) := by
  intro η hη
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 hc η hη
  refine ⟨δ, hδ, fun v hv a b ha hb => ?_⟩
  have hi := integrable_projected_density v (hpm v) (hp0 v) (hpdf v)
  have hbound : ∀ z ∈ Set.uIoc a b, ‖p v z - p v₀ r₀‖ ≤ η := by
    intro z hz
    have hz' : min a b < z ∧ z ≤ max a b := hz
    have ha' := abs_lt.1 ha
    have hb' := abs_lt.1 hb
    have hlo : r₀ - δ < min a b := lt_min (by linarith) (by linarith)
    have hhi : max a b < r₀ + δ := max_lt (by linarith) (by linarith)
    have hz0 : |z - r₀| < δ := abs_lt.2 ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
    have hdist : dist (v, z) (v₀, r₀) < δ := by
      rw [Prod.dist_eq, Real.dist_eq]
      exact max_lt hv hz0
    simpa only [Real.norm_eq_abs, Real.dist_eq] using (hclose hdist).le
  have he : halfSpaceProb μ (v, b) - halfSpaceProb μ (v, a) - p v₀ r₀ * (b - a) =
      ∫ z in a..b, (p v z - p v₀ r₀) := by
    rw [halfSpaceProb_sub_eq_density_interval v a b (hpm v) (hp0 v) (hpdf v),
      intervalIntegral.integral_sub hi.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [he]
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const hbound)

section Frontend

variable [FiniteDimensional ℝ E] {α ε : ℝ} {V : 𝕊 → 𝕊}

/-- The primitive projected-density conditions yield the EXISTING trimming
interface (Lemma 3.10.34, p. 541). This core needs only alpha>0 and continuity
of V: global density bounds and continuity of the radius are unnecessary.
Joint density continuity and the slope are DERIVED from the source pullback
continuity at all supporting graph points. -/
theorem trimmingHyp_of_projectedDensity (hα : 0 < α) (hε : 0 < ε)
    (hball : closedBall (0 : E) ε ⊆ trimRegion α (halfSpaceProb μ))
    (hregular : ∀ u v : 𝕊, (∀ x ∈ trimRegion α (halfSpaceProb μ),
      ⟪(v : E), x⟫ ≤ trimRadius α (halfSpaceProb μ) u * ⟪(v : E), (u : E)⟫) → v = V u)
    (hV : Continuous V) (hpm : ∀ v, Measurable (p v)) (hp0 : ∀ v z, 0 ≤ p v z)
    (hpdf : ∀ v : 𝕊, μ.map (fun x : E => ⟪(v : E), x⟫) =
      volume.withDensity (fun z => ENNReal.ofReal (p v z)))
    (hpos : ∀ u, 0 < p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u))
    (hpull : ∀ u, ContinuousAt (fun q : 𝕊 × ℝ => p (V q.1) q.2)
      (u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)) :
    TrimmingHyp μ α ε V p := by
  refine ⟨hα, hε, hball, hregular, hpos, fun u => ?_⟩
  apply hasDirSlopeAt_of_projectedDensity hpm hp0 hpdf
  exact continuousAt_density_of_trimming_pullback (p := fun q : 𝕊 × ℝ => p q.1 q.2)
    hα hε hball hregular hV hpull u

/-- The source's interior-form primitive density conditions (pp. 540–541)
produce an actual positive interior radius and `TrimmingHyp`. The book's
upper alpha bound, radius continuity and global density bound are retained
in this wrapper; the more general core does not need them. -/
theorem exists_trimmingHyp_of_projectedDensity (hα : 0 < α) (_hα1 : α < 1 / 2)
    (hinterior : (0 : E) ∈ interior (trimRegion α (halfSpaceProb μ)))
    (hregular : ∀ u v : 𝕊, (∀ x ∈ trimRegion α (halfSpaceProb μ),
      ⟪(v : E), x⟫ ≤ trimRadius α (halfSpaceProb μ) u * ⟪(v : E), (u : E)⟫) → v = V u)
    (_hR : Continuous (trimRadius α (halfSpaceProb μ))) (hV : Continuous V)
    (hpm : ∀ v, Measurable (p v)) (hp0 : ∀ v z, 0 ≤ p v z)
    (hpdf : ∀ v : 𝕊, μ.map (fun x : E => ⟪(v : E), x⟫) =
      volume.withDensity (fun z => ENNReal.ofReal (p v z)))
    (_hbound : ∃ B : ℝ, ∀ v z, p v z ≤ B)
    (hpos : ∀ u, 0 < p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u))
    (hpull : ∀ u, ContinuousAt (fun q : 𝕊 × ℝ => p (V q.1) q.2)
      (u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)) :
    ∃ ε : ℝ, 0 < ε ∧ TrimmingHyp μ α ε V p := by
  have hn : trimRegion α (halfSpaceProb μ) ∈ 𝓝 (0 : E) :=
    mem_interior_iff_mem_nhds.1 hinterior
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.1 hn
  have hε : 0 < δ / 2 := by positivity
  have hball : closedBall (0 : E) (δ / 2) ⊆ trimRegion α (halfSpaceProb μ) := by
    intro x hx
    apply hδK
    rw [mem_closedBall] at hx
    rw [mem_ball]
    linarith
  exact ⟨δ / 2, hε, trimmingHyp_of_projectedDensity hα hε hball hregular hV
    hpm hp0 hpdf hpos hpull⟩

variable [Nontrivial E]

/-- The ACTUAL empirical geometric trimmed mean under the source's
primitive projected-density conditions (pp. 540–543). The derived interface
feeds the double-surface covariance consumer, preserving SAME L, ORIGINAL
statistic and EVERY finite covariance entry. No slope, differentiability or
Gaussian/CLT conclusion is an input assumption. -/
theorem weakConv_trimmedMean_empirical_of_projectedDensity
    (lam : Measure E) [lam.IsAddHaarMeasure] (hα : 0 < α) (hα1 : α < 1 / 2)
    (hinterior : (0 : E) ∈ interior (trimRegion α (halfSpaceProb μ)))
    (hregular : ∀ u v : 𝕊, (∀ x ∈ trimRegion α (halfSpaceProb μ),
      ⟪(v : E), x⟫ ≤ trimRadius α (halfSpaceProb μ) u * ⟪(v : E), (u : E)⟫) → v = V u)
    (hR : Continuous (trimRadius α (halfSpaceProb μ))) (hV : Continuous V)
    (hpm : ∀ v, Measurable (p v)) (hp0 : ∀ v z, 0 ≤ p v z)
    (hpdf : ∀ v : 𝕊, μ.map (fun x : E => ⟪(v : E), x⟫) =
      volume.withDensity (fun z => ENNReal.ofReal (p v z)))
    (hbound : ∃ B : ℝ, ∀ v z, p v z ≤ B)
    (hpos : ∀ u, 0 < p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u))
    (hpull : ∀ u, ContinuousAt (fun q : 𝕊 × ℝ => p (V q.1) q.2)
      (u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)) :
    ∃ L : Measure (LInf (𝕊 × ℝ)), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw μ)
        (fun n ω => Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw μ) (fun n ω => Real.sqrt n •
        (trimmedMean lam α (empMeasureOr μ n ω) - trimmedMean lam α μ)) atTop
        (L.map (trimMeanDeriv lam (trimMap α (halfSpaceCdf μ)) ∘
          trimDeriv (trimRadius α (halfSpaceProb μ)) V p)) ∧
      ∀ k (a : Fin k → E),
        (L.map (trimMeanDeriv lam (trimMap α (halfSpaceCdf μ)) ∘
          trimDeriv (trimRadius α (halfSpaceProb μ)) V p)).map
            (fun y => WithLp.toLp 2 fun j => ⟪a j, y⟫) =
          multivariateGaussian 0 (Matrix.of fun j l =>
            trimMeanCovariance lam μ α V p (a j) (a l)) := by
  obtain ⟨ε, _hε, H⟩ := exists_trimmingHyp_of_projectedDensity hα hα1 hinterior
    hregular hR hV hpm hp0 hpdf hbound hpos hpull
  exact weakConv_trimmedMean_empirical_doubleCovariance lam H

end Frontend

end EmpiricalProcess
