/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootGaussianGrowth
import EmpiricalProcess.Probability.WeightedGaussianLaw
import EmpiricalProcess.Statistics.ArgmaxMaximizer
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Tilted values for stationary-increment argmax arguments

The deterministic ingredient below uses an actual continuous profile and positive diagonal
of a continuous bilinear drift, without symmetry or a noise-rank assumption. Proper attained
tilted values precede every conditional real-supremum argument. Uniqueness at a point uses
ACTUAL differentiability of the convex value, not a totalized derivative-zero shortcut.
The maximum-score application concerns Cattaneo, Jansson and Nagasawa (2020), main
p.2212 and supplement pp.14–15. This tilt argument is a local derivation, not a newly
attributed printed theorem. No original-noise FCLT or full MS/CRA conclusion is asserted.
-/

namespace EmpiricalProcess.StationaryArgmax

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

section TiltAlgebra

omit [FiniteDimensional ℝ E]

/-- The actual quadratic drift depends only on the diagonal, with its factor one-half. -/
noncomputable def argmaxQuadratic (H : E →L[ℝ] E →L[ℝ] ℝ) (s : E) : ℝ :=
  H s s / 2

/-- The symmetric bilinear part is used for the tilt; H itself need not be symmetric. -/
noncomputable def argmaxSymmetricForm (H : E →L[ℝ] E →L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (H + H.flip)

/-- Actual pointwise symmetric-part formula. -/
theorem argmaxSymmetricForm_apply (H : E →L[ℝ] E →L[ℝ] ℝ) (h s : E) :
    argmaxSymmetricForm H h s = (H h s + H s h) / 2 := by
  change (1 / 2 : ℝ) * (H h s + H s h) = _
  ring

/-- The tilt form is symmetric, without a symmetry premise on H. -/
theorem argmaxSymmetricForm_comm (H : E →L[ℝ] E →L[ℝ] ℝ) (h s : E) :
    argmaxSymmetricForm H h s = argmaxSymmetricForm H s h := by
  rw [argmaxSymmetricForm_apply, argmaxSymmetricForm_apply]
  ring

/-- Symmetrization preserves the exact diagonal. -/
theorem argmaxSymmetricForm_diag (H : E →L[ℝ] E →L[ℝ] ℝ) (s : E) :
    argmaxSymmetricForm H s s = H s s := by
  rw [argmaxSymmetricForm_apply]
  ring

/-- Positive diagonal transfers to the symmetric tilt form; no rank premise is added. -/
theorem argmaxSymmetricForm_pos (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hpd : ∀ s : E, s ≠ 0 → 0 < H s s) (s : E) (hs : s ≠ 0) :
    0 < argmaxSymmetricForm H s s := by
  rw [argmaxSymmetricForm_diag]
  exact hpd s hs

/-- Exact quadratic expansion with the symmetric cross term. -/
theorem argmaxQuadratic_add (H : E →L[ℝ] E →L[ℝ] ℝ) (s h : E) :
    argmaxQuadratic H (s + h) =
      argmaxQuadratic H s + argmaxQuadratic H h + argmaxSymmetricForm H h s := by
  simp only [argmaxQuadratic, map_add, add_apply,
    argmaxSymmetricForm_apply]
  ring

/-- A deterministic linear tilt of the quadratic-drift objective. -/
noncomputable def argmaxTilt (f : C(E, ℝ)) (H : E →L[ℝ] E →L[ℝ] ℝ) (h s : E) : ℝ :=
  f s - argmaxQuadratic H s + argmaxSymmetricForm H h s

/-- Actual real tilted value. Correct finite-supremum properties are proved below from
nonempty bounded-above range and attained maxima, not from the totalized definition. -/
noncomputable def argmaxTiltValue (f : C(E, ℝ)) (H : E →L[ℝ] E →L[ℝ] ℝ) (h : E) : ℝ :=
  ⨆ s : E, argmaxTilt f H h s

/-- The tilted range is nonempty from the additive zero, including dimension zero. -/
theorem range_argmaxTilt_nonempty (f : C(E, ℝ)) (H : E →L[ℝ] E →L[ℝ] ℝ) (h : E) :
    (Set.range (argmaxTilt f H h)).Nonempty :=
  ⟨argmaxTilt f H h 0, ⟨0, rfl⟩⟩

/-- For each fixed spatial point, the tilt parameter enters affinely. -/
theorem argmaxTilt_combo (f : C(E, ℝ)) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (h k s : E) (a b : ℝ) (hab : a + b = 1) :
    argmaxTilt f H (a • h + b • k) s = a * argmaxTilt f H h s + b * argmaxTilt f H k s := by
  have hl : argmaxSymmetricForm H (a • h + b • k) s =
      a * argmaxSymmetricForm H h s + b * argmaxSymmetricForm H k s := by
    simp only [map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul]
  have hc := congrArg (fun r : ℝ ↦ r * (f s - argmaxQuadratic H s)) hab
  simp only [argmaxTilt, hl]
  nlinarith

/-- The actual derivative with respect to the tilt parameter is the continuous linear form
B(s, .), using symmetry of B rather than symmetry of the original H. -/
theorem hasFDerivAt_argmaxTilt_parameter (f : C(E, ℝ))
    (H : E →L[ℝ] E →L[ℝ] ℝ) (h s : E) :
    HasFDerivAt (fun k : E ↦ argmaxTilt f H k s) (argmaxSymmetricForm H s) h := by
  have he : (fun k : E ↦ argmaxTilt f H k s) =
      (fun k : E ↦ (f s - argmaxQuadratic H s) + argmaxSymmetricForm H s k) := by
    funext k
    rw [argmaxTilt, argmaxSymmetricForm_comm H k s]
  rw [he]
  exact (argmaxSymmetricForm H s).hasFDerivAt.const_add _

end TiltAlgebra

omit [FiniteDimensional ℝ E] in
/-- A continuous linear perturbation preserves UNIFORM subquadratic growth outside balls.
No measurable choice of a path-dependent constant and no expected supremum is required. -/
theorem subquadraticProfile_add_clm (f : C(E, ℝ))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s| ≤ ε * ‖s‖ ^ 2) (L : E →L[ℝ] ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s + L s| ≤ ε * ‖s‖ ^ 2 := by
  intro ε hε
  obtain ⟨R, hR, hb⟩ := hf (ε / 2) (half_pos hε)
  refine ⟨max R (2 * ‖L‖ / ε), lt_of_lt_of_le hR (le_max_left _ _), ?_⟩
  intro s hs
  have hsR : R ≤ ‖s‖ := (le_max_left _ _).trans hs
  have hsL : 2 * ‖L‖ / ε ≤ ‖s‖ := (le_max_right _ _).trans hs
  have hprod : ‖L‖ ≤ ε / 2 * ‖s‖ := by
    have hd := (div_le_iff₀ hε).1 hsL
    nlinarith
  have hLs : |L s| ≤ ‖L‖ * ‖s‖ := by simpa only [Real.norm_eq_abs] using L.le_opNorm s
  calc
    |f s + L s| ≤ |f s| + |L s| := abs_add_le _ _
    _ ≤ ε / 2 * ‖s‖ ^ 2 + ‖L‖ * ‖s‖ := add_le_add (hb s hsR) hLs
    _ ≤ ε * ‖s‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hprod (norm_nonneg s)]

/-- Every fixed tilted objective actually attains a finite maximum. The finite-dimensional
coercivity/attainment argument derives kappa>0 internally from the actual PD diagonal before
its at-infinity argument. No kappa or attainment is an input here. -/
theorem exists_argmaxTilt_max (f : C(E, ℝ))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s| ≤ ε * ‖s‖ ^ 2)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s) (h : E) :
    ∃ s : E, ∀ t : E, argmaxTilt f H h t ≤ argmaxTilt f H h s := by
  let g : C(E, ℝ) := ⟨fun s ↦ f s + argmaxSymmetricForm H h s,
    f.continuous.add (argmaxSymmetricForm H h).continuous⟩
  have hg := subquadraticProfile_add_clm f hf (argmaxSymmetricForm H h)
  obtain ⟨s, hs⟩ := CubeRoot.GaussianGrowth.exists_max_quadraticDrift g hg H hpd
  have he (u : E) : g u - H u u / 2 = argmaxTilt f H h u := by
    change f u + argmaxSymmetricForm H h u - H u u / 2 =
      f u - argmaxQuadratic H u + argmaxSymmetricForm H h u
    rw [argmaxQuadratic]
    ring
  exact ⟨s, fun t ↦ by simpa only [he] using hs t⟩

/-- A genuine attained maximum supplies a finite upper bound on the whole tilted range. -/
theorem bddAbove_range_argmaxTilt (f : C(E, ℝ))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s| ≤ ε * ‖s‖ ^ 2)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s) (h : E) :
    BddAbove (Set.range (argmaxTilt f H h)) := by
  obtain ⟨s, hs⟩ := exists_argmaxTilt_max f hf H hpd h
  exact ⟨argmaxTilt f H h s, by rintro _ ⟨t, rfl⟩; exact hs t⟩

/-- Pointwise objective values are below the actual finite tilted supremum. -/
theorem argmaxTilt_le_value (f : C(E, ℝ))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s| ≤ ε * ‖s‖ ^ 2)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s) (h s : E) :
    argmaxTilt f H h s ≤ argmaxTiltValue f H h :=
  le_ciSup (bddAbove_range_argmaxTilt f hf H hpd h) s

/-- At an actual maximum the proper tilted value is exactly its attained value. -/
theorem argmaxTiltValue_eq_of_max (f : C(E, ℝ))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s| ≤ ε * ‖s‖ ^ 2)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s) (h s : E)
    (hs : ∀ t : E, argmaxTilt f H h t ≤ argmaxTilt f H h s) :
    argmaxTiltValue f H h = argmaxTilt f H h s := by
  have hb := bddAbove_range_argmaxTilt f hf H hpd h
  exact le_antisymm ((ciSup_le_iff hb).2 hs) (le_ciSup hb s)

/-- The actual finite max-value function is convex in the tilt parameter. -/
theorem convexOn_argmaxTiltValue (f : C(E, ℝ))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s| ≤ ε * ‖s‖ ^ 2)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s) :
    ConvexOn ℝ Set.univ (argmaxTiltValue f H) := by
  refine ⟨convex_univ, ?_⟩
  intro h _ k _ a b ha hb hab
  change (⨆ s : E, argmaxTilt f H (a • h + b • k) s) ≤
    a * argmaxTiltValue f H h + b * argmaxTiltValue f H k
  apply (ciSup_le_iff (bddAbove_range_argmaxTilt f hf H hpd (a • h + b • k))).2
  intro s
  rw [argmaxTilt_combo f H h k s a b hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (argmaxTilt_le_value f hf H hpd h s) ha)
    (mul_le_mul_of_nonneg_left (argmaxTilt_le_value f hf H hpd k s) hb)

/-- ACTUAL differentiability identifies the tilted value derivative at every attained
maximizer. The local-minimum derivative theorem is used with its HasFDerivAt premise. -/
theorem fderiv_argmaxTiltValue_eq (f : C(E, ℝ))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s| ≤ ε * ‖s‖ ^ 2)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s) (h s : E)
    (hd : DifferentiableAt ℝ (argmaxTiltValue f H) h)
    (hs : ∀ t : E, argmaxTilt f H h t ≤ argmaxTilt f H h s) :
    fderiv ℝ (argmaxTiltValue f H) h = argmaxSymmetricForm H s := by
  have he := argmaxTiltValue_eq_of_max f hf H hpd h s hs
  have hmin : IsMinOn (fun k : E ↦ argmaxTiltValue f H k - argmaxTilt f H k s) Set.univ h := by
    intro k _
    change argmaxTiltValue f H h - argmaxTilt f H h s ≤
      argmaxTiltValue f H k - argmaxTilt f H k s
    rw [he, sub_self]
    exact sub_nonneg.mpr (argmaxTilt_le_value f hf H hpd k s)
  have hD : HasFDerivAt (fun k : E ↦ argmaxTiltValue f H k - argmaxTilt f H k s)
      (fderiv ℝ (argmaxTiltValue f H) h - argmaxSymmetricForm H s) h :=
    hd.hasFDerivAt.sub (hasFDerivAt_argmaxTilt_parameter f H h s)
  exact sub_eq_zero.mp ((hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hD)

/-- Differentiability of the proper convex value forces any two actual maximizers to be
equal. Positive diagonal, rather than nondegenerate Gaussian increments, is decisive. -/
theorem argmaxTilt_max_eq_of_differentiable (f : C(E, ℝ))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s| ≤ ε * ‖s‖ ^ 2)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s) (h s t : E)
    (hd : DifferentiableAt ℝ (argmaxTiltValue f H) h)
    (hs : ∀ u : E, argmaxTilt f H h u ≤ argmaxTilt f H h s)
    (ht : ∀ u : E, argmaxTilt f H h u ≤ argmaxTilt f H h t) : s = t := by
  have hlin : argmaxSymmetricForm H s = argmaxSymmetricForm H t :=
    (fderiv_argmaxTiltValue_eq f hf H hpd h s hd hs).symm.trans
      (fderiv_argmaxTiltValue_eq f hf H hpd h t hd ht)
  have hval := congrArg (fun L : E →L[ℝ] ℝ ↦ L (s - t)) hlin
  have hz : argmaxSymmetricForm H (s - t) (s - t) = 0 := by
    rw [map_sub (argmaxSymmetricForm H) s t]
    change argmaxSymmetricForm H s (s - t) - argmaxSymmetricForm H t (s - t) = 0
    exact sub_eq_zero.mpr hval
  by_contra hne
  exact (ne_of_gt (argmaxSymmetricForm_pos H hpd (s - t) (sub_ne_zero.mpr hne))) hz

/-- At an actual differentiability point of the tilted value, its maximum is uniquely
attained. This deterministic lemma does not assert AE differentiability or measurable
selection of maximizers. -/
theorem existsUnique_argmaxTilt_of_differentiable (f : C(E, ℝ))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s| ≤ ε * ‖s‖ ^ 2)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s) (h : E)
    (hd : DifferentiableAt ℝ (argmaxTiltValue f H) h) :
    ∃! s : E, ∀ t : E, argmaxTilt f H h t ≤ argmaxTilt f H h s := by
  obtain ⟨s, hs⟩ := exists_argmaxTilt_max f hf H hpd h
  refine ⟨s, hs, ?_⟩
  intro t ht
  exact argmaxTilt_max_eq_of_differentiable f hf H hpd h t s hd ht hs


section TiltAEDifferentiability

variable [MeasurableSpace E] [BorelSpace E]

/-- Countable local Rademacher applies to the actual finite convex tilted value relative
to an actual additive Haar measure. The abstract stationary-increment theorem chooses its
auxiliary measure internally. -/
theorem ae_differentiable_argmaxTiltValue (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    (f : C(E, ℝ))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s| ≤ ε * ‖s‖ ^ 2)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s) :
    ∀ᵐ h ∂ν, DifferentiableAt ℝ (argmaxTiltValue f H) h := by
  have hc := convexOn_argmaxTiltValue f hf H hpd
  have hcont : Continuous (argmaxTiltValue f H) :=
    continuousOn_univ.1 (ConvexOn.continuousOn isOpen_univ hc)
  have hlocal (n : ℕ) : ∀ᵐ h ∂ν,
      h ∈ Metric.ball (0 : E) ((n : ℝ) + 1) →
        DifferentiableWithinAt ℝ (argmaxTiltValue f H)
          (Metric.ball (0 : E) ((n : ℝ) + 1)) h := by
    have hb : Bornology.IsBounded
        (argmaxTiltValue f H '' Metric.ball (0 : E) ((n : ℝ) + 2)) :=
      ((isCompact_closedBall (0 : E) ((n : ℝ) + 2)).image hcont).isBounded.subset
        (by
          rintro y ⟨x, hx, rfl⟩
          exact ⟨x, Metric.ball_subset_closedBall hx, rfl⟩)
    have hcv : ConvexOn ℝ (Metric.ball (0 : E) ((n : ℝ) + 2))
        (argmaxTiltValue f H) :=
      hc.subset (Set.subset_univ _) (convex_ball _ _)
    obtain ⟨K, hK⟩ := hcv.exists_lipschitzOnWith_of_isBounded
      (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2) hb
    exact hK.ae_differentiableWithinAt_of_mem (μ := ν)
  filter_upwards [ae_all_iff.2 hlocal] with h hh
  obtain ⟨n, hn⟩ := exists_nat_gt ‖h‖
  have hm : h ∈ Metric.ball (0 : E) ((n : ℝ) + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  exact (hh n hm).differentiableAt (Metric.isOpen_ball.mem_nhds hm)

/-- Every admissible deterministic profile has Haar-AE unique attained tilted maxima.
This does not assume uniqueness, an expected maximum or a measurable growth constant. -/
theorem ae_existsUnique_argmaxTilt (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    (f : C(E, ℝ))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |f s| ≤ ε * ‖s‖ ^ 2)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s) :
    ∀ᵐ h ∂ν, ∃! s : E, ∀ t : E, argmaxTilt f H h t ≤ argmaxTilt f H h s :=
  (ae_differentiable_argmaxTiltValue ν f hf H hpd).mono fun h hd ↦
    existsUnique_argmaxTilt_of_differentiable f hf H hpd h hd

end TiltAEDifferentiability

/-- The global maximum relation is defined on ALL profiles/tilts/witnesses. -/
def argmaxTiltMaxRelation (H : E →L[ℝ] E →L[ℝ] ℝ) : Set ((C(E, ℝ) × E) × E) :=
  {z | ∀ t : E, argmaxTilt z.1.1 H z.1.2 t ≤ argmaxTilt z.1.1 H z.1.2 z.2}

/-- Joint profile evaluation and the actual continuous bilinear form make the criterion
continuous in profile, tilt and witness. -/
theorem continuous_argmaxTilt_joint (H : E →L[ℝ] E →L[ℝ] ℝ) :
    Continuous (fun z : (C(E, ℝ) × E) × E ↦ argmaxTilt z.1.1 H z.1.2 z.2) := by
  unfold argmaxTilt argmaxQuadratic
  fun_prop

omit [FiniteDimensional ℝ E] in
/-- A fixed comparison point still gives a continuous ALL-profile parameter map. -/
theorem continuous_argmaxTilt_fixedPoint (H : E →L[ℝ] E →L[ℝ] ℝ) (t : E) :
    Continuous (fun z : (C(E, ℝ) × E) × E ↦ argmaxTilt z.1.1 H z.1.2 t) := by
  unfold argmaxTilt argmaxQuadratic
  fun_prop

/-- Arbitrary intersections of CLOSED comparison inequalities are closed. There is no
uncountable measurable-intersection assertion. -/
theorem isClosed_argmaxTiltMaxRelation (H : E →L[ℝ] E →L[ℝ] ℝ) :
    IsClosed (argmaxTiltMaxRelation H) := by
  have he : argmaxTiltMaxRelation H = ⋂ t : E,
      {z : (C(E, ℝ) × E) × E |
        argmaxTilt z.1.1 H z.1.2 t ≤ argmaxTilt z.1.1 H z.1.2 z.2} := by
    ext z
    simp only [argmaxTiltMaxRelation, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  exact isClosed_iInter fun t ↦ isClosed_le
    (continuous_argmaxTilt_fixedPoint H t) (continuous_argmaxTilt_joint H)

/-- Actual bounded-witness projection for attained global maxima. -/
def argmaxTiltBoundedAttained (H : E →L[ℝ] E →L[ℝ] ℝ) (n : ℕ) : Set (C(E, ℝ) × E) :=
  Prod.fst '' {z : (C(E, ℝ) × E) × Metric.closedBall (0 : E) (n : ℝ) |
    (z.1, (z.2 : E)) ∈ argmaxTiltMaxRelation H}

/-- Projection is closed because the witness factor is the ACTUAL compact closed ball. -/
theorem isClosed_argmaxTiltBoundedAttained (H : E →L[ℝ] E →L[ℝ] ℝ) (n : ℕ) :
    IsClosed (argmaxTiltBoundedAttained H n) := by
  let K := Metric.closedBall (0 : E) (n : ℝ)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc : Continuous (fun z : (C(E, ℝ) × E) × K ↦ (z.1, (z.2 : E))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact isClosedMap_fst_of_compactSpace _
    ((isClosed_argmaxTiltMaxRelation H).preimage hc)

/-- Two actual global maximizers in ONE compact ball, separated by a positive rational
scale. The non-strict distance inequality is closed. -/
def argmaxTiltBoundedMultiple (H : E →L[ℝ] E →L[ℝ] ℝ) (n k : ℕ) :
    Set (C(E, ℝ) × E) :=
  Prod.fst '' {z : (C(E, ℝ) × E) ×
      (Metric.closedBall (0 : E) (n : ℝ) × Metric.closedBall (0 : E) (n : ℝ)) |
    (z.1, (z.2.1 : E)) ∈ argmaxTiltMaxRelation H ∧
    (z.1, (z.2.2 : E)) ∈ argmaxTiltMaxRelation H ∧
    1 / ((k : ℝ) + 1) ≤ dist (z.2.1 : E) (z.2.2 : E)}

/-- The pair-witness projection is closed through a compact product, with no projection
over the whole noncompact index space. -/
theorem isClosed_argmaxTiltBoundedMultiple (H : E →L[ℝ] E →L[ℝ] ℝ) (n k : ℕ) :
    IsClosed (argmaxTiltBoundedMultiple H n k) := by
  let K := Metric.closedBall (0 : E) (n : ℝ)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have h1 : Continuous (fun z : (C(E, ℝ) × E) × (K × K) ↦ (z.1, (z.2.1 : E))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd.fst)
  have h2 : Continuous (fun z : (C(E, ℝ) × E) × (K × K) ↦ (z.1, (z.2.2 : E))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd.snd)
  have hd : IsClosed {z : (C(E, ℝ) × E) × (K × K) |
      1 / ((k : ℝ) + 1) ≤ dist (z.2.1 : E) (z.2.2 : E)} :=
    isClosed_le continuous_const (by fun_prop)
  exact isClosedMap_fst_of_compactSpace _
    (((isClosed_argmaxTiltMaxRelation H).preimage h1).inter
      (((isClosed_argmaxTiltMaxRelation H).preimage h2).inter hd))

/-- Countable attained-maximum event, without a random radius selection. -/
def argmaxTiltAttainedEvent (H : E →L[ℝ] E →L[ℝ] ℝ) : Set (C(E, ℝ) × E) :=
  ⋃ n : ℕ, argmaxTiltBoundedAttained H n

/-- Countable event of multiple global maximizers. -/
def argmaxTiltMultipleEvent (H : E →L[ℝ] E →L[ℝ] ℝ) : Set (C(E, ℝ) × E) :=
  ⋃ n : ℕ, ⋃ k : ℕ, argmaxTiltBoundedMultiple H n k

/-- The actual unique-attainment event is attained minus multiple, on ALL profiles/tilts. -/
def argmaxTiltUniqueEvent (H : E →L[ℝ] E →L[ℝ] ℝ) : Set (C(E, ℝ) × E) :=
  argmaxTiltAttainedEvent H \ argmaxTiltMultipleEvent H

omit [FiniteDimensional ℝ E] in
/-- The bounded projections exhaust actual attained global maxima. -/
theorem mem_argmaxTiltAttainedEvent_iff (H : E →L[ℝ] E →L[ℝ] ℝ)
    (f : C(E, ℝ)) (h : E) :
    (f, h) ∈ argmaxTiltAttainedEvent H ↔
      ∃ s : E, ∀ t : E, argmaxTilt f H h t ≤ argmaxTilt f H h s := by
  constructor
  · intro hp
    obtain ⟨n, z, hz, he⟩ := Set.mem_iUnion.1 hp
    rcases z with ⟨p, s⟩
    change p = (f, h) at he
    subst p
    exact ⟨s.1, hz⟩
  · rintro ⟨s, hs⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖s‖
    have hm : s ∈ Metric.closedBall (0 : E) (n : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hn
    exact Set.mem_iUnion.2 ⟨n, ((f, h), ⟨s, hm⟩), hs, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The pair projections exhaust every distinct pair of actual global maximizers. -/
theorem mem_argmaxTiltMultipleEvent_iff (H : E →L[ℝ] E →L[ℝ] ℝ)
    (f : C(E, ℝ)) (h : E) :
    (f, h) ∈ argmaxTiltMultipleEvent H ↔
      ∃ s t : E, s ≠ t ∧
        (∀ u : E, argmaxTilt f H h u ≤ argmaxTilt f H h s) ∧
        (∀ u : E, argmaxTilt f H h u ≤ argmaxTilt f H h t) := by
  constructor
  · intro hp
    obtain ⟨n, hp⟩ := Set.mem_iUnion.1 hp
    obtain ⟨k, z, hz, he⟩ := Set.mem_iUnion.1 hp
    rcases z with ⟨p, s, t⟩
    change p = (f, h) at he
    subst p
    have hd : 0 < dist (s : E) (t : E) := lt_of_lt_of_le (by positivity) hz.2.2
    exact ⟨s.1, t.1, dist_pos.1 hd, hz.1, hz.2.1⟩
  · rintro ⟨s, t, hne, hs, ht⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖s‖ ‖t‖)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
    have hms : s ∈ Metric.closedBall (0 : E) (n : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_max_left _ _).trans hn
    have hmt : t ∈ Metric.closedBall (0 : E) (n : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_max_right _ _).trans hn
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2
      ⟨k, ((f, h), (⟨s, hms⟩, ⟨t, hmt⟩)), ⟨hs, ht, hk.le⟩, rfl⟩⟩

omit [FiniteDimensional ℝ E] in
/-- Semantic unique-attainment equivalence, valid even on noncoercive profiles. -/
theorem mem_argmaxTiltUniqueEvent_iff (H : E →L[ℝ] E →L[ℝ] ℝ)
    (f : C(E, ℝ)) (h : E) :
    (f, h) ∈ argmaxTiltUniqueEvent H ↔
      ∃! s : E, ∀ t : E, argmaxTilt f H h t ≤ argmaxTilt f H h s := by
  change ((f, h) ∈ argmaxTiltAttainedEvent H ∧
    (f, h) ∉ argmaxTiltMultipleEvent H) ↔ _
  rw [mem_argmaxTiltAttainedEvent_iff, mem_argmaxTiltMultipleEvent_iff]
  constructor
  · rintro ⟨⟨s, hs⟩, hn⟩
    refine ⟨s, hs, ?_⟩
    intro t ht
    by_contra hne
    exact hn ⟨t, s, hne, ht, hs⟩
  · rintro ⟨s, hs, hu⟩
    refine ⟨⟨s, hs⟩, ?_⟩
    rintro ⟨u, v, hne, hU, hV⟩
    exact hne ((hu u hU).trans (hu v hV).symm)

section BorelUniqueEvent

variable [MeasurableSpace E] [BorelSpace E]

/-- Borel unique attainment follows from countably many CLOSED compact projections. -/
theorem measurableSet_argmaxTiltUniqueEvent (H : E →L[ℝ] E →L[ℝ] ℝ) :
    MeasurableSet (argmaxTiltUniqueEvent H) :=
  (MeasurableSet.iUnion fun n ↦ (isClosed_argmaxTiltBoundedAttained H n).measurableSet).diff
    (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun k ↦
      (isClosed_argmaxTiltBoundedMultiple H n k).measurableSet)

end BorelUniqueEvent



open EmpiricalProcess.WeightedGaussianLaw

omit [FiniteDimensional ℝ E] in
/-- At zero tilt the criterion is the actual quadratic-drift objective. -/
theorem argmaxTilt_zero (f : C(E, ℝ)) (H : E →L[ℝ] E →L[ℝ] ℝ) (s : E) :
    argmaxTilt f H 0 s = f s - argmaxQuadratic H s := by
  simp only [argmaxTilt, map_zero, zero_apply, add_zero]

omit [FiniteDimensional ℝ E] in
/-- The exact translation identity uses the SAME random anchor and the positive symmetric
linear tilt. It holds for every continuous profile and arbitrary bilinear H. -/
theorem argmaxTilt_shift_identity (f : C(E, ℝ))
    (H : E →L[ℝ] E →L[ℝ] ℝ) (h s : E) :
    argmaxTilt f H h (s + h) =
      argmaxTilt (anchoredProfileShift h f) H 0 s + f h + argmaxQuadratic H h := by
  have hb : argmaxSymmetricForm H h (s + h) =
      argmaxSymmetricForm H h s + argmaxSymmetricForm H h h :=
    map_add (argmaxSymmetricForm H h) s h
  rw [argmaxTilt, argmaxQuadratic_add, hb, argmaxSymmetricForm_diag,
    argmaxTilt_zero, anchoredProfileShift_apply]
  rw [add_comm s h]
  dsimp only [argmaxQuadratic]
  ring

omit [FiniteDimensional ℝ E] in
/-- Translation is a bijection of global maximum witnesses, not a path-stationarity claim. -/
theorem argmaxTilt_max_shift_iff (f : C(E, ℝ))
    (H : E →L[ℝ] E →L[ℝ] ℝ) (h s : E) :
    (∀ t : E, argmaxTilt f H h t ≤ argmaxTilt f H h (s + h)) ↔
      ∀ u : E, argmaxTilt (anchoredProfileShift h f) H 0 u ≤
        argmaxTilt (anchoredProfileShift h f) H 0 s := by
  constructor
  · intro hm u
    have hb := hm (u + h)
    rw [argmaxTilt_shift_identity, argmaxTilt_shift_identity] at hb
    linarith
  · intro hm t
    have he : t = (t - h) + h := (sub_add_cancel t h).symm
    rw [he, argmaxTilt_shift_identity, argmaxTilt_shift_identity]
    have hb := hm (t - h)
    linarith

omit [FiniteDimensional ℝ E] in
/-- The unique-attainment event transforms by the fixed whole anchored increment map. -/
theorem mem_argmaxTiltUniqueEvent_shift (f : C(E, ℝ))
    (H : E →L[ℝ] E →L[ℝ] ℝ) (h : E) :
    (f, h) ∈ argmaxTiltUniqueEvent H ↔
      (anchoredProfileShift h f, 0) ∈ argmaxTiltUniqueEvent H := by
  rw [mem_argmaxTiltUniqueEvent_iff, mem_argmaxTiltUniqueEvent_iff]
  constructor
  · rintro ⟨r, hr, hu⟩
    refine ⟨r - h, (argmaxTilt_max_shift_iff f H h (r - h)).1 ?_, ?_⟩
    · simpa only [sub_add_cancel] using hr
    · intro u hU
      have hm := (argmaxTilt_max_shift_iff f H h u).2 hU
      have he : u + h = r := hu (u + h) hm
      calc
        u = (u + h) - h := (add_sub_cancel_right u h).symm
        _ = r - h := congrArg (fun v : E ↦ v - h) he
  · rintro ⟨u, hu, huniq⟩
    refine ⟨u + h, (argmaxTilt_max_shift_iff f H h u).2 hu, ?_⟩
    intro r hr
    have hm := (argmaxTilt_max_shift_iff f H h (r - h)).1
      (by simpa only [sub_add_cancel] using hr)
    have he : r - h = u := huniq (r - h) hm
    calc
      r = (r - h) + h := (sub_add_cancel r h).symm
      _ = u + h := congrArg (fun v : E ↦ v + h) he

section AbstractAEArgmax

variable [MeasurableSpace E] [BorelSpace E]
  {A : Type*} [MeasurableSpace A] (P : Measure A) [IsProbabilityMeasure P]
  {F : A → C(E, ℝ)}

/-- Actual stationary-INCREMENT WHOLE laws and AE uniform subquadratic growth give AE
unique quadratic-drift attainment. Haar is chosen internally from a finite basis and is
nonzero/SigmaFinite even in dimension zero. No noise rank, expected value or argmax event
is a premise. The SAME selected process probability and profiles are unchanged. -/
theorem ae_existsUnique_argmax_of_wholeIncrements (hFm : Measurable F)
    (hSub : ∀ᵐ x ∂P, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s)
    (hI : ∀ h : E, (P.map F).map (anchoredProfileShift h) = P.map F) :
    ∀ᵐ x ∂P, ∃! s : E, ∀ t : E,
      F x t - argmaxQuadratic H t ≤ F x s - argmaxQuadratic H s := by
  classical
  let b := Module.finBasis ℝ E
  let ν : Measure E := b.addHaar
  let _ : Measure.IsAddHaarMeasure ν := by dsimp only [ν]; infer_instance
  let _ : SigmaFinite ν := by dsimp only [ν]; infer_instance
  have hν : ν ≠ 0 := by
    intro hz
    have hm : ν (_root_.parallelepiped b) = 1 := b.addHaar_self
    rw [hz] at hm
    exact zero_ne_one (by simpa only [Measure.coe_zero, Pi.zero_apply] using hm)
  let _ : NeZero ν := ⟨hν⟩
  have hJoint : MeasurableSet {z : A × E | (F z.1, z.2) ∈ argmaxTiltUniqueEvent H} :=
    (measurableSet_argmaxTiltUniqueEvent H).preimage
      ((hFm.comp measurable_fst).prodMk measurable_snd)
  have hFirst : ∀ᵐ x ∂P, ∀ᵐ h ∂ν, (F x, h) ∈ argmaxTiltUniqueEvent H :=
    hSub.mono fun x hx ↦ (ae_existsUnique_argmaxTilt ν (F x) hx H hpd).mono fun h hh ↦
      (mem_argmaxTiltUniqueEvent_iff H (F x) h).2 hh
  have hSwap : ∀ᵐ h ∂ν, ∀ᵐ x ∂P, (F x, h) ∈ argmaxTiltUniqueEvent H :=
    (Measure.ae_ae_comm hJoint).1 hFirst
  obtain ⟨h, hh⟩ := hSwap.exists
  let U0 : Set C(E, ℝ) := {f | (f, 0) ∈ argmaxTiltUniqueEvent H}
  have hU0 : MeasurableSet U0 :=
    (measurableSet_argmaxTiltUniqueEvent H).preimage
      (measurable_id.prodMk measurable_const)
  have hShift : ∀ᵐ x ∂P, anchoredProfileShift h (F x) ∈ U0 :=
    hh.mono fun x hx ↦ (mem_argmaxTiltUniqueEvent_shift (F x) H h).1 hx
  have hTm : Measurable (anchoredProfileShift (E := E) h) :=
    (anchoredProfileShift h).continuous.measurable
  have hLaw : P.map (fun x ↦ anchoredProfileShift h (F x)) = P.map F :=
    (Measure.map_map hTm hFm).symm.trans (hI h)
  have hMapped : ∀ᵐ f ∂P.map (fun x ↦ anchoredProfileShift h (F x)), f ∈ U0 :=
    (ae_map_iff (hTm.comp hFm).aemeasurable hU0).2 hShift
  rw [hLaw] at hMapped
  have hBase : ∀ᵐ x ∂P, F x ∈ U0 := (ae_map_iff hFm.aemeasurable hU0).1 hMapped
  filter_upwards [hBase] with x hx
  have hu := (mem_argmaxTiltUniqueEvent_iff H (F x) 0).1 hx
  simpa only [argmaxTilt_zero] using hu

/-- The existing measurable-maximizer theorem yields a selector into Borel E from ANY
measurable sample space. Its AE maximum is STRICT after combining the derived uniqueness.
No topology/completion of A, measurable raw choice, selector moment or new framework is
assumed. The selector law is tight, with no integrability conclusion. -/
theorem exists_measurable_strict_argmax_of_wholeIncrements (hFm : Measurable F)
    (hSub : ∀ᵐ x ∂P, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ s : E, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s)
    (hI : ∀ h : E, (P.map F).map (anchoredProfileShift h) = P.map F) :
    ∃ S : A → E, Measurable S ∧
      (∀ᵐ x ∂P, ∃! s : E, ∀ t : E,
        F x t - argmaxQuadratic H t ≤ F x s - argmaxQuadratic H s) ∧
      (∀ᵐ x ∂P, ∀ t : E, t ≠ S x →
        F x t - argmaxQuadratic H t < F x (S x) - argmaxQuadratic H (S x)) ∧
      IsTightMeasureSet {P.map S} := by
  have hUnique := ae_existsUnique_argmax_of_wholeIncrements P hFm hSub H hpd hI
  let Z : A → E → ℝ := fun x s ↦ F x s - argmaxQuadratic H s
  have hZm : ∀ s : E, AEMeasurable (fun x ↦ Z x s) P := by
    intro s
    exact (((continuous_eval_const s).measurable.comp hFm).sub_const _).aemeasurable
  have hCont : ∀ᵐ x ∂P, Continuous (Z x) := by
    apply ae_of_all
    intro x
    dsimp only [Z, argmaxQuadratic]
    fun_prop
  have hEx : ∀ᵐ x ∂P, ∃ s : E, ∀ t : E, Z x t ≤ Z x s := by
    filter_upwards [hUnique] with x hx
    obtain ⟨s, hs, hu⟩ := hx
    exact ⟨s, hs⟩
  have hUniq : ∀ᵐ x ∂P, ∀ s t : E,
      (∀ u : E, Z x u ≤ Z x s) → (∀ u : E, Z x u ≤ Z x t) → s = t := by
    filter_upwards [hUnique] with x hx
    obtain ⟨s0, hs0, hu⟩ := hx
    intro s t hs ht
    exact (hu s hs).trans (hu t ht).symm
  obtain ⟨S, hSm, hMax⟩ := ArgmaxMaximizer.exists_measurable_isMax hZm hCont hEx hUniq
  let _ : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hSm.aemeasurable).2 inferInstance
  refine ⟨S, hSm, hUnique, ?_, isTightMeasureSet_singleton_of_innerRegular⟩
  filter_upwards [hMax, hUniq] with x hm hu
  intro t hne
  by_contra hnot
  have hge : Z x (S x) ≤ Z x t := le_of_not_gt hnot
  have ht : ∀ u : E, Z x u ≤ Z x t := fun u ↦ (hm u).trans hge
  exact hne (hu t (S x) ht hm)

end AbstractAEArgmax

end EmpiricalProcess.StationaryArgmax
