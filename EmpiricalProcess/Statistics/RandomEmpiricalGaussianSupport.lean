/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Random empirical processes: Problem 3.13.1

van der Vaart and Wellner (2023), §3.13, Problem 3.13.1 (p. 583): *a zero-mean Gaussian random
element in a separable Banach space gives probability one to `⋃_{m ∈ ℕ} K_m^δ`, for every
`δ > 0`, for `K_m` equal to `m` times the unit ball of its reproducing kernel Hilbert space.*
The book's hint derives this from the geometric form of Borell's inequality (Proposition
A.2.13): `P(X ∈ K_m^δ) ≥ Φ(Φ⁻¹(P(‖X‖ < δ)) + m) → 1`.

## The balls `K_m`

For a law `μ` on a separable Banach space `D` with `∫ ‖x‖² dμ < ∞`, set

  `K_m = {∫ g(x) x dμ(x) : g ∈ L₂(μ), ‖g‖_{L₂(μ)} ≤ m}` (`covarianceBall μ m`).

For a centered Gaussian `μ` this is the standard description of `m` times the CLOSED unit
ball of its reproducing kernel Hilbert space. This file does not formalize that closed-radius
image identification. The intrinsic unit ball in Appendix A.2 (pp. 611–612) is OPEN.
`EmpiricalProcess.Probability.GaussianRKHSProjection` proves that dual-subspace projection
preserves the proper second-moment integral and contracts the coefficient norm; its STRICT
all-`L₂` image equals the existing open `GaussianSeries.rkhsUnitBall μ`.
`EmpiricalProcess.Statistics.RandomEmpiricalIntrinsicSupport` proves the literal open-ball
support statement for the SAME centered Gaussian law, without identifying open and closed
balls at the same radius.
Whether `K_m^δ` denotes the open or the closed `δ`-enlargement does not matter: the open one
(`Metric.thickening`) is used, which gives the stronger statement.

## Method

No Borell inequality is needed. The range `S = {∫ ℓ(x) x dμ(x) : ℓ ∈ D*}` of the second-moment
operator is contained in `⋃_m K_m`, so `⋃_m K_m^δ` contains the closure of `S` for every
`δ > 0`. The closure `V` of `S` carries `μ`: by the Hahn–Banach theorem every `x ∉ V` has a
functional `ℓ` vanishing on `V` with `ℓ(x) ≠ 0`; then `∫ ℓ² dμ = ℓ(∫ ℓ(y) y dμ(y)) = 0`, so the
open set `{ℓ ≠ 0}` is `μ`-null, and countably many such sets cover `Vᶜ` (Lindelöf).

## Main results

* `ae_mem_closure_range_integral_smul`: `μ`-almost every point lies in the closure of the range
  of the second-moment operator, for any `μ` with a finite second moment.
* `ae_forall_exists_mem_thickening_covarianceBall`: **Problem 3.13.1**, general form: almost
  surely, for every `δ > 0`, the point lies in some `K_m^δ`.
* `measure_iUnion_thickening_covarianceBall`: the same as `μ(⋃_m K_m^δ) = 1` for a probability
  measure; `measure_iUnion_thickening_covarianceBall_of_isGaussian`: **Problem 3.13.1** for a
  Gaussian law (Mathlib's `IsGaussian`; the second moment is Fernique's theorem).
* Non-vacuity: `measure_iUnion_thickening_covarianceBall_inl` (the degenerate Gaussian law of
  `(Z, 0)`, `Z ∼ N(0, 1)`, on `ℝ × ℝ`) together with `not_mem_iUnion_thickening_covarianceBall_inl`,
  which shows that there `⋃_m K_m^1` is not the whole space, so the statement is not vacuous.
  The example is finite-dimensional, where `⋃_m K_m` itself already carries `μ`; no
  infinite-dimensional example is formalized.

## Deviations from the book

* Neither Gaussianity nor centring is used: the statement holds for every finite Borel measure
  with `∫ ‖x‖² dμ < ∞` on a separable Banach space, with `K_m` defined through the (uncentred)
  second-moment operator. For a centered Gaussian law it is the book's statement.
* The CLOSED-radius image identification for `K_m` is not formalized in this file. The
  intrinsic OPEN-ball Problem 3.13.1 frontend and strict all-coefficient image equality are
  in the companion modules above. Neither asserts that a closed ball equals an open ball.
-/

namespace EmpiricalProcess

namespace GaussianSupport

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- The ball `K_m = {∫ g(x) • x dμ(x) : g ∈ L₂(μ), ‖g‖_{L₂(μ)} ≤ m}` of the second-moment
operator of `μ`. For a centered Gaussian law it is `m` times the closed unit ball of the
reproducing kernel Hilbert space of `μ` (see the module docstring). -/
def covarianceBall (μ : Measure D) (m : ℝ) : Set D :=
  {y | ∃ g : D → ℝ, MemLp g 2 μ ∧ eLpNorm g 2 μ ≤ ENNReal.ofReal m ∧ ∫ x, g x • x ∂μ = y}

omit [BorelSpace D] in
theorem covarianceBall_mono (μ : Measure D) {m m' : ℝ} (h : m ≤ m') :
    covarianceBall μ m ⊆ covarianceBall μ m' := by
  rintro y ⟨g, hg, hgm, rfl⟩
  exact ⟨g, hg, hgm.trans (ENNReal.ofReal_le_ofReal h), rfl⟩

omit [BorelSpace D] in
/-- For `g ∈ L₂(μ)` and a finite second moment, `x ↦ g(x) • x` is Bochner integrable. -/
private theorem integrable_smul_id_of_memLp {μ : Measure D} (hμ : MemLp id 2 μ) {g : D → ℝ}
    (hg : MemLp g 2 μ) : Integrable (fun x => g x • x) μ := by
  have hn : MemLp (fun x : D => ‖x‖) 2 μ := hμ.norm
  have hprod : Integrable (fun x => g x * ‖x‖) μ := hg.integrable_mul hn
  refine hprod.norm.mono' (hg.aestronglyMeasurable.smul hμ.aestronglyMeasurable) ?_
  refine ae_of_all _ fun x => ?_
  rw [norm_smul, norm_mul, norm_norm]

omit [BorelSpace D] in
/-- A continuous linear functional is in `L₂(μ)` when `μ` has a finite second moment. -/
private theorem memLp_strongDual {μ : Measure D} (hμ : MemLp id 2 μ) (ℓ : StrongDual ℝ D) :
    MemLp (fun x => ℓ x) 2 μ :=
  ℓ.comp_memLp' hμ

variable [CompleteSpace D]

omit [BorelSpace D] in
/-- `ℓ(∫ ℓ(y) • y dμ(y)) = ∫ ℓ² dμ`. -/
private theorem apply_integral_smul_self {μ : Measure D} (hμ : MemLp id 2 μ) (ℓ : StrongDual ℝ D) :
    ℓ (∫ y, ℓ y • y ∂μ) = ∫ y, ℓ y ^ 2 ∂μ := by
  rw [← ℓ.integral_comp_comm (integrable_smul_id_of_memLp hμ (memLp_strongDual hμ ℓ))]
  simp [sq]

omit [BorelSpace D] [CompleteSpace D] in
/-- The range of the second-moment operator lies in `⋃_m K_m`. -/
theorem integral_smul_mem_iUnion_covarianceBall {μ : Measure D} (hμ : MemLp id 2 μ)
    (ℓ : StrongDual ℝ D) : ∫ y, ℓ y • y ∂μ ∈ ⋃ m : ℕ, covarianceBall μ m := by
  have hℓ := memLp_strongDual hμ ℓ
  refine mem_iUnion.2 ⟨⌈(eLpNorm (fun x => ℓ x) 2 μ).toReal⌉₊, ?_⟩
  refine ⟨fun x => ℓ x, hℓ, ?_, rfl⟩
  calc eLpNorm (fun x => ℓ x) 2 μ
      = ENNReal.ofReal (eLpNorm (fun x => ℓ x) 2 μ).toReal :=
        (ENNReal.ofReal_toReal hℓ.eLpNorm_ne_top).symm
    _ ≤ ENNReal.ofReal (⌈(eLpNorm (fun x => ℓ x) 2 μ).toReal⌉₊ : ℝ) :=
        ENNReal.ofReal_le_ofReal (Nat.le_ceil _)

variable [SecondCountableTopology D]

omit [BorelSpace D] in
/-- **The second-moment operator has dense range in the support.** For a measure `μ` with a
finite second moment on a separable Banach space, `μ`-almost every point lies in the closure of
`{∫ ℓ(y) • y dμ(y) : ℓ ∈ D*}`. Neither Gaussianity nor centring is needed. -/
theorem ae_mem_closure_range_integral_smul {μ : Measure D} (hμ : MemLp id 2 μ) :
    ∀ᵐ x ∂μ, x ∈ closure (range fun ℓ : StrongDual ℝ D => ∫ y, ℓ y • y ∂μ) := by
  let T : StrongDual ℝ D →ₗ[ℝ] D :=
    { toFun := fun ℓ => ∫ y, ℓ y • y ∂μ
      map_add' := fun ℓ ℓ' => by
        simp only [add_apply, add_smul]
        exact integral_add (integrable_smul_id_of_memLp hμ (memLp_strongDual hμ ℓ))
          (integrable_smul_id_of_memLp hμ (memLp_strongDual hμ ℓ'))
      map_smul' := fun c ℓ => by
        simp only [smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact integral_smul c _ }
  set W : Submodule ℝ D := (LinearMap.range T).topologicalClosure with hWdef
  have hW : (W : Set D) = closure (range fun ℓ : StrongDual ℝ D => ∫ y, ℓ y • y ∂μ) := by
    rw [hWdef, Submodule.topologicalClosure_coe]
    rfl
  rw [← hW]
  -- every point outside `W` has a functional vanishing on `W` and not at the point
  have hsep : ∀ x ∉ (W : Set D), ∃ f : StrongDual ℝ D, (∀ b ∈ W, f b = 0) ∧ f x ≠ 0 := by
    intro x hx
    obtain ⟨f, u, hfx, hfW⟩ :=
      geometric_hahn_banach_point_closed W.convex
        (LinearMap.range T).isClosed_topologicalClosure hx
    have hu : u < 0 := by simpa using hfW 0 W.zero_mem
    refine ⟨f, fun b hb => ?_, fun h0 => by linarith⟩
    by_contra hne
    have := hfW (((u - 1) / f b) • b) (W.smul_mem _ hb)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  -- such a functional vanishes `μ`-almost everywhere
  have hnull : ∀ f : StrongDual ℝ D, (∀ b ∈ W, f b = 0) → μ {y | f y ≠ 0} = 0 := by
    intro f hf
    have hfh : f (∫ y, f y • y ∂μ) = 0 :=
      hf _ (Submodule.le_topologicalClosure _ (LinearMap.mem_range.2 ⟨f, rfl⟩))
    rw [apply_integral_smul_self hμ] at hfh
    have hint : Integrable (fun y => f y ^ 2) μ := (memLp_strongDual hμ f).integrable_sq
    have hae := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg (f y)) hint).1 hfh
    refine ae_iff.1 ?_
    filter_upwards [hae] with y hy
    simpa using hy
  -- Lindelöf: countably many such open sets cover the complement of `W`
  choose! F hFW hFx using hsep
  have hcover : (W : Set D)ᶜ ⊆ ⋃ x ∈ (W : Set D)ᶜ, {y | F x y ≠ 0} := fun x hx =>
    mem_iUnion₂.2 ⟨x, hx, hFx x hx⟩
  obtain ⟨C, hCsub, hCc, hCeq⟩ := TopologicalSpace.isOpen_biUnion_countable (W : Set D)ᶜ
    (fun x => {y | F x y ≠ 0}) fun x _ => isOpen_ne_fun (F x).continuous continuous_const
  rw [ae_iff]
  refine measure_mono_null (fun y hy => hcover (by simpa using hy)) ?_
  rw [← hCeq]
  exact (measure_biUnion_null_iff hCc).2 fun x hx => hnull (F x) (hFW x (hCsub hx))

omit [BorelSpace D] in
/-- **Problem 3.13.1, general form** (van der Vaart and Wellner (2023), p. 583): for a measure
`μ` with a finite second moment on a separable Banach space, almost every point lies, for every
`δ > 0`, in the open `δ`-enlargement of some `K_m = covarianceBall μ m`. -/
theorem ae_forall_exists_mem_thickening_covarianceBall {μ : Measure D} (hμ : MemLp id 2 μ) :
    ∀ᵐ x ∂μ, ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, x ∈ thickening δ (covarianceBall μ m) := by
  filter_upwards [ae_mem_closure_range_integral_smul hμ] with x hx δ hδ
  obtain ⟨_, ⟨ℓ, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hx δ hδ
  obtain ⟨m, hm⟩ := mem_iUnion.1 (integral_smul_mem_iUnion_covarianceBall hμ ℓ)
  exact ⟨m, mem_thickening_iff.2 ⟨_, hm, hd⟩⟩

/-- **Problem 3.13.1** as `μ(⋃_m K_m^δ) = 1`, for a probability measure with a finite second
moment on a separable Banach space. -/
theorem measure_iUnion_thickening_covarianceBall {μ : Measure D} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {δ : ℝ} (hδ : 0 < δ) :
    μ (⋃ m : ℕ, thickening δ (covarianceBall μ m)) = 1 := by
  rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion fun m => isOpen_thickening.measurableSet)]
  refine measure_mono_null (fun x hx => ?_)
    (ae_iff.1 (ae_forall_exists_mem_thickening_covarianceBall hμ))
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hx
  simp only [mem_ofPred_eq, not_forall, not_exists]
  exact ⟨δ, hδ, hx⟩

/-- **Problem 3.13.1** (van der Vaart and Wellner (2023), p. 583): a Gaussian law on a separable
Banach space gives probability one to `⋃_{m ∈ ℕ} K_m^δ` for every `δ > 0`. The book assumes the
law centered, in which case `K_m` is `m` times the unit ball of the reproducing kernel Hilbert
space; centring is not used. The finite second moment is Fernique's theorem. -/
theorem measure_iUnion_thickening_covarianceBall_of_isGaussian (μ : Measure D) [IsGaussian μ]
    {δ : ℝ} (hδ : 0 < δ) : μ (⋃ m : ℕ, thickening δ (covarianceBall μ m)) = 1 :=
  measure_iUnion_thickening_covarianceBall IsGaussian.memLp_two_id hδ

/-! ### Non-vacuity -/

/-- The degenerate Gaussian law of `(Z, 0)` on `ℝ × ℝ`, `Z ∼ N(0, 1)`. -/
noncomputable def inlGaussian : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).map (ContinuousLinearMap.inl ℝ ℝ ℝ)

instance : IsGaussian inlGaussian := by
  unfold inlGaussian; infer_instance

/-- **Non-vacuity of Problem 3.13.1**: the Gaussian law of `(Z, 0)` on `ℝ × ℝ` gives probability
one to `⋃_m K_m^δ`. -/
theorem measure_iUnion_thickening_covarianceBall_inl {δ : ℝ} (hδ : 0 < δ) :
    inlGaussian (⋃ m : ℕ, thickening δ (covarianceBall inlGaussian m)) = 1 :=
  measure_iUnion_thickening_covarianceBall_of_isGaussian inlGaussian hδ

/-- The balls `K_m` of the law of `(Z, 0)` lie on the first axis. -/
theorem snd_eq_zero_of_mem_covarianceBall_inl {m : ℝ} {y : ℝ × ℝ}
    (hy : y ∈ covarianceBall inlGaussian m) : y.2 = 0 := by
  obtain ⟨g, hg, -, rfl⟩ := hy
  have hint := integrable_smul_id_of_memLp (IsGaussian.memLp_two_id (μ := inlGaussian)) hg
  have hsnd : (∫ x, g x • x ∂inlGaussian).2 = ∫ x, g x * x.2 ∂inlGaussian := by
    have := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint
    simpa using this.symm
  rw [hsnd]
  have hae : ∀ᵐ x ∂inlGaussian, x.2 = 0 := by
    unfold inlGaussian
    rw [ae_map_iff (ContinuousLinearMap.inl ℝ ℝ ℝ).continuous.aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)]
    exact ae_of_all _ fun t => rfl
  rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
    filter_upwards [hae] with x hx; rw [hx, mul_zero])]
  simp

/-- The statement of Problem 3.13.1 is not vacuous: for the law of `(Z, 0)`, the point
`(0, 2)` is not in `⋃_m K_m^1`. -/
theorem not_mem_iUnion_thickening_covarianceBall_inl :
    ((0 : ℝ), (2 : ℝ)) ∉ ⋃ m : ℕ, thickening 1 (covarianceBall inlGaussian m) := by
  simp only [mem_iUnion, not_exists]
  intro m hm
  obtain ⟨y, hy, hd⟩ := mem_thickening_iff.1 hm
  have h2 := snd_eq_zero_of_mem_covarianceBall_inl hy
  have hle : dist ((0 : ℝ), (2 : ℝ)).2 y.2 ≤ dist ((0 : ℝ), (2 : ℝ)) y := by
    rw [Prod.dist_eq]; exact le_max_right _ _
  rw [h2, Real.dist_eq] at hle
  norm_num at hle
  linarith

end GaussianSupport

end EmpiricalProcess
