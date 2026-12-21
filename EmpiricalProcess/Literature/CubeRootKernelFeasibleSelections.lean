/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootKernelSourceRateExample

/-!
# Measurable feasible kernel-reshape selections

Cattaneo, Jansson and Nagasawa (2020), Theorem 1, display (10), p. 2210,
requires a bootstrap near maximizer for the empirical curvature held fixed
at the original sample estimator. These builders retain any GIVEN measurable
sample estimator in the nondegenerate finite-feature model and construct NEW
jointly measurable bootstrap near maximizers for the SAME supplied measurable
finite bilinear form. The actual empirical kernel form is measurably derived.
No consistency, rate, Gaussian law or near-maximizer conclusion is assumed.
This local IndexRegular model is not all of global Condition MS or CMS.
-/

namespace EmpiricalProcess.CubeRoot

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ZMS" => Bool × ℝ × E2
local notation "Bilin" => E2 →L[ℝ] E2 →L[ℝ] ℝ

/-- The actual empirical finite bilinear kernel Hessian is measurable at
any given measurable sample estimator, including the totalized empty row.
CJN (2020), Section 4.1, p. 2212. -/
theorem measurable_msKernelHess_comp {Ω : Type*} [MeasurableSpace Ω]
    {θ : Ω → E2} (hθ : Measurable θ) {n : ℕ} {X : Fin n → Ω → ZMS}
    (hX : ∀ i, Measurable (X i)) {Kd : ℝ → ℝ} (hKd : Measurable Kd) (h : ℝ) :
    Measurable (fun ω ↦ msKernelHess Kd h (θ ω) (fun i ↦ X i ω)) := by
  have hw : ∀ i, Measurable fun ω ↦ msKernelWeight Kd h (θ ω) (X i ω) :=
    fun i ↦ by
      have hit := (measurable_msKernelWeight_uncurry hKd h).comp (hθ.prodMk (hX i))
      exact hit
  have hx2 : ∀ i, Measurable fun ω ↦ (X i ω).2.2 :=
    fun i ↦ (measurable_snd.comp measurable_snd).comp (hX i)
  have hrank : ∀ i, Measurable fun ω ↦ innerRankOne (X i ω).2.2 :=
    fun i ↦ continuous_innerRankOne.measurable.comp (hx2 i)
  change Measurable (fun ω ↦ -((n : ℝ)⁻¹ • ∑ i : Fin n,
    msKernelWeight Kd h (θ ω) (X i ω) • innerRankOne (X i ω).2.2))
  exact ((measurable_const : Measurable fun _ : Ω ↦ (n : ℝ)⁻¹).smul
    (Finset.measurable_sum Finset.univ fun i _ ↦ (hw i).smul (hrank i))).neg

private theorem continuous_kernelQuadDrift_left (θ : E2) :
    Continuous (fun p : E2 × Bilin ↦ quadDrift p.1 p.2 θ) := by
  unfold quadDrift
  fun_prop

/-- NEW measurable bootstrap near maximizers for any GIVEN measurable
sample estimator in the actual model ball and the SAME measurable empirical
bilinear curvature. Near maximization of the ORIGINAL paper reshape is
DERIVED from countable tilted candidates, with no desired selector premise.
CJN (2020), Theorem 1, display (10), p. 2210; supplement pp. 1–3. -/
theorem exists_msVecExample_reshaped_bootstrap_nearMax
    (θhat : ℕ → (ℕ → ZMS) → E2) (hθhatm : ∀ n, Measurable (θhat n))
    (hθhatΘ : ∀ n ω, θhat n ω ∈ closedBall msVecTheta0 2⁻¹)
    (H : ℕ → (ℕ → ZMS) → Bilin) (hHm : ∀ n, Measurable (H n)) :
    ∃ θt : ∀ n, (ℕ → ZMS) → (Fin n → Fin n) → E2,
      (∀ n, Measurable (Function.uncurry (θt n))) ∧
      (∀ n ω w, θt n ω w ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
        ((canonLaw msVecExample).prod (efronMeasure n)) {p | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
            (sampleMean (fun z θ ↦ msCritVec θ z) (fun i : Fin n ↦ p.1 i)) (θhat n p.1)
            (H n p.1) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
            (sampleMean (fun z θ ↦ msCritVec θ z) (fun i : Fin n ↦ p.1 i)) (θhat n p.1)
            (H n p.1) θ}) atTop (𝓝 0)) := by
  let θ0 := msVecTheta0
  let Θ : Set E2 := closedBall θ0 2⁻¹
  let Z := ZMS
  let μ : Measure (ℕ → Z) := canonLaw msVecExample
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  have hΘc : Convex ℝ Θ := convex_closedBall θ0 2⁻¹
  have hball : ball θ0 2⁻¹ ⊆ Θ := ball_subset_closedBall
  have hnull : ∀ θ : E2, msVecExample {z | msIndex θ z = 0} = 0 :=
    measure_msIndex_eq_zero hasMsCondDensity_msVecExample msVecDensity_le_one
  have hX : ∀ i, Measurable fun ω : ℕ → Z ↦ ω i := fun i ↦ measurable_pi_apply i
  have hlawn : ∀ n, μ.map (fun (ω : ℕ → Z) (i : Fin n) ↦ ω i) =
      Measure.pi fun _ ↦ msVecExample :=
    fun n ↦ Measure.map_infinitePi_fin_eq_pi msVecExample n
  obtain ⟨d, hdΘ, hdapprox⟩ := exists_msTilt_candidates θ0 hΘc hη hball
  have hdist : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ‖θ - θ'‖ ≤ 1 := fun θ hθ θ' hθ' ↦ by
    rw [← dist_eq_norm]
    have := dist_triangle_right θ θ' θ0
    rw [mem_closedBall] at hθ hθ'
    linarith
  have hboot : ∀ n (j : Fin n), Measurable fun p : (ℕ → Z) × (Fin n → Fin n) ↦
      p.1 (p.2 j) := fun n j ↦ measurable_from_prod_countable_left fun w ↦
        measurable_pi_apply ((w j : Fin n) : ℕ)
  have hqm : ∀ n k, Measurable fun p : (ℕ → Z) × (Fin n → Fin n) ↦
      quadDrift (θhat n p.1) (H n p.1) (d k) := fun n k ↦
    (continuous_kernelQuadDrift_left (d k)).measurable.comp
      ((hθhatm n |>.comp measurable_fst).prodMk (hHm n |>.comp measurable_fst))
  have hsel2 : ∀ n : ℕ, ∃ g : (ℕ → Z) × (Fin n → Fin n) → E2, Measurable g ∧ (∀ p, g p ∈ Θ) ∧
      ∀ p, ∀ θ ∈ Θ,
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (H n p.1) θ ≤
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (H n p.1) (g p) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d k)
      (f := fun (p : (ℕ → Z) × (Fin n → Fin n)) θ =>
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (H n p.1) θ)
      (fun k => measurable_const) (fun k _ => hdΘ k) (fun k => ?_) (fun p θ hθ τ hτ => ?_)
      (fun p => ⟨2 + ‖H n p.1‖ / 2, ?_⟩) (ermBootTol_pos n)
    · simp only [reshape, sampleMean]
      exact ((measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        (measurable_msTiltCrit θ0 (d k)).comp (hboot n j))).sub
        (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          (measurable_msTiltCrit θ0 (d k)).comp ((measurable_pi_apply _).comp
            measurable_fst)))).add (hqm n k)
    · obtain ⟨u, hut, hu⟩ := hdapprox θ hθ
      have hev : ∀ᶠ j in atTop, (∀ i : Fin n, msTiltCrit θ0 (d (u j)) (p.1 (p.2 i)) =
          msTiltCrit θ0 θ (p.1 (p.2 i))) ∧ ∀ i : Fin n, msTiltCrit θ0 (d (u j)) (p.1 i) =
          msTiltCrit θ0 θ (p.1 i) :=
        (eventually_all.2 fun i => hu _).and (eventually_all.2 fun i => hu _)
      have hcq : Continuous fun θ' : E2 => quadDrift (θhat n p.1) (H n p.1) θ' := by
        simp only [quadDrift]; fun_prop
      have hql := (hcq.tendsto θ).comp hut
      have hlt := hql.eventually (lt_mem_nhds (show
        quadDrift (θhat n p.1) (H n p.1) θ - τ <
          quadDrift (θhat n p.1) (H n p.1) θ by linarith))
      obtain ⟨j, hj1, hj2⟩ := (hev.and hlt).exists
      refine ⟨u j, ?_⟩
      simp only [reshape, sampleMean, hj1.1, hj1.2]
      simp only [Function.comp_apply] at hj2
      linarith
    · rintro _ ⟨k, rfl⟩
      simp only [reshape, sampleMean]
      have h1 := (le_abs_self _).trans (abs_inv_mul_sum_le_one
        (fun z => abs_msTiltCrit_le_one θ0 (d k) z) fun j : Fin n => p.1 (p.2 j))
      have h2 := neg_abs_le ((n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 (d k) (p.1 i))
      have h3 := abs_inv_mul_sum_le_one (fun z => abs_msTiltCrit_le_one θ0 (d k) z)
        fun i : Fin n => p.1 i
      have h4 := (le_abs_self _).trans (abs_quadDrift_le (θhat n p.1) (d k)
        (H n p.1) (hdist _ (hdΘ k) _ (hθhatΘ n p.1)))
      linarith
  choose g hgm hgΘ hgmax using hsel2
  set θt : ∀ n, (ℕ → Z) → (Fin n → Fin n) → E2 := fun n ω w => g n (ω, w) with hθtdef
  -- near maximization of the tilted criteria, then of the paper's criteria
  have hnearbT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (H n p.1) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (H n p.1) θ}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le hε] with n hn
    symm
    refine measure_mono_null (fun p ⟨θ, hθ, hlt⟩ => ?_) measure_empty
    have := hgmax n p θ hθ
    simp only [hθtdef] at hlt
    linarith
  have hnearb := tendsto_near_reshape_msCritVec_of_msTilt (μ := μ) (P := msVecExample)
    hnull θ0 (Θ := Θ) hX hlawn (θhat := θhat) (Ht := H) (θt := θt) hnearbT
  exact ⟨θt, fun n ↦ hgm n, fun n ω w ↦ hgΘ n (ω, w), hnearb⟩

end EmpiricalProcess.CubeRoot
