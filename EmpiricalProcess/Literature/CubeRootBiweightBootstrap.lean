/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBiweightModelHessian

/-!
# Feasible biweight reshaping at the source bandwidth power

Cattaneo, Jansson and Nagasawa (2020), Theorem 1, display (10), p. 2210,
and Section 4.1, p. 2212, allow an empirical kernel curvature estimator.
Here the finite-feature IndexRegular model uses the ACTUAL empirical
biweight Hessian at a measurable sample near maximizer, and NEW jointly
measurable near maximizers of the reshape containing that SAME matrix.
The bandwidth (n+1)^(-1/7) is admitted by the proved model-specific n*h^4
route. Its leading bias is zero, so source-AMSE POWER does not mean
model-AMSE optimality. Generic Condition K (iii), n*h^3, full Condition MS,
CMS and Honore--Kyriazidou identification are not asserted.
-/

namespace EmpiricalProcess.CubeRoot

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The everywhere positive bandwidth (n+1)^(-1/7), at the power suggested
by Cattaneo, Jansson and Nagasawa (2020), supplemental Lemma MS (ii),
pp. 16, 18–19. It is a sufficient bandwidth here, not an optimality claim:
the finite-feature model's leading bias vanishes. -/
noncomputable def biweightSeventhBandwidth (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (-(1 / 7 : ℝ))

/-- All-n positivity, including n=0, of the sufficient source-power
bandwidth for the biweight Hessian (Cattaneo, Jansson and Nagasawa (2020),
p. 2212, supplemental Lemma MS, pp. 16–19). -/
theorem biweightSeventhBandwidth_pos (n : ℕ) : 0 < biweightSeventhBandwidth n :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem tendsto_natCast_add_one :
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- The sufficient source-power biweight bandwidth tends to zero
(Cattaneo, Jansson and Nagasawa (2020), p. 2212, supplemental Lemma MS,
pp. 16–19). -/
theorem tendsto_biweightSeventhBandwidth :
    Tendsto biweightSeventhBandwidth atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 7)).comp tendsto_natCast_add_one

/-- The source-power bandwidth satisfies the NEW sufficient n*h^4
condition for this concrete biweight model. This direct consequence of
(n+1)^(-1/7) is used with Cattaneo, Jansson and Nagasawa (2020), p. 2212,
supplement pp. 17–18; it is not the generic source n*h^3 proof. -/
theorem tendsto_natCast_mul_biweightSeventhBandwidth_pow_four :
    Tendsto (fun n : ℕ => (n : ℝ) * biweightSeventhBandwidth n ^ 4) atTop atTop := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have he : (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) =
        fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) := by
      funext n
      field_simp
      ring
    rw [he]
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hi : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero] using hc.sub hi
  have hp : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (3 / 7 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 7)).comp tendsto_natCast_add_one
  have hg := Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hr hp
  refine hg.congr' (Eventually.of_forall fun n => ?_)
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hpow : biweightSeventhBandwidth n ^ 4 = ((n : ℝ) + 1) ^ (-(4 / 7 : ℝ)) := by
    rw [biweightSeventhBandwidth, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have he : ((n : ℝ) + 1) ^ (-(4 / 7 : ℝ)) =
      ((n : ℝ) + 1) ^ (3 / 7 : ℝ) / ((n : ℝ) + 1) := by
    calc
      _ = ((n : ℝ) + 1) ^ ((3 / 7 : ℝ) - 1) := by congr 1; ring
      _ = ((n : ℝ) + 1) ^ (3 / 7 : ℝ) / ((n : ℝ) + 1) ^ (1 : ℝ) :=
        Real.rpow_sub hN _ _
      _ = _ := by rw [Real.rpow_one]
  change (n : ℝ) / ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (3 / 7 : ℝ) =
    (n : ℝ) * biweightSeventhBandwidth n ^ 4
  rw [hpow, he]
  ring

private theorem eventually_biweightSeventhBandwidth_small :
    ∀ᶠ n in atTop, biweightSeventhBandwidth n ≤ 1 / 8 :=
  (tendsto_biweightSeventhBandwidth.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).mono fun _ hn => hn.le

/-- Actual kernel curvature consistency at any consistent sample
estimator for the sufficient bandwidth (n+1)^(-1/7), specializing
Cattaneo, Jansson and Nagasawa (2020), p. 2212 and supplemental Lemma MS,
pp. 15–18. The proof uses the NEW n*h^4 route, not the stronger old
pathwise remainder condition; leading bias is zero, with no optimality claim. -/
theorem tendstoOuterProb_msKernelHess_msVecExample_biweightSeventh
    {θhat : ℕ → (ℕ → Bool × ℝ × E2) → E2}
    (hθ : TendstoOuterProb (canonLaw msVecExample) θhat atTop fun _ => msVecTheta0) :
    TendstoOuterProb (canonLaw msVecExample)
      (fun n ω => msKernelHess biweightDeriv (biweightSeventhBandwidth n)
        (θhat n ω) (fun i : Fin n => ω i)) atTop
      fun _ => -indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2)
        (fun _ _ => 2) msVecTheta0 :=
  tendstoOuterProb_msKernelHess_msVecExample_of_nh4 biweightSeventhBandwidth_pos
    eventually_biweightSeventhBandwidth_small
    tendsto_natCast_mul_biweightSeventhBandwidth_pow_four hθ

private theorem exists_biweightSelections (bw : ℕ → ℝ) :
    ∃ (θhat : ℕ → (ℕ → Bool × ℝ × E2) → E2)
      (θt : ∀ n, (ℕ → Bool × ℝ × E2) → (Fin n → Fin n) → E2),
      (∀ n, Measurable (θhat n)) ∧ (∀ n, Measurable (Function.uncurry (θt n))) ∧
      (∀ n ω, θhat n ω ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ n ω w, θt n ω w ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => msVecExample)
        {ω | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (θhat n ω) (ω i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (ω i)})
        atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
        ((Measure.infinitePi fun _ : ℕ => msVecExample).prod (efronMeasure n))
        {p | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
            (msKernelHess biweightDeriv (bw n) (θhat n p.1)
              fun i : Fin n => p.1 i) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
            (msKernelHess biweightDeriv (bw n) (θhat n p.1)
              fun i : Fin n => p.1 i) θ}) atTop (𝓝 0)) := by
  set θ0 := msVecTheta0
  set Θ : Set E2 := closedBall θ0 2⁻¹
  set Z := Bool × ℝ × E2
  set μ : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ => msVecExample with hμdef
  set Ht : ∀ n, (ℕ → Z) → E2 → E2 →L[ℝ] E2 →L[ℝ] ℝ := fun n ω θ =>
    msKernelHess biweightDeriv (bw n) θ fun i : Fin n => ω i with hHt
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  have hΘc : Convex ℝ Θ := convex_closedBall θ0 2⁻¹
  have hball : ball θ0 2⁻¹ ⊆ Θ := ball_subset_closedBall
  have hnull : ∀ θ : E2, msVecExample {z | msIndex θ z = 0} = 0 :=
    measure_msIndex_eq_zero hasMsCondDensity_msVecExample msVecDensity_le_one
  have hX : ∀ i, Measurable fun ω : ℕ → Z => ω i := fun i => measurable_pi_apply i
  have hlawn : ∀ n, μ.map (fun (ω : ℕ → Z) (i : Fin n) => ω i) =
      Measure.pi fun _ => msVecExample :=
    fun n => Measure.map_infinitePi_fin_eq_pi msVecExample n
  obtain ⟨d, hdΘ, hdapprox⟩ := exists_msTilt_candidates θ0 hΘc hη hball
  have hdist : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ‖θ - θ'‖ ≤ 1 := fun θ hθ θ' hθ' => by
    rw [← dist_eq_norm]
    have := dist_triangle_right θ θ' θ0
    rw [mem_closedBall] at hθ hθ'
    linarith
  -- the tilted sample criterion and a measurable near maximizer
  have hsel1 : ∀ n : ℕ, ∃ g : (ℕ → Z) → E2, Measurable g ∧ (∀ ω, g ω ∈ Θ) ∧
      ∀ ω, ∀ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 θ (ω i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 (g ω) (ω i) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d k)
      (f := fun (ω : ℕ → Z) θ => (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 θ (ω i))
      (fun k => measurable_const) (fun k _ => hdΘ k) (fun k => ?_) (fun ω θ hθ τ hτ => ?_)
      (fun ω => ⟨1, ?_⟩) (ermBootTol_pos n)
    · exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
        (measurable_msTiltCrit θ0 (d k)).comp (measurable_pi_apply (i : ℕ)))
    · obtain ⟨u, -, hu⟩ := hdapprox θ hθ
      obtain ⟨j, hj⟩ := (eventually_all.2 fun i : Fin n => hu (ω i)).exists
      refine ⟨u j, ?_⟩
      simp only [hj]
      linarith
    · rintro _ ⟨k, rfl⟩
      exact (le_abs_self _).trans (abs_inv_mul_sum_le_one
        (fun z => abs_msTiltCrit_le_one θ0 (d k) z) fun i : Fin n => ω i)
  choose θhat hθhatm hθhatΘ hθhatmax using hsel1
  -- the tilted reshaped bootstrap criterion with `H̃ₙ^MS` and a measurable near maximizer
  have hboot : ∀ n (j : Fin n), Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => p.1 (p.2 j) :=
    fun n j => measurable_from_prod_countable_left fun w => by
      exact measurable_pi_apply ((w j : Fin n) : ℕ)
  have hKdm : Measurable biweightDeriv := continuous_biweightDeriv.measurable
  have hqm : ∀ n k, Measurable fun p : (ℕ → Z) × (Fin n → Fin n) =>
      quadDrift (θhat n p.1) (Ht n p.1 (θhat n p.1)) (d k) := by
    intro n k
    have hθm : Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => θhat n p.1 :=
      (hθhatm n).comp measurable_fst
    have hWm : ∀ i : Fin n, Measurable fun p : (ℕ → Z) × (Fin n → Fin n) =>
        msKernelWeight biweightDeriv (bw n) (θhat n p.1) (p.1 i) :=
      fun i => by
        have him : Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => (θhat n p.1, p.1 i) :=
          hθm.prodMk ((measurable_pi_apply (i : ℕ)).comp measurable_fst)
        have h := (measurable_msKernelWeight_uncurry hKdm (bw n)).comp him
        exact h
    have hIm : ∀ i : Fin n, Measurable fun p : (ℕ → Z) × (Fin n → Fin n) =>
        ⟪(p.1 i).2.2, d k - θhat n p.1⟫ := fun i => by
      have h1 : Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => (p.1 i).2.2 :=
        (measurable_snd.comp measurable_snd).comp
          ((measurable_pi_apply (i : ℕ)).comp measurable_fst)
      have h2 : Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => d k - θhat n p.1 :=
        measurable_const.sub hθm
      exact h1.inner h2
    simp only [quadDrift, hHt, msKernelHess_apply]
    exact measurable_const.mul (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
      (hWm i).mul ((hIm i).mul (hIm i)))).neg
  have hsel2 : ∀ n : ℕ, ∃ g : (ℕ → Z) × (Fin n → Fin n) → E2, Measurable g ∧ (∀ p, g p ∈ Θ) ∧
      ∀ p, ∀ θ ∈ Θ,
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (Ht n p.1 (θhat n p.1)) θ ≤
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (Ht n p.1 (θhat n p.1)) (g p) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d k)
      (f := fun (p : (ℕ → Z) × (Fin n → Fin n)) θ =>
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (Ht n p.1 (θhat n p.1)) θ)
      (fun k => measurable_const) (fun k _ => hdΘ k) (fun k => ?_) (fun p θ hθ τ hτ => ?_)
      (fun p => ⟨2 + ‖Ht n p.1 (θhat n p.1)‖ / 2, ?_⟩) (ermBootTol_pos n)
    · simp only [reshape, sampleMean]
      exact ((measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun j _ =>
        (measurable_msTiltCrit θ0 (d k)).comp (hboot n j))).sub
        (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
          (measurable_msTiltCrit θ0 (d k)).comp ((measurable_pi_apply (i : ℕ)).comp
            measurable_fst)))).add (hqm n k)
    · obtain ⟨u, hut, hu⟩ := hdapprox θ hθ
      have hev : ∀ᶠ j in atTop, (∀ i : Fin n, msTiltCrit θ0 (d (u j)) (p.1 (p.2 i)) =
          msTiltCrit θ0 θ (p.1 (p.2 i))) ∧ ∀ i : Fin n, msTiltCrit θ0 (d (u j)) (p.1 i) =
          msTiltCrit θ0 θ (p.1 i) :=
        (eventually_all.2 fun i => hu _).and (eventually_all.2 fun i => hu _)
      have hcq : Continuous fun θ' : E2 => quadDrift (θhat n p.1) (Ht n p.1 (θhat n p.1)) θ' := by
        simp only [quadDrift]; fun_prop
      have hql := (hcq.tendsto θ).comp hut
      have hlt := hql.eventually (lt_mem_nhds (show
        quadDrift (θhat n p.1) (Ht n p.1 (θhat n p.1)) θ - τ <
          quadDrift (θhat n p.1) (Ht n p.1 (θhat n p.1)) θ by linarith))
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
        (Ht n p.1 (θhat n p.1)) (hdist _ (hdΘ k) _ (hθhatΘ n p.1)))
      linarith
  choose g hgm hgΘ hgmax using hsel2
  set θt : ∀ n, (ℕ → Z) → (Fin n → Fin n) → E2 := fun n ω w => g n (ω, w) with hθtdef
  -- near maximization of the tilted criteria, then of the paper's criteria
  have hnearT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 (θhat n ω) (ω i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 θ (ω i)})
      atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le hε] with n hn
    symm
    refine measure_mono_null (fun ω ⟨θ, hθ, hlt⟩ => ?_) measure_empty
    have := hθhatmax n ω θ hθ
    linarith
  have hnearbT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (Ht n p.1 (θhat n p.1)) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (Ht n p.1 (θhat n p.1)) θ}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le hε] with n hn
    symm
    refine measure_mono_null (fun p ⟨θ, hθ, hlt⟩ => ?_) measure_empty
    have := hgmax n p θ hθ
    simp only [hθtdef] at hlt
    linarith
  have hnear := tendsto_near_msCritVec_of_msTilt_iid (μ := μ) (P := msVecExample) hnull θ0
    (Θ := Θ) (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat) hnearT
  have hnearb := tendsto_near_reshape_msCritVec_of_msTilt (μ := μ) (P := msVecExample) hnull θ0
    (Θ := Θ) (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat)
    (Ht := fun n ω => Ht n ω (θhat n ω)) (θt := θt) hnearbT
  exact ⟨θhat, θt, hθhatm, fun n => hgm n, hθhatΘ,
    fun n ω w => hgΘ n (ω, w), hnear, hnearb⟩

/-- A fully discharged feasible reshaped bootstrap at the source
bandwidth power (n+1)^(-1/7), for Cattaneo, Jansson and Nagasawa (2020),
Theorem 1, display (10), p. 2210 and Section 4.1, p. 2212. Both criteria
use the SAME actual empirical biweight Hessian at the constructed
measurable sample near maximizer; bootstrap near maximizers are NEW and
jointly measurable. Curvature consistency, the actual Efron law, the
explicit nonzero Gaussian covariance and measurable unique argmax are
retained. This local IndexRegular model has zero leading bias and is not
all of global Condition MS. Neither generic n*h^3 nor AMSE optimality is
claimed. No hypotheses. -/
theorem condWeakConvOuterProb_msVecExample_bootstrap_argmax_biweightSeventh :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → E2 → ℝ) (sl : Ω' → E2)
      (θhat : ℕ → (ℕ → Bool × ℝ × E2) → E2)
      (θt : ∀ n, (ℕ → Bool × ℝ × E2) → (Fin n → Fin n) → E2),
      IsProbabilityMeasure P' ∧ (∀ s, Measurable fun ω => G0 ω s) ∧
      (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s)
        (fun s t => ∑ j : Fin 2, twoSidedBrownianCov 2⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫)
        P' ∧ Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
        G0 ω s - ‖s‖ ^ 2 / 2 < G0 ω (sl ω) - ‖sl ω‖ ^ 2 / 2) ∧
      (∀ n, Measurable (θhat n)) ∧ (∀ n, Measurable (Function.uncurry (θt n))) ∧
      (∀ n ω, θhat n ω ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ n ω w, θt n ω w ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => msVecExample)
        {ω | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (θhat n ω) (ω i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (ω i)})
        atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
        ((Measure.infinitePi fun _ : ℕ => msVecExample).prod (efronMeasure n))
        {p | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
            (msKernelHess biweightDeriv (biweightSeventhBandwidth n) (θhat n p.1)
              fun i : Fin n => p.1 i) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
            (msKernelHess biweightDeriv (biweightSeventhBandwidth n) (θhat n p.1)
              fun i : Fin n => p.1 i) θ}) atTop (𝓝 0)) ∧
      TendstoOuterProb (canonLaw msVecExample)
        (fun n ω => msKernelHess biweightDeriv (biweightSeventhBandwidth n)
          (θhat n ω) (fun i : Fin n => ω i)) atTop
        (fun _ => -indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2)
          (fun _ _ => 2) msVecTheta0) ∧
      CondWeakConvOuterProb (Measure.infinitePi fun _ : ℕ => msVecExample)
        (fun n ω => (efronMeasure n).map fun w =>
          (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω w - θhat n ω)) atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, sl, hP', hG0m, hG0c, hG0, hslm, hsl⟩ := exists_msVecLimit
  set θ0 := msVecTheta0
  set Θ : Set E2 := closedBall θ0 2⁻¹
  set Z := Bool × ℝ × E2
  set μ : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ => msVecExample
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  have hΘc : Convex ℝ Θ := convex_closedBall θ0 2⁻¹
  have hball : ball θ0 2⁻¹ ⊆ Θ := ball_subset_closedBall
  have hX : ∀ i, Measurable fun ω : ℕ → Z => ω i := fun i => measurable_pi_apply i
  have hlawn : ∀ n, μ.map (fun (ω : ℕ → Z) (i : Fin n) => ω i) =
      Measure.pi fun _ => msVecExample :=
    fun n => Measure.map_infinitePi_fin_eq_pi msVecExample n
  obtain ⟨hat, boot, hθhatm, hθtm, hθhatΘ, hθtΘ, hnear, hnearb⟩ :=
    exists_biweightSelections biweightSeventhBandwidth
  have hreg := indexRegular_msVecExample
  have hhess : ∀ v : E2, indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2)
      (fun _ _ => 2) θ0 v v = -‖v‖ ^ 2 := indexHess_msVecExample
  have hpd : ∀ v : E2, v ≠ 0 →
      indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) (fun _ _ => 2) θ0 v v < 0 := by
    intro v hv
    rw [hhess, neg_lt_zero]
    exact pow_pos (norm_pos_iff.2 hv) 2
  have huniq : ∀ θ ∈ Θ, θ ≠ θ0 →
      ∫ z, msCritVec θ z ∂msVecExample < ∫ z, msCritVec θ0 z ∂msVecExample := by
    intro θ hθ hne
    rw [integral_msCritVec_msVecExample hθ,
      integral_msCritVec_msVecExample (mem_closedBall_self hη.le), sub_self, norm_zero]
    have : 0 < ‖θ - θ0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  have hfc : ∀ᵐ z ∂msVecExample, ContinuousAt (msVecDensity z.2.2) (-⟪z.2.2, θ0⟫) := by
    have hS : MeasurableSet {z : Bool × ℝ × E2 | z.2.2 ∉ ({msVecBasis 0, msVecBasis 1} :
        Set E2)} :=
      ((measurableSet_insert.2 (measurableSet_singleton _)).compl).preimage
        (measurable_snd.comp measurable_snd)
    have hnull' : msVecExample {z : Bool × ℝ × E2 | z.2.2 ∉ ({msVecBasis 0, msVecBasis 1} :
        Set E2)} = 0 := by
      rw [msVecExample, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.map_apply (measurable_msVecEmbed _) hS,
        Measure.map_apply (measurable_msVecEmbed _) hS]
      have e : ∀ j : Fin 2, msVecEmbed (msVecBasis j) ⁻¹' {z : Bool × ℝ × E2 |
          z.2.2 ∉ ({msVecBasis 0, msVecBasis 1} : Set E2)} = ∅ := fun j => by
        ext w; fin_cases j <;> simp [msVecEmbed]
      rw [e, e]; simp
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hnull'
    simp only [mem_ofPred_eq] at hz ⊢
    intro hmem
    apply hz
    have hval : -⟪z.2.2, θ0⟫ = 2⁻¹ := by
      rcases hmem with h | h <;> rw [h, inner_basis_msVecTheta0] <;> norm_num
    rw [hval]
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 (2⁻¹ : ℝ) := isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hIoo] with t ht
    simp [msVecDensity, indicator_of_mem (Ioo_subset_Icc_self ht)]
  have hcov : msCov msVecExample msVecDensity θ0 = fun s t =>
      ∑ j : Fin 2, twoSidedBrownianCov 2⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ :=
    funext fun s => funext fun t => msCov_msVecExample s t
  have hsl' : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) (fun _ _ => 2) θ0
        s s / 2 < G0 ω (sl ω) + indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2)
          (fun _ _ => 2) θ0 (sl ω) (sl ω) / 2 := by
    filter_upwards [hsl] with ω h s hs
    rw [hhess, hhess]
    have := h s hs
    linarith
  let Q : Measure E2 := msVecExample.map fun z : Z => z.2.2
  have hx2m : Measurable (fun z : Z => z.2.2) := measurable_snd.comp measurable_snd
  have hMfun : (fun θ => ∫ z, msCritVec θ z ∂msVecExample) =
      fun θ => ∫ v, indexTail msVecSignedDensity v ⟪v, θ⟫ ∂Q := by
    funext θ
    rw [msCritVec_eq_indexCrit]
    exact integral_indexCrit_eq hasSignedIndexDensity_msVecExample hx2m hreg.measurable θ
  have hDM : ∀ θ ∈ ball θ0 2⁻¹,
      HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂msVecExample)
        (indexGrad Q msVecSignedDensity θ) θ := by
    intro θ hθ
    rw [hMfun]
    exact hasFDerivAt_integral_indexTail hreg hθ
  have hD2M : ∀ θ ∈ ball θ0 2⁻¹,
      HasFDerivAt (indexGrad Q msVecSignedDensity) (indexHess Q (fun _ _ => 2) θ) θ :=
    fun θ hθ => hasFDerivAt_indexGrad hreg hθ
  have hD2c : ContinuousAt (indexHess Q (fun _ _ => 2)) θ0 :=
    continuousAt_indexHess hreg hη (Eventually.of_forall fun _ => continuousAt_const)
  have hθcons := (tendstoOuterProb_and_boundedOuterProb_msVec msVecExample
    hasMsCondDensity_msVecExample msVecDensity_nonneg msVecDensity_le_one
    integrable_norm_x2_msVecExample (isCompact_closedBall θ0 2⁻¹) hΘc hη hball
    hDM hD2M hD2c hpd huniq hX hlawn hθhatΘ hnear).1
  have hH := tendstoOuterProb_msKernelHess_msVecExample_biweightSeventh hθcons
  have hBoot : CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun w =>
        (n : ℝ) ^ (1 / 3 : ℝ) • (boot n ω w - hat n ω)) atTop (P'.map sl) := by
    exact condWeakConvOuterProb_msVecBootstrap_argmax msVecExample
      hasMsCondDensity_msVecExample measurable_msVecDensity msVecDensity_nonneg
      msVecDensity_le_one integrable_norm_x2_msVecExample (isCompact_closedBall θ0 2⁻¹)
      hΘc hη hball hfc hDM hD2M hD2c hpd huniq hG0m hG0c (hcov ▸ hG0) hslm hsl'
      hX hlawn hθhatm hθhatΘ hnear hH hθtm hθtΘ hnearb
  exact ⟨Ω', inferInstance, P', G0, sl, hat, boot, hP', hG0m, hG0c, hG0, hslm, hsl,
    hθhatm, hθtm, hθhatΘ, hθtΘ, hnear, hnearb, hH, hBoot⟩

end EmpiricalProcess.CubeRoot
