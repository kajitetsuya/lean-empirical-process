/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootCauchySampling
import EmpiricalProcess.Literature.CubeRootKernelFeasibleSelections

/-!
# Actual Cauchy feasible quarter-bandwidth bootstrap

Cattaneo, Jansson and Nagasawa (2020), Theorem1 display10, main p.2210,
Section4.1 p.2212 and supplement MS/K/Lemma MS, pp.14–18. The empirical
curvature is evaluated at the NEW actual finite-prefix sample estimator and
held FIXED over all resamples. Its proper source nh³ consistency is derived
from primitive boundary products and the proved sample rate. NEW joint
bootstrap selectors optimize the SAME reshape under actual Efron laws.
This is the actual global Cauchy model, not full generic MS/CMS,
Honoré–Kyriazidou, AMSE or optimality. No true-point or fixed-H estimator
substitutes for the empirical matrix; generic nearby C2 remains separate.
-/

namespace EmpiricalProcess.CubeRoot.CauchySampling

open MeasureTheory ProbabilityTheory Set Filter Topology Real Metric MSPrimitive
open scoped ENNReal NNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ZMS" => Bool × ℝ × E2
local notation "Bilin" => E2 →L[ℝ] E2 →L[ℝ] ℝ

/-- The EXACT empirical quarter-bandwidth curvature, with the source minus
and h^-2 scaling. The original finite-row estimator is held fixed across
resamples. CJN (2020), Section4.1 p.2212. -/
noncomputable def cauchyFiniteKernelHessian
    (hat : ∀ n, (Fin n → ZMS) → E2) (n : ℕ) (x : Fin n → ZMS) : Bilin :=
  msKernelHess biweightDeriv (biweightQuarterBandwidth n) (hat n x) x

/-- The canonical-sample process is EXACTLY the finite-row empirical form
applied to the observed prefix. No future data enter this definition. -/
noncomputable def cauchyKernelHessian
    (hat : ∀ n, (Fin n → ZMS) → E2) (n : ℕ) (ω : ℕ → ZMS) : Bilin :=
  cauchyFiniteKernelHessian hat n (fun i ↦ ω i)

/-- Actual finite-prefix IID laws for every n, including n=0. -/
theorem cauchy_prefix_law (n : ℕ) :
    (canonLaw cauchyMsLaw).map (fun (ω : ℕ → ZMS) (i : Fin n) ↦ ω i) =
      Measure.pi (fun _ : Fin n ↦ cauchyMsLaw) :=
  Measure.map_infinitePi_fin_eq_pi cauchyMsLaw n

/-- The empty observed row and empty Efron resampling are proper Dirac laws,
not a division-by-zero assumption. Both objects have a unique empty value. -/
theorem cauchy_empty_product_laws :
    (Measure.pi fun _ : Fin 0 ↦ cauchyMsLaw) =
      Measure.dirac (fun i : Fin 0 ↦ Fin.elim0 i) ∧
    efronMeasure 0 = Measure.dirac (fun i : Fin 0 ↦ Fin.elim0 i) := by
  exact ⟨Measure.pi_of_empty _ _, Measure.pi_of_empty _ _⟩

/-- The actual empty empirical matrix is zero for ANY selected empty row. -/
theorem cauchyKernelHessian_zero (hat : ∀ n, (Fin n → ZMS) → E2) (ω : ℕ → ZMS) :
    cauchyKernelHessian hat 0 ω = 0 := by
  simp [cauchyKernelHessian, cauchyFiniteKernelHessian, msKernelHess]

/-- The empirical matrix is a measurable function of JUST the observed
finite data row at the GIVEN measurable sample estimator. -/
theorem measurable_cauchyFiniteKernelHessian (hat : ∀ n, (Fin n → ZMS) → E2)
    (hm : ∀ n, Measurable (hat n)) (n : ℕ) :
    Measurable (cauchyFiniteKernelHessian hat n) := by
  exact measurable_msKernelHess_comp (hm n) (fun i ↦ measurable_pi_apply i)
    continuous_biweightDeriv.measurable (biweightQuarterBandwidth n)

/-- Measurability of the SAME empirical matrix on the canonical sample,
including n=0. No finite-n positive-definiteness is used. -/
theorem measurable_cauchyKernelHessian (hat : ∀ n, (Fin n → ZMS) → E2)
    (hm : ∀ n, Measurable (hat n)) (n : ℕ) : Measurable (cauchyKernelHessian hat n) := by
  have hp : Measurable (fun (ω : ℕ → ZMS) (i : Fin n) ↦ ω i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
  exact (measurable_cauchyFiniteKernelHessian hat hm n).comp hp

/-- Source nh³ consistency for THIS actual empirical matrix. The rate input
of the generic source owner is derived here from the SAME selected estimator.
SAME canonical primitive f/d determine the target +I/pi²; no desired
curvature consistency, index/error moment or finite-n SPD is assumed.
CJN (2020), Lemma MS(i), supplement pp.16–18. -/
theorem tendsto_cauchyKernelHessian (hat : ∀ n, (Fin n → ZMS) → E2)
    (hΘ : ∀ (n : ℕ) x, hat n x ∈ closedBall (0 : E2) 1)
    (hmax : ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hat n x) (x i) + ermBootTol n) :
    TendstoOuterProb (canonLaw cauchyMsLaw) (cauchyKernelHessian hat) atTop
      (fun _ ↦ (Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin)) := by
  obtain ⟨f, d, hmm, hfm, hdm, hL, _, _, _, hd, hκ, hfB, _, hκB,
    hm0, hderiv, hfc, hinc, hM6, _, hTarget, _⟩ :=
    exists_cauchy_positive_boundary_operator
  have hr := (cauchySample_consistency_and_rate hat hΘ hmax).2
  have hr' : MEstimators.BoundedOuterProb (fun _ : ℕ ↦ canonLaw cauchyMsLaw)
      (fun n ω ↦ positiveCubeRootRate n * ‖hat n (fun i ↦ ω i) - (0 : E2)‖) := by
    intro e he
    obtain ⟨K, hK⟩ := hr e he
    refine ⟨K, ?_⟩
    filter_upwards [hK, eventually_ge_atTop (1 : ℕ)] with n hn hp
    simpa only [positiveCubeRootRate_eq hp, sub_zero] using hn
  obtain ⟨hGm, hG2, hsec⟩ := biweight_extended_secant
  have hH := tendstoOuterProb_msKernelHess_of_source_rate hd (by positivity)
    (fun v t ↦ (hfB v t).2) hM6 hκ hmm hfm hdm hκB hL hm0 hderiv hfc hinc
    continuous_biweightDeriv.measurable integrable_biweightDeriv integrable_mul_biweightDeriv
    integrable_biweightDeriv_sq integral_mul_biweightDeriv hsec hGm hG2 msVecBasis
    biweightQuarterBandwidth_pos tendsto_biweightQuarterBandwidth positiveCubeRootRate_pos
    (tendsto_positiveCubeRootRate_mul_of_nh3 biweightQuarterBandwidth_pos
      tendsto_nat_mul_biweightQuarterBandwidth_pow_three)
    tendsto_nat_mul_biweightQuarterBandwidth_pow_three (fun i ↦ measurable_pi_apply i)
    (cauchy_prefix_law) hr'
  have hQ : cauchyMsLaw.map (fun z : ZMS ↦ z.2.2) = cauchyFeatureLaw :=
    observedLaw_feature_map _ _ _ _
  simp only [cauchyMsLaw] at hQ
  rw [hQ] at hH
  change TendstoOuterProb (canonLaw cauchyMsLaw)
    (fun n ω ↦ msKernelHess biweightDeriv (biweightQuarterBandwidth n)
      (hat n (fun i ↦ ω i)) (fun i : Fin n ↦ ω i)) atTop
        (fun _ ↦ (Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin))
  simpa only [inner_zero_right, neg_zero, hTarget] using hH

private theorem continuous_cauchyQuadDrift_left (θ : E2) :
    Continuous (fun p : E2 × Bilin ↦ quadDrift p.1 p.2 θ) := by
  unfold quadDrift
  fun_prop

private theorem abs_cauchy_quadDrift_le (θh θ : E2) (H : Bilin)
    (h2 : ‖θ - θh‖ ≤ 2) : |quadDrift θh H θ| ≤ 2 * ‖H‖ := by
  unfold quadDrift
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hop := H.le_opNorm₂ (θ - θh) (θ - θh)
  rw [Real.norm_eq_abs] at hop
  have hs : ‖θ - θh‖ * ‖θ - θh‖ ≤ 4 := by
    have := mul_self_le_mul_self (norm_nonneg _) h2
    norm_num at this ⊢
    exact this
  have hm := mul_le_mul_of_nonneg_left hs (norm_nonneg H)
  rw [← mul_assoc] at hm
  linarith

/-- NEW finite-row jointly measurable bootstrap near maximizers for the GIVEN sample
estimator and SAME finite-row measurable empirical form in the actual Cauchy
model. The ORIGINAL reshape near-maximization is derived from tilted
candidates and actual Efron maxcount/null-tie transfer. No consistency or
desired near-maximizer conclusion is supplied. CJN (2020), display10. -/
theorem exists_cauchy_reshaped_bootstrap_nearMax
    (θhat : ∀ n, (Fin n → ZMS) → E2) (hθhatm : ∀ n, Measurable (θhat n))
    (hθhatΘ : ∀ n ω, θhat n ω ∈ closedBall (0 : E2) 1)
    (H : ∀ n, (Fin n → ZMS) → Bilin) (hHm : ∀ n, Measurable (H n)) :
    ∃ θt : ∀ n, (Fin n → ZMS) → (Fin n → Fin n) → E2,
      (∀ n, Measurable (Function.uncurry (θt n))) ∧
      (∀ n ω w, θt n ω w ∈ closedBall (0 : E2) 1) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
        ((canonLaw cauchyMsLaw).prod (efronMeasure n)) {p | ∃ θ ∈ closedBall (0 : E2) 1,
          reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
            (sampleMean (fun z θ ↦ msCritVec θ z) (fun i : Fin n ↦ p.1 i)) (θhat n (fun i ↦ p.1 i))
            (H n (fun i ↦ p.1 i)) (θt n (fun i ↦ p.1 i) p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
            (sampleMean (fun z θ ↦ msCritVec θ z) (fun i : Fin n ↦ p.1 i)) (θhat n (fun i ↦ p.1 i))
            (H n (fun i ↦ p.1 i)) θ}) atTop (𝓝 0)) := by
  let θ0 := (0 : E2)
  let Θ : Set E2 := closedBall θ0 1
  let Z := ZMS
  let μ : Measure (ℕ → Z) := canonLaw cauchyMsLaw
  have hη : (0 : ℝ) < 1 := by norm_num
  have hΘc : Convex ℝ Θ := convex_closedBall θ0 1
  have hball : ball θ0 1 ⊆ Θ := ball_subset_closedBall
  have hnull : ∀ θ : E2, cauchyMsLaw {z | msIndex θ z = 0} = 0 :=
    by
      obtain ⟨f, d, _, _, _, _, _, _, _, hd, _, hfB, _⟩ :=
        exists_cauchy_positive_boundary_operator
      exact measure_msIndex_eq_zero hd (fun v t ↦ (le_abs_self _).trans (hfB v t).2)
  have hX : ∀ i, Measurable fun ω : ℕ → Z ↦ ω i := fun i ↦ measurable_pi_apply i
  have hlawn : ∀ n, μ.map (fun (ω : ℕ → Z) (i : Fin n) ↦ ω i) =
      Measure.pi fun _ ↦ cauchyMsLaw :=
    fun n ↦ Measure.map_infinitePi_fin_eq_pi cauchyMsLaw n
  obtain ⟨d, hdΘ, hdapprox⟩ := exists_msTilt_candidates θ0 hΘc hη hball
  have hdist : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ‖θ - θ'‖ ≤ 2 := fun θ hθ θ' hθ' ↦ by
    rw [← dist_eq_norm]
    have := dist_triangle_right θ θ' θ0
    rw [mem_closedBall] at hθ hθ'
    linarith
  have hboot : ∀ n (j : Fin n), Measurable fun p : (Fin n → Z) × (Fin n → Fin n) ↦
      p.1 (p.2 j) := fun n j ↦ measurable_from_prod_countable_left fun w ↦
        measurable_pi_apply (w j)
  have hqm : ∀ n k, Measurable fun p : (Fin n → Z) × (Fin n → Fin n) ↦
      quadDrift (θhat n p.1) (H n p.1) (d k) := fun n k ↦
    (continuous_cauchyQuadDrift_left (d k)).measurable.comp
      ((hθhatm n |>.comp measurable_fst).prodMk (hHm n |>.comp measurable_fst))
  have hsel2 : ∀ n : ℕ, ∃ g : (Fin n → Z) × (Fin n → Fin n) → E2, Measurable g ∧ (∀ p, g p ∈ Θ) ∧
      ∀ p, ∀ θ ∈ Θ,
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (H n p.1) θ ≤
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (H n p.1) (g p) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d k)
      (f := fun (p : (Fin n → Z) × (Fin n → Fin n)) θ =>
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (H n p.1) θ)
      (fun k => measurable_const) (fun k _ => hdΘ k) (fun k => ?_) (fun p θ hθ τ hτ => ?_)
      (fun p => ⟨2 + 2 * ‖H n p.1‖, ?_⟩) (ermBootTol_pos n)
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
      have h4 := (le_abs_self _).trans (abs_cauchy_quadDrift_le (θhat n p.1) (d k)
        (H n p.1) (hdist _ (hdΘ k) _ (hθhatΘ n p.1)))
      linarith
  choose g hgm hgΘ hgmax using hsel2
  set θt : ∀ n, (Fin n → Z) → (Fin n → Fin n) → E2 := fun n ω w => g n (ω, w) with hθtdef
  -- near maximization of the tilted criteria, then of the paper's criteria
  have hnearbT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i))
          (θhat n (fun i ↦ p.1 i))
          (H n (fun i ↦ p.1 i)) (θt n (fun i ↦ p.1 i) p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i))
          (θhat n (fun i ↦ p.1 i))
          (H n (fun i ↦ p.1 i)) θ}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le hε] with n hn
    symm
    refine measure_mono_null (fun p ⟨θ, hθ, hlt⟩ => ?_) measure_empty
    have := hgmax n ((fun i ↦ p.1 i), p.2) θ hθ
    simp only [hθtdef] at hlt
    linarith
  have hnearb := tendsto_near_reshape_msCritVec_of_msTilt (μ := μ) (P := cauchyMsLaw)
    hnull θ0 (Θ := Θ) hX hlawn (θhat := fun n ω ↦ θhat n (fun i ↦ ω i))
    (Ht := fun n ω ↦ H n (fun i ↦ ω i)) (θt := fun n ω w ↦ θt n (fun i ↦ ω i) w) hnearbT
  exact ⟨θt, fun n ↦ hgm n, fun n ω w ↦ hgΘ n (ω, w), hnearb⟩

/-- Hypothesis-free actual feasible display10 at h_n=(n+1)^(-1/4).
The SAME NEW actual finite-prefix sample estimator, empirical H_n, selected
canonical density, full spatial GP and limit law are used throughout. The
NEW jointly measurable bootstrap near maximizer optimizes the ORIGINAL
reshape with H_n held fixed over resamples. Sampling rate, operator
consistency and all source/model inputs are derived, with no oracle or old
local-law selector. CJN (2020), Theorem1 displays9/10 and Lemma MS(i).
This model result does not assert full generic MS/CMS/HK/AMSE closure. -/
theorem exists_cauchy_feasible_bootstrap :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (slold : Ω → E2) (G : Ω → E2 → ℝ)
      (hat : ∀ n, (Fin n → ZMS) → E2)
      (boot : ∀ n, (Fin n → ZMS) → (Fin n → Fin n) → E2),
      IsProbabilityMeasure P ∧ (∀ s, Measurable (fun ω ↦ G ω s)) ∧
      (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω ↦ G ω s) cauchyGaussianCov P ∧
      Measurable (fun ω ↦ Real.pi • slold ω) ∧
      (∀ᵐ ω ∂P, ∀ s, s ≠ Real.pi • slold ω →
        G ω s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2) <
          G ω (Real.pi • slold ω) - ‖Real.pi • slold ω‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
      (∀ n, Measurable (hat n)) ∧
      (∀ (n : ℕ) x, hat n x ∈ closedBall (0 : E2) 1) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (canonLaw cauchyMsLaw)
        {ω | ∃ θ ∈ closedBall (0 : E2) 1,
          (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (hat n (fun i ↦ ω i)) (ω i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
              (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (ω i)}) atTop (𝓝 0)) ∧
      TendstoOuterProb (canonLaw cauchyMsLaw) (fun n ω ↦ hat n (fun i ↦ ω i))
        atTop (fun _ ↦ (0 : E2)) ∧
      MEstimators.BoundedOuterProb (fun _ : ℕ ↦ canonLaw cauchyMsLaw)
        (fun n ω ↦ (n : ℝ) ^ (1 / 3 : ℝ) * ‖hat n (fun i ↦ ω i)‖) ∧
      (0 < (canonLaw cauchyMsLaw)
        {ω | 1 / 2 < ⟪msVecBasis 0, hat 1 (fun i ↦ ω i)⟫} ∧
       0 < (canonLaw cauchyMsLaw)
        {ω | ⟪msVecBasis 0, hat 1 (fun i ↦ ω i)⟫ < -1 / 2}) ∧
      TendstoOuterProb (canonLaw cauchyMsLaw) (cauchyKernelHessian hat) atTop
        (fun _ ↦ (Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin)) ∧
      (∀ n, Measurable (Function.uncurry (boot n))) ∧
      (∀ n ω w, boot n ω w ∈ closedBall (0 : E2) 1) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
        ((canonLaw cauchyMsLaw).prod (efronMeasure n)) {p | ∃ θ ∈ closedBall (0 : E2) 1,
          reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
            (sampleMean (fun z θ ↦ msCritVec θ z) (fun i : Fin n ↦ p.1 i))
            (hat n (fun i ↦ p.1 i)) (cauchyKernelHessian hat n p.1) (boot n (fun i ↦ p.1 i) p.2) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
            (sampleMean (fun z θ ↦ msCritVec θ z) (fun i : Fin n ↦ p.1 i))
            (hat n (fun i ↦ p.1 i)) (cauchyKernelHessian hat n p.1) θ}) atTop (𝓝 0)) ∧
      WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hat n x) atTop
          (P.map (fun ω ↦ Real.pi • slold ω)) ∧
      CondWeakConvOuterProb (canonLaw cauchyMsLaw)
        (fun n ω ↦ (efronMeasure n).map fun w ↦
          (n : ℝ) ^ (1 / 3 : ℝ) • (boot n (fun i ↦ ω i) w - hat n (fun i ↦ ω i)))
        atTop (P.map (fun ω ↦ Real.pi • slold ω)) := by
  obtain ⟨Ω, _, P, slold, G, hat, hP, hGm, hGc, hGP, hslm, hsl, hm, hΘ, hmax,
    hnear, hcons, hrate, hN1, hw⟩ := exists_cauchy_sampling
  let : IsProbabilityMeasure P := hP
  have hmc : ∀ n, Measurable (fun ω : ℕ → ZMS ↦ hat n (fun i ↦ ω i)) := fun n ↦
    (hm n).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ))
  have hH := tendsto_cauchyKernelHessian hat hΘ hmax
  obtain ⟨boot, hbm, hbΘ, hnearB⟩ := exists_cauchy_reshaped_bootstrap_nearMax
    hat hm hΘ (cauchyFiniteKernelHessian hat) (measurable_cauchyFiniteKernelHessian hat hm)
  have hbmc : ∀ n, Measurable (fun p : (ℕ → ZMS) × (Fin n → Fin n) ↦
      boot n (fun i ↦ p.1 i) p.2) := by
    intro n
    have hpr : Measurable (fun p : (ℕ → ZMS) × (Fin n → Fin n) ↦
        fun i : Fin n ↦ p.1 i) := by
      apply measurable_pi_iff.mpr
      intro i
      exact (measurable_pi_apply (i : ℕ)).comp measurable_fst
    have hp : Measurable (fun p : (ℕ → ZMS) × (Fin n → Fin n) ↦
        ((fun i : Fin n ↦ p.1 i), p.2)) := hpr.prodMk measurable_snd
    exact (hbm n).comp hp
  refine ⟨Ω, inferInstance, P, slold, G, hat, boot, hP, hGm, hGc, hGP, hslm, hsl,
    hm, hΘ, hnear, hcons, hrate, hN1, hH, hbm, hbΘ, hnearB, hw, ?_⟩
  obtain ⟨f, d, _, hfm, _, _, _, hcanon, _, hd, _, hfB, _, _, _, _, hfc, _, hM6, _⟩ :=
    exists_cauchy_positive_boundary_operator
  have hx : Integrable (fun z : ZMS ↦ ‖z.2.2‖) cauchyMsLaw := by
    simpa only [pow_one, cauchyMsLaw] using
      integrable_feature_norm_pow_of_six hM6 (by decide : 1 ≤ 6)
  obtain ⟨DM, D2M, hDM, hD2M, hD2c, hD0, hUnique⟩ := exists_cauchyPopulationDerivatives
  have hpd (h : E2) (hne : h ≠ 0) : D2M 0 h h < 0 := by
    rw [hD0]
    change -((Real.pi ^ 2)⁻¹ * ⟪h, h⟫) < 0
    exact neg_lt_zero.mpr (mul_pos (by positivity) (real_inner_self_pos.mpr hne))
  have hcov : msCov cauchyMsLaw f 0 = cauchyGaussianCov :=
    funext fun s ↦ funext fun t ↦ msCov_cauchy hfm hcanon s t
  have hq (s : E2) : D2M 0 s s / 2 = -‖s‖ ^ 2 / (2 * Real.pi ^ 2) := by
    rw [hD0]
    change -((Real.pi ^ 2)⁻¹ * ⟪s, s⟫) / 2 = _
    rw [real_inner_self_eq_norm_sq]
    field_simp [Real.pi_ne_zero]
  have hsl' : ∀ᵐ ω ∂P, ∀ s, s ≠ Real.pi • slold ω →
      G ω s + D2M 0 s s / 2 < G ω (Real.pi • slold ω) +
        D2M 0 (Real.pi • slold ω) (Real.pi • slold ω) / 2 := by
    filter_upwards [hsl] with ω hω s hs
    simpa only [hq, sub_eq_add_neg, neg_div] using hω s hs
  have hfc' : ∀ᵐ z ∂cauchyMsLaw, ContinuousAt (f z.2.2) (-⟪z.2.2, (0 : E2)⟫) := by
    have hproj : Measurable (fun z : ZMS ↦ z.2.2) := measurable_snd.comp measurable_snd
    simpa only [cauchyMsLaw] using
      ae_of_ae_map hproj.aemeasurable hfc
  have hH' : TendstoOuterProb (canonLaw cauchyMsLaw) (cauchyKernelHessian hat) atTop
      (fun _ ↦ -D2M 0) := by simpa only [hD0, neg_neg] using hH
  rw [← hcov] at hGP
  exact condWeakConvOuterProb_msVecBootstrap_argmax cauchyMsLaw hd hfm
    (fun v t ↦ (hfB v t).1) (fun v t ↦ (le_abs_self _).trans (hfB v t).2) hx
    (isCompact_closedBall (0 : E2) 1) (convex_closedBall 0 1)
    (by norm_num : (0 : ℝ) < 1) ball_subset_closedBall hfc'
    (fun b _ ↦ hDM b) (fun b _ ↦ hD2M b) hD2c.continuousAt hpd
    (fun b _ hb ↦ hUnique b hb) hGm hGc hGP hslm hsl'
    (fun i ↦ measurable_pi_apply i) cauchy_prefix_law hmc (fun n ω ↦ hΘ n (fun i ↦ ω i))
    hnear hH' hbmc (fun n ω w ↦ hbΘ n (fun i ↦ ω i) w) hnearB

end EmpiricalProcess.CubeRoot.CauchySampling
