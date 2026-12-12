/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ClassificationSmoothSubgraphs

/-!
# Smooth classification with a gap in conditional label probabilities

The bounded-away-margin case of Theorem 3.4.23 and Example 3.4.25 of van der Vaart
and Wellner (2023), pp. 459–460. A positive lower bound for `|2η-1|` makes the
Bernstein radius proportional to square-root excess risk. A bracketing integral
of order `δ^r` then gives excess risk of order `n^(-1/(2-r))`. Smooth subgraphs
have `r=1-d/α`, giving exactly `n^(-α/(α+d))` in boundary dimension `d`.
The smooth-subgraph specialization assumes `d>0`. Input dimension one, with zero
boundary dimension, is `classification_rate_realThreshold_boundedAway`.
-/

namespace EmpiricalProcess.RateApplications

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open MEstimators SievedMEstimators SupportVectorMachines
open scoped ENNReal

variable {d : ℕ}

/-- Square-root excess-risk normalization for the bounded-away-margin case. -/
noncomputable def boundedAwayClassificationRate (r : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-1 / (2 * (2 - r)))

private theorem sqrt_mul_boundedAwayClassificationRate_sq {r : ℝ} (hr : r < 2)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n * boundedAwayClassificationRate r n ^ 2 =
      boundedAwayClassificationRate r n ^ r := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold boundedAwayClassificationRate
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
    ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
  congr 1
  field_simp [show 2 - r ≠ 0 by linarith]
  ring

private theorem excess_ge_of_ae_boundedAway {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Bool) [IsMarkovKernel κ]
    {c : ℝ} (hgap : ∀ᵐ x ∂μ, c ≤ |2 * condProb κ x - 1|) {θ : X → Bool}
    (hθ : Measurable θ) :
    c * μ.real {x | θ x ≠ bayesClassifier κ x} ≤
      ∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ) := by
  rw [integral_zeroOneLoss_sub_bayesClassifier μ κ hθ]
  calc c * μ.real {x | θ x ≠ bayesClassifier κ x}
      = ∫ x in {x | θ x ≠ bayesClassifier κ x}, c ∂μ := by
          rw [setIntegral_const]
          simp [smul_eq_mul, mul_comm]
    _ ≤ _ := integral_mono_ae (integrable_const c) (integrable_bayesMargin μ κ).integrableOn
      (ae_restrict_of_ae hgap)

/-- **Theorem 3.4.23 with a bounded-away margin** (p. 459). Under `|2η-1|≥c>0`
and `J_[](t)≤a t+b t^r`, `0<r≤1`, the square-root excess risk has rate
`n^[-1/(2(2-r))]`. The endpoint follows directly from the Bernstein maximal inequality. -/
theorem classification_rate_power_bracketing_boundedAway {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Bool) [IsMarkovKernel κ]
    {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z Pr)
    (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) (S : Set (X → Bool))
    (hSm : ∀ θ ∈ S, Measurable θ) (hθ0 : bayesClassifier κ ∈ S)
    (θh : ℕ → Ω → X → Bool) (hθh : ∀ n ω, θh n ω ∈ S)
    {c r a b : ℝ} (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hgap : ∀ᵐ x ∂μ, c ≤ |2 * condProb κ x - 1|)
    (hJ : ∀ t : ℝ, 0 ≤ t → l2BracketingIntegral μ t (classifierIndicator '' S) ≤
      ENNReal.ofReal (a * t + b * t ^ r))
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          boundedAwayClassificationRate r n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) /
          boundedAwayClassificationRate r n := by
  let P := μ ⊗ₘ κ
  have hfst : P.map Prod.fst = μ := Measure.fst_compProd μ κ
  let θ₀ := bayesClassifier κ
  let E : (X → Bool) → ℝ := fun θ =>
    ∫ z, zeroOneLoss θ z ∂P - ∫ z, zeroOneLoss θ₀ z ∂P
  have hE0 : ∀ θ ∈ S, 0 ≤ E θ := fun θ hθ =>
    sub_nonneg.2 (integral_zeroOneLoss_bayesClassifier_le μ κ (hSm θ hθ))
  let K : ℝ := Real.sqrt (2 / c) + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith [Real.sqrt_nonneg (2 / c)]
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let A := a * K
  let B := Real.sqrt 2 * b * K ^ r
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let δ := boundedAwayClassificationRate r
  have hδpos : ∀ n : ℕ, 1 ≤ n → 0 < δ n := fun n hn =>
    Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hδ1 : ∀ n : ℕ, 1 ≤ n → δ n ≤ 1 := fun n hn =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
  have hint : ∀ θ ∈ S, Integrable (fun z => -zeroOneLoss θ z) P := fun θ hθ =>
    (integrable_zeroOneLoss P (hSm θ hθ)).neg
  refine boundedOuterProb_sieve_rate_bracketing hZ hind hlaw
    (fun _ θ z => -zeroOneLoss θ z) (fun _ => S) (fun _ => θ₀) (fun _ => θ₀)
    (Eventually.of_forall fun _ => ⟨hint, hint θ₀ hθ0⟩) θh hθh
    (fun _ θ => Real.sqrt (E θ)) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ => -1) δ (fun _ t => A * max 0 t + B * (max 0 t) ^ r) (fun _ t => ?_)
    (β := 1) (K_B := K) (C₀ := A + B) (by norm_num) hK (add_nonneg hA hB)
    ?_ ?_ ?_ ?_ (Eventually.of_forall fun _ => hθ0)
    ((eventually_ge_atTop 1).mono hδpos) ?_ ?_ ?_ ?_
  · positivity
  · refine Eventually.of_forall fun n θ hθ => ⟨?_, ?_⟩
    · exact ((measurable_zeroOneLoss (hSm θ hθ)).neg).sub
        (measurable_zeroOneLoss (hSm θ₀ hθ0)).neg
    · have hBern := bernsteinFun_zeroOneLoss_le P (hSm θ hθ) (hSm θ₀ hθ0)
      rw [hfst] at hBern
      have hE := excess_ge_of_ae_boundedAway μ κ hgap (hSm θ hθ)
      have hEθ := hE0 θ hθ
      refine hBern.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : 2 * μ.real {x | θ x ≠ θ₀ x} ≤ (2 / c) * E θ := by
        have hd : μ.real {x | θ x ≠ θ₀ x} ≤ E θ / c :=
          (le_div_iff₀ hc).2 (by simpa [E, θ₀, P, mul_comm] using hE)
        calc 2 * μ.real {x | θ x ≠ θ₀ x} ≤ 2 * (E θ / c) := by linarith
          _ = (2 / c) * E θ := by ring
      calc Real.sqrt (2 * μ.real {x | θ x ≠ θ₀ x})
          ≤ Real.sqrt ((2 / c) * E θ) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (2 / c) * Real.sqrt (E θ) := Real.sqrt_mul (by positivity) _
        _ ≤ K * Real.sqrt (E θ) := by dsimp [K]; nlinarith [Real.sqrt_nonneg (E θ)]
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht
    have ht0 : 0 < t := (hδpos n hn).trans ht
    simp only [max_eq_right ht0.le]
    let T := {θ | θ ∈ S ∧ Real.sqrt (E θ) < t}
    have hsub : classifierIndicator '' T ⊆ classifierIndicator '' S :=
      image_mono fun _ h => h.1
    have hconv := bBracketingIntegral_lossDiff_le P (hSm θ₀ hθ0) T (K * t / Real.sqrt 2)
    have heq : Real.sqrt 2 * (K * t / Real.sqrt 2) = K * t := by field_simp
    rw [heq, hfst] at hconv
    have hclass := (bracketingIntegral_mono_set hsub).trans (hJ (K * t / Real.sqrt 2)
      (by positivity))
    have hs : 1 ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ K * t / Real.sqrt 2)
      (div_le_self (by positivity) hs) hr.le
    calc bBracketingIntegral P (K * t) _
        ≤ ENNReal.ofReal (Real.sqrt 2) * l2BracketingIntegral μ (K * t / Real.sqrt 2) _ := hconv
      _ ≤ ENNReal.ofReal (Real.sqrt 2) *
          ENNReal.ofReal (a * (K * t / Real.sqrt 2) + b * (K * t / Real.sqrt 2) ^ r) := by
            gcongr
            exact hclass
      _ = ENNReal.ofReal (Real.sqrt 2 *
          (a * (K * t / Real.sqrt 2) + b * (K * t / Real.sqrt 2) ^ r)) :=
            (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
      _ ≤ ENNReal.ofReal (A * t + B * t ^ r) := by
        apply ENNReal.ofReal_le_ofReal
        have hlin : Real.sqrt 2 * (a * (K * t / Real.sqrt 2)) = a * K * t := by field_simp
        have hmul := mul_le_mul_of_nonneg_left hp (mul_nonneg (Real.sqrt_nonneg (2 : ℝ)) hb)
        rw [Real.mul_rpow hK0.le ht0.le] at hmul
        dsimp [A, B]
        nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht
    simp only [max_eq_right (hδpos n hn).le,
      max_eq_right (mul_pos (by linarith : 0 < t) (hδpos n hn)).le]
    have hp : t ^ r ≤ t := by
      calc t ^ r ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht.le hr1
        _ = t := Real.rpow_one _
    rw [Real.mul_rpow (by linarith) (hδpos n hn).le, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left hp (mul_nonneg hB
      (Real.rpow_nonneg (hδpos n hn).le r))
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [max_eq_right (hδpos n hn).le]
    rw [mul_assoc (A + B), sqrt_mul_boundedAwayClassificationRate_sq (by linarith) hn]
    have hp : δ n ≤ δ n ^ r := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (hδpos n hn) (hδ1 n hn) hr1
    nlinarith [mul_le_mul_of_nonneg_left hp hA]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    linarith [hδpos n hn]
  · exact Eventually.of_forall fun n θ hθ _ => by
      rw [Real.sq_sqrt (hE0 θ hθ), integral_neg, integral_neg]
      dsimp [E]
      linarith
  · exact Eventually.of_forall fun n => by simp; positivity
  · refine hnear.of_abs_le_mul zero_le_one fun n ω => le_of_eq ?_
    rw [one_mul]
    congr 3
    simp only [Finset.sum_neg_distrib]
    ring

private theorem measurable_of_indicator {X : Type*} [MeasurableSpace X] {θ : X → Bool}
    (hm : Measurable (classifierIndicator θ)) : Measurable θ := by
  apply measurable_to_bool
  have he : θ ⁻¹' {true} = classifierIndicator θ ⁻¹' {(1 : ℝ)} := by
    ext x
    cases hx : θ x <;> simp [classifierIndicator, hx]
  rw [he]
  exact hm (measurableSet_singleton 1)

/-- **Example 3.4.25, bounded-away-margin endpoint** (p. 460), in boundary
dimension `d`. For `α>d` the excess-risk rate is `n^(-α/(α+d))`. The displayed
normalization is its square root. The lower bound for the margin holds almost surely. -/
theorem classification_rate_smooth_subgraphs_boundedAway {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    (μ : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure μ] {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hμ : μ ≤ c • ν.prod volume) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : Convex ℝ U) {z₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUR : ∀ x ∈ U, ∀ i, |x i - z₀ i| ≤ R) {m : ℕ} {α M L B : ℝ}
    (hd : 0 < d) (hα : (m : ℝ) < α) (hdα : (d : ℝ) < α)
    (hL : 0 ≤ L) (hB : 0 < B) (hMB : M ≤ B) (hLB : (d + 1) ^ m * L ≤ B)
    (κ : Kernel ((Fin d → ℝ) × ℝ) Bool) [IsMarkovKernel κ]
    {Z : ℕ → Ω → ((Fin d → ℝ) × ℝ) × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ)
    (S : Set (((Fin d → ℝ) × ℝ) → Bool))
    (hS : classifierIndicator '' S ⊆
      subgraphInd '' ((fun f => U.indicator f) '' holderBall U m α M L))
    (hθ0 : bayesClassifier κ ∈ S) (θh : ℕ → Ω → ((Fin d → ℝ) × ℝ) → Bool)
    (hθh : ∀ n ω, θh n ω ∈ S) {gap : ℝ} (hgap0 : 0 < gap)
    (hgap : ∀ᵐ x ∂μ, gap ≤ |2 * condProb κ x - 1|)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          boundedAwayClassificationRate (1 - (d : ℝ) / α) n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) /
          boundedAwayClassificationRate (1 - (d : ℝ) / α) n := by
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) hα
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_l2BracketingIntegral_subgraph_holderBall_le_all
    hc hμ hU hUc hR hUR hd hα hdα hL hB hMB hLB
  have hSm : ∀ θ ∈ S, Measurable θ := by
    intro θ hθ
    obtain ⟨_, ⟨f, hf, rfl⟩, heq⟩ := hS ⟨θ, hθ, rfl⟩
    apply measurable_of_indicator
    rw [← heq]
    exact measurable_subgraphInd (measurable_indicator_of_mem_holderBall hU hf)
  exact classification_rate_power_bracketing_boundedAway μ κ hZ hind hlaw S hSm hθ0 θh hθh
    hgap0 (sub_pos.2 ((div_lt_one hα0).2 hdα))
    (by
      have : 0 < (d : ℝ) / α := by positivity
      linarith) ha.le hb.le hgap
    (fun t ht => (bracketingIntegral_mono_set hS).trans (hJ t ht)) hnear

private theorem endpoint_model_bayes :
    bayesClassifier smoothBoundaryLabelKernel = smoothBoundaryClassifier 1 := by
  funext z
  change decide (1 / 2 < condProb coinLabelKernel (smoothBoundaryClassifier 1 z)) = _
  rw [condProb_coinLabelKernel]
  cases smoothBoundaryClassifier 1 z <;> norm_num

private theorem endpoint_model_gap :
    ∀ᵐ z ∂smoothBoundaryInputLaw, (1 / 2 : ℝ) ≤ |2 * condProb smoothBoundaryLabelKernel z - 1| := by
  refine Eventually.of_forall fun z => ?_
  change (1 / 2 : ℝ) ≤ |2 * condProb coinLabelKernel (smoothBoundaryClassifier 1 z) - 1|
  rw [condProb_coinLabelKernel]
  cases smoothBoundaryClassifier 1 z <;> norm_num

private theorem endpoint_model_class :
    classifierIndicator '' (smoothBoundaryModelClass : Set (((Fin 1 → ℝ) × ℝ) → Bool)) ⊆
      subgraphInd '' ((fun f => (ball (0 : Fin 1 → ℝ) 1).indicator f) ''
        holderBall (ball 0 1) 1 2 1 1) := by
  classical
  have hInd (t : ℝ) : classifierIndicator (smoothBoundaryClassifier t) =
      subgraphInd ((ball (0 : Fin 1 → ℝ) 1).indicator fun x => t * x 0) := by
    funext z
    simp [classifierIndicator, smoothBoundaryClassifier, subgraphInd, Set.indicator]
  rintro _ ⟨θ, hθ, rfl⟩
  have hmem : θ = smoothBoundaryClassifier 1 ∨ θ = smoothBoundaryClassifier (-1) := by
    simpa [smoothBoundaryModelClass] using hθ
  rcases hmem with rfl | rfl
  · exact ⟨_, ⟨_, smul_coord_mem_holderBall (t := 1) (by norm_num), rfl⟩, (hInd 1).symm⟩
  · exact ⟨_, ⟨_, smul_coord_mem_holderBall (t := -1) (by norm_num), rfl⟩, (hInd (-1)).symm⟩

private theorem endpoint_model_density :
    smoothBoundaryInputLaw ≤ (1 : ℝ≥0∞) •
      (Measure.dirac (fun _ : Fin 1 => (1 / 2 : ℝ))).prod volume := by
  simpa [smoothBoundaryInputLaw] using Measure.prod_mono
    (le_refl (Measure.dirac (fun _ : Fin 1 => (1 / 2 : ℝ))))
    (Measure.restrict_le_self (μ := volume))

private theorem endpoint_model_box :
    ∀ x ∈ ball (0 : Fin 1 → ℝ) 1, ∀ i, |x i - (0 : Fin 1 → ℝ) i| ≤ 1 := by
  intro x hx i
  simp only [Pi.zero_apply, sub_zero, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans (mem_ball_zero_iff.1 hx).le

/-- **Non-vacuity of the bounded-away-margin endpoint**: the data-dependent ERM
over the two smooth boundaries in the noisy-label model has excess-risk rate
`n^(-2/3)`. The candidates disagree with input probability `1/2` and labels have
conditional error probability `1/4`. Every endpoint hypothesis is discharged. -/
theorem classification_rate_smooth_subgraphs_boundedAway_nonvacuous :
    ∃ hs : smoothBoundaryModelClass.Nonempty,
    BoundedOuterProb
      (fun _ => Measure.infinitePi fun _ : ℕ =>
        smoothBoundaryInputLaw ⊗ₘ smoothBoundaryLabelKernel)
      fun n (ω : ℕ → ((Fin 1 → ℝ) × ℝ) × Bool) =>
        Real.sqrt (∫ z, zeroOneLoss (ermClassifier smoothBoundaryModelClass hs
            (fun i : Fin n => ω i)) z ∂(smoothBoundaryInputLaw ⊗ₘ smoothBoundaryLabelKernel) -
          ∫ z, zeroOneLoss (bayesClassifier smoothBoundaryLabelKernel) z
            ∂(smoothBoundaryInputLaw ⊗ₘ smoothBoundaryLabelKernel)) /
          boundedAwayClassificationRate (1 - (1 : ℝ) / 2) n := by
  classical
  have hs : smoothBoundaryModelClass.Nonempty := by simp [smoothBoundaryModelClass]
  refine ⟨hs, ?_⟩
  let s := smoothBoundaryModelClass
  have hθ0 : bayesClassifier smoothBoundaryLabelKernel ∈ s := by
    rw [endpoint_model_bayes]
    simp [s, smoothBoundaryModelClass]
  let P := smoothBoundaryInputLaw ⊗ₘ smoothBoundaryLabelKernel
  have hZ : ∀ i, Measurable fun ω : ℕ → ((Fin 1 → ℝ) × ℝ) × Bool => ω i :=
    fun i => measurable_pi_apply i
  have hind : iIndepFun (fun i (ω : ℕ → ((Fin 1 → ℝ) × ℝ) × Bool) => ω i)
      (Measure.infinitePi fun _ : ℕ => P) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => id) fun _ => measurable_id
  have hlaw : ∀ i, (Measure.infinitePi fun _ : ℕ => P).map
      (fun ω : ℕ → ((Fin 1 → ℝ) × ℝ) × Bool => ω i) = P :=
    fun i => Measure.infinitePi_map_eval _ i
  have hnear := boundedOuterProb_ermClassifier_near
    (Pr := Measure.infinitePi fun _ : ℕ => P)
    (Z := fun i (ω : ℕ → ((Fin 1 → ℝ) × ℝ) × Bool) => ω i)
    s hs hθ0 (fun n => boundedAwayClassificationRate (1 - (1 : ℝ) / 2) n ^ 2)
    (fun _ => sq_nonneg _)
  have h := classification_rate_smooth_subgraphs_boundedAway smoothBoundaryInputLaw
    (c := 1) (by simp) endpoint_model_density isOpen_ball
    (convex_ball (0 : Fin 1 → ℝ) 1) (by norm_num) endpoint_model_box
    (m := 1) (α := 2) (M := 1) (L := 1) (B := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) smoothBoundaryLabelKernel hZ hind hlaw s
    endpoint_model_class hθ0 (fun n ω => ermClassifier s hs (fun i : Fin n => ω i))
    (fun _ _ => ermClassifier_mem s hs _) (gap := 1 / 2) (by norm_num) endpoint_model_gap
    (by simpa only [Nat.cast_one] using hnear)
  simpa only [Nat.cast_one] using h

end EmpiricalProcess.RateApplications
