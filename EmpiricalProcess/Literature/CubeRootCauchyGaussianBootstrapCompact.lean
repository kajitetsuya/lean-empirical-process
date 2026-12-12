/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootGaussianBootstrapCompact
import EmpiricalProcess.Literature.CubeRootCauchyGaussianEstimatorCompact
import EmpiricalProcess.Literature.CubeRootCauchyBootstrap

/-!
# The SAME disconnected Cauchy sample and actual reshaped bootstrap

Cattaneo, Jansson and Nagasawa (2020), Theorem 1, displays (9)–(10), p.2210,
maximum score on p.2212 and supplement MS/Corollary MS, pp.14–18.
One inherited compact-domain tuple supplies the actual sample statistic and
retained Gaussian law. The empirical quarter-bandwidth Hessian at THAT sample
statistic is consistent by a derived rare-identity argument. A new finite-row
observable bootstrap optimizes the original reshape on the disconnected set,
holding the data-only Hessian fixed over resamples. Actual original near-max and
conditional limits follow with the same selector law. Source-version, broader
model and curvature-risk qualifications remain separate.
-/

namespace EmpiricalProcess.CubeRoot.CauchyBootstrapCompact

universe uCauchyBootstrapIid

open MeasureTheory ProbabilityTheory Set Filter Topology Metric MSPrimitive
open EmpiricalProcess.WeightedGlobal EmpiricalProcess.StationaryArgmax
open EmpiricalProcess.WeightedGaussianLaw
open EmpiricalProcess.CubeRoot.CauchySampling
open EmpiricalProcess.CubeRoot.CauchyEstimatorCompact
open scoped ENNReal NNReal RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ZMS" => Bool × ℝ × E2
local notation "Bilin" => E2 →L[ℝ] E2 →L[ℝ] ℝ

/-- Rare disagreement of the actual disconnected winner with its inherited
unit-ball sampler is derived from ORIGINAL compact-domain near maximization.
Local actual-model ingredient for Cattaneo, Jansson and Nagasawa (2020),
display (10), p.2210, and MS(iii), supplement p.14. -/
theorem tendsto_disconnected_sample_disagreement
    (hatOld hatNew : ∀ n, (Fin n → ZMS) → E2)
    (hWinner : hatNew = CauchyEstimatorCompact.finiteWinner hatOld)
    (hNewΘ : ∀ n x, hatNew n x ∈ CauchyEstimatorCompact.disconnectedTheta)
    (hNear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ cauchyMsLaw) {x | ∃ θ ∈
        CauchyEstimatorCompact.disconnectedTheta,
        (n : ℝ)⁻¹ * ∑ i, msCritVec (hatNew n x) (x i) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
            (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (canonLaw cauchyMsLaw)
      {ω | hatNew n (fun i ↦ ω i) ≠ hatOld n (fun i ↦ ω i)}) atTop (𝓝 0) := by
  classical
  obtain ⟨g, dg, _, hgm, _, _, _, _, _, hd, _, hgB, _, _, _, _, hgc, _, hM6, _⟩ :=
    exists_cauchy_positive_boundary_operator
  have hx : Integrable (fun z : ZMS ↦ ‖z.2.2‖) cauchyMsLaw := by
    simpa only [pow_one, cauchyMsLaw] using
      integrable_feature_norm_pow_of_six hM6 (by decide : 1 ≤ 6)
  have hproj : Measurable (fun z : ZMS ↦ z.2.2) := measurable_snd.comp measurable_snd
  have hfc : ∀ᵐ z ∂cauchyMsLaw, ContinuousAt (g z.2.2) (-⟪z.2.2, (0 : E2)⟫) := by
    simpa only [cauchyMsLaw] using ae_of_ae_map hproj.aemeasurable hgc
  obtain ⟨DM, D2M, hDM, hD2M, hD2c, hD0, hUnique⟩ := exists_cauchyPopulationDerivatives
  have h0 : (0 : E2) ∈ CauchyEstimatorCompact.disconnectedTheta := by
    exact Or.inl (mem_closedBall_self (by norm_num))
  have hFinite : Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
      {x | (1 : ℝ) < dist (hatNew n x) 0}) atTop (𝓝 0) :=
    GaussianEstimatorCompact.tendsto_measure_dist_msVecEstimator_of_isCompact
      cauchyMsLaw hd hgm (fun v t ↦ (hgB v t).1)
      (fun v t ↦ (le_abs_self _).trans (hgB v t).2) hx
      CauchyEstimatorCompact.disconnectedTheta_compact h0 hfc
      (fun θ _ hθ ↦ hUnique θ hθ) hNewΘ hNear (by norm_num)
  have hPrefix (n : ℕ) : MeasurePreserving
      (fun (ω : ℕ → ZMS) (i : Fin n) ↦ ω i) (canonLaw cauchyMsLaw)
      (Measure.pi fun _ : Fin n ↦ cauchyMsLaw) :=
    ⟨measurable_pi_iff.2 (fun i ↦ measurable_pi_apply (i : ℕ)), cauchy_prefix_law n⟩
  have hCanon : Tendsto (fun n ↦ (canonLaw cauchyMsLaw)
      {ω | (1 : ℝ) < dist (hatNew n (fun i ↦ ω i)) 0}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFinite
      (fun _ ↦ zero_le) (fun n ↦
        GaussianBootstrapCompact.measure_preimage_le_of_measurePreserving (hPrefix n)
          {x | (1 : ℝ) < dist (hatNew n x) 0})
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCanon
    (fun _ ↦ zero_le) fun n ↦ measure_mono ?_
  intro ω hω
  change hatNew n (fun i ↦ ω i) ≠ hatOld n (fun i ↦ ω i) at hω
  have hr : hatNew n (fun i ↦ ω i) = CauchyEstimatorCompact.remotePoint := by
    rw [hWinner] at hω ⊢
    unfold CauchyEstimatorCompact.finiteWinner at hω ⊢
    split_ifs with h
    · rfl
    · exact False.elim (hω (by simp only [ite_eq_right h]))
  change (1 : ℝ) < dist (hatNew n (fun i ↦ ω i)) 0
  rw [hr]
  norm_num [CauchyEstimatorCompact.remotePoint, dist_zero_right, norm_smul,
    msVecBasis.norm_eq_one]

/-- The SAME actual empirical quarter-bandwidth form at the disconnected
sample winner converges to I/pi². Consistency is derived by rare identity
with the inherited unit-ball form; the old unit-ball premise is never asserted
for the remote-valued winner. Both original sampler procedures remain fixed.
Cattaneo, Jansson and Nagasawa (2020), Lemma MS(i), supplement pp.16–18. -/
theorem tendsto_disconnected_cauchyKernelHessian
    (hatOld hatNew : ∀ n, (Fin n → ZMS) → E2)
    (hOldΘ : ∀ n x, hatOld n x ∈ closedBall (0 : E2) 1)
    (hOldMax : ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
      (n : ℝ)⁻¹ * ∑ i, msTiltCrit 0 θ (x i) ≤
        (n : ℝ)⁻¹ * ∑ i, msTiltCrit 0 (hatOld n x) (x i) + ermBootTol n)
    (hWinner : hatNew = CauchyEstimatorCompact.finiteWinner hatOld)
    (hNewΘ : ∀ n x, hatNew n x ∈ CauchyEstimatorCompact.disconnectedTheta)
    (hNear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ cauchyMsLaw) {x | ∃ θ ∈
        CauchyEstimatorCompact.disconnectedTheta,
        (n : ℝ)⁻¹ * ∑ i, msCritVec (hatNew n x) (x i) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
            (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) :
    TendstoOuterProb (canonLaw cauchyMsLaw) (cauchyKernelHessian hatNew) atTop
      (fun _ ↦ ((Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin) : Bilin)) := by
  have hOld := tendsto_cauchyKernelHessian hatOld hOldΘ hOldMax
  have hRare := tendsto_disconnected_sample_disagreement hatOld hatNew hWinner hNewΘ hNear
  intro ε hε
  have hs := (hOld ε hε).add hRare
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ ↦ zero_le) fun n ↦ (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases he : hatNew n (fun i ↦ ω i) = hatOld n (fun i ↦ ω i)
  · left
    have hForms : cauchyKernelHessian hatNew n ω = cauchyKernelHessian hatOld n ω := by
      unfold cauchyKernelHessian cauchyFiniteKernelHessian
      rw [he]
    change ε < dist (cauchyKernelHessian hatNew n ω) _ at hω
    rwa [hForms] at hω
  · exact Or.inr he

/-- Measurability of the finite observed-row empirical form turns the preceding
actual infinite-sample consistency into the canonical finite-row norm statement.
Only this measurable norm event uses exact prefix pushforward probabilities.
Cattaneo, Jansson and Nagasawa (2020), Theorem 1, p.2210, Lemma MS(i), pp.16–18. -/
theorem tendsto_disconnected_finiteKernelHessian
    (hatOld hatNew : ∀ n, (Fin n → ZMS) → E2)
    (hOldΘ : ∀ n x, hatOld n x ∈ closedBall (0 : E2) 1)
    (hOldMax : ∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
      (n : ℝ)⁻¹ * ∑ i, msTiltCrit 0 θ (x i) ≤
        (n : ℝ)⁻¹ * ∑ i, msTiltCrit 0 (hatOld n x) (x i) + ermBootTol n)
    (hWinner : hatNew = CauchyEstimatorCompact.finiteWinner hatOld)
    (hNewm : ∀ n, Measurable (hatNew n))
    (hNewΘ : ∀ n x, hatNew n x ∈ CauchyEstimatorCompact.disconnectedTheta)
    (hNear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ cauchyMsLaw) {x | ∃ θ ∈
        CauchyEstimatorCompact.disconnectedTheta,
        (n : ℝ)⁻¹ * ∑ i, msCritVec (hatNew n x) (x i) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
            (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
      {x | ε < ‖@HSub.hSub Bilin Bilin Bilin inferInstance
        (cauchyFiniteKernelHessian hatNew n x)
        ((Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin) : Bilin)‖}) atTop (𝓝 0) := by
  have hCanon := tendsto_disconnected_cauchyKernelHessian
    hatOld hatNew hOldΘ hOldMax hWinner hNewΘ hNear
  intro ε hε
  have heq (n : ℕ) : (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
      {x | ε < ‖@HSub.hSub Bilin Bilin Bilin inferInstance
        (cauchyFiniteKernelHessian hatNew n x)
        ((Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin) : Bilin)‖} =
      (canonLaw cauchyMsLaw) {ω | ε <
        dist (cauchyKernelHessian hatNew n ω)
          (((Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin) : Bilin))} := by
    have hm := measurable_cauchyFiniteKernelHessian hatNew hNewm n
    have hevent : MeasurableSet {x | ε < ‖@HSub.hSub Bilin Bilin Bilin inferInstance
        (cauchyFiniteKernelHessian hatNew n x)
        ((Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin) : Bilin)‖} :=
      measurableSet_lt measurable_const (hm.sub measurable_const).norm
    rw [← cauchy_prefix_law n, Measure.map_apply
      (measurable_pi_iff.2 (fun i : Fin n ↦ measurable_pi_apply (i : ℕ))) hevent]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, cauchyKernelHessian, dist_eq_norm]
  exact (hCanon ε hε).congr (fun n ↦ (heq n).symm)

/-- The empty observed-row empirical form is literally zero for any selected
empty-row value. Local actual-bootstrap ingredient for Cattaneo, Jansson and
Nagasawa (2020), Theorem 1, p.2210, and the empirical form on p.2212. -/
theorem disconnected_finiteKernelHessian_zero
    (hat : ∀ n, (Fin n → ZMS) → E2) (x : Fin 0 → ZMS) :
    cauchyFiniteKernelHessian hat 0 x = 0 := by
  simp [cauchyFiniteKernelHessian, msKernelHess]

/-- The actual disconnected parameter set is bounded by radius3, including its
remote singleton. Local bootstrap ingredient for Cattaneo, Jansson and
Nagasawa (2020), display (10), p.2210, and MS(iii), supplement p.14. -/
theorem norm_le_three_of_disconnected {θ : E2}
    (hθ : θ ∈ CauchyEstimatorCompact.disconnectedTheta) : ‖θ‖ ≤ 3 := by
  rcases hθ with hθ | hθ
  · have hn : ‖θ‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hθ
    linarith
  · have he : θ = CauchyEstimatorCompact.remotePoint := Set.mem_singleton_iff.mp hθ
    rw [he]
    norm_num [CauchyEstimatorCompact.remotePoint, norm_smul, msVecBasis.norm_eq_one]

/-- The finite tilted reshape uses the observed-row center and the SAME
data-only form for every resample. Its original-score counterpart is obtained
only by the proved null-tie transfer. Local ingredient for Cattaneo, Jansson
and Nagasawa (2020), Theorem 1 and Step3, p.2210. -/
noncomputable def disconnectedTiltReshape
    (hat : ∀ n, (Fin n → ZMS) → E2) (H : ∀ n, (Fin n → ZMS) → Bilin)
    (n : ℕ) (x : Fin n → ZMS) (w : Fin n → Fin n) (θ : E2) : ℝ :=
  reshape (sampleMean (fun z θ ↦ msTiltCrit 0 θ z) (fun j ↦ x (w j)))
    (sampleMean (fun z θ ↦ msTiltCrit 0 θ z) x) (hat n x) (H n x) θ

private theorem continuous_quad_data (θ : E2) :
    Continuous (fun p : E2 × Bilin ↦ quadDrift p.1 p.2 θ) := by
  unfold quadDrift
  fun_prop

private theorem abs_quad_le_eighteen (a θ : E2) (H : Bilin)
    (ha : ‖a‖ ≤ 3) (hθ : ‖θ‖ ≤ 3) : |quadDrift a H θ| ≤ 18 * ‖H‖ := by
  have hd : ‖θ - a‖ ≤ 6 := (norm_sub_le _ _).trans (by linarith)
  have hs : ‖θ - a‖ * ‖θ - a‖ ≤ 36 := by
    have := mul_self_le_mul_self (norm_nonneg _) hd
    norm_num at this ⊢
    exact this
  have hop : |H (θ - a) (θ - a)| ≤ ‖H‖ * ‖θ - a‖ * ‖θ - a‖ := by
    simpa only [Real.norm_eq_abs] using H.le_opNorm₂ (θ - a) (θ - a)
  have hm := mul_le_mul_of_nonneg_left hs (norm_nonneg H)
  rw [← mul_assoc] at hm
  rw [quadDrift, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith

/-- A NEW jointly measurable finite-row bootstrap selector near maximizes the
tilted reshape on closedBall0 1 union {3e0}. Its actual quadratic bound allows
remote sample centers and arbitrary finite empirical forms. No selector, near-max
outcome or curvature consistency is supplied as an input. All rows, including n0,
are covered. Local actual-model construction for Cattaneo, Jansson and Nagasawa
(2020), Theorem 1 and Step3, p.2210. -/
theorem exists_disconnected_tilted_bootstrap
    (hat : ∀ n, (Fin n → ZMS) → E2) (hhatm : ∀ n, Measurable (hat n))
    (hhatΘ : ∀ n x, hat n x ∈ CauchyEstimatorCompact.disconnectedTheta)
    (H : ∀ n, (Fin n → ZMS) → Bilin) (hHm : ∀ n, Measurable (H n)) :
    ∃ boot : ∀ n, (Fin n → ZMS) → (Fin n → Fin n) → E2,
      (∀ n, Measurable (Function.uncurry (boot n))) ∧
      (∀ n x w, boot n x w ∈ CauchyEstimatorCompact.disconnectedTheta) ∧
      (∀ n x w, ∀ θ ∈ CauchyEstimatorCompact.disconnectedTheta,
        disconnectedTiltReshape hat H n x w θ ≤
          disconnectedTiltReshape hat H n x w (boot n x w) + ermBootTol n) := by
  classical
  obtain ⟨d, hdΘ, hdapprox⟩ := exists_msTilt_candidates (0 : E2)
    (convex_closedBall 0 1) (by norm_num : (0 : ℝ) < 1) ball_subset_closedBall
  let c : ℕ → E2 := fun k ↦ Nat.casesOn k CauchyEstimatorCompact.remotePoint d
  have hcΘ (k : ℕ) : c k ∈ CauchyEstimatorCompact.disconnectedTheta := by
    cases k with
    | zero => exact Or.inr rfl
    | succ k => exact Or.inl (hdΘ k)
  have hboot (n : ℕ) (j : Fin n) :
      Measurable (fun p : (Fin n → ZMS) × (Fin n → Fin n) ↦ p.1 (p.2 j)) :=
    measurable_from_prod_countable_left (fun w ↦ measurable_pi_apply (w j))
  have hqm (n k : ℕ) : Measurable
      (fun p : (Fin n → ZMS) × (Fin n → Fin n) ↦ quadDrift (hat n p.1) (H n p.1) (c k)) :=
    (continuous_quad_data (c k)).measurable.comp
      (((hhatm n).comp measurable_fst).prodMk ((hHm n).comp measurable_fst))
  have hsel : ∀ n : ℕ, ∃ g : (Fin n → ZMS) × (Fin n → Fin n) → E2,
      Measurable g ∧ (∀ p, g p ∈ CauchyEstimatorCompact.disconnectedTheta) ∧
      ∀ p, ∀ θ ∈ CauchyEstimatorCompact.disconnectedTheta,
        disconnectedTiltReshape hat H n p.1 p.2 θ ≤
          disconnectedTiltReshape hat H n p.1 p.2 (g p) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ ↦ c k)
      (f := fun (p : (Fin n → ZMS) × (Fin n → Fin n)) θ ↦
        disconnectedTiltReshape hat H n p.1 p.2 θ)
      (fun _ ↦ measurable_const) (fun k _ ↦ hcΘ k) (fun k ↦ ?_)
      (fun p θ hθ τ hτ ↦ ?_) (fun p ↦ ⟨2 + 18 * ‖H n p.1‖, ?_⟩) (ermBootTol_pos n)
    · simp only [disconnectedTiltReshape, reshape, sampleMean]
      exact ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        (measurable_msTiltCrit 0 (c k)).comp (hboot n j))).sub
        (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          (measurable_msTiltCrit 0 (c k)).comp
            ((measurable_pi_apply i).comp measurable_fst)))).add (hqm n k)
    · rcases hθ with hθ | hθ
      · obtain ⟨u, hut, hu⟩ := hdapprox θ hθ
        have hev : ∀ᶠ j in atTop,
            (∀ i : Fin n, msTiltCrit 0 (d (u j)) (p.1 (p.2 i)) =
              msTiltCrit 0 θ (p.1 (p.2 i))) ∧
            ∀ i : Fin n, msTiltCrit 0 (d (u j)) (p.1 i) = msTiltCrit 0 θ (p.1 i) :=
          (eventually_all.2 (fun i ↦ hu _)).and (eventually_all.2 (fun i ↦ hu _))
        have hq : Continuous (fun θ' : E2 ↦ quadDrift (hat n p.1) (H n p.1) θ') := by
          unfold quadDrift
          fun_prop
        have hqt := (hq.tendsto θ).comp hut
        have hlt := hqt.eventually (lt_mem_nhds
          (show quadDrift (hat n p.1) (H n p.1) θ - τ <
            quadDrift (hat n p.1) (H n p.1) θ by linarith))
        obtain ⟨j, hj, hjq⟩ := (hev.and hlt).exists
        refine ⟨u j + 1, ?_⟩
        change disconnectedTiltReshape hat H n p.1 p.2 θ ≤
          disconnectedTiltReshape hat H n p.1 p.2 (d (u j)) + τ
        simp only [disconnectedTiltReshape, reshape, sampleMean, hj.1, hj.2]
        simp only [Function.comp_apply] at hjq
        linarith
      · have he : θ = CauchyEstimatorCompact.remotePoint := Set.mem_singleton_iff.mp hθ
        refine ⟨0, ?_⟩
        rw [he]
        change disconnectedTiltReshape hat H n p.1 p.2 CauchyEstimatorCompact.remotePoint ≤
          disconnectedTiltReshape hat H n p.1 p.2 CauchyEstimatorCompact.remotePoint + τ
        exact le_add_of_nonneg_right hτ.le
    · rintro _ ⟨k, rfl⟩
      have h1 := (le_abs_self _).trans (abs_inv_mul_sum_le_one
        (fun z ↦ abs_msTiltCrit_le_one 0 (c k) z) (fun j : Fin n ↦ p.1 (p.2 j)))
      have h2 := neg_abs_le ((n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (c k) (p.1 i))
      have h3 := abs_inv_mul_sum_le_one (fun z ↦ abs_msTiltCrit_le_one 0 (c k) z)
        (fun i : Fin n ↦ p.1 i)
      have h4 := (le_abs_self _).trans (abs_quad_le_eighteen (hat n p.1) (c k)
        (H n p.1) (norm_le_three_of_disconnected (hhatΘ n p.1))
          (norm_le_three_of_disconnected (hcΘ k)))
      simp only [disconnectedTiltReshape, reshape, sampleMean]
      linarith
  choose g hgm hgΘ hgmax using hsel
  exact ⟨(fun n x w ↦ g n (x, w)), hgm, (fun n x w ↦ hgΘ n (x, w)),
    (fun n x w θ hθ ↦ hgmax n (x, w) θ hθ)⟩

private theorem eventually_boot_tie_budget {k ε : ℝ} (hk : 0 ≤ k) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      2 * (k * (ε / (8 * (k + 1)) * (n : ℝ) ^ (1 / 3 : ℝ) + 1) / n) ≤
        ε / 2 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually_ge_atTop (8 * k / ε + 1),
    eventually_gt_atTop 0] with n hn hn0
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0' _
  have hr3 : r ^ 3 = n := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  set c := ε / (8 * (k + 1)) with hcdef
  have hk1 : 0 < k + 1 := by linarith
  have hc : 2 * k * c ≤ ε / 4 := by
    rw [hcdef, show 2 * k * (ε / (8 * (k + 1))) = ε / 4 * (k / (k + 1)) by
      field_simp
      ring]
    have hh : k / (k + 1) ≤ 1 := (div_le_one hk1).2 (by linarith)
    nlinarith
  have h2k : 2 * k ≤ ε / 4 * r := by
    have hh : 8 * k / ε ≤ r := by linarith
    have hb := (div_le_iff₀ hε).mp hh
    linarith
  have hnum : 2 * (k * (c * r + 1)) ≤ ε * r / 2 := by nlinarith
  rw [← hr3]
  calc
    2 * (k * (c * r + 1) / r ^ 3) = 2 * (k * (c * r + 1)) / r ^ 3 := by ring
    _ ≤ ε * r / 2 / r ^ 3 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = ε / 2 / r ^ 2 := by field_simp

/-- Actual null ties and Efron multiplicities transfer the pointwise tilted
bootstrap bound to the EXACT original finite-row joint near-max contract, with
the SAME original data-only H and center. No outer-event equality under an
arbitrary prefix is used. Local actual-model ingredient for Cattaneo, Jansson
and Nagasawa (2020), Theorem 1, display (10), p.2210. -/
theorem original_joint_nearmax_of_disconnected_tilted
    (hat : ∀ n, (Fin n → ZMS) → E2) (H : ∀ n, (Fin n → ZMS) → Bilin)
    (boot : ∀ n, (Fin n → ZMS) → (Fin n → Fin n) → E2)
    (hmax : ∀ n x w, ∀ θ ∈ CauchyEstimatorCompact.disconnectedTheta,
      disconnectedTiltReshape hat H n x w θ ≤
        disconnectedTiltReshape hat H n x w (boot n x w) + ermBootTol n) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      ((Measure.pi fun _ : Fin n ↦ cauchyMsLaw).prod (efronMeasure n))
      {p : (Fin n → ZMS) × (Fin n → Fin n) | ∃ θ ∈
        CauchyEstimatorCompact.disconnectedTheta,
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (H n p.1)
          (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (H n p.1) θ})
      atTop (𝓝 0) := by
  obtain ⟨g, dg, _, _, _, _, _, _, _, hd, _, hgB, _⟩ :=
    exists_cauchy_positive_boundary_operator
  have hnull : ∀ θ : E2, cauchyMsLaw {z | msIndex θ z = 0} = 0 :=
    measure_msIndex_eq_zero hd (fun v t ↦ (le_abs_self _).trans (hgB v t).2)
  intro ε hε
  set k : ℝ := (Module.finrank ℝ E2 : ℝ) with hkdef
  have hk : 0 ≤ k := Nat.cast_nonneg _
  set c : ℝ := ε / (8 * (k + 1)) with hcdef
  have hc : 0 < c := by positivity
  have hcount := tendsto_efronMeasure_exists_le_bootCount hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcount
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_boot_tie_budget hk hε,
    eventually_ermBootTol_le (by linarith : 0 < ε / 2)] with n hn htol
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  let Pn : Measure (Fin n → ZMS) := Measure.pi (fun _ : Fin n ↦ cauchyMsLaw)
  let N : Set (Fin n → ZMS) := msManyTies n
  let W : Set (Fin n → Fin n) := {w | ∃ i, c * r ≤ bootCount w i}
  have hN : (Pn.prod (efronMeasure n)) (N ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, measure_msManyTies hnull n, zero_mul]
  have hW : (Pn.prod (efronMeasure n)) (Set.univ ×ˢ W) = (efronMeasure n) W := by
    rw [Measure.prod_prod, measure_univ, one_mul]
  refine (measure_mono (t := N ×ˢ Set.univ ∪ Set.univ ×ˢ W) ?_).trans ?_
  · rintro p ⟨θ, hθ, hlt⟩
    by_cases hx : p.1 ∈ msManyTies n
    · exact Or.inl ⟨hx, Set.mem_univ _⟩
    by_cases hw : ∃ i, c * r ≤ bootCount p.2 i
    · exact Or.inr ⟨Set.mem_univ _, hw⟩
    exfalso
    push Not at hw
    have hK : ∀ i, (bootCount p.2 i : ℝ) ≤ c * r := fun i ↦ (hw i).le
    have h1 := abs_le.mp (abs_reshape_msTiltCrit_sub_le hx p.2 hK (0 : E2)
      (hat n p.1) (H n p.1) (boot n p.1 p.2))
    have h2 := abs_le.mp (abs_reshape_msTiltCrit_sub_le hx p.2 hK (0 : E2)
      (hat n p.1) (H n p.1) θ)
    have hm := hmax n p.1 p.2 θ hθ
    unfold disconnectedTiltReshape at hm
    have h4 : ε / r ^ 2 = ε / 2 / r ^ 2 + ε / 2 / r ^ 2 := by ring
    have h5 : 2 * (k * (c * r + 1) / n) =
        k * (c * r + 1) / n + k * (c * r + 1) / n := by ring
    rw [← hkdef] at h1 h2
    change 2 * (k * (c * r + 1) / n) ≤ ε / 2 / r ^ 2 at hn
    linarith
  · exact (measure_union_le _ _).trans_eq (by rw [hN, hW, zero_add])

private theorem exists_cauchy_bootstrap_density :
    ∃ g : E2 → ℝ → ℝ, Measurable (Function.uncurry g) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t,
        g v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
      HasMsCondDensity cauchyMsLaw g ∧
      (∀ v t, 0 ≤ g v t ∧ |g v t| ≤ Real.pi⁻¹) ∧
      (∀ᵐ z ∂cauchyMsLaw, ContinuousAt (g z.2.2) (-⟪z.2.2, (0 : E2)⟫)) ∧
      Integrable (fun z : ZMS ↦ ‖z.2.2‖) cauchyMsLaw := by
  obtain ⟨g, dg, _, hgm, _, _, _, hgcanon, _, hd, _, hgB, _, _, _, _, hgc, _, hM6, _⟩ :=
    exists_cauchy_positive_boundary_operator
  have hproj : Measurable (fun z : ZMS ↦ z.2.2) := measurable_snd.comp measurable_snd
  have hfc : ∀ᵐ z ∂cauchyMsLaw, ContinuousAt (g z.2.2) (-⟪z.2.2, (0 : E2)⟫) := by
    simpa only [cauchyMsLaw] using ae_of_ae_map hproj.aemeasurable hgc
  have hx : Integrable (fun z : ZMS ↦ ‖z.2.2‖) cauchyMsLaw := by
    simpa only [pow_one, cauchyMsLaw] using
      integrable_feature_norm_pow_of_six hM6 (by decide : 1 ≤ 6)
  exact ⟨g, hgm, hgcanon, hd, hgB, hfc, hx⟩

private theorem cauchy_covariance_of_canonical_versions
    (f g : E2 → ℝ → ℝ)
    (hf : ∀ᵐ v ∂cauchyFeatureLaw, ∀ t,
      f v t = deriv (cdf (cauchyIndexKernel v)) t)
    (hg : ∀ᵐ v ∂cauchyFeatureLaw, ∀ t,
      g v t = deriv (cdf (cauchyIndexKernel v)) t) (s t : E2) :
    msCov cauchyMsLaw f 0 s t = msCov cauchyMsLaw g 0 s t := by
  have hfg : ∀ᵐ v ∂cauchyFeatureLaw, ∀ u, f v u = g v u := by
    filter_upwards [hf, hg] with v hv hw u
    exact (hv u).trans (hw u).symm
  have hproj : Measurable (fun z : ZMS ↦ z.2.2) := measurable_snd.comp measurable_snd
  have hfgMap : ∀ᵐ v ∂cauchyMsLaw.map (fun z : ZMS ↦ z.2.2),
      ∀ u, f v u = g v u := by
    simpa only [cauchyMsLaw, observedLaw_feature_map] using hfg
  have hfgData := ae_of_ae_map hproj.aemeasurable hfgMap
  apply integral_congr_ae
  filter_upwards [hfgData] with z hz
  rw [hz]

private theorem exists_cauchy_bootstrap_population
    (H : Bilin) (hH : H = ((Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin) : Bilin))
    (hPD : ∀ s : E2, s ≠ 0 → 0 < H s s) :
    ∃ (DM : E2 → E2 →L[ℝ] ℝ) (D2M : E2 → Bilin),
      (∀ b : E2, HasFDerivAt (fun b ↦ ∫ z : ZMS, msCritVec b z ∂cauchyMsLaw)
        (DM b) b) ∧
      (∀ b : E2, HasFDerivAt DM (D2M b) b) ∧ Continuous D2M ∧
      D2M 0 = -((Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin) : Bilin) ∧
      (∀ b : E2, b ≠ 0 → (∫ z : ZMS, msCritVec b z ∂cauchyMsLaw) <
        ∫ z : ZMS, msCritVec 0 z ∂cauchyMsLaw) ∧
      (∀ s : E2, s ≠ 0 → D2M 0 s s < 0) ∧
      (∀ s : E2, D2M 0 s s / 2 = -‖s‖ ^ 2 / (2 * Real.pi ^ 2)) := by
  obtain ⟨DM, D2M, hDM, hD2M, hD2c, hD0, hUnique⟩ := exists_cauchyPopulationDerivatives
  have hDActual : -D2M 0 = H := by
    rw [hD0, hH]
    simp only [neg_neg]
  have hDiag (s : E2) : D2M 0 s s = -(H s s) := by
    have he := congrArg (fun L : Bilin ↦ L s s) hDActual
    simp only [neg_apply] at he
    exact neg_eq_iff_eq_neg.mp he
  have hpd (s : E2) (hs : s ≠ 0) : D2M 0 s s < 0 := by
    rw [hDiag]
    exact neg_lt_zero.mpr (hPD s hs)
  have hq (s : E2) : D2M 0 s s / 2 = -‖s‖ ^ 2 / (2 * Real.pi ^ 2) := by
    rw [hDiag, hH]
    change -((Real.pi ^ 2)⁻¹ * ⟪s, s⟫) / 2 = _
    rw [real_inner_self_eq_norm_sq]
    field_simp [Real.pi_ne_zero]
  exact ⟨DM, D2M, hDM, hD2M, hD2c, hD0, hUnique, hpd, hq⟩

private theorem conditional_limit_auxiliary_cauchy
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (g : E2 → ℝ → ℝ) (hgm : Measurable (Function.uncurry g))
    (hd : HasMsCondDensity cauchyMsLaw g)
    (hgB : ∀ v t, 0 ≤ g v t ∧ |g v t| ≤ Real.pi⁻¹)
    (hfc : ∀ᵐ z ∂cauchyMsLaw, ContinuousAt (g z.2.2) (-⟪z.2.2, (0 : E2)⟫))
    (hx : Integrable (fun z : ZMS ↦ ‖z.2.2‖) cauchyMsLaw)
    (DM : E2 → E2 →L[ℝ] ℝ) (D2M : E2 → Bilin)
    (hDM : ∀ b : E2, HasFDerivAt (fun b ↦ ∫ z : ZMS, msCritVec b z ∂cauchyMsLaw)
      (DM b) b)
    (hD2M : ∀ b : E2, HasFDerivAt DM (D2M b) b)
    (hD2c : Continuous D2M)
    (hD0 : D2M 0 = -((Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin) : Bilin))
    (hUnique : ∀ b : E2, b ≠ 0 → (∫ z : ZMS, msCritVec b z ∂cauchyMsLaw) <
      ∫ z : ZMS, msCritVec 0 z ∂cauchyMsLaw)
    (hpd : ∀ s : E2, s ≠ 0 → D2M 0 s s < 0)
    (hq : ∀ s : E2, D2M 0 s s / 2 = -‖s‖ ^ 2 / (2 * Real.pi ^ 2))
    (F : A → C(E2, ℝ)) (hFm : Measurable F)
    (hGP : IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov cauchyMsLaw g 0) μ)
    (S : A → E2) (hSm : Measurable S)
    (hStrict : ∀ᵐ x ∂μ, ∀ s : E2, s ≠ S x →
      F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2) <
        F x (S x) - ‖S x‖ ^ 2 / (2 * Real.pi ^ 2))
    (hat : ∀ n, (Fin n → ZMS) → E2) (hhatm : ∀ n, Measurable (hat n))
    (hhatΘ : ∀ n x, hat n x ∈ CauchyEstimatorCompact.disconnectedTheta)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ cauchyMsLaw) {x | ∃ θ ∈
        CauchyEstimatorCompact.disconnectedTheta,
        (n : ℝ)⁻¹ * ∑ i, msCritVec (hat n x) (x i) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
            (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0))
    (Hn : ∀ n, (Fin n → ZMS) → Bilin) (hHnm : ∀ n, Measurable (Hn n))
    (hHn : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
      {x | ε < ‖@HSub.hSub Bilin Bilin Bilin inferInstance (Hn n x)
        ((Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin) : Bilin)‖}) atTop (𝓝 0))
    (boot : ∀ n, (Fin n → ZMS) → (Fin n → Fin n) → E2)
    (hbootm : ∀ n, Measurable (Function.uncurry (boot n)))
    (hbootΘ : ∀ n x w, boot n x w ∈ CauchyEstimatorCompact.disconnectedTheta)
    (hnearB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      ((Measure.pi fun _ : Fin n ↦ cauchyMsLaw).prod (efronMeasure n))
      {p : (Fin n → ZMS) × (Fin n → Fin n) | ∃ θ ∈
        CauchyEstimatorCompact.disconnectedTheta,
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (Hn n p.1)
          (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (Hn n p.1) θ})
      atTop (𝓝 0))
    {B : Type*} [MeasurableSpace B] (ν : Measure B) [IsProbabilityMeasure ν]
    (X : ℕ → B → ZMS) (hXm : ∀ i, Measurable (X i))
    (hlawn : ∀ n, ν.map (fun ω (i : Fin n) ↦ X i ω) =
      Measure.pi (fun _ : Fin n ↦ cauchyMsLaw)) :
    CondWeakConvOuterProb ν (fun n ω ↦ (efronMeasure n).map
      (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
        (boot n (fun i ↦ X i ω) w - hat n (fun i ↦ X i ω)))) atTop (μ.map S) := by
  have hsl : ∀ᵐ x ∂μ, ∀ s : E2, s ≠ S x →
      F x s + D2M 0 s s / 2 < F x (S x) + D2M 0 (S x) (S x) / 2 := by
    filter_upwards [hStrict] with x hx s hs
    simpa only [hq, sub_eq_add_neg, neg_div] using hx s hs
  have hHnD : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ cauchyMsLaw) {x | ε < ‖Hn n x - (-D2M 0)‖})
      atTop (𝓝 0) := by
    intro ε hε
    simpa only [hD0, neg_neg] using hHn ε hε
  exact GaussianBootstrapCompact.condWeakConvOuterProb_msVecBootstrap_of_isCompact
    cauchyMsLaw hd hgm (fun v t ↦ (hgB v t).1)
    (fun v t ↦ (le_abs_self _).trans (hgB v t).2) hx
    CauchyEstimatorCompact.disconnectedTheta_compact (by norm_num : (0 : ℝ) < 1)
    CauchyEstimatorCompact.ball_subset_disconnectedTheta hfc
    (fun b _ ↦ hDM b) (fun b _ ↦ hD2M b) hD2c.continuousAt hpd
    (fun b _ hb ↦ hUnique b hb)
    (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
    (fun x ↦ (F x).continuous) hGP hSm hsl
    hat hhatm hhatΘ hnear Hn hHnm hHnD boot hbootm hbootΘ hnearB ν X hXm hlawn

/-- The SAME retained actual Cauchy process/selector gives conditional display10
for a finite-row bootstrap on the disconnected compact set. An auxiliary bounded
density agrees with the selected f for ALLt on one feature-full event; actual
population derivatives match THAT retained H. This supporting bridge supplies
no process or sampler. The final actual client derives its Hn/near-max inputs.
Cattaneo, Jansson and Nagasawa (2020), Theorem 1, p.2210, Corollary MS, pp.14–17. -/
theorem conditional_limit_retained_cauchy
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (f : E2 → ℝ → ℝ)
    (hcanon : ∀ᵐ v ∂cauchyFeatureLaw, ∀ t,
      f v t = deriv (cdf (cauchyIndexKernel v)) t)
    (H : Bilin) (hH : H = ((Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin) : Bilin))
    (hPD : ∀ s : E2, s ≠ 0 → 0 < H s s)
    (F : A → C(E2, ℝ)) (hFm : Measurable F)
    (hGP : IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov cauchyMsLaw f 0) μ)
    (S : A → E2) (hSm : Measurable S)
    (hStrict : ∀ᵐ x ∂μ, ∀ s : E2, s ≠ S x →
      F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2) <
        F x (S x) - ‖S x‖ ^ 2 / (2 * Real.pi ^ 2))
    (hat : ∀ n, (Fin n → ZMS) → E2) (hhatm : ∀ n, Measurable (hat n))
    (hhatΘ : ∀ n x, hat n x ∈ CauchyEstimatorCompact.disconnectedTheta)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ cauchyMsLaw) {x | ∃ θ ∈
        CauchyEstimatorCompact.disconnectedTheta,
        (n : ℝ)⁻¹ * ∑ i, msCritVec (hat n x) (x i) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
            (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0))
    (Hn : ∀ n, (Fin n → ZMS) → Bilin) (hHnm : ∀ n, Measurable (Hn n))
    (hHn : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
      {x | ε < ‖@HSub.hSub Bilin Bilin Bilin inferInstance (Hn n x)
        ((Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin) : Bilin)‖}) atTop (𝓝 0))
    (boot : ∀ n, (Fin n → ZMS) → (Fin n → Fin n) → E2)
    (hbootm : ∀ n, Measurable (Function.uncurry (boot n)))
    (hbootΘ : ∀ n x w, boot n x w ∈ CauchyEstimatorCompact.disconnectedTheta)
    (hnearB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      ((Measure.pi fun _ : Fin n ↦ cauchyMsLaw).prod (efronMeasure n))
      {p : (Fin n → ZMS) × (Fin n → Fin n) | ∃ θ ∈
        CauchyEstimatorCompact.disconnectedTheta,
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (Hn n p.1)
          (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (Hn n p.1) θ})
      atTop (𝓝 0))
    {B : Type*} [MeasurableSpace B] (ν : Measure B) [IsProbabilityMeasure ν]
    (X : ℕ → B → ZMS) (hXm : ∀ i, Measurable (X i))
    (hlawn : ∀ n, ν.map (fun ω (i : Fin n) ↦ X i ω) =
      Measure.pi (fun _ : Fin n ↦ cauchyMsLaw)) :
    CondWeakConvOuterProb ν (fun n ω ↦ (efronMeasure n).map
      (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
        (boot n (fun i ↦ X i ω) w - hat n (fun i ↦ X i ω)))) atTop (μ.map S) := by
  obtain ⟨g, hgm, hgcanon, hd, hgB, hfc, hx⟩ := exists_cauchy_bootstrap_density
  have hGG : IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov cauchyMsLaw g 0) μ :=
    ⟨hGP.isGaussianProcess, hGP.integral_eq_zero, fun s t ↦
      (hGP.covariance_eq s t).trans
        (cauchy_covariance_of_canonical_versions f g hcanon hgcanon s t)⟩
  obtain ⟨DM, D2M, hDM, hD2M, hD2c, hD0, hUnique, hpd, hq⟩ :=
    exists_cauchy_bootstrap_population H hH hPD
  exact conditional_limit_auxiliary_cauchy μ g hgm hd hgB hfc hx DM D2M
    hDM hD2M hD2c hD0 hUnique hpd hq F hFm hGG S hSm hStrict
    hat hhatm hhatΘ hnear Hn hHnm hHn boot hbootm hbootΘ hnearB ν X hXm hlawn

/-- ONE inherited actual compact Cauchy tuple supplies THAT SAME f,d,H,process,
selector and original sampler. The literal empirical quarter-bandwidth form at
the disconnected winner is consistent, and a NEW finite-row observable bootstrap
near maximizes the EXACT original reshape with that form fixed over resamples.
Sampling (9), conditional bootstrap (10), ANY measurable iid transfer, all old
calibrations/nonconstancy fields and totalized n0 are retained. No data-law,
Hn-consistency, near-max, process or limit outcome is supplied as a premise.
Cattaneo, Jansson and Nagasawa (2020), Theorem 1 and Step3, p.2210, Section4.1,
p.2212, and supplement MS/Corollary MS/Lemma MS(i), pp.14–18. -/
theorem exists_cauchyGaussianBootstrap_compact :
    ∃ (f : E2 → ℝ → ℝ) (d : E2 → ℝ),
      Measurable (Function.uncurry f) ∧ Measurable d ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, cauchyIndexKernel v =
        volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, d v =
        2 * fderiv ℝ (errorCDF cauchyErrorKernel v) (0, -⟪v, (0 : E2)⟫) (1, 0)) ∧
      Integrable (fun v : E2 ↦ (-(d v * f v 0)) • innerRankOne v) cauchyFeatureLaw ∧
      let H := -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
      H = (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) ∧
      (∀ s : E2, s ≠ 0 → 0 < H s s) ∧
      Integrable (fun v ↦ GaussianSkeleton.sourceBoundaryWeight f (0 : E2) v * ‖v‖)
        cauchyFeatureLaw ∧
      ∃ μ : Measure (Π n, weightedGlobalState (E := E2) n), IsProbabilityMeasure μ ∧
        ∃ F : (Π n, weightedGlobalState (E := E2) n) → C(E2, ℝ),
          Measurable F ∧ (∀ x, F x 0 = 0) ∧
          F =ᵐ[μ] weightedGlobalGlue ∧ μ.map F = μ.map weightedGlobalGlue ∧
          IsCenteredGaussianProcess (fun s x ↦ F x s) CauchySampling.cauchyGaussianCov μ ∧
          IsCenteredGaussianProcess (fun s x ↦ F x s)
            (fun s t ↦ msCov cauchyMsLaw f 0 s t) μ ∧
          (∀ (K : Set E2), IsCompact K →
            Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ) ∧
          IsTightMeasureSet {μ.map F} ∧
          (∀ (m : ℕ) (c : Fin m → E2), μ.map
            (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) : EuclideanSpace ℝ (Fin m))) =
              multivariateGaussian 0 (Matrix.of fun i j ↦ msCov cauchyMsLaw f 0 (c i) (c j))) ∧
          (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E2, |F x s| ≤ C * (1 + ‖s‖)) ∧
          (∀ x, Tendsto (fun s : E2 ↦ F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2))
            (cocompact E2) atBot) ∧
          (∀ x, ∃ s : E2, ∀ t : E2,
            F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) ≤
              F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
          (μ.map F).map (spatialProfileDilate 4) =
            (μ.map F).map (amplitudeProfileDilate 4) ∧
          (μ.map F).map (normalizedProfileDilate 4) = μ.map F ∧
          (μ.map F).map (anchoredProfileShift (msVecBasis 0)) = μ.map F ∧
          IsCenteredGaussianProcess (fun s x ↦ normalizedProfileDilate 4 (F x) s)
            CauchySampling.cauchyGaussianCov μ ∧
          IsCenteredGaussianProcess (fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s)
            CauchySampling.cauchyGaussianCov μ ∧
          (∀ h : E2, (μ.map F).map (anchoredProfileShift h) = μ.map F) ∧
          (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
            ∀ s : E2, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) ∧
          ∃ S : (Π n, weightedGlobalState (E := E2) n) → E2, Measurable S ∧
            (∀ᵐ x ∂μ, ∃! s : E2, ∀ t : E2,
              F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) ≤
                F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
            (∀ᵐ x ∂μ, ∀ t : E2, t ≠ S x →
              F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) <
                F x (S x) - ‖S x‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
            IsTightMeasureSet {μ.map S} ∧
          ∃ hatOld : ∀ n, (Fin n → Bool × ℝ × E2) → E2,
            (∀ n, Measurable (hatOld n)) ∧
            (∀ n x, hatOld n x ∈ closedBall (0 : E2) 1) ∧
            (∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
              (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
                (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hatOld n x) (x i) + ermBootTol n) ∧
            WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
              (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatOld n x) atTop (μ.map S) ∧
            (∀ (A : Type uCauchyBootstrapIid) [MeasurableSpace A]
              (ν : Measure A) [IsProbabilityMeasure ν]
              (X : ℕ → A → Bool × ℝ × E2) (_hXm : ∀ i, Measurable (X i))
              (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hatOld n (fun i ↦ X i x)))
                atTop (μ.map S)) ∧
            (0 < (canonLaw cauchyMsLaw)
              {x | 1 / 2 < ⟪msVecBasis 0, hatOld 1 (fun i ↦ x i)⟫} ∧
             0 < (canonLaw cauchyMsLaw)
              {x | ⟪msVecBasis 0, hatOld 1 (fun i ↦ x i)⟫ < -1 / 2}) ∧
          let q := (1 / 4 : ℝ) • msVecBasis 0
          let t := (2 : ℝ) • msVecBasis 0
          let GN := fun s x ↦ normalizedProfileDilate 4 (F x) s
          let GI := fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s
          (μ.map (fun x ↦ (WithLp.toLp 2 fun j : Fin 2 ↦ GN ((![q, t]) j) x :
            EuclideanSpace ℝ (Fin 2))) = multivariateGaussian 0
              (Matrix.of fun i j : Fin 2 ↦
                CauchySampling.cauchyGaussianCov ((![q, t]) i) ((![q, t]) j))) ∧
          (μ.map (fun x ↦ (WithLp.toLp 2 fun j : Fin 2 ↦ GI ((![q, t]) j) x :
            EuclideanSpace ℝ (Fin 2))) = multivariateGaussian 0
              (Matrix.of fun i j : Fin 2 ↦
                CauchySampling.cauchyGaussianCov ((![q, t]) i) ((![q, t]) j))) ∧
          (Var[GN q; μ] = 1 / (8 * Real.pi) ∧ Var[GN t; μ] = 1 / Real.pi ∧
            cov[GN q, GN t; μ] = 1 / (8 * Real.pi) ∧ 0 < cov[GN q, GN t; μ] ∧
            Var[GN q; μ] * Var[GN t; μ] - cov[GN q, GN t; μ] ^ 2 =
              7 / (64 * Real.pi ^ 2) ∧
            0 < Var[GN q; μ] * Var[GN t; μ] - cov[GN q, GN t; μ] ^ 2) ∧
          (Var[GI q; μ] = 1 / (8 * Real.pi) ∧ Var[GI t; μ] = 1 / Real.pi ∧
            cov[GI q, GI t; μ] = 1 / (8 * Real.pi) ∧ 0 < cov[GI q, GI t; μ] ∧
            Var[GI q; μ] * Var[GI t; μ] - cov[GI q, GI t; μ] ^ 2 =
              7 / (64 * Real.pi ^ 2) ∧
            0 < Var[GI q; μ] * Var[GI t; μ] - cov[GI q, GI t; μ] ^ 2) ∧
          IsCompact disconnectedTheta ∧ ball (0 : E2) 1 ⊆ disconnectedTheta ∧
          ¬Convex ℝ disconnectedTheta ∧
          ∃ hatNew : ∀ n, (Fin n → ZMS) → E2,
            hatNew = finiteWinner hatOld ∧ (∀ n, Measurable (hatNew n)) ∧
            (∀ n x, hatNew n x ∈ disconnectedTheta) ∧
            (∀ x : Fin 0 → ZMS, hatNew 0 x = hatOld 0 x) ∧
            (∀ (n : ℕ) x, ∀ θ ∈ disconnectedTheta,
              tiltedMean n x θ ≤ tiltedMean n x (hatNew n x) + ermBootTol n) ∧
            (∀ ε : ℝ, 0 < ε → Tendsto
              (fun n ↦ (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                {x | ∃ θ ∈ disconnectedTheta,
                  (n : ℝ)⁻¹ * ∑ i, msCritVec (hatNew n x) (x i) +
                    ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
                      (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) ∧
            WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
              (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n x) atTop (μ.map S) ∧
            (∀ (A : Type uCauchyBootstrapIid) [MeasurableSpace A]
              (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
              (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
              (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n (fun i ↦ X i x))
                atTop (μ.map S)) ∧
            (0 < (canonLaw cauchyMsLaw) {ω | hatNew 1 (fun i ↦ ω i) = remotePoint} ∧
             0 < (canonLaw cauchyMsLaw)
               {ω | hatNew 1 (fun i ↦ ω i) ∈ closedBall (0 : E2) 1}) ∧
            (∀ c : E2, ¬∀ᵐ ω ∂canonLaw cauchyMsLaw,
              hatNew 1 (fun i ↦ ω i) = c) ∧
            let Hn := cauchyFiniteKernelHessian hatNew
            (∀ n, Measurable (Hn n)) ∧
            (∀ x : Fin 0 → ZMS, Hn 0 x = 0) ∧
            (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
              (Measure.pi fun _ : Fin n ↦ cauchyMsLaw) {x | ε < ‖Hn n x - H‖})
              atTop (𝓝 0)) ∧
            ∃ boot : ∀ n, (Fin n → ZMS) → (Fin n → Fin n) → E2,
              (∀ n, Measurable (Function.uncurry (boot n))) ∧
              (∀ n x w, boot n x w ∈ disconnectedTheta) ∧
              (∀ n x w, ∀ θ ∈ disconnectedTheta,
                disconnectedTiltReshape hatNew Hn n x w θ ≤
                  disconnectedTiltReshape hatNew Hn n x w (boot n x w) + ermBootTol n) ∧
              (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
                ((Measure.pi fun _ : Fin n ↦ cauchyMsLaw).prod (efronMeasure n))
                {p : (Fin n → ZMS) × (Fin n → Fin n) | ∃ θ ∈ disconnectedTheta,
                  reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
                    (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hatNew n p.1) (Hn n p.1)
                    (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
                  reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
                    (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hatNew n p.1) (Hn n p.1) θ})
                atTop (𝓝 0)) ∧
              CondWeakConvOuterProb (canonLaw cauchyMsLaw)
                (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                  (boot n (fun i ↦ ω i) w - hatNew n (fun i ↦ ω i)))) atTop (μ.map S) ∧
              (∀ (A : Type uCauchyBootstrapIid) [MeasurableSpace A]
                (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
                (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
                (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
                CondWeakConvOuterProb ν
                  (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
                    (boot n (fun i ↦ X i ω) w - hatNew n (fun i ↦ X i ω))))
                  atTop (μ.map S)) ∧
              (∀ (x : Fin 0 → ZMS) (w : Fin 0 → Fin 0),
                (0 : ℝ) ^ (1 / 3 : ℝ) • (boot 0 x w - hatNew 0 x) = 0) := by
  have hOld :
    ∃ (f : E2 → ℝ → ℝ) (d : E2 → ℝ),
      Measurable (Function.uncurry f) ∧ Measurable d ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, cauchyIndexKernel v =
        volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, d v =
        2 * fderiv ℝ (errorCDF cauchyErrorKernel v) (0, -⟪v, (0 : E2)⟫) (1, 0)) ∧
      Integrable (fun v : E2 ↦ (-(d v * f v 0)) • innerRankOne v) cauchyFeatureLaw ∧
      let H := -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
      H = (Real.pi ^ 2)⁻¹ • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) ∧
      (∀ s : E2, s ≠ 0 → 0 < H s s) ∧
      Integrable (fun v ↦ GaussianSkeleton.sourceBoundaryWeight f (0 : E2) v * ‖v‖)
        cauchyFeatureLaw ∧
      ∃ μ : Measure (Π n, weightedGlobalState (E := E2) n), IsProbabilityMeasure μ ∧
        ∃ F : (Π n, weightedGlobalState (E := E2) n) → C(E2, ℝ),
          Measurable F ∧ (∀ x, F x 0 = 0) ∧
          F =ᵐ[μ] weightedGlobalGlue ∧ μ.map F = μ.map weightedGlobalGlue ∧
          IsCenteredGaussianProcess (fun s x ↦ F x s) CauchySampling.cauchyGaussianCov μ ∧
          IsCenteredGaussianProcess (fun s x ↦ F x s)
            (fun s t ↦ msCov cauchyMsLaw f 0 s t) μ ∧
          (∀ (K : Set E2), IsCompact K →
            Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ) ∧
          IsTightMeasureSet {μ.map F} ∧
          (∀ (m : ℕ) (c : Fin m → E2), μ.map
            (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) : EuclideanSpace ℝ (Fin m))) =
              multivariateGaussian 0 (Matrix.of fun i j ↦ msCov cauchyMsLaw f 0 (c i) (c j))) ∧
          (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E2, |F x s| ≤ C * (1 + ‖s‖)) ∧
          (∀ x, Tendsto (fun s : E2 ↦ F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2))
            (cocompact E2) atBot) ∧
          (∀ x, ∃ s : E2, ∀ t : E2,
            F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) ≤
              F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
          (μ.map F).map (spatialProfileDilate 4) =
            (μ.map F).map (amplitudeProfileDilate 4) ∧
          (μ.map F).map (normalizedProfileDilate 4) = μ.map F ∧
          (μ.map F).map (anchoredProfileShift (msVecBasis 0)) = μ.map F ∧
          IsCenteredGaussianProcess (fun s x ↦ normalizedProfileDilate 4 (F x) s)
            CauchySampling.cauchyGaussianCov μ ∧
          IsCenteredGaussianProcess (fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s)
            CauchySampling.cauchyGaussianCov μ ∧
          (∀ h : E2, (μ.map F).map (anchoredProfileShift h) = μ.map F) ∧
          (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
            ∀ s : E2, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) ∧
          ∃ S : (Π n, weightedGlobalState (E := E2) n) → E2, Measurable S ∧
            (∀ᵐ x ∂μ, ∃! s : E2, ∀ t : E2,
              F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) ≤
                F x s - ‖s‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
            (∀ᵐ x ∂μ, ∀ t : E2, t ≠ S x →
              F x t - ‖t‖ ^ 2 / (2 * Real.pi ^ 2) <
                F x (S x) - ‖S x‖ ^ 2 / (2 * Real.pi ^ 2)) ∧
            IsTightMeasureSet {μ.map S} ∧
          ∃ hatOld : ∀ n, (Fin n → Bool × ℝ × E2) → E2,
            (∀ n, Measurable (hatOld n)) ∧
            (∀ n x, hatOld n x ∈ closedBall (0 : E2) 1) ∧
            (∀ (n : ℕ) x, ∀ θ ∈ closedBall (0 : E2) 1,
              (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 θ (x i) ≤
                (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit 0 (hatOld n x) (x i) + ermBootTol n) ∧
            WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
              (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatOld n x) atTop (μ.map S) ∧
            (∀ (A : Type uCauchyBootstrapIid) [MeasurableSpace A]
              (ν : Measure A) [IsProbabilityMeasure ν]
              (X : ℕ → A → Bool × ℝ × E2) (_hXm : ∀ i, Measurable (X i))
              (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hatOld n (fun i ↦ X i x)))
                atTop (μ.map S)) ∧
            (0 < (canonLaw cauchyMsLaw)
              {x | 1 / 2 < ⟪msVecBasis 0, hatOld 1 (fun i ↦ x i)⟫} ∧
             0 < (canonLaw cauchyMsLaw)
              {x | ⟪msVecBasis 0, hatOld 1 (fun i ↦ x i)⟫ < -1 / 2}) ∧
          let q := (1 / 4 : ℝ) • msVecBasis 0
          let t := (2 : ℝ) • msVecBasis 0
          let GN := fun s x ↦ normalizedProfileDilate 4 (F x) s
          let GI := fun s x ↦ anchoredProfileShift (msVecBasis 0) (F x) s
          (μ.map (fun x ↦ (WithLp.toLp 2 fun j : Fin 2 ↦ GN ((![q, t]) j) x :
            EuclideanSpace ℝ (Fin 2))) = multivariateGaussian 0
              (Matrix.of fun i j : Fin 2 ↦
                CauchySampling.cauchyGaussianCov ((![q, t]) i) ((![q, t]) j))) ∧
          (μ.map (fun x ↦ (WithLp.toLp 2 fun j : Fin 2 ↦ GI ((![q, t]) j) x :
            EuclideanSpace ℝ (Fin 2))) = multivariateGaussian 0
              (Matrix.of fun i j : Fin 2 ↦
                CauchySampling.cauchyGaussianCov ((![q, t]) i) ((![q, t]) j))) ∧
          (Var[GN q; μ] = 1 / (8 * Real.pi) ∧ Var[GN t; μ] = 1 / Real.pi ∧
            cov[GN q, GN t; μ] = 1 / (8 * Real.pi) ∧ 0 < cov[GN q, GN t; μ] ∧
            Var[GN q; μ] * Var[GN t; μ] - cov[GN q, GN t; μ] ^ 2 =
              7 / (64 * Real.pi ^ 2) ∧
            0 < Var[GN q; μ] * Var[GN t; μ] - cov[GN q, GN t; μ] ^ 2) ∧
          (Var[GI q; μ] = 1 / (8 * Real.pi) ∧ Var[GI t; μ] = 1 / Real.pi ∧
            cov[GI q, GI t; μ] = 1 / (8 * Real.pi) ∧ 0 < cov[GI q, GI t; μ] ∧
            Var[GI q; μ] * Var[GI t; μ] - cov[GI q, GI t; μ] ^ 2 =
              7 / (64 * Real.pi ^ 2) ∧
            0 < Var[GI q; μ] * Var[GI t; μ] - cov[GI q, GI t; μ] ^ 2) ∧
          IsCompact disconnectedTheta ∧ ball (0 : E2) 1 ⊆ disconnectedTheta ∧
          ¬Convex ℝ disconnectedTheta ∧
          ∃ hatNew : ∀ n, (Fin n → ZMS) → E2,
            hatNew = finiteWinner hatOld ∧ (∀ n, Measurable (hatNew n)) ∧
            (∀ n x, hatNew n x ∈ disconnectedTheta) ∧
            (∀ x : Fin 0 → ZMS, hatNew 0 x = hatOld 0 x) ∧
            (∀ (n : ℕ) x, ∀ θ ∈ disconnectedTheta,
              tiltedMean n x θ ≤ tiltedMean n x (hatNew n x) + ermBootTol n) ∧
            (∀ ε : ℝ, 0 < ε → Tendsto
              (fun n ↦ (Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
                {x | ∃ θ ∈ disconnectedTheta,
                  (n : ℝ)⁻¹ * ∑ i, msCritVec (hatNew n x) (x i) +
                    ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
                      (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) ∧
            WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyMsLaw)
              (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n x) atTop (μ.map S) ∧
            (∀ (A : Type uCauchyBootstrapIid) [MeasurableSpace A]
              (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
              (_hXm : ∀ i, Measurable (X i)) (_hInd : iIndepFun X ν)
              (_hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw),
              WeakConv (fun _ : ℕ ↦ ν)
                (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • hatNew n (fun i ↦ X i x))
                atTop (μ.map S)) ∧
            (0 < (canonLaw cauchyMsLaw) {ω | hatNew 1 (fun i ↦ ω i) = remotePoint} ∧
             0 < (canonLaw cauchyMsLaw)
               {ω | hatNew 1 (fun i ↦ ω i) ∈ closedBall (0 : E2) 1}) ∧
            (∀ c : E2, ¬∀ᵐ ω ∂canonLaw cauchyMsLaw,
              hatNew 1 (fun i ↦ ω i) = c) :=
    CauchyEstimatorCompact.exists_cauchyGaussianEstimator_compact
  obtain ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD, hW,
    μ, hμ, F, hFm, hF0, he, hLaw, hGC, hGD, hM, hT, hFD, hAff, hDown, hMax,
    hA4, hN4, hI0, hGN, hGI, hAllI, hSub, S, hSm, hUnique, hStrict, hST,
    hatOld, hOldm, hOldΘ, hOldMax, hOldWeak, hOldAny, hOldNonconstant,
    hGNpair, hGIpair, hGNstats, hGIstats, hΘcompact, hΘinterior, hΘnotConvex,
    hatNew, hWinner, hNewm, hNewΘ, hNew0, hNewMax, hNewNear, hNewWeak,
    hNewAny, hNewEvents, hNewNotConstant⟩ := hOld
  let _ := hμ
  let H : Bilin := -indexHess cauchyFeatureLaw (fun v (_ : ℝ) ↦ d v * f v 0) 0
  have hHtyped : H = ((Real.pi ^ 2)⁻¹ • (innerSL ℝ : Bilin) : Bilin) := hH
  let Hn : ∀ n, (Fin n → ZMS) → Bilin := cauchyFiniteKernelHessian hatNew
  have hHnm : ∀ n, Measurable (Hn n) := measurable_cauchyFiniteKernelHessian hatNew hNewm
  have hHnI := tendsto_disconnected_finiteKernelHessian hatOld hatNew
    hOldΘ hOldMax hWinner hNewm hNewΘ hNewNear
  have hHn : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ cauchyMsLaw) {x | ε < ‖Hn n x - H‖}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [Hn, hHtyped] using hHnI ε hε
  obtain ⟨boot, hbootm, hbootΘ, hbootMax⟩ :=
    exists_disconnected_tilted_bootstrap hatNew hNewm hNewΘ Hn hHnm
  have hnearB := original_joint_nearmax_of_disconnected_tilted hatNew Hn boot hbootMax
  have hCanonical : CondWeakConvOuterProb (canonLaw cauchyMsLaw)
      (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
        (boot n (fun i ↦ ω i) w - hatNew n (fun i ↦ ω i)))) atTop (μ.map S) :=
    conditional_limit_retained_cauchy μ f hcanon H hHtyped hPD F hFm hGD S hSm hStrict
      hatNew hNewm hNewΘ hNewNear Hn hHnm hHnI boot hbootm hbootΘ hnearB
      (canonLaw cauchyMsLaw) (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i)
      cauchy_prefix_law
  have hAnyConditional (A : Type uCauchyBootstrapIid) [MeasurableSpace A]
      (ν : Measure A) [IsProbabilityMeasure ν] (X : ℕ → A → ZMS)
      (hXm : ∀ i, Measurable (X i)) (hInd : iIndepFun X ν)
      (hXLaw : ∀ i, ν.map (X i) = cauchyMsLaw) :
      CondWeakConvOuterProb ν
        (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
          (boot n (fun i ↦ X i ω) w - hatNew n (fun i ↦ X i ω)))) atTop (μ.map S) :=
    conditional_limit_retained_cauchy μ f hcanon H hHtyped hPD F hFm hGD S hSm hStrict
      hatNew hNewm hNewΘ hNewNear Hn hHnm hHnI boot hbootm hbootΘ hnearB ν X hXm
      (fun n ↦ EmpiricalProcess.map_sample_eq_pi hXm hInd hXLaw n)
  have hZero (x : Fin 0 → ZMS) (w : Fin 0 → Fin 0) :
      (0 : ℝ) ^ (1 / 3 : ℝ) • (boot 0 x w - hatNew 0 x) = 0 := by
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_smul]
  exact ⟨f, d, hfm, hdm, hcanon, hden, hdcanon, hOp, hH, hPD, hW,
    μ, hμ, F, hFm, hF0, he, hLaw, hGC, hGD, hM, hT, hFD, hAff, hDown, hMax,
    hA4, hN4, hI0, hGN, hGI, hAllI, hSub, S, hSm, hUnique, hStrict, hST,
    hatOld, hOldm, hOldΘ, hOldMax, hOldWeak, hOldAny, hOldNonconstant,
    hGNpair, hGIpair, hGNstats, hGIstats, hΘcompact, hΘinterior, hΘnotConvex,
    hatNew, hWinner, hNewm, hNewΘ, hNew0, hNewMax, hNewNear, hNewWeak,
    hNewAny, hNewEvents, hNewNotConstant, hHnm,
    disconnected_finiteKernelHessian_zero hatNew, hHn, boot, hbootm, hbootΘ, hbootMax,
    hnearB, hCanonical, hAnyConditional, hZero⟩

end EmpiricalProcess.CubeRoot.CauchyBootstrapCompact
