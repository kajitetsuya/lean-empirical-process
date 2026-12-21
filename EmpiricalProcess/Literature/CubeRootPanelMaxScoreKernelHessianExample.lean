/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootPanelMaxScoreKernelHessian
import EmpiricalProcess.Literature.CubeRootPanelMaxScoreExample

/-!
# Cattaneo, Jansson and Nagasawa (2020): `H̃ₙ^PMS` in a concrete panel model

Non-vacuity of `tendstoOuterProb_pmsKernelHess` and
`condWeakConvOuterProb_pmsBootstrap_argmax_pmsKernelHess` for the panel law `pmsExample`
(`d = 2`, `θ₀ = −(b₀ + b₁)/2` with `b₀, b₁` the standard basis `msVecBasis` of `ℝ²`, `y = 0`
with probability `1/2`, `E[y | x₁, x₂] = x₁ − 1/2`, and `x₂ ∈ {b₀, b₁}`).
The kernel derivative is the biweight `biweightDeriv` with `K̄ = biweightLip`, and the bandwidth
is `hₙ = n^{−1/16}`. The signed conditional density of `y` is `κ_PMS(v, t) = t − 1/2` on
`[0, 1]`, with `κ′ ≡ 1`, so that `H_PMS = ½ I` (`indexHess_pmsExample`).

## Main declarations

* `tendstoOuterProb_pmsKernelHess_pmsExample`: `H̃ₙ^PMS(θ₀) →_P H_PMS`.
* `condWeakConvOuterProb_pmsExample_bootstrap_argmax_pmsKernelHess`: display (10) with the
  feasible `H̃ₙ^PMS(θ̂ₙ)` and measurable near maximizers, with no hypotheses.

## Literature input

None.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

section Example

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The law of `x₂` under `pmsExample` is that under `msVecExample`. -/
theorem map_pmsX2_pmsExample :
    pmsExample.map pmsX2 = msVecExample.map fun z : Bool × ℝ × E2 => z.2.2 := by
  have hφ := measurable_indexPt (E := E2) measurable_pmsX1 measurable_pmsX2
  have hx22 : Measurable fun p : Bool × ℝ × E2 => p.2.2 := measurable_snd.comp measurable_snd
  have e1 : (pmsX2 : Bool × Bool × ℝ × E2 → E2) = (fun p : Bool × ℝ × E2 => p.2.2) ∘
      indexPt pmsX1 pmsX2 := rfl
  rw [e1, ← Measure.map_map hx22 hφ, map_regressors_pmsExample,
    Measure.map_map hx22 (measurable_const.prodMk measurable_snd)]
  rfl

/-- The signed conditional density `κ_PMS(v, t) = E[y | x₁ = t, x₂ = v] f(v, t) = (t − 1/2)` on
`[0, 1]` (half the maximum score density `msVecSignedDensity`). -/
noncomputable def pmsExampleSignedDensity (v : E2) (t : ℝ) : ℝ := 2⁻¹ * msVecSignedDensity v t

theorem measurable_pmsExampleSignedDensity :
    Measurable (Function.uncurry pmsExampleSignedDensity) :=
  measurable_msVecSignedDensity.const_mul _

/-- **The signed conditional density of the panel model**:
`E[y g(x₂, x₁)] = E ∫ g(x₂, t) κ(x₂, t) dt` for `κ = pmsExampleSignedDensity`. -/
theorem hasSignedIndexDensity_pmsExample :
    HasSignedIndexDensity pmsExample pmsY pmsX1 pmsX2 pmsExampleSignedDensity := by
  intro g hg hg1
  have hgm : Measurable fun z : Bool × Bool × ℝ × E2 => pmsY z * g (pmsX2 z, pmsX1 z) :=
    measurable_pmsY.mul (hg.comp (measurable_pmsX2.prodMk measurable_pmsX1))
  rw [integral_pmsExample hgm (C := 1) fun z => by
    rw [abs_mul]
    calc |pmsY z| * |g (pmsX2 z, pmsX1 z)| ≤ 1 * 1 :=
          mul_le_mul (abs_pmsY_le_one z) (hg1 _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1]
  simp only [pmsY_pmsSwitch, pmsY_pmsStay, zero_mul, integral_zero, mul_zero, add_zero]
  have hms := hasSignedIndexDensity_msVecExample g hg hg1
  simp only [pmsSwitch, pmsX1, pmsX2] at hms ⊢
  rw [hms]
  have hΦ : Measurable fun v : E2 => ∫ t, g (v, t) * pmsExampleSignedDensity v t :=
    ((hg.mul measurable_pmsExampleSignedDensity).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))).measurable
  have hx22 : Measurable fun p : Bool × ℝ × E2 => p.2.2 := measurable_snd.comp measurable_snd
  have e := integral_map (μ := pmsExample) measurable_pmsX2.aemeasurable hΦ.aestronglyMeasurable
  rw [map_pmsX2_pmsExample, integral_map hx22.aemeasurable hΦ.aestronglyMeasurable] at e
  simp only [pmsX2] at e
  rw [← e, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [pmsExampleSignedDensity]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  ring

theorem integrable_norm_pmsX2_pow_four_pmsExample :
    Integrable (fun z : Bool × Bool × ℝ × E2 => ‖pmsX2 z‖ ^ 4) pmsExample := by
  have hm : Measurable fun v : E2 => ‖v‖ ^ 4 := continuous_norm.measurable.pow_const 4
  have hx22 : Measurable fun p : Bool × ℝ × E2 => p.2.2 := measurable_snd.comp measurable_snd
  have h := (integrable_map_measure (μ := pmsExample) hm.aestronglyMeasurable
    measurable_pmsX2.aemeasurable).1
  refine h ?_
  rw [map_pmsX2_pmsExample]
  exact (integrable_map_measure hm.aestronglyMeasurable hx22.aemeasurable).2
    integrable_norm_x2_pow_four_msVecExample

/-- The band conditions for `κ_PMS`: on the band `|t + ⟪v, θ₀⟫| < ‖v‖/2` around the index,
`κ_PMS(v, ·)` has derivative `1` (half the maximum score derivative `2`). -/
theorem pmsExample_band :
    (∀ᵐ v ∂(pmsExample.map pmsX2), ∀ t, |t + ⟪v, msVecTheta0⟫| < 2⁻¹ * ‖v‖ →
      HasDerivAt (pmsExampleSignedDensity v) 1 t) ∧
    (∀ᵐ v ∂(pmsExample.map pmsX2), ∀ t, |t + ⟪v, msVecTheta0⟫| < 2⁻¹ * ‖v‖ →
      |(fun (_ : E2) (_ : ℝ) => (1 : ℝ)) v t| ≤ 1) := by
  have hreg := indexRegular_msVecExample
  rw [map_pmsX2_pmsExample]
  refine ⟨?_, Eventually.of_forall fun v t _ => by norm_num⟩
  filter_upwards [hreg.hasDerivAt] with v hv t ht
  have := (hv t ht).const_mul (2⁻¹ : ℝ)
  rw [show (2⁻¹ : ℝ) * 2 = 1 by norm_num] at this
  exact this

/-- **Non-vacuity of the panel maximum score Hessian estimator** (`tendstoOuterProb_pmsKernelHess`):
for the panel law `pmsExample` (`d = 2`; `y = 0` with probability `1/2`, `E[y | x] = x₁ − 1/2`,
`θ₀ = −(b₀ + b₁)/2` with `bⱼ = msVecBasis j`), the biweight kernel derivative `biweightDeriv`
with `K̄ = biweightLip`, the
bandwidth `hₙ = n^{−1/16}` and the estimator `θ̂ₙ = θ₀`, every hypothesis holds and
`H̃ₙ^PMS →_P H_PMS = −indexHess Q κ′ θ₀` with `κ′ ≡ 1`; here `H_PMS(s, s) = ½‖s‖²`
(`indexHess_pmsExample`), half the maximum score Hessian. The data are the coordinates of the
canonical i.i.d. sequence. -/
theorem tendstoOuterProb_pmsKernelHess_pmsExample :
    TendstoOuterProb (Measure.infinitePi fun _ : ℕ => pmsExample)
      (fun n ω => pmsKernelHess biweightDeriv (msExampleBandwidth n) msVecTheta0
        fun i : Fin n => ω i) atTop
      fun _ => -indexHess (pmsExample.map pmsX2) (fun _ _ => 1) msVecTheta0 := by
  have hrh := tendsto_msExampleBandwidth_rate
  obtain ⟨hderiv, hbound'⟩ := pmsExample_band
  exact tendstoOuterProb_pmsKernelHess pmsExample hasMsCondDensity_pmsExample zero_le_one
    msVecDensity_le_one integrable_norm_pmsX2_pow_four_pmsExample
    (by norm_num : (0 : ℝ) < 2⁻¹) hasSignedIndexDensity_pmsExample
    measurable_pmsExampleSignedDensity measurable_const (Bκ := 1) (fun v t => by
      simp only [pmsExampleSignedDensity, abs_mul]
      have := abs_msVecSignedDensity_le v t
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      linarith)
    hderiv hbound'
    integrable_biweightDeriv integrable_mul_biweightDeriv integrable_biweightDeriv_sq
    integral_biweightDeriv integral_mul_biweightDeriv abs_biweightDeriv_sub_le
    continuous_biweightLip.measurable integrable_biweightLip_sq msExampleBandwidth_pos
    tendsto_msExampleBandwidth
    (tendsto_natCast_mul_pow_three_of_rpow msExampleBandwidth_pos tendsto_msExampleBandwidth hrh)
    hrh (fun i => measurable_pi_apply i) (fun n => Measure.map_infinitePi_fin_eq_pi pmsExample n)
    (θhat := fun _ _ => msVecTheta0)
    (fun ε hε => ⟨0, Eventually.of_forall fun n => by simp⟩)

/-- `H_PMS(s, s) = ½‖s‖²` for the panel model: the limit in
`tendstoOuterProb_pmsKernelHess_pmsExample` is half the identity. -/
theorem indexHess_pmsExample (s : E2) :
    indexHess (pmsExample.map pmsX2) (fun _ _ => 1) msVecTheta0 s s = -(2⁻¹ * ‖s‖ ^ 2) := by
  have h2 := indexHess_msVecExample s
  rw [map_pmsX2_pmsExample]
  have e : (fun (_ : E2) (_ : ℝ) => (1 : ℝ)) = fun v t => 2⁻¹ * (fun (_ : E2) (_ : ℝ) =>
      (2 : ℝ)) v t := by funext v t; norm_num
  rw [e]
  unfold indexHess at h2 ⊢
  simp only [neg_mul_eq_mul_neg, ← smul_smul] at h2 ⊢
  rw [integral_smul, smul_apply, smul_apply, h2, smul_eq_mul]

/-- **The regularity of `κ_PMS`**: `IndexRegular` with `η = 1/2`, `B = B′ = 1` and `κ′ ≡ 1`
(half the maximum score regularity `indexRegular_msVecExample`). -/
theorem indexRegular_pmsExample :
    IndexRegular (pmsExample.map pmsX2) pmsExampleSignedDensity (fun _ _ => 1) msVecTheta0
      2⁻¹ 1 1 := by
  have hreg := indexRegular_msVecExample
  obtain ⟨hderiv, -⟩ := pmsExample_band
  rw [map_pmsX2_pmsExample] at hderiv ⊢
  refine ⟨measurable_pmsExampleSignedDensity, measurable_const, ?_, ?_, hderiv, ?_,
    Eventually.of_forall fun v t _ => by norm_num, hreg.moment⟩
  · filter_upwards [hreg.integrable] with v hv
    exact hv.const_mul _
  · refine (hreg.integrable_abs.const_mul 2⁻¹).congr (Eventually.of_forall fun v => ?_)
    simp only [pmsExampleSignedDensity, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    exact (integral_const_mul _ _).symm
  · refine Eventually.of_forall fun v t _ => ?_
    simp only [pmsExampleSignedDensity, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    have := abs_msVecSignedDensity_le v t
    linarith

/-- **Theorem 1, display (10), for the panel maximum score estimator with the feasible kernel
Hessian estimator in the concrete model with `d = 2`, with no hypotheses** (non-vacuity of
`condWeakConvOuterProb_pmsBootstrap_argmax_pmsKernelHess`): for `pmsExample`,
`Θ = {‖θ − θ₀‖ ≤ 1/2}`, `θ₀ = −(b₀ + b₁)/2` with `bⱼ = msVecBasis j` the standard basis of
`ℝ²`, the canonical i.i.d. data `Xᵢ(ω) = ωᵢ` under
`pmsExample^∞`, the biweight kernel derivative and the bandwidth `hₙ = n^{−1/16}`, with
`H̃ₙ = H̃ₙ^PMS(θ̂ₙ)` (`pmsKernelHess`), there are measurable `θ̂ₙ ∈ Θ` and jointly measurable
`θ̃*ₙ ∈ Θ` maximizing the paper's sample criterion and reshaped bootstrap criterion up to
`o_P(n^{−2/3})`, a probability space `(Ω', P')`, a centred Gaussian process `G₀` with covariance
`C_PMS(s, t) = ∑ⱼ K_{1/4}(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)`, where `K_{1/4} = twoSidedBrownianCov 4⁻¹` is the
covariance of two-sided Brownian motion with scale `1/4`, every path continuous, and a
measurable `ŝ`, almost
surely the unique maximizer of `G₀(s) − ¼‖s‖²`, such that `n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P ŝ`
conditionally on the data. The near maximizers are measurable selections over countably many
candidates for the tilted criteria, as in `condWeakConvOuterProb_pmsExample_bootstrap_argmax`. -/
theorem condWeakConvOuterProb_pmsExample_bootstrap_argmax_pmsKernelHess :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → E2 → ℝ) (sl : Ω' → E2)
      (θhat : ℕ → (ℕ → Bool × Bool × ℝ × E2) → E2)
      (θt : ∀ n, (ℕ → Bool × Bool × ℝ × E2) → (Fin n → Fin n) → E2),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s)
        (fun s t => ∑ j : Fin 2, twoSidedBrownianCov 4⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫)
        P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - ‖s‖ ^ 2 / 4 < G0 ω (sl ω) - ‖sl ω‖ ^ 2 / 4) ∧
      (∀ n, Measurable (θhat n)) ∧ (∀ n, Measurable (Function.uncurry (θt n))) ∧
      (∀ n ω, θhat n ω ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ n ω v, θt n ω v ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => pmsExample)
        {ω | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          (n : ℝ)⁻¹ * ∑ i : Fin n, pmsCrit (θhat n ω) (ω i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, pmsCrit θ (ω i)})
        atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
        ((Measure.infinitePi fun _ : ℕ => pmsExample).prod (efronMeasure n))
        {p | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          reshape (sampleMean (fun z θ => pmsCrit θ z) (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => pmsCrit θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
            (pmsKernelHess biweightDeriv (msExampleBandwidth n) (θhat n p.1)
              fun i : Fin n => p.1 i) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          reshape (sampleMean (fun z θ => pmsCrit θ z) (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => pmsCrit θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
            (pmsKernelHess biweightDeriv (msExampleBandwidth n) (θhat n p.1)
              fun i : Fin n => p.1 i) θ}) atTop (𝓝 0)) ∧
      CondWeakConvOuterProb (Measure.infinitePi fun _ : ℕ => pmsExample)
        (fun n ω => (efronMeasure n).map fun v =>
          (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω v - θhat n ω)) atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, sl, hP', hG0m, hG0c, hG0, hslm, hsl⟩ := exists_pmsLimit
  set θ0 := msVecTheta0
  set Θ : Set E2 := closedBall θ0 2⁻¹
  set Z := Bool × Bool × ℝ × E2
  set μ : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ => pmsExample with hμdef
  set Ht : ∀ n, (ℕ → Z) → E2 → E2 →L[ℝ] E2 →L[ℝ] ℝ := fun n ω θ =>
    pmsKernelHess biweightDeriv (msExampleBandwidth n) θ fun i : Fin n => ω i with hHt
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  have hΘc : Convex ℝ Θ := convex_closedBall θ0 2⁻¹
  have hball : ball θ0 2⁻¹ ⊆ Θ := ball_subset_closedBall
  have hnull : ∀ θ : E2, pmsExample {z | pmsX1 z + ⟪pmsX2 z, θ⟫ = 0} = 0 :=
    measure_index_eq_zero measurable_pmsX1 measurable_pmsX2 hasMsCondDensity_pmsExample
      msVecDensity_le_one
  have hX : ∀ i, Measurable fun ω : ℕ → Z => ω i := fun i => measurable_pi_apply i
  have hlawn : ∀ n, μ.map (fun (ω : ℕ → Z) (i : Fin n) => ω i) =
      Measure.pi fun _ => pmsExample :=
    fun n => Measure.map_infinitePi_fin_eq_pi pmsExample n
  set m : E2 → Z → ℝ := indexTiltCrit pmsY pmsX1 pmsX2 θ0 with hmdef
  have hm : ∀ θ, Measurable (m θ) :=
    measurable_indexTiltCrit measurable_pmsY measurable_pmsX1 measurable_pmsX2 θ0
  have hmb : ∀ θ z, |m θ z| ≤ 1 := fun θ z =>
    (abs_indexTiltCrit_le _ _ _ θ0 θ z).trans (abs_pmsY_le_one z)
  obtain ⟨d, hdΘ, hdapprox⟩ := exists_indexTilt_candidates pmsY pmsX1 pmsX2 θ0 hΘc hη hball
  have hdist : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ‖θ - θ'‖ ≤ 1 := fun θ hθ θ' hθ' => by
    rw [← dist_eq_norm]
    have := dist_triangle_right θ θ' θ0
    rw [mem_closedBall] at hθ hθ'
    linarith
  -- the tilted sample criterion and a measurable near maximizer
  have hsel1 : ∀ n : ℕ, ∃ g : (ℕ → Z) → E2, Measurable g ∧ (∀ ω, g ω ∈ Θ) ∧
      ∀ ω, ∀ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i : Fin n, m θ (ω i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, m (g ω) (ω i) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d k)
      (f := fun (ω : ℕ → Z) θ => (n : ℝ)⁻¹ * ∑ i : Fin n, m θ (ω i))
      (fun k => measurable_const) (fun k _ => hdΘ k) (fun k => ?_) (fun ω θ hθ τ hτ => ?_)
      (fun ω => ⟨1, ?_⟩) (ermBootTol_pos n)
    · exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
        (hm (d k)).comp (measurable_pi_apply (i : ℕ)))
    · obtain ⟨u, -, hu⟩ := hdapprox θ hθ
      obtain ⟨j, hj⟩ := (eventually_all.2 fun i : Fin n => hu (ω i)).exists
      refine ⟨u j, ?_⟩
      simp only [hmdef, hj]
      linarith
    · rintro _ ⟨k, rfl⟩
      exact (le_abs_self _).trans (abs_inv_mul_sum_le_one (hmb (d k)) fun i : Fin n => ω i)
  choose θhat hθhatm hθhatΘ hθhatmax using hsel1
  -- the tilted reshaped bootstrap criterion with `H̃ₙ^PMS` and a measurable near maximizer
  have hboot : ∀ n (j : Fin n), Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => p.1 (p.2 j) :=
    fun n j => measurable_from_prod_countable_left fun w => by
      exact measurable_pi_apply ((w j : Fin n) : ℕ)
  have hKdm : Measurable biweightDeriv := continuous_biweightDeriv.measurable
  have hqm : ∀ n k, Measurable fun p : (ℕ → Z) × (Fin n → Fin n) =>
      quadDrift (θhat n p.1) (Ht n p.1 (θhat n p.1)) (d k) := by
    intro n k
    have hθm : Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => θhat n p.1 :=
      (hθhatm n).comp measurable_fst
    have hzi : ∀ i : Fin n, Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => p.1 i :=
      fun i => (measurable_pi_apply (i : ℕ)).comp measurable_fst
    have hWm : ∀ i : Fin n, Measurable fun p : (ℕ → Z) × (Fin n → Fin n) =>
        indexKernelWeight pmsY pmsX1 pmsX2 biweightDeriv (msExampleBandwidth n) (θhat n p.1)
          (p.1 i) := fun i => by
      have hin : Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => ⟪pmsX2 (p.1 i), θhat n p.1⟫ :=
        (continuous_inner : Continuous fun q : E2 × E2 => ⟪q.1, q.2⟫).measurable.comp
          ((measurable_pmsX2.comp (hzi i)).prodMk hθm)
      unfold indexKernelWeight
      exact (measurable_pmsY.comp (hzi i)).mul ((hKdm.comp
        (((measurable_pmsX1.comp (hzi i)).add hin).div_const _)).div_const _)
    have hIm : ∀ i : Fin n, Measurable fun p : (ℕ → Z) × (Fin n → Fin n) =>
        ⟪pmsX2 (p.1 i), d k - θhat n p.1⟫ := fun i =>
      (continuous_inner : Continuous fun q : E2 × E2 => ⟪q.1, q.2⟫).measurable.comp
        ((measurable_pmsX2.comp (hzi i)).prodMk (measurable_const.sub hθm))
    simp only [quadDrift, hHt, pmsKernelHess, indexKernelHess_apply]
    exact measurable_const.mul (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
      (hWm i).mul ((hIm i).mul (hIm i)))).neg
  have hsel2 : ∀ n : ℕ, ∃ g : (ℕ → Z) × (Fin n → Fin n) → E2, Measurable g ∧ (∀ p, g p ∈ Θ) ∧
      ∀ p, ∀ θ ∈ Θ,
        reshape (sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => m θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (Ht n p.1 (θhat n p.1)) θ ≤
        reshape (sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => m θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (Ht n p.1 (θhat n p.1)) (g p) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d k)
      (f := fun (p : (ℕ → Z) × (Fin n → Fin n)) θ =>
        reshape (sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => m θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          (Ht n p.1 (θhat n p.1)) θ)
      (fun k => measurable_const) (fun k _ => hdΘ k) (fun k => ?_) (fun p θ hθ τ hτ => ?_)
      (fun p => ⟨2 + ‖Ht n p.1 (θhat n p.1)‖ / 2, ?_⟩) (ermBootTol_pos n)
    · simp only [reshape, sampleMean]
      exact ((measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        (hm (d k)).comp (hboot n j))).sub
        (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          (hm (d k)).comp ((measurable_pi_apply _).comp measurable_fst)))).add (hqm n k)
    · obtain ⟨u, hut, hu⟩ := hdapprox θ hθ
      have hev : ∀ᶠ j in atTop, (∀ i : Fin n, m (d (u j)) (p.1 (p.2 i)) =
          m θ (p.1 (p.2 i))) ∧ ∀ i : Fin n, m (d (u j)) (p.1 i) = m θ (p.1 i) :=
        (eventually_all.2 fun i => hu _).and (eventually_all.2 fun i => hu _)
      have hcq : Continuous fun θ' : E2 =>
          quadDrift (θhat n p.1) (Ht n p.1 (θhat n p.1)) θ' := by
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
      have h1 := (le_abs_self _).trans (abs_inv_mul_sum_le_one (hmb (d k))
        fun j : Fin n => p.1 (p.2 j))
      have h2 := neg_abs_le ((n : ℝ)⁻¹ * ∑ i : Fin n, m (d k) (p.1 i))
      have h3 := abs_inv_mul_sum_le_one (hmb (d k)) fun i : Fin n => p.1 i
      have h4 := (le_abs_self _).trans (abs_quadDrift_le (θhat n p.1) (d k)
        (Ht n p.1 (θhat n p.1)) (hdist _ (hdΘ k) _ (hθhatΘ n p.1)))
      linarith
  choose g hgm hgΘ hgmax using hsel2
  set θt : ∀ n, (ℕ → Z) → (Fin n → Fin n) → E2 := fun n ω v => g n (ω, v) with hθtdef
  -- near maximization of the tilted criteria, then of the paper's criteria
  have hnearT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit pmsY pmsX1 pmsX2 θ0 (θhat n ω) (ω i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit pmsY pmsX1 pmsX2 θ0 θ (ω i)})
      atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le hε] with n hn
    symm
    refine measure_mono_null (fun ω ⟨θ, hθ, hlt⟩ => ?_) measure_empty
    have := hθhatmax n ω θ hθ
    simp only [hmdef] at this
    linarith
  have hnearbT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => indexTiltCrit pmsY pmsX1 pmsX2 θ0 θ z)
          (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => indexTiltCrit pmsY pmsX1 pmsX2 θ0 θ z)
            (fun i : Fin n => p.1 i)) (θhat n p.1) (Ht n p.1 (θhat n p.1)) (θt n p.1 p.2) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => indexTiltCrit pmsY pmsX1 pmsX2 θ0 θ z)
          (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => indexTiltCrit pmsY pmsX1 pmsX2 θ0 θ z)
            (fun i : Fin n => p.1 i)) (θhat n p.1) (Ht n p.1 (θhat n p.1)) θ})
      atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le hε] with n hn
    symm
    refine measure_mono_null (fun p ⟨θ, hθ, hlt⟩ => ?_) measure_empty
    have := hgmax n p θ hθ
    simp only [hθtdef] at hlt
    simp only [hmdef] at this
    linarith
  have hnear := (tendsto_near_indexTilt_iff_indexCrit_iid (μ := μ) (P := pmsExample)
    measurable_pmsX1 measurable_pmsX2 abs_pmsY_le_one hnull θ0 (Θ := Θ)
    (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat)).2 hnearT
  have hnearb := (tendsto_near_reshape_indexTilt_iff_indexCrit (μ := μ) (P := pmsExample)
    measurable_pmsX1 measurable_pmsX2 abs_pmsY_le_one hnull θ0 (Θ := Θ)
    (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat)
    (Ht := fun n ω => Ht n ω (θhat n ω)) (θt := θt)).2 hnearbT
  refine ⟨Ω', inferInstance, P', G0, sl, θhat, θt, hP', hG0c, hG0, hslm, hsl, hθhatm,
    fun n => hgm n, hθhatΘ, fun n ω v => hgΘ n (ω, v), hnear, hnearb, ?_⟩
  -- the population hypotheses
  obtain ⟨-, -, -, huniq, hψc⟩ := pmsExample_conditions
  have hpd : ∀ h : E2, h ≠ 0 →
      indexHess (pmsExample.map pmsX2) (fun _ _ => 1) θ0 h h < 0 := by
    intro h hh
    rw [indexHess_pmsExample]
    have := pow_pos (norm_pos_iff.2 hh) 2
    linarith
  have hcov : indexCov pmsExample pmsX2 pmsExampleWeightDensity θ0 = fun s t =>
      ∑ j : Fin 2, twoSidedBrownianCov 4⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ :=
    funext fun s => funext fun t => indexCov_pmsExample s t
  have hsl' : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + indexHess (pmsExample.map pmsX2) (fun _ _ => 1) θ0 s s / 2 <
        G0 ω (sl ω) + indexHess (pmsExample.map pmsX2) (fun _ _ => 1) θ0 (sl ω) (sl ω) / 2 := by
    filter_upwards [hsl] with ω h s hs
    rw [indexHess_pmsExample, indexHess_pmsExample]
    have := h s hs
    linarith
  exact condWeakConvOuterProb_pmsBootstrap_argmax_pmsKernelHess pmsExample
    hasMsCondDensity_pmsExample msVecDensity_nonneg msVecDensity_le_one
    hasIndexWeightDensity_pmsExample measurable_pmsExampleWeightDensity (Bψ := 2⁻¹)
    (fun v t => mul_nonneg (by norm_num) (msVecDensity_nonneg v t))
    (fun v t => by
      have := msVecDensity_le_one v t
      simp only [pmsExampleWeightDensity]; linarith)
    integrable_norm_pmsX2_pow_four_pmsExample (isCompact_closedBall θ0 2⁻¹) hΘc hη hball hψc
    hasSignedIndexDensity_pmsExample indexRegular_pmsExample (Bg := 1)
    (fun v t => by
      simp only [pmsExampleSignedDensity, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      have := abs_msVecSignedDensity_le v t
      linarith)
    (Eventually.of_forall fun v => continuousAt_const) hpd huniq integrable_biweightDeriv
    integrable_mul_biweightDeriv integrable_biweightDeriv_sq integral_biweightDeriv
    integral_mul_biweightDeriv abs_biweightDeriv_sub_le continuous_biweightLip.measurable
    integrable_biweightLip_sq msExampleBandwidth_pos tendsto_msExampleBandwidth
    tendsto_msExampleBandwidth_rate hG0m hG0c (hcov ▸ hG0) hslm hsl' hX hlawn hθhatm hθhatΘ hnear
    (θt := θt) (fun n => hgm n) (fun n ω v => hgΘ n (ω, v)) hnearb

end Example

end CubeRoot

end EmpiricalProcess
