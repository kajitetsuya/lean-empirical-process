/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrap
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.1: display (10) for a law with `d = 2`

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1, display (10) (p. 2210), for the
maximum score estimator of Section 4.1 (pp. 2211–2212), and its Supplemental Material,
Condition MS and Corollary MS (pp. 14–15).

The concrete binary response model of
`EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample` (`msVecExample`): `x₂` is one of the
two standard basis vectors of `ℝ²` with probability `1/2` each, independent of
`x₁ ~ Uniform[0, 1]`, and `P(y = 1 | x) = x₁`; `θ₀ = −(b₀ + b₁)/2`, `Θ = {‖θ − θ₀‖ ≤ 1/2}`,
`H_MS = I`. The data are the coordinates of the canonical i.i.d. sequence
`(ℕ → Bool × ℝ × ℝ², msVecExample^∞)`.

## Main declarations

* `exists_measurable_near_maxOn_of_approx`: measurable near maximizers over countably many
  measurable candidates that approximate the criterion from above (for parameters in any
  measurable space).
* `exists_msTilt_candidates`: a sequence of parameters in a convex `Θ` containing a ball around
  `θ₀` along which every `θ ∈ Θ` is approached with the tilted criterion `m̃` eventually equal
  at every point.
* `condWeakConvOuterProb_msVecExample_bootstrap_argmax`: **non-vacuity of
  `condWeakConvOuterProb_msVecBootstrap_argmax`**: measurable near maximizers `θ̂ₙ`, `θ̃*ₙ` of the
  paper's sample and reshaped bootstrap criteria exist and satisfy every hypothesis, and
  `n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P ŝ` with the constructed limit of `exists_msVecLimit`.

## Scope

The Hessian estimator is the true `H_MS = I` (a constant estimator), which satisfies
`H̃ₙ →_P H_MS` trivially; it shows that the hypotheses of the general theorem can hold, not
that a feasible estimator does. The near maximizers are measurable selections over a countable
set of candidates (maximizers of the tilted criteria within `o(n^{−2/3})`), and their
near-maximizing property for the paper's criteria follows from
`tendsto_near_msCritVec_of_msTilt_iid` and `tendsto_near_reshape_msCritVec_of_msTilt`.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Measurable near maximizers over countable candidates -/

section Selection

variable {α : Type*} [MeasurableSpace α] {F : Type*} [MeasurableSpace F] {Θ : Set F}
  {f : α → F → ℝ} {c : ℕ → α → F}

/-- **A measurable near maximizer**: if measurable candidates `c k x ∈ Θ` approximate the values
of `f x` on `Θ` from above and their values are bounded above, then for every `tol > 0` there is
a measurable `g` with `g x ∈ Θ` and `f x θ ≤ f x (g x) + tol` for all `θ ∈ Θ`. This is
`exists_measurable_near_max_of_approx` for parameters in any measurable space. -/
theorem exists_measurable_near_maxOn_of_approx (hc : ∀ k, Measurable (c k))
    (hcΘ : ∀ k x, c k x ∈ Θ) (hfc : ∀ k, Measurable fun x => f x (c k x))
    (happrox : ∀ x, ∀ θ ∈ Θ, ∀ τ : ℝ, 0 < τ → ∃ k, f x θ ≤ f x (c k x) + τ)
    (hbdd : ∀ x, BddAbove (range fun k => f x (c k x))) {tol : ℝ} (htol : 0 < tol) :
    ∃ g : α → F, Measurable g ∧ (∀ x, g x ∈ Θ) ∧ ∀ x, ∀ θ ∈ Θ, f x θ ≤ f x (g x) + tol := by
  classical
  set S : α → ℝ := fun x => ⨆ k, f x (c k x) with hSdef
  have hS : Measurable S := Measurable.iSup hfc
  have hex : ∀ x, ∃ k, S x - tol < f x (c k x) := fun x =>
    exists_lt_of_lt_ciSup (by linarith : S x - tol < S x)
  refine ⟨fun x => c (Nat.find (hex x)) x,
    Measurable.find hc (fun k => measurableSet_lt (hS.sub_const tol) (hfc k)) hex,
    fun x => hcΘ _ _, fun x θ hθ => ?_⟩
  have hk := Nat.find_spec (hex x)
  have hθS : f x θ ≤ S x := le_of_forall_pos_le_add fun τ hτ => by
    obtain ⟨j, hj⟩ := happrox x θ hθ τ hτ
    have := le_ciSup (hbdd x) j
    linarith
  linarith

end Selection

/-! ### Candidates for the tilted criterion -/

section Candidates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Candidates for the tilted criterion**: for a convex `Θ` containing a ball around `θ₀` there
is a sequence `dₖ ∈ Θ` such that every `θ ∈ Θ` is the limit of a subsequence `d_{u_j}` with
`m̃(z, d_{u_j}) = m̃(z, θ)` eventually, for every `z` (from `exists_countable_approx_msTilt`). -/
theorem exists_msTilt_candidates (θ0 : E) {Θ : Set E} (hΘ : Convex ℝ Θ) {η : ℝ} (hη : 0 < η)
    (hball : ball θ0 η ⊆ Θ) :
    ∃ d : ℕ → E, (∀ k, d k ∈ Θ) ∧ ∀ θ ∈ Θ, ∃ u : ℕ → ℕ,
      Tendsto (fun j => d (u j)) atTop (𝓝 θ) ∧
        ∀ z, ∀ᶠ j in atTop, msTiltCrit θ0 (d (u j)) z = msTiltCrit θ0 θ z := by
  obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_msTilt θ0 hΘ hη hball isOpen_univ
  have hne : S.Nonempty := by
    obtain ⟨u, huS, -, -⟩ := hS θ0 ⟨hball (mem_ball_self hη), mem_univ _⟩
    exact ⟨u 0, huS 0⟩
  obtain ⟨d, hd⟩ := hSc.exists_eq_range hne
  refine ⟨d, fun k => (hSU (hd ▸ mem_range_self k)).1, fun θ hθ => ?_⟩
  obtain ⟨u, huS, hut, hu⟩ := hS θ ⟨hθ, mem_univ θ⟩
  have hv : ∀ j, ∃ k, d k = u j := fun j => by
    have := huS j
    rw [hd] at this
    exact this
  choose v hvd using hv
  refine ⟨v, ?_, fun z => ?_⟩
  · simpa only [hvd] using hut
  · filter_upwards [hu z] with j hj
    rw [hvd, msTiltCrit, msTiltCrit, hj]

end Candidates

/-! ### Display (10) for the model -/

section Display10Example

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **Non-vacuity of display (10) for the maximum score estimator with `d ≥ 1`**
(`condWeakConvOuterProb_msVecBootstrap_argmax`): for the concrete law `msVecExample` with
`d = 2` (`x₂ ∈ {b₀, b₁}` uniformly, independent of `x₁ ~ Uniform[0, 1]`, `P(y = 1 | x) = x₁`),
`Θ = {‖θ − θ₀‖ ≤ 1/2}`, `θ₀ = −(b₀ + b₁)/2`, the canonical i.i.d. data `Xᵢ(ω) = ωᵢ` under
`msVecExample^∞`, and `H̃ₙ = H_MS = I` (`innerSL`), there are measurable `θ̂ₙ ∈ Θ` and jointly
measurable `θ̃*ₙ ∈ Θ` maximizing the paper's sample criterion and the paper's reshaped
bootstrap criterion up to `o_P(n^{−2/3})`, a probability space `(Ω', P')`, a centred Gaussian
process `G₀` on `ℝ²` with covariance `C_MS(s, t) = ∑ⱼ K_{1/2}(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)`, every path
continuous, and a measurable `ŝ`, almost surely the unique maximizer of `G₀(s) − ½‖s‖²`, such
that `n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P ŝ` conditionally on the data. No hypotheses.

The law is not an instance of the paper's Condition MS (see
`EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample`); it satisfies the hypotheses of
`condWeakConvOuterProb_msVecBootstrap_argmax`. -/
theorem condWeakConvOuterProb_msVecExample_bootstrap_argmax :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → E2 → ℝ) (sl : Ω' → E2)
      (θhat : ℕ → (ℕ → Bool × ℝ × E2) → E2)
      (θt : ∀ n, (ℕ → Bool × ℝ × E2) → (Fin n → Fin n) → E2),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s)
        (fun s t => ∑ j : Fin 2, twoSidedBrownianCov 2⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫)
        P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - ‖s‖ ^ 2 / 2 < G0 ω (sl ω) - ‖sl ω‖ ^ 2 / 2) ∧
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
            (innerSL ℝ) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
            (innerSL ℝ) θ}) atTop (𝓝 0)) ∧
      CondWeakConvOuterProb (Measure.infinitePi fun _ : ℕ => msVecExample)
        (fun n ω => (efronMeasure n).map fun w =>
          (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω w - θhat n ω)) atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, sl, hP', hG0m, hG0c, hG0, hslm, hsl⟩ := exists_msVecLimit
  set θ0 := msVecTheta0
  set Θ : Set E2 := closedBall θ0 2⁻¹
  set Z := Bool × ℝ × E2
  set μ : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ => msVecExample with hμdef
  set H : E2 →L[ℝ] E2 →L[ℝ] ℝ := innerSL ℝ with hHdef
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
  -- the tilted reshaped bootstrap criterion and a measurable near maximizer
  have hboot : ∀ n (j : Fin n), Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => p.1 (p.2 j) :=
    fun n j => measurable_from_prod_countable_left fun w => by
      exact measurable_pi_apply ((w j : Fin n) : ℕ)
  have hquad0 : ∀ θh θ : E2, quadDrift θh H θ ≤ 0 := fun θh θ => by
    show -(1 / 2) * ⟪θ - θh, θ - θh⟫ ≤ 0
    rw [real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖θ - θh‖]
  have hsel2 : ∀ n : ℕ, ∃ g : (ℕ → Z) × (Fin n → Fin n) → E2, Measurable g ∧ (∀ p, g p ∈ Θ) ∧
      ∀ p, ∀ θ ∈ Θ,
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1) H θ ≤
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1) H
          (g p) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d k)
      (f := fun (p : (ℕ → Z) × (Fin n → Fin n)) θ =>
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1) H θ)
      (fun k => measurable_const) (fun k _ => hdΘ k) (fun k => ?_) (fun p θ hθ τ hτ => ?_)
      (fun p => ⟨2, ?_⟩) (ermBootTol_pos n)
    · simp only [reshape, sampleMean]
      refine ((measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        (measurable_msTiltCrit θ0 (d k)).comp (hboot n j))).sub
        (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          (measurable_msTiltCrit θ0 (d k)).comp ((measurable_pi_apply _).comp
            measurable_fst)))).add ?_
      have hcq : Continuous fun u : E2 => quadDrift u H (d k) := by
        simp only [quadDrift]; fun_prop
      exact hcq.measurable.comp ((hθhatm n).comp measurable_fst)
    · obtain ⟨u, hut, hu⟩ := hdapprox θ hθ
      have hev : ∀ᶠ j in atTop, (∀ i : Fin n, msTiltCrit θ0 (d (u j)) (p.1 (p.2 i)) =
          msTiltCrit θ0 θ (p.1 (p.2 i))) ∧ ∀ i : Fin n, msTiltCrit θ0 (d (u j)) (p.1 i) =
          msTiltCrit θ0 θ (p.1 i) :=
        (eventually_all.2 fun i => hu _).and (eventually_all.2 fun i => hu _)
      have hcq : Continuous fun θ' : E2 => quadDrift (θhat n p.1) H θ' := by
        simp only [quadDrift]; fun_prop
      have hql := (hcq.tendsto θ).comp hut
      have hlt := hql.eventually (lt_mem_nhds (show quadDrift (θhat n p.1) H θ - τ <
        quadDrift (θhat n p.1) H θ by linarith))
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
      have h4 := hquad0 (θhat n p.1) (d k)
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
          H (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
          H θ}) atTop (𝓝 0) := by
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
    (Θ := Θ) (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat) (Ht := fun _ _ => H)
    (θt := θt) hnearbT
  refine ⟨Ω', inferInstance, P', G0, sl, θhat, θt, hP', hG0c, hG0, hslm, hsl, hθhatm,
    fun n => hgm n, hθhatΘ, fun n ω w => hgΘ n (ω, w), hnear, hnearb, ?_⟩
  -- the population criterion and its derivatives
  set DM : E2 → E2 →L[ℝ] ℝ := fun θ => -(innerSL ℝ (θ - θ0)) with hDMdef
  set D2M : E2 → E2 →L[ℝ] E2 →L[ℝ] ℝ := fun _ => -(innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)
    with hD2Mdef
  have hform : ∀ θ : E2, HasFDerivAt (fun θ => 4⁻¹ - 2⁻¹ * ‖θ - θ0‖ ^ 2) (DM θ) θ := by
    intro θ
    have h1 := (hasStrictFDerivAt_norm_sq (θ - θ0)).hasFDerivAt.comp θ
      ((hasFDerivAt_id θ).sub_const θ0)
    have h2 := (h1.const_mul (2⁻¹ : ℝ)).const_sub (4⁻¹ : ℝ)
    refine h2.congr_fderiv ?_
    ext h
    simp [hDMdef, innerSL_apply_apply]
  have hDM : ∀ θ ∈ ball θ0 2⁻¹,
      HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂msVecExample) (DM θ) θ := by
    intro θ hθ
    refine (hform θ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hθ] with θ' hθ'
    exact integral_msCritVec_msVecExample (ball_subset_closedBall hθ')
  have hD2M : ∀ θ ∈ ball θ0 2⁻¹, HasFDerivAt DM (D2M θ) θ := by
    intro θ _
    have heq : DM = fun θ => -((innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) θ - innerSL ℝ θ0) := by
      funext θ; simp [hDMdef, map_sub]
    rw [heq]
    exact ((innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ).hasFDerivAt.sub_const _).neg
  have hi : ∀ v : E2, D2M θ0 v v = -‖v‖ ^ 2 := fun v => by
    show -⟪v, v⟫ = _
    rw [real_inner_self_eq_norm_sq]
  have hpd : ∀ h : E2, h ≠ 0 → D2M θ0 h h < 0 := by
    intro h hh
    rw [hi, neg_lt_zero]
    exact pow_pos (norm_pos_iff.2 hh) 2
  have huniq : ∀ θ ∈ Θ, θ ≠ θ0 →
      ∫ z, msCritVec θ z ∂msVecExample < ∫ z, msCritVec θ0 z ∂msVecExample := by
    intro θ hθ hne
    rw [integral_msCritVec_msVecExample hθ,
      integral_msCritVec_msVecExample (mem_closedBall_self hη.le), sub_self, norm_zero]
    have : 0 < ‖θ - θ0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  -- almost every `x₂` is a basis vector, where `f` is continuous at `1/2`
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
  -- the limit process in the form of the general theorem
  have hcov : msCov msVecExample msVecDensity θ0 = fun s t =>
      ∑ j : Fin 2, twoSidedBrownianCov 2⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ :=
    funext fun s => funext fun t => msCov_msVecExample s t
  have hsl' : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M θ0 s s / 2 < G0 ω (sl ω) + D2M θ0 (sl ω) (sl ω) / 2 := by
    filter_upwards [hsl] with ω h s hs
    rw [hi, hi]
    have := h s hs
    linarith
  have hHD : -D2M θ0 = H := by simp [hD2Mdef, hHdef]
  have hH : TendstoOuterProb μ (fun (_ : ℕ) (_ : ℕ → Z) => H) atTop fun _ => -D2M θ0 := by
    intro ε hε
    simp [hHD, not_lt.2 hε.le]
  exact condWeakConvOuterProb_msVecBootstrap_argmax msVecExample hasMsCondDensity_msVecExample
    measurable_msVecDensity msVecDensity_nonneg msVecDensity_le_one
    integrable_norm_x2_msVecExample (isCompact_closedBall θ0 2⁻¹) hΘc hη hball hfc hDM hD2M
    continuousAt_const hpd huniq hG0m hG0c (hcov ▸ hG0) hslm hsl' hX hlawn hθhatm hθhatΘ hnear
    hH (θt := θt) (fun n => hgm n) (fun n ω w => hgΘ n (ω, w)) hnearb

end Display10Example

end CubeRoot

end EmpiricalProcess
