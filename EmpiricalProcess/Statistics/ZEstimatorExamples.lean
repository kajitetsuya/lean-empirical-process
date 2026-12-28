/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimators
import EmpiricalProcess.Bracketing.Euclidean
import EmpiricalProcess.DirectionalDelta.DerivEstimator
import EmpiricalProcess.VC.PermanenceClosure
import Mathlib.Basic.Real.Sign

/-!
# Z-estimators: the examples of §3.3.1

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.3.1,
Example 3.3.7 (Lipschitz functions, p. 420), Example 3.3.8 (classical smoothness, p. 421) and
Example 3.3.9 (median and median deviation, pp. 421–422).

Throughout, `X₀, X₁, …` are i.i.d. on `(Ω, μ)` with law `P = μ ∘ X₀⁻¹`, the criterion functions
are `ψ_{θ,h} : 𝒳 → ℝ` for `θ` in a parameter set `Θ` of a finite-dimensional normed space `E`
and `h` in a finite set `𝓗` (the coordinates of the book's vector-valued `ψ_θ`),
`Ψₙ(θ)h = ℙₙψ_{θ,h}` and `Ψ(θ)h = Pψ_{θ,h}` as maps into `ℓ^∞(𝓗)`, as in
`EmpiricalProcess.Statistics.ZEstimators`. Events whose measurability is not known are measured
by `μ` as an outer measure.

## Main results

* `tendsto_measure_exists_of_forall`, `exists_eventually_measure_lt_norm_le_of_memLp`: finite
  unions of events of vanishing outer probability, and `√n(Ψₙ − Ψ)(θ₀) = O_P(1)` in `ℓ^∞(𝓗)`
  for finite `𝓗` and `ψ_{θ₀,h} ∈ L₂(P)` (Chebyshev).
* `stochastic_condition_iid_of_local`: (3.3.4) in its general form
  `‖𝔾ₙ(ψ_{θ̂ₙ,h} − ψ_{θ₀,h})‖_𝓗 = o_{P*}(1 + √n‖θ̂ₙ − θ₀‖)` gives (3.3.2), with integrability of
  `ψ_{θ,h}` needed only for `θ ∈ Θ` near `θ₀`.
* **Example 3.3.8** (classical smoothness):
  - `abs_sub_sub_le_of_lipschitz_fderiv`, `norm_fderiv_sub_le_of_hasFDerivAt`: the second-order
    Taylor bound `|ψ_θ(x) − ψ_{θ₀}(x) − ψ̇_{θ₀}(x)(θ − θ₀)| ≤ M(x)‖θ − θ₀‖²` from a bound `M(x)`
    on the second derivative (mean value inequality; no measurable intermediate point);
  - `abs_empProc_le_of_decomp`, `abs_empProc_le_of_taylor`: the deterministic bound of the
    book's proof;
  - `tendsto_measure_empProc_sub_of_taylor`: (3.3.4) holds;
  - `hasFDerivWithinAt_of_taylor`: `θ ↦ Pψ_θ` is differentiable at `θ₀` with derivative
    `Pψ̇_{θ₀}`; `exists_continuousLinearMap_integral` constructs that derivative;
  - `tendsto_measure_linearization_iid_of_taylor`, `tendsto_measure_sub_iid_of_taylor`: the
    conclusion (3.3.6), `√n(θ̂ₙ − θ₀) = −Ψ̇⁻¹𝔾ₙψ_{θ₀} + o_{P*}(1)`.
* **Example 3.3.7** (Lipschitz functions), for `E = ℝ^d` with the sup norm:
  - `tendsto_measure_empProc_sub_of_lipschitz`: the class
    `{ψ_{θ,h} − ψ_{θ₀,h} : ‖θ − θ₀‖ < δ}` has a finite bracketing integral (Theorem 2.7.17),
    hence Lemma 3.3.5 and (3.3.4) apply;
  - `tendsto_measure_linearization_iid_of_lipschitz`, `tendsto_measure_sub_iid_of_lipschitz`:
    the conclusion (3.3.6).
* **Example 3.3.9** (median and median deviation):
  - `isVCSubgraph_medianClass₁`, `isVCSubgraph_medianClass₂`: the two coordinate classes
    `{sign((x − μ)/σ)}` and `{sign(|(x − μ)/σ| − β)}` (`μ ∈ ℝ`, `σ > 0`) are VC-subgraph, by the
    book's argument (Lemma 2.6.16 and Lemma 2.6.20);
  - `not_isPointwiseSeparable_medianClass₁`: the book leaves `sign 0` unspecified; under the
    standard convention `sign 0 = 0` (Mathlib's) the first class is not pointwise separable under
    any atomless law, so the book's appeal to "uniformly bounded and pointwise separable" fails
    for that convention (it holds for a one-sided convention; see the docstring).
* Non-vacuity `example`s: the nonlinear criterion `(x − θ)²` for (3.3.4) of Example 3.3.8, the mean
  criterion `x − θ` with its exact zero for (3.3.6), `|x − θ|` for Example 3.3.7, and the
  standard normal law for the counterexample of Example 3.3.9.

## Not formalized

* Example 3.3.9: the Donsker property of the median class itself. The stochastic condition
  (3.3.4) (through one-sided indicators), the differentiability of `(μ, σ) ↦ Pψ_{μ,σ}` and the
  asymptotic normality are in `EmpiricalProcess.Statistics.ZEstimatorMedian`.
* Example 3.3.10 (semiparametric likelihood, with (3.3.11) and (3.3.12), pp. 422–427) is
  treated elsewhere: the operator algebra in `EmpiricalProcess.Statistics.ZEstimatorSemiparametric`
  and `EmpiricalProcess.Statistics.ZEstimatorSemiparametricFredholm`, the mixture model and its
  score operators in `EmpiricalProcess.Statistics.ZEstimatorMixtureModel`, and the Donsker
  property of the mixture scores `x ↦ B_{θ,η}h(x)` in the normal model (the `x`-part of (3.3.11)
  via Theorem 2.10.27) and `B₀` as a bounded operator `L₂(η₀) → L₂(P₀)` in
  `EmpiricalProcess.Statistics.ZEstimatorMixtureScore`. The rest of (3.3.11), `Ψ̇₀`, its
  continuous invertibility and the final asymptotic normality are in the other
  `ZEstimatorMixture*` files, with the assembly of Theorem 3.3.1 in
  `EmpiricalProcess.Statistics.ZEstimatorMixtureNormality`. Not formalized: consistency of the
  estimators and the
  existence of an approximate zero (for example, the maximum likelihood estimator).

## Deviations from the book

* Example 3.3.8, weakened hypothesis: the book assumes `P‖ψ̇_{θ₀}‖² < ∞` and bounds
  `‖𝔾ₙψ̇_{θ₀}‖ ‖θ̂ₙ − θ₀‖` by `O_P(1) o_P(1)`. Here `ψ̇_{θ₀}` need only be integrable: the term is
  written as `√n‖θ̂ₙ − θ₀‖ (ℙₙ − P)ψ̇_{θ₀}`, which is `o_P(√n‖θ̂ₙ − θ₀‖)` by the law of large
  numbers, and is absorbed in the factor `1 + √n‖θ̂ₙ − θ₀‖` of (3.3.4). Integrability of
  `ψ̇_{θ₀}` follows from the book's tacit integrability of `ψ_θ` near `θ₀` and the Taylor bound.
* Example 3.3.8: `P* sup_{‖θ − θ₀‖ < δ} ‖ψ̈_θ‖ < ∞` is used through a measurable integrable
  majorant `M` (which exists exactly when the outer integral is finite). The Taylor bound is
  assumed in the form `|ψ_θ − ψ_{θ₀} − ψ̇_{θ₀}(θ − θ₀)| ≤ M‖θ − θ₀‖²`; twice continuous
  differentiability with `‖ψ̈_θ‖ ≤ M` on a ball implies it
  (`abs_sub_sub_le_of_lipschitz_fderiv` with `norm_fderiv_sub_le_of_hasFDerivAt`), and so does a
  Lipschitz first derivative. The parameter set `Θ` is arbitrary (the book: open), with
  `θ̂ₙ ∈ Θ` and differentiability within `Θ`.
* Example 3.3.7: `E = ℝ^d` carries the sup norm (Mathlib's norm on `Fin d → ℝ`); a Lipschitz
  condition in the Euclidean norm with `ψ̇` implies it with `√d ψ̇`. The Lipschitz condition is
  needed only for `θ₁, θ₂ ∈ Θ` with `‖θᵢ − θ₀‖ < δ`.
* Both examples: `P‖ψ_{θ₀}‖² < ∞` is assumed for `√n(Ψₙ − Ψ)(θ₀) = O_P(1)` (Theorem 3.3.1
  needs `√n(Ψₙ − Ψ)(θ₀) = 𝔾ₙψ_{θ₀}` to converge; Examples 3.3.7 and 3.3.8 both leave this
  implicit); the
  nonsingular derivative is an injective continuous linear map, which in finite dimensions has a
  continuous linear left inverse (`exists_continuousLinearMap_leftInverse`).
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### Helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A finite union of events whose outer probabilities tend to zero has outer probability
tending to zero. -/
theorem tendsto_measure_exists_of_forall {ι : Type*} [Fintype ι] {s : ι → ℕ → Set Ω}
    (hs : ∀ i, Tendsto (fun n => μ (s i n)) atTop (𝓝 0)) :
    Tendsto (fun n => μ {ω | ∃ i, ω ∈ s i n}) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ∑ i, μ (s i n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) fun i _ => hs i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => ?_
  calc μ {ω | ∃ i, ω ∈ s i n} = μ (⋃ i, s i n) := by congr 1; ext; simp
    _ ≤ ∑ i, μ (s i n) := measure_iUnion_fintype_le _ _

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳}

/-- **`√n(Ψₙ − Ψ)(θ₀) = O_P(1)` for finitely many square-integrable functions** (Chebyshev's
inequality): if `Zₙ(ω) ∈ ℓ^∞(𝓗)` has coordinates `𝔾ₙ g_h` for finitely many measurable
`g_h ∈ L₂(P)`, then `‖Zₙ‖ = O_P(1)`. -/
theorem exists_eventually_measure_lt_norm_le_of_memLp [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {H : Type*} [Fintype H] {g : H → 𝒳 → ℝ}
    (hgm : ∀ h, Measurable (g h)) (hg2 : ∀ h, MemLp (g h) 2 (μ.map (X 0)))
    {Z : ℕ → Ω → LInf H}
    (hZ : ∀ n ω h, Z n ω h = empProc (μ.map (X 0)) (g h) (fun i : Fin n => X i ω)) :
    ∀ γ : ℝ, 0 < γ → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      μ {ω | M < ‖Z n ω‖} ≤ ENNReal.ofReal γ := by
  intro γ hγ
  have hg2' : ∀ h, MemLp (g h ∘ X 0) 2 μ := fun h =>
    (memLp_map_measure_iff (hgm h).aestronglyMeasurable (hX 0).aemeasurable).1 (hg2 h)
  set V : H → ℝ := fun h => Var[g h ∘ X 0; μ] with hVdef
  have hV : ∀ h, 0 ≤ V h := fun h => variance_nonneg _ _
  set S := ∑ h, V h with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun h _ => hV h
  set M : ℝ := Real.sqrt (S / γ) + 1 with hMdef
  have hM : 0 < M := by positivity
  refine ⟨M, Eventually.of_forall fun n => ?_⟩
  have hcheb : ∀ h, μ {ω | M ≤ |Z n ω h|} ≤ ENNReal.ofReal (V h / M ^ 2) := by
    intro h
    obtain ⟨hmem, hmean, hvar⟩ := integral_variance_empProc hX hind hid (hgm h) (hg2' h) n
    have heq : {ω | M ≤ |Z n ω h|} = {ω | M ≤
        |(fun ω => empProc (μ.map (X 0)) (g h) (fun i : Fin n => X i ω)) ω -
          μ[fun ω => empProc (μ.map (X 0)) (g h) (fun i : Fin n => X i ω)]|} := by
      ext ω; simp only [mem_ofPred_eq, hmean, sub_zero, hZ]
    rw [heq]
    refine (meas_ge_le_variance_div_sq hmem hM).trans (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_right hvar (by positivity)
  calc μ {ω | M < ‖Z n ω‖} ≤ μ (⋃ h, {ω | M ≤ |Z n ω h|}) := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_ofPred_eq] at hω
        simp only [mem_iUnion, mem_ofPred_eq]
        by_contra hno
        push Not at hno
        have : ‖Z n ω‖ ≤ M := lp.norm_le_of_forall_le hM.le fun h => by
          rw [Real.norm_eq_abs]; exact (hno h).le
        linarith
    _ ≤ ∑ h, μ {ω | M ≤ |Z n ω h|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ h, ENNReal.ofReal (V h / M ^ 2) := Finset.sum_le_sum fun h _ => hcheb h
    _ = ENNReal.ofReal (S / M ^ 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun h _ => by have := hV h; positivity, hSdef,
          Finset.sum_div]
    _ ≤ ENNReal.ofReal γ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (by positivity)]
        have h1 : S / γ ≤ M ^ 2 := by
          have := Real.sq_sqrt (div_nonneg hS hγ.le)
          nlinarith [Real.sqrt_nonneg (S / γ)]
        rw [div_le_iff₀ hγ] at h1
        linarith

omit [MeasurableSpace Ω] [MeasurableSpace 𝒳] in
/-- The coordinates of (3.3.2) in the i.i.d. case are `𝔾ₙ(ψ_{θ,h} − ψ_{θ₀,h})` when both
functions are integrable. -/
theorem sqrt_smul_sub_sub_apply [MeasurableSpace 𝒳] {P : Measure 𝒳} {E H : Type*}
    {ψ : E → H → 𝒳 → ℝ} {Ψn : ℕ → Ω → E → LInf H} {Ψ : E → LInf H}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, ψ θ h x ∂P) {n : ℕ} {ω : Ω} {θ θ0 : E} {h : H}
    (hi : Integrable (ψ θ h) P) (hi0 : Integrable (ψ θ0 h) P) :
    (Real.sqrt n • ((Ψn n ω θ - Ψ θ) - (Ψn n ω θ0 - Ψ θ0))) h =
      empProc P (ψ θ h - ψ θ0 h) (fun i : Fin n => X i ω) := by
  rw [smul_sub, FunLike.coe_sub, Pi.sub_apply, sqrt_smul_sub_apply hΨn hΨ,
    sqrt_smul_sub_apply hΨn hΨ, ← empProc_sub hi hi0]

/-- **(3.3.4) implies (3.3.2), locally** (§3.3.1, p. 419): for `Ψₙ(θ)h = ℙₙψ_{θ,h}` and
`Ψ(θ)h = Pψ_{θ,h}` in `ℓ^∞(𝓗)`, the general form of (3.3.4),
`‖𝔾ₙ(ψ_{θ̂ₙ,h} − ψ_{θ₀,h})‖_𝓗 = o_{P*}(1 + √n‖θ̂ₙ − θ₀‖)`, with consistency gives (3.3.2).
Unlike `stochastic_condition_iid`, integrability of `ψ_{θ,h}` is needed only at `θ₀` and for
`θ ∈ Θ` with `‖θ − θ₀‖ < ρ`. -/
theorem stochastic_condition_iid_of_local {E H : Type*} [SeminormedAddCommGroup E]
    {P : Measure 𝒳} {ψ : E → H → 𝒳 → ℝ} {Θ : Set E} {θ0 : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hint0 : ∀ h, Integrable (ψ θ0 h) P)
    (hint : ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ h, Integrable (ψ θ h) P)
    {Ψn : ℕ → Ω → E → LInf H} {Ψ : E → LInf H}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, ψ θ h x ∂P) {θh : ℕ → Ω → E} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (h334 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ h,
      ε * (1 + Real.sqrt n * ‖θh n ω - θ0‖) <
        |empProc P (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω |
      ε * (1 + Real.sqrt n * ‖θh n ω - θ0‖) < ‖Real.sqrt n • ((Ψn n ω (θh n ω) -
        Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0) := by
  intro ε hε
  have hsum := (hcons (ρ / 2) (half_pos hρ)).add (h334 ε hε)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq] at hω
  by_cases hfar : ρ / 2 < ‖θh n ω - θ0‖
  · exact Or.inl hfar
  right
  push Not at hfar
  have hnear : ‖θh n ω - θ0‖ < ρ := hfar.trans_lt (half_lt_self hρ)
  simp only [mem_ofPred_eq]
  by_contra hno
  push Not at hno
  have hpos : 0 ≤ ε * (1 + Real.sqrt n * ‖θh n ω - θ0‖) := by positivity
  have hle : ‖Real.sqrt n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖ ≤
      ε * (1 + Real.sqrt n * ‖θh n ω - θ0‖) := by
    refine lp.norm_le_of_forall_le hpos fun h => ?_
    rw [sqrt_smul_sub_sub_apply hΨn hΨ (hint _ (hθ n ω) hnear h) (hint0 h), Real.norm_eq_abs]
    exact hno h
  linarith

end Helpers

/-! ### Example 3.3.8: deterministic ingredients -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Bounded second derivative gives a Lipschitz first derivative** (mean value inequality on
the ball): if `D` has derivative `D₂(θ)` with `‖D₂(θ)‖ ≤ K` on `B(θ₀, ρ)`, then
`‖D(θ) − D(θ₀)‖ ≤ K‖θ − θ₀‖` there. -/
theorem norm_fderiv_sub_le_of_hasFDerivAt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : E → G} {D₂ : E → E →L[ℝ] G} {θ0 : E} {ρ K : ℝ}
    (hD : ∀ θ ∈ ball θ0 ρ, HasFDerivAt D (D₂ θ) θ) (hK : ∀ θ ∈ ball θ0 ρ, ‖D₂ θ‖ ≤ K) :
    ∀ θ ∈ ball θ0 ρ, ‖D θ - D θ0‖ ≤ K * ‖θ - θ0‖ := by
  intro θ hθ
  have hθ0 : θ0 ∈ ball θ0 ρ := mem_ball_self (pos_of_mem_ball hθ)
  exact (convex_ball θ0 ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => (hD x hx).hasFDerivWithinAt) hK hθ0 hθ

/-- **The second-order Taylor bound** of Example 3.3.8 (p. 421), without an intermediate
point: if `g` has derivative `D(θ)` on `B(θ₀, ρ)` and `‖D(θ) − D(θ₀)‖ ≤ K‖θ − θ₀‖` there, then
`|g(θ) − g(θ₀) − D(θ₀)(θ − θ₀)| ≤ K‖θ − θ₀‖²` on `B(θ₀, ρ)`. With
`norm_fderiv_sub_le_of_hasFDerivAt`, a second derivative bounded by `K` on the ball suffices
(the book's `‖ψ̈_θ(x)‖ ≤ M(x)`, with the constant `1/2` replaced by `1`). -/
theorem abs_sub_sub_le_of_lipschitz_fderiv {g : E → ℝ} {D : E → E →L[ℝ] ℝ} {θ0 : E} {ρ K : ℝ}
    (hK : 0 ≤ K) (hg : ∀ θ ∈ ball θ0 ρ, HasFDerivAt g (D θ) θ)
    (hD : ∀ θ ∈ ball θ0 ρ, ‖D θ - D θ0‖ ≤ K * ‖θ - θ0‖) :
    ∀ θ ∈ ball θ0 ρ, |g θ - g θ0 - D θ0 (θ - θ0)| ≤ K * ‖θ - θ0‖ ^ 2 := by
  intro θ hθ
  set r := ‖θ - θ0‖ with hr
  have hθρ : r < ρ := by rw [mem_ball, dist_eq_norm] at hθ; exact hθ
  have hsub : closedBall θ0 r ⊆ ball θ0 ρ := closedBall_subset_ball hθρ
  let f : E → ℝ := fun u => g u - (D θ0 u - D θ0 θ0)
  have hf : ∀ u ∈ closedBall θ0 r, HasFDerivWithinAt f (D u - D θ0) (closedBall θ0 r) u :=
    fun u hu => ((hg u (hsub hu)).sub ((D θ0).hasFDerivAt.sub_const _)).hasFDerivWithinAt
  have hbound : ∀ u ∈ closedBall θ0 r, ‖D u - D θ0‖ ≤ K * r := fun u hu => by
    refine (hD u (hsub hu)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [mem_closedBall, dist_eq_norm] at hu; exact hu
  have hmv := (convex_closedBall θ0 r).norm_image_sub_le_of_norm_hasFDerivWithin_le hf hbound
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  have heq : f θ - f θ0 = g θ - g θ0 - D θ0 (θ - θ0) := by
    simp only [f, map_sub, sub_self, sub_zero]; ring
  rw [← heq, ← Real.norm_eq_abs, sq]
  calc ‖f θ - f θ0‖ ≤ K * r * ‖θ - θ0‖ := hmv
    _ = K * (r * r) := by rw [← hr]; ring

/-- Coordinates in a basis are bounded by the norm: `|bⱼ*(v)| ≤ C‖v‖` with `C` the norm of the
coordinate map. -/
theorem abs_basis_repr_le {J : Type*} [Fintype J] (b : Module.Basis J ℝ E) (v : E) (j : J) :
    |b.repr v j| ≤ ‖(b.equivFunL : E →L[ℝ] J → ℝ)‖ * ‖v‖ := by
  have h1 : |b.repr v j| ≤ ‖(b.equivFunL : E →L[ℝ] J → ℝ) v‖ := by
    rw [← Real.norm_eq_abs]
    have := norm_le_pi_norm ((b.equivFunL : E →L[ℝ] J → ℝ) v) j
    simpa using this
  exact h1.trans (ContinuousLinearMap.le_opNorm _ _)

/-- A linear functional in coordinates: `ℓ(v) = ∑ⱼ bⱼ*(v) ℓ(bⱼ)`. -/
theorem clm_apply_eq_sum_basis {J : Type*} [Fintype J] (b : Module.Basis J ℝ E)
    (ℓ : E →L[ℝ] ℝ) (v : E) : ℓ v = ∑ j, b.repr v j * ℓ (b j) := by
  calc ℓ v = ℓ (∑ j, b.repr v j • b j) := by rw [b.sum_repr]
    _ = ∑ j, b.repr v j * ℓ (b j) := by rw [map_sum]; simp only [map_smul, smul_eq_mul]

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **The deterministic bound behind Example 3.3.8**: if
`|f(x) − ∑ⱼ cⱼ ℓⱼ(x)| ≤ M(x) r` with integrable `ℓⱼ` and `M`, then
`|𝔾ₙ f| ≤ √n (∑ⱼ |cⱼ| |ℙₙℓⱼ − Pℓⱼ| + r(ℙₙM + PM))`. -/
theorem abs_empProc_le_of_decomp {P : Measure 𝒳} {J : Type*} [Fintype J] {f : 𝒳 → ℝ}
    (hfm : Measurable f) (c : J → ℝ) {ℓ : J → 𝒳 → ℝ} (hℓm : ∀ j, Measurable (ℓ j))
    (hℓi : ∀ j, Integrable (ℓ j) P) {M : 𝒳 → ℝ} (hMi : Integrable M P) {r : ℝ}
    (hR : ∀ x, |f x - ∑ j, c j * ℓ j x| ≤ M x * r) {n : ℕ} (y : Fin n → 𝒳) :
    |empProc P f y| ≤ Real.sqrt n * (∑ j, |c j| * |(n : ℝ)⁻¹ * ∑ i, ℓ j (y i) -
      ∫ x, ℓ j x ∂P| + r * ((n : ℝ)⁻¹ * ∑ i, M (y i) + ∫ x, M x ∂P)) := by
  set R : 𝒳 → ℝ := fun x => f x - ∑ j, c j * ℓ j x with hRdef
  have hRm : Measurable R :=
    hfm.sub (Finset.measurable_sum _ fun j _ => (hℓm j).const_mul (c j))
  have hRi : Integrable R P :=
    (hMi.mul_const r).mono' hRm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hR x)
  have hsi : Integrable (fun x => ∑ j, c j * ℓ j x) P :=
    integrable_finsetSum _ fun j _ => (hℓi j).const_mul (c j)
  have hint : ∫ x, f x ∂P = ∑ j, c j * ∫ x, ℓ j x ∂P + ∫ x, R x ∂P := by
    have hfe : (fun x => f x) = fun x => (∑ j, c j * ℓ j x) + R x := by
      funext x; simp only [hRdef]; ring
    rw [hfe, integral_add hsi hRi, integral_finsetSum _ fun j _ => (hℓi j).const_mul (c j)]
    simp only [integral_const_mul]
  have havg : (n : ℝ)⁻¹ * ∑ i, f (y i) =
      ∑ j, c j * ((n : ℝ)⁻¹ * ∑ i, ℓ j (y i)) + (n : ℝ)⁻¹ * ∑ i, R (y i) := by
    have hfe : ∀ i, f (y i) = (∑ j, c j * ℓ j (y i)) + R (y i) := fun i => by
      simp only [hRdef]; ring
    simp only [hfe, Finset.sum_add_distrib, mul_add]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; ring
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hRavg : |(n : ℝ)⁻¹ * ∑ i, R (y i)| ≤ r * ((n : ℝ)⁻¹ * ∑ i, M (y i)) := by
    rw [abs_mul, abs_of_nonneg hn0]
    calc (n : ℝ)⁻¹ * |∑ i, R (y i)| ≤ (n : ℝ)⁻¹ * ∑ i, M (y i) * r :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => hR (y i))) hn0
      _ = r * ((n : ℝ)⁻¹ * ∑ i, M (y i)) := by rw [← Finset.sum_mul]; ring
  have hRint : |∫ x, R x ∂P| ≤ r * ∫ x, M x ∂P := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ x, R x ∂P‖ ≤ ∫ x, M x * r ∂P :=
          norm_integral_le_of_norm_le (hMi.mul_const r)
            (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hR x)
      _ = r * ∫ x, M x ∂P := by rw [integral_mul_const]; ring
  rw [empProc_eq_sqrt_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), havg, hint]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hsplit : ∑ j, c j * ((n : ℝ)⁻¹ * ∑ i, ℓ j (y i)) + (n : ℝ)⁻¹ * ∑ i, R (y i) -
      (∑ j, c j * ∫ x, ℓ j x ∂P + ∫ x, R x ∂P) =
      ∑ j, c j * ((n : ℝ)⁻¹ * ∑ i, ℓ j (y i) - ∫ x, ℓ j x ∂P) +
        ((n : ℝ)⁻¹ * ∑ i, R (y i) - ∫ x, R x ∂P) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have hsum : |∑ j, c j * ((n : ℝ)⁻¹ * ∑ i, ℓ j (y i) - ∫ x, ℓ j x ∂P)| ≤
      ∑ j, |c j| * |(n : ℝ)⁻¹ * ∑ i, ℓ j (y i) - ∫ x, ℓ j x ∂P| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp only [abs_mul]
  calc _ ≤ |∑ j, c j * ((n : ℝ)⁻¹ * ∑ i, ℓ j (y i) - ∫ x, ℓ j x ∂P)| +
        (|(n : ℝ)⁻¹ * ∑ i, R (y i)| + |∫ x, R x ∂P|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ ≤ _ := by
        have := add_le_add hRavg hRint
        rw [← mul_add] at this
        linarith

/-- **The deterministic bound of Example 3.3.8 in a basis** (p. 421): with `b` a basis of the
finite-dimensional `E` and `C` the norm of its coordinate map, if
`|f(x) − L(x)v| ≤ M(x)‖v‖²` then
`|𝔾ₙ f| ≤ √n ‖v‖ (C ∑ⱼ |ℙₙL(·)bⱼ − PL(·)bⱼ| + ‖v‖(ℙₙM + PM))`. -/
theorem abs_empProc_le_of_taylor {J : Type*} [Fintype J] (b : Module.Basis J ℝ E)
    {P : Measure 𝒳} {f : 𝒳 → ℝ} (hfm : Measurable f) {L : 𝒳 → E →L[ℝ] ℝ}
    (hLm : ∀ v, Measurable fun x => L x v) (hLi : ∀ v, Integrable (fun x => L x v) P)
    {M : 𝒳 → ℝ} (hMi : Integrable M P) {v : E}
    (hR : ∀ x, |f x - L x v| ≤ M x * ‖v‖ ^ 2) {n : ℕ} (y : Fin n → 𝒳) :
    |empProc P f y| ≤ Real.sqrt n * ‖v‖ * (‖(b.equivFunL : E →L[ℝ] J → ℝ)‖ *
      ∑ j, |(n : ℝ)⁻¹ * ∑ i, L (y i) (b j) - ∫ x, L x (b j) ∂P| +
        ‖v‖ * ((n : ℝ)⁻¹ * ∑ i, M (y i) + ∫ x, M x ∂P)) := by
  have h := abs_empProc_le_of_decomp (P := P) hfm (fun j => b.repr v j)
    (ℓ := fun j x => L x (b j)) (fun j => hLm (b j)) (fun j => hLi (b j)) hMi
    (r := ‖v‖ ^ 2) (fun x => by rw [← clm_apply_eq_sum_basis]; exact hR x) y
  set C := ‖(b.equivFunL : E →L[ℝ] J → ℝ)‖
  refine h.trans ?_
  calc _ ≤ Real.sqrt n * (∑ j, (C * ‖v‖) *
        |(n : ℝ)⁻¹ * ∑ i, L (y i) (b j) - ∫ x, L x (b j) ∂P| +
        ‖v‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ i, M (y i) + ∫ x, M x ∂P)) := by
        gcongr with j
        exact abs_basis_repr_le b v j
    _ = _ := by rw [← Finset.mul_sum]; ring

end Taylor

/-! ### Example 3.3.8: classical smoothness -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝒳 : Type*} [MeasurableSpace 𝒳]
  {H : Type*}

/-- Under the Taylor bound of Example 3.3.8, `ψ_{θ,h}` is integrable for `θ` near `θ₀` when
`ψ_{θ₀,h}`, `ψ̇_{θ₀,h}(·)v` and `M` are. -/
theorem integrable_of_taylor {P : Measure 𝒳} {ψ : E → H → 𝒳 → ℝ}
    (hψm : ∀ θ h, Measurable (ψ θ h)) {θ0 : E} (hint0 : ∀ h, Integrable (ψ θ0 h) P)
    {L : H → 𝒳 → E →L[ℝ] ℝ} (hLm : ∀ h v, Measurable fun x => L h x v)
    (hLi : ∀ h v, Integrable (fun x => L h x v) P) {M : 𝒳 → ℝ} (hMi : Integrable M P)
    {θ : E} (hT : ∀ h x, |ψ θ h x - ψ θ0 h x - L h x (θ - θ0)| ≤ M x * ‖θ - θ0‖ ^ 2) (h : H) :
    Integrable (ψ θ h) P := by
  have hR : Integrable (fun x => ψ θ h x - ψ θ0 h x - L h x (θ - θ0)) P :=
    (hMi.mul_const _).mono' (((hψm θ h).sub (hψm θ0 h)).sub (hLm h _)).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hT h x)
  have := (hR.add (hint0 h)).add (hLi h (θ - θ0))
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply]; ring

/-- **(3.3.4) in Example 3.3.8** (classical smoothness, p. 421). Let `X₀, X₁, …` be pairwise
independent and identically distributed with law `P`, `𝓗` finite, `E` finite-dimensional, and
suppose that for `θ ∈ Θ` with `‖θ − θ₀‖ < ρ`
`|ψ_{θ,h}(x) − ψ_{θ₀,h}(x) − ψ̇_{θ₀,h}(x)(θ − θ₀)| ≤ M(x)‖θ − θ₀‖²`
with `x ↦ ψ̇_{θ₀,h}(x)v` integrable and `M ≥ 0` integrable. If `θ̂ₙ ∈ Θ` is consistent, then
`‖𝔾ₙ(ψ_{θ̂ₙ,h} − ψ_{θ₀,h})‖_𝓗 = o_{P*}(1 + √n‖θ̂ₙ − θ₀‖)`, i.e. (3.3.4).

The book assumes `P‖ψ̇_{θ₀}‖² < ∞` and bounds the linear term by
`‖𝔾ₙψ̇_{θ₀}‖ ‖θ̂ₙ − θ₀‖ = o_P(1)`; here only integrability of `ψ̇_{θ₀}` is needed (a weakening of
the book's hypothesis): the linear term is
`√n‖θ̂ₙ − θ₀‖ · O(‖(ℙₙ − P)ψ̇_{θ₀}‖)`, which is `o_P(√n‖θ̂ₙ − θ₀‖)` by the law of large
numbers (`tendsto_measure_lt_abs_avg_sub`), and `(ℙₙ + P)M = O_P(1)` follows from Markov's
inequality (`measure_lt_avg_le`). The book's `P* sup ‖ψ̈_θ‖ < ∞` and twice continuous
differentiability enter only through the Taylor bound (see
`abs_sub_sub_le_of_lipschitz_fderiv`). Pairwise independence suffices. -/
theorem tendsto_measure_empProc_sub_of_taylor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) [Fintype H] {ψ : E → H → 𝒳 → ℝ}
    (hψm : ∀ θ h, Measurable (ψ θ h)) {Θ : Set E} {θ0 : E}
    {L : H → 𝒳 → E →L[ℝ] ℝ} (hLm : ∀ h v, Measurable fun x => L h x v)
    (hLi : ∀ h v, Integrable (fun x => L h x v) (μ.map (X 0)))
    {M : 𝒳 → ℝ} (hMm : Measurable M) (hM0 : ∀ x, 0 ≤ M x) (hMi : Integrable M (μ.map (X 0)))
    {ρ : ℝ} (hρ : 0 < ρ)
    (htaylor : ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ h x,
      |ψ θ h x - ψ θ0 h x - L h x (θ - θ0)| ≤ M x * ‖θ - θ0‖ ^ 2)
    {θh : ℕ → Ω → E} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ h,
      ε * (1 + Real.sqrt n * ‖θh n ω - θ0‖) <
        |empProc (μ.map (X 0)) (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|}) atTop
      (𝓝 0) := by
  intro ε hε
  set P := μ.map (X 0) with hPdef
  set b := Module.finBasis ℝ E
  set J := Fin (Module.finrank ℝ E)
  set C := ‖(b.equivFunL : E →L[ℝ] J → ℝ)‖ with hCdef
  have hC : 0 ≤ C := norm_nonneg _
  set m := ∫ x, M x ∂P with hmdef
  have hm : 0 ≤ m := integral_nonneg hM0
  have hmap : ∀ {g : 𝒳 → ℝ}, Measurable g → ∫ x, g x ∂P = ∫ ω, g (X 0 ω) ∂μ := fun hg =>
    integral_map (hX 0).aemeasurable hg.aestronglyMeasurable
  have hintμ : ∀ {g : 𝒳 → ℝ}, Measurable g → Integrable g P →
      Integrable (fun ω => g (X 0 ω)) μ := fun hg hgi =>
    (integrable_map_measure hg.aestronglyMeasurable (hX 0).aemeasurable).1 hgi
  rw [ENNReal.tendsto_nhds_zero]
  intro γ hγ
  obtain ⟨γ0, -, hγ0pos, hγ0lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hγ
  have hγ0 : 0 < γ0 := ENNReal.ofReal_pos.1 hγ0pos
  have hγ3 : 0 < γ0 / 3 := by positivity
  -- Markov: `ℙₙM ≤ T` outside an event of probability `≤ γ₀/3`
  set T : ℝ := 3 * (m + 1) / γ0 with hTdef
  have hT : 0 < T := by positivity
  have hmark : ∀ n : ℕ, μ {ω | T < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, M (X i ω)} ≤
      ENNReal.ofReal (γ0 / 3) := fun n => by
    refine (measure_lt_avg_le hid hMm hM0 (hintμ hMm hMi) n hT).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← hmap hMm, ← hmdef, div_le_iff₀ hT, hTdef]
    field_simp
    nlinarith
  -- consistency
  set η : ℝ := ε / (2 * (T + m + 1)) with hηdef
  have hη : 0 < η := by positivity
  set κ : ℝ := min ρ η / 2 with hκdef
  have hκ : 0 < κ := by positivity
  have hκρ : κ < ρ := by
    rw [hκdef]; linarith [min_le_left ρ η, lt_min hρ hη]
  have hκη : κ ≤ η := by
    rw [hκdef]; linarith [min_le_right ρ η, lt_min hρ hη]
  have h2 := ENNReal.tendsto_nhds_zero.1 (hcons κ hκ) _ (ENNReal.ofReal_pos.2 hγ3)
  -- the law of large numbers for the coordinates `ψ̇_{θ₀,h}(·)bⱼ`
  set ε' : ℝ := ε / (2 * (C * Fintype.card J + 1)) with hε'def
  have hε' : 0 < ε' := by positivity
  have hlln := tendsto_measure_exists_of_forall (μ := μ) (s := fun (p : H × J) (n : ℕ) =>
      {ω | ε' < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, L p.1 (X i ω) (b p.2) -
        ∫ ω, L p.1 (X 0 ω) (b p.2) ∂μ|})
    fun p => tendsto_measure_lt_abs_avg_sub hX hind hid (hLm p.1 (b p.2))
      (hintμ (hLm p.1 (b p.2)) (hLi p.1 (b p.2))) hε'
  have h3 := ENNReal.tendsto_nhds_zero.1 hlln _ (ENNReal.ofReal_pos.2 hγ3)
  filter_upwards [h2, h3] with n hn2 hn3
  set A1 := {ω | T < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, M (X i ω)}
  set A2 := {ω | κ < ‖θh n ω - θ0‖}
  set A3 := {ω | ∃ p : H × J, ω ∈ {ω | ε' < |(n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, L p.1 (X i ω) (b p.2) - ∫ ω, L p.1 (X 0 ω) (b p.2) ∂μ|}}
  have hsub : {ω | ∃ h, ε * (1 + Real.sqrt n * ‖θh n ω - θ0‖) <
      |empProc P (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|} ⊆ A1 ∪ A2 ∪ A3 := by
    intro ω hω
    obtain ⟨h, hh⟩ := hω
    by_contra hno
    simp only [mem_union, not_or] at hno
    obtain ⟨⟨hn1, hn2'⟩, hn3'⟩ := hno
    simp only [A1, A2, A3, mem_ofPred_eq, not_lt, not_exists] at hn1 hn2' hn3'
    set v := θh n ω - θ0 with hvdef
    have hvρ : ‖v‖ < ρ := hn2'.trans_lt hκρ
    have hbound := abs_empProc_le_of_taylor b (P := P) ((hψm _ h).sub (hψm θ0 h)) (hLm h)
      (hLi h) hMi (v := v) (fun x => htaylor _ (hθ n ω) hvρ h x) (fun i : Fin n => X i ω)
    -- convert the averages to the form of the law of large numbers
    have hcoord : ∀ j : J, |(n : ℝ)⁻¹ * ∑ i : Fin n, L h (X i ω) (b j) -
        ∫ x, L h x (b j) ∂P| ≤ ε' := fun j => by
      rw [Fin.sum_univ_eq_sum_range (fun i => L h (X i ω) (b j)) n, hmap (hLm h (b j))]
      exact hn3' (h, j)
    have hMavg : (n : ℝ)⁻¹ * ∑ i : Fin n, M (X i ω) ≤ T := by
      rw [Fin.sum_univ_eq_sum_range (fun i => M (X i ω)) n]; exact hn1
    have hMavg0 : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, M (X i ω) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hM0 _)
    have hsumc : C * ∑ j : J, |(n : ℝ)⁻¹ * ∑ i : Fin n, L h (X i ω) (b j) -
        ∫ x, L h x (b j) ∂P| ≤ ε / 2 := by
      calc _ ≤ C * ∑ _j : J, ε' :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcoord j) hC
        _ = C * Fintype.card J * ε' := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ ε / 2 := by
            rw [hε'def, mul_div_assoc']
            rw [div_le_div_iff₀ (by positivity) two_pos]
            nlinarith [mul_nonneg hC (Nat.cast_nonneg (α := ℝ) (Fintype.card J))]
    have hrem : ‖v‖ * ((n : ℝ)⁻¹ * ∑ i : Fin n, M (X i ω) + m) ≤ ε / 2 := by
      calc _ ≤ η * (T + m) := mul_le_mul (hn2'.trans hκη) (by linarith)
            (by linarith) hη.le
        _ ≤ ε / 2 := by
            rw [hηdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
            nlinarith
    have hinner : C * ∑ j : J, |(n : ℝ)⁻¹ * ∑ i : Fin n, L h (X i ω) (b j) -
        ∫ x, L h x (b j) ∂P| + ‖v‖ * ((n : ℝ)⁻¹ * ∑ i : Fin n, M (X i ω) + m) ≤ ε := by
      linarith
    have hfin : |empProc P (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)| ≤
        ε * (Real.sqrt n * ‖v‖) := by
      refine hbound.trans ?_
      have hsv : 0 ≤ Real.sqrt n * ‖v‖ := by positivity
      calc _ ≤ Real.sqrt n * ‖v‖ * ε := mul_le_mul_of_nonneg_left hinner hsv
        _ = _ := by ring
    have : ε * (Real.sqrt n * ‖v‖) < ε * (1 + Real.sqrt n * ‖v‖) := by nlinarith
    linarith
  calc μ {ω | ∃ h, ε * (1 + Real.sqrt n * ‖θh n ω - θ0‖) <
        |empProc P (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|}
      ≤ μ (A1 ∪ A2 ∪ A3) := measure_mono hsub
    _ ≤ μ A1 + μ A2 + μ A3 := (measure_union_le _ _).trans
        (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (γ0 / 3) + ENNReal.ofReal (γ0 / 3) + ENNReal.ofReal (γ0 / 3) :=
        add_le_add (add_le_add (hmark n) hn2) hn3
    _ = ENNReal.ofReal γ0 := by
        rw [← ENNReal.ofReal_add hγ3.le hγ3.le, ← ENNReal.ofReal_add (by positivity) hγ3.le]
        congr 1; ring
    _ ≤ γ := hγ0lt.le

/-- **The derivative of `θ ↦ Pψ_θ` in Example 3.3.8** (p. 421: "the map `θ ↦ Pψ_θ` is
differentiable at `θ₀` with derivative `Pψ̇_{θ₀}`"): under the Taylor bound on `Θ ∩ B(θ₀, ρ)`
with integrable `ψ_{θ₀,h}`, `ψ̇_{θ₀,h}(·)v` and `M`, `Ψ(θ)h = Pψ_{θ,h}` has derivative
`Ψ̇v = (Pψ̇_{θ₀,h}(·)v)_h` within `Θ` at `θ₀`, as a map into `ℓ^∞(𝓗)`; in fact
`‖Ψ(θ) − Ψ(θ₀) − Ψ̇(θ − θ₀)‖ ≤ PM ‖θ − θ₀‖²`. -/
theorem hasFDerivWithinAt_of_taylor {P : Measure 𝒳} {ψ : E → H → 𝒳 → ℝ}
    (hψm : ∀ θ h, Measurable (ψ θ h)) {Θ : Set E} {θ0 : E}
    (hint0 : ∀ h, Integrable (ψ θ0 h) P) {L : H → 𝒳 → E →L[ℝ] ℝ}
    (hLm : ∀ h v, Measurable fun x => L h x v) (hLi : ∀ h v, Integrable (fun x => L h x v) P)
    {M : 𝒳 → ℝ} (hM0 : ∀ x, 0 ≤ M x) (hMi : Integrable M P) {ρ : ℝ} (hρ : 0 < ρ)
    (htaylor : ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ h x,
      |ψ θ h x - ψ θ0 h x - L h x (θ - θ0)| ≤ M x * ‖θ - θ0‖ ^ 2)
    {Ψ : E → LInf H} (hΨ : ∀ θ h, Ψ θ h = ∫ x, ψ θ h x ∂P) {Ψ' : E →L[ℝ] LInf H}
    (hΨ' : ∀ v h, Ψ' v h = ∫ x, L h x v ∂P) : HasFDerivWithinAt Ψ Ψ' Θ θ0 := by
  set m := ∫ x, M x ∂P
  have hm : 0 ≤ m := integral_nonneg hM0
  have hrem : ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ →
      ‖Ψ θ - Ψ θ0 - Ψ' (θ - θ0)‖ ≤ m * ‖θ - θ0‖ ^ 2 := by
    intro θ hθ hθρ
    refine lp.norm_le_of_forall_le (by positivity) fun h => ?_
    have hiθ := integrable_of_taylor hψm hint0 hLm hLi hMi (htaylor θ hθ hθρ) h
    rw [FunLike.coe_sub, FunLike.coe_sub, Pi.sub_apply, Pi.sub_apply, hΨ, hΨ, hΨ',
      ← integral_sub hiθ (hint0 h),
      ← integral_sub (show Integrable (fun a => ψ θ h a - ψ θ0 h a) P from
        hiθ.sub (hint0 h)) (hLi h _)]
    calc ‖∫ x, (ψ θ h x - ψ θ0 h x - L h x (θ - θ0)) ∂P‖
        ≤ ∫ x, M x * ‖θ - θ0‖ ^ 2 ∂P := norm_integral_le_of_norm_le (hMi.mul_const _)
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact htaylor θ hθ hθρ h x)
      _ = m * ‖θ - θ0‖ ^ 2 := integral_mul_const _ _
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hr : 0 < min ρ (c / (m + 1)) := lt_min hρ (by positivity)
  filter_upwards [inter_mem_nhdsWithin Θ (ball_mem_nhds θ0 hr)] with θ hθ
  obtain ⟨hθΘ, hθb⟩ := hθ
  rw [mem_ball, dist_eq_norm] at hθb
  have h1 := hrem θ hθΘ (hθb.trans_le (min_le_left _ _))
  have h2 : ‖θ - θ0‖ ≤ c / (m + 1) := hθb.le.trans (min_le_right _ _)
  refine h1.trans ?_
  have h3 : m * ‖θ - θ0‖ ≤ c := by
    calc m * ‖θ - θ0‖ ≤ (m + 1) * (c / (m + 1)) :=
          mul_le_mul (by linarith) h2 (norm_nonneg _) (by linarith)
      _ = c := by field_simp
  calc m * ‖θ - θ0‖ ^ 2 = (m * ‖θ - θ0‖) * ‖θ - θ0‖ := by ring
    _ ≤ c * ‖θ - θ0‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

/-- The derivative `v ↦ (Pψ̇_{θ₀,h}(·)v)_h` of Example 3.3.8 exists as a continuous linear map
into `ℓ^∞(𝓗)` for finite `𝓗` and finite-dimensional `E`. -/
theorem exists_continuousLinearMap_integral [Finite H] [FiniteDimensional ℝ E]
    {P : Measure 𝒳} {L : H → 𝒳 → E →L[ℝ] ℝ}
    (hLi : ∀ h v, Integrable (fun x => L h x v) P) :
    ∃ Ψ' : E →L[ℝ] LInf H, ∀ v h, Ψ' v h = ∫ x, L h x v ∂P := by
  let f : E →ₗ[ℝ] LInf H :=
    { toFun := fun v => ⟨fun h => ∫ x, L h x v ∂P, memℓp_infty (Set.finite_range _).bddAbove⟩
      map_add' := fun v w => by
        ext h
        simp only [map_add, FunLike.coe_add, Pi.add_apply]
        exact integral_add (hLi h v) (hLi h w)
      map_smul' := fun c v => by
        ext h
        simp only [map_smul, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply]
        exact integral_const_mul c _ }
  exact ⟨LinearMap.toContinuousLinearMap f, fun v h => rfl⟩

end Smooth

/-! ### Example 3.3.8: the conclusion (3.3.6) -/

section SmoothFinal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝒳 : Type*} [MeasurableSpace 𝒳]
  {H : Type*} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

/-- **Example 3.3.8** (classical smoothness, p. 421), the representation (3.3.6) in the form
`√nΨ̇(θ̂ₙ − θ₀) = −𝔾ₙψ_{θ₀} + o_{P*}(1)`. Let `X₀, X₁, …` be i.i.d. with law `P`, `𝓗` finite,
`E` finite-dimensional, `ψ_{θ₀,h} ∈ L₂(P)`, and for `θ ∈ Θ` with `‖θ − θ₀‖ < ρ`
`|ψ_{θ,h}(x) − ψ_{θ₀,h}(x) − ψ̇_{θ₀,h}(x)(θ − θ₀)| ≤ M(x)‖θ − θ₀‖²` with
`x ↦ ψ̇_{θ₀,h}(x)v` and `M ≥ 0` integrable. Let `Ψ̇v = (Pψ̇_{θ₀,h}(·)v)_h` (the derivative of
`θ ↦ Pψ_θ`, `hasFDerivWithinAt_of_taylor`; it exists by `exists_continuousLinearMap_integral`)
be nonsingular, `Pψ_{θ₀} = 0`, `√nℙₙψ_{θ̂ₙ} → 0` in outer probability and `θ̂ₙ ∈ Θ` consistent.
Then `√nΨ̇(θ̂ₙ − θ₀) + 𝔾ₙψ_{θ₀} → 0` in outer probability. The book's conclusion "asymptotically
normal" follows with `tendsto_measure_sub_iid_of_taylor` and the multivariate central limit
theorem for `𝔾ₙψ_{θ₀}`. See `tendsto_measure_empProc_sub_of_taylor` for the deviations from the
book's argument (no `L₂` condition on `ψ̇_{θ₀}`, no measurable intermediate point). -/
theorem tendsto_measure_linearization_iid_of_taylor [IsProbabilityMeasure μ]
    [FiniteDimensional ℝ E] (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) [Fintype H] {ψ : E → H → 𝒳 → ℝ}
    (hψm : ∀ θ h, Measurable (ψ θ h)) {Θ : Set E} {θ0 : E}
    (hψ2 : ∀ h, MemLp (ψ θ0 h) 2 (μ.map (X 0)))
    {L : H → 𝒳 → E →L[ℝ] ℝ} (hLm : ∀ h v, Measurable fun x => L h x v)
    (hLi : ∀ h v, Integrable (fun x => L h x v) (μ.map (X 0)))
    {M : 𝒳 → ℝ} (hMm : Measurable M) (hM0 : ∀ x, 0 ≤ M x) (hMi : Integrable M (μ.map (X 0)))
    {ρ : ℝ} (hρ : 0 < ρ)
    (htaylor : ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ h x,
      |ψ θ h x - ψ θ0 h x - L h x (θ - θ0)| ≤ M x * ‖θ - θ0‖ ^ 2)
    {Ψn : ℕ → Ω → E → LInf H} {Ψ : E → LInf H}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, ψ θ h x ∂(μ.map (X 0))) {Ψ' : E →L[ℝ] LInf H}
    (hΨ' : ∀ v h, Ψ' v h = ∫ x, L h x v ∂(μ.map (X 0))) (hinj : Function.Injective Ψ')
    (hzero : Ψ θ0 = 0) {θh : ℕ → Ω → E} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψ' (θh n ω - θ0) +
      Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)‖}) atTop (𝓝 0) := by
  have hr : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt n :=
    (eventually_gt_atTop 0).mono fun n hn => Real.sqrt_pos.2 (by exact_mod_cast hn)
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have hint0 : ∀ h, Integrable (ψ θ0 h) (μ.map (X 0)) := fun h =>
    (hψ2 h).integrable one_le_two
  obtain ⟨G, hG⟩ := exists_continuousLinearMap_leftInverse hinj
  have hstoch := stochastic_condition_iid_of_local hρ hint0
    (fun θ hθ hθρ h => integrable_of_taylor hψm hint0 hLm hLi hMi (htaylor θ hθ hθρ) h)
    hΨn hΨ hθ hcons (tendsto_measure_empProc_sub_of_taylor hX
      (fun i j hij => hind.indepFun hij) hid hψm hLm hLi hMm hM0 hMi hρ htaylor hθ hcons)
  have hZbdd := exists_eventually_measure_lt_norm_le_of_memLp hX hind hid (fun h => hψm θ0 h)
    hψ2 (Z := fun (n : ℕ) ω => Real.sqrt n • (Ψn n ω θ0 - Ψ θ0))
    (fun n ω h => sqrt_smul_sub_apply hΨn hΨ n ω θ0 h)
  exact tendsto_measure_linearization (Ω := fun _ => Ω) (μ := fun _ => μ) (Ψn := Ψn) hr hθ
    hstoch hZbdd (hasFDerivWithinAt_of_taylor hψm hint0 hLm hLi hM0 hMi hρ htaylor hΨ hΨ')
    (exists_pos_mul_norm_le_of_leftInverse G hG) hzero hnear hcons

/-- **Example 3.3.8, the book's form of (3.3.6)** (p. 420):
`√n(θ̂ₙ − θ₀) = −Ψ̇⁻¹𝔾ₙψ_{θ₀} + o_{P*}(1)` for every continuous linear left inverse `Ψ̇⁻¹` of the
nonsingular derivative `Ψ̇` (one exists, `exists_continuousLinearMap_leftInverse`). Corollary of
`tendsto_measure_linearization_iid_of_taylor` and `tendsto_measure_sub_leftInverse`. -/
theorem tendsto_measure_sub_iid_of_taylor [IsProbabilityMeasure μ]
    [FiniteDimensional ℝ E] (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) [Fintype H] {ψ : E → H → 𝒳 → ℝ}
    (hψm : ∀ θ h, Measurable (ψ θ h)) {Θ : Set E} {θ0 : E}
    (hψ2 : ∀ h, MemLp (ψ θ0 h) 2 (μ.map (X 0)))
    {L : H → 𝒳 → E →L[ℝ] ℝ} (hLm : ∀ h v, Measurable fun x => L h x v)
    (hLi : ∀ h v, Integrable (fun x => L h x v) (μ.map (X 0)))
    {M : 𝒳 → ℝ} (hMm : Measurable M) (hM0 : ∀ x, 0 ≤ M x) (hMi : Integrable M (μ.map (X 0)))
    {ρ : ℝ} (hρ : 0 < ρ)
    (htaylor : ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ h x,
      |ψ θ h x - ψ θ0 h x - L h x (θ - θ0)| ≤ M x * ‖θ - θ0‖ ^ 2)
    {Ψn : ℕ → Ω → E → LInf H} {Ψ : E → LInf H}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, ψ θ h x ∂(μ.map (X 0))) {Ψ' : E →L[ℝ] LInf H}
    (hΨ' : ∀ v h, Ψ' v h = ∫ x, L h x v ∂(μ.map (X 0))) (G : LInf H →L[ℝ] E)
    (hG : ∀ v, G (Ψ' v) = v)
    (hzero : Ψ θ0 = 0) {θh : ℕ → Ω → E} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • (θh n ω - θ0) -
      G (-(Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)))‖}) atTop (𝓝 0) :=
  tendsto_measure_sub_leftInverse (Ω := fun _ => Ω) (μ := fun _ => μ)
    (Z := fun (n : ℕ) ω => Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)) G.lipschitzWith hG
    (tendsto_measure_linearization_iid_of_taylor hX hind hid hψm hψ2 hLm hLi hMm hM0 hMi hρ
      htaylor hΨn hΨ hΨ' (fun v w hvw => by rw [← hG v, ← hG w, hvw]) hzero hθ hcons hnear)

end SmoothFinal

/-! ### Example 3.3.7: Lipschitz functions -/

section Lipschitz

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {H : Type*} {d : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

/-- **Example 3.3.7, the Donsker step and (3.3.4)** (Lipschitz functions, p. 420): for an
i.i.d. sequence with law `P`, a finite `𝓗`, a parameter set `Θ ⊆ ℝ^d` (sup norm) and
`|ψ_{θ₁,h}(x) − ψ_{θ₂,h}(x)| ≤ ψ̇(x)‖θ₁ − θ₂‖` for `θ₁, θ₂ ∈ Θ` within `δ` of `θ₀`, with
`Pψ̇² < ∞`: each class `{ψ_{θ,h} − ψ_{θ₀,h} : θ ∈ Θ, ‖θ − θ₀‖ < δ}` has a finite bracketing
integral ("because its bracketing integral is finite", Theorem 2.7.17 via
`l2BracketingIntegral_ne_top_of_lipschitz_box`), `P(ψ_θ − ψ_{θ₀})² ≤ Pψ̇²‖θ − θ₀‖² → 0`
(`eLpNorm_sub_lt_of_lipschitz`), so Lemma 3.3.5 gives
`‖𝔾ₙ(ψ_{θ̂ₙ,h} − ψ_{θ₀,h})‖_𝓗 → 0` in outer probability for consistent `θ̂ₙ ∈ Θ`. The finite
union over `𝓗` is handled coordinatewise (`tendsto_measure_exists_of_forall`). A Lipschitz
condition in the Euclidean norm with `ψ̇` gives this one with `√d ψ̇`. -/
theorem tendsto_measure_empProc_sub_of_lipschitz [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) [Fintype H] {ψ : (Fin d → ℝ) → H → 𝒳 → ℝ}
    (hψm : ∀ θ h, Measurable (ψ θ h)) {Θ : Set (Fin d → ℝ)} {θ0 : Fin d → ℝ} (hθ0 : θ0 ∈ Θ)
    {δ : ℝ} (hδ : 0 < δ) {ψd : 𝒳 → ℝ} (hψdm : Measurable ψd) (hψd0 : ∀ x, 0 ≤ ψd x)
    (hψd2 : MemLp ψd 2 (μ.map (X 0)))
    (hlip : ∀ θ₁ ∈ Θ, ‖θ₁ - θ0‖ < δ → ∀ θ₂ ∈ Θ, ‖θ₂ - θ0‖ < δ → ∀ h x,
      |ψ θ₁ h x - ψ θ₂ h x| ≤ ψd x * ‖θ₁ - θ₂‖)
    {θh : ℕ → Ω → Fin d → ℝ} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ h, x <
      |empProc (μ.map (X 0)) (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|}) atTop
        (𝓝 0) := by
  intro x hx
  refine tendsto_measure_exists_of_forall (s := fun h (n : ℕ) => {ω | x <
    |empProc (μ.map (X 0)) (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|}) fun h => ?_
  have hθ0δ : ‖θ0 - θ0‖ < δ := by simpa using hδ
  set A : Set (Fin d → ℝ) := {θ | θ ∈ Θ ∧ ‖θ - θ0‖ < δ} with hAdef
  set f : A → 𝒳 → ℝ := fun θ => ψ θ h - ψ θ0 h with hfdef
  have hrange : diffClass (fun θ (_ : Unit) => ψ θ h) Θ θ0 δ = range f := by
    ext g
    constructor
    · rintro ⟨θ, hθΘ, hθδ, -, rfl⟩
      exact ⟨⟨θ, hθΘ, hθδ⟩, rfl⟩
    · rintro ⟨⟨θ, hθΘ, hθδ⟩, rfl⟩
      exact ⟨θ, hθΘ, hθδ, (), rfl⟩
  have hA : ∀ θ ∈ A, ∀ i, |θ i| ≤ ‖θ0‖ + δ := by
    rintro θ ⟨-, hθδ⟩ i
    calc |θ i| = ‖θ i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖θ‖ := norm_le_pi_norm θ i
      _ = ‖θ0 + (θ - θ0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖θ0‖ + ‖θ - θ0‖ := norm_add_le _ _
      _ ≤ ‖θ0‖ + δ := by linarith
  have hfm : ∀ θ, Measurable (f θ) := fun θ => (hψm _ h).sub (hψm θ0 h)
  have hlipA : ∀ s t : A, ∀ z, |f s z - f t z| ≤ dist s t * ψd z := by
    intro s t z
    simp only [hfdef, Pi.sub_apply, sub_sub_sub_cancel_right]
    rw [Subtype.dist_eq, dist_eq_norm, mul_comm]
    exact hlip s s.2.1 s.2.2 t t.2.1 t.2.2 h z
  have hf0 : MemLp (f ⟨θ0, hθ0, hθ0δ⟩) 2 (μ.map (X 0)) := by
    simp only [hfdef, sub_self]; exact MemLp.zero
  have hJ : l2BracketingIntegral (μ.map (X 0)) 1
      (diffClass (fun θ (_ : Unit) => ψ θ h) Θ θ0 δ) ≠ ⊤ := by
    rw [hrange]
    exact l2BracketingIntegral_ne_top_of_lipschitz_box (by positivity) hA hfm hf0 hψdm hψd0
      hψd2 hlipA
  have hL2 : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ _ : Unit,
      eLpNorm (ψ θ h - ψ θ0 h) 2 (μ.map (X 0)) < ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨ρ, hρ, hρ'⟩ := eLpNorm_sub_lt_of_lipschitz (ψ := fun θ (_ : Unit) => ψ θ h) (Θ := A)
      (fun θ _ => hψm θ h) hψd2 (fun θ hθ _ z => by
        rw [mul_comm]; exact hlip θ hθ.1 hθ.2 θ0 hθ0 hθ0δ h z) ε hε
    exact ⟨min ρ δ, lt_min hρ hδ, fun θ hθ hθρ _ =>
      hρ' θ ⟨hθ, hθρ.trans_le (min_le_right _ _)⟩ (hθρ.trans_le (min_le_left _ _)) ()⟩
  have := tendsto_measure_empProc_sub_of_l2Bracketing hX hind hid
    (ψ := fun θ (_ : Unit) => ψ θ h) hθ0 hδ
    (fun g hg => by rw [hrange] at hg; obtain ⟨θ, rfl⟩ := hg; exact hfm θ) hJ hL2 hθ hcons x hx
  simpa using this

/-- **Example 3.3.7** (Lipschitz functions, p. 420), the representation (3.3.6) in the form
`√nΨ̇(θ̂ₙ − θ₀) = −𝔾ₙψ_{θ₀} + o_{P*}(1)`: under the hypotheses of
`tendsto_measure_empProc_sub_of_lipschitz`, with `ψ_{θ₀,h} ∈ L₂(P)`, `θ ↦ Pψ_θ` differentiable
at its zero `θ₀` within `Θ` with nonsingular derivative `Ψ̇`, and `√nℙₙψ_{θ̂ₙ} → 0` in outer
probability ("near zeros"). With a continuous linear left inverse `G` of `Ψ̇`
(`exists_continuousLinearMap_leftInverse`), `tendsto_measure_sub_leftInverse` gives the book's
`√n(θ̂ₙ − θ₀) = −Ψ̇⁻¹𝔾ₙψ_{θ₀} + o_{P*}(1)` (`tendsto_measure_sub_iid_of_lipschitz`). -/
theorem tendsto_measure_linearization_iid_of_lipschitz [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) [Fintype H] {ψ : (Fin d → ℝ) → H → 𝒳 → ℝ}
    (hψm : ∀ θ h, Measurable (ψ θ h)) {Θ : Set (Fin d → ℝ)} {θ0 : Fin d → ℝ} (hθ0 : θ0 ∈ Θ)
    (hψ2 : ∀ h, MemLp (ψ θ0 h) 2 (μ.map (X 0)))
    {δ : ℝ} (hδ : 0 < δ) {ψd : 𝒳 → ℝ} (hψdm : Measurable ψd) (hψd0 : ∀ x, 0 ≤ ψd x)
    (hψd2 : MemLp ψd 2 (μ.map (X 0)))
    (hlip : ∀ θ₁ ∈ Θ, ‖θ₁ - θ0‖ < δ → ∀ θ₂ ∈ Θ, ‖θ₂ - θ0‖ < δ → ∀ h x,
      |ψ θ₁ h x - ψ θ₂ h x| ≤ ψd x * ‖θ₁ - θ₂‖)
    {Ψn : ℕ → Ω → (Fin d → ℝ) → LInf H} {Ψ : (Fin d → ℝ) → LInf H}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, ψ θ h x ∂(μ.map (X 0))) {Ψ' : (Fin d → ℝ) →L[ℝ] LInf H}
    (hdiff : HasFDerivWithinAt Ψ Ψ' Θ θ0) (hinj : Function.Injective Ψ')
    (hzero : Ψ θ0 = 0) {θh : ℕ → Ω → Fin d → ℝ} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψ' (θh n ω - θ0) +
      Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)‖}) atTop (𝓝 0) := by
  have hr : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt n :=
    (eventually_gt_atTop 0).mono fun n hn => Real.sqrt_pos.2 (by exact_mod_cast hn)
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have hint0 : ∀ h, Integrable (ψ θ0 h) (μ.map (X 0)) := fun h =>
    (hψ2 h).integrable one_le_two
  have hθ0δ : ‖θ0 - θ0‖ < δ := by simpa using hδ
  have hint : ∀ θ ∈ Θ, ‖θ - θ0‖ < δ → ∀ h, Integrable (ψ θ h) (μ.map (X 0)) := by
    intro θ hθ hθδ h
    have hd : Integrable (ψ θ h - ψ θ0 h) (μ.map (X 0)) :=
      ((hψd2.integrable one_le_two).mul_const ‖θ - θ0‖).mono'
        ((hψm θ h).sub (hψm θ0 h)).aestronglyMeasurable (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, Pi.sub_apply]; exact hlip θ hθ hθδ θ0 hθ0 hθ0δ h z)
    simpa using hd.add (hint0 h)
  obtain ⟨G, hG⟩ := exists_continuousLinearMap_leftInverse hinj
  have h334 := tendsto_measure_empProc_sub_of_lipschitz hX hind hid hψm hθ0 hδ hψdm hψd0 hψd2
    hlip hθ hcons
  have hstoch := stochastic_condition_iid_of_local hδ hint0 hint hΨn hΨ hθ hcons
    (fun ε hε => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h334 ε hε)
      (fun _ => zero_le) fun n => measure_mono fun ω ⟨h, hh⟩ => ⟨h, by
        have : ε ≤ ε * (1 + Real.sqrt n * ‖θh n ω - θ0‖) := by
          have : 0 ≤ Real.sqrt n * ‖θh n ω - θ0‖ := by positivity
          nlinarith
        linarith⟩)
  have hZbdd := exists_eventually_measure_lt_norm_le_of_memLp hX hind hid (fun h => hψm θ0 h)
    hψ2 (Z := fun (n : ℕ) ω => Real.sqrt n • (Ψn n ω θ0 - Ψ θ0))
    (fun n ω h => sqrt_smul_sub_apply hΨn hΨ n ω θ0 h)
  exact tendsto_measure_linearization (Ω := fun _ => Ω) (μ := fun _ => μ) (Ψn := Ψn) hr hθ
    hstoch hZbdd hdiff (exists_pos_mul_norm_le_of_leftInverse G hG) hzero hnear hcons

/-- **Example 3.3.7, the book's form of (3.3.6)** (p. 420): `√n(θ̂ₙ − θ₀) =
−Ψ̇⁻¹𝔾ₙψ_{θ₀} + o_{P*}(1)` for every continuous linear left inverse `Ψ̇⁻¹ = G` of `Ψ̇`. -/
theorem tendsto_measure_sub_iid_of_lipschitz [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) [Fintype H] {ψ : (Fin d → ℝ) → H → 𝒳 → ℝ}
    (hψm : ∀ θ h, Measurable (ψ θ h)) {Θ : Set (Fin d → ℝ)} {θ0 : Fin d → ℝ} (hθ0 : θ0 ∈ Θ)
    (hψ2 : ∀ h, MemLp (ψ θ0 h) 2 (μ.map (X 0)))
    {δ : ℝ} (hδ : 0 < δ) {ψd : 𝒳 → ℝ} (hψdm : Measurable ψd) (hψd0 : ∀ x, 0 ≤ ψd x)
    (hψd2 : MemLp ψd 2 (μ.map (X 0)))
    (hlip : ∀ θ₁ ∈ Θ, ‖θ₁ - θ0‖ < δ → ∀ θ₂ ∈ Θ, ‖θ₂ - θ0‖ < δ → ∀ h x,
      |ψ θ₁ h x - ψ θ₂ h x| ≤ ψd x * ‖θ₁ - θ₂‖)
    {Ψn : ℕ → Ω → (Fin d → ℝ) → LInf H} {Ψ : (Fin d → ℝ) → LInf H}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, ψ θ h x ∂(μ.map (X 0))) {Ψ' : (Fin d → ℝ) →L[ℝ] LInf H}
    (hdiff : HasFDerivWithinAt Ψ Ψ' Θ θ0) (G : LInf H →L[ℝ] (Fin d → ℝ))
    (hG : ∀ v, G (Ψ' v) = v)
    (hzero : Ψ θ0 = 0) {θh : ℕ → Ω → Fin d → ℝ} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • (θh n ω - θ0) -
      G (-(Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)))‖}) atTop (𝓝 0) :=
  tendsto_measure_sub_leftInverse (Ω := fun _ => Ω) (μ := fun _ => μ)
    (Z := fun (n : ℕ) ω => Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)) G.lipschitzWith hG
    (tendsto_measure_linearization_iid_of_lipschitz hX hind hid hψm hθ0 hψ2 hδ hψdm hψd0 hψd2
      hlip hΨn hΨ hdiff (fun v w hvw => by rw [← hG v, ← hG w, hvw]) hzero hθ hcons hnear)

end Lipschitz

/-! ### Example 3.3.9: median and median deviation -/

section Median

/-- The first coordinate `x ↦ sign((x − μ)/σ)` of the median and median deviation criterion
`ψ_{μ,σ}` of Example 3.3.9 (p. 421), with Mathlib's `Real.sign` (`sign 0 = 0`). -/
noncomputable def medianScore₁ (μ σ : ℝ) : ℝ → ℝ := fun x => Real.sign ((x - μ) / σ)

/-- The second coordinate `x ↦ sign(|(x − μ)/σ| − β)` of `ψ_{μ,σ}` in Example 3.3.9. -/
noncomputable def medianScore₂ (β μ σ : ℝ) : ℝ → ℝ := fun x => Real.sign (|(x - μ) / σ| - β)

/-- The class `{ψ_{μ,σ,1} : μ ∈ ℝ, σ > 0}` of Example 3.3.9. -/
def medianClass₁ : Set (ℝ → ℝ) := {f | ∃ μ σ : ℝ, 0 < σ ∧ f = medianScore₁ μ σ}

/-- The class `{ψ_{μ,σ,2} : μ ∈ ℝ, σ > 0}` of Example 3.3.9. -/
def medianClass₂ (β : ℝ) : Set (ℝ → ℝ) := {f | ∃ μ σ : ℝ, 0 < σ ∧ f = medianScore₂ β μ σ}

/-- `sign` is nondecreasing. -/
theorem monotone_real_sign : Monotone Real.sign := by
  intro a b hab
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg ha]
    rcases Real.sign_apply_eq b with h | h | h <;> rw [h] <;> norm_num
  · rw [Real.sign_zero]
    rcases eq_or_lt_of_le hab with rfl | hb
    · rw [Real.sign_zero]
    · rw [Real.sign_of_pos hb]; norm_num
  · rw [Real.sign_of_pos ha, Real.sign_of_pos (ha.trans_le hab)]

/-- The affine functions `x ↦ ax + b` on `ℝ`, a two-dimensional space. -/
def affineFunctions : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {(id : ℝ → ℝ), fun _ => 1}

instance : FiniteDimensional ℝ affineFunctions :=
  FiniteDimensional.span_of_finite ℝ (Set.toFinite _)

theorem affine_mem_affineFunctions (a b : ℝ) : (fun x : ℝ => a * x + b) ∈ affineFunctions := by
  have h1 : (id : ℝ → ℝ) ∈ affineFunctions := Submodule.subset_span (by simp)
  have h2 : (fun _ : ℝ => (1 : ℝ)) ∈ affineFunctions := Submodule.subset_span (by simp)
  have := affineFunctions.add_mem (affineFunctions.smul_mem a h1) (affineFunctions.smul_mem b h2)
  convert this using 1
  funext x
  simp [smul_eq_mul]

/-- **Example 3.3.9, the first coordinate class is VC-subgraph** (p. 421: "the class of
functions `x ↦ (x − μ)/σ` belongs to a finite-dimensional vector space and hence is a VC-class.
Next the stability properties of VC-classes show that the two coordinate functions of the
functions `ψ_{μ,σ}` also run through VC-classes"): Lemma 2.6.16 and Lemma 2.6.20 (viii). -/
theorem isVCSubgraph_medianClass₁ : IsVCSubgraph medianClass₁ := by
  refine ((isVCSubgraph_of_subset_finiteDimensional affineFunctions subset_rfl).comp_monotone
    monotone_real_sign).mono ?_
  rintro _ ⟨μ, σ, -, rfl⟩
  refine ⟨fun x => σ⁻¹ * x + -(μ / σ), affine_mem_affineFunctions _ _, ?_⟩
  funext x
  simp only [Function.comp_apply, medianScore₁]
  congr 1
  ring

/-- **Example 3.3.9, the second coordinate class is VC-subgraph** (p. 421): `|g| = g ∨ (−g)` for
affine `g` (Lemma 2.6.20 (ii)), a constant shift (Lemma 2.6.20 (v)) and the monotone `sign`
(Lemma 2.6.20 (viii)). -/
theorem isVCSubgraph_medianClass₂ (β : ℝ) : IsVCSubgraph (medianClass₂ β) := by
  have hV := isVCSubgraph_of_subset_finiteDimensional affineFunctions subset_rfl
  refine ((((hV.sup hV).add_fun fun _ => -β)).comp_monotone monotone_real_sign).mono ?_
  rintro _ ⟨μ, σ, -, rfl⟩
  refine ⟨_, ⟨_, ⟨fun x => σ⁻¹ * x + -(μ / σ), affine_mem_affineFunctions _ _,
    fun x => -σ⁻¹ * x + μ / σ, affine_mem_affineFunctions _ _, rfl⟩, rfl⟩, ?_⟩
  funext x
  simp only [Function.comp_apply, medianScore₂, Pi.add_apply, Pi.sup_apply]
  congr 1
  have : -σ⁻¹ * x + μ / σ = -((x - μ) / σ) := by ring
  have h2 : σ⁻¹ * x + -(μ / σ) = (x - μ) / σ := by ring
  rw [this, h2, ← abs_eq_max_neg]
  ring

/-- **Example 3.3.9: pointwise separability depends on the sign convention** (p. 421: "Since
they are uniformly bounded and pointwise separable, they are universally Donsker"). The book
leaves `sign 0` unspecified. Under the standard convention `sign 0 = 0` (Mathlib's `Real.sign`),
the class `{ψ_{μ,σ,1} : μ ∈ ℝ, σ > 0} = {x ↦ sign(x − μ)}` is not pointwise separable (§2.3.3,
p. 180, in the library's form `IsPointwiseSeparable`) under any atomless law `P`, so the book's
claim is false for that convention; a fortiori it is not pointwise measurable (Example 2.3.4,
p. 174), which is not stated separately here. Proof: a countable
subclass `𝓖` has countably many jump points `μ`, and at a sample point `y ∉` that set the value
`sign(y − y) = 0` of `ψ_{y,1,1}` cannot be approximated by values `±1` of members of `𝓖`. So
Theorem 2.5.2 cannot be applied as the book does under this convention. Under a one-sided
convention (`sign 0 = 1`, say) the class is pointwise separable, and the Donsker property itself
is not refuted (the one-sided version
differs from `ψ_{μ,σ,1}` only on `{x = μ}`, so that for atomless `P` the two empirical processes
differ by at most `n^{-1/2}` uniformly when there are no ties; this is not formalized). -/
theorem not_isPointwiseSeparable_medianClass₁ (P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] (𝓖 : Set (ℝ → ℝ)) : ¬ IsPointwiseSeparable P medianClass₁ 𝓖 := by
  rintro ⟨h𝓖, h𝓖c, hsep⟩
  obtain ⟨N, hN0, hN⟩ := hsep 1
  set Q : Set ℝ := ⋃ g ∈ 𝓖, {x | g x = 0} with hQdef
  have hQc : Q.Countable := by
    refine h𝓖c.biUnion fun g hg => ?_
    obtain ⟨μ, σ, hσ, rfl⟩ := h𝓖 hg
    refine (Set.countable_singleton μ).mono fun x hx => ?_
    simp only [Set.mem_ofPred_eq, medianScore₁, Real.sign_eq_zero_iff, div_eq_zero_iff,
      hσ.ne', or_false, sub_eq_zero] at hx
    exact hx
  have hB : Measure.pi (fun _ : Fin 1 => P) (N ∪ Function.eval 0 ⁻¹' Q) = 0 :=
    measure_union_null hN0 (Measure.pi_eval_preimage_null _ (hQc.measure_zero P))
  obtain ⟨y, hy⟩ : (N ∪ Function.eval 0 ⁻¹' Q)ᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    rw [h, measure_univ] at hB
    exact one_ne_zero hB
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_preimage,
    Function.eval] at hy
  obtain ⟨hyN, hyQ⟩ := hy
  obtain ⟨g, hg, -, hlim⟩ := hN y hyN (medianScore₁ (y 0) 1) ⟨y 0, 1, one_pos, rfl⟩
  have h0 : medianScore₁ (y 0) 1 (y 0) = 0 := by simp [medianScore₁, Real.sign_zero]
  have hlim0 := hlim 0
  rw [h0] at hlim0
  have hone : ∀ m, |g m (y 0)| = 1 := by
    intro m
    obtain ⟨μ, σ, hσ, hgm⟩ := h𝓖 (hg m)
    have hne : g m (y 0) ≠ 0 := fun h => hyQ (Set.mem_biUnion (hg m) h)
    rw [hgm] at hne ⊢
    rcases Real.sign_apply_eq_of_ne_zero ((y 0 - μ) / σ)
      (fun h => hne (by simp [medianScore₁, h, Real.sign_zero])) with h | h <;>
      simp [medianScore₁, h]
  have := (Metric.tendsto_nhds.1 hlim0) (1 / 2) (by norm_num)
  obtain ⟨m, hm⟩ := this.exists
  rw [Real.dist_eq, sub_zero, hone m] at hm
  norm_num at hm

/-- The hypotheses of `not_isPointwiseSeparable_medianClass₁` hold for the standard normal
law. -/
example (𝓖 : Set (ℝ → ℝ)) : ¬ IsPointwiseSeparable (gaussianReal 0 1) medianClass₁ 𝓖 := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    ⟨fun x => gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton (a := x))⟩
  exact not_isPointwiseSeparable_medianClass₁ _ 𝓖

end Median

/-! ### Non-vacuity -/

section Examples

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

/-- Example 3.3.8, (3.3.4), is not vacuous: for i.i.d. integrable real `Xᵢ`, the nonlinear
criterion `ψ_θ(x) = (x − θ)²` (Taylor bound with `ψ̇_{θ₀}(x)v = −2(x − θ₀)v` and `M = 1`) and
the sample mean `θ̂ₙ`, which is consistent by the law of large numbers,
`𝔾ₙ(ψ_{θ̂ₙ} − ψ_{θ₀}) = o_{P*}(1 + √n|θ̂ₙ − θ₀|)`. -/
example (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h1 : Integrable (X 0) μ) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ _ : Unit,
      ε * (1 + Real.sqrt n *
        ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - ∫ ω, X 0 ω ∂μ‖) <
      |empProc (μ.map (X 0))
        ((fun x => (x - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) ^ 2) -
          fun x => (x - ∫ ω, X 0 ω ∂μ) ^ 2) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set θ0 := ∫ ω, X 0 ω ∂μ
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have hP : Integrable (fun x : ℝ => x) (μ.map (X 0)) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable (hX 0).aemeasurable).2 h1
  have hpair : Pairwise fun i j => IndepFun (X i) (X j) μ := fun i j hij => hind.indepFun hij
  have hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
      ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - θ0‖}) atTop (𝓝 0) := fun ε hε => by
    simpa [Real.norm_eq_abs] using
      tendsto_measure_lt_abs_avg_sub hX hpair hid measurable_id h1 hε
  exact tendsto_measure_empProc_sub_of_taylor (E := ℝ) (H := Unit) hX hpair hid
    (ψ := fun θ _ x => (x - θ) ^ 2) (fun θ _ => (measurable_id.sub_const θ).pow_const 2)
    (Θ := univ) (θ0 := θ0) (L := fun _ x => (-2 * (x - θ0)) • ContinuousLinearMap.id ℝ ℝ)
    (fun _ v => by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      exact ((measurable_id.sub_const θ0).const_mul (-2)).mul_const v)
    (fun _ v => by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      exact ((hP.sub (integrable_const θ0)).const_mul (-2)).mul_const v)
    (M := fun _ => 1) measurable_const (fun _ => zero_le_one) (integrable_const 1) one_pos
    (fun θ _ _ _ x => by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs, one_mul]
      have : (x - θ) ^ 2 - (x - θ0) ^ 2 - -2 * (x - θ0) * (θ - θ0) = (θ - θ0) ^ 2 := by ring
      rw [this, abs_of_nonneg (sq_nonneg _)])
    (θh := fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) (fun _ _ => mem_univ _)
    hcons

/-- Example 3.3.8, (3.3.6), is not vacuous: for i.i.d. square-integrable real `Xᵢ`, the mean
criterion `ψ_θ(x) = x − θ` (zero `θ₀ = EX₀`, derivative `Ψ̇v = −v`) and its exact zero, the
sample mean `θ̂ₙ`, satisfy all hypotheses of `tendsto_measure_linearization_iid_of_taylor`. -/
example (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h2 : MemLp (X 0) 2 μ)
    {Ψn : ℕ → Ω → ℝ → LInf Unit} {Ψ : ℝ → LInf Unit}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, (x - θ) ∂(μ.map (X 0))) :
    ∃ Ψ' : ℝ →L[ℝ] LInf Unit, (∀ v h, Ψ' v h = -v) ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε <
        ‖Real.sqrt n • Ψ' ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - ∫ ω, X 0 ω ∂μ) +
          Real.sqrt n • (Ψn n ω (∫ ω, X 0 ω ∂μ) - Ψ (∫ ω, X 0 ω ∂μ))‖}) atTop (𝓝 0) := by
  set θ0 := ∫ ω, X 0 ω ∂μ with hθ0def
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have h1 : Integrable (X 0) μ := h2.integrable one_le_two
  have hP2 : MemLp (fun x : ℝ => x) 2 (μ.map (X 0)) :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable (hX 0).aemeasurable).2 h2
  have hP : Integrable (fun x : ℝ => x) (μ.map (X 0)) := hP2.integrable one_le_two
  have hpair : Pairwise fun i j => IndepFun (X i) (X j) μ := fun i j hij => hind.indepFun hij
  obtain ⟨Ψ', hΨ'⟩ := exists_continuousLinearMap_integral (E := ℝ) (H := Unit)
    (P := μ.map (X 0)) (L := fun _ _ => -ContinuousLinearMap.id ℝ ℝ)
    (fun _ v => integrable_const _)
  have hΨ'v : ∀ v h, Ψ' v h = -v := fun v h => by
    rw [hΨ']; simp
  refine ⟨Ψ', hΨ'v, ?_⟩
  have hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
      ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - θ0‖}) atTop (𝓝 0) := fun ε hε => by
    simpa [Real.norm_eq_abs] using
      tendsto_measure_lt_abs_avg_sub hX hpair hid measurable_id h1 hε
  have hm : ∫ x, x ∂(μ.map (X 0)) = θ0 := by
    have := integral_map (μ := μ) (hX 0).aemeasurable
      (aestronglyMeasurable_id (μ := μ.map (X 0)))
    simpa using this
  have hzero : Ψ θ0 = 0 := by
    ext h
    rw [hΨ, integral_sub hP (integrable_const θ0), hm]
    simp
  have hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n •
      Ψn n ω ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω)‖}) atTop (𝓝 0) := by
    intro ε hε
    have hz : ∀ (n : ℕ) ω, Ψn n ω ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) = 0 := by
      intro n ω
      ext h
      rw [hΨn, Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => X i ω) n]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        simp only [FunLike.coe_zero, Pi.zero_apply]
        field_simp
        ring
    have hempty : ∀ n : ℕ, {ω | ε < ‖Real.sqrt n •
        Ψn n ω ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω)‖} = ∅ := fun n => by
      ext ω; simp [hz, not_lt.2 hε.le]
    simp only [hempty, measure_empty]
    exact tendsto_const_nhds
  exact tendsto_measure_linearization_iid_of_taylor (E := ℝ) (H := Unit) hX hind hid
    (ψ := fun θ _ x => x - θ) (fun θ _ => measurable_id.sub_const θ) (Θ := univ) (θ0 := θ0)
    (fun _ => hP2.sub (memLp_const θ0)) (L := fun _ _ => -ContinuousLinearMap.id ℝ ℝ)
    (fun _ _ => measurable_const) (fun _ _ => integrable_const _) (M := fun _ => 0)
    measurable_const (fun _ => le_rfl) (integrable_const 0) one_pos
    (fun θ _ _ _ x => by simp) hΨn hΨ hΨ'
    (fun v w hvw => by
      have := congrArg (fun z : LInf Unit => z ()) hvw
      simp only [hΨ'v] at this
      linarith)
    hzero (θh := fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
    (fun _ _ => mem_univ _) hcons hnear

/-- Example 3.3.7 is not vacuous: for i.i.d. integrable real `Xᵢ`, the non-differentiable
criterion `ψ_θ(x) = |x − θ|` on `ℝ¹` is Lipschitz in `θ` with `ψ̇ = 1`, and for the sample mean
`θ̂ₙ` (consistent by the law of large numbers) `𝔾ₙ(ψ_{θ̂ₙ} − ψ_{θ₀}) → 0` in outer
probability. -/
example (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h1 : Integrable (X 0) μ) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ _ : Unit, x <
      |empProc (μ.map (X 0))
        ((fun z => |z - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω|) -
          fun z => |z - ∫ ω, X 0 ω ∂μ|) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set θ0 := ∫ ω, X 0 ω ∂μ
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have hpair : Pairwise fun i j => IndepFun (X i) (X j) μ := fun i j hij => hind.indepFun hij
  have hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
      ‖(fun _ : Fin 1 => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) - fun _ => θ0‖}) atTop
        (𝓝 0) := fun ε hε => by
    have hn : ∀ a b : ℝ, ‖(fun _ : Fin 1 => a) - fun _ => b‖ = |a - b| := fun a b => by
      rw [show ((fun _ : Fin 1 => a) - fun _ => b) = fun _ => a - b from rfl, pi_norm_const,
        Real.norm_eq_abs]
    simpa [hn] using tendsto_measure_lt_abs_avg_sub hX hpair hid measurable_id h1 hε
  exact tendsto_measure_empProc_sub_of_lipschitz (d := 1) (H := Unit) hX hind hid
    (ψ := fun θ _ z => |z - θ 0|) (fun θ _ => (continuous_id.sub continuous_const).abs.measurable)
    (Θ := univ) (θ0 := fun _ => θ0) (mem_univ _) one_pos (ψd := fun _ => 1) measurable_const
    (fun _ => zero_le_one) (memLp_const 1)
    (fun θ₁ _ _ θ₂ _ _ _ z => by
      rw [one_mul]
      calc |(|z - θ₁ 0| - |z - θ₂ 0|)| ≤ |(z - θ₁ 0) - (z - θ₂ 0)| :=
            abs_abs_sub_abs_le_abs_sub _ _
        _ = ‖(θ₁ - θ₂) 0‖ := by
            rw [Real.norm_eq_abs, Pi.sub_apply, ← abs_neg]; congr 1; ring
        _ ≤ ‖θ₁ - θ₂‖ := norm_le_pi_norm _ 0)
    (θh := fun (n : ℕ) ω _ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) (fun _ _ => mem_univ _)
    hcons

end Examples

end ZEstimator

end EmpiricalProcess

