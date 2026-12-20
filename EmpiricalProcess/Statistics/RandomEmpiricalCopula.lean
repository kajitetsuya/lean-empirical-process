/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalLipschitz
import EmpiricalProcess.Statistics.RandomEmpiricalSurvivalBivariate
import EmpiricalProcess.Weak.ConvexProcesses

/-!
# The copula process indexed by smooth functions: Corollary 3.13.21

van der Vaart and Wellner (2023), §3.13.4.3, Corollary 3.13.21 (p. 583). Given an i.i.d. sample
`X₁, X₂, …` in `ℝ^d` with law `P`, marginal distribution functions `η₀ = (η₀,₁, …, η₀,d)` and
marginal empirical distribution functions `η̂ₙ = (η̂ₙ,₁, …, η̂ₙ,d)`, the copula estimator
indexed by `θ : ℝ^d → ℝ` is `Ĉₙθ = n⁻¹ ∑ᵢ θ(η̂ₙ(Xᵢ)) = ℙₙ θ∘η̂ₙ` (pseudo-observations
`êₙ,ᵢ = η̂ₙ(Xᵢ)`), an estimator of `C₀θ = Pθ∘η₀`. The corollary asserts that
`√n(Ĉₙθ − C₀θ)` converges in `ℓ^∞(Θ)` for a class `Θ` of continuously differentiable functions
with `sup_u ‖θ̇(u)‖_∞ ≤ 1` and `J(1, Θ | 1, L₂) < ∞`, the limit being `𝔾_{η₀}[f_{θ,η₀} + g_{θ,η₀}]`
(proof, p. 583) with `f_{θ,η₀} = θ∘η₀` and `g_{θ,η₀}(x) = ∫ θ̇(η₀(z)) (1{xⱼ ≤ zⱼ})ⱼ dP(z)`.

## Method

The book's proof: `√n(Ĉₙθ − C₀θ) = 𝔾ₙ(θ∘η̂ₙ − θ∘η₀) + 𝔾ₙθ∘η₀ + √n P(θ∘η̂ₙ − θ∘η₀)`. The
first term vanishes uniformly by Lemma 3.13.15 (`tendsto_measure_sup_empProc_comp_of_lipschitz`).
The drift is linearized by Lemma 3.13.16 to `P θ̇(η₀)√n(η̂ₙ − η₀)`, which by Fubini is
`𝔾ₙ g_{θ,η₀}` (`integral_apply_sqrt_mul_margEmpCdf_sub`). Lemma 3.13.16 is false as stated
(`sin_class_counterexample`); here the drift is linearized under **uniformly equicontinuous
derivatives**, deterministically and uniformly over the directions of a bounded set
(`abs_sqrt_mul_integral_sub_sub_integral_le`), so asymptotic tightness of `√n(η̂ₙ − η₀)` turns
it into a statement in outer probability without a compactness argument.

## Main results

* `tendsto_measure_sup_smoothPlugin_sub_empProc_add_deriv`: the abstract form, for any sample
  space, any second-countable normed space `V` of values of `η₀`, and local parameters acting
  through `ev`: `√n(ℙₙθ_t(η̂ₙ) − Pθ_t(η₀)) = 𝔾ₙθ_t(η₀) + P Dθ_t(η₀)(ev ĥₙ) + o_P(1)` uniformly.
* `tendsto_measure_sup_copulaSmooth_sub_empProc`: **Corollary 3.13.21, asymptotic
  linearity**, `√n(Ĉₙθ_t − C₀θ_t) = 𝔾ₙ(f_t + g_t) + o_P(1)` uniformly in `t`, with the limit
  theory of the marginal empirical processes as a hypothesis.
* `weakConv_copulaSmooth`: **Corollary 3.13.21**: weak convergence of `√n(Ĉₙ − C₀)` in
  `ℓ^∞(T)` to the limit `ν` of `(𝔾ₙ(f_t + g_t))_t`, given the Donsker property of the class of
  influence functions.
* `tendsto_measure_sup_copulaSmooth_sub_empProc_canon`: the asymptotic linearity for the
  canonical i.i.d. sample with the limit theory of the marginal empirical processes derived
  (multivariate Donsker theorem through `marginalPathEval`), under atomless marginals.
* Non-vacuity: `tendsto_measure_sup_smoothPlugin_sinCosMixture_canon` (the abstract form, any
  law on `ℝ`, a random local parameter); `tendsto_measure_sup_copulaSmooth_sub_empProc_tent`
  (Corollary 3.13.21, asymptotic linearity, for `d = 2` with every hypothesis discharged: the law
  of `(U, tent(U))` and `θ_p(u) = η(θ sin(u₁ + u₂) + (1 − θ) cos(u₁ + u₂))`);
  `weakConv_copulaSmooth_tent_sin` (Corollary 3.13.21, weak convergence, with the Donsker
  hypothesis discharged, for the one-point class `θ(u) = sin(u₁ + u₂)`).
* `weakConv_copulaSmooth_canon`: weak convergence for the canonical sample, given `hGν`;
  `measurable_smoothCopulaInfluence`, `abs_smoothCopulaInfluence_le`.

## Deviations from the book

* **Uniformly equicontinuous derivatives** (`hc`) are assumed in addition to the book's
  hypotheses, because the book's proof applies Lemma 3.13.16, which is false as stated.
  Uniform continuous marginals also admit a counterexample on the literal cube-domain
  class (`not_weakConv_copulaRotationCubeProc_canon`).
  When a marginal has atoms, Corollary 3.13.21 is false as stated, and the conclusion fails for
  a class satisfying every hypothesis on the class except `hc`
  (`not_tendsto_measure_sup_copulaSmooth_sub_empProc_copulaAtom` and
  `not_weakConv_copulaSmooth_copulaAtom`, module
  `EmpiricalProcess.Statistics.RandomEmpiricalCopulaAtom`: `P₀ = (δ₀ + δ₁)/2`,
  `θₖ(u) = sin((k + 1)(u − 1/2))/(k + 1)`).
* The functions `θ_t` are defined, differentiable and bounded by `B` on all of `ℝ^d` (the book:
  on `[0, 1]^d`; the ranges of `η₀` and `η̂ₙ` lie in `[0, 1]^d`, but the proof of Lemma 3.13.15
  evaluates `θ` at `η₀ + n^{-1/2}h₀` for `h₀` in compact sets). The derivative bound is
  `‖Dθ_t‖ ≤ L` in the operator norm of `(ℝ^d, ‖·‖_∞)` for any `L` (the book's
  `sup_u ‖θ̇(u)‖_∞ ≤ 1` bounds every partial derivative by `1`, i.e. `L = d`). A class of the
  book on `[0, 1]^d` must therefore be extended to `ℝ^d` preserving the uniform bound, the
  uniform equicontinuity of the derivatives and the entropy condition on balls; this file does
  not prove that such an extension exists.
* The entropy condition is `J(τ, Θ_R | B, L₂) → 0` as `τ ↓ 0` on the restrictions to closed
  balls, as in the library's Lemma 3.13.15 (possibly stronger than `J(1, Θ | 1, L₂) < ∞`);
  "suitably measurable" is replaced by a countable index set.
* The limit theory of `√n(η̂ₙ − η₀)` enters as asymptotic concentration on compacta of local
  parameters (`htight`), derived for the canonical sample when the marginals have no atoms
  (the book needs no continuity for the convergence; atomless marginals are a hypothesis of the
  method used to derive `htight`).
* The Donsker property of `{f_t + g_t}` is a hypothesis (`hGν`) of `weakConv_copulaSmooth`,
  which identifies the limit as the law of the book's `𝔾_{η₀}[f_{θ,η₀} + g_{θ,η₀}]`. It
  follows from the book's hypotheses (uniform entropy of `{θ_t ∘ η₀}`; each summand of `g_t` is
  a function of `xⱼ` of variation at most `L`), but this is not formalized; it is discharged
  only for a one-point class (`weakConv_copulaSmooth_tent_sin`).

## Not formalized

The Donsker property of `{f_t + g_t}` for infinite classes; the representation of the limit as
`(𝔾_{C₀} f_θ)` with `f_θ(u) = θ(u) + ∫ θ̇(s)(1{uⱼ ≤ sⱼ})ⱼ dC₀(s)` when the marginals are
continuous (a change of variables); the corollary without uniform equicontinuity of the
derivatives when the marginals are continuous. Problem 3.13.2 (the copula process indexed by
orthant indicators) is in `EmpiricalProcess.Statistics.RandomEmpiricalCopulaOrthant`.
-/

namespace EmpiricalProcess

namespace RandomEmpirical

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

/-! ### The drift of a smooth class -/

section Drift

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **First-order Taylor bound under a modulus of the derivative**: if `‖Dθ u − Dθ v‖ ≤ ε`
whenever `‖u − v‖ < ρ`, then `|θ(a + w) − θ(a) − Dθ(a)w| ≤ ε‖w‖` for `‖w‖ < ρ`. -/
private theorem abs_sub_sub_fderiv_le_of_modulus {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ}
    (hd : ∀ u, HasFDerivAt θ (Dθ u) u) {ε ρ : ℝ}
    (hc : ∀ u v, ‖u - v‖ < ρ → ‖Dθ u - Dθ v‖ ≤ ε) (a w : V) (hw : ‖w‖ < ρ) :
    |θ (a + w) - θ a - Dθ a w| ≤ ε * ‖w‖ := by
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hw
  have hfdb : ∀ x ∈ ball a ρ, HasFDerivWithinAt θ (Dθ x) (ball a ρ) x :=
    fun x _ => (hd x).hasFDerivWithinAt
  have hmem : a + w ∈ ball a ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hw
  have := (convex_ball a ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le' hfdb
    (fun x hx => hc x a (by rwa [mem_ball, dist_eq_norm] at hx)) (mem_ball_self hρ) hmem
  rwa [add_sub_cancel_left, Real.norm_eq_abs] at this

/-- A derivative bounded by `L` makes `θ` `L`-Lipschitz. -/
private theorem abs_sub_le_of_norm_hasFDerivAt_le {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ}
    (hd : ∀ u, HasFDerivAt θ (Dθ u) u) {L : ℝ} (hL : ∀ u, ‖Dθ u‖ ≤ L) (u v : V) :
    |θ u - θ v| ≤ L * ‖u - v‖ := by
  have := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hd x).hasFDerivWithinAt) (fun x _ => hL x) (mem_univ v) (mem_univ u)
  rwa [Real.norm_eq_abs] at this

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **The drift of a smooth function along a bounded direction** (the deterministic step of
Lemma 3.13.16 used for Corollary 3.13.21): if `‖Dθ u − Dθ v‖ ≤ ε` whenever `‖u − v‖ < ρ`,
`|θ| ≤ B`, `‖Dθ‖ ≤ L`, and `‖c‖ ≤ M` with `n^{-1/2} M < ρ`, then
`|√n P(θ(η₀ + n^{-1/2}c) − θ(η₀)) − P Dθ(η₀)c| ≤ εM`. -/
theorem abs_sqrt_mul_integral_sub_sub_integral_le {P : Measure 𝒳} [IsProbabilityMeasure P]
    {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ} (hd : ∀ u, HasFDerivAt θ (Dθ u) u)
    (hDc : Continuous Dθ) {L : ℝ} (hL : ∀ u, ‖Dθ u‖ ≤ L) {B : ℝ} (hB : ∀ u, |θ u| ≤ B)
    {ε ρ : ℝ} (hε : 0 ≤ ε) (hc : ∀ u v, ‖u - v‖ < ρ → ‖Dθ u - Dθ v‖ ≤ ε)
    {η₀ c : 𝒳 → V} (hη₀ : Measurable η₀) (hcm : Measurable c) {M : ℝ}
    (hcM : ∀ z, ‖c z‖ ≤ M) {n : ℕ} (hn : 0 < n) (hnM : (Real.sqrt n)⁻¹ * M < ρ) :
    |Real.sqrt n * ∫ z, (θ (η₀ z + (Real.sqrt n)⁻¹ • c z) - θ (η₀ z)) ∂P -
      ∫ z, Dθ (η₀ z) (c z) ∂P| ≤ ε * M := by
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set s : ℝ := (Real.sqrt n)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 hsq
  have hss : Real.sqrt n * s = 1 := mul_inv_cancel₀ hsq.ne'
  set q : 𝒳 → ℝ := fun z => θ (η₀ z + s • c z) - θ (η₀ z) with hq
  set l : 𝒳 → ℝ := fun z => Dθ (η₀ z) (c z) with hl
  have hqm : Measurable q :=
    (hθc.measurable.comp (hη₀.add (hcm.const_smul s))).sub (hθc.measurable.comp hη₀)
  have hqi : Integrable q P := Integrable.of_bound hqm.aestronglyMeasurable (2 * B)
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      linarith [hB (η₀ z + s • c z), hB (η₀ z)])
  have hlm : AEStronglyMeasurable l P :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hDc.comp_aestronglyMeasurable hη₀.aestronglyMeasurable).prodMk
        hcm.aestronglyMeasurable)
  have hli : Integrable l P := Integrable.of_bound hlm (L * M) (Eventually.of_forall fun z => by
    refine ((Dθ (η₀ z)).le_opNorm (c z)).trans ?_
    exact mul_le_mul (hL _) (hcM z) (norm_nonneg _) ((norm_nonneg _).trans (hL (η₀ z))))
  have hpt : ∀ z, |q z - s * l z| ≤ ε * s * M := by
    intro z
    have hw : ‖s • c z‖ < ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hcM z) hs0.le) hnM
    have h := abs_sub_sub_fderiv_le_of_modulus hd hc (η₀ z) (s • c z) hw
    rw [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hs0] at h
    calc |q z - s * l z| ≤ ε * (s * ‖c z‖) := h
      _ ≤ ε * (s * M) := by gcongr; exact hcM z
      _ = ε * s * M := by ring
  have heq : Real.sqrt n * ∫ z, q z ∂P - ∫ z, l z ∂P =
      Real.sqrt n * ∫ z, (q z - s * l z) ∂P := by
    rw [integral_sub hqi (hli.const_mul s), integral_const_mul, mul_sub, ← mul_assoc, hss,
      one_mul]
  rw [heq, abs_mul, abs_of_pos hsq]
  have hbd : |∫ z, (q z - s * l z) ∂P| ≤ ε * s * M := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε * s * M)
      (Eventually.of_forall fun z => ?_)).trans
      (by simp)
    rw [Real.norm_eq_abs]; exact hpt z
  calc Real.sqrt n * |∫ z, (q z - s * l z) ∂P| ≤ Real.sqrt n * (ε * s * M) :=
        mul_le_mul_of_nonneg_left hbd hsq.le
    _ = ε * M := by
        rw [show Real.sqrt n * (ε * s * M) = (Real.sqrt n * s) * (ε * M) by ring, hss, one_mul]

end Drift


/-! ### The asymptotic linear expansion for a smooth class -/

section Expansion

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → 𝒳}

omit [MeasurableSpace 𝒳] in
/-- The directions in the unit enlargement of a compact set of local parameters are uniformly
bounded, when each member of the compact set acts through a bounded function. -/
private theorem exists_forall_mem_thickening_one_norm_le {H V : Type*} [PseudoMetricSpace H]
    [NormedAddCommGroup V] {ev : H → 𝒳 → V} (hev : ∀ h h' z, ‖ev h z - ev h' z‖ ≤ dist h h')
    {K : Set H} (hK : IsCompact K) (hb : ∀ h ∈ K, ∃ R, ∀ z, ‖ev h z‖ ≤ R) :
    ∃ M, 0 ≤ M ∧ ∀ h ∈ thickening 1 K, ∀ z, ‖ev h z‖ ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨h₀, hh₀⟩
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball h₀
  obtain ⟨R, hR⟩ := hb h₀ hh₀
  refine ⟨|R| + |r| + 1, by positivity, fun h hh z => ?_⟩
  obtain ⟨k, hk, hdk⟩ := mem_thickening_iff.1 hh
  have hk0 : dist k h₀ < r := mem_ball.1 (hr hk)
  have hd : dist h h₀ ≤ |r| + 1 := by
    have := dist_triangle h k h₀
    linarith [le_abs_self r]
  have h1 := norm_sub_norm_le (ev h z) (ev h₀ z)
  linarith [hev h h₀ z, hR z, le_abs_self R]

/-- **Corollary 3.13.21, abstract form: asymptotic linearity of the plug-in empirical process
of a smooth class** (van der Vaart and Wellner (2023), §3.13.4.3, p. 583, proof). Let
`θ_t : V → ℝ` (`t` in a countable index set) be bounded by `B`, differentiable with
`‖Dθ_t‖ ≤ L`, with **uniformly equicontinuous derivatives** (`hc`), and with uniform entropy
integrals `J(τ, Θ_R | B, L₂) → 0` on every closed ball (`hJ`). Let `η₀ : 𝒳 → V` be measurable and
bounded and let `ĥₙ` be local parameters acting through `ev`, asymptotically concentrated on the
compacta `𝒦` (`htight`). With `η̂ₙ = η₀ + n^{-1/2} ev ĥₙ`, uniformly in `t`,

  `√n(ℙₙθ_t(η̂ₙ) − Pθ_t(η₀)) = 𝔾ₙθ_t(η₀) + P Dθ_t(η₀)(ev ĥₙ) + o_P(1)`.

The proof is the book's: the (3.13.2) step is Lemma 3.13.15
(`tendsto_measure_sup_empProc_comp_of_lipschitz`), and the drift
`√n P(θ_t(η̂ₙ) − θ_t(η₀))` is linearized uniformly in `t` and in the directions of a bounded set
(`abs_sqrt_mul_integral_sub_sub_integral_le`); the book uses Lemma 3.13.16 there, which is
false as stated (`sin_class_counterexample`) and is replaced by the equicontinuity. -/
theorem tendsto_measure_sup_smoothPlugin_sub_empProc_add_deriv [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {T H V : Type*} [Countable T] [PseudoMetricSpace H] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {θ : T → V → ℝ} {Dθ : T → V → V →L[ℝ] ℝ} (hd : ∀ t u, HasFDerivAt (θ t) (Dθ t u) u)
    {L : ℝ} (hL : ∀ t u, ‖Dθ t u‖ ≤ L)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ t u v, ‖u - v‖ < ρ → ‖Dθ t u - Dθ t v‖ ≤ ε)
    {B : ℝ} (hB : 0 ≤ B) (hθB : ∀ t u, |θ t u| ≤ B)
    (hJ : ∀ R : ℝ, Tendsto (uniformEntropyIntegral
      (range fun t => fun u : closedBall (0 : V) R => θ t u) fun _ => B) (𝓝[>] 0) (𝓝 0))
    {η₀ : 𝒳 → V} (hη₀ : Measurable η₀) (hη₀b : ∃ R, ∀ z, ‖η₀ z‖ ≤ R)
    {ev : H → 𝒳 → V} (hev : ∀ h h' z, ‖ev h z - ev h' z‖ ≤ dist h h')
    (hevm : ∀ h, Measurable (ev h))
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K)
    (hevb : ∀ h ∈ ⋃₀ 𝒦, ∃ R, ∀ z, ‖ev h z‖ ≤ R) {hh : ℕ → Ω → H}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ t, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, θ t (η₀ (X i ω) + (Real.sqrt n)⁻¹ • ev (hh n ω) (X i ω)) -
        ∫ z, θ t (η₀ z) ∂(μ.map (X 0))) -
      empProc (μ.map (X 0)) (fun z => θ t (η₀ z)) (fun i : Fin n => X i ω) -
      ∫ z, Dθ t (η₀ z) (ev (hh n ω) z) ∂(μ.map (X 0))|}) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P := inferInstance
  have hθ : ∀ t u v, |θ t u - θ t v| ≤ max L 0 * ‖u - v‖ := fun t =>
    abs_sub_le_of_norm_hasFDerivAt_le (hd t) fun u => (hL t u).trans (le_max_left _ _)
  have hDc : ∀ t, Continuous (Dθ t) := by
    intro t
    rw [Metric.continuous_iff]
    intro b e he
    obtain ⟨ρ, hρ, hρc⟩ := hc (e / 2) (half_pos he)
    exact ⟨ρ, hρ, fun a ha => by
      rw [dist_eq_norm] at ha ⊢
      exact (hρc t a b ha).trans_lt (half_lt_self he)⟩
  have hA := tendsto_measure_sup_empProc_comp_of_lipschitz hX hind hid (le_max_right L 0) hθ
    hB hθB hJ hη₀ hη₀b hev hevm h𝒦 hevb htight (half_pos hx)
  refine tendsto_zero_of_forall_limsup_le_ofReal fun η hη => ?_
  obtain ⟨K, hK𝒦, hKt⟩ := htight η hη
  obtain ⟨M, hM0, hM⟩ := exists_forall_mem_thickening_one_norm_le hev (h𝒦 K hK𝒦)
    fun h hh => hevb h ⟨K, hK𝒦, hh⟩
  set ε' := x / (2 * (M + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'M : ε' * M < x / 2 := by
    rw [hε', div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  obtain ⟨ρ, hρ, hρc⟩ := hc ε' hε'0
  have hrate : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * M) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const M
  have hN : ∀ᶠ n : ℕ in atTop, 0 < n ∧ (Real.sqrt n)⁻¹ * M < ρ :=
    (eventually_gt_atTop 0).and ((tendsto_order.1 hrate).2 ρ hρ)
  have hle : ∀ᶠ n : ℕ in atTop, μ {ω | ∃ t, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, θ t (η₀ (X i ω) + (Real.sqrt n)⁻¹ • ev (hh n ω) (X i ω)) -
        ∫ z, θ t (η₀ z) ∂P) - empProc P (fun z => θ t (η₀ z)) (fun i : Fin n => X i ω) -
      ∫ z, Dθ t (η₀ z) (ev (hh n ω) z) ∂P|} ≤
      μ {ω | ∃ t, x / 2 < |empProc P ((fun z => θ t (η₀ z + (Real.sqrt n)⁻¹ • ev (hh n ω) z)) -
        fun z => θ t (η₀ z)) (fun i : Fin n => X i ω)|} +
      μ {ω | hh n ω ∉ thickening 1 K} := by
    filter_upwards [hN] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    obtain ⟨t, ht⟩ := hω
    by_cases hin : hh n ω ∈ thickening 1 K
    · left
      refine ⟨t, ?_⟩
      have hdrift := abs_sqrt_mul_integral_sub_sub_integral_le (P := P) (hd t) (hDc t) (hL t)
        (hθB t) hε'0.le (hρc t) hη₀ (hevm (hh n ω)) (hM _ hin) hn.1 hn.2
      have hid' : Real.sqrt n * ((n : ℝ)⁻¹ *
          ∑ i : Fin n, θ t (η₀ (X i ω) + (Real.sqrt n)⁻¹ • ev (hh n ω) (X i ω)) -
            ∫ z, θ t (η₀ z) ∂P) - empProc P (fun z => θ t (η₀ z)) (fun i : Fin n => X i ω) -
          ∫ z, Dθ t (η₀ z) (ev (hh n ω) z) ∂P =
          empProc P ((fun z => θ t (η₀ z + (Real.sqrt n)⁻¹ • ev (hh n ω) z)) -
            fun z => θ t (η₀ z)) (fun i : Fin n => X i ω) +
          (Real.sqrt n * ∫ z, (θ t (η₀ z + (Real.sqrt n)⁻¹ • ev (hh n ω) z) - θ t (η₀ z)) ∂P -
            ∫ z, Dθ t (η₀ z) (ev (hh n ω) z) ∂P) := by
        rw [empProc_eq_sqrt_mul, empProc_eq_sqrt_mul]
        simp only [Pi.sub_apply, Finset.sum_sub_distrib]
        ring
      rw [hid'] at ht
      have := abs_add_le (empProc P ((fun z => θ t (η₀ z + (Real.sqrt n)⁻¹ • ev (hh n ω) z)) -
            fun z => θ t (η₀ z)) (fun i : Fin n => X i ω))
        (Real.sqrt n * ∫ z, (θ t (η₀ z + (Real.sqrt n)⁻¹ • ev (hh n ω) z) - θ t (η₀ z)) ∂P -
            ∫ z, Dθ t (η₀ z) (ev (hh n ω) z) ∂P)
      show x / 2 < _
      linarith
    · right
      exact hin
  calc limsup (fun n : ℕ => μ {ω | ∃ t, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, θ t (η₀ (X i ω) + (Real.sqrt n)⁻¹ • ev (hh n ω) (X i ω)) -
        ∫ z, θ t (η₀ z) ∂P) - empProc P (fun z => θ t (η₀ z)) (fun i : Fin n => X i ω) -
      ∫ z, Dθ t (η₀ z) (ev (hh n ω) z) ∂P|}) atTop
      ≤ limsup ((fun n : ℕ => μ {ω | ∃ t, x / 2 < |empProc P ((fun z => θ t (η₀ z +
          (Real.sqrt n)⁻¹ • ev (hh n ω) z)) - fun z => θ t (η₀ z)) (fun i : Fin n => X i ω)|}) +
        fun n => μ {ω | hh n ω ∉ thickening 1 K}) atTop := limsup_le_limsup hle
    _ = limsup (fun n => μ {ω | hh n ω ∉ thickening 1 K}) atTop :=
        ENNReal.limsup_add_of_left_tendsto_zero hA _
    _ ≤ ENNReal.ofReal η := hKt 1 one_pos

end Expansion


/-! ### The copula process of a smooth class -/

section Copula

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vector `(η₀,₁(z₁), …, η₀,d(z_d))` of the marginal distribution functions of a law `P` on
`ℝ^ι`, evaluated at the coordinates of `z`. -/
noncomputable def margCdf (P : Measure (ι → ℝ)) (z : ι → ℝ) : ι → ℝ :=
  fun j => P.real {x | x j ≤ z j}

/-- The vector `(η̂ₙ,₁(z₁), …, η̂ₙ,d(z_d))` of the marginal empirical distribution functions of a
sample `y₁, …, yₙ` in `ℝ^ι`: `η̂ₙ,ⱼ(t) = n⁻¹ ∑ᵢ 1{yᵢⱼ ≤ t}`. The pseudo-observations of the
copula estimator are `êₙ,ᵢ = margEmpCdf y (yᵢ)`. -/
noncomputable def margEmpCdf {n : ℕ} (y : Fin n → ι → ℝ) (z : ι → ℝ) : ι → ℝ :=
  fun j => (n : ℝ)⁻¹ * ∑ i, (Iic (z j)).indicator (1 : ℝ → ℝ) (y i j)

/-- The influence function of the smooth copula functional `θ ↦ ∫ θ dC₀` (van der Vaart and
Wellner (2023), proof of Corollary 3.13.21, p. 583):
`f_θ(y) + g_θ(y) = θ(η₀(y)) + ∑ⱼ ∫ ∂ⱼθ(η₀(z)) 1{yⱼ ≤ zⱼ} dP(z)`, with `∂ⱼθ(u) = Dθ(u)eⱼ`. -/
noncomputable def smoothCopulaInfluence (P : Measure (ι → ℝ)) (θ : (ι → ℝ) → ℝ)
    (Dθ : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) (y : ι → ℝ) : ℝ :=
  θ (margCdf P y) +
    ∑ j, ∫ z, Dθ (margCdf P z) (Pi.single j 1) * (Iic (z j)).indicator (1 : ℝ → ℝ) (y j) ∂P

private theorem indicator_Iic_one_apply (t s : ℝ) :
    (Iic t).indicator (1 : ℝ → ℝ) s = {p : ℝ × ℝ | p.1 ≤ p.2}.indicator 1 (s, t) := by
  by_cases h : s ≤ t
  · rw [indicator_of_mem (show s ∈ Iic t from h),
      indicator_of_mem (show (s, t) ∈ {p : ℝ × ℝ | p.1 ≤ p.2} from h)]; rfl
  · rw [indicator_of_notMem (show s ∉ Iic t from h),
      indicator_of_notMem (show (s, t) ∉ {p : ℝ × ℝ | p.1 ≤ p.2} from h)]

private theorem measurable_indicator_le_one :
    Measurable ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator (1 : ℝ × ℝ → ℝ)) :=
  measurable_one.indicator (measurableSet_le measurable_fst measurable_snd)

private theorem abs_indicator_Iic_one_le (t s : ℝ) : |(Iic t).indicator (1 : ℝ → ℝ) s| ≤ 1 :=
  abs_indicator_one_le_one _ _

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_margCdf (P : Measure (ι → ℝ)) [IsFiniteMeasure P] :
    Measurable (margCdf P) := by
  refine measurable_pi_iff.2 fun j => ?_
  have hmono : Monotone fun t : ℝ => P.real {x : ι → ℝ | x j ≤ t} := fun s t hst =>
    measureReal_mono (fun x (hx : x j ≤ s) => show x j ≤ t from hx.trans hst)
  exact hmono.measurable.comp (measurable_pi_apply j)

omit [DecidableEq ι] in
theorem norm_margCdf_le (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] (z : ι → ℝ) :
    ‖margCdf P z‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  show |P.real _| ≤ 1
  rw [abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

omit [Fintype ι] [DecidableEq ι] in
/-- For `n > 0`, the marginal empirical distribution functions are `η₀ + n^{-1/2} ĥₙ` with the
standardized marginal empirical processes `ĥₙ = √n(η̂ₙ − η₀)`. -/
theorem margEmpCdf_eq_add (P : Measure (ι → ℝ)) {n : ℕ} (hn : 0 < n) (y : Fin n → ι → ℝ)
    (z : ι → ℝ) : margEmpCdf y z =
      margCdf P z + (Real.sqrt n)⁻¹ • (Real.sqrt n • (margEmpCdf y z - margCdf P z)) := by
  have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  rw [smul_smul, inv_mul_cancel₀ hsq, one_smul, add_sub_cancel]

/-- A continuous linear functional on `ℝ^ι` is `v ↦ ∑ⱼ vⱼ A(eⱼ)`. -/
private theorem clm_apply_eq_sum_single (A : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    A v = ∑ j, v j * A (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Pi.single j (v j) : ι → ℝ) = v j • Pi.single j 1 := by
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  rw [this, map_smul, smul_eq_mul]

/-- **The derivative term of the copula process is an empirical process** (proof of
Corollary 3.13.21, p. 583): for bounded measurable `A : ℝ^ι → (ℝ^ι)*`,
`∫ A(z) √n(η̂ₙ(z) − η₀(z)) dP(z) = 𝔾ₙ g` with `g(y) = ∑ⱼ ∫ A(z)eⱼ 1{yⱼ ≤ zⱼ} dP(z)`, by
Fubini. -/
theorem integral_apply_sqrt_mul_margEmpCdf_sub (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} (hA : Continuous A) {a₀ : (ι → ℝ) → ι → ℝ}
    (ha₀ : Measurable a₀) {L : ℝ} (hL : ∀ z, ‖A z‖ ≤ L) {n : ℕ} (y : Fin n → ι → ℝ) :
    ∫ z, A (a₀ z) (Real.sqrt n • (margEmpCdf y z - margCdf P z)) ∂P =
      empProc P (fun y' => ∑ j, ∫ z, A (a₀ z) (Pi.single j 1) *
        (Iic (z j)).indicator (1 : ℝ → ℝ) (y' j) ∂P) y := by
  -- the coordinate functions `a_j(z) = A(a₀ z) e_j`
  set a : ι → (ι → ℝ) → ℝ := fun j z => A (a₀ z) (Pi.single j 1) with ha
  have ham : ∀ j, Measurable (a j) := fun j => by
    have hc : Continuous fun u => A u (Pi.single j (1 : ℝ) : ι → ℝ) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : ι → ℝ)).continuous.comp hA
    exact hc.measurable.comp ha₀
  have hab : ∀ j z, |a j z| ≤ L := by
    intro j z
    rw [← Real.norm_eq_abs]
    refine ((A (a₀ z)).le_opNorm _).trans ?_
    have h1 : ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    calc ‖A (a₀ z)‖ * ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ ≤ L * 1 :=
          mul_le_mul (hL _) h1 (norm_nonneg _) ((norm_nonneg _).trans (hL (a₀ z)))
      _ = L := mul_one L
  have hint_a : ∀ j, Integrable (a j) P := fun j =>
    Integrable.of_bound (ham j).aestronglyMeasurable L
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hab j z)
  -- indicator functions
  set I : ι → (ι → ℝ) → (ι → ℝ) → ℝ := fun j y' z =>
    {p : ℝ × ℝ | p.1 ≤ p.2}.indicator 1 (y' j, z j) with hI
  have hIeq : ∀ j y' z, (Iic (z j)).indicator (1 : ℝ → ℝ) (y' j) = I j y' z :=
    fun j y' z => indicator_Iic_one_apply _ _
  have hIm : ∀ j, Measurable fun p : (ι → ℝ) × (ι → ℝ) => I j p.1 p.2 := fun j =>
    measurable_indicator_le_one.comp
      (((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  have hIb : ∀ j y' z, |I j y' z| ≤ 1 := fun j y' z => by
    rw [← hIeq]; exact abs_indicator_Iic_one_le _ _
  -- the margins
  have hF : ∀ j (z : ι → ℝ), ∫ y', I j y' z ∂P = P.real {x : ι → ℝ | x j ≤ z j} := by
    intro j z
    have : (fun y' => I j y' z) = {x : ι → ℝ | x j ≤ z j}.indicator 1 := by
      funext y'
      by_cases h : y' j ≤ z j
      · rw [indicator_of_mem (show y' ∈ {x : ι → ℝ | x j ≤ z j} from h)]
        exact indicator_of_mem (show (y' j, z j) ∈ {p : ℝ × ℝ | p.1 ≤ p.2} from h) _
      · rw [indicator_of_notMem (show y' ∉ {x : ι → ℝ | x j ≤ z j} from h)]
        exact indicator_of_notMem (show (y' j, z j) ∉ {p : ℝ × ℝ | p.1 ≤ p.2} from h) _
    rw [this, integral_indicator_one]
    exact measurableSet_le (measurable_pi_apply j) measurable_const
  -- integrability of the product functions
  have hprod : ∀ j, Integrable (fun p : (ι → ℝ) × (ι → ℝ) => a j p.2 * I j p.1 p.2)
      (P.prod P) := fun j =>
    Integrable.of_bound (((ham j).comp measurable_snd).mul (hIm j)).aestronglyMeasurable L
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |a j p.2| * |I j p.1 p.2| ≤ L * 1 :=
              mul_le_mul (hab j _) (hIb j _ _) (abs_nonneg _) ((abs_nonneg _).trans (hab j p.2))
          _ = L := mul_one L)
  have hsect : ∀ j y', Integrable (fun z => a j z * I j y' z) P := fun j y' =>
    Integrable.of_bound (((ham j).mul ((hIm j).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable) L
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |a j z| * |I j y' z| ≤ L * 1 :=
              mul_le_mul (hab j _) (hIb j _ _) (abs_nonneg _) ((abs_nonneg _).trans (hab j z))
          _ = L := mul_one L)
  set g : ι → (ι → ℝ) → ℝ := fun j y' => ∫ z, a j z * I j y' z ∂P with hg
  have hgm : ∀ j, Integrable (g j) P := fun j => by
    have := (hprod j).integral_prod_left
    simpa [hg] using this
  have hgint : ∀ j, ∫ y', g j y' ∂P = ∫ z, a j z * P.real {x : ι → ℝ | x j ≤ z j} ∂P := by
    intro j
    rw [hg, integral_integral_swap (hprod j)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show ∫ y', a j z * I j y' z ∂P = _
    rw [integral_const_mul, hF]
  -- the left side
  have hlhs : ∀ z, A (a₀ z) (Real.sqrt n • (margEmpCdf y z - margCdf P z)) =
      ∑ j, Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, a j z * I j (y i) z -
        a j z * P.real {x : ι → ℝ | x j ≤ z j}) := by
    intro z
    rw [clm_apply_eq_sum_single]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, Pi.sub_apply, margEmpCdf, margCdf, smul_eq_mul, ha, ← hIeq,
      ← Finset.mul_sum]
    ring
  have hfun : (fun y' => ∑ j, ∫ z, A (a₀ z) (Pi.single j 1) *
      (Iic (z j)).indicator (1 : ℝ → ℝ) (y' j) ∂P) = fun y' => ∑ j, g j y' := by
    funext y'
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hg, ha, hIeq]
  rw [hfun, empProc_eq_sqrt_mul, integral_finsetSum _ fun j _ => hgm j]
  simp_rw [hlhs]
  have hint_aF : ∀ j, Integrable (fun z => a j z * P.real {x : ι → ℝ | x j ≤ z j}) P := by
    intro j
    have hFm : Measurable fun z : ι → ℝ => P.real {x : ι → ℝ | x j ≤ z j} :=
      (measurable_pi_apply j).comp (measurable_margCdf P)
    refine Integrable.of_bound ((ham j).mul hFm).aestronglyMeasurable L
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    calc |a j z| * P.real {x : ι → ℝ | x j ≤ z j} ≤ L * 1 :=
          mul_le_mul (hab j z) measureReal_le_one measureReal_nonneg
            ((abs_nonneg _).trans (hab j z))
      _ = L := mul_one L
  have hint_terms : ∀ j, Integrable (fun z => Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i, a j z * I j (y i) z - a j z * P.real {x : ι → ℝ | x j ≤ z j})) P := fun j =>
    (((integrable_finsetSum Finset.univ fun i _ => hsect j (y i)).const_mul _).sub
      (hint_aF j)).const_mul _
  rw [integral_finsetSum _ fun j _ => hint_terms j]
  simp only [hgint]
  have hper : ∀ j, ∫ z, Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, a j z * I j (y i) z -
      a j z * P.real {x : ι → ℝ | x j ≤ z j}) ∂P = Real.sqrt n * ((n : ℝ)⁻¹ *
        ∑ i, g j (y i) - ∫ z, a j z * P.real {x : ι → ℝ | x j ≤ z j} ∂P) := by
    intro j
    rw [integral_const_mul, integral_sub
      ((integrable_finsetSum Finset.univ fun i _ => hsect j (y i)).const_mul _) (hint_aF j),
      integral_const_mul, integral_finsetSum _ fun i _ => hsect j (y i)]
  rw [Finset.sum_congr rfl fun j _ => hper j, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_comm]

end Copula

/-! ### Corollary 3.13.21 -/

section CopulaCorollary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {X : ℕ → Ω → ι → ℝ}

/-- **Corollary 3.13.21, asymptotic linearity** (van der Vaart and Wellner (2023), §3.13.4.3,
p. 583). Let `X₁, X₂, …` be i.i.d. in `ℝ^ι` with law `P`, marginal distribution functions
`η₀ = (η₀,₁, …, η₀,d)` (`margCdf P`) and marginal empirical distribution functions `η̂ₙ`
(`margEmpCdf`). For a class `θ_t : ℝ^ι → ℝ` (`t` in a countable index set) as in
`tendsto_measure_sup_smoothPlugin_sub_empProc_add_deriv` (bounded, differentiable with
`‖Dθ_t‖ ≤ L` and **uniformly equicontinuous derivatives**, uniform entropy on balls), uniformly
in `t`

  `√n(Ĉₙθ_t − C₀θ_t) = 𝔾ₙ(f_t + g_t) + o_P(1)`,

where `Ĉₙθ = n⁻¹ ∑ᵢ θ(η̂ₙ(Xᵢ))` is the copula estimator from the pseudo-observations,
`C₀θ = Pθ(η₀)`, and `f_t + g_t = smoothCopulaInfluence P (θ t) (Dθ t)`:
`f_t(y) = θ_t(η₀(y))`, `g_t(y) = ∑ⱼ ∫ ∂ⱼθ_t(η₀(z)) 1{yⱼ ≤ zⱼ} dP(z)`, the book's `f_{θ,η₀}` and
`g_{θ,η₀}` of the proof.

Hypotheses beyond the book: the uniform equicontinuity `hc` of the derivatives (the book's
proof uses Lemma 3.13.16, false as stated); the limit theory of the standardized marginal
empirical distribution functions `ĥₙ = √n(η̂ₙ − η₀)` (the book: weak convergence in
`ℓ^∞(ℝ^d, ℝ^d)` by Donsker's theorem) taken, as in Lemma 3.13.15, through local parameters in a
pseudometric space acting through `ev` (`hhat`) and asymptotically concentrated on compacta
(`htight`). -/
theorem tendsto_measure_sup_copulaSmooth_sub_empProc [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {T H : Type*} [Countable T] [PseudoMetricSpace H]
    {θ : T → (ι → ℝ) → ℝ} {Dθ : T → (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hd : ∀ t u, HasFDerivAt (θ t) (Dθ t u) u) {L : ℝ} (hL : ∀ t u, ‖Dθ t u‖ ≤ L)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ t u v, ‖u - v‖ < ρ → ‖Dθ t u - Dθ t v‖ ≤ ε)
    {B : ℝ} (hB : 0 ≤ B) (hθB : ∀ t u, |θ t u| ≤ B)
    (hJ : ∀ R : ℝ, Tendsto (uniformEntropyIntegral
      (range fun t => fun u : closedBall (0 : ι → ℝ) R => θ t u) fun _ => B) (𝓝[>] 0) (𝓝 0))
    {ev : H → (ι → ℝ) → ι → ℝ} (hev : ∀ h h' z, ‖ev h z - ev h' z‖ ≤ dist h h')
    (hevm : ∀ h, Measurable (ev h))
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K)
    (hevb : ∀ h ∈ ⋃₀ 𝒦, ∃ R, ∀ z, ‖ev h z‖ ≤ R) {hh : ℕ → Ω → H}
    (hhat : ∀ n ω z, ev (hh n ω) z = Real.sqrt n •
      (margEmpCdf (fun i : Fin n => X i ω) z - margCdf (μ.map (X 0)) z))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ t, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, θ t (margEmpCdf (fun i : Fin n => X i ω) (X i ω)) -
        ∫ z, θ t (margCdf (μ.map (X 0)) z) ∂(μ.map (X 0))) -
      empProc (μ.map (X 0)) (smoothCopulaInfluence (μ.map (X 0)) (θ t) (Dθ t))
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P := inferInstance
  have hDc : ∀ t, Continuous (Dθ t) := by
    intro t
    rw [Metric.continuous_iff]
    intro b e he
    obtain ⟨ρ, hρ, hρc⟩ := hc (e / 2) (half_pos he)
    exact ⟨ρ, hρ, fun a ha => by
      rw [dist_eq_norm] at ha ⊢
      exact (hρc t a b ha).trans_lt (half_lt_self he)⟩
  have hθc : ∀ t, Continuous (θ t) := fun t =>
    continuous_iff_continuousAt.2 fun u => (hd t u).continuousAt
  have key := tendsto_measure_sup_smoothPlugin_sub_empProc_add_deriv hX hind hid hd hL hc hB
    hθB hJ (measurable_margCdf P) ⟨1, norm_margCdf_le P⟩ hev hevm h𝒦 hevb htight hx
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine congrArg μ ?_
  ext ω
  simp only [mem_ofPred_eq]
  refine exists_congr fun t => ?_
  have hθi : Integrable (fun z => θ t (margCdf P z)) P :=
    Integrable.of_bound ((hθc t).measurable.comp (measurable_margCdf P)).aestronglyMeasurable B
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hθB t _)
  have hderiv := integral_apply_sqrt_mul_margEmpCdf_sub P (hDc t) (measurable_margCdf P)
    (hL t) (fun i : Fin n => X i ω)
  set g : (ι → ℝ) → ℝ := fun y' => ∑ j, ∫ z, Dθ t (margCdf P z) (Pi.single j 1) *
    (Iic (z j)).indicator (1 : ℝ → ℝ) (y' j) ∂P with hg
  have hgi : Integrable g P := by
    refine integrable_finsetSum _ fun j _ => ?_
    have hprod : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => Dθ t (margCdf P p.2) (Pi.single j 1) *
        (Iic (p.2 j)).indicator (1 : ℝ → ℝ) (p.1 j)) (P.prod P) := by
      have hm : Measurable fun p : (ι → ℝ) × (ι → ℝ) =>
          Dθ t (margCdf P p.2) (Pi.single j 1) *
            (Iic (p.2 j)).indicator (1 : ℝ → ℝ) (p.1 j) := by
        have h1 : Continuous fun u => Dθ t u (Pi.single j (1 : ℝ) : ι → ℝ) :=
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : ι → ℝ)).continuous.comp (hDc t)
        refine (h1.measurable.comp ((measurable_margCdf P).comp measurable_snd)).mul ?_
        have : (fun p : (ι → ℝ) × (ι → ℝ) => (Iic (p.2 j)).indicator (1 : ℝ → ℝ) (p.1 j)) =
            fun p => {q : ℝ × ℝ | q.1 ≤ q.2}.indicator 1 (p.1 j, p.2 j) := by
          funext p; exact indicator_Iic_one_apply _ _
        rw [this]
        exact measurable_indicator_le_one.comp
          (((measurable_pi_apply j).comp measurable_fst).prodMk
            ((measurable_pi_apply j).comp measurable_snd))
      refine Integrable.of_bound hm.aestronglyMeasurable (L * 1) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL t p.2)
      refine mul_le_mul ?_ (abs_indicator_Iic_one_le _ _) (abs_nonneg _) (by positivity)
      rw [← Real.norm_eq_abs]
      exact ((Dθ t _).le_opNorm _).trans
        ((mul_le_mul (hL t _) h1 (norm_nonneg _) hL0).trans (le_of_eq (mul_one L)))
    simpa using hprod.integral_prod_left
  have hinf : smoothCopulaInfluence P (θ t) (Dθ t) = (fun z => θ t (margCdf P z)) + g := rfl
  rw [hinf, empProc_add P hθi hgi, ← hderiv]
  simp only [hhat, ← margEmpCdf_eq_add P hn]
  rw [sub_sub]

/-- **Corollary 3.13.21** (van der Vaart and Wellner (2023), p. 583): under the hypotheses of
`tendsto_measure_sup_copulaSmooth_sub_empProc`, if the empirical process `G` indexed by the
influence functions `{f_t + g_t}` converges weakly in `ℓ^∞(T)` to a Borel law `ν` (`hGν`, the
Donsker property of this class), then the copula process
`C = √n(Ĉₙ − C₀)` converges weakly in `ℓ^∞(T)` to the same `ν`, the law of the book's
`(𝔾_{η₀}[f_{θ,η₀} + g_{θ,η₀}])`. The processes `C` and `G` are given through their coordinates
(`hC`, `hG`). The proof is Lemma 1.10.2 (i) (`WeakConv.of_distTendstoOuterProb`).
The Donsker property of `{f_t + g_t}` follows from the book's hypotheses (uniform entropy of
`{θ_t ∘ η₀}`, and each summand of `g_t` is a function of `xⱼ` of variation at most `L`) but is
not derived here. Non-vacuity, `hGν` included: `weakConv_copulaSmooth_tent_sin` (a one-point
class, through `weakConv_copulaSmooth_canon`). -/
theorem weakConv_copulaSmooth [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {T H : Type*} [Countable T] [PseudoMetricSpace H]
    {θ : T → (ι → ℝ) → ℝ} {Dθ : T → (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hd : ∀ t u, HasFDerivAt (θ t) (Dθ t u) u) {L : ℝ} (hL : ∀ t u, ‖Dθ t u‖ ≤ L)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ t u v, ‖u - v‖ < ρ → ‖Dθ t u - Dθ t v‖ ≤ ε)
    {B : ℝ} (hB : 0 ≤ B) (hθB : ∀ t u, |θ t u| ≤ B)
    (hJ : ∀ R : ℝ, Tendsto (uniformEntropyIntegral
      (range fun t => fun u : closedBall (0 : ι → ℝ) R => θ t u) fun _ => B) (𝓝[>] 0) (𝓝 0))
    {ev : H → (ι → ℝ) → ι → ℝ} (hev : ∀ h h' z, ‖ev h z - ev h' z‖ ≤ dist h h')
    (hevm : ∀ h, Measurable (ev h))
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K)
    (hevb : ∀ h ∈ ⋃₀ 𝒦, ∃ R, ∀ z, ‖ev h z‖ ≤ R) {hh : ℕ → Ω → H}
    (hhat : ∀ n ω z, ev (hh n ω) z = Real.sqrt n •
      (margEmpCdf (fun i : Fin n => X i ω) z - margCdf (μ.map (X 0)) z))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    {ν : Measure (LInf T)} [IsProbabilityMeasure ν] {C G : ℕ → Ω → LInf T}
    (hC : ∀ n ω t, C n ω t = Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, θ t (margEmpCdf (fun i : Fin n => X i ω) (X i ω)) -
        ∫ z, θ t (margCdf (μ.map (X 0)) z) ∂(μ.map (X 0))))
    (hG : ∀ n ω t, G n ω t = empProc (μ.map (X 0))
      (smoothCopulaInfluence (μ.map (X 0)) (θ t) (Dθ t)) (fun i : Fin n => X i ω))
    (hGν : WeakConv (fun _ : ℕ => μ) G atTop ν) :
    WeakConv (fun _ : ℕ => μ) C atTop ν := by
  refine hGν.of_distTendstoOuterProb fun ε hε => ?_
  have h4 := tendsto_measure_sup_copulaSmooth_sub_empProc hX hind hid hd hL hc hB hθB hJ hev
    hevm h𝒦 hevb hhat htight hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun n => zero_le)
    (fun n => measure_mono fun ω hω => ?_)
  by_contra hnot
  simp only [mem_ofPred_eq, not_exists, not_lt] at hnot
  refine absurd (show ε < dist (G n ω) (C n ω) from hω) (not_lt.2 ?_)
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le hε.le fun t => ?_
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm, hG, hC]
  exact hnot t

end CopulaCorollary

/-! ### Non-vacuity -/

section Examples

/-- The derivative `u ↦ η(θ cos u − (1 − θ) sin u)` of the member `sinCosMixture (θ, η)` of the
class `{η(θ sin + (1 − θ) cos)}`, as a continuous linear map `ℝ →L[ℝ] ℝ`. -/
noncomputable def sinCosMixtureFDeriv (p : Icc (0 : ℚ) 1 × Icc (0 : ℚ) 1) (u : ℝ) :
    ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (((p.2 : ℚ) : ℝ) * (((p.1 : ℚ) : ℝ) * Real.cos u + (1 - ((p.1 : ℚ) : ℝ)) * -Real.sin u))

theorem hasFDerivAt_sinCosMixture (p : Icc (0 : ℚ) 1 × Icc (0 : ℚ) 1) (u : ℝ) :
    HasFDerivAt (sinCosMixture p) (sinCosMixtureFDeriv p u) u := by
  have h := (((Real.hasDerivAt_sin u).const_mul (((p.1 : ℚ) : ℝ))).add
    ((Real.hasDerivAt_cos u).const_mul (1 - ((p.1 : ℚ) : ℝ)))).const_mul (((p.2 : ℚ) : ℝ))
  exact h.hasFDerivAt

/-- `‖smulRight 1 c‖ ≤ |c|` for real `c`. -/
private theorem norm_smulRight_one_le (c : ℝ) :
    ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c‖ ≤ |c| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun v => by
    rw [ContinuousLinearMap.smulRight_apply]
    simp [Real.norm_eq_abs, mul_comm]

private theorem abs_sinCosMixtureDeriv_sub_le (p : Icc (0 : ℚ) 1 × Icc (0 : ℚ) 1) (u v : ℝ) :
    |((p.2 : ℚ) : ℝ) * (((p.1 : ℚ) : ℝ) * Real.cos u + (1 - ((p.1 : ℚ) : ℝ)) * -Real.sin u) -
      ((p.2 : ℚ) : ℝ) * (((p.1 : ℚ) : ℝ) * Real.cos v + (1 - ((p.1 : ℚ) : ℝ)) * -Real.sin v)|
      ≤ |u - v| := by
  have hθ0 : (0 : ℝ) ≤ ((p.1 : ℚ) : ℝ) := by exact_mod_cast p.1.2.1
  have hθ1 : ((p.1 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast p.1.2.2
  have hη0 : (0 : ℝ) ≤ ((p.2 : ℚ) : ℝ) := by exact_mod_cast p.2.2.1
  have hη1 : ((p.2 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast p.2.2.2
  have hc := Real.abs_cos_sub_cos_le u v
  have hs := Real.abs_sin_sub_sin_le u v
  have heq : ((p.2 : ℚ) : ℝ) * (((p.1 : ℚ) : ℝ) * Real.cos u +
      (1 - ((p.1 : ℚ) : ℝ)) * -Real.sin u) - ((p.2 : ℚ) : ℝ) * (((p.1 : ℚ) : ℝ) * Real.cos v +
      (1 - ((p.1 : ℚ) : ℝ)) * -Real.sin v) = ((p.2 : ℚ) : ℝ) * (((p.1 : ℚ) : ℝ) *
      (Real.cos u - Real.cos v) - (1 - ((p.1 : ℚ) : ℝ)) * (Real.sin u - Real.sin v)) := by ring
  rw [heq, abs_mul, abs_of_nonneg hη0]
  have hin : |((p.1 : ℚ) : ℝ) * (Real.cos u - Real.cos v) -
      (1 - ((p.1 : ℚ) : ℝ)) * (Real.sin u - Real.sin v)| ≤ |u - v| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hθ0,
      abs_of_nonneg (show (0 : ℝ) ≤ 1 - ((p.1 : ℚ) : ℝ) by linarith)]
    nlinarith
  calc ((p.2 : ℚ) : ℝ) * |((p.1 : ℚ) : ℝ) * (Real.cos u - Real.cos v) -
      (1 - ((p.1 : ℚ) : ℝ)) * (Real.sin u - Real.sin v)| ≤ 1 * |u - v| :=
        mul_le_mul hη1 hin (abs_nonneg _) zero_le_one
    _ = |u - v| := one_mul _

theorem norm_sinCosMixtureFDeriv_le (p : Icc (0 : ℚ) 1 × Icc (0 : ℚ) 1) (u : ℝ) :
    ‖sinCosMixtureFDeriv p u‖ ≤ 1 := by
  refine (norm_smulRight_one_le _).trans ?_
  have hθ0 : (0 : ℝ) ≤ ((p.1 : ℚ) : ℝ) := by exact_mod_cast p.1.2.1
  have hθ1 : ((p.1 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast p.1.2.2
  have hη0 : (0 : ℝ) ≤ ((p.2 : ℚ) : ℝ) := by exact_mod_cast p.2.2.1
  have hη1 : ((p.2 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast p.2.2.2
  rw [abs_mul, abs_of_nonneg hη0]
  have hin : |((p.1 : ℚ) : ℝ) * Real.cos u + (1 - ((p.1 : ℚ) : ℝ)) * -Real.sin u| ≤ 1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hθ0,
      abs_of_nonneg (show (0 : ℝ) ≤ 1 - ((p.1 : ℚ) : ℝ) by linarith), abs_neg]
    nlinarith [Real.abs_cos_le_one u, Real.abs_sin_le_one u]
  nlinarith [abs_nonneg (((p.1 : ℚ) : ℝ) * Real.cos u + (1 - ((p.1 : ℚ) : ℝ)) * -Real.sin u)]

theorem norm_sinCosMixtureFDeriv_sub_le (p : Icc (0 : ℚ) 1 × Icc (0 : ℚ) 1) (u v : ℝ) :
    ‖sinCosMixtureFDeriv p u - sinCosMixtureFDeriv p v‖ ≤ |u - v| := by
  have : sinCosMixtureFDeriv p u - sinCosMixtureFDeriv p v =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (((p.2 : ℚ) : ℝ) * (((p.1 : ℚ) : ℝ) * Real.cos u + (1 - ((p.1 : ℚ) : ℝ)) * -Real.sin u) -
         ((p.2 : ℚ) : ℝ) * (((p.1 : ℚ) : ℝ) * Real.cos v +
          (1 - ((p.1 : ℚ) : ℝ)) * -Real.sin v)) := by
    ext
    simp [sinCosMixtureFDeriv]
  rw [this]
  exact (norm_smulRight_one_le _).trans (abs_sinCosMixtureDeriv_sub_le p u v)

/-- **Non-vacuity of the asymptotic linear expansion for a smooth class**
(`tendsto_measure_sup_smoothPlugin_sub_empProc_add_deriv`), with every hypothesis discharged: on
the canonical space `(ℝ^ℕ, P^∞)` of an i.i.d. sample with any law `P` on `ℝ`, the class
`Θ = {η(θ sin + (1 − θ) cos) : θ, η ∈ [0, 1] ∩ ℚ}` (bounded by `1`, derivatives bounded by `1`
and `1`-Lipschitz, hence uniformly equicontinuous; VC on every ball), `η₀ = sin`, directions
`h ↦ h · cos` and the random local parameter `ĥₙ(ω) = sin(ω₀)`. Uniformly in `θ ∈ Θ`,
`√n(ℙₙθ(sin + n^{-1/2} ĥₙ cos) − Pθ(sin)) = 𝔾ₙθ(sin) + ĥₙ P(θ'(sin) cos) + o_P(1)`, with a random,
in general nonzero, derivative term. -/
theorem tendsto_measure_sup_smoothPlugin_sinCosMixture_canon (P : Measure ℝ)
    [IsProbabilityMeasure P] {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => canonLaw P {ω | ∃ p, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, sinCosMixture p (Real.sin (ω i) +
        (Real.sqrt n)⁻¹ • (Real.sin (ω 0) * Real.cos (ω i))) -
        ∫ z, sinCosMixture p (Real.sin z) ∂P) -
      empProc P (fun z => sinCosMixture p (Real.sin z)) (fun i : Fin n => ω i) -
      ∫ z, sinCosMixtureFDeriv p (Real.sin z) (Real.sin (ω 0) * Real.cos z) ∂P|}) atTop
      (𝓝 0) := by
  have hb₁ : ∀ u, |Real.sin u| ≤ 1 := Real.abs_sin_le_one
  have hb₂ : ∀ u, |Real.cos u| ≤ 1 := Real.abs_cos_le_one
  have htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ {K : Set ℝ | IsCompact K}, ∀ δ : ℝ, 0 < δ →
      limsup (fun n : ℕ => canonLaw P {ω : ℕ → ℝ | Real.sin (ω 0) ∉ thickening δ K}) atTop ≤
        ENNReal.ofReal ε := by
    intro ε _
    refine ⟨Icc (-1) 1, isCompact_Icc, fun δ hδ => ?_⟩
    have h0 : (fun n : ℕ => canonLaw P {ω : ℕ → ℝ | Real.sin (ω 0) ∉ thickening δ (Icc (-1) 1)})
        = fun _ => 0 := by
      funext n
      refine Eq.trans ?_ (measure_empty (μ := canonLaw P))
      apply congrArg (fun s => (canonLaw P) s)
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      exact self_subset_thickening hδ _ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    rw [h0, limsup_const]
    exact zero_le
  have h := tendsto_measure_sup_smoothPlugin_sub_empProc_add_deriv (μ := canonLaw P)
    (X := canonSample) measurable_canonSample (iIndepFun_canonSample P)
    (identDistrib_canonSample P) (θ := sinCosMixture) (Dθ := sinCosMixtureFDeriv)
    hasFDerivAt_sinCosMixture norm_sinCosMixtureFDeriv_le
    (fun ε hε => ⟨ε, hε, fun p u v huv => (norm_sinCosMixtureFDeriv_sub_le p u v).trans
      (by rw [← Real.norm_eq_abs]; exact huv.le)⟩) zero_le_one
    (fun p u => (abs_rationalMixture_le hb₁ hb₂ p.1 p.2.2 u).trans
      (by exact_mod_cast p.2.2.2)) (fun R => ?_) Real.measurable_sin ⟨1, hb₁⟩
    (H := ℝ) (ev := fun h z => h * Real.cos z) (fun h h' z => ?_)
    (fun h => measurable_const.mul Real.measurable_cos) (𝒦 := {K | IsCompact K})
    (fun K hK => hK) (fun h _ => ⟨|h|, fun z => ?_⟩)
    (hh := fun _ ω => Real.sin (ω 0)) htight hx
  · rw [map_canonSample] at h
    exact h
  · have heq : (range fun p => fun u : closedBall (0 : ℝ) R => sinCosMixture p u) =
        rationalMixtureClass (Real.sin ∘ Subtype.val) (Real.cos ∘ Subtype.val) := by
      ext f
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p.1, p.2, p.2.2, rfl⟩
      · rintro ⟨θ, η, hη, rfl⟩
        exact ⟨(θ, ⟨η, hη⟩), rfl⟩
    rw [heq]
    have hm : ∀ f ∈ rationalMixtureClass (Real.sin ∘ Subtype.val : closedBall (0 : ℝ) R → ℝ)
        (Real.cos ∘ Subtype.val), Measurable f := by
      rintro _ ⟨θ, η, -, rfl⟩
      exact measurable_rationalMixture (Real.measurable_sin.comp measurable_subtypeVal)
        (Real.measurable_cos.comp measurable_subtypeVal) θ η
    have hb : ∀ f ∈ rationalMixtureClass (Real.sin ∘ Subtype.val : closedBall (0 : ℝ) R → ℝ)
        (Real.cos ∘ Subtype.val), ∀ u, |f u| ≤ (fun _ => (1 : ℝ)) u := by
      rintro _ ⟨θ, η, hη, rfl⟩ u
      exact (abs_rationalMixture_le (fun u => hb₁ _) (fun u => hb₂ _) θ hη u).trans
        (by show (η : ℝ) ≤ 1; exact_mod_cast hη.2)
    exact tendsto_uniformEntropyIntegral_of_isVCClass (isVCSubgraph_rationalMixtureClass _ _)
      hm measurable_const hb
  · rw [dist_eq_norm, ← sub_mul, norm_mul, Real.norm_eq_abs (Real.cos z), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb₂ z)
  · rw [norm_mul, Real.norm_eq_abs (Real.cos z), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb₂ z)

end Examples

/-! ### Corollary 3.13.21 for the canonical sample with atomless marginals -/

section Canonical

/-- `|limsup a − limsup b| ≤ d` for real sequences bounded by `C` with `|aₘ − bₘ| ≤ d`. -/
private theorem abs_limsup_sub_limsup_le {a b : ℕ → ℝ} {C d : ℝ} (ha : ∀ m, |a m| ≤ C)
    (hb : ∀ m, |b m| ≤ C) (hab : ∀ m, |a m - b m| ≤ d) :
    |limsup a atTop - limsup b atTop| ≤ d := by
  have key : ∀ u v : ℕ → ℝ, (∀ m, |u m| ≤ C) → (∀ m, |v m| ≤ C) → (∀ m, u m ≤ v m + d) →
      limsup u atTop ≤ limsup v atTop + d := by
    intro u v hu hv huv
    have hvb : IsBoundedUnder (· ≤ ·) atTop v :=
      isBoundedUnder_of ⟨C, fun m => (le_abs_self _).trans (hv m)⟩
    have hvc : IsCoboundedUnder (· ≤ ·) atTop v :=
      isCoboundedUnder_le_of_le atTop (x := -C) fun m => (neg_le_of_abs_le (hv m))
    have huc : IsCoboundedUnder (· ≤ ·) atTop u :=
      isCoboundedUnder_le_of_le atTop (x := -C) fun m => (neg_le_of_abs_le (hu m))
    have hvdb : IsBoundedUnder (· ≤ ·) atTop fun m => v m + d :=
      isBoundedUnder_of ⟨C + d, fun m => by linarith [(le_abs_self (v m)).trans (hv m)]⟩
    calc limsup u atTop ≤ limsup (fun m => v m + d) atTop :=
          limsup_le_limsup (Eventually.of_forall huv) huc hvdb
      _ = limsup v atTop + d := limsup_add_const atTop v d hvb hvc
  rw [abs_le]
  constructor
  · have := key b a hb ha fun m => by linarith [(abs_le.1 (hab m)).1]
    linarith
  · have := key a b ha hb fun m => by linarith [(abs_le.1 (hab m)).2]
    linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The point `(M, …, M, t, M, …, M)` with `t` in coordinate `j`. -/
private noncomputable def marginalProbe (j : ι) (t : ℝ) (M : ℕ) : ι → ℝ :=
  Function.update (fun _ => (M : ℝ)) j t

/-- **Marginal paths of an orthant path**: `h ↦ (z ↦ (limsup_{M → ∞} h(1{· ≤ (M, …, zⱼ, …, M)}))ⱼ)`.
For the empirical process on the orthants this is the vector of the marginal empirical
processes (`marginalPathEval_empProcOrthantPath`). -/
noncomputable def marginalPathEval (h : MeasurableOrthantPaths ι) (z : ι → ℝ) : ι → ℝ :=
  fun j => limsup (fun M : ℕ => h.eval (marginalProbe j (z j) M)) atTop

theorem norm_marginalPathEval_sub_le (h h' : MeasurableOrthantPaths ι) (z : ι → ℝ) :
    ‖marginalPathEval h z - marginalPathEval h' z‖ ≤ dist h h' := by
  refine (pi_norm_le_iff_of_nonneg dist_nonneg).2 fun j => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_limsup_sub_limsup_le (C := max ‖h.1‖ ‖h'.1‖)
    (fun m => (h.abs_eval_le _).trans (le_max_left _ _))
    (fun m => (h'.abs_eval_le _).trans (le_max_right _ _))
    (fun m => h.abs_eval_sub_le h' _)

theorem norm_marginalPathEval_le (h : MeasurableOrthantPaths ι) (z : ι → ℝ) :
    ‖marginalPathEval h z‖ ≤ ‖h.1‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  show |limsup (fun M : ℕ => h.eval (marginalProbe j (z j) M)) atTop| ≤ _
  have := abs_limsup_sub_limsup_le (a := fun M : ℕ => h.eval (marginalProbe j (z j) M))
    (b := fun _ => (0 : ℝ)) (C := ‖h.1‖) (d := ‖h.1‖)
    (fun m => h.abs_eval_le _) (fun m => by simp) (fun m => by simpa using h.abs_eval_le _)
  simpa using this

theorem measurable_marginalPathEval (h : MeasurableOrthantPaths ι) :
    Measurable (marginalPathEval h) := by
  refine measurable_pi_iff.2 fun j => ?_
  refine Measurable.limsup fun M => h.measurable_eval.comp ?_
  exact (continuous_const.update j (continuous_apply j)).measurable

/-- For the empirical process on the orthants, the marginal paths are the standardized marginal
empirical distribution functions: `√n(η̂ₙ − η₀)`. -/
theorem marginalPathEval_empProcOrthantPath (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    {n : ℕ} (x : Fin n → ι → ℝ) (z : ι → ℝ) :
    marginalPathEval (empProcOrthantPath P x) z =
      Real.sqrt n • (margEmpCdf x z - margCdf P z) := by
  funext j
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  refine Tendsto.limsup_eq ?_
  simp only [empProcOrthantPath_eval]
  refine Tendsto.const_mul _ (Tendsto.sub ?_ ?_)
  · -- the empirical part is eventually constant
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ i, ∑ k, |x i k|)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    unfold empDistrib margEmpCdf
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : x i ∈ Iic (marginalProbe j (z j) M) ↔ x i j ∈ Iic (z j) := by
      simp only [mem_Iic, Pi.le_def, marginalProbe]
      constructor
      · intro h; simpa using h j
      · intro h k
        by_cases hk : k = j
        · subst hk; simpa using h
        · rw [Function.update_of_ne hk]
          have h1 : |x i k| ≤ ∑ k, |x i k| :=
            Finset.single_le_sum (f := fun k => |x i k|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ k)
          have h2 : ∑ k, |x i k| ≤ ∑ i, ∑ k, |x i k| :=
            Finset.single_le_sum (f := fun i => ∑ k, |x i k|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          have h3 : (N : ℝ) ≤ M := by exact_mod_cast hM
          linarith [le_abs_self (x i k)]
    by_cases h : x i j ∈ Iic (z j)
    · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hiff.1 h'))]
  · -- the population part increases to the marginal distribution function
    have hmono : Monotone fun M : ℕ => Iic (marginalProbe j (z j) M) := by
      intro M M' hMM' y hy k
      have := hy k
      simp only [marginalProbe] at this ⊢
      by_cases hk : k = j
      · subst hk; simpa using this
      · rw [Function.update_of_ne hk] at this ⊢
        exact this.trans (by exact_mod_cast hMM')
    have hU : (⋃ M : ℕ, Iic (marginalProbe j (z j) M)) = {y : ι → ℝ | y j ≤ z j} := by
      ext y
      simp only [mem_iUnion, mem_Iic, mem_ofPred_eq, Pi.le_def, marginalProbe]
      constructor
      · rintro ⟨M, hM⟩; simpa using hM j
      · intro hy
        obtain ⟨N, hN⟩ := exists_nat_ge (∑ k, |y k|)
        refine ⟨N, fun k => ?_⟩
        by_cases hk : k = j
        · subst hk; simpa using hy
        · rw [Function.update_of_ne hk]
          have h1 : |y k| ≤ ∑ k, |y k| :=
            Finset.single_le_sum (f := fun k => |y k|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ k)
          linarith [le_abs_self (y k)]
    have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
    rw [hU] at hlim
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hlim

/-- **Corollary 3.13.21, asymptotic linearity, for the canonical sample** (van der Vaart and
Wellner (2023), p. 583), with the limit theory of the marginal empirical processes derived: for
the coordinate projections of `((ℝ^ι)^∞, P^∞)` and a law `P` whose coordinate marginals have no
atoms, uniformly in `t`, `√n(Ĉₙθ_t − C₀θ_t) = 𝔾ₙ(f_t + g_t) + o_P(1)`, for every class
`θ_t : ℝ^ι → ℝ` (countable index set) bounded by `B`, differentiable with `‖Dθ_t‖ ≤ L`,
**uniformly equicontinuous derivatives**, and uniform entropy on balls.

This is `tendsto_measure_sup_copulaSmooth_sub_empProc` with the local parameters
`ĥₙ = √n(𝔽ₙ − F)` in `MeasurableOrthantPaths ι` acting through their marginal paths
(`marginalPathEval`), asymptotically concentrated on compacta of continuous paths by the
multivariate Donsker theorem (`exists_isCompact_continuous_empProcOrthantPath`). Atomless
marginals are used only there; the book does not assume them for the convergence. -/
theorem tendsto_measure_sup_copulaSmooth_sub_empProc_canon (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] (hatom : ∀ j t, P {x | x j = t} = 0)
    {T : Type*} [Countable T]
    {θ : T → (ι → ℝ) → ℝ} {Dθ : T → (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hd : ∀ t u, HasFDerivAt (θ t) (Dθ t u) u) {L : ℝ} (hL : ∀ t u, ‖Dθ t u‖ ≤ L)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ t u v, ‖u - v‖ < ρ → ‖Dθ t u - Dθ t v‖ ≤ ε)
    {B : ℝ} (hB : 0 ≤ B) (hθB : ∀ t u, |θ t u| ≤ B)
    (hJ : ∀ R : ℝ, Tendsto (uniformEntropyIntegral
      (range fun t => fun u : closedBall (0 : ι → ℝ) R => θ t u) fun _ => B) (𝓝[>] 0) (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => canonLaw P {ω | ∃ t, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, θ t (margEmpCdf (fun i : Fin n => canonSample i ω) (canonSample i ω)) -
        ∫ z, θ t (margCdf P z) ∂P) -
      empProc P (smoothCopulaInfluence P (θ t) (Dθ t))
        (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) := by
  have hP := map_canonSample P 0
  have h := tendsto_measure_sup_copulaSmooth_sub_empProc (μ := canonLaw P) (X := canonSample)
    measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P) hd hL hc hB
    hθB hJ (H := MeasurableOrthantPaths ι) (ev := marginalPathEval)
    norm_marginalPathEval_sub_le measurable_marginalPathEval
    (𝒦 := {K | IsCompact K ∧ ∀ h ∈ K, Continuous h.eval}) (fun K hK => hK.1)
    (fun h _ => ⟨_, norm_marginalPathEval_le h⟩)
    (hh := fun n ω => empProcOrthantPath P (fun i : Fin n => canonSample i ω))
    (fun n ω z => by rw [hP]; exact marginalPathEval_empProcOrthantPath P _ z)
    (fun ε hε => exists_isCompact_continuous_empProcOrthantPath P hatom hε) hx
  simpa only [hP] using h

/-! ### Non-vacuity on `ℝ²` -/

/-- The coordinate sum `u ↦ u₀ + u₁` on `ℝ²`. -/
noncomputable def coordSumTwo : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

theorem coordSumTwo_apply (u : Fin 2 → ℝ) : coordSumTwo u = u 0 + u 1 := by
  simp [coordSumTwo]

theorem norm_coordSumTwo_le : ‖coordSumTwo‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v => by
    rw [coordSumTwo_apply, Real.norm_eq_abs]
    have h0 := norm_le_pi_norm v 0
    have h1 := norm_le_pi_norm v 1
    rw [Real.norm_eq_abs] at h0 h1
    linarith [abs_add_le (v 0) (v 1)]

/-- **Non-vacuity of Corollary 3.13.21** (`tendsto_measure_sup_copulaSmooth_sub_empProc_canon`),
with every hypothesis discharged, for `d = 2`: the law of `X = (U, tent(U))`, `U` uniform on
`[0, 1]` (`tentLaw`, atomless marginals), and the class
`θ_p(u) = η(θ sin(u₁ + u₂) + (1 − θ) cos(u₁ + u₂))`, `θ, η ∈ [0, 1] ∩ ℚ` (bounded by `1`,
gradient bounded and `4`-Lipschitz in the operator norm of `(ℝ², ‖·‖_∞)`, VC on every ball):
uniformly in `p`, `√n(Ĉₙθ_p − C₀θ_p) = 𝔾ₙ(f_p + g_p) + o_P(1)`. The functions depend on both
coordinates of the pseudo-observations. -/
theorem tendsto_measure_sup_copulaSmooth_sub_empProc_tent {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => canonLaw tentLaw {ω | ∃ p, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, sinCosMixture p
        (coordSumTwo (margEmpCdf (fun i : Fin n => canonSample i ω) (canonSample i ω))) -
        ∫ z, sinCosMixture p (coordSumTwo (margCdf tentLaw z)) ∂tentLaw) -
      empProc tentLaw (smoothCopulaInfluence tentLaw (fun u => sinCosMixture p (coordSumTwo u))
        (fun u => (sinCosMixtureFDeriv p (coordSumTwo u)).comp coordSumTwo))
        (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) := by
  have hb₁ : ∀ u, |Real.sin u| ≤ 1 := Real.abs_sin_le_one
  have hb₂ : ∀ u, |Real.cos u| ≤ 1 := Real.abs_cos_le_one
  refine tendsto_measure_sup_copulaSmooth_sub_empProc_canon tentLaw tentLaw_coord_eq
    (θ := fun p u => sinCosMixture p (coordSumTwo u))
    (Dθ := fun p u => (sinCosMixtureFDeriv p (coordSumTwo u)).comp coordSumTwo)
    (fun p u => (hasFDerivAt_sinCosMixture p (coordSumTwo u)).comp u
      coordSumTwo.hasFDerivAt) (L := 2) (fun p u => ?_) (fun ε hε => ?_) zero_le_one
    (fun p u => (abs_rationalMixture_le hb₁ hb₂ p.1 p.2.2 _).trans
      (by exact_mod_cast p.2.2.2)) (fun R => ?_) hx
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖sinCosMixtureFDeriv p (coordSumTwo u)‖ * ‖coordSumTwo‖ ≤ 1 * 2 :=
          mul_le_mul (norm_sinCosMixtureFDeriv_le _ _) norm_coordSumTwo_le (norm_nonneg _)
            zero_le_one
      _ = 2 := one_mul 2
  · refine ⟨ε / 4, by positivity, fun p u v huv => ?_⟩
    have hsub : (sinCosMixtureFDeriv p (coordSumTwo u)).comp coordSumTwo -
        (sinCosMixtureFDeriv p (coordSumTwo v)).comp coordSumTwo =
        (sinCosMixtureFDeriv p (coordSumTwo u) - sinCosMixtureFDeriv p (coordSumTwo v)).comp
          coordSumTwo := by
      rw [ContinuousLinearMap.sub_comp]
    rw [hsub]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := norm_sinCosMixtureFDeriv_sub_le p (coordSumTwo u) (coordSumTwo v)
    have h2 : |coordSumTwo u - coordSumTwo v| ≤ 2 * ‖u - v‖ := by
      rw [← map_sub, ← Real.norm_eq_abs]
      exact (coordSumTwo.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right norm_coordSumTwo_le (norm_nonneg _))
    calc ‖sinCosMixtureFDeriv p (coordSumTwo u) - sinCosMixtureFDeriv p (coordSumTwo v)‖ *
        ‖coordSumTwo‖ ≤ (2 * ‖u - v‖) * 2 :=
          mul_le_mul (h1.trans h2) norm_coordSumTwo_le (norm_nonneg _) (by positivity)
      _ ≤ ε := by nlinarith
  · have heq : (range fun p => fun u : closedBall (0 : Fin 2 → ℝ) R =>
          sinCosMixture p (coordSumTwo u)) =
        rationalMixtureClass (Real.sin ∘ coordSumTwo ∘ Subtype.val)
          (Real.cos ∘ coordSumTwo ∘ Subtype.val) := by
      ext f
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p.1, p.2, p.2.2, rfl⟩
      · rintro ⟨θ, η, hη, rfl⟩
        exact ⟨(θ, ⟨η, hη⟩), rfl⟩
    rw [heq]
    have hsm : Measurable (coordSumTwo ∘ Subtype.val : closedBall (0 : Fin 2 → ℝ) R → ℝ) :=
      coordSumTwo.continuous.measurable.comp measurable_subtypeVal
    have hm : ∀ f ∈ rationalMixtureClass
        (Real.sin ∘ coordSumTwo ∘ Subtype.val : closedBall (0 : Fin 2 → ℝ) R → ℝ)
        (Real.cos ∘ coordSumTwo ∘ Subtype.val), Measurable f := by
      rintro _ ⟨θ, η, -, rfl⟩
      exact measurable_rationalMixture (Real.measurable_sin.comp hsm)
        (Real.measurable_cos.comp hsm) θ η
    have hb : ∀ f ∈ rationalMixtureClass
        (Real.sin ∘ coordSumTwo ∘ Subtype.val : closedBall (0 : Fin 2 → ℝ) R → ℝ)
        (Real.cos ∘ coordSumTwo ∘ Subtype.val), ∀ u, |f u| ≤ (fun _ => (1 : ℝ)) u := by
      rintro _ ⟨θ, η, hη, rfl⟩ u
      exact (abs_rationalMixture_le (fun u => hb₁ _) (fun u => hb₂ _) θ hη u).trans
        (by show (η : ℝ) ≤ 1; exact_mod_cast hη.2)
    exact tendsto_uniformEntropyIntegral_of_isVCClass (isVCSubgraph_rationalMixtureClass _ _)
      hm measurable_const hb

end Canonical

/-! ### Weak convergence for the canonical sample, with a discharged example -/

section CanonicalWeak

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The influence function `f + g` of the smooth copula functional is measurable. -/
theorem measurable_smoothCopulaInfluence (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    {θ : (ι → ℝ) → ℝ} (hθ : Continuous θ) {Dθ : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hD : Continuous Dθ) : Measurable (smoothCopulaInfluence P θ Dθ) := by
  refine (hθ.measurable.comp (measurable_margCdf P)).add
    (Finset.measurable_sum _ fun j _ => ?_)
  have h1 : Continuous fun u => Dθ u (Pi.single j (1 : ℝ) : ι → ℝ) :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : ι → ℝ)).continuous.comp hD
  have hm : Measurable fun p : (ι → ℝ) × (ι → ℝ) =>
      Dθ (margCdf P p.2) (Pi.single j 1) * (Iic (p.2 j)).indicator (1 : ℝ → ℝ) (p.1 j) := by
    refine (h1.measurable.comp ((measurable_margCdf P).comp measurable_snd)).mul ?_
    have : (fun p : (ι → ℝ) × (ι → ℝ) => (Iic (p.2 j)).indicator (1 : ℝ → ℝ) (p.1 j)) =
        fun p => {q : ℝ × ℝ | q.1 ≤ q.2}.indicator 1 (p.1 j, p.2 j) := by
      funext p; exact indicator_Iic_one_apply _ _
    rw [this]
    exact measurable_indicator_le_one.comp
      (((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

/-- The influence function `f + g` is bounded by `B + d L`. -/
theorem abs_smoothCopulaInfluence_le (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    {θ : (ι → ℝ) → ℝ} {B : ℝ} (hθB : ∀ u, |θ u| ≤ B) {Dθ : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    {L : ℝ} (hL : ∀ u, ‖Dθ u‖ ≤ L) (y : ι → ℝ) :
    |smoothCopulaInfluence P θ Dθ y| ≤ B + Fintype.card ι * L := by
  unfold smoothCopulaInfluence
  refine (abs_add_le _ _).trans (add_le_add (hθB _) ?_)
  have hj : ∀ j, |∫ z, Dθ (margCdf P z) (Pi.single j 1) *
      (Iic (z j)).indicator (1 : ℝ → ℝ) (y j) ∂P| ≤ L := by
    intro j
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := L) (Eventually.of_forall fun z => ?_)).trans
      (by simp)
    have h1 : ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL (margCdf P z))
    rw [norm_mul]
    calc ‖Dθ (margCdf P z) (Pi.single j 1)‖ * ‖(Iic (z j)).indicator (1 : ℝ → ℝ) (y j)‖
        ≤ L * 1 := by
          refine mul_le_mul ?_ ?_ (norm_nonneg _) hL0
          · exact ((Dθ _).le_opNorm _).trans
              ((mul_le_mul (hL _) h1 (norm_nonneg _) hL0).trans (le_of_eq (mul_one L)))
          · rw [Real.norm_eq_abs]; exact abs_indicator_Iic_one_le _ _
      _ = L := mul_one L
  calc _ ≤ ∑ j : ι, L :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hj j)
    _ = Fintype.card ι * L := by simp

/-- **Corollary 3.13.21 for the canonical sample** (van der Vaart and Wellner (2023), p. 583):
under the hypotheses of `tendsto_measure_sup_copulaSmooth_sub_empProc_canon` (atomless marginals,
uniformly equicontinuous derivatives), if `(𝔾ₙ(f_t + g_t))_t` converges weakly in `ℓ^∞(T)` to `ν`
(`hGν`), then so does the copula process `√n(Ĉₙ − C₀)`. This is `weakConv_copulaSmooth` with
the local parameters of `tendsto_measure_sup_copulaSmooth_sub_empProc_canon`. -/
theorem weakConv_copulaSmooth_canon (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hatom : ∀ j t, P {x | x j = t} = 0) {T : Type*} [Countable T]
    {θ : T → (ι → ℝ) → ℝ} {Dθ : T → (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hd : ∀ t u, HasFDerivAt (θ t) (Dθ t u) u) {L : ℝ} (hL : ∀ t u, ‖Dθ t u‖ ≤ L)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ t u v, ‖u - v‖ < ρ → ‖Dθ t u - Dθ t v‖ ≤ ε)
    {B : ℝ} (hB : 0 ≤ B) (hθB : ∀ t u, |θ t u| ≤ B)
    (hJ : ∀ R : ℝ, Tendsto (uniformEntropyIntegral
      (range fun t => fun u : closedBall (0 : ι → ℝ) R => θ t u) fun _ => B) (𝓝[>] 0) (𝓝 0))
    {ν : Measure (LInf T)} [IsProbabilityMeasure ν] {C G : ℕ → (ℕ → ι → ℝ) → LInf T}
    (hC : ∀ n ω t, C n ω t = Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, θ t (margEmpCdf (fun i : Fin n => canonSample i ω) (canonSample i ω)) -
        ∫ z, θ t (margCdf P z) ∂P))
    (hG : ∀ n ω t, G n ω t = empProc P (smoothCopulaInfluence P (θ t) (Dθ t))
      (fun i : Fin n => canonSample i ω))
    (hGν : WeakConv (fun _ : ℕ => canonLaw P) G atTop ν) :
    WeakConv (fun _ : ℕ => canonLaw P) C atTop ν := by
  have hP := map_canonSample P 0
  exact weakConv_copulaSmooth (μ := canonLaw P) (X := canonSample) measurable_canonSample
    (iIndepFun_canonSample P) (identDistrib_canonSample P) hd hL hc hB hθB hJ
    (H := MeasurableOrthantPaths ι) (ev := marginalPathEval)
    norm_marginalPathEval_sub_le measurable_marginalPathEval
    (𝒦 := {K | IsCompact K ∧ ∀ h ∈ K, Continuous h.eval}) (fun K hK => hK.1)
    (fun h _ => ⟨_, norm_marginalPathEval_le h⟩)
    (hh := fun n ω => empProcOrthantPath P (fun i : Fin n => canonSample i ω))
    (fun n ω z => by rw [hP]; exact marginalPathEval_empProcOrthantPath P _ z)
    (fun ε hε => exists_isCompact_continuous_empProcOrthantPath P hatom hε)
    (fun n ω t => by rw [hP]; exact hC n ω t) (fun n ω t => by rw [hP]; exact hG n ω t) hGν

/-- The pair `(θ, η) = (1, 1)`, for which `sinCosMixture` is `sin`. -/
def sinPair : Icc (0 : ℚ) 1 × Icc (0 : ℚ) 1 :=
  (⟨1, zero_le_one, le_rfl⟩, ⟨1, zero_le_one, le_rfl⟩)

/-- **Non-vacuity of Corollary 3.13.21 including the Donsker hypothesis `hGν`**
(`weakConv_copulaSmooth_canon`, and through it `weakConv_copulaSmooth`), with every hypothesis
discharged: for the law of `X = (U, tent(U))` on `ℝ²` (`tentLaw`) and the one-point class
`{θ}`, `θ(u) = sin(u₁ + u₂)` (`sinCosMixture sinPair ∘ coordSumTwo`), there is a Borel
probability measure `ν` on `ℓ^∞(Unit)`, the weak limit of `(𝔾ₙ(f + g))`, which exists, and
`√n(Ĉₙθ − C₀θ) ⇝ ν`. The Donsker property is that of a single square-integrable function
(`isDonsker_singleton`). -/
theorem weakConv_copulaSmooth_tent_sin :
    ∃ ν : Measure (LInf Unit), IsProbabilityMeasure ν ∧
      (∃ G : ℕ → (ℕ → Fin 2 → ℝ) → LInf Unit, ∀ n ω t, G n ω t = empProc tentLaw
        (smoothCopulaInfluence tentLaw (fun u => sinCosMixture sinPair (coordSumTwo u))
          (fun u => (sinCosMixtureFDeriv sinPair (coordSumTwo u)).comp coordSumTwo))
        (fun i : Fin n => canonSample i ω)) ∧
      ∀ C G : ℕ → (ℕ → Fin 2 → ℝ) → LInf Unit,
        (∀ n ω t, C n ω t = Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin n, sinCosMixture sinPair
          (coordSumTwo (margEmpCdf (fun i : Fin n => canonSample i ω) (canonSample i ω))) -
            ∫ z, sinCosMixture sinPair (coordSumTwo (margCdf tentLaw z)) ∂tentLaw)) →
        (∀ n ω t, G n ω t = empProc tentLaw
          (smoothCopulaInfluence tentLaw (fun u => sinCosMixture sinPair (coordSumTwo u))
            (fun u => (sinCosMixtureFDeriv sinPair (coordSumTwo u)).comp coordSumTwo))
          (fun i : Fin n => canonSample i ω)) →
        WeakConv (fun _ : ℕ => canonLaw tentLaw) G atTop ν ∧
          WeakConv (fun _ : ℕ => canonLaw tentLaw) C atTop ν := by
  have hb₁ : ∀ u, |Real.sin u| ≤ 1 := Real.abs_sin_le_one
  have hb₂ : ∀ u, |Real.cos u| ≤ 1 := Real.abs_cos_le_one
  set θ : (Fin 2 → ℝ) → ℝ := fun u => sinCosMixture sinPair (coordSumTwo u) with hθdef
  set Dθ : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ :=
    fun u => (sinCosMixtureFDeriv sinPair (coordSumTwo u)).comp coordSumTwo with hDdef
  have hd : ∀ u, HasFDerivAt θ (Dθ u) u := fun u =>
    (hasFDerivAt_sinCosMixture sinPair (coordSumTwo u)).comp u coordSumTwo.hasFDerivAt
  have hL : ∀ u, ‖Dθ u‖ ≤ 2 := fun u => by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖sinCosMixtureFDeriv sinPair (coordSumTwo u)‖ * ‖coordSumTwo‖ ≤ 1 * 2 :=
          mul_le_mul (norm_sinCosMixtureFDeriv_le _ _) norm_coordSumTwo_le (norm_nonneg _)
            zero_le_one
      _ = 2 := one_mul 2
  have hDc : ∀ u v, ‖Dθ u - Dθ v‖ ≤ 4 * ‖u - v‖ := by
    intro u v
    have hsub : Dθ u - Dθ v = (sinCosMixtureFDeriv sinPair (coordSumTwo u) -
        sinCosMixtureFDeriv sinPair (coordSumTwo v)).comp coordSumTwo := by
      rw [ContinuousLinearMap.sub_comp]
    rw [hsub]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := norm_sinCosMixtureFDeriv_sub_le sinPair (coordSumTwo u) (coordSumTwo v)
    have h2 : |coordSumTwo u - coordSumTwo v| ≤ 2 * ‖u - v‖ := by
      rw [← map_sub, ← Real.norm_eq_abs]
      exact (coordSumTwo.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right norm_coordSumTwo_le (norm_nonneg _))
    calc ‖sinCosMixtureFDeriv sinPair (coordSumTwo u) -
        sinCosMixtureFDeriv sinPair (coordSumTwo v)‖ * ‖coordSumTwo‖ ≤ (2 * ‖u - v‖) * 2 :=
          mul_le_mul (h1.trans h2) norm_coordSumTwo_le (norm_nonneg _) (by positivity)
      _ = 4 * ‖u - v‖ := by ring
  have hDcont : Continuous Dθ :=
    LipschitzWith.continuous (K := 4) (LipschitzWith.of_dist_le_mul fun u v => by
      rw [dist_eq_norm, dist_eq_norm]; exact_mod_cast hDc u v)
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  have hθB : ∀ u, |θ u| ≤ 1 := fun u =>
    (abs_rationalMixture_le hb₁ hb₂ sinPair.1 sinPair.2.2 _).trans
      (by exact_mod_cast sinPair.2.2.2)
  set f := smoothCopulaInfluence tentLaw θ Dθ with hfdef
  have hfm : Measurable f := measurable_smoothCopulaInfluence tentLaw hθc hDcont
  have hf2 : MemLp f 2 tentLaw := MemLp.of_bound hfm.aestronglyMeasurable
    (1 + Fintype.card (Fin 2) * 2) (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact abs_smoothCopulaInfluence_le tentLaw hθB hL y)
  obtain ⟨hB, ν', hν', -, hw'⟩ := isDonsker_singleton (P := tentLaw) hfm hf2
  let φ : Unit → ↥({f} : Set ((Fin 2 → ℝ) → ℝ)) := fun _ => ⟨f, rfl⟩
  have hw := hw'.map (continuous_lInfPrecomp φ)
  refine ⟨ν'.map (lInfPrecomp φ), inferInstance,
    ⟨fun n ω => lInfPrecomp φ (empProcLInfOf tentLaw hB (fun i : Fin n => canonSample i ω)),
      fun n ω t => rfl⟩, fun C G hC hG => ?_⟩
  have heq : G = fun n ω => lInfPrecomp φ
      (empProcLInfOf tentLaw hB (fun i : Fin n => canonSample i ω)) := by
    funext n ω
    ext t
    rw [hG]
    rfl
  have hGν : WeakConv (fun _ : ℕ => canonLaw tentLaw) G atTop (ν'.map (lInfPrecomp φ)) := by
    rw [heq]; exact hw
  refine ⟨hGν, ?_⟩
  refine weakConv_copulaSmooth_canon tentLaw tentLaw_coord_eq (T := Unit)
    (θ := fun _ => θ) (Dθ := fun _ => Dθ) (fun _ => hd) (fun _ => hL)
    (fun ε hε => ⟨ε / 4, by positivity, fun _ u v huv => (hDc u v).trans (by linarith)⟩)
    zero_le_one (fun _ => hθB) (fun R => ?_) hC hG hGν
  have hsub : (range fun _ : Unit => fun u : closedBall (0 : Fin 2 → ℝ) R => θ u) ⊆
      rationalMixtureClass (Real.sin ∘ coordSumTwo ∘ Subtype.val)
        (Real.cos ∘ coordSumTwo ∘ Subtype.val) := by
    rintro _ ⟨_, rfl⟩
    exact ⟨sinPair.1, sinPair.2, sinPair.2.2, rfl⟩
  have hsm : Measurable (coordSumTwo ∘ Subtype.val : closedBall (0 : Fin 2 → ℝ) R → ℝ) :=
    coordSumTwo.continuous.measurable.comp measurable_subtypeVal
  refine tendsto_uniformEntropyIntegral_of_isVCClass
    ((isVCSubgraph_rationalMixtureClass _ _).mono (image_mono hsub)) ?_ measurable_const ?_
  · rintro _ ⟨_, rfl⟩
    exact measurable_rationalMixture (Real.measurable_sin.comp hsm)
      (Real.measurable_cos.comp hsm) sinPair.1 sinPair.2
  · rintro _ ⟨_, rfl⟩ u
    exact hθB u

end CanonicalWeak

end RandomEmpirical

end EmpiricalProcess
