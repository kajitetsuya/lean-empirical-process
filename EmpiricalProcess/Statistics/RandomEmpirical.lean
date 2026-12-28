/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Weak.Portmanteau
import EmpiricalProcess.Bracketing.Mgf
import EmpiricalProcess.Bracketing.Euclidean

/-!
# Random empirical processes (empirical processes with estimated parameters)

van der Vaart and Wellner (2023), Chapter 3.13 "Random Empirical Processes" (pp. 569–584).
Given functions `f_{θ,η} : 𝒳 → ℝ` and estimators `η̂ₙ`, the aim is (3.13.2) (p. 569):

  `sup_θ |𝔾ₙ(f_{θ,η̂ₙ} − f_{θ,η₀})| → 0` in outer probability,

which, through the decomposition on p. 569,
`√n(ℙₙf_{θ,η̂ₙ} − Pf_{θ,η₀}) = 𝔾ₙ(f_{θ,η̂ₙ} − f_{θ,η₀}) + 𝔾ₙf_{θ,η₀} + √nP(f_{θ,η̂ₙ} − f_{θ,η₀})`,
reduces the limit theory of the random empirical process to a Donsker theorem for
`{f_{θ,η₀}}` plus a delta-method for the drift term.

## Numbered items and status

* **Decomposition** (p. 569): `sqrt_mul_sub_eq_empProc_add`; with (3.13.2) it gives the
  uniform asymptotic equivalence `tendsto_measure_sup_sub_drift`.
* **The common core** (the argument behind Theorems 3.13.4, 3.13.5, 3.13.8 and Lemmas
  3.13.12, 3.13.13): `tendsto_measure_exists_abs_empProc_gt` (an `L₂(P)` modulus at `0` of
  `𝔾ₙ` on classes `Dₙ` that may depend on `n`, plus consistency) and its rate form
  `tendsto_measure_exists_abs_empProc_gt_of_rate`.
* **Theorem 3.13.4** (p. 570), with explicit base/difference control in the library:
  `tendsto_measure_sup_empProc_sub_of_aec`; bridges
  `tendsto_measure_sup_empProc_sub_of_l2Bracketing` (Theorem 2.5.6) and
  `tendsto_measure_sup_empProc_sub_of_isDonskerL2` (canonical space).
* **Theorem 3.13.5** (p. 570): `tendsto_measure_sup_empProc_sub_of_modulus`, with the
  maximal-inequality step of the book's proof (Theorems 2.14.16 / 2.14.1 with Lindeberg
  envelopes, the uniform Glivenko–Cantelli step for `𝓕ₙ²`, and Problem 3.13.3) entering as the
  modulus hypothesis `hmod`. That step is carried out in
  `EmpiricalProcess.Statistics.RandomEmpiricalMaximal` (bracketing) and
  `EmpiricalProcess.Statistics.RandomEmpiricalUniform` (uniform entropy).
  The arbitrary P-measurable extension with an explicit controller of the actual differences
  is `tendsto_measure_sup_empProc_sub_of_pMeasurable_uniformEntropy` in
  `RandomEmpiricalPMeasurableApplication`. Its closed localized classes and ambient squared
  class are distinct auxiliary hypotheses.
  The literal printed Theorems 3.13.4 and 3.13.5 omit sufficient base-class control:
  `BaseClassCounterexample.exists_isDonsker_not_tendsto_sup_empProc` and
  `BaseClassCounterexample.exists_entropy_not_tendsto_sup_empProc` in
  `RandomEmpiricalBaseCounterexample` give measurable iid uniform models with original classes `{0}`
  but actual target supremum `√n`. The second certificate uses the printed bracketing branch. The
  valid library theorems controlling the actual differences or including the base class are
  preserved.
* **Theorem 3.13.8** (p. 572): `tendsto_measure_sup_empProc_sub_of_rate`, with the maximal
  inequality (Theorems 2.14.17 / 2.14.2 under `J(δₙ) ≲ √nδₙ²`) entering as `hmod`. The book
  writes (3.13.7) as `sup_θ P(f_{θ,η̂ₙ} − f_{θ,η₀})² = O*_P(δₙ)`, but its proof works on the
  balls `𝓕_{n,Mδₙ}`, i.e. `Pf² ≤ M²δₙ²`, which needs `O*_P(δₙ²)`: the two are inconsistent.
  The library uses an `L₂(P)` radius `rₙ`, with entropy at `rₙ` and squared risk
  `O*_P(rₙ²)`. The printed squared-risk premise alone is not asserted to suffice at the
  printed entropy radius. The arbitrary P-measurable uniform-entropy version is
  `tendsto_measure_sup_empProc_sub_of_pMeasurable_uniformEntropy_rate` in
  `RandomEmpiricalPMeasurableRate`, with explicit control of the actual differences bounded
  by one, and separate P-measurability of closed localized classes and their squares.
  Its quantitative maximal inequality is in `RandomEmpiricalPMeasurableVariance`.
  The literal original-class statement is refuted through its bracketing branch by
  `BaseClassCounterexample.exists_entropy_rate_not_tendsto_sup_empProc` in
  `RandomEmpiricalRateCounterexample`: source entropy equals the radius and satisfies
  the rate balance, every population risk is zero, but the actual supremum equals `√n`.
  This missing-base-control failure is independent of the radius-versus-risk discrepancy;
  the corrected positive theorems retain their explicit actual-difference assumptions.
* **Theorem 3.13.9 and the retained-support form of Addendum 3.13.10** (pp. 572–573):
  `tendsto_measure_sup_empProc_of_tight`
  (local parameters in an arbitrary pseudometric space, an arbitrary family `𝒦` of compact sets
  carrying the asymptotic mass), and the book's Banach-space form with `√n(η̂ₙ − η₀) ⇝ Z`:
  `tendsto_measure_sup_empProc_of_weakConv`. The printed positive decreasing-path
  condition (iii) is handled by `tendsto_measure_sup_empProc_of_weakConv_antitone` in
  `RandomEmpiricalShrinking`, without monotonicity of the envelopes. The all-null-sequence
  core here uses `exists_pos_eventually_of_forall_tendsto_zero`.
  `CompactCarriers.tendsto_measure_sup_empProc_of_fullMass_carriers` in
  `RandomEmpiricalCompactCarriers` derives high-mass finite unions from full limiting mass
  of the ACTUAL compact union, without nesting. The distinct neighborhood/testing-only
  relaxation is treated by `CompactCarrierExample.neighborhoodOnly_counterexample` in
  `RandomEmpiricalCompactCarrierExample`: every open-neighborhood union has limiting mass
  one, the actual testing union has mass zero, and the original empirical conclusion fails.
  This is an interpretation-dependent Addendum distinction, not an unqualified source error
  or a refutation of Theorem 3.13.9 with its original compact tests.
  The inequality `|𝔾ₙf| ≤ 2√nPF + |𝔾ₙF|` of the proof is the library's
  `abs_empProc_le_of_abs_le` (`EmpiricalProcess.Bracketing.Mgf`).
* **Lemma 3.13.12** (p. 574): `tendsto_measure_sup_empProc_of_subset` is this file's
  subset core. The literal original-Donsker-union frontend is
  `tendsto_measure_sup_empProc_of_isDonsker_union` in `RandomEmpiricalShrinking`, with
  extended nonnegative second-moment nullity. Its `_iid` version retains any measurable iid
  sample; zero membership, bounded original means and finite early suprema are not assumed.
* **Lemma 3.13.13** (p. 574): `tendsto_measure_sup_empProc_of_modulus_le`, with the maximal
  inequality entering as the modulus hypothesis (discharged in the same two files).
  `tendsto_measure_sup_empProc_of_pMeasurable_uniformEntropy` in
  `RandomEmpiricalPMeasurableLocal` proves its arbitrary P-measurable uniform-entropy case,
  with localized P-measurability and ambient squared-class P-measurability explicit.
  `SingletonSpikes.nonpointwise_spikes_example` discharges the conditions for a class with
  no countable pointwise approximants. The quantitative P-measurable extension is in
  `RandomEmpiricalPMeasurableVariance` and `RandomEmpiricalPMeasurableRate`.
  The literal positive-antitone entropy-path and eventual envelope-L2 inputs for both native
  covering and L2-bracketing branches are handled by
  `tendsto_measure_sup_empProc_of_antitone_coveringEntropy` and
  `tendsto_measure_sup_empProc_of_antitone_bracketingEntropy` in `RandomEmpiricalShrinking`.
  The finite-prefix repair preserves the original classes eventually.
* **Lemma 3.13.14** (p. 575):
  `tendsto_measure_sup_empProc_comp_of_pMeasurable_uniformEntropy` in
  `RandomEmpiricalPMeasurableComposition` handles general measurable indexing functions,
  with actual composed differences and their squares explicitly P-measurable.
  `tendsto_uniformEntropyIntegral_zero_of_ne_top` in `RandomEmpiricalFiniteEntropy`
  derives small-radius continuity from finite fixed-class library `J(1)`, keeping the
  supremum outside the integral. `Statistics.CoveringUniformEntropy` compares strict packing with
  open external L2 covering entropy at doubled radii, for finitely discrete laws. It supplies
  source-shaped P-measurable variance, rate and composition statements. Full-source
  supremum domination applies for nonempty classes or the same stated empty-class convention.
* **Lemma 3.13.15** (p. 576), the part concerning conditions (ii)–(iii) of Theorem 3.13.9:
  for uniformly Lipschitz `θ` the envelopes can be taken constant `Lδ/√n`
  (`tendsto_measure_sup_empProc_of_tight_lipschitz`, `tendsto_measure_sup_empProc_comp`).
  Condition (i) (proved in the book through Lemma 3.13.14 and uniform entropy of `Θ_K`) enters
  as a hypothesis here; the full lemma, with condition (i) derived, is
  `tendsto_measure_sup_empProc_comp_of_lipschitz` in
  `EmpiricalProcess.Statistics.RandomEmpiricalLipschitz`. The book's display takes `L = 1`.
* **Lemma 3.13.16** (p. 576) is **false as stated** (uniformly in `θ`): for
  `Θ = {u ↦ sin(ku)/k : k > 0}` (continuously differentiable, `|θ̇| ≤ 1`), `η₀ = 0`, `h = 1`,
  the difference quotients miss the claimed derivative by exactly `1` at every `t > 0`
  (`exists_diffQuot_sin_sub_eq`, `not_uniform_diffQuot_sin`), so the map is not even uniformly
  Gâteaux differentiable into `ℓ^∞(Θ)`. The book's proof applies dominated convergence to
  `θ̇(η₀ + stₙhₙ) − θ̇(η₀)` for each `θ` but not uniformly in `θ`; an equicontinuity condition
  on `{θ̇ : θ ∈ Θ}` is missing. The counterexample is exactly a failure of equicontinuity of
  `{θ̇}` at `0` (`sin_class_not_equicont`; all its properties together:
  `sin_class_counterexample`).
  **Repair** (`tendsto_diffQuot_of_equicont`): if in addition `{θ̇ : θ ∈ Θ}` is uniformly
  equicontinuous with a common modulus, then for every `tₙ ↓ 0` and `hₙ → h` in `L₁(P)`,
  `sup_θ |P(θ(η₀ + tₙhₙ) − θ(η₀))/tₙ − P θ̇(η₀)h| → 0`, i.e. the lemma's Hadamard
  differentiability into `ℓ^∞(Θ)` tangentially to `L₁(P)^d`, on any normed space `V` (the book:
  `ℝ^d`). The proof replaces `hₙ` by `h` at cost `P‖hₙ − h‖` (Lipschitz) and splits on
  `{tₙ‖h‖ < ρ}`, so no uniform integrability of `hₙ` is needed
  (`abs_sub_sub_le_of_equicont`). Not formalized: the variant with equicontinuity only at
  `P∘η₀⁻¹`-almost every point.
  **Knock-on effects.** The remark after Lemma 3.13.16 (p. 577, the uniform-norm version on
  `ℓ^∞_m(𝒳, ℝ^d)`) fails for the same class (`h = 1` is bounded). Corollary 3.13.21
  (copula process indexed by smooth `θ`, p. 583) fails even for uniform continuous
  marginals: `not_weakConv_copulaRotationCubeProc_canon` gives a countable smooth class
  satisfying its derivative and entropy bounds whose empirical-copula process has no weak
  limit. Positive results with uniformly equicontinuous derivatives are formalized under
  their stated assumptions in `EmpiricalProcess.Statistics.RandomEmpiricalCopula`. The
  smooth-`θ` remark on Kendall's process (p. 582) likewise relies on Lemma 3.13.16.
* **Non-vacuity**: `tendsto_measure_empProc_mul_sub_of_consistent` (Theorem 3.13.4 for an
  i.i.d. sample, `f_η = η·φ` with `φ ∈ L₂(P)` and `η` in `[−1, 1]`, via Theorem 2.5.6 and the
  parametric bracketing bound); `tendsto_measure_sup_empProc_abs_shift` (Theorem 3.13.9,
  genuinely: `𝒳 = ℝ`, i.i.d. with a first moment, `η₀ = id`, `θ_a(u) = |u − a|`,
  `a ∈ [−1, 1]`, any asymptotically tight `ĥₙ`, possibly depending on the sample; condition
  (i) via Lemma 3.13.12 and Theorem 2.5.6); and the degenerate
  `tendsto_measure_sup_empProc_comp_const` (constant `η₀`, where `𝔾ₙ` of the differences
  vanishes).
* Elsewhere: the maximal-inequality derivations of the modulus hypotheses `hmod` in
  Theorems 3.13.5, 3.13.8 and Lemma 3.13.13 are in
  `EmpiricalProcess.Statistics.RandomEmpiricalMaximal` (bracketing) and
  `EmpiricalProcess.Statistics.RandomEmpiricalUniform` (uniform entropy), and Lemma 3.13.14 is
  in the latter. Lemmas 3.13.17–3.13.19 (survival functions, conditional laws weakly
  continuous in `s`) are in `EmpiricalProcess.Statistics.RandomEmpiricalConditional`
  (Lemma 3.13.17 for `d = 1` only, with conditions (i)–(ii) of Theorem 3.13.9 as hypotheses;
  a corrected form for `d ≥ 2` is in `EmpiricalProcess.Statistics.RandomEmpiricalSurvivalMulti`).
  Corollary 3.13.20 (Kendall's process) is in `EmpiricalProcess.Statistics.KendallProcess`
  (abstract form) and `EmpiricalProcess.Statistics.RandomEmpiricalSurvivalBivariate` (on `ℝ^d`
  with the multivariate Donsker ingredients derived, and a `d = 2` example).
  Problem 3.13.3 (both assertions), Problem 3.13.4 (i) and the almost-sure part of (iii) (every
  `d` and every `ℓ_p` norm), and Lemma 3.13.16 for a single `θ` are in
  `EmpiricalProcess.Statistics.RandomEmpiricalSingleParameter`.
  Problem 3.13.4 (ii) and the normal limit in (iii) are in
  `EmpiricalProcess.Statistics.RandomEmpiricalMeanAbsDev`; Problem 3.13.5 for a single `θ` with
  a derivative of polynomial growth is in `EmpiricalProcess.Statistics.RandomEmpiricalGrowth`.
  Corollary 3.13.21 (copula process indexed by smooth `θ`), under uniformly equicontinuous
  derivatives, is in `EmpiricalProcess.Statistics.RandomEmpiricalCopula`, and Problem 3.13.1
  with closed covariance balls (for every law with a finite second moment) is in
  `EmpiricalProcess.Statistics.RandomEmpiricalGaussianSupport`; the literal intrinsic OPEN-ball
  support for the same centered Gaussian law is in
  `EmpiricalProcess.Statistics.RandomEmpiricalIntrinsicSupport`. Problem 3.13.2 (copula process
  indexed by orthants) is in `EmpiricalProcess.Statistics.RandomEmpiricalCopulaOrthant`.
  Not formalized: the other examples of §3.13.4. The uniform-in-`θ` derivative conclusion
  of Lemma 3.13.16 remains refuted. The SCALAR `C1` Problem 3.13.5 frontend from the finite
  RAW outer maximal-gradient moment on a TRUE function-`L_p` ball of ACTUAL measurable profiles,
  including `p = ∞, q = 1`, is in
  `EmpiricalProcess.Statistics.RandomEmpiricalLocalGradientMoments`; it assumes no global growth.
  RAW representative suprema and AE essential envelopes remain distinct.

## Encodings and deviations (the library's own conventions)

* The sample is `X : ℕ → Ω → 𝒳` on one space `(Ω, μ)`; `μ s` for an arbitrary set is the outer
  probability. No independence is assumed in the abstract theorems: everything about the law
  of the sample enters through the asymptotic-equicontinuity or modulus hypotheses, which the
  library verifies for i.i.d. samples (bracketing and VC classes) and `P = μ ∘ X₀⁻¹`.
* "`Zₙ → 0` in outer probability" for a supremum over `θ` is written
  `∀ x > 0, μ{∃ θ, x < |Zₙ(θ)|} → 0`; consistency (3.13.3) is
  `∀ ε > 0, μ{∃ θ, ε ≤ ‖f_{θ,η̂ₙ} − f_{θ,η₀}‖_{P,2}} → 0` (equivalent to the book's squared
  form). `P(η̂ₙ ∈ H₀) → 1` is `μ{η̂ₙ ∉ H₀} → 0`.
* In this file, `P`-Donsker enters as asymptotic `L₂(P)`-equicontinuity `AsympL2Equicont`
  (the form of `IsDonskerL2` and of this file's Donsker consumers). Valid Theorem 3.13.4
  consumers retain explicit base-class or actual-difference control. The literal printed
  omission is refuted above; no general raw-version implication from `L₂(P)` closure is used.
  This file's Lemma 3.13.12 subset core assumes `0 ∈ 𝓕`. The literal frontend in
  `RandomEmpiricalShrinking` derives
  a proper unit-L2 restriction and adjoins zero internally; it does not assume zero membership
  or bounded means of the original union.
* In Theorem 3.13.9 the envelopes are required `P`-integrable and the functions `f` integrable
  (to use linearity of `𝔾ₙ` in Lean's integral, where non-integrable functions integrate to
  `0`). The local parameter set is any pseudometric space; the Banach form specializes it.
-/

namespace EmpiricalProcess

namespace RandomEmpirical

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → 𝒳} {P : Measure 𝒳}

/-! ### Definitions -/

/-- **Asymptotic `L₂(P)`-equicontinuity** of `𝔾ₙ` on `𝓕` in outer probability (§2.1.2, the
characterization of `P`-Donsker classes, with the `L₂(P)` semimetric; the third clause of
`IsDonskerL2`): for every `x, η > 0` there is `δ > 0` with
`μ*(∃ f, g ∈ 𝓕, ‖f − g‖_{P,2} < δ, |𝔾ₙ(f − g)| > x) ≤ η` for all large `n`. -/
def AsympL2Equicont (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) :
    Prop :=
  ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
    μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
      x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η

/-- **`L₂(P)` modulus at `0`** of `𝔾ₙ` along a sequence of classes `Dₙ` (the property derived in
the proofs of Theorem 3.13.5 and Lemma 3.13.13, p. 570, from maximal inequalities): for every
`x, η > 0` there is `δ > 0` with `μ*(∃ f ∈ Dₙ, ‖f‖_{P,2} < δ, |𝔾ₙf| > x) ≤ η` for large `n`. -/
def AsympL2NullModulus (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (P : Measure 𝒳)
    (D : ℕ → Set (𝒳 → ℝ)) : Prop :=
  ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
    μ {ω | ∃ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal δ ∧
      x < |empProc P f (fun i : Fin n => X i ω)|} ≤ η

/-- The differences `{f − g : f, g ∈ 𝓕}`. -/
def pairDiffSet (𝓕 : Set (𝒳 → ℝ)) : Set (𝒳 → ℝ) :=
  {h | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, h = f - g}

/-- Asymptotic equicontinuity on `𝓕` is the modulus at `0` on the differences of `𝓕`. -/
theorem AsympL2Equicont.nullModulus {𝓕 : Set (𝒳 → ℝ)} (h : AsympL2Equicont μ X P 𝓕) :
    AsympL2NullModulus μ X P (fun _ => pairDiffSet 𝓕) := by
  intro x hx η hη
  obtain ⟨δ, hδ, hev⟩ := h x hx η hη
  refine ⟨δ, hδ, hev.mono fun n hn => le_trans (measure_mono ?_) hn⟩
  rintro ω ⟨_, ⟨f, hf, g, hg, rfl⟩, h1, h2⟩
  exact ⟨f, hf, g, hg, h1, h2⟩

/-- Asymptotic equicontinuity on `𝓕 ∋ 0` gives the modulus at `0` on `𝓕` itself. -/
theorem AsympL2Equicont.nullModulus_self {𝓕 : Set (𝒳 → ℝ)} (h : AsympL2Equicont μ X P 𝓕)
    (h0 : (0 : 𝒳 → ℝ) ∈ 𝓕) : AsympL2NullModulus μ X P (fun _ => 𝓕) := by
  intro x hx η hη
  obtain ⟨δ, hδ, hev⟩ := h x hx η hη
  refine ⟨δ, hδ, hev.mono fun n hn => le_trans (measure_mono ?_) hn⟩
  rintro ω ⟨f, hf, h1, h2⟩
  exact ⟨f, hf, 0, h0, by rwa [sub_zero], by rwa [sub_zero]⟩

/-- **Theorem 2.5.6** (p. 194) in the form `AsympL2Equicont`, for an i.i.d. sample with law
`P = μ ∘ X₀⁻¹` and a class with finite `L₂(P)` bracketing integral. -/
theorem asympL2Equicont_of_l2Bracketing [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i))
    (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hJ : l2BracketingIntegral (μ.map (X 0)) 1 𝓕 ≠ ⊤) :
    AsympL2Equicont μ X (μ.map (X 0)) 𝓕 := fun _ hx _ hη =>
  eventually_measure_empProc_le_of_l2Bracketing_sample μ X hX hind hid hFm hJ hx hη

/-- `IsDonskerL2` gives `AsympL2Equicont` on the canonical space `(𝒳^∞, P^∞)`. -/
theorem asympL2Equicont_of_isDonskerL2 [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}
    (h : IsDonskerL2 P 𝓕) : AsympL2Equicont (canonLaw P) canonSample P 𝓕 :=
  h.2.2

/-! ### The decomposition (p. 569) -/

/-- **The decomposition on p. 569**:
`√n(ℙₙf − Pg) = 𝔾ₙ(f − g) + 𝔾ₙg + √nP(f − g)` for integrable `f, g`. With `f = f_{θ,η̂ₙ}` and
`g = f_{θ,η₀}` this is the book's display. -/
theorem sqrt_mul_sub_eq_empProc_add {f g : 𝒳 → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    {n : ℕ} (y : Fin n → 𝒳) :
    Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, f (y i) - ∫ z, g z ∂P) =
      empProc P (f - g) y + empProc P g y + Real.sqrt n * ∫ z, (f z - g z) ∂P := by
  rw [empProc_sub hf hg, empProc_eq_sqrt_mul, empProc_eq_sqrt_mul, integral_sub hf hg]
  ring

/-- **(3.13.2) as a uniform asymptotic equivalence** (p. 569): if (3.13.2) holds, then
`√n(ℙₙf_{θ,η̂ₙ} − Pf_{θ,η₀}) = 𝔾ₙf_{θ,η₀} + √nP(f_{θ,η̂ₙ} − f_{θ,η₀}) + o_{P*}(1)` uniformly in
`θ`, so the limit of the random empirical process is that of `𝔾ₙf_{θ,η₀}` plus the drift. -/
theorem tendsto_measure_sup_sub_drift {T H : Type*} {f : T → H → 𝒳 → ℝ}
    (hfi : ∀ θ η, Integrable (f θ η) P) {η₀ : H} {ηh : ℕ → Ω → H}
    (hrem : ∀ x : ℝ, 0 < x → Tendsto (fun n => μ {ω | ∃ θ,
      x < |empProc P (f θ (ηh n ω) - f θ η₀) (fun i : Fin n => X i ω)|}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, f θ (ηh n ω) (X i ω) - ∫ z, f θ η₀ z ∂P) -
        empProc P (f θ η₀) (fun i : Fin n => X i ω) -
          Real.sqrt n * ∫ z, (f θ (ηh n ω) z - f θ η₀ z) ∂P|}) atTop (𝓝 0) := by
  refine (hrem x hx).congr fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  refine exists_congr fun θ => ?_
  rw [sqrt_mul_sub_eq_empProc_add (hfi θ (ηh n ω)) (hfi θ η₀)]
  ring_nf

/-! ### The common core of Theorems 3.13.4, 3.13.5, 3.13.8 -/

/-- **The core of Theorems 3.13.4 and 3.13.5** (p. 570, the argument of Lemma 3.3.5): if `𝔾ₙ`
has an `L₂(P)` modulus at `0` on classes `Dₙ`, the random functions `gₙ(t)` (indexed by an
arbitrary set) lie in `Dₙ` with outer probability tending to one, and
`sup_t ‖gₙ(t)‖_{P,2} → 0` in outer probability, then `sup_t |𝔾ₙ gₙ(t)| → 0` in outer
probability. -/
theorem tendsto_measure_exists_abs_empProc_gt {T : Type*} {D : ℕ → Set (𝒳 → ℝ)}
    (hmod : AsympL2NullModulus μ X P D) {g : ℕ → Ω → T → 𝒳 → ℝ}
    (hmem : Tendsto (fun n => μ {ω | ∃ t, g n ω t ∉ D n}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ∃ t,
      ENNReal.ofReal ε ≤ eLpNorm (g n ω t) 2 P}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ t, x < |empProc P (g n ω t) (fun i : Fin n => X i ω)|})
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨δ, hδ, hev⟩ := hmod x hx (η / 3) hη3
  have h1 := ENNReal.tendsto_nhds_zero.1 hmem (η / 3) hη3
  have h2 := ENNReal.tendsto_nhds_zero.1 (hcons δ hδ) (η / 3) hη3
  filter_upwards [hev, h1, h2] with n hn1 hn2 hn3
  calc μ {ω | ∃ t, x < |empProc P (g n ω t) (fun i : Fin n => X i ω)|}
      ≤ μ ({ω | ∃ t, g n ω t ∉ D n} ∪
          {ω | ∃ t, ENNReal.ofReal δ ≤ eLpNorm (g n ω t) 2 P} ∪
          {ω | ∃ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal δ ∧
            x < |empProc P f (fun i : Fin n => X i ω)|}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨t, ht⟩ := hω
        by_cases hD : g n ω t ∈ D n
        · by_cases hc : ENNReal.ofReal δ ≤ eLpNorm (g n ω t) 2 P
          · exact Or.inl (Or.inr ⟨t, hc⟩)
          · exact Or.inr ⟨g n ω t, hD, not_le.1 hc, ht⟩
        · exact Or.inl (Or.inl ⟨t, hD⟩)
    _ ≤ η / 3 + η / 3 + η / 3 :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add hn2 hn3)) hn1)
    _ = η := ENNReal.add_thirds η

/-- **The core of Theorem 3.13.8** (p. 572), with a rate: if the modulus at `0` holds on balls of
radius `M rₙ` for every fixed `M` and `sup_t ‖gₙ(t)‖_{P,2} = O*_P(rₙ)`, then
`sup_t |𝔾ₙ gₙ(t)| → 0` in outer probability. -/
theorem tendsto_measure_exists_abs_empProc_gt_of_rate {T : Type*} {D : ℕ → Set (𝒳 → ℝ)}
    {r : ℕ → ℝ}
    (hmod : ∀ x : ℝ, 0 < x → ∀ M : ℝ, 0 < M → Tendsto (fun n => μ {ω | ∃ f ∈ D n,
      eLpNorm f 2 P < ENNReal.ofReal (M * r n) ∧
        x < |empProc P f (fun i : Fin n => X i ω)|}) atTop (𝓝 0))
    {g : ℕ → Ω → T → 𝒳 → ℝ}
    (hmem : Tendsto (fun n => μ {ω | ∃ t, g n ω t ∉ D n}) atTop (𝓝 0))
    (hrate : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ t, ENNReal.ofReal (M * r n) ≤ eLpNorm (g n ω t) 2 P} ≤ η)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ t, x < |empProc P (g n ω t) (fun i : Fin n => X i ω)|})
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨M, hM, hev⟩ := hrate (η / 3) hη3
  have h1 := ENNReal.tendsto_nhds_zero.1 hmem (η / 3) hη3
  have h2 := ENNReal.tendsto_nhds_zero.1 (hmod x hx M hM) (η / 3) hη3
  filter_upwards [hev, h1, h2] with n hn1 hn2 hn3
  calc μ {ω | ∃ t, x < |empProc P (g n ω t) (fun i : Fin n => X i ω)|}
      ≤ μ ({ω | ∃ t, g n ω t ∉ D n} ∪
          {ω | ∃ t, ENNReal.ofReal (M * r n) ≤ eLpNorm (g n ω t) 2 P} ∪
          {ω | ∃ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal (M * r n) ∧
            x < |empProc P f (fun i : Fin n => X i ω)|}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨t, ht⟩ := hω
        by_cases hD : g n ω t ∈ D n
        · by_cases hc : ENNReal.ofReal (M * r n) ≤ eLpNorm (g n ω t) 2 P
          · exact Or.inl (Or.inr ⟨t, hc⟩)
          · exact Or.inr ⟨g n ω t, hD, not_le.1 hc, ht⟩
        · exact Or.inl (Or.inl ⟨t, hD⟩)
    _ ≤ η / 3 + η / 3 + η / 3 :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add hn2 hn1)) hn3)
    _ = η := ENNReal.add_thirds η

/-! ### §3.13.1: uniform function classes -/

/-- The parametric differences `{f_{θ,η} − f_{θ,η₀} : θ, η ∈ Hₙ}` of Theorems 3.13.5 and 3.13.8
(the book's `𝓕ₙ` after the reduction `f_{θ,η₀} = 0` on p. 570). -/
def paramDiffSet {T H : Type*} (f : T → H → 𝒳 → ℝ) (Hn : Set H) (η₀ : H) : Set (𝒳 → ℝ) :=
  {h | ∃ θ, ∃ η ∈ Hn, h = f θ η - f θ η₀}

omit [MeasurableSpace 𝒳] in
/-- `{∃ θ, f_{θ,η̂ₙ} − f_{θ,η₀} ∉ paramDiffSet f Hₙ η₀} ⊆ {η̂ₙ ∉ Hₙ}`. -/
theorem tendsto_measure_exists_not_mem_paramDiffSet {T H : Type*} {f : T → H → 𝒳 → ℝ}
    {Hn : ℕ → Set H} {η₀ : H} {ηh : ℕ → Ω → H}
    (hH : Tendsto (fun n => μ {ω | ηh n ω ∉ Hn n}) atTop (𝓝 0)) :
    Tendsto (fun n => μ {ω | ∃ θ, f θ (ηh n ω) - f θ η₀ ∉ paramDiffSet f (Hn n) η₀}) atTop
      (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hH (fun _ => zero_le)
    fun n => measure_mono ?_
  rintro ω ⟨θ, hθ⟩ hmem
  exact hθ ⟨θ, ηh n ω, hmem, rfl⟩

/-- **Theorem 3.13.4** (p. 570): if `𝔾ₙ` is asymptotically `L₂(P)`-equicontinuous on a class `𝓕`
containing `{f_{θ,η} : θ ∈ Θ, η ∈ H₀}` and `{f_{θ,η₀} : θ ∈ Θ}` (`P`-Donsker in the book),
`P(η̂ₙ ∈ H₀) → 1`, and (3.13.3) holds, then (3.13.2) holds:
`sup_θ |𝔾ₙ(f_{θ,η̂ₙ} − f_{θ,η₀})| → 0` in outer probability.

The index sets `Θ` (a type `T`) and `H` are arbitrary; the book's proof is "along the lines of
the proof of Lemma 3.3.5", which is the argument of `tendsto_measure_exists_abs_empProc_gt`. -/
theorem tendsto_measure_sup_empProc_sub_of_aec {T H : Type*} {𝓕 : Set (𝒳 → ℝ)}
    (haec : AsympL2Equicont μ X P 𝓕) {f : T → H → 𝒳 → ℝ} {H₀ : Set H} {η₀ : H}
    (hf : ∀ θ, ∀ η ∈ H₀, f θ η ∈ 𝓕) (hf₀ : ∀ θ, f θ η₀ ∈ 𝓕) {ηh : ℕ → Ω → H}
    (hH₀ : Tendsto (fun n => μ {ω | ηh n ω ∉ H₀}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ∃ θ,
      ENNReal.ofReal ε ≤ eLpNorm (f θ (ηh n ω) - f θ η₀) 2 P}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ,
      x < |empProc P (f θ (ηh n ω) - f θ η₀) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  refine tendsto_measure_exists_abs_empProc_gt (g := fun n ω θ => f θ (ηh n ω) - f θ η₀)
    haec.nullModulus ?_ hcons hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hH₀ (fun _ => zero_le)
    fun n => measure_mono ?_
  rintro ω ⟨θ, hθ⟩ hmem
  exact hθ ⟨_, hf θ _ hmem, _, hf₀ θ, rfl⟩

/-- **Theorem 3.13.4 for classes with a finite `L₂(P)` bracketing integral** (the Donsker property
by Theorem 2.5.6, p. 194), for an i.i.d. sample with law `P = μ ∘ X₀⁻¹`. -/
theorem tendsto_measure_sup_empProc_sub_of_l2Bracketing [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {T H : Type*}
    {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hJ : l2BracketingIntegral (μ.map (X 0)) 1 𝓕 ≠ ⊤) {f : T → H → 𝒳 → ℝ} {H₀ : Set H}
    {η₀ : H} (hf : ∀ θ, ∀ η ∈ H₀, f θ η ∈ 𝓕) (hf₀ : ∀ θ, f θ η₀ ∈ 𝓕) {ηh : ℕ → Ω → H}
    (hH₀ : Tendsto (fun n => μ {ω | ηh n ω ∉ H₀}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ∃ θ,
      ENNReal.ofReal ε ≤ eLpNorm (f θ (ηh n ω) - f θ η₀) 2 (μ.map (X 0))}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ, x < |empProc (μ.map (X 0)) (f θ (ηh n ω) - f θ η₀)
      (fun i : Fin n => X i ω)|}) atTop (𝓝 0) :=
  tendsto_measure_sup_empProc_sub_of_aec (asympL2Equicont_of_l2Bracketing hX hind hid hFm hJ)
    hf hf₀ hH₀ hcons hx

/-- **Theorem 3.13.4 on the canonical space** for an `IsDonskerL2` class. -/
theorem tendsto_measure_sup_empProc_sub_of_isDonskerL2 [IsProbabilityMeasure P] {T H : Type*}
    {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓕) {f : T → H → 𝒳 → ℝ} {H₀ : Set H} {η₀ : H}
    (hf : ∀ θ, ∀ η ∈ H₀, f θ η ∈ 𝓕) (hf₀ : ∀ θ, f θ η₀ ∈ 𝓕) {ηh : ℕ → (ℕ → 𝒳) → H}
    (hH₀ : Tendsto (fun n => canonLaw P {ω | ηh n ω ∉ H₀}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => canonLaw P {ω | ∃ θ,
      ENNReal.ofReal ε ≤ eLpNorm (f θ (ηh n ω) - f θ η₀) 2 P}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => canonLaw P {ω | ∃ θ, x < |empProc P (f θ (ηh n ω) - f θ η₀)
      (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) :=
  tendsto_measure_sup_empProc_sub_of_aec (asympL2Equicont_of_isDonskerL2 hD) hf hf₀ hH₀ hcons hx

/-- **Theorem 3.13.5** (p. 570), reduced to its maximal-inequality step: if `P(η̂ₙ ∈ Hₙ) → 1`,
(3.13.3) holds, and `𝔾ₙ` has an `L₂(P)` modulus at `0` on the classes
`𝓕ₙ − f_{·,η₀} = {f_{θ,η} − f_{θ,η₀} : θ, η ∈ Hₙ}` (`hmod`), then (3.13.2) holds.

In the book, `hmod` is derived from Theorem 2.14.16 (bracketing) or Theorem 2.14.1 with a
Glivenko–Cantelli argument for `𝓕ₙ²` (uniform entropy), under `J(δₙ, 𝓕ₙ | Fₙ) → 0` for every
`δₙ → 0` and Lindeberg envelopes (pp. 570–571); that derivation is in
`EmpiricalProcess.Statistics.RandomEmpiricalMaximal` and
`EmpiricalProcess.Statistics.RandomEmpiricalUniform`. -/
theorem tendsto_measure_sup_empProc_sub_of_modulus {T H : Type*} {f : T → H → 𝒳 → ℝ}
    {Hn : ℕ → Set H} {η₀ : H}
    (hmod : AsympL2NullModulus μ X P (fun n => paramDiffSet f (Hn n) η₀)) {ηh : ℕ → Ω → H}
    (hH : Tendsto (fun n => μ {ω | ηh n ω ∉ Hn n}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ∃ θ,
      ENNReal.ofReal ε ≤ eLpNorm (f θ (ηh n ω) - f θ η₀) 2 P}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ,
      x < |empProc P (f θ (ηh n ω) - f θ η₀) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) :=
  tendsto_measure_exists_abs_empProc_gt (g := fun n ω θ => f θ (ηh n ω) - f θ η₀) hmod
    (tendsto_measure_exists_not_mem_paramDiffSet hH) hcons hx

/-- **Theorem 3.13.8** (p. 572), reduced to its maximal-inequality step: if `P(η̂ₙ ∈ Hₙ) → 1`,
`sup_θ ‖f_{θ,η̂ₙ} − f_{θ,η₀}‖_{P,2} = O*_P(rₙ)` (the rate form of (3.13.7)), and `𝔾ₙ` has an
`L₂(P)` modulus at `0` on balls of radius `M rₙ` of the classes
`{f_{θ,η} − f_{θ,η₀} : θ, η ∈ Hₙ}` for every fixed `M`, then (3.13.2) holds.

In the book the modulus comes from Theorem 2.14.17 (or 2.14.2) applied to `𝓕_{n,Mδₙ}` for
uniformly bounded classes with `J(δₙ) → 0` and `J(δₙ) ≲ √nδₙ²`; that step is in
`EmpiricalProcess.Statistics.RandomEmpiricalMaximal` and
`EmpiricalProcess.Statistics.RandomEmpiricalUniform`. -/
theorem tendsto_measure_sup_empProc_sub_of_rate {T H : Type*} {f : T → H → 𝒳 → ℝ}
    {Hn : ℕ → Set H} {η₀ : H} {r : ℕ → ℝ}
    (hmod : ∀ x : ℝ, 0 < x → ∀ M : ℝ, 0 < M → Tendsto (fun n => μ {ω |
      ∃ h ∈ paramDiffSet f (Hn n) η₀, eLpNorm h 2 P < ENNReal.ofReal (M * r n) ∧
        x < |empProc P h (fun i : Fin n => X i ω)|}) atTop (𝓝 0))
    {ηh : ℕ → Ω → H} (hH : Tendsto (fun n => μ {ω | ηh n ω ∉ Hn n}) atTop (𝓝 0))
    (hrate : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, μ {ω | ∃ θ,
      ENNReal.ofReal (M * r n) ≤ eLpNorm (f θ (ηh n ω) - f θ η₀) 2 P} ≤ η)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ,
      x < |empProc P (f θ (ηh n ω) - f θ η₀) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) :=
  tendsto_measure_exists_abs_empProc_gt_of_rate (g := fun n ω θ => f θ (ηh n ω) - f θ η₀)
    hmod (tendsto_measure_exists_not_mem_paramDiffSet hH) hrate hx

/-! ### Lemmas 3.13.12 and 3.13.13 -/

/-- **Lemma 3.13.13** (p. 574), reduced to its maximal-inequality step: if `𝔾ₙ` has an `L₂(P)`
modulus at `0` on the classes `𝓕ₙ` and `sup_{f ∈ 𝓕ₙ} Pf² → 0`, then
`sup_{f ∈ 𝓕ₙ} |𝔾ₙf| → 0` in outer probability. (The book obtains the modulus from Theorems
2.14.16 / 2.14.1 under Lindeberg envelopes; that step is in
`EmpiricalProcess.Statistics.RandomEmpiricalMaximal` and
`EmpiricalProcess.Statistics.RandomEmpiricalUniform`.) -/
theorem tendsto_measure_sup_empProc_of_modulus_le {D : ℕ → Set (𝒳 → ℝ)}
    (hmod : AsympL2NullModulus μ X P D)
    (hL2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ f ∈ D n, x < |empProc P f (fun i : Fin n => X i ω)|}) atTop
      (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨δ, hδ, hev⟩ := hmod x hx η hη
  filter_upwards [hev, hL2 δ hδ] with n hn hn'
  refine le_trans (measure_mono ?_) hn
  rintro ω ⟨f, hf, h⟩
  exact ⟨f, hf, hn' f hf, h⟩

/-- **Lemma 3.13.12** (p. 574): if `𝔾ₙ` is asymptotically `L₂(P)`-equicontinuous on a class
`𝓕 ∋ 0` containing every `𝓕ₙ` (the book: `∪ₙ𝓕ₙ` is `P`-Donsker) and
`sup_{f ∈ 𝓕ₙ} Pf² → 0`, then `sup_{f ∈ 𝓕ₙ} |𝔾ₙf| → 0` in outer probability. -/
theorem tendsto_measure_sup_empProc_of_subset {𝓕 : Set (𝒳 → ℝ)}
    (haec : AsympL2Equicont μ X P 𝓕) (h0 : (0 : 𝒳 → ℝ) ∈ 𝓕) {D : ℕ → Set (𝒳 → ℝ)}
    (hD : ∀ n, D n ⊆ 𝓕)
    (hL2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ f ∈ D n, x < |empProc P f (fun i : Fin n => X i ω)|}) atTop
      (𝓝 0) := by
  refine tendsto_measure_sup_empProc_of_modulus_le (fun x hx η hη => ?_) hL2 hx
  obtain ⟨δ, hδ, hev⟩ := haec.nullModulus_self h0 x hx η hη
  refine ⟨δ, hδ, hev.mono fun n hn => le_trans (measure_mono ?_) hn⟩
  rintro ω ⟨f, hf, h1, h2⟩
  exact ⟨f, hD n hf, h1, h2⟩

/-! ### §3.13.2: weakly converging estimators -/

/-- **Condition (iii) of Theorem 3.13.9 in the book's form implies the form used here**: if a
property `Q n δ` holds eventually along every sequence `δₙ → 0` of positive numbers, then for
some fixed `δ > 0` it holds eventually. (Apply it with
`Q n δ := ∀ θ, ∀ h₀ ∈ K, √nPF_{n,θ,h₀,δ} ≤ ε`.) -/
theorem exists_pos_eventually_of_forall_tendsto_zero {Q : ℕ → ℝ → Prop}
    (h : ∀ δs : ℕ → ℝ, (∀ n, 0 < δs n) → Tendsto δs atTop (𝓝 0) → ∀ᶠ n in atTop, Q n (δs n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, Q n δ := by
  classical
  by_contra hne
  push Not at hne
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, ¬ Q n (1 / ((k : ℝ) + 1)) := fun k => by
    exact hne (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨φ, hφ, hφQ⟩ := extraction_forall_of_frequently hfreq
  set δs : ℕ → ℝ := fun m =>
    if m ∈ range φ then 1 / (((Function.invFun φ m : ℕ) : ℝ) + 1) else 1 / ((m : ℝ) + 1) with hδs
  have hinv : ∀ k, Function.invFun φ (φ k) = k := Function.leftInverse_invFun hφ.injective
  have hδφ : ∀ k, δs (φ k) = 1 / ((k : ℝ) + 1) := by
    intro k
    simp only [hδs, mem_range_self, ↓reduceIte, hinv]
  have hpos : ∀ m, 0 < δs m := by
    intro m
    simp only [hδs]
    split_ifs <;> positivity
  have hle : ∀ N : ℕ, ∀ m, φ N ≤ m → δs m ≤ 1 / ((N : ℝ) + 1) := by
    intro N m hm
    simp only [hδs]
    split_ifs with hex
    · obtain ⟨j, rfl⟩ := hex
      have hk : N ≤ j := hφ.le_iff_le.1 hm
      rw [hinv]
      gcongr
    · have hk : N ≤ m := (hφ.id_le N).trans hm
      gcongr
  have hlim : Tendsto δs atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun m => ha.trans (hpos m), fun a ha => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt ha
    filter_upwards [eventually_ge_atTop (φ N)] with m hm
    exact (hle N m hm).trans_lt hN
  have hev := h δs hpos hlim
  obtain ⟨k, hk⟩ := (hφ.tendsto_atTop.eventually hev).exists
  rw [hδφ k] at hk
  exact hφQ k hk

/-- From weak convergence to a Borel law `L` giving mass at least `1 − ε` to a compact `K`:
`limsup P*(Yₙ ∉ K^δ) ≤ ε` for every `δ > 0` (the step (3.13.11) of the proof of Theorem 3.13.9,
p. 573, and of Lemma 1.3.8 (ii)). -/
theorem limsup_measure_not_mem_thickening_le [IsProbabilityMeasure μ] {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {Y : ℕ → Ω → E}
    {L : Measure E} [IsProbabilityMeasure L] (hw : WeakConv (fun _ : ℕ => μ) Y atTop L)
    {K : Set E} {ε : ℝ} (hLK : ENNReal.ofReal (1 - ε) ≤ L K) {δ : ℝ} (hδ : 0 < δ) :
    limsup (fun n => μ {ω | Y n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε := by
  refine (hw.limsup_measure_le_of_isClosed (F := (thickening δ K)ᶜ)
    isOpen_thickening.isClosed_compl).trans ?_
  rw [prob_compl_eq_one_sub isOpen_thickening.measurableSet, tsub_le_iff_right]
  calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (ε + (1 - ε)) := by simp
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (1 - ε) := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal ε + L (thickening δ K) := by
      gcongr
      exact hLK.trans (measure_mono (self_subset_thickening hδ K))

/-- **Theorem 3.13.9 with Addendum 3.13.10** (pp. 572–573), for local parameters in an arbitrary
pseudometric space `H`. The random local parameter `ĥₙ` (the book's `√n(η̂ₙ − η₀)`) is
asymptotically concentrated on the compact sets of a family `𝒦`: for every `ε > 0` some
`K ∈ 𝒦` has `limsup P*(ĥₙ ∉ K^δ) ≤ ε` for all `δ > 0` (this holds with `𝒦` the compacts of the
book's `H₀` when `ĥₙ ⇝` a tight limit concentrating on `H₀`, and with `𝒦 = {K_m}` in the
addendum). The functions are `fₙ(θ, h)` (the book's `f_{θ,η₀+n^{-1/2}h}`) and `f₀(θ)` (the
book's `f_{θ,η₀}`), and `F n θ h₀ δ` envelopes `|fₙ(θ,h) − fₙ(θ,h₀)|` over `d(h,h₀) < δ`
(needed only for `h₀ ∈ ∪𝒦`, as only a finite net in some `K ∈ 𝒦` is used). Then
`sup_θ |𝔾ₙ(fₙ(θ, ĥₙ) − f₀(θ))| → 0` in outer probability under
(i) `sup_θ |𝔾ₙ(fₙ(θ,h₀) − f₀(θ))| → 0` for every `h₀ ∈ ∪𝒦`;
(ii) `sup_θ |𝔾ₙF_{n,θ,h₀,δ}| → 0` for every `δ > 0` and `h₀ ∈ ∪𝒦`;
(iii) for every `K ∈ 𝒦` and `ε > 0` there is `δ > 0` with
`sup_θ sup_{h₀ ∈ K} √nPF_{n,θ,h₀,δ} ≤ ε` eventually.
The book's (iii) ("`→ 0` for every `δₙ → 0`") implies this form
(`exists_pos_eventually_of_forall_tendsto_zero`), so the theorem is more general; the proof
needs no diagonal sequence `δₙ`. The library's (iii) is strictly weaker only because the
envelopes `F n θ h₀ δ` need not be monotone in `δ` (for monotone envelopes the two forms agree). -/
theorem tendsto_measure_sup_empProc_of_tight {T H : Type*} [PseudoMetricSpace H]
    {f : ℕ → T → H → 𝒳 → ℝ} {f₀ : T → 𝒳 → ℝ}
    (hfi : ∀ n θ h, Integrable (f n θ h) P) (hf₀i : ∀ θ, Integrable (f₀ θ) P)
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K) {hh : ℕ → Ω → H}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    {F : ℕ → T → H → ℝ → 𝒳 → ℝ}
    (hF : ∀ n θ, ∀ h₀ ∈ ⋃₀ 𝒦, ∀ δ h, dist h h₀ < δ → ∀ z,
      |f n θ h z - f n θ h₀ z| ≤ F n θ h₀ δ z)
    (hFi : ∀ n θ, ∀ h₀ ∈ ⋃₀ 𝒦, ∀ δ, Integrable (F n θ h₀ δ) P)
    (hi : ∀ h₀ ∈ ⋃₀ 𝒦, ∀ x : ℝ, 0 < x → Tendsto (fun n => μ {ω | ∃ θ,
      x < |empProc P (f n θ h₀ - f₀ θ) (fun i : Fin n => X i ω)|}) atTop (𝓝 0))
    (hii : ∀ h₀ ∈ ⋃₀ 𝒦, ∀ δ : ℝ, 0 < δ → ∀ x : ℝ, 0 < x → Tendsto (fun n => μ {ω | ∃ θ,
      x < |empProc P (F n θ h₀ δ) (fun i : Fin n => X i ω)|}) atTop (𝓝 0))
    (hiii : ∀ K ∈ 𝒦, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ θ, ∀ h₀ ∈ K,
      Real.sqrt n * ∫ z, F n θ h₀ δ z ∂P ≤ ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ,
      x < |empProc P (f n θ (hh n ω) - f₀ θ) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη2
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  obtain ⟨K, hK𝒦, hKt⟩ := htight r hr
  obtain ⟨δ, hδ, hev⟩ := hiii K hK𝒦 (x / 6) (by positivity)
  obtain ⟨t, htK, htfin, hcover⟩ := finite_cover_balls_of_compact (h𝒦 K hK𝒦) (half_pos hδ)
  have ha : ∀ᶠ n in atTop, μ {ω | hh n ω ∉ thickening (δ / 2) K} < η / 2 :=
    eventually_lt_of_limsup_lt ((hKt (δ / 2) (half_pos hδ)).trans_lt hrη)
  set A : ℕ → H → ℝ≥0∞ := fun n h₀ =>
    μ {ω | ∃ θ, x / 3 < |empProc P (F n θ h₀ δ) (fun i : Fin n => X i ω)|} +
      μ {ω | ∃ θ, x / 3 < |empProc P (f n θ h₀ - f₀ θ) (fun i : Fin n => X i ω)|} with hA
  have hAt : Tendsto (fun n => ∑ h₀ ∈ htfin.toFinset, A n h₀) atTop (𝓝 0) := by
    have := tendsto_finsetSum htfin.toFinset fun h₀ hh₀ =>
      (hii h₀ ⟨K, hK𝒦, htK (htfin.mem_toFinset.1 hh₀)⟩ δ hδ (x / 3) (by positivity)).add
        (hi h₀ ⟨K, hK𝒦, htK (htfin.mem_toFinset.1 hh₀)⟩ (x / 3) (by positivity))
    simpa using this
  have hd := ENNReal.tendsto_nhds_zero.1 hAt (η / 2) hη2
  filter_upwards [ha, hd, hev] with n hna hnd hne
  calc μ {ω | ∃ θ, x < |empProc P (f n θ (hh n ω) - f₀ θ) (fun i : Fin n => X i ω)|}
      ≤ μ ({ω | hh n ω ∉ thickening (δ / 2) K} ∪ ⋃ h₀ ∈ htfin.toFinset,
          ({ω | ∃ θ, x / 3 < |empProc P (F n θ h₀ δ) (fun i : Fin n => X i ω)|} ∪
            {ω | ∃ θ, x / 3 < |empProc P (f n θ h₀ - f₀ θ) (fun i : Fin n => X i ω)|})) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨θ, hθ⟩ := hω
        by_cases hin : hh n ω ∈ thickening (δ / 2) K
        swap
        · exact Or.inl hin
        right
        obtain ⟨k, hkK, hdk⟩ := mem_thickening_iff.1 hin
        obtain ⟨h₀, hh₀t, hk⟩ := mem_iUnion₂.1 (hcover hkK)
        have hdist : dist (hh n ω) h₀ < δ := by
          have := dist_triangle (hh n ω) k h₀
          have := mem_ball.1 hk
          linarith
        refine mem_iUnion₂.2 ⟨h₀, htfin.mem_toFinset.2 hh₀t, ?_⟩
        set y : Fin n → 𝒳 := fun i => X i ω
        have hsplit : empProc P (f n θ (hh n ω) - f₀ θ) y =
            empProc P (f n θ (hh n ω) - f n θ h₀) y + empProc P (f n θ h₀ - f₀ θ) y := by
          rw [empProc_sub (hfi _ _ _) (hf₀i _), empProc_sub (hfi _ _ _) (hfi _ _ _),
            empProc_sub (hfi _ _ _) (hf₀i _)]
          ring
        have hh₀𝒦 : h₀ ∈ ⋃₀ 𝒦 := ⟨K, hK𝒦, htK hh₀t⟩
        have henv := abs_empProc_le_of_abs_le P ((hfi n θ (hh n ω)).sub (hfi n θ h₀))
          (hFi n θ h₀ hh₀𝒦 δ) (fun z => hF n θ h₀ hh₀𝒦 δ _ hdist z) y
        have hmean := hne θ h₀ (htK hh₀t)
        rw [hsplit] at hθ
        have htri := abs_add_le (empProc P (f n θ (hh n ω) - f n θ h₀) y)
          (empProc P (f n θ h₀ - f₀ θ) y)
        by_cases hc : x / 3 < |empProc P (F n θ h₀ δ) y|
        · exact Or.inl ⟨θ, hc⟩
        · refine Or.inr ⟨θ, ?_⟩
          push Not at hc
          nlinarith
    _ ≤ μ {ω | hh n ω ∉ thickening (δ / 2) K} + ∑ h₀ ∈ htfin.toFinset, A n h₀ :=
        (measure_union_le _ _).trans (add_le_add le_rfl ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ => measure_union_le _ _)))
    _ ≤ η / 2 + η / 2 := add_le_add hna.le hnd
    _ = η := ENNReal.add_halves η

/-- **Theorem 3.13.9** (p. 572) in the book's Banach-space form: `η̂ₙ` takes values in a normed
space `E`, `√n(η̂ₙ − η₀) ⇝ L` with `L(K) ≥ 1 − ε` for some `K ∈ 𝒦` (compact sets; the book's
compacts in `H₀`, or the `K_m` of Addendum 3.13.10), the envelopes `F n θ h₀ δ` dominate
`|f_{θ,η₀+n^{-1/2}h} − f_{θ,η₀+n^{-1/2}h₀}|` over `‖h − h₀‖ < δ`, and (i)–(iii) hold. Then
(3.13.2): `sup_θ |𝔾ₙ(f_{θ,η̂ₙ} − f_{θ,η₀})| → 0` in outer probability. Tightness of `L` beyond
the stated mass condition, and measurability of `√n(η̂ₙ − η₀)`, are not needed. -/
theorem tendsto_measure_sup_empProc_of_weakConv [IsProbabilityMeasure μ] {T E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : T → E → 𝒳 → ℝ} (hfi : ∀ θ η, Integrable (f θ η) P) {η₀ : E} {ηh : ℕ → Ω → E}
    {L : Measure E} [IsProbabilityMeasure L]
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => Real.sqrt n • (ηh n ω - η₀)) atTop L)
    {𝒦 : Set (Set E)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K)
    (hL : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ENNReal.ofReal (1 - ε) ≤ L K)
    {F : ℕ → T → E → ℝ → 𝒳 → ℝ}
    (hF : ∀ (n : ℕ) θ, ∀ h₀ ∈ ⋃₀ 𝒦, ∀ δ h, ‖h - h₀‖ < δ → ∀ z,
      |f θ (η₀ + (Real.sqrt n)⁻¹ • h) z -
      f θ (η₀ + (Real.sqrt n)⁻¹ • h₀) z| ≤ F n θ h₀ δ z)
    (hFi : ∀ n θ, ∀ h₀ ∈ ⋃₀ 𝒦, ∀ δ, Integrable (F n θ h₀ δ) P)
    (hi : ∀ h₀ ∈ ⋃₀ 𝒦, ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ θ,
      x < |empProc P (f θ (η₀ + (Real.sqrt n)⁻¹ • h₀) - f θ η₀)
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0))
    (hii : ∀ h₀ ∈ ⋃₀ 𝒦, ∀ δ : ℝ, 0 < δ → ∀ x : ℝ, 0 < x → Tendsto (fun n => μ {ω | ∃ θ,
      x < |empProc P (F n θ h₀ δ) (fun i : Fin n => X i ω)|}) atTop (𝓝 0))
    (hiii : ∀ K ∈ 𝒦, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ θ, ∀ h₀ ∈ K,
      Real.sqrt n * ∫ z, F n θ h₀ δ z ∂P ≤ ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ,
      x < |empProc P (f θ (ηh n ω) - f θ η₀) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n : ℕ => μ {ω | Real.sqrt n • (ηh n ω - η₀) ∉ thickening δ K}) atTop ≤
        ENNReal.ofReal ε := fun ε hε => by
    obtain ⟨K, hK, hLK⟩ := hL ε hε
    exact ⟨K, hK, fun δ hδ => limsup_measure_not_mem_thickening_le hw hLK hδ⟩
  have hmain := tendsto_measure_sup_empProc_of_tight
    (f := fun n θ h => f θ (η₀ + (Real.sqrt n)⁻¹ • h)) (f₀ := fun θ => f θ η₀)
    (fun n θ h => hfi θ _) (fun θ => hfi θ η₀) h𝒦 htight (F := F)
    (fun n θ h₀ hh₀ δ h hd z => hF n θ h₀ hh₀ δ h (by rwa [← dist_eq_norm]) z) hFi hi hii hiii
    hx
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : Real.sqrt n ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact (Real.sqrt_pos.2 this).ne'
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [smul_smul, inv_mul_cancel₀ hs, one_smul, add_sub_cancel]

/-! ### §3.13.3.1: Lipschitz functions (the envelope part of Lemma 3.13.15) -/

/-- `𝔾ₙ` vanishes on constants (for a probability measure `P`). -/
theorem empProc_const_eq_zero [IsProbabilityMeasure P] (c : ℝ) {n : ℕ} (y : Fin n → 𝒳) :
    empProc P (fun _ => c) y = 0 := by
  simp [empProc]

/-- **Theorem 3.13.9 for uniformly Lipschitz local families** (the envelope step of the proof of
Lemma 3.13.15, p. 576): if `|fₙ(θ,h) − fₙ(θ,h₀)| ≤ L d(h,h₀)/√n` pointwise, the envelopes can be
taken the constants `Lδ/√n`, so (ii) holds because `𝔾ₙ` vanishes on constants and (iii) because
`√n · Lδ/√n = Lδ`. Only condition (i) remains. The book's display (p. 576) takes `L = 1`. -/
theorem tendsto_measure_sup_empProc_of_tight_lipschitz [IsProbabilityMeasure P] {T H : Type*}
    [PseudoMetricSpace H] {f : ℕ → T → H → 𝒳 → ℝ} {f₀ : T → 𝒳 → ℝ}
    (hfi : ∀ n θ h, Integrable (f n θ h) P) (hf₀i : ∀ θ, Integrable (f₀ θ) P)
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K) {hh : ℕ → Ω → H}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ n θ h h₀ z, |f n θ h z - f n θ h₀ z| ≤ L * dist h h₀ / Real.sqrt n)
    (hi : ∀ h₀ ∈ ⋃₀ 𝒦, ∀ x : ℝ, 0 < x → Tendsto (fun n => μ {ω | ∃ θ,
      x < |empProc P (f n θ h₀ - f₀ θ) (fun i : Fin n => X i ω)|}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ,
      x < |empProc P (f n θ (hh n ω) - f₀ θ) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  refine tendsto_measure_sup_empProc_of_tight hfi hf₀i h𝒦 htight
    (F := fun n _ _ δ _ => L * δ / Real.sqrt n) (fun n θ h₀ _ δ h hd z => ?_)
    (fun _ _ _ _ _ => integrable_const _) hi (fun h₀ _ δ _ y hy => ?_) (fun K _ ε hε => ?_) hx
  · exact (hlip n θ h h₀ z).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd.le hL) (Real.sqrt_nonneg _))
  · refine tendsto_const_nhds.congr fun n => ?_
    symm
    convert measure_empty (μ := μ)
    change _ ↔ False
    simp [empProc_const_eq_zero, not_lt.2 hy.le]
  · refine ⟨ε / (L + 1), by positivity, Eventually.of_forall fun n θ h₀ _ => ?_⟩
    rw [integral_const, probReal_univ, one_smul]
    have hLε : L * (ε / (L + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    rcases eq_or_ne (Real.sqrt n) 0 with hs | hs
    · rw [hs, zero_mul]; exact hε.le
    · rw [mul_div_cancel₀ _ hs]; exact hLε

/-- **Lemma 3.13.15, envelope part, for compositions** `f_{θ,η} = θ ∘ η` (§3.13.3, pp. 574–576):
`θ : V → ℝ` uniformly `L`-Lipschitz on a normed space `V` (the book: `V = ℝ^d`), `η₀ : 𝒳 → V`,
and local parameters `h ∈ H` acting through `ev h : 𝒳 → V` with
`‖ev h z − ev h' z‖ ≤ d(h, h')` (for `H = ℓ^∞(𝒳, ℝ^d)`, `ev` is evaluation). If `ĥₙ` (the
book's `√n(η̂ₙ − η₀)`) is asymptotically concentrated on `𝒦` and condition (i) of Theorem
3.13.9 holds, then `sup_θ |𝔾ₙ(θ(η₀ + n^{-1/2}ev ĥₙ) − θ(η₀))| → 0` in outer probability.
Condition (i) is verified in the book via Lemma 3.13.14 (uniform entropy of `Θ_K`); that step
is carried out in `tendsto_measure_sup_empProc_comp_of_lipschitz`. -/
theorem tendsto_measure_sup_empProc_comp [IsProbabilityMeasure P] {T H V : Type*}
    [PseudoMetricSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : T → V → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hθ : ∀ t u v, |θ t u - θ t v| ≤ L * ‖u - v‖) {η₀ : 𝒳 → V}
    {ev : H → 𝒳 → V} (hev : ∀ h h' z, ‖ev h z - ev h' z‖ ≤ dist h h')
    (hfi : ∀ (n : ℕ) t h, Integrable (fun z => θ t (η₀ z + (Real.sqrt n)⁻¹ • ev h z)) P)
    (hf₀i : ∀ t, Integrable (fun z => θ t (η₀ z)) P)
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K) {hh : ℕ → Ω → H}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    (hi : ∀ h₀ ∈ ⋃₀ 𝒦, ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ t,
      x < |empProc P ((fun z => θ t (η₀ z + (Real.sqrt n)⁻¹ • ev h₀ z)) -
        fun z => θ t (η₀ z)) (fun i : Fin n => X i ω)|}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ t,
      x < |empProc P ((fun z => θ t (η₀ z + (Real.sqrt n)⁻¹ • ev (hh n ω) z)) -
        fun z => θ t (η₀ z)) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  refine tendsto_measure_sup_empProc_of_tight_lipschitz
    (f := fun n t h z => θ t (η₀ z + (Real.sqrt n)⁻¹ • ev h z)) (f₀ := fun t z => θ t (η₀ z))
    hfi hf₀i h𝒦 htight hL (fun n t h h₀ z => ?_) hi hx
  refine (hθ t _ _).trans ?_
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), div_eq_mul_inv]
  calc L * ((Real.sqrt n)⁻¹ * ‖ev h z - ev h₀ z‖)
      = L * ‖ev h z - ev h₀ z‖ * (Real.sqrt n)⁻¹ := by ring
    _ ≤ L * dist h h₀ * (Real.sqrt n)⁻¹ := by
        gcongr
        exact hev h h₀ z

/-! ### Lemma 3.13.16 fails uniformly in `θ` -/

/-- The functions `θ_k(u) = sin(ku)/k` (`k ≠ 0`) are differentiable with derivative
`cos(ku)`, bounded by `1`: they satisfy the hypotheses of Lemma 3.13.16 with `d = 1`. -/
theorem hasDerivAt_sin_mul_div {k : ℝ} (hk : k ≠ 0) (u : ℝ) :
    HasDerivAt (fun v => Real.sin (k * v) / k) (Real.cos (k * u)) u ∧
      |Real.cos (k * u)| ≤ 1 := by
  refine ⟨?_, Real.abs_cos_le_one _⟩
  have h := ((hasDerivAt_id u).const_mul k).sin.div_const k
  convert h using 1
  · simp only [id]
  · simp only [id, mul_one]
    field_simp

/-- **Lemma 3.13.16 is false uniformly in `θ`** (counterexample, the library's own): for any
probability measure `P`, `η₀ = 0`, `h = 1`, and `Θ = {θ_k : k > 0}` with `θ_k(u) = sin(ku)/k`,
at every `t > 0` the choice `k = π/t` gives
`(Pθ_k(η₀ + th) − Pθ_k(η₀))/t − P(θ̇_k(η₀)h) = −1`. -/
theorem exists_diffQuot_sin_sub_eq [IsProbabilityMeasure P] {t : ℝ} (ht : 0 < t) :
    ∃ k : ℝ, 0 < k ∧
      (∫ _z, Real.sin (k * (0 + t * 1)) / k ∂P - ∫ _z, Real.sin (k * 0) / k ∂P) / t -
        ∫ _z, Real.cos (k * 0) * 1 ∂P = -1 := by
  refine ⟨Real.pi / t, by positivity, ?_⟩
  simp only [integral_const, probReal_univ, one_smul, zero_add, mul_one, mul_zero,
    Real.sin_zero, zero_div, sub_zero, Real.cos_zero]
  rw [div_mul_cancel₀ _ ht.ne', Real.sin_pi, zero_div, zero_div, zero_sub]

/-- **Lemma 3.13.16 fails** in `ℓ^∞(Θ)`: for the class of `exists_diffQuot_sin_sub_eq`, the
difference quotients in the fixed direction `h = 1` do not converge to the candidate derivative
uniformly in `θ ∈ Θ`, so `η ↦ (Pθ∘η)_θ` is not Hadamard (not even Gâteaux) differentiable at
`η₀ = 0` into `ℓ^∞(Θ)` with the derivative `h ↦ (P θ̇(η₀)h)_θ` of the lemma (which is the only
possible one, being the pointwise derivative for each `θ`). -/
theorem not_uniform_diffQuot_sin [IsProbabilityMeasure P] :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 < t → t < τ → ∀ k : ℝ, 0 < k →
      |(∫ _z, Real.sin (k * (0 + t * 1)) / k ∂P - ∫ _z, Real.sin (k * 0) / k ∂P) / t -
        ∫ _z, Real.cos (k * 0) * 1 ∂P| < ε := by
  intro h
  obtain ⟨τ, hτ, hτ'⟩ := h 1 one_pos
  obtain ⟨k, hk, hkeq⟩ := exists_diffQuot_sin_sub_eq (P := P) (half_pos hτ)
  have := hτ' (τ / 2) (half_pos hτ) (half_lt_self hτ) k hk
  rw [hkeq] at this
  norm_num at this

/-! ### Lemma 3.13.16, repaired -/

/-- **The pointwise remainder bound** behind the repaired Lemma 3.13.16: if `θ : V → ℝ` has
derivative `Dθ` with `‖Dθ‖ ≤ 1` and `‖Dθ u − Dθ v‖ ≤ ε` whenever `‖u − v‖ < ρ`, then for `t > 0`
`|θ(a + tb) − θ(a) − t·Dθ(a)c| ≤ t‖b − c‖ + tε‖c‖ + 2t‖c‖·1{ρ ≤ t‖c‖}`. -/
theorem abs_sub_sub_le_of_equicont {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ} (hd : ∀ u, HasFDerivAt θ (Dθ u) u)
    (hb : ∀ u, ‖Dθ u‖ ≤ 1) {ε ρ : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ u v, ‖u - v‖ < ρ → ‖Dθ u - Dθ v‖ ≤ ε) {t : ℝ} (ht : 0 < t) (a b c : V) :
    |θ (a + t • b) - θ a - t * Dθ a c| ≤
      t * ‖b - c‖ + t * ε * ‖c‖ + 2 * t * (if ρ ≤ t * ‖c‖ then ‖c‖ else 0) := by
  have hfd : ∀ x ∈ (univ : Set V), HasFDerivWithinAt θ (Dθ x) univ x :=
    fun x _ => (hd x).hasFDerivWithinAt
  have h1 : |θ (a + t • b) - θ (a + t • c)| ≤ t * ‖b - c‖ := by
    have := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd (fun x _ => hb x)
      (mem_univ (a + t • c)) (mem_univ (a + t • b))
    rwa [Real.norm_eq_abs, one_mul, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht] at this
  have hnc : ‖a + t • c - a‖ = t * ‖c‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hlin : t * Dθ a c = Dθ a (a + t • c - a) := by
    rw [add_sub_cancel_left, map_smul, smul_eq_mul]
  have h2 : |θ (a + t • c) - θ a - t * Dθ a c| ≤
      t * ε * ‖c‖ + 2 * t * (if ρ ≤ t * ‖c‖ then ‖c‖ else 0) := by
    rw [hlin, ← Real.norm_eq_abs]
    split_ifs with hρ
    · have := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le' hfd
        (fun x _ => (norm_sub_le (Dθ x) (Dθ a)).trans
          (by linarith [hb x, hb a] : ‖Dθ x‖ + ‖Dθ a‖ ≤ 2))
        (mem_univ a) (mem_univ (a + t • c))
      rw [hnc] at this
      nlinarith [mul_nonneg (mul_nonneg ht.le hε) (norm_nonneg c)]
    · push Not at hρ
      have hfdb : ∀ x ∈ ball a ρ, HasFDerivWithinAt θ (Dθ x) (ball a ρ) x :=
        fun x _ => (hd x).hasFDerivWithinAt
      have hρpos : 0 < ρ := lt_of_le_of_lt (by positivity) hρ
      have hmem : a + t • c ∈ ball a ρ := by
        rw [mem_ball, dist_eq_norm, hnc]; exact hρ
      have := (convex_ball a ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le' hfdb
        (fun x hx => hc x a (by rwa [mem_ball, dist_eq_norm] at hx)) (mem_ball_self hρpos) hmem
      rw [hnc] at this
      nlinarith [norm_nonneg c]
  have hsplit : θ (a + t • b) - θ a - t * Dθ a c =
      (θ (a + t • b) - θ (a + t • c)) + (θ (a + t • c) - θ a - t * Dθ a c) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Lemma 3.13.16, repaired** (the library's own correction). Let `θ_i : V → ℝ` (`i ∈ Θ`,
an arbitrary index type) have derivatives `Dθ_i` with `‖Dθ_i‖ ≤ 1` (the book's hypotheses, on
any normed space `V` instead of `ℝ^d`), and assume in addition that `{Dθ_i}` is **uniformly
equicontinuous** with a common modulus. If `η₀` is `P`-measurable, `h ∈ L₁(P; V)`, `tₙ → 0`
(`tₙ > 0`) and `hₙ → h` in `L₁(P)`, then uniformly in `i`
`P(θ_i(η₀ + tₙhₙ) − θ_i(η₀))/tₙ → P(Dθ_i(η₀)h)`.
This is Hadamard differentiability of `η ↦ (Pθ_i∘η)_i` at `η₀` into `ℓ^∞(Θ)` tangentially to
`L₁(P)`, with the book's derivative `h ↦ (P θ̇_i(η₀)h)_i`, in sequential form; increments
`θ_i(η₀ + tₙhₙ) − θ_i(η₀)` are integrated, so `Pθ_i∘η₀` itself need not exist. The class of
`sin_class_counterexample` violates only the equicontinuity. -/
theorem tendsto_diffQuot_of_equicont {T V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {θ : T → V → ℝ} {Dθ : T → V → V →L[ℝ] ℝ} (hd : ∀ i u, HasFDerivAt (θ i) (Dθ i u) u)
    (hb : ∀ i u, ‖Dθ i u‖ ≤ 1)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ i u v, ‖u - v‖ < ρ → ‖Dθ i u - Dθ i v‖ ≤ ε)
    {η₀ h : 𝒳 → V} (hη₀ : AEStronglyMeasurable η₀ P) (hh : Integrable h P)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    {hs : ℕ → 𝒳 → V} (hhs : ∀ n, Integrable (hs n) P)
    (hL1 : Tendsto (fun n => ∫ x, ‖hs n x - h x‖ ∂P) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, |(∫ x, (θ i (η₀ x + t n • hs n x) - θ i (η₀ x)) ∂P) / t n -
      ∫ x, Dθ i (η₀ x) (h x) ∂P| ≤ ε := by
  have hθc : ∀ i, Continuous (θ i) := fun i =>
    continuous_iff_continuousAt.2 fun u => (hd i u).continuousAt
  have hDc : ∀ i, Continuous (Dθ i) := by
    intro i
    rw [Metric.continuous_iff]
    intro b e he
    obtain ⟨ρ, hρ, hρc⟩ := hc (e / 2) (half_pos he)
    exact ⟨ρ, hρ, fun a ha => by
      rw [dist_eq_norm] at ha ⊢
      exact (hρc i a b ha).trans_lt (half_lt_self he)⟩
  have hlip : ∀ i u v, |θ i u - θ i v| ≤ ‖u - v‖ := by
    intro i u v
    have := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hd i x).hasFDerivWithinAt) (fun x _ => hb i x) (mem_univ v) (mem_univ u)
    rwa [Real.norm_eq_abs, one_mul] at this
  set C := ∫ x, ‖h x‖ ∂P with hCdef
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  set ε₁ := ε / (3 * (C + 1)) with hε₁
  have hε₁pos : 0 < ε₁ := by positivity
  obtain ⟨ρ, hρ, hρc⟩ := hc ε₁ hε₁pos
  set g : ℕ → 𝒳 → ℝ := fun n x => if ρ ≤ t n * ‖h x‖ then ‖h x‖ else 0 with hgdef
  have hgm : ∀ n, AEStronglyMeasurable (g n) P := by
    intro n
    have hG : Measurable fun r : ℝ => if ρ ≤ t n * r then r else 0 :=
      Measurable.ite (measurableSet_le measurable_const (measurable_const.mul measurable_id))
        measurable_id measurable_const
    exact (hG.comp_aemeasurable hh.norm.aemeasurable).aestronglyMeasurable
  have hgb : ∀ n x, ‖g n x‖ ≤ ‖h x‖ := by
    intro n x
    simp only [hgdef]
    split_ifs <;> simp
  have hgi : ∀ n, Integrable (g n) P := fun n =>
    hh.norm.mono' (hgm n) (Eventually.of_forall (hgb n))
  have hpt : ∀ᵐ x ∂P, Tendsto (fun n => g n x) atTop (𝓝 0) := by
    refine Eventually.of_forall fun x => ?_
    have hlim : Tendsto (fun n => t n * ‖h x‖) atTop (𝓝 0) := by
      simpa using ht0.mul_const ‖h x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually (gt_mem_nhds hρ)] with n hn
    simp [hgdef, not_le.2 hn]
  have hg0 : Tendsto (fun n => ∫ x, g n x ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (fun x => ‖h x‖)
      (Eventually.of_forall hgm) (Eventually.of_forall fun n => Eventually.of_forall (hgb n))
      hh.norm hpt
    simpa using this
  have hev1 := (tendsto_order.1 hL1).2 (ε / 3) (by positivity)
  have hev2 := (tendsto_order.1 hg0).2 (ε / 6) (by positivity)
  filter_upwards [hev1, hev2] with n hn1 hn2 i
  have htn := ht n
  set q : 𝒳 → ℝ := fun x => θ i (η₀ x + t n • hs n x) - θ i (η₀ x) with hq
  set L : 𝒳 → ℝ := fun x => Dθ i (η₀ x) (h x) with hLdef
  have hqm : AEStronglyMeasurable q P :=
    ((hθc i).comp_aestronglyMeasurable
      (hη₀.add ((hhs n).aestronglyMeasurable.const_smul (t n)))).sub
      ((hθc i).comp_aestronglyMeasurable hη₀)
  have hqi : Integrable q P := ((hhs n).norm.const_mul (t n)).mono' hqm
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      refine (hlip i _ _).trans (le_of_eq ?_)
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htn])
  have hLm : AEStronglyMeasurable L P :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (((hDc i).comp_aestronglyMeasurable hη₀).prodMk hh.aestronglyMeasurable)
  have hLi : Integrable L P := hh.norm.mono' hLm (Eventually.of_forall fun x =>
    ((Dθ i (η₀ x)).le_opNorm (h x)).trans (mul_le_of_le_one_left (norm_nonneg _) (hb i _)))
  have i1 : Integrable (fun x => t n * ‖hs n x - h x‖) P := ((hhs n).sub hh).norm.const_mul _
  have i2 : Integrable (fun x => t n * ε₁ * ‖h x‖) P := hh.norm.const_mul _
  have i3 : Integrable (fun x => 2 * t n * g n x) P := (hgi n).const_mul _
  have hbound : |∫ x, (q x - t n * L x) ∂P| ≤
      ∫ x, (t n * ‖hs n x - h x‖ + t n * ε₁ * ‖h x‖ + 2 * t n * g n x) ∂P := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((i1.add i2).add i3) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_sub_sub_le_of_equicont (hd i) (hb i) hε₁pos.le (hρc i) htn (η₀ x) (hs n x) (h x)
  have hsplit : ∫ x, (q x - t n * L x) ∂P = ∫ x, q x ∂P - t n * ∫ x, L x ∂P := by
    rw [integral_sub hqi (hLi.const_mul _), integral_const_mul]
  have hBeq : ∫ x, (t n * ‖hs n x - h x‖ + t n * ε₁ * ‖h x‖ + 2 * t n * g n x) ∂P =
      t n * (∫ x, ‖hs n x - h x‖ ∂P + ε₁ * C + 2 * ∫ x, g n x ∂P) := by
    have e1 : ∫ x, (t n * ‖hs n x - h x‖ + t n * ε₁ * ‖h x‖ + 2 * t n * g n x) ∂P =
        ∫ x, (t n * ‖hs n x - h x‖ + t n * ε₁ * ‖h x‖) ∂P + ∫ x, 2 * t n * g n x ∂P :=
      integral_add (i1.add i2) i3
    have e2 : ∫ x, (t n * ‖hs n x - h x‖ + t n * ε₁ * ‖h x‖) ∂P =
        ∫ x, t n * ‖hs n x - h x‖ ∂P + ∫ x, t n * ε₁ * ‖h x‖ ∂P := integral_add i1 i2
    rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, ← hCdef]
    ring
  have hdiv : (∫ x, q x ∂P) / t n - ∫ x, L x ∂P = (∫ x, (q x - t n * L x) ∂P) / t n := by
    rw [hsplit, sub_div, mul_div_cancel_left₀ _ htn.ne']
  have hC1 : ε₁ * C ≤ ε / 3 := by
    have hne : (3 * (C + 1)) ≠ 0 := by positivity
    have heq : ε₁ * (C + 1) = ε / 3 := by
      rw [hε₁, div_mul_eq_mul_div, div_eq_div_iff hne (by norm_num)]
      ring
    nlinarith
  rw [hdiv, abs_div, abs_of_pos htn, div_le_iff₀ htn]
  calc |∫ x, (q x - t n * L x) ∂P|
      ≤ t n * (∫ x, ‖hs n x - h x‖ ∂P + ε₁ * C + 2 * ∫ x, g n x ∂P) := hbound.trans hBeq.le
    _ ≤ t n * (ε / 3 + ε / 3 + 2 * (ε / 6)) :=
        mul_le_mul_of_nonneg_left (by linarith [hn1.le, hn2.le, hC1]) htn.le
    _ = ε * t n := by ring

/-- The derivatives `cos(ku)` of the class `{sin(ku)/k : k > 0}` are **not** equicontinuous
(already not at `0`): `|cos(k·ρ/2) − cos 0| = 2` for `k = 2π/ρ`. This is the only hypothesis of
`tendsto_diffQuot_of_equicont` the class violates. -/
theorem sin_class_not_equicont :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ k : ℝ, 0 < k → ∀ u v : ℝ, |u - v| < ρ →
      |Real.cos (k * u) - Real.cos (k * v)| ≤ ε := by
  intro h
  obtain ⟨ρ, hρ, hc⟩ := h 1 one_pos
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have := hc (Real.pi / (ρ / 2)) (by positivity) (ρ / 2) 0
    (by rw [sub_zero, abs_of_pos hρ2]; exact half_lt_self hρ)
  rw [div_mul_cancel₀ Real.pi hρ2.ne', mul_zero, Real.cos_pi, Real.cos_zero] at this
  norm_num at this

/-- **The counterexample to Lemma 3.13.16, packaged**: for every probability measure `P`, the
class `θ_k(u) = sin(ku)/k`, `k > 0`, satisfies the lemma's hypotheses (differentiable with
`|θ̇_k| ≤ 1`), its derivatives are not equicontinuous, and the difference quotients at `η₀ = 0`
in the direction `h = 1` do not converge uniformly in `k`. -/
theorem sin_class_counterexample [IsProbabilityMeasure P] :
    (∀ k : ℝ, 0 < k → ∀ u : ℝ,
      HasDerivAt (fun v => Real.sin (k * v) / k) (Real.cos (k * u)) u ∧
        |Real.cos (k * u)| ≤ 1) ∧
    (¬ ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ k : ℝ, 0 < k → ∀ u v : ℝ, |u - v| < ρ →
      |Real.cos (k * u) - Real.cos (k * v)| ≤ ε) ∧
    ¬ ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 < t → t < τ → ∀ k : ℝ, 0 < k →
      |(∫ _z, Real.sin (k * (0 + t * 1)) / k ∂P - ∫ _z, Real.sin (k * 0) / k ∂P) / t -
        ∫ _z, Real.cos (k * 0) * 1 ∂P| < ε :=
  ⟨fun _ hk u => hasDerivAt_sin_mul_div hk.ne' u, sin_class_not_equicont,
    not_uniform_diffQuot_sin⟩

/-! ### Non-vacuity -/

/-- **Non-vacuity of Theorem 3.13.9** (Lipschitz form): for a constant `η₀ ≡ c` and constant
directions (`ev h ≡ h` on `H = V`), condition (i) holds automatically, so for every
asymptotically tight `ĥₙ` and every family of uniformly `L`-Lipschitz `θ`,
`sup_θ |𝔾ₙ(θ(c + n^{-1/2}ĥₙ) − θ(c))| → 0` in outer probability. -/
theorem tendsto_measure_sup_empProc_comp_const [IsProbabilityMeasure P] {T V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : T → V → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hθ : ∀ t u v, |θ t u - θ t v| ≤ L * ‖u - v‖) (c : V) {hh : ℕ → Ω → V}
    (htight : AsymptoticallyTight (fun _ : ℕ => μ) hh atTop) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ t,
      x < |empProc P ((fun _ : 𝒳 => θ t (c + (Real.sqrt n)⁻¹ • hh n ω)) -
        fun _ => θ t c) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have h := tendsto_measure_sup_empProc_comp (P := P) (X := X) hL hθ (η₀ := fun _ => c)
    (ev := fun h _ => h) (fun h h' _ => by rw [dist_eq_norm]) (fun _ _ _ => integrable_const _)
    (fun _ => integrable_const _) (𝒦 := {K | IsCompact K}) (fun K hK => hK)
    (fun ε hε => htight ε hε) (fun h₀ _ y hy => ?_) hx
  · exact h
  · refine tendsto_const_nhds.congr fun n => ?_
    symm
    convert measure_empty (μ := μ)
    change _ ↔ False
    have : ∀ t, ((fun _ : 𝒳 => θ t (c + (Real.sqrt n)⁻¹ • h₀)) - fun _ => θ t c) =
        fun _ => θ t (c + (Real.sqrt n)⁻¹ • h₀) - θ t c := fun _ => rfl
    simp [this, empProc_const_eq_zero, not_lt.2 hy.le]

/-- **Non-vacuity of Theorem 3.13.4** (the library's own example, via Theorem 2.5.6 and the
parametric bracketing bound of §2.7): for an i.i.d. sample with law `P`, `φ ∈ L₂(P)`, a parameter
set `A ⊆ [−1, 1]` (as `Fin 1 → ℝ`), `f_η = η · φ`, and a consistent estimator `η̂ₙ → η₀` in
outer probability, `𝔾ₙ(f_{η̂ₙ} − f_{η₀}) → 0` in outer probability. -/
theorem tendsto_measure_empProc_mul_sub_of_consistent [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {φ : 𝒳 → ℝ}
    (hφm : Measurable φ) (hφ2 : MemLp φ 2 (μ.map (X 0)))
    {A : Set (Fin 1 → ℝ)} (hA : ∀ a ∈ A, ∀ i, |a i| ≤ 1) {a₀ : A} {ηh : ℕ → Ω → A}
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε ≤ dist (ηh n ω) a₀}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ _u : Unit, x < |empProc (μ.map (X 0))
      ((fun z => (ηh n ω : Fin 1 → ℝ) 0 * φ z) - fun z => (a₀ : Fin 1 → ℝ) 0 * φ z)
      (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set Q := μ.map (X 0) with hQ
  set f : Unit → A → 𝒳 → ℝ := fun _ a z => (a : Fin 1 → ℝ) 0 * φ z with hf
  have hlip : ∀ s t : A, ∀ z, |f () s z - f () t z| ≤ dist s t * |φ z| := by
    intro s t z
    simp only [hf]
    rw [← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [Subtype.dist_eq, ← Real.dist_eq]
    exact dist_le_pi_dist (s : Fin 1 → ℝ) t 0
  have hfm : ∀ a, Measurable (f () a) := fun a => measurable_const.mul hφm
  have hJ : l2BracketingIntegral Q 1 (range (f ())) ≠ ⊤ :=
    l2BracketingIntegral_ne_top_of_lipschitz_box zero_le_one hA hfm (θ₀ := a₀)
      (hφ2.const_mul _) (continuous_abs.measurable.comp hφm) (fun z => abs_nonneg _) hφ2.abs
      hlip
  refine tendsto_measure_sup_empProc_sub_of_l2Bracketing hX hind hid (𝓕 := range (f ()))
    (by rintro _ ⟨a, rfl⟩; exact hfm a) hJ (f := f) (H₀ := univ) (η₀ := a₀)
    (fun u η _ => ⟨η, rfl⟩) (fun u => ⟨a₀, rfl⟩) (by simp) (fun ε hε => ?_) hx
  set C := (eLpNorm φ 2 Q).toReal with hC
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hcons (ε / (C + 1)) (by positivity)) (fun _ => zero_le) fun n => measure_mono ?_
  rintro ω ⟨_, hω⟩
  by_contra hlt
  have hlt' : dist (ηh n ω) a₀ < ε / (C + 1) := not_le.1 hlt
  set c := (ηh n ω : Fin 1 → ℝ) 0 - (a₀ : Fin 1 → ℝ) 0 with hc
  have heq : f () (ηh n ω) - f () a₀ = c • φ := by
    funext z
    simp only [hf, hc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcd : |c| ≤ dist (ηh n ω) a₀ := by
    rw [Subtype.dist_eq, hc, ← Real.dist_eq]
    exact dist_le_pi_dist (ηh n ω : Fin 1 → ℝ) a₀ 0
  rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_toReal hφ2.eLpNorm_ne_top, ← hC, ← ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hω
  have h1 : |c| * C ≤ ε / (C + 1) * C :=
    mul_le_mul_of_nonneg_right (hcd.trans hlt'.le) hC0
  have h2 : ε / (C + 1) * C < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Genuine non-vacuity of Theorem 3.13.9** (Lipschitz form; the library's own example):
`𝒳 = ℝ`, an i.i.d. sample with law `P = μ ∘ X₀⁻¹` having a finite first moment, `η₀ = id`,
`θ_a(u) = |u − a|` for `a ∈ [−1, 1]`, and an arbitrary asymptotically tight real sequence `ĥₙ`
(which may depend on the sample, e.g. `√n(X̄ₙ − EX₀)`):
`sup_a |𝔾ₙ(|X + n^{-1/2}ĥₙ − a| − |X − a|)| → 0` in outer probability. Condition (i) of
Theorem 3.13.9 is verified through Lemma 3.13.12 (`tendsto_measure_sup_empProc_of_subset`) and
Theorem 2.5.6 for the class `{|· + c − a| − |· − a| : |a|, |c| ≤ |h₀| + 1}`, which is Lipschitz
in `(a, c)` with constant envelope `3`. -/
theorem tendsto_measure_sup_empProc_abs_shift [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hI : Integrable (fun z : ℝ => z) (μ.map (X 0))) {hh : ℕ → Ω → ℝ}
    (htight : AsymptoticallyTight (fun _ : ℕ => μ) hh atTop) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ a : Icc (-1 : ℝ) 1, x < |empProc (μ.map (X 0))
      ((fun z => |z + (Real.sqrt n)⁻¹ • hh n ω - (a : ℝ)|) - fun z => |z - (a : ℝ)|)
      (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set Q := μ.map (X 0) with hQ
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have hinv : ∀ n : ℕ, 0 ≤ (Real.sqrt n)⁻¹ ∧ (Real.sqrt n)⁻¹ ≤ 1 := by
    intro n
    refine ⟨inv_nonneg.2 (Real.sqrt_nonneg _), ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hn))
  refine tendsto_measure_sup_empProc_comp (P := Q) (X := X)
    (θ := fun (a : Icc (-1 : ℝ) 1) u => |u - (a : ℝ)|) (L := 1) zero_le_one
    (fun a u v => by
      rw [one_mul, Real.norm_eq_abs]
      simpa using abs_abs_sub_abs_le_abs_sub (u - (a : ℝ)) (v - a))
    (η₀ := fun z => z) (ev := fun h _ => h)
    (fun h h' _ => by rw [Real.norm_eq_abs, Real.dist_eq])
    (fun n a h => ((hI.add (integrable_const _)).sub (integrable_const _)).abs)
    (fun a => (hI.sub (integrable_const _)).abs) (𝒦 := {K | IsCompact K}) (fun K hK => hK)
    (fun ε hε => htight ε hε) (fun h₀ _ y hy => ?_) hx
  -- condition (i) through Lemma 3.13.12
  set R := |h₀| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  set A : Set (Fin 2 → ℝ) := {p | ∀ i, |p i| ≤ R} with hA
  set G : A → ℝ → ℝ := fun p z =>
    |z + (p : Fin 2 → ℝ) 1 - (p : Fin 2 → ℝ) 0| - |z - (p : Fin 2 → ℝ) 0| with hG
  have hGm : ∀ p, Measurable (G p) := fun p =>
    (((continuous_id.add continuous_const).sub continuous_const).abs.sub
      (continuous_id.sub continuous_const).abs).measurable
  have hGb : ∀ p z, |G p z| ≤ |(p : Fin 2 → ℝ) 1| := fun p z => by
    simpa [hG] using abs_abs_sub_abs_le_abs_sub (z + (p : Fin 2 → ℝ) 1 - (p : Fin 2 → ℝ) 0)
      (z - (p : Fin 2 → ℝ) 0)
  have hcoord : ∀ (p q : A) (i : Fin 2), |(p : Fin 2 → ℝ) i - (q : Fin 2 → ℝ) i| ≤ dist p q :=
    fun p q i => by
      rw [Subtype.dist_eq, ← Real.dist_eq]
      exact dist_le_pi_dist (p : Fin 2 → ℝ) q i
  have hlipG : ∀ (p q : A) z, |G p z - G q z| ≤ dist p q * 3 := by
    intro p q z
    have e0 := abs_le.1 (hcoord p q 0)
    have e1 := abs_le.1 (hcoord p q 1)
    have h3 : |(z + (p : Fin 2 → ℝ) 1 - (p : Fin 2 → ℝ) 0) -
        (z + (q : Fin 2 → ℝ) 1 - (q : Fin 2 → ℝ) 0)| ≤ 2 * dist p q := by
      rw [abs_le]; constructor <;> linarith
    have h4 : |(z - (p : Fin 2 → ℝ) 0) - (z - (q : Fin 2 → ℝ) 0)| ≤ dist p q := by
      rw [abs_le]; constructor <;> linarith
    have h1' := abs_le.1 ((abs_abs_sub_abs_le_abs_sub _ _).trans h3)
    have h2' := abs_le.1 ((abs_abs_sub_abs_le_abs_sub _ _).trans h4)
    simp only [hG]
    rw [abs_le]; constructor <;> linarith
  have h0A : (0 : Fin 2 → ℝ) ∈ A := fun i => by rw [Pi.zero_apply, abs_zero]; exact hR0
  have hJ : l2BracketingIntegral Q 1 (range G) ≠ ⊤ :=
    l2BracketingIntegral_ne_top_of_lipschitz_box hR0 (fun p hp => hp) hGm
      (θ₀ := ⟨0, h0A⟩)
      (MemLp.of_bound (hGm _).aestronglyMeasurable R (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact (hGb _ z).trans (by simp [hR0])))
      measurable_const (fun _ => by norm_num) (memLp_const 3) hlipG
  have haec := asympL2Equicont_of_l2Bracketing hX hind hid (𝓕 := range G)
    (by rintro _ ⟨p, rfl⟩; exact hGm p) hJ
  have h0 : (0 : ℝ → ℝ) ∈ range G := ⟨⟨0, h0A⟩, by funext z; simp [hG]⟩
  set D : ℕ → Set (ℝ → ℝ) := fun n => {f | ∃ a : Icc (-1 : ℝ) 1,
    f = (fun z => |z + (Real.sqrt n)⁻¹ • h₀ - (a : ℝ)|) - fun z => |z - (a : ℝ)|} with hD
  have hDsub : ∀ n, D n ⊆ range G := by
    rintro n _ ⟨a, rfl⟩
    have ha : |(a : ℝ)| ≤ 1 := abs_le.2 a.2
    have hmem : ![(a : ℝ), (Real.sqrt n)⁻¹ * h₀] ∈ A := by
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; linarith [abs_nonneg h₀]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [abs_mul, abs_of_nonneg (hinv n).1]
        nlinarith [(hinv n).2, abs_nonneg h₀]
    refine ⟨⟨_, hmem⟩, ?_⟩
    funext z
    simp [hG, smul_eq_mul]
  have hsq : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * |h₀|) atTop (𝓝 0) := by
    have h0' : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h0'.mul_const |h₀|
  have hL2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ D n,
      eLpNorm f 2 Q < ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [hsq.eventually (gt_mem_nhds hε)] with n hn
    rintro _ ⟨a, rfl⟩
    have hm : AEStronglyMeasurable ((fun z : ℝ => |z + (Real.sqrt n)⁻¹ • h₀ - (a : ℝ)|) -
        fun z => |z - (a : ℝ)|) Q :=
      (((continuous_id.add continuous_const).sub continuous_const).abs.sub
        (continuous_id.sub continuous_const).abs).aestronglyMeasurable
    refine (eLpNorm_le_of_ae_bound hm (C := (Real.sqrt n)⁻¹ * |h₀|)
      (Eventually.of_forall fun z => ?_)).trans_lt ?_
    · rw [Real.norm_eq_abs]
      have := abs_abs_sub_abs_le_abs_sub (z + (Real.sqrt n)⁻¹ • h₀ - (a : ℝ)) (z - (a : ℝ))
      simp only [Pi.sub_apply]
      refine this.trans (le_of_eq ?_)
      rw [show z + (Real.sqrt n)⁻¹ • h₀ - (a : ℝ) - (z - (a : ℝ)) = (Real.sqrt n)⁻¹ * h₀ by
        rw [smul_eq_mul]; ring, abs_mul, abs_of_nonneg (hinv n).1]
    · simp only [measure_univ, ENNReal.one_rpow, one_mul]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hn
  have hsub := tendsto_measure_sup_empProc_of_subset haec h0 hDsub hL2 hy
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub (fun _ => zero_le)
    fun n => measure_mono ?_
  rintro ω ⟨a, ha⟩
  exact ⟨_, ⟨a, rfl⟩, ha⟩

end RandomEmpirical

end EmpiricalProcess
