/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.DirectionalDelta.Basic
import EmpiricalProcess.Weak.Argmax
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Weak.EmpiricalDonsker
import EmpiricalProcess.Bracketing.Parametric
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Z-estimators

van der Vaart and Wellner (2023), Chapter 3.3 "Z-Estimators" (pp. 417–427), including §3.3.1
"I.i.d. observations" (p. 419). Random maps `Ψₙ : Θ → 𝕃` and a fixed map `Ψ : Θ → 𝕃`, with `Θ`
a subset of a normed space `E` and `𝕃 = F` a normed space; `θ̂ₙ` satisfies
`Ψₙ(θ̂ₙ) = o_{P*}(n^{-1/2})`, `Ψ(θ₀) = 0`, and consistency `θ̂ₙ → θ₀` in outer probability is
assumed from the start (p. 417).

## Numbered items and status

* **Theorem 3.3.1** (p. 418), with (3.3.2) and (3.3.3). Proved.
  - first assertion `rₙΨ̇(θ̂ₙ − θ₀) = −rₙ(Ψₙ − Ψ)(θ₀) + o_{P*}(1)`:
    `tendsto_measure_linearization`;
  - second assertion `rₙ(θ̂ₙ − θ₀) ⇝ −Ψ̇⁻¹Z`: `weakConv_of_hasFDerivWithinAt`, using
    Lemma 1.10.2 (i) (`WeakConv.of_distTendstoOuterProb`, §1.10);
  - "if `√n‖θ̂ₙ − θ₀‖` is asymptotically tight, the first conclusion is valid without continuous
    invertibility": `tendsto_measure_linearization_of_bdd`;
  - "if `√n(θ̂ₙ − θ₀)` is asymptotically tight, it suffices that `Ψ` is Hadamard
    differentiable": `tendsto_measure_linearization_of_hadamard`, `weakConv_of_hadamard`.
  The proof's steps are separate lemmas: `norm_linearization_le` (the algebra of (3.3.3)),
  `exists_eventually_measure_gt_le_of_invertible` (`√n`-consistency),
  `tendsto_measure_remainder_of_hasFDerivWithinAt`, `tendsto_measure_linearization_of_remainder`,
  `weakConv_of_linearization`. The finite-dimensional remark (p. 418) is
  `exists_continuousLinearMap_leftInverse` with `exists_pos_mul_norm_le_of_leftInverse`.
* **Theorem 3.3.1, directional generalization** (the library's own; every linear statement above
  is a corollary). `FrechetDirDiff Ψ Θ θ₀ Ψ'` is the remainder condition
  `Ψ(θ) − Ψ(θ₀) − Ψ'(θ − θ₀) = o(‖θ − θ₀‖)` within `Θ` for an arbitrary map `Ψ'`.
  - first assertion: `tendsto_measure_linearization_dirDiff` (no regularity of `Ψ'`; the
    invertibility bound `c‖θ − θ₀‖ ≤ ‖Ψ'(θ − θ₀)‖` only for `θ ∈ Θ` near `θ₀`);
    `tendsto_measure_linearization_of_bdd_dirDiff` (first addendum);
  - second assertion: `weakConv_dirDiff` (a continuous `G` inverting `Ψ'` on the cone
    `ℝ₊(Θ − θ₀)`; invertibility then follows, `exists_pos_mul_norm_le_of_continuous_leftInverse`;
    `cone_leftInverse_of_leftInverse` for a global left inverse of a homogeneous `Ψ'`);
  - Hadamard addendum for a nonlinear derivative, positively homogeneous on `ℝ₊(Θ − θ₀)`
    (`HadamardDirDiff Ψ Θ θ₀ univ Ψ'`): `tendsto_measure_remainder_of_hadamardDirDiff`,
    `tendsto_measure_linearization_of_hadamardDirDiff`, `weakConv_of_hadamardDirDiff`;
  - i.i.d.: `tendsto_measure_linearization_iid_dirDiff`, `weakConv_iid_dirDiff`;
  - non-vacuity: `frechetDirDiff_two_mul_add_abs` (`Ψ(θ) = 2θ + |θ|`, not differentiable at its
    zero, with continuous left inverse `z ↦ min(z, z/3)` of its directional derivative).
* **(3.3.4)** (p. 419): `stochastic_condition_iid` derives (3.3.2) for
  `Ψₙ(θ)h = ℙₙψ_{θ,h}`, `Ψ(θ)h = Pψ_{θ,h}` in `ℓ^∞(𝓗)` from the `o_{P*}(1)` form of (3.3.4);
  `sqrt_smul_sub_apply`: `√n(Ψₙ − Ψ)(θ)h = 𝔾ₙψ_{θ,h}`.
* **Lemma 3.3.5** (p. 419): `tendsto_measure_empProc_sub`, with the Donsker property entering
  as asymptotic `L₂(P)`-equicontinuity on the class (see its docstring). Unconditional for
  classes with a finite bracketing integral (`tendsto_measure_empProc_sub_of_l2Bracketing`) and
  VC-subgraph classes (`tendsto_measure_empProc_sub_of_vc`).
* **(3.3.6)** (p. 420): `tendsto_measure_linearization_iid` (in the form
  `√nΨ̇(θ̂ₙ − θ₀) = −𝔾ₙψ_{θ₀} + o_{P*}(1)`), `tendsto_measure_sub_leftInverse` (the book's form
  for a Lipschitz left inverse) and `weakConv_iid`.
* **Example 3.3.7** (Lipschitz functions, p. 420): the `L₂` condition of Lemma 3.3.5
  ("`P‖ψ_θ − ψ_{θ₀}‖² ≤ Pψ̇²‖θ − θ₀‖² → 0`") is `eLpNorm_sub_lt_of_lipschitz`; the Donsker step
  and the conclusion (3.3.6) are in `EmpiricalProcess.Statistics.ZEstimatorExamples`
  (`tendsto_measure_empProc_sub_of_lipschitz`, `tendsto_measure_sub_iid_of_lipschitz`).
* **Example 3.3.8** (classical smoothness, p. 421): in
  `EmpiricalProcess.Statistics.ZEstimatorExamples` (`tendsto_measure_empProc_sub_of_taylor`,
  `hasFDerivWithinAt_of_taylor`, `tendsto_measure_sub_iid_of_taylor`), without a measurable
  intermediate point and with the book's `P‖ψ̇_{θ₀}‖² < ∞` weakened to integrability of
  `ψ̇_{θ₀}` (law of large numbers).
* **Example 3.3.9** (median and median deviation, pp. 421–422): partial, in
  `EmpiricalProcess.Statistics.ZEstimatorExamples` (VC-subgraph coordinate classes, and a
  counterexample to the book's pointwise separability claim under the convention
  `sign 0 = 0`) and `EmpiricalProcess.Statistics.ZEstimatorMedian` ((3.3.4), the derivative of
  `(μ, σ) ↦ Pψ_{μ,σ}`, and `√n(θ̂ₙ − θ₀) = −Ψ̇⁻¹𝔾ₙψ_{θ₀} + o_{P*}(1)`, with weak convergence
  given `𝔾ₙψ_{θ₀} ⇝ Z`). Missing: the Donsker property of the book's class itself, the
  consistency (and near-zero property) of the sample median and median deviation, and the
  identification of the limit as normal (the bivariate central limit theorem for
  `𝔾ₙψ_{θ₀}`).
* **Example 3.3.10** (semiparametric likelihood, with (3.3.11) and (3.3.12), pp. 422–427):
  partial. The block inverse (p. 426) and the injectivity step for (3.3.12) are in
  `EmpiricalProcess.Statistics.ZEstimatorSemiparametric`, the Fredholm argument for `I + K` in
  `EmpiricalProcess.Statistics.ZEstimatorSemiparametricFredholm`, the mixture model, adjoint
  and score-operator identities in `EmpiricalProcess.Statistics.ZEstimatorMixtureModel` and
  `EmpiricalProcess.Statistics.ZEstimatorMixtureScore`, condition (3.3.11) for the normal
  mixture in `EmpiricalProcess.Statistics.ZEstimatorMixtureDonsker`, the stochastic condition
  (3.3.2) through Lemma 3.3.5 in `EmpiricalProcess.Statistics.ZEstimatorMixtureBridge`, and the
  exact `η`-direction expansions behind `Ψ̇₁₂` and `Ψ̇₂₂` in
  `EmpiricalProcess.Statistics.ZEstimatorMixtureDerivative`, the `θ`-row derivatives `Ψ̇₁₁` and
  `Ψ̇₂₁` and the mean-zero property of the `θ`-score in
  `EmpiricalProcess.Statistics.ZEstimatorMixtureTheta`, and `Ψ̇₀` as a bounded linear map with
  Fréchet differentiability of `Ψ` into `ℝ × ℓ^∞(H)` in
  `EmpiricalProcess.Statistics.ZEstimatorMixtureFrechet`, for general kernels under explicit
  hypotheses. For the normal kernel the `χ²`-Lipschitz bound `hχ`, the `χ²`-differentiability
  `hdiff`, the representation hypotheses `hrep₁`, `hrep₂`, `hcB` and the factorization of `Ψ`
  through the embedding are not verified; the `L₂`-continuity hypotheses are verified in
  substance by `gaussianMixture_l2Continuity`, but their translation to `hL2ℓ`, `hL2B` is not
  formalized.
  The continuous invertibility of `Ψ̇₀` (pp. 426–427) is
  `exists_invertibility_bound_gaussianMixture`: for `ΨE` equal to the book's `Ψ` at embedded
  parameters and its Fréchet directional derivative `L`, equal to the book's `Ψ̇₀` on parameter
  differences, the hypothesis `hinv` of `tendsto_measure_linearization_dirDiff` holds.
  The assembly of Theorem 3.3.1 and the final claim `√n(θ̂ₙ − θ₀) ⇝ N(0, Ĩ₀⁻¹)` (p. 427) are
  `tendsto_measure_linearization_gaussianMixture` and `weakConv_sqrt_sub_gaussianMixture`
  (`EmpiricalProcess.Statistics.ZEstimatorMixtureNormality`), given an approximate zero and
  consistency. Not formalized: consistency of `(θ̂ₙ, η̂ₙ)`. There are no
  Problems and Complements for Chapter 3.3.

## Encodings and deviations (the library's own conventions)

* The rate `√n` is generalized to any `rₙ` with `rₙ > 0` eventually (`rₙ → ∞` only for the
  Hadamard addendum); the i.i.d. results use `rₙ = √n`. Probability spaces `Ωₙ` may vary with `n`;
  `μ n s` of an arbitrary set is the outer probability `P*(s)`; `Xₙ → 0` in outer probability is
  `∀ ε > 0, P*(ε < ‖Xₙ‖) → 0`, and `Xₙ = o_{P*}(Rₙ)` is `∀ ε > 0, P*(ε Rₙ < ‖Xₙ‖) → 0`.
  `O_P(1)` is `∀ γ > 0, ∃ M, P*(M < Dₙ) ≤ γ` eventually.
* `Ψ̇ : lin Θ → 𝕃` is a continuous linear map `E →L[ℝ] F` on the whole ambient space; to recover
  the book's `lin Θ`, take `E` to be (the closure of) `lin Θ` with the induced norm (completeness
  is never used). Fréchet differentiability "as `θ → θ₀` within `Θ`" is `HasFDerivWithinAt Ψ Ψ' Θ
  θ₀`. Continuous invertibility is `∃ c > 0, ∀ h, c‖h‖ ≤ ‖Ψ̇h‖`, which is equivalent to a
  continuous inverse on the range (the form used in the book's proof).
* `Ψ̇⁻¹` in the limit `−Ψ̇⁻¹Z` is a continuous map `G : F → E` (not necessarily linear) with
  `G(Ψ̇h) = h`; its existence from the book's inverse on the closure of the range needs an
  extension theorem (Dugundji's, outside the book). For finite-dimensional `E` a continuous
  linear `G` exists (`exists_continuousLinearMap_leftInverse`).
* Hadamard differentiability is `HadamardDirDiff Ψ Θ θ₀ univ Ψ'` of
  `EmpiricalProcess.DirectionalDelta.Basic` (sequences `tₙ ↓ 0`, `hₙ → h`, `θ₀ + tₙhₙ ∈ Θ`);
  the two-sided `HadamardDiff` implies it (`hadamardDirDiff_of_hadamardDiff`).
* Tightness of the limit `Z` is never used: weak convergence to a finite Borel law suffices
  for `O_P(1)` (`WeakConv.exists_eventually_measure_norm_gt_le`). For the first assertion
  (`tendsto_measure_linearization`, `tendsto_measure_linearization_iid` and their directional
  forms) the hypothesis is `rₙ(Ψₙ − Ψ)(θ₀) = O_P(1)` itself, which is all the proof uses.
* Book hypotheses dropped or weakened (Part 3 generality): linearity, continuity and
  injectivity of the derivative (directional forms); continuous invertibility on all of
  `lin Θ` (only `c‖θ − θ₀‖ ≤ ‖Ψ'(θ − θ₀)‖` for `θ ∈ Θ` near `θ₀` is used); weak convergence of
  `rₙ(Ψₙ − Ψ)(θ₀)` in the first assertion (`O_P(1)`); continuous invertibility in the second
  assertion (implied by the continuous left inverse `G`); completeness of `F`; the rate `√n`.
* Lemma 1.10.2 (i) of Part 1 (p. 57) is `WeakConv.of_distTendstoOuterProb`
  (`EmpiricalProcess.Weak.AlmostSureRepresentation`). Its statement in the form used here,
  `WeakConvOfOuterProbDistStatement`, is kept as a definition and proved by
  `weakConvOfOuterProbDistStatement`; the weak-convergence theorems are unconditional.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

universe u v w

/-- **Lemma 1.10.2 (i)** of van der Vaart and Wellner (2023), p. 57, stated in full as a
proposition (now proved: `weakConvOfOuterProbDistStatement`, from
`WeakConv.of_distTendstoOuterProb` of §1.10, which holds more generally for pseudometric `D`
with `OpensMeasurableSpace D`): for arbitrary maps `Xα, Yα : Ωα → D` into a metric
space and a Borel law `L` (the law of a Borel measurable `X`), if `Xα ⇝ L` and
`d(Xα, Yα) → 0` in outer probability (Definition 1.10.1, p. 57: `P*(d(Xα, Yα) > ε) → 0` for
every `ε > 0`), then `Yα ⇝ L`. Nets are indexed by a filter, outer probability is the measure of
an arbitrary set, as in `EmpiricalProcess.Weak.Basic`. -/
def WeakConvOfOuterProbDistStatement : Prop :=
  ∀ {ι : Type u} {Ω : ι → Type v} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (l : Filter ι) {D : Type w} [MetricSpace D]
    [MeasurableSpace D] [BorelSpace D] (X Y : ∀ i, Ω i → D) (L : Measure D)
    [IsProbabilityMeasure L], WeakConv μ X l L →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ε < dist (X i ω) (Y i ω)}) l (𝓝 0)) →
    WeakConv μ Y l L

/-- **Lemma 1.10.2 (i)** (p. 57) in the form `WeakConvOfOuterProbDistStatement`: an instance of
`WeakConv.of_distTendstoOuterProb`. -/
theorem weakConvOfOuterProbDistStatement : WeakConvOfOuterProbDistStatement.{u, v, w} := by
  intro ι Ω _ μ _ l D _ _ _ X Y L _ hX hXY
  exact hX.of_distTendstoOuterProb hXY

section FrechetDirDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Fréchet directional differentiability within a set** (the library's own definition,
generalizing the Fréchet differentiability of Theorem 3.3.1 of van der Vaart and Wellner (2023),
p. 418): `‖Ψ(θ) − Ψ(θ₀) − Ψ'(θ − θ₀)‖ = o(‖θ − θ₀‖)` as `θ → θ₀` within `Θ`, written in
`ε`–`δ` form. No regularity of `Ψ'` is imposed: it need not be linear, continuous or positively
homogeneous, and it is not unique (only its values on `Θ − θ₀` near `0` are constrained, and
only asymptotically); the theorems using it hold for every `Ψ'` satisfying their hypotheses, and
those that need homogeneity or continuity assume it separately, on the cone `ℝ₊(Θ − θ₀)`. For
positively homogeneous `Ψ'` and `Θ` a neighbourhood of `θ₀` this is the usual notion of
Fréchet directional (Bouligand, "B-") differentiability. It is implied by `HasFDerivWithinAt`
for a continuous linear `Ψ'` (`frechetDirDiff_of_hasFDerivWithinAt`). The name follows the
convention `…DirDiff` (directional) of `HadamardDirDiff`. -/
def FrechetDirDiff (Ψ : E → F) (Θ : Set E) (θ0 : E) (Ψ' : E → F) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < δ →
    ‖Ψ θ - Ψ θ0 - Ψ' (θ - θ0)‖ ≤ η * ‖θ - θ0‖

/-- Fréchet differentiability within `Θ` (`HasFDerivWithinAt`) gives `FrechetDirDiff` with the
same (linear) derivative. -/
theorem frechetDirDiff_of_hasFDerivWithinAt [NormedSpace ℝ E] [NormedSpace ℝ F] {Ψ : E → F}
    {Θ : Set E} {θ0 : E} {Ψ' : E →L[ℝ] F} (hdiff : HasFDerivWithinAt Ψ Ψ' Θ θ0) :
    FrechetDirDiff Ψ Θ θ0 Ψ' := by
  intro η hη
  have h := hdiff.isLittleO.def hη
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
  refine ⟨δ, hδ, fun θ hθ hθδ => hsub ⟨?_, hθ⟩⟩
  rwa [mem_ball, dist_eq_norm]

end FrechetDirDiff

namespace ZEstimator

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

/-! ### Outer-probability bookkeeping -/

section Helpers

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- Convergence to zero in `[0, ∞]`, tested on real thresholds. -/
theorem tendsto_zero_iff_eventually_le_ofReal {f : ℕ → ℝ≥0∞} :
    Tendsto f atTop (𝓝 0) ↔ ∀ γ : ℝ, 0 < γ → ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal γ := by
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h γ hγ
    exact h _ (ENNReal.ofReal_pos.2 hγ)
  · intro h ε hε
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact Eventually.of_forall fun _ => le_top
    have := h ε.toReal (ENNReal.toReal_pos hε.ne' hne)
    rwa [ENNReal.ofReal_toReal hne] at this

/-- Union bound for two sets of outer measure at most `γ / 2` each. -/
theorem measure_le_of_subset_union₂ {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {S A B : Set α} (h : S ⊆ A ∪ B) {γ : ℝ} (hγ : 0 < γ) (hA : ν A ≤ ENNReal.ofReal (γ / 2))
    (hB : ν B ≤ ENNReal.ofReal (γ / 2)) : ν S ≤ ENNReal.ofReal γ := by
  calc ν S ≤ ν (A ∪ B) := measure_mono h
    _ ≤ ν A + ν B := measure_union_le _ _
    _ ≤ ENNReal.ofReal (γ / 2) + ENNReal.ofReal (γ / 2) := add_le_add hA hB
    _ = ENNReal.ofReal γ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- Union bound for four sets of outer measure at most `γ / 4` each. -/
theorem measure_le_of_subset_union₄ {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {S A B C D : Set α} (h : S ⊆ A ∪ B ∪ C ∪ D) {γ : ℝ} (hγ : 0 < γ)
    (hA : ν A ≤ ENNReal.ofReal (γ / 4)) (hB : ν B ≤ ENNReal.ofReal (γ / 4))
    (hC : ν C ≤ ENNReal.ofReal (γ / 4)) (hD : ν D ≤ ENNReal.ofReal (γ / 4)) :
    ν S ≤ ENNReal.ofReal γ := by
  have h4 : (0 : ℝ) ≤ γ / 4 := by positivity
  calc ν S ≤ ν (A ∪ B ∪ C ∪ D) := measure_mono h
    _ ≤ ν A + ν B + ν C + ν D :=
        (measure_union_le _ _).trans (add_le_add_left ((measure_union_le _ _).trans
          (add_le_add_left (measure_union_le _ _) _)) _)
    _ ≤ ENNReal.ofReal (γ / 4) + ENNReal.ofReal (γ / 4) + ENNReal.ofReal (γ / 4) +
          ENNReal.ofReal (γ / 4) := by gcongr
    _ = ENNReal.ofReal γ := by
        rw [← ENNReal.ofReal_add h4 h4, ← ENNReal.ofReal_add (by positivity) h4,
          ← ENNReal.ofReal_add (by positivity) h4]
        congr 1
        ring

/-- **Weak convergence implies boundedness in outer probability**, the `O_P(1)` property used
in the proof of Theorem 3.3.1 (p. 418): if `Zₙ ⇝ L` in a seminormed space, with `L` finite,
then for every `γ > 0` there is `M` with `P*(‖Zₙ‖ > M) ≤ γ` for all large `n`. Tightness of `L`
is not needed. -/
theorem _root_.EmpiricalProcess.WeakConv.exists_eventually_measure_norm_gt_le {D : Type*}
    [SeminormedAddCommGroup D] [MeasurableSpace D] [OpensMeasurableSpace D]
    [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n, Ω n → D} {L : Measure D} [IsFiniteMeasure L]
    (h : WeakConv μ Z atTop L)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℝ, ∀ᶠ n in atTop, μ n {ω | M < ‖Z n ω‖} ≤ ENNReal.ofReal γ := by
  have hcl : ∀ k : ℕ, IsClosed {z : D | (k : ℝ) ≤ ‖z‖} := fun k =>
    isClosed_le continuous_const continuous_norm
  have hlim : Tendsto (fun k : ℕ => L {z : D | (k : ℝ) ≤ ‖z‖}) atTop
      (𝓝 (L (⋂ k : ℕ, {z : D | (k : ℝ) ≤ ‖z‖}))) := by
    refine tendsto_measure_iInter_atTop (fun k => (hcl k).measurableSet.nullMeasurableSet)
      (fun i j hij z (hz : (j : ℝ) ≤ ‖z‖) =>
        show (i : ℝ) ≤ ‖z‖ from le_trans (Nat.cast_le.2 hij) hz) ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ k : ℕ, {z : D | (k : ℝ) ≤ ‖z‖}) = ∅ := by
    ext z
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact exists_nat_gt ‖z‖
  rw [hempty, measure_empty] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hγ))).exists
  refine ⟨k, ?_⟩
  have hF := h.limsup_measure_le_of_isClosed (hcl k)
  filter_upwards [eventually_lt_of_limsup_lt (hF.trans_lt hk)] with n hn
  refine le_trans (measure_mono ?_) hn.le
  intro ω hω
  exact (show (k : ℝ) < ‖Z n ω‖ from hω).le

/-- **Asymptotic tightness implies boundedness in outer probability**: if `Vₙ` is
asymptotically tight (Definition 1.3.7, p. 20), then for every `γ > 0` there is `M` with
`P*(‖Vₙ‖ > M) ≤ γ` for all large `n`. -/
theorem _root_.EmpiricalProcess.AsymptoticallyTight.exists_eventually_measure_norm_gt_le
    {D : Type*} [SeminormedAddCommGroup D] {V : ∀ n, Ω n → D}
    (h : AsymptoticallyTight μ V atTop) {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℝ, ∀ᶠ n in atTop, μ n {ω | M < ‖V n ω‖} ≤ ENNReal.ofReal γ := by
  obtain ⟨K, hK, hKV⟩ := h (γ / 2) (half_pos hγ)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨R + 1, ?_⟩
  have hlt : ENNReal.ofReal (γ / 2) < ENNReal.ofReal γ :=
    (ENNReal.ofReal_lt_ofReal_iff hγ).2 (half_lt_self hγ)
  filter_upwards [eventually_lt_of_limsup_lt ((hKV 1 one_pos).trans_lt hlt)] with n hn
  refine le_trans (measure_mono ?_) hn.le
  intro ω hω
  change R + 1 < ‖V n ω‖ at hω
  show V n ω ∉ thickening 1 K
  intro hmem
  obtain ⟨k, hk, hdist⟩ := mem_thickening_iff.1 hmem
  have h1 := hR k hk
  have h2 : ‖V n ω‖ ≤ ‖k‖ + dist (V n ω) k := by
    rw [dist_eq_norm]
    calc ‖V n ω‖ = ‖k + (V n ω - k)‖ := by rw [add_sub_cancel]
      _ ≤ ‖k‖ + ‖V n ω - k‖ := norm_add_le _ _
  linarith

end Helpers

/-! ### Theorem 3.3.1: directional form -/

section Directional

variable {E : Type*} {F : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : ℕ → Type v} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {Θ : Set E} {θ0 : E} {Ψn : ∀ n, Ω n → E → F} {Ψ : E → F} {Ψ' : E → F} {r : ℕ → ℝ}
  {θh : ∀ n, Ω n → E}

omit [NormedSpace ℝ E] in
/-- The algebra of (3.3.3) (p. 418): with `Ψ(θ₀) = 0`,
`ρΨ'(θ − θ₀) + ρ(Ψₙ − Ψ)(θ₀)` is bounded by `‖ρΨₙ(θ)‖`, the stochastic remainder
`‖ρ(Ψₙ − Ψ)(θ) − ρ(Ψₙ − Ψ)(θ₀)‖` and the differentiability remainder
`‖ρ(Ψ(θ) − Ψ(θ₀)) − ρΨ'(θ − θ₀)‖`. Here `a` and `a0` stand for `Ψₙ(θ)` and `Ψₙ(θ₀)`, and `Ψ'`
is an arbitrary map (linearity is not used). -/
theorem norm_linearization_le (hzero : Ψ θ0 = 0) (ρ : ℝ) (θ : E) (a a0 : F) :
    ‖ρ • Ψ' (θ - θ0) + ρ • (a0 - Ψ θ0)‖ ≤
      ‖ρ • a‖ + ‖ρ • ((a - Ψ θ) - (a0 - Ψ θ0))‖ +
        ‖ρ • (Ψ θ - Ψ θ0) - ρ • Ψ' (θ - θ0)‖ := by
  have h : ρ • Ψ' (θ - θ0) + ρ • (a0 - Ψ θ0) =
      ρ • a - ρ • ((a - Ψ θ) - (a0 - Ψ θ0)) - (ρ • (Ψ θ - Ψ θ0) - ρ • Ψ' (θ - θ0)) := by
    rw [hzero]
    simp only [smul_sub, sub_zero]
    abel
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)

omit [NormedSpace ℝ E] in
/-- The differentiability remainder, rescaled by `ρ ≥ 0` (`Ψ'` an arbitrary map). -/
theorem norm_smul_remainder_le {ρ η : ℝ} (hρ : 0 ≤ ρ) {θ : E}
    (h : ‖Ψ θ - Ψ θ0 - Ψ' (θ - θ0)‖ ≤ η * ‖θ - θ0‖) :
    ‖ρ • (Ψ θ - Ψ θ0) - ρ • Ψ' (θ - θ0)‖ ≤ η * (ρ * ‖θ - θ0‖) := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hρ]
  calc ρ * ‖Ψ θ - Ψ θ0 - Ψ' (θ - θ0)‖ ≤ ρ * (η * ‖θ - θ0‖) :=
        mul_le_mul_of_nonneg_left h hρ
    _ = η * (ρ * ‖θ - θ0‖) := by ring

omit [NormedSpace ℝ E] in
/-- **The differentiability remainder is negligible** (proof of Theorem 3.3.1, p. 419), for a
directional derivative: if `Ψ` is Fréchet directionally differentiable at `θ₀` within `Θ`
with an arbitrary map `Ψ'` (`FrechetDirDiff`), `θ̂ₙ → θ₀` in outer probability and
`rₙ‖θ̂ₙ − θ₀‖ = O_P(1)`, then `rₙ(Ψ(θ̂ₙ) − Ψ(θ₀)) − rₙΨ'(θ̂ₙ − θ₀) → 0` in outer probability. -/
theorem tendsto_measure_remainder_of_frechetDirDiff (hr : ∀ᶠ n in atTop, 0 < r n)
    (hθ : ∀ n ω, θh n ω ∈ Θ) (hfd : FrechetDirDiff Ψ Θ θ0 Ψ')
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hbdd : ∀ γ : ℝ, 0 < γ → ∃ M : ℝ,
      ∀ᶠ n in atTop, μ n {ω | M < r n * ‖θh n ω - θ0‖} ≤ ENNReal.ofReal γ) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (Ψ (θh n ω) - Ψ θ0) - r n • Ψ' (θh n ω - θ0)‖}) atTop (𝓝 0) := by
  intro ε hε
  rw [tendsto_zero_iff_eventually_le_ofReal]
  intro γ hγ
  obtain ⟨M, hM⟩ := hbdd (γ / 2) (half_pos hγ)
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set η := ε / (M' + 1) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hrem⟩ := hfd η hη
  have hc := tendsto_zero_iff_eventually_le_ofReal.1 (hcons (δ / 2) (half_pos hδ)) (γ / 2)
    (half_pos hγ)
  filter_upwards [hM, hc, hr] with n h1 h2 hrn
  refine measure_le_of_subset_union₂ (μ n) ?_ hγ h1 h2
  intro ω hω
  simp only [mem_ofPred_eq] at hω
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hno
  obtain ⟨hD, hd⟩ := hno
  have hR := norm_smul_remainder_le (Ψ := Ψ) (Ψ' := Ψ') hrn.le
    (hrem _ (hθ n ω) (by linarith))
  have h3 : η * (r n * ‖θh n ω - θ0‖) ≤ η * M' :=
    mul_le_mul_of_nonneg_left (hD.trans (le_max_left _ _)) hη.le
  have h4 : η * M' < ε := by
    rw [hηdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

omit [NormedSpace ℝ E] in
/-- **The core of Theorem 3.3.1** (proof, pp. 418–419): if `Ψ(θ₀) = 0`, the stochastic
condition (3.3.2) holds, `rₙΨₙ(θ̂ₙ) → 0` in outer probability, `rₙ‖θ̂ₙ − θ₀‖ = O_P(1)` and the
differentiability remainder `rₙ(Ψ(θ̂ₙ) − Ψ(θ₀)) − rₙΨ'(θ̂ₙ − θ₀) → 0` in outer probability, then
`rₙΨ'(θ̂ₙ − θ₀) = −rₙ(Ψₙ − Ψ)(θ₀) + o_{P*}(1)`. Here `Ψ'` is an arbitrary map. -/
theorem tendsto_measure_linearization_of_remainder (hzero : Ψ θ0 = 0)
    (hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε * (1 + r n * ‖θh n ω - θ0‖) <
      ‖r n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖r n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0))
    (hbdd : ∀ γ : ℝ, 0 < γ → ∃ M : ℝ,
      ∀ᶠ n in atTop, μ n {ω | M < r n * ‖θh n ω - θ0‖} ≤ ENNReal.ofReal γ)
    (hrem : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (Ψ (θh n ω) - Ψ θ0) - r n • Ψ' (θh n ω - θ0)‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • Ψ' (θh n ω - θ0) + r n • (Ψn n ω θ0 - Ψ θ0)‖}) atTop (𝓝 0) := by
  intro ε hε
  rw [tendsto_zero_iff_eventually_le_ofReal]
  intro γ hγ
  have hγ4 : 0 < γ / 4 := by positivity
  obtain ⟨M, hM⟩ := hbdd (γ / 4) hγ4
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set a := ε / (3 * (M' + 1)) with hadef
  have ha : 0 < a := by positivity
  have h2 := tendsto_zero_iff_eventually_le_ofReal.1 (hstoch a ha) _ hγ4
  have h3 := tendsto_zero_iff_eventually_le_ofReal.1 (hnear (ε / 3) (by positivity)) _ hγ4
  have h4 := tendsto_zero_iff_eventually_le_ofReal.1 (hrem (ε / 3) (by positivity)) _ hγ4
  filter_upwards [hM, h2, h3, h4] with n h1 h2 h3 h4
  refine measure_le_of_subset_union₄ (μ n) ?_ hγ h1 h2 h3 h4
  intro ω hω
  simp only [mem_ofPred_eq] at hω
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hno
  obtain ⟨⟨⟨hD, hA⟩, hB⟩, hR⟩ := hno
  have key := norm_linearization_le (Ψ' := Ψ') hzero (r n) (θh n ω) (Ψn n ω (θh n ω))
    (Ψn n ω θ0)
  have hA' : a * (1 + r n * ‖θh n ω - θ0‖) ≤ ε / 3 := by
    calc a * (1 + r n * ‖θh n ω - θ0‖) ≤ a * (1 + M') := by
          gcongr
          exact hD.trans (le_max_left _ _)
      _ = ε / 3 := by
          rw [hadef]
          field_simp
          ring
  linarith

omit [NormedSpace ℝ E] in
/-- **Boundedness of `rₙ‖θ̂ₙ − θ₀‖`** (proof of Theorem 3.3.1, p. 418), directional form: with
`FrechetDirDiff Ψ Θ θ₀ Ψ'` for an arbitrary map `Ψ'` and the invertibility bound
`c‖θ − θ₀‖ ≤ ‖Ψ'(θ − θ₀)‖` only for `θ ∈ Θ` near `θ₀` (that is, on `Θ − θ₀` near `0`, not on
all of `E`), one gets `rₙ‖θ̂ₙ − θ₀‖(c + o_P(1)) ≤ O_P(1) + o_P(1 + rₙ‖θ̂ₙ − θ₀‖)`, hence
`rₙ‖θ̂ₙ − θ₀‖ = O_P(1)`. -/
theorem exists_eventually_measure_gt_le_of_frechetDirDiff (hr : ∀ᶠ n in atTop, 0 < r n)
    (hθ : ∀ n ω, θh n ω ∈ Θ) (hzero : Ψ θ0 = 0)
    (hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε * (1 + r n * ‖θh n ω - θ0‖) <
      ‖r n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0))
    (hZbdd : ∀ γ : ℝ, 0 < γ → ∃ M : ℝ,
      ∀ᶠ n in atTop, μ n {ω | M < ‖r n • (Ψn n ω θ0 - Ψ θ0)‖} ≤ ENNReal.ofReal γ)
    (hfd : FrechetDirDiff Ψ Θ θ0 Ψ')
    (hinv : ∃ c > 0, ∃ ρ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → c * ‖θ - θ0‖ ≤ ‖Ψ' (θ - θ0)‖)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖r n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0)) :
    ∀ γ : ℝ, 0 < γ → ∃ M : ℝ,
      ∀ᶠ n in atTop, μ n {ω | M < r n * ‖θh n ω - θ0‖} ≤ ENNReal.ofReal γ := by
  obtain ⟨c, hc, ρ, hρ, hcinv⟩ := hinv
  have hc4 : 0 < c / 4 := by positivity
  obtain ⟨δ, hδ, hrem⟩ := hfd (c / 4) hc4
  have hm : 0 < min δ ρ := lt_min hδ hρ
  intro γ hγ
  have hγ4 : 0 < γ / 4 := by positivity
  obtain ⟨M, hM⟩ := hZbdd (γ / 4) hγ4
  refine ⟨(c + 2 * M) / c, ?_⟩
  have h2 := tendsto_zero_iff_eventually_le_ofReal.1 (hstoch (c / 4) hc4) _ hγ4
  have h3 := tendsto_zero_iff_eventually_le_ofReal.1 (hnear (c / 4) hc4) _ hγ4
  have h4 := tendsto_zero_iff_eventually_le_ofReal.1 (hcons (min δ ρ / 2) (half_pos hm)) _ hγ4
  filter_upwards [h2, h3, h4, hM, hr] with n h2 h3 h4 h1 hrn
  refine measure_le_of_subset_union₄ (μ n) ?_ hγ h2 h3 h4 h1
  intro ω hω
  simp only [mem_ofPred_eq] at hω
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hno
  obtain ⟨⟨⟨hA, hB⟩, hd⟩, hZ⟩ := hno
  have hdm : ‖θh n ω - θ0‖ < min δ ρ := by linarith
  have hR := norm_smul_remainder_le (Ψ := Ψ) (Ψ' := Ψ') hrn.le
    (hrem _ (hθ n ω) (hdm.trans_le (min_le_left _ _)))
  have key := norm_linearization_le (Ψ' := Ψ') hzero (r n) (θh n ω) (Ψn n ω (θh n ω))
    (Ψn n ω θ0)
  have hcD : c * (r n * ‖θh n ω - θ0‖) ≤ ‖r n • Ψ' (θh n ω - θ0)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hrn.le]
    calc c * (r n * ‖θh n ω - θ0‖) = r n * (c * ‖θh n ω - θ0‖) := by ring
      _ ≤ r n * ‖Ψ' (θh n ω - θ0)‖ :=
          mul_le_mul_of_nonneg_left (hcinv _ (hθ n ω) (hdm.trans_le (min_le_right _ _)))
            hrn.le
  have htri := norm_sub_le (r n • Ψ' (θh n ω - θ0) + r n • (Ψn n ω θ0 - Ψ θ0))
    (r n • (Ψn n ω θ0 - Ψ θ0))
  rw [add_sub_cancel_right] at htri
  have hcK : c * ((c + 2 * M) / c) = c + 2 * M := by field_simp
  have hlt : c * ((c + 2 * M) / c) < c * (r n * ‖θh n ω - θ0‖) :=
    mul_lt_mul_of_pos_left hω hc
  nlinarith

omit [NormedSpace ℝ E] in
/-- **Theorem 3.3.1, first assertion, directional form** (p. 418, generalized). Assume
(3.3.2) `rₙ(Ψₙ − Ψ)(θ̂ₙ) − rₙ(Ψₙ − Ψ)(θ₀) = o_{P*}(1 + rₙ‖θ̂ₙ − θ₀‖)`,
`rₙ(Ψₙ − Ψ)(θ₀) = O_P(1)`, `Ψ(θ) − Ψ(θ₀) − Ψ'(θ − θ₀) = o(‖θ − θ₀‖)` within `Θ`
(`FrechetDirDiff`) for an arbitrary map `Ψ'`, the invertibility bound
`c‖θ − θ₀‖ ≤ ‖Ψ'(θ − θ₀)‖` for `θ ∈ Θ` near `θ₀`, `Ψ(θ₀) = 0`, `Ψₙ(θ̂ₙ) = o_{P*}(rₙ⁻¹)` and
`θ̂ₙ → θ₀` in outer probability. Then `rₙΨ'(θ̂ₙ − θ₀) = −rₙ(Ψₙ − Ψ)(θ₀) + o_{P*}(1)`.

Relative to the book: the derivative need not be linear, continuous or one-to-one on `lin Θ`
(Fréchet differentiability is weakened to the remainder condition within `Θ`); continuous
invertibility is weakened to the lower bound on `Θ − θ₀` near `0`; the weak convergence of
`rₙ(Ψₙ − Ψ)(θ₀)` to a tight limit is weakened to `O_P(1)`, the only property used in the
proof; `F` need not be complete and the rate `√n` is any eventually positive `rₙ`. -/
theorem tendsto_measure_linearization_dirDiff (hr : ∀ᶠ n in atTop, 0 < r n)
    (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε * (1 + r n * ‖θh n ω - θ0‖) <
      ‖r n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0))
    (hZbdd : ∀ γ : ℝ, 0 < γ → ∃ M : ℝ,
      ∀ᶠ n in atTop, μ n {ω | M < ‖r n • (Ψn n ω θ0 - Ψ θ0)‖} ≤ ENNReal.ofReal γ)
    (hfd : FrechetDirDiff Ψ Θ θ0 Ψ')
    (hinv : ∃ c > 0, ∃ ρ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → c * ‖θ - θ0‖ ≤ ‖Ψ' (θ - θ0)‖)
    (hzero : Ψ θ0 = 0)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖r n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • Ψ' (θh n ω - θ0) + r n • (Ψn n ω θ0 - Ψ θ0)‖}) atTop (𝓝 0) := by
  have hbdd := exists_eventually_measure_gt_le_of_frechetDirDiff hr hθ hzero hstoch hZbdd hfd
    hinv hnear hcons
  exact tendsto_measure_linearization_of_remainder hzero hstoch hnear hbdd
    (tendsto_measure_remainder_of_frechetDirDiff hr hθ hfd hcons hbdd)

omit [NormedSpace ℝ E] in
/-- **Theorem 3.3.1, first addendum, directional form** (p. 418): if `rₙ‖θ̂ₙ − θ₀‖ = O_P(1)`
is known, the first assertion holds for any `FrechetDirDiff` derivative `Ψ'`, with no
invertibility and no condition on `rₙ(Ψₙ − Ψ)(θ₀)`. -/
theorem tendsto_measure_linearization_of_bdd_dirDiff (hr : ∀ᶠ n in atTop, 0 < r n)
    (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε * (1 + r n * ‖θh n ω - θ0‖) <
      ‖r n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0))
    (hfd : FrechetDirDiff Ψ Θ θ0 Ψ') (hzero : Ψ θ0 = 0)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖r n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hbdd : ∀ γ : ℝ, 0 < γ → ∃ M : ℝ,
      ∀ᶠ n in atTop, μ n {ω | M < r n * ‖θh n ω - θ0‖} ≤ ENNReal.ofReal γ) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • Ψ' (θh n ω - θ0) + r n • (Ψn n ω θ0 - Ψ θ0)‖}) atTop (𝓝 0) :=
  tendsto_measure_linearization_of_remainder hzero hstoch hnear hbdd
    (tendsto_measure_remainder_of_frechetDirDiff hr hθ hfd hcons hbdd)

/-- **A continuous left inverse on the cone gives invertibility** (the library's own lemma): if
`G` is continuous at `0` and inverts `Ψ'` on the cone `ℝ₊(Θ − θ₀)` in the form
`G(tΨ'(θ − θ₀)) = t(θ − θ₀)` for `θ ∈ Θ`, `t > 0`, then `c‖θ − θ₀‖ ≤ ‖Ψ'(θ − θ₀)‖` for all
`θ ∈ Θ` and some `c > 0`. No homogeneity of `Ψ'` and no value of `G(0)` is needed: if
`‖Ψ'h‖ < (δ/2)‖h‖` with `h = θ − θ₀`, then `G` maps the two points `‖h‖⁻¹Ψ'h` and
`(3‖h‖)⁻¹Ψ'h`, both within `δ` of `0`, to `h/‖h‖` and `h/(3‖h‖)`, at distance `2/3`, contradicting
`|G − G(0)| < 1/3` on the `δ`-ball. For linear `Ψ'` this is the converse of the book's remark
that continuous invertibility gives such a bound. -/
theorem exists_pos_mul_norm_le_of_continuous_leftInverse {G : F → E}
    (hG : ContinuousAt G 0)
    (hGinv : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G (t • Ψ' (θ - θ0)) = t • (θ - θ0)) :
    ∃ c > 0, ∀ θ ∈ Θ, c * ‖θ - θ0‖ ≤ ‖Ψ' (θ - θ0)‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hG (1 / 3) (by norm_num)
  refine ⟨δ / 2, half_pos hδ, fun θ hθ => le_of_not_gt fun hlt => ?_⟩
  have hh : 0 < ‖θ - θ0‖ := by
    rcases (norm_nonneg (θ - θ0)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hlt
      exact absurd hlt (not_lt.2 (norm_nonneg _))
    · exact h0
  have ht : 0 < ‖θ - θ0‖⁻¹ := inv_pos.2 hh
  have hsmall : ∀ s : ℝ, 0 < s → s ≤ 1 →
      dist ((s * ‖θ - θ0‖⁻¹) • (θ - θ0)) (G 0) < 1 / 3 := by
    intro s hs hs1
    rw [← hGinv θ hθ _ (mul_pos hs ht)]
    refine hball ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (mul_pos hs ht).le]
    calc s * ‖θ - θ0‖⁻¹ * ‖Ψ' (θ - θ0)‖ ≤ ‖θ - θ0‖⁻¹ * ‖Ψ' (θ - θ0)‖ := by
          rw [mul_assoc]
          exact mul_le_of_le_one_left (by positivity) hs1
      _ < ‖θ - θ0‖⁻¹ * (δ / 2 * ‖θ - θ0‖) := mul_lt_mul_of_pos_left hlt ht
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have h1 := hsmall 1 one_pos le_rfl
  have h3 := hsmall (1 / 3) (by norm_num) (by norm_num)
  have htri := dist_triangle_right ((1 * ‖θ - θ0‖⁻¹) • (θ - θ0))
    ((1 / 3 * ‖θ - θ0‖⁻¹) • (θ - θ0)) (G 0)
  have hd : dist ((1 * ‖θ - θ0‖⁻¹) • (θ - θ0)) ((1 / 3 * ‖θ - θ0‖⁻¹) • (θ - θ0)) = 2 / 3 := by
    have e : 1 * ‖θ - θ0‖⁻¹ - 1 / 3 * ‖θ - θ0‖⁻¹ = 2 / 3 * ‖θ - θ0‖⁻¹ := by ring
    rw [dist_eq_norm, ← sub_smul, e, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
      inv_mul_cancel₀ hh.ne', mul_one]
  linarith

/-- The cone form of the left-inverse hypothesis from a global left inverse of a positively
homogeneous `Ψ'`: if `Ψ'(th) = tΨ'(h)` for `t > 0` and `G(Ψ'h) = h` for all `h`, then
`G(tΨ'(θ − θ₀)) = t(θ − θ₀)` for all `θ`, `t > 0`. -/
theorem cone_leftInverse_of_leftInverse
    (hhom : ∀ t : ℝ, 0 < t → ∀ h, Ψ' (t • h) = t • Ψ' h) {G : F → E}
    (hGinv : ∀ h, G (Ψ' h) = h) :
    ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G (t • Ψ' (θ - θ0)) = t • (θ - θ0) :=
  fun _ _ t ht => by rw [← hhom t ht, hGinv]

/-- **The weak-convergence step of Theorem 3.3.1, directional form** (p. 419): if `Zₙ ⇝ L`,
`rₙΨ'(θ̂ₙ − θ₀) + Zₙ → 0` in outer probability, `rₙ > 0` eventually, `θ̂ₙ ∈ Θ`, and
`G : F → E` is continuous with `G(tΨ'(θ − θ₀)) = t(θ − θ₀)` for `θ ∈ Θ`, `t > 0` (a left
inverse of `Ψ'` on the cone `ℝ₊(Θ − θ₀)`; no homogeneity of `Ψ'` is needed), then
`rₙ(θ̂ₙ − θ₀) ⇝ L ∘ (z ↦ G(−z))⁻¹`. Lemma 1.10.2 (i) (`weakConvOfOuterProbDistStatement`) is
used twice: once for the `o_{P*}(1)` perturbation and once to pass from
`G(rₙΨ'(θ̂ₙ − θ₀))` to `rₙ(θ̂ₙ − θ₀)`, which agree for all large `n`. -/
theorem weakConv_of_linearization_dirDiff [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]
    [BorelSpace F] [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n, Ω n → F} {LZ : Measure F}
    (hr : ∀ᶠ n in atTop, 0 < r n) (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hZ : WeakConv μ Z atTop LZ) {G : F → E} (hG : Continuous G)
    (hGinv : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G (t • Ψ' (θ - θ0)) = t • (θ - θ0))
    (hlin : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • Ψ' (θh n ω - θ0) + Z n ω‖}) atTop (𝓝 0)) :
    WeakConv μ (fun n ω => r n • (θh n ω - θ0)) atTop (LZ.map fun z => G (-z)) := by
  have := hZ.isProbabilityMeasure
  have hneg := hZ.map continuous_neg
  have : IsProbabilityMeasure (LZ.map Neg.neg) :=
    inferInstance
  have h1 : WeakConv μ (fun n ω => r n • Ψ' (θh n ω - θ0)) atTop (LZ.map Neg.neg) := by
    refine weakConvOfOuterProbDistStatement μ atTop _ _ _ hneg fun ε hε => ?_
    have hd : ∀ n ω, dist (-Z n ω) (r n • Ψ' (θh n ω - θ0)) =
        ‖r n • Ψ' (θh n ω - θ0) + Z n ω‖ := by
      intro n ω
      rw [dist_comm, dist_eq_norm, sub_neg_eq_add]
    simp_rw [hd]
    exact hlin ε hε
  have h2 : WeakConv μ (fun n ω => G (r n • Ψ' (θh n ω - θ0))) atTop
      (LZ.map fun z => G (-z)) := by
    have h2 := h1.map hG
    rwa [Measure.map_map hG.measurable continuous_neg.measurable] at h2
  refine weakConvOfOuterProbDistStatement μ atTop _ _ (LZ.map fun z => G (-z)) h2
    fun ε hε => tendsto_const_nhds.congr' ?_
  filter_upwards [hr] with n hrn
  have hempty : {ω | ε < dist (G (r n • Ψ' (θh n ω - θ0))) (r n • (θh n ω - θ0))} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    rw [hGinv _ (hθ n ω) _ hrn, dist_self]
    exact hε.le
  rw [hempty, measure_empty]

/-- **Theorem 3.3.1, second assertion, directional form** (p. 418, generalized): under the
hypotheses of `tendsto_measure_linearization_dirDiff`, but with `rₙ(Ψₙ − Ψ)(θ₀) ⇝ Z` (any Borel
probability law; tightness is not used) and a continuous `G : F → E` inverting `Ψ'` on the cone
`ℝ₊(Θ − θ₀)` (`G(tΨ'(θ − θ₀)) = t(θ − θ₀)` for `θ ∈ Θ`, `t > 0`), one has
`rₙ(θ̂ₙ − θ₀) ⇝ G(−Z)`. No separate invertibility or homogeneity hypothesis is needed: the bound
`c‖θ − θ₀‖ ≤ ‖Ψ'(θ − θ₀)‖` on `Θ` follows from `G`
(`exists_pos_mul_norm_le_of_continuous_leftInverse`). For a global left inverse of a positively
homogeneous `Ψ'` use `cone_leftInverse_of_leftInverse`. For linear `Ψ'` this is the book's
`rₙ(θ̂ₙ − θ₀) ⇝ −Ψ̇⁻¹Z` (`weakConv_of_hasFDerivWithinAt`); here `Ψ'` may be nonlinear (a
kinked estimating equation, `frechetDirDiff_two_mul_add_abs`), and the limit is then in general
non-Gaussian even for Gaussian `Z`.

The limit does not depend on the choice of `G` (not formalized): `−rₙ(Ψₙ − Ψ)(θ₀)` is within
`o_{P*}(1)` of `rₙΨ'(θ̂ₙ − θ₀) ∈ Ψ'(C)` for the cone `C = ℝ₊(Θ − θ₀)` (when `Ψ'` is positively
homogeneous), so by the portmanteau theorem the law of `−Z` sits on `closure (Ψ'(C))`, where
`G` is determined by continuity from its values on `Ψ'(C)`. -/
theorem weakConv_dirDiff [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [∀ n, IsProbabilityMeasure (μ n)] {LZ : Measure F}
    (hr : ∀ᶠ n in atTop, 0 < r n) (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε * (1 + r n * ‖θh n ω - θ0‖) <
      ‖r n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0))
    (hZ : WeakConv μ (fun n ω => r n • (Ψn n ω θ0 - Ψ θ0)) atTop LZ)
    (hfd : FrechetDirDiff Ψ Θ θ0 Ψ') {G : F → E} (hG : Continuous G)
    (hGinv : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G (t • Ψ' (θ - θ0)) = t • (θ - θ0))
    (hzero : Ψ θ0 = 0)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖r n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0)) :
    WeakConv μ (fun n ω => r n • (θh n ω - θ0)) atTop (LZ.map fun z => G (-z)) := by
  have := hZ.isProbabilityMeasure
  obtain ⟨c, hc, hcinv⟩ := exists_pos_mul_norm_le_of_continuous_leftInverse hG.continuousAt hGinv
  exact weakConv_of_linearization_dirDiff hr hθ hZ hG hGinv
    (tendsto_measure_linearization_dirDiff hr hθ hstoch
      (fun _ hγ => hZ.exists_eventually_measure_norm_gt_le hγ) hfd
      ⟨c, hc, 1, one_pos, fun θ hθ' _ => hcinv θ hθ'⟩ hzero hnear hcons)

/-- `rₙ‖θ̂ₙ − θ₀‖ = O_P(1)` when `rₙ(θ̂ₙ − θ₀)` is asymptotically tight and `rₙ > 0`
eventually. -/
theorem exists_eventually_measure_gt_le_of_asymptoticallyTight (hr : ∀ᶠ n in atTop, 0 < r n)
    (htight : AsymptoticallyTight μ (fun n ω => r n • (θh n ω - θ0)) atTop) :
    ∀ γ : ℝ, 0 < γ → ∃ M : ℝ,
      ∀ᶠ n in atTop, μ n {ω | M < r n * ‖θh n ω - θ0‖} ≤ ENNReal.ofReal γ := by
  intro γ hγ
  obtain ⟨M, hM⟩ := htight.exists_eventually_measure_norm_gt_le hγ
  refine ⟨M, ?_⟩
  filter_upwards [hM, hr] with n hn hrn
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  change M < r n * ‖θh n ω - θ0‖ at hω
  show M < ‖r n • (θh n ω - θ0)‖
  rwa [norm_smul, Real.norm_of_nonneg hrn.le]

/-- **The differentiability remainder under Hadamard directional differentiability**
(Theorem 3.3.1, last sentence, p. 418, generalized): if `Ψ` is Hadamard directionally
differentiable at `θ₀` along `Θ` tangentially to `E` with a (possibly nonlinear, continuous)
derivative `Ψ'` (`HadamardDirDiff Ψ Θ θ₀ univ Ψ'`), `Ψ'` is positively homogeneous on the cone
`ℝ₊(Θ − θ₀)` (`Ψ'(t(θ − θ₀)) = tΨ'(θ − θ₀)` for `θ ∈ Θ`, `t > 0`), `rₙ → ∞` and
`rₙ(θ̂ₙ − θ₀)` is asymptotically tight, then
`rₙ(Ψ(θ̂ₙ) − Ψ(θ₀)) − rₙΨ'(θ̂ₙ − θ₀) → 0` in outer probability. The compactness argument is
that of `HadamardDirDiff.tendsto_measure_remainder` (Fang and Santos (2019)), with asymptotic
tightness in place of weak convergence. Positive homogeneity is assumed separately because
`HadamardDirDiff.map_smul_of_pos` needs `θ₀ + th ∈ Θ` for small `t > 0`, which is not
assumed. Tangency to a smaller set `D₀` is not formalized: the compact sets of the tightness
hypothesis would have to lie in `D₀`. -/
theorem tendsto_measure_remainder_of_hadamardDirDiff (hHad : HadamardDirDiff Ψ Θ θ0 univ Ψ')
    (hhom : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → Ψ' (t • (θ - θ0)) = t • Ψ' (θ - θ0))
    (hrt : Tendsto r atTop atTop) (hθ : ∀ n ω, θh n ω ∈ Θ)
    (htight : AsymptoticallyTight μ (fun n ω => r n • (θh n ω - θ0)) atTop) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (Ψ (θh n ω) - Ψ θ0) - r n • Ψ' (θh n ω - θ0)‖}) atTop (𝓝 0) := by
  intro ε hε
  rw [tendsto_zero_iff_eventually_le_ofReal]
  intro γ hγ
  obtain ⟨K, hK, hKV⟩ := htight (γ / 2) (half_pos hγ)
  obtain ⟨δ, hδ, hev⟩ := hHad.exists_eventually_dist_lt (continuousOn_univ.1 hHad.continuousOn)
    hrt hK (subset_univ K) continuous_id hε
  have hlt : ENNReal.ofReal (γ / 2) < ENNReal.ofReal γ :=
    (ENNReal.ofReal_lt_ofReal_iff hγ).2 (half_lt_self hγ)
  filter_upwards [hev, eventually_lt_of_limsup_lt ((hKV δ hδ).trans_lt hlt),
    hrt.eventually_gt_atTop 0] with n hn hprob hrn
  refine le_trans (measure_mono ?_) hprob.le
  intro ω hω
  change ε < ‖r n • (Ψ (θh n ω) - Ψ θ0) -
    r n • Ψ' (θh n ω - θ0)‖ at hω
  show r n • (θh n ω - θ0) ∉ thickening δ K
  intro hZ
  have hrep : θ0 + (r n)⁻¹ • (r n • (θh n ω - θ0)) = θh n ω := by
    rw [inv_smul_smul₀ hrn.ne', add_sub_cancel]
  have := hn _ (by rw [hrep]; exact hθ n ω) hZ
  rw [hrep, dist_eq_norm, id, id, hhom _ (hθ n ω) _ hrn] at this
  exact (lt_asymm this hω).elim

/-- **Theorem 3.3.1, second addendum, first assertion, directional form** (p. 418): if
`rₙ(θ̂ₙ − θ₀)` is asymptotically tight, Hadamard directional differentiability of `Ψ` with a
(possibly nonlinear) derivative, positively homogeneous on `ℝ₊(Θ − θ₀)`, suffices; no
invertibility is needed. -/
theorem tendsto_measure_linearization_of_hadamardDirDiff
    (hHad : HadamardDirDiff Ψ Θ θ0 univ Ψ')
    (hhom : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → Ψ' (t • (θ - θ0)) = t • Ψ' (θ - θ0))
    (hrt : Tendsto r atTop atTop) (hθ : ∀ n ω, θh n ω ∈ Θ)
    (htight : AsymptoticallyTight μ (fun n ω => r n • (θh n ω - θ0)) atTop)
    (hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε * (1 + r n * ‖θh n ω - θ0‖) <
      ‖r n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0))
    (hzero : Ψ θ0 = 0)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖r n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • Ψ' (θh n ω - θ0) + r n • (Ψn n ω θ0 - Ψ θ0)‖}) atTop (𝓝 0) :=
  tendsto_measure_linearization_of_remainder hzero hstoch hnear
    (exists_eventually_measure_gt_le_of_asymptoticallyTight (hrt.eventually_gt_atTop 0)
      htight)
    (tendsto_measure_remainder_of_hadamardDirDiff hHad hhom hrt hθ htight)

/-- **Theorem 3.3.1, second addendum, second assertion, directional form** (p. 418): with
`rₙ(θ̂ₙ − θ₀)` asymptotically tight, `Ψ` Hadamard directionally differentiable with a derivative
`Ψ'` positively homogeneous on `ℝ₊(Θ − θ₀)` and `G` continuous with `G(tΨ'(θ − θ₀)) = t(θ − θ₀)`
for `θ ∈ Θ`, `t > 0`, one has `rₙ(θ̂ₙ − θ₀) ⇝ G(−Z)`. -/
theorem weakConv_of_hadamardDirDiff [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]
    [BorelSpace F] [∀ n, IsProbabilityMeasure (μ n)] {LZ : Measure F}
    (hHad : HadamardDirDiff Ψ Θ θ0 univ Ψ')
    (hhom : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → Ψ' (t • (θ - θ0)) = t • Ψ' (θ - θ0))
    (hrt : Tendsto r atTop atTop) (hθ : ∀ n ω, θh n ω ∈ Θ)
    (htight : AsymptoticallyTight μ (fun n ω => r n • (θh n ω - θ0)) atTop)
    (hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε * (1 + r n * ‖θh n ω - θ0‖) <
      ‖r n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0))
    (hZ : WeakConv μ (fun n ω => r n • (Ψn n ω θ0 - Ψ θ0)) atTop LZ)
    {G : F → E} (hG : Continuous G)
    (hGinv : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G (t • Ψ' (θ - θ0)) = t • (θ - θ0))
    (hzero : Ψ θ0 = 0)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖r n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0)) :
    WeakConv μ (fun n ω => r n • (θh n ω - θ0)) atTop (LZ.map fun z => G (-z)) :=
  weakConv_of_linearization_dirDiff (hrt.eventually_gt_atTop 0) hθ hZ hG hGinv
    (tendsto_measure_linearization_of_hadamardDirDiff hHad hhom hrt hθ htight hstoch hzero
      hnear)

/-- **A kinked estimating equation** (the library's own non-vacuity example for the directional
form): `Ψ(θ) = 2θ + |θ|` on `ℝ` is not differentiable at its zero `θ₀ = 0`, so the book's
Theorem 3.3.1 does not apply, but it satisfies `FrechetDirDiff` on all of `ℝ` with the nonlinear
derivative `Ψ'(h) = 2h + |h|`, which is positively homogeneous and has the continuous left
inverse `G(z) = min(z, z/3)`; in particular `G` inverts `Ψ'` on the cone in the form used by
`weakConv_dirDiff` (`G(tΨ'(θ − 0)) = t(θ − 0)` for `t > 0`). Thus `weakConv_dirDiff` applies
(with `G`, giving the limit `min(−Z, −Z/3)`). -/
theorem frechetDirDiff_two_mul_add_abs :
    FrechetDirDiff (fun θ : ℝ => 2 * θ + |θ|) univ 0 (fun h => 2 * h + |h|) ∧
    (∀ t : ℝ, 0 < t → ∀ h : ℝ, 2 * (t • h) + |t • h| = t • (2 * h + |h|)) ∧
    Continuous (fun z : ℝ => min z (z / 3)) ∧
    (∀ h : ℝ, min (2 * h + |h|) ((2 * h + |h|) / 3) = h) ∧
    (∀ θ ∈ (univ : Set ℝ), ∀ t : ℝ, 0 < t →
      min (t • (2 * (θ - 0) + |θ - 0|)) (t • (2 * (θ - 0) + |θ - 0|) / 3) = t • (θ - 0)) ∧
    ¬ DifferentiableAt ℝ (fun θ : ℝ => 2 * θ + |θ|) 0 := by
  refine ⟨fun η hη => ⟨1, one_pos, fun θ _ _ => ?_⟩, fun t ht h => ?_,
    continuous_id.min (continuous_id.div_const 3), fun h => ?_, fun θ _ t ht => ?_,
    fun hd => ?_⟩
  · simp only [mul_zero, abs_zero, add_zero, sub_zero, sub_self, norm_zero]
    positivity
  · rw [smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos ht]
    ring
  · rcases le_or_gt 0 h with h0 | h0
    · rw [abs_of_nonneg h0, min_eq_right (by linarith)]
      ring
    · rw [abs_of_neg h0, min_eq_left (by linarith)]
      ring
  · simp only [sub_zero, smul_eq_mul]
    rcases le_or_gt 0 θ with h0 | h0
    · rw [abs_of_nonneg h0, min_eq_right (by nlinarith)]
      ring
    · rw [abs_of_neg h0, min_eq_left (by nlinarith)]
      ring
  · have h2 : DifferentiableAt ℝ (fun θ : ℝ => 2 * θ) 0 :=
      (differentiableAt_id.const_mul 2)
    have h3 := hd.sub h2
    have h4 : ((fun θ : ℝ => 2 * θ + |θ|) - fun θ : ℝ => 2 * θ) = abs := by
      funext θ
      simp
    rw [h4] at h3
    exact not_differentiableAt_abs_zero h3

end Directional

/-! ### Theorem 3.3.1: Fréchet-differentiable (linear) form -/

section Abstract

variable {E : Type*} {F : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : ℕ → Type v} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {Θ : Set E} {θ0 : E} {Ψn : ∀ n, Ω n → E → F} {Ψ : E → F} {Ψ' : E →L[ℝ] F} {r : ℕ → ℝ}
  {θh : ∀ n, Ω n → E}

/-- Fréchet differentiability of `Ψ` at `θ₀` within `Θ` (p. 418) in `ε`–`δ` form
(`frechetDirDiff_of_hasFDerivWithinAt`). -/
theorem exists_remainder_le (hdiff : HasFDerivWithinAt Ψ Ψ' Θ θ0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < δ → ‖Ψ θ - Ψ θ0 - Ψ' (θ - θ0)‖ ≤ η * ‖θ - θ0‖ :=
  frechetDirDiff_of_hasFDerivWithinAt hdiff η hη

/-- **The differentiability remainder is negligible** (proof of Theorem 3.3.1, p. 419): if `Ψ`
is Fréchet differentiable at `θ₀` within `Θ`, `θ̂ₙ → θ₀` in outer probability and
`rₙ‖θ̂ₙ − θ₀‖ = O_P(1)`, then `rₙ(Ψ(θ̂ₙ) − Ψ(θ₀)) − rₙΨ̇(θ̂ₙ − θ₀) → 0` in outer probability.
Corollary of `tendsto_measure_remainder_of_frechetDirDiff`. -/
theorem tendsto_measure_remainder_of_hasFDerivWithinAt (hr : ∀ᶠ n in atTop, 0 < r n)
    (hθ : ∀ n ω, θh n ω ∈ Θ) (hdiff : HasFDerivWithinAt Ψ Ψ' Θ θ0)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hbdd : ∀ γ : ℝ, 0 < γ → ∃ M : ℝ,
      ∀ᶠ n in atTop, μ n {ω | M < r n * ‖θh n ω - θ0‖} ≤ ENNReal.ofReal γ) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (Ψ (θh n ω) - Ψ θ0) - r n • Ψ' (θh n ω - θ0)‖}) atTop (𝓝 0) :=
  tendsto_measure_remainder_of_frechetDirDiff hr hθ (frechetDirDiff_of_hasFDerivWithinAt hdiff)
    hcons hbdd

/-- **Boundedness of `rₙ‖θ̂ₙ − θ₀‖`** (proof of Theorem 3.3.1, p. 418): under the hypotheses
of the theorem, continuous invertibility in the form `c‖h‖ ≤ ‖Ψ̇h‖` gives
`rₙ‖θ̂ₙ − θ₀‖(c + o_P(1)) ≤ O_P(1) + o_P(1 + rₙ‖θ̂ₙ − θ₀‖)`, hence `rₙ‖θ̂ₙ − θ₀‖ = O_P(1)`.
Corollary of `exists_eventually_measure_gt_le_of_frechetDirDiff`. -/
theorem exists_eventually_measure_gt_le_of_invertible (hr : ∀ᶠ n in atTop, 0 < r n)
    (hθ : ∀ n ω, θh n ω ∈ Θ) (hzero : Ψ θ0 = 0)
    (hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε * (1 + r n * ‖θh n ω - θ0‖) <
      ‖r n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0))
    (hZbdd : ∀ γ : ℝ, 0 < γ → ∃ M : ℝ,
      ∀ᶠ n in atTop, μ n {ω | M < ‖r n • (Ψn n ω θ0 - Ψ θ0)‖} ≤ ENNReal.ofReal γ)
    (hdiff : HasFDerivWithinAt Ψ Ψ' Θ θ0) (hinv : ∃ c > 0, ∀ h, c * ‖h‖ ≤ ‖Ψ' h‖)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖r n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0)) :
    ∀ γ : ℝ, 0 < γ → ∃ M : ℝ,
      ∀ᶠ n in atTop, μ n {ω | M < r n * ‖θh n ω - θ0‖} ≤ ENNReal.ofReal γ := by
  obtain ⟨c, hc, hcinv⟩ := hinv
  exact exists_eventually_measure_gt_le_of_frechetDirDiff hr hθ hzero hstoch hZbdd
    (frechetDirDiff_of_hasFDerivWithinAt hdiff) ⟨c, hc, 1, one_pos, fun _ _ _ => hcinv _⟩
    hnear hcons

/-- **Theorem 3.3.1, first assertion** (p. 418). Let `Ψₙ` be random maps and `Ψ` a fixed map
from `Θ ⊆ E` into a normed space `F`, with
(3.3.2) `rₙ(Ψₙ − Ψ)(θ̂ₙ) − rₙ(Ψₙ − Ψ)(θ₀) = o_{P*}(1 + rₙ‖θ̂ₙ − θ₀‖)`,
`rₙ(Ψₙ − Ψ)(θ₀) = O_P(1)`, `Ψ` Fréchet differentiable at `θ₀` within `Θ` with continuously
invertible derivative `Ψ̇` (`c‖h‖ ≤ ‖Ψ̇h‖`), `Ψ(θ₀) = 0`, `Ψₙ(θ̂ₙ) = o_{P*}(rₙ⁻¹)` and
`θ̂ₙ → θ₀` in outer probability. Then `rₙΨ̇(θ̂ₙ − θ₀) = −rₙ(Ψₙ − Ψ)(θ₀) + o_{P*}(1)`. The book
has `rₙ = √n` and assumes `√n(Ψₙ − Ψ)(θ₀) ⇝ Z` tight; only the consequence `O_P(1)` is used
(from weak convergence to any finite Borel law: `WeakConv.exists_eventually_measure_norm_gt_le`).
Corollary of `tendsto_measure_linearization_dirDiff`, which also drops linearity of `Ψ̇`. -/
theorem tendsto_measure_linearization
    (hr : ∀ᶠ n in atTop, 0 < r n) (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε * (1 + r n * ‖θh n ω - θ0‖) <
      ‖r n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0))
    (hZbdd : ∀ γ : ℝ, 0 < γ → ∃ M : ℝ,
      ∀ᶠ n in atTop, μ n {ω | M < ‖r n • (Ψn n ω θ0 - Ψ θ0)‖} ≤ ENNReal.ofReal γ)
    (hdiff : HasFDerivWithinAt Ψ Ψ' Θ θ0) (hinv : ∃ c > 0, ∀ h, c * ‖h‖ ≤ ‖Ψ' h‖)
    (hzero : Ψ θ0 = 0)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖r n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • Ψ' (θh n ω - θ0) + r n • (Ψn n ω θ0 - Ψ θ0)‖}) atTop (𝓝 0) := by
  obtain ⟨c, hc, hcinv⟩ := hinv
  exact tendsto_measure_linearization_dirDiff hr hθ hstoch hZbdd
    (frechetDirDiff_of_hasFDerivWithinAt hdiff) ⟨c, hc, 1, one_pos, fun _ _ _ => hcinv _⟩
    hzero hnear hcons

/-- **Theorem 3.3.1, first addendum** (p. 418): if `rₙ‖θ̂ₙ − θ₀‖` is known to be bounded in
outer probability, the first assertion holds without continuous invertibility of `Ψ̇` (and
without the weak convergence of `rₙ(Ψₙ − Ψ)(θ₀)`). For the real sequence `rₙ‖θ̂ₙ − θ₀‖`, the
`O_P(1)` hypothesis `hbdd` is equivalent to the book's asymptotic tightness (compact sets of
`ℝ` are the bounded closed ones); the equivalence itself is not formalized. Corollary of
`tendsto_measure_linearization_of_bdd_dirDiff`. -/
theorem tendsto_measure_linearization_of_bdd (hr : ∀ᶠ n in atTop, 0 < r n)
    (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε * (1 + r n * ‖θh n ω - θ0‖) <
      ‖r n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0))
    (hdiff : HasFDerivWithinAt Ψ Ψ' Θ θ0) (hzero : Ψ θ0 = 0)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖r n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hbdd : ∀ γ : ℝ, 0 < γ → ∃ M : ℝ,
      ∀ᶠ n in atTop, μ n {ω | M < r n * ‖θh n ω - θ0‖} ≤ ENNReal.ofReal γ) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • Ψ' (θh n ω - θ0) + r n • (Ψn n ω θ0 - Ψ θ0)‖}) atTop (𝓝 0) :=
  tendsto_measure_linearization_of_bdd_dirDiff hr hθ hstoch
    (frechetDirDiff_of_hasFDerivWithinAt hdiff) hzero hnear hcons hbdd

/-- **The weak-convergence step of Theorem 3.3.1** (p. 419, "the continuity of `Ψ̇⁻¹` and the
continuous mapping theorem"): if `Zₙ ⇝ L`, `rₙΨ̇(θ̂ₙ − θ₀) + Zₙ → 0` in outer probability and
`G : F → E` is continuous with `G(Ψ̇h) = h`, then `rₙ(θ̂ₙ − θ₀) ⇝ L ∘ (z ↦ G(−z))⁻¹`. Uses
Lemma 1.10.2 (i) (`weakConvOfOuterProbDistStatement`) and `WeakConv.map` (Theorem 1.3.6 for
continuous maps). For linear `Ψ̇` no sign condition on `rₙ` is needed; the directional form is
`weakConv_of_linearization_dirDiff`. -/
theorem weakConv_of_linearization [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]
    [BorelSpace F]
    [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n, Ω n → F} {LZ : Measure F}
    (hZ : WeakConv μ Z atTop LZ) {G : F → E} (hG : Continuous G)
    (hGinv : ∀ h, G (Ψ' h) = h)
    (hlin : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • Ψ' (θh n ω - θ0) + Z n ω‖}) atTop (𝓝 0)) :
    WeakConv μ (fun n ω => r n • (θh n ω - θ0)) atTop (LZ.map fun z => G (-z)) := by
  have := hZ.isProbabilityMeasure
  have hneg := hZ.map continuous_neg
  have : IsProbabilityMeasure (LZ.map Neg.neg) :=
    inferInstance
  have h1 : WeakConv μ (fun n ω => r n • Ψ' (θh n ω - θ0)) atTop (LZ.map Neg.neg) := by
    refine weakConvOfOuterProbDistStatement μ atTop _ _ _ hneg fun ε hε => ?_
    have hd : ∀ n ω, dist (-Z n ω) (r n • Ψ' (θh n ω - θ0)) =
        ‖r n • Ψ' (θh n ω - θ0) + Z n ω‖ := by
      intro n ω
      rw [dist_comm, dist_eq_norm, sub_neg_eq_add]
    simp_rw [hd]
    exact hlin ε hε
  have h2 := h1.map hG
  have hfun : (fun n ω => G (r n • Ψ' (θh n ω - θ0))) = fun n ω => r n • (θh n ω - θ0) := by
    funext n ω
    rw [← map_smul, hGinv]
  rw [hfun, Measure.map_map hG.measurable continuous_neg.measurable] at h2
  exact h2

/-- **Theorem 3.3.1, second assertion** (p. 418): under the hypotheses of
`tendsto_measure_linearization`, with `rₙ(Ψₙ − Ψ)(θ₀) ⇝ Z`, `rₙ(θ̂ₙ − θ₀) ⇝ −Ψ̇⁻¹Z`. The
continuous inverse is encoded as a continuous map `G : F → E` (not necessarily linear) with
`G(Ψ̇h) = h` for all `h`, and the limit law is the image of the law of `Z` under `z ↦ G(−z)`.
This is the library's encoding: the book's `Ψ̇⁻¹` is defined and continuous on the closure of
the range of `Ψ̇`; that a continuous extension `G` to all of `F` exists follows, when `E` is
complete, from Dugundji's extension theorem, which is outside the book
(`exists_continuous_extension_of_isClosed` proves it for maps defined on a closed set). When
`Ψ̇` has a continuous linear left inverse (for instance `E` finite-dimensional,
`exists_continuousLinearMap_leftInverse`), take `G` to be it. The weak-convergence step uses
Lemma 1.10.2 (i) (`weakConvOfOuterProbDistStatement`). Tightness of the law of `Z` is not used.
The book's continuous invertibility `c‖h‖ ≤ ‖Ψ̇h‖` is not a hypothesis: it follows from `G`
(`exists_pos_mul_norm_le_of_continuous_leftInverse`). The directional form, with nonlinear
`Ψ̇`, is `weakConv_dirDiff`.

The limit does not depend on the choice of `G`: `−rₙ(Ψₙ − Ψ)(θ₀)` is within `o_{P*}(1)` of
`rₙΨ̇(θ̂ₙ − θ₀) ∈ range Ψ̇`, so by the portmanteau theorem the law `LZ` is concentrated on the
closed set `−closure (range Ψ̇) = closure (range Ψ̇)`, where every continuous `G` with
`G ∘ Ψ̇ = id` agrees with the book's (continuously extended) `Ψ̇⁻¹`. This support statement is
not formalized. -/
theorem weakConv_of_hasFDerivWithinAt [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]
    [BorelSpace F]
    [∀ n, IsProbabilityMeasure (μ n)] {LZ : Measure F}
    (hr : ∀ᶠ n in atTop, 0 < r n) (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε * (1 + r n * ‖θh n ω - θ0‖) <
      ‖r n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0))
    (hZ : WeakConv μ (fun n ω => r n • (Ψn n ω θ0 - Ψ θ0)) atTop LZ)
    (hdiff : HasFDerivWithinAt Ψ Ψ' Θ θ0)
    {G : F → E} (hG : Continuous G) (hGinv : ∀ h, G (Ψ' h) = h)
    (hzero : Ψ θ0 = 0)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖r n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0)) :
    WeakConv μ (fun n ω => r n • (θh n ω - θ0)) atTop (LZ.map fun z => G (-z)) := by
  have := hZ.isProbabilityMeasure
  have hGinv' : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G (t • Ψ' (θ - θ0)) = t • (θ - θ0) :=
    fun _ _ t _ => by rw [← map_smul, hGinv]
  obtain ⟨c, hc, hcinv⟩ := exists_pos_mul_norm_le_of_continuous_leftInverse
    (Θ := Θ) (θ0 := θ0) (Ψ' := Ψ') hG.continuousAt hGinv'
  exact weakConv_of_linearization hZ hG hGinv
    (tendsto_measure_linearization_dirDiff hr hθ hstoch
      (fun _ hγ => hZ.exists_eventually_measure_norm_gt_le hγ)
      (frechetDirDiff_of_hasFDerivWithinAt hdiff) ⟨c, hc, 1, one_pos, fun θ hθ' _ => hcinv θ hθ'⟩
      hzero hnear hcons)

end Abstract


/-! ### Theorem 3.3.1: the Hadamard addendum and the inverse -/

section Hadamard

variable {E : Type*} {F : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : ℕ → Type v} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {Θ : Set E} {θ0 : E} {Ψn : ∀ n, Ω n → E → F} {Ψ : E → F} {Ψ' : E →L[ℝ] F} {r : ℕ → ℝ}
  {θh : ∀ n, Ω n → E}

/-- Hadamard differentiability (Fang and Santos's Definition 2.1 (i), `HadamardDiff`) implies
Hadamard directional differentiability (`HadamardDirDiff`), with the same derivative. -/
theorem hadamardDirDiff_of_hadamardDiff {φ : E → F} {Dφ : Set E} {θ : E} {D₀ : Set E}
    {φ' : E → F} (h : HadamardDiff φ Dφ θ D₀ φ') : HadamardDirDiff φ Dφ θ D₀ φ' :=
  ⟨h.continuousOn, fun t k k₀ hk₀ ht ht0 hk hD =>
    h.tendsto t k k₀ hk₀ (fun n => (ht n).ne') ht0 hk hD⟩

/-- **The differentiability remainder under Hadamard differentiability** (Theorem 3.3.1, last
sentence, p. 418): if `Ψ` is Hadamard directionally differentiable at `θ₀` along `Θ`
(tangentially to all of `E`) with the continuous linear derivative `Ψ̇`, `rₙ → ∞` and
`rₙ(θ̂ₙ − θ₀)` is asymptotically tight, then `rₙ(Ψ(θ̂ₙ) − Ψ(θ₀)) − rₙΨ̇(θ̂ₙ − θ₀) → 0` in outer
probability. Corollary of `tendsto_measure_remainder_of_hadamardDirDiff`. -/
theorem tendsto_measure_remainder_of_hadamard (hHad : HadamardDirDiff Ψ Θ θ0 univ Ψ')
    (hrt : Tendsto r atTop atTop) (hθ : ∀ n ω, θh n ω ∈ Θ)
    (htight : AsymptoticallyTight μ (fun n ω => r n • (θh n ω - θ0)) atTop) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (Ψ (θh n ω) - Ψ θ0) - r n • Ψ' (θh n ω - θ0)‖}) atTop (𝓝 0) :=
  tendsto_measure_remainder_of_hadamardDirDiff hHad (fun _ _ t _ => map_smul Ψ' t _) hrt hθ
    htight

/-- **Theorem 3.3.1, second addendum, first assertion** (p. 418): if `rₙ(θ̂ₙ − θ₀)` is known to
be asymptotically tight, Hadamard differentiability of `Ψ` suffices (no continuous
invertibility is needed for this assertion). The book has `rₙ = √n`. Corollary of
`tendsto_measure_linearization_of_hadamardDirDiff` (nonlinear derivatives). -/
theorem tendsto_measure_linearization_of_hadamard (hHad : HadamardDirDiff Ψ Θ θ0 univ Ψ')
    (hrt : Tendsto r atTop atTop) (hθ : ∀ n ω, θh n ω ∈ Θ)
    (htight : AsymptoticallyTight μ (fun n ω => r n • (θh n ω - θ0)) atTop)
    (hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε * (1 + r n * ‖θh n ω - θ0‖) <
      ‖r n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0))
    (hzero : Ψ θ0 = 0)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖r n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • Ψ' (θh n ω - θ0) + r n • (Ψn n ω θ0 - Ψ θ0)‖}) atTop (𝓝 0) :=
  tendsto_measure_linearization_of_hadamardDirDiff hHad (fun _ _ t _ => map_smul Ψ' t _) hrt
    hθ htight hstoch hzero hnear

/-- **Theorem 3.3.1, second addendum, second assertion** (p. 418): with `rₙ(θ̂ₙ − θ₀)`
asymptotically tight and `Ψ` Hadamard differentiable, `rₙ(θ̂ₙ − θ₀) ⇝ −Ψ̇⁻¹Z`, the continuous
inverse being encoded by `G` as in `weakConv_of_hasFDerivWithinAt`. The directional form is
`weakConv_of_hadamardDirDiff`. -/
theorem weakConv_of_hadamard [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]
    [BorelSpace F]
    [∀ n, IsProbabilityMeasure (μ n)] {LZ : Measure F}
    (hHad : HadamardDirDiff Ψ Θ θ0 univ Ψ') (hrt : Tendsto r atTop atTop)
    (hθ : ∀ n ω, θh n ω ∈ Θ)
    (htight : AsymptoticallyTight μ (fun n ω => r n • (θh n ω - θ0)) atTop)
    (hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε * (1 + r n * ‖θh n ω - θ0‖) <
      ‖r n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0))
    (hZ : WeakConv μ (fun n ω => r n • (Ψn n ω θ0 - Ψ θ0)) atTop LZ)
    {G : F → E} (hG : Continuous G) (hGinv : ∀ h, G (Ψ' h) = h)
    (hzero : Ψ θ0 = 0)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖r n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0)) :
    WeakConv μ (fun n ω => r n • (θh n ω - θ0)) atTop (LZ.map fun z => G (-z)) :=
  weakConv_of_linearization hZ hG hGinv
    (tendsto_measure_linearization_of_hadamard hHad hrt hθ htight hstoch hzero hnear)

/-- **The asymptotic linear representation** `rₙ(θ̂ₙ − θ₀) = −Ψ̇⁻¹ rₙ(Ψₙ − Ψ)(θ₀) + o_{P*}(1)`
(the form (3.3.6), p. 420, of the first assertion of Theorem 3.3.1), for a `K`-Lipschitz left
inverse `G` of `Ψ̇` (for instance a continuous linear one): it follows from
`rₙΨ̇(θ̂ₙ − θ₀) + Zₙ → 0` in outer probability. Such a `G` exists when `E` is
finite-dimensional (`exists_continuousLinearMap_leftInverse`); in general a linear or Lipschitz
left inverse on all of `F` need not exist (the range of `Ψ̇` may be uncomplemented). -/
theorem tendsto_measure_sub_leftInverse {Z : ∀ n, Ω n → F} {G : F → E} {K : NNReal}
    (hG : LipschitzWith K G) (hGinv : ∀ h, G (Ψ' h) = h)
    (hlin : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • Ψ' (θh n ω - θ0) + Z n ω‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (θh n ω - θ0) - G (-Z n ω)‖}) atTop (𝓝 0) := by
  intro ε hε
  have hK : (0 : ℝ) < K + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hlin (ε / (K + 1)) (div_pos hε hK)) (fun _ => zero_le) fun n => measure_mono ?_
  intro ω (hω : ε < ‖r n • (θh n ω - θ0) - G (-Z n ω)‖)
  show ε / (K + 1) < ‖r n • Ψ' (θh n ω - θ0) + Z n ω‖
  by_contra hle
  push Not at hle
  have h1 : r n • (θh n ω - θ0) = G (r n • Ψ' (θh n ω - θ0)) := by
    rw [← map_smul, hGinv]
  have h2 := hG.dist_le_mul (r n • Ψ' (θh n ω - θ0)) (-Z n ω)
  rw [← h1, dist_eq_norm, dist_eq_norm, sub_neg_eq_add] at h2
  have h3 : (K : ℝ) * ‖r n • Ψ' (θh n ω - θ0) + Z n ω‖ ≤ K * (ε / (K + 1)) :=
    mul_le_mul_of_nonneg_left hle K.2
  have h4 : (K : ℝ) * (ε / (K + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hK]
    nlinarith
  linarith

/-- **Continuous linear left inverses give continuous invertibility**: if `G ∘ Ψ̇ = id` with
`G` continuous linear, then `c‖h‖ ≤ ‖Ψ̇h‖` with `c = (‖G‖ + 1)⁻¹`. -/
theorem exists_pos_mul_norm_le_of_leftInverse (G : F →L[ℝ] E) (hGinv : ∀ h, G (Ψ' h) = h) :
    ∃ c > 0, ∀ h, c * ‖h‖ ≤ ‖Ψ' h‖ := by
  refine ⟨(‖G‖ + 1)⁻¹, by positivity, fun h => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  calc ‖h‖ = ‖G (Ψ' h)‖ := by rw [hGinv]
    _ ≤ ‖G‖ * ‖Ψ' h‖ := G.le_opNorm _
    _ ≤ (‖G‖ + 1) * ‖Ψ' h‖ := by nlinarith [norm_nonneg (Ψ' h)]

/-- **The finite-dimensional case** (p. 418: "a linear operator on a finite-dimensional space is
automatically continuous; in this case the assumption is simply that `θ ↦ Ψ(θ)` is
differentiable at `θ₀` with a nonsingular derivative"): if `E` is finite-dimensional and `Ψ̇` is
injective, `Ψ̇` has a continuous linear left inverse `G : F → E`. Its existence uses a continuous
projection onto the finite-dimensional range (Hahn–Banach, from Mathlib). -/
theorem exists_continuousLinearMap_leftInverse [FiniteDimensional ℝ E]
    (hinj : Function.Injective Ψ') : ∃ G : F →L[ℝ] E, ∀ h, G (Ψ' h) = h := by
  set f : E →ₗ[ℝ] F := (Ψ' : E →ₗ[ℝ] F) with hf
  have hfinj : Function.Injective f := hinj
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional (LinearMap.range f)
  let e : E ≃ₗ[ℝ] LinearMap.range f := LinearEquiv.ofInjective f hfinj
  let e' : E ≃L[ℝ] LinearMap.range f := e.toContinuousLinearEquiv
  refine ⟨(e'.symm : LinearMap.range f →L[ℝ] E).comp π, fun h => ?_⟩
  have h1 : π (Ψ' h) = e h := by
    have := hπ (e h)
    rw [← this]
    rfl
  show e'.symm (π (Ψ' h)) = h
  rw [h1]
  exact e'.symm_apply_apply h

end Hadamard


/-! ### §3.3.1: i.i.d. observations -/

section IID

open ProbabilityTheory

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → 𝒳} {E : Type*} [NormedAddCommGroup E] {H : Type w}

/-- The class `{ψ_{θ,h} − ψ_{θ₀,h} : θ ∈ Θ, ‖θ − θ₀‖ < δ, h ∈ 𝓗}` of Lemma 3.3.5 (p. 419).
The parameter set `Θ` is part of the class (the book writes `‖θ − θ₀‖ < δ` with `θ ∈ Θ`
implicit). -/
def diffClass (ψ : E → H → 𝒳 → ℝ) (Θ : Set E) (θ0 : E) (δ : ℝ) : Set (𝒳 → ℝ) :=
  {f | ∃ θ ∈ Θ, ‖θ - θ0‖ < δ ∧ ∃ h, f = ψ θ h - ψ θ0 h}

/-- **Lemma 3.3.5** (p. 419): if the class `{ψ_{θ,h} − ψ_{θ₀,h} : ‖θ − θ₀‖ < δ, h ∈ 𝓗}` is
`P`-Donsker for some `δ > 0`, `sup_h P(ψ_{θ,h} − ψ_{θ₀,h})² → 0` as `θ → θ₀`, and `θ̂ₙ → θ₀` in
outer probability, then `‖𝔾ₙ(ψ_{θ̂ₙ,h} − ψ_{θ₀,h})‖_𝓗 → 0` in outer probability; in particular
(3.3.4) holds.

Deviations (the library's encoding).
* The Donsker property enters through its consequence used in the proof, asymptotic
  `L₂(P)`-equicontinuity of `𝔾ₙ` on the class (`haec`, the form of the library's Donsker
  theorems `exists_weakConv_empProcLInf`, verified for bracketing and VC classes; see
  `tendsto_measure_empProc_sub_of_l2Bracketing` and `tendsto_measure_empProc_sub_of_vc`). That
  a Donsker class has this property is part of the book's §2.1.2 characterization of Donsker
  classes (with the standard-deviation semimetric `ρ_P ≤ ‖·‖_{P,2}`), not formalized here.
* The proof is direct and differs from the book's: `ψ_{θ̂ₙ,h} − ψ_{θ₀,h}` and `0 = ψ_{θ₀,h} −
  ψ_{θ₀,h}` both lie in the class and are `L₂(P)`-close, so equicontinuity applies; the book
  instead uses joint convergence `(Zₙ, θ̂ₙ) ⇝ (Z, θ₀)` (Slutsky) and the continuous mapping
  theorem at the almost all continuous sample paths of the limit.
* `sup_h P(ψ_{θ,h} − ψ_{θ₀,h})² → 0` is written with the `L₂(P)` norm (`hL2`), an equivalent
  form; `P` is any measure (for the i.i.d. Donsker theorems, `P = μ ∘ X₀⁻¹`).
* The supremum over `𝓗` is written as the event `∃ h, x < |…|`, which is `{sup_h |…| > x}`. -/
theorem tendsto_measure_empProc_sub {P : Measure 𝒳} {ψ : E → H → 𝒳 → ℝ} {Θ : Set E} {θ0 : E}
    (hθ0 : θ0 ∈ Θ) {δ : ℝ} (hδ : 0 < δ)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ' : ℝ, 0 < δ' ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ diffClass ψ Θ θ0 δ, ∃ g ∈ diffClass ψ Θ θ0 δ,
        eLpNorm (f - g) 2 P < ENNReal.ofReal δ' ∧
          x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (hL2 : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ h,
      eLpNorm (ψ θ h - ψ θ0 h) 2 P < ENNReal.ofReal ε)
    {θh : ℕ → Ω → E} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ h, x <
      |empProc P (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  intro x hx
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨δ', hδ', hev⟩ := haec x hx (η / 2) hη2
  obtain ⟨ρ, hρ, hρL2⟩ := hL2 δ' hδ'
  set κ := min δ ρ / 2 with hκdef
  have hmin : 0 < min δ ρ := lt_min hδ hρ
  have hκ : 0 < κ := half_pos hmin
  have hc := ENNReal.tendsto_nhds_zero.1 (hcons κ hκ) (η / 2) hη2
  filter_upwards [hev, hc] with n h1 h2
  calc μ {ω | ∃ h, x < |empProc P (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|}
      ≤ μ ({ω | κ < ‖θh n ω - θ0‖} ∪ {ω | ∃ f ∈ diffClass ψ Θ θ0 δ,
          ∃ g ∈ diffClass ψ Θ θ0 δ, eLpNorm (f - g) 2 P < ENNReal.ofReal δ' ∧
            x < |empProc P (f - g) (fun i : Fin n => X i ω)|}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨h, hh⟩ := hω
        by_cases hk : κ < ‖θh n ω - θ0‖
        · exact Or.inl hk
        right
        push Not at hk
        have hlt : ‖θh n ω - θ0‖ < min δ ρ := hk.trans_lt (half_lt_self hmin)
        refine ⟨ψ (θh n ω) h - ψ θ0 h, ⟨θh n ω, hθ n ω, hlt.trans_le (min_le_left _ _), h,
          rfl⟩, ψ θ0 h - ψ θ0 h, ⟨θ0, hθ0, by rw [sub_self, norm_zero]; exact hδ, h, rfl⟩, ?_⟩
        have hs : (ψ (θh n ω) h - ψ θ0 h) - (ψ θ0 h - ψ θ0 h) = ψ (θh n ω) h - ψ θ0 h := by
          rw [sub_self, sub_zero]
        rw [hs]
        exact ⟨hρL2 _ (hθ n ω) (hlt.trans_le (min_le_right _ _)) h, hh⟩
    _ ≤ μ {ω | κ < ‖θh n ω - θ0‖} + μ {ω | ∃ f ∈ diffClass ψ Θ θ0 δ,
          ∃ g ∈ diffClass ψ Θ θ0 δ, eLpNorm (f - g) 2 P < ENNReal.ofReal δ' ∧
            x < |empProc P (f - g) (fun i : Fin n => X i ω)|} := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add h2 h1
    _ = η := ENNReal.add_halves η

/-- **Lemma 3.3.5 for classes with a finite `L₂(P)` bracketing integral** (the Donsker property
by Theorem 2.5.6, p. 194): for an i.i.d. sequence with law `P = μ ∘ X₀⁻¹`. -/
theorem tendsto_measure_empProc_sub_of_l2Bracketing [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {ψ : E → H → 𝒳 → ℝ} {Θ : Set E} {θ0 : E}
    (hθ0 : θ0 ∈ Θ) {δ : ℝ} (hδ : 0 < δ)
    (hFm : ∀ f ∈ diffClass ψ Θ θ0 δ, Measurable f)
    (hJ : l2BracketingIntegral (μ.map (X 0)) 1 (diffClass ψ Θ θ0 δ) ≠ ⊤)
    (hL2 : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ h,
      eLpNorm (ψ θ h - ψ θ0 h) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    {θh : ℕ → Ω → E} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ h, x <
      |empProc (μ.map (X 0)) (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|}) atTop
        (𝓝 0) :=
  tendsto_measure_empProc_sub hθ0 hδ
    (fun _ hx _ hη => eventually_measure_empProc_le_of_l2Bracketing_sample μ X hX hind hid hFm
      hJ hx hη) hL2 hθ hcons

/-- **Lemma 3.3.5 for VC-subgraph classes** (the Donsker property by Theorems 2.5.2 and 2.6.8,
with a measurable square-integrable envelope and pointwise separability, as in
`exists_weakConv_empProcLInf_of_vc`). -/
theorem tendsto_measure_empProc_sub_of_vc [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {ψ : E → H → 𝒳 → ℝ} {Θ : Set E} {θ0 : E}
    (hθ0 : θ0 ∈ Θ) {δ : ℝ} (hδ : 0 < δ)
    (hVC : IsVCClass (subgraph '' diffClass ψ Θ θ0 δ))
    (hFm : ∀ f ∈ diffClass ψ Θ θ0 δ, Measurable f) {F : 𝒳 → ℝ} (hFmeas : Measurable F)
    (hF : ∀ f ∈ diffClass ψ Θ θ0 δ, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 (μ.map (X 0)))
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable (μ.map (X 0)) (diffClass ψ Θ θ0 δ) 𝓖)
    (hL2 : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ h,
      eLpNorm (ψ θ h - ψ θ0 h) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    {θh : ℕ → Ω → E} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ h, x <
      |empProc (μ.map (X 0)) (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|}) atTop
        (𝓝 0) :=
  tendsto_measure_empProc_sub hθ0 hδ
    (fun _ hx _ hη => eventually_measure_empProc_le_of_vc μ X hX hind hid hVC hFm hFmeas hF hF2
      hsep hx hη) hL2 hθ hcons

/-- **The `L₂` condition of Lemma 3.3.5 under a pointwise Lipschitz condition** (Example 3.3.7,
p. 420: "`P‖ψ_θ − ψ_{θ₀}‖² ≤ Pψ̇² ‖θ − θ₀‖²` converges to zero as `θ → θ₀`"): if
`|ψ_{θ,h}(x) − ψ_{θ₀,h}(x)| ≤ ‖θ − θ₀‖ ψ̇(x)` for `θ ∈ Θ` with `ψ̇ ∈ L₂(P)`, then
`sup_h ‖ψ_{θ,h} − ψ_{θ₀,h}‖_{P,2} → 0` as `θ → θ₀`. The book needs the Lipschitz bound only
for `θ` in a neighbourhood of `θ₀`; apply the lemma with `Θ` replaced by its intersection with
that neighbourhood (only `θ` near `θ₀` matter in the conclusion). -/
theorem eLpNorm_sub_lt_of_lipschitz {P : Measure 𝒳} {ψ : E → H → 𝒳 → ℝ} {Θ : Set E} {θ0 : E}
    (hψm : ∀ θ h, Measurable (ψ θ h)) {ψd : 𝒳 → ℝ} (hψd : MemLp ψd 2 P)
    (hlip : ∀ θ ∈ Θ, ∀ h x, |ψ θ h x - ψ θ0 h x| ≤ ‖θ - θ0‖ * ψd x) :
    ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ h,
      eLpNorm (ψ θ h - ψ θ0 h) 2 P < ENNReal.ofReal ε := by
  intro ε hε
  set C := (eLpNorm ψd 2 P).toReal with hCdef
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  refine ⟨ε / (C + 1), by positivity, fun θ hθ hθρ h => ?_⟩
  have hle : eLpNorm (ψ θ h - ψ θ0 h) 2 P ≤ eLpNorm (‖θ - θ0‖ • ψd) 2 P :=
    eLpNorm_mono_real ((hψm θ h).sub (hψm θ0 h)).aestronglyMeasurable fun x => by
      rw [Real.norm_eq_abs]
      exact hlip θ hθ h x
  refine hle.trans_lt ?_
  rw [eLpNorm_const_smul, ← ENNReal.ofReal_toReal hψd.eLpNorm_ne_top, ← hCdef,
    Real.eNorm_eq_ofReal (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
  calc ‖θ - θ0‖ * C ≤ ε / (C + 1) * C := mul_le_mul_of_nonneg_right hθρ.le hC
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith

omit [MeasurableSpace Ω] [NormedAddCommGroup E] in
/-- The coordinates of `√n(Ψₙ − Ψ)(θ)` for `Ψₙ(θ)h = ℙₙψ_{θ,h}` and `Ψ(θ)h = Pψ_{θ,h}` (§3.3.1,
p. 419): `√n(Ψₙ − Ψ)(θ)h = 𝔾ₙψ_{θ,h}`. -/
theorem sqrt_smul_sub_apply {P : Measure 𝒳} {ψ : E → H → 𝒳 → ℝ}
    {Ψn : ℕ → Ω → E → LInf H} {Ψ : E → LInf H}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, ψ θ h x ∂P) (n : ℕ) (ω : Ω) (θ : E) (h : H) :
    (Real.sqrt n • (Ψn n ω θ - Ψ θ)) h = empProc P (ψ θ h) (fun i : Fin n => X i ω) := by
  rw [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, hΨn, hΨ, smul_eq_mul,
    empProc_eq_sqrt_mul]

/-- `𝔾ₙ` is linear on integrable functions: `𝔾ₙ(f − g) = 𝔾ₙf − 𝔾ₙg`. -/
theorem empProc_sub {P : Measure 𝒳} {f g : 𝒳 → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    {n : ℕ} (y : Fin n → 𝒳) : empProc P (f - g) y = empProc P f y - empProc P g y := by
  simp only [empProc, Pi.sub_apply, integral_sub hf hg, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The stochastic condition (3.3.2) in the i.i.d. case** (§3.3.1, p. 419): for
`Ψₙ(θ)h = ℙₙψ_{θ,h}` and `Ψ(θ)h = Pψ_{θ,h}` in `ℓ^∞(𝓗)`, (3.3.2) with `rₙ = √n` follows from
`‖𝔾ₙ(ψ_{θ̂ₙ,h} − ψ_{θ₀,h})‖_𝓗 → 0` in outer probability (the stronger form of (3.3.4)). -/
theorem stochastic_condition_iid {P : Measure 𝒳} {ψ : E → H → 𝒳 → ℝ}
    (hint : ∀ θ h, Integrable (ψ θ h) P)
    {Ψn : ℕ → Ω → E → LInf H} {Ψ : E → LInf H}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, ψ θ h x ∂P) {θ0 : E} {θh : ℕ → Ω → E}
    (h334 : ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ h, x <
      |empProc P (ψ (θh n ω) h - ψ θ0 h) (fun i : Fin n => X i ω)|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω |
      ε * (1 + Real.sqrt n * ‖θh n ω - θ0‖) < ‖Real.sqrt n • ((Ψn n ω (θh n ω) -
        Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h334 ε hε)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hno
  push Not at hno
  have hle : ‖Real.sqrt n • ((Ψn n ω (θh n ω) - Ψ (θh n ω)) - (Ψn n ω θ0 - Ψ θ0))‖ ≤ ε := by
    refine lp.norm_le_of_forall_le hε.le fun h => ?_
    rw [smul_sub, FunLike.coe_sub, Pi.sub_apply, sqrt_smul_sub_apply hΨn hΨ,
      sqrt_smul_sub_apply hΨn hΨ, ← empProc_sub (hint _ h) (hint _ h), Real.norm_eq_abs]
    exact hno h
  have h1 : ε ≤ ε * (1 + Real.sqrt n * ‖θh n ω - θ0‖) := by
    have : 0 ≤ Real.sqrt n * ‖θh n ω - θ0‖ := by positivity
    nlinarith
  linarith

/-- **Theorem 3.3.1 in the i.i.d. case, directional form of (3.3.6)** (p. 420, generalized):
with `Ψₙ(θ)h = ℙₙψ_{θ,h}` and `Ψ(θ)h = Pψ_{θ,h}` as maps into `ℓ^∞(𝓗)`, under the conditions
of Lemma 3.3.5 (in the form of `tendsto_measure_empProc_sub`), `FrechetDirDiff Ψ Θ θ₀ Ψ'` for an
arbitrary map `Ψ'`, the invertibility bound `c‖θ − θ₀‖ ≤ ‖Ψ'(θ − θ₀)‖` for `θ ∈ Θ` near `θ₀`,
`Ψ(θ₀) = 0`, `Ψₙ(θ̂ₙ) = o_{P*}(n^{-1/2})`, consistency, and `𝔾ₙψ_{θ₀,·} = O_P(1)` in `ℓ^∞(𝓗)`,
one has `√nΨ'(θ̂ₙ − θ₀) = −𝔾ₙψ_{θ₀} + o_{P*}(1)`. The book's Donsker property of `{ψ_{θ₀,h}}`
is weakened to `O_P(1)`, and differentiability with a continuously invertible derivative to the
directional conditions of `tendsto_measure_linearization_dirDiff`. -/
theorem tendsto_measure_linearization_iid_dirDiff {P : Measure 𝒳}
    {ψ : E → H → 𝒳 → ℝ} (hint : ∀ θ h, Integrable (ψ θ h) P) [NormedSpace ℝ E]
    {Θ : Set E} {θ0 : E} (hθ0 : θ0 ∈ Θ) {δ : ℝ} (hδ : 0 < δ)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ' : ℝ, 0 < δ' ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ diffClass ψ Θ θ0 δ, ∃ g ∈ diffClass ψ Θ θ0 δ,
        eLpNorm (f - g) 2 P < ENNReal.ofReal δ' ∧
          x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (hL2 : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ h,
      eLpNorm (ψ θ h - ψ θ0 h) 2 P < ENNReal.ofReal ε)
    {Ψn : ℕ → Ω → E → LInf H} {Ψ : E → LInf H}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, ψ θ h x ∂P) {Ψ' : E → LInf H}
    (hfd : FrechetDirDiff Ψ Θ θ0 Ψ')
    (hinv : ∃ c > 0, ∃ ρ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → c * ‖θ - θ0‖ ≤ ‖Ψ' (θ - θ0)‖)
    (hzero : Ψ θ0 = 0) {θh : ℕ → Ω → E} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0))
    (hZbdd : ∀ γ : ℝ, 0 < γ → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      μ {ω | M < ‖Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)‖} ≤ ENNReal.ofReal γ) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψ' (θh n ω - θ0) +
      Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)‖}) atTop (𝓝 0) := by
  have hr : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt n :=
    (eventually_gt_atTop 0).mono fun n hn => Real.sqrt_pos.2 (by exact_mod_cast hn)
  exact tendsto_measure_linearization_dirDiff (Ω := fun _ => Ω) (μ := fun _ => μ) (Ψn := Ψn)
    hr hθ
    (stochastic_condition_iid hint hΨn hΨ (tendsto_measure_empProc_sub hθ0 hδ haec hL2 hθ hcons))
    hZbdd hfd hinv hzero hnear hcons

/-- **Theorem 3.3.1 in the i.i.d. case, the representation (3.3.6)** (p. 420): with
`Ψₙ(θ)h = ℙₙψ_{θ,h}` and `Ψ(θ)h = Pψ_{θ,h}` as maps into `ℓ^∞(𝓗)`, under the conditions of
Lemma 3.3.5 (in the form of `tendsto_measure_empProc_sub`), Fréchet differentiability of `Ψ` at
`θ₀` within `Θ` with continuously invertible derivative, `Ψ(θ₀) = 0`,
`Ψₙ(θ̂ₙ) = o_{P*}(n^{-1/2})`, consistency, and `√n(Ψₙ − Ψ)(θ₀) = 𝔾ₙψ_{θ₀,·} = O_P(1)` in
`ℓ^∞(𝓗)` (the book assumes the Donsker property of `{ψ_{θ₀,h}}`, i.e. weak convergence; only
`O_P(1)` is used, see `WeakConv.exists_eventually_measure_norm_gt_le`), one has
`√nΨ̇(θ̂ₙ − θ₀) = −𝔾ₙψ_{θ₀} + o_{P*}(1)`. With a Lipschitz (e.g. continuous linear) left inverse
`G` of `Ψ̇`, `tendsto_measure_sub_leftInverse` turns this into the book's
`√n(θ̂ₙ − θ₀) = −Ψ̇⁻¹𝔾ₙψ_{θ₀} + o_{P*}(1)`. Such a `G` exists when `E` is finite-dimensional
(`exists_continuousLinearMap_leftInverse`); in general a linear or Lipschitz left inverse on all
of `ℓ^∞(𝓗)` need not exist (the range of `Ψ̇` may be uncomplemented), and then only the form
with `Ψ̇` on the left is available. The coordinates of `√n(Ψₙ − Ψ)(θ₀)` are
`𝔾ₙψ_{θ₀,h}` by `sqrt_smul_sub_apply`. Corollary of
`tendsto_measure_linearization_iid_dirDiff`. -/
theorem tendsto_measure_linearization_iid {P : Measure 𝒳}
    {ψ : E → H → 𝒳 → ℝ} (hint : ∀ θ h, Integrable (ψ θ h) P) [NormedSpace ℝ E]
    {Θ : Set E} {θ0 : E} (hθ0 : θ0 ∈ Θ) {δ : ℝ} (hδ : 0 < δ)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ' : ℝ, 0 < δ' ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ diffClass ψ Θ θ0 δ, ∃ g ∈ diffClass ψ Θ θ0 δ,
        eLpNorm (f - g) 2 P < ENNReal.ofReal δ' ∧
          x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (hL2 : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ h,
      eLpNorm (ψ θ h - ψ θ0 h) 2 P < ENNReal.ofReal ε)
    {Ψn : ℕ → Ω → E → LInf H} {Ψ : E → LInf H}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, ψ θ h x ∂P) {Ψ' : E →L[ℝ] LInf H}
    (hdiff : HasFDerivWithinAt Ψ Ψ' Θ θ0) (hinv : ∃ c > 0, ∀ h, c * ‖h‖ ≤ ‖Ψ' h‖)
    (hzero : Ψ θ0 = 0) {θh : ℕ → Ω → E} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0))
    (hZbdd : ∀ γ : ℝ, 0 < γ → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      μ {ω | M < ‖Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)‖} ≤ ENNReal.ofReal γ) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψ' (θh n ω - θ0) +
      Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)‖}) atTop (𝓝 0) := by
  obtain ⟨c, hc, hcinv⟩ := hinv
  exact tendsto_measure_linearization_iid_dirDiff hint hθ0 hδ haec hL2 hΨn hΨ
    (frechetDirDiff_of_hasFDerivWithinAt hdiff) ⟨c, hc, 1, one_pos, fun _ _ _ => hcinv _⟩
    hzero hθ hcons hnear hZbdd

/-- **Theorem 3.3.1 in the i.i.d. case, weak convergence, directional form** (p. 420,
generalized): under the hypotheses of `tendsto_measure_linearization_iid_dirDiff` without the
invertibility bound, with `𝔾ₙψ_{θ₀} ⇝ Z` in `ℓ^∞(𝓗)` and a continuous `G` with
`G(tΨ'(θ − θ₀)) = t(θ − θ₀)` for `θ ∈ Θ`, `t > 0`, `√n(θ̂ₙ − θ₀) ⇝ G(−Z)` (see
`weakConv_dirDiff`). -/
theorem weakConv_iid_dirDiff [IsProbabilityMeasure μ] {P : Measure 𝒳}
    {ψ : E → H → 𝒳 → ℝ} (hint : ∀ θ h, Integrable (ψ θ h) P) [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Θ : Set E} {θ0 : E} (hθ0 : θ0 ∈ Θ) {δ : ℝ} (hδ : 0 < δ)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ' : ℝ, 0 < δ' ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ diffClass ψ Θ θ0 δ, ∃ g ∈ diffClass ψ Θ θ0 δ,
        eLpNorm (f - g) 2 P < ENNReal.ofReal δ' ∧
          x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (hL2 : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ h,
      eLpNorm (ψ θ h - ψ θ0 h) 2 P < ENNReal.ofReal ε)
    {Ψn : ℕ → Ω → E → LInf H} {Ψ : E → LInf H}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, ψ θ h x ∂P) {Ψ' : E → LInf H}
    (hfd : FrechetDirDiff Ψ Θ θ0 Ψ') {G : LInf H → E} (hG : Continuous G)
    (hGinv : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → G (t • Ψ' (θ - θ0)) = t • (θ - θ0))
    (hzero : Ψ θ0 = 0) {θh : ℕ → Ω → E} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0))
    {LZ : Measure (LInf H)}
    (hZ : WeakConv (fun _ : ℕ => μ) (fun (n : ℕ) ω => Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)) atTop
      LZ) :
    WeakConv (fun _ : ℕ => μ) (fun (n : ℕ) ω => Real.sqrt n • (θh n ω - θ0)) atTop
      (LZ.map fun z => G (-z)) := by
  have hr : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt n :=
    (eventually_gt_atTop 0).mono fun n hn => Real.sqrt_pos.2 (by exact_mod_cast hn)
  exact weakConv_dirDiff (Ω := fun _ => Ω) (μ := fun _ => μ) (Ψn := Ψn) hr hθ
    (stochastic_condition_iid hint hΨn hΨ (tendsto_measure_empProc_sub hθ0 hδ haec hL2 hθ hcons))
    hZ hfd hG hGinv hzero hnear hcons

/-- **Theorem 3.3.1 in the i.i.d. case, weak convergence** (p. 420): under the hypotheses of
`tendsto_measure_linearization_iid` (without `hinv`), with `𝔾ₙψ_{θ₀} ⇝ Z` in `ℓ^∞(𝓗)`,
`√n(θ̂ₙ − θ₀) ⇝ −Ψ̇⁻¹Z`, the inverse encoded by `G` as in `weakConv_of_hasFDerivWithinAt`. As
explained there, the limit law does not depend on the choice of `G` (the law of `Z` sits on the
closed range of `Ψ̇`, not formalized), and continuous invertibility of `Ψ̇` follows from `G`
(`exists_pos_mul_norm_le_of_continuous_leftInverse`), so it is not a hypothesis. Corollary of
`weakConv_iid_dirDiff`. -/
theorem weakConv_iid [IsProbabilityMeasure μ] {P : Measure 𝒳}
    {ψ : E → H → 𝒳 → ℝ} (hint : ∀ θ h, Integrable (ψ θ h) P) [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Θ : Set E} {θ0 : E} (hθ0 : θ0 ∈ Θ) {δ : ℝ} (hδ : 0 < δ)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ' : ℝ, 0 < δ' ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ diffClass ψ Θ θ0 δ, ∃ g ∈ diffClass ψ Θ θ0 δ,
        eLpNorm (f - g) 2 P < ENNReal.ofReal δ' ∧
          x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (hL2 : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ θ ∈ Θ, ‖θ - θ0‖ < ρ → ∀ h,
      eLpNorm (ψ θ h - ψ θ0 h) 2 P < ENNReal.ofReal ε)
    {Ψn : ℕ → Ω → E → LInf H} {Ψ : E → LInf H}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, ψ θ h x ∂P) {Ψ' : E →L[ℝ] LInf H}
    (hdiff : HasFDerivWithinAt Ψ Ψ' Θ θ0)
    {G : LInf H → E} (hG : Continuous G) (hGinv : ∀ h, G (Ψ' h) = h)
    (hzero : Ψ θ0 = 0) {θh : ℕ → Ω → E} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0))
    {LZ : Measure (LInf H)}
    (hZ : WeakConv (fun _ : ℕ => μ) (fun (n : ℕ) ω => Real.sqrt n • (Ψn n ω θ0 - Ψ θ0)) atTop
      LZ) :
    WeakConv (fun _ : ℕ => μ) (fun (n : ℕ) ω => Real.sqrt n • (θh n ω - θ0)) atTop
      (LZ.map fun z => G (-z)) :=
  weakConv_iid_dirDiff hint hθ0 hδ haec hL2 hΨn hΨ (frechetDirDiff_of_hasFDerivWithinAt hdiff)
    hG (fun _ _ t _ => by rw [← map_smul, hGinv]) hzero hθ hcons hnear hZ

end IID

end ZEstimator

end EmpiricalProcess
