/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.DirectionalDelta.Basic
import EmpiricalProcess.Bootstrap.InProbability
import EmpiricalProcess.Weak.ExtendedContinuousMapping
import EmpiricalProcess.Weak.Metrization

/-!
# The delta method (van der Vaart and Wellner (2023), §3.10)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
Chapter 3.10, pp. 518–548. `D`, `E` are real normed spaces (the book allows metrizable
topological vector spaces in §3.10.1); maps on subsets, derivatives on `D₀` and weak convergence
follow the encodings of `DirectionalDelta/Basic.lean` (`HadamardDiff`, `HadamardDirDiff`,
`WeakConv` with outer probabilities as measures of arbitrary sets).

## Main declarations

* §3.10.1. `HadamardDiff.hadamardDirDiff`; Example 3.10.2: `HasFDerivWithinAt.hadamardDiff`
  (Fréchet ⇒ Hadamard, any tangent set) and `hadamardDiff_univ_iff_hasFDerivAt` (equivalence in
  finite dimension); Lemma 3.10.3: `HadamardDiff.comp`, `HadamardDirDiff.comp`; Theorem 3.10.4:
  `HadamardDiff.deltaMethod` (through the library's direct proof, with a continuous derivative
  on `D` and a limit concentrated on compacts in `D₀`) and `HadamardDirDiff.deltaMethod'`,
  `HadamardDiff.deltaMethod'` (the book's hypotheses: separable limit, through the extended
  continuous mapping theorem `weakConv_extended`, Theorem 1.11.1; directional derivative, only
  `r_n → ∞`); Theorem 3.10.5: `deltaMethod_movingCenter` (`r_n > 0` and `X_n ∈ D_φ` only for
  large `n`, no linearity).
* §3.10.2: `isGaussian_map_derivative` (Gaussian limits are preserved by continuous linear
  derivatives). Lemma 3.10.8 is in `Statistics/DeltaMethodGaussian.lean`.
* §3.10.3: Theorem 3.10.11 in general form, `HadamardDirDiff.standardBootstrap_of_additive`
  (in outer probability; a directional derivative continuous on `D` and additive on a set
  `D₀` with `D₀ + D₀ ⊆ D₀`; also Fang and Santos (2019), Theorem 3.1, sufficiency), its
  Efron-bootstrap instance `HadamardDirDiff.standardBootstrap_of_additive_efron`, and the book's
  forms `HadamardDiff.conditionalDeltaMethod`, `HadamardDiff.conditionalDeltaMethod_efron`; for
  general bootstrap weights (any weight law `ξ_n` on any measurable space),
  `HadamardDirDiff.standardBootstrap_of_additive_weights`, of which the uniform-weight theorems
  are corollaries;
  display (3.10.12) `UniformHadamardDirDiff`; Theorem 3.10.13 in general form,
  `UniformHadamardDirDiff.conditionalDeltaMethod_ae_of_continuous` (any `D₀`, a continuous
  derivative; almost surely in the `∀ᵐ` sense), its general-weight form
  `UniformHadamardDirDiff.conditionalDeltaMethod_ae_weights`, and the book's form
  `UniformHadamardDirDiff.conditionalDeltaMethod_ae`. Tools: `dBL_map_le_of_close_on` (general
  weights), `unifLaw_eq_map_top`, `dBL_unifLaw_le_add`,
  `avg_not_mem_thickening_le`, `dBL_unifLaw_le_of_close` (a bound for Lipschitz derivatives,
  no longer used by the theorems here),
  `exists_pos_dBL_map_lt` (continuity of push-forwards in `d_BL` at a separable limit, through
  Theorem 1.12.4), `dBL_unifLaw_le_of_close_on`, `exists_pos_forall_dist_lt_of_isCompact`,
  `exists_isSeparable_measure_compl_eq_zero`, `dist_smul_sub_sub_le_of_remainder`,
  `exists_pos_le_ofReal_mul_le_of_ne_top`.

## The bootstrap model

The book's bootstrap quantities are `P̂_n = P̂_n(X_n, M_n)` with weights `M_n` (§3.10.3,
p. 523). Here the data live on `Ω_n` (on one space `Ω` for the almost-sure statements) and the
weights on a measurable space `W_n` with a probability law `ξ_n`; given the data `ω`, the
conditional law of a bootstrap quantity `T_n(ω, ·)` is the push-forward `ξ_n ∘ T_n(ω, ·)⁻¹`, and
conditional weak convergence (3.10.9) is convergence of the bounded Lipschitz distance `dBL` of
this push-forward (the book's `sup_h |E_M h(T_n) − E h(G)|`; see `condBLDist_eq_dBL`). This
covers Efron's, exchangeable, multiplier, wild, Bayesian and Gaussian multiplier bootstraps. The
push-forward is the conditional law only when `w ↦ T_n(ω, w)` is `ξ_n`-a.e. measurable (Mathlib's
`Measure.map` of a map that is not a.e. measurable is a junk point mass), so the general
theorems assume this for each `ω` and all large `n`, for `w ↦ P̂_n(ω, w)` and
`w ↦ φ(P̂_n(ω, w))`; no joint measurability in `(ω, w)` is required. The earlier model of
`Bootstrap/InProbability.lean`, the uniform law `unifLaw` over a finite nonempty `W_n` (Efron:
`W_n = (Fin n → Fin n)`), is the special case `ξ_n = unifLaw id` for the discrete σ-algebra
(`unifLaw_eq_map_top`), in which every map is measurable; the theorems in that form are kept,
as corollaries. The theorems here formalize the first lines of (3.10.9)–(3.10.10). The second
lines, where the stars are measurable covers with respect to the data and the weights jointly
(as in Theorem 3.7.2, p. 494), on the product `μ_n ⊗ ξ_n`, are in
`Statistics/DeltaMethodMeasurable.lean` (Theorems 3.10.11 and 3.10.13). General rates
`r_n → ∞` are used (the book: `√n`). Instances for the multiplier and wild bootstraps are in
`Statistics/DeltaMethodWild.lean`.

## Not formalized

* The finite-dimensional case of Example 3.10.2 with `D_φ ≠ D`. (Display (3.10.1), the
  "uniformly on compacts" form of Hadamard differentiability, and the converse direction of
  Example 3.10.2, "Fréchet and Hadamard agree iff `D` is finite-dimensional", are in
  `Statistics/HadamardDiffCompact.lean`.)
* The reduction by Problem 3.10.18 (extension of the derivative into a larger Banach space) to a
  derivative defined on all of `D` is not carried out; here the derivative is a total map assumed
  continuous on `D` (and additive on `D₀` for Theorem 3.10.11), not necessarily linear. Problem
  3.10.18 itself is `exists_extension_dualBallLInf` (`Statistics/DeltaMethodCounterexamples.lean`).
  (The second lines of (3.10.10) are in `Statistics/DeltaMethodMeasurable.lean` for Theorems 3.10.11
  and 3.10.13 and in `Statistics/DeltaMethodRateMeasurable.lean` for Theorem 3.10.15; Lemma
  3.10.7 and Theorem 3.10.15 are in `Statistics/DeltaMethodUniform.lean`, Theorem 3.10.17 in
  `Statistics/DeltaMethodStable.lean`. The book's discussion before Theorem 3.10.15 concerns the
  law of the iterated logarithm for the input; its transfer through a differentiable map, which
  the book does not state, is in `Statistics/DeltaMethodLIL.lean`.)
* Parts of the product-integral example (§3.10.5.5): the explicit Kaplan–Meier limit
  `S(t) ∫ (1 − ΔΛ)⁻¹ dZ` with its covariance (Example 3.10.33). (The representation
  `φ'_A(α)(t) = ∫_{(0, t]} φ(A)(0, u) φ(A)(u, t] dα(u)` of the derivative in Lemma 3.10.32 for
  regulated directions, and the book's display of Problem 3.10.8 corrected by
  `− α(0) φ(A)(0, t]`, are in `Statistics/ProductIntegralKernelIterated.lean`; the differentiability
  of `A ↦ φ(A)(s, ·]` with an arbitrary lower end `s` is in
  `Statistics/ProductIntegralTwoParamMap.lean`. The two-parameter product integral
  `φ(A)(s, t]`, the forward and backward equations and the Duhamel equation with its
  integration-by-parts form, Problems 3.10.6–3.10.8, the Peano series of Problem 3.10.5, and the
  representation of the derivative for `α` of bounded variation are in
  `Statistics/ProductIntegralTwoParam.lean`. The product-limit formula of p. 538 over partitions
  is in `Statistics/DeltaMethodAnalytic.lean`, the jump/continuous-part formulas in
  `Statistics/ProductLimit.lean`, `Statistics/ProductIntegralFormula.lean` and
  `Statistics/ProductIntegralJumps.lean`.)
  Lemma 3.10.32 itself is formalized with the derivative characterized by the linearized Volterra
  equation (see below).
* Multivariate trimming (§3.10.5.6) is formalized in `Statistics/TrimmingMap.lean` (Lemma 3.10.34,
  `hadamardDiff_trimMap`; Example 3.10.35, `weakConv_trimMap`; Problem 3.10.11,
  `le_inner_mul_diam`). A gap in the exposition of the proof of Lemma 3.10.34 (p. 541), not in
  the result: the identity `R_t(u) V_t(u)'u = Q_t(V_t(u))` is derived from the claim that
  `H(v, Q_t(v))` is the smallest half-space with outward normal `v` containing `K_t`, i.e. that
  `Q_t` is the support function of `K_t`. This is not automatic for an intersection of
  half-spaces (a quantile half-space need not touch `K_t`, e.g. for discrete `P_t`), and for
  `t ≠ 0` the book lets the supporting hyperplane at `R_t(u)u` be arbitrary. The identity holds
  for a suitable choice of `V_t(u)`: choose `v_n`, `r_n` with `P_t(H(v_n, r_n)) ≥ 1 − α` and
  `H(v_n, r_n)` excluding `(R_t(u) + 1/n)u`, pass to a limit `H(v, r)` by compactness, and use
  that the limsup of the indicators is at most `1_{H(v, r)}` and Fatou's lemma to get mass at
  least `1 − α`; this `H(v, r)` supports `K_t` at `R_t(u)u`, so `Q_t(v) = h_{K_t}(v)`. This
  choice is `trimNormal` (existence `exists_trimNormal`, identity `trimQuantile_trimNormal`,
  support function `isGreatest_trimQuantile_trimNormal`), and the proof of the lemma uses it.
  The book's tangent set `UC(ℋ, ρ_P)` is contained in the tangent set used there
  (`TrimmingHyp.mem_trimTangent_of_rho`). Its density condition (`HasDirSlopeAt`) is implied by
  the book's: under the book's assumptions `V_P` maps the sphere onto itself, so the book's
  hypothesis covers the directions `V_t(u)` at which the proof applies the density expansion.
  Not formalized there: the covariance of the limit in Example 3.10.35 (Problem 3.10.10, not
  needed by the proof, is in `Statistics/ProductIntegralTwoParam.lean`). The multivariate trimmed
  mean (p. 543) and its delta method are in `Statistics/TrimmedMean.lean`
  (`hadamardDiff_trimmedMeanCdf`, `weakConv_trimmedMean`).
  Formalized elsewhere: the copula map
  (§3.10.5.4, Lemma 3.10.30 and Example 3.10.31, `Statistics/CopulaMap.lean`), the Stieltjes
  integral maps (§3.10.5.1, Lemma 3.10.18, `Statistics/StieltjesMap.lean`) and the Wilcoxon and
  Nelson–Aalen examples (Examples 3.10.19–3.10.20, `Statistics/StieltjesExamples.lean`,
  `Statistics/DeltaMethodExamplesCLT.lean`, `Statistics/DeltaMethodExamplesCov.lean`,
  `Statistics/WilcoxonLimit.lean`), the
  inverse map (§3.10.5.2, `Statistics/QuantileMap.lean`), Lemma 3.10.26 and Example 3.10.27
  (`Statistics/CompositionMap.lean`), Lemma 3.10.28 (`Statistics/CompositionPairMap.lean`),
  Z-functionals (§3.10.5.7, `Statistics/ZEstimatorMap.lean`), the product integral (§3.10.5.5:
  Problem 3.10.5, existence and uniqueness for the Volterra equation,
  `Statistics/ProductIntegral.lean`; Lemma 3.10.32, `Statistics/ProductIntegralMap.lean`;
  Example 3.10.33, Kaplan–Meier, `Statistics/KaplanMeier.lean`; the two-parameter product
  integral, the Peano series and Problems 3.10.5–3.10.8, `Statistics/ProductIntegralTwoParam.lean`),
  Problem 3.10.10 (`Statistics/ProductIntegralTwoParam.lean`) and Problem 3.10.11
  (`Statistics/TrimmingMap.lean`). Problems 3.10.1, 3.10.2 (with a correction), 3.10.9 (given
  Brouwer's fixed-point theorem; unconditionally in dimension one) and 3.10.18 are in
  `Statistics/DeltaMethodCounterexamples.lean`, Problem 3.10.4 (corrected, with a counterexample to
  the stated tangent set) in `Statistics/QuantileQuantileMap.lean`. Problem 3.10.3 (corrected) is in
  `Statistics/DeltaMethodGaussianIntegral.lean`, Problems 3.10.13 (parts (i) and (iii)) and
  3.10.14 (corrected) in `Statistics/CopulaSklar.lean`, Problem 3.10.15 in
  `Statistics/CopulaGaussian.lean`, Problem 3.10.16 in `Statistics/CopulaClayton.lean`, and the
  remark of Problem 3.10.18 in `Statistics/DeltaMethodRemarks.lean`. Problem 3.10.13 (ii) is in
  `Statistics/CopulaSklarConverse.lean` and Problem 3.10.17 in `Statistics/CopulaMapPi.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open TopologicalSpace (IsSeparable)
open scoped ENNReal BoundedContinuousFunction

section Hadamard

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {φ : D → E} {Dφ : Set D} {θ : D} {D₀ : Set D} {φ' : D → E}

/-- Hadamard differentiability tangentially to any set `D₀` implies Hadamard directional
differentiability with the same derivative (restrict display (8) to `t_n > 0`). -/
theorem HadamardDiff.hadamardDirDiff (hφ : HadamardDiff φ Dφ θ D₀ φ') :
    HadamardDirDiff φ Dφ θ D₀ φ' :=
  ⟨hφ.continuousOn, fun t h h₀ h₀D ht ht0 hh hdom =>
    hφ.tendsto t h h₀ h₀D (fun n => (ht n).ne') ht0 hh hdom⟩

/-- **Example 3.10.2** (p. 519), Fréchet ⇒ Hadamard: a map that is Fréchet differentiable at
`θ` within `D_φ` (Mathlib's `HasFDerivWithinAt`) is Hadamard differentiable at `θ` tangentially
to every `D₀ ⊆ D`, with the same derivative. -/
theorem HasFDerivWithinAt.hadamardDiff {φ' : D →L[ℝ] E} (hφ : HasFDerivWithinAt φ φ' Dφ θ)
    (D₀ : Set D) : HadamardDiff φ Dφ θ D₀ φ' where
  continuousOn := φ'.continuous.continuousOn
  isLinearOn := ⟨fun x _ y _ => map_add φ' x y, fun c x _ => map_smul φ' c x⟩
  tendsto := by
    intro t h h₀ _ ht ht0 hh hdom
    have hd : Tendsto (fun n => t n • h n) atTop (𝓝 0) := by
      simpa using ht0.smul hh
    refine hφ.lim (c := fun n => (t n)⁻¹) hd (Eventually.of_forall hdom) ?_
    exact hh.congr fun n => by rw [smul_smul, inv_mul_cancel₀ (ht n), one_smul]

/-- **Example 3.10.2** (p. 519), finite-dimensional case: for a finite-dimensional `D` and
`D_φ = D`, Hadamard differentiability at `θ` (tangentially to `D`) with derivative the
continuous linear map `φ'` is equivalent to the usual (Fréchet) differentiability. (For
`D = ℝᵏ`, `E = ℝᵐ` the derivative is the matrix of partial derivatives; that identification is
Mathlib's and is not restated here.) -/
theorem hadamardDiff_univ_iff_hasFDerivAt [FiniteDimensional ℝ D] {φ' : D →L[ℝ] E} :
    HadamardDiff φ univ θ univ φ' ↔ HasFDerivAt φ φ' θ := by
  refine ⟨fun hd => ?_, fun hf => HasFDerivWithinAt.hadamardDiff hf.hasFDerivWithinAt univ⟩
  rw [hasFDerivAt_iff_tendsto, tendsto_nhds_iff_seq_tendsto]
  intro x hx
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  by_cases hfr : ∃ᶠ j in atTop, x (ns j) = θ
  · obtain ⟨ms, hms, hms'⟩ := extraction_of_frequently_atTop hfr
    refine ⟨ms, tendsto_const_nhds.congr fun j => ?_⟩
    simp [hms' j]
  · have hne : ∃ᶠ j in atTop, x (ns j) ≠ θ := (not_frequently.1 hfr).frequently
    obtain ⟨ms, hms, hne'⟩ := extraction_of_frequently_atTop hne
    set y : ℕ → D := fun j => x (ns (ms j)) with hy
    have hy0 : Tendsto (fun j => y j - θ) atTop (𝓝 0) := by
      have := (hx.comp (hns.comp hms.tendsto_atTop)).sub_const θ
      simpa [Function.comp_def, sub_self] using this
    set t : ℕ → ℝ := fun j => ‖y j - θ‖ with ht
    have htpos : ∀ j, 0 < t j := fun j => norm_pos_iff.2 (sub_ne_zero.2 (hne' j))
    set u : ℕ → D := fun j => (t j)⁻¹ • (y j - θ) with hu
    have hus : ∀ j, u j ∈ sphere (0 : D) 1 := fun j => by
      rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos (htpos j), inv_mul_cancel₀ (htpos j).ne']
    obtain ⟨a, -, ψ, hψ, hua⟩ := (isCompact_sphere (0 : D) 1).tendsto_subseq hus
    have ht0 : Tendsto (fun j => t (ψ j)) atTop (𝓝 0) := by
      have := (hy0.norm).comp hψ.tendsto_atTop
      simpa [Function.comp_def] using this
    have hyu : ∀ j, y j = θ + t j • u j := fun j => by
      rw [hu, smul_smul, mul_inv_cancel₀ (htpos j).ne', one_smul, add_sub_cancel]
    have key := hd.tendsto (fun j => t (ψ j)) (fun j => u (ψ j)) a trivial
      (fun j => (htpos _).ne') ht0 hua (fun _ => trivial)
    have hlin := ((φ'.continuous.tendsto a).comp hua)
    have hdiff := (key.sub hlin).norm
    rw [sub_self, norm_zero] at hdiff
    refine ⟨ms ∘ ψ, hdiff.congr fun j => ?_⟩
    simp only [Function.comp_apply]
    change ‖(t (ψ j))⁻¹ • (φ (θ + t (ψ j) • u (ψ j)) - φ θ) - φ' (u (ψ j))‖ =
      ‖y (ψ j) - θ‖⁻¹ * ‖φ (y (ψ j)) - φ θ - φ' (y (ψ j) - θ)‖
    rw [← hyu]
    have hy' : y (ψ j) - θ = t (ψ j) • u (ψ j) := by rw [hyu]; abel
    have htn : ‖y (ψ j) - θ‖ = t (ψ j) := rfl
    have hre : (t (ψ j))⁻¹ • (φ (y (ψ j)) - φ θ) - φ' (u (ψ j)) =
        (t (ψ j))⁻¹ • (φ (y (ψ j)) - φ θ - t (ψ j) • φ' (u (ψ j))) := by
      rw [smul_sub (t (ψ j))⁻¹ (φ (y (ψ j)) - φ θ), smul_smul, inv_mul_cancel₀ (htpos _).ne',
        one_smul]
    rw [hre, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (htpos _), htn, ← map_smul, ← hy']

/-- **Lemma 3.10.3** (chain rule, p. 519), for Hadamard *directional* differentiability: if `φ`
maps `D_φ` into `E_ψ` and is Hadamard directionally differentiable at `θ` tangentially to `D₀`,
and `ψ` is Hadamard directionally differentiable at `φ(θ)` tangentially to `φ'(D₀)`, then
`ψ ∘ φ` is Hadamard directionally differentiable at `θ` tangentially to `D₀`, with derivative
`ψ' ∘ φ'`. -/
theorem HadamardDirDiff.comp {ψ : E → F} {Eψ : Set E} {ψ' : E → F}
    (hψ : HadamardDirDiff ψ Eψ (φ θ) (φ' '' D₀) ψ') (hφ : HadamardDirDiff φ Dφ θ D₀ φ')
    (hmaps : MapsTo φ Dφ Eψ) : HadamardDirDiff (ψ ∘ φ) Dφ θ D₀ (ψ' ∘ φ') := by
  refine ⟨hψ.continuousOn.comp hφ.continuousOn (mapsTo_image _ _),
    fun t h h₀ h₀D ht ht0 hh hdom => ?_⟩
  have hk := hφ.tendsto t h h₀ h₀D ht ht0 hh hdom
  have := hψ.tendsto t (fun n => (t n)⁻¹ • (φ (θ + t n • h n) - φ θ)) (φ' h₀)
    (mem_image_of_mem _ h₀D) ht ht0 hk (fun n => by
      rw [smul_smul, mul_inv_cancel₀ (ht n).ne', one_smul, add_sub_cancel]
      exact hmaps (hdom n))
  refine this.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [smul_smul, mul_inv_cancel₀ (ht n).ne', one_smul, add_sub_cancel]

/-- **Lemma 3.10.3** (chain rule, p. 519): if `φ : D_φ → E_ψ` is Hadamard differentiable at `θ`
tangentially to `D₀` and `ψ : E_ψ → F` is Hadamard differentiable at `φ(θ)` tangentially to
`φ'_θ(D₀)`, then `ψ ∘ φ` is Hadamard differentiable at `θ` tangentially to `D₀`, with derivative
`ψ'_{φ(θ)} ∘ φ'_θ`. -/
theorem HadamardDiff.comp {ψ : E → F} {Eψ : Set E} {ψ' : E → F}
    (hψ : HadamardDiff ψ Eψ (φ θ) (φ' '' D₀) ψ') (hφ : HadamardDiff φ Dφ θ D₀ φ')
    (hmaps : MapsTo φ Dφ Eψ) : HadamardDiff (ψ ∘ φ) Dφ θ D₀ (ψ' ∘ φ') := by
  refine ⟨hψ.continuousOn.comp hφ.continuousOn (mapsTo_image _ _), ⟨fun x hx y hy => ?_,
    fun c x hx => ?_⟩, fun t h h₀ h₀D ht ht0 hh hdom => ?_⟩
  · simp only [Function.comp_apply]
    rw [hφ.isLinearOn.1 x hx y hy,
      hψ.isLinearOn.1 _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)]
  · simp only [Function.comp_apply]
    rw [hφ.isLinearOn.2 c x hx, hψ.isLinearOn.2 c _ (mem_image_of_mem _ hx)]
  · have hk := hφ.tendsto t h h₀ h₀D ht ht0 hh hdom
    have := hψ.tendsto t (fun n => (t n)⁻¹ • (φ (θ + t n • h n) - φ θ)) (φ' h₀)
      (mem_image_of_mem _ h₀D) ht ht0 hk (fun n => by
        rw [smul_smul, mul_inv_cancel₀ (ht n), one_smul, add_sub_cancel]
        exact hmaps (hdom n))
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [smul_smul, mul_inv_cancel₀ (ht n), one_smul, add_sub_cancel]

end Hadamard

section DeltaMethod

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {φ : D → E} {Dφ : Set D} {θ : D} {D₀ : Set D} {φ' : D → E}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **Theorem 3.10.4** (delta method, p. 520), law form, through the library's direct proof
(`HadamardDirDiff.weakConv_map` and `HadamardDirDiff.tendsto_measure_remainder`, after Fang and
Santos (2019), Theorem 2.1): if `φ` is Hadamard differentiable at `θ` tangentially to `D₀` with
a derivative continuous on `D`, `X_n : Ω_n → D_φ`, `r_n → ∞` and `r_n(X_n − θ) ⇝ L`, where
`L` is concentrated on compacts inside `D₀` (`∀ η > 0, ∃ K ⊆ D₀` compact, `L(Kᶜ) ≤ η`; implied
by the book's "`X` tight with values in `D₀`"), then
`r_n(φ(X_n) − φ(θ)) − φ'_θ(r_n(X_n − θ)) → 0` in outer probability and
`r_n(φ(X_n) − φ(θ)) ⇝ L ∘ φ'_θ⁻¹`. The derivative is assumed continuous on all of `D` (the book
needs this only for the second assertion); for the book's form with a separable limit and no
extension of the derivative see `HadamardDiff.deltaMethod'`. -/
theorem HadamardDiff.deltaMethod (hφ : HadamardDiff φ Dφ θ D₀ φ') (hφ' : Continuous φ')
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {X : ∀ n, Ω n → D} (hX : ∀ n ω, X n ω ∈ Dφ)
    {L : Measure D} (hconv : WeakConv μ (fun n ω => r n • (X n ω - θ)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < ‖r n • (φ (X n ω) - φ θ) -
      φ' (r n • (X n ω - θ))‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (φ (X n ω) - φ θ)) atTop (L.map φ') := by
  have := WeakConv.isProbabilityMeasure hconv
  exact ⟨fun ε hε => hφ.hadamardDirDiff.tendsto_measure_remainder hφ' hr hX hconv hcpt hε,
    hφ.hadamardDirDiff.weakConv_map hφ' hr hX hconv hcpt⟩

omit [NormedSpace ℝ E] in
/-- Convergence in outer probability to `0` from weak convergence to the point mass at `0`
(portmanteau, Theorem 1.3.4 (iii), p. 17, for the closed set `{‖y‖ ≥ ε}`). -/
theorem tendsto_measure_of_weakConv_dirac_zero {Y : ∀ n, Ω n → E}
    (hY : WeakConv μ Y atTop (Measure.dirac 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε < ‖Y n ω‖}) atTop (𝓝 0) := by
  have hcl : IsClosed {y : E | ε ≤ ‖y‖} := isClosed_le continuous_const continuous_norm
  have h := hY.limsup_measure_le_of_isClosed hcl
  have h0 : (Measure.dirac (0 : E)) {y : E | ε ≤ ‖y‖} = 0 := by
    rw [Measure.dirac_apply' _ hcl.measurableSet]
    simp [not_le.2 hε]
  rw [h0] at h
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  filter_upwards [eventually_lt_of_limsup_lt (lt_of_le_of_lt h hη)] with n hn
  refine le_trans (measure_mono ?_) hn.le
  intro ω hω
  exact (show ε < ‖Y n ω‖ from hω).le

/-- **Consistency from a rate**: if `r_n → ∞` and `r_n (X_n − θ) ⇝ L` for a finite Borel `L`,
then `μ_n*(‖X_n − θ‖ ≥ c) → 0` for every `c > 0` (outer probabilities; the portmanteau
theorem on the closed sets `{‖x‖ ≥ k}`). No tightness of `L` is needed. Compare
`tendsto_measure_lt_norm_inv_smul` (`DirectionalDelta/Bootstrap.lean`), the same conclusion
for `Z_n = r_n (X_n − θ)` written as `‖r_n⁻¹ Z_n‖ > ε`, there proved from tightness of the
limit. -/
theorem tendsto_measure_le_norm_sub_of_weakConv {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {X : ∀ n, Ω n → D} {θ : D} {L : Measure D} [IsFiniteMeasure L]
    (h : WeakConv μ (fun n ω => r n • (X n ω - θ)) atTop L) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => μ n {ω | c ≤ ‖X n ω - θ‖}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hK : Tendsto (fun k : ℕ => L {x : D | (k : ℝ) ≤ ‖x‖}) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := L) (s := fun k : ℕ => {x : D | (k : ℝ) ≤ ‖x‖})
      (fun k => (isClosed_le continuous_const continuous_norm).measurableSet.nullMeasurableSet)
      (fun a b hab x (hx : (b : ℝ) ≤ ‖x‖) => show (a : ℝ) ≤ ‖x‖ from
        le_trans (by exact_mod_cast hab) hx) ⟨0, measure_ne_top _ _⟩
    have e : (⋂ k : ℕ, {x : D | (k : ℝ) ≤ ‖x‖}) = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact absurd (mem_iInter.1 hx k) (not_le.2 hk)
    rwa [e, measure_empty] at this
  obtain ⟨k, hk⟩ := (hK.eventually (Iio_mem_nhds hε)).exists
  have hF : IsClosed {x : D | (k : ℝ) ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  have hlim := h.limsup_measure_le_of_isClosed hF
  have hev := eventually_lt_of_limsup_lt (hlim.trans_lt hk)
  filter_upwards [hev, hr.eventually_ge_atTop (k / c), hr.eventually_ge_atTop 0] with n hn hrn hr0
  refine le_trans (measure_mono ?_) hn.le
  intro ω hω
  change c ≤ ‖X n ω - θ‖ at hω
  show (k : ℝ) ≤ ‖r n • (X n ω - θ)‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
  calc (k : ℝ) = k / c * c := by field_simp
    _ ≤ r n * ‖X n ω - θ‖ := mul_le_mul hrn hω hc.le hr0

/-- **Theorem 3.10.5** (delta method with moving centres, p. 521), through the extended
continuous mapping theorem (Theorem 1.11.1 (i), `weakConv_extended`), as in the book's proof.
Hypotheses: `r_n > 0` for all large `n`; `r_n(φ(θ_n + r_n⁻¹ h_n) − φ(θ_n)) → φ'_θ(h)` for every
`h_n → h ∈ D₀` with `θ_n + r_n⁻¹ h_n ∈ D_φ` for all large `n`; `X_n ∈ D_φ` for all large `n`;
`r_n(X_n − θ_n) ⇝ X` with `X` Borel measurable and separable (`P(X ∉ S) = 0` for a separable
`S`), with values in `D₀`. Conclusions: `r_n(φ(X_n) − φ(θ_n)) ⇝ φ'_θ(X)`, and, if `φ'_θ` is
continuous at every point of `D₀` (as a map on `D`),
`r_n(φ(X_n) − φ(θ_n)) − φ'_θ(r_n(X_n − θ_n)) → 0` in outer probability.

Generality. The book assumes `r_n → ∞` and, for the second assertion, a linear derivative
continuous on `D`; neither is needed: `r_n → ∞` is used only through the hypothesis on `φ`, and
linearity not at all. Only the tail of the sequences matters: the proof shifts the index past
the finitely many `n` with `r_n ≤ 0` or `X_n ∉ D_φ` (after the shift,
`θ_n + r_n⁻¹ r_n(X_n − θ_n) = X_n`). The hypothesis on `φ` asks for the domain condition only
for large `n`; the book's form, with "for all `n`" there and `r_n > 0`, `X_n ∈ D_φ` for all `n`,
is `deltaMethod_movingCenter_of_forall`. (With `r_n = 0` for some `n` the "for all `n`" form of
the hypothesis can be vacuous, which is why the eventual form is used here.) -/
theorem deltaMethod_movingCenter {r : ℕ → ℝ} (hr0 : ∀ᶠ n in atTop, 0 < r n) {θs : ℕ → D}
    (hφ : ∀ (h : ℕ → D) (h₀ : D), (∀ᶠ n in atTop, θs n + (r n)⁻¹ • h n ∈ Dφ) → h₀ ∈ D₀ →
      Tendsto h atTop (𝓝 h₀) →
      Tendsto (fun n => r n • (φ (θs n + (r n)⁻¹ • h n) - φ (θs n))) atTop (𝓝 (φ' h₀)))
    {X : ∀ n, Ω n → D} (hX : ∀ᶠ n in atTop, ∀ ω, X n ω ∈ Dφ) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {X₀ : Ω₀ → D}
    (hX₀ : Measurable X₀) (hX₀D : ∀ ω, X₀ ω ∈ D₀)
    (hsep : ∃ S : Set D, IsSeparable S ∧ μ₀ (X₀ ⁻¹' Sᶜ) = 0)
    (hconv : WeakConv μ (fun n ω => r n • (X n ω - θs n)) atTop (μ₀.map X₀)) :
    WeakConv μ (fun n ω => r n • (φ (X n ω) - φ (θs n))) atTop (μ₀.map fun ω => φ' (X₀ ω)) ∧
    ((∀ x ∈ D₀, ContinuousAt φ' x) → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (φ (X n ω) - φ (θs n)) - φ' (r n • (X n ω - θs n))‖}) atTop (𝓝 0)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr0.and hX)
  have hrN : ∀ n, 0 < r (n + N) := fun n => (hN (n + N) (by omega)).1
  have hrep : ∀ n (ω : Ω (n + N)),
      θs (n + N) + (r (n + N))⁻¹ • (r (n + N) • (X (n + N) ω - θs (n + N))) = X (n + N) ω :=
    fun n ω => by rw [inv_smul_smul₀ (hrN n).ne', add_sub_cancel]
  have hDn : ∀ n (ω : Ω (n + N)), r (n + N) • (X (n + N) ω - θs (n + N)) ∈
      {x | θs (n + N) + (r (n + N))⁻¹ • x ∈ Dφ} := fun n ω => by
    show _ ∈ Dφ
    rw [hrep]; exact (hN (n + N) (by omega)).2 ω
  have hseq : ExtendedContinuity (fun n => {x | θs (n + N) + (r (n + N))⁻¹ • x ∈ Dφ}) D₀
      (fun n x => r (n + N) • (φ (θs (n + N) + (r (n + N))⁻¹ • x) - φ (θs (n + N)))) φ' := by
    intro x x₀ hx hx₀ hlim
    have hdom : ∀ᶠ n in atTop, θs n + (r n)⁻¹ • x (n - N) ∈ Dφ := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have : θs (n - N + N) + (r (n - N + N))⁻¹ • x (n - N) ∈ Dφ := hx (n - N)
      rwa [Nat.sub_add_cancel hn] at this
    have := (tendsto_add_atTop_iff_nat N).2
      (hφ (fun n => x (n - N)) x₀ hdom hx₀ (hlim.comp (tendsto_sub_atTop_nat N)))
    simpa only [Nat.add_sub_cancel] using this
  have hconvN : WeakConv (fun n => μ (n + N))
      (fun n ω => r (n + N) • (X (n + N) ω - θs (n + N))) atTop (μ₀.map X₀) := fun f =>
    (tendsto_add_atTop_iff_nat
      (f := fun n => outerExp (μ n) fun ω => f (r n • (X n ω - θs n))) N).2 (hconv f)
  refine ⟨fun f => ?_, fun hφ' ε hε => ?_⟩
  · have := weakConv_extended (Ω := fun n => Ω (n + N)) hseq hDn hX₀ hX₀D hsep hconvN
    refine (tendsto_add_atTop_iff_nat
      (f := fun n => outerExp (μ n) fun ω => f (r n • (φ (X n ω) - φ (θs n)))) N).1 ?_
    simpa only [hrep] using this f
  · have hseq' : ExtendedContinuity (fun n => {x | θs (n + N) + (r (n + N))⁻¹ • x ∈ Dφ}) D₀
        (fun n x => r (n + N) • (φ (θs (n + N) + (r (n + N))⁻¹ • x) - φ (θs (n + N))) - φ' x)
        (fun _ => (0 : E)) := fun x x₀ hx hx₀ hlim => by
      simpa using (hseq x x₀ hx hx₀ hlim).sub ((hφ' x₀ hx₀).tendsto.comp hlim)
    have := weakConv_extended (Ω := fun n => Ω (n + N)) hseq' hDn hX₀ hX₀D hsep hconvN
    simp only [hrep, Measure.map_const, measure_univ, one_smul] at this
    exact (tendsto_add_atTop_iff_nat N).1 (tendsto_measure_of_weakConv_dirac_zero this hε)

/-- **Theorem 3.10.5** (delta method with moving centres, p. 521) in the book's form: `r_n > 0`,
`X_n ∈ D_φ` and the domain condition `θ_n + r_n⁻¹ h_n ∈ D_φ` in the hypothesis on `φ` for every
`n`. Derived from `deltaMethod_movingCenter` by padding: a sequence `h_n` satisfying the domain
condition only for `n ≥ N` is replaced for `n < N` by `r_n(X_n(ω_n) − θ_n)` (for any `ω_n`),
which satisfies it, and the limit is unchanged. -/
theorem deltaMethod_movingCenter_of_forall {r : ℕ → ℝ} (hr0 : ∀ n, 0 < r n) {θs : ℕ → D}
    (hφ : ∀ (h : ℕ → D) (h₀ : D), (∀ n, θs n + (r n)⁻¹ • h n ∈ Dφ) → h₀ ∈ D₀ →
      Tendsto h atTop (𝓝 h₀) →
      Tendsto (fun n => r n • (φ (θs n + (r n)⁻¹ • h n) - φ (θs n))) atTop (𝓝 (φ' h₀)))
    {X : ∀ n, Ω n → D} (hX : ∀ n ω, X n ω ∈ Dφ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {X₀ : Ω₀ → D} (hX₀ : Measurable X₀)
    (hX₀D : ∀ ω, X₀ ω ∈ D₀) (hsep : ∃ S : Set D, IsSeparable S ∧ μ₀ (X₀ ⁻¹' Sᶜ) = 0)
    (hconv : WeakConv μ (fun n ω => r n • (X n ω - θs n)) atTop (μ₀.map X₀)) :
    WeakConv μ (fun n ω => r n • (φ (X n ω) - φ (θs n))) atTop (μ₀.map fun ω => φ' (X₀ ω)) ∧
    ((∀ x ∈ D₀, ContinuousAt φ' x) → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (φ (X n ω) - φ (θs n)) - φ' (r n • (X n ω - θs n))‖}) atTop (𝓝 0)) := by
  refine deltaMethod_movingCenter (Eventually.of_forall hr0) (fun h h₀ hdom hh₀ hh => ?_)
    (Eventually.of_forall hX) hX₀ hX₀D hsep hconv
  obtain ⟨N, hN⟩ := eventually_atTop.1 hdom
  have ω₀ : ∀ n, Ω n := fun n => (nonempty_of_isProbabilityMeasure (μ n)).some
  set h' : ℕ → D := fun n => if n < N then r n • (X n (ω₀ n) - θs n) else h n with hh'
  have heq : h' =ᶠ[atTop] h := by
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [hh', not_lt.2 hn, ↓reduceIte]
  have hdom' : ∀ n, θs n + (r n)⁻¹ • h' n ∈ Dφ := fun n => by
    by_cases hn : n < N
    · simp only [hh', hn, ↓reduceIte]
      rw [inv_smul_smul₀ (hr0 n).ne', add_sub_cancel]
      exact hX n (ω₀ n)
    · simp only [hh', hn, ↓reduceIte]
      exact hN n (not_lt.1 hn)
  refine (hφ h' h₀ hdom' hh₀ (hh.congr' heq.symm)).congr' ?_
  filter_upwards [heq] with n hn
  simp only [hn]

/-- **Theorem 3.10.4** (delta method, p. 520) with the book's hypotheses, through the extended
continuous mapping theorem (`weakConv_extended`), which is the book's route, for a Hadamard
*directionally* differentiable `φ` (only increments `t_n > 0` are used): `φ` Hadamard
directionally differentiable at `θ` tangentially to `D₀` (no extension of the derivative off `D₀`
is needed for the first assertion), `r_n → ∞`, `X_n ∈ D_φ` for all large `n`, `r_n(X_n − θ) ⇝ X`
with `X` Borel measurable and separable with values in `D₀`. Then `r_n(φ(X_n) − φ(θ)) ⇝ φ'_θ(X)`,
and if `φ'_θ` is continuous at every point of `D₀` (as a map on `D`) the remainder
`r_n(φ(X_n) − φ(θ)) − φ'_θ(r_n(X_n − θ))` tends to `0` in outer probability. Generality:
linearity of the derivative (assumed by the book) is not needed, and `r_n > 0` holds eventually
because `r_n → ∞`. -/
theorem HadamardDirDiff.deltaMethod' (hφ : HadamardDirDiff φ Dφ θ D₀ φ') {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {X : ∀ n, Ω n → D} (hX : ∀ᶠ n in atTop, ∀ ω, X n ω ∈ Dφ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X₀ : Ω₀ → D} (hX₀ : Measurable X₀) (hX₀D : ∀ ω, X₀ ω ∈ D₀)
    (hsep : ∃ S : Set D, IsSeparable S ∧ μ₀ (X₀ ⁻¹' Sᶜ) = 0)
    (hconv : WeakConv μ (fun n ω => r n • (X n ω - θ)) atTop (μ₀.map X₀)) :
    WeakConv μ (fun n ω => r n • (φ (X n ω) - φ θ)) atTop (μ₀.map fun ω => φ' (X₀ ω)) ∧
    ((∀ x ∈ D₀, ContinuousAt φ' x) → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (φ (X n ω) - φ θ) - φ' (r n • (X n ω - θ))‖}) atTop (𝓝 0)) :=
  deltaMethod_movingCenter (θs := fun _ => θ) (hr.eventually_gt_atTop 0)
    (fun h h₀ hdom hh₀ hh => by
      have := hφ.tendsto_of_eventually (t := fun n => (r n)⁻¹) hh₀
        ((hr.eventually_gt_atTop 0).mono fun n hn => inv_pos.2 hn)
        (tendsto_inv_atTop_zero.comp hr) hh hdom
      simpa only [inv_inv] using this)
    hX hX₀ hX₀D hsep hconv

/-- **Theorem 3.10.4** (delta method, p. 520) with the book's hypotheses, through the extended
continuous mapping theorem (`weakConv_extended`), which is the book's route: `φ` Hadamard
differentiable at `θ` tangentially to `D₀` (no extension of the derivative off `D₀` is needed
for the first assertion), `X_n ∈ D_φ` for all large `n`, `r_n(X_n − θ) ⇝ X` with `X` Borel
measurable and separable with values in `D₀`. Then `r_n(φ(X_n) − φ(θ)) ⇝ φ'_θ(X)`, and if `φ'_θ`
is continuous at every point of `D₀` (as a map on `D`) the remainder
`r_n(φ(X_n) − φ(θ)) − φ'_θ(r_n(X_n − θ))` tends to `0` in outer probability. Only `r_n → ∞` is
assumed (no positivity of every `r_n`). The case of `HadamardDirDiff.deltaMethod'`. -/
theorem HadamardDiff.deltaMethod' (hφ : HadamardDiff φ Dφ θ D₀ φ') {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {X : ∀ n, Ω n → D} (hX : ∀ᶠ n in atTop, ∀ ω, X n ω ∈ Dφ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X₀ : Ω₀ → D} (hX₀ : Measurable X₀) (hX₀D : ∀ ω, X₀ ω ∈ D₀)
    (hsep : ∃ S : Set D, IsSeparable S ∧ μ₀ (X₀ ⁻¹' Sᶜ) = 0)
    (hconv : WeakConv μ (fun n ω => r n • (X n ω - θ)) atTop (μ₀.map X₀)) :
    WeakConv μ (fun n ω => r n • (φ (X n ω) - φ θ)) atTop (μ₀.map fun ω => φ' (X₀ ω)) ∧
    ((∀ x ∈ D₀, ContinuousAt φ' x) → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (φ (X n ω) - φ θ) - φ' (r n • (X n ω - θ))‖}) atTop (𝓝 0)) :=
  hφ.hadamardDirDiff.deltaMethod' hr hX hX₀ hX₀D hsep hconv

/-- **§3.10.2, Gaussian limits** (p. 522): if the limit law `L` in the delta method is Gaussian
(Mathlib's `IsGaussian`: every continuous linear functional has a normal law, the book's
definition on p. 522) and the derivative is a continuous linear map, then the limit law
`L ∘ φ'⁻¹` of `r_n(φ(X_n) − φ(θ))` is Gaussian. -/
theorem isGaussian_map_derivative (L : Measure D) [ProbabilityTheory.IsGaussian L]
    (φ' : D →L[ℝ] E) : ProbabilityTheory.IsGaussian (L.map φ') :=
  inferInstance

end DeltaMethod

section UniformAsImage

/-- A uniform law on a finite index set is the image of the uniform law `unifLaw id` on the index
set, for the discrete σ-algebra `⊤` on `W`, under which every map is measurable. This identifies
the library's uniform bootstrap model with the case `ξ_n = unifLaw id` of the general weight
model (`HadamardDirDiff.standardBootstrap_of_additive_weights`). -/
theorem unifLaw_eq_map_top {W B : Type*} [Fintype W] [MeasurableSpace B] (f : W → B) :
    unifLaw f = @Measure.map W B ⊤ _ f (@unifLaw W W _ ⊤ id) :=
  (@map_unifLaw W W B _ ⊤ _ id f measurable_from_top).symm

end UniformAsImage

section BLTools

variable {B C : Type*} [PseudoMetricSpace B] [MeasurableSpace B] [PseudoMetricSpace C]
  [MeasurableSpace C]

/-- Two uniform laws on the same finite index set: `d_BL ≤ ε + 2 · #{w : d(v_w, w_w) > ε}/#W`
(each `h ∈ BL₁` changes by at most `min(d, 2)`; the bound behind display (3.10.16), p. 525). -/
theorem dBL_unifLaw_le_add {W : Type*} [Fintype W] [Nonempty W] [MeasurableSingletonClass B]
    (v w : W → B) {ε : ℝ} (hε : 0 ≤ ε) :
    dBL (unifLaw v) (unifLaw w) ≤
      ε + 2 * ((Fintype.card W : ℝ)⁻¹ * ∑ I, if ε < dist (v I) (w I) then (1 : ℝ) else 0) := by
  have hcpos : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hc : (0 : ℝ) ≤ (Fintype.card W : ℝ)⁻¹ := inv_nonneg.2 hcpos.le
  have hsum0 : (0 : ℝ) ≤ ∑ I, if ε < dist (v I) (w I) then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun I _ => by split_ifs <;> norm_num
  refine Real.iSup_le (fun f => ?_) (by positivity)
  rw [integral_unifLaw, integral_unifLaw, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_nonneg hc, ← Finset.sum_sub_distrib]
  have hterm : ∀ I, |(f : B → ℝ) (v I) - (f : B → ℝ) (w I)| ≤
      ε + 2 * (if ε < dist (v I) (w I) then (1 : ℝ) else 0) := by
    intro I
    split_ifs with h
    · have h1 := f.2.1 (v I)
      have h2 := f.2.1 (w I)
      calc _ ≤ |(f : B → ℝ) (v I)| + |(f : B → ℝ) (w I)| := abs_sub _ _
        _ ≤ ε + 2 * 1 := by linarith
    · have := f.2.2.dist_le_mul (v I) (w I)
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
      linarith [not_lt.1 h]
  calc (Fintype.card W : ℝ)⁻¹ * |∑ I, ((f : B → ℝ) (v I) - (f : B → ℝ) (w I))|
      ≤ (Fintype.card W : ℝ)⁻¹ *
          ∑ I, (ε + 2 * (if ε < dist (v I) (w I) then (1 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun I _ => hterm I)) hc
    _ = ε + 2 * ((Fintype.card W : ℝ)⁻¹ *
          ∑ I, if ε < dist (v I) (w I) then (1 : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, mul_add, ← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
        ring

open scoped Classical in
/-- The fraction of atoms of a uniform law outside the open enlargement `K^c` of a closed
nonempty `K` is at most `L(Kᶜ) + d_BL(unifLaw Z, L)/c`, for `0 < c ≤ 1`; the bounded Lipschitz
function `z ↦ min(c, d(z, K))` as on p. 526. -/
theorem avg_not_mem_thickening_le [OpensMeasurableSpace B] [MeasurableSingletonClass B]
    {W : Type*} [Fintype W] [Nonempty W] (Z : W → B) (L : Measure B) [IsProbabilityMeasure L]
    {K : Set B} (hK : K.Nonempty) (hKc : IsClosed K) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (Fintype.card W : ℝ)⁻¹ * ∑ w, (if Z w ∉ thickening c K then (1 : ℝ) else 0) ≤
      (L Kᶜ).toReal + dBL (unifLaw Z) L / c := by
  have := isProbabilityMeasure_unifLaw Z
  set f : B → ℝ := fun z => min c (infDist z K) with hf
  have hfBL : f ∈ BL1 B := by
    refine ⟨fun z => ?_, ?_⟩
    · rw [abs_of_nonneg (le_min hc0.le infDist_nonneg)]
      exact (min_le_left _ _).trans hc1
    · exact (LipschitzWith.const_min (lipschitz_infDist_pt K) c)
  have hfm : Measurable f := hfBL.2.continuous.measurable
  have hcpos : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ w, (if Z w ∉ thickening c K then (1 : ℝ) else 0) ≤ f (Z w) / c := by
    intro w
    by_cases h : Z w ∈ thickening c K
    · simp only [h, not_true_eq_false, ↓reduceIte]
      exact div_nonneg (le_min hc0.le infDist_nonneg) hc0.le
    · simp only [h, not_false_eq_true, ↓reduceIte]
      rw [le_div_iff₀ hc0, one_mul, hf]
      refine le_min le_rfl ?_
      rw [mem_thickening_iff_infDist_lt hK, not_lt] at h
      exact h
  have h2 : ∫ z, f z ∂L ≤ c * (L Kᶜ).toReal := by
    have hle : ∀ z, f z ≤ Kᶜ.indicator (fun _ => c) z := by
      intro z
      by_cases hz : z ∈ K
      · rw [indicator_of_notMem (by simpa using hz), hf]
        simp [infDist_zero_of_mem hz]
      · rw [indicator_of_mem hz]
        exact min_le_left _ _
    have hint : Integrable f L :=
      Integrable.of_bound hfm.aestronglyMeasurable 1
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hfBL.1 z)
    calc ∫ z, f z ∂L ≤ ∫ z, Kᶜ.indicator (fun _ => c) z ∂L :=
          integral_mono hint ((integrable_const c).indicator hKc.measurableSet.compl) hle
      _ = c * (L Kᶜ).toReal := by
          rw [integral_indicator_const _ hKc.measurableSet.compl, measureReal_def, smul_eq_mul,
            mul_comm]
  have h3 := abs_integral_sub_le_dBL (μ := unifLaw Z) (ν := L) hfBL
  rw [integral_unifLaw, smul_eq_mul] at h3
  have h4 : (Fintype.card W : ℝ)⁻¹ * ∑ w, f (Z w) ≤ c * (L Kᶜ).toReal + dBL (unifLaw Z) L := by
    linarith [le_abs_self ((Fintype.card W : ℝ)⁻¹ * ∑ w, f (Z w) - ∫ z, f z ∂L)]
  calc (Fintype.card W : ℝ)⁻¹ * ∑ w, (if Z w ∉ thickening c K then (1 : ℝ) else 0)
      ≤ (Fintype.card W : ℝ)⁻¹ * ∑ w, f (Z w) / c :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => h1 w)
          (inv_nonneg.2 hcpos.le)
    _ = ((Fintype.card W : ℝ)⁻¹ * ∑ w, f (Z w)) / c := by
        rw [← Finset.sum_div, mul_div_assoc]
    _ ≤ (c * (L Kᶜ).toReal + dBL (unifLaw Z) L) / c := by gcongr
    _ = (L Kᶜ).toReal + dBL (unifLaw Z) L / c := by
        rw [add_div, mul_div_cancel_left₀ _ hc0.ne']

end BLTools

section SeparableTools

/-- **Uniform continuity at a compact set**, in `ε`–`ρ` form (Mathlib's
`IsCompact.uniformContinuousAt_of_continuousAt`): if `f` is continuous at every point of the
compact `K`, then `d(f k, f x) < ε` whenever `k ∈ K` and `d(k, x) < ρ`. -/
theorem exists_pos_forall_dist_lt_of_isCompact {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {K : Set X} (hK : IsCompact K)
    (hf : ∀ k ∈ K, ContinuousAt f k) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ k ∈ K, ∀ x, dist k x < ρ → dist (f k) (f x) < ε := by
  have h := hK.uniformContinuousAt_of_continuousAt f hf (dist_mem_uniformity hε)
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_uniformity_dist.1 h
  exact ⟨ρ, hρ, fun k hk x hx => hρs hx hk⟩

/-- A measure concentrated on compacts (`∀ η > 0, ∃` compact `K ⊆ D₀` with `L(Kᶜ) ≤ η`) is
concentrated on a separable set: the union of the compacts for `η = 1/(m+1)`. -/
theorem exists_isSeparable_measure_compl_eq_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {L : Measure X} {D₀ : Set X}
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    ∃ S : Set X, IsSeparable S ∧ L Sᶜ = 0 := by
  choose K hK _ hLK using fun m : ℕ => hcpt (1 / ((m : ℝ) + 1)) (by positivity)
  refine ⟨⋃ m, K m, IsSeparable.iUnion fun m => (hK m).isSeparable, ?_⟩
  have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [ENNReal.ofReal_zero] at this
  refine le_antisymm (ge_of_tendsto' ht fun m => ?_) bot_le
  exact (measure_mono (compl_subset_compl.2 (subset_iUnion K m))).trans (hLK m)

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Continuity of push-forwards in the bounded Lipschitz distance at a separable limit**: if
`L` is concentrated on a separable set and `Ψ` is continuous, then for every `ε > 0` there is
`δ > 0` with `d_BL(ν ∘ Ψ⁻¹, L ∘ Ψ⁻¹) < ε` for every probability measure `ν` with
`d_BL(ν, L) < δ`. This is the deterministic core of the conditional continuous mapping theorem
(used in the proof of Fang and Santos (2019), Theorem 3.2, display (S.46), where it is quoted
from Kosorok (2008), Theorem 10.8). Proof: `d_BL` metrizes weak convergence to a separable limit
(`tendsto_iff_tendsto_dBL_of_isSeparable`, van der Vaart and Wellner (2023), Theorem 1.12.4),
and weak convergence is preserved by continuous maps. -/
theorem exists_pos_dBL_map_lt {L : Measure X} [IsProbabilityMeasure L] {S : Set X}
    (hS : IsSeparable S) (hLS : L Sᶜ = 0) {Ψ : X → Y} (hΨ : Continuous Ψ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ ν : Measure X, IsProbabilityMeasure ν → dBL ν L < δ →
      dBL (ν.map Ψ) (L.map Ψ) < ε := by
  by_contra hcon
  push Not at hcon
  have hex : ∀ k : ℕ, ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      dBL ν L < 1 / ((k : ℝ) + 1) ∧ ε ≤ dBL (ν.map Ψ) (L.map Ψ) := fun k =>
    hcon _ (by positivity)
  choose ν hν hνL hνε using hex
  set νs : ℕ → ProbabilityMeasure X := fun k => ⟨ν k, hν k⟩
  set L' : ProbabilityMeasure X := ⟨L, inferInstance⟩
  have h1 : Tendsto νs atTop (𝓝 L') := by
    rw [tendsto_iff_tendsto_dBL_of_isSeparable hS (show (L' : Measure X) Sᶜ = 0 from hLS)]
    exact squeeze_zero (fun k => dBL_nonneg _ _) (fun k => (hνL k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous νs L' h1 hΨ
  have hS' : IsSeparable (closure (Ψ '' S)) := (hS.image hΨ).closure
  have hLS' : ((L'.map Ψ : ProbabilityMeasure Y) : Measure Y) (closure (Ψ '' S))ᶜ = 0 := by
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hΨ.measurable isClosed_closure.measurableSet.compl]
    refine measure_mono_null (fun x hx => ?_) hLS
    intro hxS
    exact hx (subset_closure (mem_image_of_mem Ψ hxS))
  rw [tendsto_iff_tendsto_dBL_of_isSeparable hS' hLS'] at h2
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds hε)).exists
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map] at hk
  exact (hνε k).not_gt hk

omit [BorelSpace Y] in
open scoped Classical in
/-- Two uniform laws on the same finite index set, close at the indices where a third family
`V` lies in the open enlargement `K^c` of a closed nonempty `K`: if `d(Y_w, Y'_w) ≤ ε` whenever
`V_w ∈ K^c`, then `d_BL(law Y, law Y') ≤ ε + 2(L(Kᶜ) + d_BL(law V, L)/c)` for `0 < c ≤ 1`.
(The bound behind display (S.44) of Fang and Santos (2019), with the conditional mass outside
`K^c` controlled through `avg_not_mem_thickening_le`.) -/
theorem dBL_unifLaw_le_of_close_on [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {W : Type*} [Fintype W] [Nonempty W] (A A' : W → Y)
    (V : W → X) (L : Measure X) [IsProbabilityMeasure L] {K : Set X} (hK : K.Nonempty)
    (hKc : IsClosed K) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hAA : ∀ w, V w ∈ thickening c K → dist (A w) (A' w) ≤ ε) :
    dBL (unifLaw A) (unifLaw A') ≤ ε + 2 * ((L Kᶜ).toReal + dBL (unifLaw V) L / c) := by
  have h2 := dBL_unifLaw_le_add A A' hε
  have hfrac : (Fintype.card W : ℝ)⁻¹ * ∑ I, (if ε < dist (A I) (A' I) then (1 : ℝ) else 0)
      ≤ (Fintype.card W : ℝ)⁻¹ * ∑ w, (if V w ∉ thickening c K then (1 : ℝ) else 0) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_)
      (inv_nonneg.2 (Nat.cast_nonneg _))
    by_cases h : ε < dist (A w) (A' w)
    · have hV : V w ∉ thickening c K := fun hV => absurd (hAA w hV) (not_le.2 h)
      simp [h, hV]
    · simp only [h, ↓reduceIte]
      split_ifs <;> norm_num
  have h3 := avg_not_mem_thickening_le V L hK hKc hc0 hc1
  linarith

/-- **Two image laws of one weight law, close where a third family lies near `K`** (the
integral form of `dBL_unifLaw_le_of_close_on`): for a probability measure `ξ` on a measurable
space `W` and a.e.-measurable `A, A' : W → Y`, `V : W → X`, if `d(A w, A' w) ≤ ε` for
`ξ`-almost every `w` with `V w ∈ K^c` (the open `c`-enlargement of a closed nonempty `K`), then
`d_BL(ξ ∘ A⁻¹, ξ ∘ A'⁻¹) ≤ ε + 2(L(Kᶜ) + d_BL(ξ ∘ V⁻¹, L)/c)` for `0 < c ≤ 1` and every
probability measure `L`. Proof: `|f(A w) − f(A' w)| ≤ ε + (2/c) min(c, d(V w, K))` pointwise for
`f ∈ BL₁`, and the bounded Lipschitz function `min(c, d(·, K))` (as on p. 526 of van der Vaart
and Wellner (2023)) has `L`-integral at most `c L(Kᶜ)`. -/
theorem dBL_map_le_of_close_on {W : Type*} [MeasurableSpace W] (ξ : Measure W)
    [IsProbabilityMeasure ξ] {A A' : W → Y} {V : W → X} (hA : AEMeasurable A ξ)
    (hA' : AEMeasurable A' ξ) (hV : AEMeasurable V ξ) (L : Measure X) [IsProbabilityMeasure L]
    {K : Set X} (hK : K.Nonempty) (hKc : IsClosed K) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hAA : ∀ᵐ w ∂ξ, V w ∈ thickening c K → dist (A w) (A' w) ≤ ε) :
    dBL (ξ.map A) (ξ.map A') ≤ ε + 2 * ((L Kᶜ).toReal + dBL (ξ.map V) L / c) := by
  set g : X → ℝ := fun z => min c (infDist z K) with hg
  have hg0 : ∀ z, 0 ≤ g z := fun z => le_min hc0.le infDist_nonneg
  have hgBL : g ∈ BL1 X := by
    refine ⟨fun z => ?_, ?_⟩
    · rw [abs_of_nonneg (hg0 z)]
      exact (min_le_left _ _).trans hc1
    · exact LipschitzWith.const_min (lipschitz_infDist_pt K) c
  have hgc : Continuous g := hgBL.2.continuous
  have hgint : Integrable (fun w => g (V w)) ξ :=
    Integrable.of_bound (hgc.measurable.comp_aemeasurable hV).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hgBL.1 _)
  have hgL : ∫ z, g z ∂L ≤ c * (L Kᶜ).toReal := by
    have hle : ∀ z, g z ≤ Kᶜ.indicator (fun _ => c) z := by
      intro z
      by_cases hz : z ∈ K
      · rw [indicator_of_notMem (by simpa using hz), hg]
        simp [infDist_zero_of_mem hz]
      · rw [indicator_of_mem hz]
        exact min_le_left _ _
    have hint : Integrable g L :=
      Integrable.of_bound hgc.measurable.aestronglyMeasurable 1
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hgBL.1 z)
    calc ∫ z, g z ∂L ≤ ∫ z, Kᶜ.indicator (fun _ => c) z ∂L :=
          integral_mono hint ((integrable_const c).indicator hKc.measurableSet.compl) hle
      _ = c * (L Kᶜ).toReal := by
          rw [integral_indicator_const _ hKc.measurableSet.compl, measureReal_def, smul_eq_mul,
            mul_comm]
  have hgV : ∫ w, g (V w) ∂ξ ≤ c * (L Kᶜ).toReal + dBL (ξ.map V) L := by
    have h3 := abs_integral_sub_le_dBL (μ := ξ.map V) (ν := L) hgBL
    rw [integral_map hV hgc.aestronglyMeasurable] at h3
    linarith [le_abs_self (∫ w, g (V w) ∂ξ - ∫ z, g z ∂L)]
  have hR : 0 ≤ ε + 2 * ((L Kᶜ).toReal + dBL (ξ.map V) L / c) := by
    have := dBL_nonneg (ξ.map V) L
    positivity
  refine Real.iSup_le (fun f => ?_) hR
  obtain ⟨f, hf⟩ := f
  have hfc : Continuous f := hf.2.continuous
  have hi : ∀ H : W → Y, AEMeasurable H ξ → Integrable (fun w => f (H w)) ξ := fun H hH =>
    Integrable.of_bound (hfc.measurable.comp_aemeasurable hH).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hf.1 _)
  simp only
  rw [integral_map hA hfc.aestronglyMeasurable, integral_map hA' hfc.aestronglyMeasurable,
    ← integral_sub (hi A hA) (hi A' hA')]
  have hpt : ∀ᵐ w ∂ξ, |f (A w) - f (A' w)| ≤ ε + 2 / c * g (V w) := by
    filter_upwards [hAA] with w hw
    by_cases hVw : V w ∈ thickening c K
    · have h1 := hf.2.dist_le_mul (A w) (A' w)
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
      have : 0 ≤ 2 / c * g (V w) := mul_nonneg (by positivity) (hg0 _)
      linarith [hw hVw]
    · have hge : c ≤ infDist (V w) K := by
        rw [mem_thickening_iff_infDist_lt hK, not_lt] at hVw
        exact hVw
      have hgv : g (V w) = c := min_eq_left hge
      rw [hgv, div_mul_cancel₀ _ hc0.ne']
      have := hf.1 (A w)
      have := hf.1 (A' w)
      calc |f (A w) - f (A' w)| ≤ |f (A w)| + |f (A' w)| := abs_sub _ _
        _ ≤ ε + 2 := by linarith
  calc |∫ w, (f (A w) - f (A' w)) ∂ξ| ≤ ∫ w, |f (A w) - f (A' w)| ∂ξ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ w, (ε + 2 / c * g (V w)) ∂ξ :=
        integral_mono_ae ((hi A hA).sub (hi A' hA')).abs
          ((integrable_const ε).add (hgint.const_mul _)) hpt
    _ = ε + 2 / c * ∫ w, g (V w) ∂ξ := by
        rw [integral_add (integrable_const ε) (hgint.const_mul _), integral_const,
          integral_const_mul]
        simp
    _ ≤ ε + 2 / c * (c * (L Kᶜ).toReal + dBL (ξ.map V) L) := by gcongr
    _ = ε + 2 * ((L Kᶜ).toReal + dBL (ξ.map V) L / c) := by
        field_simp

end SeparableTools

section Conditional

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped Classical in
/-- A deterministic bound in the style of the proofs of Theorems 3.10.11 and 3.10.13
(pp. 525–526), for one data point and a continuous linear (hence Lipschitz) `φ'`; the theorems
of this file now use `dBL_unifLaw_le_of_close_on` with `exists_pos_dBL_map_lt` instead, which
need only continuity of `φ'`. If the bootstrap atoms `Y_w` are within `ε` of `φ'(Z_w)` whenever
`Z_w ∈ K^c`, then
`d_BL(law_M Y, L ∘ φ'⁻¹) ≤ ε + 2(L(Kᶜ) + d_BL(law_M Z, L)/c) + max(‖φ'‖, 1) d_BL(law_M Z, L)`. -/
theorem dBL_unifLaw_le_of_close {W : Type*} [Fintype W] [Nonempty W] (Y : W → E) (Z : W → D)
    (φ' : D →L[ℝ] E) (L : Measure D) [IsProbabilityMeasure L] {K : Set D} (hK : K.Nonempty)
    (hKc : IsClosed K) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hYZ : ∀ w, Z w ∈ thickening c K → dist (Y w) (φ' (Z w)) ≤ ε) :
    dBL (unifLaw Y) (L.map φ') ≤ ε + 2 * ((L Kᶜ).toReal + dBL (unifLaw Z) L / c) +
      max (‖φ'‖₊ : ℝ) 1 * dBL (unifLaw Z) L := by
  have := isProbabilityMeasure_unifLaw Y
  have := isProbabilityMeasure_unifLaw Z
  have := isProbabilityMeasure_unifLaw (fun w => φ' (Z w))
  have : IsProbabilityMeasure (L.map φ') := inferInstance
  have h1 := dBL_triangle (unifLaw Y) (unifLaw fun w => φ' (Z w)) (L.map φ')
  have h2 := dBL_unifLaw_le_add Y (fun w => φ' (Z w)) hε
  have hfrac : (Fintype.card W : ℝ)⁻¹ * ∑ I, (if ε < dist (Y I) (φ' (Z I)) then (1 : ℝ) else 0)
      ≤ (Fintype.card W : ℝ)⁻¹ * ∑ w, (if Z w ∉ thickening c K then (1 : ℝ) else 0) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_)
      (inv_nonneg.2 (Nat.cast_nonneg _))
    by_cases h : ε < dist (Y w) (φ' (Z w))
    · have hZ : Z w ∉ thickening c K := fun hZ => absurd (hYZ w hZ) (not_le.2 h)
      simp [h, hZ]
    · simp only [h, ↓reduceIte]
      split_ifs <;> norm_num
  have h3 := avg_not_mem_thickening_le Z L hK hKc hc0 hc1
  have h4 : dBL (unifLaw fun w => φ' (Z w)) (L.map φ') ≤
      max (‖φ'‖₊ : ℝ) 1 * dBL (unifLaw Z) L := by
    rw [show (unifLaw fun w => φ' (Z w)) = (unifLaw Z).map φ' from
      (map_unifLaw Z φ'.measurable).symm]
    exact dBL_map_le_of_lipschitzWith φ'.lipschitzWith φ'.measurable
  linarith

omit [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D] in
/-- Sums of points of open enlargements: `x, y ∈ K^c` implies `x + y ∈ (K + K)^{2c}`. -/
theorem add_mem_thickening_image_add {K : Set D} {c : ℝ} {x y : D} (hx : x ∈ thickening c K)
    (hy : y ∈ thickening c K) :
    x + y ∈ thickening (2 * c) ((fun p : D × D => p.1 + p.2) '' (K ×ˢ K)) := by
  rw [mem_thickening_iff] at hx hy ⊢
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  exact ⟨a + b, ⟨(a, b), ⟨ha, hb⟩, rfl⟩, (dist_add_add_le x y a b).trans_lt (by linarith)⟩

omit [MeasurableSpace D] [BorelSpace D] [MeasurableSpace E] [BorelSpace E] in
/-- The algebra of the proof of Theorem 3.10.11 (p. 526) for a continuous linear `φ'`: with
`g(h) = r(φ(P + h/r) − φ(P))`, `r(φ(P̂) − φ(Pₙ)) − φ'(r(P̂ − Pₙ))` is the difference of the
remainders `g(h) − φ'(h)` at `h = r(P̂ − P)` and `h = r(Pₙ − P)`. The theorems of this file use
the version without linearity, `dist_smul_sub_sub_le_of_remainder`. -/
theorem dist_smul_sub_le_of_remainder {φ : D → E} {Dφ : Set D} {P Q R : D} (φ' : D →L[ℝ] E)
    {r : ℝ} (hr : r ≠ 0) (hQ : Q ∈ Dφ) (hR : R ∈ Dφ) {S : Set D} {ε : ℝ}
    (hn : ∀ x, P + r⁻¹ • x ∈ Dφ → x ∈ S → dist (r • (φ (P + r⁻¹ • x) - φ P)) (φ' x) < ε)
    (hQS : r • (Q - P) ∈ S) (hRS : r • (R - P) ∈ S) :
    dist (r • (φ R - φ Q)) (φ' (r • (R - Q))) ≤ 2 * ε := by
  have e : ∀ T, P + r⁻¹ • (r • (T - P)) = T := fun T => by
    rw [inv_smul_smul₀ hr, add_sub_cancel]
  have h1 := hn _ (by rw [e]; exact hR) hRS
  have h2 := hn _ (by rw [e]; exact hQ) hQS
  rw [e, dist_eq_norm] at h1 h2
  rw [dist_eq_norm]
  have hsplit : r • (φ R - φ Q) - φ' (r • (R - Q)) =
      (r • (φ R - φ P) - φ' (r • (R - P))) - (r • (φ Q - φ P) - φ' (r • (Q - P))) := by
    have : r • (R - Q) = r • (R - P) - r • (Q - P) := by rw [← smul_sub]; congr 1; abel
    rw [this, map_sub, smul_sub r (φ R) (φ Q), smul_sub r (φ R) (φ P),
      smul_sub r (φ Q) (φ P)]
    abel
  rw [hsplit]
  exact (norm_sub_le _ _).trans (by linarith)

/-- For a finite positive `τ : ℝ≥0∞`, `a > 0` and `k > 0` there is `η` with `0 < η ≤ a` and
`ofReal (k η) ≤ τ` (an arithmetic step of the bootstrap proofs, which bound an outer probability
by `k η` and must make it at most `τ`). -/
theorem exists_pos_le_ofReal_mul_le_of_ne_top {τ : ℝ≥0∞} (hτ : 0 < τ) (hτt : τ ≠ ∞) {a : ℝ}
    (ha : 0 < a) (k : ℝ) (hk : 0 < k) :
    ∃ η : ℝ, 0 < η ∧ η ≤ a ∧ ENNReal.ofReal (k * η) ≤ τ := by
  have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ.ne' hτt
  refine ⟨min a (τ.toReal / k), lt_min ha (by positivity), min_le_left _ _, ?_⟩
  have hle : k * min a (τ.toReal / k) ≤ τ.toReal := by
    have := min_le_right a (τ.toReal / k)
    calc k * min a (τ.toReal / k) ≤ k * (τ.toReal / k) := by gcongr
      _ = τ.toReal := by field_simp
  exact (ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_toReal hτt).le

omit [MeasurableSpace D] [BorelSpace D] [MeasurableSpace E] [BorelSpace E] in
/-- The algebra of the expansion (S.63) of Fang and Santos (2019) (Supplementary Appendix
p. 13), without linearity: with `g(h) = r(φ(P + h/r) − φ(P))`, the bootstrap statistic
`r(φ(R) − φ(Q))` differs from `φ'(r(R − Q) + r(Q − P)) − φ'(r(Q − P))` by the difference of the
remainders `g(h) − φ'(h)` at `h = r(R − P)` and `h = r(Q − P)`. -/
theorem dist_smul_sub_sub_le_of_remainder {φ : D → E} {Dφ : Set D} {P Q R : D} (φ' : D → E)
    {r : ℝ} (hr : r ≠ 0) (hQ : Q ∈ Dφ) (hR : R ∈ Dφ) {S : Set D} {ε : ℝ}
    (hn : ∀ x, P + r⁻¹ • x ∈ Dφ → x ∈ S → dist (r • (φ (P + r⁻¹ • x) - φ P)) (φ' x) < ε)
    (hQS : r • (Q - P) ∈ S) (hRS : r • (R - P) ∈ S) :
    dist (r • (φ R - φ Q)) (φ' (r • (R - Q) + r • (Q - P)) - φ' (r • (Q - P))) ≤ 2 * ε := by
  have e : ∀ T, P + r⁻¹ • (r • (T - P)) = T := fun T => by
    rw [inv_smul_smul₀ hr, add_sub_cancel]
  have h1 := hn _ (by rw [e]; exact hR) hRS
  have h2 := hn _ (by rw [e]; exact hQ) hQS
  rw [e, dist_eq_norm] at h1 h2
  have hsum : r • (R - Q) + r • (Q - P) = r • (R - P) := by
    rw [← smul_add, sub_add_sub_cancel]
  rw [dist_eq_norm, hsum]
  have hsplit : r • (φ R - φ Q) - (φ' (r • (R - P)) - φ' (r • (Q - P))) =
      (r • (φ R - φ P) - φ' (r • (R - P))) - (r • (φ Q - φ P) - φ' (r • (Q - P))) := by
    rw [smul_sub r (φ R) (φ Q), smul_sub r (φ R) (φ P), smul_sub r (φ Q) (φ P)]
    abel
  rw [hsplit]
  exact (norm_sub_le _ _).trans (by linarith)

/-- **The conditional delta method for an additive directional derivative, general bootstrap
weights** (the general form of van der Vaart and Wellner (2023), Theorem 3.10.11, p. 524, in the
book's setting of §3.10.3, p. 523: `P̂_n = P̂_n(X_n, M_n)` with arbitrary weights `M_n`; and of Fang
and Santos (2019), Theorem 3.1, sufficiency, p. 388, display (S.32) of the Supplementary Appendix
p. 7, for any bootstrap weights as in their Assumption 3 (i)). Model: the data live on `Ω_n`;
the weights on a measurable space `W_n` with a probability law `ξ_n`, so the conditional law of
`r_n(P̂_n − P_n)` given the data `ω` is `ξ_n ∘ (w ↦ r_n(P̂_n(ω, w) − P_n(ω)))⁻¹`. If `φ` is Hadamard
directionally differentiable at `P` tangentially to `D₀` with a derivative `φ'` that is
continuous on `D` and additive on `D₀`, where `D₀ + D₀ ⊆ D₀`, `r_n → ∞`, for all large `n`:
`P_n ∈ D_φ` and `P̂_n(ω, w) ∈ D_φ` for `ξ_n`-almost every `w`, and `w ↦ P̂_n(ω, w)`,
`w ↦ φ(P̂_n(ω, w))` are `ξ_n`-a.e. measurable for every `ω`; `r_n(P_n − P) ⇝ L` with `L`
concentrated on compacts inside `D₀`, and the bootstrap of `P_n` is consistent in outer
probability (`P*(d_BL(ξ_n ∘ (r_n(P̂_n − P_n))⁻¹, L) > ε) → 0`), then
`P*(d_BL(ξ_n ∘ (r_n(φ(P̂_n) − φ(P_n)))⁻¹, L ∘ φ'⁻¹) > ε) → 0`.

Measurability. Only the sections `w ↦ P̂_n(ω, w)` and `w ↦ φ(P̂_n(ω, w))` must be measurable
(for `φ` Borel measurable the second follows from the first); this is what makes the
push-forwards the conditional laws (Mathlib's `Measure.map` of a non-measurable map is a junk
point mass). No measurability in the data `ω` and no joint measurability is needed: the
probabilities in `ω` are outer probabilities. The book handles measurability through the second
lines of (3.10.9)–(3.10.10); these are
`HadamardDirDiff.condAsymptoticallyMeasurableOuterProb_of_additive_weights` in
`Statistics/DeltaMethodMeasurable.lean`.

Generality. Theorem 3.10.11 asks for Hadamard differentiability tangentially to a subspace `D₀`
(a linear derivative), the rate `√n`, and (after the book's Problem 3.10.18) a continuous linear
derivative on `D`. Here the derivative need only be directional, continuous and additive on
`D₀`; homogeneity is not used, and `D₀` need only be closed under addition (for instance a
convex cone; `0 ∈ D₀` is not needed). Limitation: `φ'` must be a continuous map on all of `D`,
not only on `D₀`; the book obtains such an extension by Problem 3.10.18 and Fang and Santos by
Dugundji's theorem (Remark 2.1), neither of which is formalized. The uniform-weight form is
`HadamardDirDiff.standardBootstrap_of_additive`; multiplier and wild bootstrap instances are in
`Statistics/DeltaMethodWild.lean`. Fang and Santos prove their direction through the joint weak
convergence (S.61) of `(r_n(θ̂*_n − θ₀), r_n(θ̂_n − θ₀))` (Lemma S.3.2) and the delta method for
`(θ₁, θ₂) ↦ φ(θ₁) − φ(θ₂)`; the book through the unconditional convergence of `r_n(P̂_n − P)`
(p. 526). The proof here is direct: the remainder bound on `(K ∪ (K + K))^δ` for a compact
`K ⊆ D₀` (`HadamardDirDiff.exists_eventually_dist_lt`), uniform continuity of `φ'` there, the
portmanteau bound for `r_n(P_n − P)`, the integral bound `dBL_map_le_of_close_on` for the
conditional laws, and the continuity of push-forwards in `d_BL` (`exists_pos_dBL_map_lt`). -/
theorem HadamardDirDiff.standardBootstrap_of_additive_weights {φ : D → E} {Dφ : Set D} {P : D}
    {D₀ : Set D} {φ' : D → E} (hφ : HadamardDirDiff φ Dφ P D₀ φ') (hφ' : Continuous φ')
    (hadd : ∀ x ∈ D₀, ∀ y ∈ D₀, x + y ∈ D₀)
    (hlin : ∀ x ∈ D₀, ∀ y ∈ D₀, φ' (x + y) = φ' x + φ' y) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]
    {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω, ∀ᵐ w ∂ξ n, Ph n ω w ∈ Dφ)
    (hPhm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Ph n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φ (Ph n ω w)) (ξ n)) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop
      (𝓝 0) := by
  have := WeakConv.isProbabilityMeasure hconv
  intro ε₀ hε₀
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  rcases eq_or_ne τ ∞ with rfl | hτt
  · exact Eventually.of_forall fun _ => le_top
  obtain ⟨η, hη0, hηa, hητ⟩ := exists_pos_le_ofReal_mul_le_of_ne_top hτ hτt
    (a := min (ε₀ / 16) (1 / 2)) (lt_min (by positivity) (by norm_num)) 3 three_pos
  have hηε : η ≤ ε₀ / 16 := hηa.trans (min_le_left _ _)
  have hη1 : η < 1 := (hηa.trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨K₀, hK₀, hK₀D, hLK₀⟩ := hcpt η hη0
  have hKne : K₀.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, compl_empty, measure_univ] at hLK₀
    have := ENNReal.one_le_ofReal.1 hLK₀
    linarith
  set Kp : Set D := K₀ ∪ (fun p : D × D => p.1 + p.2) '' (K₀ ×ˢ K₀) with hKpdef
  have hKp : IsCompact Kp := hK₀.union ((hK₀.prod hK₀).image continuous_add)
  have hKpD : Kp ⊆ D₀ := by
    refine union_subset hK₀D ?_
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact hadd _ (hK₀D ha) _ (hK₀D hb)
  have hK₀Kp : K₀ ⊆ Kp := subset_union_left
  set ε₁ : ℝ := ε₀ / 8 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, hev⟩ := hφ.exists_eventually_dist_lt hφ' hr hKp hKpD continuous_id hε₁0
  obtain ⟨ρ, hρ, hUC⟩ := exists_pos_forall_dist_lt_of_isCompact hKp
    (fun k _ => hφ'.continuousAt) hε₁0
  obtain ⟨S, hS, hLS⟩ := exists_isSeparable_measure_compl_eq_zero hcpt
  obtain ⟨δ₂, hδ₂, hCL⟩ := exists_pos_dBL_map_lt hS hLS hφ' hε₁0
  set c : ℝ := min (min (δ / 2) (ρ / 2)) 1 with hcdef
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcδ : 2 * c ≤ δ := by
    have := min_le_left (min (δ / 2) (ρ / 2)) 1
    have := min_le_left (δ / 2) (ρ / 2); linarith
  have hcρ : 2 * c ≤ ρ := by
    have := min_le_left (min (δ / 2) (ρ / 2)) 1
    have := min_le_right (δ / 2) (ρ / 2); linarith
  set c' : ℝ := min (c * η) (δ₂ / 2) with hc'def
  have hc'0 : 0 < c' := lt_min (by positivity) (by positivity)
  have hb := (ENNReal.tendsto_nhds_zero.1 (hboot c' hc'0)) (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.2 hη0)
  filter_upwards [hev, eventually_measure_not_mem_thickening_lt hconv hη0 hc0 hLK₀, hb,
    hr.eventually_gt_atTop 0, hPn, hPh, hPhm, hφm] with n hn h1 h2 hrn hPn' hPh' hPhm' hφm'
  have hsub : {ω | ε₀ < dBL ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
      (L.map φ')} ⊆ {ω | r n • (Pn n ω - P) ∉ thickening c K₀} ∪
        {ω | c' < dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L} := by
    intro ω hω
    by_contra hcon
    have hZ1 : r n • (Pn n ω - P) ∈ thickening c K₀ :=
      not_not.1 fun h => hcon (Or.inl h)
    have hdB : dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L ≤ c' :=
      not_lt.1 fun h => hcon (Or.inr h)
    change ε₀ < dBL ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ') at hω
    refine absurd hω (not_lt.2 ?_)
    have hV : AEMeasurable (fun w => r n • (Ph n ω w - Pn n ω)) (ξ n) :=
      (show Continuous fun x : D => r n • (x - Pn n ω) by fun_prop).measurable.comp_aemeasurable
        (hPhm' ω)
    have hA : AEMeasurable (fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (ξ n) :=
      (show Continuous fun y : E => r n • (y - φ (Pn n ω)) by
        fun_prop).measurable.comp_aemeasurable (hφm' ω)
    have hA' : AEMeasurable (fun w => φ' (r n • (Ph n ω w - Pn n ω))) (ξ n) :=
      hφ'.measurable.comp_aemeasurable hV
    have hT1 := dBL_map_le_of_close_on (ξ n) hA hA' hV L hKne hK₀.isClosed hc0 hc1
      (ε := 5 * ε₁) (by positivity) ?_
    · have hT2 : dBL ((ξ n).map fun w => φ' (r n • (Ph n ω w - Pn n ω))) (L.map φ') < ε₁ := by
        rw [show ((ξ n).map fun w => φ' (r n • (Ph n ω w - Pn n ω))) =
          ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)).map φ' from
          (AEMeasurable.map_map_of_aemeasurable hφ'.measurable.aemeasurable hV).symm]
        exact hCL _ inferInstance (hdB.trans_lt ((min_le_right _ _).trans_lt (by linarith)))
      have htri := dBL_triangle ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
        ((ξ n).map fun w => φ' (r n • (Ph n ω w - Pn n ω))) (L.map φ')
      have hLr : (L K₀ᶜ).toReal ≤ η := ENNReal.toReal_le_of_le_ofReal hη0.le hLK₀
      have hdc : dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L / c ≤ η := by
        rw [div_le_iff₀ hc0]
        nlinarith [min_le_left (c * η) (δ₂ / 2)]
      nlinarith
    · -- the expansion and the additivity of `φ'` at nearby points of `K₀`
      filter_upwards [hPh' ω] with w hPw hZ2
      have hQ : r n • (Pn n ω - P) ∈ thickening δ Kp :=
        thickening_subset_of_subset δ subset_union_left
          (thickening_mono (by linarith) _ hZ1)
      have hR : r n • (Ph n ω w - P) ∈ thickening δ Kp := by
        have := add_mem_thickening_image_add hZ2 hZ1
        rw [← smul_add, sub_add_sub_cancel] at this
        exact thickening_subset_of_subset δ subset_union_right (thickening_mono hcδ _ this)
      have hrem := dist_smul_sub_sub_le_of_remainder φ' hrn.ne' (hPn' ω) hPw
        (fun x hx hxS => hn x hx hxS) hQ hR
      obtain ⟨k₁, hk₁, hd₁⟩ := mem_thickening_iff.1 hZ2
      obtain ⟨k₂, hk₂, hd₂⟩ := mem_thickening_iff.1 hZ1
      have hk12 : k₁ + k₂ ∈ Kp := mem_union_right _ ⟨(k₁, k₂), ⟨hk₁, hk₂⟩, rfl⟩
      have u1 := hUC (k₁ + k₂) hk12 (r n • (Ph n ω w - Pn n ω) + r n • (Pn n ω - P)) (by
        rw [dist_comm]
        exact (dist_add_add_le _ _ _ _).trans_lt (by linarith))
      have u2 := hUC k₂ (hK₀Kp hk₂) (r n • (Pn n ω - P)) (by rw [dist_comm]; linarith)
      have u3 := hUC k₁ (hK₀Kp hk₁) (r n • (Ph n ω w - Pn n ω)) (by rw [dist_comm]; linarith)
      have hl := hlin k₁ (hK₀D hk₁) k₂ (hK₀D hk₂)
      have hlin3 : dist (φ' (r n • (Ph n ω w - Pn n ω) + r n • (Pn n ω - P)) -
          φ' (r n • (Pn n ω - P))) (φ' (r n • (Ph n ω w - Pn n ω))) ≤ 3 * ε₁ := by
        rw [dist_comm] at u1 u2 u3
        rw [dist_eq_norm] at u1 u2 u3 ⊢
        have he : φ' (r n • (Ph n ω w - Pn n ω) + r n • (Pn n ω - P)) -
            φ' (r n • (Pn n ω - P)) - φ' (r n • (Ph n ω w - Pn n ω)) =
            (φ' (r n • (Ph n ω w - Pn n ω) + r n • (Pn n ω - P)) - φ' (k₁ + k₂)) -
            (φ' (r n • (Pn n ω - P)) - φ' k₂) - (φ' (r n • (Ph n ω w - Pn n ω)) - φ' k₁) := by
          rw [hl]; abel
        rw [he]
        have n1 := norm_sub_le
          (φ' (r n • (Ph n ω w - Pn n ω) + r n • (Pn n ω - P)) - φ' (k₁ + k₂) -
            (φ' (r n • (Pn n ω - P)) - φ' k₂)) (φ' (r n • (Ph n ω w - Pn n ω)) - φ' k₁)
        have n2 := norm_sub_le
          (φ' (r n • (Ph n ω w - Pn n ω) + r n • (Pn n ω - P)) - φ' (k₁ + k₂))
          (φ' (r n • (Pn n ω - P)) - φ' k₂)
        linarith
      calc dist (r n • (φ (Ph n ω w) - φ (Pn n ω))) (φ' (r n • (Ph n ω w - Pn n ω)))
          ≤ dist (r n • (φ (Ph n ω w) - φ (Pn n ω)))
              (φ' (r n • (Ph n ω w - Pn n ω) + r n • (Pn n ω - P)) -
                φ' (r n • (Pn n ω - P))) +
            dist (φ' (r n • (Ph n ω w - Pn n ω) + r n • (Pn n ω - P)) -
                φ' (r n • (Pn n ω - P))) (φ' (r n • (Ph n ω w - Pn n ω))) :=
            dist_triangle _ _ _
        _ ≤ 2 * ε₁ + 3 * ε₁ := add_le_add hrem hlin3
        _ = 5 * ε₁ := by ring
  calc μ n {ω | ε₀ < dBL ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}
      ≤ μ n {ω | r n • (Pn n ω - P) ∉ thickening c K₀} +
        μ n {ω | c' < dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (2 * η) + ENNReal.ofReal η := add_le_add h1.le h2
    _ = ENNReal.ofReal (3 * η) := by
        rw [← ENNReal.ofReal_add (by positivity) hη0.le]; ring_nf
    _ ≤ τ := hητ

/-- **The conditional delta method for an additive directional derivative, uniform weights** (the
general form of van der Vaart and Wellner (2023), Theorem 3.10.11, p. 524, and of Fang and Santos
(2019), Theorem 3.1, sufficiency, p. 388, display (S.32) of the Supplementary Appendix p. 7, in
the library's uniform bootstrap model). Model (as in `Bootstrap/InProbability.lean`): the data
live on `Ω_n`; given the data `ω`, the bootstrap weights are uniform on a finite nonempty `W_n`,
so the conditional law of `r_n(P̂_n − P_n)` is `unifLaw fun w => r_n(P̂_n(ω, w) − P_n(ω))`. If `φ`
is Hadamard directionally differentiable at `P` tangentially to `D₀` with a derivative `φ'` that
is continuous on `D` and additive on `D₀`, where `D₀ + D₀ ⊆ D₀`, `P_n, P̂_n ∈ D_φ` for all large
`n`, `r_n → ∞`, `r_n(P_n − P) ⇝ L` with `L` concentrated on compacts inside `D₀`, and the
bootstrap of `P_n` is consistent in outer probability
(`P*(d_BL(law_w r_n(P̂_n − P_n), L) > ε) → 0`), then
`P*(d_BL(law_w r_n(φ(P̂_n) − φ(P_n)), L ∘ φ'⁻¹) > ε) → 0`.

The case `ξ_n = unifLaw id` (discrete σ-algebra on `W_n`, so no measurability is needed) of
`HadamardDirDiff.standardBootstrap_of_additive_weights`, through `unifLaw_eq_map_top`; see there
for the generality and the proof. `HadamardDiff.conditionalDeltaMethod` is the special case of a
subspace `D₀` and a continuous linear derivative. -/
theorem HadamardDirDiff.standardBootstrap_of_additive {φ : D → E} {Dφ : Set D} {P : D}
    {D₀ : Set D} {φ' : D → E} (hφ : HadamardDirDiff φ Dφ P D₀ φ') (hφ' : Continuous φ')
    (hadd : ∀ x ∈ D₀, ∀ y ∈ D₀, x + y ∈ D₀)
    (hlin : ∀ x ∈ D₀, ∀ y ∈ D₀, φ' (x + y) = φ' x + φ' y) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
    {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω w, Ph n ω w ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) := by
  have : ∀ n, @IsProbabilityMeasure (W n) ⊤ (@unifLaw (W n) (W n) _ ⊤ id) := fun n =>
    @isProbabilityMeasure_unifLaw (W n) (W n) _ ⊤ _ id
  have e1 : ∀ n ω, unifLaw (fun w => r n • (Ph n ω w - Pn n ω)) =
      @Measure.map (W n) D ⊤ _ (fun w => r n • (Ph n ω w - Pn n ω))
        (@unifLaw (W n) (W n) _ ⊤ id) := fun n ω => unifLaw_eq_map_top _
  have e2 : ∀ n ω, unifLaw (fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) =
      @Measure.map (W n) E ⊤ _ (fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
        (@unifLaw (W n) (W n) _ ⊤ id) := fun n ω => unifLaw_eq_map_top _
  simp only [e1] at hboot
  simp only [e2]
  exact @HadamardDirDiff.standardBootstrap_of_additive_weights D E _ _ _ _ _ _ _ _ φ Dφ P D₀ φ'
    hφ hφ' hadd hlin r hr Ω _ μ _ W (fun _ => ⊤) (fun n => @unifLaw (W n) (W n) _ ⊤ id) this
    Pn Ph hPn (hPh.mono fun n h ω => Eventually.of_forall (h ω))
    (Eventually.of_forall fun n ω => measurable_from_top.aemeasurable)
    (Eventually.of_forall fun n ω => measurable_from_top.aemeasurable) L hconv hcpt hboot

/-- **Theorem 3.10.11** (conditional delta method in probability, p. 524). Model (the library's
bootstrap model, as in `Bootstrap/InProbability.lean`): the data live on `Ω_n`; given the data
`ω`, the bootstrap weights are uniform on a finite nonempty set `W_n` (for Efron's bootstrap
`W_n = (Fin n → Fin n)`), so the conditional law of `r_n(P̂_n − P_n)` is the uniform law
`unifLaw fun w => r_n (P̂_n(ω, w) − P_n(ω))`, and the first line of (3.10.9) in outer
probability is `P*(d_BL(that law, L) > ε) → 0`. Assume `φ` Hadamard differentiable at `P`
tangentially to the subspace `D₀`, `P_n, P̂_n ∈ D_φ`, `r_n(P_n − P) ⇝ L`. Then the first line
of (3.10.10) holds in outer probability: `P*(d_BL(law_M r_n(φ(P̂_n) − φ(P_n)), L ∘ φ'⁻¹) > ε) → 0`.

Deviations: general rates `r_n → ∞` (the book: `√n`); the derivative is a continuous linear map
on all of `D` (the book reduces to this case by Problem 3.10.18, an extension into a larger
Banach space, which is not formalized); "`G` separable with values in `D₀`" is used in the
form "`L` is concentrated on compacts inside `D₀`" (`∀ η > 0, ∃ K ⊆ D₀` compact with
`L(Kᶜ) ≤ η`, implied by a tight `G` with values in `D₀`). This is the first line of (3.10.10);
the second line, for general weight laws, is
`HadamardDiff.conditionalDeltaMethod_condAsymptoticallyMeasurableOuterProb`
(`Statistics/DeltaMethodMeasurable.lean`). This is the special case of
`HadamardDirDiff.standardBootstrap_of_additive` (a directional derivative that is merely
continuous on `D` and additive on a set `D₀` closed under addition), which gives the proof:
direct, not through the unconditional convergence of `r_n(P̂_n − P)` used by the book (p. 526). -/
theorem HadamardDiff.conditionalDeltaMethod {φ : D → E} {Dφ : Set D} {P : D}
    {D₀ : Submodule ℝ D} {φ' : D →L[ℝ] E} (hφ : HadamardDiff φ Dφ P D₀ φ') {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D}
    (hPn : ∀ n ω, Pn n ω ∈ Dφ) (hPh : ∀ n ω w, Ph n ω w ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set D) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) :=
  hφ.hadamardDirDiff.standardBootstrap_of_additive φ'.continuous
    (fun _ hx _ hy => D₀.add_mem hx hy) (fun x _ y _ => map_add φ' x y) hr
    (Eventually.of_forall hPn) (Eventually.of_forall hPh) hconv hcpt hboot

/-- **Uniform Hadamard differentiability**, display (3.10.12) (p. 524):
`(φ(P_n + t_n h_n) − φ(P_n))/t_n → φ'_P(h)` for all `t_n ↓ 0`, `P_n → P`, `h_n → h ∈ D₀` with
`P_n, P_n + t_n h_n ∈ D_φ`. As in `HadamardDirDiff`, `t_n ↓ 0` is read as `t_n > 0`,
`t_n → 0`, which is equivalent (every positive null sequence has a decreasing subsequence, and
the condition passes to subsequences of all the sequences jointly); the derivative is a total
map whose values off `D₀` are irrelevant (continuity and linearity are imposed separately where
used). Named `...DirDiff` under the library's convention: only increments `t_n > 0` are used
and the derivative is not assumed linear (the book's `φ'_P` is continuous linear). -/
def UniformHadamardDirDiff (φ : D → E) (Dφ : Set D) (P : D) (D₀ : Set D) (φ' : D → E) : Prop :=
  ∀ (t : ℕ → ℝ) (Q : ℕ → D) (h : ℕ → D) (h₀ : D), h₀ ∈ D₀ → (∀ n, 0 < t n) →
    Tendsto t atTop (𝓝 0) → Tendsto Q atTop (𝓝 P) → Tendsto h atTop (𝓝 h₀) →
    (∀ n, Q n ∈ Dφ) → (∀ n, Q n + t n • h n ∈ Dφ) →
    Tendsto (fun n => (t n)⁻¹ • (φ (Q n + t n • h n) - φ (Q n))) atTop (𝓝 (φ' h₀))

@[deprecated UniformHadamardDirDiff (since := "2026-11-10")]
alias UniformHadamardDiff := UniformHadamardDirDiff

omit [MeasurableSpace D] [BorelSpace D] [MeasurableSpace E] [BorelSpace E] in
/-- The uniformity step of the proof of Theorem 3.10.13 (p. 526): under (3.10.12), for a compact
`K ⊆ D₀` and `ε > 0` there are `δ, η > 0` with
`‖(φ(P' + th) − φ(P'))/t − φ'_P(h)‖ < ε` for all `P' ∈ D_φ` with `‖P' − P‖ < η`, all
`0 < t < η` and all `h ∈ K^δ` with `P' + th ∈ D_φ`. -/
theorem UniformHadamardDirDiff.exists_dist_lt {φ : D → E} {Dφ : Set D} {P : D} {D₀ : Set D}
    {φ' : D → E} (hU : UniformHadamardDirDiff φ Dφ P D₀ φ') (hφ' : Continuous φ') {K : Set D}
    (hK : IsCompact K) (hKD : K ⊆ D₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ η > 0, ∀ Q ∈ Dφ, dist Q P < η → ∀ t : ℝ, 0 < t → t < η →
      ∀ x ∈ thickening δ K, Q + t • x ∈ Dφ →
        dist (t⁻¹ • (φ (Q + t • x) - φ Q)) (φ' x) < ε := by
  by_contra hcon
  push Not at hcon
  have hex := fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity) (1 / ((j : ℝ) + 1))
    (by positivity)
  choose Q hQ hQd t ht htj x hx hxD hxε using hex
  have hk : ∀ j, ∃ k ∈ K, dist (x j) k < 1 / ((j : ℝ) + 1) := fun j =>
    mem_thickening_iff.1 (hx j)
  choose k hkK hkd using hk
  obtain ⟨a, haK, ψ, hψ, hkψ⟩ := hK.tendsto_subseq hkK
  have hj0 : Tendsto (fun j => 1 / ((ψ j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
  have hxψ : Tendsto (fun j => x (ψ j)) atTop (𝓝 a) := by
    refine hkψ.congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hj0
    rw [dist_comm]; exact (hkd (ψ j)).le
  have htψ : Tendsto (fun j => t (ψ j)) atTop (𝓝 0) :=
    squeeze_zero (fun j => (ht _).le) (fun j => (htj _).le) hj0
  have hQψ : Tendsto (fun j => Q (ψ j)) atTop (𝓝 P) :=
    tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun j => (hQd _).le) hj0)
  have h1 := hU (fun j => t (ψ j)) (fun j => Q (ψ j)) (fun j => x (ψ j)) a (hKD haK)
    (fun j => ht _) htψ hQψ hxψ (fun j => hQ _) (fun j => hxD _)
  have h3 := h1.dist ((hφ'.tendsto a).comp hxψ)
  rw [dist_self] at h3
  obtain ⟨j, hj⟩ := (h3.eventually (gt_mem_nhds hε)).exists
  exact (hxε (ψ j)).not_gt hj

@[deprecated UniformHadamardDirDiff.exists_dist_lt (since := "2026-11-10")]
alias UniformHadamardDiff.exists_dist_lt := UniformHadamardDirDiff.exists_dist_lt

/-- **Theorem 3.10.13** (conditional delta method almost surely, p. 524) in general form, for
general bootstrap weights (the book's setting of §3.10.3, p. 523; see
`HadamardDirDiff.standardBootstrap_of_additive_weights` for the model), with the data on one
probability space `(Ω, μ)` and the weights on measurable spaces `W_n` with laws `ξ_n`. If `φ`
satisfies (3.10.12) at `P` tangentially to a set `D₀` with a derivative `φ'` continuous on `D`,
`r_n → ∞`, `P_n → P` almost surely, `d_BL(ξ_n ∘ (r_n(P̂_n − P_n))⁻¹, L) → 0` almost surely with `L`
concentrated on compacts inside `D₀`, and for almost every `ω`, for all large `n` (depending on
`ω`): `P_n(ω) ∈ D_φ`, `P̂_n(ω, w) ∈ D_φ` for `ξ_n`-almost every `w`, and `w ↦ P̂_n(ω, w)`,
`w ↦ φ(P̂_n(ω, w))` are `ξ_n`-a.e. measurable, then
`d_BL(ξ_n ∘ (r_n(φ(P̂_n) − φ(P_n)))⁻¹, L ∘ φ'⁻¹) → 0` almost surely.

Generality. As `UniformHadamardDirDiff.conditionalDeltaMethod_ae_of_continuous` (the uniform-weight
case, a corollary), with arbitrary weight laws, and with the domain and measurability conditions
required only along almost every data sequence and only eventually. -/
theorem UniformHadamardDirDiff.conditionalDeltaMethod_ae_weights {φ : D → E}
    {Dφ : Set D} {P : D} {D₀ : Set D} {φ' : D → E} (hU : UniformHadamardDirDiff φ Dφ P D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
    {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)] {Pn : ℕ → Ω → D}
    {Ph : ∀ n, Ω → W n → D}
    (hreg : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Pn n ω ∈ Dφ ∧ (∀ᵐ w ∂ξ n, Ph n ω w ∈ Dφ) ∧
      AEMeasurable (Ph n ω) (ξ n) ∧ AEMeasurable (fun w => φ (Ph n ω w)) (ξ n))
    {L : Measure D} [IsProbabilityMeasure L]
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hPas : ∀ᵐ ω ∂μ, Tendsto (fun n => Pn n ω) atTop (𝓝 P))
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
      (L.map φ')) atTop (𝓝 0) := by
  obtain ⟨S, hS, hLS⟩ := exists_isSeparable_measure_compl_eq_zero hcpt
  filter_upwards [hPas, hboot, hreg] with ω h1 h2 h3
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  set η : ℝ := min (ε₀ / 16) (1 / 2) with hηdef
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hηε : η ≤ ε₀ / 16 := min_le_left _ _
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨K, hK, hKD, hLK⟩ := hcpt η hη0
  have hKne : K.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, compl_empty, measure_univ] at hLK
    have := ENNReal.one_le_ofReal.1 hLK
    linarith
  obtain ⟨δ₂, hδ₂, hCL⟩ := exists_pos_dBL_map_lt hS hLS hφ' (ε := ε₀ / 4) (by positivity)
  obtain ⟨δ, hδ, η', hη', hunif⟩ := hU.exists_dist_lt hφ' hK hKD (ε := ε₀ / 4) (by positivity)
  set c : ℝ := min δ 1 with hcdef
  have hc0 : 0 < c := lt_min hδ one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcδ : c ≤ δ := min_le_left _ _
  set c' : ℝ := min (c * η) (δ₂ / 2) with hc'def
  have hc'0 : 0 < c' := lt_min (by positivity) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.1 h1) η' hη',
    (tendsto_inv_atTop_zero.comp hr).eventually (gt_mem_nhds hη'),
    (Metric.tendsto_nhds.1 h2) c' hc'0, hr.eventually_gt_atTop 0, h3]
    with n hn1 hn2 hn3 hrn hn4
  obtain ⟨hPn', hPh', hPhm', hφm'⟩ := hn4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)] at hn3 ⊢
  have hV : AEMeasurable (fun w => r n • (Ph n ω w - Pn n ω)) (ξ n) :=
    (show Continuous fun x : D => r n • (x - Pn n ω) by fun_prop).measurable.comp_aemeasurable
      hPhm'
  have hA : AEMeasurable (fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (ξ n) :=
    (show Continuous fun y : E => r n • (y - φ (Pn n ω)) by
      fun_prop).measurable.comp_aemeasurable hφm'
  have hA' : AEMeasurable (fun w => φ' (r n • (Ph n ω w - Pn n ω))) (ξ n) :=
    hφ'.measurable.comp_aemeasurable hV
  have hT1 := dBL_map_le_of_close_on (ξ n) hA hA' hV L hKne hK.isClosed hc0 hc1
    (ε := ε₀ / 4) (by positivity) ?_
  · have hT2 : dBL ((ξ n).map fun w => φ' (r n • (Ph n ω w - Pn n ω))) (L.map φ') < ε₀ / 4 := by
      rw [show ((ξ n).map fun w => φ' (r n • (Ph n ω w - Pn n ω))) =
        ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)).map φ' from
        (AEMeasurable.map_map_of_aemeasurable hφ'.measurable.aemeasurable hV).symm]
      exact hCL _ inferInstance (hn3.trans_le ((min_le_right _ _).trans (by linarith)))
    have htri := dBL_triangle ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
      ((ξ n).map fun w => φ' (r n • (Ph n ω w - Pn n ω))) (L.map φ')
    have hLr : (L Kᶜ).toReal ≤ η := ENNReal.toReal_le_of_le_ofReal hη0.le hLK
    have hdc : dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L / c ≤ η := by
      rw [div_le_iff₀ hc0]
      nlinarith [min_le_left (c * η) (δ₂ / 2)]
    nlinarith
  · filter_upwards [hPh'] with w hPw hZ2
    have e : Pn n ω + (r n)⁻¹ • (r n • (Ph n ω w - Pn n ω)) = Ph n ω w := by
      rw [inv_smul_smul₀ hrn.ne', add_sub_cancel]
    have := hunif (Pn n ω) hPn' hn1 (r n)⁻¹ (inv_pos.2 hrn) hn2 _
      (thickening_mono hcδ _ hZ2) (by rw [e]; exact hPw)
    rw [e, inv_inv] at this
    exact this.le

/-- **Theorem 3.10.13** (conditional delta method almost surely, p. 524) in general form, in the
library's uniform bootstrap model (see `HadamardDirDiff.standardBootstrap_of_additive`), with the
data on one probability space `(Ω, μ)`. If `φ` satisfies (3.10.12) at `P` tangentially to a set
`D₀` with a derivative `φ'` continuous on `D`, `P_n, P̂_n ∈ D_φ` for all large `n`, `r_n → ∞`,
`P_n → P` almost surely and `d_BL(law_M r_n(P̂_n − P_n), L) → 0` almost surely, with `L`
concentrated on compacts inside `D₀`, then `d_BL(law_M r_n(φ(P̂_n) − φ(P_n)), L ∘ φ'⁻¹) → 0`
almost surely. The case `ξ_n = unifLaw id` of
`UniformHadamardDirDiff.conditionalDeltaMethod_ae_weights` (general bootstrap weights).

Generality. The book takes `D₀` a subspace (so that `φ'` is linear) and, through
Problem 3.10.18, a continuous linear derivative on `D`; neither linearity nor any structure of
`D₀` is used here (not even `0 ∈ D₀`): the uniformity (3.10.12) controls each bootstrap atom
directly. No additivity hypothesis is needed because (3.10.12) itself forces
`φ'(h + k) = φ'(h) + φ'(k)` for `h, k, h + k ∈ D₀` whenever `P`, `P + t_n h` and
`P + t_n(h + k)` lie in `D_φ` along some `t_n ↓ 0` (take `Q_n = P + t_n h`), consistent with the
necessity of additivity in Fang and Santos (2019), Theorem 3.1 (this implication is not
formalized). Limitation: `φ'` must be continuous on all of `D` (the book: a continuous linear
`φ'_P` on `D₀`, extended by Problem 3.10.18, which is not applied here). The bounded Lipschitz step
for `φ'`, which the book's proof makes with a Lipschitz (linear) `φ'`, is replaced by the continuity
of push-forwards in `d_BL` at the separable limit `L` (`exists_pos_dBL_map_lt`), so continuity of
`φ'` suffices. The hypothesis `√n(P_n − P) ⇝ G` of the book is not used (p. 526) and is omitted.
"Almost surely" is `∀ᵐ` (see `UniformHadamardDirDiff.conditionalDeltaMethod_ae` for this and the
remaining deviations). -/
theorem UniformHadamardDirDiff.conditionalDeltaMethod_ae_of_continuous {φ : D → E}
    {Dφ : Set D} {P : D} {D₀ : Set D} {φ' : D → E} (hU : UniformHadamardDirDiff φ Dφ P D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, Nonempty (W n)] {Pn : ℕ → Ω → D} {Ph : ∀ n, Ω → W n → D}
    (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ) (hPh : ∀ᶠ n in atTop, ∀ ω w, Ph n ω w ∈ Dφ)
    {L : Measure D} [IsProbabilityMeasure L]
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hPas : ∀ᵐ ω ∂μ, Tendsto (fun n => Pn n ω) atTop (𝓝 P))
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
      (L.map φ')) atTop (𝓝 0) := by
  have : ∀ n, @IsProbabilityMeasure (W n) ⊤ (@unifLaw (W n) (W n) _ ⊤ id) := fun n =>
    @isProbabilityMeasure_unifLaw (W n) (W n) _ ⊤ _ id
  have e1 : ∀ n ω, unifLaw (fun w => r n • (Ph n ω w - Pn n ω)) =
      @Measure.map (W n) D ⊤ _ (fun w => r n • (Ph n ω w - Pn n ω))
        (@unifLaw (W n) (W n) _ ⊤ id) := fun n ω => unifLaw_eq_map_top _
  have e2 : ∀ n ω, unifLaw (fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) =
      @Measure.map (W n) E ⊤ _ (fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
        (@unifLaw (W n) (W n) _ ⊤ id) := fun n ω => unifLaw_eq_map_top _
  simp only [e1] at hboot
  simp only [e2]
  exact @UniformHadamardDirDiff.conditionalDeltaMethod_ae_weights D E _ _ _ _ _ _ _ _ φ Dφ P
    D₀ φ' hU hφ' r hr Ω _ μ W (fun _ => ⊤) (fun n => @unifLaw (W n) (W n) _ ⊤ id) this Pn Ph
    (Eventually.of_forall fun ω => (hPn.and hPh).mono fun n h =>
      ⟨h.1 ω, Eventually.of_forall (h.2 ω), measurable_from_top.aemeasurable,
        measurable_from_top.aemeasurable⟩) L _ hcpt hPas hboot

/-- **Theorem 3.10.13** (conditional delta method almost surely, p. 524), in the library's
bootstrap model (see `HadamardDiff.conditionalDeltaMethod`), with the data on one probability
space `(Ω, μ)`. If `φ` satisfies (3.10.12) at `P` tangentially to the subspace `D₀`, with a
continuous linear derivative, `P_n, P̂_n ∈ D_φ`, `P_n → P` almost surely and
`d_BL(law_M r_n(P̂_n − P_n), L) → 0` almost surely, then
`d_BL(law_M r_n(φ(P̂_n) − φ(P_n)), L ∘ φ'⁻¹) → 0` almost surely.

Deviations: "almost surely" is `∀ᵐ` (the failure set has outer measure zero), as in
`Bootstrap/AlmostSure.lean`; the book's outer almost sure convergence (Definition 1.9.1 (iii))
would also require measurable majorants, which are not formalized here (the bounds of the proof
are pointwise in the data, so they transfer to measurable majorants, but this is not carried
out). The hypothesis `√n(P_n − P) ⇝ G` is not used by the proof (p. 526) and is omitted. As in
Theorem 3.10.11 the rate is general, "`G` tight with values in `D₀`" is used as "`L` is
concentrated on compacts inside `D₀`", and this is the first line of (3.10.10) (the second
line, under outer almost sure `P_n → P`, is
`UniformHadamardDirDiff.conditionalDeltaMethod_condAsymptoticallyMeasurableAS`). This
is the special case (a subspace `D₀`, a continuous linear derivative on `D`, `P_n, P̂_n ∈ D_φ` for
every `n`) of `UniformHadamardDirDiff.conditionalDeltaMethod_ae_of_continuous`, which needs neither
linearity nor any structure of `D₀`. -/
theorem UniformHadamardDirDiff.conditionalDeltaMethod_ae {φ : D → E} {Dφ : Set D} {P : D}
    {D₀ : Submodule ℝ D} {φ' : D →L[ℝ] E} (hU : UniformHadamardDirDiff φ Dφ P D₀ φ') {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] {Pn : ℕ → Ω → D}
    {Ph : ∀ n, Ω → W n → D} (hPn : ∀ n ω, Pn n ω ∈ Dφ) (hPh : ∀ n ω w, Ph n ω w ∈ Dφ)
    {L : Measure D} [IsProbabilityMeasure L]
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set D) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hPas : ∀ᵐ ω ∂μ, Tendsto (fun n => Pn n ω) atTop (𝓝 P))
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
      (L.map φ')) atTop (𝓝 0) :=
  hU.conditionalDeltaMethod_ae_of_continuous φ'.continuous hr (Eventually.of_forall hPn)
    (Eventually.of_forall hPh) hcpt hPas hboot

@[deprecated UniformHadamardDirDiff.conditionalDeltaMethod_ae (since := "2026-11-10")]
alias UniformHadamardDiff.conditionalDeltaMethod_ae :=
  UniformHadamardDirDiff.conditionalDeltaMethod_ae

/-- **The conditional delta method for Efron's bootstrap** (van der Vaart and Wellner (2023),
Theorem 3.10.11 and the statement after it, pp. 523–524; the bootstrap of §3.7.1), for an
additive directional derivative: for data `X₀, X₁, …` on `(Ω, μ)`, an estimator
`P_n ∈ ℓ^∞(𝓕)` and the bootstrap version `P̂_n = P_n + n^{-1/2} Ĝ_n` with
`Ĝ_n = bootProcLInf hG (X₀, …, X_{n−1})` the Efron bootstrap process (so that
`√n(P̂_n − P_n) = Ĝ_n`): if `φ` is Hadamard directionally differentiable at `P` tangentially to
`D₀`, with a derivative continuous on all of `ℓ^∞(𝓕)` and additive on `D₀`, where
`D₀ + D₀ ⊆ D₀`, `P_n, P̂_n ∈ D_φ` for all large `n`, `√n(P_n − P) ⇝ ν` with `ν` concentrated on
compacts inside `D₀`, and the bootstrap is consistent in probability,
`P*(d_BL(bootLawLInf hG (X₀, …, X_{n−1}), ν) > ε) → 0` (the conclusion of
`tendsto_measure_dBL_bootLawLInf`, Theorem 3.7.1), then the bootstrap of `φ` is consistent in
probability: `P*(d_BL(law_M √n(φ(P̂_n) − φ(P_n)), ν ∘ φ'⁻¹) > ε) → 0`. The instance
`W_n = (Fin n → Fin n)` of `HadamardDirDiff.standardBootstrap_of_additive`; the book's case (a
subspace `D₀`, a continuous linear derivative) is `HadamardDiff.conditionalDeltaMethod_efron`. -/
theorem HadamardDirDiff.standardBootstrap_of_additive_efron {𝒳 : Type*} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}
    {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {φ : LInf 𝓕 → E}
    {Dφ : Set (LInf 𝓕)} {P : LInf 𝓕} {D₀ : Set (LInf 𝓕)} {φ' : LInf 𝓕 → E}
    (hφ : HadamardDirDiff φ Dφ P D₀ φ') (hφ' : Continuous φ')
    (hadd : ∀ x ∈ D₀, ∀ y ∈ D₀, x + y ∈ D₀)
    (hlin : ∀ x ∈ D₀, ∀ y ∈ D₀, φ' (x + y) = φ' x + φ' y) {Pn : ℕ → Ω → LInf 𝓕}
    (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω I,
      Pn n ω + (√(n : ℝ))⁻¹ • bootProcLInf hG (fun i : Fin n => X i ω) I ∈ Dφ)
    {ν : Measure (LInf 𝓕)}
    (hconv : WeakConv (fun _ : ℕ => μ) (fun n ω => √(n : ℝ) • (Pn n ω - P)) atTop ν)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ ν Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG
      (fun i : Fin n => X i ω)) ν}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < dBL (unifLaw fun I : Fin n → Fin n =>
      √(n : ℝ) • (φ (Pn n ω + (√(n : ℝ))⁻¹ • bootProcLInf hG (fun i : Fin n => X i ω) I) -
        φ (Pn n ω))) (ν.map φ')}) atTop (𝓝 0) := by
  have : ∀ n, Nonempty (Fin n → Fin n) := fun n => ⟨id⟩
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine hφ.standardBootstrap_of_additive hφ' hadd hlin hr (Ω := fun _ => Ω)
    (μ := fun _ => μ) (W := fun n => Fin n → Fin n) (Pn := Pn)
    (Ph := fun n ω I => Pn n ω + (√(n : ℝ))⁻¹ • bootProcLInf hG (fun i : Fin n => X i ω) I)
    hPn hPh hconv hcpt fun ε hε => (hboot ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
  simp only [add_sub_cancel_left, smul_inv_smul₀ hs]
  rfl

/-- **Theorem 3.10.11 for Efron's bootstrap** (pp. 523–524; the bootstrap of §3.7.1): for data
`X₀, X₁, …` on `(Ω, μ)`, an estimator `P_n ∈ ℓ^∞(𝓕)` and the bootstrap version
`P̂_n = P_n + n^{-1/2} Ĝ_n` with `Ĝ_n = bootProcLInf hG (X₀, …, X_{n−1})` the Efron bootstrap
process (so that `√n(P̂_n − P_n) = Ĝ_n`): if `φ` is Hadamard differentiable at `P` tangentially
to the subspace `D₀` with a continuous linear derivative, `√n(P_n − P) ⇝ ν` and the bootstrap is
consistent in probability, `P*(d_BL(bootLawLInf hG (X₀, …, X_{n−1}), ν) > ε) → 0` (the
conclusion of `tendsto_measure_dBL_bootLawLInf`, Theorem 3.7.1), then the bootstrap of
`φ` is consistent in probability: `P*(d_BL(law_M √n(φ(P̂_n) − φ(P_n)), ν ∘ φ'⁻¹) > ε) → 0`.
For the empirical measure `P_n = ℙ_n` this is the statement after Theorem 3.10.11 (p. 524). The
special case of `HadamardDirDiff.standardBootstrap_of_additive_efron` (a directional derivative
continuous on `ℓ^∞(𝓕)` and additive on a set `D₀` closed under addition). -/
theorem HadamardDiff.conditionalDeltaMethod_efron {𝒳 : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)}
    {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {φ : LInf 𝓕 → E} {Dφ : Set (LInf 𝓕)}
    {P : LInf 𝓕} {D₀ : Submodule ℝ (LInf 𝓕)} {φ' : LInf 𝓕 →L[ℝ] E}
    (hφ : HadamardDiff φ Dφ P D₀ φ') {Pn : ℕ → Ω → LInf 𝓕} (hPn : ∀ n ω, Pn n ω ∈ Dφ)
    (hPh : ∀ n ω I, Pn n ω + (√(n : ℝ))⁻¹ • bootProcLInf hG (fun i : Fin n => X i ω) I ∈ Dφ)
    {ν : Measure (LInf 𝓕)}
    (hconv : WeakConv (fun _ : ℕ => μ) (fun n ω => √(n : ℝ) • (Pn n ω - P)) atTop ν)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set (LInf 𝓕)) ∧
      ν Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG
      (fun i : Fin n => X i ω)) ν}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < dBL (unifLaw fun I : Fin n → Fin n =>
      √(n : ℝ) • (φ (Pn n ω + (√(n : ℝ))⁻¹ • bootProcLInf hG (fun i : Fin n => X i ω) I) -
        φ (Pn n ω))) (ν.map φ')}) atTop (𝓝 0) :=
  hφ.hadamardDirDiff.standardBootstrap_of_additive_efron hG φ'.continuous
    (fun _ hx _ hy => D₀.add_mem hx hy) (fun x _ y _ => map_add φ' x y)
    (Eventually.of_forall hPn) (Eventually.of_forall hPh) hconv hcpt hboot

end Conditional

end EmpiricalProcess
