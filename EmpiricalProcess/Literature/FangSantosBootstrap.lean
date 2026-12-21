/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethod
import EmpiricalProcess.Weak.Metrization

/-!
# Fang and Santos (2019): the bootstrap for directionally differentiable functionals

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Section 3 (pp. 386–397), and its Supplementary Appendix (proofs in §S.2,
pp. 7–10; Lemmas S.3.6 and S.3.8, pp. 22–25; Theorem S.3.1, p. 13). Definitions and the delta
method (Section 2) are in `Literature/FangSantos.lean`; the conditional delta method of van der
Vaart and Wellner (2023), §3.10.3, is in `Statistics/DeltaMethod.lean`.

## The bootstrap model

As in `Statistics/DeltaMethod.lean`: the data live on probability spaces `Ω_n`; the bootstrap
weights live on a measurable space `W_n` with a probability law `ξ_n` (the paper's `{W_i}`,
independent of the data, Assumption 3 (i)), and the conditional law of a bootstrap statistic
`T_n(ω, ·)` given the data `ω` is the push-forward `ξ_n ∘ T_n(ω, ·)⁻¹`, for `T_n(ω, ·)`
`ξ_n`-a.e. measurable. Bootstrap consistency (Assumption 3 (ii), p. 387, and display (20)) is
`P*(d_BL(ξ_n ∘ T_n(ω, ·)⁻¹, limit) > ε) → 0` for every `ε > 0`, with outer probabilities. The
theorems with suffix `_weights` are stated in this model; the others in the special case of the
uniform law `unifLaw (T_n ω)` over a finite nonempty `W_n` (Efron: `W_n = (Fin n → Fin n)`), in
which no measurability is needed (`unifLaw_eq_map_top`).
`θ̂_n` is `P_n`, `θ̂*_n` is `P̂_n`, `G₀ ∼ L`, and `L` "tight with support in `D₀`" is used in
the form "`L` is concentrated on compacts inside `D₀`" (as in `HadamardDirDiff.deltaMethod`).
The measurability conditions Assumption 3 (iii)–(iv) are never needed.

**The bootstrap model and the paper's weights.** The paper allows any weights `{W_i}`
independent of the data (Assumption 3 (i)): nonparametric, Bayesian, block, `m` out of `n`,
score and weighted bootstraps. The `_weights` theorems
(`tendsto_measure_dBL_derivBootstrap_weights`,
`HadamardDirDiff.standardBootstrap_of_additive_weights`, `HadamardDiff.standardBootstrap_weights`)
cover all of these: any weight law `ξ_n` on any measurable space, with measurability of the
bootstrap statistic in the weights for each fixed data point as the only measurability condition.
The necessity results (`HadamardDirDiff.map_translate_eq_of_standardBootstrap`,
`HadamardDirDiff.standardBootstrap_iff_hadamardDiff`, `not_standardBootstrap_max_zero`) are
stated for uniform weights only; their general-weight versions are not formalized.

## Main declarations

* `DerivEstConsistent` — Assumption 4 (p. 389, display (23)).
* `tendsto_measure_dBL_derivBootstrap_weights` — **Theorem 3.2** (p. 390): the derivative
  bootstrap `φ̂'_n(r_n(θ̂*_n − θ̂_n))` is consistent, for any bootstrap weights; for any continuous
  `ψ` in place of `φ'` (p. 391), without Assumptions 1 and 2 (i). The uniform-weight form is
  `tendsto_measure_dBL_derivBootstrap`.
* `HadamardDirDiff.standardBootstrap_of_additive` (in `Statistics/DeltaMethod.lean`, where it
  is also the general form of van der Vaart and Wellner (2023), Theorem 3.10.11),
  `HadamardDiff.standardBootstrap`, `HadamardDiff.standardBootstrap_weights` (general weights) —
  **Theorem 3.1, "if"** (p. 388): with a derivative additive
  on `D₀` (`D₀ + D₀ ⊆ D₀`) and merely continuous on all of `D`, the standard bootstrap
  `r_n(φ(θ̂*_n) − φ(θ̂_n))` is consistent. Generalizes `HadamardDiff.conditionalDeltaMethod`
  (no continuous linear extension needed).
* `HadamardDirDiff.map_translate_eq_of_standardBootstrap` — **Theorem 3.1, "only if", key
  step** (Theorem S.3.1 (ii) ⇒ (i); Dümbgen's condition, Remark 3.1): consistency of the
  standard bootstrap forces `φ'(G₀ + a) − φ'(a) ∼ φ'(G₀)` for every `a ∈ D₀` in the support of
  `G₀` (display (S.31)). No Gaussianity.
* `map_translate_eq_of_additive` — display (S.32), the converse for additive `φ'`.
* `HadamardDirDiff.standardBootstrap_iff_hadamardDiff` — **Theorem 3.1** as an equivalence, with
  the Gaussian (Cameron–Martin) step "(S.31) for all `a` ⇒ `φ'` linear" as a hypothesis
  `hGauss` (which also carries the support condition), so that it applies to any limit law for
  which that step holds. For a Gaussian limit the step is proved in
  `Literature/FangSantosCameronMartin.lean` (`isLinearOn_of_map_translate_eq`), which gives
  Theorem 3.1 without `hGauss` as
  `HadamardDirDiff.standardBootstrap_iff_hadamardDiff_of_isGaussian`.
* `HadamardDirDiff.derivEstConsistent_numerical` — **Lemma S.3.8** (p. 23; main text
  pp. 390–391, display (25)) in general form: the numerical derivative
  `(φ(θ̂_n + s_n h) − φ(θ̂_n))/s_n` satisfies Assumption 4 when `(θ̂_n − θ₀)/s_n → 0` and
  `(φ(θ̂_n) − φ(θ₀))/s_n → 0` in outer probability;
  `HadamardDirDiff.derivEstConsistent_numerical_of_weakConv` derives these from the paper's
  hypotheses (Assumptions 1–2, `r_n s_n → ∞`).
* `derivEstConsistent_of_equicontinuous`, `derivEstConsistent_of_holder` — **Lemma S.3.6**
  (p. 22; Remark 3.4): pointwise consistency plus asymptotic equicontinuity in probability
  (in particular the paper's Hölder bound with an `O_p(1)` constant) gives Assumption 4.
* `ConvexOn.add_le_of_two_smul`, `ConvexOn.measure_lt_add_le`,
  `HadamardDirDiff.apply_nonpos_of_null` — the convexity argument behind **Corollary 3.2**
  (p. 395 and footnote 10): a convex,
  homogeneous derivative is subadditive, so `φ'(G₀)` is the least favorable local limit;
  `ConvexOn.measure_le_add_le` is the form with `≥ c`. Corollary 3.2 itself is
  `HadamardDirDiff.limsup_rejection_local_le` in `Literature/FangSantosLocal.lean`.
* Tools: `tendsto_measure_lt_norm_inv_smul`, `HadamardDirDiff.exists_eventually_dist_quotient_lt`;
  and, in `Statistics/DeltaMethod.lean`, `exists_pos_dBL_map_lt` (continuity of push-forwards in
  `d_BL` at a separable limit, the deterministic core of the conditional continuous mapping
  theorem used in (S.46)), `dBL_unifLaw_le_of_close_on`, `exists_pos_forall_dist_lt_of_isCompact`,
  `exists_isSeparable_measure_compl_eq_zero`, `dist_smul_sub_sub_le_of_remainder`.
* Examples (Example 2.1, `φ(θ) = max{θ, 0}`): `not_standardBootstrap_max_zero` (at `θ₀ = 0`
  the standard bootstrap is inconsistent whenever `L` charges every neighbourhood of some
  `a > 0` and the negative half-line, e.g. `N(0, σ²)`, `σ > 0`; through
  `map_translate_maxZero_ne`), and `derivEstConsistent_numerical_max_zero` (the numerical
  derivative satisfies Assumption 4 at every `θ₀`).

## Deviations and what is not formalized

* **Gaussian step of Theorem 3.1.** In this file "(S.31) for all `a` in the support ⇒ `φ'`
  linear on the support" is the hypothesis `hGauss` of
  `HadamardDirDiff.standardBootstrap_iff_hadamardDiff`. For Gaussian `G₀` (Supplementary
  Appendix pp. 7–9: Cameron–Martin formula (S.35), (S.36)–(S.40), density of the Cameron–Martin
  space) it is proved in `Literature/FangSantosCameronMartin.lean` as
  `isLinearOn_of_map_translate_eq`, for `D` a separable Banach space (the paper allows any
  Banach space with a tight `G₀`) and `D₀` the support of `L` (a closed subspace); the density of
  the Cameron–Martin elements in the support is proved there too, so no literature result enters
  as a hypothesis. That file then states Theorem 3.1 and Corollary 3.1 without `hGauss`. The
  paper's route uses, in (S.36), positive homogeneity `φ'(r h) = r φ'(h)` of the directional
  derivative, which the library proves under the domain
  condition of `HadamardDirDiff.map_smul_of_pos` (`θ + t h ∈ D_φ` for all small `t > 0`); the
  Gaussian form of Theorem 3.1 assumes that condition for `h ∈ D₀` (e.g. `D_φ = D`).
  Lemma S.3.7 (the support of a Gaussian measure that is a vector space is a separable Banach
  space containing the mean) is not formalized; it is replaced there by hypotheses. Corollary 3.1
  (non-Gaussian limit ⇒ inconsistency) is `HadamardDirDiff.not_standardBootstrap_of_not_isGaussian`
  in `Literature/FangSantosLocal.lean`, conditional on `hGauss`; the step "images of Gaussian
  measures under maps linear on the support are Gaussian" (Bogachev (1998), Lemma 2.2.2) is
  `isGaussian_map_of_isLinearOn` there.
* **Support.** The paper takes `D₀` (WLOG) to be the support of `G₀`. Here "`a` in the support"
  is the hypothesis `∀ ρ > 0, L(B(a, ρ)) > 0`, and the sufficiency direction of Theorem S.3.1
  ((i) ⇒ (ii) for non-additive `φ'`) is not formalized; only its additive case (Theorem 3.1,
  "if") is.
* **Continuous extension.** As in `Literature/FangSantos.lean`, `φ'` is a total map assumed
  continuous on `D` where the paper invokes Dugundji's extension (Remark 2.1); Lemma S.3.8 needs
  only continuity at the points of `D₀`.
* **Measurability.** Assumption 3 (iii)–(iv) and the joint measurability behind "conditional"
  quantities are not needed in the library's model; correspondingly, only the statements in
  outer probability (the first lines of (20) and of Theorem 3.2) are formalized.
* Lemma 3.1, Theorem 3.3 and Corollary 3.2 (local analysis, Assumption 5) are in
  `Literature/FangSantosLocal.lean`. The pre-test estimator (26) is in
  `Literature/FangSantosPretest.lean`; Example 2.2 in
  `Literature/FangSantosIntervalRegression.lean`, `Literature/FangSantosOpen.lean`,
  `Literature/FangSantosDerivEstimator.lean` and `Literature/FangSantosCritical.lean`.
  Section 4 is in `Literature/FangSantosProjection.lean`. Not formalized: Remark 3.3.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open TopologicalSpace (IsSeparable)
open scoped ENNReal BoundedContinuousFunction

section Assumption4

variable {D E : Type*} [PseudoMetricSpace D] [PseudoMetricSpace E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **Assumption 4** of Fang and Santos (2019) (p. 389, display (23)): the estimator
`φ̂'_n(ω, ·) : D → E` of `φ'` is consistent uniformly on small enlargements of compact subsets of
`D₀`: for every compact `K ⊆ D₀` and `ε, η > 0` there is `δ > 0` with
`P*(∃ h ∈ K^δ, ‖φ̂'_n(h) − φ'(h)‖ > ε) ≤ η` for all large `n`. The paper writes
`lim_{δ↓0} limsup_n P(sup_{h ∈ K^δ} ‖φ̂'_n(h) − φ'(h)‖ > ε) = 0`; since the probability is
monotone in `δ`, the two forms are equivalent. `K^δ` is the open enlargement `thickening δ K`
(the paper's `K^δ = {a : inf_{b ∈ K} ‖a − b‖ < δ}`), and the probability is the outer
probability (the library's convention), so no measurability of the supremum is required. -/
def DerivEstConsistent (μ : ∀ n, Measure (Ω n)) (φh : ∀ n, Ω n → D → E) (φ' : D → E)
    (D₀ : Set D) : Prop :=
  ∀ K : Set D, IsCompact K → K ⊆ D₀ → ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ > 0,
    ∀ᶠ n in atTop, μ n {ω | ∃ h ∈ thickening δ K, ε < dist (φh n ω h) (φ' h)} ≤
      ENNReal.ofReal η

end Assumption4

section Bootstrap

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

omit [NormedSpace ℝ D] [NormedSpace ℝ E] [∀ n, IsProbabilityMeasure (μ n)] in
/-- **Theorem 3.2** (Fang and Santos (2019), p. 390; proof in the Supplementary Appendix,
pp. 9–10): the derivative bootstrap `φ̂'_n(r_n(θ̂*_n − θ̂_n))` is consistent, for general
bootstrap weights. Model (see `HadamardDirDiff.standardBootstrap_of_additive_weights`): the
weights live on a measurable space `W_n` with a probability law `ξ_n` (the paper's `{W_i}`,
Assumption 3 (i)); given the data `ω`, `G*_n(ω, w)` plays the role of `r_n(θ̂*_n − θ̂_n)` and
`φ̂'_n(ω, ·)` of the derivative estimator, and conditional laws are push-forwards of `ξ_n`. If

* `L` (the law of `G₀`) is concentrated on compacts inside `D₀` (Assumption 2 (ii)),
* the bootstrap is consistent in outer probability: `P*(d_BL(ξ_n ∘ G*_n(ω, ·)⁻¹, L) > ε) → 0`
  (Assumption 3 (ii)),
* `φ̂'_n` satisfies Assumption 4 for a continuous `ψ : D → E`,
* for all large `n` and every `ω`, `w ↦ G*_n(ω, w)` and `w ↦ φ̂'_n(ω, G*_n(ω, w))` are
  `ξ_n`-a.e. measurable (so that the push-forwards are the conditional laws),

then `P*(d_BL(ξ_n ∘ (φ̂'_n(G*_n))⁻¹, L ∘ ψ⁻¹) > ε) → 0`, i.e. the conditional law of
`φ̂'_n(r_n(θ̂*_n − θ̂_n))` consistently estimates the law of `ψ(G₀)`.

Generality. As in `tendsto_measure_dBL_derivBootstrap` (the uniform-weight case, a corollary):
`ψ` need not be a derivative; Assumption 1, Assumption 2 (i) and any relation between `G*_n`
and an estimator are dropped. Measurability: the paper's Assumption 3 (iii)–(iv) (measurability
of `G*_n` jointly in the data and the weights, and of the conditional quantities in the data)
are replaced by measurability in the weights for each fixed data point. -/
theorem tendsto_measure_dBL_derivBootstrap_weights {D₀ : Set D} {ψ : D → E} (hψ : Continuous ψ)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D}
    {φh : ∀ n, Ω n → D → E} {L : Measure D} [IsProbabilityMeasure L]
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φh n ω (Gs n ω w)) (ξ n))
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent μ φh ψ D₀) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => φh n ω (Gs n ω w)) (L.map ψ)}) atTop (𝓝 0) := by
  intro ε₀ hε₀
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  rcases eq_or_ne τ ∞ with rfl | hτt
  · exact Eventually.of_forall fun _ => le_top
  obtain ⟨η₀, hη₀, hη₀ε, hη₀τ⟩ := exists_pos_le_ofReal_mul_le_of_ne_top hτ hτt
    (a := ε₀ / 16) (by positivity) 2 two_pos
  set η : ℝ := min η₀ (1 / 2) with hηdef
  have hη0 : 0 < η := lt_min hη₀ (by norm_num)
  have hηε : η ≤ ε₀ / 16 := (min_le_left _ _).trans hη₀ε
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hητ : ENNReal.ofReal (2 * η) ≤ τ :=
    (ENNReal.ofReal_le_ofReal (by nlinarith [min_le_left η₀ (1 / 2)])).trans hη₀τ
  obtain ⟨K, hK, hKD, hLK⟩ := hcpt η hη0
  have hKne : K.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, compl_empty, measure_univ] at hLK
    have := ENNReal.one_le_ofReal.1 hLK
    linarith
  obtain ⟨S, hS, hLS⟩ := exists_isSeparable_measure_compl_eq_zero hcpt
  obtain ⟨δ₂, hδ₂, hCL⟩ := exists_pos_dBL_map_lt hS hLS hψ (ε := ε₀ / 4) (by positivity)
  obtain ⟨δ, hδ, hev⟩ := hA4 K hK hKD (ε₀ / 4) (by positivity) η hη0
  set c : ℝ := min δ 1 with hcdef
  have hc0 : 0 < c := lt_min hδ one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcδ : c ≤ δ := min_le_left _ _
  set c' : ℝ := min (c * η) (δ₂ / 2) with hc'def
  have hc'0 : 0 < c' := lt_min (by positivity) (by positivity)
  have hb := (ENNReal.tendsto_nhds_zero.1 (hboot c' hc'0)) (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.2 hη0)
  filter_upwards [hev, hb, hGm, hφm] with n h1 h2 hGm' hφm'
  have hsub : {ω | ε₀ < dBL ((ξ n).map fun w => φh n ω (Gs n ω w)) (L.map ψ)} ⊆
      {ω | ∃ h ∈ thickening δ K, ε₀ / 4 < dist (φh n ω h) (ψ h)} ∪
        {ω | c' < dBL ((ξ n).map (Gs n ω)) L} := by
    intro ω hω
    by_contra hcon
    have hA : ∀ h ∈ thickening δ K, dist (φh n ω h) (ψ h) ≤ ε₀ / 4 := fun h hh =>
      not_lt.1 fun hlt => hcon (Or.inl ⟨h, hh, hlt⟩)
    have hB : dBL ((ξ n).map (Gs n ω)) L ≤ c' := not_lt.1 fun hlt => hcon (Or.inr hlt)
    change ε₀ < dBL ((ξ n).map fun w => φh n ω (Gs n ω w)) (L.map ψ) at hω
    refine absurd hω (not_lt.2 ?_)
    have hψm : AEMeasurable (fun w => ψ (Gs n ω w)) (ξ n) :=
      hψ.measurable.comp_aemeasurable (hGm' ω)
    have hT1 := dBL_map_le_of_close_on (ξ n) (hφm' ω) hψm (hGm' ω) L hKne hK.isClosed hc0 hc1
      (ε := ε₀ / 4) (by positivity)
      (Eventually.of_forall fun w hw => hA _ (thickening_mono hcδ _ hw))
    have hT2 : dBL ((ξ n).map fun w => ψ (Gs n ω w)) (L.map ψ) < ε₀ / 4 := by
      rw [show ((ξ n).map fun w => ψ (Gs n ω w)) = ((ξ n).map (Gs n ω)).map ψ from
        (AEMeasurable.map_map_of_aemeasurable hψ.measurable.aemeasurable (hGm' ω)).symm]
      exact hCL _ inferInstance (hB.trans_lt ((min_le_right _ _).trans_lt (by linarith)))
    have htri := dBL_triangle ((ξ n).map fun w => φh n ω (Gs n ω w))
      ((ξ n).map fun w => ψ (Gs n ω w)) (L.map ψ)
    have hLr : (L Kᶜ).toReal ≤ η := ENNReal.toReal_le_of_le_ofReal hη0.le hLK
    have hdc : dBL ((ξ n).map (Gs n ω)) L / c ≤ η := by
      rw [div_le_iff₀ hc0]
      nlinarith [min_le_left (c * η) (δ₂ / 2)]
    nlinarith
  calc μ n {ω | ε₀ < dBL ((ξ n).map fun w => φh n ω (Gs n ω w)) (L.map ψ)}
      ≤ μ n {ω | ∃ h ∈ thickening δ K, ε₀ / 4 < dist (φh n ω h) (ψ h)} +
        μ n {ω | c' < dBL ((ξ n).map (Gs n ω)) L} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * η) := by
        rw [← ENNReal.ofReal_add hη0.le hη0.le]; ring_nf
    _ ≤ τ := hητ

omit [NormedSpace ℝ D] [NormedSpace ℝ E] [∀ n, IsProbabilityMeasure (μ n)] in
/-- **Theorem 3.2** (Fang and Santos (2019), p. 390; proof in the Supplementary Appendix,
pp. 9–10): the derivative bootstrap `φ̂'_n(r_n(θ̂*_n − θ̂_n))` is consistent, uniform-weight
form (the case `ξ_n = unifLaw id` of `tendsto_measure_dBL_derivBootstrap_weights`, through
`unifLaw_eq_map_top`). Model (the library's uniform bootstrap model, see
`HadamardDiff.conditionalDeltaMethod`): given the data `ω`, the
bootstrap weights are uniform on a finite nonempty `W_n`, `G*_n(ω, w)` plays the role of
`r_n(θ̂*_n − θ̂_n)` and `φ̂'_n(ω, ·)` of the derivative estimator. If

* `L` (the law of `G₀`) is concentrated on compacts inside `D₀` (Assumption 2 (ii)),
* the bootstrap is consistent in outer probability: `P*(d_BL(law_w G*_n, L) > ε) → 0`
  (Assumption 3 (ii)),
* `φ̂'_n` satisfies Assumption 4 for a continuous `ψ : D → E`,

then `P*(d_BL(law_w φ̂'_n(G*_n), L ∘ ψ⁻¹) > ε) → 0`, i.e. the conditional law of
`φ̂'_n(r_n(θ̂*_n − θ̂_n))` consistently estimates the law of `ψ(G₀)`.

Generality. As the paper remarks (p. 391), `ψ` need not be a derivative: the theorem
approximates the law of `ψ(G₀)` for any continuous `ψ` (for the paper's statement take
`ψ = φ'_{θ₀}`, extended continuously to `D` as in Remark 2.1). Dropped hypotheses: Assumption 1
(no differentiability of any `φ` is used), Assumption 2 (i) (the weak convergence of
`r_n(θ̂_n − θ₀)` is not used; the paper uses it only through Lemma S.3.1, which bounds
`P(G*_n ∉ K^δ)`; here that mass is bounded directly through `d_BL(law_w G*_n, L)`), the
measurability conditions Assumption 3 (iii)–(iv) (no measurability at all is needed with
uniform weights), and any relation between `G*_n` and an estimator. The rate `r_n` does not
appear. -/
theorem tendsto_measure_dBL_derivBootstrap {D₀ : Set D} {ψ : D → E} (hψ : Continuous ψ)
    {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] {Gs : ∀ n, Ω n → W n → D}
    {φh : ∀ n, Ω n → D → E} {L : Measure D} [IsProbabilityMeasure L]
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL (unifLaw (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent μ φh ψ D₀) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => φh n ω (Gs n ω w)) (L.map ψ)}) atTop (𝓝 0) := by
  have : ∀ n, @IsProbabilityMeasure (W n) ⊤ (@unifLaw (W n) (W n) _ ⊤ id) := fun n =>
    @isProbabilityMeasure_unifLaw (W n) (W n) _ ⊤ _ id
  have e1 : ∀ n ω, unifLaw (Gs n ω) = @Measure.map (W n) D ⊤ _ (Gs n ω)
      (@unifLaw (W n) (W n) _ ⊤ id) := fun n ω => unifLaw_eq_map_top _
  have e2 : ∀ n ω, unifLaw (fun w => φh n ω (Gs n ω w)) =
      @Measure.map (W n) E ⊤ _ (fun w => φh n ω (Gs n ω w))
        (@unifLaw (W n) (W n) _ ⊤ id) := fun n ω => unifLaw_eq_map_top _
  simp only [e1] at hboot
  simp only [e2]
  exact @tendsto_measure_dBL_derivBootstrap_weights D E _ _ _ _ _ _ Ω _ μ D₀ ψ hψ W
    (fun _ => ⊤) (fun n => @unifLaw (W n) (W n) _ ⊤ id) this Gs φh L _
    (Eventually.of_forall fun n ω => measurable_from_top.aemeasurable)
    (Eventually.of_forall fun n ω => measurable_from_top.aemeasurable) hcpt hboot hA4

/-- **Theorem 3.1, sufficiency, for Hadamard differentiable maps** (Fang and Santos (2019),
p. 388): if `φ` is (fully) Hadamard differentiable at `P` tangentially to a subspace `D₀`,
with derivative continuous on `D`, then the standard bootstrap is consistent (hypotheses as in
`HadamardDirDiff.standardBootstrap_of_additive`). This generalizes
`HadamardDiff.conditionalDeltaMethod` (van der Vaart and Wellner (2023), Theorem 3.10.11),
which requires a continuous linear derivative on all of `D`; here the continuous extension of
`φ'|_{D₀}` to `D` (Remark 2.1) need not be linear. -/
theorem HadamardDiff.standardBootstrap {φ : D → E} {Dφ : Set D} {P : D}
    {D₀ : Submodule ℝ D} {φ' : D → E} (hφ : HadamardDiff φ Dφ P D₀ φ') (hφ' : Continuous φ')
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, Nonempty (W n)] {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D}
    (hPn : ∀ n ω, Pn n ω ∈ Dφ) (hPh : ∀ n ω w, Ph n ω w ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set D) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) :=
  hφ.hadamardDirDiff.standardBootstrap_of_additive hφ' (fun _ hx _ hy => D₀.add_mem hx hy)
    hφ.isLinearOn.1 hr (Eventually.of_forall hPn) (Eventually.of_forall hPh) hconv hcpt hboot

/-- **Theorem 3.1, sufficiency, for Hadamard differentiable maps, general bootstrap weights**
(Fang and Santos (2019), p. 388, for any weights `{W_i}` independent of the data, Assumption 3
(i)): as `HadamardDiff.standardBootstrap`, with the weights on a measurable space `W_n` with law
`ξ_n` and conditional laws the push-forwards of `ξ_n`, as in
`HadamardDirDiff.standardBootstrap_of_additive_weights` (of which this is the case of a subspace
`D₀`); the bootstrap draws need lie in `D_φ` only `ξ_n`-almost surely, and `w ↦ P̂_n(ω, w)`,
`w ↦ φ(P̂_n(ω, w))` must be `ξ_n`-a.e. measurable for all large `n` and every `ω`. -/
theorem HadamardDiff.standardBootstrap_weights {φ : D → E} {Dφ : Set D} {P : D}
    {D₀ : Submodule ℝ D} {φ' : D → E} (hφ : HadamardDiff φ Dφ P D₀ φ') (hφ' : Continuous φ')
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
    {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)] {Pn : ∀ n, Ω n → D}
    {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω, ∀ᵐ w ∂ξ n, Ph n ω w ∈ Dφ)
    (hPhm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Ph n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φ (Ph n ω w)) (ξ n)) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set D) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) :=
  hφ.hadamardDirDiff.standardBootstrap_of_additive_weights hφ'
    (fun _ hx _ hy => D₀.add_mem hx hy) hφ.isLinearOn.1 hr hPn hPh hPhm hφm hconv hcpt hboot

private lemma exists_simultaneous_bounds {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (p : A → Prop) (f g : A → ℝ) {u v : ℝ}
    {t : ℝ≥0∞} (ht1 : t < 1) (h1 : μ {x | ¬p x} < t)
    (h23 : μ {x | u < f x} + μ {x | v < g x} < 1 - t) :
    ∃ x, p x ∧ f x ≤ u ∧ g x ≤ v := by
  by_contra hcon
  have hcov : (univ : Set A) ⊆ {x | ¬p x} ∪ ({x | u < f x} ∪ {x | v < g x}) := by
    intro ω _
    by_contra hω
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt] at hω
    exact hcon ⟨ω, hω.1, hω.2.1, hω.2.2⟩
  have hle := (measure_mono (μ := μ) hcov).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
  rw [measure_univ] at hle
  have hlt := ENNReal.add_lt_add h1 h23
  rw [add_tsub_cancel_of_le ht1.le] at hlt
  exact absurd (hle.trans_lt hlt) (lt_irrefl 1)

omit [NormedSpace ℝ D] in
private lemma eventually_exists_near_of_weakConv {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)]
    {P : ∀ n, Measure (A n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, A n → D} {L : Measure D} (hconv : WeakConv P X atTop L)
    {a : D} {c : ℝ} (ha : 0 < L (ball a c))
    (f g : ∀ n, A n → ℝ) {u v : ℝ}
    (hf : Tendsto (fun n => P n {ω | u < f n ω}) atTop (𝓝 0))
    (hg : Tendsto (fun n => P n {ω | v < g n ω}) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ ω, X n ω ∈ ball a c ∧ f n ω ≤ u ∧ g n ω ≤ v := by
  have := WeakConv.isProbabilityMeasure hconv
  have hp : L (ball a c)ᶜ < 1 := by
    rw [prob_compl_eq_one_sub measurableSet_ball]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ha.ne'
  obtain ⟨t, hqt, ht1⟩ := exists_between hp
  have hB1 : ∀ᶠ n in atTop, P n {ω | X n ω ∉ ball a c} < t :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt
      (hconv.limsup_measure_le_of_isClosed (F := (ball a c)ᶜ) isOpen_ball.isClosed_compl) hqt)
  have hB23 := hf.add hg
  rw [add_zero] at hB23
  filter_upwards [hB1, (tendsto_order.1 hB23).2 _ (tsub_pos_of_lt ht1)] with n h1 h23
  exact exists_simultaneous_bounds (P n) (fun ω => X n ω ∈ ball a c) (f n) (g n) ht1 h1 h23

omit [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma translate_close_on_thickening (F : D × D → E) {K : Set D}
    {a x y : D} {c ρ ε : ℝ} (hcρ : c ≤ ρ) (hρ : 0 < ρ)
    (hUC : ∀ k ∈ K ×ˢ ({a} : Set D), ∀ u, dist k u < ρ → dist (F k) (F u) < ε)
    (hx : x ∈ thickening c K) (hy : y ∈ ball a c) : dist (F (x, y)) (F (x, a)) ≤ 2 * ε := by
  obtain ⟨k, hk, hdk⟩ := mem_thickening_iff.1 hx
  have hka : (k, a) ∈ K ×ˢ ({a} : Set D) := ⟨hk, rfl⟩
  have u1 := hUC (k, a) hka (x, y) (by
    rw [Prod.dist_eq, dist_comm k, dist_comm a]
    exact max_lt (hdk.trans_le hcρ) ((mem_ball.1 hy).trans_le hcρ))
  have u2 := hUC (k, a) hka (x, a) (by
    rw [Prod.dist_eq, dist_comm k, dist_self]
    exact max_lt (hdk.trans_le hcρ) hρ)
  linarith only [u1, u2, dist_triangle_left (F (x, y)) (F (x, a)) (F (k, a))]

omit [NormedSpace ℝ E] [BorelSpace E] in
private lemma dBL_four_steps (A B C G H : Measure E)
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] [IsProbabilityMeasure C]
    [IsProbabilityMeasure G] [IsProbabilityMeasure H] {ε x y : ℝ}
    (hx : x ≤ ε / 32) (hy : y ≤ ε / 32)
    (h1 : dBL G C ≤ 2 * (ε / 8) + 2 * (x + y))
    (h2 : dBL C B ≤ 2 * (ε / 8) + 2 * (x + y))
    (h3 : dBL B A < ε / 8) (h4 : dBL G H ≤ ε / 8) : dBL A H ≤ ε := by
  linarith only [h1, h2, h3, h4, hx, hy, dBL_triangle A B H, dBL_triangle B C H,
    dBL_triangle C G H, dBL_comm A B, dBL_comm B C, dBL_comm C G]

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
private lemma bootstrap_translate_bound {W : Type*} [Fintype W] [Nonempty W]
    (V : W → D) (A B : W → E) (ψ : D → E) (hψ : Continuous ψ)
    (L : Measure D) [IsProbabilityMeasure L] (H : Measure E) [IsProbabilityMeasure H]
    {K : Set D} (hKne : K.Nonempty) (hK : IsClosed K)
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (hc1 : c ≤ 1)
    (ht : L Kᶜ ≤ ENNReal.ofReal (ε / 32))
    (hd : dBL (unifLaw V) L / c ≤ ε / 32)
    (h1 : ∀ w, V w ∈ thickening c K → dist (A w) (B w) ≤ 2 * (ε / 8))
    (h2 : ∀ w, V w ∈ thickening c K → dist (B w) (ψ (V w)) ≤ 2 * (ε / 8))
    (h3 : dBL ((unifLaw V).map ψ) (L.map ψ) < ε / 8)
    (h4 : dBL (unifLaw A) H ≤ ε / 8) : dBL (L.map ψ) H ≤ ε := by
  have := isProbabilityMeasure_unifLaw A
  have := isProbabilityMeasure_unifLaw B
  have := isProbabilityMeasure_unifLaw fun w => ψ (V w)
  have := (Measure.isProbabilityMeasure_map_iff (μ := L) hψ.measurable.aemeasurable).2
    (inferInstance : IsProbabilityMeasure L)
  rw [map_unifLaw V hψ.measurable] at h3
  exact dBL_four_steps (L.map ψ) (unifLaw fun w => ψ (V w)) (unifLaw B) (unifLaw A) H
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ht) hd
    (dBL_unifLaw_le_of_close_on A B V L hKne hK hc hc1 (ε := 2 * (ε / 8)) (by positivity) h1)
    (dBL_unifLaw_le_of_close_on B (fun w => ψ (V w)) V L hKne hK hc hc1
      (ε := 2 * (ε / 8)) (by positivity) h2)
    h3 h4

omit [MeasurableSpace D] [BorelSpace D] [MeasurableSpace E] [BorelSpace E] in
private lemma eventually_translate_approx {φ : D → E} {Dφ D₀ : Set D}
    {P : D} {φ' : D → E} (hφ : HadamardDirDiff φ Dφ P D₀ φ') (hφ' : Continuous φ')
    (hadd : ∀ x ∈ D₀, ∀ y ∈ D₀, x + y ∈ D₀) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {K₀ : Set D} (hK₀ : IsCompact K₀) (hK₀D : K₀ ⊆ D₀) (hzero : (0 : D) ∈ K₀)
    {a : D} (haK₀ : a ∈ K₀) {ε₁ : ℝ} (hε₁0 : 0 < ε₁) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n in atTop, ∀ Q ∈ Dφ, ∀ R ∈ Dφ,
      r n • (Q - P) ∈ ball a c → r n • (R - Q) ∈ thickening c K₀ →
      dist (r n • (φ R - φ Q)) (φ' (r n • (R - Q) + r n • (Q - P)) - φ' (r n • (Q - P))) ≤
        2 * ε₁ ∧
      dist (φ' (r n • (R - Q) + r n • (Q - P)) - φ' (r n • (Q - P)))
        (φ' (r n • (R - Q) + a) - φ' a) ≤ 2 * ε₁ := by
  set Kp : Set D := (fun p : D × D => p.1 + p.2) '' (K₀ ×ˢ K₀) with hKpdef
  have hKp : IsCompact Kp := (hK₀.prod hK₀).image continuous_add
  have hKpD : Kp ⊆ D₀ := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact hadd _ (hK₀D hx) _ (hK₀D hy)
  obtain ⟨δ, hδ, hev⟩ := hφ.exists_eventually_dist_lt hφ' hr hKp hKpD continuous_id hε₁0
  -- uniform continuity of `(h, b) ↦ φ'(h + b) − φ'(b)` at `K₀ × {a}`
  have hfc : Continuous fun x : D × D => φ' (x.1 + x.2) - φ' x.2 :=
    (hφ'.comp (continuous_fst.add continuous_snd)).sub (hφ'.comp continuous_snd)
  obtain ⟨ρ, hρ, hUC⟩ := exists_pos_forall_dist_lt_of_isCompact (hK₀.prod (isCompact_singleton (x := a)))
    (fun x _ => hfc.continuousAt) (ε := ε₁) hε₁0
  set c : ℝ := min (min (δ / 2) ρ) 1 with hcdef
  have hc0 : 0 < c := lt_min (lt_min (by positivity) hρ) one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcδ : 2 * c ≤ δ := by
    have := min_le_left (min (δ / 2) ρ) 1
    have := min_le_left (δ / 2) ρ; linarith
  have hcρ : c ≤ ρ := (min_le_left (min (δ / 2) ρ) 1).trans (min_le_right (δ / 2) ρ)
  have h0K : (0 : D) ∈ thickening c K₀ := self_subset_thickening hc0 _ hzero
  refine ⟨c, hc0, hc1, ?_⟩
  filter_upwards [hev, hr.eventually_gt_atTop 0] with n hn hrn Q hQm R hRm hGa hZ2
  have hZ1 : r n • (Q - P) ∈ thickening c K₀ :=
    mem_thickening_iff.2 ⟨a, haK₀, mem_ball.1 hGa⟩
  constructor
  · have hQ : r n • (Q - P) ∈ thickening δ Kp := by
      have := add_mem_thickening_image_add hZ1 h0K
      rw [add_zero] at this
      exact thickening_mono hcδ _ this
    have hR : r n • (R - P) ∈ thickening δ Kp := by
      have := add_mem_thickening_image_add hZ2 hZ1
      rw [← smul_add, sub_add_sub_cancel] at this
      exact thickening_mono hcδ _ this
    exact dist_smul_sub_sub_le_of_remainder φ' hrn.ne' hQm hRm
      (fun x hx hxS => hn x hx hxS) hQ hR
  · exact translate_close_on_thickening (fun x : D × D => φ' (x.1 + x.2) - φ' x.2)
      hcρ hρ hUC hZ2 hGa

/-- **Theorem 3.1, necessity: the key step** (Fang and Santos (2019), p. 388; Theorem S.3.1,
(ii) ⇒ (i), Supplementary Appendix p. 13, which the paper relates to Dümbgen (1993), see
Remark 3.1): if the standard bootstrap `r_n(φ(θ̂*_n) − φ(θ̂_n))` is consistent for the law of
`φ'(G₀)`, then for every `a ∈ D₀` in the support of `L` (`L(B(a, ρ)) > 0` for all `ρ > 0`)
`φ'(G₀ + a) − φ'(a)` has the same law as `φ'(G₀)`: `L ∘ (h ↦ φ'(h + a) − φ'(a))⁻¹ = L ∘ φ'⁻¹`
(display (S.31) with the paper's `a₀`).

Hypotheses: the library's bootstrap model as in `HadamardDirDiff.standardBootstrap_of_additive`
(`φ` Hadamard directionally differentiable tangentially to `D₀`, `φ'` continuous on `D`,
`0 ∈ D₀` and `D₀ + D₀ ⊆ D₀` (weaker than the paper's `D₀ = D₀ + D₀`; `0 ∈ D₀` follows from
the paper's `0 ∈ D_L ⊆ D₀`), `r_n(θ̂_n − θ) ⇝ L`
concentrated on compacts in `D₀`, the bootstrap of `θ̂_n` consistent), plus consistency of the
standard bootstrap of `φ(θ̂_n)`. Neither Gaussianity nor linearity enters.

Proof (the library's own, direct): for large `n` there are data points `ω` with
`r_n(θ̂_n − θ) = b` within `c` of `a` (portmanteau: `liminf P*(r_n(θ̂_n − θ) ∈ B(a, c)) > 0`) at
which, simultaneously, both bootstraps are close to their limits. At such an `ω` the bootstrap
law of `r_n(φ(θ̂*_n) − φ(θ̂_n))` is close to the law of `φ'(G* + b) − φ'(b)` under the bootstrap
law of `G*` (the expansion (S.63)), hence to the law of `φ'(G* + a) − φ'(a)` (uniform continuity
at a compact), hence to the law of `φ'(G₀ + a) − φ'(a)` (`exists_pos_dBL_map_lt`); it is also
close to the law of `φ'(G₀)`. So the two limit laws are at `d_BL`-distance at most any `ε > 0`.
The paper instead derives the joint limit (S.61) of `(r_n(θ̂*_n − θ₀), r_n(θ̂_n − θ₀))` from
Lemma S.3.2 and applies the delta method to `(θ₁, θ₂) ↦ φ(θ₁) − φ(θ₂)`.

The remaining step of Theorem 3.1, that (S.31) for all `a` in the support forces `φ'` to be
linear when `G₀` is Gaussian (Cameron–Martin theorem, (S.33)–(S.40)), is
`isLinearOn_of_map_translate_eq` in `Literature/FangSantosCameronMartin.lean`; see
`HadamardDirDiff.standardBootstrap_iff_hadamardDiff`. -/
theorem HadamardDirDiff.map_translate_eq_of_standardBootstrap {φ : D → E} {Dφ : Set D}
    {P : D} {D₀ : Set D} {φ' : D → E} (hφ : HadamardDirDiff φ Dφ P D₀ φ')
    (hφ' : Continuous φ') (h0 : (0 : D) ∈ D₀) (hadd : ∀ x ∈ D₀, ∀ y ∈ D₀, x + y ∈ D₀)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, Nonempty (W n)] {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D}
    (hPn : ∀ n ω, Pn n ω ∈ Dφ) (hPh : ∀ n ω w, Ph n ω w ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0))
    (hstd : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0))
    {a : D} (ha : a ∈ D₀) (haL : ∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ)) :
    L.map (fun h => φ' (h + a) - φ' a) = L.map φ' := by
  have := WeakConv.isProbabilityMeasure hconv
  have hΨc : Continuous fun h => φ' (h + a) - φ' a :=
    (hφ'.comp (continuous_id.add continuous_const)).sub continuous_const
  refine (dBL_eq_zero_iff _ _).1 (le_antisymm ?_ (dBL_nonneg _ _))
  refine le_of_forall_pos_le_add fun ε₀ hε₀ => ?_
  rw [zero_add]
  set η : ℝ := ε₀ / 32 with hηdef
  have hη0 : 0 < η := by positivity
  set ε₁ : ℝ := ε₀ / 8 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨K, hK, hKD, hLK⟩ := hcpt η hη0
  set K₀ : Set D := insert 0 (insert a K) with hK₀def
  have hK₀ : IsCompact K₀ := (hK.insert a).insert 0
  have hK₀D : K₀ ⊆ D₀ := insert_subset h0 (insert_subset ha hKD)
  have haK₀ : a ∈ K₀ := mem_insert_of_mem _ (mem_insert _ _)
  have hLK₀ : L K₀ᶜ ≤ ENNReal.ofReal η :=
    (measure_mono (compl_subset_compl.2
      ((subset_insert a K).trans (subset_insert 0 _)))).trans hLK
  obtain ⟨c, hc0, hc1, hev⟩ := eventually_translate_approx hφ hφ' hadd hr hK₀ hK₀D
    (mem_insert _ _) haK₀ hε₁0
  obtain ⟨S, hS, hLS⟩ := exists_isSeparable_measure_compl_eq_zero hcpt
  obtain ⟨δ₂, hδ₂, hCL⟩ := exists_pos_dBL_map_lt hS hLS hΨc hε₁0
  set c' : ℝ := min (c * η) (δ₂ / 2) with hc'def
  have hc'0 : 0 < c' := lt_min (by positivity) (by positivity)
  have hgood := eventually_exists_near_of_weakConv hconv (haL c hc0)
    (fun n ω => dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L)
    (fun n ω => dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ'))
    (hboot c' hc'0) (hstd ε₁ hε₁0)
  obtain ⟨n, hn, ω, hGa, hdB, hstdω⟩ := (hev.and hgood).exists
  have := isProbabilityMeasure_unifLaw fun w => r n • (Ph n ω w - Pn n ω)
  refine bootstrap_translate_bound (fun w => r n • (Ph n ω w - Pn n ω))
    (fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
    (fun w => φ' (r n • (Ph n ω w - Pn n ω) + r n • (Pn n ω - P)) - φ' (r n • (Pn n ω - P)))
    (fun h => φ' (h + a) - φ' a) hΨc L (L.map φ') ⟨0, mem_insert _ _⟩ hK₀.isClosed
    hε₀ hc0 hc1 hLK₀ ?_ ?_ ?_ ?_ hstdω
  · rw [div_le_iff₀ hc0, mul_comm]
    exact hdB.trans (min_le_left _ _)
  · exact fun w hZ2 => (hn _ (hPn n ω) _ (hPh n ω w) hGa hZ2).1
  · exact fun w hZ2 => (hn _ (hPn n ω) _ (hPh n ω w) hGa hZ2).2
  · exact hCL _ inferInstance (hdB.trans_lt ((min_le_right _ _).trans_lt (by linarith)))

omit [NormedSpace ℝ D] [BorelSpace D] [NormedSpace ℝ E] [BorelSpace E] in
/-- Display (S.32) of Fang and Santos (2019) (Supplementary Appendix p. 7): if `φ'` is additive
on `D₀` and `L` is concentrated on `D₀`, then `φ'(G₀ + a) − φ'(a)` and `φ'(G₀)` have the same
law for every `a ∈ D₀`. -/
theorem map_translate_eq_of_additive {D₀ : Set D} {φ' : D → E}
    (hlin : ∀ x ∈ D₀, ∀ y ∈ D₀, φ' (x + y) = φ' x + φ' y) {L : Measure D} (hL : L D₀ᶜ = 0)
    {a : D} (ha : a ∈ D₀) : L.map (fun h => φ' (h + a) - φ' a) = L.map φ' := by
  refine Measure.map_congr (measure_mono_null (fun h hh => ?_) hL)
  intro hD
  exact hh (show φ' (h + a) - φ' a = φ' h by rw [hlin h hD a ha, add_sub_cancel_right])

/-- **Theorem 3.1** (Fang and Santos (2019), p. 388), with its Gaussian step as an explicit
hypothesis. Let `φ` be Hadamard directionally differentiable at `P` tangentially to the subspace
`D₀` (the support of `G₀`, a vector subspace as in the theorem), with derivative `φ'`
continuous on `D`, in the library's bootstrap model (hypotheses as in
`HadamardDirDiff.map_translate_eq_of_standardBootstrap`). Then the standard bootstrap is
consistent iff `φ` is Hadamard differentiable at `P` tangentially to `D₀`, **provided**
`hGauss`: "if `φ'(G₀ + a) − φ'(a) ∼ φ'(G₀)` for every `a ∈ D₀` in the support of `L`
(`L(B(a, ρ)) > 0` for all `ρ > 0`), then `φ'` is linear on `D₀`". In the paper it is proved for
Gaussian `G₀` with support `D₀` from the Cameron–Martin theorem (Supplementary Appendix
pp. 7–9, displays (S.33)–(S.40)). For Gaussian `L` it is proved as
`isLinearOn_of_map_translate_eq` in `Literature/FangSantosCameronMartin.lean` (for a separable
Banach space `D`, with no literature hypothesis), and the resulting form of this theorem without
`hGauss` is
`HadamardDirDiff.standardBootstrap_iff_hadamardDiff_of_isGaussian`. Both other steps are proved:
sufficiency by `HadamardDiff.standardBootstrap` and necessity of (S.31) by
`HadamardDirDiff.map_translate_eq_of_standardBootstrap`, followed by Proposition 2.1
(`hadamardDirDiff_and_isLinearOn_iff`). -/
theorem HadamardDirDiff.standardBootstrap_iff_hadamardDiff {φ : D → E} {Dφ : Set D} {P : D}
    {D₀ : Submodule ℝ D} {φ' : D → E} (hφ : HadamardDirDiff φ Dφ P D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → Type*}
    [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] {Pn : ∀ n, Ω n → D}
    {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ n ω, Pn n ω ∈ Dφ) (hPh : ∀ n ω w, Ph n ω w ∈ Dφ)
    {L : Measure D} (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set D) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0))
    (hGauss : (∀ a ∈ D₀, (∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ)) →
      L.map (fun h => φ' (h + a) - φ' a) = L.map φ') → IsLinearOn φ' D₀) :
    HadamardDiff φ Dφ P D₀ φ' ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) := by
  refine ⟨fun hd => hd.standardBootstrap hφ' hr hPn hPh hconv hcpt hboot, fun hstd => ?_⟩
  refine (hadamardDirDiff_and_isLinearOn_iff D₀).1 ⟨hφ, hGauss fun a ha haL => ?_⟩
  exact hφ.map_translate_eq_of_standardBootstrap hφ' D₀.zero_mem
    (fun _ hx _ hy => D₀.add_mem hx hy) hr hPn hPh hconv hcpt hboot hstd ha haL

/-- A sequence `Z_n ⇝ M` with `M` concentrated on compacts is bounded in outer probability:
`‖Z_n‖/a_n → 0` in outer probability whenever `a_n → ∞`. (The step "`r_n(θ̂_n − θ₀)` and
`r_n(φ(θ̂_n) − φ(θ₀))` are asymptotically tight" in the proof of Lemma S.3.8 of Fang and Santos
(2019), Supplementary Appendix p. 24.) The rate form without tightness of the limit is
`tendsto_measure_le_norm_sub_of_weakConv` (`Statistics/DeltaMethod.lean`). -/
theorem tendsto_measure_lt_norm_inv_smul {Z : ∀ n, Ω n → E} {M : Measure E} [IsFiniteMeasure M]
    (hZ : WeakConv μ Z atTop M)
    (hM : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ M Kᶜ ≤ ENNReal.ofReal η) {a : ℕ → ℝ}
    (ha : Tendsto a atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε < ‖(a n)⁻¹ • Z n ω‖}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  rcases eq_or_ne τ ∞ with rfl | hτt
  · exact Eventually.of_forall fun _ => le_top
  obtain ⟨η, hη0, -, hητ⟩ := exists_pos_le_ofReal_mul_le_of_ne_top hτ hτt (a := 1) one_pos 2 two_pos
  obtain ⟨K, hK, hMK⟩ := hM η hη0
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  filter_upwards [eventually_measure_not_mem_thickening_lt hZ hη0 one_pos hMK,
    ha.eventually_gt_atTop ((|R| + 1) / ε), ha.eventually_gt_atTop 0] with n hn han han0
  refine (measure_mono fun ω hω => ?_).trans (hn.le.trans hητ)
  show Z n ω ∉ thickening 1 K
  intro hZK
  obtain ⟨k, hk, hdk⟩ := mem_thickening_iff.1 hZK
  have hnZ : ‖Z n ω‖ < |R| + 1 := by
    have := norm_le_norm_add_norm_sub' (Z n ω) k
    rw [← dist_eq_norm, dist_comm] at this
    have := hR k hk
    linarith [le_abs_self R, dist_comm (Z n ω) k]
  have hω' : ε < ‖(a n)⁻¹ • Z n ω‖ := hω
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos han0, inv_mul_eq_div,
    lt_div_iff₀ han0] at hω'
  rw [div_lt_iff₀ hε] at han
  nlinarith

end Bootstrap

section Numerical

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {φ : D → E} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → E}

/-- The deterministic core of Lemma S.3.8 of Fang and Santos (2019) (Supplementary Appendix
pp. 23–25, displays (S.123)–(S.126)): for a step size `s_m ↓ 0` (here `s_m > 0`, `s_m → 0`) and
a compact `K ⊆ D₀`, the difference quotient `(φ(θ₀ + s_m(h + u)) − φ(θ₀))/s_m` is uniformly
within `ε` of `φ'(h)` for `h ∈ K^δ`, `‖u‖ < δ` and all large `m`. Only continuity of `φ'` at the
points of `D₀` is used (the paper extends `φ'` continuously to `D`). -/
theorem HadamardDirDiff.exists_eventually_dist_quotient_lt
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') (hφ' : ∀ k ∈ D₀, ContinuousAt φ' k) {s : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (hs0 : Tendsto s atTop (𝓝 0)) {K : Set D} (hK : IsCompact K)
    (hKD : K ⊆ D₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ m in atTop, ∀ h u : D, h ∈ thickening δ K → ‖u‖ < δ →
      θ₀ + s m • (h + u) ∈ Dφ →
        dist ((s m)⁻¹ • (φ (θ₀ + s m • (h + u)) - φ θ₀)) (φ' h) < ε := by
  obtain ⟨δ, hδ, hev⟩ := exists_eventually_dist_lt_of_seq (X := D × D)
    (S := fun m => {x : D × D | θ₀ + s m • (x.1 + x.2) ∈ Dφ})
    (F := fun m x => (s m)⁻¹ • (φ (θ₀ + s m • (x.1 + x.2)) - φ θ₀))
    (G := fun x => φ' x.1) (K := K ×ˢ {0}) (hK.prod isCompact_singleton)
    (fun k hk => (hφ' k.1 (hKD hk.1)).comp continuousAt_fst)
    (fun n x k hk hn hx hS => by
      have hk2 : k.2 = 0 := hk.2
      have hsum : Tendsto (fun j => (x j).1 + (x j).2) atTop (𝓝 k.1) := by
        have := ((continuous_fst.tendsto k).comp hx).add ((continuous_snd.tendsto k).comp hx)
        rwa [hk2, add_zero] at this
      exact hφ.tendsto_of_eventually (t := fun j => s (n j)) (hKD hk.1)
        (Eventually.of_forall fun j => hs _) (hs0.comp hn) hsum (Eventually.of_forall hS))
    hε
  refine ⟨δ, hδ, hev.mono fun m hm h u hh hu hdom => hm (h, u) hdom ?_⟩
  obtain ⟨k, hk, hhk⟩ := mem_thickening_iff.1 hh
  refine mem_thickening_iff.2 ⟨(k, 0), ⟨hk, rfl⟩, ?_⟩
  rw [Prod.dist_eq, dist_zero_right]
  exact max_lt hhk hu

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **Lemma S.3.8** of Fang and Santos (2019) (Supplementary Appendix p. 23; stated in the main
text after display (25), pp. 390–391, for the numerical derivative of Hong and Li (2017)), in
its most general form: the numerical derivative
`φ̂'_n(h) = (φ(θ̂_n + s_n h) − φ(θ̂_n))/s_n` satisfies Assumption 4 (`DerivEstConsistent`)
whenever `(θ̂_n − θ₀)/s_n → 0` and `(φ(θ̂_n) − φ(θ₀))/s_n → 0` in outer probability. The paper
assumes Assumptions 1–2 and `r_n s_n → ∞`, which imply both conditions
(`HadamardDirDiff.derivEstConsistent_numerical_of_weakConv`); here neither the weak convergence
of `r_n(θ̂_n − θ₀)` nor continuity of `φ'` off `D₀` is needed. Domain: `θ̂_n + s_n h ∈ D_φ` for
all `h`; when some `Ω_n` is nonempty this says `D_φ = D` (the paper takes `φ̂'_n` defined on all
of `D`). The proof shows more than (23): the `δ` it produces depends only on `K` and `ε`, and
the probabilities tend to `0`; only the form (23) is stated. -/
theorem HadamardDirDiff.derivEstConsistent_numerical (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : ∀ k ∈ D₀, ContinuousAt φ' k) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hs0 : Tendsto s atTop (𝓝 0)) {θh : ∀ n, Ω n → D}
    (hdom : ∀ n ω h, θh n ω + s n • h ∈ Dφ)
    (hu : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖(s n)⁻¹ • (θh n ω - θ₀)‖}) atTop (𝓝 0))
    (hv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖(s n)⁻¹ • (φ (θh n ω) - φ θ₀)‖}) atTop (𝓝 0)) :
    DerivEstConsistent μ (fun n ω h => (s n)⁻¹ • (φ (θh n ω + s n • h) - φ (θh n ω))) φ' D₀ := by
  intro K hK hKD ε hε η hη
  obtain ⟨δ, hδ, hev⟩ := hφ.exists_eventually_dist_quotient_lt hφ' hs hs0 hK hKD
    (ε := ε / 2) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  have hT := (hu (δ / 2) (by positivity)).add (hv (ε / 2) (by positivity))
  rw [add_zero] at hT
  have hT' := (ENNReal.tendsto_nhds_zero.1 hT) (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
  filter_upwards [hev, hT'] with n hn hnT
  have hsub : {ω | ∃ h ∈ thickening δ K,
      ε < dist ((s n)⁻¹ • (φ (θh n ω + s n • h) - φ (θh n ω))) (φ' h)} ⊆
      {ω | δ / 2 < ‖(s n)⁻¹ • (θh n ω - θ₀)‖} ∪
        {ω | ε / 2 < ‖(s n)⁻¹ • (φ (θh n ω) - φ θ₀)‖} := by
    rintro ω ⟨h, hh, hlt⟩
    by_contra hcon
    have hU : ‖(s n)⁻¹ • (θh n ω - θ₀)‖ ≤ δ / 2 := not_lt.1 fun h' => hcon (Or.inl h')
    have hV : ‖(s n)⁻¹ • (φ (θh n ω) - φ θ₀)‖ ≤ ε / 2 := not_lt.1 fun h' => hcon (Or.inr h')
    have he : θ₀ + s n • (h + (s n)⁻¹ • (θh n ω - θ₀)) = θh n ω + s n • h := by
      rw [smul_add, smul_inv_smul₀ (hs n).ne']; abel
    have key := hn h ((s n)⁻¹ • (θh n ω - θ₀)) hh (by linarith)
      (by rw [he]; exact hdom n ω h)
    rw [he] at key
    have hsplit : (s n)⁻¹ • (φ (θh n ω + s n • h) - φ (θh n ω)) - φ' h =
        ((s n)⁻¹ • (φ (θh n ω + s n • h) - φ θ₀) - φ' h) -
          (s n)⁻¹ • (φ (θh n ω) - φ θ₀) := by
      rw [smul_sub, smul_sub, smul_sub]; abel
    rw [dist_eq_norm, hsplit] at hlt
    rw [dist_eq_norm] at key
    linarith [norm_sub_le ((s n)⁻¹ • (φ (θh n ω + s n • h) - φ θ₀) - φ' h)
      ((s n)⁻¹ • (φ (θh n ω) - φ θ₀))]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans hnT)

/-- **Lemma S.3.8** of Fang and Santos (2019) (Supplementary Appendix p. 23) with a **local
domain condition** (the library's own generalization of
`HadamardDirDiff.derivEstConsistent_numerical`): instead of `θ̂_n + s_n h ∈ D_φ` for all `h` and
`ω` (which forces `D_φ = D`), it suffices that for every radius `R`, the outer probability that
`θ̂_n + s_n h ∉ D_φ` for some `‖h‖ ≤ R` tends to `0`. Assumption 4 only concerns `h` near a
compact `K`, so only such `h` matter; on the exceptional event the numerical derivative may take
arbitrary (junk) values. -/
theorem HadamardDirDiff.derivEstConsistent_numerical_local
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : ∀ k ∈ D₀, ContinuousAt φ' k) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hs0 : Tendsto s atTop (𝓝 0)) {θh : ∀ n, Ω n → D}
    (hdom : ∀ R : ℝ, Tendsto (fun n => μ n {ω | ∃ h : D, ‖h‖ ≤ R ∧ θh n ω + s n • h ∉ Dφ})
      atTop (𝓝 0))
    (hu : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖(s n)⁻¹ • (θh n ω - θ₀)‖}) atTop (𝓝 0))
    (hv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < ‖(s n)⁻¹ • (φ (θh n ω) - φ θ₀)‖}) atTop (𝓝 0)) :
    DerivEstConsistent μ (fun n ω h => (s n)⁻¹ • (φ (θh n ω + s n • h) - φ (θh n ω))) φ' D₀ := by
  intro K hK hKD ε hε η hη
  obtain ⟨δ, hδ, hev⟩ := hφ.exists_eventually_dist_quotient_lt hφ' hs hs0 hK hKD
    (ε := ε / 2) (by positivity)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  refine ⟨δ, hδ, ?_⟩
  have hT := ((hu (δ / 2) (by positivity)).add (hv (ε / 2) (by positivity))).add
    (hdom (|R| + δ))
  rw [add_zero, add_zero] at hT
  have hT' := (ENNReal.tendsto_nhds_zero.1 hT) (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
  filter_upwards [hev, hT'] with n hn hnT
  have hsub : {ω | ∃ h ∈ thickening δ K,
      ε < dist ((s n)⁻¹ • (φ (θh n ω + s n • h) - φ (θh n ω))) (φ' h)} ⊆
      ({ω | δ / 2 < ‖(s n)⁻¹ • (θh n ω - θ₀)‖} ∪
        {ω | ε / 2 < ‖(s n)⁻¹ • (φ (θh n ω) - φ θ₀)‖}) ∪
        {ω | ∃ h : D, ‖h‖ ≤ |R| + δ ∧ θh n ω + s n • h ∉ Dφ} := by
    rintro ω ⟨h, hh, hlt⟩
    by_contra hcon
    have hU : ‖(s n)⁻¹ • (θh n ω - θ₀)‖ ≤ δ / 2 :=
      not_lt.1 fun h' => hcon (Or.inl (Or.inl h'))
    have hV : ‖(s n)⁻¹ • (φ (θh n ω) - φ θ₀)‖ ≤ ε / 2 :=
      not_lt.1 fun h' => hcon (Or.inl (Or.inr h'))
    have hD : θh n ω + s n • h ∈ Dφ := by
      by_contra hnot
      refine hcon (Or.inr ⟨h, ?_, hnot⟩)
      obtain ⟨k, hk, hdk⟩ := mem_thickening_iff.1 hh
      have h1 := norm_le_norm_add_norm_sub' h k
      rw [← dist_eq_norm] at h1
      linarith [hR k hk, le_abs_self R]
    have he : θ₀ + s n • (h + (s n)⁻¹ • (θh n ω - θ₀)) = θh n ω + s n • h := by
      rw [smul_add, smul_inv_smul₀ (hs n).ne']; abel
    have key := hn h ((s n)⁻¹ • (θh n ω - θ₀)) hh (by linarith) (by rw [he]; exact hD)
    rw [he] at key
    have hsplit : (s n)⁻¹ • (φ (θh n ω + s n • h) - φ (θh n ω)) - φ' h =
        ((s n)⁻¹ • (φ (θh n ω + s n • h) - φ θ₀) - φ' h) -
          (s n)⁻¹ • (φ (θh n ω) - φ θ₀) := by
      rw [smul_sub, smul_sub, smul_sub]; abel
    rw [dist_eq_norm, hsplit] at hlt
    rw [dist_eq_norm] at key
    linarith [norm_sub_le ((s n)⁻¹ • (φ (θh n ω + s n • h) - φ θ₀) - φ' h)
      ((s n)⁻¹ • (φ (θh n ω) - φ θ₀))]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) le_rfl).trans hnT))

end Numerical

section NumericalWeak

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {φ : D → E} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → E}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **Lemma S.3.8** of Fang and Santos (2019) (Supplementary Appendix p. 23) under the paper's
hypotheses: Assumption 1 (Hadamard directional differentiability, with `φ'` extended
continuously to `D`), Assumption 2 (`θ̂_n ∈ D_φ`, `r_n(θ̂_n − θ₀) ⇝ L` with `L` concentrated on
compacts inside `D₀`), a step size `s_n > 0` with `s_n → 0` and `r_n s_n → ∞`, and
`θ̂_n + s_n h ∈ D_φ` for all `h` (in effect `D_φ = D`; it also gives `θ̂_n ∈ D_φ`). Then the
numerical derivative `φ̂'_n(h) = (φ(θ̂_n + s_n h) − φ(θ̂_n))/s_n` satisfies Assumption 4. -/
theorem HadamardDirDiff.derivEstConsistent_numerical_of_weakConv
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') (hφ' : Continuous φ') {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {θh : ∀ n, Ω n → D}
    {L : Measure D} (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θ₀)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs0 : Tendsto s atTop (𝓝 0))
    (hrs : Tendsto (fun n => r n * s n) atTop atTop)
    (hdom : ∀ n ω h, θh n ω + s n • h ∈ Dφ) :
    DerivEstConsistent μ (fun n ω h => (s n)⁻¹ • (φ (θh n ω + s n • h) - φ (θh n ω))) φ' D₀ := by
  have := WeakConv.isProbabilityMeasure hconv
  have hscale : ∀ᶠ n in atTop, ∀ x : E, (r n * s n)⁻¹ • (r n • x) = (s n)⁻¹ • x := by
    filter_upwards [hr.eventually_gt_atTop 0] with n hn x
    rw [smul_smul]; congr 1; field_simp
  have hscaleD : ∀ᶠ n in atTop, ∀ x : D, (r n * s n)⁻¹ • (r n • x) = (s n)⁻¹ • x := by
    filter_upwards [hr.eventually_gt_atTop 0] with n hn x
    rw [smul_smul]; congr 1; field_simp
  refine hφ.derivEstConsistent_numerical (fun k _ => hφ'.continuousAt) hs hs0 hdom
    (fun ε hε => ?_) (fun ε hε => ?_)
  · have := tendsto_measure_lt_norm_inv_smul hconv
      (fun η hη => (hcpt η hη).imp fun K hK => ⟨hK.1, hK.2.2⟩) hrs hε
    refine this.congr' (hscaleD.mono fun n hn => ?_)
    simp only [hn]
  · have hθ : ∀ n ω, θh n ω ∈ Dφ := fun n ω => by simpa using hdom n ω 0
    have hw := hφ.weakConv_map hφ' hr hθ hconv hcpt
    have hM : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L.map φ' Kᶜ ≤ ENNReal.ofReal η := by
      intro η hη
      obtain ⟨K, hK, -, hLK⟩ := hcpt η hη
      refine ⟨φ' '' K, hK.image hφ', ?_⟩
      rw [Measure.map_apply hφ'.measurable (hK.image hφ').isClosed.measurableSet.compl]
      exact (measure_mono (s := φ' ⁻¹' (φ' '' K)ᶜ) (t := Kᶜ)
        fun x hx hxK => hx (mem_image_of_mem φ' hxK)).trans hLK
    have := tendsto_measure_lt_norm_inv_smul hw hM hrs hε
    refine this.congr' (hscale.mono fun n hn => ?_)
    simp only [hn]

/-- **Lemma S.3.8** of Fang and Santos (2019) (Supplementary Appendix p. 23) under the paper's
hypotheses, with a **local domain condition** (the library's own generalization of
`HadamardDirDiff.derivEstConsistent_numerical_of_weakConv`): `θ̂_n ∈ D_φ` for all `n` and `ω`,
and for every radius `R` the outer probability that `θ̂_n + s_n h ∉ D_φ` for some `‖h‖ ≤ R`
tends to `0` (instead of `θ̂_n + s_n h ∈ D_φ` for all `h`, which forces `D_φ = D`). -/
theorem HadamardDirDiff.derivEstConsistent_numerical_of_weakConv_local
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') (hφ' : Continuous φ') {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {θh : ∀ n, Ω n → D}
    {L : Measure D} (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θ₀)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs0 : Tendsto s atTop (𝓝 0))
    (hrs : Tendsto (fun n => r n * s n) atTop atTop) (hθ : ∀ n ω, θh n ω ∈ Dφ)
    (hdom : ∀ R : ℝ, Tendsto (fun n => μ n {ω | ∃ h : D, ‖h‖ ≤ R ∧ θh n ω + s n • h ∉ Dφ})
      atTop (𝓝 0)) :
    DerivEstConsistent μ (fun n ω h => (s n)⁻¹ • (φ (θh n ω + s n • h) - φ (θh n ω))) φ' D₀ := by
  have := WeakConv.isProbabilityMeasure hconv
  have hscale : ∀ᶠ n in atTop, ∀ x : E, (r n * s n)⁻¹ • (r n • x) = (s n)⁻¹ • x := by
    filter_upwards [hr.eventually_gt_atTop 0] with n hn x
    rw [smul_smul]; congr 1; field_simp
  have hscaleD : ∀ᶠ n in atTop, ∀ x : D, (r n * s n)⁻¹ • (r n • x) = (s n)⁻¹ • x := by
    filter_upwards [hr.eventually_gt_atTop 0] with n hn x
    rw [smul_smul]; congr 1; field_simp
  refine hφ.derivEstConsistent_numerical_local (fun k _ => hφ'.continuousAt) hs hs0 hdom
    (fun ε hε => ?_) (fun ε hε => ?_)
  · have := tendsto_measure_lt_norm_inv_smul hconv
      (fun η hη => (hcpt η hη).imp fun K hK => ⟨hK.1, hK.2.2⟩) hrs hε
    refine this.congr' (hscaleD.mono fun n hn => ?_)
    simp only [hn]
  · have hw := hφ.weakConv_map hφ' hr hθ hconv hcpt
    have hM : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L.map φ' Kᶜ ≤ ENNReal.ofReal η := by
      intro η hη
      obtain ⟨K, hK, -, hLK⟩ := hcpt η hη
      refine ⟨φ' '' K, hK.image hφ', ?_⟩
      rw [Measure.map_apply hφ'.measurable (hK.image hφ').isClosed.measurableSet.compl]
      exact (measure_mono (s := φ' ⁻¹' (φ' '' K)ᶜ) (t := Kᶜ)
        fun x hx hxK => hx (mem_image_of_mem φ' hxK)).trans hLK
    have := tendsto_measure_lt_norm_inv_smul hw hM hrs hε
    refine this.congr' (hscale.mono fun n hn => ?_)
    simp only [hn]

end NumericalWeak

section Convexity

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- **Subadditivity of a convex, positively homogeneous derivative** (Fang and Santos (2019),
p. 395, the display before Corollary 3.2): if `g` is convex on a convex set `C` and
`g(2x) = 2g(x)` for `x ∈ C`, then `g(x + y) ≤ g(x) + g(y)` for `x, y ∈ C`. Only homogeneity at
the factor `2` is used. -/
theorem ConvexOn.add_le_of_two_smul {C : Set D} {g : D → ℝ} (hg : ConvexOn ℝ C g)
    (hhom : ∀ x ∈ C, g ((2 : ℝ) • x) = 2 * g x) {x y : D} (hx : x ∈ C) (hy : y ∈ C) :
    g (x + y) ≤ g x + g y := by
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ C :=
    hg.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have h2 : x + y = (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
    rw [smul_add, smul_smul, smul_smul]; norm_num
  have hc := hg.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [smul_eq_mul, smul_eq_mul] at hc
  rw [h2, hhom _ hm]
  linarith

/-- **The least favorable local limit** (Fang and Santos (2019), p. 395, the display before
Corollary 3.2): for `g = φ'_{θ₀}` convex on the convex `C` and homogeneous, and a drift `y ∈ C`
with `g(y) ≤ 0`, `g(x + y) ≤ g(x)` for all `x ∈ C`; hence, for any law `L` concentrated on `C`,
`L(g(G + y) > c) ≤ L(g(G) > c)` for every `c`, so `g(G₀)` has the largest quantiles among the
local limits `g(G₀ + θ'(λ))`. This is the step behind Corollary 3.2; the corollary itself is
`HadamardDirDiff.limsup_rejection_local_le` (`Literature/FangSantosLocal.lean`), which uses the
`≥ c` form `ConvexOn.measure_le_add_le`. Gaussianity of `G₀` is not used here (the paper uses
it in Corollary 3.2 to get continuity of the limiting cdf at `c_{1−α}`). -/
theorem ConvexOn.measure_lt_add_le [MeasurableSpace D] {C : Set D} {g : D → ℝ}
    (hg : ConvexOn ℝ C g) (hhom : ∀ x ∈ C, g ((2 : ℝ) • x) = 2 * g x) {y : D} (hy : y ∈ C)
    (hgy : g y ≤ 0) {L : Measure D} (hL : L Cᶜ = 0) (c : ℝ) :
    L {h | c < g (h + y)} ≤ L {h | c < g h} := by
  have hsub : {h | c < g (h + y)} ⊆ {h | c < g h} ∪ Cᶜ := by
    intro h hh
    by_cases hC : h ∈ C
    · exact Or.inl (show c < g h from
        lt_of_lt_of_le (show c < g (h + y) from hh)
          ((ConvexOn.add_le_of_two_smul hg hhom hC hy).trans (by linarith)))
    · exact Or.inr hC
  calc L {h | c < g (h + y)} ≤ L ({h | c < g h} ∪ Cᶜ) := measure_mono hsub
    _ ≤ L {h | c < g h} + L Cᶜ := measure_union_le _ _
    _ = L {h | c < g h} := by rw [hL, add_zero]

/-- The least favorable local limit, closed form (as `ConvexOn.measure_lt_add_le`, with
`c ≤ ·` in place of `c < ·`): `L(g(G + y) ≥ c) ≤ L(g(G) ≥ c)`. Used for Corollary 3.2 of Fang
and Santos (2019) in `HadamardDirDiff.limsup_rejection_local_le`. -/
theorem ConvexOn.measure_le_add_le [MeasurableSpace D] {C : Set D} {g : D → ℝ}
    (hg : ConvexOn ℝ C g) (hhom : ∀ x ∈ C, g ((2 : ℝ) • x) = 2 * g x) {y : D} (hy : y ∈ C)
    (hgy : g y ≤ 0) {L : Measure D} (hL : L Cᶜ = 0) (c : ℝ) :
    L {h | c ≤ g (h + y)} ≤ L {h | c ≤ g h} := by
  have hsub : {h | c ≤ g (h + y)} ⊆ {h | c ≤ g h} ∪ Cᶜ := by
    intro h hh
    by_cases hC : h ∈ C
    · exact Or.inl (show c ≤ g h from
        le_trans (show c ≤ g (h + y) from hh)
          ((ConvexOn.add_le_of_two_smul hg hhom hC hy).trans (by linarith)))
    · exact Or.inr hC
  calc L {h | c ≤ g (h + y)} ≤ L ({h | c ≤ g h} ∪ Cᶜ) := measure_mono hsub
    _ ≤ L {h | c ≤ g h} + L Cᶜ := measure_union_le _ _
    _ = L {h | c ≤ g h} := by rw [hL, add_zero]

/-- Footnote 10 of Fang and Santos (2019) (p. 395): under the null `φ(θ_n) ≤ 0` along a local
sequence with `φ(θ₀) = 0` and `r_n(θ_n − θ₀) → θ' ∈ D₀`, the derivative at the drift is
nonpositive: `φ'_{θ₀}(θ') ≤ 0`. Stated with the weaker hypothesis `φ(θ_n) ≤ φ(θ₀)` (implied by
`φ(θ_n) ≤ 0 = φ(θ₀)`). -/
theorem HadamardDirDiff.apply_nonpos_of_null {φ : D → ℝ} {Dφ : Set D} {θ₀ : D} {D₀ : Set D}
    {φ' : D → ℝ} (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {θs : ℕ → D} (hθs : ∀ n, θs n ∈ Dφ)
    (hnull : ∀ n, φ (θs n) ≤ φ θ₀) {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ')) : φ' θ' ≤ 0 := by
  have hpos := hr.eventually_gt_atTop 0
  have hrep : ∀ᶠ n in atTop, θ₀ + (r n)⁻¹ • (r n • (θs n - θ₀)) = θs n :=
    hpos.mono fun n hn => by rw [inv_smul_smul₀ hn.ne', add_sub_cancel]
  have key := hφ.tendsto_of_eventually (t := fun n => (r n)⁻¹) hθ'
    (hpos.mono fun n hn => inv_pos.2 hn) (tendsto_inv_atTop_zero.comp hr) hlim
    (hrep.mono fun n hn => by rw [hn]; exact hθs n)
  refine le_of_tendsto key ?_
  filter_upwards [hrep, hpos] with n hn hn'
  rw [hn, inv_inv, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hn'.le (sub_nonpos.2 (hnull n))

end Convexity

section Equicontinuous

variable {D E : Type*} [PseudoMetricSpace D] [PseudoMetricSpace E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **Lemma S.3.6** of Fang and Santos (2019) (Supplementary Appendix p. 22; Remark 3.4, p. 390),
in general form: pointwise consistency `φ̂'_n(h) → φ'(h)` in outer probability for `h ∈ D₀`,
plus asymptotic equicontinuity in probability of `φ̂'_n` (for all `ε, η > 0` there is `ρ > 0`
with `P*(∃ x, y : d(x, y) < ρ, d(φ̂'_n(x), φ̂'_n(y)) > ε) ≤ η` eventually), plus continuity
of `φ'` at the points of `D₀`, imply Assumption 4. The paper assumes the Hölder bound
`‖φ̂'_n(h₁) − φ̂'_n(h₂)‖ ≤ C_n ‖h₁ − h₂‖^κ` with `C_n = O_p(1)`, which implies the
equicontinuity condition (`derivEstConsistent_of_holder`). The proof follows the paper's
(S.111)–(S.118): a finite net of `K` and uniform continuity of `φ'` at `K`. -/
theorem derivEstConsistent_of_equicontinuous {φh : ∀ n, Ω n → D → E} {φ' : D → E}
    {D₀ : Set D} (hφ' : ∀ k ∈ D₀, ContinuousAt φ' k)
    (hpt : ∀ h ∈ D₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dist (φh n ω h) (φ' h)}) atTop (𝓝 0))
    (heq : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ ρ > 0, ∀ᶠ n in atTop,
      μ n {ω | ∃ x y, dist x y < ρ ∧ ε < dist (φh n ω x) (φh n ω y)} ≤ ENNReal.ofReal η) :
    DerivEstConsistent μ φh φ' D₀ := by
  classical
  intro K hK hKD ε hε η hη
  obtain ⟨ρ₁, hρ₁, hUC⟩ := exists_pos_forall_dist_lt_of_isCompact hK
    (fun k hk => hφ' k (hKD hk)) (ε := ε / 4) (by positivity)
  obtain ⟨ρ₂, hρ₂, hev⟩ := heq (ε / 4) (by positivity) (η / 2) (by positivity)
  set δ : ℝ := min ρ₁ ρ₂ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have h2δ1 : 2 * δ ≤ ρ₁ := by have := min_le_left ρ₁ ρ₂; linarith
  have h2δ2 : 2 * δ ≤ ρ₂ := by have := min_le_right ρ₁ ρ₂; linarith
  obtain ⟨t, htK, htf, hKt⟩ := finite_approx_of_totallyBounded hK.totallyBounded δ hδ
  refine ⟨δ, hδ, ?_⟩
  have hfin : Tendsto (fun n => ∑ j ∈ htf.toFinset,
      μ n {ω | ε / 2 < dist (φh n ω j) (φ' j)}) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ j ∈ htf.toFinset, (0 : ℝ≥0∞) by simp]
    exact tendsto_finsetSum _ fun j hj =>
      hpt j (hKD (htK (htf.mem_toFinset.1 hj))) (ε / 2) (by positivity)
  have hfin' := (ENNReal.tendsto_nhds_zero.1 hfin) (ENNReal.ofReal (η / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [hev, hfin'] with n h1 h2
  have hsub : {ω | ∃ h ∈ thickening δ K, ε < dist (φh n ω h) (φ' h)} ⊆
      {ω | ∃ x y, dist x y < ρ₂ ∧ ε / 4 < dist (φh n ω x) (φh n ω y)} ∪
        ⋃ j ∈ htf.toFinset, {ω | ε / 2 < dist (φh n ω j) (φ' j)} := by
    rintro ω ⟨h, hh, hlt⟩
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_exists, not_and,
      not_lt] at hcon
    obtain ⟨hA, hB⟩ := hcon
    obtain ⟨k, hk, hhk⟩ := mem_thickening_iff.1 hh
    obtain ⟨j, hj, hkj⟩ := mem_iUnion₂.1 (hKt hk)
    have hjK : j ∈ K := htK hj
    have hhj : dist h j < 2 * δ := by
      have := dist_triangle h k j
      have := mem_ball.1 hkj
      linarith
    have e1 := hA h j (by linarith)
    have e2 := hB j (htf.mem_toFinset.2 hj)
    have e3 := hUC j hjK h (by rw [dist_comm]; linarith)
    have := dist_triangle4 (φh n ω h) (φh n ω j) (φ' j) (φ' h)
    linarith
  calc μ n {ω | ∃ h ∈ thickening δ K, ε < dist (φh n ω h) (φ' h)}
      ≤ μ n {ω | ∃ x y, dist x y < ρ₂ ∧ ε / 4 < dist (φh n ω x) (φh n ω y)} +
        μ n (⋃ j ∈ htf.toFinset, {ω | ε / 2 < dist (φh n ω j) (φ' j)}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
        add_le_add h1 ((measure_biUnion_finset_le _ _).trans h2)
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- **Lemma S.3.6** of Fang and Santos (2019) (Supplementary Appendix p. 22; Remark 3.4,
p. 390), the paper's form: if `d(φ̂'_n(h₁), φ̂'_n(h₂)) ≤ C_n d(h₁, h₂)^κ` for some `κ > 0` and
`C_n = O_p(1)` (`∀ η > 0, ∃ M, P*(C_n > M) ≤ η` eventually), and `φ̂'_n(h) → φ'(h)` in outer
probability for each `h ∈ D₀`, with `φ'` continuous at the points of `D₀`, then Assumption 4
holds. -/
theorem derivEstConsistent_of_holder {φh : ∀ n, Ω n → D → E} {φ' : D → E} {D₀ : Set D}
    (hφ' : ∀ k ∈ D₀, ContinuousAt φ' k)
    (hpt : ∀ h ∈ D₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dist (φh n ω h) (φ' h)}) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ) {C : ∀ n, Ω n → ℝ}
    (hhol : ∀ n ω x y, dist (φh n ω x) (φh n ω y) ≤ C n ω * dist x y ^ κ)
    (hC : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop, μ n {ω | M < C n ω} ≤ ENNReal.ofReal η) :
    DerivEstConsistent μ φh φ' D₀ := by
  refine derivEstConsistent_of_equicontinuous hφ' hpt fun ε hε η hη => ?_
  obtain ⟨M, hM⟩ := hC η hη
  set M' : ℝ := max M 1 with hM'
  have hM'0 : 0 < M' := lt_max_of_lt_right one_pos
  refine ⟨(ε / M') ^ κ⁻¹, by positivity, hM.mono fun n hn => ?_⟩
  refine (measure_mono fun ω hω => ?_).trans hn
  obtain ⟨x, y, hxy, hlt⟩ := hω
  show M < C n ω
  by_contra hCM
  push Not at hCM
  have hpow : dist x y ^ κ < ε / M' := by
    have h1 := Real.rpow_lt_rpow dist_nonneg hxy hκ
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hκ.ne', Real.rpow_one] at h1
  have hC' : C n ω ≤ M' := hCM.trans (le_max_left _ _)
  have h0 : 0 ≤ dist x y ^ κ := Real.rpow_nonneg dist_nonneg κ
  have := hhol n ω x y
  have hle : C n ω * dist x y ^ κ ≤ M' * dist x y ^ κ :=
    mul_le_mul_of_nonneg_right hC' h0
  have : M' * dist x y ^ κ < M' * (ε / M') := mul_lt_mul_of_pos_left hpow hM'0
  rw [mul_div_cancel₀ _ hM'0.ne'] at this
  linarith

end Equicontinuous

section Examples

/-- A finite Borel measure on a complete separable (pseudo)metrizable space, such as `ℝ`, is
concentrated on compacts (Mathlib's `isTightMeasureSet_singleton`), in the form used above. -/
theorem exists_isCompact_measure_compl_le_ofReal {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [TopologicalSpace.IsCompletelyPseudoMetrizableSpace X]
    [SecondCountableTopology X] [BorelSpace X] (L : Measure X) [IsFiniteMeasure L] (η : ℝ)
    (hη : 0 < η) :
    ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK, hKL⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := L)) (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
  exact ⟨K, hK, hKL L rfl⟩

/-- The derivative (12) at `θ₀ = 0` is `h ↦ max{h, 0}`. -/
theorem maxZeroDeriv_zero : maxZeroDeriv 0 = fun h => max h 0 := by
  funext h; simp [maxZeroDeriv]

/-- For `φ(θ) = max{θ, 0}` at `θ₀ = 0`, display (S.31) fails at any `a > 0`, for any law `L`
on `ℝ` charging the negative half-line: `max{G + a, 0} − a` is negative exactly when `G < 0`,
while `max{G, 0} ≥ 0`. -/
theorem map_translate_maxZero_ne {L : Measure ℝ} (hL : 0 < L (Iio 0)) {a : ℝ} (ha : 0 < a) :
    L.map (fun h => max (h + a) 0 - max a 0) ≠ L.map (fun h => max h 0) := by
  intro heq
  have hm1 : Measurable fun h : ℝ => max (h + a) 0 - max a 0 := by fun_prop
  have hm2 : Measurable fun h : ℝ => max h 0 := by fun_prop
  have h1 : (L.map (fun h => max (h + a) 0 - max a 0)) (Iio 0) =
      (L.map (fun h => max h 0)) (Iio 0) := by rw [heq]
  rw [Measure.map_apply hm1 measurableSet_Iio, Measure.map_apply hm2 measurableSet_Iio] at h1
  have e1 : (fun h : ℝ => max (h + a) 0 - max a 0) ⁻¹' Iio 0 = Iio 0 := by
    ext h
    simp only [mem_preimage, mem_Iio, max_eq_left ha.le]
    constructor
    · intro hh
      by_contra hc
      push Not at hc
      rw [max_eq_left (by linarith)] at hh
      linarith
    · intro hh
      rcases le_total (h + a) 0 with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']; linarith
  have e2 : (fun h : ℝ => max h 0) ⁻¹' Iio 0 = ∅ := by
    ext h
    simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
    exact le_max_right _ _
  rw [e1, e2, measure_empty] at h1
  exact hL.ne' h1

/-- **Example 2.1 (cont.)** (Fang and Santos (2019), p. 391): for `φ(θ) = max{θ, 0}` at
`θ₀ = 0`, the standard bootstrap `√n(max{X̄*_n, 0} − max{X̄_n, 0})` (here with a general rate
and general bootstrap) is inconsistent whenever the limit law `L` of `r_n(θ̂_n − θ₀)` charges
every neighbourhood of some `a > 0` and the negative half-line (e.g. `L = N(0, σ²)`,
`σ > 0`), in the library's bootstrap model with a consistent bootstrap of `θ̂_n`. This is the
case `θ₀ = 0` of the paper's "the standard bootstrap is consistent iff `θ₀ ≠ 0`", obtained from
the necessity step `HadamardDirDiff.map_translate_eq_of_standardBootstrap` without
Gaussianity. -/
theorem not_standardBootstrap_max_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
    {Pn : ∀ n, Ω n → ℝ} {Ph : ∀ n, Ω n → W n → ℝ} {L : Measure ℝ}
    (hconv : WeakConv μ (fun n ω => r n • Pn n ω) atTop L)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) (haL : ∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ)) (hneg : 0 < L (Iio 0)) :
    ¬ ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < dBL (unifLaw fun w =>
      r n • (max (Ph n ω w) 0 - max (Pn n ω) 0)) (L.map fun h => max h 0)}) atTop (𝓝 0) := by
  intro hstd
  have := WeakConv.isProbabilityMeasure hconv
  have hconv' : WeakConv μ (fun n ω => r n • (Pn n ω - 0)) atTop L := by
    simpa only [sub_zero] using hconv
  have hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ univ ∧ L Kᶜ ≤ ENNReal.ofReal η :=
    fun η hη => (exists_isCompact_measure_compl_le_ofReal L η hη).imp
      fun K hK => ⟨hK.1, subset_univ K, hK.2⟩
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have := hφ.map_translate_eq_of_standardBootstrap (continuous_id.max continuous_const)
    trivial (fun _ _ _ _ => trivial) hr (fun _ _ => trivial) (fun _ _ _ => trivial) hconv'
    hcpt hboot hstd trivial haL
  exact map_translate_maxZero_ne hneg ha this

/-- **Example 2.1 (cont.)**, the numerical derivative (Fang and Santos (2019), pp. 390–391,
display (25)): for `φ(θ) = max{θ, 0}` at any `θ₀`, the numerical derivative
`(max{θ̂_n + s_n h, 0} − max{θ̂_n, 0})/s_n` satisfies Assumption 4 whenever
`r_n(θ̂_n − θ₀) ⇝ L`, `s_n ↓ 0` and `r_n s_n → ∞` (the limit `L` is tight automatically,
`exists_isCompact_measure_compl_le_ofReal`). -/
theorem derivEstConsistent_numerical_max_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] (θ₀ : ℝ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {θh : ∀ n, Ω n → ℝ} {L : Measure ℝ}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θ₀)) atTop L)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs0 : Tendsto s atTop (𝓝 0))
    (hrs : Tendsto (fun n => r n * s n) atTop atTop) :
    DerivEstConsistent μ (fun n ω h => (s n)⁻¹ • (max (θh n ω + s n • h) 0 - max (θh n ω) 0))
      (maxZeroDeriv θ₀) univ := by
  have := WeakConv.isProbabilityMeasure hconv
  have hc : Continuous (maxZeroDeriv θ₀) := by
    unfold maxZeroDeriv
    split_ifs
    · exact continuous_id
    · exact continuous_id.max continuous_const
    · exact continuous_const
  exact (hadamardDirDiff_max_zero θ₀).derivEstConsistent_numerical_of_weakConv
    (φ := fun θ : ℝ => max θ 0) hc hr hconv
    (fun η hη => (exists_isCompact_measure_compl_le_ofReal L η hη).imp
      fun K hK => ⟨hK.1, subset_univ K, hK.2⟩) hs hs0 hrs
    (fun _ _ _ => trivial)

end Examples

end EmpiricalProcess
