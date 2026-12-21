/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ConvolutionProof

/-!
# Convolution theorem for general tangent spaces

van der Vaart and Wellner (2023), §3.12, Theorem 3.12.2 (p. 561) and its proof, part (b),
p. 562. The set-up and the `Prop` statements are those of
`EmpiricalProcess.Statistics.Convolution`; part (a) (finite-dimensional `H`) is
`EmpiricalProcess.Statistics.ConvolutionProof`.

## Main results

* `isTightMeasureSet_range_of_conv_symm`: if `L = Wᵢ ∗ Gᵢ` with `L` tight and each `Gᵢ`
  symmetric, then `{Gᵢ}` is uniformly tight (the book's argument on p. 562, for any family of
  symmetric factors).
* `isTightMeasureSet_range_of_conv`: if moreover `{Gᵢ}` is uniformly tight, so is `{Wᵢ}`.
* `map_neg_eq_self_of_map_eq_gaussianReal`: a law with centered normal one-dimensional images
  `b(γ)` is symmetric.
* `exists_conv_gaussian_of_tendsto`: along any nontrivial filter (a net), a family
  `L = Wᵢ ∗ γᵢ` with `b(γᵢ) = N(0, vᵢ(b))`, `vᵢ(b) → v₀(b)` and `γᵢ` concentrated on a closed
  set `C` has a limit `L = W₀ ∗ γ₀` with `b(γ₀) = N(0, v₀(b))` and `γ₀` concentrated on `C`.
* `tendsto_norm_comp_subtypeL`: `‖f|_F‖ → ‖f‖` along the finite-dimensional subspaces `F` of an
  inner product space, directed by inclusion.
* `exists_conv_gaussian_of_finiteDimensional`: the finite stage `L = W_F ∗ G_F` of part (b).
* `convolutionConclusion_of_measurable_general`,
  `convolutionConclusion_of_asymptoticallyNormal_general`:
  Theorem 3.12.2 for an arbitrary inner product space `H`, a separable Banach space `B` and
  measurable `rₙ(Tₙ − κₙ(0))`.
* `liminf_risk_ge_of_measurable_general`: the display on p. 563 in the same setting, with
  Anderson's lemma (`AndersonLemmaStatement`) as a hypothesis; it supersedes
  `liminf_risk_ge_of_measurable`. The hypothesis is discharged in
  `liminf_risk_ge_of_measurable_general'` (`EmpiricalProcess.Statistics.AndersonRisk`).

## Deviations from the book

* `H` is any real inner product space; no separability or completeness is used. The book's
  net of finite-dimensional subspaces directed by inclusion is used as is (the filter `atTop`
  on `{F : Submodule ℝ H // FiniteDimensional ℝ F}`). For the restriction `f_F` of `b* ∘ κ̇` to
  `F`, `‖f_F‖² = ∑ᵢ (b*κ̇hᵢ)²` for an orthonormal basis `hᵢ` of `F`, and these converge to
  `‖b* ∘ κ̇‖²` along the net (their monotonicity is not used).
* As in `convolutionConclusion_of_measurable`, `B` is separable and complete and
  `rₙ(Tₙ − κₙ(0))` measurable, so that Prohorov's theorem is Mathlib's; the book allows
  non-measurable `Tₙ` and nonseparable `B`.
* The book asserts that every weak limit point of the net `(G_F, W_F)` satisfies the
  requirements; that form, and the convergence of the whole net, are in
  `EmpiricalProcess.Statistics.ConvolutionLimitPoints` (`conv_gaussian_of_mapClusterPt`,
  `tendsto_convolutionStages`). Here the existence of a limit point
  (along an ultrafilter finer than `atTop`) is
  Prohorov's theorem for the uniformly tight families, and the identification is through
  characteristic functions: `φ_L = φ_{W_F} φ_{G_F} → φ_W φ_G`, `φ_{b(G_F)}` converges to the
  normal characteristic function of variance `‖κ̇*b‖²`, and the support statement is the closed-set
  half of the portmanteau theorem. Independence of `G` and `W` is built in by taking the product
  of their laws.
* In the tightness step the book uses "by symmetry" for the Gaussian `G_F`; here symmetry is
  derived from the centered normal laws of the `b(G_F)` through characteristic functions.

## Related results

* `ConvolutionTheoremStatement` itself (nonseparable `B`, non-measurable `Tₙ`):
  `convolutionTheoremStatement` in `EmpiricalProcess.Statistics.ConvolutionGeneral`, by reduction
  to the results here.
* Lemma 3.12.4 (Anderson's lemma), a hypothesis of `liminf_risk_ge_of_measurable_general` here:
  `andersonLemmaStatement` in `EmpiricalProcess.Statistics.AndersonRisk`, where the
  unconditional form `liminf_risk_ge_of_measurable_general'` is stated.

* The "every limit point" form of part (b): for separable Banach `B` and measurable maps in
  `EmpiricalProcess.Statistics.ConvolutionLimitPoints`; for any Banach `B` and arbitrary
  estimators in `EmpiricalProcess.Statistics.ConvolutionLimitPointsGeneral`.
-/

universe u

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory Complex
open scoped ENNReal NNReal

section Tightness

variable {B : Type*} [NormedAddCommGroup B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B]

/-- The convolution `W ∗ G` evaluated at a measurable set: `(W ∗ G)(A) = ∫ G{y : x + y ∈ A} dW`. -/
theorem conv_apply_eq_lintegral (W G : Measure B) [SFinite G] [SFinite W] {A : Set B}
    (hA : MeasurableSet A) : (W ∗ G) A = ∫⁻ x, G {y | x + y ∈ A} ∂W := by
  rw [Measure.conv, Measure.map_apply measurable_add hA,
    Measure.prod_apply (measurable_add hA)]
  rfl

/-- **Symmetric convolution factors of a tight law are uniformly tight** (proof of
Theorem 3.12.2, part (b), p. 562). If `L = Wᵢ ∗ Gᵢ` for every `i`, with `L` tight and every `Gᵢ`
symmetric (`Gᵢ ∘ (−·)⁻¹ = Gᵢ`), then `{Gᵢ}` is uniformly tight: for `K` compact with
`L(Kᶜ) ≤ ε/2` there is `x₀` with `Gᵢ{y : x₀ + y ∉ K} ≤ ε/2`, by symmetry also
`Gᵢ{y : x₀ − y ∉ K} ≤ ε/2`, and `Gᵢ` gives mass at least `1 − ε` to the compact `½(K − K)`.
The book states this for the Gaussian factors `Gₖ`; only their symmetry is used. -/
theorem isTightMeasureSet_range_of_conv_symm [NormedSpace ℝ B] {ι : Type*} {L : Measure B}
    (hL : IsTightMeasureSet {L}) {G W : ι → Measure B} [∀ i, IsProbabilityMeasure (G i)]
    [∀ i, IsProbabilityMeasure (W i)] (hconv : ∀ i, L = W i ∗ G i)
    (hsymm : ∀ i, (G i).map Neg.neg = G i) : IsTightMeasureSet (range G) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hL ⊢
  intro ε hε
  obtain ⟨K, hK, hLK⟩ := hL (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨(fun p : B × B => (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K),
    (hK.prod hK).image (by fun_prop), ?_⟩
  rintro _ ⟨i, rfl⟩
  have hKm : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
  have h1 : ∫⁻ x, G i {y | x + y ∈ Kᶜ} ∂W i ≤ ε / 2 := by
    rw [← conv_apply_eq_lintegral _ _ hKm, ← hconv i]
    exact hLK L rfl
  have hmeas : Measurable fun x => G i {y | x + y ∈ Kᶜ} :=
    measurable_measure_prodMk_left (ν := G i) (measurable_add hKm)
  obtain ⟨x₀, hx₀⟩ := exists_le_lintegral (μ := W i) hmeas.aemeasurable
  have hS : MeasurableSet {y | x₀ + y ∈ Kᶜ} := measurable_const_add x₀ hKm
  have h2 : G i {y | x₀ - y ∈ Kᶜ} = G i {y | x₀ + y ∈ Kᶜ} := by
    calc G i {y | x₀ - y ∈ Kᶜ} = (G i).map Neg.neg {y | x₀ + y ∈ Kᶜ} := by
          rw [Measure.map_apply measurable_neg hS]
          congr 1
          ext y
          simp [sub_eq_add_neg]
      _ = _ := by rw [hsymm i]
  calc G i ((fun p : B × B => (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K))ᶜ
      ≤ G i ({y | x₀ + y ∈ Kᶜ} ∪ {y | x₀ - y ∈ Kᶜ}) := by
        refine measure_mono fun y hy => ?_
        by_contra hc
        simp only [mem_union, mem_ofPred_eq, mem_compl_iff, not_or, not_not] at hc
        refine hy ⟨(x₀ + y, x₀ - y), ⟨hc.1, hc.2⟩, ?_⟩
        simp only
        module
    _ ≤ G i {y | x₀ + y ∈ Kᶜ} + G i {y | x₀ - y ∈ Kᶜ} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := by
        rw [h2]
        exact add_le_add (hx₀.trans h1) (hx₀.trans h1)
    _ = ε := ENNReal.add_halves ε

/-- **The other convolution factors are uniformly tight** (proof of Theorem 3.12.2, part (b),
p. 562: "the uniform tightness of `L` and the collection `Gₖ` imply the uniform tightness of the
collection `Wₖ`"). If `L = Wᵢ ∗ Gᵢ` with `L` tight and `{Gᵢ}` uniformly tight, then `{Wᵢ}` is
uniformly tight: for compacts `K`, `K'` with `L(Kᶜ) ≤ ε/2` and `Gᵢ(K'ᶜ) ≤ ε/2`,
`Wᵢ((K − K')ᶜ) ≤ L(Kᶜ) + Gᵢ(K'ᶜ) ≤ ε`. This is the case of Problem 3.12.4 (p. 568) with a
fixed tight `L` in a separable `B` (the book's `Lₙ`, `Mₙ`, `Nₙ` are here `L`, `Gᵢ`, `Wᵢ`); the
book cites it for the same step in part (a). The book's version with a uniformly tight sequence
`Lₙ` follows by the same proof with one compact `K` for all `Lₙ` (not formalized). -/
theorem isTightMeasureSet_range_of_conv {ι : Type*} {L : Measure B}
    (hL : IsTightMeasureSet {L}) {G W : ι → Measure B} [∀ i, IsProbabilityMeasure (G i)]
    [∀ i, IsProbabilityMeasure (W i)] (hconv : ∀ i, L = W i ∗ G i)
    (hG : IsTightMeasureSet (range G)) : IsTightMeasureSet (range W) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hL hG ⊢
  intro ε hε
  obtain ⟨K, hK, hLK⟩ := hL (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨K', hK', hGK'⟩ := hG (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨(fun p : B × B => p.1 - p.2) '' (K ×ˢ K'), (hK.prod hK').image (by fun_prop), ?_⟩
  rintro _ ⟨i, rfl⟩
  have hKm : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
  set D := (fun p : B × B => p.1 - p.2) '' (K ×ˢ K')
  calc W i Dᶜ = ((W i).prod (G i)) (Dᶜ ×ˢ univ) := by
        rw [Measure.prod_prod, measure_univ, mul_one]
    _ ≤ ((W i).prod (G i)) ((fun p : B × B => p.1 + p.2) ⁻¹' Kᶜ ∪ univ ×ˢ K'ᶜ) := by
        refine measure_mono fun p hp => ?_
        by_contra hc
        simp only [mem_union, mem_preimage, mem_compl_iff, mem_prod, mem_univ, true_and,
          not_or, not_not] at hc
        exact hp.1 ⟨(p.1 + p.2, p.2), ⟨hc.1, hc.2⟩, by simp⟩
    _ ≤ ((W i).prod (G i)) ((fun p : B × B => p.1 + p.2) ⁻¹' Kᶜ) +
        ((W i).prod (G i)) (univ ×ˢ K'ᶜ) := measure_union_le _ _
    _ = L Kᶜ + G i K'ᶜ := by
        rw [Measure.prod_prod, measure_univ, one_mul, hconv i, Measure.conv,
          Measure.map_apply measurable_add hKm]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hLK L rfl) (hGK' _ ⟨i, rfl⟩)
    _ = ε := ENNReal.add_halves ε

end Tightness

section Limit

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [CompleteSpace B]

/-- A law on `B` whose every image `b(γ)`, `b ∈ B*`, is a centered normal law is symmetric:
`γ ∘ (−·)⁻¹ = γ`. -/
theorem map_neg_eq_self_of_map_eq_gaussianReal {γ : Measure B} [IsProbabilityMeasure γ]
    {v : StrongDual ℝ B → ℝ≥0} (hγ : ∀ b : StrongDual ℝ B, γ.map b = gaussianReal 0 (v b)) :
    γ.map Neg.neg = γ := by
  refine Measure.ext_of_charFunDual (funext fun b => ?_)
  have hneg : γ.map Neg.neg = γ.map (-ContinuousLinearMap.id ℝ B : B →L[ℝ] B) := by
    congr 1
  have hb : b.comp (-ContinuousLinearMap.id ℝ B) = (-1 : ℝ) • b := by
    ext x
    simp
  rw [hneg, charFunDual_map, hb, ← charFun_map_eq_charFunDual_smul,
    charFunDual_eq_charFun_map_one, hγ, charFun_gaussianReal, charFun_gaussianReal]
  congr 1
  push_cast
  ring

omit [SecondCountableTopology B] [CompleteSpace B] in
/-- Characteristic functions are continuous for weak convergence of probability measures. -/
theorem tendsto_charFunDual_of_tendsto {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure B}
    {μ : ProbabilityMeasure B} (h : Tendsto μs l (𝓝 μ)) (b : StrongDual ℝ B) :
    Tendsto (fun i => charFunDual (μs i : Measure B) b) l (𝓝 (charFunDual (μ : Measure B) b)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h
    (BoundedContinuousFunction.probCharDual b)

/-- `v ↦ φ_{N(0, v)}(t)` is continuous. -/
theorem continuous_charFun_gaussianReal (t : ℝ) :
    Continuous fun v : ℝ≥0 => charFun (gaussianReal 0 v) t := by
  simp_rw [charFun_gaussianReal]
  have hv : Continuous fun v : ℝ≥0 => (v : ℂ) := Complex.continuous_ofReal.comp NNReal.continuous_coe
  exact (continuous_const.sub ((hv.mul continuous_const).div_const 2)).cexp

/-- **Limit of Gaussian convolution factors** (proof of Theorem 3.12.2, part (b), p. 562, last
paragraph). Let `L` be a law on a separable Banach space `B` and `(γᵢ, Wᵢ)` a family of laws,
indexed along a nontrivial filter `l` (for instance a net), with `L = Wᵢ ∗ γᵢ`, every `b(γᵢ)`
centered normal with variance `vᵢ(b)`, `vᵢ(b) → v₀(b)` along `l` for every `b ∈ B*`, and every
`γᵢ` concentrated on a closed set `C`. Then `L = W₀ ∗ γ₀` for laws `γ₀`, `W₀` with
`b(γ₀) = N(0, v₀(b))` for every `b` and `γ₀` concentrated on `C`.

The book takes "every weak limit point of the net of laws"; here uniform tightness
(`isTightMeasureSet_range_of_conv_symm`, `isTightMeasureSet_range_of_conv`) and Prohorov's theorem
give a limit point of `(γᵢ, Wᵢ)` along an ultrafilter finer than `l`, and the limit is identified
through characteristic functions. -/
theorem exists_conv_gaussian_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {L : Measure B}
    [IsProbabilityMeasure L] {γ W : ι → Measure B} [∀ i, IsProbabilityMeasure (γ i)]
    [∀ i, IsProbabilityMeasure (W i)] (hconv : ∀ i, L = W i ∗ γ i)
    {v : ι → StrongDual ℝ B → ℝ≥0}
    (hγ : ∀ i (b : StrongDual ℝ B), (γ i).map b = gaussianReal 0 (v i b))
    {v₀ : StrongDual ℝ B → ℝ≥0} (hv : ∀ b, Tendsto (fun i => v i b) l (𝓝 (v₀ b)))
    {C : Set B} (hC : IsClosed C) (hγC : ∀ i, γ i Cᶜ = 0) :
    ∃ γ₀ W₀ : Measure B, IsProbabilityMeasure γ₀ ∧ IsProbabilityMeasure W₀ ∧ L = W₀ ∗ γ₀ ∧
      (∀ b : StrongDual ℝ B, γ₀.map b = gaussianReal 0 (v₀ b)) ∧ γ₀ Cᶜ = 0 := by
  have hLt : IsTightMeasureSet {L} := isTightMeasureSet_singleton
  have hGt := isTightMeasureSet_range_of_conv_symm hLt hconv
    fun i => map_neg_eq_self_of_map_eq_gaussianReal (hγ i)
  have hWt := isTightMeasureSet_range_of_conv hLt hconv hGt
  let g : ι → ProbabilityMeasure B := fun i => ⟨γ i, inferInstance⟩
  let w : ι → ProbabilityMeasure B := fun i => ⟨W i, inferInstance⟩
  have hcg : IsCompact (closure (range g)) := isCompact_closure_of_isTightMeasureSet
    (hGt.subset (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩))
  have hcw : IsCompact (closure (range w)) := isCompact_closure_of_isTightMeasureSet
    (hWt.subset (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩))
  let U : Ultrafilter ι := Ultrafilter.of l
  have hU : (U : Filter ι) ≤ l := Ultrafilter.of_le l
  obtain ⟨p, -, hp⟩ := (isCompact_iff_ultrafilter_le_nhds.1 (hcg.prod hcw))
    (U.map fun i => (g i, w i)) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact univ_mem' fun i => ⟨subset_closure ⟨i, rfl⟩, subset_closure ⟨i, rfl⟩⟩)
  rw [Ultrafilter.coe_map] at hp
  have hg : Tendsto g U (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hw : Tendsto w U (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  refine ⟨p.1, p.2, inferInstance, inferInstance, ?_, fun b => ?_, ?_⟩
  · refine Measure.ext_of_charFunDual (funext fun b => ?_)
    have h1 := (tendsto_charFunDual_of_tendsto hw b).mul (tendsto_charFunDual_of_tendsto hg b)
    have h2 : (fun i => charFunDual (w i : Measure B) b * charFunDual (g i : Measure B) b) =
        fun _ => charFunDual L b := funext fun i => by
      show charFunDual (W i) b * charFunDual (γ i) b = _
      rw [hconv i, charFunDual_conv]
    rw [h2] at h1
    rw [charFunDual_conv]
    exact tendsto_nhds_unique tendsto_const_nhds h1
  · refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_map_eq_charFunDual_smul]
    have h1 := tendsto_charFunDual_of_tendsto hg (t • b)
    have h2 : Tendsto (fun i => charFunDual (g i : Measure B) (t • b)) U
        (𝓝 (charFun (gaussianReal 0 (v₀ b)) t)) := by
      have : (fun i => charFunDual (g i : Measure B) (t • b)) =
          fun i => charFun (gaussianReal 0 (v i b)) t := funext fun i => by
        show charFunDual (γ i) (t • b) = _
        rw [← charFun_map_eq_charFunDual_smul, hγ]
      rw [this]
      exact ((continuous_charFun_gaussianReal t).tendsto _).comp ((hv b).mono_left hU)
    exact tendsto_nhds_unique h1 h2
  · have hCm : MeasurableSet C := hC.measurableSet
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hg hC
    have h2 : (fun i => ((g i : ProbabilityMeasure B) : Measure B) C) = fun _ => 1 :=
      funext fun i => (prob_compl_eq_zero_iff hCm).1 (hγC i)
    rw [h2, limsup_const] at h1
    exact (prob_compl_eq_zero_iff hCm).2 (le_antisymm prob_le_one h1)

/-- Former name of `exists_conv_gaussian_of_tendsto`. -/
alias exists_gaussian_conv_of_tendsto := exists_conv_gaussian_of_tendsto

end Limit

section Subspaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The norm of a continuous linear functional `f` on an inner product space `H` is the limit of
the norms of its restrictions to the finite-dimensional subspaces of `H`, directed by inclusion.
With `f = b* ∘ κ̇`, and since the restriction `f|_F` of `f` to `F` has `‖f|_F‖² = ∑ᵢ f(hᵢ)²`
for an orthonormal basis `hᵢ` of `F` (`OrthonormalBasis.norm_dual`), this is the convergence
`∑ᵢ (b*κ̇hᵢ)² → ‖b* ∘ κ̇‖²` used in
part (b) of the proof of Theorem 3.12.2 (p. 562). No completeness of `H` is needed. -/
theorem tendsto_norm_comp_subtypeL (f : StrongDual ℝ H) :
    Tendsto (fun F : {F : Submodule ℝ H // FiniteDimensional ℝ F} => ‖f.comp F.1.subtypeL‖)
      atTop (𝓝 ‖f‖) := by
  have hle : ∀ F : Submodule ℝ H, ‖f.comp F.subtypeL‖ ≤ ‖f‖ := fun F =>
    (f.comp F.subtypeL).opNorm_le_bound (norm_nonneg _) fun x => by
      simpa using f.le_opNorm (x : H)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun F =>
    (hle F.1).trans_lt ha⟩
  obtain ⟨x, hx1, hax⟩ := f.exists_lt_apply_of_lt_opNorm ha
  filter_upwards [eventually_ge_atTop (⟨ℝ ∙ x, inferInstance⟩ :
    {F : Submodule ℝ H // FiniteDimensional ℝ F})] with F hF
  have hxF : x ∈ F.1 := hF (Submodule.mem_span_singleton_self x)
  calc a < ‖f x‖ := hax
    _ = ‖(f.comp F.1.subtypeL) ⟨x, hxF⟩‖ := rfl
    _ ≤ ‖f.comp F.1.subtypeL‖ * ‖(⟨x, hxF⟩ : F.1)‖ := (f.comp F.1.subtypeL).le_opNorm _
    _ ≤ ‖f.comp F.1.subtypeL‖ := mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hx1.le

end Subspaces

section Theorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [CompleteSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **The finite stage of part (b)** (proof of Theorem 3.12.2, p. 562, first paragraph of (b)):
for every finite-dimensional subspace `F` of `H`, `L = law(W_F) ∗ law(G_F)` for laws with
`b(G_F) ~ N(0, ‖f_F‖²)`, `f_F` the restriction of `b* ∘ κ̇` to `F` (that is,
`E(b*G_F)² = ∑ᵢ (b*κ̇hᵢ)²` for an orthonormal basis `hᵢ` of `F`) and `G_F` concentrated on
the closure of `κ̇(H)`. Hypotheses as in
`convolutionConclusion_of_measurable` (separable Banach `B`, measurable `rₙ(Tₙ − κₙ(0))`), but
`H` arbitrary. -/
theorem exists_conv_gaussian_of_finiteDimensional {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {Δ : ∀ n, H → 𝒳 n → ℝ}
    (hLR : ∀ n h, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
    (hLR0 : ∀ h, Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0}) atTop
      (𝓝 0))
    (hΔ : ∀ (k : ℕ) (hs : Fin k → H), ∃ ν : Measure (Fin k → ℝ), IsProbabilityMeasure ν ∧
      WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
      ∀ a : Fin k → ℝ, ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2))
    (hΔm : ∀ n h, Measurable (Δ n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0))
    (F : Submodule ℝ H) [FiniteDimensional ℝ F] :
    ∃ γ W : Measure B, IsProbabilityMeasure γ ∧ IsProbabilityMeasure W ∧ L = W ∗ γ ∧
      (∀ b : StrongDual ℝ B,
        γ.map b = gaussianReal 0 (‖(b.comp κdot).comp F.subtypeL‖₊ ^ 2)) ∧
      γ (closure (range κdot))ᶜ = 0 := by
  have : IsProbabilityMeasure L := hRE.1
  set e := stdOrthonormalBasis ℝ F
  set hs : Fin (Module.finrank ℝ F) → H := fun j => (e j : H) with hhsdef
  have hhs : Orthonormal ℝ hs := e.orthonormal.comp_linearIsometry F.subtypeₗᵢ
  obtain ⟨ν, hν, hνconv, -⟩ := hΔ _ hs
  obtain ⟨U, hU, M, hM, hMconv⟩ := exists_weakConv_prodMk_ultrafilter hZ
    (fun n => measurable_pi_iff.2 fun j => hΔm n (hs j)) (hRE.2.2 0) hνconv
  obtain ⟨hL, hγ⟩ := eq_conv_of_weakConv hLR hLR0 hΔ hRP hRE hhs hU hMconv
  have hm : Measurable fun p : B × (Fin (Module.finrank ℝ F) → ℝ) => ∑ j, p.2 j • κdot (hs j) :=
    ((continuous_sum_smul _).comp continuous_snd).measurable
  refine ⟨_, _, inferInstance, inferInstance, hL, fun b => ?_, ?_⟩
  · rw [hγ b]
    congr 1
    ext
    simp only [NNReal.coe_pow, coe_nnNorm]
    rw [e.norm_dual]
    rfl
  · rw [Measure.map_apply hm isClosed_closure.measurableSet.compl]
    refine measure_mono_null (fun p hp => ?_) measure_empty
    have hr : (∑ j, p.2 j • κdot (hs j)) ∈ range κdot :=
      ⟨∑ j, p.2 j • hs j, by simp [map_sum, map_smul]⟩
    exact hp (subset_closure hr)

/-- **Theorem 3.12.2 (convolution theorem) for arbitrary tangent spaces `H` and measurable maps**
(p. 561; proof, parts (a) and (b), pp. 561–562). Let `H` be any real inner product space, `B` a
separable Banach space, the experiments asymptotically normal (in the components of
`AsymptoticallyNormal`, with measurable processes `Δₙ,ₕ`, no loss by
`exists_measurable_of_asymptoticallyNormal`) and the parameters and estimators regular. If the
maps `rₙ(Tₙ − κₙ(0))` are measurable, the limit law `L` satisfies `ConvolutionConclusion`.

The proof follows part (b) of the book: the finite stages
(`exists_conv_gaussian_of_finiteDimensional`) over the finite-dimensional subspaces of `H`,
directed by inclusion, are uniformly tight and have a limit point along an ultrafilter
(`exists_conv_gaussian_of_tendsto`); the Gaussian limit has `b(G) ~ N(0, ‖κ̇*b‖²)` by
`tendsto_norm_comp_subtypeL`. Compared with the book, `B` is separable and the maps measurable
(so that Prohorov's theorem is Mathlib's); `H` need not be separable or complete. -/
theorem convolutionConclusion_of_measurable_general {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {Δ : ∀ n, H → 𝒳 n → ℝ}
    (hLR : ∀ n h, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
    (hLR0 : ∀ h, Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0}) atTop
      (𝓝 0))
    (hΔ : ∀ (k : ℕ) (hs : Fin k → H), ∃ ν : Measure (Fin k → ℝ), IsProbabilityMeasure ν ∧
      WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
      ∀ a : Fin k → ℝ, ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2))
    (hΔm : ∀ n h, Measurable (Δ n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0)) :
    ConvolutionConclusion κdot L := by
  have : IsProbabilityMeasure L := hRE.1
  let D := {F : Submodule ℝ H // FiniteDimensional ℝ F}
  have : Nonempty D := ⟨⟨⊥, inferInstance⟩⟩
  have : IsDirected D (· ≤ ·) := ⟨fun a b => by
    have := a.2
    have := b.2
    exact ⟨⟨a.1 ⊔ b.1, inferInstance⟩, show a.1 ≤ a.1 ⊔ b.1 from le_sup_left,
      show b.1 ≤ a.1 ⊔ b.1 from le_sup_right⟩⟩
  have hstage : ∀ F : D, ∃ γ W : Measure B, IsProbabilityMeasure γ ∧ IsProbabilityMeasure W ∧
      L = W ∗ γ ∧ (∀ b : StrongDual ℝ B,
        γ.map b = gaussianReal 0 (‖(b.comp κdot).comp F.1.subtypeL‖₊ ^ 2)) ∧
      γ (closure (range κdot))ᶜ = 0 := fun F => by
    have := F.2
    exact exists_conv_gaussian_of_finiteDimensional hLR hLR0 hΔ hΔm hRP hRE hZ F.1
  choose γ W hγp hWp hconv hγ hγC using hstage
  have hv : ∀ b : StrongDual ℝ B, Tendsto (fun F : D => ‖(b.comp κdot).comp F.1.subtypeL‖₊ ^ 2)
      atTop (𝓝 (‖b.comp κdot‖₊ ^ 2)) := fun b => by
    rw [← NNReal.tendsto_coe]
    simpa using (tendsto_norm_comp_subtypeL (b.comp κdot)).pow 2
  obtain ⟨γ₀, W₀, hγ₀, hW₀, hL, hG, hC⟩ :=
    exists_conv_gaussian_of_tendsto (l := atTop) hconv hγ hv isClosed_closure hγC
  refine ⟨B × B, inferInstance, γ₀.prod W₀, Prod.fst, Prod.snd, inferInstance,
    ⟨measurable_fst, ?_, fun b => ?_⟩, measurable_snd, ?_, ?_,
    (measurable_fst.add measurable_snd).aemeasurable, ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact isTightMeasureSet_singleton
  · rw [show (fun ω : B × B => b ω.1) = b ∘ Prod.fst from rfl,
      ← Measure.map_map b.continuous.measurable measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, hG b]
  · rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact isTightMeasureSet_singleton
  · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ,
      measure_univ, one_smul, one_smul]
    exact Measure.map_id
  · rw [hL, Measure.conv_comm]
    rfl
  · have hS : MeasurableSet (closure (range κdot)) := isClosed_closure.measurableSet
    have h1 : ∀ᵐ x ∂γ₀, x ∈ closure (range κdot) := ae_iff.2 hC
    have h2 : (γ₀.prod W₀).map Prod.fst = γ₀ := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [← h2] at h1
    exact (ae_map_iff measurable_fst.aemeasurable hS).1 h1

/-- **Theorem 3.12.2 for arbitrary `H` and measurable estimators**, with
`AsymptoticallyNormal P` as hypothesis: `convolutionConclusion_of_measurable_general` applied to
the measurable processes of `exists_measurable_of_asymptoticallyNormal`. Beyond the book's
hypotheses, `B` is a separable Banach space and `rₙ(Tₙ − κₙ(0))` is measurable. -/
theorem convolutionConclusion_of_asymptoticallyNormal_general {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0)) :
    ConvolutionConclusion κdot L := by
  obtain ⟨Δ, hΔm, hLR, hLR0, hΔ⟩ := exists_measurable_of_asymptoticallyNormal hAN
  exact convolutionConclusion_of_measurable_general hLR hLR0 hΔ hΔm hRP hRE hZ

/-- **The display on p. 563 for arbitrary `H` and measurable maps**: for a regular estimator
sequence and a subconvex `ℓ`, `liminf E_{0*} ℓ(rₙ(Tₙ − κₙ(0))) ≥ E ℓ(G)`, with the convolution
theorem proved (`convolutionConclusion_of_asymptoticallyNormal_general`) and the portmanteau
theorem proved (`WeakConv.lintegral_le_liminf_of_lsc`); Anderson's lemma (Lemma 3.12.4) is a
hypothesis here and is discharged in `liminf_risk_ge_of_measurable_general'`
(`EmpiricalProcess.Statistics.AndersonRisk`). This extends `liminf_risk_ge_of_measurable` from
finite-dimensional to arbitrary `H` and supersedes it. -/
theorem liminf_risk_ge_of_measurable_general (hand : AndersonLemmaStatement B)
    {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)]
    (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0))
    {ℓ : B → ℝ} (hℓ : Subconvex ℓ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ : Measure Ω') (G : Ω' → B),
      IsProbabilityMeasure μ ∧ IsKappaGaussian κdot G μ ∧
      ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ liminf (fun n =>
        ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n 0))) ∂P n 0) atTop := by
  obtain ⟨Ω', mΩ, μ, G, W, hμ, hG, hW, hWt, hind, hGW, hlaw, -⟩ :=
    convolutionConclusion_of_asymptoticallyNormal_general hAN hRP hRE hZ
  refine ⟨Ω', mΩ, μ, G, hμ, hG, ?_⟩
  have hf : LowerSemicontinuous fun y => ENNReal.ofReal (ℓ y) :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous hℓ.lowerSemicontinuous
      fun _ _ h => ENNReal.ofReal_le_ofReal h
  have : IsProbabilityMeasure L := hRE.1
  calc ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (ℓ (G ω + W ω)) ∂μ :=
        hand Ω' μ G W ℓ hℓ hG.1 hG.2.1 (fun b => ⟨_, hG.2.2 b⟩) hW hWt hind
    _ = ∫⁻ y, ENNReal.ofReal (ℓ y) ∂L := by
        rw [← hlaw, lintegral_map' hf.measurable.aemeasurable hGW]
    _ ≤ _ := (hRE.2.2 0).lintegral_le_liminf_of_lsc hf

end Theorem

end EmpiricalProcess
