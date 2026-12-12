/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ProductSpaces
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Weak.Metrization

/-!
# Stable convergence

van der Vaart and Wellner (2023), §1.15, pp. 114–119 (PDF pp. 131–136). Arbitrary maps
`Xα : Ω → D` on one probability space `(Ω, 𝒜, P)` converge `𝒜₀`-stably to a measure `L` on
`D × Ω` (with the σ-field `ℬ ⊗ 𝒜₀`) if `E* f(Xα) Z → ∫ f(x) Z(ω) dL(x, ω)` for every bounded
continuous `f` and every bounded `𝒜₀`-measurable `Z` (display (1.15.1), p. 114).

## Main declarations

* `StableConv μ m₀ X l L`: stable convergence relative to the sub-σ-field `m₀` (p. 114).
* `StableConv.weakConv`: stable convergence implies weak convergence to the `D`-marginal of `L`
  (p. 114). `StableConv.map_snd`: the `Ω`-marginal of `L` on `𝒜₀` is `P` (p. 115).
* `stableConv_of_tendstoOuterProb`: **Lemma 1.15.2** (p. 114).
* `StableConv.tendstoOuterProb`: **Problem 1.15.1** (p. 119) for the limit of Lemma 1.15.2;
  with it, `tendstoOuterProb_iff_stableConv`.
* `stableConv_iff_condExp`: **Lemma 1.15.3** (p. 115) for Borel measurable maps, with the limit
  written as `∫ f(x) Z(ω) dL` (the disintegration `L^{𝒜₀}` is not formalized).
* `StableConv.weakConv_prodMk`: **Theorem 1.15.5, (i) ⇒ (ii)** (p. 117), in a more general
  form: no tightness of `L` and no Polish assumption on `D`; `E` is any separable pseudometric
  space. The limit is the law of `(x, Y(ω))` under `L`, as in the theorem's final statement.
  This is (ii) without the tightness of the limit; under the book's hypotheses (tight `L`,
  Polish `E`) the limit is tight since both marginals are.
* `asymptoticallyTight_and_tendsto_of_weakConv_indicator`: **Theorem 1.15.5, (ii) ⇒ (iii)**
  (p. 117), assuming (ii) only for the indicators `Y = 1_A`.
* `stableConv_bot_iff`: for the trivial σ-field, stable convergence is weak convergence
  (p. 114).
* `StableConv.weakConv_prodMk_of_tendstoOuterProb`: **Lemma 1.15.6** (stable Slutsky, p. 118).
* `StableConv.weakConv_prodMk_of_mixing`: **Example 1.15.7** (p. 118).

## Conventions and deviations

* The limit `L` is a measure on `D × Ω` for the product of the σ-field of `D` and `m₀`, as on
  p. 114 ("`L` need be defined only on `ℬ × 𝒜₀`"). In Lean this is
  `Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω)`; the ambient σ-field `𝒜` of `Ω` is the
  instance `mΩ`, and `m₀ ≤ mΩ` is a hypothesis where needed. `L` is not required to be a
  probability measure in the definition; this follows (`StableConv.isProbabilityMeasure`).
* The test variables `Z` range over bounded `m₀`-measurable real maps; `D` carries any
  σ-field for the definition, and the theorems assume what they need.
* Theorem 1.15.5 (i) ⇒ (ii) is proved directly (the library's own argument) instead of through
  Corollary 1.4.5, which the library has (`EmpiricalProcess.Weak.ProductConvergence`) only for
  tight limits and all bounded continuous test functions: `Y` is approximated by a finitely-valued
  `𝒜₀`-measurable map built from a dense sequence, and part (vii) of the portmanteau theorem is
  checked for Lipschitz test functions. This is why neither a tight limit nor a Polish `E` is
  needed. The product σ-field on `D × E` contains the open sets because `E` is separable.
* Lemma 1.15.6 is stated for real-valued variables in the book; here `Xα` takes values in a
  pseudometric space `D` and `Yα` in a separable pseudometric space `E`.

## Not formalized

Theorem 1.15.4 (stable convergence as convergence of regular conditional distributions) is in
`EmpiricalProcess.Weak.StableMore`. Not formalized: the disintegration
`dL = L^{𝒜₀}(dx | ω) dP(ω)` preceding Lemma 1.15.3, beyond its existence for a standard Borel
`D` (also in `Weak.StableMore`); the interpretation of stable convergence as weak convergence
under every `Q ≪ P` (p. 118); Problems 1.15.2–1.15.3. Theorem 1.15.5 (iii) ⇒ (i) is
`exists_stableConv_of_asymptoticallyTight` (`Weak.StableKernelCompactness`) for Borel measurable
maps, with Problem 1.15.4 proved there, and `exists_stableConv_of_asymptoticallyMeasurable`
(`Weak.StableArbitraryMaps`) for arbitrary maps, where asymptotic measurability must be added
(`not_stableConv_of_asymptoticallyTight`); Example 1.15.8 is `stableConv_cltSum`
(`Weak.StableCLT`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

section Defs

variable {ι Ω D : Type*} [TopologicalSpace D] [MeasurableSpace D]

/-- **Stable convergence** (p. 114): `Xα` converges `m₀`-stably to the measure `L` on
`(D × Ω, ℬ ⊗ m₀)` if `E* f(Xα) Z → ∫ f(x) Z(ω) dL(x, ω)` for every `f ∈ C_b(D)` and every
bounded `m₀`-measurable `Z : Ω → ℝ` (display (1.15.1)). With `m₀` the full σ-field this is the
book's stable convergence; the limit is *mixing* when `L` is a product measure. Outer
expectations are with respect to `μ`, which carries the ambient σ-field `mΩ`. -/
def StableConv {mΩ : MeasurableSpace Ω} (μ : Measure[mΩ] Ω) (m₀ : MeasurableSpace Ω)
    (X : ι → Ω → D) (l : Filter ι) (L : Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω)) :
    Prop :=
  ∀ (f : D →ᵇ ℝ) (Z : Ω → ℝ), Measurable[m₀] Z → IsBoundedMap Z →
    Tendsto (fun i => @outerExp Ω mΩ μ fun ω => f (X i ω) * Z ω) l
      (𝓝 (∫ p, f p.1 * Z p.2 ∂L))

end Defs

section Basic

variable {ι Ω D : Type*} [TopologicalSpace D] [MeasurableSpace D]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ι → Ω → D} {l : Filter ι} {L : Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω)}

/-- The stable limit of a net (with `l ≠ ⊥`) of maps on a probability space is a probability
measure (take `f = 1`, `Z = 1` in (1.15.1)). -/
theorem StableConv.isProbabilityMeasure [l.NeBot] (h : StableConv μ m₀ X l L) :
    IsProbabilityMeasure L := by
  have h1 := h 1 (fun _ => 1) (@measurable_const _ _ _ m₀ _) ⟨1, fun _ => by simp⟩
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one, outerExp_const] at h1
  have e := tendsto_nhds_unique tendsto_const_nhds h1
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at e
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 e.symm⟩

/-- The `Ω`-marginal of a stable limit (p. 115): `∫ Z(ω) dL(x, ω) = E Z` for bounded
`m₀`-measurable `Z` (take `f = 1` in (1.15.1)). -/
theorem StableConv.integral_snd [l.NeBot] (h : StableConv μ m₀ X l L) (hm : m₀ ≤ mΩ)
    {Z : Ω → ℝ} (hZ : Measurable[m₀] Z) (hZb : IsBoundedMap Z) :
    ∫ p, Z p.2 ∂L = ∫ ω, Z ω ∂μ := by
  have h1 := h 1 Z hZ hZb
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, one_mul] at h1
  rw [outerExp_eq_integral hZb (hZ.mono hm le_rfl)] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- **The `Ω`-marginal of a stable limit is `P`** (p. 115, "the marginal of `L` on `Ω` ... is
the original measure `P`"), on the σ-field `m₀`: `L ∘ snd⁻¹ = P|_{m₀}`. -/
theorem StableConv.map_snd [l.NeBot] (h : StableConv μ m₀ X l L) (hm : m₀ ≤ mΩ) :
    @Measure.map _ _ (@Prod.instMeasurableSpace D Ω _ m₀) m₀ Prod.snd L = μ.trim hm := by
  have := h.isProbabilityMeasure
  refine @Measure.ext _ m₀ _ _ fun A hA => ?_
  rw [trim_measurableSet_eq hm hA]
  have hZ : Measurable[m₀] (A.indicator (1 : Ω → ℝ)) := by
    let _ : MeasurableSpace Ω := m₀
    exact measurable_one.indicator hA
  have e := h.integral_snd hm (Z := A.indicator 1) hZ
    ⟨1, fun ω => by by_cases hω : ω ∈ A <;> simp [hω]⟩
  rw [integral_indicator_one (hm _ hA), measureReal_def] at e
  have e' : (fun p : D × Ω => A.indicator (1 : Ω → ℝ) p.2) =
      (Prod.snd ⁻¹' A).indicator 1 := by
    funext p; by_cases hp : p.2 ∈ A <;> simp [hp]
  let _ : MeasurableSpace Ω := m₀
  rw [Measure.map_apply measurable_snd hA]
  rw [e', integral_indicator_one (measurable_snd hA), measureReal_def] at e
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e

omit [IsProbabilityMeasure μ] in
/-- **Stable convergence implies weak convergence** (p. 114): taking `Z = 1`, `Xα ⇝ L₁`, the
`D`-marginal of `L`. -/
theorem StableConv.weakConv [OpensMeasurableSpace D] (h : StableConv μ m₀ X l L) :
    WeakConv (fun _ : ι => μ) X l
      (@Measure.map _ _ (@Prod.instMeasurableSpace D Ω _ m₀) _ Prod.fst L) := by
  intro f
  let _ : MeasurableSpace Ω := m₀
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  have := h f (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
  simpa using this

/-- **Stable convergence relative to the trivial σ-field is weak convergence** (p. 114, "For the
trivial σ-field `𝒜₀ = {∅, Ω}` they are equivalent"): `Xα` converges `⊥`-stably to `L` if and
only if `Xα ⇝ L₁`, the `D`-marginal of `L`. The bounded `⊥`-measurable `Z` are the constants,
and `E*(c f(Xα))` is `c E* f(Xα)` for `c ≥ 0` and `c E_* f(Xα)` for `c < 0`. -/
theorem stableConv_bot_iff [OpensMeasurableSpace D]
    {L' : Measure[@Prod.instMeasurableSpace D Ω _ ⊥] (D × Ω)} :
    StableConv μ ⊥ X l L' ↔ WeakConv (fun _ : ι => μ) X l
      (@Measure.map _ _ (@Prod.instMeasurableSpace D Ω _ ⊥) _ Prod.fst L') := by
  refine ⟨StableConv.weakConv, fun hW f Z hZ hZb => ?_⟩
  have hΩ : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := measure_univ (μ := μ)
    simp [Set.univ_eq_empty_iff.2 hne] at this
  obtain ⟨ω₀⟩ := hΩ
  have hZc : Z = fun _ => Z ω₀ := by
    funext ω
    rcases MeasurableSpace.measurableSet_bot_iff.1 (hZ (measurableSet_singleton (Z ω₀))) with
      h0 | h0
    · exact absurd (show ω₀ ∈ Z ⁻¹' {Z ω₀} from rfl) (h0 ▸ notMem_empty ω₀)
    · exact (show ω ∈ Z ⁻¹' {Z ω₀} from h0 ▸ mem_univ ω)
  set c := Z ω₀
  rw [hZc]
  have hint : ∫ p, f p.1 * c ∂L' =
      c * ∫ x, f x ∂(@Measure.map _ _ (@Prod.instMeasurableSpace D Ω _ ⊥) _ Prod.fst L') := by
    let _ : MeasurableSpace Ω := ⊥
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
      integral_mul_const]
    ring
  rw [hint]
  have hb := fun i => isBoundedMap_comp f (X i)
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have e : ∀ i, outerExp μ (fun ω => f (X i ω) * c) =
        c * innerExp μ fun ω => f (X i ω) := fun i => by
      have := outerExp_const_mul (μ := μ) (hb i).neg (neg_pos.2 hc)
      simp only [neg_mul_neg] at this
      rw [show (fun ω => f (X i ω) * c) = fun ω => c * f (X i ω) by funext ω; ring, this,
        innerExp]
      ring
    simp only [e]
    exact (hW.tendsto_innerExp f).const_mul c
  · simp only [hc, mul_zero, zero_mul, outerExp_const]
    exact tendsto_const_nhds
  · have e : ∀ i, outerExp μ (fun ω => f (X i ω) * c) =
        c * outerExp μ fun ω => f (X i ω) := fun i => by
      rw [show (fun ω => f (X i ω) * c) = fun ω => c * f (X i ω) by funext ω; ring,
        outerExp_const_mul (hb i) hc]
    simp only [e]
    exact (hW f).const_mul c

end Basic

section Metric

variable {ι Ω D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ι → Ω → D} {l : Filter ι}

/-- **Lemma 1.15.2** (p. 114): if `Xα → X₀` in outer probability for a Borel measurable `X₀`,
then `Xα` converges `m₀`-stably, for every sub-σ-field `m₀`, to the law of `(X₀(ω), ω)`,
`L(B × A) = E 1_B(X₀) 1_A`. The book states the case `m₀ = 𝒜`; restricting to `m₀` is
immediate. The proof is the library's own: Lemma 1.10.2 (ii) applied to the pairs
`(Xα, Z) → (X₀, Z)` in `D × ℝ`, tested with `(x, z) ↦ f(x) · clamp(z)`. -/
theorem stableConv_of_tendstoOuterProb (hm : m₀ ≤ mΩ) {X₀ : Ω → D} (hX₀ : Measurable X₀)
    (h : TendstoOuterProb μ X l X₀) :
    StableConv μ m₀ X l
      (@Measure.map Ω (D × Ω) mΩ (@Prod.instMeasurableSpace D Ω _ m₀)
        (fun ω => (X₀ ω, ω)) μ) := by
  intro f Z hZ hZb
  obtain ⟨C, hC⟩ := hZb
  have hZm : Measurable Z := hZ.mono hm le_rfl
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun z => max (-C') (min C' z), by fun_prop⟩ (2 * C') (fun x y => by
      have h1 := le_max_left (-C') (min C' x)
      have h2 := le_max_left (-C') (min C' y)
      have h3 : max (-C') (min C' x) ≤ C' := max_le (by linarith) (min_le_left _ _)
      have h4 : max (-C') (min C' y) ≤ C' := max_le (by linarith) (min_le_left _ _)
      simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
      constructor <;> linarith)
  have hg : ∀ ω, g (Z ω) = Z ω := fun ω => by
    have := abs_le.1 ((hC ω).trans (le_max_left C 0))
    change max (-C') (min C' (Z ω)) = Z ω
    rw [min_eq_right this.2, max_eq_right this.1]
  let F : D × ℝ →ᵇ ℝ := f.compContinuous ⟨Prod.fst, continuous_fst⟩ *
    g.compContinuous ⟨Prod.snd, continuous_snd⟩
  have hF : ∀ x z, F (x, z) = f x * g z := fun _ _ => rfl
  have hV₀ : Measurable fun ω => (X₀ ω, Z ω) := hX₀.prodMk hZm
  have hW : WeakConv (fun _ : ι => μ) (fun i ω => (X i ω, Z ω)) l
      (μ.map fun ω => (X₀ ω, Z ω)) := by
    refine weakConv_of_distTendstoOuterProb (Z := fun _ ω => (X₀ ω, Z ω)) (fun _ => hV₀)
      (fun _ => rfl) fun ε hε => (h ε hε).congr fun i => ?_
    congr 1
    ext ω
    simp [Prod.dist_eq, dist_comm]
  have key := hW F
  rw [integral_map hV₀.aemeasurable F.continuous.aestronglyMeasurable] at key
  simp only [hF, hg] at key
  convert key using 2
  let _ : MeasurableSpace Ω := m₀
  have hφ : @Measurable Ω (D × Ω) mΩ _ fun ω => (X₀ ω, ω) :=
    hX₀.prodMk (measurable_id'' hm)
  rw [integral_map (f := fun p : D × Ω => f p.1 * Z p.2) hφ.aemeasurable
    ((f.continuous.measurable.comp measurable_fst).mul
      (hZ.comp measurable_snd)).aestronglyMeasurable]

/-- Non-vacuity of `StableConv`: a constant net `X₀` converges `m₀`-stably to the law of
`(X₀(ω), ω)` (the case `Xα = X₀` of Lemma 1.15.2). -/
theorem stableConv_const (hm : m₀ ≤ mΩ) {X₀ : Ω → D} (hX₀ : Measurable X₀) :
    StableConv μ m₀ (fun _ : ι => X₀) l
      (@Measure.map Ω (D × Ω) mΩ (@Prod.instMeasurableSpace D Ω _ m₀)
        (fun ω => (X₀ ω, ω)) μ) :=
  stableConv_of_tendstoOuterProb hm hX₀ fun ε hε => by
    simp only [dist_self, not_lt.2 hε.le, ofPred_false, measure_empty]
    exact tendsto_const_nhds

/-- **Theorem 1.15.5, (ii) ⇒ (iii)** (p. 117), with (ii) needed only for the indicators: if for
every `A ∈ m₀` the pair `(Xα, 1_A)` converges weakly in `D × ℝ` to a tight probability measure,
then `Xα` is asymptotically tight and `E* f(Xα) 1_A` converges for every `f ∈ C_b(D)` and every
`A ∈ m₀`. The book's (ii) asks this for every `𝒜₀`-measurable `Y` into a Polish space. The proof
is the book's: test `(Xα, 1_A)` with `(x, z) ↦ f(x) z` (truncated to `z ∈ [0, 1]`), and obtain
asymptotic tightness from `Xα ⇝ L ∘ fst⁻¹` with a tight limit
(`WeakConv.asymptoticallyTight_of_isTight`). -/
theorem asymptoticallyTight_and_tendsto_of_weakConv_indicator
    (h : ∀ A : Set Ω, MeasurableSet[m₀] A → ∃ M : Measure (D × ℝ), IsProbabilityMeasure M ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (D × ℝ), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ M K) ∧
      WeakConv (fun _ : ι => μ) (fun i ω => (X i ω, A.indicator (1 : Ω → ℝ) ω)) l M) :
    AsymptoticallyTight (fun _ : ι => μ) X l ∧
      ∀ (f : D →ᵇ ℝ) (A : Set Ω), MeasurableSet[m₀] A → ∃ c : ℝ,
        Tendsto (fun i => outerExp μ fun ω => f (X i ω) * A.indicator 1 ω) l (𝓝 c) := by
  constructor
  · obtain ⟨M, hMp, hMt, hW⟩ := h univ (@MeasurableSet.univ _ m₀)
    have hW1 : WeakConv (fun _ : ι => μ) X l (M.map Prod.fst) := fun g => by
      rw [integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable]
      exact hW (g.compContinuous ⟨Prod.fst, continuous_fst⟩)
    have : IsProbabilityMeasure (M.map Prod.fst) :=
      ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩
    refine hW1.asymptoticallyTight_of_isTight fun ε hε => ?_
    obtain ⟨K, hK, hMK⟩ := hMt ε hε
    exact ⟨Prod.fst '' K, hK.image continuous_fst, hMK.trans ((measure_mono
      (subset_preimage_image Prod.fst K)).trans (Measure.le_map_apply
        measurable_fst.aemeasurable _))⟩
  · intro f A hA
    obtain ⟨M, -, -, hW⟩ := h A hA
    let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun z => max 0 (min 1 z), by fun_prop⟩ 1 (fun x y => by
        have h1 := le_max_left 0 (min 1 x)
        have h2 := le_max_left 0 (min 1 y)
        have h3 : max 0 (min 1 x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        have h4 : max 0 (min 1 y) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
        constructor <;> linarith)
    have hg : ∀ ω, g (A.indicator 1 ω) = A.indicator 1 ω := fun ω => by
      change max 0 (min 1 (A.indicator (1 : Ω → ℝ) ω)) = A.indicator 1 ω
      by_cases hω : ω ∈ A <;> simp [hω]
    let F : D × ℝ →ᵇ ℝ := f.compContinuous ⟨Prod.fst, continuous_fst⟩ *
      g.compContinuous ⟨Prod.snd, continuous_snd⟩
    refine ⟨∫ p, F p ∂M, (hW F).congr fun i => ?_⟩
    change outerExp μ (fun ω => f (X i ω) * g (A.indicator 1 ω)) = _
    simp only [hg]

end Metric

section Joint

variable {ι Ω D E : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
  [OpensMeasurableSpace E]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ι → Ω → D} {l : Filter ι} {L : Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω)}

/-- **Theorem 1.15.5, (i) ⇒ (ii)** (p. 117), general form: if `Xα` converges `m₀`-stably to `L`
and `Y : Ω → E` is `m₀`-measurable with values in a separable pseudometric space, then
`(Xα, Y) ⇝ L ∘ ψ⁻¹` for `ψ(x, ω) = (x, Y(ω))`, the law of `(x, Y(ω))` when `(x, ω) ~ L` (the
theorem's final statement). This is (ii) without the tightness of the limit; under the
book's hypotheses (tight `L`, Polish `E`) the limit is tight since both marginals are. The
book argues through Corollary 1.4.5; the proof here does not (see the module docstring). -/
theorem StableConv.weakConv_prodMk (h : StableConv μ m₀ X l L) (hm : m₀ ≤ mΩ) {Y : Ω → E}
    (hY : Measurable[m₀] Y) :
    WeakConv (fun _ : ι => μ) (fun i ω => (X i ω, Y ω)) l
      (@Measure.map (D × Ω) (D × E) (@Prod.instMeasurableSpace D Ω _ m₀) _
        (fun p => (p.1, Y p.2)) L) := by
  classical
  rcases l.eq_or_neBot with rfl | hl
  · intro f; exact tendsto_bot
  have hLp := h.isProbabilityMeasure
  have hψ : @Measurable (D × Ω) (D × E) (@Prod.instMeasurableSpace D Ω _ m₀) _
      (fun p => (p.1, Y p.2)) := by
    let _ : MeasurableSpace Ω := m₀
    exact measurable_fst.prodMk (hY.comp measurable_snd)
  have hMp : IsProbabilityMeasure (@Measure.map (D × Ω) (D × E)
      (@Prod.instMeasurableSpace D Ω _ m₀) _ (fun p => (p.1, Y p.2)) L) := by
    let _ : MeasurableSpace Ω := m₀
    exact ⟨by rw [Measure.map_apply hψ MeasurableSet.univ]; simp⟩
  have hΩ : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := measure_univ (μ := μ)
    simp [Set.univ_eq_empty_iff.2 hne] at this
  have hE : Nonempty E := ⟨Y hΩ.some⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  refine weakConv_of_lipschitz fun f hlip hf0 c hc => ?_
  obtain ⟨K, hK⟩ := hlip
  have hc' : c < ∫ p, f (p.1, Y p.2) ∂L := by
    let _ : MeasurableSpace Ω := m₀
    rwa [integral_map hψ.aemeasurable f.continuous.aestronglyMeasurable] at hc
  set gap := ∫ p, f (p.1, Y p.2) ∂L - c with hgap
  have hgap0 : 0 < gap := by rw [hgap]; linarith
  set ε : ℝ := gap / (4 * ((K : ℝ) + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hKε : 2 * ((K : ℝ) * ε) ≤ gap / 2 := by
    rw [hε]
    have hK0 : (0 : ℝ) ≤ K := K.2
    rw [show 2 * ((K : ℝ) * (gap / (4 * ((K : ℝ) + 1)))) = gap / 2 * ((K : ℝ) / ((K : ℝ) + 1))
      by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  set η : ℝ := gap / (4 * (‖f‖ + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hMη : ‖f‖ * η ≤ gap / 4 := by
    rw [hη, show ‖f‖ * (gap / (4 * (‖f‖ + 1))) = gap / 4 * (‖f‖ / (‖f‖ + 1)) by
      field_simp]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).2 (by linarith))
  -- the cells
  let B : ℕ → Set E := fun k => Metric.ball (u k) ε
  let T : ℕ → Set E := fun k => B k ∩ ⋂ j ∈ Finset.range k, (B j)ᶜ
  have hTm : ∀ k, MeasurableSet (T k) := fun k =>
    Metric.isOpen_ball.measurableSet.inter
      (Finset.measurableSet_biInter _ fun j _ => Metric.isOpen_ball.measurableSet.compl)
  have hTB : ∀ k y, y ∈ T k → dist y (u k) < ε := fun k y hy => hy.1
  have hTdisj : ∀ j k y, y ∈ T j → y ∈ T k → j = k := by
    intro j k y hj hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hjk | hjk
    · exact (mem_iInter₂.1 hk.2 j (Finset.mem_range.2 hjk)) hj.1
    · exact (mem_iInter₂.1 hj.2 k (Finset.mem_range.2 hjk)) hk.1
  have hTcover : ∀ (J : ℕ) (y : E), (∃ k < J, y ∈ B k) → ∃ k < J, y ∈ T k := by
    classical
    intro J y hy
    have hex : ∃ k, y ∈ B k := ⟨hy.choose, hy.choose_spec.2⟩
    refine ⟨Nat.find hex, (Nat.find_min' hex hy.choose_spec.2).trans_lt hy.choose_spec.1,
      Nat.find_spec hex, mem_iInter₂.2 fun j hj => Nat.find_min hex (Finset.mem_range.1 hj)⟩
  -- the truncation level
  let S : ℕ → Set Ω := fun J => Y ⁻¹' ⋃ k ∈ Finset.range J, B k
  have hSm : ∀ J, MeasurableSet[m₀] (S J) := fun J => by
    let _ : MeasurableSpace Ω := m₀
    exact hY (Finset.measurableSet_biUnion _ fun k _ => Metric.isOpen_ball.measurableSet)
  have hSmc : ∀ J, MeasurableSet[m₀] (S J)ᶜ := fun J => by
    let _ : MeasurableSpace Ω := m₀
    exact (hSm J).compl
  have hSanti : Antitone fun J => (S J)ᶜ := by
    intro J J' hJJ'
    refine compl_subset_compl.2 (preimage_mono (biUnion_subset_biUnion_left ?_))
    intro k hk
    exact Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le hJJ')
  have hSinter : (⋂ J, (S J)ᶜ) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun ω hω => ?_
    obtain ⟨k, hk⟩ := hu.exists_dist_lt (Y ω) hε0
    exact (mem_iInter.1 hω (k + 1)) (mem_preimage.2 (mem_iUnion₂.2
      ⟨k, Finset.mem_range.2 k.lt_succ_self, by
        change dist (Y ω) (u k) < ε; exact hk⟩))
  have htend := tendsto_measure_iInter_atTop (μ := μ)
    (fun J => (hm _ (hSmc J)).nullMeasurableSet) hSanti ⟨0, measure_ne_top _ _⟩
  rw [hSinter, measure_empty] at htend
  obtain ⟨J, hJ⟩ := ((ENNReal.tendsto_nhds_zero.1 htend) (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.2 hη0)).exists
  have hJ' : μ.real (S J)ᶜ ≤ η := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hη0.le hJ
  -- the test functions
  let g : ℕ → D →ᵇ ℝ := fun k => f.compContinuous ⟨fun x => (x, u k), by fun_prop⟩
  have hg : ∀ k x, g k x = f (x, u k) := fun _ _ => rfl
  let Z : ℕ → Ω → ℝ := fun k => (Y ⁻¹' T k).indicator 1
  have hZm : ∀ k, Measurable[m₀] (Z k) := fun k => by
    let _ : MeasurableSpace Ω := m₀
    exact measurable_one.indicator (hY (hTm k))
  have hZb : ∀ k ω, |Z k ω| ≤ 1 := fun k ω => by
    by_cases hω : Y ω ∈ T k <;> simp [Z, hω]
  have hZ0 : ∀ k ω, 0 ≤ Z k ω := fun k ω => by
    by_cases hω : Y ω ∈ T k <;> simp [Z, hω]
  have hbd : ∀ (k : ℕ) (W : Ω → D), IsBoundedMap fun ω => g k (W ω) * Z k ω := by
    intro k W
    refine ⟨‖g k‖, fun ω => ?_⟩
    rw [abs_mul]
    calc |g k (W ω)| * |Z k ω| ≤ ‖g k‖ * 1 :=
          mul_le_mul (by simpa [Real.norm_eq_abs] using (g k).norm_coe_le_norm (W ω))
            (hZb k ω) (abs_nonneg _) (norm_nonneg _)
      _ = ‖g k‖ := mul_one _
  -- evaluation of the sums
  have hsum_eq : ∀ (x : D) (ω : Ω) (k : ℕ), k < J → Y ω ∈ T k →
      ∑ j ∈ Finset.range J, g j x * Z j ω = f (x, u k) := by
    intro x ω k hk hω
    rw [Finset.sum_eq_single k]
    · simp [Z, hω, hg]
    · intro j _ hjk
      have : Y ω ∉ T j := fun hj => hjk (hTdisj j k (Y ω) hj hω)
      simp [Z, this]
    · intro hk'; exact absurd (Finset.mem_range.2 hk) hk'
  have hsum_nonneg : ∀ x ω, 0 ≤ ∑ j ∈ Finset.range J, g j x * Z j ω := fun x ω =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hf0 _) (hZ0 j ω)
  have hsum_zero : ∀ x ω, (∀ k < J, Y ω ∉ T k) →
      ∑ j ∈ Finset.range J, g j x * Z j ω = 0 :=
    fun x ω h0 => Finset.sum_eq_zero fun j hj => by simp [Z, h0 j (Finset.mem_range.1 hj)]
  have hlip' : ∀ x y y', f (x, y) ≤ f (x, y') + K * dist y y' := by
    intro x y y'
    have := hK.dist_le_mul (x, y) (x, y')
    rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at this
    linarith [le_abs_self (f (x, y) - f (x, y'))]
  have hKε0 : (0 : ℝ) ≤ K * ε := mul_nonneg K.2 hε0.le
  have hlow : ∀ x ω, ∑ j ∈ Finset.range J, g j x * Z j ω - K * ε ≤ f (x, Y ω) := by
    intro x ω
    by_cases hω : ∃ k < J, Y ω ∈ T k
    · obtain ⟨k, hk, hkT⟩ := hω
      rw [hsum_eq x ω k hk hkT]
      have h1 := hlip' x (u k) (Y ω)
      have hd := hTB k (Y ω) hkT
      rw [dist_comm] at hd
      have h2 : (K : ℝ) * dist (u k) (Y ω) ≤ K * ε := mul_le_mul_of_nonneg_left hd.le K.2
      linarith
    · push Not at hω
      rw [hsum_zero x ω hω]
      linarith [hf0 (x, Y ω)]
  have hup : ∀ x ω, f (x, Y ω) ≤ ∑ j ∈ Finset.range J, g j x * Z j ω + K * ε +
      ‖f‖ * (S J)ᶜ.indicator 1 ω := by
    intro x ω
    by_cases hω : ω ∈ S J
    · obtain ⟨k, hk, hkT⟩ := hTcover J (Y ω) (by
        obtain ⟨k, hk, hkB⟩ := mem_iUnion₂.1 (mem_preimage.1 hω)
        exact ⟨k, Finset.mem_range.1 hk, hkB⟩)
      rw [hsum_eq x ω k hk hkT, indicator_of_notMem (by simpa using hω)]
      have h1 := hlip' x (Y ω) (u k)
      have h2 : (K : ℝ) * dist (Y ω) (u k) ≤ K * ε :=
        mul_le_mul_of_nonneg_left (hTB k (Y ω) hkT).le K.2
      linarith
    · rw [indicator_of_mem (by simpa using hω), Pi.one_apply, mul_one]
      have h1 : f (x, Y ω) ≤ ‖f‖ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (x, Y ω))
      linarith [hsum_nonneg x ω]
  -- convergence of the pieces
  have hconv : ∀ k, Tendsto (fun i => innerExp μ fun ω => g k (X i ω) * Z k ω) l
      (𝓝 (∫ p, g k p.1 * Z k p.2 ∂L)) := by
    intro k
    have h1 := (h (-g k) (Z k) (hZm k) ⟨1, hZb k⟩).neg
    have e2 : -∫ p, (-g k) p.1 * Z k p.2 ∂L = ∫ p, g k p.1 * Z k p.2 ∂L := by
      simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, neg_mul, integral_neg,
        neg_neg]
    rw [e2] at h1
    refine h1.congr fun i => ?_
    simp only [innerExp, BoundedContinuousFunction.coe_neg, Pi.neg_apply, neg_mul]
  -- the integrated upper bound
  have hSind : ∫ p, (S J)ᶜ.indicator (1 : Ω → ℝ) p.2 ∂L = μ.real (S J)ᶜ := by
    have hZS : Measurable[m₀] ((S J)ᶜ.indicator (1 : Ω → ℝ)) := by
      let _ : MeasurableSpace Ω := m₀
      exact measurable_one.indicator (hSmc J)
    rw [h.integral_snd hm hZS ⟨1, fun ω => by by_cases hω : ω ∈ (S J)ᶜ <;> simp [hω]⟩,
      integral_indicator_one (hm _ (hSmc J))]
  have hint_up : ∫ p, f (p.1, Y p.2) ∂L ≤
      ∑ k ∈ Finset.range J, ∫ p, g k p.1 * Z k p.2 ∂L + K * ε + ‖f‖ * μ.real (S J)ᶜ := by
    let _ : MeasurableSpace Ω := m₀
    have hgi : ∀ k, Integrable (fun p : D × Ω => g k p.1 * Z k p.2) L := fun k =>
      (integrable_const ‖g k‖).mono'
        (((g k).continuous.measurable.comp measurable_fst).mul
          ((hZm k).comp measurable_snd)).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |g k p.1| * |Z k p.2| ≤ ‖g k‖ * 1 :=
                mul_le_mul (by simpa [Real.norm_eq_abs] using (g k).norm_coe_le_norm p.1)
                  (hZb k p.2) (abs_nonneg _) (norm_nonneg _)
            _ = ‖g k‖ := mul_one _)
    have hSi : Integrable (fun p : D × Ω => (S J)ᶜ.indicator (1 : Ω → ℝ) p.2) L :=
      (integrable_const (1 : ℝ)).mono'
        ((measurable_one.indicator (hSmc J)).comp measurable_snd).aestronglyMeasurable
        (ae_of_all _ fun p => by
          by_cases hp : p.2 ∈ (S J)ᶜ <;> simp [hp])
    have hfi : Integrable (fun p : D × Ω => f (p.1, Y p.2)) L :=
      (integrable_const ‖f‖).mono'
        (f.continuous.measurable.comp hψ).aestronglyMeasurable
        (ae_of_all _ fun p => f.norm_coe_le_norm _)
    have i1 : Integrable (fun p : D × Ω => ∑ k ∈ Finset.range J, g k p.1 * Z k p.2) L :=
      integrable_finsetSum _ fun k _ => hgi k
    have i2 : Integrable (fun p : D × Ω => ∑ k ∈ Finset.range J, g k p.1 * Z k p.2 + K * ε)
        L := i1.add (integrable_const _)
    have i3 : Integrable (fun p : D × Ω => ‖f‖ * (S J)ᶜ.indicator (1 : Ω → ℝ) p.2) L :=
      hSi.const_mul _
    calc ∫ p, f (p.1, Y p.2) ∂L
        ≤ ∫ p, (∑ k ∈ Finset.range J, g k p.1 * Z k p.2 + K * ε +
            ‖f‖ * (S J)ᶜ.indicator 1 p.2) ∂L :=
          integral_mono hfi (i2.add i3) fun p => hup p.1 p.2
      _ = ∑ k ∈ Finset.range J, ∫ p, g k p.1 * Z k p.2 ∂L + K * ε +
            ‖f‖ * μ.real (S J)ᶜ := by
          rw [integral_add i2 i3, integral_add i1 (integrable_const _),
            integral_finsetSum _ fun k _ => hgi k, integral_const, integral_const_mul, hSind]
          simp
  have hR : c + K * ε < ∑ k ∈ Finset.range J, ∫ p, g k p.1 * Z k p.2 ∂L := by
    have := mul_le_mul_of_nonneg_left hJ' (norm_nonneg f)
    linarith
  filter_upwards [(tendsto_finsetSum _ fun k _ => hconv k).eventually (lt_mem_nhds hR)]
    with i hi
  have hb_sum : IsBoundedMap fun ω => ∑ k ∈ Finset.range J, g k (X i ω) * Z k ω :=
    isBoundedMap_sum _ fun k => hbd k (X i)
  have h1 := sum_innerExp_le (μ := μ) (Finset.range J)
    (T := fun k ω => g k (X i ω) * Z k ω) fun k => hbd k (X i)
  have h2 : innerExp μ (fun ω => ∑ k ∈ Finset.range J, g k (X i ω) * Z k ω + -(K * ε)) ≤
      innerExp μ fun ω => f (X i ω, Y ω) :=
    innerExp_mono (hb_sum.add_const _) (isBoundedMap_comp f fun ω => (X i ω, Y ω))
      fun ω => by have := hlow (X i ω) ω; linarith
  have h3 : innerExp μ (fun ω => ∑ k ∈ Finset.range J, g k (X i ω) * Z k ω + -(K * ε)) =
      innerExp μ (fun ω => ∑ k ∈ Finset.range J, g k (X i ω) * Z k ω) + -(K * ε) := by
    simp only [innerExp]
    rw [show (fun ω => -(∑ k ∈ Finset.range J, g k (X i ω) * Z k ω + -(K * ε))) =
      fun ω => -(∑ k ∈ Finset.range J, g k (X i ω) * Z k ω) + K * ε by funext ω; ring,
      outerExp_add_const hb_sum.neg]
    ring
  show c < innerExp μ fun ω => f (X i ω, Y ω)
  linarith

/-- **Lemma 1.15.6 (stable Slutsky)** (p. 118): if `Xα` converges `m₀`-stably to `L`, and
`Yα → Y` in outer probability for an `m₀`-measurable `Y` with values in a separable
pseudometric space, then `(Xα, Yα) ⇝` the law of `(x, Y(ω))` under `L`. The book states it for
random variables and argues through Theorem 1.15.5 (ii) (the book says "Lemma") and
Lemma 1.10.2 (i); the proof here
uses `StableConv.weakConv_prodMk` and the perturbation lemma `weakConv_of_dist_le`. -/
theorem StableConv.weakConv_prodMk_of_tendstoOuterProb (h : StableConv μ m₀ X l L)
    (hm : m₀ ≤ mΩ) {Y : Ω → E} (hY : Measurable[m₀] Y) {Yn : ι → Ω → E}
    (hYn : TendstoOuterProb μ Yn l Y) :
    WeakConv (fun _ : ι => μ) (fun i ω => (X i ω, Yn i ω)) l
      (@Measure.map (D × Ω) (D × E) (@Prod.instMeasurableSpace D Ω _ m₀) _
        (fun p => (p.1, Y p.2)) L) := by
  rcases l.eq_or_neBot with rfl | hl
  · intro f; exact tendsto_bot
  have hLp := h.isProbabilityMeasure
  have hψ : @Measurable (D × Ω) (D × E) (@Prod.instMeasurableSpace D Ω _ m₀) _
      (fun p => (p.1, Y p.2)) := by
    let _ : MeasurableSpace Ω := m₀
    exact measurable_fst.prodMk (hY.comp measurable_snd)
  have hMp : IsProbabilityMeasure (@Measure.map (D × Ω) (D × E)
      (@Prod.instMeasurableSpace D Ω _ m₀) _ (fun p => (p.1, Y p.2)) L) := by
    let _ : MeasurableSpace Ω := m₀
    exact ⟨by rw [Measure.map_apply hψ MeasurableSet.univ]; simp⟩
  have hR : WeakConv (fun _ : ι => μ) (fun i ω => dist (Yn i ω) (Y ω)) l (Measure.dirac 0) :=
    (weakConv_dirac_iff (0 : ℝ)).2 fun ε hε => (hYn ε hε).congr fun i => by
      congr 1; ext ω; simp
  have := weakConv_of_dist_le (h.weakConv_prodMk hm hY) continuous_id measurable_id hR
    (Z := fun i ω => (X i ω, Yn i ω)) fun i ω => by
      simp [Prod.dist_eq]
  rwa [Measure.map_id] at this

/-- **Example 1.15.7** (p. 118): if the convergence is `m₀`-mixing, i.e. the stable limit is the
product `L₁ ⊗ P|_{m₀}`, and `Yα → Y` in outer probability for an `m₀`-measurable `Y`, then
`(Xα, Yα) ⇝ L₁ ⊗ (P ∘ Y⁻¹)`: the limits `X` and `Y` are independent. -/
theorem StableConv.weakConv_prodMk_of_mixing {L₁ : Measure D} [IsFiniteMeasure L₁]
    (hm : m₀ ≤ mΩ) (h : StableConv μ m₀ X l (@Measure.prod D Ω _ m₀ L₁ (μ.trim hm)))
    {Y : Ω → E} (hY : Measurable[m₀] Y) {Yn : ι → Ω → E} (hYn : TendstoOuterProb μ Yn l Y) :
    WeakConv (fun _ : ι => μ) (fun i ω => (X i ω, Yn i ω)) l (L₁.prod (μ.map Y)) := by
  have hmap : @Measure.map Ω E m₀ _ Y (μ.trim hm) = μ.map Y := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply (hY.mono hm le_rfl) hB]
    let _ : MeasurableSpace Ω := m₀
    rw [Measure.map_apply hY hB]
    exact trim_measurableSet_eq hm (hY hB)
  have key := h.weakConv_prodMk_of_tendstoOuterProb hm hY hYn
  let _ : MeasurableSpace Ω := m₀
  have e : (fun p : D × Ω => (p.1, Y p.2)) = Prod.map id Y := rfl
  rwa [e, ← Measure.map_prod_map _ _ measurable_id hY, Measure.map_id, hmap] at key

end Joint

section Probability

variable {ι Ω D : Type*} [PseudoMetricSpace D] [TopologicalSpace.SeparableSpace D]
  [MeasurableSpace D] [OpensMeasurableSpace D]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ι → Ω → D} {l : Filter ι}

/-- **Problem 1.15.1** (p. 119), for the limit of Lemma 1.15.2: if `Xα` converges `m₀`-stably
to the law of `(X₀(ω), ω)` and `X₀` is `m₀`-measurable, then `Xα → X₀` in outer probability.
The hint's route: `(Xα, X₀) ⇝ (X₀, X₀)` by `StableConv.weakConv_prodMk`, so
`d(Xα, X₀) ⇝ δ₀`, which is convergence in outer probability (Lemma 1.10.2 (iii)). `D` is
separable (the book's Polish `D` of Theorem 1.15.5). -/
theorem StableConv.tendstoOuterProb (hm : m₀ ≤ mΩ) {X₀ : Ω → D} (hX₀ : Measurable[m₀] X₀)
    (h : StableConv μ m₀ X l
      (@Measure.map Ω (D × Ω) mΩ (@Prod.instMeasurableSpace D Ω _ m₀)
        (fun ω => (X₀ ω, ω)) μ)) :
    TendstoOuterProb μ X l X₀ := by
  have hX₀' : Measurable X₀ := hX₀.mono hm le_rfl
  have hW := h.weakConv_prodMk hm hX₀
  have hφ : @Measurable Ω (D × Ω) mΩ (@Prod.instMeasurableSpace D Ω _ m₀)
      fun ω => (X₀ ω, ω) := by
    let _ : MeasurableSpace Ω := m₀
    exact hX₀'.prodMk (measurable_id'' hm)
  have hψ : @Measurable (D × Ω) (D × D) (@Prod.instMeasurableSpace D Ω _ m₀) _
      (fun p => (p.1, X₀ p.2)) := by
    let _ : MeasurableSpace Ω := m₀
    exact measurable_fst.prodMk (hX₀.comp measurable_snd)
  have hR : WeakConv (fun _ : ι => μ) (fun i ω => dist (X i ω) (X₀ ω)) l (Measure.dirac 0) := by
    intro φ
    let F : D × D →ᵇ ℝ := φ.compContinuous ⟨fun p : D × D => dist p.1 p.2, continuous_dist⟩
    have hF : ∀ p, F p = φ (dist p.1 p.2) := fun _ => rfl
    have := hW F
    have e : ∫ p, F p
        ∂(@Measure.map (D × Ω) (D × D) (@Prod.instMeasurableSpace D Ω _ m₀) _
          (fun p => (p.1, X₀ p.2))
          (@Measure.map Ω (D × Ω) mΩ (@Prod.instMeasurableSpace D Ω _ m₀)
            (fun ω => (X₀ ω, ω)) μ)) = φ 0 := by
      let _ : MeasurableSpace Ω := m₀
      rw [integral_map hψ.aemeasurable F.continuous.aestronglyMeasurable,
        integral_map (f := fun p : D × Ω => F (p.1, X₀ p.2)) hφ.aemeasurable
          (F.continuous.measurable.comp hψ).aestronglyMeasurable]
      simp [hF]
    rw [e] at this
    rw [integral_dirac]
    exact this
  intro ε hε
  refine ((weakConv_dirac_iff (0 : ℝ)).1 hR ε hε).congr fun i => ?_
  congr 1; ext ω; simp


/-- **Lemma 1.15.2 and Problem 1.15.1 combined**: for an `m₀`-measurable `X₀` in a separable
`D`, `Xα → X₀` in outer probability if and only if `Xα` converges `m₀`-stably to the law of
`(X₀(ω), ω)`. In this sense the strongest form of stable convergence is convergence in
probability (p. 114 and p. 116, "the limit is degenerate if and only if the convergence is in
probability"). -/
theorem tendstoOuterProb_iff_stableConv (hm : m₀ ≤ mΩ) {X₀ : Ω → D} (hX₀ : Measurable[m₀] X₀) :
    TendstoOuterProb μ X l X₀ ↔ StableConv μ m₀ X l
      (@Measure.map Ω (D × Ω) mΩ (@Prod.instMeasurableSpace D Ω _ m₀)
        (fun ω => (X₀ ω, ω)) μ) :=
  ⟨stableConv_of_tendstoOuterProb hm (hX₀.mono hm le_rfl), StableConv.tendstoOuterProb hm hX₀⟩

end Probability

section CondExp

variable {ι Ω D : Type*} [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ι → Ω → D} {l : Filter ι} {L : Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω)}

/-- **Lemma 1.15.3** (p. 115), for Borel measurable maps: `Xα` converges `m₀`-stably to `L` if
and only if `E[E(f(Xα) | m₀) Z] → ∫ f(x) Z(ω) dL(x, ω)` for every `f ∈ C_b(D)` and bounded
`m₀`-measurable `Z`, i.e. `E(f(Xα) | m₀)` converges weakly in `L¹(Ω, m₀, P)` (in the
functional-analytic sense) to the functional `Z ↦ ∫ f Z dL`. The book writes this functional as
`E (U_f Z)` with `U_f(ω) = ∫ f(x) L^{𝒜₀}(dx | ω)` through the disintegration of `L`, which is not
formalized; for arbitrary maps the book uses `E(f(Xα)* | 𝒜₀)`, also not formalized. In this
measurable form the statement is essentially the tower property
`E[E(f(Xα) | m₀) Z] = E[f(Xα) Z]`. -/
theorem stableConv_iff_condExp (hm : m₀ ≤ mΩ) (hX : ∀ i, Measurable (X i)) :
    StableConv μ m₀ X l L ↔ ∀ (f : D →ᵇ ℝ) (Z : Ω → ℝ), Measurable[m₀] Z → IsBoundedMap Z →
      Tendsto (fun i => ∫ ω, (μ[fun ω => f (X i ω) | m₀]) ω * Z ω ∂μ) l
        (𝓝 (∫ p, f p.1 * Z p.2 ∂L)) := by
  have key : ∀ (f : D →ᵇ ℝ) (Z : Ω → ℝ), Measurable[m₀] Z → IsBoundedMap Z → ∀ i,
      outerExp μ (fun ω => f (X i ω) * Z ω) =
        ∫ ω, (μ[fun ω => f (X i ω) | m₀]) ω * Z ω ∂μ := by
    intro f Z hZ hZb i
    obtain ⟨C, hC⟩ := hZb
    have hZm : Measurable Z := hZ.mono hm le_rfl
    have hgm : Measurable fun ω => f (X i ω) := f.continuous.measurable.comp (hX i)
    have hgi : Integrable (fun ω => f (X i ω)) μ :=
      (integrable_const ‖f‖).mono' hgm.aestronglyMeasurable
        (ae_of_all _ fun ω => f.norm_coe_le_norm _)
    have hZgi : Integrable (Z * fun ω => f (X i ω)) μ :=
      (integrable_const (C * ‖f‖)).mono' (hZm.mul hgm).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hC ω) (f.norm_coe_le_norm _) (norm_nonneg _)
            ((abs_nonneg _).trans (hC ω)))
    have hb : IsBoundedMap fun ω => f (X i ω) * Z ω := ⟨‖f‖ * C, fun ω => by
      rw [abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (X i ω)) (hC ω)
        (abs_nonneg _) (norm_nonneg _)⟩
    rw [outerExp_eq_integral hb (hgm.mul hZm)]
    have hce := condExp_mul_of_stronglyMeasurable_left (m := m₀) (μ := μ)
      hZ.stronglyMeasurable hZgi hgi
    calc ∫ ω, f (X i ω) * Z ω ∂μ = ∫ ω, (Z * fun ω => f (X i ω)) ω ∂μ := by
          congr 1; funext ω; simp [mul_comm]
      _ = ∫ ω, (μ[Z * fun ω => f (X i ω) | m₀]) ω ∂μ := (integral_condExp hm).symm
      _ = ∫ ω, (μ[fun ω => f (X i ω) | m₀]) ω * Z ω ∂μ :=
          integral_congr_ae (hce.trans (ae_of_all _ fun ω => by simp [mul_comm]))
  constructor
  · intro h f Z hZ hZb
    exact (h f Z hZ hZb).congr (key f Z hZ hZb)
  · intro h f Z hZ hZb
    exact (h f Z hZ hZb).congr fun i => (key f Z hZ hZb i).symm

end CondExp

end EmpiricalProcess
