/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.StableConditional
import EmpiricalProcess.Weak.ProhorovConversePolish
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Theorem 1.15.5, (iii) ⇒ (i): stable convergence from tightness

van der Vaart and Wellner (2023), Theorem 1.15.5 (p. 117; proof of (iii) ⇒ (i), p. 117): if the
sequence `Xₙ` is asymptotically tight and `E f(Xₙ) 1_A` converges for every `f ∈ C_b(D)` and every
`A` in an intersection stable generator of `𝒜₀` that contains `Ω`, then `Xₙ` converges
`𝒜₀`-stably to a tight limit.

## The book's proof and the literature input

The book's proof passes to regular conditional distributions `Lₙ = P^{Xₙ | 𝒜₀}`, uses that the
sequence of Markov kernels `Lₙ` is relatively compact for the weak topology of Markov kernels
because the averaged laws `∫ Lₙ(· | ω) dP(ω) = P ∘ Xₙ⁻¹` are tight (Problem 1.15.4, whose hint
refers to Häusler and Luschgy (2015), *Stable Convergence and Stable Limit Theorems*, Theorem 2.7),
and shows that all limit points coincide on the generator, hence everywhere. The book poses Problem
1.15.4 as an exercise and gives a hint but no proof; it enters here as the explicit hypothesis
`MarkovKernelSeqCompact`: every sequence of Markov kernels from `(Ω, 𝒜₀)` into `D` whose averaged
laws form a tight set has a subsequence converging weakly (in the sense of `KernelWeakConv`) to a
Markov kernel. For a Polish `D` this is the sequential form of the cited theorem (the weak topology
of Markov kernels is the topology of stable convergence; tight sets are relatively compact and
relatively sequentially compact there). Theorem 1.15.5 (iii) ⇒ (i) is proved here
conditionally on `MarkovKernelSeqCompact`. The hypothesis is proved for every probability measure
and every Polish `D` in `markovKernelSeqCompact` (Problem 1.15.4), and the unconditional form of
the theorem is `exists_stableConv_of_asymptoticallyTight`. This file proves the hypothesis only
for the trivial σ-field (`markovKernelSeqCompact_bot`); it is proved in general in
`StableKernelCompactness`.

## Main declarations

* `MarkovKernelSeqCompact ν D`: the sequential compactness statement of Problem 1.15.4, for the
  measure `ν` on the source σ-field.
* `integral_kernel_mul_eq_of_isPiSystem`: two Markov kernels whose integrals
  `∫_A ∫ f dκ(ω) dν(ω)` agree for `A` in a π-system generating the σ-field and containing the
  whole space agree against every bounded measurable test variable (the uniqueness step of the
  book's proof).
* `outerExp_mul_eq_integral_kernel`: `E f(X) Z = ∫ (∫ f dκ(ω)) Z(ω) dP|_{𝒜₀}` for a regular
  conditional distribution `κ` of a measurable `X` given `𝒜₀`.
* `exists_stableConv_of_tendsto_outerExp_indicator`: **Theorem 1.15.5, (iii) ⇒ (i)** (p. 117)
  for Borel measurable maps into a Polish space, given `MarkovKernelSeqCompact`.
* `markovKernelSeqCompact_bot`: `MarkovKernelSeqCompact` for the trivial σ-field (constant
  kernels; Prohorov's theorem), used in the closing non-vacuity example.

## Deviations

* The maps `Xₙ` are Borel measurable, the case to which the book reduces arbitrary maps by
  Proposition 1.10.12 and Problem 1.15.2 (test functions may be restricted to Lipschitz ones);
  that reduction is in `Weak.StableArbitraryMaps`, where asymptotic measurability has to be
  added to (iii).
* `D` is a complete separable metric space (the book's `D` is a metric space; the kernels of the
  proof exist for standard Borel `D`, and the cited literature theorem (Häusler–Luschgy,
  Thm 2.7) is for Polish `D`).
* The relative compactness of Markov kernels (Problem 1.15.4) is the hypothesis
  `MarkovKernelSeqCompact` (see above). It is proved here only for the trivial σ-field
  (`markovKernelSeqCompact_bot`), which gives the non-vacuity example at the end of the file;
  the general case is `markovKernelSeqCompact`.
* The conclusion includes the tightness of the `D`-marginal of the limit, as in the book's (i).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

/-- **Sequential compactness of Markov kernels** (Problem 1.15.4, pp. 119–120; the book refers
to Häusler and Luschgy (2015), Theorem 2.7): every sequence of Markov kernels `κₙ` from `Ω` (with
its σ-field and the measure `ν`) into `D` whose averaged laws `∫ κₙ(ω) dν(ω)` (the second
marginals of `ν ⊗ κₙ`) form a tight set has a subsequence that converges weakly to a Markov
kernel, in the sense of `KernelWeakConv`. For a probability measure `ν` and Polish `D` this is the
cited theorem, proved as `markovKernelSeqCompact`; here it is stated as a hypothesis (always with
`ν` a probability measure). -/
def MarkovKernelSeqCompact {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (D : Type*)
    [TopologicalSpace D] [MeasurableSpace D] : Prop :=
  ∀ κ : ℕ → Kernel Ω D, (∀ n, IsMarkovKernel (κ n)) →
    IsTightMeasureSet (range fun n => (ν ⊗ₘ κ n).snd) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ' : Kernel Ω D, IsMarkovKernel κ' ∧
      KernelWeakConv ν (fun n => κ (φ n)) atTop κ'

section Uniqueness

variable {Ω D : Type*} [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  [mΩ : MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]

/-- **Markov kernels are determined by their integrals over a generator** (the uniqueness step in
the proof of Theorem 1.15.5, (iii) ⇒ (i), p. 117): let `𝒢` be a π-system generating the
σ-field of `Ω` with `Ω ∈ 𝒢`. If two Markov kernels satisfy
`∫ (∫ f dκ₁(ω)) 1_A(ω) dν = ∫ (∫ f dκ₂(ω)) 1_A(ω) dν` for every `A ∈ 𝒢`, then the same holds
with `1_A` replaced by any `Z` (the maps `ω ↦ ∫ f dκᵢ(ω)` agree `ν`-almost everywhere). -/
theorem integral_kernel_mul_eq_of_isPiSystem {κ₁ κ₂ : Kernel Ω D} [IsMarkovKernel κ₁]
    [IsMarkovKernel κ₂] {𝒢 : Set (Set Ω)} (hgen : mΩ = MeasurableSpace.generateFrom 𝒢)
    (hpi : IsPiSystem 𝒢) (huniv : univ ∈ 𝒢) (f : D →ᵇ ℝ)
    (h : ∀ A ∈ 𝒢, ∫ ω, (∫ x, f x ∂(κ₁ ω)) * A.indicator 1 ω ∂ν =
      ∫ ω, (∫ x, f x ∂(κ₂ ω)) * A.indicator 1 ω ∂ν)
    (Z : Ω → ℝ) :
    ∫ ω, (∫ x, f x ∂(κ₁ ω)) * Z ω ∂ν = ∫ ω, (∫ x, f x ∂(κ₂ ω)) * Z ω ∂ν := by
  obtain ⟨hg₁m, C₁, hC₁⟩ := stronglyMeasurable_integral_kernel_and_bounded κ₁ f
  obtain ⟨hg₂m, C₂, hC₂⟩ := stronglyMeasurable_integral_kernel_and_bounded κ₂ f
  set g₁ : Ω → ℝ := fun ω => ∫ x, f x ∂(κ₁ ω) with hg₁
  set g₂ : Ω → ℝ := fun ω => ∫ x, f x ∂(κ₂ ω) with hg₂
  have hi₁ : Integrable g₁ ν := Integrable.of_bound hg₁m.aestronglyMeasurable C₁
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC₁ ω)
  have hi₂ : Integrable g₂ ν := Integrable.of_bound hg₂m.aestronglyMeasurable C₂
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC₂ ω)
  have hind : ∀ (g : Ω → ℝ) (A : Set Ω), MeasurableSet A →
      ∫ ω, g ω * A.indicator 1 ω ∂ν = ∫ ω in A, g ω ∂ν := by
    intro g A hA
    rw [← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ A <;> simp [hω]
  have htot : ∫ ω, g₁ ω ∂ν = ∫ ω, g₂ ω ∂ν := by
    have := h univ huniv
    simpa using this
  have hset : ∀ A, MeasurableSet A → ∫ ω in A, g₁ ω ∂ν = ∫ ω in A, g₂ ω ∂ν := by
    refine MeasurableSpace.induction_on_inter
      (C := fun A _ => ∫ ω in A, g₁ ω ∂ν = ∫ ω in A, g₂ ω ∂ν) hgen hpi ?_ ?_ ?_ ?_
    · simp
    · intro t ht
      have htm : MeasurableSet t := hgen ▸ MeasurableSpace.measurableSet_generateFrom ht
      rw [← hind g₁ t htm, ← hind g₂ t htm]
      exact h t ht
    · intro t htm ht
      rw [setIntegral_compl htm hi₁, setIntegral_compl htm hi₂, ht, htot]
    · intro F hdisj hFm hF
      rw [integral_iUnion hFm hdisj hi₁.integrableOn, integral_iUnion hFm hdisj hi₂.integrableOn]
      exact tsum_congr hF
  have hae : g₁ =ᵐ[ν] g₂ := ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => hi₁.integrableOn) (fun s _ _ => hi₂.integrableOn) fun s hs _ => hset s hs
  refine integral_congr_ae (hae.mono fun ω hω => ?_)
  change g₁ ω * Z ω = g₂ ω * Z ω
  rw [hω]

end Uniqueness

section Theorem

variable {Ω D : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Expectations through a regular conditional distribution** (Theorem 1.15.4, p. 116): if
`κ` is a regular conditional distribution of the measurable map `X` given `m₀`
(`P|_{m₀} ⊗ κ` is the law of `(ω, X(ω))`), then `E f(X) Z = ∫ (∫ f dκ(ω)) Z(ω) dP|_{m₀}` for
`f ∈ C_b(D)` and bounded `m₀`-measurable `Z`. -/
theorem outerExp_mul_eq_integral_kernel (hm : m₀ ≤ mΩ) {X : Ω → D} (hX : Measurable X)
    (κ : Kernel[m₀] Ω D) [IsSFiniteKernel κ]
    (hκ : μ.trim hm ⊗ₘ κ = @Measure.map Ω (Ω × D) mΩ
      (@Prod.instMeasurableSpace Ω D m₀ _) (fun ω => (ω, X ω)) μ)
    (f : D →ᵇ ℝ) {Z : Ω → ℝ} (hZ : Measurable[m₀] Z) (hZb : IsBoundedMap Z) :
    outerExp μ (fun ω => f (X ω) * Z ω) = ∫ ω, (∫ x, f x ∂(κ ω)) * Z ω ∂(μ.trim hm) := by
  have hpair : @Measurable Ω (Ω × D) mΩ (@Prod.instMeasurableSpace Ω D m₀ _)
      fun ω => (ω, X ω) :=
    (measurable_id.mono hm le_rfl : @Measurable Ω Ω mΩ m₀ id).prodMk hX
  obtain ⟨C, hC⟩ := hZb
  have hb : IsBoundedMap fun ω => f (X ω) * Z ω := ⟨‖f‖ * C, fun ω => by
    rw [abs_mul]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (X ω)) (hC ω)
      (abs_nonneg _) (norm_nonneg _)⟩
  rw [outerExp_eq_integral hb ((f.continuous.measurable.comp hX).mul (hZ.mono hm le_rfl))]
  have : IsFiniteMeasure (@Measure.map Ω (Ω × D) mΩ (@Prod.instMeasurableSpace Ω D m₀ _)
      (fun ω => (ω, X ω)) μ) := by
    let _ : MeasurableSpace Ω := m₀
    infer_instance
  rw [← integral_mul_eq_of_compProd hm hκ f hZ ⟨C, hC⟩]
  have hg : @Measurable (Ω × D) ℝ (@Prod.instMeasurableSpace Ω D m₀ _) _
      fun p : Ω × D => Z p.1 * f p.2 := by
    let _ : MeasurableSpace Ω := m₀
    exact (hZ.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)
  have e : ∫ p, Z p.1 * f p.2 ∂(@Measure.map Ω (Ω × D) mΩ
      (@Prod.instMeasurableSpace Ω D m₀ _) (fun ω => (ω, X ω)) μ) =
      ∫ ω, Z ω * f (X ω) ∂μ := by
    let _ : MeasurableSpace (Ω × D) := @Prod.instMeasurableSpace Ω D m₀ _
    exact integral_map (μ := μ) hpair.aemeasurable hg.aestronglyMeasurable
  rw [e]
  simp only [mul_comm]

/-- **Theorem 1.15.5, (iii) ⇒ (i)** (p. 117), for Borel measurable maps into a Polish space,
given the sequential compactness of Markov kernels (Problem 1.15.4) as the hypothesis `hK`. Let
`𝒢` be a π-system with `Ω ∈ 𝒢` that generates the sub-σ-field `m₀`. If the sequence of measurable
maps `Xₙ : Ω → D` is asymptotically tight and `E f(Xₙ) 1_A` converges for every `f ∈ C_b(D)` and
every `A ∈ 𝒢`, then there is a probability measure `L` on `(D × Ω, ℬ ⊗ m₀)` with a tight
`D`-marginal to which `Xₙ` converges `m₀`-stably. The limit is `L = (P|_{m₀} ⊗ κ') ∘ swap⁻¹` for
a Markov kernel `κ'`, as in the book's proof. -/
theorem exists_stableConv_of_tendsto_outerExp_indicator [CompleteSpace D]
    [SecondCountableTopology D] (hm : m₀ ≤ mΩ)
    (hK : @MarkovKernelSeqCompact Ω m₀ (μ.trim hm) D _ _) {X : ℕ → Ω → D}
    (hX : ∀ n, Measurable (X n)) (htight : AsymptoticallyTight (fun _ : ℕ => μ) X atTop)
    {𝒢 : Set (Set Ω)} (hgen : m₀ = MeasurableSpace.generateFrom 𝒢) (hpi : IsPiSystem 𝒢)
    (huniv : univ ∈ 𝒢)
    (hconv : ∀ (f : D →ᵇ ℝ), ∀ A ∈ 𝒢, ∃ c : ℝ,
      Tendsto (fun n => outerExp μ fun ω => f (X n ω) * A.indicator 1 ω) atTop (𝓝 c)) :
    ∃ L : Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω), IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤
        @Measure.map _ _ (@Prod.instMeasurableSpace D Ω _ m₀) _ Prod.fst L K) ∧
      StableConv μ m₀ X atTop L := by
  classical
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hD : Nonempty D := ⟨X 0 hΩ.some⟩
  -- regular conditional distributions
  have hκex := fun n => exists_isMarkovKernel_trim_compProd (μ := μ) hm _
    (map_fst_map_prodMk_eq_trim hm (hX n))
  choose κ hκm hκe using hκex
  have hsf : ∀ n, IsSFiniteKernel (κ n) := fun n => by have := hκm n; infer_instance
  have key : ∀ n (f : D →ᵇ ℝ) (Z : Ω → ℝ), Measurable[m₀] Z → IsBoundedMap Z →
      outerExp μ (fun ω => f (X n ω) * Z ω) = ∫ ω, (∫ x, f x ∂(κ n ω)) * Z ω ∂(μ.trim hm) :=
    fun n f Z hZ hZb => outerExp_mul_eq_integral_kernel hm (hX n) (κ n) (hκe n) f hZ hZb
  -- the averaged laws are the laws of the `Xₙ`
  have hlaw : ∀ n, @Measure.snd Ω D m₀ _ (μ.trim hm ⊗ₘ κ n) = μ.map (X n) := by
    intro n
    have hpair : @Measurable Ω (Ω × D) mΩ (@Prod.instMeasurableSpace Ω D m₀ _)
        fun ω => (ω, X n ω) :=
      (measurable_id.mono hm le_rfl : @Measurable Ω Ω mΩ m₀ id).prodMk (hX n)
    have hsnd : @Measurable (Ω × D) D (@Prod.instMeasurableSpace Ω D m₀ _) _ Prod.snd := by
      let _ : MeasurableSpace Ω := m₀
      exact measurable_snd
    change @Measure.map _ _ (@Prod.instMeasurableSpace Ω D m₀ _) _ Prod.snd
      (μ.trim hm ⊗ₘ κ n) = _
    rw [hκe n, Measure.map_map hsnd hpair]
    rfl
  -- weak convergence of `Xₙ` and tightness of the laws
  have hlimΩ : ∀ f : D →ᵇ ℝ, ∃ a : ℝ,
      Tendsto (fun n => outerExp μ fun ω => f (X n ω)) atTop (𝓝 a) := by
    intro f
    obtain ⟨c, hc⟩ := hconv f univ huniv
    exact ⟨c, by simpa using hc⟩
  have hmeas : AsymptoticallyMeasurable (fun _ : ℕ => μ) X atTop := by
    intro f
    refine tendsto_const_nhds.congr fun n => ?_
    rw [outerExp_eq_integral (isBoundedMap_comp f (X n)) (f.continuous.measurable.comp (hX n)),
      innerExp_eq_integral (isBoundedMap_comp f (X n)) (f.continuous.measurable.comp (hX n)),
      sub_self]
  obtain ⟨ν, hν, -, hW⟩ := exists_weakConv_of_tendsto_outerExp htight hmeas hlimΩ
  have hT : IsTightMeasureSet (range fun n => μ.map (X n)) := by
    let law : ℕ → ProbabilityMeasure D := fun n => ⟨μ.map (X n), inferInstance⟩
    let L' : ProbabilityMeasure D := ⟨ν, hν⟩
    have hlim : Tendsto law atTop (𝓝 L') := by
      refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
      refine (hW f).congr fun n => ?_
      change outerExp μ (fun ω => f (X n ω)) = ∫ x, f x ∂(μ.map (X n))
      rw [outerExp_eq_integral (isBoundedMap_comp f (X n))
        (f.continuous.measurable.comp (hX n)),
        integral_map (hX n).aemeasurable f.continuous.aestronglyMeasurable]
    have hc := hlim.isCompact_insert_range
    have hcl : IsCompact (closure (range law)) :=
      hc.of_isClosed_subset isClosed_closure (closure_minimal (subset_insert _ _) hc.isClosed)
    refine (isTightMeasureSet_of_isCompact_closure hcl).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨law n, ⟨n, rfl⟩, rfl⟩
  have hTκ : ∀ ψ : ℕ → ℕ, IsTightMeasureSet
      (range fun n => @Measure.snd Ω D m₀ _ (μ.trim hm ⊗ₘ κ (ψ n))) := by
    intro ψ
    refine hT.subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨ψ n, (hlaw (ψ n)).symm⟩
  -- the limit kernel along a first subsequence
  have hmarkov : ∀ ψ : ℕ → ℕ, ∀ n, IsMarkovKernel (κ (ψ n)) := fun ψ n => hκm (ψ n)
  obtain ⟨φ₀, hφ₀, κ₀, hκ₀m, hκ₀⟩ := hK (fun n => κ n) (hmarkov id) (hTκ id)
  have hind : ∀ A ∈ 𝒢, Measurable[m₀] (A.indicator (1 : Ω → ℝ)) ∧
      IsBoundedMap (A.indicator (1 : Ω → ℝ)) := by
    intro A hA
    have hAm : MeasurableSet[m₀] A := hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
    refine ⟨?_, ⟨1, fun ω => by by_cases hω : ω ∈ A <;> simp [hω]⟩⟩
    let _ : MeasurableSpace Ω := m₀
    exact measurable_one.indicator hAm
  -- every subsequential limit agrees with `κ₀` on the generator
  have hagree : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → ∀ κ' : Kernel[m₀] Ω D,
      KernelWeakConv (μ.trim hm) (fun n => κ (ψ n)) atTop κ' → ∀ (f : D →ᵇ ℝ), ∀ A ∈ 𝒢,
      ∫ ω, (∫ x, f x ∂(κ' ω)) * A.indicator 1 ω ∂(μ.trim hm) =
        ∫ ω, (∫ x, f x ∂(κ₀ ω)) * A.indicator 1 ω ∂(μ.trim hm) := by
    intro ψ hψ κ' hκ' f A hA
    obtain ⟨c, hc⟩ := hconv f A hA
    obtain ⟨hZ, hZb⟩ := hind A hA
    have h1 : Tendsto (fun n => outerExp μ fun ω => f (X (ψ n) ω) * A.indicator 1 ω) atTop
        (𝓝 (∫ ω, (∫ x, f x ∂(κ' ω)) * A.indicator 1 ω ∂(μ.trim hm))) :=
      (hκ' f _ hZ hZb).congr fun n => (key (ψ n) f _ hZ hZb).symm
    have h0 : Tendsto (fun n => outerExp μ fun ω => f (X (φ₀ n) ω) * A.indicator 1 ω) atTop
        (𝓝 (∫ ω, (∫ x, f x ∂(κ₀ ω)) * A.indicator 1 ω ∂(μ.trim hm))) :=
      (hκ₀ f _ hZ hZb).congr fun n => (key (φ₀ n) f _ hZ hZb).symm
    rw [tendsto_nhds_unique h1 (hc.comp hψ), tendsto_nhds_unique h0
      (hc.comp hφ₀.tendsto_atTop)]
  -- the whole sequence of kernels converges to `κ₀`
  have hkw : KernelWeakConv (μ.trim hm) κ atTop κ₀ := by
    intro f Z hZ hZb
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨φ, hφ, κ', hκ'm, hκ'⟩ := hK (fun n => κ (ns n)) (hmarkov ns) (hTκ ns)
    refine ⟨φ, ?_⟩
    have heq := @integral_kernel_mul_eq_of_isPiSystem Ω D _ _ _ m₀ (μ.trim hm) _ κ' κ₀ hκ'm
      hκ₀m 𝒢 hgen hpi huniv f
      (hagree (fun n => ns (φ n)) (hns.comp hφ.tendsto_atTop) κ' hκ' f) Z
    rw [← heq]
    exact hκ' f Z hZ hZb
  -- the limit measure
  have hswap : @Measurable (Ω × D) (D × Ω) (@Prod.instMeasurableSpace Ω D m₀ _)
      (@Prod.instMeasurableSpace D Ω _ m₀) Prod.swap := by
    let _ : MeasurableSpace Ω := m₀
    exact measurable_swap
  have hswap' : @Measurable (D × Ω) (Ω × D) (@Prod.instMeasurableSpace D Ω _ m₀)
      (@Prod.instMeasurableSpace Ω D m₀ _) Prod.swap := by
    let _ : MeasurableSpace Ω := m₀
    exact measurable_swap
  set L : Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω) :=
    @Measure.map (Ω × D) (D × Ω) (@Prod.instMeasurableSpace Ω D m₀ _)
      (@Prod.instMeasurableSpace D Ω _ m₀) Prod.swap (μ.trim hm ⊗ₘ κ₀) with hL
  have hLp : IsProbabilityMeasure L := by
    let _ : MeasurableSpace Ω := m₀
    have : IsProbabilityMeasure (μ.trim hm) := by
      refine ⟨?_⟩
      rw [trim_measurableSet_eq hm MeasurableSet.univ]
      exact measure_univ
    exact (Measure.isProbabilityMeasure_map_iff hswap.aemeasurable).2 inferInstance
  have hκ₀L : μ.trim hm ⊗ₘ κ₀ = @Measure.map (D × Ω) (Ω × D)
      (@Prod.instMeasurableSpace D Ω _ m₀) (@Prod.instMeasurableSpace Ω D m₀ _) Prod.swap L := by
    rw [hL, Measure.map_map hswap' hswap]
    let _ : MeasurableSpace Ω := m₀
    rw [Prod.swap_swap_eq, Measure.map_id]
  have hstab : StableConv μ m₀ X atTop L :=
    (stableConv_iff_kernelWeakConv hm hX κ hκe κ₀ hκ₀L).2 hkw
  refine ⟨L, hLp, ?_, hstab⟩
  have hfst : @Measurable (D × Ω) D (@Prod.instMeasurableSpace D Ω _ m₀) _ Prod.fst := by
    let _ : MeasurableSpace Ω := m₀
    exact measurable_fst
  have : IsProbabilityMeasure (@Measure.map _ _ (@Prod.instMeasurableSpace D Ω _ m₀) _
      Prod.fst L) := (Measure.isProbabilityMeasure_map_iff hfst.aemeasurable).2 hLp
  exact hstab.weakConv.isTight_of_asymptoticallyTight htight

end Theorem

/-! ### Non-vacuity: the trivial σ-field -/

section Bot

variable {Ω D : Type*} [MetricSpace D] [SecondCountableTopology D]
  [MeasurableSpace D] [BorelSpace D]

/-- A measurable map from `(Ω, ⊥)` into a space with measurable singletons is constant. -/
theorem eq_of_measurable_bot {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {g : Ω → β} (hg : Measurable[⊥] g) (ω ω₀ : Ω) : g ω = g ω₀ := by
  have h := hg (measurableSet_singleton (g ω₀))
  rcases MeasurableSpace.measurableSet_bot_iff.1 h with h | h
  · exact absurd (show ω₀ ∈ g ⁻¹' {g ω₀} from rfl) (by rw [h]; exact id)
  · have : ω ∈ g ⁻¹' {g ω₀} := by rw [h]; exact mem_univ ω
    exact this

/-- **Non-vacuity of `MarkovKernelSeqCompact`**: for the trivial σ-field on `Ω` (where stable
convergence is weak convergence) the hypothesis of
`exists_stableConv_of_tendsto_outerExp_indicator` holds for every separable metric space `D`:
the kernels are constant and Prohorov's theorem gives the convergent subsequence. -/
theorem markovKernelSeqCompact_bot [Nonempty Ω] (ν : Measure[⊥] Ω) [IsProbabilityMeasure ν] :
    @MarkovKernelSeqCompact Ω ⊥ ν D _ _ := by
  let _ : MeasurableSpace Ω := ⊥
  intro κ hκ htight
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hconst : ∀ n ω, κ n ω = κ n ω₀ := fun n ω => Measure.ext fun B hB =>
    eq_of_measurable_bot (Kernel.measurable_coe (κ n) hB) ω ω₀
  have hsnd : ∀ n, (ν ⊗ₘ κ n).snd = κ n ω₀ := fun n => by
    ext B hB
    rw [Measure.snd_apply hB, Measure.compProd_apply (measurable_snd hB)]
    simp only [preimage_preimage, hconst n]
    rw [lintegral_const, measure_univ, mul_one]
    rfl
  let P : ℕ → ProbabilityMeasure D := fun n => ⟨κ n ω₀, inferInstance⟩
  have hT : IsTightMeasureSet {((m : ProbabilityMeasure D) : Measure D) | m ∈ range P} := by
    refine htight.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, hsnd n⟩
  have hc := isCompact_closure_of_isTightMeasureSet hT
  obtain ⟨L, -, φ, hφ, hL⟩ := hc.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨φ, hφ, Kernel.const Ω (L : Measure D), inferInstance, fun f Z hZ hZb => ?_⟩
  have hZc : ∀ ω, Z ω = Z ω₀ := fun ω => eq_of_measurable_bot hZ ω ω₀
  have hint : ∀ ρ : Measure D, ∫ ω, (∫ x, f x ∂ρ) * Z ω ∂ν = (∫ x, f x ∂ρ) * Z ω₀ := by
    intro ρ
    simp only [hZc]
    rw [integral_const]
    simp
  simp only [Kernel.const_apply, hint]
  have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hL) f
  refine (this.mul_const (Z ω₀)).congr fun n => ?_
  simp only [hconst (φ n), hint]
  rfl

/-- Non-vacuity of `exists_stableConv_of_tendsto_outerExp_indicator`: a constant sequence on a
one-point space, with the trivial σ-field and the generator `{Ω}`. -/
example : ∃ L : Measure[@Prod.instMeasurableSpace ℝ Unit _ ⊥] (ℝ × Unit),
    IsProbabilityMeasure L ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set ℝ, IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ @Measure.map _ _ (@Prod.instMeasurableSpace ℝ Unit _ ⊥) _
        Prod.fst L K) ∧
    StableConv (Measure.dirac ()) ⊥ (fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) atTop L := by
  have hW : WeakConv (fun _ : ℕ => Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) atTop
      (Measure.dirac 0) := fun f => by
    simp only [outerExp_const, integral_dirac]
    exact tendsto_const_nhds
  have : IsProbabilityMeasure ((Measure.dirac ()).trim (bot_le : (⊥ : MeasurableSpace Unit) ≤ _)) :=
    ⟨by rw [trim_measurableSet_eq _ MeasurableSet.univ]; simp⟩
  have hpi : IsPiSystem ({univ} : Set (Set Unit)) := by
    intro s hs t ht _
    rw [mem_singleton_iff.1 hs, mem_singleton_iff.1 ht, univ_inter]
    exact mem_singleton _
  refine exists_stableConv_of_tendsto_outerExp_indicator bot_le (markovKernelSeqCompact_bot _)
    (fun _ => measurable_const) hW.asymptoticallyTight_of_polishSpace
    (𝒢 := {univ}) MeasurableSpace.generateFrom_singleton_univ.symm hpi (mem_singleton _)
    fun f A hA => ⟨f 0, ?_⟩
  rw [mem_singleton_iff.1 hA]
  simp only [indicator_univ, Pi.one_apply, mul_one, outerExp_const]
  exact tendsto_const_nhds

end Bot

end EmpiricalProcess
