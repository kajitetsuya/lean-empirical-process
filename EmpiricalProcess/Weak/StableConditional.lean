/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.StableConvergence
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Stable convergence as weak convergence of conditional distributions: Theorem 1.15.4

van der Vaart and Wellner (2023), §1.15, pp. 115–116: weak convergence of Markov kernels and
Theorem 1.15.4.

## Main declarations

* `KernelWeakConv ν κ l κ'`: weak convergence of Markov kernels `κα ⇝ κ'` from `(Ω, 𝒜₀)` into
  `D` (p. 115): `∫∫ f(x) κα(dx | ω) Z(ω) dP(ω) → ∫∫ f(x) κ'(dx | ω) Z(ω) dP(ω)` for every
  `f ∈ C_b(D)` and every bounded `𝒜₀`-measurable `Z`.
* `integral_mul_eq_of_compProd`: for a kernel `κ` disintegrating a measure `ρ` on
  `(Ω × D, 𝒜₀ ⊗ ℬ)` with `Ω`-marginal `P|_{𝒜₀}`,
  `∫ Z(ω) f(x) dρ = ∫ (∫ f dκ(ω)) Z(ω) dP`.
* `stableConv_iff_kernelWeakConv`: **Theorem 1.15.4** (p. 116) in a general form: for
  measurable maps `Xα` (for a σ-field on `D` containing the open sets), any kernels `κα` with
  `P|_{𝒜₀} ⊗ κα = law of (ω, Xα(ω))` (regular conditional
  distributions of `Xα` given `𝒜₀`) and any kernel `κ'` disintegrating the limit
  (`P|_{𝒜₀} ⊗ κ' = law of (ω, x)` under `L`), `Xα` converges `𝒜₀`-stably to `L` if and only if
  `κα ⇝ κ'`. `D` is any topological space whose σ-field contains the open sets
  (`OpensMeasurableSpace`); no further topological assumption.
* `exists_isMarkovKernel_trim_compProd`, `map_fst_map_prodMk_eq_trim`: for a standard Borel `D`
  (e.g. Polish, the book's assumption) such kernels exist (Mathlib's `Measure.condKernel`).
* `exists_kernels_stableConv_iff_kernelWeakConv`: **Theorem 1.15.4** for a standard Borel `D`,
  with these conditional kernels.
* `KernelWeakConvFull`, `kernelWeakConv_trim_iff`: the book's definition of weak convergence of
  Markov kernels (all bounded `𝒜`-measurable test variables, p. 115) and its equivalence with
  `KernelWeakConv` (the remark on p. 116), through the tower property
  (`exists_trim_testVariable`); `stableConv_iff_kernelWeakConvFull`: **Theorem 1.15.4** with the
  book's definition.

## Conventions and deviations (the library's own)

* The book's limit kernel is the conditional law `P^{X | D × 𝒜₀}` of the coordinate
  `X(x, ω) = x` on `(D × Ω, ℬ × 𝒜, L)`. Here the limit `L` lives on `ℬ ⊗ 𝒜₀` (as in the library's
  `StableConv`), and its conditional law given the `Ω` coordinate is a kernel `κ'` with
  `P|_{𝒜₀} ⊗ κ' = L ∘ swap⁻¹`; the book shows (p. 116) that its kernel is such a version.
* Weak convergence of kernels is defined with `𝒜₀`-measurable test variables `Z` and integrals
  over `P|_{𝒜₀}` (`μ.trim hm`). The book defines it with all bounded `𝒜`-measurable `Z` and notes
  that `𝒜₀`-measurable `Z` give an equivalent definition when the kernels are `𝒜₀`-measurable;
  that equivalence is `kernelWeakConv_trim_iff` (for Markov kernels).
* `D` is any topological space with a σ-field containing the open sets in the general form;
  standard Borel (and nonempty) in the book's form.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

section Kernels

variable {ι Ω D : Type*} [TopologicalSpace D] [MeasurableSpace D]

/-- **Weak convergence of Markov kernels** (p. 115): kernels `κα` from `(Ω, m₀)` into `D`
converge weakly to `κ'` (relative to the measure `ν` on `(Ω, m₀)`) if
`∫ (∫ f dκα(ω)) Z(ω) dν(ω) → ∫ (∫ f dκ'(ω)) Z(ω) dν(ω)` for every `f ∈ C_b(D)` and every bounded
`m₀`-measurable `Z`. -/
def KernelWeakConv {m₀ : MeasurableSpace Ω} (ν : Measure[m₀] Ω) (κ : ι → Kernel[m₀] Ω D)
    (l : Filter ι) (κ' : Kernel[m₀] Ω D) : Prop :=
  ∀ (f : D →ᵇ ℝ) (Z : Ω → ℝ), Measurable[m₀] Z → IsBoundedMap Z →
    Tendsto (fun i => ∫ ω, (∫ x, f x ∂(κ i ω)) * Z ω ∂ν) l
      (𝓝 (∫ ω, (∫ x, f x ∂(κ' ω)) * Z ω ∂ν))

end Kernels

section Theorem1154

variable {ι Ω D : Type*} [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ι → Ω → D} {l : Filter ι}

/-- **Integrals against a disintegrated measure** (the computation in the proof of
Theorem 1.15.4, p. 116): if `P|_{m₀} ⊗ κ = ρ` for a finite measure `ρ` on `(Ω × D, m₀ ⊗ ℬ)`,
then `∫ Z(ω) f(x) dρ(ω, x) = ∫ (∫ f dκ(ω)) Z(ω) dP` for `f ∈ C_b(D)` and bounded
`m₀`-measurable `Z`. -/
theorem integral_mul_eq_of_compProd (hm : m₀ ≤ mΩ) {κ : Kernel[m₀] Ω D} [IsSFiniteKernel κ]
    {ρ : Measure[@Prod.instMeasurableSpace Ω D m₀ _] (Ω × D)} [IsFiniteMeasure ρ]
    (h : μ.trim hm ⊗ₘ κ = ρ) (f : D →ᵇ ℝ) {Z : Ω → ℝ} (hZ : Measurable[m₀] Z)
    (hZb : IsBoundedMap Z) :
    ∫ p, Z p.1 * f p.2 ∂ρ = ∫ ω, (∫ x, f x ∂(κ ω)) * Z ω ∂(μ.trim hm) := by
  let _ : MeasurableSpace Ω := m₀
  obtain ⟨C, hC⟩ := hZb
  have hg : Measurable fun p : Ω × D => Z p.1 * f p.2 :=
    (hZ.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)
  have hgi : Integrable (fun p : Ω × D => Z p.1 * f p.2) ρ :=
    Integrable.of_bound hg.aestronglyMeasurable (C * ‖f‖) (ae_of_all _ fun p => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hC p.1) (f.norm_coe_le_norm _) (norm_nonneg _)
        ((abs_nonneg _).trans (hC p.1)))
  rw [← h] at hgi ⊢
  rw [Measure.integral_compProd hgi]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [integral_const_mul, mul_comm]

/-- **Theorem 1.15.4** (p. 116), general form: let `Xα : Ω → D` be measurable, let `κα` be
regular conditional distributions of `Xα` given `m₀` (`P|_{m₀} ⊗ κα` is the law of
`(ω, Xα(ω))` on `m₀ ⊗ ℬ`), and let `κ'` disintegrate a finite measure `L` on `ℬ ⊗ m₀`
(`P|_{m₀} ⊗ κ'` is the law of `(ω, x)` under `L`). Then `Xα` converges `m₀`-stably to `L` if and
only if `κα ⇝ κ'` weakly as Markov kernels. -/
theorem stableConv_iff_kernelWeakConv (hm : m₀ ≤ mΩ) (hX : ∀ i, Measurable (X i))
    {L : Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω)} [IsFiniteMeasure L]
    (κ : ι → Kernel[m₀] Ω D) [∀ i, IsSFiniteKernel (κ i)]
    (hκ : ∀ i, μ.trim hm ⊗ₘ κ i = @Measure.map Ω (Ω × D) mΩ
      (@Prod.instMeasurableSpace Ω D m₀ _) (fun ω => (ω, X i ω)) μ)
    (κ' : Kernel[m₀] Ω D) [IsSFiniteKernel κ']
    (hκ' : μ.trim hm ⊗ₘ κ' = @Measure.map (D × Ω) (Ω × D)
      (@Prod.instMeasurableSpace D Ω _ m₀) (@Prod.instMeasurableSpace Ω D m₀ _) Prod.swap L) :
    StableConv μ m₀ X l L ↔ KernelWeakConv (μ.trim hm) κ l κ' := by
  have hpair : ∀ i, @Measurable Ω (Ω × D) mΩ (@Prod.instMeasurableSpace Ω D m₀ _)
      fun ω => (ω, X i ω) := fun i =>
    (measurable_id.mono hm le_rfl : @Measurable Ω Ω mΩ m₀ id).prodMk (hX i)
  have hswap : @Measurable (D × Ω) (Ω × D) (@Prod.instMeasurableSpace D Ω _ m₀)
      (@Prod.instMeasurableSpace Ω D m₀ _) Prod.swap := by
    let _ : MeasurableSpace Ω := m₀
    exact measurable_swap
  have keyX : ∀ (f : D →ᵇ ℝ) (Z : Ω → ℝ), Measurable[m₀] Z → IsBoundedMap Z → ∀ i,
      outerExp μ (fun ω => f (X i ω) * Z ω) =
        ∫ ω, (∫ x, f x ∂(κ i ω)) * Z ω ∂(μ.trim hm) := by
    intro f Z hZ hZb i
    obtain ⟨C, hC⟩ := hZb
    have hb : IsBoundedMap fun ω => f (X i ω) * Z ω := ⟨‖f‖ * C, fun ω => by
      rw [abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (X i ω)) (hC ω)
        (abs_nonneg _) (norm_nonneg _)⟩
    rw [outerExp_eq_integral hb
      ((f.continuous.measurable.comp (hX i)).mul (hZ.mono hm le_rfl))]
    have : IsFiniteMeasure (@Measure.map Ω (Ω × D) mΩ (@Prod.instMeasurableSpace Ω D m₀ _)
        (fun ω => (ω, X i ω)) μ) := by
      let _ : MeasurableSpace Ω := m₀
      infer_instance
    rw [← integral_mul_eq_of_compProd hm (hκ i) f hZ ⟨C, hC⟩]
    have hg : @Measurable (Ω × D) ℝ (@Prod.instMeasurableSpace Ω D m₀ _) _
        fun p : Ω × D => Z p.1 * f p.2 := by
      let _ : MeasurableSpace Ω := m₀
      exact (hZ.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)
    have e : ∫ p, Z p.1 * f p.2 ∂(@Measure.map Ω (Ω × D) mΩ
        (@Prod.instMeasurableSpace Ω D m₀ _) (fun ω => (ω, X i ω)) μ) =
        ∫ ω, Z ω * f (X i ω) ∂μ := by
      let _ : MeasurableSpace (Ω × D) := @Prod.instMeasurableSpace Ω D m₀ _
      exact integral_map (μ := μ) (hpair i).aemeasurable hg.aestronglyMeasurable
    rw [e]
    simp only [mul_comm]
  have keyL : ∀ (f : D →ᵇ ℝ) (Z : Ω → ℝ), Measurable[m₀] Z → IsBoundedMap Z →
      ∫ p, f p.1 * Z p.2 ∂L = ∫ ω, (∫ x, f x ∂(κ' ω)) * Z ω ∂(μ.trim hm) := by
    intro f Z hZ hZb
    have : IsFiniteMeasure (@Measure.map (D × Ω) (Ω × D) (@Prod.instMeasurableSpace D Ω _ m₀)
        (@Prod.instMeasurableSpace Ω D m₀ _) Prod.swap L) := by
      let _ : MeasurableSpace Ω := m₀
      infer_instance
    rw [← integral_mul_eq_of_compProd hm hκ' f hZ hZb]
    have hg : @Measurable (Ω × D) ℝ (@Prod.instMeasurableSpace Ω D m₀ _) _
        fun p : Ω × D => Z p.1 * f p.2 := by
      let _ : MeasurableSpace Ω := m₀
      exact (hZ.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)
    have e : ∫ p, Z p.1 * f p.2 ∂(@Measure.map (D × Ω) (Ω × D)
        (@Prod.instMeasurableSpace D Ω _ m₀) (@Prod.instMeasurableSpace Ω D m₀ _) Prod.swap L) =
        ∫ q, Z q.2 * f q.1 ∂L := by
      let _ : MeasurableSpace (Ω × D) := @Prod.instMeasurableSpace Ω D m₀ _
      let _ : MeasurableSpace (D × Ω) := @Prod.instMeasurableSpace D Ω _ m₀
      exact integral_map (μ := L) hswap.aemeasurable hg.aestronglyMeasurable
    rw [e]
    simp only [mul_comm]
  constructor
  · intro h f Z hZ hZb
    rw [← keyL f Z hZ hZb]
    exact (h f Z hZ hZb).congr (keyX f Z hZ hZb)
  · intro h f Z hZ hZb
    rw [keyL f Z hZ hZb]
    exact (h f Z hZ hZb).congr fun i => (keyX f Z hZ hZb i).symm

end Theorem1154

section Existence

variable {ι Ω D : Type*} [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  [StandardBorelSpace D] [Nonempty D]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [TopologicalSpace D] [OpensMeasurableSpace D] [IsProbabilityMeasure μ] in
/-- **Disintegration** (p. 115): a finite measure `ρ` on `(Ω × D, m₀ ⊗ ℬ)` with `Ω`-marginal
`P|_{m₀}` is `P|_{m₀} ⊗ κ` for a Markov kernel `κ` from `(Ω, m₀)` into a standard Borel `D`
(Mathlib's `Measure.condKernel`). -/
theorem exists_isMarkovKernel_trim_compProd (hm : m₀ ≤ mΩ)
    (ρ : Measure[@Prod.instMeasurableSpace Ω D m₀ _] (Ω × D)) [IsFiniteMeasure ρ]
    (hρ : @Measure.map (Ω × D) Ω (@Prod.instMeasurableSpace Ω D m₀ _) m₀ Prod.fst ρ =
      μ.trim hm) :
    ∃ κ : Kernel[m₀] Ω D, IsMarkovKernel κ ∧ μ.trim hm ⊗ₘ κ = ρ := by
  let _ : MeasurableSpace Ω := m₀
  refine ⟨ρ.condKernel, inferInstance, ?_⟩
  have : ρ.fst = μ.trim hm := hρ
  rw [← this]
  exact ρ.disintegrate ρ.condKernel

omit [TopologicalSpace D] [OpensMeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
  [IsProbabilityMeasure μ] in
/-- The `Ω`-marginal of the law of `(ω, X(ω))` on `m₀ ⊗ ℬ` is `P|_{m₀}`. -/
theorem map_fst_map_prodMk_eq_trim (hm : m₀ ≤ mΩ) {X : Ω → D} (hX : Measurable X) :
    @Measure.map (Ω × D) Ω (@Prod.instMeasurableSpace Ω D m₀ _) m₀ Prod.fst
      (@Measure.map Ω (Ω × D) mΩ (@Prod.instMeasurableSpace Ω D m₀ _) (fun ω => (ω, X ω)) μ) =
      μ.trim hm := by
  have hpair : @Measurable Ω (Ω × D) mΩ (@Prod.instMeasurableSpace Ω D m₀ _)
      fun ω => (ω, X ω) :=
    (measurable_id.mono hm le_rfl : @Measurable Ω Ω mΩ m₀ id).prodMk hX
  have hfst : @Measurable (Ω × D) Ω (@Prod.instMeasurableSpace Ω D m₀ _) m₀ Prod.fst := by
    let _ : MeasurableSpace Ω := m₀
    exact measurable_fst
  refine @Measure.ext Ω m₀ _ _ fun A hA => ?_
  rw [@Measure.map_apply _ _ (@Prod.instMeasurableSpace Ω D m₀ _) m₀ _ _ hfst _ hA,
    @Measure.map_apply _ _ mΩ (@Prod.instMeasurableSpace Ω D m₀ _) _ _ hpair _ (hfst hA),
    trim_measurableSet_eq hm hA]
  rfl

/-- **Theorem 1.15.4** (p. 116), with existence of the kernels: for measurable maps `Xα` into a
standard
Borel space `D` (for instance a Polish space) and a finite limit `L` on `ℬ ⊗ m₀` with
`Ω`-marginal `P|_{m₀}`, regular conditional distributions `κα` of `Xα` given `m₀` and a
disintegration `κ'` of `L` exist, and for them `Xα` converges `m₀`-stably to `L` if and only if
`κα ⇝ κ'`. (By `stableConv_iff_kernelWeakConv` the equivalence holds for every choice of such
versions.) -/
theorem exists_kernels_stableConv_iff_kernelWeakConv (hm : m₀ ≤ mΩ) {X : ι → Ω → D}
    (hX : ∀ i, Measurable (X i)) {l : Filter ι}
    {L : Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω)} [IsFiniteMeasure L]
    (hL : @Measure.map (D × Ω) Ω (@Prod.instMeasurableSpace D Ω _ m₀) m₀ Prod.snd L =
      μ.trim hm) :
    ∃ (κ : ι → Kernel[m₀] Ω D) (κ' : Kernel[m₀] Ω D), (∀ i, IsMarkovKernel (κ i)) ∧
      IsMarkovKernel κ' ∧
      (∀ i, μ.trim hm ⊗ₘ κ i = @Measure.map Ω (Ω × D) mΩ
        (@Prod.instMeasurableSpace Ω D m₀ _) (fun ω => (ω, X i ω)) μ) ∧
      μ.trim hm ⊗ₘ κ' = @Measure.map (D × Ω) (Ω × D)
        (@Prod.instMeasurableSpace D Ω _ m₀) (@Prod.instMeasurableSpace Ω D m₀ _) Prod.swap L ∧
      (StableConv μ m₀ X l L ↔ KernelWeakConv (μ.trim hm) κ l κ') := by
  have hfinX : ∀ i, IsFiniteMeasure (@Measure.map Ω (Ω × D) mΩ
      (@Prod.instMeasurableSpace Ω D m₀ _) (fun ω => (ω, X i ω)) μ) := fun i => by
    let _ : MeasurableSpace Ω := m₀
    infer_instance
  have hfinL : IsFiniteMeasure (@Measure.map (D × Ω) (Ω × D)
      (@Prod.instMeasurableSpace D Ω _ m₀) (@Prod.instMeasurableSpace Ω D m₀ _) Prod.swap L) := by
    let _ : MeasurableSpace Ω := m₀
    infer_instance
  have hκ := fun i => exists_isMarkovKernel_trim_compProd (μ := μ) hm _
    (map_fst_map_prodMk_eq_trim hm (hX i))
  choose κ hκm hκe using hκ
  obtain ⟨κ', hκ'm, hκ'e⟩ := exists_isMarkovKernel_trim_compProd (μ := μ) hm _ (by
    let _ : MeasurableSpace Ω := m₀
    rw [Measure.map_map measurable_fst measurable_swap]
    exact hL)
  have : ∀ i, IsSFiniteKernel (κ i) := fun i => by have := hκm i; infer_instance
  have : IsSFiniteKernel κ' := by have := hκ'm; infer_instance
  exact ⟨κ, κ', hκm, hκ'm, hκe, hκ'e, stableConv_iff_kernelWeakConv hm hX κ hκe κ' hκ'e⟩

end Existence

/-! ### Test variables measurable for the full σ-field -/

section FullTestVariables

variable {ι Ω D : Type*} [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Weak convergence of Markov kernels** in the book's form (p. 115): the test variables `Z`
range over all bounded `𝒜`-measurable maps and the integrals are taken under `P` on `𝒜`.
`kernelWeakConv_trim_iff` shows that this agrees with `KernelWeakConv` (`𝒜₀`-measurable `Z`,
integrals under `P|_{𝒜₀}`) for Markov kernels from `(Ω, 𝒜₀)`, as remarked on p. 116. -/
def KernelWeakConvFull (ν : Measure Ω) (κ : ι → Kernel[m₀] Ω D) (l : Filter ι)
    (κ' : Kernel[m₀] Ω D) : Prop :=
  ∀ (f : D →ᵇ ℝ) (Z : Ω → ℝ), Measurable Z → IsBoundedMap Z →
    Tendsto (fun i => ∫ ω, (∫ x, f x ∂(κ i ω)) * Z ω ∂ν) l
      (𝓝 (∫ ω, (∫ x, f x ∂(κ' ω)) * Z ω ∂ν))

omit [OpensMeasurableSpace D] mΩ in
/-- For a Markov kernel `K` from `(Ω, m₀)`, `ω ↦ ∫ f dK(ω)` is `m₀`-measurable and bounded. -/
theorem stronglyMeasurable_integral_kernel_and_bounded [OpensMeasurableSpace D]
    (K : Kernel[m₀] Ω D) [IsMarkovKernel K] (f : D →ᵇ ℝ) :
    StronglyMeasurable[m₀] (fun ω => ∫ x, f x ∂(K ω)) ∧
      IsBoundedMap fun ω => ∫ x, f x ∂(K ω) := by
  refine ⟨f.continuous.stronglyMeasurable.integral_kernel, ‖f‖, fun ω => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := K ω) (C := ‖f‖)
    (ae_of_all _ fun x => f.norm_coe_le_norm x)
  have h1 : (K ω).real univ = 1 := by simp [measureReal_def]
  rwa [h1, mul_one, Real.norm_eq_abs] at this

omit [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D] in
/-- **The tower property for test variables** (p. 116): for a bounded `𝒜`-measurable `Z` there
is a bounded `m₀`-measurable `Z'` (a version of `E(Z | m₀)`) with
`∫ g Z dP = ∫ g Z' dP|_{m₀}` for every bounded `m₀`-measurable `g`. -/
theorem exists_trim_testVariable (hm : m₀ ≤ mΩ) {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZb : IsBoundedMap Z) :
    ∃ Z' : Ω → ℝ, Measurable[m₀] Z' ∧ IsBoundedMap Z' ∧
      ∀ g : Ω → ℝ, StronglyMeasurable[m₀] g → IsBoundedMap g →
        ∫ ω, g ω * Z ω ∂μ = ∫ ω, g ω * Z' ω ∂(μ.trim hm) := by
  obtain ⟨C, hC⟩ := hZb
  set R := max C 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  let Z' : Ω → ℝ := fun ω => max (-R) (min ((μ[Z | m₀]) ω) R)
  have hce : StronglyMeasurable[m₀] (μ[Z | m₀]) := stronglyMeasurable_condExp
  have hZ'm : Measurable[m₀] Z' := by
    let _ : MeasurableSpace Ω := m₀
    exact measurable_const.max (hce.measurable.min measurable_const)
  have hbd : ∀ᵐ ω ∂μ, |(μ[Z | m₀]) ω| ≤ R :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ fun ω => (hC ω).trans (le_max_left _ _))
  have hZ'eq : ∀ᵐ ω ∂μ, (μ[Z | m₀]) ω = Z' ω := hbd.mono fun ω h => by
    rw [abs_le] at h
    simp only [Z']
    rw [min_eq_left h.2, max_eq_right h.1]
  refine ⟨Z', hZ'm, ⟨R, fun ω => abs_le.2 ⟨le_max_left _ _,
    max_le (by linarith) (min_le_right _ _)⟩⟩, fun g hg hgb => ?_⟩
  obtain ⟨G, hG⟩ := hgb
  have hZi : Integrable Z μ := Integrable.of_bound hZ.aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
  have hgZi : Integrable (g * Z) μ :=
    Integrable.of_bound ((hg.mono hm).measurable.mul hZ).aestronglyMeasurable (G * C)
      (ae_of_all _ fun ω => by
        rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (hG ω) (hC ω) (abs_nonneg _) ((abs_nonneg _).trans (hG ω)))
  have hgZ'm : StronglyMeasurable[m₀] fun ω => g ω * Z' ω := by
    let _ : MeasurableSpace Ω := m₀
    exact hg.mul hZ'm.stronglyMeasurable
  calc ∫ ω, g ω * Z ω ∂μ = ∫ ω, (g * Z) ω ∂μ := rfl
    _ = ∫ ω, (μ[g * Z | m₀]) ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, g ω * Z' ω ∂μ := integral_congr_ae
        ((condExp_mul_of_stronglyMeasurable_left hg hgZi hZi).trans
          (hZ'eq.mono fun ω h => by simp only [Pi.mul_apply, h]))
    _ = ∫ ω, g ω * Z' ω ∂(μ.trim hm) := integral_trim hm hgZ'm

/-- **The two definitions of weak convergence of Markov kernels agree** (p. 115; the remark on
p. 116): for Markov kernels from `(Ω, m₀)`, testing with bounded `m₀`-measurable `Z` under
`P|_{m₀}` (`KernelWeakConv`) is equivalent to testing with all bounded `𝒜`-measurable `Z` under
`P` (`KernelWeakConvFull`, the book's definition). -/
theorem kernelWeakConv_trim_iff (hm : m₀ ≤ mΩ) (κ : ι → Kernel[m₀] Ω D)
    [∀ i, IsMarkovKernel (κ i)] (κ' : Kernel[m₀] Ω D) [IsMarkovKernel κ'] {l : Filter ι} :
    KernelWeakConv (μ.trim hm) κ l κ' ↔ KernelWeakConvFull μ κ l κ' := by
  constructor
  · intro h f Z hZ hZb
    obtain ⟨Z', hZ'm, hZ'b, hZ'⟩ := exists_trim_testVariable (μ := μ) hm hZ hZb
    have hi := fun i => stronglyMeasurable_integral_kernel_and_bounded (κ i) f
    have h' := stronglyMeasurable_integral_kernel_and_bounded κ' f
    rw [hZ' _ h'.1 h'.2]
    exact (h f Z' hZ'm hZ'b).congr fun i => (hZ' _ (hi i).1 (hi i).2).symm
  · intro h f Z hZ hZb
    have key : ∀ (K : Kernel[m₀] Ω D) [IsMarkovKernel K],
        ∫ ω, (∫ x, f x ∂(K ω)) * Z ω ∂μ = ∫ ω, (∫ x, f x ∂(K ω)) * Z ω ∂(μ.trim hm) := by
      intro K _
      refine integral_trim hm ?_
      let _ : MeasurableSpace Ω := m₀
      exact (stronglyMeasurable_integral_kernel_and_bounded K f).1.mul hZ.stronglyMeasurable
    rw [← key κ']
    exact (h f Z (hZ.mono hm le_rfl) hZb).congr fun i => key (κ i)

/-- **Theorem 1.15.4** (p. 116) with the book's definition of weak convergence of Markov kernels
(all bounded `𝒜`-measurable test variables): under the hypotheses of
`stableConv_iff_kernelWeakConv`, with Markov kernels, `Xα` converges `m₀`-stably to `L` if and
only if `κα ⇝ κ'` in the sense of `KernelWeakConvFull`. -/
theorem stableConv_iff_kernelWeakConvFull (hm : m₀ ≤ mΩ) {X : ι → Ω → D}
    (hX : ∀ i, Measurable (X i)) {l : Filter ι}
    {L : Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω)} [IsFiniteMeasure L]
    (κ : ι → Kernel[m₀] Ω D) [∀ i, IsMarkovKernel (κ i)]
    (hκ : ∀ i, μ.trim hm ⊗ₘ κ i = @Measure.map Ω (Ω × D) mΩ
      (@Prod.instMeasurableSpace Ω D m₀ _) (fun ω => (ω, X i ω)) μ)
    (κ' : Kernel[m₀] Ω D) [IsMarkovKernel κ']
    (hκ' : μ.trim hm ⊗ₘ κ' = @Measure.map (D × Ω) (Ω × D)
      (@Prod.instMeasurableSpace D Ω _ m₀) (@Prod.instMeasurableSpace Ω D m₀ _) Prod.swap L) :
    StableConv μ m₀ X l L ↔ KernelWeakConvFull μ κ l κ' := by
  have : ∀ i, IsSFiniteKernel (κ i) := fun i => inferInstance
  exact (stableConv_iff_kernelWeakConv hm hX κ hκ κ' hκ').trans (kernelWeakConv_trim_iff hm κ κ')

end FullTestVariables

end EmpiricalProcess
