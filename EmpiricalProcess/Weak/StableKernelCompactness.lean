/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.StableTightness
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Problem 1.15.4: sequential compactness of Markov kernels

van der Vaart and Wellner (2023), Problem 1.15.4 (pp. 119–120): a sequence of Markov kernels
`κₙ` from a probability space `(Ω, 𝒜, ν)` into a Polish space `D` whose averaged laws
`∫ κₙ(· | ω) dν(ω)` are uniformly tight has a subsequence that converges weakly (as Markov
kernels, p. 115) to a Markov kernel. The book poses this as an exercise with a hint and refers to
Häusler and Luschgy (2015), *Stable Convergence and Stable Limit Theorems*, Theorem 2.7. With it,
the hypothesis `MarkovKernelSeqCompact` of Theorem 1.15.5, (iii) ⇒ (i) (p. 117), is discharged.

## Proof

The σ-field of `Ω` is arbitrary (not countably generated), so the kernels are first transported
to a Polish space. Fix a countable π-system `{B_F}` generating the Borel sets of `D` (finite
intersections of a countable generating sequence) and put
`Φ(ω) = (κₙ(ω)(B_F))_{n, F} ∈ ℝ^{ℕ × Finset ℕ}`. Every `κₙ` is measurable for the σ-field
`σ(Φ)`. The measures `ρₙ = (ν ⊗ κₙ) ∘ (Φ × id)⁻¹` on the Polish space `ℝ^{ℕ × Finset ℕ} × D`
have the fixed first marginal `ν ∘ Φ⁻¹` and tight second marginals, so they are tight, and
Prohorov's theorem gives a weakly convergent subsequence `ρ_{φ(k)} → ρ`. The first marginal of
`ρ` is `ν ∘ Φ⁻¹`; disintegrating `ρ = (ν ∘ Φ⁻¹) ⊗ η` gives the limit kernel `κ'(ω) = η(Φ(ω))`.
To identify the limit, a bounded `𝒜`-measurable test variable `Z` is replaced by a bounded
version `w(Φ)` of `E(Z | σ(Φ))` (all integrands `∫ f dκₙ` are `σ(Φ)`-measurable), and `w` is
approximated in `L¹(ν ∘ Φ⁻¹)` by bounded continuous functions `c`; for those,
`∫ c(y) f(x) dρ_{φ(k)} → ∫ c(y) f(x) dρ` is weak convergence, and the approximation error is
uniform in `k` because all the first marginals coincide.

## Main declarations

* `markovKernelSeqCompact`: **Problem 1.15.4**: `MarkovKernelSeqCompact ν D` for every
  probability measure `ν` on any measurable space and every Polish `D`.
* `exists_stableConv_of_asymptoticallyTight`: **Theorem 1.15.5, (iii) ⇒ (i)** (p. 117) for
  Borel measurable maps into a complete separable metric space, now without the hypothesis
  `MarkovKernelSeqCompact`.

## Deviations

* `D` is Polish, a stronger assumption than the book's metric space `D` of §1.15 (the cited
  theorem of Häusler and Luschgy is for Polish spaces; the proof uses Prohorov's theorem on a
  Polish product and disintegration, which needs a standard Borel `D`). The source σ-field and
  the probability measure `ν` are arbitrary.
* The conclusion is the book's (a convergent subsequence, in the sense of Problem 1.15.3 (i));
  only the hint's compactness of Markov kernels for the weak topology, which is not used, is
  not stated as a topological statement.
* In Theorem 1.15.5 the maps `Xₙ` are Borel measurable (as in
  `exists_stableConv_of_tendsto_outerExp_indicator`); the reduction of arbitrary maps, which
  needs asymptotic measurability in addition, is `exists_stableConv_of_asymptoticallyMeasurable`
  in `Weak.StableArbitraryMaps`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

/-! ### A countable generating π-system -/

section PiSystem

variable {α : Type*}

/-- The finite intersections `⋂_{i ∈ F} tᵢ` (`F` a finite set of indices) of a sequence of sets
form a π-system. -/
theorem isPiSystem_range_biInter_finset (t : ℕ → Set α) :
    IsPiSystem (range fun F : Finset ℕ => ⋂ i ∈ F, t i) := by
  classical
  rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ _
  refine ⟨F ∪ G, ?_⟩
  ext x
  simp only [mem_iInter, mem_inter_iff, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨h₁, h₂⟩ i (hi | hi)
    exacts [h₁ i hi, h₂ i hi]

/-- The finite intersections of a sequence of sets generate the same σ-field as the sequence. -/
theorem generateFrom_range_biInter_finset (t : ℕ → Set α) :
    MeasurableSpace.generateFrom (range fun F : Finset ℕ => ⋂ i ∈ F, t i) =
      MeasurableSpace.generateFrom (range t) := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨F, rfl⟩
    let _ : MeasurableSpace α := MeasurableSpace.generateFrom (range t)
    exact Finset.measurableSet_biInter F fun i _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨i, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨i, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨{i}, by simp⟩

end PiSystem

/-! ### An approximation estimate -/

section Pairing

variable {Y D : Type*} [MeasurableSpace Y] [TopologicalSpace D] [MeasurableSpace D]
  [OpensMeasurableSpace D]

/-- `|∫ w(y) f(x) dσ - ∫ c(y) f(x) dσ| ≤ ‖f‖ ∫ |w - c| dσ₁`, where `σ₁` is the first marginal
of the finite measure `σ` on `Y × D`, for bounded measurable `w`, `c` and `f ∈ C_b(D)`. -/
theorem abs_integral_mul_sub_le (σ : Measure (Y × D)) [IsFiniteMeasure σ] (f : D →ᵇ ℝ)
    {w c : Y → ℝ} (hw : Measurable w) (hc : Measurable c) {Cw Cc : ℝ}
    (hwC : ∀ y, |w y| ≤ Cw) (hcC : ∀ y, |c y| ≤ Cc) :
    |∫ p, w p.1 * f p.2 ∂σ - ∫ p, c p.1 * f p.2 ∂σ| ≤
      ‖f‖ * ∫ y, |w y - c y| ∂(σ.map Prod.fst) := by
  have hf : ∀ x, |f x| ≤ ‖f‖ := fun x => by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  have hfm : Measurable fun p : Y × D => f p.2 := f.continuous.measurable.comp measurable_snd
  have hint : ∀ {u : Y → ℝ} {C : ℝ}, Measurable u → (∀ y, |u y| ≤ C) →
      Integrable (fun p : Y × D => u p.1 * f p.2) σ := by
    intro u C hu huC
    refine Integrable.of_bound ((hu.comp measurable_fst).mul hfm).aestronglyMeasurable
      (C * ‖f‖) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (huC _) (hf _) (abs_nonneg _) ((abs_nonneg _).trans (huC p.1))
  have hdm : Measurable fun y => |w y - c y| := continuous_abs.measurable.comp (hw.sub hc)
  have hdb : ∀ y, |w y - c y| ≤ Cw + Cc := fun y =>
    (abs_sub _ _).trans (add_le_add (hwC y) (hcC y))
  rw [← integral_sub (hint hw hwC) (hint hc hcC)]
  calc |∫ p, (w p.1 * f p.2 - c p.1 * f p.2) ∂σ|
      ≤ ∫ p, |w p.1 * f p.2 - c p.1 * f p.2| ∂σ := abs_integral_le_integral_abs
    _ ≤ ∫ p, ‖f‖ * |w p.1 - c p.1| ∂σ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun p => abs_nonneg _) ?_
          (ae_of_all _ fun p => ?_)
        · refine Integrable.of_bound
            ((hdm.comp measurable_fst).const_mul _).aestronglyMeasurable
            (‖f‖ * (Cw + Cc)) (ae_of_all _ fun p => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_norm]
          exact mul_le_mul_of_nonneg_left (hdb p.1) (norm_nonneg _)
        · change |w p.1 * f p.2 - c p.1 * f p.2| ≤ ‖f‖ * |w p.1 - c p.1|
          rw [← sub_mul, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
    _ = ‖f‖ * ∫ p, |w p.1 - c p.1| ∂σ := integral_const_mul _ _
    _ = ‖f‖ * ∫ y, |w y - c y| ∂(σ.map Prod.fst) := by
        rw [integral_map measurable_fst.aemeasurable hdm.aestronglyMeasurable]

end Pairing

/-! ### Problem 1.15.4 -/

section Compactness

variable {Ω D : Type*} [mΩ : MeasurableSpace Ω] [TopologicalSpace D] [PolishSpace D]
  [MeasurableSpace D] [BorelSpace D]

private lemma integral_disintegrated {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (R : Measure (U × V)) [IsFiniteMeasure R] (η : Kernel U V) [IsMarkovKernel η]
    (h : R.fst ⊗ₘ η = R) (g : U × V → ℝ) (hg : Integrable g R) :
    (∫ y, ∫ x, g (y, x) ∂(η y) ∂R.fst) = ∫ p, g p ∂R := by
  have hi : Integrable g (R.fst ⊗ₘ η) := by rw [h]; exact hg
  exact (Measure.integral_compProd hi).symm.trans (by rw [h])

/-- **Problem 1.15.4** (pp. 119–120; Häusler and Luschgy (2015), Theorem 2.7): for a probability
measure `ν` on an arbitrary measurable space `Ω` and a Polish space `D`, every sequence of Markov
kernels from `Ω` into `D` whose averaged laws `∫ κₙ(ω) dν(ω)` form a tight set has a subsequence
converging weakly, in the sense of `KernelWeakConv` (p. 115), to a Markov kernel. The limit
kernel is `ω ↦ η(Φ(ω))`, where `Φ` transports the kernels to a Polish space and `η` disintegrates
a Prohorov limit of the transported joint laws (see the module docstring). -/
theorem markovKernelSeqCompact (ν : Measure Ω) [IsProbabilityMeasure ν] :
    MarkovKernelSeqCompact ν D := by
  classical
  intro κ hκ htight
  have : ∀ n, IsMarkovKernel (κ n) := hκ
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure ν
  have : Nonempty D := nonempty_of_isProbabilityMeasure (κ 0 ω₀)
  -- a countable generating π-system of `D` and the transport map `Φ`
  set t : ℕ → Set D := MeasurableSpace.natGeneratingSequence D with ht
  set B : Finset ℕ → Set D := fun F => ⋂ i ∈ F, t i with hB
  have hBm : ∀ F, MeasurableSet (B F) := fun F =>
    Finset.measurableSet_biInter F fun i _ => MeasurableSpace.measurableSet_natGeneratingSequence i
  have hgen : ‹MeasurableSpace D› = MeasurableSpace.generateFrom (range B) := by
    rw [hB, generateFrom_range_biInter_finset, ht,
      MeasurableSpace.generateFrom_natGeneratingSequence]
  have hpi : IsPiSystem (range B) := isPiSystem_range_biInter_finset t
  let Y := ℕ × Finset ℕ → ℝ
  let Φ : Ω → Y := fun ω p => (κ p.1 ω (B p.2)).toReal
  have hΦ : Measurable Φ :=
    measurable_pi_iff.2 fun p => (Kernel.measurable_coe (κ p.1) (hBm p.2)).ennreal_toReal
  have hm' : MeasurableSpace.comap Φ inferInstance ≤ mΩ := hΦ.comap_le
  have hΦ' : Measurable[MeasurableSpace.comap Φ inferInstance] Φ := comap_measurable Φ
  have hκm' : ∀ n, Measurable[MeasurableSpace.comap Φ inferInstance] (fun ω => κ n ω) :=
      fun n => by
    have hp : ∀ ω, IsProbabilityMeasure (κ n ω) := fun ω => (hκ n).isProbabilityMeasure ω
    let _ : MeasurableSpace Ω := MeasurableSpace.comap Φ inferInstance
    refine @Measurable.measure_of_isPiSystem_of_isProbabilityMeasure _ _ _ _ _ hp _ hgen hpi ?_
    rintro _ ⟨F, rfl⟩
    have e : (fun ω => κ n ω (B F)) = fun ω => ENNReal.ofReal (Φ ω (n, F)) := by
      funext ω
      simp only [Φ, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [e]
    exact ENNReal.measurable_ofReal.comp ((measurable_pi_apply (n, F)).comp hΦ')
  -- the transported joint laws
  let ρ : ℕ → Measure (Y × D) := fun n => (ν ⊗ₘ κ n).map (Prod.map Φ id)
  have hΦi : Measurable (Prod.map Φ (id : D → D)) := hΦ.prodMap measurable_id
  have hρp : ∀ n, IsProbabilityMeasure (ρ n) := fun n => inferInstance
  have hρfst : ∀ n, (ρ n).fst = ν.map Φ := fun n => by
    simp only [ρ, Measure.fst]
    rw [Measure.map_map measurable_fst hΦi]
    change (ν ⊗ₘ κ n).map (Φ ∘ Prod.fst) = _
    rw [← Measure.map_map hΦ measurable_fst, ← Measure.fst, Measure.fst_compProd]
  have hρsnd : ∀ n, (ρ n).snd = (ν ⊗ₘ κ n).snd := fun n => by
    simp only [ρ, Measure.snd]
    rw [Measure.map_map measurable_snd hΦi]
    rfl
  -- Prohorov's theorem
  let P : ℕ → ProbabilityMeasure (Y × D) := fun n => ⟨ρ n, hρp n⟩
  have hT : IsTightMeasureSet
      {((m : ProbabilityMeasure (Y × D)) : Measure (Y × D)) | m ∈ range P} := by
    refine IsTightMeasureSet.prodMk
      ((isTightMeasureSet_singleton (μ := ν.map Φ)).subset ?_) (htight.subset ?_)
    · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact hρfst n
    · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, (hρsnd n).symm⟩
  obtain ⟨R, -, φ, hφ, hR⟩ := (isCompact_closure_of_isTightMeasureSet hT).tendsto_subseq
    (fun n => subset_closure ⟨n, rfl⟩)
  -- the first marginal of the limit
  have hRfst : (R : Measure (Y × D)).fst = ν.map Φ := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hR continuous_fst
    let Q : ProbabilityMeasure Y := ⟨ν.map Φ, inferInstance⟩
    have h2 : ∀ k, ((P ∘ φ) k).map Prod.fst = Q := fun k =>
      ProbabilityMeasure.toMeasure_injective (by
        rw [ProbabilityMeasure.toMeasure_map]
        exact hρfst (φ k))
    have h3 : R.map Prod.fst = Q :=
      tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => (h2 k).symm)
    have h4 := congrArg (fun m : ProbabilityMeasure Y => (m : Measure Y)) h3
    simpa [ProbabilityMeasure.toMeasure_map, Q, Measure.fst] using h4
  -- the limit kernel
  let η : Kernel Y D := (R : Measure (Y × D)).condKernel
  refine ⟨φ, hφ, η.comap Φ hΦ, inferInstance, fun f Z hZ hZb => ?_⟩
  -- reduction of the test variable to `σ(Φ)`
  obtain ⟨Z', hZ'm, ⟨C, hC⟩, hZ'⟩ := exists_trim_testVariable (μ := ν) hm' hZ hZb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC ω₀)
  obtain ⟨w, hw, hZw⟩ := hZ'm.exists_eq_measurable_comp
  let w₁ : Y → ℝ := fun y => max (-C) (min (w y) C)
  have hw₁ : Measurable w₁ := measurable_const.max (hw.min measurable_const)
  have hw₁C : ∀ y, |w₁ y| ≤ C := fun y => abs_le.2
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hZw₁ : ∀ ω, Z' ω = w₁ (Φ ω) := fun ω => by
    have h := abs_le.1 (hC ω)
    have e : Z' ω = w (Φ ω) := congrFun hZw ω
    simp only [w₁, ← e, min_eq_left h.2, max_eq_right h.1]
  have hred : ∀ g : Ω → ℝ, StronglyMeasurable[MeasurableSpace.comap Φ inferInstance] g →
      IsBoundedMap g →
      ∫ ω, g ω * Z ω ∂ν = ∫ ω, w₁ (Φ ω) * g ω ∂ν := by
    intro g hg hgb
    rw [hZ' g hg hgb, ← integral_trim hm' ?_]
    · exact integral_congr_ae (ae_of_all _ fun ω => by
        simp only [hZw₁, mul_comm])
    · let _ : MeasurableSpace Ω := MeasurableSpace.comap Φ inferInstance
      exact hg.mul hZ'm.stronglyMeasurable
  have hfm : Measurable fun p : Y × D => f p.2 := f.continuous.measurable.comp measurable_snd
  have hfb : ∀ x, |f x| ≤ ‖f‖ := fun x => by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  have hFi : ∀ (σ : Measure (Y × D)) [IsFiniteMeasure σ],
      Integrable (fun p : Y × D => w₁ p.1 * f p.2) σ := by
    intro σ _
    refine Integrable.of_bound ((hw₁.comp measurable_fst).mul hfm).aestronglyMeasurable
      (C * ‖f‖) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hw₁C _) (hfb _) (abs_nonneg _) hC0
  -- the integrals along the sequence
  have hseq : ∀ n, ∫ ω, (∫ x, f x ∂(κ n ω)) * Z ω ∂ν = ∫ p, w₁ p.1 * f p.2 ∂(ρ n) := by
    intro n
    let K : Kernel[MeasurableSpace.comap Φ inferInstance] Ω D :=
      @Kernel.mk Ω D (MeasurableSpace.comap Φ inferInstance) _ (fun ω => κ n ω) (hκm' n)
    have : @IsMarkovKernel Ω D (MeasurableSpace.comap Φ inferInstance) _ K :=
      ⟨fun ω => (hκ n).isProbabilityMeasure ω⟩
    obtain ⟨hgm, hgb⟩ := stronglyMeasurable_integral_kernel_and_bounded K f
    rw [hred (fun ω => ∫ x, f x ∂(κ n ω)) hgm hgb,
      integral_map hΦi.aemeasurable (hFi (ρ n)).aestronglyMeasurable,
      Measure.integral_compProd ?_]
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      change w₁ (Φ ω) * ∫ x, f x ∂(κ n ω) = ∫ x, w₁ (Φ ω) * f x ∂(κ n ω)
      rw [integral_const_mul]
    · exact (integrable_map_measure (hFi (ρ n)).aestronglyMeasurable hΦi.aemeasurable).1
        (hFi (ρ n))
  -- the integral against the limit kernel
  have hlim : ∫ ω, (∫ x, f x ∂((η.comap Φ hΦ) ω)) * Z ω ∂ν =
      ∫ p, w₁ p.1 * f p.2 ∂(R : Measure (Y × D)) := by
    let K : Kernel[MeasurableSpace.comap Φ inferInstance] Ω D :=
      @Kernel.mk Ω D (MeasurableSpace.comap Φ inferInstance) _ (fun ω => η (Φ ω))
        (η.measurable.comp hΦ')
    have : @IsMarkovKernel Ω D (MeasurableSpace.comap Φ inferInstance) _ K :=
      ⟨fun ω => (inferInstance : IsProbabilityMeasure (η (Φ ω)))⟩
    obtain ⟨hgm, hgb⟩ := stronglyMeasurable_integral_kernel_and_bounded K f
    have hηm : StronglyMeasurable fun y => w₁ y * ∫ x, f x ∂(η y) :=
      hw₁.stronglyMeasurable.mul f.continuous.stronglyMeasurable.integral_kernel
    simp only [Kernel.comap_apply]
    rw [hred (fun ω => ∫ x, f x ∂(η (Φ ω))) hgm hgb]
    calc ∫ ω, w₁ (Φ ω) * (∫ x, f x ∂(η (Φ ω))) ∂ν
        = ∫ y, w₁ y * ∫ x, f x ∂(η y) ∂(ν.map Φ) :=
          (integral_map hΦ.aemeasurable hηm.aestronglyMeasurable).symm
      _ = ∫ y, ∫ x, w₁ y * f x ∂(η y) ∂((R : Measure (Y × D)).fst) := by
          rw [hRfst]
          exact integral_congr_ae (ae_of_all _ fun y => (integral_const_mul _ _).symm)
      _ = ∫ p, w₁ p.1 * f p.2 ∂(R : Measure (Y × D)) :=
        integral_disintegrated (R : Measure (Y × D)) η
          (Measure.disintegrate (R : Measure (Y × D)) η) (fun p => w₁ p.1 * f p.2) (hFi _)
  simp only [Kernel.comap_apply] at hlim ⊢
  rw [hlim]
  refine (tendsto_congr fun k => hseq (φ k)).2 ?_
  -- approximation by bounded continuous functions of `y`
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (3 * (‖f‖ + 1)) with hδ
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  have hfδ : ‖f‖ * δ ≤ ε / 3 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg f]
  have hwi : Integrable w₁ (ν.map Φ) := by
    exact Integrable.of_bound hw₁.aestronglyMeasurable C
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw₁C y)
  obtain ⟨c, hc, -⟩ := hwi.exists_boundedContinuous_integral_sub_le hδ0
  simp only [Real.norm_eq_abs] at hc
  have hcC : ∀ y, |c y| ≤ ‖c‖ := fun y => by
    simpa [Real.norm_eq_abs] using c.norm_coe_le_norm y
  -- weak convergence against `c(y) f(x)`
  let h : (Y × D) →ᵇ ℝ := c.compContinuous ⟨Prod.fst, continuous_fst⟩ *
    f.compContinuous ⟨Prod.snd, continuous_snd⟩
  have hh : ∀ p : Y × D, h p = c p.1 * f p.2 := fun p => rfl
  have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hR) h
  simp only [hh] at hconv
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hconv (ε / 3) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have e1 := abs_integral_mul_sub_le (ρ (φ k)) f hw₁ c.continuous.measurable hw₁C hcC
  have e2 := abs_integral_mul_sub_le (R : Measure (Y × D)) f hw₁ c.continuous.measurable hw₁C
    hcC
  rw [← Measure.fst, hρfst] at e1
  rw [← Measure.fst, hRfst] at e2
  have e3 := hN k hk
  rw [Real.dist_eq] at e3 ⊢
  change |∫ p, c p.1 * f p.2 ∂(ρ (φ k)) - ∫ p, c p.1 * f p.2 ∂(R : Measure (Y × D))| < ε / 3
    at e3
  have e1' := e1.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  have e2' := e2.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  set a := ∫ p, w₁ p.1 * f p.2 ∂(ρ (φ k))
  set b := ∫ p, c p.1 * f p.2 ∂(ρ (φ k))
  set c' := ∫ p, c p.1 * f p.2 ∂(R : Measure (Y × D))
  set d := ∫ p, w₁ p.1 * f p.2 ∂(R : Measure (Y × D))
  have i1 := abs_sub_le a b d
  have i2 := abs_sub_le b c' d
  rw [abs_sub_comm c' d] at i2
  linarith

end Compactness

/-! ### Theorem 1.15.5, (iii) ⇒ (i), unconditionally -/

section Theorem

variable {Ω D : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 1.15.5, (iii) ⇒ (i)** (p. 117), for Borel measurable maps into a complete
separable metric space. Let `𝒢` be a π-system with `Ω ∈ 𝒢` that generates the sub-σ-field `m₀`.
If the sequence of measurable maps `Xₙ : Ω → D` is asymptotically tight and `E f(Xₙ) 1_A`
converges for every `f ∈ C_b(D)` and every `A ∈ 𝒢`, then there is a probability measure `L` on
`(D × Ω, ℬ ⊗ m₀)` with a tight `D`-marginal to which `Xₙ` converges `m₀`-stably. This is
`exists_stableConv_of_tendsto_outerExp_indicator` with its hypothesis `MarkovKernelSeqCompact`
discharged by `markovKernelSeqCompact` (Problem 1.15.4). -/
theorem exists_stableConv_of_asymptoticallyTight [CompleteSpace D]
    [SecondCountableTopology D] (hm : m₀ ≤ mΩ) {X : ℕ → Ω → D}
    (hX : ∀ n, Measurable (X n)) (htight : AsymptoticallyTight (fun _ : ℕ => μ) X atTop)
    {𝒢 : Set (Set Ω)} (hgen : m₀ = MeasurableSpace.generateFrom 𝒢) (hpi : IsPiSystem 𝒢)
    (huniv : univ ∈ 𝒢)
    (hconv : ∀ (f : D →ᵇ ℝ), ∀ A ∈ 𝒢, ∃ c : ℝ,
      Tendsto (fun n => outerExp μ fun ω => f (X n ω) * A.indicator 1 ω) atTop (𝓝 c)) :
    ∃ L : Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω), IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤
        @Measure.map _ _ (@Prod.instMeasurableSpace D Ω _ m₀) _ Prod.fst L K) ∧
      StableConv μ m₀ X atTop L := by
  have : @IsProbabilityMeasure Ω m₀ (μ.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ]; exact measure_univ⟩
  exact exists_stableConv_of_tendsto_outerExp_indicator hm
    (@markovKernelSeqCompact Ω D m₀ _ _ _ _ (μ.trim hm) this) hX htight hgen hpi huniv hconv

end Theorem

/-! ### Non-vacuity -/

/-- Non-vacuity of `exists_stableConv_of_asymptoticallyTight` with a nontrivial σ-field: on
`Ω = ℝ` with the standard Gaussian law and `m₀` the Borel σ-field, the constant sequence
`Xₙ(ω) = ω` converges `m₀`-stably (all hypotheses hold with the generator of all Borel sets). -/
example : ∃ L : Measure (ℝ × ℝ), IsProbabilityMeasure L ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : Set ℝ, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L.map Prod.fst K) ∧
    StableConv (gaussianReal 0 1) inferInstance (fun (_ : ℕ) (ω : ℝ) => ω) atTop L := by
  have hX : Measurable fun ω : ℝ => ω := measurable_id
  have hW : WeakConv (fun _ : ℕ => gaussianReal 0 1) (fun (_ : ℕ) (ω : ℝ) => ω) atTop
      (gaussianReal 0 1) := fun f => by
    refine tendsto_const_nhds.congr fun n => ?_
    rw [outerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp hX)]
  exact exists_stableConv_of_asymptoticallyTight le_rfl (fun _ => hX)
    hW.asymptoticallyTight_of_polishSpace MeasurableSpace.generateFrom_measurableSet.symm
    MeasurableSpace.isPiSystem_measurableSet
    (by simp only [mem_ofPred_eq, MeasurableSet.univ])
    fun f A _ => ⟨_, tendsto_const_nhds⟩

end EmpiricalProcess
