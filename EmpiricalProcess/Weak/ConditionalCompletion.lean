/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SeparableLimits

/-!
# Separable limits on incomplete spaces: Theorem 1.13.1 and Lemma 1.13.4 (ii)

van der Vaart and Wellner (2023), Theorem 1.13.1 (p. 76) and Lemma 1.13.4 (ii) (p. 79), with the
book's separable limit laws on an arbitrary (pseudo)metric space `D`.

The proof of Theorem 1.13.1 begins: "Because we can work within the completion of `D`, it is no
loss of generality to assume that `L` is tight" (p. 77). This file formalizes that reduction.
Let `ι : D → D̂` be the isometric embedding into the completion, with the Borel σ-field on `D̂`.

* Every bounded Lipschitz `f : D → ℝ` extends to `D̂` with the same bound and Lipschitz constant
  (`Completion.extension`), and `f̂ ∘ ι` is bounded Lipschitz for bounded Lipschitz `f̂` on `D̂`.
  Hence `d_BL(μ ∘ ι⁻¹, ν ∘ ι⁻¹) = d_BL(μ, ν)` (`dBL_map_coe_completion`).
* If `L(Sᶜ) = 0` for a separable `S ⊆ D`, then `L ∘ ι⁻¹` is concentrated on the separable closed
  set `closure (ι '' S)` of the complete space `D̂`, hence tight by Ulam's theorem
  (`isTightMeasureSet_singleton_map_coe_completion`).

The tight-limit theorems applied on `D̂` to the image laws then give the results on `D`.

## Main declarations

* `condWeakConvOuterProb_iff_forall_lipschitz_of_isSeparable_limit`: **Theorem 1.13.1,
  (i) ⇔ (ii)** for random laws, any filter and a separable limit on any pseudometric space.
* `condWeakConvOuterProb_iff_condExp_of_isSeparable_limit`: the same in the book's
  conditional-expectation form.
* `condWeakConvOuterProb_of_tendsto_integral_mul_self_of_isSeparable_limit`,
  `condWeakConvOuterProb_of_weakConv_prod_of_isSeparable_limit`: **Lemma 1.13.4 (ii)** with a
  separable `L₁` on any pseudometric space.

## Deviations

* As in the tight-limit versions (`Weak.ConditionalWeakConvergence`, `Weak.ConditionalMore`):
  random laws in place of conditional laws, the moment identity in place of conditional
  independence and equal conditional laws, and measurability of `ω ↦ ∫ f dκₙ(ω)` assumed.
* Lemma 1.13.4 (i) and the closing "in particular" are not extended here: their conclusion is
  unconditional weak convergence in `D × E`, and the passage through Corollary 1.4.5 needs the
  completion of the product, which is not formalized; for complete spaces see
  `Weak.SeparableLimits`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace UniformSpace
open scoped ENNReal NNReal BoundedContinuousFunction

section Extension

variable {D : Type*} [PseudoMetricSpace D]

/-- The extension of a bounded Lipschitz function to the completion keeps the bound. -/
theorem abs_completion_extension_le {f : D → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (y : Completion D) : |Completion.extension f y| ≤ C := by
  refine Completion.induction_on y (isClosed_le (continuous_abs.comp
    Completion.continuous_extension) continuous_const) fun x => ?_
  rw [Completion.extension_coe hf.uniformContinuous]
  exact hC x

/-- The extension of a member of `BL₁` to the completion is a member of `BL₁`. -/
theorem completion_extension_mem_BL1 {f : D → ℝ} (hf : f ∈ BL1 D) :
    Completion.extension f ∈ BL1 (Completion D) :=
  ⟨abs_completion_extension_le hf.2 hf.1, hf.2.completion_extension⟩

/-- Restriction of a member of `BL₁` of the completion to `D`. -/
theorem comp_coe_mem_BL1 {g : Completion D → ℝ} (hg : g ∈ BL1 (Completion D)) :
    (g ∘ ((↑) : D → Completion D)) ∈ BL1 D :=
  ⟨fun x => hg.1 _, by
    simpa using hg.2.comp (Completion.coe_isometry (α := D)).lipschitzWith⟩

variable [MeasurableSpace D] [OpensMeasurableSpace D] [MeasurableSpace (Completion D)]
  [BorelSpace (Completion D)]

theorem measurable_coe_completion : Measurable ((↑) : D → Completion D) :=
  (Completion.continuous_coe D).measurable

/-- **The bounded Lipschitz distance is unchanged in the completion**: for probability measures
on `D`, `d_BL(μ ∘ ι⁻¹, ν ∘ ι⁻¹) = d_BL(μ, ν)`, `ι : D → D̂` the embedding. -/
theorem dBL_map_coe_completion (μ ν : Measure D) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    dBL (μ.map ((↑) : D → Completion D)) (ν.map ((↑) : D → Completion D)) = dBL μ ν := by
  have hm := measurable_coe_completion (D := D)
  have : IsProbabilityMeasure (μ.map ((↑) : D → Completion D)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map ((↑) : D → Completion D)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hint : ∀ (ρ : Measure D) {g : Completion D → ℝ}, Continuous g →
      ∫ y, g y ∂(ρ.map ((↑) : D → Completion D)) = ∫ x, g x ∂ρ := fun ρ g hg =>
    integral_map hm.aemeasurable hg.aestronglyMeasurable
  have hne : ∀ B : Type _, [PseudoMetricSpace B] → Nonempty (BL1 B) := fun B _ =>
    ⟨⟨fun _ => 0, fun _ => by simp, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩⟩
  refine le_antisymm ?_ ?_
  · have := hne (Completion D)
    refine ciSup_le fun g => ?_
    rw [hint μ g.2.2.continuous, hint ν g.2.2.continuous]
    exact abs_integral_sub_le_dBL (comp_coe_mem_BL1 g.2)
  · have := hne D
    refine ciSup_le fun f => ?_
    have hf := completion_extension_mem_BL1 f.2
    have h := abs_integral_sub_le_dBL (μ := μ.map ((↑) : D → Completion D))
      (ν := ν.map ((↑) : D → Completion D)) hf
    rwa [hint μ hf.2.continuous, hint ν hf.2.continuous,
      funext fun x => Completion.extension_coe f.2.2.uniformContinuous x] at h

/-- **A separable law becomes tight in the completion**: if `L(Sᶜ) = 0` with `S` separable,
then the image of `L` in the completion is tight (Ulam's theorem on the separable closed set
`closure (ι '' S)`). -/
theorem isTightMeasureSet_singleton_map_coe_completion {L : Measure D} [IsFiniteMeasure L]
    {S : Set D} (hS : IsSeparable S) (hLS : L Sᶜ = 0) :
    IsTightMeasureSet {L.map ((↑) : D → Completion D)} := by
  have hm := measurable_coe_completion (D := D)
  have : IsFiniteMeasure (L.map ((↑) : D → Completion D)) := Measure.isFiniteMeasure_map _ _
  set T : Set (Completion D) := closure (((↑) : D → Completion D) '' S)
  have hT : IsSeparable T := (hS.image (Completion.continuous_coe D)).closure
  refine isTightMeasureSet_singleton_of_isSeparable hT ?_
  rw [Measure.map_apply hm isClosed_closure.isOpen_compl.measurableSet]
  refine measure_mono_null (fun x hx => ?_) hLS
  intro hxS
  exact hx (subset_closure (mem_image_of_mem _ hxS))

end Extension

/-! ### Theorem 1.13.1 -/

section Theorem1131

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} {l : Filter ι}
  {κ : ι → Ω → Measure D} {L : Measure D}

/-- **Theorem 1.13.1, (ii) ⇒ (i)** (p. 76) for random laws, an arbitrary filter and the book's
separable limit `L` on an arbitrary pseudometric space: if `∫ f dκᵢ →P* ∫ f dL` for every
bounded Lipschitz `f`, then `d_BL(κᵢ, L) →P* 0`. The proof passes to the completion of `D`, as
the book does, and applies the tight-limit version there. -/
theorem condWeakConvOuterProb_of_forall_lipschitz_of_isSeparable_limit
    [∀ i ω, IsProbabilityMeasure (κ i ω)] [IsProbabilityMeasure L] {S : Set D}
    (hS : IsSeparable S) (hLS : L Sᶜ = 0)
    (h : ∀ f : D → ℝ, (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      TendstoOuterProb μ (fun i ω => ∫ x, f x ∂κ i ω) l fun _ => ∫ x, f x ∂L) :
    CondWeakConvOuterProb μ κ l L := by
  let _ : MeasurableSpace (Completion D) := borel _
  have _ : BorelSpace (Completion D) := ⟨rfl⟩
  have hm := measurable_coe_completion (D := D)
  have _ : ∀ i ω, IsProbabilityMeasure ((κ i ω).map ((↑) : D → Completion D)) := fun i ω =>
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (L.map ((↑) : D → Completion D)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hint : ∀ (ρ : Measure D) {g : Completion D → ℝ}, Continuous g →
      ∫ y, g y ∂(ρ.map ((↑) : D → Completion D)) = ∫ x, g x ∂ρ := fun ρ g hg =>
    integral_map hm.aemeasurable hg.aestronglyMeasurable
  have hc : CondWeakConvOuterProb μ (fun i ω => (κ i ω).map ((↑) : D → Completion D)) l
      (L.map ((↑) : D → Completion D)) := by
    refine condWeakConvOuterProb_of_forall_lipschitz
      (isTightMeasureSet_singleton_map_coe_completion hS hLS) fun g hgb hgl => ?_
    obtain ⟨C, hC⟩ := hgb
    obtain ⟨K, hK⟩ := hgl
    have hf := h (g ∘ ((↑) : D → Completion D)) ⟨C, fun x => hC _⟩
      ⟨K, by simpa using hK.comp (Completion.coe_isometry (α := D)).lipschitzWith⟩
    simp_rw [hint _ hK.continuous]
    exact hf
  rw [condWeakConvOuterProb_iff] at hc ⊢
  simpa only [dBL_map_coe_completion] using hc

/-- **Theorem 1.13.1, (i) ⇔ (ii)** (p. 76) for random laws, an arbitrary filter and the book's
separable limit `L` on an arbitrary pseudometric space (no completeness; compare
`condWeakConvOuterProb_iff_forall_lipschitz_of_isSeparable`). -/
theorem condWeakConvOuterProb_iff_forall_lipschitz_of_isSeparable_limit
    [∀ i ω, IsProbabilityMeasure (κ i ω)] [IsProbabilityMeasure L] {S : Set D}
    (hS : IsSeparable S) (hLS : L Sᶜ = 0) :
    CondWeakConvOuterProb μ κ l L ↔ ∀ f : D → ℝ, (∃ C, ∀ x, |f x| ≤ C) →
      (∃ K, LipschitzWith K f) →
        TendstoOuterProb μ (fun i ω => ∫ x, f x ∂κ i ω) l fun _ => ∫ x, f x ∂L :=
  ⟨fun h _ hb hf => h.tendstoOuterProb_integral hb hf,
    condWeakConvOuterProb_of_forall_lipschitz_of_isSeparable_limit hS hLS⟩

/-- **Theorem 1.13.1, (i) ⇔ (ii)** (p. 76) in the book's form, for the book's separable limit `L`
on an arbitrary pseudometric space: if `κᵢ` is a version of the conditional law of `Xᵢ` given
`mᵢ` (tested on bounded Lipschitz functions, `hκX`), then `d_BL(L(Xᵢ | mᵢ), L) →P* 0` iff
`E(f(Xᵢ) | mᵢ) →P* ∫ f dL` for every bounded Lipschitz `f`. -/
theorem condWeakConvOuterProb_iff_condExp_of_isSeparable_limit
    [∀ i ω, IsProbabilityMeasure (κ i ω)] [IsProbabilityMeasure L] {S : Set D}
    (hS : IsSeparable S) (hLS : L Sᶜ = 0) {m : ι → MeasurableSpace Ω} {X : ι → Ω → D}
    (hκX : ∀ i (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (fun ω => ∫ x, f x ∂κ i ω) =ᵐ[μ] μ[fun ω => f (X i ω) | m i]) :
    CondWeakConvOuterProb μ κ l L ↔ ∀ f : D → ℝ, (∃ C, ∀ x, |f x| ≤ C) →
      (∃ K, LipschitzWith K f) →
        TendstoOuterProb μ (fun i => μ[fun ω => f (X i ω) | m i]) l fun _ => ∫ x, f x ∂L := by
  rw [condWeakConvOuterProb_iff_forall_lipschitz_of_isSeparable_limit hS hLS]
  exact forall_congr' fun f => imp_congr_right fun hb => imp_congr_right fun hf =>
    tendstoOuterProb_congr_ae fun i => hκX i f hb hf

/-- Non-vacuity of `condWeakConvOuterProb_of_forall_lipschitz_of_isSeparable_limit` on the
incomplete space `ℚ`: the point masses at `1/(n+1)` converge conditionally to the point mass at
`0`, a limit that is separable but outside the reach of the complete-space versions. -/
example : CondWeakConvOuterProb (Measure.dirac ())
    (fun (n : ℕ) (_ : Unit) => Measure.dirac ((1 : ℚ) / ((n : ℚ) + 1))) atTop
    (Measure.dirac 0) := by
  refine condWeakConvOuterProb_of_forall_lipschitz_of_isSeparable_limit (S := {0})
    (countable_singleton _).isSeparable (by simp) fun f _ ⟨K, hK⟩ => ?_
  simp only [integral_dirac]
  intro ε hε
  have hc : Tendsto (fun n : ℕ => f ((1 : ℚ) / ((n : ℚ) + 1))) atTop (𝓝 (f 0)) :=
    (hK.continuous.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.tendsto_nhds.1 hc ε hε] with n hn
  have : {ω : Unit | ε < dist (f ((1 : ℚ) / ((n : ℚ) + 1))) (f 0)} = ∅ :=
    eq_empty_of_forall_notMem fun _ h => absurd hn (not_lt.2 (le_of_lt h))
  rw [this, measure_empty]

end Theorem1131

/-! ### Lemma 1.13.4 (ii) -/

section Lemma1134

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Type*} [PseudoMetricSpace D]
  [MeasurableSpace D] [BorelSpace D]

/-- **Lemma 1.13.4 (ii)** (Hoeffding's trick, p. 79) for random laws, with the book's separable
limit `L₁` on an arbitrary pseudometric space (compare the tight-limit
`condWeakConvOuterProb_of_tendsto_integral_mul_self`): if
`E[∫ f dκₙ · ∫ g dκₙ] → ∫ f dL₁ · ∫ g dL₂` for all bounded Lipschitz `f, g`, then `L₁ = L₂` and
`κₙ → L₁` conditionally in outer probability. Proved in the completion of `D`. -/
theorem condWeakConvOuterProb_of_tendsto_integral_mul_self_of_isSeparable_limit
    [IsProbabilityMeasure μ] {κ : ℕ → Ω → Measure D} [∀ n ω, IsProbabilityMeasure (κ n ω)]
    {L₁ L₂ : Measure D} [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂] {S : Set D}
    (hS : IsSeparable S) (hL₁ : L₁ Sᶜ = 0)
    (hm : ∀ n (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      AEStronglyMeasurable (fun ω => ∫ x, f x ∂κ n ω) μ)
    (h : ∀ f g : D → ℝ, (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (∃ C, ∀ x, |g x| ≤ C) → (∃ K, LipschitzWith K g) →
      Tendsto (fun n => ∫ ω, (∫ x, f x ∂κ n ω) * ∫ y, g y ∂κ n ω ∂μ) atTop
        (𝓝 ((∫ x, f x ∂L₁) * ∫ y, g y ∂L₂))) :
    L₁ = L₂ ∧ CondWeakConvOuterProb μ κ atTop L₁ := by
  let _ : MeasurableSpace (Completion D) := borel _
  have _ : BorelSpace (Completion D) := ⟨rfl⟩
  have hmc := measurable_coe_completion (D := D)
  have _ : ∀ n ω, IsProbabilityMeasure ((κ n ω).map ((↑) : D → Completion D)) := fun n ω =>
    (Measure.isProbabilityMeasure_map_iff hmc.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (L₁.map ((↑) : D → Completion D)) :=
    (Measure.isProbabilityMeasure_map_iff hmc.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (L₂.map ((↑) : D → Completion D)) :=
    (Measure.isProbabilityMeasure_map_iff hmc.aemeasurable).2 inferInstance
  have hint : ∀ (ρ : Measure D) {g : Completion D → ℝ}, Continuous g →
      ∫ y, g y ∂(ρ.map ((↑) : D → Completion D)) = ∫ x, g x ∂ρ := fun ρ g hg =>
    integral_map hmc.aemeasurable hg.aestronglyMeasurable
  -- bounded Lipschitz functions on the completion restrict to bounded Lipschitz functions on `D`
  have hres : ∀ g : Completion D → ℝ, (∃ C, ∀ x, |g x| ≤ C) → (∃ K, LipschitzWith K g) →
      (∃ C, ∀ x, |(g ∘ ((↑) : D → Completion D)) x| ≤ C) ∧
        ∃ K, LipschitzWith K (g ∘ ((↑) : D → Completion D)) := fun g ⟨C, hC⟩ ⟨K, hK⟩ =>
    ⟨⟨C, fun x => hC _⟩,
      ⟨K, (by simpa using hK.comp (Completion.coe_isometry (α := D)).lipschitzWith)⟩⟩
  obtain ⟨heq, hc⟩ := condWeakConvOuterProb_of_tendsto_integral_mul_self
    (κ := fun n ω => (κ n ω).map ((↑) : D → Completion D))
    (L₂ := L₂.map ((↑) : D → Completion D))
    (isTightMeasureSet_singleton_map_coe_completion hS hL₁)
    (fun n g hgb hgl => by
      obtain ⟨hb, hl⟩ := hres g hgb hgl
      have := hm n _ hb hl
      simp_rw [hint _ hgl.choose_spec.continuous]
      exact this)
    (fun f g hfb hfl hgb hgl => by
      obtain ⟨hfb', hfl'⟩ := hres f hfb hfl
      obtain ⟨hgb', hgl'⟩ := hres g hgb hgl
      have := h _ _ hfb' hfl' hgb' hgl'
      simp_rw [hint _ hfl.choose_spec.continuous, hint _ hgl.choose_spec.continuous]
      exact this)
  refine ⟨?_, ?_⟩
  · refine eq_of_forall_lipschitz_integral_eq fun f ⟨C, hC⟩ ⟨K, hK⟩ => ?_
    have hc' : Continuous (Completion.extension f) := Completion.continuous_extension
    have e : ∀ ρ : Measure D, ∫ x, f x ∂ρ =
        ∫ y, Completion.extension f y ∂(ρ.map ((↑) : D → Completion D)) := fun ρ => by
      rw [hint ρ hc']
      exact integral_congr_ae (ae_of_all _ fun x =>
        (Completion.extension_coe hK.uniformContinuous x).symm)
    rw [e L₁, e L₂, heq]
  · rw [condWeakConvOuterProb_iff] at hc ⊢
    simpa only [dBL_map_coe_completion] using hc

/-- **Lemma 1.13.4 (ii)** (Hoeffding's trick, p. 79) in the book's form, with the book's separable
limit `L₁` on an arbitrary pseudometric space (compare `condWeakConvOuterProb_of_weakConv_prod`):
if the moment identity `hXY` holds (the book: `Xₙ ⫫ Yₙ | 𝓑ₙ` with equal conditional laws) and
`(Xₙ, Yₙ) ⇝ L₁ × L₂`, then `L₁ = L₂` and `κₙ → L₁` conditionally in outer probability. -/
theorem condWeakConvOuterProb_of_weakConv_prod_of_isSeparable_limit [IsProbabilityMeasure μ]
    {κ : ℕ → Ω → Measure D} [∀ n ω, IsProbabilityMeasure (κ n ω)]
    {L₁ L₂ : Measure D} [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂] {S : Set D}
    (hS : IsSeparable S) (hL₁ : L₁ Sᶜ = 0)
    (hm : ∀ n (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      AEStronglyMeasurable (fun ω => ∫ x, f x ∂κ n ω) μ)
    {X Y : ℕ → Ω → D} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hXY : ∀ n (f g : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (∃ C, ∀ x, |g x| ≤ C) → (∃ K, LipschitzWith K g) →
      ∫ ω, f (X n ω) * g (Y n ω) ∂μ = ∫ ω, (∫ x, f x ∂κ n ω) * ∫ y, g y ∂κ n ω ∂μ)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => (X n ω, Y n ω)) atTop (L₁.prod L₂)) :
    L₁ = L₂ ∧ CondWeakConvOuterProb μ κ atTop L₁ := by
  refine condWeakConvOuterProb_of_tendsto_integral_mul_self_of_isSeparable_limit hS hL₁ hm
    fun f g hfb hfl hgb hgl => ?_
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  obtain ⟨Kf, hKf⟩ := hfl
  obtain ⟨Kg, hKg⟩ := hgl
  have hcont : Continuous fun p : D × D => f p.1 * g p.2 :=
    (hKf.continuous.comp continuous_fst).mul (hKg.continuous.comp continuous_snd)
  have hbd : ∀ p : D × D, ‖f p.1 * g p.2‖ ≤ Cf * Cg := fun p => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCf _) (hCg _) (abs_nonneg _) ((abs_nonneg _).trans (hCf p.1))
  set F : D × D →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _ hcont (Cf * Cg) hbd
  have hlim := hw F
  have hint : ∫ p, F p ∂(L₁.prod L₂) = (∫ x, f x ∂L₁) * ∫ y, g y ∂L₂ :=
    integral_prod_mul (μ := L₁) (ν := L₂) f g
  rw [hint] at hlim
  refine hlim.congr fun n => ?_
  have hmeas : Measurable fun ω => F (X n ω, Y n ω) :=
    ((hKf.continuous.measurable.comp (hX n)).mul (hKg.continuous.measurable.comp (hY n)))
  rw [outerExp_eq_integral (isBoundedMap_comp F fun ω => (X n ω, Y n ω)) hmeas]
  exact hXY n f g ⟨Cf, hCf⟩ ⟨Kf, hKf⟩ ⟨Cg, hCg⟩ ⟨Kg, hKg⟩

/-- Non-vacuity of `condWeakConvOuterProb_of_weakConv_prod_of_isSeparable_limit` on the
incomplete space `ℚ`, with a moving random law: `κₙ = δ_{xₙ}` and `Xₙ = Yₙ = xₙ`, `xₙ = 1/(n+1)`.
Then `(Xₙ, Yₙ) ⇝ δ₀ × δ₀`, and the lemma gives `κₙ → δ₀` conditionally. -/
example : CondWeakConvOuterProb (Measure.dirac ())
    (fun (n : ℕ) (_ : Unit) => Measure.dirac ((1 : ℚ) / ((n : ℚ) + 1))) atTop
    (Measure.dirac 0) := by
  have hx := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℚ)
  set x : ℕ → ℚ := fun n => (1 : ℚ) / ((n : ℚ) + 1) with hxdef
  have hXY : ∀ n (f g : ℚ → ℝ), (∃ C, ∀ y, |f y| ≤ C) → (∃ K, LipschitzWith K f) →
      (∃ C, ∀ y, |g y| ≤ C) → (∃ K, LipschitzWith K g) →
      ∫ _ω, f (x n) * g (x n) ∂Measure.dirac () =
        ∫ _ω, (∫ y, f y ∂Measure.dirac (x n)) * ∫ y, g y ∂Measure.dirac (x n)
          ∂Measure.dirac () := fun n f g _ _ _ _ => by
    simp only [integral_dirac]
  have hw : WeakConv (fun _ : ℕ => Measure.dirac ()) (fun n (_ : Unit) => (x n, x n)) atTop
      ((Measure.dirac (0 : ℚ)).prod (Measure.dirac 0)) := fun F => by
    simp only [outerExp_const, Measure.dirac_prod_dirac, integral_dirac]
    exact (F.continuous.tendsto _).comp (hx.prodMk_nhds hx)
  exact (condWeakConvOuterProb_of_weakConv_prod_of_isSeparable_limit
    (κ := fun n (_ : Unit) => Measure.dirac (x n)) (L₂ := Measure.dirac 0) (S := {0})
    (countable_singleton _).isSeparable (by simp) (fun n f _ _ => aestronglyMeasurable_const)
    (X := fun n _ => x n) (Y := fun n _ => x n) (fun _ => measurable_const)
    (fun _ => measurable_const) hXY hw).2

end Lemma1134

end EmpiricalProcess
