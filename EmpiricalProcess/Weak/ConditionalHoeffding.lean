/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ConditionalHoeffdingConverse
import EmpiricalProcess.Weak.ProductConvergence

/-!
# Hoeffding's trick, part (i), and Corollary 1.4.5 with Lipschitz products

van der Vaart and Wellner (2023), Corollary 1.4.5 (p. 31) and Lemma 1.13.4 (i) (p. 79).

## Main declarations

* `tendsto_integral_mul_of_lipschitz_weight`: a change-of-measure lemma. If
  `∫ f(Zα) Vα dPα → ∫ f dΛ` for every bounded Lipschitz `f`, with measurable weights
  `1 ≤ Vα ≤ C` and a finite Borel measure `Λ`, then the same holds for every bounded continuous
  `f`. The proof tilts `Pα` by `Vα / ∫ Vα dPα` and applies the portmanteau theorem (vii) ⇒ (i).
* `weakConv_prod_of_tendsto_integral_mul_lipschitz`: **Corollary 1.4.5** for Borel measurable
  maps with the book's class of test functions: if `E f(Xα) g(Yα) → ∫ f(x) g(y) dL` for all
  bounded **Lipschitz** `f`, `g`, with `L` tight, then `(Xα, Yα) ⇝ L`. This closes the gap
  recorded in `Weak.ProductConvergence` (bounded continuous `f`, `g` there) for measurable maps.
* `weakConv_prod_of_condWeakConvOuterProb`: **Lemma 1.13.4 (i)** (Hoeffding's trick) for random
  laws: if `κₙ → L₁` and `κ₂ₙ → L₂` conditionally in outer probability and
  `E f(Xₙ) g(Yₙ) = E[∫ f dκₙ · ∫ g dκ₂ₙ]` for bounded Lipschitz `f`, `g` (display (1.13.3)),
  then `(Xₙ, Yₙ) ⇝ L₁ × L₂`.
* `condWeakConvOuterProb_iff_weakConv_prod`: the closing "in particular" of Lemma 1.13.4.

## Deviations

* The maps are Borel measurable (as in Lemma 1.13.4); Corollary 1.4.5 in the book is stated for
  arbitrary maps with outer expectations. The limits are tight (the book: separable); for
  complete spaces the separable forms are in `Weak.SeparableLimits` (Ulam's theorem).
* As in `Weak.ConditionalMore`, the conditional laws are random laws `κₙ(ω)`, conditional
  independence enters as the moment identity (1.13.3) for bounded Lipschitz `f, g`, and the
  measurability of `ω ↦ ∫ f dκₙ(ω)` is assumed.
* `D × E` carries Mathlib's product σ-field, assumed Borel (`[BorelSpace (D × E)]`). This holds
  when one factor is separable (`Prod.borelSpace` under `SecondCountableTopologyEither`); in a
  nonseparable product the two σ-fields can differ, whereas the book allows nonseparable `D`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

theorem lipschitzWith_one_bcf {D : Type*} [PseudoMetricSpace D] :
    ∃ K, LipschitzWith K ⇑(1 : D →ᵇ ℝ) :=
  ⟨0, LipschitzWith.of_dist_le_mul fun x y => by simp⟩

theorem integrable_bcf_comp {Ω D : Type*} [MeasurableSpace Ω] [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : D →ᵇ ℝ) {Z : Ω → D} (hZ : Measurable Z) : Integrable (fun ω => f (Z ω)) μ :=
  Integrable.of_bound (f.continuous.measurable.comp hZ).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)

theorem integrable_bcf_comp_mul {Ω D E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure Ω} [IsFiniteMeasure μ] (f : D →ᵇ ℝ) (g : E →ᵇ ℝ)
    {Z : Ω → D} {U : Ω → E} (hZ : Measurable Z) (hU : Measurable U) :
    Integrable (fun ω => f (Z ω) * g (U ω)) μ :=
  Integrable.of_bound ((f.continuous.measurable.comp hZ).mul
    (g.continuous.measurable.comp hU)).aestronglyMeasurable (‖f‖ * ‖g‖)
    (Eventually.of_forall fun ω => by
      rw [norm_mul]
      exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _)
        (norm_nonneg _))

/-! ### Tilting -/

section Tilt

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {ν : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (ν i)]
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- **Change of measure for weak convergence.** Let `Zα` be measurable, `Vα` measurable weights
with `1 ≤ Vα ≤ C`, and `Λ` a finite Borel measure. If `∫ f(Zα) Vα dPα → ∫ f dΛ` for every bounded
Lipschitz `f`, then the same holds for every bounded continuous `f`. Under the tilted
probability measures `Vα dPα / ∫ Vα dPα`, the maps `Zα` converge weakly to `Λ / Λ(D)` by the
portmanteau theorem (Theorem 1.3.4, (vii) ⇒ (i), p. 17). Not in the book (the library's own
lemma). -/
theorem tendsto_integral_mul_of_lipschitz_weight {Z : ∀ i, Ω i → D}
    (hZ : ∀ i, Measurable (Z i)) {V : ∀ i, Ω i → ℝ} (hV : ∀ i, Measurable (V i)) {C : ℝ}
    (hV1 : ∀ i ω, 1 ≤ V i ω) (hVC : ∀ i ω, V i ω ≤ C) {Λ : Measure D} [IsFiniteMeasure Λ]
    (h : ∀ f : D →ᵇ ℝ, (∃ K, LipschitzWith K f) →
      Tendsto (fun i => ∫ ω, f (Z i ω) * V i ω ∂ν i) l (𝓝 (∫ x, f x ∂Λ)))
    (f : D →ᵇ ℝ) : Tendsto (fun i => ∫ ω, f (Z i ω) * V i ω ∂ν i) l (𝓝 (∫ x, f x ∂Λ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hV0 : ∀ i ω, 0 ≤ V i ω := fun i ω => zero_le_one.trans (hV1 i ω)
  have hVi : ∀ i, Integrable (V i) (ν i) := fun i =>
    Integrable.of_bound (hV i).aestronglyMeasurable C (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hV0 i ω)]; exact hVC i ω)
  set m : ι → ℝ := fun i => ∫ ω, V i ω ∂ν i with hmdef
  have hm1 : ∀ i, 1 ≤ m i := fun i => by
    calc (1 : ℝ) = ∫ _ : Ω i, (1 : ℝ) ∂ν i := by simp
      _ ≤ m i := integral_mono (integrable_const 1) (hVi i) fun ω => hV1 i ω
  have hm0 : ∀ i, 0 < m i := fun i => zero_lt_one.trans_le (hm1 i)
  have hm : Tendsto m l (𝓝 (Λ.real univ)) := by
    have := h 1 lipschitzWith_one_bcf
    simpa using this
  set M := Λ.real univ with hMdef
  have hM1 : 1 ≤ M := ge_of_tendsto hm (Eventually.of_forall hm1)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  -- the tilted probability measures
  set ρ : ∀ i, Measure (Ω i) := fun i =>
    (ν i).withDensity fun ω => ENNReal.ofReal (V i ω / m i) with hρdef
  have hρint : ∀ i (g : Ω i → ℝ), ∫ ω, g ω ∂ρ i = ∫ ω, V i ω / m i * g ω ∂ν i := by
    intro i g
    simp only [hρdef]
    rw [integral_withDensity_eq_integral_toReal_smul
      ((hV i).div_const _).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (div_nonneg (hV0 i ω) (hm0 i).le)]
  have hρprob : ∀ i, IsProbabilityMeasure (ρ i) := fun i => by
    constructor
    rw [hρdef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((hVi i).div_const _)
        (Eventually.of_forall fun ω => div_nonneg (hV0 i ω) (hm0 i).le), integral_div,
      div_self (hm0 i).ne', ENNReal.ofReal_one]
  -- the normalized limit
  have hΛ0 : Λ univ ≠ 0 := by
    intro h0
    have : M = 0 := by rw [hMdef, measureReal_def, h0, ENNReal.toReal_zero]
    linarith
  set Λn : Measure D := (Λ univ)⁻¹ • Λ with hΛndef
  have hΛn : IsProbabilityMeasure Λn := ⟨by
    rw [hΛndef, _root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hΛ0 (measure_ne_top _ _)]⟩
  have hΛnint : ∀ g : D → ℝ, ∫ x, g x ∂Λn = M⁻¹ * ∫ x, g x ∂Λ := fun g => by
    rw [hΛndef, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, hMdef, measureReal_def]
  -- the integrals under the tilted measures
  have hρf : ∀ (g : D →ᵇ ℝ) i,
      ∫ ω, g (Z i ω) ∂ρ i = (∫ ω, g (Z i ω) * V i ω ∂ν i) / m i := fun g i => by
    rw [hρint, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    ring
  have hlim : ∀ g : D →ᵇ ℝ, (∃ K, LipschitzWith K g) →
      Tendsto (fun i => ∫ ω, g (Z i ω) ∂ρ i) l (𝓝 (∫ x, g x ∂Λn)) := fun g hg => by
    rw [hΛnint]
    have := (h g hg).div hm hM0.ne'
    refine (this.congr fun i => (hρf g i).symm).trans_eq ?_
    rw [div_eq_inv_mul]
  have hW : WeakConv ρ Z l Λn := by
    refine weakConv_of_lipschitz fun g hg _ c hc => ?_
    filter_upwards [(hlim g hg).eventually (lt_mem_nhds hc)] with i hi
    rwa [innerExp_eq_integral (isBoundedMap_comp g (Z i)) (g.continuous.measurable.comp (hZ i))]
  have hf := hW f
  have hf' : Tendsto (fun i => ∫ ω, f (Z i ω) ∂ρ i) l (𝓝 (∫ x, f x ∂Λn)) :=
    hf.congr fun i => outerExp_eq_integral (isBoundedMap_comp f (Z i))
      (f.continuous.measurable.comp (hZ i))
  have := hm.mul hf'
  rw [hΛnint, ← mul_assoc, mul_inv_cancel₀ hM0.ne', one_mul] at this
  refine this.congr fun i => ?_
  rw [hρf, mul_div_cancel₀ _ (hm0 i).ne']

end Tilt

/-! ### Corollary 1.4.5 with Lipschitz products -/

section Product

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- One step of Corollary 1.4.5 for measurable maps: for a fixed bounded continuous `g`, if
`∫ f(Zα) g(Uα) → ∫ f(x) g(y) dL` and `∫ f(Zα) → ∫ f(x) dL` for all bounded Lipschitz `f`, the
first convergence holds for all bounded continuous `f`. -/
theorem tendsto_integral_mul_of_lipschitz_left {D E : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Z : ∀ i, Ω i → D} {U : ∀ i, Ω i → E}
    (hZ : ∀ i, Measurable (Z i)) (hU : ∀ i, Measurable (U i)) {L : Measure (D × E)}
    [IsProbabilityMeasure L] (g : E →ᵇ ℝ)
    (h : ∀ f : D →ᵇ ℝ, (∃ K, LipschitzWith K f) →
      Tendsto (fun i => ∫ ω, f (Z i ω) * g (U i ω) ∂μ i) l (𝓝 (∫ p, f p.1 * g p.2 ∂L)))
    (h0 : ∀ f : D →ᵇ ℝ, (∃ K, LipschitzWith K f) →
      Tendsto (fun i => ∫ ω, f (Z i ω) ∂μ i) l (𝓝 (∫ p, f p.1 ∂L)))
    (f : D →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, f (Z i ω) * g (U i ω) ∂μ i) l (𝓝 (∫ p, f p.1 * g p.2 ∂L)) := by
  set C : ℝ := ‖g‖ + 1 with hCdef
  have hgC : ∀ y, 1 ≤ g y + C := fun y => by
    have := neg_abs_le (g y)
    have h2 : |g y| ≤ ‖g‖ := by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm y
    linarith
  have hgC' : ∀ y, g y + C ≤ 2 * ‖g‖ + 1 := fun y => by
    have h2 : |g y| ≤ ‖g‖ := by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm y
    linarith [le_abs_self (g y)]
  have hgm : Measurable fun p : D × E => g p.2 + C :=
    (g.continuous.measurable.comp measurable_snd).add_const C
  -- the finite measure `Λ(A) = ∫ 1_A(x) (g(y) + C) dL`
  have : IsFiniteMeasure (L.withDensity fun p => ENNReal.ofReal (g p.2 + C)) :=
    isFiniteMeasure_withDensity_ofReal (Integrable.of_bound hgm.aestronglyMeasurable
      (2 * ‖g‖ + 1) (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hgC p.2))]
        exact hgC' p.2)).hasFiniteIntegral
  set Λ : Measure D := (L.withDensity fun p => ENNReal.ofReal (g p.2 + C)).map Prod.fst
  have hΛ : ∀ f : D →ᵇ ℝ, ∫ x, f x ∂Λ = ∫ p, f p.1 * (g p.2 + C) ∂L := fun f => by
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (zero_le_one.trans (hgC p.2)), mul_comm]
  have hint : ∀ (f : D →ᵇ ℝ) i, ∫ ω, f (Z i ω) * (g (U i ω) + C) ∂μ i =
      ∫ ω, f (Z i ω) * g (U i ω) ∂μ i + C * ∫ ω, f (Z i ω) ∂μ i := fun f i => by
    rw [← integral_const_mul, ← integral_add (integrable_bcf_comp_mul f g (hZ i) (hU i))
      ((integrable_bcf_comp f (hZ i)).const_mul C)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    ring
  have hintL : ∀ f : D →ᵇ ℝ, ∫ p, f p.1 * (g p.2 + C) ∂L =
      ∫ p, f p.1 * g p.2 ∂L + C * ∫ p, f p.1 ∂L := fun f => by
    have h1 : Integrable (fun p : D × E => f p.1 * g p.2) L :=
      integrable_bcf_comp_mul f g measurable_fst measurable_snd
    have h2 : Integrable (fun p : D × E => f p.1) L := integrable_bcf_comp f measurable_fst
    rw [← integral_const_mul, ← integral_add h1 (h2.const_mul C)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only
    ring
  -- the weighted convergence for all bounded continuous `f`
  have hw := tendsto_integral_mul_of_lipschitz_weight (ν := μ) (l := l) hZ
    (V := fun i ω => g (U i ω) + C) (fun i => (g.continuous.measurable.comp (hU i)).add_const C)
    (fun i ω => hgC _) (fun i ω => hgC' _) (Λ := Λ) (fun f hf => by
      rw [hΛ, hintL]
      exact ((h f hf).add ((h0 f hf).const_mul C)).congr fun i => (hint f i).symm) f
  -- the unweighted convergence for all bounded continuous `f`
  have hw0 := tendsto_integral_mul_of_lipschitz_weight (ν := μ) (l := l) hZ
    (V := fun _ _ => (1 : ℝ)) (fun _ => measurable_const) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) (Λ := L.map Prod.fst) (fun f hf => by
      rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
      simpa using h0 f hf) f
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable] at hw0
  simp only [mul_one] at hw0
  rw [hΛ, hintL] at hw
  have := hw.sub (hw0.const_mul C)
  simp only [add_sub_cancel_right] at this
  refine this.congr fun i => ?_
  rw [hint, add_sub_cancel_right]

variable {D E : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [MetricSpace E]
  [MeasurableSpace E] [BorelSpace E] [BorelSpace (D × E)]

/-- **Corollary 1.4.5** (p. 31) with bounded Lipschitz test functions, for Borel measurable
maps: if `E f(Xα) g(Yα) → ∫ f(x) g(y) dL(x, y)` for all bounded Lipschitz `f` and `g`, with `L`
a tight Borel probability measure on `D × E`, then `(Xα, Yα) ⇝ L`. The book allows arbitrary
maps (outer expectations), separable `L` and nonnegative Lipschitz `f, g`; here the maps are
measurable, `L` is tight, and `f, g` range over all bounded Lipschitz functions (equivalent to
the nonnegative ones by adding constants). Compare `weakConv_prod_of_tendsto_mul`, which takes
all bounded continuous `f, g` and arbitrary maps. -/
theorem weakConv_prod_of_tendsto_integral_mul_lipschitz {L : Measure (D × E)}
    [IsProbabilityMeasure L]
    (hL : ∀ ε : ℝ, 0 < ε → ∃ K : Set (D × E), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    {X : ∀ i, Ω i → D} {Y : ∀ i, Ω i → E} (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i))
    (h : ∀ (f : D →ᵇ ℝ) (g : E →ᵇ ℝ), (∃ K, LipschitzWith K f) → (∃ K, LipschitzWith K g) →
      Tendsto (fun i => ∫ ω, f (X i ω) * g (Y i ω) ∂μ i) l (𝓝 (∫ p, f p.1 * g p.2 ∂L))) :
    WeakConv μ (fun i ω => (X i ω, Y i ω)) l L := by
  have h0X : ∀ f : D →ᵇ ℝ, (∃ K, LipschitzWith K f) →
      Tendsto (fun i => ∫ ω, f (X i ω) ∂μ i) l (𝓝 (∫ p, f p.1 ∂L)) := fun f hf => by
    simpa using h f 1 hf lipschitzWith_one_bcf
  have h0Y : ∀ g : E →ᵇ ℝ, (∃ K, LipschitzWith K g) →
      Tendsto (fun i => ∫ ω, g (Y i ω) ∂μ i) l (𝓝 (∫ p, g p.2 ∂L)) := fun g hg => by
    simpa using h 1 g lipschitzWith_one_bcf hg
  -- bounded continuous `f`, bounded Lipschitz `g`
  have hA : ∀ (g : E →ᵇ ℝ), (∃ K, LipschitzWith K g) → ∀ f : D →ᵇ ℝ,
      Tendsto (fun i => ∫ ω, f (X i ω) * g (Y i ω) ∂μ i) l (𝓝 (∫ p, f p.1 * g p.2 ∂L)) :=
    fun g hg => tendsto_integral_mul_of_lipschitz_left hX hY g (fun f hf => h f g hf hg) h0X
  -- the swap
  have hsw : ∀ (F : E × D → ℝ), Measurable F →
      ∫ q, F q ∂(L.map Prod.swap) = ∫ p, F p.swap ∂L := fun F hF =>
    integral_map measurable_swap.aemeasurable hF.aestronglyMeasurable
  -- all bounded continuous `f`, `g`
  have hB : ∀ (f : D →ᵇ ℝ) (g : E →ᵇ ℝ),
      Tendsto (fun i => ∫ ω, f (X i ω) * g (Y i ω) ∂μ i) l (𝓝 (∫ p, f p.1 * g p.2 ∂L)) := by
    intro f g
    have := tendsto_integral_mul_of_lipschitz_left (μ := μ) (l := l) (L := L.map Prod.swap)
      hY hX f
      (fun g' hg' => by
        rw [hsw (fun q => g' q.1 * f q.2) ((g'.continuous.measurable.comp measurable_fst).mul
          (f.continuous.measurable.comp measurable_snd))]
        simp only [Prod.fst_swap, Prod.snd_swap]
        refine ((hA g' hg' f).congr fun i => ?_).trans_eq ?_
        · simp only [mul_comm]
        · simp only [mul_comm])
      (fun g' hg' => by
        rw [hsw (fun q => g' q.1) (g'.continuous.measurable.comp measurable_fst)]
        simpa using h0Y g' hg') g
    rw [hsw (fun q => g q.1 * f q.2) ((g.continuous.measurable.comp measurable_fst).mul
      (f.continuous.measurable.comp measurable_snd))] at this
    simp only [Prod.fst_swap, Prod.snd_swap] at this
    refine (this.congr fun i => ?_).trans_eq ?_
    · simp only [mul_comm]
    · simp only [mul_comm]
  refine weakConv_prod_of_tendsto_mul hL fun f g => ?_
  refine (hB f g).congr fun i => ?_
  rw [outerExp_eq_integral]
  · obtain ⟨Cf, hCf⟩ := isBoundedMap_comp f (X i)
    obtain ⟨Cg, hCg⟩ := isBoundedMap_comp g (Y i)
    exact ⟨Cf * Cg, fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hCf ω) (hCg ω) (abs_nonneg _) ((abs_nonneg _).trans (hCf ω))⟩
  · exact (f.continuous.measurable.comp (hX i)).mul (g.continuous.measurable.comp (hY i))

omit [BorelSpace D] [BorelSpace E] in
/-- A product of tight Borel probability measures satisfies the tightness hypothesis of
`weakConv_prod_of_tendsto_integral_mul_lipschitz`. -/
theorem exists_isCompact_prod_ge {L₁ : Measure D} {L₂ : Measure E} [IsProbabilityMeasure L₁]
    [IsProbabilityMeasure L₂] (h₁ : IsTightMeasureSet {L₁}) (h₂ : IsTightMeasureSet {L₂})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set (D × E), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ (L₁.prod L₂) K := by
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  obtain ⟨K₁, hK₁, hK₁L⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h₁ _ hε2
  obtain ⟨K₂, hK₂, hK₂L⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h₂ _ hε2
  refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, ?_⟩
  have hK : MeasurableSet (K₁ ×ˢ K₂) := (hK₁.prod hK₂).isClosed.measurableSet
  have hc : (L₁.prod L₂) (K₁ ×ˢ K₂)ᶜ ≤ ENNReal.ofReal ε := by
    calc (L₁.prod L₂) (K₁ ×ˢ K₂)ᶜ ≤ (L₁.prod L₂) (K₁ᶜ ×ˢ univ ∪ univ ×ˢ K₂ᶜ) := by
          refine measure_mono fun p hp => ?_
          simp only [mem_compl_iff, mem_prod, not_and_or] at hp
          rcases hp with hp | hp
          · exact Or.inl ⟨hp, mem_univ _⟩
          · exact Or.inr ⟨mem_univ _, hp⟩
      _ ≤ L₁ K₁ᶜ + L₂ K₂ᶜ := by
          refine (measure_union_le _ _).trans (add_le_add ?_ ?_) <;>
            simp [Measure.prod_prod]
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          add_le_add (hK₁L L₁ rfl) (hK₂L L₂ rfl)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  rw [prob_compl_eq_one_sub hK] at hc
  calc ENNReal.ofReal (1 - ε) = 1 - ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
    _ ≤ (L₁.prod L₂) (K₁ ×ˢ K₂) := by
        rw [tsub_le_iff_right]
        calc (1 : ℝ≥0∞) ≤ (L₁.prod L₂) (K₁ ×ˢ K₂) + (1 - (L₁.prod L₂) (K₁ ×ˢ K₂)) :=
              le_add_tsub
          _ ≤ (L₁.prod L₂) (K₁ ×ˢ K₂) + ENNReal.ofReal ε := add_le_add le_rfl hc

end Product

/-! ### Lemma 1.13.4 (i) -/

section Hoeffding

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D E : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [MetricSpace E]
  [MeasurableSpace E] [BorelSpace E] [BorelSpace (D × E)]

/-- **Lemma 1.13.4 (i)** (Hoeffding's trick, p. 79), for random laws. Let `κₙ`, `κ₂ₙ` be random
laws on `D` and `E` (versions of the conditional laws of `Xₙ`, `Yₙ` given `𝓑ₙ`) with
`κₙ → L₁` and `κ₂ₙ → L₂` conditionally in outer probability, and let `Xₙ, Yₙ` be measurable maps
with `E f(Xₙ) g(Yₙ) = E[∫ f dκₙ · ∫ g dκ₂ₙ]` for all bounded Lipschitz `f, g` (display (1.13.3),
conditional independence `Xₙ ⊥⊥ Yₙ | 𝓑ₙ`). If `L₁` and `L₂` are tight, then
`(Xₙ, Yₙ) ⇝ L₁ × L₂`. The book assumes separable limits; the proof is the book's, with
Corollary 1.4.5 in the Lipschitz form `weakConv_prod_of_tendsto_integral_mul_lipschitz`. The
product σ-field on `D × E` is assumed Borel (`[BorelSpace (D × E)]`, e.g. one factor
separable); the book allows nonseparable `D`. -/
theorem weakConv_prod_of_condWeakConvOuterProb {κ : ℕ → Ω → Measure D}
    {κ₂ : ℕ → Ω → Measure E} [∀ n ω, IsProbabilityMeasure (κ n ω)]
    [∀ n ω, IsProbabilityMeasure (κ₂ n ω)] {L₁ : Measure D} {L₂ : Measure E}
    [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂] (hL₁ : IsTightMeasureSet {L₁})
    (hL₂ : IsTightMeasureSet {L₂}) (hκ : CondWeakConvOuterProb μ κ atTop L₁)
    (hκ₂ : CondWeakConvOuterProb μ κ₂ atTop L₂)
    (hm : ∀ n (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      AEStronglyMeasurable (fun ω => ∫ x, f x ∂κ n ω) μ)
    (hm₂ : ∀ n (g : E → ℝ), (∃ C, ∀ x, |g x| ≤ C) → (∃ K, LipschitzWith K g) →
      AEStronglyMeasurable (fun ω => ∫ y, g y ∂κ₂ n ω) μ)
    {X : ℕ → Ω → D} {Y : ℕ → Ω → E} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hXY : ∀ n (f : D → ℝ) (g : E → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (∃ C, ∀ y, |g y| ≤ C) → (∃ K, LipschitzWith K g) →
      ∫ ω, f (X n ω) * g (Y n ω) ∂μ = ∫ ω, (∫ x, f x ∂κ n ω) * ∫ y, g y ∂κ₂ n ω ∂μ) :
    WeakConv (fun _ : ℕ => μ) (fun n ω => (X n ω, Y n ω)) atTop (L₁.prod L₂) := by
  refine weakConv_prod_of_tendsto_integral_mul_lipschitz (exists_isCompact_prod_ge hL₁ hL₂) hX hY
    fun f g hf hg => ?_
  have hfb : ∃ C, ∀ x, |f x| ≤ C := ⟨‖f‖, fun x => by
    rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x⟩
  have hgb : ∃ C, ∀ y, |g y| ≤ C := ⟨‖g‖, fun y => by
    rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm y⟩
  have := hκ.tendsto_integral_mul_integral hκ₂ hfb hf hgb hg
    fun n => (hm n f hfb hf).mul (hm₂ n g hgb hg)
  rw [integral_prod_mul (μ := L₁) (ν := L₂) (fun x => f x) (fun y => g y)]
  exact this.congr fun n => (hXY n f g hfb hf hgb hg).symm

/-- **Lemma 1.13.4**, the closing "in particular" (p. 79), for random laws: if `Xₙ, Yₙ` are
conditionally independent with a common conditional law `κₙ` (the moment identity `hXY`), then
`κₙ → L` conditionally in outer probability if and only if `(Xₙ, Yₙ) ⇝ L × L`. The limit `L` is
tight (the book: separable), and the product σ-field on `D × D` is assumed Borel
(`[BorelSpace (D × D)]`, e.g. `D` separable); the book allows nonseparable `D`. -/
theorem condWeakConvOuterProb_iff_weakConv_prod {κ : ℕ → Ω → Measure D}
    [∀ n ω, IsProbabilityMeasure (κ n ω)] {L : Measure D} [IsProbabilityMeasure L]
    (hL : IsTightMeasureSet {L}) [BorelSpace (D × D)]
    (hm : ∀ n (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      AEStronglyMeasurable (fun ω => ∫ x, f x ∂κ n ω) μ)
    {X Y : ℕ → Ω → D} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hXY : ∀ n (f g : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (∃ C, ∀ x, |g x| ≤ C) → (∃ K, LipschitzWith K g) →
      ∫ ω, f (X n ω) * g (Y n ω) ∂μ = ∫ ω, (∫ x, f x ∂κ n ω) * ∫ y, g y ∂κ n ω ∂μ) :
    CondWeakConvOuterProb μ κ atTop L ↔
      WeakConv (fun _ : ℕ => μ) (fun n ω => (X n ω, Y n ω)) atTop (L.prod L) := by
  constructor
  · intro h
    exact weakConv_prod_of_condWeakConvOuterProb (E := D) hL hL h h hm hm hX hY hXY
  · intro h
    exact (condWeakConvOuterProb_of_weakConv_prod hL hm hX hY hXY h).2

end Hoeffding

/-- Non-vacuity of `weakConv_prod_of_tendsto_integral_mul_lipschitz`: constant maps
`Xα = c`, `Yα = d` with `L = δ_(c, d)`. -/
example (c d : ℝ) : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun (_ : ℕ) (_ : Unit) => (c, d)) atTop (Measure.dirac (c, d)) :=
  weakConv_prod_of_tendsto_integral_mul_lipschitz (X := fun _ _ => c) (Y := fun _ _ => d)
    (μ := fun _ => Measure.dirac ())
    (fun ε hε => ⟨{(c, d)}, isCompact_singleton, by
      rw [Measure.dirac_apply_of_mem (mem_singleton _)]
      exact ENNReal.ofReal_le_one.2 (by linarith)⟩)
    (fun _ => measurable_const) (fun _ => measurable_const)
    (fun f g _ _ => tendsto_const_nhds.congr fun _ => by simp)

/-- Non-vacuity of `condWeakConvOuterProb_iff_weakConv_prod`: deterministic `Xₙ = Yₙ = c`
with conditional law `δ_c`; both sides hold. -/
example (c : ℝ) : CondWeakConvOuterProb (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) =>
      Measure.dirac c) atTop (Measure.dirac c) ↔
    WeakConv (fun _ : ℕ => Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => (c, c)) atTop
      ((Measure.dirac c).prod (Measure.dirac c)) :=
  condWeakConvOuterProb_iff_weakConv_prod (X := fun _ _ => c) (Y := fun _ _ => c)
    isTightMeasureSet_singleton (fun _ _ _ _ => aestronglyMeasurable_const)
    (fun _ => measurable_const) (fun _ => measurable_const) (fun n f g _ _ _ _ => by simp)

/-- Non-vacuity of `weakConv_prod_of_condWeakConvOuterProb`: deterministic `Xₙ = c`, `Yₙ = d`
with conditional laws `δ_c`, `δ_d`. -/
example (c d : ℝ) : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun (_ : ℕ) (_ : Unit) => (c, d)) atTop ((Measure.dirac c).prod (Measure.dirac d)) := by
  have hc : ∀ (D : Type) [PseudoMetricSpace D] [MeasurableSpace D] (L : Measure D),
      CondWeakConvOuterProb (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => L) atTop L := by
    intro D _ _ L
    rw [condWeakConvOuterProb_iff]
    intro ε hε
    have h0 : dBL L L = 0 := by simp [dBL]
    simp [h0, not_lt.2 hε.le]
  exact weakConv_prod_of_condWeakConvOuterProb (X := fun _ _ => c) (Y := fun _ _ => d)
    (μ := Measure.dirac ()) (κ := fun _ _ => Measure.dirac c) (κ₂ := fun _ _ => Measure.dirac d)
    (isTightMeasureSet_singleton) (isTightMeasureSet_singleton) (hc ℝ _) (hc ℝ _)
    (fun _ _ _ _ => aestronglyMeasurable_const) (fun _ _ _ _ => aestronglyMeasurable_const)
    (fun _ => measurable_const) (fun _ => measurable_const)
    (fun n f g _ _ _ _ => by simp)

end EmpiricalProcess
