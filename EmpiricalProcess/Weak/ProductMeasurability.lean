/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SeparatingClasses
import EmpiricalProcess.Weak.ProductSpaces

/-!
# Lemma 1.4.4: joint asymptotic measurability

van der Vaart and Wellner (2023), Lemma 1.4.4 (p. 30, proof pp. 30–31): asymptotically tight
nets `Xα` in `D` and `Yα` in `E` are asymptotically measurable if and only if `(Xα, Yα)` is
asymptotically measurable in `D × E`. The easy half is `AsymptoticallyMeasurable.fst_snd` in
`EmpiricalProcess.Weak.ProductSpaces`; this file proves the converse.

## Main declarations

* `outerExp_sub_innerExp_mul_le`: for `0 ≤ F ≤ a` and `0 ≤ G ≤ b`,
  `E*(FG) − E_*(FG) ≤ b (E* F − E_* F) + a (E* G − E_* G)`.
* `outerExp_sub_innerExp_add_le`, `outerExp_sub_innerExp_smul`: `E* − E_*` is subadditive and
  absolutely homogeneous.
* `bcfTensor f g`: the function `(x, y) ↦ f(x) g(y)` in `C_b(D × E)`; `tensorSubmonoid`.
* **Lemma 1.4.4**: `AsymptoticallyMeasurable.prod` (the converse half) and the equivalence
  `asymptoticallyMeasurable_prod_iff`.

## Deviations from the book

* The book shows `f(Xα)g(Yα)* − f(Xα)g(Yα)_* → 0` in probability through an identity for products
  of measurable covers. Here the corresponding bound is proved for outer and inner expectations
  directly (`outerExp_sub_innerExp_mul_le`), from measurable majorants and minorants, which is
  what the definition of asymptotic measurability needs.
* `D` and `E` are metric spaces (as in the book) so that bounded continuous functions separate
  points; `D × E` carries Mathlib's product metric `max(d, e)`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

section Products

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_of_forall_abs_le {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h ω)

/-- A measurable majorant `U` of `F` with values in `[0, a]` whose integral is within `η` of
`E* F`, and a measurable minorant `V` of `F` with values in `[0, a]` whose integral is within `η`
of `E_* F`, for `0 ≤ F ≤ a`. -/
theorem exists_majorant_minorant {F : Ω → ℝ} {a : ℝ} (hF0 : ∀ ω, 0 ≤ F ω)
    (hFa : ∀ ω, F ω ≤ a) {η : ℝ} (hη : 0 < η) :
    ∃ U V : Ω → ℝ, Measurable U ∧ Measurable V ∧ (∀ ω, V ω ≤ F ω ∧ F ω ≤ U ω) ∧
      (∀ ω, 0 ≤ V ω ∧ U ω ≤ a) ∧
      ∫ ω, U ω ∂μ < outerExp μ F + η ∧ innerExp μ F - η < ∫ ω, V ω ∂μ := by
  have hb : IsBoundedMap F := ⟨a, fun ω => by
    rw [abs_le]; constructor <;> linarith [hF0 ω, hFa ω]⟩
  obtain ⟨U, hUm, hUi, hFU, hU⟩ := exists_measurable_majorant_lt (μ := μ) hb hη
  obtain ⟨U₂, hU₂m, hU₂i, hFU₂, hU₂⟩ := exists_measurable_majorant_lt (μ := μ) hb.neg hη
  refine ⟨fun ω => min (U ω) a, fun ω => max (-U₂ ω) 0, hUm.min measurable_const,
    hU₂m.neg.max measurable_const, fun ω => ⟨max_le (by linarith [hFU₂ ω]) (hF0 ω),
      le_min (hFU ω) (hFa ω)⟩, fun ω => ⟨le_max_right _ _, min_le_right _ _⟩, ?_, ?_⟩
  · refine lt_of_le_of_lt (integral_mono ?_ hUi fun ω => min_le_left _ _) hU
    refine integrable_of_forall_abs_le (hUm.min measurable_const) (C := a) fun ω => ?_
    rw [abs_le]
    constructor
    · linarith [le_min (hFU ω) (hFa ω), hF0 ω, hFa ω]
    · exact min_le_right _ _
  · have h1 : ∫ ω, -U₂ ω ∂μ ≤ ∫ ω, max (-U₂ ω) 0 ∂μ := by
      refine integral_mono hU₂i.neg ?_ fun ω => le_max_left _ _
      refine integrable_of_forall_abs_le (hU₂m.neg.max measurable_const) (C := a) fun ω => ?_
      rw [abs_le]
      constructor
      · linarith [le_max_right (-U₂ ω) 0, hF0 ω, hFa ω]
      · exact max_le (by linarith [hFU₂ ω, hFa ω]) ((hF0 ω).trans (hFa ω))
    rw [integral_neg] at h1
    show -outerExp μ (fun ω => -F ω) - η < _
    linarith

/-- **The product bound** (proof of Lemma 1.4.4, p. 30): for `0 ≤ F ≤ a` and `0 ≤ G ≤ b`,
`E*(FG) − E_*(FG) ≤ b (E* F − E_* F) + a (E* G − E_* G)`. -/
theorem outerExp_sub_innerExp_mul_le {F G : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF0 : ∀ ω, 0 ≤ F ω) (hFa : ∀ ω, F ω ≤ a) (hG0 : ∀ ω, 0 ≤ G ω) (hGb : ∀ ω, G ω ≤ b) :
    outerExp μ (fun ω => F ω * G ω) - innerExp μ (fun ω => F ω * G ω) ≤
      b * (outerExp μ F - innerExp μ F) + a * (outerExp μ G - innerExp μ G) := by
  have hFG : IsBoundedMap fun ω => F ω * G ω := ⟨a * b, fun ω => by
    rw [abs_of_nonneg (mul_nonneg (hF0 ω) (hG0 ω))]
    exact mul_le_mul (hFa ω) (hGb ω) (hG0 ω) ha⟩
  refine le_of_forall_pos_le_add fun η' hη' => ?_
  set η := η' / (2 * (a + b) + 1)
  have hη : 0 < η := by positivity
  obtain ⟨U, V, hUm, hVm, hUV, hUV0, hU, hV⟩ :=
    exists_majorant_minorant (μ := μ) hF0 hFa hη
  obtain ⟨P, Q, hPm, hQm, hPQ, hPQ0, hP, hQ⟩ :=
    exists_majorant_minorant (μ := μ) hG0 hGb hη
  have hUb : ∀ ω, |U ω| ≤ a := fun ω => by
    rw [abs_le]; constructor <;> linarith [(hUV ω).1, (hUV ω).2, (hUV0 ω).1, (hUV0 ω).2]
  have hVb : ∀ ω, |V ω| ≤ a := fun ω => by
    rw [abs_le]; constructor <;> linarith [(hUV ω).1, (hUV ω).2, (hUV0 ω).1, (hUV0 ω).2]
  have hPb : ∀ ω, |P ω| ≤ b := fun ω => by
    rw [abs_le]; constructor <;> linarith [(hPQ ω).1, (hPQ ω).2, (hPQ0 ω).1, (hPQ0 ω).2]
  have hQb : ∀ ω, |Q ω| ≤ b := fun ω => by
    rw [abs_le]; constructor <;> linarith [(hPQ ω).1, (hPQ ω).2, (hPQ0 ω).1, (hPQ0 ω).2]
  have hUi := integrable_of_forall_abs_le (μ := μ) hUm hUb
  have hVi := integrable_of_forall_abs_le (μ := μ) hVm hVb
  have hPi := integrable_of_forall_abs_le (μ := μ) hPm hPb
  have hQi := integrable_of_forall_abs_le (μ := μ) hQm hQb
  have hUPi : Integrable (fun ω => U ω * P ω) μ := integrable_of_forall_abs_le (hUm.mul hPm)
    (C := a * b) fun ω => by rw [abs_mul]; exact mul_le_mul (hUb ω) (hPb ω) (abs_nonneg _) ha
  have hVQi : Integrable (fun ω => V ω * Q ω) μ := integrable_of_forall_abs_le (hVm.mul hQm)
    (C := a * b) fun ω => by rw [abs_mul]; exact mul_le_mul (hVb ω) (hQb ω) (abs_nonneg _) ha
  -- `E*(FG) ≤ ∫ UP` and `∫ VQ ≤ E_*(FG)`
  have h1 : outerExp μ (fun ω => F ω * G ω) ≤ ∫ ω, U ω * P ω ∂μ :=
    outerExp_le_integral hFG (hUm.mul hPm) hUPi fun ω =>
      mul_le_mul (hUV ω).2 (hPQ ω).2 (hG0 ω) ((hF0 ω).trans (hUV ω).2)
  have h2 : ∫ ω, V ω * Q ω ∂μ ≤ innerExp μ (fun ω => F ω * G ω) := by
    have := outerExp_le_integral (μ := μ) (U := fun ω => -(V ω * Q ω)) hFG.neg
      (hVm.mul hQm).neg hVQi.neg fun ω => neg_le_neg
        (mul_le_mul (hUV ω).1 (hPQ ω).1 (hPQ0 ω).1 ((hUV0 ω).1.trans (hUV ω).1))
    rw [integral_neg] at this
    show _ ≤ -outerExp μ (fun ω => -(F ω * G ω))
    linarith
  -- `UP − VQ ≤ a (P − Q) + b (U − V)`
  have h3 : ∫ ω, U ω * P ω ∂μ - ∫ ω, V ω * Q ω ∂μ ≤
      a * (∫ ω, P ω ∂μ - ∫ ω, Q ω ∂μ) + b * (∫ ω, U ω ∂μ - ∫ ω, V ω ∂μ) := by
    have i1 : Integrable (fun ω => a * (P ω - Q ω)) μ := (hPi.sub hQi).const_mul a
    have i2 : Integrable (fun ω => b * (U ω - V ω)) μ := (hUi.sub hVi).const_mul b
    have e1 : ∫ ω, (U ω * P ω - V ω * Q ω) ∂μ = ∫ ω, U ω * P ω ∂μ - ∫ ω, V ω * Q ω ∂μ :=
      integral_sub hUPi hVQi
    have e2 : ∫ ω, (a * (P ω - Q ω) + b * (U ω - V ω)) ∂μ =
        a * (∫ ω, P ω ∂μ - ∫ ω, Q ω ∂μ) + b * (∫ ω, U ω ∂μ - ∫ ω, V ω ∂μ) := by
      rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_sub hPi hQi,
        integral_sub hUi hVi]
    rw [← e1, ← e2]
    refine integral_mono (hUPi.sub hVQi) (i1.add i2) fun ω => ?_
    have hU0 : 0 ≤ U ω := (hUV0 ω).1.trans ((hUV ω).1.trans (hUV ω).2)
    have e : U ω * P ω - V ω * Q ω = U ω * (P ω - Q ω) + Q ω * (U ω - V ω) := by ring
    simp only
    rw [e]
    have hPQd : 0 ≤ P ω - Q ω := by linarith [(hPQ ω).1, (hPQ ω).2]
    have hUVd : 0 ≤ U ω - V ω := by linarith [(hUV ω).1, (hUV ω).2]
    have hQb' : Q ω ≤ b := (hPQ ω).1.trans (hGb ω)
    have := mul_le_mul_of_nonneg_right (hUV0 ω).2 hPQd
    have := mul_le_mul_of_nonneg_right hQb' hUVd
    linarith
  have hηd : η * (2 * (a + b) + 1) = η' := by
    simp only [η]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left hU.le ha, mul_le_mul_of_nonneg_left hV.le ha]

/-- `E* − E_*` is subadditive. -/
theorem outerExp_sub_innerExp_add_le {S T : Ω → ℝ} (hS : IsBoundedMap S) (hT : IsBoundedMap T) :
    outerExp μ (fun ω => S ω + T ω) - innerExp μ (fun ω => S ω + T ω) ≤
      (outerExp μ S - innerExp μ S) + (outerExp μ T - innerExp μ T) := by
  have h1 := outerExp_add_le (μ := μ) hS hT
  have h2 := outerExp_add_le (μ := μ) hS.neg hT.neg
  have e : (fun ω => -(S ω + T ω)) = fun ω => -S ω + -T ω := by funext ω; ring
  simp only [innerExp, e]
  linarith

omit [IsProbabilityMeasure μ] in
/-- `E* − E_*` is invariant under negation. -/
theorem outerExp_sub_innerExp_neg {T : Ω → ℝ} :
    outerExp μ (fun ω => -T ω) - innerExp μ (fun ω => -T ω) = outerExp μ T - innerExp μ T := by
  simp only [innerExp, neg_neg]
  ring

/-- `E* − E_*` is absolutely homogeneous. -/
theorem outerExp_sub_innerExp_smul {T : Ω → ℝ} (hT : IsBoundedMap T) (c : ℝ) :
    outerExp μ (fun ω => c * T ω) - innerExp μ (fun ω => c * T ω) =
      |c| * (outerExp μ T - innerExp μ T) := by
  have hpos : ∀ c : ℝ, 0 < c → outerExp μ (fun ω => c * T ω) - innerExp μ (fun ω => c * T ω) =
      c * (outerExp μ T - innerExp μ T) := by
    intro c hc
    have h1 := outerExp_const_mul (μ := μ) hT hc
    have h2 := outerExp_const_mul (μ := μ) hT.neg hc
    have e : (fun ω => -(c * T ω)) = fun ω => c * -T ω := by funext ω; ring
    simp only [innerExp, e, h1, h2]
    ring
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have := hpos (-c) (neg_pos.2 hc)
    rw [abs_of_neg hc, ← this, ← outerExp_sub_innerExp_neg]
    simp only [neg_mul]
  · simp only [zero_mul, abs_zero]
    simp [innerExp, outerExp_const]
  · rw [abs_of_pos hc]; exact hpos c hc

end Products

/-! ### Products of bounded continuous functions -/

section Tensor

variable {D E : Type*} [PseudoMetricSpace D] [PseudoMetricSpace E]

/-- The bounded continuous function `(x, y) ↦ f(x) g(y)` on `D × E`. -/
noncomputable def bcfTensor (f : D →ᵇ ℝ) (g : E →ᵇ ℝ) : D × E →ᵇ ℝ :=
  f.compContinuous ⟨Prod.fst, continuous_fst⟩ * g.compContinuous ⟨Prod.snd, continuous_snd⟩

@[simp] theorem bcfTensor_apply (f : D →ᵇ ℝ) (g : E →ᵇ ℝ) (p : D × E) :
    bcfTensor f g p = f p.1 * g p.2 := rfl

/-- The products `f ⊗ g` form a submonoid of `C_b(D × E)`. -/
noncomputable def tensorSubmonoid (D E : Type*) [PseudoMetricSpace D] [PseudoMetricSpace E] :
    Submonoid (D × E →ᵇ ℝ) where
  carrier := {h | ∃ f g, h = bcfTensor f g}
  one_mem' := ⟨1, 1, by ext p; simp⟩
  mul_mem' := by
    rintro _ _ ⟨f, g, rfl⟩ ⟨f', g', rfl⟩
    exact ⟨f * f', g * g', by ext p; simp; ring⟩

end Tensor

/-! ### Lemma 1.4.4 -/

section Lemma144

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D E : Type*} [MetricSpace D] [MetricSpace E]
  {X : ∀ i, Ω i → D} {Y : ∀ i, Ω i → E}

/-- `E* f(Xα) g(Yα) − E_* f(Xα) g(Yα) → 0` when `Xα` and `Yα` are asymptotically measurable
(proof of Lemma 1.4.4, p. 30). -/
theorem tendsto_outerExp_sub_innerExp_tensor (hX : AsymptoticallyMeasurable μ X l)
    (hY : AsymptoticallyMeasurable μ Y l) (f : D →ᵇ ℝ) (g : E →ᵇ ℝ) :
    Tendsto (fun i => outerExp (μ i) (fun ω => bcfTensor f g (X i ω, Y i ω)) -
      innerExp (μ i) fun ω => bcfTensor f g (X i ω, Y i ω)) l (𝓝 0) := by
  set a := ‖f‖
  set b := ‖g‖
  have hfa : ∀ x, |f x| ≤ a := fun x => (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm x)
  have hgb : ∀ y, |g y| ≤ b := fun y => (Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm y)
  -- `f(X) g(Y) = F G − b F − a G + a b` with `F = f(X) + a ∈ [0, 2a]`, `G = g(Y) + b ∈ [0, 2b]`
  have bound : ∀ i, outerExp (μ i) (fun ω => bcfTensor f g (X i ω, Y i ω)) -
      innerExp (μ i) (fun ω => bcfTensor f g (X i ω, Y i ω)) ≤
      3 * b * (outerExp (μ i) (fun ω => f (X i ω)) - innerExp (μ i) fun ω => f (X i ω)) +
      3 * a * (outerExp (μ i) (fun ω => g (Y i ω)) - innerExp (μ i) fun ω => g (Y i ω)) := by
    intro i
    set F : Ω i → ℝ := fun ω => f (X i ω) + a
    set G : Ω i → ℝ := fun ω => g (Y i ω) + b
    have hF0 : ∀ ω, 0 ≤ F ω := fun ω => by linarith [neg_le_of_abs_le (hfa (X i ω))]
    have hFa : ∀ ω, F ω ≤ 2 * a := fun ω => by linarith [le_of_abs_le (hfa (X i ω))]
    have hG0 : ∀ ω, 0 ≤ G ω := fun ω => by linarith [neg_le_of_abs_le (hgb (Y i ω))]
    have hGb : ∀ ω, G ω ≤ 2 * b := fun ω => by linarith [le_of_abs_le (hgb (Y i ω))]
    have hfX := isBoundedMap_comp f (X i)
    have hgY := isBoundedMap_comp g (Y i)
    have hFb : IsBoundedMap F := hfX.add_const a
    have hGb' : IsBoundedMap G := hgY.add_const b
    have hFG : IsBoundedMap fun ω => F ω * G ω := ⟨2 * a * (2 * b), fun ω => by
      rw [abs_of_nonneg (mul_nonneg (hF0 ω) (hG0 ω))]
      exact mul_le_mul (hFa ω) (hGb ω) (hG0 ω) (by positivity)⟩
    have hsum : IsBoundedMap fun ω => -b * F ω + -a * G ω :=
      ⟨b * (2 * a) + a * (2 * b), fun ω => by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul, abs_neg]
        · rw [abs_of_nonneg (norm_nonneg g), abs_of_nonneg (hF0 ω)]
          exact mul_le_mul_of_nonneg_left (hFa ω) (norm_nonneg g)
        · rw [abs_of_nonneg (norm_nonneg f), abs_of_nonneg (hG0 ω)]
          exact mul_le_mul_of_nonneg_left (hGb ω) (norm_nonneg f)⟩
    have e : (fun ω => bcfTensor f g (X i ω, Y i ω)) =
        fun ω => (F ω * G ω + (-b * F ω + -a * G ω)) + a * b := by
      funext ω; simp only [bcfTensor_apply, F, G]; ring
    rw [e, outerExp_sub_innerExp_add_const (hFG.add hsum)]
    refine (outerExp_sub_innerExp_add_le hFG hsum).trans ?_
    have h1 := outerExp_sub_innerExp_mul_le (μ := μ i) (by positivity) (by positivity)
      hF0 hFa hG0 hGb
    have h2 := outerExp_sub_innerExp_add_le (μ := μ i)
      (show IsBoundedMap fun ω => -b * F ω from ⟨b * (2 * a), fun ω => by
        rw [abs_mul, abs_neg, abs_of_nonneg (norm_nonneg g), abs_of_nonneg (hF0 ω)]
        exact mul_le_mul_of_nonneg_left (hFa ω) (norm_nonneg g)⟩)
      (show IsBoundedMap fun ω => -a * G ω from ⟨a * (2 * b), fun ω => by
        rw [abs_mul, abs_neg, abs_of_nonneg (norm_nonneg f), abs_of_nonneg (hG0 ω)]
        exact mul_le_mul_of_nonneg_left (hGb ω) (norm_nonneg f)⟩)
    rw [outerExp_sub_innerExp_smul hFb, outerExp_sub_innerExp_smul hGb'] at h2
    have dF : outerExp (μ i) F - innerExp (μ i) F =
        outerExp (μ i) (fun ω => f (X i ω)) - innerExp (μ i) (fun ω => f (X i ω)) :=
      outerExp_sub_innerExp_add_const hfX a
    have dG : outerExp (μ i) G - innerExp (μ i) G =
        outerExp (μ i) (fun ω => g (Y i ω)) - innerExp (μ i) (fun ω => g (Y i ω)) :=
      outerExp_sub_innerExp_add_const hgY b
    rw [dF, dG] at h1 h2
    rw [abs_neg, abs_neg, abs_of_nonneg (norm_nonneg g), abs_of_nonneg (norm_nonneg f)] at h2
    linarith
  have hlim : Tendsto (fun i =>
      3 * b * (outerExp (μ i) (fun ω => f (X i ω)) - innerExp (μ i) fun ω => f (X i ω)) +
      3 * a * (outerExp (μ i) (fun ω => g (Y i ω)) - innerExp (μ i) fun ω => g (Y i ω))) l
      (𝓝 0) := by
    simpa using ((hX f).const_mul (3 * b)).add ((hY g).const_mul (3 * a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun i => ?_) bound
  exact sub_nonneg.2 (innerExp_le_outerExp (isBoundedMap_comp _ _))

/-- **Lemma 1.4.4**, the converse half (p. 30): if `Xα` and `Yα` are asymptotically tight and
asymptotically measurable, then `(Xα, Yα)` is asymptotically measurable in `D × E`. -/
theorem AsymptoticallyMeasurable.prod (hXt : AsymptoticallyTight μ X l)
    (hYt : AsymptoticallyTight μ Y l) (hX : AsymptoticallyMeasurable μ X l)
    (hY : AsymptoticallyMeasurable μ Y l) :
    AsymptoticallyMeasurable μ (fun i ω => (X i ω, Y i ω)) l := by
  have htight := asymptoticallyTight_prod_iff.1 ⟨hXt, hYt⟩
  set A := Algebra.adjoin ℝ ((tensorSubmonoid D E : Submonoid (D × E →ᵇ ℝ)) : Set (D × E →ᵇ ℝ))
    with hAdef
  have hA : ∀ h ∈ A, h ∈ Submodule.span ℝ
      ((tensorSubmonoid D E : Submonoid (D × E →ᵇ ℝ)) : Set (D × E →ᵇ ℝ)) := by
    intro h hh
    have hh' : h ∈ Subalgebra.toSubmodule A := hh
    rwa [hAdef, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hh'
  have key : ∀ h ∈ Submodule.span ℝ
      ((tensorSubmonoid D E : Submonoid (D × E →ᵇ ℝ)) : Set (D × E →ᵇ ℝ)),
      Tendsto (fun i => outerExp (μ i) (fun ω => h (X i ω, Y i ω)) -
        innerExp (μ i) fun ω => h (X i ω, Y i ω)) l (𝓝 0) := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem h hmem =>
      obtain ⟨f, g, rfl⟩ := hmem
      exact tendsto_outerExp_sub_innerExp_tensor hX hY f g
    | zero =>
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun i => ?_
      simp [innerExp, outerExp_const]
    | add h₁ h₂ _ _ ih₁ ih₂ =>
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      have hle : ∀ i, outerExp (μ i) (fun ω => h₁ (X i ω, Y i ω) + h₂ (X i ω, Y i ω)) -
          innerExp (μ i) (fun ω => h₁ (X i ω, Y i ω) + h₂ (X i ω, Y i ω)) ≤
          (outerExp (μ i) (fun ω => h₁ (X i ω, Y i ω)) -
            innerExp (μ i) (fun ω => h₁ (X i ω, Y i ω))) +
          (outerExp (μ i) (fun ω => h₂ (X i ω, Y i ω)) -
            innerExp (μ i) (fun ω => h₂ (X i ω, Y i ω))) := fun i =>
        outerExp_sub_innerExp_add_le (isBoundedMap_comp h₁ _) (isBoundedMap_comp h₂ _)
      have hsum := ih₁.add ih₂
      rw [add_zero] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun i => ?_) hle
      exact sub_nonneg.2 (innerExp_le_outerExp ((isBoundedMap_comp h₁ _).add
        (isBoundedMap_comp h₂ _)))
    | smul c h _ ih =>
      simp only [BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul]
      have e : ∀ i, outerExp (μ i) (fun ω => c * h (X i ω, Y i ω)) -
          innerExp (μ i) (fun ω => c * h (X i ω, Y i ω)) =
          |c| * (outerExp (μ i) (fun ω => h (X i ω, Y i ω)) -
            innerExp (μ i) (fun ω => h (X i ω, Y i ω))) := fun i =>
        outerExp_sub_innerExp_smul (isBoundedMap_comp h _) c
      simp_rw [e]
      simpa using ih.const_mul |c|
  refine htight.asymptoticallyMeasurable_of_subalgebra A.toNonUnitalSubalgebra ?_
    fun h hh => key h (hA h hh)
  -- `A` separates points
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hxy
  have hmem : ∀ f g, bcfTensor f g ∈ A.toNonUnitalSubalgebra := fun f g =>
    Algebra.subset_adjoin ⟨f, g, rfl⟩
  by_cases h₁ : x₁ = y₁
  · have h₂ : x₂ ≠ y₂ := fun h => hxy (Prod.ext h₁ h)
    let g : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun z => min (dist z x₂) 1, by fun_prop⟩ 1 fun a b => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        rw [abs_le]
        constructor <;> linarith [min_le_right (dist a x₂) 1, min_le_right (dist b x₂) 1,
          le_min (dist_nonneg (x := a) (y := x₂)) zero_le_one,
          le_min (dist_nonneg (x := b) (y := x₂)) zero_le_one]
    refine ⟨bcfTensor 1 g, hmem 1 g, ?_⟩
    show 1 * min (dist x₂ x₂) 1 ≠ 1 * min (dist y₂ x₂) 1
    rw [dist_self, one_mul, one_mul, min_eq_left zero_le_one]
    exact (lt_min (dist_pos.2 (Ne.symm h₂)) one_pos).ne
  · let f : D →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun z => min (dist z x₁) 1, by fun_prop⟩ 1 fun a b => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        rw [abs_le]
        constructor <;> linarith [min_le_right (dist a x₁) 1, min_le_right (dist b x₁) 1,
          le_min (dist_nonneg (x := a) (y := x₁)) zero_le_one,
          le_min (dist_nonneg (x := b) (y := x₁)) zero_le_one]
    refine ⟨bcfTensor f 1, hmem f 1, ?_⟩
    show min (dist x₁ x₁) 1 * 1 ≠ min (dist y₁ x₁) 1 * 1
    rw [dist_self, mul_one, mul_one, min_eq_left zero_le_one]
    exact (lt_min (dist_pos.2 (Ne.symm h₁)) one_pos).ne

/-- **Lemma 1.4.4** (p. 30): asymptotically tight nets `Xα` and `Yα` are asymptotically
measurable if and only if `(Xα, Yα)` is asymptotically measurable in `D × E`. -/
theorem asymptoticallyMeasurable_prod_iff (hXt : AsymptoticallyTight μ X l)
    (hYt : AsymptoticallyTight μ Y l) :
    (AsymptoticallyMeasurable μ X l ∧ AsymptoticallyMeasurable μ Y l) ↔
      AsymptoticallyMeasurable μ (fun i ω => (X i ω, Y i ω)) l :=
  ⟨fun h => AsymptoticallyMeasurable.prod hXt hYt h.1 h.2, fun h => h.fst_snd⟩

end Lemma144

end EmpiricalProcess
