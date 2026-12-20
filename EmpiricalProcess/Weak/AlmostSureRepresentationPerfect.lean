/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Outer.Real
import Mathlib.Probability.ProductMeasure

/-!
# Perfect maps and the nonmeasurable almost sure representation

van der Vaart and Wellner (2023), §1.2, pp. 9–10 (perfect maps), and §1.10, Theorem 1.10.4 (ii)
and Addendum 1.10.5, pp. 58–61.

## Perfect maps

A measurable map `φ : (Ω̃, P̃) → (Ω, P̃ ∘ φ⁻¹)` is *perfect* (p. 9) if `(T ∘ φ)* = T* ∘ φ`
almost surely for every bounded `T : Ω → ℝ`. The library works with the equivalent set-level
property `PreservesOuterMeasure φ P̃ P`: `φ` is measurable and `P̃*(φ⁻¹ S) = P*(S)` for every
set `S` (Mathlib's `Measure` applied to an arbitrary set is the outer measure). The book notes
(p. 10) that perfectness implies this; the converse is
`PreservesOuterMeasure.measurableCover_comp_ae_eq`, which gives `(T ∘ φ)* = T* ∘ φ` for every
`[0, ∞]`-valued `T` (no boundedness needed), and `preservesOuterMeasure_iff` records the
equivalence with the `[0, ∞]`-valued form of perfectness. The book's form for bounded real `T`
follows from it by adding a constant (Lemma 1.2.2 (i) with measurable `S`); its consequence
`E*T(φ) = E*T` is `PreservesOuterMeasure.outerExp_comp`.

## Main declarations

* `PreservesOuterMeasure`, `PreservesOuterMeasure.measurableCover_comp_ae_eq` (perfectness,
  p. 9), `PreservesOuterMeasure.outerLIntegral_comp`, `PreservesOuterMeasure.outerExp_comp`
  (`E*T(φ) = E*T` for bounded real `T`, p. 10).
* `preservesOuterMeasure_fst`: **Lemma 1.2.5** (p. 10) in set form, for an arbitrary first
  factor and a probability measure as second factor (the cover form is
  `measurableCover_comp_fst_ae_eq` in `Outer.Product`).
* `preservesOuterMeasure_eval_infinitePi`: coordinate projections of arbitrary products of
  probability measures are perfect (the fact used in step (v) of the proof of Theorem 1.10.4).
* `exists_preservesOuterMeasure_almostUniform`: the construction of Theorem 1.10.4 with
  **Addendum 1.10.5** including the perfectness of the maps `φα`.
* `exists_almostSureRepresentation_outerExp`: **Theorem 1.10.4** (i) and (ii), nonmeasurable
  maps, for nontrivial index filters, with Example 1.10.6 in its docstring.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Maps preserving outer measures -/

section Perfect

variable {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']

/-- `φ : Ω' → Ω` is measurable and preserves outer measures: `P(φ⁻¹ S) = μ(S)` for **every** set
`S ⊆ Ω` (both sides are outer measures). For finite measures this is equivalent to perfectness of
`φ` in the sense of p. 9 (`preservesOuterMeasure_iff`). -/
def PreservesOuterMeasure (φ : Ω' → Ω) (P : Measure Ω') (μ : Measure Ω) : Prop :=
  Measurable φ ∧ ∀ s : Set Ω, P (φ ⁻¹' s) = μ s

variable {φ : Ω' → Ω} {P : Measure Ω'} {μ : Measure Ω}

theorem PreservesOuterMeasure.measurable (h : PreservesOuterMeasure φ P μ) : Measurable φ := h.1

theorem PreservesOuterMeasure.measure_preimage (h : PreservesOuterMeasure φ P μ) (s : Set Ω) :
    P (φ ⁻¹' s) = μ s := h.2 s

theorem PreservesOuterMeasure.measurePreserving (h : PreservesOuterMeasure φ P μ) :
    MeasurePreserving φ P μ :=
  ⟨h.1, Measure.ext fun s hs => by rw [Measure.map_apply h.1 hs, h.2 s]⟩

theorem preservesOuterMeasure_id (P : Measure Ω) : PreservesOuterMeasure id P P :=
  ⟨measurable_id, fun _ => rfl⟩

theorem PreservesOuterMeasure.comp {ψ : Ω'' → Ω'} {Q : Measure Ω''}
    (hφ : PreservesOuterMeasure φ P μ) (hψ : PreservesOuterMeasure ψ Q P) :
    PreservesOuterMeasure (φ ∘ ψ) Q μ :=
  ⟨hφ.1.comp hψ.1, fun s => by rw [preimage_comp, hψ.2, hφ.2]⟩

/-- A measure-preserving measurable equivalence preserves outer measures. -/
theorem preservesOuterMeasure_of_measurableEquiv (e : Ω' ≃ᵐ Ω)
    (he : MeasurePreserving e P μ) : PreservesOuterMeasure e P μ :=
  ⟨e.measurable, fun s => by rw [← he.map_eq, e.map_apply]⟩

/-- **Lemma 1.2.5** (p. 10), set form: the first coordinate projection of a product of an
arbitrary measure and a probability measure preserves outer measures. Compare the cover form
`measurableCover_comp_fst_ae_eq` (`Outer.Product`), for a finite first factor. -/
theorem preservesOuterMeasure_fst {ν : Measure Ω'} [IsProbabilityMeasure ν] :
    PreservesOuterMeasure (Prod.fst : Ω × Ω' → Ω) (μ.prod ν) μ :=
  ⟨measurable_fst, fun s => by
    rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]⟩

/-- The second coordinate projection, likewise. -/
theorem preservesOuterMeasure_snd {ν : Measure Ω'} [SFinite ν] [IsProbabilityMeasure μ] :
    PreservesOuterMeasure (Prod.snd : Ω × Ω' → Ω') (μ.prod ν) ν :=
  ⟨measurable_snd, fun s => by
    rw [← univ_prod, Measure.prod_prod, measure_univ, one_mul]⟩

/-- **Perfectness** (p. 9): a map preserving outer measures between finite measure spaces
satisfies `(T ∘ φ)* = T* ∘ φ` almost surely, for every `T : Ω → [0, ∞]` (the book: bounded real
`T`; no boundedness is needed here). -/
theorem PreservesOuterMeasure.measurableCover_comp_ae_eq [IsFiniteMeasure P] [IsFiniteMeasure μ]
    (h : PreservesOuterMeasure φ P μ) (T : Ω → ℝ≥0∞) :
    measurableCover P (T ∘ φ) =ᵐ[P] measurableCover μ T ∘ φ := by
  refine (measurableCover_ae_le ((measurable_measurableCover μ T).comp h.1)
    (Eventually.of_forall fun ω => le_measurableCover μ T (φ ω))).antisymm ?_
  -- for each rational level, the pulled-back hull lies a.s. in the hull for `P`
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂P,
      φ ω ∈ toMeasurable μ {x | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < T x} →
        ω ∈ toMeasurable P {ω | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < (T ∘ φ) ω} := by
    intro q
    set A := toMeasurable μ {x | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < T x}
    set B := toMeasurable P {ω | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < (T ∘ φ) ω}
    have hA : MeasurableSet (φ ⁻¹' A) := h.1 (measurableSet_toMeasurable _ _)
    have hB : MeasurableSet B := measurableSet_toMeasurable _ _
    have hBA : P (B \ φ ⁻¹' A) = 0 :=
      measure_toMeasurable_diff_eq_zero hA fun ω hω => subset_toMeasurable μ _ hω
    have hPA : P (φ ⁻¹' A) = P B := by
      rw [h.2, measure_toMeasurable, measure_toMeasurable, ← h.2]
      rfl
    have hnull : P (φ ⁻¹' A \ B) = 0 := by
      have h1 : P (φ ⁻¹' A ∩ B) + P (φ ⁻¹' A \ B) = P (φ ⁻¹' A) :=
        measure_inter_add_sdiff _ hB
      have h2 : P (B ∩ φ ⁻¹' A) + P (B \ φ ⁻¹' A) = P B := measure_inter_add_sdiff _ hA
      rw [hBA, add_zero, inter_comm] at h2
      rw [h2, hPA] at h1
      have hfin : P B ≠ ⊤ := measure_ne_top _ _
      have := (ENNReal.add_right_inj hfin).1 (h1.trans (add_zero _).symm)
      exact this
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hnull
    simp only [Classical.not_imp, mem_ofPred_eq] at hω
    exact ⟨hω.1, hω.2⟩
  filter_upwards [ae_all_iff.2 hq] with ω hω
  refine iSup_le fun q => ?_
  by_cases hm : φ ω ∈ toMeasurable μ {x | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < T x}
  · rw [indicator_of_mem hm]
    refine le_trans ?_ (le_iSup _ q)
    exact (indicator_of_mem (hω q hm) fun _ => ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)).symm.le
  · rw [indicator_of_notMem hm]
    exact zero_le

/-- Consequence of perfectness: `E*(T ∘ φ) = E*T` for `T : Ω → [0, ∞]` (p. 10). -/
theorem PreservesOuterMeasure.outerLIntegral_comp [IsFiniteMeasure P] [IsFiniteMeasure μ]
    (h : PreservesOuterMeasure φ P μ) (T : Ω → ℝ≥0∞) :
    outerLIntegral P (T ∘ φ) = outerLIntegral μ T := by
  rw [outerLIntegral_eq_lintegral_measurableCover, outerLIntegral_eq_lintegral_measurableCover,
    lintegral_congr_ae (h.measurableCover_comp_ae_eq T)]
  show ∫⁻ a, measurableCover μ T (φ a) ∂P = _
  rw [← lintegral_map (measurable_measurableCover μ T) h.1, h.measurePreserving.map_eq]

/-- Consequence of perfectness: `E*T(φ) = E*T` for bounded real `T` (p. 10, "It is exactly the
property that ensures that `E*T ∘ φ = ∫ T* dP̃ ∘ φ⁻¹`"). -/
theorem PreservesOuterMeasure.outerExp_comp [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (h : PreservesOuterMeasure φ P μ) {T : Ω → ℝ} (hT : IsBoundedMap T) :
    outerExp P (T ∘ φ) = outerExp μ T := by
  have hT₀ := hT
  obtain ⟨C, hC⟩ := hT₀
  have hT' : IsBoundedMap fun x => T x + C := hT.add_const C
  have hTφ : IsBoundedMap (T ∘ φ) := ⟨C, fun ω => hC (φ ω)⟩
  have hTφ' : IsBoundedMap fun ω => (T ∘ φ) ω + C := hTφ.add_const C
  have h0 : ∀ x, 0 ≤ T x + C := fun x => by linarith [neg_abs_le (T x), hC x]
  have e1 := outerExp_add_const (μ := μ) hT C
  have e2 := outerExp_add_const (μ := P) hTφ C
  rw [outerExp_eq_toReal_outerLIntegral hT' h0] at e1
  rw [outerExp_eq_toReal_outerLIntegral hTφ' fun ω => h0 (φ ω)] at e2
  have := h.outerLIntegral_comp fun x => ENNReal.ofReal (T x + C)
  have e3 : (outerLIntegral P fun ω => ENNReal.ofReal ((T ∘ φ) ω + C)) =
      outerLIntegral μ fun x => ENNReal.ofReal (T x + C) := this
  rw [e3] at e2
  linarith

/-- The converse: a perfect map preserves outer measures. Perfectness for indicators of sets
suffices. Together with `PreservesOuterMeasure.measurableCover_comp_ae_eq` this shows that the
set-level property is equivalent to perfectness (p. 9) for finite measures. The right side is
the `[0, ∞]`-valued form of perfectness; the book's form for bounded real `T` follows from it by
adding a constant (Lemma 1.2.2 (i) with measurable `S`). -/
theorem preservesOuterMeasure_iff [IsFiniteMeasure P] [IsFiniteMeasure μ] :
    PreservesOuterMeasure φ P μ ↔ MeasurePreserving φ P μ ∧
      ∀ T : Ω → ℝ≥0∞, measurableCover P (T ∘ φ) =ᵐ[P] measurableCover μ T ∘ φ := by
  refine ⟨fun h => ⟨h.measurePreserving, h.measurableCover_comp_ae_eq⟩, fun ⟨hφ, hT⟩ => ?_⟩
  refine ⟨hφ.measurable, fun s => ?_⟩
  have h1 := hT (s.indicator fun _ => 1)
  rw [measure_eq_outerLIntegral_indicator, measure_eq_outerLIntegral_indicator,
    outerLIntegral_eq_lintegral_measurableCover, outerLIntegral_eq_lintegral_measurableCover]
  have hind : ((φ ⁻¹' s).indicator fun _ => (1 : ℝ≥0∞)) = (s.indicator fun _ => 1) ∘ φ := by
    ext ω; by_cases hω : φ ω ∈ s <;> simp [hω]
  rw [hind, lintegral_congr_ae h1]
  show ∫⁻ a, measurableCover μ _ (φ a) ∂P = _
  rw [← lintegral_map (measurable_measurableCover μ _) hφ.measurable, hφ.map_eq]

end Perfect

/-! ### Coordinate projections of infinite products -/

section InfinitePi

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, IsProbabilityMeasure (μ i)]

/-- Splitting an infinite product of probability measures along a predicate on the index set. -/
theorem infinitePi_prod_map_piEquivPiSubtypeProd_symm (p : ι → Prop) [DecidablePred p] :
    ((Measure.infinitePi fun j : Subtype p => μ j).prod
      (Measure.infinitePi fun j : {j // ¬ p j} => μ j)).map
      (MeasurableEquiv.piEquivPiSubtypeProd X p).symm = Measure.infinitePi μ := by
  classical
  refine Measure.eq_infinitePi μ fun s t ht => ?_
  rw [Measure.map_apply (MeasurableEquiv.measurable _)
    (MeasurableSet.pi s.countable_toSet fun j hj => ht j hj)]
  have hset : (MeasurableEquiv.piEquivPiSubtypeProd X p).symm ⁻¹' Set.pi ↑s t =
      Set.pi ((s.subtype p : Finset (Subtype p)) : Set (Subtype p)) (fun j => t j) ×ˢ
        Set.pi ((s.subtype fun j => ¬ p j : Finset {j // ¬ p j}) : Set {j // ¬ p j})
          (fun j => t j) := by
    ext ⟨a, b⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_subtype]
    constructor
    · intro H
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · have := H j hj
        simpa [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, j.2] using this
      · have := H j hj
        simpa [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, j.2] using this
    · rintro ⟨Ha, Hb⟩ j hj
      by_cases hp : p j
      · have := Ha ⟨j, hp⟩ hj
        simpa [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hp] using this
      · have := Hb ⟨j, hp⟩ hj
        simpa [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hp] using this
  rw [hset, Measure.prod_prod,
    Measure.infinitePi_pi (fun j : Subtype p => μ j) (s := s.subtype p) (t := fun j => t j)
      (fun j hj => ht j (Finset.mem_subtype.mp hj)),
    Measure.infinitePi_pi (fun j : {j // ¬ p j} => μ j) (s := s.subtype fun j => ¬ p j)
      (t := fun j => t j) (fun j hj => ht j (Finset.mem_subtype.mp hj)),
    Finset.prod_subtype_eq_prod_filter (f := fun j => μ j (t j)),
    Finset.prod_subtype_eq_prod_filter (f := fun j => μ j (t j)),
    Finset.prod_filter_mul_prod_filter_not]

/-- **Coordinate projections of products are perfect** (Lemma 1.2.5, p. 10, for an arbitrary
product of probability measures): `Q*(ω_i ∈ S) = μᵢ*(S)` for every set `S`. -/
theorem preservesOuterMeasure_eval_infinitePi (i : ι) :
    PreservesOuterMeasure (Function.eval i) (Measure.infinitePi μ) (μ i) := by
  classical
  refine ⟨measurable_pi_apply i, fun S => ?_⟩
  set p : ι → Prop := fun j => j = i
  set e := MeasurableEquiv.piEquivPiSubtypeProd X p
  have hpres : MeasurePreserving e.symm ((Measure.infinitePi fun j : Subtype p => μ j).prod
      (Measure.infinitePi fun j : {j // ¬ p j} => μ j)) (Measure.infinitePi μ) :=
    ⟨e.symm.measurable, infinitePi_prod_map_piEquivPiSubtypeProd_symm μ p⟩
  have h1 := (preservesOuterMeasure_of_measurableEquiv e.symm hpres).2 (Function.eval i ⁻¹' S)
  rw [← h1]
  have hset : e.symm ⁻¹' (Function.eval i ⁻¹' S) =
      (Function.eval (⟨i, rfl⟩ : Subtype p) ⁻¹' S) ×ˢ univ := by
    ext ⟨a, b⟩
    simp [e, p, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  rw [hset, Measure.prod_prod, measure_univ, mul_one]
  -- the product over the one-point index set `{i}`
  let u : Unique (Subtype p) := ⟨⟨⟨i, rfl⟩⟩, fun j => Subtype.ext j.2⟩
  have hU : MeasurePreserving (MeasurableEquiv.piUnique fun j : Subtype p => X j)
      (Measure.infinitePi fun j : Subtype p => μ j) (μ i) :=
    measurePreserving_eval_infinitePi (fun j : Subtype p => μ j) ⟨i, rfl⟩
  exact (preservesOuterMeasure_of_measurableEquiv _ hU).2 S

end InfinitePi

/-! ### The almost sure representation with perfect maps -/

section Representation

universe u v w

/-- **The almost sure representation theorem with perfect maps** (Theorem 1.10.4 and
Addendum 1.10.5, pp. 58–61, steps (i)–(v) of the proof). Same statement and construction as
`exists_measurePreserving_almostUniform`, with the maps `φα` (and `φ∞`) now **perfect** in the
form `PreservesOuterMeasure`: `P̃*(φα⁻¹ S) = Pα*(S)` for every set `S ⊆ Ωα`. This is the
perfectness asserted by Addendum 1.10.5.

Step (v) of the book's proof computes measurable covers through the coordinate projections of
the product. Here the outer measure of `φα⁻¹ S` is bounded below directly: a measurable hull `W`
of `φα⁻¹ S` contains the product sets `{ξ > 1 − εα} × {ωα ∈ S}` and
`{X∞ ∈ Bⱼ} × {ξ ≤ 1 − εα} × {ωαⱼ ∈ S}`, whose outer measures factor (`Measure.prod_prod` holds
for arbitrary sets); the coordinate projections of the infinite products preserve outer
measures (`preservesOuterMeasure_eval_infinitePi`); and the mixture identity (1.10.9) holds as
an identity of measures, hence of outer measures.

The deviations are those of `exists_measurePreserving_almostUniform`: nontrivial index filters
only, (1.10.8) required also for `i = 0`, and `Pα` in place of `Pα(· | Aⱼ^α)` when
`Pα(Aⱼ^α) = 0`. -/
theorem exists_preservesOuterMeasure_almostUniform {ι : Type u} {Ω : ι → Type v}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter ι} {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
    {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L] (h : WeakConv μ X l L)
    (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ L Sᶜ = 0)
    (hl : ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ Tendsto δ l (𝓝 0))
    {Ωinf : Type w} [MeasurableSpace Ωinf] {Pinf : Measure Ωinf} [IsProbabilityMeasure Pinf]
    {Xinf : Ωinf → D} (hXinf : Measurable Xinf) (hlaw : Pinf.map Xinf = L) :
    ∃ (Ω' : Type (max u v w)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (φ : ∀ i, Ω' → Ω i)
      (φinf : Ω' → Ωinf), IsProbabilityMeasure P' ∧ (∀ i, PreservesOuterMeasure (φ i) P' (μ i)) ∧
      PreservesOuterMeasure φinf P' Pinf ∧
      ∀ δ : ℝ, 0 < δ → ∃ A : Set Ω', MeasurableSet A ∧ P' A ≤ ENNReal.ofReal δ ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ ω ∈ Aᶜ, dist (X i (φ i ω)) (Xinf (φinf ω)) ≤ η := by
  classical
  -- step (i): partitions
  choose k J hJm hJk hJfr hJd hJ0 using fun m : ℕ =>
    exists_continuity_partition hsep (L := L) (ε := 1 / ((m : ℝ) + 1)) (by positivity)
      (η := (2⁻¹ : ℝ≥0∞) ^ m) (ENNReal.pow_pos (by norm_num) m)
  set e : ℕ → ℝ≥0∞ := fun m => ((m : ℝ≥0∞) + 1)⁻¹ with hedef
  have he0 : ∀ m, e m ≠ 0 := fun m => ENNReal.inv_ne_zero.2 (by simp)
  have he1 : ∀ m, e m ≤ 1 := fun m => ENNReal.inv_le_one.2 le_add_self
  have he1' : ∀ m, 1 ≤ m → 1 - e m ≠ 0 := fun m hm => by
    refine (tsub_pos_of_lt (ENNReal.inv_lt_one.2 ?_)).ne'
    have h1 : (1 : ℝ≥0∞) ≤ m := by exact_mod_cast hm
    exact ENNReal.one_lt_two.trans_le (by rw [← one_add_one_eq_two]; exact add_le_add h1 le_rfl)
  set B : ℕ → ℕ → Set D := fun m j => J m ⁻¹' {j} with hBdef
  have hBm : ∀ m j, MeasurableSet (B m j) := fun m j => (hJm m) (measurableSet_singleton j)
  have hBdisj : ∀ m, Pairwise (Function.onFun Disjoint (B m)) := fun m j j' hjj' =>
    disjoint_left.2 fun x hx hx' => hjj' (hx.symm.trans hx')
  have hBsum : ∀ m, ∑' j, L (B m j) = 1 := fun m => by
    rw [← measure_iUnion (hBdisj m) (hBm m)]
    rw [show (⋃ j, B m j) = univ from eq_univ_of_forall fun x => mem_iUnion.2 ⟨J m x, rfl⟩,
      measure_univ]
  have hBempty : ∀ m j, k m < j → L (B m j) = 0 := fun m j hj => by
    rw [show B m j = ∅ from eq_empty_of_forall_notMem fun x hx => by
      have : J m x = j := hx
      have := hJk m x
      omega]
    exact measure_empty
  -- step (ii): the net `εα = 1/(Mα + 1)` and (1.10.7)
  set P : ℕ → ι → Prop := fun m i => ∀ j ≤ k m,
    (1 - e m) * L (B m j) + μ i {ω | X i ω ∈ (B m j)ᶜ} ≤ 1 with hPdef
  have hP0 : ∀ i, P 0 i := fun i j _ => by
    simp only [hedef, Nat.cast_zero, zero_add, inv_one, tsub_self, zero_mul]
    exact prob_le_one
  have hP : ∀ m, ∀ᶠ i in l, P m i := by
    intro m
    have hPj : ∀ j, ∀ᶠ i in l, (1 - e m) * L (B m j) + μ i {ω | X i ω ∈ (B m j)ᶜ} ≤ 1 := by
      intro j
      by_cases hL : L (B m j) = 0
      · exact Eventually.of_forall fun i => by rw [hL, mul_zero, zero_add]; exact prob_le_one
      · have hlt : L (B m j)ᶜ < L (B m j)ᶜ + e m * L (B m j) :=
          ENNReal.lt_add_right (measure_ne_top _ _) (mul_ne_zero (he0 m) hL)
        have hev := eventually_lt_of_limsup_lt ((h.limsup_measure_le_of_null_frontier
          (B := (B m j)ᶜ) (by rw [frontier_compl]; exact hJfr m j)).trans_lt hlt)
        filter_upwards [hev] with i hi
        calc (1 - e m) * L (B m j) + μ i {ω | X i ω ∈ (B m j)ᶜ}
            ≤ (1 - e m) * L (B m j) + (L (B m j)ᶜ + e m * L (B m j)) := add_le_add le_rfl hi.le
          _ = ((1 - e m) + e m) * L (B m j) + L (B m j)ᶜ := by ring
          _ = 1 := by
            rw [tsub_add_cancel_of_le (he1 m), one_mul, measure_add_measure_compl (hBm m j),
              measure_univ]
    filter_upwards [(Filter.eventually_all_finset (Finset.range (k m + 1))).2
      fun j _ => hPj j] with i hi j hj
    exact hi j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  obtain ⟨M, hM, hMP⟩ := exists_tendsto_atTop_of_eventually hl P hP0 hP
  -- step (iii): the sets `Aⱼ^α`
  set Kr : ∀ i, ℕ → Set (Ω i) := fun i j => kernelSet (μ i) {ω | X i ω ∈ B (M i) j}
    with hKrdef
  have hKsub : ∀ i j, Kr i j ⊆ {ω | X i ω ∈ B (M i) j} := fun i j => kernelSet_subset _ _
  set A : ∀ i, ℕ → Set (Ω i) := fun i j => if j = 0 then (⋃ j', Kr i (j' + 1))ᶜ else Kr i j
    with hAdef
  have hA0 : ∀ i, A i 0 = (⋃ j', Kr i (j' + 1))ᶜ := fun i =>
    ite_eq_left_iff.2 fun h => absurd rfl h
  have hAs : ∀ i j, A i (j + 1) = Kr i (j + 1) := fun i j =>
    ite_eq_right_iff.2 fun h => absurd h (Nat.succ_ne_zero j)
  have hAm : ∀ i j, MeasurableSet (A i j) := fun i j => by
    rcases j with _ | j
    · rw [hA0]; exact (MeasurableSet.iUnion fun j' => measurableSet_kernelSet _ _).compl
    · rw [hAs]; exact measurableSet_kernelSet _ _
  have hAdisj : ∀ i, Pairwise (Function.onFun Disjoint (A i)) := by
    intro i j j' hne
    simp only [Function.onFun]
    rcases j with _ | j <;> rcases j' with _ | j'
    · exact absurd rfl hne
    · rw [hA0, hAs]; exact disjoint_left.2 fun x hx hx' => hx (mem_iUnion.2 ⟨j', hx'⟩)
    · rw [hA0, hAs]; exact disjoint_left.2 fun x hx' hx => hx (mem_iUnion.2 ⟨j, hx'⟩)
    · rw [hAs, hAs]
      exact disjoint_left.2 fun x hx hx' => hne ((hKsub i _ hx).symm.trans (hKsub i _ hx'))
  have hAcov : ∀ i, ⋃ j, A i j = univ := fun i => eq_univ_of_forall fun x => by
    by_cases hx : x ∈ ⋃ j', Kr i (j' + 1)
    · obtain ⟨j', h'⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨j' + 1, by rw [hAs]; exact h'⟩
    · exact mem_iUnion.2 ⟨0, by rw [hA0]; exact hx⟩
  have hw : ∀ i j, (1 - e (M i)) * L (B (M i) j) ≤ μ i (A i j) := by
    intro i j
    have hKr : ∀ j ≤ k (M i), (1 - e (M i)) * L (B (M i) j) ≤ μ i (Kr i j) := fun j hj => by
      rw [hKrdef, measure_kernelSet]
      exact ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) (hMP i j hj)
    rcases j with _ | j
    · refine (hKr 0 (Nat.zero_le _)).trans (measure_mono fun x hx => ?_)
      rw [hA0]
      intro hx'
      obtain ⟨j', h'⟩ := mem_iUnion.1 hx'
      have h1 : J (M i) (X i x) = 0 := hKsub i 0 hx
      have h2 : J (M i) (X i x) = j' + 1 := hKsub i _ h'
      omega
    · rw [hAs]
      by_cases hj : j + 1 ≤ k (M i)
      · exact hKr _ hj
      · rw [hBempty _ _ (by omega), mul_zero]; exact zero_le
  -- the mixtures `μα` of (1.10.9)
  set μα : ∀ i, Measure (Ω i) := fun i =>
    mixMeasure (μ i) (A i) (fun j => L (B (M i) j)) (e (M i)) with hμαdef
  have : ∀ i, IsProbabilityMeasure (μα i) := fun i =>
    mixMeasure_isProbabilityMeasure (hAm i) (hAdisj i) (hAcov i) (he0 _) (he1 _) (hw i)
      (hBsum _)
  have hid : ∀ i (S : Set (Ω i)), MeasurableSet S →
      e (M i) * μα i S + (1 - e (M i)) *
        ∑' j, L (B (M i) j) * (μ i)[S | posSet (μ i) (A i j)] = μ i S := fun i S hS =>
    mixMeasure_identity (hAm i) (hAdisj i) (hAcov i) (he0 _) (he1 _) (hw i) hS
  -- the conditional coordinates
  set A' : ∀ i, ℕ → Set (Ω i) := fun i j => posSet (μ i) (A i j) with hA'def
  have hA'm : ∀ i j, MeasurableSet (A' i j) := fun i j => measurableSet_posSet (hAm _ _)
  set ν : ∀ i j, Measure (A' i j) := fun i j => ((μ i)[|A' i j]).comap Subtype.val
    with hνdef
  have hνS : ∀ i j (S : Set (Ω i)), MeasurableSet S →
      ν i j (Subtype.val ⁻¹' S) = (μ i)[S | A' i j] := by
    intro i j S hS
    rw [hνdef, Measure.comap_apply _ Subtype.val_injective
      (fun s hs => (MeasurableEmbedding.subtypeVal (hA'm i j)).measurableSet_image' hs) _
      (measurable_subtypeVal hS), Subtype.image_preimage_coe, cond_inter_self (hA'm i j)]
  have : ∀ i j, IsProbabilityMeasure (ν i j) := fun i j => by
    have h1 := hνS i j univ MeasurableSet.univ
    rw [preimage_univ] at h1
    have := cond_isProbabilityMeasure (μ := μ i) (measure_posSet_ne_zero (s := A i j))
    exact ⟨h1.trans measure_univ⟩
  -- the probability space
  set lam : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hlamdef
  have : IsProbabilityMeasure lam := ⟨by simp [hlamdef, Real.volume_Icc]⟩
  set Q₁ : Measure (∀ i, Ω i) := Measure.infinitePi μα with hQ₁
  set Q₂ : Measure (∀ i, ∀ j, A' i j) := Measure.infinitePi fun i => Measure.infinitePi (ν i)
    with hQ₂
  set P' : Measure (Ωinf × ℝ × (∀ i, Ω i) × ∀ i, ∀ j, A' i j) :=
    Pinf.prod (lam.prod (Q₁.prod Q₂)) with hP'def
  set εr : ι → ℝ := fun i => 1 / ((M i : ℝ) + 1) with hεr
  set φ : ∀ i, (Ωinf × ℝ × (∀ i, Ω i) × ∀ i, ∀ j, A' i j) → Ω i := fun i ω =>
    if ω.2.1 ∈ Ioi (1 - εr i) then ω.2.2.1 i else (ω.2.2.2 i (J (M i) (Xinf ω.1))).val
    with hφdef
  have hcoord : ∀ i j, Measurable fun x : (∀ i, ∀ j, A' i j) => (x i j).val := fun i j =>
    measurable_subtypeVal.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hφm : ∀ i, Measurable (φ i) := by
    intro i
    have hF : Measurable fun q : (∀ i, ∀ j, A' i j) × ℕ => (q.1 i q.2).val := by
      apply measurable_from_prod_countable_left
      intro j
      exact hcoord i j
    refine Measurable.ite (measurableSet_Ioi.preimage (measurable_fst.comp measurable_snd))
      ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      ?_
    exact hF.comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
      ((hJm _).comp (hXinf.comp measurable_fst)))
  have hlamI : ∀ i, lam (Ioi (1 - εr i)) = e (M i) := fun i => volume_Icc_Ioi_one_sub (M i)
  have hlamIc : ∀ i, lam (Ioi (1 - εr i))ᶜ = 1 - e (M i) := fun i => by
    rw [prob_compl_eq_one_sub measurableSet_Ioi, hlamI]
  have hPinfB : ∀ T : Set D, MeasurableSet T → Pinf (Xinf ⁻¹' T) = L T := fun T hT => by
    rw [← hlaw, Measure.map_apply hXinf hT]
  -- step (iii) continued: `P' ∘ φα⁻¹ = Pα`
  have hpres : ∀ i, MeasurePreserving (φ i) P' (μ i) := by
    intro i
    refine ⟨hφm i, Measure.ext fun S hS => ?_⟩
    rw [Measure.map_apply (hφm i) hS]
    set R₁ : Set (Ωinf × ℝ × (∀ i, Ω i) × ∀ i, ∀ j, A' i j) :=
      univ ×ˢ (Ioi (1 - εr i) ×ˢ (((fun ω₁ : ∀ i, Ω i => ω₁ i) ⁻¹' S) ×ˢ univ)) with hR₁
    set R₂ : ℕ → Set (Ωinf × ℝ × (∀ i, Ω i) × ∀ i, ∀ j, A' i j) := fun j =>
      (Xinf ⁻¹' B (M i) j) ×ˢ ((Ioi (1 - εr i))ᶜ ×ˢ
        (univ ×ˢ ((fun ω₂ : ∀ i, ∀ j, A' i j => (ω₂ i j).val) ⁻¹' S))) with hR₂
    have hset : φ i ⁻¹' S = R₁ ∪ ⋃ j, R₂ j := by
      ext ⟨ω0, ξ, ω₁, ω₂⟩
      by_cases hξ : ξ ∈ Ioi (1 - εr i)
      · have hφ : φ i (ω0, ξ, ω₁, ω₂) = ω₁ i := ite_eq_left_iff.2 fun h => absurd hξ h
        simp only [mem_preimage, hφ, mem_union, mem_iUnion, hR₁, hR₂, mem_prod, mem_univ,
          true_and, and_true, hξ, not_true_eq_false, false_and, and_false, exists_false,
          or_false, mem_compl_iff]
      · have hφ : φ i (ω0, ξ, ω₁, ω₂) = (ω₂ i (J (M i) (Xinf ω0))).val :=
          ite_eq_right_iff.2 fun h => absurd h hξ
        simp only [mem_preimage, hφ, mem_union, mem_iUnion, hR₁, hR₂, mem_prod, mem_univ,
          true_and, hξ, false_and, false_or, mem_compl_iff, not_false_eq_true]
        constructor
        · intro hS'
          exact ⟨_, rfl, hS'⟩
        · rintro ⟨j, hj, hS'⟩
          have hj' : J (M i) (Xinf ω0) = j := hj
          subst hj'
          exact hS'
    have hR₁m : MeasurableSet R₁ := MeasurableSet.univ.prod (measurableSet_Ioi.prod
      ((measurable_pi_apply i hS).prod MeasurableSet.univ))
    have hR₂m : ∀ j, MeasurableSet (R₂ j) := fun j => (hXinf (hBm _ j)).prod
      (measurableSet_Ioi.compl.prod (MeasurableSet.univ.prod
        (hcoord i j hS)))
    have hdisj : Disjoint R₁ (⋃ j, R₂ j) := disjoint_left.2 fun x hx hx' => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
      exact hj.2.1 hx.2.1
    have hdisj₂ : Pairwise (Function.onFun Disjoint R₂) := fun j j' hne =>
      disjoint_left.2 fun x hx hx' => hne ((show J (M i) (Xinf x.1) = j from hx.1).symm.trans
        hx'.1)
    have hQ₁S : Q₁ ((fun ω₁ : ∀ i, Ω i => ω₁ i) ⁻¹' S) = μα i S :=
      (measurePreserving_eval_infinitePi μα i).measure_preimage hS.nullMeasurableSet
    have hQ₂S : ∀ j, Q₂ ((fun ω₂ : ∀ i, ∀ j, A' i j => (ω₂ i j).val) ⁻¹' S) =
        (μ i)[S | posSet (μ i) (A i j)] := fun j => by
      have h1 := (measurePreserving_eval_infinitePi (fun i => Measure.infinitePi (ν i)) i
        ).measure_preimage (((measurable_pi_apply j).subtype_val) hS).nullMeasurableSet
      have h2 := (measurePreserving_eval_infinitePi (ν i) j).measure_preimage
        (measurable_subtypeVal hS).nullMeasurableSet
      rw [hνS i j S hS] at h2
      exact h1.trans h2
    rw [hset, measure_union hdisj (MeasurableSet.iUnion hR₂m), measure_iUnion hdisj₂ hR₂m]
    simp only [hR₁, hR₂, hP'def, Measure.prod_prod, measure_univ, one_mul, mul_one, hQ₁S,
      hQ₂S, hlamI, hlamIc, hPinfB _ (hBm _ _)]
    rw [← hid i S hS, ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun j => ?_
    ring
  -- step (v): perfectness of `φα`, as preservation of outer measures
  have hperf : ∀ i, PreservesOuterMeasure (φ i) P' (μ i) := by
    intro i
    refine ⟨hφm i, fun S => le_antisymm ?_ ?_⟩
    · calc P' (φ i ⁻¹' S) ≤ P' (φ i ⁻¹' toMeasurable (μ i) S) :=
            measure_mono (preimage_mono (subset_toMeasurable _ _))
        _ = μ i (toMeasurable (μ i) S) :=
            (hpres i).measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
        _ = μ i S := measure_toMeasurable S
    -- the mixture identity (1.10.9) for outer measures
    set N : Measure (Ω i) := e (M i) • μα i + (1 - e (M i)) •
      Measure.sum (fun j => L (B (M i) j) • (μ i)[|A' i j]) with hNdef
    have hN : N = μ i := by
      ext T hT
      rw [hNdef, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.sum_apply _ hT, ← hid i T hT, smul_eq_mul, smul_eq_mul]
      congr 2
    have hμS : μ i S = e (M i) * μα i S +
        (1 - e (M i)) * ∑' j, L (B (M i) j) * (μ i)[S | A' i j] := by
      rw [show μ i S = N S by rw [hN], hNdef, Measure.add_apply, Measure.smul_apply,
        Measure.smul_apply, Measure.sum_apply_of_countable, smul_eq_mul, smul_eq_mul]
      congr 2
    -- outer measures of the coordinate sets
    have hQ₁S : Q₁ ((fun ω₁ : ∀ i, Ω i => ω₁ i) ⁻¹' S) = μα i S :=
      (preservesOuterMeasure_eval_infinitePi μα i).measure_preimage S
    have hQ₂S : ∀ j, Q₂ ((fun ω₂ : ∀ i, ∀ j, A' i j => (ω₂ i j).val) ⁻¹' S) =
        (μ i)[S | A' i j] := fun j => by
      have h1 := (preservesOuterMeasure_eval_infinitePi (fun i => Measure.infinitePi (ν i)) i
        ).measure_preimage (Function.eval j ⁻¹' (Subtype.val ⁻¹' S))
      have h2 := (preservesOuterMeasure_eval_infinitePi (ν i) j).measure_preimage
        (Subtype.val ⁻¹' S)
      have h3 : ν i j (Subtype.val ⁻¹' S) = (μ i)[S | A' i j] := by
        rw [hνdef, (MeasurableEmbedding.subtypeVal (hA'm i j)).comap_apply,
          Subtype.image_preimage_coe, cond_apply (hA'm i j), cond_apply (hA'm i j),
          ← inter_assoc, inter_self]
      exact h1.trans (h2.trans h3)
    -- the lower bound through a measurable hull
    set W := toMeasurable P' (φ i ⁻¹' S) with hWdef
    have hWm : MeasurableSet W := measurableSet_toMeasurable _ _
    set G₁ : Set (Ωinf × ℝ × (∀ i, Ω i) × ∀ i, ∀ j, A' i j) :=
      univ ×ˢ (Ioi (1 - εr i) ×ˢ univ) with hG₁
    set G₂ : ℕ → Set (Ωinf × ℝ × (∀ i, Ω i) × ∀ i, ∀ j, A' i j) := fun j =>
      (Xinf ⁻¹' B (M i) j) ×ˢ ((Ioi (1 - εr i))ᶜ ×ˢ univ) with hG₂
    have hG₂m : ∀ j, MeasurableSet (G₂ j) := fun j => (hXinf (hBm _ j)).prod
      (measurableSet_Ioi.compl.prod MeasurableSet.univ)
    have hdisj : Disjoint (W ∩ G₁) (⋃ j, W ∩ G₂ j) := disjoint_left.2 fun x hx hx' => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
      exact hj.2.2.1 hx.2.2.1
    have hdisj₂ : Pairwise (Function.onFun Disjoint fun j => W ∩ G₂ j) := fun j j' hne =>
      disjoint_left.2 fun x hx hx' => hne
        ((show J (M i) (Xinf x.1) = j from hx.2.1).symm.trans hx'.2.1)
    have hsub₁ : univ ×ˢ (Ioi (1 - εr i) ×ˢ (((fun ω₁ : ∀ i, Ω i => ω₁ i) ⁻¹' S) ×ˢ univ)) ⊆
        W ∩ G₁ := by
      rintro ⟨ω0, ξ, ω₁, ω₂⟩ ⟨-, hξ, hS, -⟩
      refine ⟨subset_toMeasurable _ _ ?_, mem_univ _, hξ, mem_univ _⟩
      have hφ : φ i (ω0, ξ, ω₁, ω₂) = ω₁ i := ite_eq_left_iff.2 fun h => absurd hξ h
      show φ i (ω0, ξ, ω₁, ω₂) ∈ S
      rw [hφ]
      exact hS
    have hsub₂ : ∀ j, (Xinf ⁻¹' B (M i) j) ×ˢ ((Ioi (1 - εr i))ᶜ ×ˢ
        (univ ×ˢ ((fun ω₂ : ∀ i, ∀ j, A' i j => (ω₂ i j).val) ⁻¹' S))) ⊆ W ∩ G₂ j := by
      rintro j ⟨ω0, ξ, ω₁, ω₂⟩ ⟨hB, hξ, -, hS⟩
      refine ⟨subset_toMeasurable _ _ ?_, hB, hξ, mem_univ _⟩
      have hj : J (M i) (Xinf ω0) = j := hB
      have hφ : φ i (ω0, ξ, ω₁, ω₂) = (ω₂ i (J (M i) (Xinf ω0))).val :=
        ite_eq_right_iff.2 fun h => absurd h hξ
      show φ i (ω0, ξ, ω₁, ω₂) ∈ S
      rw [hφ, hj]
      exact hS
    calc μ i S = e (M i) * μα i S +
          (1 - e (M i)) * ∑' j, L (B (M i) j) * (μ i)[S | A' i j] := hμS
      _ = P' (univ ×ˢ (Ioi (1 - εr i) ×ˢ (((fun ω₁ : ∀ i, Ω i => ω₁ i) ⁻¹' S) ×ˢ univ))) +
          ∑' j, P' ((Xinf ⁻¹' B (M i) j) ×ˢ ((Ioi (1 - εr i))ᶜ ×ˢ
            (univ ×ˢ ((fun ω₂ : ∀ i, ∀ j, A' i j => (ω₂ i j).val) ⁻¹' S)))) := by
          simp only [hP'def, Measure.prod_prod, measure_univ, one_mul, mul_one, hQ₁S, hQ₂S,
            hlamI, hlamIc, hPinfB _ (hBm _ _)]
          rw [← ENNReal.tsum_mul_left]
          congr 1
          refine tsum_congr fun j => ?_
          ring
      _ ≤ P' (W ∩ G₁) + ∑' j, P' (W ∩ G₂ j) :=
          add_le_add (measure_mono hsub₁) (ENNReal.tsum_le_tsum fun j => measure_mono (hsub₂ j))
      _ = P' ((W ∩ G₁) ∪ ⋃ j, W ∩ G₂ j) := by
          rw [measure_union hdisj (MeasurableSet.iUnion fun j => hWm.inter (hG₂m j)),
            measure_iUnion hdisj₂ fun j => hWm.inter (hG₂m j)]
      _ ≤ P' W := measure_mono (union_subset inter_subset_left
          (iUnion_subset fun j => inter_subset_left))
      _ = P' (φ i ⁻¹' S) := measure_toMeasurable _
  -- step (iv): almost uniform convergence
  refine ⟨Ωinf × ℝ × (∀ i, Ω i) × ∀ i, ∀ j, A' i j, inferInstance, P', φ, Prod.fst,
    inferInstance, hperf, preservesOuterMeasure_fst, fun δ hδ => ?_⟩
  set a : ℕ → ℝ≥0∞ := fun m => L (B m 0) with hadef
  have ha : ∑' m, a m ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun m => (hJ0 m).le)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)).ne'
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    refine (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr
      fun n => ?_
    simp
  have hT : Tendsto (fun K : ℕ => ∑' n, a (n + K) + ((K : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_sum_nat_add a ha).add hinv
  obtain ⟨K, hKδ, hK1⟩ := ((hT.eventually_lt_const (ENNReal.ofReal_pos.2 hδ)).and
    (eventually_ge_atTop 1)).exists
  set N : Set D := ⋃ m, J m ⁻¹' {j | L (J m ⁻¹' {j}) = 0} with hNdef
  have hNm : MeasurableSet N := MeasurableSet.iUnion fun m =>
    (hJm m) (Set.to_countable _).measurableSet
  have hN : L N = 0 := measure_iUnion_null fun m => by
    rw [show J m ⁻¹' {j | L (J m ⁻¹' {j}) = 0} = ⋃ j ∈ {j | L (J m ⁻¹' {j}) = 0}, J m ⁻¹' {j}
      by ext x; simp]
    exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun j hj => hj
  set G : Set D := ⋃ n, B (n + K) 0 with hGdef
  have hGm : MeasurableSet G := MeasurableSet.iUnion fun n => hBm _ 0
  set E : Set (Ωinf × ℝ × (∀ i, Ω i) × ∀ i, ∀ j, A' i j) :=
    Prod.fst ⁻¹' (Xinf ⁻¹' (G ∪ N)) ∪ univ ×ˢ (Ioi (1 - 1 / ((K : ℝ) + 1)) ×ˢ univ) with hEdef
  refine ⟨E, (measurable_fst (hXinf (hGm.union hNm))).union
    (MeasurableSet.univ.prod (measurableSet_Ioi.prod MeasurableSet.univ)), ?_, ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [measurePreserving_fst.measure_preimage (hXinf (hGm.union hNm)).nullMeasurableSet,
      hPinfB _ (hGm.union hNm)]
    simp only [hP'def, Measure.prod_prod, measure_univ, one_mul, mul_one]
    rw [volume_Icc_Ioi_one_sub K]
    refine le_trans ?_ hKδ.le
    refine add_le_add ((measure_union_le _ _).trans ?_) le_rfl
    rw [hN, add_zero]
    exact measure_iUnion_le _
  · intro η hη
    filter_upwards [hM.eventually_ge_atTop K,
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hM).eventually_lt_const hη]
      with i hiK hiη
    rintro ⟨ω0, ξ, ω₁, ω₂⟩ hω
    simp only [hEdef, mem_compl_iff, mem_union, mem_preimage, mem_prod, mem_univ, true_and,
      and_true, not_or] at hω
    obtain ⟨hGN, hξK⟩ := hω
    have hξ : ξ ∉ Ioi (1 - εr i) := by
      intro hξ'
      apply hξK
      have : 1 / ((M i : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hiK 1)
      have h2 : εr i ≤ 1 / ((K : ℝ) + 1) := this
      have h3 : 1 - εr i < ξ := hξ'
      show 1 - 1 / ((K : ℝ) + 1) < ξ
      linarith
    set j := J (M i) (Xinf ω0) with hjdef
    have hj0 : j ≠ 0 := by
      intro hj
      refine hGN.1 (mem_iUnion.2 ⟨M i - K, ?_⟩)
      show J (M i - K + K) (Xinf ω0) = 0
      rw [Nat.sub_add_cancel hiK]
      exact hj
    have hφ : φ i (ω0, ξ, ω₁, ω₂) = (ω₂ i j).val := ite_eq_right_iff.2 fun h => absurd h hξ
    have hpos : μ i (A i j) ≠ 0 := by
      intro h0
      have h1 := hw i j
      rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at h1
      rcases h1 with h1 | h1
      · exact he1' (M i) (hK1.trans hiK) h1
      · exact hGN.2 (mem_iUnion.2 ⟨M i, h1⟩)
    have hmem : (ω₂ i j).val ∈ A i j := by
      have hA'eq : A' i j = A i j := posSet_of_ne_zero hpos
      exact hA'eq.subset (ω₂ i j).prop
    have hXj : J (M i) (X i (φ i (ω0, ξ, ω₁, ω₂))) = j := by
      rw [hφ]
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      rw [hj', hAs] at hmem
      rw [hj']
      exact hKsub i _ hmem
    have := hJd (M i) _ _ hXj (by rw [hXj]; exact hj0)
    exact (this.trans hiη).le

/-- **Theorem 1.10.4** (a.s. representations, nonmeasurable version, pp. 58–59) with
**Addendum 1.10.5**, for nontrivial index filters. Let `Xα : Ωα → D` be arbitrary maps with
`Xα ⇝ L`, `L` a separable Borel probability measure, and let the index filter be nontrivial
(`hl`: a net `δα > 0` with `δα → 0`). Then there are a probability space `(Ω̃, Ã, P̃)`, perfect
maps `φα : Ω̃ → Ωα` (`PreservesOuterMeasure`, so also `P̃ ∘ φα⁻¹ = Pα`) and a Borel measurable
`X̃ : Ω̃ → D` with law `L` such that, for `X̃α = Xα ∘ φα`,
(i) `X̃α → X̃` almost uniformly, and
(ii) `E*f(X̃α) = E*f(Xα)` for every bounded `f : D → ℝ` and every `α`.
The book's limit `X` is represented by its law `L`. For trivial index filters (ii) can fail
(Problem 1.10.7); see `exists_almostSureRepresentation` for the measurable version.
Since `X̃α = Xα ∘ φα`, the representations take only values of the original maps; this is the
point of Example 1.10.6 (an empirical process represented in `ℓ^∞(𝓗)` keeps its realizations
signed measures). -/
theorem exists_almostSureRepresentation_outerExp {ι : Type u} {Ω : ι → Type v}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter ι} {D : Type w} [PseudoMetricSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L]
    (h : WeakConv μ X l L) (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ L Sᶜ = 0)
    (hl : ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ Tendsto δ l (𝓝 0)) :
    ∃ (Ω' : Type (max u v w)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (φ : ∀ i, Ω' → Ω i)
      (Xinf : Ω' → D), IsProbabilityMeasure P' ∧ (∀ i, PreservesOuterMeasure (φ i) P' (μ i)) ∧
      Measurable Xinf ∧ P'.map Xinf = L ∧
      TendstoAlmostUniformly P' (fun i ω => X i (φ i ω)) l Xinf ∧
      ∀ i (f : D → ℝ), IsBoundedMap f →
        outerExp P' (fun ω => f (X i (φ i ω))) = outerExp (μ i) fun ω => f (X i ω) := by
  obtain ⟨Ω', mΩ', P', φ, φinf, hP', hφ, hφinf, hau⟩ :=
    exists_preservesOuterMeasure_almostUniform h hsep hl (Pinf := L) (Xinf := id)
      measurable_id Measure.map_id
  refine ⟨Ω', mΩ', P', φ, φinf, hP', hφ, hφinf.measurable, hφinf.measurePreserving.map_eq,
    tendstoAlmostUniformly_of_forall hau, fun i f hf => ?_⟩
  exact (hφ i).outerExp_comp (T := fun ω => f (X i ω)) ⟨hf.choose, fun ω => hf.choose_spec _⟩

/-- Theorem 1.10.4 (ii) for outer probabilities: `P̃*(X̃α ∈ B) = P*(Xα ∈ B)` for every set
`B ⊆ D`, immediate from the perfectness of `φα`. -/
theorem PreservesOuterMeasure.measure_comp_mem {Ω Ω' D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {φ : Ω' → Ω} {P : Measure Ω'} {μ : Measure Ω}
    (hφ : PreservesOuterMeasure φ P μ) (X : Ω → D) (B : Set D) :
    P {ω | X (φ ω) ∈ B} = μ {ω | X ω ∈ B} :=
  hφ.measure_preimage {ω | X ω ∈ B}

end Representation

/-- Non-vacuity of `exists_almostSureRepresentation_outerExp`: the hypotheses hold for the
constant sequence `Xₙ = c` on a one-point space, with limit `δ_c`. -/
example (c : ℝ) : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
    (φ : ℕ → Ω' → Unit) (Xinf : Ω' → ℝ), IsProbabilityMeasure P' ∧
      (∀ n, PreservesOuterMeasure (φ n) P' (Measure.dirac ())) ∧ Measurable Xinf ∧
      P'.map Xinf = Measure.dirac c ∧
      TendstoAlmostUniformly P' (fun n ω => (fun (_ : ℕ) (_ : Unit) => c) n (φ n ω)) atTop Xinf ∧
      ∀ n (f : ℝ → ℝ), IsBoundedMap f →
        outerExp P' (fun ω => f ((fun (_ : ℕ) (_ : Unit) => c) n (φ n ω))) =
          outerExp (Measure.dirac ()) fun ω => f ((fun (_ : ℕ) (_ : Unit) => c) n ω) :=
  exists_almostSureRepresentation_outerExp (Ω := fun _ => Unit)
    (μ := fun _ => Measure.dirac ()) (weakConv_const_dirac c)
    ⟨{c}, (Set.countable_singleton c).isSeparable, by simp⟩ exists_pos_tendsto_zero_atTop_nat

end EmpiricalProcess
