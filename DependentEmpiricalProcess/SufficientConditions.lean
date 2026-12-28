/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.AbsoluteRegularity
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Independence.Basic

/-!
# Sufficient conditions for absolute regularity

Ways to bound the coefficient of absolute regularity of two σ-algebras.

## Main results

* `absolutelyRegularLE_of_forall_partition`: it suffices to consider finite partitions, as in the definition of
  Volkonskii and Rozanov (1959).
* `UniformMixingLE.absolutelyRegularLE`: uniform mixing (`φ`-mixing) implies absolute regularity, with the same
  coefficient.
* `absolutelyRegularLE_of_coupling`, `absolutelyRegularLE_of_coupling_of_map_eq`: if a variable `Z` agrees, outside an
  event of probability `δ`, with a variable that is independent of `m₁`, then `m₁` and `σ(Z)` are absolutely regular with
  coefficient `2 δ`, and with coefficient `δ` when the two variables have the same distribution. The second statement is
  the converse of Berbee's coupling lemma.
* `absolutelyRegularLE_zero_of_indep`: independent σ-algebras have coefficient zero.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal symmDiff

namespace DependentEmpiricalProcess

section Approximation

variable {S E : Type*} [mS : MeasurableSpace S] [mE : MeasurableSpace E]

/-- The sets `{(x, y) | y ∈ B (g x)}` for a measurable `g` with finitely many values. -/
def partitionSets (S E : Type*) [MeasurableSpace S] [MeasurableSpace E] : Set (Set (S × E)) :=
  {D | ∃ (n : ℕ) (g : S → Fin n) (B : Fin n → Set E), Measurable g ∧ (∀ i, MeasurableSet (B i)) ∧
    D = {p | p.2 ∈ B (g p.1)}}

theorem mem_partitionSets_of_fintype {κ : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {g : S → κ}
    (hg : Measurable g) {B : κ → Set E} (hB : ∀ i, MeasurableSet (B i)) :
    {p : S × E | p.2 ∈ B (g p.1)} ∈ partitionSets S E :=
  ⟨Fintype.card κ, fun x => Fintype.equivFin κ (g x), fun i => B ((Fintype.equivFin κ).symm i),
    (measurable_of_countable _).comp hg, fun i => hB _, by simp⟩

theorem isSetRing_partitionSets : IsSetRing (partitionSets S E) where
  empty_mem := ⟨1, fun _ => 0, fun _ => ∅, measurable_const, fun _ => .empty, by ext; simp⟩
  union_mem := by
    rintro _ _ ⟨n, g, B, hg, hB, rfl⟩ ⟨n', g', B', hg', hB', rfl⟩
    exact mem_partitionSets_of_fintype (hg.prodMk hg') (B := fun i => B i.1 ∪ B' i.2) fun i => (hB _).union (hB' _)
  sdiff_mem := by
    rintro _ _ ⟨n, g, B, hg, hB, rfl⟩ ⟨n', g', B', hg', hB', rfl⟩
    exact mem_partitionSets_of_fintype (hg.prodMk hg') (B := fun i => B i.1 \ B' i.2) fun i => (hB _).diff (hB' _)

theorem measurableSet_of_mem_partitionSets {D : Set (S × E)} (hD : D ∈ partitionSets S E) : MeasurableSet D := by
  obtain ⟨n, g, B, hg, hB, rfl⟩ := hD
  have : {p : S × E | p.2 ∈ B (g p.1)} = ⋃ i, (g ⁻¹' {i}) ×ˢ B i := by ext p; simp
  rw [this]
  exact .iUnion fun i => (hg (measurableSet_singleton i)).prod (hB i)

theorem generateFrom_partitionSets : Prod.instMeasurableSpace = MeasurableSpace.generateFrom (partitionSets S E) := by
  classical
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun D hD => measurableSet_of_mem_partitionSets hD)
  rw [← generateFrom_prod]
  refine MeasurableSpace.generateFrom_mono ?_
  rintro _ ⟨A, hA, B, hB, rfl⟩
  have h := mem_partitionSets_of_fintype (κ := Bool) (g := fun x : S => decide (x ∈ A))
    (measurable_to_bool (by simpa [preimage] using hA)) (B := fun i => if i = true then B else ∅)
    fun i => by split_ifs; exacts [hB, .empty]
  convert h using 1
  ext p
  by_cases hp : p.1 ∈ A <;> simp [hp]

/-- Two finite measures on a product that differ by at most `b` on the sets given by finite partitions of the first factor
differ by at most `b` on every measurable set. -/
theorem abs_measureReal_sub_le_of_partitionSets {ν₁ ν₂ : Measure (S × E)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {b : ℝ} (h : ∀ D ∈ partitionSets S E, |ν₁.real D - ν₂.real D| ≤ b) {D : Set (S × E)} (hD : MeasurableSet D) :
    |ν₁.real D - ν₂.real D| ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht, htD⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ν₁ + ν₂) isSetRing_partitionSets
    ⟨{univ}, countable_singleton _, by
      rw [singleton_subset_iff]
      exact ⟨1, fun _ => 0, fun _ => univ, measurable_const, fun _ => .univ, by ext; simp⟩, by simp⟩
    generateFrom_partitionSets hD (ENNReal.ofReal_pos.2 hε)
  have htm := measurableSet_of_mem_partitionSets ht
  have h1 := abs_measureReal_sub_le_measureReal_symmDiff (μ := ν₁) htm.nullMeasurableSet hD.nullMeasurableSet
  have h2 := abs_measureReal_sub_le_measureReal_symmDiff (μ := ν₂) htm.nullMeasurableSet hD.nullMeasurableSet
  have h3 : ν₁.real (t ∆ D) + ν₂.real (t ∆ D) ≤ ε := by
    rw [← measureReal_add_apply]
    exact ENNReal.toReal_le_of_le_ofReal hε.le htD.le
  have h4 := h t ht
  rw [abs_le] at h1 h2 h4 ⊢
  constructor <;> linarith

end Approximation

variable {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {b : ℝ}

/-- **Absolute regularity through finite partitions.** The coefficient is at most `b` if
`|∑ i, (P(A i ∩ B i) - P(A i) P(B i))| ≤ b` for every finite partition `A` in `m₁` and all events `B i` in `m₂`. The
partition is given by the values of a variable `g`. -/
theorem absolutelyRegularLE_of_forall_partition (h1 : m₁ ≤ mΩ) (h2 : m₂ ≤ mΩ)
    (h : ∀ (n : ℕ) (g : Ω → Fin n) (B : Fin n → Set Ω), Measurable[m₁] g → (∀ i, MeasurableSet[m₂] (B i)) →
      |∑ i, (μ.real (g ⁻¹' {i} ∩ B i) - μ.real (g ⁻¹' {i}) * μ.real (B i))| ≤ b) :
    AbsolutelyRegularLE μ m₁ m₂ b := by
  intro E hE
  -- the two measures on `m₁ ⊗ m₂`
  let ν₁ : @Measure (Ω × Ω) (m₁.prod m₂) := @Measure.map _ _ mΩ (m₁.prod m₂) (fun ω => (ω, ω)) μ
  let ν₂ : @Measure (Ω × Ω) (m₁.prod m₂) := @Measure.prod _ _ m₁ m₂ (μ.trim h1) (μ.trim h2)
  have hd : @Measurable _ _ mΩ (m₁.prod m₂) fun ω : Ω => (ω, ω) :=
    (measurable_id'' h1).prodMk (measurable_id'' h2)
  have hν1 : @IsProbabilityMeasure _ (m₁.prod m₂) ν₁ :=
    ⟨(@Measure.map_apply _ _ mΩ (m₁.prod m₂) _ _ hd _ (@MeasurableSet.univ _ (m₁.prod m₂))).trans measure_univ⟩
  have i1 : @IsProbabilityMeasure _ m₁ (μ.trim h1) := ⟨by rw [trim_measurableSet_eq h1 .univ, measure_univ]⟩
  have i2 : @IsProbabilityMeasure _ m₂ (μ.trim h2) := ⟨by rw [trim_measurableSet_eq h2 .univ, measure_univ]⟩
  have hν2 : @IsProbabilityMeasure _ (m₁.prod m₂) ν₂ := @Measure.prod.instIsProbabilityMeasure _ _ m₁ m₂ _ _ i1 i2
  have e1 : ∀ D, MeasurableSet[m₁.prod m₂] D → @Measure.real _ (m₁.prod m₂) ν₁ D = μ.real {ω | (ω, ω) ∈ D} :=
    fun D hD => congrArg ENNReal.toReal (@Measure.map_apply _ _ mΩ (m₁.prod m₂) _ _ hd _ hD)
  have e2 : ∀ D, MeasurableSet[m₁.prod m₂] D →
      @Measure.real _ (m₁.prod m₂) ν₂ D = ∫ ω, μ.real {ω' | (ω, ω') ∈ D} ∂μ := fun D hD => by
    have hs : ∀ ω, MeasurableSet[m₂] (Prod.mk ω ⁻¹' D) := fun ω => @measurable_prodMk_left _ _ m₁ m₂ ω _ hD
    have hm := @measurable_measure_prodMk_left _ _ m₁ m₂ (μ.trim h2) _ _ hD
    have e : ν₂ D = ∫⁻ ω, μ {ω' | (ω, ω') ∈ D} ∂μ := by
      rw [show ν₂ D = _ from @Measure.prod_apply _ _ m₁ m₂ _ _ _ _ hD, lintegral_trim h1 hm]
      exact lintegral_congr fun ω => trim_measurableSet_eq h2 (hs ω)
    rw [measureReal_def, e, ← integral_toReal]
    · rfl
    · refine (hm.mono h1 le_rfl).aemeasurable.congr (.of_forall fun ω => trim_measurableSet_eq h2 (hs ω))
    · exact .of_forall fun ω => measure_lt_top _ _
  rw [← e1 E hE, ← e2 E hE]
  refine @abs_measureReal_sub_le_of_partitionSets _ _ m₁ m₂ ν₁ ν₂ _ _ b ?_ E hE
  intro D hD
  rw [e1 D (@measurableSet_of_mem_partitionSets _ _ m₁ m₂ D hD), e2 D (@measurableSet_of_mem_partitionSets _ _ m₁ m₂ D hD)]
  obtain ⟨n, g, B, hg, hB, rfl⟩ := hD
  have hg' : Measurable g := hg.mono h1 le_rfl
  have f1 : μ.real {ω | (ω, ω) ∈ {p : Ω × Ω | p.2 ∈ B (g p.1)}} = ∑ i, μ.real (g ⁻¹' {i} ∩ B i) := by
    rw [← measureReal_iUnion_fintype]
    · congr 1; ext ω; simp
    · intro i j hij
      exact Set.disjoint_left.2 fun ω ha hb => hij (ha.1.symm.trans hb.1)
    · exact fun i => (hg' (measurableSet_singleton i)).inter (h2 _ (hB i))
  have f2 : ∫ ω, μ.real {ω' | (ω, ω') ∈ {p : Ω × Ω | p.2 ∈ B (g p.1)}} ∂μ = ∑ i, μ.real (g ⁻¹' {i}) * μ.real (B i) := by
    have : ∀ ω, μ.real {ω' | (ω, ω') ∈ {p : Ω × Ω | p.2 ∈ B (g p.1)}} =
        ∑ i, (g ⁻¹' {i}).indicator (fun _ => μ.real (B i)) ω := fun ω => by
      rw [Finset.sum_eq_single (g ω)]
      · simp [ofPred_mem_eq]
      · intro i _ hi; exact indicator_of_notMem (fun h : g ω = i => hi h.symm) _
      · simp
    simp_rw [this]
    rw [integral_finsetSum _ fun i _ => (integrable_const _).indicator (hg' (measurableSet_singleton i))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_indicator_const _ (hg' (measurableSet_singleton i)), smul_eq_mul]
  rw [f1, f2, ← Finset.sum_sub_distrib]
  exact h n g B hg hB

/-- Every coefficient of absolute regularity is at most `1`. -/
theorem absolutelyRegularLE_one : AbsolutelyRegularLE μ m₁ m₂ 1 := fun E _ => by
  have h1 : ∫ ω, μ.real {ω' | (ω, ω') ∈ E} ∂μ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => μ.real {ω' | (ω, ω') ∈ E}) (C := 1)
      (.of_forall fun ω => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    simpa using (le_abs_self _).trans this
  have h2 : 0 ≤ ∫ ω, μ.real {ω' | (ω, ω') ∈ E} ∂μ := integral_nonneg fun _ => measureReal_nonneg
  have h3 : μ.real {ω | (ω, ω) ∈ E} ≤ 1 := measureReal_le_one
  have h4 : 0 ≤ μ.real {ω | (ω, ω) ∈ E} := measureReal_nonneg
  rw [abs_le]; constructor <;> linarith

/-- The coefficient of uniform mixing (`φ`-mixing) of `m₁` and `m₂` is at most `φ`: conditioning on an event of `m₁`
changes the probability of an event of `m₂` by at most `φ`. -/
def UniformMixingLE (μ : Measure Ω) (m₁ m₂ : MeasurableSpace Ω) (φ : ℝ) : Prop :=
  ∀ A B : Set Ω, MeasurableSet[m₁] A → MeasurableSet[m₂] B → |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ φ * μ.real A

/-- **Uniform mixing implies absolute regularity.** -/
theorem UniformMixingLE.absolutelyRegularLE {φ : ℝ} (h : UniformMixingLE μ m₁ m₂ φ) (h1 : m₁ ≤ mΩ) (h2 : m₂ ≤ mΩ) :
    AbsolutelyRegularLE μ m₁ m₂ φ := by
  refine absolutelyRegularLE_of_forall_partition h1 h2 fun n g B hg hB => ?_
  have hg' : Measurable g := hg.mono h1 le_rfl
  have e : ∑ i, μ.real (g ⁻¹' {i}) = 1 := by
    rw [← measureReal_iUnion_fintype]
    · rw [← preimage_iUnion, iUnion_of_singleton, preimage_univ, probReal_univ]
    · intro i j hij
      exact Set.disjoint_left.2 fun ω ha hb => hij (ha.symm.trans hb)
    · exact fun i => hg' (measurableSet_singleton i)
  calc |∑ i, (μ.real (g ⁻¹' {i} ∩ B i) - μ.real (g ⁻¹' {i}) * μ.real (B i))|
      ≤ ∑ i, φ * μ.real (g ⁻¹' {i}) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          h _ _ (hg (measurableSet_singleton i)) (hB i))
    _ = φ := by rw [← Finset.mul_sum, e, mul_one]

section Coupling

variable {E : Type*} [mE : MeasurableSpace E] {Z Z' : Ω → E} {N : Set Ω} {δ : ℝ}

/-- The bound behind the two coupling lemmas. -/
theorem absolutelyRegularLE_of_coupling_aux (h1 : m₁ ≤ mΩ) (hZ : Measurable Z) (hZ' : Measurable Z')
    (hind : Indep m₁ (mE.comap Z') μ) (hN : ∀ ω, ω ∉ N → Z ω = Z' ω) (hδ : μ.real N ≤ δ) {η : ℝ}
    (hη : ∀ B, MeasurableSet B → |μ.real (Z ⁻¹' B) - μ.real (Z' ⁻¹' B)| ≤ η) :
    AbsolutelyRegularLE μ m₁ (mE.comap Z) (δ + η) := by
  refine absolutelyRegularLE_of_forall_partition h1 hZ.comap_le fun n g B hg hB => ?_
  have hg' : Measurable g := hg.mono h1 le_rfl
  choose C hC hCB using hB
  obtain rfl : B = fun i => Z ⁻¹' C i := funext fun i => (hCB i).symm
  have hAm : ∀ i, MeasurableSet (g ⁻¹' {i}) := fun i => hg' (measurableSet_singleton i)
  have key : ∀ Y : Ω → E, Measurable Y → ∑ i, μ.real (g ⁻¹' {i} ∩ Y ⁻¹' C i) = μ.real {ω | Y ω ∈ C (g ω)} :=
    fun Y hY => by
    rw [← measureReal_iUnion_fintype]
    · congr 1; ext ω; simp
    · intro i j hij
      exact Set.disjoint_left.2 fun ω ha hb => hij (ha.1.symm.trans hb.1)
    · exact fun i => (hAm i).inter (hY (hC i))
  have e : ∑ i, μ.real (g ⁻¹' {i}) = 1 := by
    rw [← measureReal_iUnion_fintype]
    · rw [← preimage_iUnion, iUnion_of_singleton, preimage_univ, probReal_univ]
    · intro i j hij
      exact Set.disjoint_left.2 fun ω ha hb => hij (ha.symm.trans hb)
    · exact hAm
  have s1 : |μ.real {ω | Z ω ∈ C (g ω)} - μ.real {ω | Z' ω ∈ C (g ω)}| ≤ δ := by
    have a1 : μ.real {ω | Z ω ∈ C (g ω)} ≤ μ.real {ω | Z' ω ∈ C (g ω)} + μ.real N :=
      (measureReal_mono fun ω hω => by
        by_cases h : ω ∈ N
        · exact .inr h
        · exact .inl (show Z' ω ∈ C (g ω) from hN ω h ▸ hω)).trans (measureReal_union_le _ _)
    have a2 : μ.real {ω | Z' ω ∈ C (g ω)} ≤ μ.real {ω | Z ω ∈ C (g ω)} + μ.real N :=
      (measureReal_mono fun ω hω => by
        by_cases h : ω ∈ N
        · exact .inr h
        · exact .inl (show Z ω ∈ C (g ω) from (hN ω h).symm ▸ hω)).trans (measureReal_union_le _ _)
    rw [abs_le]; constructor <;> linarith
  have s2 : ∑ i, μ.real (g ⁻¹' {i} ∩ Z' ⁻¹' C i) = ∑ i, μ.real (g ⁻¹' {i}) * μ.real (Z' ⁻¹' C i) :=
    Finset.sum_congr rfl fun i _ => by
      rw [measureReal_def, (Indep_iff _ _ _).1 hind _ _ (hg (measurableSet_singleton i)) ⟨C i, hC i, rfl⟩,
        ENNReal.toReal_mul]
      rfl
  have s3 : |∑ i, μ.real (g ⁻¹' {i}) * μ.real (Z ⁻¹' C i) - ∑ i, μ.real (g ⁻¹' {i}) * μ.real (Z' ⁻¹' C i)| ≤ η := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i, (μ.real (g ⁻¹' {i}) * μ.real (Z ⁻¹' C i) - μ.real (g ⁻¹' {i}) * μ.real (Z' ⁻¹' C i))|
        ≤ ∑ i, μ.real (g ⁻¹' {i}) * η := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hη _ (hC i)) measureReal_nonneg)
      _ = η := by rw [← Finset.sum_mul, e, one_mul]
  rw [Finset.sum_sub_distrib, key Z hZ]
  rw [key Z' hZ'] at s2
  rw [abs_le] at s1 s3 ⊢
  constructor <;> linarith

/-- **Absolute regularity from a coupling.** If `Z` agrees with a variable `Z'` that is independent of `m₁`, outside an
event of probability at most `δ`, then the coefficient of `m₁` and `σ(Z)` is at most `2 δ`. -/
theorem absolutelyRegularLE_of_coupling (h1 : m₁ ≤ mΩ) (hZ : Measurable Z) (hZ' : Measurable Z')
    (hind : Indep m₁ (mE.comap Z') μ) (hN : ∀ ω, ω ∉ N → Z ω = Z' ω) (hδ : μ.real N ≤ δ) :
    AbsolutelyRegularLE μ m₁ (mE.comap Z) (2 * δ) := by
  rw [two_mul]
  refine absolutelyRegularLE_of_coupling_aux h1 hZ hZ' hind hN hδ fun B _ => ?_
  have a1 : μ.real (Z ⁻¹' B) ≤ μ.real (Z' ⁻¹' B) + μ.real N :=
    (measureReal_mono fun ω hω => by
      by_cases h : ω ∈ N
      · exact .inr h
      · exact .inl (show Z' ω ∈ B from hN ω h ▸ hω)).trans (measureReal_union_le _ _)
  have a2 : μ.real (Z' ⁻¹' B) ≤ μ.real (Z ⁻¹' B) + μ.real N :=
    (measureReal_mono fun ω hω => by
      by_cases h : ω ∈ N
      · exact .inr h
      · exact .inl (show Z ω ∈ B from (hN ω h).symm ▸ hω)).trans (measureReal_union_le _ _)
  rw [abs_le]; constructor <;> linarith

/-- **Absolute regularity from a coupling with the same distribution**, the converse of Berbee's lemma: the coefficient is
at most the probability that the two variables differ. -/
theorem absolutelyRegularLE_of_coupling_of_map_eq (h1 : m₁ ≤ mΩ) (hZ : Measurable Z) (hZ' : Measurable Z')
    (hind : Indep m₁ (mE.comap Z') μ) (hN : ∀ ω, ω ∉ N → Z ω = Z' ω) (hδ : μ.real N ≤ δ) (hmap : μ.map Z = μ.map Z') :
    AbsolutelyRegularLE μ m₁ (mE.comap Z) δ := by
  have h := absolutelyRegularLE_of_coupling_aux h1 hZ hZ' hind hN hδ (η := 0) fun B hB => by
    rw [← map_measureReal_apply hZ hB, ← map_measureReal_apply hZ' hB, hmap, sub_self, abs_zero]
  rwa [add_zero] at h

end Coupling

/-- Independent σ-algebras are absolutely regular with coefficient zero. -/
theorem absolutelyRegularLE_zero_of_indep (h1 : m₁ ≤ mΩ) (h2 : m₂ ≤ mΩ) (h : Indep m₁ m₂ μ) :
    AbsolutelyRegularLE μ m₁ m₂ 0 :=
  UniformMixingLE.absolutelyRegularLE (fun A B hA hB => by
    rw [measureReal_def, (Indep_iff _ _ _).1 h A B hA hB, ENNReal.toReal_mul, zero_mul]
    simp [measureReal_def]) h1 h2

end DependentEmpiricalProcess
