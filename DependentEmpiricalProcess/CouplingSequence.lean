/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.AbsoluteRegularity
import DependentEmpiricalProcess.MaximalCoupling
import StrongMixing.CouplingSequence

/-!
# Coupling of an absolutely regular sequence with independent variables

`exists_coupling_sequence` replaces the variables `V j` by `W j` with the same distributions, so that `V j = W j`
except on an event of probability at most `b j`, the coefficient of absolute regularity between `V j` and the past, and
so that the `W j` are independent along subsequences with enough space (Berbee 1979; Rio 2017, Lemma 5.1). With blocks
of consecutive variables as `V j`, this reduces the partial sums of an absolutely regular sequence to sums of
independent blocks.
-/

open MeasureTheory ProbabilityTheory Set unitInterval StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

/-- **Coupling with independent variables.** Let `T j` generate the past of `V` up to `j - m`, and let the coefficient
of absolute regularity of `T j` and `V j` be at most `b j`. On the product with a sequence of uniform variables, there
are `W j` with the distributions of `V j` and with `P (V j ≠ W j) ≤ b j`, independent along every subsequence with gaps
of at least `m`. -/
theorem exists_coupling_sequence {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Type*} [mE : MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {S : ℕ → Type*} [mS : ∀ j, MeasurableSpace (S j)] {T : ∀ j, Ω → S j} {V : ℕ → Ω → E} {b : ℕ → ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hT : ∀ j, Measurable (T j)) (hV : ∀ j, Measurable (V j))
    (hTT : ∀ i j, i ≤ j → Measurable[(mS j).comap (T j)] (T i))
    (hTV : ∀ i j, i + m ≤ j → Measurable[(mS j).comap (T j)] (V i))
    (hmix : ∀ j, AbsolutelyRegularLE μ ((mS j).comap (T j)) (mE.comap (V j)) (b j)) :
    ∃ W : ℕ → Ω × (ℕ → I) → E, (∀ j, Measurable (W j)) ∧
      (∀ j, (μ.prod (Measure.infinitePi fun _ => volume)).map (W j) = μ.map (V j)) ∧
      (∀ j, (μ.prod (Measure.infinitePi fun _ => volume)) {p | V j p.1 ≠ W j p} ≤ ENNReal.ofReal (b j)) ∧
      ∀ φ : ℕ → ℕ, (∀ i, φ i + m ≤ φ (i + 1)) →
        iIndepFun (fun i => W (φ i)) (μ.prod (Measure.infinitePi fun _ => volume)) := by
  set π : Measure (ℕ → I) := Measure.infinitePi fun _ => volume with hπ
  set P := μ.prod π with hP
  -- the coupling of each variable, first on the product with one uniform variable
  have key : ∀ j, ∃ g : (S j × E) × I → E, Measurable g ∧
      P.map (fun p => (T j p.1, g ((T j p.1, V j p.1), p.2 j))) = (μ.map (T j)).prod (μ.map (V j)) ∧
      P {p | V j p.1 ≠ g ((T j p.1, V j p.1), p.2 j)} ≤ ENNReal.ofReal (b j) := fun j => by
    have hTV' : Measurable fun ω => (T j ω, V j ω) := (hT j).prodMk (hV j)
    have : IsProbabilityMeasure (μ.map (T j)) := (Measure.isProbabilityMeasure_map_iff (hT j).aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (μ.map (V j)) := (Measure.isProbabilityMeasure_map_iff (hV j).aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (μ.map fun ω => (T j ω, V j ω)) :=
      (Measure.isProbabilityMeasure_map_iff hTV'.aemeasurable).2 inferInstance
    obtain ⟨ρ, hρ, h1, h2, h3⟩ := exists_maximalCoupling (μ.map fun ω => (T j ω, V j ω)) ((μ.map (T j)).prod (μ.map (V j)))
      (by rw [Measure.fst, Measure.map_map measurable_fst hTV', Measure.fst_prod]; rfl)
      fun D hD => (hmix j).measure_map_le (hT j).comap_le (hV j).comap_le (comap_measurable _) (comap_measurable _) hD
    have hU : Measurable fun p : Ω × (ℕ → I) => p.2 j := (measurable_pi_apply j).comp measurable_snd
    have hξ : Measurable fun p : Ω × (ℕ → I) => (T j p.1, V j p.1) := hTV'.comp measurable_fst
    have hξP : P.map (fun p => (T j p.1, V j p.1)) = μ.map fun ω => (T j ω, V j ω) := map_fst_comp μ π hTV'
    have hUP : P.map (fun p => p.2 j) = volume := by
      rw [hP, map_snd_comp μ π (measurable_pi_apply j), hπ]
      exact Measure.infinitePi_map_eval _ j
    have hind : IndepFun (fun p : Ω × (ℕ → I) => (T j p.1, V j p.1)) (fun p => p.2 j) P :=
      (indepFun_prod (μ := μ) (ν := π) hTV' (measurable_pi_apply j))
    obtain ⟨g, hg, h4⟩ := exists_transfer hξ hU
      (by rw [(indepFun_iff_map_prod_eq_prod_map_map hξ.aemeasurable hU.aemeasurable).1 hind, hUP])
      (h1.trans hξP.symm)
    have hG : Measurable fun p : Ω × (ℕ → I) => ((T j p.1, V j p.1), g ((T j p.1, V j p.1), p.2 j)) :=
      hξ.prodMk (hg.comp (hξ.prodMk hU))
    refine ⟨g, hg, ?_, ?_⟩
    · rw [← h2, ← h4, Measure.map_map (by fun_prop) hG]; rfl
    · refine le_trans (le_of_eq ?_) h3
      have hne : MeasurableSet {p : (S j × E) × E | p.1.2 ≠ p.2} :=
        (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_snd).compl
      rw [← h4, Measure.map_apply hG hne]
      rfl
  choose g hg hgT hgL using key
  have hWm : ∀ j, Measurable fun p : Ω × (ℕ → I) => g j ((T j p.1, V j p.1), p.2 j) := fun j =>
    (hg j).comp ((((hT j).comp measurable_fst).prodMk ((hV j).comp measurable_fst)).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have hTprob : ∀ j, IsProbabilityMeasure (μ.map (T j)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hT j).aemeasurable).2 inferInstance
  have hVprob : ∀ j, IsProbabilityMeasure (μ.map (V j)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hV j).aemeasurable).2 inferInstance
  refine ⟨fun j p => g j ((T j p.1, V j p.1), p.2 j), hWm, fun j => ?_, hgL, fun φ hφ => ?_⟩
  · have h1 : P.map (fun p => g j ((T j p.1, V j p.1), p.2 j)) =
        (P.map fun p => (T j p.1, g j ((T j p.1, V j p.1), p.2 j))).map Prod.snd := by
      exact (Measure.map_map measurable_snd (((hT j).comp measurable_fst).prodMk (hWm j))).symm
    rw [h1, hgT j, Measure.map_snd_prod]; simp
  -- the variable `W j` is independent of the past and of the uniform variables used before
  let D : ∀ j : ℕ, Ω × (ℕ → I) → S j × (Finset.range j → I) := fun j p => (T j p.1, fun i => p.2 i)
  have hDm : ∀ j, Measurable (D j) := fun j => ((hT j).comp measurable_fst).prodMk
    (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd)
  have hind : ∀ j, IndepFun (D j) (fun p => g j ((T j p.1, V j p.1), p.2 j)) P := fun j => by
    have h0 : IndepFun (fun x : ℕ → I => x j) (fun x => fun i : Finset.range j => x i) π := by
      have h1 : iIndepFun (fun (i : ℕ) (x : ℕ → I) => x i) π :=
        iIndepFun_infinitePi (P := fun _ => volume) (X := fun _ => id) fun _ => measurable_id
      have h2 := h1.indepFun_finset {j} (Finset.range j) (by simp) fun i => measurable_pi_apply i
      exact h2.comp (measurable_pi_apply (⟨j, Finset.mem_singleton_self j⟩ : ({j} : Finset ℕ))) measurable_id
    have h1 : IndepFun (fun p : Ω × (ℕ → I) => (T j p.1, g j ((T j p.1, V j p.1), p.2 j)))
        (fun p => fun i : Finset.range j => p.2 i) P := by
      have h1 := indepFun_prodMk_fst μ π (measurable_pi_apply j)
        (measurable_pi_iff.2 fun i => measurable_pi_apply _) h0
      have h2 : Measurable fun q : Ω × I => (T j q.1, g j ((T j q.1, V j q.1), q.2)) :=
        ((hT j).comp measurable_fst).prodMk ((hg j).comp
          ((((hT j).comp measurable_fst).prodMk ((hV j).comp measurable_fst)).prodMk measurable_snd))
      exact h1.comp h2 measurable_id
    have hrm : Measurable fun p : Ω × (ℕ → I) => fun i : Finset.range j => p.2 i :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd
    have hTWm := ((hT j).comp (measurable_fst (β := ℕ → I))).prodMk (hWm j)
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map hTWm.aemeasurable hrm.aemeasurable).1 h1
    set ρ := P.map fun p : Ω × (ℕ → I) => fun i : Finset.range j => p.2 i with hρ
    have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hrm.aemeasurable).2 inferInstance
    have h3 : P.map (fun p => (D j p, g j ((T j p.1, V j p.1), p.2 j))) =
        ((μ.map (T j)).prod ρ).prod (μ.map (V j)) := by
      rw [← map_prod_prod_comm, ← hgT j]
      erw [← h2]
      rw [Measure.map_map (by fun_prop) (hTWm.prodMk hrm)]
      rfl
    have h4 : P.map (D j) = (μ.map (T j)).prod ρ := by
      have : P.map (D j) = (P.map (fun p => (D j p, g j ((T j p.1, V j p.1), p.2 j)))).map Prod.fst := by
        exact (Measure.map_map measurable_fst ((hDm j).prodMk (hWm j))).symm
      rw [this, h3, Measure.map_fst_prod]; simp
    have h5 : P.map (fun p => g j ((T j p.1, V j p.1), p.2 j)) = μ.map (V j) := by
      have : P.map (fun p => g j ((T j p.1, V j p.1), p.2 j)) =
          (P.map (fun p => (D j p, g j ((T j p.1, V j p.1), p.2 j)))).map Prod.snd := by
        exact (Measure.map_map measurable_snd ((hDm j).prodMk (hWm j))).symm
      rw [this, h3, Measure.map_snd_prod]; simp
    rw [indepFun_iff_map_prod_eq_prod_map_map (hDm j).aemeasurable (hWm j).aemeasurable, h3, h4, h5]
  have hφm : ∀ i j, i < j → φ i + m ≤ φ j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact hφ i
    | succ j _ ih => have := hφ j; omega
  refine iIndepFun_nat_of_indepFun_lt (ℱ := fun j => MeasurableSpace.comap (D (φ j)) inferInstance)
    (fun i j hij => ?_) fun j => hind (φ j)
  have hl := hφm i j hij
  set l := φ i
  set k := φ j
  have hDc : Measurable[MeasurableSpace.comap (D k) inferInstance] (D k) := comap_measurable _
  have hTc : MeasurableSpace.comap (fun p : Ω × (ℕ → I) => T k p.1) (mS k) ≤
      MeasurableSpace.comap (D k) inferInstance := (measurable_fst.comp hDc).comap_le
  have hfst : ∀ C, MeasurableSet[(mS k).comap (T k)] C →
      MeasurableSet[MeasurableSpace.comap (D k) inferInstance] (Prod.fst ⁻¹' C : Set (Ω × (ℕ → I))) := by
    rintro _ ⟨B, hB, rfl⟩
    exact hTc _ ⟨B, hB, rfl⟩
  have h1 : Measurable[MeasurableSpace.comap (D k) inferInstance] fun p : Ω × (ℕ → I) => p.2 l :=
    (measurable_pi_apply (⟨l, Finset.mem_range.2 (by omega)⟩ : Finset.range k)).comp (measurable_snd.comp hDc)
  have h2 : Measurable[MeasurableSpace.comap (D k) inferInstance] fun p : Ω × (ℕ → I) => T l p.1 :=
    fun B hB => hfst _ (hTT l k (by omega) hB)
  have h3 : Measurable[MeasurableSpace.comap (D k) inferInstance] fun p : Ω × (ℕ → I) => V l p.1 :=
    fun B hB => hfst _ (hTV l k hl hB)
  exact (hg l).comp ((h2.prodMk h3).prodMk h1)

end DependentEmpiricalProcess
