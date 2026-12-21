/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.RandomEntropySeparable

/-!
# Theorem 2.11.1 under the book's measurability hypotheses (arbitrary index sets)

van der Vaart and Wellner (2023), §2.11.1, Theorem 2.11.1 (random entropy CLT, p. 297; proof
pp. 297–298), with the measurability hypotheses of p. 296. The library proves the theorem with
`θₙ = sup_{ρ(s,t)<δₙ} dₙ(s, t) → 0` assumed (`exists_weakConv_of_randomEntropy`), with that
convergence derived for a countable index set (`exists_weakConv_of_randomEntropy_countable`) and
for processes with a countable path separant (`exists_weakConv_of_randomEntropy_of_separant`).
This file derives `θₙ → 0` for an **arbitrary** index set `T` under the book's measurability
hypotheses alone, and so proves Theorem 2.11.1 in that setting.

The book (p. 296) assumes that for every `δ > 0`, every `e ∈ {−1, 0, 1}^{m_n}` and every `n`
the maps
`x ↦ sup_{ρ(s,t)<δ} |∑ᵢ eᵢ (Zᵢ(xᵢ, s) − Zᵢ(xᵢ, t))|` and
`x ↦ sup_{ρ(s,t)<δ} |∑ᵢ eᵢ (Zᵢ(xᵢ, s) − Zᵢ(xᵢ, t))²|`
are measurable. Here the first is assumed for `e ∈ {−1, 1}^{m_n}` (all the proof uses), the second
for `e ∈ {−1, 0, 1}^{m_n}` (`coefClosePairSqSup`; the value `0` is needed because the proof
truncates the processes). The book also allows measurability with respect to the completion of
the product probability space; here measurability for the product σ-algebra itself is required,
a mild strengthening of that hypothesis.

## Main declarations

* `measure_inter_eq_mul_of_dependsOn`: events depending on disjoint blocks of coordinates are
  independent under a product measure.
* `measure_lt_finsetSumSup_le`, `lintegral_finsetSumSup_le`: **Hoffmann-Jørgensen's inequality
  for sums of nonnegative independent processes** whose partial suprema
  `sup_k ∑_{i ∈ A} gᵢ(xᵢ, k)` are measurable, over an arbitrary index set:
  `P(V > 2t + s) ≤ P(V > t)² + P(maxᵢ ‖gᵢ‖ > s)` and `E V ≤ 6 (τ + E maxᵢ ‖gᵢ‖)` when
  `3 P(V > τ) ≤ 1/2`.
* `measurable_coefClosePairSqSup_truncProc`: truncation preserves the measurability hypothesis.
* `lintegral_closePairSqSup_le_of_measurable`: the bound for `E θₙ²` at fixed `n`, as in
  `lintegral_closePairSqSup_le` but for an arbitrary index set.
* `tendsto_measure_dist_pathVec_of_randomEntropy_of_measurable`: **`θₙ → 0` in probability**
  (p. 298) under the book's measurability hypotheses.
* `asymptoticallyEquicontinuous_of_randomEntropy_of_measurable`,
  `exists_weakConv_of_randomEntropy_of_measurable`: **Theorem 2.11.1** for an arbitrary index set
  under the book's measurability hypotheses.
* `measurable_coefClosePairSqSup_of_mul`, `measurable_indepSignedSup_closePairIncr_of_mul`: both
  hypotheses hold for processes `Zᵢ(y, t) = uᵢ(y) v(t)` on any index set;
  `exists_weakConv_unitInterval_randomEntropy_measurable_example`: non-vacuity on `[0, 1]`.

## Relation to the book's proof

* The book bounds `E θₙ²` by applying Hoffmann-Jørgensen's inequality (Proposition A.1.5) to the
  symmetrized sum `∑ εᵢ aᵢ²` and desymmetrizing with Lemma 2.3.6. The library's inequality
  needs measurable processes with a countable index set, so it does not apply here. Instead
  Hoffmann-Jørgensen's inequality is proved directly for the **nonnegative** summands `aᵢ²`
  (`lintegral_finsetSumSup_le`): their partial sums are monotone, so the first-passage argument
  needs neither Lévy's inequality nor symmetry, and only the measurability of the partial suprema
  over blocks of coordinates, which the book's hypothesis gives with `e ∈ {0, 1}^{m_n}`. Its
  quantile condition is obtained as in `lintegral_closePairSqSup_le` (Chebyshev, Lemma 2.3.7,
  and the conditional net bound, which uses the hypothesis with `e ∈ {−1, 1}^{m_n}`).
* The remaining conventions are those of `exists_weakConv_of_randomEntropy_countable`: a
  measurable envelope `G_{ni} ≥ |Z_{ni}(·, t)|` with `E G_{ni}² < ∞` for every `n` in the
  Lindeberg condition (the book uses the measurable cover `‖Z_{ni}‖*_T` and outer expectations),
  truncation at a fixed level `h` rather than at `ηₙ ↓ 0`, entropy integrals with packing numbers
  and `ψ₂⁻¹(m) = √(log(1 + m))`, and the library's numerical constants.
* For a countable index set both measurability hypotheses hold
  (`measurable_coefClosePairSqSup_of_countable` and
  `measurable_indepSignedSup_closePairIncr_of_countable`), so the results here contain the
  countable case. A countable path separant also implies both hypotheses; only the first is
  formalized (`measurable_indepSignedSup_closePairIncr_of_isPathSeparant`).

## Not formalized

* The book's measurable cover `‖Z_{ni}‖*_T` and outer expectations in the Lindeberg condition;
  here a measurable square-integrable envelope is assumed, as in the countable case.
* The comparison of the book's (2.11.2) (covering numbers, `√(log N)`) with the library's form.
* The second measurability hypothesis for processes with a countable path separant.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Independence of events that depend on disjoint blocks of coordinates -/

section Blocks

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}

/-- A measurable set of samples that depends only on the coordinates in `S` is the preimage of a
measurable set under the restriction to `S`. -/
theorem exists_measurableSet_restrict_preimage {E : Set (Fin m → 𝒳)} (hE : MeasurableSet E)
    (S : Finset (Fin m)) (hEd : ∀ x y : Fin m → 𝒳, (∀ i ∈ S, x i = y i) → (x ∈ E ↔ y ∈ E)) :
    ∃ E' : Set (S → 𝒳), MeasurableSet E' ∧ E = (fun x (i : S) => x i) ⁻¹' E' := by
  classical
  rcases isEmpty_or_nonempty (Fin m → 𝒳) with h | ⟨⟨x₀⟩⟩
  · exact ⟨∅, MeasurableSet.empty, by simp [Set.eq_empty_of_isEmpty E]⟩
  set ext : (S → 𝒳) → Fin m → 𝒳 := fun y i => if h : i ∈ S then y ⟨i, h⟩ else x₀ i with hext
  have hextm : Measurable ext := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i ∈ S
    · simp only [hext, h, dite_true]; exact measurable_pi_apply _
    · simp only [hext, h, dite_false]; exact measurable_const
  refine ⟨ext ⁻¹' E, hextm hE, ?_⟩
  ext x
  simp only [mem_preimage]
  exact (hEd x (ext fun i => x i) fun i hi => by simp [hext, hi])

/-- **Independence of blocks of coordinates**: under a product probability measure, measurable
events depending on disjoint sets `S`, `T` of coordinates are independent. -/
theorem measure_inter_eq_mul_of_dependsOn (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {E F : Set (Fin m → 𝒳)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) {S T : Finset (Fin m)} (hST : Disjoint S T)
    (hEd : ∀ x y : Fin m → 𝒳, (∀ i ∈ S, x i = y i) → (x ∈ E ↔ y ∈ E))
    (hFd : ∀ x y : Fin m → 𝒳, (∀ i ∈ T, x i = y i) → (x ∈ F ↔ y ∈ F)) :
    Measure.pi P (E ∩ F) = Measure.pi P E * Measure.pi P F := by
  obtain ⟨E', hE', rfl⟩ := exists_measurableSet_restrict_preimage hE S hEd
  obtain ⟨F', hF', rfl⟩ := exists_measurableSet_restrict_preimage hF T hFd
  have hind : iIndepFun (fun i (x : Fin m → 𝒳) => id (x i)) (Measure.pi P) :=
    iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  exact (hind.indepFun_finset S T hST fun i => measurable_pi_apply i).measure_inter_preimage_eq_mul
    _ _ hE' hF'

end Blocks

/-! ### Hoffmann-Jørgensen's inequality for nonnegative summands -/

section NonnegHJ

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ} {κ : Type*}

/-- `sup_k |∑_{i ∈ A} gᵢ(xᵢ, k)|`: the supremum norm of a partial sum of the processes
`Zᵢ(k) = gᵢ(xᵢ, k)` over a block `A` of indices, valued in `[0, ∞]`. -/
noncomputable def finsetSumSup (g : Fin m → 𝒳 → κ → ℝ) (A : Finset (Fin m))
    (x : Fin m → 𝒳) : ℝ≥0∞ :=
  ⨆ k, ‖∑ i ∈ A, g i (x i) k‖ₑ

omit [MeasurableSpace 𝒳] in
theorem finsetSumSup_empty (g : Fin m → 𝒳 → κ → ℝ) (x : Fin m → 𝒳) :
    finsetSumSup g ∅ x = 0 := by
  simp [finsetSumSup]

omit [MeasurableSpace 𝒳] in
/-- For nonnegative summands the partial suprema increase with the block. -/
theorem finsetSumSup_mono {g : Fin m → 𝒳 → κ → ℝ} (hg0 : ∀ i y k, 0 ≤ g i y k)
    {A B : Finset (Fin m)} (hAB : A ⊆ B) (x : Fin m → 𝒳) :
    finsetSumSup g A x ≤ finsetSumSup g B x :=
  iSup_le fun k => le_iSup_of_le k (by
    rw [Real.eNorm_eq_ofReal (Finset.sum_nonneg fun i _ => hg0 i (x i) k),
      Real.eNorm_eq_ofReal (Finset.sum_nonneg fun i _ => hg0 i (x i) k)]
    exact ENNReal.ofReal_le_ofReal
      (Finset.sum_le_sum_of_subset_of_nonneg hAB fun i _ _ => hg0 i (x i) k))

omit [MeasurableSpace 𝒳] in
theorem finsetSumSup_union_le (g : Fin m → 𝒳 → κ → ℝ) {A B : Finset (Fin m)}
    (hAB : Disjoint A B) (x : Fin m → 𝒳) :
    finsetSumSup g (A ∪ B) x ≤ finsetSumSup g A x + finsetSumSup g B x :=
  iSup_le fun k => by
    rw [Finset.sum_union hAB]
    exact (eNorm_add_le _ _).trans (add_le_add (le_iSup (fun k => ‖∑ i ∈ A, g i (x i) k‖ₑ) k)
      (le_iSup (fun k => ‖∑ i ∈ B, g i (x i) k‖ₑ) k))

omit [MeasurableSpace 𝒳] in
theorem finsetSumSup_congr (g : Fin m → 𝒳 → κ → ℝ) (A : Finset (Fin m)) {x y : Fin m → 𝒳}
    (h : ∀ i ∈ A, x i = y i) : finsetSumSup g A x = finsetSumSup g A y := by
  unfold finsetSumSup
  congr 1
  funext k
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

omit [MeasurableSpace 𝒳] in
/-- `‖∑ᵢ Zᵢ‖ ≤ m maxᵢ ‖Zᵢ‖`. -/
theorem finsetSumSup_univ_le_mul (g : Fin m → 𝒳 → κ → ℝ) (x : Fin m → 𝒳) :
    finsetSumSup g Finset.univ x ≤ m * ⨆ i, finsetSumSup g {i} x :=
  iSup_le fun k => by
    refine (eNorm_sum_le _ _).trans ?_
    calc ∑ i, ‖g i (x i) k‖ₑ ≤ ∑ _i : Fin m, ⨆ i, finsetSumSup g {i} x :=
          Finset.sum_le_sum fun i _ => le_iSup_of_le i (le_iSup_of_le k (by simp))
      _ = m * ⨆ i, finsetSumSup g {i} x := by simp

/-- The first `j` indices `{i : i < j}`. -/
def finsetLT (m j : ℕ) : Finset (Fin m) := Finset.univ.filter fun i => (i : ℕ) < j

/-- The indices after `j`, `{i : j < i}`. -/
def finsetGT (m j : ℕ) : Finset (Fin m) := Finset.univ.filter fun i => j < (i : ℕ)

/-- **Hoffmann-Jørgensen's inequality for nonnegative summands** (a form of the first inequality
of van der Vaart and Wellner (2023), Proposition A.1.4, p. 597, for nonnegative processes, with
`2t + s` in place of `3t + s`): let `x₁, …, x_m` be independent with laws `Pᵢ`, let
`Zᵢ(k) = gᵢ(xᵢ, k) ≥ 0` be indexed by an **arbitrary** set, and suppose that every partial
supremum `x ↦ sup_k ∑_{i ∈ A} gᵢ(xᵢ, k)` is measurable. Then, for `V = ‖∑ᵢ Zᵢ‖`,
`P(V > 2t + s) ≤ P(V > t)² + P(maxᵢ ‖Zᵢ‖ > s)`.

For nonnegative summands the partial sums increase, so `max_k ‖S_k‖ = ‖S_m‖` and
`‖S_m − S_k‖ ≤ ‖S_m‖`; the first-passage argument then needs no Lévy inequality and no
symmetry. The measurability of the suprema over blocks of coordinates replaces the measurability
of the processes as maps into `ℓ^∞`, which the library's general inequality needs. -/
theorem measure_lt_finsetSumSup_le (P : Fin m → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)]
    {g : Fin m → 𝒳 → κ → ℝ} (hg0 : ∀ i y k, 0 ≤ g i y k)
    (hmeas : ∀ A, Measurable (finsetSumSup g A)) (t s : ℝ≥0∞) :
    Measure.pi P {x | 2 * t + s < finsetSumSup g Finset.univ x} ≤
      Measure.pi P {x | t < finsetSumSup g Finset.univ x} ^ 2 +
        Measure.pi P {x | s < ⨆ i, finsetSumSup g {i} x} := by
  classical
  set μ := Measure.pi P with hμ
  set V : ℕ → (Fin m → 𝒳) → ℝ≥0∞ := fun j => finsetSumSup g (finsetLT m j) with hV
  set E : Fin m → Set (Fin m → 𝒳) := fun j => {x | V j x ≤ t ∧ t < V (j + 1) x} with hE
  set F : Fin m → Set (Fin m → 𝒳) := fun j => {x | t < finsetSumSup g (finsetGT m j) x}
    with hF
  set p := μ {x | t < finsetSumSup g Finset.univ x} with hp
  have hLm : finsetLT m m = Finset.univ := by
    ext i; simp [finsetLT]
  have hV0 : ∀ x, V 0 x = 0 := fun x => by
    simp only [hV]
    rw [show finsetLT m 0 = ∅ by ext i; simp [finsetLT]]
    exact finsetSumSup_empty g x
  have hVmono : ∀ {j j' : ℕ}, j ≤ j' → ∀ x, V j x ≤ V j' x := fun hjj' x =>
    finsetSumSup_mono hg0 (fun i hi => by
      simp only [finsetLT, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega) x
  have hEm : ∀ j, MeasurableSet (E j) := fun j =>
    (measurableSet_le (hmeas _) measurable_const).inter
      (measurableSet_lt measurable_const (hmeas _))
  have hFm : ∀ j, MeasurableSet (F j) := fun j => measurableSet_lt measurable_const (hmeas _)
  -- the decomposition of the event
  have hsub : {x | 2 * t + s < finsetSumSup g Finset.univ x} ⊆
      {x | s < ⨆ i, finsetSumSup g {i} x} ∪ ⋃ j, (E j ∩ F j) := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    by_cases hmax : s < ⨆ i, finsetSumSup g {i} x
    · exact Or.inl hmax
    right
    push Not at hmax
    have hex : ∃ k, t < V k x := ⟨m, by
      simp only [hV, hLm]
      exact lt_of_le_of_lt (by
        calc t ≤ 2 * t := by rw [two_mul]; exact le_add_right le_rfl
          _ ≤ 2 * t + s := le_add_right le_rfl) hx⟩
    set k := Nat.find hex with hk
    have hkspec : t < V k x := Nat.find_spec hex
    have hk0 : k ≠ 0 := fun h0 => by
      rw [h0, hV0] at hkspec; exact absurd hkspec (not_lt.2 zero_le)
    have hkm : k ≤ m := Nat.find_min' hex (show t < V m x by
      simp only [hV, hLm]
      exact lt_of_le_of_lt (by
        calc t ≤ 2 * t := by rw [two_mul]; exact le_add_right le_rfl
          _ ≤ 2 * t + s := le_add_right le_rfl) hx)
    set j : Fin m := ⟨k - 1, by omega⟩ with hj
    have hjk : (j : ℕ) + 1 = k := by simp only [hj]; omega
    have hEj : x ∈ E j := by
      refine ⟨?_, by rw [hjk]; exact hkspec⟩
      have := Nat.find_min hex (show (j : ℕ) < k by omega)
      exact not_lt.1 this
    refine mem_iUnion.2 ⟨j, hEj, ?_⟩
    show t < finsetSumSup g (finsetGT m j) x
    by_contra hFx
    push Not at hFx
    have hdecomp : (Finset.univ : Finset (Fin m)) =
        (finsetLT m j ∪ {j}) ∪ finsetGT m j := by
      ext i
      simp only [finsetLT, finsetGT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, true_iff]
      rcases lt_trichotomy (i : ℕ) j with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    have hd1 : Disjoint (finsetLT m j) {j} := by
      simp [finsetLT]
    have hd2 : Disjoint (finsetLT m j ∪ {j}) (finsetGT m j) := by
      rw [Finset.disjoint_left]
      intro i hi
      simp only [finsetLT, finsetGT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton] at hi ⊢
      rcases hi with h | rfl <;> omega
    have hle : finsetSumSup g Finset.univ x ≤ 2 * t + s := by
      rw [hdecomp]
      calc finsetSumSup g ((finsetLT m j ∪ {j}) ∪ finsetGT m j) x
          ≤ finsetSumSup g (finsetLT m j ∪ {j}) x + finsetSumSup g (finsetGT m j) x :=
            finsetSumSup_union_le g hd2 x
        _ ≤ (finsetSumSup g (finsetLT m j) x + finsetSumSup g {j} x) + t :=
            add_le_add (finsetSumSup_union_le g hd1 x) hFx
        _ ≤ (t + s) + t := by
            gcongr
            · exact hEj.1
            · exact le_iSup_of_le j le_rfl |>.trans hmax
        _ = 2 * t + s := by ring
    exact absurd hx (not_lt.2 hle)
  -- independence of `E j` and `F j`
  have hindep : ∀ j, μ (E j ∩ F j) = μ (E j) * μ (F j) := fun j => by
    refine measure_inter_eq_mul_of_dependsOn P (hEm j) (hFm j)
      (S := finsetLT m ((j : ℕ) + 1)) (T := finsetGT m j) ?_ ?_ ?_
    · rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [finsetLT, finsetGT, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      omega
    · intro x y hxy
      have h1 : V j x = V j y := finsetSumSup_congr g _ fun i hi => hxy i (by
        simp only [finsetLT, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
      have h2 : V (j + 1) x = V (j + 1) y := finsetSumSup_congr g _ fun i hi => hxy i hi
      simp only [hE, mem_ofPred_eq, h1, h2]
    · intro x y hxy
      simp only [hF, mem_ofPred_eq, finsetSumSup_congr g _ hxy]
  have hFp : ∀ j, μ (F j) ≤ p := fun j => measure_mono fun x (hx : t < _) =>
    show t < _ from hx.trans_le (finsetSumSup_mono hg0 (Finset.subset_univ _) x)
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro j j' hjj'
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    rcases lt_or_gt_of_ne hjj' with h | h
    · exact absurd hx'.1 (not_le.2 (hx.2.trans_le (hVmono (by omega) x)))
    · exact absurd hx.1 (not_le.2 (hx'.2.trans_le (hVmono (by omega) x)))
  have hsumE : ∑ j, μ (E j) ≤ p := by
    have hU := measure_iUnion (μ := μ) hdisj hEm
    rw [tsum_fintype] at hU
    rw [← hU]
    refine measure_mono (iUnion_subset fun j x hx => ?_)
    show t < finsetSumSup g Finset.univ x
    exact hx.2.trans_le (finsetSumSup_mono hg0 (Finset.subset_univ _) x)
  calc μ {x | 2 * t + s < finsetSumSup g Finset.univ x}
      ≤ μ ({x | s < ⨆ i, finsetSumSup g {i} x} ∪ ⋃ j, (E j ∩ F j)) := measure_mono hsub
    _ ≤ μ {x | s < ⨆ i, finsetSumSup g {i} x} + ∑ j, μ (E j ∩ F j) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
    _ ≤ μ {x | s < ⨆ i, finsetSumSup g {i} x} + ∑ j, μ (E j) * p := by
        gcongr with j
        rw [hindep j]
        gcongr
        exact hFp j
    _ ≤ μ {x | s < ⨆ i, finsetSumSup g {i} x} + p * p := by
        rw [← Finset.sum_mul]
        gcongr
    _ = p ^ 2 + μ {x | s < ⨆ i, finsetSumSup g {i} x} := by rw [sq, add_comm]

/-- **Hoffmann-Jørgensen's moment inequality for nonnegative summands** (van der Vaart and
Wellner (2023), Proposition A.1.5, p. 598, `p = 1`, for nonnegative processes): under the
hypotheses of `measure_lt_finsetSumSup_le`, for `V = ‖∑ᵢ Zᵢ‖` and any `τ` with
`3 P(V > τ) ≤ 1/2`, `E V ≤ 6 (τ + E maxᵢ ‖Zᵢ‖)`. The index set of the processes is arbitrary;
only the partial suprema over blocks of coordinates are assumed measurable. -/
theorem lintegral_finsetSumSup_le (P : Fin m → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)]
    {g : Fin m → 𝒳 → κ → ℝ} (hg0 : ∀ i y k, 0 ≤ g i y k)
    (hmeas : ∀ A, Measurable (finsetSumSup g A)) {τ : ℝ≥0∞}
    (hτ : 3 * Measure.pi P {x | τ < finsetSumSup g Finset.univ x} ≤ 2⁻¹) :
    ∫⁻ x, finsetSumSup g Finset.univ x ∂(Measure.pi P) ≤
      6 * (τ + ∫⁻ x, ⨆ i, finsetSumSup g {i} x ∂(Measure.pi P)) := by
  have hWm : Measurable fun x => ⨆ i, finsetSumSup g {i} x :=
    Measurable.iSup fun i => hmeas {i}
  rcases eq_or_ne (∫⁻ x, ⨆ i, finsetSumSup g {i} x ∂(Measure.pi P)) ⊤ with hW | hW
  · rw [hW, add_top, ENNReal.mul_top (by norm_num)]; exact le_top
  have hfin : ∫⁻ x, finsetSumSup g Finset.univ x ^ (1 : ℝ) ∂(Measure.pi P) ≠ ⊤ := by
    simp_rw [ENNReal.rpow_one]
    refine ne_top_of_le_ne_top (b := ∫⁻ x, (m : ℝ≥0∞) * ⨆ i, finsetSumSup g {i} x
      ∂(Measure.pi P)) ?_ (lintegral_mono fun x => finsetSumSup_univ_le_mul g x)
    rw [lintegral_const_mul _ hWm]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hW
  have h := lintegral_rpow_le_of_tail (μ := Measure.pi P) (hmeas Finset.univ) hWm one_pos
    (c := 3) (a := 1) (τ := τ) (by norm_num) (by norm_num) (fun t => by
      have := measure_lt_finsetSumSup_le P hg0 hmeas t t
      rw [one_mul]
      rwa [show 2 * t + t = 3 * t by ring] at this)
    (by rw [ENNReal.rpow_one, mul_one]; exact hτ) hfin
  simp only [ENNReal.rpow_one] at h
  refine h.trans (le_of_eq ?_)
  ring

end NonnegHJ

/-! ### The book's measurability hypothesis for squared increments -/

section SquaredMeasurability

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ} {T : Type*} [PseudoMetricSpace T]

/-- `sup_{ρ(s,t)<δ} |∑ᵢ eᵢ (Zᵢ(xᵢ, s) − Zᵢ(xᵢ, t))²|` for coefficients `eᵢ`. The book's
measurability hypothesis for squared increments (van der Vaart and Wellner (2023), p. 296) is
that this map is measurable for every `δ > 0` and every `e ∈ {−1, 0, 1}^m`. -/
noncomputable def coefClosePairSqSup (Z : Fin m → 𝒳 → T → ℝ) (δ : ℝ) (e : Fin m → ℝ)
    (x : Fin m → 𝒳) : ℝ≥0∞ :=
  ⨆ p : {p : T × T // dist p.1 p.2 < δ}, ‖∑ i, e i * closePairSq Z δ i (x i) p‖ₑ

/-- A function obtained by choosing, measurably and among finitely many cases, one of finitely
many measurable functions is measurable. -/
theorem measurable_of_fintype_cases {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {c : Ω → ι} (hc : ∀ j, MeasurableSet {x | c x = j})
    {F : ι → Ω → ℝ≥0∞} (hF : ∀ j, Measurable (F j)) : Measurable fun x => F (c x) x := by
  have h : (fun x => F (c x) x) = fun x => ∑ j, {x | c x = j}.indicator (F j) x := by
    funext x
    symm
    rw [Finset.sum_eq_single (c x)]
    · exact indicator_of_mem (s := {x | c x = c x}) (f := F (c x)) rfl
    · intro j _ hj
      exact indicator_of_notMem (s := {x | c x = j}) (f := F j) fun h : c x = j => hj h.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h]
  exact Finset.measurable_sum _ fun j _ => (hF j).indicator (hc j)

omit [MeasurableSpace 𝒳] in
theorem closePairSq_truncProc (Z : Fin m → 𝒳 → T → ℝ) (G : Fin m → 𝒳 → ℝ) (h δ : ℝ)
    (i : Fin m) (y : 𝒳) (p : {p : T × T // dist p.1 p.2 < δ}) :
    closePairSq (truncProc Z G h) δ i y p =
      (if G i y ≤ h then 1 else 0) * closePairSq Z δ i y p := by
  unfold closePairSq truncProc
  split_ifs <;> simp

/-- **Truncation preserves the measurability hypothesis** (this is why the book allows `eᵢ = 0`,
p. 296): if `x ↦ sup_{ρ(s,t)<δ} |∑ᵢ eᵢ (Zᵢ(s) − Zᵢ(t))²|` is measurable for every
`e ∈ {−1, 0, 1}^m`, then so is the same map for the truncated processes `Zᵢ 1{Gᵢ ≤ h}`, for
measurable `Gᵢ`. -/
theorem measurable_coefClosePairSqSup_truncProc {Z : Fin m → 𝒳 → T → ℝ}
    {G : Fin m → 𝒳 → ℝ} (hGm : ∀ i, Measurable (G i)) {δ : ℝ}
    (hZ : ∀ e : Fin m → SignType, Measurable (coefClosePairSqSup Z δ fun i => (e i : ℝ)))
    (h : ℝ) (e : Fin m → SignType) :
    Measurable (coefClosePairSqSup (truncProc Z G h) δ fun i => (e i : ℝ)) := by
  classical
  set c : (Fin m → 𝒳) → Fin m → SignType := fun x i => if G i (x i) ≤ h then e i else 0
    with hc
  have heq : coefClosePairSqSup (truncProc Z G h) δ (fun i => (e i : ℝ)) =
      fun x => coefClosePairSqSup Z δ (fun i => (c x i : ℝ)) x := by
    funext x
    unfold coefClosePairSqSup
    congr 1
    funext p
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [closePairSq_truncProc]
    simp only [hc]
    split_ifs <;> simp
  rw [heq]
  refine measurable_of_fintype_cases (c := c)
    (F := fun j x => coefClosePairSqSup Z δ (fun i => (j i : ℝ)) x) (fun j => ?_) hZ
  have hset : {x | c x = j} =
      ⋂ i, {x : Fin m → 𝒳 | (if G i (x i) ≤ h then e i else 0) = j i} := by
    ext x
    simp [hc, funext_iff]
  rw [hset]
  refine MeasurableSet.iInter fun i => ?_
  have hS : MeasurableSet {x : Fin m → 𝒳 | G i (x i) ≤ h} :=
    measurableSet_le ((hGm i).comp (measurable_pi_apply i)) measurable_const
  by_cases h1 : e i = j i <;> by_cases h2 : (0 : SignType) = j i
  · convert MeasurableSet.univ using 1
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    split_ifs <;> assumption
  · convert hS using 1
    ext x
    simp only [mem_ofPred_eq]
    split_ifs with hx <;> simp [hx, h1, h2]
  · convert hS.compl using 1
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff]
    split_ifs with hx <;> simp [hx, h1, h2]
  · convert MeasurableSet.empty using 1
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    split_ifs <;> assumption

omit [MeasurableSpace 𝒳] in
/-- The partial suprema over blocks `A` are the case `eᵢ = 1{i ∈ A}`. -/
theorem finsetSumSup_closePairSq_eq (Z : Fin m → 𝒳 → T → ℝ) (δ : ℝ) (A : Finset (Fin m)) :
    finsetSumSup (closePairSq Z δ) A =
      coefClosePairSqSup Z δ fun i => ((if i ∈ A then 1 else 0 : SignType) : ℝ) := by
  classical
  funext x
  unfold finsetSumSup coefClosePairSqSup
  congr 1
  funext p
  congr 1
  rw [Finset.sum_congr rfl fun i _ =>
    (show ((if i ∈ A then 1 else 0 : SignType) : ℝ) * closePairSq Z δ i (x i) p =
      if i ∈ A then closePairSq Z δ i (x i) p else 0 by split_ifs <;> simp),
    Finset.sum_ite_mem, Finset.univ_inter]

omit [MeasurableSpace 𝒳] in
/-- The signed sums of squared increments with signs in `{−1, 1}`. -/
theorem indepSignedSup_closePairSq_eq (Z : Fin m → 𝒳 → T → ℝ) (δ : ℝ) (e : Fin m → Bool)
    (x : Fin m → 𝒳) :
    indepSignedSup (closePairSq Z δ) (x, e) =
      coefClosePairSqSup Z δ (fun i => ((if e i then 1 else -1 : SignType) : ℝ)) x := by
  unfold indepSignedSup coefClosePairSqSup
  congr 1
  funext p
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : e i <;> simp [boolSign, h]

/-- For a countable index set the measurability hypothesis for squared increments holds for
all real coefficients. -/
theorem measurable_coefClosePairSqSup_of_countable [Countable T] {Z : Fin m → 𝒳 → T → ℝ}
    (hZm : ∀ i t, Measurable fun y => Z i y t) (δ : ℝ) (e : Fin m → ℝ) :
    Measurable (coefClosePairSqSup Z δ e) :=
  Measurable.iSup fun p => (Finset.measurable_sum _ fun i _ =>
    ((measurable_closePairSq hZm δ i p).comp (measurable_pi_apply i)).const_mul _).eNorm

omit [MeasurableSpace 𝒳] in
theorem closePairSqSup_eq_coef (Z : Fin m → 𝒳 → T → ℝ) (δ : ℝ) :
    closePairSqSup Z δ = coefClosePairSqSup Z δ fun _ => ((1 : SignType) : ℝ) := by
  funext x
  simp [closePairSqSup, coefClosePairSqSup]

end SquaredMeasurability

/-! ### The expectation bound for `θₙ²` at a fixed `n`, arbitrary index sets -/

section ThetaBound

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ} {T : Type*} [PseudoMetricSpace T]

/-- **The probability bound for the symmetrized squared increments** (proof of Theorem 2.11.1,
p. 298), as `measure_indepSignedSup_closePairSq_lt_le`, for an arbitrary index set with the
measurability of `θ²` and of the symmetrized supremum assumed. -/
theorem measure_indepSignedSup_closePairSq_lt_le_of_measurable (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {W : Fin m → 𝒳 → T → ℝ} {δ : ℝ}
    (hSm : Measurable (indepSignedSup (closePairSq W δ)))
    (hVm : Measurable (closePairSqSup W δ)) {h r τ : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hτ : 0 < τ) (hW : ∀ i y t, |W i y t| ≤ h) (M : ℕ) :
    ((Measure.pi P).prod (rademacherMeasure m))
        {q | ENNReal.ofReal τ / 4 < indepSignedSup (closePairSq W δ) q} ≤
      Measure.pi P {x | (M : ℕ∞) <
        Metric.packingNumber (r / 2).toNNReal (range (pathVec W x))} +
      ENNReal.ofReal (4 / τ) * (ENNReal.ofReal (2 / 73728) *
        ∫⁻ x, closePairSqSup W δ x ∂(Measure.pi P) +
        ENNReal.ofReal (73730 * (r ^ 2 + h ^ 2 * √(2 * Real.log (2 * (M : ℝ) ^ 2)) ^ 2))) := by
  obtain ⟨B, hB⟩ : ∃ B, B = ENNReal.ofReal
      (73730 * (r ^ 2 + h ^ 2 * √(2 * Real.log (2 * (M : ℝ) ^ 2)) ^ 2)) := ⟨_, rfl⟩
  rw [← hB]
  obtain ⟨bad, hbad⟩ : ∃ bad : Set (Fin m → 𝒳), bad = {x | (M : ℕ∞) <
      Metric.packingNumber (r / 2).toNNReal (range (pathVec W x))} := ⟨_, rfl⟩
  rw [← hbad]
  have hE : MeasurableSet {q | ENNReal.ofReal τ / 4 < indepSignedSup (closePairSq W δ) q} :=
    measurableSet_lt measurable_const hSm
  have h4 : ENNReal.ofReal τ / 4 = ENNReal.ofReal (τ / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h41 : ENNReal.ofReal (4 / τ) * ENNReal.ofReal (τ / 4) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_div_comm, mul_comm 4 τ,
      div_self (by positivity), ENNReal.ofReal_one]
  have hpt : ∀ x, rademacherMeasure m
      (Prod.mk x ⁻¹' {q | ENNReal.ofReal τ / 4 < indepSignedSup (closePairSq W δ) q}) ≤
      bad.indicator 1 x + ENNReal.ofReal (4 / τ) *
        (ENNReal.ofReal (2 / 73728) * closePairSqSup W δ x + B) := fun x => by
    by_cases hx : x ∈ bad
    · rw [indicator_of_mem hx, Pi.one_apply]
      exact le_add_right prob_le_one
    rw [indicator_of_notMem hx, zero_add]
    have hc := lintegral_indepSignedSup_closePairSq_le hh hr hW δ x (M := M)
      (not_lt.1 (by rw [hbad] at hx; exact hx))
    rw [← hB] at hc
    have hsub : Prod.mk x ⁻¹' {q | ENNReal.ofReal τ / 4 < indepSignedSup (closePairSq W δ) q} ⊆
        {e | ENNReal.ofReal τ / 4 ≤ (indepSignedSup (closePairSq W δ) ∘ Prod.mk x) e} :=
      fun e he => by
        simp only [mem_preimage, mem_ofPred_eq, Function.comp_apply] at he ⊢; exact he.le
    calc rademacherMeasure m
          (Prod.mk x ⁻¹' {q | ENNReal.ofReal τ / 4 < indepSignedSup (closePairSq W δ) q})
        ≤ rademacherMeasure m
            {e | ENNReal.ofReal τ / 4 ≤ (indepSignedSup (closePairSq W δ) ∘ Prod.mk x) e} :=
          measure_mono hsub
      _ = ENNReal.ofReal (4 / τ) * (ENNReal.ofReal τ / 4 * rademacherMeasure m
            {e | ENNReal.ofReal τ / 4 ≤ (indepSignedSup (closePairSq W δ) ∘ Prod.mk x) e}) := by
          rw [← mul_assoc, h4, h41, one_mul]
      _ ≤ ENNReal.ofReal (4 / τ) *
            ∫⁻ e, (indepSignedSup (closePairSq W δ) ∘ Prod.mk x) e ∂(rademacherMeasure m) := by
          gcongr
          exact mul_meas_ge_le_lintegral₀ (μ := rademacherMeasure m)
            (hSm.comp (measurable_prodMk_left (x := x))).aemeasurable (ENNReal.ofReal τ / 4)
      _ ≤ _ := by
          gcongr
          exact hc
  rw [Measure.prod_apply hE]
  have hFm : Measurable fun x => ENNReal.ofReal (4 / τ) *
      (ENNReal.ofReal (2 / 73728) * closePairSqSup W δ x + B) :=
    ((hVm.const_mul _).add_const _).const_mul _
  calc ∫⁻ x, rademacherMeasure m
        (Prod.mk x ⁻¹' {q | ENNReal.ofReal τ / 4 < indepSignedSup (closePairSq W δ) q})
        ∂(Measure.pi P)
      ≤ ∫⁻ x, (bad.indicator 1 x + ENNReal.ofReal (4 / τ) *
          (ENNReal.ofReal (2 / 73728) * closePairSqSup W δ x + B)) ∂(Measure.pi P) :=
        lintegral_mono hpt
    _ = ∫⁻ x, bad.indicator 1 x ∂(Measure.pi P) + ∫⁻ x, ENNReal.ofReal (4 / τ) *
          (ENNReal.ofReal (2 / 73728) * closePairSqSup W δ x + B) ∂(Measure.pi P) :=
        lintegral_add_right' _ hFm.aemeasurable
    _ ≤ Measure.pi P bad + _ := by
        gcongr
        exact lintegral_indicator_one_le bad
    _ = _ := by
        rw [lintegral_const_mul _ ((hVm.const_mul _).add_const _),
          lintegral_add_right _ measurable_const, lintegral_const_mul _ hVm, lintegral_const,
          measure_univ, mul_one]

/-- **The expectation bound for `θₙ²` at a fixed `n` for an arbitrary index set** (the second
half of the proof of Theorem 2.11.1, van der Vaart and Wellner (2023), p. 298, for truncated
processes). The statement is that of `lintegral_closePairSqSup_le` with the countability of `T`
replaced by the book's measurability hypothesis for squared increments (p. 296): the map
`x ↦ sup_{ρ(s,t)<δ} |∑ᵢ eᵢ (Wᵢ(s) − Wᵢ(t))²|` is measurable for every `e ∈ {−1, 0, 1}^m`. Let
`|Wᵢ| ≤ h` (`h > 0`), `∑ᵢ E(Wᵢ(s) − Wᵢ(t))² ≤ c₀` whenever `ρ(s, t) < δ`, and let the packing
number of `(T, dₙ)` at scale `r/2` exceed `M` with probability at most `1/384`. Then
`E sup_{ρ(s,t)<δ} dₙ²(s, t) ≤ 26 c₀ + 864 h² + 2³² (r² + h² Λ²)`, `Λ = √(2 log (2M²))`.

The quantile step is that of `lintegral_closePairSqSup_le` (Chebyshev, Lemma 2.3.7 and the
conditional net bound). The moment step is Hoffmann-Jørgensen's inequality for the nonnegative
summands `(Wᵢ(s) − Wᵢ(t))²` (`lintegral_finsetSumSup_le`), which needs only the measurability of
their partial suprema; the library's mean-zero inequality would need a countable index set. -/
theorem lintegral_closePairSqSup_le_of_measurable (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {W : Fin m → 𝒳 → T → ℝ}
    (hWm : ∀ i t, Measurable fun y => W i y t) {h r δ c₀ : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hc₀0 : 0 ≤ c₀) (hW : ∀ i y t, |W i y t| ≤ h)
    (hWsq : ∀ e : Fin m → SignType, Measurable (coefClosePairSqSup W δ fun i => (e i : ℝ)))
    (hc₀ : ∀ p : {p : T × T // dist p.1 p.2 < δ}, ∑ i, ∫ y, closePairSq W δ i y p ∂P i ≤ c₀)
    {M : ℕ} (hq : 384 * Measure.pi P {x | (M : ℕ∞) <
      Metric.packingNumber (r / 2).toNNReal (range (pathVec W x))} ≤ 1) :
    ∫⁻ x, closePairSqSup W δ x ∂(Measure.pi P) ≤
      ENNReal.ofReal (26 * c₀ + 864 * h ^ 2 +
        2 ^ 32 * (r ^ 2 + h ^ 2 * √(2 * Real.log (2 * (M : ℝ) ^ 2)) ^ 2)) := by
  classical
  have hVm : Measurable (closePairSqSup W δ) := by
    rw [closePairSqSup_eq_coef]; exact hWsq _
  have hSm : Measurable (indepSignedSup (closePairSq W δ)) :=
    measurable_from_prod_countable_left fun e => by
      simp_rw [indepSignedSup_closePairSq_eq]
      exact hWsq _
  have hA : ∀ A, Measurable (finsetSumSup (closePairSq W δ) A) := fun A => by
    rw [finsetSumSup_closePairSq_eq]; exact hWsq _
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = √(2 * Real.log (2 * (M : ℝ) ^ 2)) := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = Measure.pi P {x | (M : ℕ∞) <
      Metric.packingNumber (r / 2).toNNReal (range (pathVec W x))} := ⟨_, rfl⟩
  rw [← hqdef] at hq
  rw [← hΛ]
  obtain ⟨c, hc⟩ : ∃ c, c = ∫⁻ x, closePairSqSup W δ x ∂(Measure.pi P) := ⟨_, rfl⟩
  rw [← hc]
  have hcfin : c ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (m * (4 * h ^ 2))) ENNReal.ofReal_ne_top ?_
    calc c ≤ ∫⁻ _x, ENNReal.ofReal (m * (4 * h ^ 2)) ∂(Measure.pi P) :=
          hc ▸ lintegral_mono fun x => closePairSqSup_le hW δ x
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  obtain ⟨cr, hcr⟩ : ∃ cr, cr = c.toReal := ⟨_, rfl⟩
  have hcr0 : 0 ≤ cr := hcr ▸ ENNReal.toReal_nonneg
  have hcc : c = ENNReal.ofReal cr := by rw [hcr, ENNReal.ofReal_toReal hcfin]
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ, Rr = 73730 * (r ^ 2 + h ^ 2 * Λ ^ 2) := ⟨_, rfl⟩
  have hRr0 : 0 ≤ Rr := by rw [hRr]; positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 / 73728 * cr + Rr := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1536 * X + 32 * h ^ 2 + c₀ := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  -- Chebyshev and symmetrization
  have hβ : ∀ p : {p : T × T // dist p.1 p.2 < δ}, (2 : ℝ≥0∞)⁻¹ ≤ Measure.pi P
      {y | ‖∑ i, (closePairSq W δ i (y i) p - ∫ z, closePairSq W δ i z p ∂P i)‖ₑ ≤
        ENNReal.ofReal τ / 2} := fun p =>
    half_le_measure_abs_sum_sub_le P (f := fun i y => closePairSq W δ i y p)
      (fun i => measurable_closePairSq hWm δ i p) (fun i y => closePairSq_nonneg W δ i y p)
      (fun i y => closePairSq_le hW δ i y p) (hc₀ p) hτ0 (by
        have : 32 * h ^ 2 + c₀ ≤ τ := by rw [hτ]; linarith
        nlinarith [sq_nonneg (32 * h ^ 2 - c₀), sq_nonneg h])
  have hsym := measure_indepCenteredSup_lt_le P (closePairSq W δ) hβ
  have hprod := measure_indepSignedSup_closePairSq_lt_le_of_measurable P hSm hVm hh hr hτ0 hW M
  rw [← hqdef, ← hc, ← hΛ, ← hRr, hcc] at hprod
  have hXe : ENNReal.ofReal (4 / τ) * (ENNReal.ofReal (2 / 73728) * ENNReal.ofReal cr +
      ENNReal.ofReal Rr) = ENNReal.ofReal (4 * X / τ) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) hRr0,
      ← ENNReal.ofReal_mul (by positivity), hX]
    congr 1; ring
  rw [hXe] at hprod
  have hV : Measure.pi P {x | ENNReal.ofReal τ < indepCenteredSup P (closePairSq W δ) x} ≤
      4 * (q + ENNReal.ofReal (4 * X / τ)) := by
    calc Measure.pi P {x | ENNReal.ofReal τ < indepCenteredSup P (closePairSq W δ) x}
        = 2 * (2⁻¹ * Measure.pi P
            {x | ENNReal.ofReal τ < indepCenteredSup P (closePairSq W δ) x}) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * (2 * (q + ENNReal.ofReal (4 * X / τ))) := by
          gcongr 2 * ?_
          exact hsym.trans (by gcongr)
      _ = 4 * (q + ENNReal.ofReal (4 * X / τ)) := by rw [← mul_assoc]; norm_num
  have h48 : 48 * Measure.pi P
      {x | ENNReal.ofReal τ < indepCenteredSup P (closePairSq W δ) x} ≤ 1 := by
    have h1 : 192 * q ≤ 2⁻¹ := by
      calc 192 * q = 2⁻¹ * (384 * q) := by
            rw [← mul_assoc]; congr 1
            rw [show (384 : ℝ≥0∞) = 2 * 192 by norm_num, ← mul_assoc,
              ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ 2⁻¹ * 1 := by gcongr
        _ = 2⁻¹ := mul_one _
    have h2 : 192 * ENNReal.ofReal (4 * X / τ) ≤ 2⁻¹ := by
      have hle : 192 * (4 * X / τ) ≤ 2⁻¹ := by
        rw [mul_div_assoc', div_le_iff₀ hτ0, hτ]; nlinarith
      calc 192 * ENNReal.ofReal (4 * X / τ) = ENNReal.ofReal (192 * (4 * X / τ)) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ ≤ ENNReal.ofReal 2⁻¹ := ENNReal.ofReal_le_ofReal hle
        _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    calc 48 * Measure.pi P {x | ENNReal.ofReal τ < indepCenteredSup P (closePairSq W δ) x}
        ≤ 48 * (4 * (q + ENNReal.ofReal (4 * X / τ))) := by gcongr
      _ = 192 * q + 192 * ENNReal.ofReal (4 * X / τ) := by rw [← mul_assoc, mul_add]; norm_num
      _ ≤ 2⁻¹ + 2⁻¹ := add_le_add h1 h2
      _ = 1 := ENNReal.inv_two_add_inv_two
  -- `θ² ≤ c₀ + V` pointwise
  have hΘV : ∀ x, closePairSqSup W δ x ≤
      ENNReal.ofReal c₀ + indepCenteredSup P (closePairSq W δ) x := fun x => iSup_le fun p => by
    have h1 : ∑ i, closePairSq W δ i (x i) p ≤
        c₀ + |∑ i, (closePairSq W δ i (x i) p - ∫ z, closePairSq W δ i z p ∂P i)| := by
      have h2 : ∑ i, closePairSq W δ i (x i) p = ∑ i, ∫ z, closePairSq W δ i z p ∂P i +
          ∑ i, (closePairSq W δ i (x i) p - ∫ z, closePairSq W δ i z p ∂P i) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2]
      exact add_le_add (hc₀ p) (le_abs_self _)
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => closePairSq_nonneg W δ i (x i) p)]
    refine (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans ?_)
    refine add_le_add le_rfl ?_
    rw [← Real.eNorm_eq_ofReal_abs]
    exact le_iSup (fun k => ‖∑ i, (closePairSq W δ i (x i) k -
      ∫ z, closePairSq W δ i z k ∂P i)‖ₑ) p
  -- the quantile condition for the nonnegative Hoffmann-Jørgensen inequality
  have h3 : 3 * Measure.pi P {x | ENNReal.ofReal (c₀ + τ) <
      finsetSumSup (closePairSq W δ) Finset.univ x} ≤ 2⁻¹ := by
    have hsub : {x | ENNReal.ofReal (c₀ + τ) < finsetSumSup (closePairSq W δ) Finset.univ x} ⊆
        {x | ENNReal.ofReal τ < indepCenteredSup P (closePairSq W δ) x} := fun x hx => by
      simp only [mem_ofPred_eq] at hx ⊢
      have hx' : ENNReal.ofReal c₀ + ENNReal.ofReal τ <
          ENNReal.ofReal c₀ + indepCenteredSup P (closePairSq W δ) x := by
        rw [← ENNReal.ofReal_add hc₀0 hτ0.le]
        exact hx.trans_le (hΘV x)
      exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).1 hx'
    rw [ENNReal.le_inv_iff_mul_le]
    calc 3 * Measure.pi P {x | ENNReal.ofReal (c₀ + τ) <
          finsetSumSup (closePairSq W δ) Finset.univ x} * 2
        ≤ 3 * Measure.pi P {x | ENNReal.ofReal τ < indepCenteredSup P (closePairSq W δ) x} *
            2 := by gcongr
      _ = 6 * Measure.pi P {x | ENNReal.ofReal τ < indepCenteredSup P (closePairSq W δ) x} := by
          ring
      _ ≤ 48 * Measure.pi P
            {x | ENNReal.ofReal τ < indepCenteredSup P (closePairSq W δ) x} := by
          gcongr; norm_num
      _ ≤ 1 := h48
  have hHJ := lintegral_finsetSumSup_le P (closePairSq_nonneg W δ) hA h3
  have hmax : ∫⁻ x, ⨆ i, finsetSumSup (closePairSq W δ) {i} x ∂(Measure.pi P) ≤
      ENNReal.ofReal (4 * h ^ 2) := by
    calc ∫⁻ x, ⨆ i, finsetSumSup (closePairSq W δ) {i} x ∂(Measure.pi P)
        ≤ ∫⁻ _x, ENNReal.ofReal (4 * h ^ 2) ∂(Measure.pi P) :=
          lintegral_mono fun x => iSup_le fun i => iSup_le fun p => by
            rw [Finset.sum_singleton, Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg (closePairSq_nonneg W δ i (x i) p)]
            exact ENNReal.ofReal_le_ofReal (closePairSq_le hW δ i (x i) p)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hcle : c ≤ ENNReal.ofReal (6 * (c₀ + τ + 4 * h ^ 2)) := by
    calc c = ∫⁻ x, finsetSumSup (closePairSq W δ) Finset.univ x ∂(Measure.pi P) := hc
      _ ≤ 6 * (ENNReal.ofReal (c₀ + τ) + ENNReal.ofReal (4 * h ^ 2)) :=
          hHJ.trans (by gcongr)
      _ = ENNReal.ofReal (6 * (c₀ + τ + 4 * h ^ 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  rw [hcc] at hcle ⊢
  have hcr' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcle
  refine ENNReal.ofReal_le_ofReal ?_
  have hRrΛ : 0 ≤ r ^ 2 + h ^ 2 * Λ ^ 2 := by positivity
  rw [hτ, hX, hRr] at hcr'
  nlinarith

end ThetaBound

/-! ### `θₙ → 0` and Theorem 2.11.1 under the book's measurability hypotheses -/

section Theorem2111

variable {T : Type*} [PseudoMetricSpace T] {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

/-- **`θₙ → 0` in probability for an arbitrary index set** (van der Vaart and Wellner (2023),
Theorem 2.11.1, second half of the proof, p. 298), under the book's measurability hypothesis for
squared increments (p. 296): for every `n`, `δ > 0` and `e ∈ {−1, 0, 1}^{m_n}` the map
`x ↦ sup_{ρ(s,t)<δ} |∑ᵢ eᵢ (Z_{ni}(xᵢ, s) − Z_{ni}(xᵢ, t))²|` is measurable (`hmeasSq`). The other
hypotheses are those of `tendsto_measure_dist_pathVec_of_randomEntropy`: measurable coordinates,
the Lindeberg condition through a measurable envelope `G_{ni} ∈ L₂`, the `L₂` condition and the
random entropy condition (2.11.2) in probability (library form). Then
`θₙ = sup_{ρ(s,t)<δₙ} dₙ(s, t) → 0` in probability for every `δₙ ↓ 0`.

The proof is that of the countable case with `lintegral_closePairSqSup_le_of_measurable` in
place of `lintegral_closePairSqSup_le`; the truncated processes inherit the measurability
hypothesis (`measurable_coefClosePairSqSup_truncProc`). -/
theorem tendsto_measure_dist_pathVec_of_randomEntropy_of_measurable
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hmeasSq : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin (m n) → SignType,
      Measurable (coefClosePairSqSup (Z n) δ fun i => (e i : ℝ)))
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hGm : ∀ n i, Measurable (G n i))
    (hG2 : ∀ n i, MemLp (G n i) 2 (P n i)) (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0))
    (δ : ℕ → ℝ≥0) (hδa : Antitone δ) (hδp : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => Measure.pi (P n) {x | ∃ s t, dist s t < δ n ∧
      η < dist (pathVec (Z n) x s) (pathVec (Z n) x t)}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, he0, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, by rw [ENNReal.ofReal_toReal h]⟩
  set B : ℝ := e * η ^ 2 / 2 with hB
  have hB0 : 0 < B := by positivity
  set r : ℝ := √(B / 2 ^ 34) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = B / 2 ^ 34 := Real.sq_sqrt (by positivity)
  obtain ⟨M, hM⟩ := exists_eventually_measure_packingNumber_gt_le (P := P) (Z := Z) hJ
    (half_pos hr0) (ε := 384⁻¹) (by simp)
  set Λ := √(2 * Real.log (2 * (M : ℝ) ^ 2)) with hΛ
  set h : ℝ := √(B / (4 * (864 + 2 ^ 32 * Λ ^ 2))) with hhdef
  have hh0 : 0 < h := Real.sqrt_pos.2 (by positivity)
  have hh2 : h ^ 2 = B / (4 * (864 + 2 ^ 32 * Λ ^ 2)) := Real.sq_sqrt (by positivity)
  set c₀ : ℝ := B / 104 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have htot : 26 * c₀ + 864 * h ^ 2 + 2 ^ 32 * (r ^ 2 + h ^ 2 * Λ ^ 2) = 3 * B / 4 := by
    have : 864 * h ^ 2 + 2 ^ 32 * (h ^ 2 * Λ ^ 2) = B / 4 := by
      rw [show 864 * h ^ 2 + 2 ^ 32 * (h ^ 2 * Λ ^ 2) = h ^ 2 * (864 + 2 ^ 32 * Λ ^ 2) by ring,
        hh2]
      field_simp
    rw [hc₀, hr2]
    linarith
  have hevL2 := (ENNReal.tendsto_nhds_zero.1 (hL2 δ hδa hδp hδ0)) (ENNReal.ofReal c₀)
    (ENNReal.ofReal_pos.2 hc₀0)
  have hbig : Tendsto (fun n => ∑ i, (P n i) {y | h < G n i y}) atTop (𝓝 0) := by
    have hfirst := tendsto_sum_lintegral_indicator_of_sq (P := P) hGm hG2 hGL hh0
    have hmul : Tendsto (fun n => ENNReal.ofReal h⁻¹ * ∑ i, ∫⁻ y,
        ENNReal.ofReal ({x : ℝ | h < x}.indicator id (G n i y)) ∂P n i) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hfirst (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ => zero_le) fun n => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hmeas : Measurable fun y => ENNReal.ofReal ({x : ℝ | h < x}.indicator id (G n i y)) :=
      ENNReal.measurable_ofReal.comp ((measurable_id.indicator measurableSet_Ioi).comp
        (hGm n i))
    have hmk := mul_meas_ge_le_lintegral₀ (μ := P n i) hmeas.aemeasurable (ENNReal.ofReal h)
    calc (P n i) {y | h < G n i y}
        ≤ (P n i) {y | ENNReal.ofReal h ≤
            ENNReal.ofReal ({x : ℝ | h < x}.indicator id (G n i y))} := by
          refine measure_mono fun y hy => ?_
          simp only [mem_ofPred_eq] at hy ⊢
          rw [indicator_of_mem (show G n i y ∈ {x : ℝ | h < x} from hy), id]
          exact ENNReal.ofReal_le_ofReal hy.le
      _ = ENNReal.ofReal h⁻¹ * (ENNReal.ofReal h * (P n i) {y | ENNReal.ofReal h ≤
            ENNReal.ofReal ({x : ℝ | h < x}.indicator id (G n i y))}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hh0.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  have hevbig := (ENNReal.tendsto_nhds_zero.1 hbig) (ENNReal.ofReal (e / 2))
    (ENNReal.ofReal_pos.2 (half_pos he0))
  filter_upwards [hevL2, hevbig, hM] with n hnL2 hnbig hnM
  set W := truncProc (Z n) (G n) h with hWdef
  have hWm : ∀ i t, Measurable fun y => W i y t :=
    measurable_truncProc (hZm n) (hGm n) h
  have hWb : ∀ i y t, |W i y t| ≤ h := abs_truncProc_le (hG n) hh0.le
  have hWsq : ∀ e : Fin (m n) → SignType,
      Measurable (coefClosePairSqSup W (δ n) fun i => (e i : ℝ)) :=
    measurable_coefClosePairSqSup_truncProc (hGm n) (hmeasSq n (δ n) (NNReal.coe_pos.2 (hδp n)))
      h
  have hVm : Measurable (closePairSqSup W (δ n)) := by
    rw [closePairSqSup_eq_coef]; exact hWsq _
  have hZ2 : ∀ i t, MemLp (fun y => Z n i y t) 2 (P n i) := fun i t =>
    memLp_two_of_abs_le_envelope (hZm n i) (hG2 n i) (hG n i) t
  have hc : ∀ p : {p : T × T // dist p.1 p.2 < (δ n : ℝ)},
      ∑ i, ∫ y, closePairSq W (δ n) i y p ∂P n i ≤ c₀ := fun p => by
    have h1 : ∑ i, ∫ y, (Z n i y p.1.1 - Z n i y p.1.2) ^ 2 ∂P n i ≤ c₀ := by
      have := (le_iSup_of_le p.1.1 (le_iSup_of_le p.1.2 (le_iSup_of_le p.2 le_rfl))).trans hnL2
      exact (ENNReal.ofReal_le_ofReal_iff hc₀0.le).1 this
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h1
    refine integral_mono_of_nonneg (ae_of_all _ fun y => closePairSq_nonneg W _ i y p)
      (((hZ2 i p.1.1).sub (hZ2 i p.1.2)).integrable_sq) (ae_of_all _ fun y => ?_)
    simp only [closePairSq, hWdef, truncProc]
    split_ifs <;> simp [sq_nonneg]
  have hq : 384 * Measure.pi (P n) {x | (M : ℕ∞) <
      Metric.packingNumber (r / 2).toNNReal (range (pathVec W x))} ≤ 1 := by
    have h1 : Measure.pi (P n) {x | (M : ℕ∞) <
        Metric.packingNumber (r / 2).toNNReal (range (pathVec W x))} ≤ 384⁻¹ :=
      by
        refine le_trans (measure_mono ?_) hnM
        intro x hx
        simp only [mem_ofPred_eq] at hx ⊢
        exact hx.trans_le (packingNumber_range_pathVec_truncProc_le _ _ _ _ _)
    calc 384 * _ ≤ 384 * (384 : ℝ≥0∞)⁻¹ := by gcongr
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hθ := lintegral_closePairSqSup_le_of_measurable (P n) hWm hh0 hr0 hc₀0.le hWb hWsq hc hq
  rw [← hΛ, htot] at hθ
  have hsub : {x : Fin (m n) → 𝒳 n | ∃ s t, dist s t < δ n ∧
      η < dist (pathVec (Z n) x s) (pathVec (Z n) x t)} ⊆
      (⋃ i, (fun x : Fin (m n) → 𝒳 n => x i) ⁻¹' {y | h < G n i y}) ∪
        {x | ENNReal.ofReal (η ^ 2) ≤ closePairSqSup W (δ n) x} := by
    rintro x ⟨s, t, hst, hlt⟩
    by_cases hall : ∀ i, G n i (x i) ≤ h
    · right
      have hpv : ∀ u, pathVec W x u = pathVec (Z n) x u := fun u => by
        ext i; simp [pathVec, hWdef, truncProc, hall i]
      have h1 : η ^ 2 < ∑ i, closePairSq W (δ n) i (x i) ⟨(s, t), hst⟩ := by
        have h2 : η ^ 2 < ‖pathVec W x s - pathVec W x t‖ ^ 2 := by
          rw [hpv, hpv, ← dist_eq_norm]
          exact pow_lt_pow_left₀ hlt hη.le two_ne_zero
        rw [norm_pathVec_sub_sq] at h2
        exact h2
      exact (ENNReal.ofReal_le_ofReal h1.le).trans
        (ofReal_sum_closePairSq_le_closePairSqSup W (δ n) x ⟨(s, t), hst⟩)
    · left
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact mem_iUnion.2 ⟨i, hi⟩
  have hη2 : ENNReal.ofReal (η ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  calc Measure.pi (P n) {x | ∃ s t, dist s t < δ n ∧
        η < dist (pathVec (Z n) x s) (pathVec (Z n) x t)}
      ≤ Measure.pi (P n) (⋃ i, (fun x : Fin (m n) → 𝒳 n => x i) ⁻¹' {y | h < G n i y}) +
        Measure.pi (P n) {x | ENNReal.ofReal (η ^ 2) ≤ closePairSqSup W (δ n) x} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (3 * B / 4) / ENNReal.ofReal (η ^ 2) := by
        gcongr
        · refine (measure_iUnion_fintype_le _ _).trans (le_trans (le_of_eq ?_) hnbig)
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (measurePreserving_eval (P n) i).measure_preimage
            (measurableSet_lt measurable_const (hGm n i)).nullMeasurableSet
        · exact (meas_ge_le_lintegral_div hVm.aemeasurable hη2 ENNReal.ofReal_ne_top).trans
            (by gcongr)
    _ = ENNReal.ofReal (e / 2 + 3 * e / 8) := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        rw [hB]
        field_simp
        ring
    _ ≤ ε := (ENNReal.ofReal_le_ofReal (by linarith)).trans heε

/-- **Theorem 2.11.1, asymptotic equicontinuity, for an arbitrary index set** (van der Vaart and
Wellner (2023), p. 297), under the book's measurability hypotheses (p. 296): signed sums of
increments (`hmeas`, signs in `{−1, 1}`) and of squared increments (`hmeasSq`, coefficients in
`{−1, 0, 1}`). With the Lindeberg condition on norms (through a measurable envelope
`G_{ni} ∈ L₂`), the `L₂` condition and the entropy condition (2.11.2) in outer probability
(library form), each for every `δₙ ↓ 0`, the sums `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})` are
asymptotically uniformly `ρ`-equicontinuous in probability. `θₙ → 0` is derived
(`tendsto_measure_dist_pathVec_of_randomEntropy_of_measurable`), not assumed. **Deviation.** The
book (p. 296) allows measurability with respect to the completion of the product probability
space; here product-σ-algebra measurability is required, a mild strengthening. -/
theorem asymptoticallyEquicontinuous_of_randomEntropy_of_measurable
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin (m n) → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (Z n) δ) (x, e))
    (hmeasSq : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin (m n) → SignType,
      Measurable (coefClosePairSqSup (Z n) δ fun i => (e i : ℝ)))
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hGm : ∀ n i, Measurable (G n i))
    (hG2 : ∀ n i, MemLp (G n i) 2 (P n i)) (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0)) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi (P n)) X atTop :=
  asymptoticallyEquicontinuous_of_randomEntropy
    (fun n i => memLp_two_of_abs_le_envelope (hZm n i) (hG2 n i) (hG n i)) hX hmeas hL2 hJ
    fun δ h1 h2 h3 η hη => tendsto_measure_dist_pathVec_of_randomEntropy_of_measurable hZm
      hmeasSq G hGm hG2 hG hGL hL2 hJ δ h1 h2 h3 η hη

/-- **Theorem 2.11.1 (random entropy CLT) for an arbitrary index set under the book's
measurability hypotheses** (van der Vaart and Wellner (2023), p. 297). For each `n` let
`Z_{n1}, …, Z_{n m_n}` be independent processes on `(𝒳ₙ^{m_n}, ⊗ P_{ni})` indexed by a totally
bounded semimetric space `(T, ρ)` of any cardinality, with measurable coordinates, and assume
* the measurability hypotheses of p. 296: for every `n` and `δ > 0` the maps
  `x ↦ sup_{ρ(s,t)<δ} |∑ᵢ eᵢ (Z_{ni}(s) − Z_{ni}(t))|` (`e ∈ {−1, 1}^{m_n}`) and
  `x ↦ sup_{ρ(s,t)<δ} |∑ᵢ eᵢ (Z_{ni}(s) − Z_{ni}(t))²|` (`e ∈ {−1, 0, 1}^{m_n}`) are measurable;
* the Lindeberg condition on norms, through a measurable envelope `G_{ni} ≥ |Z_{ni}(·, t)|` with
  `E G_{ni}² < ∞` and `∑ᵢ E G_{ni}² 1{G_{ni} > η} → 0` for every `η > 0`;
* `sup_{ρ(s,t)<δₙ} ∑ᵢ E(Z_{ni}(s) − Z_{ni}(t))² → 0` for every `δₙ ↓ 0`;
* (2.11.2): `∫₀^{δₙ} ψ₂⁻¹(D(ε, T, dₙ)) dε → 0` in outer probability for every `δₙ ↓ 0`
  (library convention: packing numbers, `ψ₂⁻¹(m) = √(log(1 + m))`);
* the covariance functions converge pointwise to `K`.
Then `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})` converges weakly in `ℓ^∞(T)` to a tight Borel law with
marginals `N(0, (K(tⱼ, tₗ))ⱼₗ)` and almost all paths uniformly `ρ`-continuous.

**Relation to the book.** This is the book's theorem with its measurability hypotheses, the
first family restricted to signs `±1` (weaker than the book's). The book (p. 296) allows
measurability with respect to the completion of the product probability space; here
product-σ-algebra measurability is required, a mild strengthening. The other deviations are
those of
`exists_weakConv_of_randomEntropy_countable`: the Lindeberg condition through a measurable
envelope with `E G_{ni}² < ∞` for every `n` (the book's `‖Z_{ni}‖*_T`; the measurable cover is
such an envelope when it is square integrable), measurable coordinates `Z_{ni}(·, t)`, and
entropy integrals in the library's convention (which the book's (2.11.2) implies; not
formalized). For a countable index set both measurability hypotheses hold
(`measurable_indepSignedSup_closePairIncr_of_countable`,
`measurable_coefClosePairSqSup_of_countable`), so this theorem contains
`exists_weakConv_of_randomEntropy_countable`. For a countable path separant the first hypothesis
holds (`measurable_indepSignedSup_closePairIncr_of_isPathSeparant`); the second follows in the
same way but is not formalized, so the separable case is not formally derived from this one. -/
theorem exists_weakConv_of_randomEntropy_of_measurable [Nonempty T]
    (hT : TotallyBounded (univ : Set T))
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin (m n) → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (Z n) δ) (x, e))
    (hmeasSq : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin (m n) → SignType,
      Measurable (coefClosePairSqSup (Z n) δ fun i => (e i : ℝ)))
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hGm : ∀ n i, Measurable (G n i))
    (hG2 : ∀ n i, MemLp (G n i) 2 (P n i)) (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, ∫ y, (Z n i y s - ∫ y', Z n i y' s ∂P n i) *
      (Z n i y t - ∫ y', Z n i y' t ∂P n i) ∂P n i) atTop (𝓝 (K s t))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε :=
  exists_weakConv_of_randomEntropy hT hZm hX hmeas G hG2 hG hGL hL2 hJ
    (fun δ h1 h2 h3 η hη => tendsto_measure_dist_pathVec_of_randomEntropy_of_measurable hZm
      hmeasSq G hGm hG2 hG hGL hL2 hJ δ h1 h2 h3 η hη) hK

end Theorem2111

/-! ### Product-form processes and non-vacuity on `[0, 1]` -/

section ProductForm

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ} {T : Type*} [PseudoMetricSpace T]

omit [MeasurableSpace 𝒳] in
theorem coefClosePairSqSup_mul_eq (u : Fin m → 𝒳 → ℝ) (v : T → ℝ) (δ : ℝ) (e : Fin m → ℝ)
    (x : Fin m → 𝒳) :
    coefClosePairSqSup (fun i y t => u i y * v t) δ e x =
      ‖∑ i, e i * u i (x i) ^ 2‖ₑ *
        ⨆ p : {p : T × T // dist p.1 p.2 < δ}, ‖(v p.1.1 - v p.1.2) ^ 2‖ₑ := by
  rw [ENNReal.mul_iSup]
  unfold coefClosePairSqSup
  congr 1
  funext p
  rw [← eNorm_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [closePairSq]
  ring

omit [MeasurableSpace 𝒳] in
theorem indepSignedSup_closePairIncr_mul_eq (u : Fin m → 𝒳 → ℝ) (v : T → ℝ) (δ : ℝ)
    (e : Fin m → Bool) (x : Fin m → 𝒳) :
    indepSignedSup (closePairIncr (fun i y t => u i y * v t) δ) (x, e) =
      ‖∑ i, boolSign (e i) * u i (x i)‖ₑ *
        ⨆ p : {p : T × T // dist p.1 p.2 < δ}, ‖v p.1.1 - v p.1.2‖ₑ := by
  rw [ENNReal.mul_iSup]
  unfold indepSignedSup
  congr 1
  funext p
  rw [← eNorm_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [closePairIncr]
  ring

/-- **Both measurability hypotheses of p. 296 hold for product-form processes**
`Zᵢ(y, t) = uᵢ(y) v(t)` with measurable `uᵢ`, on any index set and for any `v`: the suprema
factor as `|∑ᵢ eᵢ uᵢ(xᵢ)²| · sup_{ρ(s,t)<δ} (v(s) − v(t))²`. -/
theorem measurable_coefClosePairSqSup_of_mul {u : Fin m → 𝒳 → ℝ} (hu : ∀ i, Measurable (u i))
    (v : T → ℝ) (δ : ℝ) (e : Fin m → ℝ) :
    Measurable (coefClosePairSqSup (fun i y t => u i y * v t) δ e) := by
  simp_rw [funext (coefClosePairSqSup_mul_eq u v δ e)]
  exact (Finset.measurable_sum _ fun i _ =>
    (((hu i).comp (measurable_pi_apply i)).pow_const 2).const_mul _).eNorm.mul_const _

/-- The first measurability hypothesis of p. 296 for product-form processes. -/
theorem measurable_indepSignedSup_closePairIncr_of_mul {u : Fin m → 𝒳 → ℝ}
    (hu : ∀ i, Measurable (u i)) (v : T → ℝ) (δ : ℝ) (e : Fin m → Bool) :
    Measurable fun x => indepSignedSup (closePairIncr (fun i y t => u i y * v t) δ) (x, e) := by
  simp_rw [indepSignedSup_closePairIncr_mul_eq u v δ e]
  exact (Finset.measurable_sum _ fun i _ =>
    ((hu i).comp (measurable_pi_apply i)).const_mul _).eNorm.mul_const _

end ProductForm

section UnitInterval

/-- **Non-vacuity of `exists_weakConv_of_randomEntropy_of_measurable`** on the uncountable index
set `T = [0, 1]` with `ρ(s, t) = |s − t|`: for i.i.d. real `x₁, x₂, …` with law `Q`, mean `a`,
`σ² = E (x − a)²` and `E x² < ∞`, the processes `Z_{ni}(x, t) = n^{-1/2} xᵢ t` (`i < n`) satisfy
both measurability hypotheses of p. 296 (`measurable_coefClosePairSqSup_of_mul`,
`measurable_indepSignedSup_closePairIncr_of_mul`), the Lindeberg condition (envelopes
`G_{ni} = n^{-1/2} |xᵢ|`), the `L₂` condition, (2.11.2) in probability and convergence of
covariances to `s t σ²`. Hence `Xₙ(t) = t n^{-1/2} ∑ᵢ (xᵢ − a)` converges weakly in
`ℓ^∞([0, 1])` to a tight law with marginals `N(0, (tⱼ tₗ σ²)ⱼₗ)`, non-degenerate when `Q` is not
a point mass. The example is rank one; it shows that the hypotheses are jointly satisfiable on
an uncountable index set with a nontrivial limit. -/
theorem exists_weakConv_unitInterval_randomEntropy_measurable_example (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (hQ2 : MemLp (fun y : ℝ => y) 2 Q) :
    ∃ ν : Measure (LInf (Icc (0 : ℝ) 1)), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Q)
        (fun n x => unitLinearPath ((√(n : ℝ))⁻¹ * ∑ i, (x i - ∫ y, y ∂Q))) atTop ν ∧
      ∀ k (c : Fin k → Icc (0 : ℝ) 1) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun j l => (c j : ℝ) * c l * ∫ y, (y - ∫ y', y' ∂Q) ^ 2 ∂Q)) := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  set a : ℝ := ∫ y, y ∂Q with ha
  set σ2 : ℝ := ∫ y, (y - a) ^ 2 ∂Q with hσ2
  set c : ℕ → ℝ := fun n => (√(n : ℝ))⁻¹ with hcdef
  set C : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q with hCdef
  have hQl : C ≠ ⊤ := hQ2.integrable_sq.lintegral_lt_top.ne
  have hMm : ∀ (n : ℕ) (i : Fin n), Measurable fun y : ℝ => |c n * y| :=
    fun n i => continuous_abs.measurable.comp (measurable_id.const_mul _)
  have hum : ∀ (n : ℕ) (i : Fin n), Measurable fun y : ℝ => c n * y :=
    fun n i => measurable_id.const_mul _
  have hZm : ∀ (n : ℕ) (i : Fin n) (t : Icc (0 : ℝ) 1), Measurable fun y : ℝ => c n * y * t :=
    fun n i t => (measurable_id.const_mul _).mul_const _
  have hZint : ∀ (n : ℕ) (t : Icc (0 : ℝ) 1), ∫ y, c n * y * t ∂Q = c n * a * t := by
    intro n t; rw [integral_mul_const, integral_const_mul]
  have hG : ∀ (n : ℕ) (i : Fin n) (y : ℝ) (t : Icc (0 : ℝ) 1), |c n * y * t| ≤ |c n * y| := by
    intro n i y t
    have ht : |(t : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [t.2.1], t.2.2⟩
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  have hG2 : ∀ (n : ℕ) (i : Fin n), MemLp (fun y : ℝ => |c n * y|) 2 Q :=
    fun n i => (hQ2.const_mul (c n)).abs
  have hZ2 : ∀ (n : ℕ) (i : Fin n) (t : Icc (0 : ℝ) 1), MemLp (fun y : ℝ => c n * y * t) 2 Q :=
    fun n i => memLp_two_of_abs_le_envelope (hZm n i) (hG2 n i) (hG n i)
  have hM : ∀ (n : ℕ) (i : Fin n) (y : ℝ) (s t : Icc (0 : ℝ) 1),
      |c n * y * s - c n * y * t| ≤ |c n * y| * dist s t :=
    fun n i y s t => abs_mul_sub_mul_le_unit _ _ s t
  have hMC : ∀ᶠ n in atTop, ∑ i : Fin n, ∫⁻ y, ENNReal.ofReal (|c n * y| ^ 2) ∂Q ≤ C := by
    refine Eventually.of_forall fun n => ?_
    have hsq : ∀ y : ℝ, ENNReal.ofReal (|c n * y| ^ 2) =
        ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal (y ^ 2) := fun y => by
      rw [sq_abs, mul_pow, hcdef, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n))]
    simp_rw [hsq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    calc (n : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) * C ≤ 1 * C := by
          gcongr
          exact natCast_mul_ofReal_inv_le_one n
      _ = C := one_mul _
  have hC' : C ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hQl
  have hMC' : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => Q)
      (fun x => ENNReal.ofReal (√(∑ i, |c n * x i| ^ 2))) ≤ C ^ (1 / 2 : ℝ) := by
    filter_upwards [hMC] with n hn
    exact (outerLIntegral_sqrt_sum_sq_le (fun _ : Fin n => Q) (hMm n)).trans
      (ENNReal.rpow_le_rpow hn (by norm_num))
  refine Exists.imp (fun ν h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩)
    (exists_weakConv_of_randomEntropy_of_measurable
    (T := Icc (0 : ℝ) 1) (m := fun n => n) (𝒳 := fun _ => ℝ) (P := fun _ _ => Q)
    (Z := fun n _ y t => c n * y * t)
    (X := fun n x => unitLinearPath (c n * ∑ i, (x i - a)))
    (totallyBounded_of_coveringIntegral_ne_top one_pos (coveringIntegral_Icc_ne_top 1))
    hZm ?_
    (fun n δ _ e => measurable_indepSignedSup_closePairIncr_of_mul (hum n)
      (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) δ e)
    (fun n δ _ e => measurable_coefClosePairSqSup_of_mul (hum n)
      (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) δ _)
    (fun n _ y => |c n * y|) hMm hG2 hG ?_
    (fun δ _ _ hδ0 => tendsto_iSup_sum_integral_sq_of_lipschitz hZ2 _ hM hQl hMC hδ0)
    (fun δ _ _ hδ0 η hη => tendsto_measure_coveringIntegral_range_of_lipschitz _ hM hC' hMC'
      one_pos (coveringIntegral_Icc_ne_top 1) hδ0 hη)
    (K := fun s t => (s : ℝ) * t * σ2) ?_)
  · intro n x t
    simp only [unitLinearPath_apply, hZint]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro ε hε
    refine (tendsto_natCast_mul_integral_indicator_inv_sqrt_mul hQ2 hε).congr fun n => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hcdef]
    by_cases h : ε < |(√(n : ℝ))⁻¹ * y|
    · rw [indicator_of_mem (show (√(n : ℝ))⁻¹ * y ∈ {y : ℝ | ε < |y|} from h),
        indicator_of_mem (show |(√(n : ℝ))⁻¹ * y| ∈ {x : ℝ | ε < x} from h), sq_abs]
    · rw [indicator_of_notMem (show (√(n : ℝ))⁻¹ * y ∉ {y : ℝ | ε < |y|} from h),
        indicator_of_notMem (show |(√(n : ℝ))⁻¹ * y| ∉ {x : ℝ | ε < x} from h)]
  · intro s t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hZint]
    have hpt : ∀ y : ℝ, (c n * y * s - c n * a * s) * (c n * y * t - c n * a * t) =
        (n : ℝ)⁻¹ * ((s : ℝ) * t) * (y - a) ^ 2 := fun y => by
      have : c n ^ 2 = (n : ℝ)⁻¹ := by rw [hcdef, inv_pow, Real.sq_sqrt hn'.le]
      rw [← this]; ring
    simp_rw [hpt, integral_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    rfl

end UnitInterval

end EmpiricalProcess
