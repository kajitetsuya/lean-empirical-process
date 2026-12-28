/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.FiniteDimensional

/-!
# Ottaviani's inequality under strong mixing

* `measure_exists_lt_abs_sum_range_le`: the maximum over `k ≤ n` of the suprema of partial sums is bounded by the
  supremum of the last sum, by the variation of the partial sums in blocks of length `q`, and by the mixing coefficient
  at the distance `q`. The variables need not be stationary.
* `measure_exists_window_le`: the variation in the blocks, for variables with an envelope.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology StrongMixing LongRunVariance
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 ℱ : ℕ → MeasurableSpace Ω} {a : ℕ → ℝ}
  {T : Type*} {Y : ℕ → T → Ω → ℝ}

theorem measurableSet_exists_lt_abs_sum [Countable T] {m : MeasurableSpace Ω} {J : Finset ℕ}
    (hY : ∀ i ∈ J, ∀ t, Measurable[m] (Y i t)) (y : ℝ) : MeasurableSet[m] {ω | ∃ t, y < |∑ i ∈ J, Y i t ω|} := by
  rw [show {ω | ∃ t, y < |∑ i ∈ J, Y i t ω|} = ⋃ t, {ω | y < |∑ i ∈ J, Y i t ω|} by ext; simp]
  exact .iUnion fun t => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (Finset.measurable_fun_sum J fun i hi => hY i hi t))

/-- **Ottaviani's inequality under strong mixing.** If the suprema of the sums over `[l, n)` exceed `y` with probability
at most `1 / 2`, the maximum over `k ≤ n` of the suprema of the partial sums exceeds `4 y` with a probability that is
controlled by the last sum, the sums over intervals of length at most `q`, and the mixing coefficient `a q`. -/
theorem measure_exists_lt_abs_sum_range_le [IsProbabilityMeasure μ] [Countable T] (h𝒢 : Monotone 𝒢)
    (h𝒢m : ∀ t, 𝒢 t ≤ mΩ) (hℱ : Antitone ℱ) (hYp : ∀ i t, Measurable[𝒢 i] (Y i t))
    (hYf : ∀ i t, Measurable[ℱ i] (Y i t)) (hmix : ∀ t k, AlphaMixingLE μ (𝒢 t) (ℱ (t + k)) (a k))
    {n q : ℕ} (hq : 0 < q) {y : ℝ} (hy : 0 ≤ y)
    (hhalf : ∀ l ≤ n, μ {ω | ∃ t, y < |∑ i ∈ Finset.Ico l n, Y i t ω|} ≤ 1 / 2) :
    μ {ω | ∃ k ≤ n, ∃ t, 4 * y < |∑ i ∈ Finset.range k, Y i t ω|} ≤
      2 * μ {ω | ∃ t, y < |∑ i ∈ Finset.range n, Y i t ω|} +
      3 * μ {ω | ∃ j k, j ≤ k ∧ k ≤ j + q ∧ k ≤ n ∧ ∃ t, y < |∑ i ∈ Finset.Ico j k, Y i t ω|} +
      2 * ((n / q + 1 : ℕ) * ENNReal.ofReal (a q)) := by
  classical
  set W := {ω | ∃ t, y < |∑ i ∈ Finset.range n, Y i t ω|} with hW
  set B := {ω | ∃ j k, j ≤ k ∧ k ≤ j + q ∧ k ≤ n ∧ ∃ t, y < |∑ i ∈ Finset.Ico j k, Y i t ω|} with hB
  have hYm : ∀ i t, Measurable (Y i t) := fun i t => (hYp i t).mono (h𝒢m i) le_rfl
  have hWm : MeasurableSet W := measurableSet_exists_lt_abs_sum (fun i _ t => hYm i t) _
  have hBm : MeasurableSet B := by
    have : B = ⋃ j, ⋃ k, {ω | (j ≤ k ∧ k ≤ j + q ∧ k ≤ n) ∧ ∃ t, y < |∑ i ∈ Finset.Ico j k, Y i t ω|} := by
      ext ω; simp only [hB, mem_iUnion, mem_ofPred_eq, and_assoc]
    rw [this]
    exact .iUnion fun j => .iUnion fun k => .inter (.const _) (measurableSet_exists_lt_abs_sum (fun i _ t => hYm i t) _)
  let A : ℕ → Set Ω := fun j => {ω | ∃ t, 3 * y < |∑ i ∈ Finset.range (j * q), Y i t ω|}
  let V : ℕ → Set Ω := fun j => {ω | ∃ t, y < |∑ i ∈ Finset.Ico (j * q + q) n, Y i t ω|}
  let D : ℕ → Set Ω := fun j => A j \ ⋃ i ∈ Finset.range j, A i
  have hAm : ∀ j, MeasurableSet[𝒢 (j * q)] (A j) := fun j => measurableSet_exists_lt_abs_sum
    (fun i hi t => (hYp i t).mono (h𝒢 (Finset.mem_range.1 hi).le) le_rfl) _
  have hDm : ∀ j, MeasurableSet[𝒢 (j * q)] (D j) := fun j =>
    (hAm j).diff (Finset.measurableSet_biUnion _ fun i hi =>
      h𝒢 (Nat.mul_le_mul_right q (Finset.mem_range.1 hi).le) _ (hAm i))
  have hDd' : ∀ i j, i < j → Disjoint (D i) (D j) := fun i j hij => disjoint_left.2 fun ω h1 h2 =>
    h2.2 (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hij, h1.1⟩)
  have hDdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j) := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hDd' i j h
    · exact (hDd' j i h).symm
  have hVm : ∀ j, MeasurableSet[ℱ (j * q + q)] (V j) := fun j => measurableSet_exists_lt_abs_sum
    (fun i hi t => (hYf i t).mono (hℱ (Finset.mem_Ico.1 hi).1) le_rfl) _
  have hVh : ∀ j, μ (V j) ≤ 1 / 2 := fun j => by
    rcases le_total (j * q + q) n with h | h
    · exact hhalf _ h
    · have : V j = ∅ := by
        ext ω; simp only [V, Finset.Ico_eq_empty_of_le h, mem_ofPred_eq, Finset.sum_empty, abs_zero, mem_empty_iff_false,
          iff_false, not_exists, not_lt]
        exact fun _ => hy
      rw [this]; simp
  set J := Finset.range (n / q + 1) with hJ
  set U := ⋃ j ∈ J, A j with hU
  have hUD : U = ⋃ j ∈ J, D j := by
    refine Subset.antisymm (fun ω hω => ?_) (iUnion₂_mono fun j _ => sdiff_subset)
    obtain ⟨j, hj, hjA⟩ := mem_iUnion₂.1 hω
    have hex : ∃ j, ω ∈ A j := ⟨j, hjA⟩
    refine mem_iUnion₂.2 ⟨Nat.find hex, ?_, Nat.find_spec hex, fun hcon => ?_⟩
    · exact Finset.mem_range.2 ((Nat.find_min' hex hjA).trans_lt (Finset.mem_range.1 hj))
    · obtain ⟨i, hi, hiA⟩ := mem_iUnion₂.1 hcon
      exact Nat.find_min hex (Finset.mem_range.1 hi) hiA
  have hDd : μ U = ∑ j ∈ J, μ (D j) := by
    rw [hUD]
    exact measure_biUnion_finset (fun i _ j _ hij => hDdisj i j hij) fun j _ => h𝒢m _ _ (hDm j)
  have hmem : ∀ j ∈ J, D j ⊆ (D j ∩ (W ∪ B)) ∪ (D j ∩ V j) := fun j hj ω hω => by
    have hjn : j * q ≤ n := by
      have := Finset.mem_range.1 hj
      exact (Nat.mul_le_mul_right q (Nat.lt_succ_iff.1 this)).trans (Nat.div_mul_le_self n q)
    obtain ⟨t, ht⟩ := hω.1
    by_contra hcon
    simp only [mem_union, mem_inter_iff, hω, true_and, not_or] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have h1' : |∑ i ∈ Finset.range n, Y i t ω| ≤ y := not_lt.1 fun h => h1 ⟨t, h⟩
    have h3' : |∑ i ∈ Finset.Ico (j * q + q) n, Y i t ω| ≤ y := not_lt.1 fun h => h3 ⟨t, h⟩
    have h2' : |∑ i ∈ Finset.Ico (j * q) (min (j * q + q) n), Y i t ω| ≤ y := not_lt.1 fun h =>
      h2 ⟨j * q, _, le_min (Nat.le_add_right _ _) hjn, min_le_left _ _, min_le_right _ _, t, h⟩
    have e1 := Finset.sum_range_add_sum_Ico (fun i => Y i t ω) hjn
    have e2 : ∑ i ∈ Finset.Ico (j * q) (min (j * q + q) n), Y i t ω + ∑ i ∈ Finset.Ico (j * q + q) n, Y i t ω =
        ∑ i ∈ Finset.Ico (j * q) n, Y i t ω := by
      rcases le_total (j * q + q) n with h | h
      · rw [min_eq_left h]; exact Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _) h
      · rw [min_eq_right h, Finset.Ico_eq_empty_of_le h, Finset.sum_empty, add_zero]
    rw [abs_le] at h1' h2' h3'
    rcases lt_abs.1 ht with h | h <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2, h3'.1, h3'.2]
  have hUle : μ U ≤ μ W + μ B + (n / q + 1 : ℕ) * ENNReal.ofReal (a q) + μ U / 2 := by
    have h1 : ∀ j ∈ J, μ (D j) ≤ μ (D j ∩ (W ∪ B)) + (μ (D j) / 2 + ENNReal.ofReal (a q)) := fun j hj => by
      refine (measure_mono (hmem j hj)).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
      have h2 := hmix (j * q) q (D j) (V j) (hDm j) (hVm j)
      have h3 : μ.real (D j ∩ V j) ≤ μ.real (D j) * μ.real (V j) + a q := by linarith [(abs_le.1 h2).2]
      have h4 : μ.real (V j) ≤ 1 / 2 := by
        have := ENNReal.toReal_mono (by simp) (hVh j)
        simpa [Measure.real] using this
      have ha : 0 ≤ a q := (hmix 0 q).nonneg
      rw [← ofReal_measureReal (measure_ne_top μ _)]
      refine (ENNReal.ofReal_le_ofReal (h3.trans (add_le_add_left (mul_le_mul_of_nonneg_left h4 measureReal_nonneg) _))).trans ?_
      rw [ENNReal.ofReal_add (by positivity) ha, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (measure_ne_top μ _),
        ENNReal.div_eq_inv_mul, mul_comm]
      simp
    calc μ U = ∑ j ∈ J, μ (D j) := hDd
      _ ≤ ∑ j ∈ J, (μ (D j ∩ (W ∪ B)) + (μ (D j) / 2 + ENNReal.ofReal (a q))) := Finset.sum_le_sum h1
      _ = ∑ j ∈ J, μ (D j ∩ (W ∪ B)) + (μ U / 2 + (n / q + 1 : ℕ) * ENNReal.ofReal (a q)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hDd, ENNReal.div_eq_inv_mul, Finset.mul_sum,
            Finset.sum_const, hJ, Finset.card_range, nsmul_eq_mul]
          simp only [ENNReal.div_eq_inv_mul]
      _ ≤ μ (W ∪ B) + (μ U / 2 + (n / q + 1 : ℕ) * ENNReal.ofReal (a q)) := by
          refine add_le_add ?_ le_rfl
          rw [← measure_biUnion_finset₀ (fun i _ j _ hij => ((hDdisj i j hij).mono inter_subset_left
            inter_subset_left).aedisjoint) fun j _ => ?_]
          · exact measure_mono (iUnion₂_subset fun j _ => inter_subset_right)
          · exact ((h𝒢m _ _ (hDm j)).inter (hWm.union hBm)).nullMeasurableSet
      _ ≤ _ := by
          refine (add_le_add (measure_union_le W B) le_rfl).trans (le_of_eq ?_)
          ring
  have hU2 : μ U ≤ 2 * (μ W + μ B + (n / q + 1 : ℕ) * ENNReal.ofReal (a q)) := by
    set c := μ W + μ B + (n / q + 1 : ℕ) * ENNReal.ofReal (a q)
    have h1 : μ U / 2 ≤ c := by
      have h2 : μ U / 2 + μ U / 2 ≤ c + μ U / 2 := by rwa [ENNReal.add_halves]
      exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero)).1 h2
    calc μ U = 2 * (μ U / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
      _ ≤ _ := mul_le_mul_right h1 _
  have hfin : {ω | ∃ k ≤ n, ∃ t, 4 * y < |∑ i ∈ Finset.range k, Y i t ω|} ⊆ U ∪ B := by
    rintro ω ⟨k, hk, t, ht⟩
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have hjk : k / q * q ≤ k := Nat.div_mul_le_self k q
    have h1 : |∑ i ∈ Finset.range (k / q * q), Y i t ω| ≤ 3 * y := not_lt.1 fun h =>
      hcon.1 (mem_iUnion₂.2 ⟨k / q, Finset.mem_range.2 (Nat.lt_succ_iff.2 (Nat.div_le_div_right hk)), t, h⟩)
    have h2 : |∑ i ∈ Finset.Ico (k / q * q) k, Y i t ω| ≤ y := not_lt.1 fun h =>
      hcon.2 ⟨_, k, hjk, (Nat.lt_div_mul_add hq).le, hk, t, h⟩
    rw [← Finset.sum_range_add_sum_Ico (fun i => Y i t ω) hjk] at ht
    linarith [abs_add_le (∑ i ∈ Finset.range (k / q * q), Y i t ω) (∑ i ∈ Finset.Ico (k / q * q) k, Y i t ω)]
  refine (measure_mono hfin).trans ((measure_union_le _ _).trans ((add_le_add hU2 le_rfl).trans (le_of_eq ?_)))
  ring

/-- The sums over intervals of length at most `q`, for variables with an envelope `G`, exceed `2 q M` with a probability
that is controlled by the means of the envelope above the level `M`. -/
theorem measure_exists_window_le {G : ℕ → Ω → ℝ} (hG : ∀ i, Measurable (G i)) (hYG : ∀ i t ω, |Y i t ω| ≤ G i ω)
    {n q : ℕ} {M y : ℝ} (hM : 0 ≤ M) (hy : 0 < y) (hqM : q * M ≤ y / 2) :
    μ {ω | ∃ j k, j ≤ k ∧ k ≤ j + q ∧ k ≤ n ∧ ∃ t, y < |∑ i ∈ Finset.Ico j k, Y i t ω|} ≤
      ENNReal.ofReal (2 / y) * ∑ i ∈ Finset.range n, ∫⁻ ω in {ω | M < G i ω}, ENNReal.ofReal (G i ω) ∂μ := by
  classical
  have hm : ∀ i, MeasurableSet {ω | M < G i ω} := fun i => measurableSet_lt measurable_const (hG i)
  let g : ℕ → Ω → ℝ≥0∞ := fun i => {ω | M < G i ω}.indicator fun ω => ENNReal.ofReal (G i ω)
  have hgm : ∀ i, Measurable (g i) := fun i => (hG i).ennreal_ofReal.indicator (hm i)
  have hsub : {ω | ∃ j k, j ≤ k ∧ k ≤ j + q ∧ k ≤ n ∧ ∃ t, y < |∑ i ∈ Finset.Ico j k, Y i t ω|} ⊆
      {ω | ENNReal.ofReal (y / 2) ≤ ∑ i ∈ Finset.range n, g i ω} := by
    rintro ω ⟨j, k, hjk, hkq, hkn, t, ht⟩
    have h1 : ∀ i, ENNReal.ofReal (G i ω) ≤ ENNReal.ofReal M + g i ω := fun i => by
      by_cases h : M < G i ω
      · simp only [g]; rw [indicator_of_mem (show ω ∈ {ω | M < G i ω} from h)]; exact le_add_self
      · exact (ENNReal.ofReal_le_ofReal (not_lt.1 h)).trans le_self_add
    have h2 : ENNReal.ofReal y ≤ ENNReal.ofReal (y / 2) + ∑ i ∈ Finset.range n, g i ω := by
      calc ENNReal.ofReal y ≤ ENNReal.ofReal (∑ i ∈ Finset.Ico j k, G i ω) := ENNReal.ofReal_le_ofReal
            (ht.le.trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hYG i t ω)))
        _ = ∑ i ∈ Finset.Ico j k, ENNReal.ofReal (G i ω) :=
            ENNReal.ofReal_sum_of_nonneg fun i _ => (abs_nonneg _).trans (hYG i t ω)
        _ ≤ ∑ i ∈ Finset.Ico j k, (ENNReal.ofReal M + g i ω) := Finset.sum_le_sum fun i _ => h1 i
        _ = (k - j : ℕ) * ENNReal.ofReal M + ∑ i ∈ Finset.Ico j k, g i ω := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ _ := by
            refine add_le_add ?_ (Finset.sum_le_sum_of_subset fun i hi => ?_)
            · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              refine ENNReal.ofReal_le_ofReal (le_trans ?_ hqM)
              have : ((k - j : ℕ) : ℝ) ≤ q := by exact_mod_cast (by omega : k - j ≤ q)
              gcongr
            · exact Finset.mem_range.2 ((Finset.mem_Ico.1 hi).2.trans_le hkn)
    have h3 : ENNReal.ofReal y = ENNReal.ofReal (y / 2) + ENNReal.ofReal (y / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [h3] at h2
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h2
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div (Finset.measurable_fun_sum _ fun i _ => hgm i).aemeasurable
    (by simpa using hy) ENNReal.ofReal_ne_top).trans (le_of_eq ?_))
  rw [lintegral_finsetSum _ fun i _ => hgm i, ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => lintegral_indicator (hm i) _

end DependentEmpiricalProcess
