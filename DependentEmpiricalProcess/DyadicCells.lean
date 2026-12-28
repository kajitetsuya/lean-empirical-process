/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

/-!
# Dyadic partitions of the line by the distribution function

For a probability measure on the line, possibly with atoms, each half-line `(-∞, x]` is approximated from below by the
sets `below Q L x`, on which the left limit of the distribution function is less than the largest multiple of `2 ^ (-L)`
that does not exceed the distribution function at `x`. The successive differences of these sets are taken from families
of disjoint cells. The cells and the error of the approximation lie in strips of small probability, whatever the atoms.
So a chaining argument along these sets needs neither continuity of the distribution function nor a transformation to
the uniform distribution.
-/

open MeasureTheory Set
open scoped ENNReal

namespace DependentEmpiricalProcess

variable (Q : Measure ℝ)

/-- The strip `m / 2 ^ M ≤ Q (-∞, z)` and `Q (-∞, z] < (m + 1) / 2 ^ M`. -/
def strip (M m : ℕ) : Set ℝ := {z | (m : ℝ) / 2 ^ M ≤ Q.real (Iio z) ∧ Q.real (Iic z) < ((m : ℝ) + 1) / 2 ^ M}

/-- The cells of level `L`. -/
def cell : ℕ → ℕ → Set ℝ
  | 0, k => {z | (k : ℝ) - 1 ≤ Q.real (Iio z) ∧ Q.real (Iio z) < k ∧ Q.real (Iic z) < (k : ℝ) + 1}
  | L + 1, k => {z | ((k / 2 : ℕ) : ℝ) / 2 ^ L ≤ Q.real (Iio z) ∧ Q.real (Iio z) < (k : ℝ) / 2 ^ (L + 1) ∧
      Q.real (Iic z) < ((k : ℝ) + 1) / 2 ^ (L + 1)}

/-- The largest `k` with `k / 2 ^ L ≤ Q (-∞, x]`. -/
noncomputable def dyadicIndex (L : ℕ) (x : ℝ) : ℕ := ⌊2 ^ L * Q.real (Iic x)⌋₊

/-- The approximation from below of the half-line `(-∞, x]` at level `L`, as a function of the index. -/
def below (L k : ℕ) : Set ℝ := {z | Q.real (Iio z) < (k : ℝ) / 2 ^ L}

variable {Q}

section

variable [IsFiniteMeasure Q]

theorem measurable_real_Iio : Measurable fun z => Q.real (Iio z) :=
  Monotone.measurable fun _ _ h => measureReal_mono (Iio_subset_Iio h)

theorem measurable_real_Iic : Measurable fun z => Q.real (Iic z) :=
  Monotone.measurable fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h)

theorem measurableSet_strip (M m : ℕ) : MeasurableSet (strip Q M m) :=
  (measurableSet_le measurable_const measurable_real_Iio).inter (measurableSet_lt measurable_real_Iic measurable_const)

theorem measurableSet_cell (L k : ℕ) : MeasurableSet (cell Q L k) := by
  cases L <;> exact (measurableSet_le measurable_const measurable_real_Iio).inter
    ((measurableSet_lt measurable_real_Iio measurable_const).inter (measurableSet_lt measurable_real_Iic measurable_const))

theorem measurableSet_below (L k : ℕ) : MeasurableSet (below Q L k) :=
  measurableSet_lt measurable_real_Iio measurable_const

theorem real_Iio_le_real_Iic (z : ℝ) : Q.real (Iio z) ≤ Q.real (Iic z) := measureReal_mono Iio_subset_Iic_self

/-- The probability of a strip, whatever the atoms. -/
theorem measureReal_strip_le (M m : ℕ) : Q.real (strip Q M m) ≤ (2 ^ M)⁻¹ := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [(measurableSet_strip M m).measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hKs => iSup_le fun hK => ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨u, hu, hu'⟩ := hK.exists_isLeast hne
  obtain ⟨v, hv, hv'⟩ := hK.exists_isGreatest hne
  have h1 : K ⊆ Iic v \ Iio u := fun z hz => ⟨hv' hz, not_lt.2 (hu' hz)⟩
  have huv : Iio u ⊆ Iic v := fun z hz => (le_of_lt hz).trans (hv' hu)
  refine (measure_mono h1).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [measureReal_sdiff huv measurableSet_Iio]
  have h2 := (hKs hu).1
  have h3 := (hKs hv).2
  have h4 : ((m : ℝ) + 1) / 2 ^ M = m / 2 ^ M + (2 ^ M)⁻¹ := by rw [add_div, one_div]
  linarith

theorem disjoint_strip (M : ℕ) : Pairwise (Function.onFun Disjoint (strip Q M)) := by
  have key : ∀ i j, i < j → Disjoint (strip Q M i) (strip Q M j) := fun i j hij => disjoint_left.2 fun z h1 h2 => by
    have h3 := (h2.1.trans (real_Iio_le_real_Iic z)).trans_lt h1.2
    rw [div_lt_div_iff_of_pos_right (by positivity)] at h3
    have : j < i + 1 := by exact_mod_cast h3
    omega
  exact fun i j hij => (lt_or_gt_of_ne hij).elim (key i j) fun h => (key j i h).symm

omit [IsFiniteMeasure Q] in
theorem disjoint_cell (L : ℕ) : Pairwise (Function.onFun Disjoint (cell Q L)) := by
  have key : ∀ i j, i < j → Disjoint (cell Q L i) (cell Q L j) := fun i j hij => disjoint_left.2 fun z h1 h2 => by
    cases L with
    | zero =>
      have h3 := h2.1.trans_lt h1.2.1
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      linarith
    | succ L =>
      have h3 := h2.1.trans_lt h1.2.1
      rw [pow_succ', ← div_div, div_lt_div_iff_of_pos_right (by positivity), lt_div_iff₀ two_pos] at h3
      have : j / 2 * 2 < i := by exact_mod_cast h3
      omega
  exact fun i j hij => (lt_or_gt_of_ne hij).elim (key i j) fun h => (key j i h).symm

omit [IsFiniteMeasure Q] in
theorem strip_subset_strip {M N : ℕ} (h : M ≤ N) (k : ℕ) : strip Q N k ⊆ strip Q M (k / 2 ^ (N - M)) := fun z hz => by
  have e : (2 : ℝ) ^ N = 2 ^ M * 2 ^ (N - M) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have h0 : (0 : ℝ) < 2 ^ (N - M) := by positivity
  constructor
  · refine le_trans ?_ hz.1
    rw [e, mul_comm, ← div_div, div_le_div_iff_of_pos_right (by positivity), le_div_iff₀ h0]
    exact_mod_cast Nat.div_mul_le_self k _
  · refine hz.2.trans_le ?_
    rw [e, mul_comm, ← div_div, div_le_div_iff_of_pos_right (by positivity), div_le_iff₀ h0]
    have h1 := Nat.lt_div_mul_add (a := k) (Nat.two_pow_pos (N - M))
    rw [← Nat.succ_mul] at h1
    exact_mod_cast h1

omit [IsFiniteMeasure Q] in
theorem cell_subset_strip {M L : ℕ} (h : M < L) (k : ℕ) : cell Q L k ⊆ strip Q M (k / 2 ^ (L - M)) := fun z hz => by
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hM : M ≤ L := Nat.lt_succ_iff.1 h
  have e : (2 : ℝ) ^ L = 2 ^ M * 2 ^ (L - M) := by rw [← pow_add, Nat.add_sub_cancel' hM]
  have e' : (2 : ℝ) ^ (L + 1) = 2 ^ M * 2 ^ (L + 1 - M) := by rw [← pow_add, Nat.add_sub_cancel' h.le]
  constructor
  · refine le_trans ?_ hz.1
    rw [e, mul_comm, ← div_div, div_le_div_iff_of_pos_right (by positivity), le_div_iff₀ (by positivity)]
    have : k / 2 ^ (L + 1 - M) = k / 2 / 2 ^ (L - M) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ', Nat.sub_add_comm hM]
    rw [this]
    exact_mod_cast Nat.div_mul_le_self (k / 2) _
  · refine hz.2.2.trans_le ?_
    rw [e', mul_comm, ← div_div, div_le_div_iff_of_pos_right (by positivity), div_le_iff₀ (by positivity)]
    have h1 := Nat.lt_div_mul_add (a := k) (Nat.two_pow_pos (L + 1 - M))
    rw [← Nat.succ_mul] at h1
    exact_mod_cast h1

end

variable [IsProbabilityMeasure Q]

theorem dyadicIndex_le (L : ℕ) (x : ℝ) : dyadicIndex Q L x ≤ 2 ^ L := by
  refine Nat.floor_le_of_le ?_
  push_cast
  exact mul_le_of_le_one_right (by positivity) measureReal_le_one

omit [IsProbabilityMeasure Q] in
theorem dyadicIndex_div_le (L : ℕ) (x : ℝ) : (dyadicIndex Q L x : ℝ) / 2 ^ L ≤ Q.real (Iic x) := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact Nat.floor_le (by positivity)

omit [IsProbabilityMeasure Q] in
theorem lt_dyadicIndex_add_one_div (L : ℕ) (x : ℝ) : Q.real (Iic x) < ((dyadicIndex Q L x : ℝ) + 1) / 2 ^ L := by
  rw [lt_div_iff₀ (by positivity), mul_comm]
  exact Nat.lt_floor_add_one _

omit [IsProbabilityMeasure Q] in
theorem dyadicIndex_succ_div_two (L : ℕ) (x : ℝ) : dyadicIndex Q (L + 1) x / 2 = dyadicIndex Q L x := by
  rw [dyadicIndex, dyadicIndex, ← Nat.floor_div_ofNat]
  congr 1
  rw [pow_succ]; ring

theorem le_of_mem_below {L : ℕ} {x z : ℝ} (h : z ∈ below Q L (dyadicIndex Q L x)) : z ≤ x := by
  by_contra hzx
  have h1 : Iic x ⊆ Iio z := fun y hy => lt_of_le_of_lt hy (not_le.1 hzx)
  exact absurd ((h : _ < _).trans_le (dyadicIndex_div_le L x)) (not_lt.2 (measureReal_mono h1))

theorem mem_strip_of_notMem_below {L : ℕ} {x z : ℝ} (hzx : z ≤ x) (h : z ∉ below Q L (dyadicIndex Q L x)) :
    z ∈ strip Q L (dyadicIndex Q L x) :=
  ⟨not_lt.1 h, (measureReal_mono (Iic_subset_Iic.2 hzx)).trans_lt (lt_dyadicIndex_add_one_div L x)⟩

/-- The half-line approximations are sums of cells. -/
theorem sum_indicator_cell (N : ℕ) (x z : ℝ) :
    ∑ L ∈ Finset.range (N + 1), (cell Q L (dyadicIndex Q L x)).indicator (1 : ℝ → ℝ) z =
      (below Q N (dyadicIndex Q N x)).indicator 1 z := by
  have hG : ∀ {L : ℕ}, z ∈ below Q L (dyadicIndex Q L x) → Q.real (Iic z) < ((dyadicIndex Q L x : ℝ) + 1) / 2 ^ L :=
    fun h => (measureReal_mono (Iic_subset_Iic.2 (le_of_mem_below h))).trans_lt (lt_dyadicIndex_add_one_div _ x)
  induction N with
  | zero =>
    rw [Finset.sum_range_one]
    congr 1
    ext y
    have hG' : y ∈ below Q 0 (dyadicIndex Q 0 x) → Q.real (Iic y) < (dyadicIndex Q 0 x : ℝ) + 1 := fun h => by
      simpa using (measureReal_mono (Iic_subset_Iic.2 (le_of_mem_below h))).trans_lt (lt_dyadicIndex_add_one_div 0 x)
    have h1 : (dyadicIndex Q 0 x : ℝ) ≤ 1 := by exact_mod_cast dyadicIndex_le (Q := Q) 0 x
    constructor
    · rintro ⟨-, h2, -⟩
      simpa [below] using h2
    · intro h
      refine ⟨by linarith [measureReal_nonneg (μ := Q) (s := Iio y)], ?_, hG' h⟩
      simpa [below] using h
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    set k := dyadicIndex Q (N + 1) x with hk
    have hkN : dyadicIndex Q N x = k / 2 := (dyadicIndex_succ_div_two N x).symm
    have h1 : ((k / 2 : ℕ) : ℝ) / 2 ^ N ≤ (k : ℝ) / 2 ^ (N + 1) := by
      rw [pow_succ', ← div_div, div_le_div_iff_of_pos_right (by positivity), le_div_iff₀ two_pos]
      exact_mod_cast Nat.div_mul_le_self k 2
    rw [hkN]
    by_cases h2 : z ∈ below Q N (k / 2)
    · have h3 : z ∈ below Q (N + 1) k := lt_of_lt_of_le (h2 : _ < _) h1
      have h4 : z ∉ cell Q (N + 1) k := fun h => not_lt.2 h.1 h2
      simp [h2, h3, h4]
    · by_cases h3 : z ∈ below Q (N + 1) k
      · have h4 : z ∈ cell Q (N + 1) k := ⟨not_lt.1 h2, h3, hG h3⟩
        simp [h2, h3, h4]
      · have h4 : z ∉ cell Q (N + 1) k := fun h => h3 h.2.1
        simp [h2, h3, h4]

end DependentEmpiricalProcess
