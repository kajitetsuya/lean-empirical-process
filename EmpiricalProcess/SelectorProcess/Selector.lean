/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SelectorProcess.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.Monotone

/-!
# Park and Pham (2024): Theorems 1.2, 1.4 and 1.5 proved

J. Park and H. T. Pham, *On a conjecture of Talagrand on selector processes and a consequence on
positive empirical processes*, Ann. of Math. (2) 199 (2024), 1293–1321. The statements
`SelectorConjectureBound` (Theorem 1.2), `SelectorMeanBound` (Theorem 1.4) and
`SelectorRandomSubsetBound` (Theorem 1.5), with their conventions (finite `Λ`, the hypothesis
`E sup > 0` in Theorem 1.2, the size cap in Theorem 1.5), are those of the companion file on this
paper.

## Main results

* `selectorMeanBound_1024`: **Theorem 1.4** (pp. 1297–1298) with `L' = 1024`.
* `selectorConjectureBound_2048`, `exists_selectorConjectureBound`: **Theorem 1.2** (p. 1294),
  Talagrand's selector-process conjecture, with `L = 2048`.
* `selectorRandomSubsetBound_64`: **Theorem 1.5** (p. 1298) with `K = 64`; the proof gives an
  average of at least `1/4`, not only `10^{-11}`.
* `sum_prod_witnessEvent_le`: the witness-event bound (displays (40)–(44), p. 1310, in the form
  of Bednorz–Martynek–Meller, Theorem 5.10) that turns a
  multiset cover into the events `{Z_g ≥ t}` of Theorem 1.3.

## Method

The paper proves Theorem 1.5 through minimum fragments (Definitions 2.3–2.5, Lemma 2.9). This
file instead follows the shorter argument of W. Bednorz, R. Martynek and R. Meller, *The suprema
of selector processes with the application to positive infinitely divisible processes*,
arXiv:2212.14636v3 (2026), Section 3:

* thresholds `ε(I, Y)` and the parts `{i ∈ I : μ_I(i) > ε(I, Y)}` (Lemma 3.6, Definition 3.7:
  `weightThreshold`, `topPart`, `card_topPart_inter_lt`);
* minimal sets and witnesses (Definition 3.8: `IsMinimalSet`, `heavyPart`), and the comparison
  of witnesses for different bad sets (Lemmas 3.10 and 3.12: `weightThreshold_le_weightThreshold`,
  `heavyPart_sdiff_subset`; here equal witness sizes are derived rather than assumed);
* the Key Lemma (Lemma 3.4: `card_badSets_mul_le`), proved by double counting;
* the passage from the Key Lemma to Theorem 1.4 by thinning a Bernoulli(`128 p`) set
  (`sum_muP_mul_eq_thin`). Where the cited paper uses a bound on the median of the binomial
  distribution, Chebyshev's inequality is used (`sum_muP_card_lt_le`).

All probabilities are explicit finite sums, as in the companion file.

## Not formalized

Theorem 1.3 (positive empirical processes, p. 1295) is proved in a companion file
(`positiveEmpiricalCoverBound_2049`), from the multiset version of Theorem 1.2 (Theorem 3.1) and
the reduction of Section 3.2; the witness-event bound `sum_prod_witnessEvent_le` here is the last
step of that reduction. On null cells the paper's construction needs `g` to take the value
`+∞`: its `g̃_G(x) = log(N μ(x) / G(x))` is `-∞` when `μ(x) = 0 < G(x)`. The fix used there:
discard every `G` that meets a null cell, and add the pair `(1_{T₀}, 1/N)`, where `T₀` is the
union of the `ν`-null cells; its event has probability `0` and the inclusion of the
large-supremum event in the union of the cover events stays exact.
The paper's own route to Theorem 1.5 (Observations 2.1–2.2, Proposition 2.7, Lemma 2.9) is not
needed here; it is formalized, with larger constants, in the companion module
`EmpiricalProcess.SelectorProcess.SetFragments`.
-/

open Finset

namespace EmpiricalProcess.SelectorProcess

open scoped NNReal

/-! ### Thresholds -/

section Threshold

variable {α : Type*} [DecidableEq α]

/-- `F(ε) = ∑_{i ∈ I ∩ Y} min(μ_i, ε) - c ∑_{i ∈ I} min(μ_i, ε)`, the function of Lemma 3.6 and
Definition 3.7 of Bednorz–Martynek–Meller (2026), for the weights `μ` of a set `I`. -/
noncomputable def weightThresholdGap (c : ℝ) (μ : α → ℝ) (I Y : Finset α) (ε : ℝ) : ℝ :=
  ∑ i ∈ I ∩ Y, min (μ i) ε - c * ∑ i ∈ I, min (μ i) ε

/-- The threshold `ε(I, Y)` of Definition 3.7 of Bednorz–Martynek–Meller (2026): the largest
`ε ∈ [0, 1]` with `F(ε) ≥ 0`. The maximum exists when `μ ≥ 0` on `I` (`weightThreshold_spec`);
the paper's `ε(I, Y) < 1` for bad `Y` is part of `card_topPart_inter_lt`. -/
noncomputable def weightThreshold (c : ℝ) (μ : α → ℝ) (I Y : Finset α) : ℝ :=
  sSup {ε | ε ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ weightThresholdGap c μ I Y ε}

/-- The elements of `I` whose weight exceeds the threshold, `{i ∈ I : μ_i > ε(I, Y)}`; this is the
set `I_{j(I, Y)}` of Bednorz–Martynek–Meller (2026), display (18). -/
noncomputable def topPart (c : ℝ) (μ : α → ℝ) (I Y : Finset α) : Finset α :=
  I.filter fun i => weightThreshold c μ I Y < μ i

lemma continuous_weightThresholdGap (c : ℝ) (μ : α → ℝ) (I Y : Finset α) :
    Continuous (weightThresholdGap c μ I Y) := by
  unfold weightThresholdGap
  fun_prop

lemma weightThresholdGap_zero {c : ℝ} {μ : α → ℝ} {I : Finset α} (hμ : ∀ i ∈ I, 0 ≤ μ i)
    (Y : Finset α) : weightThresholdGap c μ I Y 0 = 0 := by
  unfold weightThresholdGap
  have h1 : ∀ i ∈ I ∩ Y, min (μ i) 0 = 0 := fun i hi => min_eq_right (hμ i (mem_inter.1 hi).1)
  have h2 : ∀ i ∈ I, min (μ i) 0 = 0 := fun i hi => min_eq_right (hμ i hi)
  rw [sum_congr rfl h1, sum_congr rfl h2]
  simp

lemma weightThreshold_spec {c : ℝ} {μ : α → ℝ} {I : Finset α} (hμ : ∀ i ∈ I, 0 ≤ μ i)
    (Y : Finset α) :
    weightThreshold c μ I Y ∈ Set.Icc (0 : ℝ) 1 ∧
      0 ≤ weightThresholdGap c μ I Y (weightThreshold c μ I Y) := by
  have hc : IsClosed {ε | ε ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ weightThresholdGap c μ I Y ε} :=
    isClosed_Icc.inter (isClosed_le continuous_const (continuous_weightThresholdGap c μ I Y))
  have hne : ({ε | ε ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ weightThresholdGap c μ I Y ε}).Nonempty :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, (weightThresholdGap_zero hμ Y).ge⟩
  have hb : BddAbove {ε | ε ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ weightThresholdGap c μ I Y ε} :=
    ⟨1, fun _ hε => hε.1.2⟩
  exact hc.csSup_mem hne hb

lemma le_weightThreshold {c : ℝ} {μ : α → ℝ} {I Y : Finset α} {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (h : 0 ≤ weightThresholdGap c μ I Y ε) : ε ≤ weightThreshold c μ I Y :=
  le_csSup ⟨1, fun _ hε => hε.1.2⟩ ⟨hε, h⟩

omit [DecidableEq α] in
lemma filter_lt_subset_filter_lt (μ : α → ℝ) (I : Finset α) {e₁ e₂ : ℝ} (h : e₁ ≤ e₂) :
    I.filter (fun i => e₂ < μ i) ⊆ I.filter (fun i => e₁ < μ i) :=
  fun i hi => by
    simp only [mem_filter] at hi ⊢
    exact ⟨hi.1, h.trans_lt hi.2⟩

lemma topPart_subset (c : ℝ) (μ : α → ℝ) (I Y : Finset α) : topPart c μ I Y ⊆ I :=
  filter_subset _ _

/-- The threshold separates: if `∑_{i ∈ I ∩ Y} μ_i < c ∑_{i ∈ I} μ_i` and `0 ≤ μ ≤ 1` on `I`,
then the elements above the threshold meet `Y` in fewer than a `c`-fraction of them. -/
theorem card_topPart_inter_lt {c : ℝ} {μ : α → ℝ} {I Y : Finset α} (hμ : ∀ i ∈ I, 0 ≤ μ i)
    (hμ1 : ∀ i ∈ I, μ i ≤ 1) (hbad : ∑ i ∈ I ∩ Y, μ i < c * ∑ i ∈ I, μ i) :
    ((topPart c μ I Y ∩ Y).card : ℝ) < c * (topPart c μ I Y).card := by
  set e := weightThreshold c μ I Y with he
  set H := topPart c μ I Y with hH
  obtain ⟨⟨he0, he1⟩, hge⟩ := weightThreshold_spec (c := c) hμ Y
  have hgap1 : weightThresholdGap c μ I Y 1 < 0 := by
    unfold weightThresholdGap
    have h1 : ∀ i ∈ I ∩ Y, min (μ i) 1 = μ i := fun i hi => min_eq_left (hμ1 i (mem_inter.1 hi).1)
    have h2 : ∀ i ∈ I, min (μ i) 1 = μ i := fun i hi => min_eq_left (hμ1 i hi)
    rw [sum_congr rfl h1, sum_congr rfl h2]
    linarith
  have hlt1 : e < 1 := by
    rcases he1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h] at hge
      linarith
  by_contra hcon
  push Not at hcon
  set D : Finset ℝ := insert 1 (H.image μ) with hD
  have hDne : D.Nonempty := insert_nonempty _ _
  set ε := D.min' hDne with hε
  have hεle1 : ε ≤ 1 := min'_le _ _ (mem_insert_self _ _)
  have hεleμ : ∀ i ∈ H, ε ≤ μ i := fun i hi =>
    min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hi))
  have heε : e < ε := by
    rw [hε, lt_min'_iff]
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact hlt1
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 hi).2
  have hsplit : ∀ i ∈ I, min (μ i) ε = min (μ i) e + if e < μ i then ε - e else 0 := by
    intro i hi
    split_ifs with h
    · rw [min_eq_right (hεleμ i (mem_filter.2 ⟨hi, h⟩)), min_eq_right h.le]; ring
    · push Not at h
      rw [min_eq_left (h.trans heε.le), min_eq_left h]; ring
  have hgapε : weightThresholdGap c μ I Y ε =
      weightThresholdGap c μ I Y e + (ε - e) * ((H ∩ Y).card - c * H.card) := by
    unfold weightThresholdGap
    rw [sum_congr rfl fun i hi => hsplit i (mem_inter.1 hi).1, sum_congr rfl hsplit,
      sum_add_distrib, sum_add_distrib, sum_ite, sum_ite, sum_const_zero, sum_const_zero,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have : (I ∩ Y).filter (fun i => e < μ i) = H ∩ Y := by rw [hH, topPart, filter_inter]
    have h2 : I.filter (fun i => e < μ i) = H := rfl
    rw [this, h2]
    ring
  have hpos : 0 ≤ weightThresholdGap c μ I Y ε := by
    rw [hgapε]
    have : 0 ≤ (ε - e) * ((H ∩ Y).card - c * H.card) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have := le_weightThreshold ⟨by linarith, hεle1⟩ hpos
  linarith

/-- Comparison of thresholds: if `Y \ X` lies above the threshold of `X` and `|X| ≤ |Y|`, then the
threshold of `Y` is at least that of `X`. -/
theorem weightThreshold_le_weightThreshold {c : ℝ} {μ : α → ℝ} {I X Y : Finset α}
    (hμ : ∀ i ∈ I, 0 ≤ μ i) (hYX : Y \ X ⊆ topPart c μ I X) (hcard : X.card ≤ Y.card) :
    weightThreshold c μ I X ≤ weightThreshold c μ I Y := by
  set e := weightThreshold c μ I X with he
  obtain ⟨⟨he0, he1⟩, hge⟩ := weightThreshold_spec (c := c) hμ X
  refine le_weightThreshold ⟨he0, he1⟩ ?_
  have hφ : ∀ i, min (μ i) e ≤ e := fun i => min_le_right _ _
  have hX : ∑ i ∈ I ∩ X, min (μ i) e ≤ ∑ i ∈ (I ∩ X) ∩ Y, min (μ i) e + e * (X \ Y).card := by
    rw [← sum_inter_add_sum_sdiff (I ∩ X) Y]
    gcongr
    calc ∑ i ∈ (I ∩ X) \ Y, min (μ i) e ≤ ∑ _i ∈ (I ∩ X) \ Y, e := sum_le_sum fun i _ => hφ i
      _ = e * ((I ∩ X) \ Y).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ e * (X \ Y).card := by
          have hsub : (I ∩ X) \ Y ⊆ X \ Y := sdiff_subset_sdiff inter_subset_right le_rfl
          have : (((I ∩ X) \ Y).card : ℝ) ≤ (X \ Y).card := by exact_mod_cast card_le_card hsub
          exact mul_le_mul_of_nonneg_left this he0
  have hY : ∑ i ∈ I ∩ Y, min (μ i) e = ∑ i ∈ (I ∩ X) ∩ Y, min (μ i) e + e * (Y \ X).card := by
    rw [← sum_inter_add_sum_sdiff (I ∩ Y) X]
    have h1 : (I ∩ Y) ∩ X = (I ∩ X) ∩ Y := by
      ext i; simp only [mem_inter]; tauto
    have h2 : (I ∩ Y) \ X = Y \ X := by
      ext i
      simp only [mem_sdiff, mem_inter]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
      · intro h
        exact ⟨⟨topPart_subset c μ I X (hYX (mem_sdiff.2 h)), h.1⟩, h.2⟩
    rw [h1, h2]
    congr 1
    rw [sum_congr rfl fun i hi => min_eq_right (mem_filter.1 (hYX hi)).2.le, sum_const,
      nsmul_eq_mul, mul_comm]
  have hc : (X \ Y).card ≤ (Y \ X).card := by
    have h1 := card_sdiff_add_card_inter X Y
    have h2 := card_sdiff_add_card_inter Y X
    rw [inter_comm] at h2
    omega
  have hc' : e * ((X \ Y).card : ℝ) ≤ e * (Y \ X).card := by
    gcongr
  unfold weightThresholdGap at hge ⊢
  linarith

end Threshold

/-! ### Witnesses -/

section Witness

variable {α : Type*} [DecidableEq α]

/-- The part of `I` above the threshold `ε(I, Y)` of Definition 3.7 of Bednorz–Martynek–Meller
(with `c = 1/2`), for the weights `μ_I`. -/
noncomputable def heavyPart (μ : Finset α → α → ℝ) (I Y : Finset α) : Finset α :=
  topPart (1 / 2) (μ I) I Y

/-- `J'` is a minimal set for `(J, Y)` (Definition 3.8 of Bednorz–Martynek–Meller): among the
`I ∈ F` with `heavyPart μ I Y \ Y ⊆ J`, it minimizes `|heavyPart μ I Y|` first and then
`|heavyPart μ I Y \ Y|`. -/
def IsMinimalSet (F : Finset (Finset α)) (μ : Finset α → α → ℝ) (Y J J' : Finset α) : Prop :=
  J' ∈ F ∧ heavyPart μ J' Y \ Y ⊆ J ∧
    (∀ I ∈ F, heavyPart μ I Y \ Y ⊆ J → (heavyPart μ J' Y).card ≤ (heavyPart μ I Y).card) ∧
    ∀ I ∈ F, heavyPart μ I Y \ Y ⊆ J → (heavyPart μ I Y).card = (heavyPart μ J' Y).card →
      (heavyPart μ J' Y \ Y).card ≤ (heavyPart μ I Y \ Y).card

theorem exists_isMinimalSet {F : Finset (Finset α)} (μ : Finset α → α → ℝ) (Y : Finset α)
    {J : Finset α} (hJ : J ∈ F) : ∃ J', IsMinimalSet F μ Y J J' := by
  set Cs := F.filter fun I => heavyPart μ I Y \ Y ⊆ J with hCs
  have hJC : J ∈ Cs := mem_filter.2 ⟨hJ, sdiff_subset.trans (topPart_subset _ _ _ _)⟩
  obtain ⟨J₁, hJ₁, hmin₁⟩ := exists_min_image Cs (fun I => (heavyPart μ I Y).card) ⟨J, hJC⟩
  obtain ⟨J', hJ', hmin₂⟩ := exists_min_image
    (Cs.filter fun I => (heavyPart μ I Y).card = (heavyPart μ J₁ Y).card)
    (fun I => (heavyPart μ I Y \ Y).card) ⟨J₁, mem_filter.2 ⟨hJ₁, rfl⟩⟩
  obtain ⟨hJ'C, hJ'eq⟩ := mem_filter.1 hJ'
  refine ⟨J', (mem_filter.1 hJ'C).1, (mem_filter.1 hJ'C).2, fun I hI hIJ => ?_,
    fun I hI hIJ hcard => ?_⟩
  · rw [hJ'eq]; exact hmin₁ I (mem_filter.2 ⟨hI, hIJ⟩)
  · exact hmin₂ I (mem_filter.2 ⟨mem_filter.2 ⟨hI, hIJ⟩, hcard.trans hJ'eq⟩)

/-- One half of Lemma 3.12 of Bednorz–Martynek–Meller. -/
lemma heavyPart_comparison {F : Finset (Finset α)} {μ : Finset α → α → ℝ}
    {X Y J I' J' : Finset α} (hμ : ∀ I ∈ F, ∀ i ∈ I, 0 ≤ μ I i) (hI' : I' ∈ F)
    (hw : IsMinimalSet F μ Y J J') (hcard : X.card ≤ Y.card)
    (hZ : X ∪ heavyPart μ I' X = Y ∪ heavyPart μ J' Y) :
    heavyPart μ I' Y ⊆ heavyPart μ I' X ∧ heavyPart μ I' Y \ Y ⊆ J ∧
      (heavyPart μ J' Y).card ≤ (heavyPart μ I' Y).card ∧
      heavyPart μ I' X \ Y ⊆ heavyPart μ J' Y \ Y := by
  have hYX : Y \ X ⊆ heavyPart μ I' X := by
    intro i hi
    obtain ⟨hiY, hiX⟩ := mem_sdiff.1 hi
    have : i ∈ X ∪ heavyPart μ I' X := hZ ▸ mem_union_left _ hiY
    exact (mem_union.1 this).resolve_left hiX
  have hthr := weightThreshold_le_weightThreshold (hμ I' hI') hYX hcard
  have hT : heavyPart μ I' Y ⊆ heavyPart μ I' X := filter_lt_subset_filter_lt _ _ hthr
  have hHX : heavyPart μ I' X \ Y ⊆ heavyPart μ J' Y \ Y := by
    intro i hi
    obtain ⟨hiH, hiY⟩ := mem_sdiff.1 hi
    have : i ∈ Y ∪ heavyPart μ J' Y := hZ ▸ mem_union_right _ hiH
    exact mem_sdiff.2 ⟨(mem_union.1 this).resolve_left hiY, hiY⟩
  have hTJ : heavyPart μ I' Y \ Y ⊆ J :=
    (sdiff_subset_sdiff hT le_rfl).trans (hHX.trans hw.2.1)
  exact ⟨hT, hTJ, hw.2.2.1 I' hI' hTJ, hHX⟩

/-- **Lemma 3.12** of Bednorz–Martynek–Meller (2026): if `I'` is minimal for `(I, X)` and `J'` is
minimal for `(J, Y)`, `|X| = |Y|` and `X ∪ W(I, X) = Y ∪ W(J, Y)` for the witnesses
`W = heavyPart`, then `W(J, Y) \ Y ⊆ W(I, X)`. Unlike the paper, no equality of the sizes of the
witnesses is assumed: it follows from minimality. -/
theorem heavyPart_sdiff_subset {F : Finset (Finset α)} {μ : Finset α → α → ℝ}
    {X Y I J I' J' : Finset α} (hμ : ∀ I ∈ F, ∀ i ∈ I, 0 ≤ μ I i)
    (hwX : IsMinimalSet F μ X I I') (hwY : IsMinimalSet F μ Y J J') (hcard : X.card = Y.card)
    (hZ : X ∪ heavyPart μ I' X = Y ∪ heavyPart μ J' Y) :
    heavyPart μ J' Y \ Y ⊆ heavyPart μ I' X := by
  obtain ⟨hT, _, hcT, hHX⟩ := heavyPart_comparison hμ hwX.1 hwY hcard.le hZ
  obtain ⟨hT', _, _, _⟩ := heavyPart_comparison hμ hwY.1 hwX hcard.ge hZ.symm
  have h1 := card_le_card hT
  have h2 := card_le_card hT'
  have hTeq : heavyPart μ I' Y = heavyPart μ I' X := eq_of_subset_of_card_le hT (by omega)
  have hTJ : heavyPart μ I' Y \ Y ⊆ J := by
    rw [hTeq]; exact hHX.trans hwY.2.1
  have h3 := hwY.2.2.2 I' hwX.1 hTJ (by omega)
  rw [hTeq] at h3
  rw [← eq_of_subset_of_card_le hHX h3]
  exact sdiff_subset

end Witness

/-! ### The Key Lemma (counting bad sets) -/

section KeyLemma

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `Y` is `1/2`-bad for the weighted family `(F, μ)` (Definition 3.3 of
Bednorz–Martynek–Meller): `∑_{i ∈ I ∩ Y} μ_I(i) < 1/2` for every `I ∈ F`. -/
def IsBadSet (F : Finset (Finset α)) (μ : Finset α → α → ℝ) (Y : Finset α) : Prop :=
  ∀ I ∈ F, ∑ i ∈ I ∩ Y, μ I i < 1 / 2

noncomputable instance (F : Finset (Finset α)) (μ : Finset α → α → ℝ) :
    DecidablePred (IsBadSet F μ) := fun Y => by unfold IsBadSet; infer_instance

/-- Regrouping a double sum over pairs `(Y, G)` with `Y` and `G` disjoint by `Z = Y ∪ G`. -/
lemma sum_sum_le_sum_sum_union (B : Finset (Finset α)) (C : Finset α → Finset (Finset α))
    (hdisj : ∀ Y ∈ B, ∀ G ∈ C Y, Disjoint Y G) (f : Finset α → ℝ) (hf : ∀ G, 0 ≤ f G) :
    ∑ Y ∈ B, ∑ G ∈ C Y, f G ≤
      ∑ Z : Finset α, ∑ G ∈ univ.filter (fun G => ∃ Y ∈ B, G ∈ C Y ∧ Y ∪ G = Z), f G := by
  classical
  have hL : ∑ Y ∈ B, ∑ G ∈ C Y, f G = ∑ x ∈ B.sigma C, f x.2 :=
    (sum_sigma B C (fun x => f x.2)).symm
  have hR : ∑ Z : Finset α, ∑ G ∈ univ.filter (fun G => ∃ Y ∈ B, G ∈ C Y ∧ Y ∪ G = Z), f G =
      ∑ x ∈ univ.sigma (fun Z => univ.filter (fun G => ∃ Y ∈ B, G ∈ C Y ∧ Y ∪ G = Z)), f x.2 :=
    (sum_sigma (univ : Finset (Finset α))
      (fun Z => univ.filter (fun G => ∃ Y ∈ B, G ∈ C Y ∧ Y ∪ G = Z))
      (fun x : (Σ _ : Finset α, Finset α) => f x.2)).symm
  rw [hL, hR]
  set φ : (Σ _ : Finset α, Finset α) → (Σ _ : Finset α, Finset α) := fun x => ⟨x.1 ∪ x.2, x.2⟩
  have hinj : ∀ x ∈ B.sigma C, ∀ y ∈ B.sigma C, φ x = φ y → x = y := by
    rintro ⟨a, b⟩ hx ⟨a', b'⟩ hy hxy
    simp only [φ, Sigma.mk.injEq, heq_eq_eq] at hxy
    obtain ⟨h1, rfl⟩ := hxy
    have ha := union_sdiff_cancel_right (hdisj a (mem_sigma.1 hx).1 b (mem_sigma.1 hx).2)
    have ha' := union_sdiff_cancel_right (hdisj a' (mem_sigma.1 hy).1 b (mem_sigma.1 hy).2)
    rw [h1] at ha
    rw [← ha, ha']
  calc ∑ x ∈ B.sigma C, f x.2 = ∑ y ∈ (B.sigma C).image φ, f y.2 :=
      (sum_image (f := fun y : (Σ _ : Finset α, Finset α) => f y.2) hinj).symm
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hf _
        intro y hy
        obtain ⟨⟨a, b⟩, hx, rfl⟩ := mem_image.1 hy
        exact mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, a, (mem_sigma.1 hx).1,
          (mem_sigma.1 hx).2, rfl⟩⟩

/-- The geometric tail bound used at the end of the proof of Lemma 3.4 of
Bednorz–Martynek–Meller: `∑_{k > m} C(n, k) (4p)^{k-m} ≤ C(n, m) · 2 (4np/m)` when
`8np ≤ m`. -/
lemma sum_choose_tail_le (n m : ℕ) (hm : 0 < m) {p : ℝ} (hp : 0 ≤ p) (hr : 8 * n * p ≤ m) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (if m < k then (4 * p) ^ (k - m) else 0) ≤
      n.choose m * (2 * (4 * n * p / m)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set r := 4 * n * p / m with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by rw [hr_def, div_le_iff₀ hm']; linarith
  have hterm : ∀ k, m < k → (n.choose k : ℝ) * (4 * p) ^ (k - m) ≤ n.choose m * r ^ (k - m) := by
    intro k hk
    have hc := choose_add_mul_pow_le n m (k - m)
    rw [Nat.add_sub_cancel' hk.le] at hc
    rw [hr_def, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    have h4 : (0 : ℝ) ≤ (4 * p) ^ (k - m) := by positivity
    calc (n.choose k : ℝ) * (4 * p) ^ (k - m) * (m : ℝ) ^ (k - m)
        = ((n.choose k : ℝ) * (m : ℝ) ^ (k - m)) * (4 * p) ^ (k - m) := by ring
      _ ≤ ((n.choose m : ℝ) * (n : ℝ) ^ (k - m)) * (4 * p) ^ (k - m) := by gcongr
      _ = (n.choose m : ℝ) * (4 * n * p) ^ (k - m) := by
          rw [show 4 * (n : ℝ) * p = 4 * p * n by ring, mul_pow]; ring
  set s := (range (n + 1)).filter fun k => m < k with hs
  have hsplit : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (if m < k then (4 * p) ^ (k - m) else 0)
      = ∑ k ∈ s, (n.choose k : ℝ) * (4 * p) ^ (k - m) := by
    rw [hs, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hsplit]
  have hinj : ∀ x ∈ s, ∀ y ∈ s, x - m - 1 = y - m - 1 → x = y := by
    intro x hx y hy hxy
    have := (mem_filter.1 hx).2
    have := (mem_filter.1 hy).2
    omega
  calc ∑ k ∈ s, (n.choose k : ℝ) * (4 * p) ^ (k - m)
      ≤ ∑ k ∈ s, (n.choose m : ℝ) * r ^ (k - m - 1 + 1) := by
        refine sum_le_sum fun k hk => ?_
        have hk' := (mem_filter.1 hk).2
        rw [show k - m - 1 + 1 = k - m by omega]
        exact hterm k hk'
    _ = ∑ t ∈ s.image (fun k => k - m - 1), (n.choose m : ℝ) * r ^ (t + 1) :=
        (sum_image (f := fun t => (n.choose m : ℝ) * r ^ (t + 1)) hinj).symm
    _ ≤ ∑ t ∈ range (n + 1), (n.choose m : ℝ) * r ^ (t + 1) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro t ht
        obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
        have := mem_range.1 (mem_filter.1 hk).1
        exact mem_range.2 (by omega)
    _ ≤ ∑ t ∈ range (n + 1), (n.choose m : ℝ) * (r * (1 / 2) ^ t) := by
        refine sum_le_sum fun t _ => ?_
        rw [pow_succ']
        gcongr
    _ = n.choose m * (r * ∑ t ∈ range (n + 1), (1 / 2 : ℝ) ^ t) := by
        rw [← mul_sum, ← mul_sum]
    _ ≤ n.choose m * (r * 2) := by
        gcongr
        exact sum_geometric_two_le _
    _ = n.choose m * (2 * r) := by ring

/-- **Key Lemma** (Lemma 3.4 of Bednorz–Martynek–Meller (2026), in counting form, with
`c = 1/2`). Let `F` be a family of subsets of a finite set of size `n` that is not `p`-small, and
let each `I ∈ F` carry nonnegative weights `μ_I` with `∑_{i ∈ I} μ_I(i) = 1`. If `m ≥ 1` and
`8np ≤ m`, the number of `1/2`-bad `m`-element sets satisfies
`m · #{bad Y : |Y| = m} ≤ 16 n p · C(n, m)`.

With `r = 4np/m`, the proof gives `P(bad | |Y| = m) ≤ 2 ∑_{t ≥ 1} r^t ≤ 4r`. The factor `2`
comes from display (23) of the paper (each cover costs more than `1/2`); the statement of the
paper's Lemma 3.4, `P(bad | |X| = m) ≤ ∑_{t=1}^n (4np/m)^t`, omits it. The hypothesis
`8np ≤ m` (that is, `r ≤ 1/2`) is added here to sum the geometric series. The double counting
over `Z = Y ∪ G` is the paper's Corollary 3.13 combined with display (27). -/
theorem card_badSets_mul_le {p : ℝ} (hp : 0 ≤ p) {F : Finset (Finset α)}
    (hF : ¬ IsPSmall p F) {μ : Finset α → α → ℝ} (hμ0 : ∀ I ∈ F, ∀ i ∈ I, 0 ≤ μ I i)
    (hμ1 : ∀ I ∈ F, ∑ i ∈ I, μ I i = 1) {m : ℕ} (hm : 0 < m)
    (hmp : 8 * (Fintype.card α) * p ≤ m) :
    (m : ℝ) * ((powersetCard m (univ : Finset α)).filter (IsBadSet F μ)).card ≤
      16 * (Fintype.card α) * p * (Fintype.card α).choose m := by
  classical
  set n := Fintype.card α with hn
  set Bm := (powersetCard m (univ : Finset α)).filter (IsBadSet F μ) with hBm
  have hw : ∀ (Y J : Finset α), J ∈ F → ∃ J', IsMinimalSet F μ Y J J' :=
    fun Y J hJ => exists_isMinimalSet μ Y hJ
  choose! wit hwit using hw
  set g : Finset α → Finset α → Finset α := fun Y I => heavyPart μ (wit Y I) Y \ Y with hg
  set Cov : Finset α → Finset (Finset α) := fun Y => F.image (g Y) with hCov
  have hcov : ∀ Y, IsCover (Cov Y) F := fun Y T hT =>
    ⟨g Y T, mem_image_of_mem _ hT, (hwit Y T hT).2.1⟩
  have hcost : ∀ Y, 1 / 2 < coverCost p (Cov Y) := by
    intro Y
    by_contra h
    push Not at h
    exact hF ⟨Cov Y, hcov Y, h⟩
  -- witnesses of bad sets are large compared with their part outside `Y`
  have hbig : ∀ Y ∈ Bm, ∀ I ∈ F,
      (heavyPart μ (wit Y I) Y).card < 2 * (heavyPart μ (wit Y I) Y \ Y).card := by
    intro Y hY I hI
    set J' := wit Y I
    have hJ' : J' ∈ F := (hwit Y I hI).1
    have hle1 : ∀ i ∈ J', μ J' i ≤ 1 := fun i hi =>
      (hμ1 J' hJ') ▸ single_le_sum (fun k hk => hμ0 J' hJ' k hk) hi
    have hbad : ∑ i ∈ J' ∩ Y, μ J' i < 1 / 2 * ∑ i ∈ J', μ J' i := by
      rw [hμ1 J' hJ', mul_one]; exact (mem_filter.1 hY).2 J' hJ'
    have h := card_topPart_inter_lt (hμ0 J' hJ') hle1 hbad
    have hsum := card_sdiff_add_card_inter (heavyPart μ J' Y) Y
    have h' : ((heavyPart μ J' Y ∩ Y).card : ℝ) < 1 / 2 * (heavyPart μ J' Y).card := h
    have h'' : 2 * (heavyPart μ J' Y ∩ Y).card < (heavyPart μ J' Y).card := by
      have : (2 * (heavyPart μ J' Y ∩ Y).card : ℝ) < (heavyPart μ J' Y).card := by linarith
      exact_mod_cast this
    omega
  have hdisj : ∀ Y ∈ Bm, ∀ G ∈ Cov Y, Disjoint Y G := by
    intro Y _ G hG
    obtain ⟨I, _, rfl⟩ := mem_image.1 hG
    exact disjoint_sdiff
  have hcardY : ∀ Y ∈ Bm, Y.card = m := fun Y hY => (mem_powersetCard.1 (mem_filter.1 hY).1).2
  -- Step 1: every cover costs more than `1/2`
  have step1 : 1 / 2 * (Bm.card : ℝ) ≤ ∑ Y ∈ Bm, coverCost p (Cov Y) := by
    calc 1 / 2 * (Bm.card : ℝ) = ∑ _Y ∈ Bm, (1 / 2 : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun Y _ => (hcost Y).le
  -- Step 2: regroup by `Z = Y ∪ G`
  set S : Finset α → Finset (Finset α) :=
    fun Z => univ.filter (fun G => ∃ Y ∈ Bm, G ∈ Cov Y ∧ Y ∪ G = Z) with hS
  have step2 : ∑ Y ∈ Bm, coverCost p (Cov Y) ≤ ∑ Z : Finset α, ∑ G ∈ S Z, p ^ G.card :=
    sum_sum_le_sum_sum_union Bm Cov hdisj (fun G => p ^ G.card) fun G => by positivity
  -- Step 3: for fixed `Z`, all pieces lie in one witness
  have step3 : ∀ Z : Finset α, ∑ G ∈ S Z, p ^ G.card ≤
      if m < Z.card then (4 * p) ^ (Z.card - m) else 0 := by
    intro Z
    rcases (S Z).eq_empty_or_nonempty with hE | ⟨G₀, hG₀⟩
    · rw [hE, sum_empty]; split_ifs <;> positivity
    obtain ⟨Y₀, hY₀, hG₀C, hZ₀⟩ := (mem_filter.1 hG₀).2
    obtain ⟨I₀, hI₀, rfl⟩ := mem_image.1 hG₀C
    set H₀ := heavyPart μ (wit Y₀ I₀) Y₀ with hH₀
    set t := (g Y₀ I₀).card with ht
    have hbig₀ := hbig Y₀ hY₀ I₀ hI₀
    have hZcard : Z.card = m + t := by
      rw [← hZ₀, card_union_of_disjoint (hdisj Y₀ hY₀ _ hG₀C), hcardY Y₀ hY₀]
    have htpos : 0 < t := by
      have h : t = (heavyPart μ (wit Y₀ I₀) Y₀ \ Y₀).card := rfl
      have h' : 0 < (heavyPart μ (wit Y₀ I₀) Y₀ \ Y₀).card := by omega
      rw [h]
      exact h'
    have hmZ : m < Z.card := by omega
    simp only [hmZ, ↓reduceIte]
    rw [show Z.card - m = t by omega]
    have hsub : S Z ⊆ powersetCard t H₀ := by
      intro G hG
      obtain ⟨Y, hY, hGC, hZ⟩ := (mem_filter.1 hG).2
      obtain ⟨I, hI, rfl⟩ := mem_image.1 hGC
      refine mem_powersetCard.2 ⟨?_, ?_⟩
      · refine heavyPart_sdiff_subset hμ0 (hwit Y₀ I₀ hI₀) (hwit Y I hI)
          ((hcardY Y₀ hY₀).trans (hcardY Y hY).symm) ?_
        have e1 : Y₀ ∪ H₀ = Z := by rw [← hZ₀, hg, union_sdiff_self_eq_union]
        have e2 : Y ∪ heavyPart μ (wit Y I) Y = Z := by rw [← hZ, hg, union_sdiff_self_eq_union]
        rw [e1, e2]
      · have h1 : Z.card = Y.card + (g Y I).card := by
          rw [← hZ, card_union_of_disjoint (hdisj Y hY _ hGC)]
        rw [hcardY Y hY] at h1
        omega
    have hcardS : ((S Z).card : ℝ) ≤ 4 ^ t := by
      have h1 := card_le_card hsub
      rw [card_powersetCard] at h1
      have h2 := Nat.choose_le_two_pow H₀.card t
      have h3 : 2 ^ H₀.card ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) hbig₀.le
      have h4 : (S Z).card ≤ 4 ^ t := by
        calc (S Z).card ≤ 2 ^ (2 * t) := h1.trans (h2.trans h3)
          _ = 4 ^ t := by rw [pow_mul]; norm_num
      exact_mod_cast h4
    have hconst : ∀ G ∈ S Z, p ^ G.card = p ^ t := fun G hG =>
      congrArg _ (mem_powersetCard.1 (hsub hG)).2
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, mul_pow]
    gcongr
  -- Step 4: sum over `Z` by size
  have step4 : ∑ Z : Finset α, (if m < Z.card then (4 * p) ^ (Z.card - m) else 0) ≤
      n.choose m * (2 * (4 * n * p / m)) := by
    have h := sum_powerset_apply_card (fun k => if m < k then (4 * p) ^ (k - m) else (0 : ℝ))
      (x := (univ : Finset α))
    rw [powerset_univ, card_univ] at h
    rw [h]
    simp only [nsmul_eq_mul]
    exact sum_choose_tail_le n m hm hp hmp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hall : 1 / 2 * (Bm.card : ℝ) ≤ n.choose m * (2 * (4 * n * p / m)) :=
    step1.trans (step2.trans ((sum_le_sum fun Z _ => step3 Z).trans step4))
  have e : (n.choose m : ℝ) * (2 * (4 * n * p / m)) = 8 * n * p * n.choose m / m := by
    field_simp; ring
  rw [e, le_div_iff₀ hm'] at hall
  nlinarith

end KeyLemma

/-! ### Product Bernoulli measures: thinning and moments -/

section Bernoulli

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- Sets between `S` and `B` are `S ∪ C` with `C ⊆ B \ S`. -/
lemma sum_powerset_filter_superset {β : Type*} [AddCommMonoid β] {S B : Finset α} (hSB : S ⊆ B)
    (f : Finset α → β) :
    ∑ A ∈ B.powerset.filter (fun A => S ⊆ A), f A = ∑ C ∈ (B \ S).powerset, f (S ∪ C) := by
  have hinj : ∀ C ∈ (B \ S).powerset, ∀ C' ∈ (B \ S).powerset, S ∪ C = S ∪ C' → C = C' := by
    intro C hC C' hC' h
    have hd : Disjoint S C := disjoint_of_subset_right (mem_powerset.1 hC) disjoint_sdiff
    have hd' : Disjoint S C' := disjoint_of_subset_right (mem_powerset.1 hC') disjoint_sdiff
    rw [← union_sdiff_cancel_left hd, h, union_sdiff_cancel_left hd']
  rw [← sum_image hinj]
  congr 1
  ext A
  simp only [mem_filter, mem_powerset, mem_image]
  constructor
  · rintro ⟨hAB, hSA⟩
    exact ⟨A \ S, sdiff_subset_sdiff hAB le_rfl, union_sdiff_of_subset hSA⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨union_subset hSB (hC.trans sdiff_subset), subset_union_left⟩

omit [Fintype α] in
/-- The Bernoulli(`r`) thinning kernel on subsets of `B`: the probability that the thinned set
contains `S ⊆ B` is `r^{|S|}`. -/
lemma sum_thinKernel_superset (r : ℝ) {S B : Finset α} (hSB : S ⊆ B) :
    ∑ A ∈ B.powerset.filter (fun A => S ⊆ A), r ^ A.card * (1 - r) ^ (B \ A).card =
      r ^ S.card := by
  rw [sum_powerset_filter_superset hSB]
  have hterm : ∀ C ∈ (B \ S).powerset, r ^ (S ∪ C).card * (1 - r) ^ (B \ (S ∪ C)).card =
      r ^ S.card * (r ^ C.card * (1 - r) ^ ((B \ S).card - C.card)) := by
    intro C hC
    have hCsub := mem_powerset.1 hC
    have hd : Disjoint S C := disjoint_of_subset_right hCsub disjoint_sdiff
    have e : B \ (S ∪ C) = (B \ S) \ C := by ext; simp only [mem_sdiff, mem_union]; tauto
    rw [card_union_of_disjoint hd, pow_add, mul_assoc, e, card_sdiff_of_subset hCsub]
  rw [sum_congr rfl hterm, ← mul_sum, sum_pow_mul_eq_add_pow, show r + (1 - r) = 1 by ring,
    one_pow, mul_one]

omit [Fintype α] in
/-- Linearity of the thinning kernel: `∑_{A ⊆ B} r^{|A|} (1-r)^{|B \ A|} ∑_{i ∈ A} w_i =
r ∑_{i ∈ B} w_i`. -/
lemma sum_thinKernel_mul_sum (r : ℝ) (B : Finset α) (w : α → ℝ) :
    ∑ A ∈ B.powerset, r ^ A.card * (1 - r) ^ (B \ A).card * ∑ i ∈ A, w i =
      r * ∑ i ∈ B, w i := by
  have h1 : ∀ A ∈ B.powerset, r ^ A.card * (1 - r) ^ (B \ A).card * ∑ i ∈ A, w i =
      ∑ i ∈ B, if i ∈ A then r ^ A.card * (1 - r) ^ (B \ A).card * w i else 0 := by
    intro A hA
    rw [mul_sum, ← sum_filter]
    congr 1
    ext i
    simp only [mem_filter]
    exact ⟨fun h => ⟨mem_powerset.1 hA h, h⟩, fun h => h.2⟩
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter, ← sum_mul]
  have h2 : B.powerset.filter (fun A => i ∈ A) = B.powerset.filter (fun A => {i} ⊆ A) := by
    simp only [singleton_subset_iff]
  rw [h2, sum_thinKernel_superset r (singleton_subset_iff.2 hi), card_singleton, pow_one,
    mul_comm]

lemma muP_eq_thinKernel (p : ℝ) (A : Finset α) :
    muP p A = p ^ A.card * (1 - p) ^ ((univ : Finset α) \ A).card := by
  rw [muP, compl_eq_univ_sdiff]

/-- The mean of a linear functional under `μ_p`: `E ∑_{i ∈ X_p} w_i = p ∑_i w_i`. -/
lemma sum_muP_mul_sum (p : ℝ) (w : α → ℝ) :
    ∑ A : Finset α, muP p A * ∑ i ∈ A, w i = p * ∑ i, w i := by
  have h := sum_thinKernel_mul_sum p (univ : Finset α) w
  rw [powerset_univ] at h
  rw [← h]
  exact sum_congr rfl fun A _ => by rw [muP_eq_thinKernel]

/-- **Thinning.** A Bernoulli(`q`) random set thinned independently with probability `r` is a
Bernoulli(`qr`) random set: for every `h`,
`E h(X_{qr}) = E ∑_{A ⊆ X_q} r^{|A|} (1-r)^{|X_q \ A|} h(A)`. -/
theorem sum_muP_mul_eq_thin (q r : ℝ) (h : Finset α → ℝ) :
    ∑ A : Finset α, muP (q * r) A * h A =
      ∑ B : Finset α, muP q B * ∑ A ∈ B.powerset, r ^ A.card * (1 - r) ^ (B \ A).card * h A := by
  have hker : ∀ A : Finset α, ∑ B ∈ (univ : Finset (Finset α)).filter (fun B => A ⊆ B),
      muP q B * (r ^ A.card * (1 - r) ^ (B \ A).card) = muP (q * r) A := by
    intro A
    have hsub := sum_powerset_filter_superset (subset_univ A)
      (fun B => muP q B * (r ^ A.card * (1 - r) ^ (B \ A).card))
    rw [powerset_univ] at hsub
    rw [hsub]
    have hterm : ∀ C ∈ ((univ : Finset α) \ A).powerset,
        muP q (A ∪ C) * (r ^ A.card * (1 - r) ^ ((A ∪ C) \ A).card) =
          (q * r) ^ A.card * ((q * (1 - r)) ^ C.card *
            (1 - q) ^ (((univ : Finset α) \ A).card - C.card)) := by
      intro C hC
      have hCsub := mem_powerset.1 hC
      have hd : Disjoint A C := disjoint_of_subset_right hCsub disjoint_sdiff
      have e : (univ : Finset α) \ (A ∪ C) = ((univ : Finset α) \ A) \ C := by
        ext; simp only [mem_sdiff, mem_union]; tauto
      rw [muP_eq_thinKernel, union_sdiff_cancel_left hd, card_union_of_disjoint hd, e,
        card_sdiff_of_subset hCsub, mul_pow, mul_pow]
      ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_pow_mul_eq_add_pow,
      show q * (1 - r) + (1 - q) = 1 - q * r by ring, muP_eq_thinKernel]
  have hR : ∀ B : Finset α, muP q B * ∑ A ∈ B.powerset, r ^ A.card * (1 - r) ^ (B \ A).card * h A
      = ∑ A : Finset α, if A ⊆ B then muP q B * (r ^ A.card * (1 - r) ^ (B \ A).card) * h A
        else 0 := by
    intro B
    rw [mul_sum, ← sum_filter]
    have : (univ : Finset (Finset α)).filter (fun A => A ⊆ B) = B.powerset := by
      ext A; simp
    rw [this]
    exact sum_congr rfl fun A _ => by ring
  rw [sum_congr rfl fun B _ => hR B, sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_filter, ← sum_mul, hker A]

/-- `E |X_q| = n q`. -/
lemma sum_muP_mul_card (q : ℝ) :
    ∑ B : Finset α, muP q B * (B.card : ℝ) = Fintype.card α * q := by
  have h := sum_muP_mul_sum q (fun _ : α => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at h
  rw [h, mul_comm]

/-- `E |X_q|^2 ≤ n q + (n q)^2`. -/
lemma sum_muP_mul_card_sq_le (q : ℝ) :
    ∑ B : Finset α, muP q B * (B.card : ℝ) ^ 2 ≤ Fintype.card α * q + (Fintype.card α * q) ^ 2 := by
  have hsq : ∀ B : Finset α, (B.card : ℝ) ^ 2 =
      ∑ i : α, ∑ k : α, if ({i, k} : Finset α) ⊆ B then (1 : ℝ) else 0 := by
    intro B
    have hc : (B.card : ℝ) = ∑ i : α, if i ∈ B then (1 : ℝ) else 0 := by
      rw [sum_boole, filter_mem_eq_inter, univ_inter]
    rw [sq, hc, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    simp only [insert_subset_iff, singleton_subset_iff]
    split_ifs <;> simp_all
  have hpair : ∀ i k : α, ∑ B : Finset α, muP q B * (if ({i, k} : Finset α) ⊆ B then 1 else 0)
      = q ^ ({i, k} : Finset α).card := by
    intro i k
    rw [← sum_muP_superset q {i, k}, sum_filter]
    exact sum_congr rfl fun B _ => by split_ifs <;> simp
  have hbound : ∀ i k : α, q ^ ({i, k} : Finset α).card ≤ (if i = k then q else 0) + q ^ 2 := by
    intro i k
    by_cases hik : i = k
    · subst hik
      simp only [insert_eq_of_mem (mem_singleton_self i), card_singleton, pow_one, ↓reduceIte]
      nlinarith
    · simp [card_pair hik, hik]
  calc ∑ B : Finset α, muP q B * (B.card : ℝ) ^ 2
      = ∑ i : α, ∑ k : α, ∑ B : Finset α,
          muP q B * (if ({i, k} : Finset α) ⊆ B then 1 else 0) := by
        simp_rw [hsq, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ i : α, ∑ k : α, q ^ ({i, k} : Finset α).card := by simp_rw [hpair]
    _ ≤ ∑ i : α, ∑ k : α, ((if i = k then q else 0) + q ^ 2) :=
        sum_le_sum fun i _ => sum_le_sum fun k _ => hbound i k
    _ = Fintype.card α * q + (Fintype.card α * q) ^ 2 := by
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
          nsmul_eq_mul]
        ring

/-- Chebyshev's inequality for `|X_q|`: if `M ≤ nq/2` and `nq > 0`, then
`P(|X_q| < M) ≤ 4/(nq)`. -/
theorem sum_muP_card_lt_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {M : ℝ}
    (hM : M ≤ Fintype.card α * q / 2) (hnq : 0 < Fintype.card α * q) :
    ∑ B ∈ (univ : Finset (Finset α)).filter (fun B => (B.card : ℝ) < M), muP q B ≤
      4 / (Fintype.card α * q) := by
  set μ := Fintype.card α * q with hμ
  have hvar : ∑ B : Finset α, muP q B * ((B.card : ℝ) - μ) ^ 2 ≤ μ := by
    have h1 := sum_muP_mul_card (α := α) q
    have h2 := sum_muP_mul_card_sq_le (α := α) q
    have h0 := sum_muP (X := α) q
    have : ∑ B : Finset α, muP q B * ((B.card : ℝ) - μ) ^ 2 =
        ∑ B : Finset α, muP q B * (B.card : ℝ) ^ 2 -
          2 * μ * ∑ B : Finset α, muP q B * (B.card : ℝ) + μ ^ 2 * ∑ B : Finset α, muP q B := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun B _ => by ring
    rw [this, h1, h0, ← hμ]
    rw [← hμ] at h2
    nlinarith
  have hlow : ∀ B ∈ (univ : Finset (Finset α)).filter (fun B => (B.card : ℝ) < M),
      (μ / 2) ^ 2 * muP q B ≤ muP q B * ((B.card : ℝ) - μ) ^ 2 := by
    intro B hB
    have hB' := (mem_filter.1 hB).2
    have hc : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    have : (μ / 2) ^ 2 ≤ ((B.card : ℝ) - μ) ^ 2 := by nlinarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left this (muP_nonneg hq0 hq1 B)
  have hsum : (μ / 2) ^ 2 * ∑ B ∈ (univ : Finset (Finset α)).filter
      (fun B => (B.card : ℝ) < M), muP q B ≤ μ := by
    rw [mul_sum]
    refine (sum_le_sum hlow).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun B _ _ => mul_nonneg (muP_nonneg hq0 hq1 B) (sq_nonneg _)).trans hvar)
  rw [le_div_iff₀ hnq]
  set T := ∑ B ∈ (univ : Finset (Finset α)).filter (fun B => (B.card : ℝ) < M), muP q B
  have h4 : μ * (T * μ - 4) ≤ 0 := by
    have : μ * (T * μ - 4) = 4 * ((μ / 2) ^ 2 * T - μ) := by ring
    rw [this]; linarith
  by_contra hcon
  push Not at hcon
  have := mul_pos hnq (sub_pos.2 hcon)
  linarith

end Bernoulli

/-! ### Theorems 1.4, 1.5 and 1.2 -/

section Main

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Comparison of `μ_q`-masses slice by slice: if on every slice `|B| = m` the family `P` has at
most `c` times as many members as `Q`, then `μ_q(P) ≤ c μ_q(Q)`. -/
lemma sum_muP_filter_le_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (P Q : Finset α → Prop)
    [DecidablePred P] [DecidablePred Q] (c : ℝ)
    (h : ∀ m, (((univ.filter P).filter (fun B => B.card = m)).card : ℝ) ≤
      c * ((univ.filter Q).filter (fun B => B.card = m)).card) :
    ∑ B ∈ univ.filter P, muP q B ≤ c * ∑ B ∈ univ.filter Q, muP q B := by
  have hfib : ∀ (R : Finset α → Prop) [DecidablePred R], ∑ B ∈ univ.filter R, muP q B =
      ∑ m ∈ range (Fintype.card α + 1), q ^ m * (1 - q) ^ (Fintype.card α - m) *
        ((univ.filter R).filter (fun B => B.card = m)).card := by
    intro R _
    rw [← sum_fiberwise_of_maps_to (g := fun B : Finset α => B.card)
      (t := range (Fintype.card α + 1))
      (fun B _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ B)))]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_congr rfl fun B hB => by rw [muP, card_compl, (mem_filter.1 hB).2], sum_const,
      nsmul_eq_mul, mul_comm]
  rw [hfib P, hfib Q, mul_sum]
  refine sum_le_sum fun m _ => ?_
  have ha : 0 ≤ q ^ m * (1 - q) ^ (Fintype.card α - m) := by
    have : 0 ≤ 1 - q := by linarith
    positivity
  calc q ^ m * (1 - q) ^ (Fintype.card α - m) *
        (((univ.filter P).filter (fun B => B.card = m)).card : ℝ)
      ≤ q ^ m * (1 - q) ^ (Fintype.card α - m) *
          (c * ((univ.filter Q).filter (fun B => B.card = m)).card) :=
        mul_le_mul_of_nonneg_left (h m) ha
    _ = _ := by ring

/-- The weights `λ_S` normalized to total mass `1` on `S`. -/
noncomputable def normalizedWeight (lam : Finset α → α → ℝ≥0) (S : Finset α) (i : α) : ℝ :=
  (lam S i : ℝ) / ∑ k ∈ S, (lam S k : ℝ)

omit [Fintype α] [DecidableEq α] in
lemma normalizedWeight_nonneg (lam : Finset α → α → ℝ≥0) (S : Finset α) (i : α) :
    0 ≤ normalizedWeight lam S i :=
  div_nonneg (lam S i).2 (sum_nonneg fun k _ => (lam S k).2)

omit [Fintype α] [DecidableEq α] in
lemma sum_normalizedWeight {lam : Finset α → α → ℝ≥0} {S : Finset α}
    (h : 1 ≤ ∑ i ∈ S, lam S i) : ∑ i ∈ S, normalizedWeight lam S i = 1 := by
  have h' : (1 : ℝ) ≤ ∑ i ∈ S, (lam S i : ℝ) := by exact_mod_cast h
  unfold normalizedWeight
  rw [← sum_div, div_self (by linarith)]

omit [Fintype α] [DecidableEq α] in
lemma normalizedWeight_le {lam : Finset α → α → ℝ≥0} {S : Finset α}
    (h : 1 ≤ ∑ i ∈ S, lam S i) (i : α) : normalizedWeight lam S i ≤ lam S i := by
  have h' : (1 : ℝ) ≤ ∑ i ∈ S, (lam S i : ℝ) := by exact_mod_cast h
  exact div_le_self (lam S i).2 h'

/-- A family that is not `p`-small and carries weights as in display (5) is nonempty, avoids
`∅`, and satisfies `|X| p > 1/2` (Park–Pham 2024, p. 1300). -/
lemma nonempty_and_card_mul_gt {p : ℝ} {F : Finset (Finset α)} {lam : Finset α → α → ℝ≥0}
    (hlam : ∀ S ∈ F, 1 ≤ ∑ i ∈ S, lam S i) (hF : ¬ IsPSmall p F) :
    F.Nonempty ∧ 1 / 2 < (Fintype.card α : ℝ) * p := by
  refine ⟨?_, ?_⟩
  · rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact hF ⟨∅, fun T hT => absurd hT (notMem_empty T), by simp [coverCost]⟩
  · have hempty : ∅ ∉ F := fun h => by simpa using hlam ∅ h
    by_contra h
    push Not at h
    exact hF (isPSmall_singletons hempty h)

omit [Fintype α] in
/-- Not bad implies a large supremum: if `Y` is not `1/2`-bad for the normalized weights, some
`S ∈ F` has `∑_{i ∈ S ∩ Y} λ_S(i) ≥ 1/2`. -/
lemma exists_half_le_of_not_isBadSet {F : Finset (Finset α)} {lam : Finset α → α → ℝ≥0}
    (hlam : ∀ S ∈ F, 1 ≤ ∑ i ∈ S, lam S i) {Y : Finset α}
    (hY : ¬ IsBadSet F (normalizedWeight lam) Y) :
    ∃ S ∈ F, (1 / 2 : ℝ) ≤ ∑ i ∈ S ∩ Y, (lam S i : ℝ) := by
  unfold IsBadSet at hY
  push Not at hY
  obtain ⟨S, hS, h⟩ := hY
  exact ⟨S, hS, h.trans (sum_le_sum fun i _ => normalizedWeight_le (hlam S hS) i)⟩

/-- The bound on bad sets used in Theorems 1.4 and 1.5: if `32 n p ≤ m`, at most half of the
`m`-element sets are bad for the normalized weights. -/
lemma card_badSets_le_half {p : ℝ} (hp : 0 ≤ p) {F : Finset (Finset α)}
    {lam : Finset α → α → ℝ≥0} (hlam : ∀ S ∈ F, 1 ≤ ∑ i ∈ S, lam S i) (hF : ¬ IsPSmall p F)
    {m : ℕ} (hm : 0 < m) (hmp : 32 * (Fintype.card α) * p ≤ m) :
    (((powersetCard m (univ : Finset α)).filter (IsBadSet F (normalizedWeight lam))).card : ℝ) ≤
      1 / 2 * (Fintype.card α).choose m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hnp : 0 ≤ (Fintype.card α : ℝ) * p := by positivity
  have h := card_badSets_mul_le hp hF (fun S _ i _ => normalizedWeight_nonneg lam S i)
    (fun S hS => sum_normalizedWeight (hlam S hS)) hm (by nlinarith)
  have h16 : 16 * (Fintype.card α : ℝ) * p * (Fintype.card α).choose m ≤
      m * (1 / 2 * (Fintype.card α).choose m) := by
    have : (0 : ℝ) ≤ (Fintype.card α).choose m := Nat.cast_nonneg _
    nlinarith
  exact le_of_mul_le_mul_left (h.trans h16) hm'

end Main

/-- **Theorem 1.4** of Park–Pham (2024, pp. 1297–1298), with the explicit constant `L' = 1024`:
for `0 < p < 1`, a family `F ⊆ 2^X` that is not `p`-small and weights `λ_S ≥ 0` with
`∑_{i ∈ S} λ_S(i) ≥ 1` (display (5)),
`E sup_{S ∈ F} ∑_{i ∈ X_p} λ_S(i) ≥ 1/1024` (display (6)).

The proof does not follow the paper's (Theorem 1.5 via minimum fragments, Lemma 2.9). It uses the
Key Lemma of Bednorz, Martynek and Meller (2026, arXiv:2212.14636, Lemma 3.4), here
`card_badSets_mul_le`, and their derivation of Theorem 3.1 (pp. 7–8) with two changes: the
lower bound `P(|X_q| ≥ M) ≥ 1/2` comes from Chebyshev's inequality (`sum_muP_card_lt_le`) with
`q = 128 p`, instead of the cited bound on the median of the binomial distribution; and the case
`128 p ≥ 1` is handled by `E sup ≥ p`. -/
theorem selectorMeanBound_1024 : SelectorMeanBound 1024 := by
  intro X _ _ p hp0 hp1 F lam hlam hF
  obtain ⟨hFne, hnp⟩ := nonempty_and_card_mul_gt hlam hF
  set n := Fintype.card X with hn
  set h : Finset X → ℝ := fun A => (famSup F lam A : ℝ) with hh
  have hh0 : ∀ A, 0 ≤ h A := fun A => (famSup F lam A).2
  have hhge : ∀ S ∈ F, ∀ A, ∑ i ∈ A, (lam S i : ℝ) ≤ h A := by
    intro S hS A
    have := Finset.le_sup (f := fun S => ∑ i ∈ A, lam S i) hS
    simp only [hh, famSup]
    exact_mod_cast this
  have hhatt : ∀ A, ∃ S ∈ F, h A = ∑ i ∈ A, (lam S i : ℝ) := by
    intro A
    obtain ⟨S, hS, hSeq⟩ := exists_mem_eq_sup F hFne (fun S => ∑ i ∈ A, lam S i)
    exact ⟨S, hS, by simp only [hh, famSup, hSeq, NNReal.coe_sum]⟩
  have hmuP0 : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ A : Finset X, 0 ≤ muP q A :=
    fun q h0 h1 A => muP_nonneg h0 h1 A
  show 1 / 1024 ≤ ∑ A : Finset X, muP p A * h A
  rcases le_or_gt 1 (128 * p) with hbig | hsmall
  · -- the trivial case `p ≥ 1/128`
    obtain ⟨S₀, hS₀⟩ := hFne
    have h1 : p * ∑ i, (lam S₀ i : ℝ) ≤ ∑ A : Finset X, muP p A * h A := by
      rw [← sum_muP_mul_sum p]
      exact sum_le_sum fun A _ =>
        mul_le_mul_of_nonneg_left (hhge S₀ hS₀ A) (hmuP0 p hp0.le hp1.le A)
    have h2 : (1 : ℝ) ≤ ∑ i, (lam S₀ i : ℝ) := by
      have : (1 : ℝ) ≤ ∑ i ∈ S₀, (lam S₀ i : ℝ) := by exact_mod_cast hlam S₀ hS₀
      exact this.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (lam S₀ i).2)
    nlinarith
  · -- thinning from `q = 128 p`
    set q := 128 * p with hq
    have hq0 : 0 ≤ q := by positivity
    set r : ℝ := 1 / 128 with hr
    have hqr : q * r = p := by rw [hq, hr]; ring
    have hthin := sum_muP_mul_eq_thin q r h
    rw [hqr] at hthin
    have hinner : ∀ B : Finset X, r * h B ≤
        ∑ A ∈ B.powerset, r ^ A.card * (1 - r) ^ (B \ A).card * h A := by
      intro B
      obtain ⟨S, hS, hSeq⟩ := hhatt B
      rw [hSeq, ← sum_thinKernel_mul_sum]
      refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hhge S hS A) ?_
      rw [hr]; positivity
    have hstep1 : r * ∑ B : Finset X, muP q B * h B ≤ ∑ A : Finset X, muP p A * h A := by
      rw [hthin, mul_sum]
      refine sum_le_sum fun B _ => ?_
      calc r * (muP q B * h B) = muP q B * (r * h B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hinner B) (hmuP0 q hq0 hsmall.le B)
    -- the bad-set bound for `m ≥ M = ⌈32 n p⌉`
    set M := ⌈32 * (n : ℝ) * p⌉₊ with hM
    have hM1 : 32 * (n : ℝ) * p ≤ M := Nat.le_ceil _
    have hM2 : (M : ℝ) < 32 * n * p + 1 := Nat.ceil_lt_add_one (by positivity)
    have hMpos : 0 < M := by
      have : (0 : ℝ) < M := by linarith
      exact_mod_cast this
    set μ := normalizedWeight lam with hμ
    set P : Finset X → Prop := fun B => M ≤ B.card ∧ IsBadSet F μ B with hP
    set Q : Finset X → Prop := fun B => M ≤ B.card with hQ
    have hslice : ∀ m, (((univ.filter P).filter (fun B => B.card = m)).card : ℝ) ≤
        1 / 2 * ((univ.filter Q).filter (fun B => B.card = m)).card := by
      intro m
      by_cases hMm : M ≤ m
      · have e1 : (univ.filter P).filter (fun B => B.card = m) =
            (powersetCard m (univ : Finset X)).filter (IsBadSet F μ) := by
          ext B
          simp only [hP, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
          constructor
          · rintro ⟨⟨_, hb⟩, hc⟩; exact ⟨hc, hb⟩
          · rintro ⟨hc, hb⟩; exact ⟨⟨hc ▸ hMm, hb⟩, hc⟩
        have e2 : (univ.filter Q).filter (fun B => B.card = m) = powersetCard m univ := by
          ext B
          simp only [hQ, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
          constructor
          · rintro ⟨_, hc⟩; exact hc
          · rintro hc; exact ⟨hc ▸ hMm, hc⟩
        rw [e1, e2, card_powersetCard, card_univ]
        exact card_badSets_le_half hp0.le hlam hF (hMpos.trans_le hMm)
          (hM1.trans (by exact_mod_cast hMm))
      · have e1 : (univ.filter P).filter (fun B => B.card = m) = ∅ := by
          ext B
          simp only [hP, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
          intro h1 h2
          omega
        rw [e1, card_empty, Nat.cast_zero]
        positivity
    have hbadmass := sum_muP_filter_le_mul hq0 hsmall.le P Q (1 / 2) hslice
    -- Chebyshev: `P(|X_q| ≥ M) ≥ 15/16`
    have hnq : (64 : ℝ) < n * q := by rw [hq]; nlinarith
    have hcheb := sum_muP_card_lt_le (α := X) hq0 hsmall.le (M := (M : ℝ))
      (by rw [hq]; nlinarith) (by linarith)
    have hQmass : 15 / 16 ≤ ∑ B ∈ univ.filter Q, muP q B := by
      have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Finset X)) Q (muP q)
      rw [sum_muP] at hsplit
      have hnot : (univ : Finset (Finset X)).filter (fun B => ¬ Q B) =
          univ.filter (fun B => (B.card : ℝ) < M) := by
        ext B
        simp only [hQ, mem_filter, mem_univ, true_and, not_le, Nat.cast_lt]
      rw [hnot] at hsplit
      have : 4 / (n * q) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    -- good sets
    have hgood : 15 / 64 ≤ ∑ B : Finset X, muP q B * h B := by
      have hsplit := sum_filter_add_sum_filter_not (univ.filter Q) (IsBadSet F μ) (muP q)
      rw [filter_filter] at hsplit
      have hG : 1 / 2 * ∑ B ∈ (univ.filter Q).filter (fun B => ¬ IsBadSet F μ B), muP q B ≤
          ∑ B : Finset X, muP q B * h B := by
        rw [mul_sum]
        calc ∑ B ∈ (univ.filter Q).filter (fun B => ¬ IsBadSet F μ B), 1 / 2 * muP q B
            ≤ ∑ B ∈ (univ.filter Q).filter (fun B => ¬ IsBadSet F μ B), muP q B * h B := by
              refine sum_le_sum fun B hB => ?_
              obtain ⟨S, hS, hSY⟩ := exists_half_le_of_not_isBadSet hlam (mem_filter.1 hB).2
              have : (1 / 2 : ℝ) ≤ h B := hSY.trans ((sum_le_sum_of_subset_of_nonneg
                inter_subset_right fun i _ _ => (lam S i).2).trans (hhge S hS B))
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left this (hmuP0 q hq0 hsmall.le B)
          _ ≤ ∑ B : Finset X, muP q B * h B :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun B _ _ =>
                mul_nonneg (hmuP0 q hq0 hsmall.le B) (hh0 B)
      have hPeq : (univ : Finset (Finset X)).filter (fun B => Q B ∧ IsBadSet F μ B) =
          univ.filter P := rfl
      rw [hPeq] at hsplit
      linarith
    have : r * (15 / 64) ≤ r * ∑ B : Finset X, muP q B * h B :=
      mul_le_mul_of_nonneg_left hgood (by rw [hr]; norm_num)
    calc (1 : ℝ) / 1024 ≤ r * (15 / 64) := by rw [hr]; norm_num
      _ ≤ _ := this
      _ ≤ _ := hstep1

/-- **Theorem 1.2** of Park–Pham (2024, p. 1294), Talagrand's selector-process conjecture, with
the explicit constant `L = 2048`, for finite `Λ` with `E sup_{λ ∈ Λ} ∑_{i ∈ X_p} λ_i > 0`
(see `SelectorConjectureBound` for these conventions). Obtained from `selectorMeanBound_1024` by
the reduction of Section 2.1 (`selectorConjectureBound_of_selectorMeanBound`). -/
theorem selectorConjectureBound_2048 : SelectorConjectureBound 2048 := by
  have h := selectorConjectureBound_of_selectorMeanBound (by norm_num : (0 : ℝ) < 1024)
    selectorMeanBound_1024
  rwa [show (2 : ℝ) * 1024 = 2048 by norm_num] at h

/-- **Theorem 1.2** of Park–Pham (2024, p. 1294) in the paper's existential form: there is
`L > 0` such that the family `{S : sup_λ ∑_{i ∈ S} λ_i ≥ L E sup_λ ∑_{i ∈ X_p} λ_i}` is
`p`-small (for finite `Λ` with positive expectation, as in `SelectorConjectureBound`). -/
theorem exists_selectorConjectureBound : ∃ L : ℝ, 0 < L ∧ SelectorConjectureBound L :=
  ⟨2048, by norm_num, selectorConjectureBound_2048⟩

/-- **Theorem 1.4** of Park–Pham (2024, pp. 1297–1298) in the paper's existential form. -/
theorem exists_selectorMeanBound : ∃ L : ℝ, 0 < L ∧ SelectorMeanBound L :=
  ⟨1024, by norm_num, selectorMeanBound_1024⟩

/-- **Theorem 1.5** of Park–Pham (2024, p. 1298), with `K = 64`: under the hypotheses of
Theorem 1.4 (display (7)), for `W` uniform among the subsets of `X` of size
`min(⌊64 |X| p⌋, |X|)`, `E sup_{S ∈ F} ∑_{i ∈ S ∩ W} λ_S(i) ≥ 10^{-11}` (display (8)). The
proof gives an average of at least `1/4`. The size cap is the convention of
`SelectorRandomSubsetBound`.

The proof uses the Key Lemma of Bednorz–Martynek–Meller (2026, Lemma 3.4;
`card_badSets_mul_le`): at most half of the `w`-element sets are bad when `w ≥ 32 |X| p`. It does
not use the paper's minimum fragments. -/
theorem selectorRandomSubsetBound_64 : SelectorRandomSubsetBound 64 := by
  intro X _ _ p hp0 hp1 F lam hlam hF
  obtain ⟨_, hnp⟩ := nonempty_and_card_mul_gt hlam hF
  set n := Fintype.card X with hn
  by_cases hcap : n ≤ ⌊64 * (n : ℝ) * p⌋₊
  · exact selectorRandomSubsetBound_of_card_le_floor hlam hF hcap
  push Not at hcap
  have hw : capSize 64 p n = ⌊64 * (n : ℝ) * p⌋₊ := min_eq_left hcap.le
  rw [hw]
  set w := ⌊64 * (n : ℝ) * p⌋₊ with hwdef
  have hw1 : 64 * (n : ℝ) * p < w + 1 := Nat.lt_floor_add_one _
  have hwpos : 0 < w := by
    have : (0 : ℝ) < w := by linarith
    exact_mod_cast this
  have hchoose : (0 : ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos hcap.le
  set f : Finset X → ℝ := fun W => ((F.sup fun S => ∑ i ∈ S ∩ W, lam S i : ℝ≥0) : ℝ) with hf
  have hf0 : ∀ W, 0 ≤ f W := fun W => NNReal.coe_nonneg _
  have hbad := card_badSets_le_half hp0.le hlam hF hwpos (by linarith)
  set Ws := powersetCard w (univ : Finset X) with hWs
  have hsplit :=
    sum_filter_add_sum_filter_not Ws (IsBadSet F (normalizedWeight lam)) (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at hsplit
  rw [hWs, card_powersetCard, card_univ] at hsplit
  have hgood : 1 / 2 * ((Ws.filter fun W => ¬ IsBadSet F (normalizedWeight lam) W).card : ℝ) ≤
      ∑ W ∈ Ws, f W := by
    calc 1 / 2 * ((Ws.filter fun W => ¬ IsBadSet F (normalizedWeight lam) W).card : ℝ)
        = ∑ _W ∈ Ws.filter (fun W => ¬ IsBadSet F (normalizedWeight lam) W), (1 / 2 : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ W ∈ Ws.filter (fun W => ¬ IsBadSet F (normalizedWeight lam) W), f W := by
          refine sum_le_sum fun W hW => ?_
          obtain ⟨S, hS, hSW⟩ := exists_half_le_of_not_isBadSet hlam (mem_filter.1 hW).2
          refine hSW.trans ?_
          have := Finset.le_sup (f := fun S => ∑ i ∈ S ∩ W, lam S i) hS
          simp only [hf]
          exact_mod_cast this
      _ ≤ ∑ W ∈ Ws, f W := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun W _ _ => hf0 W
  rw [le_div_iff₀ hchoose]
  have h11 : (10 : ℝ) ^ (-11 : ℤ) ≤ 1 / 4 := by norm_num
  rw [hWs] at hbad
  have hbad' : (((powersetCard w (univ : Finset X)).filter
      (IsBadSet F (normalizedWeight lam))).card : ℝ) ≤ 1 / 2 * n.choose w := hbad
  have hq4 : (n.choose w : ℝ) / 4 ≤ ∑ W ∈ Ws, f W := by linarith
  have h10 := mul_le_mul_of_nonneg_right h11 hchoose.le
  exact h10.trans ((by ring : 1 / 4 * (n.choose w : ℝ) = n.choose w / 4).le.trans hq4)

/-! ### Witness events for multiset covers (toward Theorem 1.3) -/

section WitnessEvents

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The multiplicity `W(x) = #{j : y_j = x}` of `x` in the multiset of a sample `y`. -/
def sampleCount {N : ℕ} (y : Fin N → Ω) (x : Ω) : ℕ := (univ.filter fun j => y j = x).card

/-- The function `g_G(x) = log(1 + G(x) / (N μ(x)))` attached to a multiset `G` over a finite
set with probability weights `μ`. This is the function of Bednorz–Martynek–Meller (2026,
Theorem 5.10), used with the event `{∑_j g_G(y_j) ≥ u_G}`; it replaces the paper's
`g̃_G(x) = log(N μ(x) / G(x))` with the event `{∑_j g̃_G(y_j) ≤ t̃_G}` (Park–Pham 2024, p. 1310,
displays (40)–(41)). Cells with `μ(x) = 0 < G(x)` are excluded by the hypothesis `hG` of
`sum_prod_witnessEvent_le`. -/
noncomputable def witnessFunction (μ : Ω → ℝ) (N : ℕ) (G : Ω → ℕ) (x : Ω) : ℝ :=
  Real.log (1 + G x / (N * μ x))

/-- The level `u_G = ∑_x G(x) g_G(x)`. -/
noncomputable def witnessLevel (μ : Ω → ℝ) (N : ℕ) (G : Ω → ℕ) : ℝ :=
  ∑ x, (G x : ℝ) * witnessFunction μ N G x

lemma sum_comp_eq_sum_sampleCount_mul {N : ℕ} (y : Fin N → Ω) (h : Ω → ℝ) :
    ∑ j, h (y j) = ∑ x, (sampleCount y x : ℝ) * h x := by
  rw [← sum_fiberwise univ y (fun j => h (y j))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], sum_const, nsmul_eq_mul]
  rfl

omit [Fintype Ω] [DecidableEq Ω] in
lemma witnessFunction_nonneg {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (N : ℕ) (G : Ω → ℕ) (x : Ω) :
    0 ≤ witnessFunction μ N G x := by
  unfold witnessFunction
  apply Real.log_nonneg
  have : 0 ≤ (G x : ℝ) / (N * μ x) := div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (hμ x))
  linarith

/-- If the sample's multiset contains `G`, the sample lies in the witness event
`{∑_j g_G(y_j) ≥ u_G}`. -/
theorem witnessLevel_le_of_le_sampleCount {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) {N : ℕ}
    {G : Ω → ℕ} {y : Fin N → Ω} (hG : ∀ x, G x ≤ sampleCount y x) :
    witnessLevel μ N G ≤ ∑ j, witnessFunction μ N G (y j) := by
  rw [sum_comp_eq_sum_sampleCount_mul, witnessLevel]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hG x)
    (witnessFunction_nonneg hμ N G x)

omit [DecidableEq Ω] in
/-- **The witness-event bound** (Park–Pham 2024, displays (40)–(44), p. 1310, in the form of
Bednorz–Martynek–Meller 2026, Theorem 5.10). For probability weights `μ` on a finite set,
`N ≥ 1` i.i.d. draws `y_1, …, y_N` from `μ` and a multiset `G` with `μ(x) > 0` wherever `G(x) > 0`,
`P(∑_j g_G(y_j) ≥ u_G) ≤ ∏_x (e N μ(x))^{G(x)} / G(x)!`.

The probability is the finite sum over samples `y : Fin N → Ω` weighted by `∏_j μ(y_j)`. The
paper's hypothesis (40), `N μ(x) ≤ G(x)`, is not needed for this form of the event. -/
theorem sum_prod_witnessEvent_le {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    {N : ℕ} (hN : 0 < N) {G : Ω → ℕ} (hG : ∀ x, 0 < G x → 0 < μ x) :
    ∑ y : Fin N → Ω, (∏ j, μ (y j)) *
        (if witnessLevel μ N G ≤ ∑ j, witnessFunction μ N G (y j) then 1 else 0) ≤
      ∏ x, (Real.exp 1 * N * μ x) ^ (G x) / ((G x).factorial : ℝ) := by
  set g := witnessFunction μ N G with hg
  set u := witnessLevel μ N G with hu
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hprod0 : ∀ y : Fin N → Ω, 0 ≤ ∏ j, μ (y j) := fun y => prod_nonneg fun j _ => hμ0 _
  -- indicator ≤ exponential
  have h1 : ∀ y : Fin N → Ω, (∏ j, μ (y j)) * (if u ≤ ∑ j, g (y j) then 1 else 0) ≤
      Real.exp (-u) * ∏ j, (μ (y j) * Real.exp (g (y j))) := by
    intro y
    rw [prod_mul_distrib, ← Real.exp_sum]
    have : (if u ≤ ∑ j, g (y j) then (1 : ℝ) else 0) ≤ Real.exp (∑ j, g (y j) - u) := by
      split_ifs with h
      · exact Real.one_le_exp (by linarith)
      · exact (Real.exp_pos _).le
    calc (∏ j, μ (y j)) * (if u ≤ ∑ j, g (y j) then 1 else 0)
        ≤ (∏ j, μ (y j)) * Real.exp (∑ j, g (y j) - u) :=
          mul_le_mul_of_nonneg_left this (hprod0 y)
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  -- the moment generating function
  have hmgf : ∀ x, μ x * Real.exp (g x) = μ x + G x / N := by
    intro x
    have hpos : 0 < 1 + (G x : ℝ) / (N * μ x) := by
      have : 0 ≤ (G x : ℝ) / (N * μ x) := div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg hN'.le (hμ0 x))
      linarith
    rw [hg, witnessFunction, Real.exp_log hpos]
    rcases (hμ0 x).lt_or_eq with hμx | hμx
    · field_simp
    · have : G x = 0 := by
        by_contra hne
        exact absurd (hG x (Nat.pos_of_ne_zero hne)) (by rw [← hμx]; exact lt_irrefl 0)
      rw [← hμx, this]; simp
  set t : ℝ := ∑ x, (G x : ℝ) with ht
  have h2 : ∑ y : Fin N → Ω, ∏ j, (μ (y j) * Real.exp (g (y j))) = (1 + t / N) ^ N := by
    rw [← Fintype.prod_sum (fun (_ : Fin N) (x : Ω) => μ x * Real.exp (g x))]
    simp only [hmgf, sum_add_distrib, hμ1, ← sum_div, prod_const, card_univ, Fintype.card_fin]
    rfl
  have h3 : (1 + t / N) ^ N ≤ Real.exp t := by
    have h0 : 0 ≤ 1 + t / N := by
      have : 0 ≤ t := sum_nonneg fun x _ => Nat.cast_nonneg _
      positivity
    calc (1 + t / N) ^ N ≤ (Real.exp (t / N)) ^ N :=
          pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (t / N)]) N
      _ = Real.exp t := by rw [← Real.exp_natCast_mul]; congr 1; field_simp
  -- the factorwise bound
  have h4 : ∀ x, Real.exp ((G x : ℝ) - G x * g x) ≤
      (Real.exp 1 * N * μ x) ^ (G x) / ((G x).factorial : ℝ) := by
    intro x
    rcases Nat.eq_zero_or_pos (G x) with h0 | hpos
    · simp [h0]
    have hμx := hG x hpos
    have hGx : (0 : ℝ) < G x := by exact_mod_cast hpos
    have hNμ : 0 < (N : ℝ) * μ x := mul_pos hN' hμx
    have hlog : Real.log ((G x : ℝ) / (N * μ x)) ≤ g x := by
      rw [hg, witnessFunction]
      exact Real.log_le_log (div_pos hGx hNμ) (by linarith)
    have hexp : Real.exp ((G x : ℝ) - G x * g x) ≤
        Real.exp ((G x : ℝ) - G x * Real.log ((G x : ℝ) / (N * μ x))) :=
      Real.exp_le_exp.2 (by nlinarith)
    have heq : Real.exp ((G x : ℝ) - G x * Real.log ((G x : ℝ) / (N * μ x))) =
        (Real.exp 1 * N * μ x) ^ (G x) / (G x : ℝ) ^ (G x) := by
      rw [Real.exp_sub, ← Real.log_rpow (div_pos hGx hNμ), Real.exp_log (by positivity),
        Real.rpow_natCast, div_pow, div_div_eq_mul_div, mul_assoc, mul_pow (Real.exp 1),
        Real.exp_one_pow, mul_pow]
    have hfact : ((G x).factorial : ℝ) ≤ (G x : ℝ) ^ (G x) := by
      exact_mod_cast Nat.factorial_le_pow (G x)
    rw [heq] at hexp
    refine hexp.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hfact)
  have h5 : Real.exp (-u) * Real.exp t ≤
      ∏ x, (Real.exp 1 * N * μ x) ^ (G x) / ((G x).factorial : ℝ) := by
    rw [← Real.exp_add]
    have : -u + t = ∑ x, ((G x : ℝ) - G x * g x) := by
      rw [hu, witnessLevel, ht, sum_sub_distrib]; ring
    rw [this, Real.exp_sum]
    exact prod_le_prod₀ (fun x _ => (Real.exp_pos _).le) fun x _ => h4 x
  calc ∑ y : Fin N → Ω, (∏ j, μ (y j)) * (if u ≤ ∑ j, g (y j) then 1 else 0)
      ≤ ∑ y : Fin N → Ω, Real.exp (-u) * ∏ j, (μ (y j) * Real.exp (g (y j))) :=
        sum_le_sum fun y _ => h1 y
    _ = Real.exp (-u) * (1 + t / N) ^ N := by rw [← mul_sum, h2]
    _ ≤ Real.exp (-u) * Real.exp t := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ ≤ _ := h5

end WitnessEvents

/-! ### Non-vacuity -/

section Examples

/-- On a one-point ground set, `{X}` is not `3/4`-small: every cover contains `∅` or `X`, of
cost at least `3/4`. -/
theorem not_isPSmall_singleton_univ_fin_one :
    ¬ IsPSmall (3 / 4 : ℝ) ({univ} : Finset (Finset (Fin 1))) := by
  rintro ⟨G, hG, hc⟩
  obtain ⟨S, hS, -⟩ := hG univ (mem_singleton_self _)
  have hcard : S.card ≤ 1 := by simpa using card_le_univ S
  have h1 : (3 / 4 : ℝ) ≤ (3 / 4) ^ S.card := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h | h <;> rw [h] <;> norm_num
  have h2 : (3 / 4 : ℝ) ^ S.card ≤ coverCost (3 / 4) G :=
    single_le_sum (f := fun S : Finset (Fin 1) => (3 / 4 : ℝ) ^ S.card)
      (fun _ _ => by positivity) hS
  linarith

lemma sum_one_singleton_univ_fin_one :
    ∀ S ∈ ({univ} : Finset (Finset (Fin 1))), 1 ≤ ∑ i ∈ S, (fun _ _ => (1 : ℝ≥0)) S i := by
  intro S hS
  rw [mem_singleton.1 hS]
  simp

/-- Non-vacuity of Theorem 1.4 (`selectorMeanBound_1024`): its hypotheses hold for `X = Fin 1`,
`F = {X}`, `λ ≡ 1` and `p = 3/4`. -/
example : (1 : ℝ) / 1024 ≤ ∑ A : Finset (Fin 1),
    muP (3 / 4) A * (famSup {univ} (fun _ _ => (1 : ℝ≥0)) A : ℝ) :=
  selectorMeanBound_1024 (Fin 1) (3 / 4) (by norm_num) (by norm_num) {univ} _
    sum_one_singleton_univ_fin_one not_isPSmall_singleton_univ_fin_one

/-- Non-vacuity of Theorem 1.5 (`selectorRandomSubsetBound_64`), with the same data as for
Theorem 1.4. -/
example : (10 : ℝ) ^ (-11 : ℤ) ≤
    (∑ W ∈ powersetCard (capSize 64 (3 / 4) (Fintype.card (Fin 1))) (univ : Finset (Fin 1)),
        (((({univ} : Finset (Finset (Fin 1)))).sup fun S => ∑ i ∈ S ∩ W,
          (fun _ _ => (1 : ℝ≥0)) S i : ℝ≥0) : ℝ)) /
      (Fintype.card (Fin 1)).choose (capSize 64 (3 / 4) (Fintype.card (Fin 1))) :=
  selectorRandomSubsetBound_64 (Fin 1) (3 / 4) (by norm_num) (by norm_num) {univ} _
    sum_one_singleton_univ_fin_one not_isPSmall_singleton_univ_fin_one

/-- Non-vacuity of Theorem 1.2 (`selectorConjectureBound_2048`): for `X = Fin 1`, `Λ = {1}` and
`p = 1/4096`, the expectation is positive and the family of Theorem 1.2 is nonempty (it is
`{X}`); the theorem shows it is `p`-small. -/
theorem selectorConjecture_example :
    0 < expSup (1 / 4096 : ℝ) ({fun _ => 1} : Finset (Fin 1 → ℝ≥0)) ∧
      (largeSupFamily (1 / 4096 : ℝ) 2048 ({fun _ => 1} : Finset (Fin 1 → ℝ≥0))).Nonempty ∧
      IsPSmall (1 / 4096 : ℝ)
        (largeSupFamily (1 / 4096 : ℝ) 2048 ({fun _ => 1} : Finset (Fin 1 → ℝ≥0))) := by
  have hE : expSup (1 / 4096 : ℝ) ({fun _ => 1} : Finset (Fin 1 → ℝ≥0)) = 1 / 4096 := by
    have h := sum_muP_mul_card (α := Fin 1) (1 / 4096 : ℝ)
    simp only [Fintype.card_fin, Nat.cast_one, one_mul] at h
    have h2 : expSup (1 / 4096 : ℝ) ({fun _ => 1} : Finset (Fin 1 → ℝ≥0)) =
        ∑ B : Finset (Fin 1), muP (1 / 4096) B * (B.card : ℝ) := by
      rw [expSup]
      refine sum_congr rfl fun A _ => ?_
      simp [supSum]
    rw [h2, h]
  have hpos : 0 < expSup (1 / 4096 : ℝ) ({fun _ => 1} : Finset (Fin 1 → ℝ≥0)) := by
    rw [hE]; norm_num
  refine ⟨hpos, ⟨univ, ?_⟩, selectorConjectureBound_2048 (Fin 1) _ (by norm_num) (by norm_num)
    _ hpos⟩
  rw [largeSupFamily, mem_filter, hE]
  refine ⟨mem_univ _, ?_⟩
  simp [supSum]
  norm_num

/-- Non-vacuity of the witness-event bound (`sum_prod_witnessEvent_le`): for `μ = (1/100, 99/100)`
on `Bool`, `N = 1` and `G = 1_{true}`, the hypotheses hold and the bound is `e/100 < 1`. -/
theorem witnessEvent_example :
    ∑ y : Fin 1 → Bool, (∏ j, (fun b : Bool => if b then (1 / 100 : ℝ) else 99 / 100) (y j)) *
        (if witnessLevel (fun b : Bool => if b then (1 / 100 : ℝ) else 99 / 100) 1
            (fun b => if b then 1 else 0) ≤
          ∑ j, witnessFunction (fun b : Bool => if b then (1 / 100 : ℝ) else 99 / 100) 1
            (fun b => if b then 1 else 0) (y j) then 1 else 0) ≤
      Real.exp 1 / 100 ∧ Real.exp 1 / 100 < 1 := by
  refine ⟨?_, ?_⟩
  · refine (sum_prod_witnessEvent_le (μ := fun b : Bool => if b then (1 / 100 : ℝ) else 99 / 100)
      (N := 1) (G := fun b => if b then 1 else 0) (fun b => by split_ifs <;> norm_num)
      (by simp; norm_num) one_pos (fun b hb => by split_ifs <;> norm_num)).trans_eq ?_
    simp
    ring
  · have := Real.exp_one_lt_three
    linarith

/-- The singletons of a `100`-element set are not `1/150`-small: a cover contains `∅` (cost `1`)
or every singleton (cost `100/150 = 2/3`). -/
theorem not_isPSmall_singletons_fin_hundred :
    ¬ IsPSmall (1 / 150 : ℝ) (univ.image fun x : Fin 100 => ({x} : Finset (Fin 100))) := by
  rintro ⟨G, hG, hc⟩
  have hnn : ∀ S ∈ G, (0 : ℝ) ≤ (1 / 150) ^ S.card := fun _ _ => by positivity
  by_cases h0 : (∅ : Finset (Fin 100)) ∈ G
  · have := single_le_sum (f := fun S : Finset (Fin 100) => (1 / 150 : ℝ) ^ S.card) hnn h0
    simp only [card_empty, pow_zero] at this
    unfold coverCost at hc
    linarith
  · have hsub : (univ.image fun x : Fin 100 => ({x} : Finset (Fin 100))) ⊆ G := by
      intro T hT
      obtain ⟨x, -, rfl⟩ := mem_image.1 hT
      obtain ⟨S, hS, hSx⟩ := hG {x} hT
      rcases subset_singleton_iff.1 hSx with rfl | rfl
      · exact absurd hS h0
      · exact hS
    have := sum_le_sum_of_subset_of_nonneg hsub fun S hS _ => hnn S hS
    rw [sum_image fun x _ y _ h => singleton_injective h] at this
    simp only [card_singleton, pow_one, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    unfold coverCost at hc
    norm_num at this
    linarith

lemma one_le_sum_indicator_singletons_fin_hundred :
    ∀ S ∈ (univ.image fun x : Fin 100 => ({x} : Finset (Fin 100))),
      1 ≤ ∑ i ∈ S, (fun S i => if i ∈ S then (1 : ℝ≥0) else 0) S i := by
  intro S hS
  obtain ⟨x, -, rfl⟩ := mem_image.1 hS
  simp

/-- Non-vacuity of Theorem 1.4 along the Key Lemma: `X = Fin 100`, `F` the singletons,
`λ_S = 1_S`, `p = 1/150`. Here `128 p < 1` and `|X| p = 2/3`, so the proof of
`selectorMeanBound_1024` goes through the Key Lemma rather than the trivial case. -/
example : (1 : ℝ) / 1024 ≤ ∑ A : Finset (Fin 100), muP (1 / 150) A *
    (famSup (univ.image fun x : Fin 100 => ({x} : Finset (Fin 100)))
      (fun S i => if i ∈ S then (1 : ℝ≥0) else 0) A : ℝ) :=
  selectorMeanBound_1024 (Fin 100) (1 / 150) (by norm_num) (by norm_num) _ _
    one_le_sum_indicator_singletons_fin_hundred not_isPSmall_singletons_fin_hundred

/-- Non-vacuity of Theorem 1.5 along the Key Lemma, with the same data: the size
`⌊64 · 100 / 150⌋ = 42 < 100` is not capped. -/
example : (10 : ℝ) ^ (-11 : ℤ) ≤
    (∑ W ∈ powersetCard (capSize 64 (1 / 150) (Fintype.card (Fin 100)))
        (univ : Finset (Fin 100)),
        (((univ.image fun x : Fin 100 => ({x} : Finset (Fin 100))).sup fun S =>
          ∑ i ∈ S ∩ W, (fun S i => if i ∈ S then (1 : ℝ≥0) else 0) S i : ℝ≥0) : ℝ)) /
      (Fintype.card (Fin 100)).choose (capSize 64 (1 / 150) (Fintype.card (Fin 100))) :=
  selectorRandomSubsetBound_64 (Fin 100) (1 / 150) (by norm_num) (by norm_num) _ _
    one_le_sum_indicator_singletons_fin_hundred not_isPSmall_singletons_fin_hundred

end Examples

end EmpiricalProcess.SelectorProcess
