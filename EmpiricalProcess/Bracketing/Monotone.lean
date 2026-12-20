/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.GlivenkoCantelli
import EmpiricalProcess.Bracketing.L2Donsker
import Mathlib.Probability.CDF

/-!
# Bracketing numbers of monotone functions

van der Vaart and Wellner (2023), §2.7.3, Theorem 2.7.9 (p. 239): the class `𝓕` of monotone
functions `f : ℝ → [0, 1]` satisfies `log N_[](ε, 𝓕, L_r(Q)) ≤ K (1/ε)` for every probability
measure `Q` on `ℝ` and every `r ≥ 1`, with `K` depending on `r` only (proved in
`EmpiricalProcess.Bracketing.MonotoneGeneral` for all `r ≥ 1`, and with `K = 6` for `r = 1` in
`EmpiricalProcess.Bracketing.MonotoneSharp`; this file has a weaker rate).

## What is proved, and the deviation from the book

**This file proves a weaker rate than the book.** The main bound,
`log_lpBracketingNumber_monotoneUnitClass_le`, is
`log N_[](ε, 𝓕, L_r(Q)) ≤ 16 r ε⁻¹ (1 + log ε⁻¹)` for `0 < ε ≤ 1`,
uniformly in `Q`; the book's bound `K(r) ε⁻¹` has no `log ε⁻¹`. The constant `16 r` is the
library's own. The book's bound `K(r)/ε` is proved for all `r ≥ 1` in
`EmpiricalProcess.Bracketing.MonotoneGeneral`
(`log_lpBracketingNumber_monotoneUnitClass_le_general`) and, with `K = 6`, for `r = 1` in
`MonotoneSharp`.

The proof is not the book's. The book (pp. 239–242) reduces to Lebesgue measure on `[0, 1]`
through the quantile transform `f ∘ Q⁻¹`, and builds left brackets on adaptively refined
dyadic partitions, counted along a tree of partitions; that adaptive construction is one way to
remove the logarithm (`MonotoneGeneral` uses another, an intersection over scales). Here a single
scale is used, directly for `Q`:

* `exists_quantile_grid`: `m − 1` quantiles of `Q` such that every interval avoiding them has
  `Q`-mass `≤ 1/m` (this plays the role of the book's quantile reduction);
* values are discretized at step `δ`: `k = ⌊f/δ⌋`, and on each gap of the grid the bracket is
  `[δ · max k(left grid points), δ · (min k(right grid points) + 1)]` (`stepLower`,
  `stepUpper`). These are analogous to the step functions of the book's left brackets (with
  constant steps `δ`), on a non-adaptive partition;
* `eLpNorm_stepUpper_sub_stepLower_le`: the bracket has `L_r(Q)` size `≤ δ (1 + M m^{-1/r})`,
  since the bracket width counts the levels `i < M` whose "jump cell" contains `x`, each such
  cell is an interval avoiding the grid, and a pointwise count `≤ M` gives `‖·‖_r^r ≤ M^{r−1} ·
  ∫ count`;
* a monotone `k : grid → {0, …, M}` is determined by the sizes of its `M` upper level sets
  (`levelCode`, `levelDecode`), so there are at most `m^M` brackets.

With `δ = ε/4`, `M = ⌈4/ε⌉`, `m = ⌈(4/ε)^r⌉` (the library's choices) this gives
`N_[] ≤ 2 m^M` (`lpBracketingNumber_monotoneUnitClass_le`; the factor `2` covers the
nonincreasing functions by `f ↦ 1 − f`, a form of the book's first reduction), whence the
logarithmic bound. With `m ≈ ε^{-r}` and the crude count `m^M`, this gives `ε⁻¹ log ε⁻¹` for every
`r ≥ 1`. Counting monotone maps exactly (`C(m + M, M)`) removes the logarithm at `r = 1` (done in
`MonotoneSharp`).
For `r > 1`, single-scale step brackets on one fixed quantile grid appear to need `m ≳ ε^{-r}`
and to incur `(r − 1) ε⁻¹ log ε⁻¹` (heuristic); intersecting such brackets over many scales
avoids this (`MonotoneGeneral`). For `ε > 1` the
single bracket `[0, 1]` suffices, so only `ε ≤ 1` is stated.

## Conventions

* `L_r(Q)` brackets (`LpAdmissible`, `lpBracketSize`, `lpBracketingNumber`) are the library's
  generalization of `L2Admissible` (`l2BracketingNumber_eq_lpBracketingNumber`) and `L1Admissible`
  (equivalent for `p = 1`), in the generic framework of `EmpiricalProcess.Bracketing.Defs`:
  measurable endpoints in `L_p`, size `‖u − l‖_{Q,p} < ε`. The exponent is
  `ENNReal.ofReal r`.
* "Monotone" means nondecreasing or nonincreasing (`monotoneUnitClass`), as in the book.
* `Q` is any probability measure on the Borel sets of `ℝ`.

## Consequences (via existing theorems)

* `lpBracketingNumber_monotoneUnitClass_ne_top`: finite bracketing numbers for every `ε > 0`.
* `exists_measurable_majorant_tendsto_monotoneUnitClass`: `𝓕` is Glivenko–Cantelli for any law
  on `ℝ` (Theorem 2.4.1, p. 185).
* `l2BracketingIntegral_monotoneUnitClass_ne_top`: `J_[](1, 𝓕, L₂(Q)) < ∞`, so the formalized
  ingredients of Theorem 2.5.6 in `EmpiricalProcess.Bracketing.L2Donsker` (envelope, total
  boundedness, asymptotic equicontinuity) apply; weak convergence itself is not formalized. The
  weaker rate suffices here, since `√(ε⁻¹ log ε⁻¹)` is integrable at `0`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal

/-! ### Quantile grids -/

section Quantile

variable (Q : Measure ℝ) [IsProbabilityMeasure Q]

/-- The `j/m`-quantile `inf {t : F(t) ≥ j/m}` of `Q` (`F` the cdf). -/
noncomputable def quantileLevel (m j : ℕ) : ℝ :=
  sInf {t | (j : ℝ) / m ≤ cdf Q t}

variable {Q}

omit [IsProbabilityMeasure Q] in
theorem quantileLevel_spec {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    (j : ℝ) / m ≤ cdf Q (quantileLevel Q m j) ∧
      ∀ x, (j : ℝ) / m ≤ cdf Q x → quantileLevel Q m j ≤ x := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpos : (0 : ℝ) < (j : ℝ) / m := div_pos (by exact_mod_cast hj) hm
  have hlt : (j : ℝ) / m < 1 := by
    rw [div_lt_one hm]; exact_mod_cast hjm
  set A := {t | (j : ℝ) / m ≤ cdf Q t} with hA
  have hne : A.Nonempty := by
    obtain ⟨t, ht⟩ := ((tendsto_cdf_atTop Q).eventually (lt_mem_nhds hlt)).exists
    exact ⟨t, ht.le⟩
  have hbdd : BddBelow A := by
    obtain ⟨t, ht⟩ := (Filter.eventually_atBot.1
      ((tendsto_cdf_atBot Q).eventually (gt_mem_nhds hpos)))
    refine ⟨t, fun x hx => ?_⟩
    by_contra hxt
    push Not at hxt
    exact absurd hx (not_le.2 (ht x hxt.le))
  refine ⟨?_, fun x hx => csInf_le hbdd hx⟩
  rw [← (cdf Q).iInf_Ioi_eq]
  refine le_ciInf fun r => ?_
  obtain ⟨a, haA, har⟩ := exists_lt_of_csInf_lt hne r.2
  exact haA.trans (monotone_cdf Q har.le)

/-- A quantile grid. For `m ≥ 1` there is a set `S` of at most `m - 1` points such that every
order-connected set (interval) avoiding `S` has `Q`-measure at most `1/m`. -/
theorem exists_quantile_grid (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset ℝ, S.card ≤ m - 1 ∧
      ∀ I : Set ℝ, I.OrdConnected → (∀ s ∈ S, s ∉ I) → Q I ≤ (m : ℝ≥0∞)⁻¹ := by
  refine ⟨(Finset.Ico 1 m).image (quantileLevel Q m), ?_, fun I hI hIS => ?_⟩
  · exact (card_image_le).trans (by simp)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  by_contra hlt
  push Not at hlt
  have hImeas : MeasurableSet I := hI.measurableSet
  obtain ⟨K, hKI, hK, hKlt⟩ :=
    hImeas.exists_lt_isCompact_of_ne_top (measure_ne_top Q I) hlt
  have hKne : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hKlt
  set x := sInf K
  set y := sSup K
  have hxK : x ∈ K := hK.sInf_mem hKne
  have hyK : y ∈ K := hK.sSup_mem hKne
  have hxy : x ≤ y := csInf_le_csSup hKne hK.bddBelow hK.bddAbove
  have hKsub : K ⊆ Icc x y := fun z hz => ⟨csInf_le hK.bddBelow hz, le_csSup hK.bddAbove hz⟩
  have hIcc : Icc x y ⊆ I := hI.out (hKI hxK) (hKI hyK)
  have hbig : (m : ℝ≥0∞)⁻¹ < Q (Icc x y) := hKlt.trans_le (measure_mono hKsub)
  have hbigR : 1 / (m : ℝ) < Q.real (Icc x y) := by
    rw [measureReal_def, ← ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)]
    rwa [one_div, ENNReal.ofReal_inv_of_pos hmR, ENNReal.ofReal_natCast]
  set a := Q.real (Iio x)
  have hb : cdf Q y = a + Q.real (Icc x y) := by
    have hdis : Disjoint (Iio x) (Icc x y) :=
      Set.disjoint_left.2 fun z hz hz' => (not_le.2 (mem_Iio.1 hz)) hz'.1
    rw [cdf_eq_real, ← Iio_union_Icc_eq_Iic hxy, measureReal_union hdis measurableSet_Icc]
  have ha0 : 0 ≤ a := measureReal_nonneg
  set j := ⌊a * m⌋₊ + 1 with hjdef
  have hj1 : 1 ≤ j := by omega
  have hja : a < (j : ℝ) / m := by
    rw [lt_div_iff₀ hmR, hjdef, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hjb : (j : ℝ) / m < cdf Q y := by
    have h1 : (j : ℝ) / m ≤ a + 1 / m := by
      rw [div_le_iff₀ hmR, add_mul, one_div, inv_mul_cancel₀ hmR.ne', hjdef, Nat.cast_add,
        Nat.cast_one]
      linarith [Nat.floor_le (mul_nonneg ha0 hmR.le)]
    linarith
  have hjm : j < m := by
    have : (j : ℝ) / m < 1 := hjb.trans_le (cdf_le_one Q y)
    rw [div_lt_one hmR] at this
    exact_mod_cast this
  obtain ⟨hspec1, hspec2⟩ := quantileLevel_spec (Q := Q) hj1 hjm
  have hty : quantileLevel Q m j ≤ y := hspec2 y hjb.le
  have htx : x ≤ quantileLevel Q m j := by
    by_contra h
    push Not at h
    have : cdf Q (quantileLevel Q m j) ≤ a := by
      rw [cdf_eq_real]
      exact measureReal_mono (Iic_subset_Iio.2 h)
    linarith
  exact hIS _ (mem_image.2 ⟨j, mem_Ico.2 ⟨hj1, hjm⟩, rfl⟩) (hIcc ⟨htx, hty⟩)

end Quantile

/-! ### Step brackets from a discretization -/

section Steps

variable (S : Finset ℝ) (M : ℕ) (k : ℝ → ℕ)

/-- `max {k s : s ∈ S, s ≤ x}` (`0` if there is no such `s`). -/
noncomputable def stepLo (x : ℝ) : ℕ := (S.filter (· ≤ x)).sup k

/-- `min (M, min {k s : s ∈ S, x ≤ s})`, written as `M - max {M - k s : s ∈ S, x ≤ s}`. -/
noncomputable def stepHi (x : ℝ) : ℕ := M - (S.filter (x ≤ ·)).sup fun s => M - k s

/-- The level cell `{x : k ≤ i on S ∩ (-∞, x] and k > i on S ∩ [x, ∞)}`. -/
def levelCell (i : ℕ) : Set ℝ :=
  {x | (∀ s ∈ S, s ≤ x → k s ≤ i) ∧ ∀ s ∈ S, x ≤ s → i < k s}

theorem monotone_stepLo : Monotone (stepLo S k) := by
  intro x y hxy
  refine Finset.sup_mono fun s hs => ?_
  rw [mem_filter] at hs ⊢
  exact ⟨hs.1, hs.2.trans hxy⟩

theorem monotone_stepHi : Monotone (stepHi S M k) := by
  intro x y hxy
  refine tsub_le_tsub_left (Finset.sup_mono fun s hs => ?_) M
  rw [mem_filter] at hs ⊢
  exact ⟨hs.1, hxy.trans hs.2⟩

theorem stepHi_le (x : ℝ) : stepHi S M k x ≤ M := tsub_le_self

variable {k} in
theorem stepLo_le_self (hk : Monotone k) (x : ℝ) : stepLo S k x ≤ k x :=
  Finset.sup_le fun _ hs => hk (mem_filter.1 hs).2

variable {M k} in
theorem self_le_stepHi (hk : Monotone k) {x : ℝ} (hkM : k x ≤ M) : k x ≤ stepHi S M k x := by
  have : (S.filter (x ≤ ·)).sup (fun s => M - k s) ≤ M - k x :=
    Finset.sup_le fun s hs => tsub_le_tsub_left (hk (mem_filter.1 hs).2) M
  unfold stepHi
  omega

variable {k} in
theorem stepLo_congr {k' : ℝ → ℕ} (h : ∀ s ∈ S, k s = k' s) : stepLo S k = stepLo S k' :=
  funext fun _ => Finset.sup_congr rfl fun s hs => h s (mem_filter.1 hs).1

variable {k} in
theorem stepHi_congr {k' : ℝ → ℕ} (h : ∀ s ∈ S, k s = k' s) :
    stepHi S M k = stepHi S M k' :=
  funext fun _ => by
    unfold stepHi
    rw [Finset.sup_congr rfl fun _ hs => by rw [h _ (mem_filter.1 hs).1]]

theorem levelCell_ordConnected (i : ℕ) : (levelCell S k i).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ⟨fun s hs hsz => hy.1 s hs (hsz.trans hz.2),
    fun s hs hzs => hx.2 s hs (hz.1.trans hzs)⟩⟩

theorem not_mem_levelCell {i : ℕ} {s : ℝ} (hs : s ∈ S) : s ∉ levelCell S k i := fun h =>
  absurd (h.1 s hs le_rfl) (not_le.2 (h.2 s hs le_rfl))

open scoped Classical in
/-- The gap `stepHi - stepLo` at `x` is at most the number of levels `i < M` whose cell
contains `x`. -/
theorem stepHi_sub_stepLo_le (x : ℝ) :
    stepHi S M k x - stepLo S k x ≤ #((range M).filter fun i => x ∈ levelCell S k i) := by
  rw [← Nat.card_Ico]
  refine card_le_card fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  have hiM : i < M := hi.2.trans_le (stepHi_le S M k x)
  rw [mem_filter, Finset.mem_range]
  refine ⟨hiM, fun s hs hsx => ?_, fun s hs hxs => ?_⟩
  · exact (Finset.le_sup (f := k) (mem_filter.2 ⟨hs, hsx⟩)).trans hi.1
  · have h1 : M - k s ≤ (S.filter (x ≤ ·)).sup fun s => M - k s :=
      Finset.le_sup (f := fun s => M - k s) (mem_filter.2 ⟨hs, hxs⟩)
    have h2 : i < M - (S.filter (x ≤ ·)).sup fun s => M - k s := hi.2
    omega

end Steps

/-! ### Encoding a monotone discretization -/

section Code

variable (S : Finset ℝ) (M : ℕ)

/-- The code of `k : ℝ → ℕ`: for each level `i < M`, the number of points `s ∈ S` with
`i < k s`. For monotone `k` these sets are upper sets of `S`, determined by their size. -/
def levelCode (k : ℝ → ℕ) : Fin M → Fin (S.card + 1) :=
  fun i => ⟨#(S.filter fun s => (i : ℕ) < k s), Nat.lt_succ_of_le (card_filter_le _ _)⟩

/-- Decoding: level `i` is counted at `x` when fewer than `c i` points of `S` lie above `x`. -/
noncomputable def levelDecode (c : Fin M → Fin (S.card + 1)) (x : ℝ) : ℕ :=
  #(univ.filter fun i : Fin M => #(S.filter (x < ·)) < (c i : ℕ))

theorem monotone_levelDecode (c : Fin M → Fin (S.card + 1)) : Monotone (levelDecode S M c) := by
  intro x y hxy
  refine card_le_card fun i hi => ?_
  rw [mem_filter] at hi ⊢
  refine ⟨hi.1, lt_of_le_of_lt (card_le_card fun s hs => ?_) hi.2⟩
  rw [mem_filter] at hs ⊢
  exact ⟨hs.1, hxy.trans_lt hs.2⟩

theorem levelDecode_le (c : Fin M → Fin (S.card + 1)) (x : ℝ) : levelDecode S M c x ≤ M :=
  (card_filter_le _ _).trans (by simp)

variable {S} in
/-- For monotone `k` and `s ∈ S`: fewer points of `S` lie strictly above `s` than in the upper
set `{t ∈ S : i < k t}` iff `s` belongs to it. -/
theorem card_filter_lt_iff {k : ℝ → ℕ} (hk : Monotone k) {s : ℝ} (hs : s ∈ S) (i : ℕ) :
    #(S.filter (s < ·)) < #(S.filter fun t => i < k t) ↔ i < k s := by
  constructor
  · intro h
    by_contra hks
    push Not at hks
    refine absurd h (not_lt.2 (card_le_card fun t ht => ?_))
    rw [mem_filter] at ht ⊢
    exact ⟨ht.1, lt_of_not_ge fun hts => absurd (ht.2.trans_le (hk hts)) (not_lt.2 hks)⟩
  · intro h
    refine card_lt_card ⟨fun t ht => ?_, fun hsub => ?_⟩
    · rw [mem_filter] at ht ⊢
      exact ⟨ht.1, h.trans_le (hk ht.2.le)⟩
    · exact lt_irrefl s (mem_filter.1 (hsub (mem_filter.2 ⟨hs, h⟩))).2

variable {S M} in
theorem levelDecode_levelCode {k : ℝ → ℕ} (hk : Monotone k) (hkM : ∀ x, k x ≤ M) {s : ℝ}
    (hs : s ∈ S) : levelDecode S M (levelCode S M k) s = k s := by
  unfold levelDecode levelCode
  simp only [card_filter_lt_iff hk hs]
  rw [Fin.card_filter_val_lt, min_eq_right (hkM s)]

end Code

/-! ### Size of the step brackets -/

section Size

variable {Q : Measure ℝ} [IsProbabilityMeasure Q]

/-- The lower step bracket `δ · stepLo`. -/
noncomputable def stepLower (δ : ℝ) (S : Finset ℝ) (k : ℝ → ℕ) : ℝ → ℝ :=
  fun x => δ * stepLo S k x

/-- The upper step bracket `δ · (stepHi + 1)`. -/
noncomputable def stepUpper (δ : ℝ) (S : Finset ℝ) (M : ℕ) (k : ℝ → ℕ) : ℝ → ℝ :=
  fun x => δ * (stepHi S M k x + 1)

theorem monotone_stepLower {δ : ℝ} (hδ : 0 ≤ δ) (S : Finset ℝ) (k : ℝ → ℕ) :
    Monotone (stepLower δ S k) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (by exact_mod_cast monotone_stepLo S k h) hδ

theorem monotone_stepUpper {δ : ℝ} (hδ : 0 ≤ δ) (S : Finset ℝ) (M : ℕ) (k : ℝ → ℕ) :
    Monotone (stepUpper δ S M k) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (by gcongr; exact_mod_cast monotone_stepHi S M k h) hδ

omit [IsProbabilityMeasure Q] in
open scoped Classical in
/-- `∫ #{i < M : x ∈ cellᵢ} dQ(x) ≤ M η` when every interval avoiding `S` has mass `≤ η`. -/
theorem lintegral_card_levelCell_le (S : Finset ℝ) (M : ℕ) (k : ℝ → ℕ) {η : ℝ≥0∞}
    (hS : ∀ I : Set ℝ, I.OrdConnected → (∀ s ∈ S, s ∉ I) → Q I ≤ η) :
    ∫⁻ x, (#((range M).filter fun i => x ∈ levelCell S k i) : ℝ≥0∞) ∂Q ≤ M * η := by
  have hmeas : ∀ i, MeasurableSet (levelCell S k i) :=
    fun i => (levelCell_ordConnected S k i).measurableSet
  have heq : ∀ x, (#((range M).filter fun i => x ∈ levelCell S k i) : ℝ≥0∞) =
      ∑ i ∈ range M, (levelCell S k i).indicator 1 x := by
    intro x
    rw [card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ levelCell S k i <;> simp [hx]
  simp_rw [heq]
  rw [lintegral_finsetSum (f := fun i x => (levelCell S k i).indicator 1 x) _
    fun i _ => measurable_const.indicator (hmeas i)]
  calc ∑ i ∈ range M, ∫⁻ x, (levelCell S k i).indicator 1 x ∂Q
      = ∑ i ∈ range M, Q (levelCell S k i) :=
        Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hmeas i)
    _ ≤ ∑ _i ∈ range M, η :=
        Finset.sum_le_sum fun i _ => hS _ (levelCell_ordConnected S k i)
          fun s hs => not_mem_levelCell S k hs
    _ = M * η := by rw [sum_const, card_range, nsmul_eq_mul]

open scoped Classical in
/-- **Size of a step bracket.** If every interval avoiding `S` has `Q`-mass at most `η`, and
`k` is monotone with values in `[0, M]`, then
`‖δ (stepHi + 1) − δ stepLo‖_{Q,r} ≤ δ (1 + M η^{1/r})`. -/
theorem eLpNorm_stepUpper_sub_stepLower_le {S : Finset ℝ} {M : ℕ} {k : ℝ → ℕ} {r δ : ℝ}
    {η : ℝ≥0∞} (hr : 1 ≤ r) (hδ : 0 ≤ δ) (hM : 0 < M) (hk : Monotone k)
    (hkM : ∀ x, k x ≤ M)
    (hS : ∀ I : Set ℝ, I.OrdConnected → (∀ s ∈ S, s ∉ I) → Q I ≤ η) :
    eLpNorm (stepUpper δ S M k - stepLower δ S k) (ENNReal.ofReal r) Q ≤
      ENNReal.ofReal δ * (1 + M * η ^ (1 / r)) := by
  set c : ℝ → ℕ := fun x => #((range M).filter fun i => x ∈ levelCell S k i) with hcdef
  have hp0 : ENNReal.ofReal r ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
  have hpt : ∀ x, ‖(stepUpper δ S M k - stepLower δ S k) x‖ ≤ δ + δ * (c x : ℝ) := by
    intro x
    have h1 := stepLo_le_self S hk x
    have h2 := self_le_stepHi S hk (hkM x)
    have h3 := stepHi_sub_stepLo_le S M k x
    have h4 : ((stepHi S M k x : ℝ) - stepLo S k x) ≤ c x := by
      rw [← Nat.cast_sub (h1.trans h2)]; exact_mod_cast h3
    have h5 : (stepLo S k x : ℝ) ≤ stepHi S M k x := by exact_mod_cast h1.trans h2
    simp only [Pi.sub_apply, stepUpper, stepLower]
    rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
    nlinarith
  have hmU : AEStronglyMeasurable (stepUpper δ S M k - stepLower δ S k) Q :=
    ((monotone_stepUpper hδ S M k).measurable.sub
      (monotone_stepLower hδ S k).measurable).aestronglyMeasurable
  have hcm : Measurable fun x => (c x : ℝ) := by
    have : (fun x => (c x : ℝ)) =
        fun x => ∑ i ∈ range M, (levelCell S k i).indicator (1 : ℝ → ℝ) x := by
      funext x
      simp only [hcdef, card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : x ∈ levelCell S k i <;> simp [hx]
    rw [this]
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.indicator (levelCell_ordConnected S k i).measurableSet
  have hc : eLpNorm (fun x => (c x : ℝ)) (ENNReal.ofReal r) Q ≤ M * η ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
        hcm.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by linarith)]
    have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
    have hpt2 : ∀ x, ‖(c x : ℝ)‖ₑ ^ r ≤ (M : ℝ≥0∞) ^ (r - 1) * c x := by
      intro x
      have hn : ‖(c x : ℝ)‖ₑ = (c x : ℝ≥0∞) := by simp
      rw [hn]
      have hcM : (c x : ℝ≥0∞) ≤ M := by
        exact_mod_cast (card_filter_le _ _).trans (card_range M).le
      rcases eq_or_ne (c x : ℝ≥0∞) 0 with h0 | h0
      · rw [h0, ENNReal.zero_rpow_of_pos (by linarith)]; exact zero_le
      · calc (c x : ℝ≥0∞) ^ r = (c x : ℝ≥0∞) ^ (r - 1 + 1) := by ring_nf
          _ = (c x : ℝ≥0∞) ^ (r - 1) * c x := by
            rw [ENNReal.rpow_add _ _ h0 (ENNReal.natCast_ne_top _), ENNReal.rpow_one]
          _ ≤ (M : ℝ≥0∞) ^ (r - 1) * c x := by gcongr
    have hint : ∫⁻ x, ‖(c x : ℝ)‖ₑ ^ r ∂Q ≤ (M : ℝ≥0∞) ^ (r - 1) * (M * η) := by
      calc ∫⁻ x, ‖(c x : ℝ)‖ₑ ^ r ∂Q ≤ ∫⁻ x, (M : ℝ≥0∞) ^ (r - 1) * c x ∂Q :=
            lintegral_mono hpt2
        _ = (M : ℝ≥0∞) ^ (r - 1) * ∫⁻ x, (c x : ℝ≥0∞) ∂Q :=
            lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _))
        _ ≤ (M : ℝ≥0∞) ^ (r - 1) * (M * η) := by
            gcongr
            exact lintegral_card_levelCell_le S M k hS
    have hMr : (M : ℝ≥0∞) ^ (r - 1) * M = (M : ℝ≥0∞) ^ r := by
      calc (M : ℝ≥0∞) ^ (r - 1) * M = (M : ℝ≥0∞) ^ (r - 1 + 1) := by
            rw [ENNReal.rpow_add _ _ hM0 (ENNReal.natCast_ne_top _), ENNReal.rpow_one]
        _ = (M : ℝ≥0∞) ^ r := by ring_nf
    calc (∫⁻ x, ‖(c x : ℝ)‖ₑ ^ r ∂Q) ^ (1 / r)
        ≤ ((M : ℝ≥0∞) ^ (r - 1) * (M * η)) ^ (1 / r) :=
          ENNReal.rpow_le_rpow hint (by positivity)
      _ = M * η ^ (1 / r) := by
          rw [← mul_assoc, hMr, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
            ENNReal.rpow_rpow_inv (by linarith)]
  calc eLpNorm (stepUpper δ S M k - stepLower δ S k) (ENNReal.ofReal r) Q
      ≤ eLpNorm (fun x => δ + δ * (c x : ℝ)) (ENNReal.ofReal r) Q := eLpNorm_mono_real hmU hpt
    _ = eLpNorm ((fun _ => δ) + δ • fun x => (c x : ℝ)) (ENNReal.ofReal r) Q := rfl
    _ ≤ eLpNorm (fun _ => δ) (ENNReal.ofReal r) Q +
          eLpNorm (δ • fun x => (c x : ℝ)) (ENNReal.ofReal r) Q :=
        eLpNorm_add_le (ENNReal.one_le_ofReal.2 hr)
    _ = ENNReal.ofReal δ +
          ENNReal.ofReal δ * eLpNorm (fun x => (c x : ℝ)) (ENNReal.ofReal r) Q := by
        rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero Q), eLpNorm_const_smul,
          measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal hδ]
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ * (M * η ^ (1 / r)) := by gcongr
    _ = ENNReal.ofReal δ * (1 + M * η ^ (1 / r)) := by ring

end Size

/-! ### `L_p(P)` brackets -/

section Lp

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `L_p(P)` brackets have measurable endpoints of finite homogeneous seminorm.
This also specifies the convention at exponent zero for infinite measures.
For `p = 2` this is `L2Admissible`; for
`p = 1` it is equivalent to `L1Admissible` (`l1BracketingNumber_eq_lpBracketingNumber`). -/
def LpAdmissible (P : Measure 𝒳) (p : ℝ≥0∞) (l u : 𝒳 → ℝ) : Prop :=
  Measurable l ∧ Measurable u ∧ eLpNorm l p P < ∞ ∧ eLpNorm u p P < ∞

/-- Bracket size `‖u − l‖_{P,p}`. -/
noncomputable def lpBracketSize (P : Measure 𝒳) (p : ℝ≥0∞) (l u : 𝒳 → ℝ) : ℝ≥0∞ :=
  eLpNorm (u - l) p P

/-- `N_[](ε, 𝓕, L_p(P))` (Definition 2.1.6, p. 132). -/
noncomputable def lpBracketingNumber (P : Measure 𝒳) (p : ℝ≥0∞) (ε : ℝ≥0∞)
    (F : Set (𝒳 → ℝ)) : ℕ∞ :=
  bracketingNumber (LpAdmissible P p) (lpBracketSize P p) ε F

theorem l2BracketingNumber_eq_lpBracketingNumber (P : Measure 𝒳) (ε : ℝ≥0∞)
    (F : Set (𝒳 → ℝ)) : l2BracketingNumber P ε F = lpBracketingNumber P 2 ε F := by
  have h : L2Admissible P = LpAdmissible P 2 := by
    funext l u
    simp only [L2Admissible, LpAdmissible, memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  unfold l2BracketingNumber lpBracketingNumber
  rw [h]
  rfl

theorem l1BracketingNumber_eq_lpBracketingNumber (P : Measure 𝒳) (ε : ℝ≥0∞)
    (F : Set (𝒳 → ℝ)) : l1BracketingNumber P ε F = lpBracketingNumber P 1 ε F := by
  have h : L1Admissible P = LpAdmissible P 1 := by
    funext l u
    simp only [L1Admissible, LpAdmissible, ← memLp_iff_eLpNorm_of_ne_zero one_ne_zero,
      memLp_one_iff_integrable]
  unfold l1BracketingNumber lpBracketingNumber
  rw [h]
  rfl

end Lp

/-! ### Toward Theorem 2.7.9 (weaker rate) -/

/-- The class of monotone (nondecreasing or nonincreasing) functions `ℝ → [0, 1]` of
Theorem 2.7.9 (p. 239). -/
def monotoneUnitClass : Set (ℝ → ℝ) :=
  {f | (Monotone f ∨ Antitone f) ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1}

/-- The nondecreasing members of `monotoneUnitClass`. -/
def increasingUnitClass : Set (ℝ → ℝ) :=
  {f | Monotone f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1}

section Main

variable {Q : Measure ℝ} [IsProbabilityMeasure Q]

theorem stepLo_le_of_le {S : Finset ℝ} {M : ℕ} {k : ℝ → ℕ} (hkM : ∀ x, k x ≤ M) (x : ℝ) :
    stepLo S k x ≤ M :=
  Finset.sup_le fun s _ => hkM s

/-- Step brackets built from a monotone `k ≤ M` are admissible `L_p(Q)` brackets with
`l ≤ u`. -/
theorem stepBracket_admissible {S : Finset ℝ} {M : ℕ} {k : ℝ → ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hk : Monotone k) (hkM : ∀ x, k x ≤ M) (p : ℝ≥0∞) :
    LpAdmissible Q p (stepLower δ S k) (stepUpper δ S M k) ∧
      stepLower δ S k ≤ stepUpper δ S M k := by
  have hmL := (monotone_stepLower hδ S k).measurable
  have hmU := (monotone_stepUpper hδ S M k).measurable
  simp only [LpAdmissible, ← memLp_iff_eLpNorm_of_isFiniteMeasure]
  refine ⟨⟨hmL, hmU, MemLp.of_bound hmL.aestronglyMeasurable (δ * M)
    (Eventually.of_forall fun x => ?_), MemLp.of_bound hmU.aestronglyMeasurable (δ * (M + 1))
    (Eventually.of_forall fun x => ?_)⟩, fun x => ?_⟩
  · have h : (stepLo S k x : ℝ) ≤ M := by exact_mod_cast stepLo_le_of_le hkM x
    rw [Real.norm_eq_abs, stepLower, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h hδ
  · have h : (stepHi S M k x : ℝ) ≤ M := by exact_mod_cast stepHi_le S M k x
    rw [Real.norm_eq_abs, stepUpper, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ
  · have h : (stepLo S k x : ℝ) ≤ stepHi S M k x + 1 := by
      have := (stepLo_le_self S hk x).trans (self_le_stepHi S hk (hkM x))
      have : (stepLo S k x : ℝ) ≤ stepHi S M k x := by exact_mod_cast this
      linarith
    exact mul_le_mul_of_nonneg_left h hδ

/-- The arithmetic of the constants: with `δ = ε/4`, `M = ⌈4/ε⌉`, `m = ⌈(4/ε)^r⌉`,
`δ (1 + M m^{-1/r}) < ε`. -/
theorem stepBracket_size_lt {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ENNReal.ofReal (ε / 4) *
        (1 + (⌈4 / ε⌉₊ : ℝ≥0∞) * ((⌈(4 / ε) ^ r⌉₊ : ℕ) : ℝ≥0∞)⁻¹ ^ (1 / r)) <
      ENNReal.ofReal ε := by
  set m := ⌈(4 / ε) ^ r⌉₊ with hmdef
  set M := ⌈4 / ε⌉₊ with hMdef
  have hr0 : 0 < r := by linarith
  have h4e : 0 < 4 / ε := by positivity
  have hmR : (4 / ε) ^ r ≤ m := Nat.le_ceil _
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (Real.rpow_pos_of_pos h4e r) hmR
  have heta : ((m : ℝ≥0∞))⁻¹ ^ (1 / r) ≤ ENNReal.ofReal (ε / 4) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hmpos,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (m : ℝ)⁻¹ ≤ (ε / 4) ^ r := by
      rw [show ε / 4 = (4 / ε)⁻¹ by rw [inv_div], Real.inv_rpow h4e.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h4e r) hmR
    calc ((m : ℝ)⁻¹) ^ (1 / r) ≤ ((ε / 4) ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = ε / 4 := by rw [one_div, Real.rpow_rpow_inv (by positivity) hr0.ne']
  have hM : (M : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one h4e.le
  have hMe : (M : ℝ) * ε < 4 + ε := by
    have := mul_lt_mul_of_pos_right hM hε
    rwa [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at this
  calc ENNReal.ofReal (ε / 4) * (1 + (M : ℝ≥0∞) * ((m : ℝ≥0∞))⁻¹ ^ (1 / r))
      ≤ ENNReal.ofReal (ε / 4) * (1 + (M : ℝ≥0∞) * ENNReal.ofReal (ε / 4)) := by gcongr
    _ = ENNReal.ofReal (ε / 4 * (1 + M * (ε / 4))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ < ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_lt_ofReal_iff hε]
        nlinarith

/-- **Single-scale count for nondecreasing functions** (toward Theorem 2.7.9; weaker than the
book): for every probability measure
`Q` on `ℝ`, `r ≥ 1` and `0 < ε ≤ 1`, the nondecreasing functions `ℝ → [0, 1]` satisfy
`N_[](ε, ·, L_r(Q)) ≤ m^M` with `M = ⌈4/ε⌉` and `m = ⌈(4/ε)^r⌉`. -/
theorem lpBracketingNumber_increasing_le {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) increasingUnitClass ≤
      ((⌈(4 / ε) ^ r⌉₊ ^ ⌈4 / ε⌉₊ : ℕ) : ℕ∞) := by
  set m := ⌈(4 / ε) ^ r⌉₊ with hmdef
  set M := ⌈4 / ε⌉₊ with hMdef
  set δ := ε / 4 with hδdef
  have hδ : 0 < δ := by positivity
  have h4e : 0 < 4 / ε := by positivity
  have hm : 0 < m := Nat.ceil_pos.2 (Real.rpow_pos_of_pos h4e r)
  have hM : 0 < M := Nat.ceil_pos.2 h4e
  obtain ⟨S, hScard, hS⟩ := exists_quantile_grid (Q := Q) m hm
  set e : (Fin M → Fin (S.card + 1)) ≃ Fin ((S.card + 1) ^ M) := finFunctionFinEquiv
  set b : Fin ((S.card + 1) ^ M) → (ℝ → ℝ) × (ℝ → ℝ) := fun j =>
    (stepLower δ S (levelDecode S M (e.symm j)), stepUpper δ S M (levelDecode S M (e.symm j)))
  have hcover : IsBracketCover (LpAdmissible Q (ENNReal.ofReal r))
      (lpBracketSize Q (ENNReal.ofReal r)) (ENNReal.ofReal ε) increasingUnitClass b := by
    refine ⟨fun j => ?_, fun f hf => ?_⟩
    · have hk := monotone_levelDecode S M (e.symm j)
      have hkM := levelDecode_le S M (e.symm j)
      obtain ⟨hadm, hle⟩ := stepBracket_admissible (Q := Q) hδ.le hk hkM (ENNReal.ofReal r)
      refine ⟨hadm, hle, ?_⟩
      exact (eLpNorm_stepUpper_sub_stepLower_le hr hδ.le hM hk hkM hS).trans_lt
        (stepBracket_size_lt hr hε hε1)
    · obtain ⟨hfm, hf01⟩ := hf
      set kf : ℝ → ℕ := fun x => ⌊f x / δ⌋₊ with hkfdef
      have hkf : Monotone kf := fun x y h => Nat.floor_mono (div_le_div_of_nonneg_right (hfm h)
        hδ.le)
      have hkfM : ∀ x, kf x ≤ M := by
        intro x
        refine (Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _)
        rw [hδdef, div_div_eq_mul_div, div_le_div_iff_of_pos_right hε]
        linarith [(hf01 x).2]
      have hagree : ∀ s ∈ S, levelDecode S M (levelCode S M kf) s = kf s :=
        fun s hs => levelDecode_levelCode hkf hkfM hs
      refine ⟨e (levelCode S M kf), fun x => ?_, fun x => ?_⟩
      · simp only [b, Equiv.symm_apply_apply, stepLo_congr S hagree, stepLower]
        have h1 : (stepLo S kf x : ℝ) ≤ kf x := by exact_mod_cast stepLo_le_self S hkf x
        have h2 : (kf x : ℝ) ≤ f x / δ := Nat.floor_le (div_nonneg (hf01 x).1 hδ.le)
        calc δ * (stepLo S kf x : ℝ) ≤ δ * (f x / δ) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) hδ.le
          _ = f x := by field_simp
      · simp only [b, Equiv.symm_apply_apply, stepHi_congr S M hagree, stepUpper]
        have h1 : (kf x : ℝ) ≤ stepHi S M kf x := by
          exact_mod_cast self_le_stepHi S hkf (hkfM x)
        have h2 : f x / δ < kf x + 1 := Nat.lt_floor_add_one _
        calc f x = δ * (f x / δ) := by field_simp
          _ ≤ δ * (stepHi S M kf x + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  calc lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) increasingUnitClass
      ≤ (((S.card + 1) ^ M : ℕ) : ℕ∞) := iInf₂_le _ ⟨b, hcover⟩
    _ ≤ ((m ^ M : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.pow_le_pow_left (by omega) M

/-- Reflection `f ↦ 1 − f`: a cover of the nondecreasing class by `n` brackets yields a cover of
the full monotone class by `n + n` brackets (the book's first reduction, p. 239). -/
theorem isBracketCover_monotoneUnitClass {p : ℝ≥0∞} {ε : ℝ≥0∞} {n : ℕ}
    {b : Fin n → (ℝ → ℝ) × (ℝ → ℝ)}
    (hb : IsBracketCover (LpAdmissible Q p) (lpBracketSize Q p) ε increasingUnitClass b) :
    IsBracketCover (LpAdmissible Q p) (lpBracketSize Q p) ε monotoneUnitClass
      (Fin.append b fun j => (fun x => 1 - (b j).2 x, fun x => 1 - (b j).1 x)) := by
  refine ⟨fun j => ?_, fun f hf => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact hb.1 i
    · rw [Fin.append_right]
      have hi := hb.1 i
      simp only [LpAdmissible, ← memLp_iff_eLpNorm_of_isFiniteMeasure] at hi ⊢
      obtain ⟨⟨hlm, hum, hlL, huL⟩, hle, hsz⟩ := hi
      refine ⟨⟨measurable_const.sub hum, measurable_const.sub hlm, (memLp_const 1).sub huL,
        (memLp_const 1).sub hlL⟩, fun x => by simp only; linarith [hle x], ?_⟩
      have : ((fun x => 1 - (b i).1 x) - fun x => 1 - (b i).2 x) = (b i).2 - (b i).1 := by
        funext x; simp only [Pi.sub_apply]; ring
      simpa only [lpBracketSize, this] using hsz
  · obtain ⟨hmono | hanti, hf01⟩ := hf
    · obtain ⟨i, hl, hu⟩ := hb.2 f ⟨hmono, hf01⟩
      exact ⟨Fin.castAdd n i, by rw [Fin.append_left]; exact hl, by
        rw [Fin.append_left]; exact hu⟩
    · have hg : (fun x => 1 - f x) ∈ increasingUnitClass :=
        ⟨fun x y h => by simp only; linarith [hanti h], fun x =>
          ⟨by linarith [(hf01 x).2], by linarith [(hf01 x).1]⟩⟩
      obtain ⟨i, hl, hu⟩ := hb.2 _ hg
      refine ⟨Fin.natAdd n i, ?_, ?_⟩ <;> rw [Fin.append_right] <;> intro x <;> simp only
      · linarith [hu x]
      · linarith [hl x]

/-- **Single-scale bracket count** (implies a weaker form of Theorem 2.7.9, with an extra
`log ε⁻¹`): for every probability measure `Q` on `ℝ`, `r ≥ 1` and
`0 < ε ≤ 1`, the monotone functions `ℝ → [0, 1]` satisfy `N_[](ε, ·, L_r(Q)) ≤ 2 m^M` with
`M = ⌈4/ε⌉` and `m = ⌈(4/ε)^r⌉`. -/
theorem lpBracketingNumber_monotoneUnitClass_le {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) monotoneUnitClass ≤
      ((2 * ⌈(4 / ε) ^ r⌉₊ ^ ⌈4 / ε⌉₊ : ℕ) : ℕ∞) := by
  have hle := lpBracketingNumber_increasing_le (Q := Q) hr hε hε1
  have hne : lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) increasingUnitClass ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top hne
  set n := (lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) increasingUnitClass).toNat
  have hn : n ≤ ⌈(4 / ε) ^ r⌉₊ ^ ⌈4 / ε⌉₊ := by
    have := ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)
    rwa [ENat.toNat_natCast] at this
  calc lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) monotoneUnitClass
      ≤ ((n + n : ℕ) : ℕ∞) := iInf₂_le _ ⟨_, isBracketCover_monotoneUnitClass hb⟩
    _ ≤ _ := by exact_mod_cast (by omega : n + n ≤ 2 * ⌈(4 / ε) ^ r⌉₊ ^ ⌈4 / ε⌉₊)

/-- **Theorem 2.7.9 (weaker rate)**: for every probability measure `Q` on `ℝ`, `r ≥ 1` and
`0 < ε ≤ 1`, `log N_[](ε, 𝓕, L_r(Q)) ≤ 16 r ε⁻¹ (1 + log ε⁻¹)` for the class `𝓕` of monotone
functions `ℝ → [0, 1]`. The book's bound is `K(r) ε⁻¹`; this one carries an extra
`log ε⁻¹`. -/
theorem log_lpBracketingNumber_monotoneUnitClass_le {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) monotoneUnitClass ≠ ⊤ ∧
      Real.log (lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε)
        monotoneUnitClass).toNat ≤ 16 * r * ε⁻¹ * (1 + Real.log ε⁻¹) := by
  have hle := lpBracketingNumber_monotoneUnitClass_le (Q := Q) hr hε hε1
  set N := lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) monotoneUnitClass
  set m := ⌈(4 / ε) ^ r⌉₊ with hmdef
  set M := ⌈4 / ε⌉₊ with hMdef
  have hne : N ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  refine ⟨hne, ?_⟩
  have hn : N.toNat ≤ 2 * m ^ M := by
    have := ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)
    rwa [ENat.toNat_natCast] at this
  set u := ε⁻¹ with hudef
  have hu1 : 1 ≤ u := one_le_inv_iff₀.2 ⟨hε, hε1⟩
  have hu0 : 0 < u := by positivity
  set L := Real.log u with hLdef
  have hL : 0 ≤ L := Real.log_nonneg hu1
  have hr0 : 0 ≤ r := by linarith
  have h4e : 4 / ε = 4 * u := by rw [hudef, div_eq_mul_inv]
  have h4e1 : 1 ≤ 4 / ε := by rw [h4e]; linarith
  have hpow1 : 1 ≤ (4 / ε) ^ r := Real.one_le_rpow h4e1 hr0
  have hm1 : (1 : ℝ) ≤ m := hpow1.trans (Nat.le_ceil _)
  have hm2 : (m : ℝ) ≤ 2 * (4 / ε) ^ r := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (4 / ε) ^ r by positivity)
    linarith
  have hl2 := Real.log_two_lt_d9
  have hl20 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogm : Real.log m ≤ Real.log 2 + r * (2 * Real.log 2 + L) := by
    calc Real.log m ≤ Real.log (2 * (4 / ε) ^ r) := Real.log_le_log (by linarith) hm2
      _ = Real.log 2 + r * (2 * Real.log 2 + L) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity), h4e,
          Real.log_mul (by norm_num) hu0.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hM : (M : ℝ) ≤ 5 * u := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 / ε by positivity)
    rw [h4e] at this
    have : (M : ℝ) < 4 * u + 1 := this
    linarith
  have hlogN : Real.log N.toNat ≤ Real.log 2 + M * Real.log m := by
    rcases Nat.eq_zero_or_pos N.toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    calc Real.log N.toNat ≤ Real.log ((2 * m ^ M : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)
      _ = Real.log 2 + M * Real.log m := by
          have hm0 : (m : ℝ) ≠ 0 := by linarith
          push_cast
          rw [Real.log_mul (by norm_num) (pow_ne_zero _ hm0), Real.log_pow]
  calc Real.log N.toNat ≤ Real.log 2 + M * Real.log m := hlogN
    _ ≤ Real.log 2 + 5 * u * (Real.log 2 + r * (2 * Real.log 2 + L)) := by
        gcongr
    _ ≤ 16 * r * u * (1 + L) := by
        have h1 : 1 ≤ r * u := one_le_mul_of_one_le_of_one_le hr hu1
        have h2 : 0 ≤ r * u * L := by positivity
        have h3 : u ≤ r * u := le_mul_of_one_le_left hu0.le hr
        nlinarith

/-- Finiteness for every radius: `N_[](ε, 𝓕, L_r(Q)) < ∞` for all `ε > 0`, `r ≥ 1`. -/
theorem lpBracketingNumber_monotoneUnitClass_ne_top {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) :
    lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) monotoneUnitClass ≠ ⊤ :=
  ne_top_of_le_ne_top (log_lpBracketingNumber_monotoneUnitClass_le (Q := Q) hr
      (lt_min hε one_pos) (min_le_right _ _)).1
    (bracketingNumber_antitone_radius (ENNReal.ofReal_le_ofReal (min_le_left _ _)))

/-- The `L₂(Q)` bracketing integral of the monotone class is finite:
`J_[](1, 𝓕, L₂(Q)) < ∞`, the condition of Theorem 2.5.6 (p. 194). It follows from
`log N_[](ε) ≤ 32 ε⁻¹ (1 + log ε⁻¹) ≤ 99 ε^{-3/2}` on `(0, 1]`. -/
theorem l2BracketingIntegral_monotoneUnitClass_ne_top :
    l2BracketingIntegral Q 1 monotoneUnitClass ≠ ⊤ := by
  have hb : ∀ ε ∈ Ioc (0 : ℝ) 1,
      entropyIntegrand (l2BracketingNumber Q (ENNReal.ofReal ε) monotoneUnitClass) ≤
        ENNReal.ofReal (10 * ε ^ (-(3 / 4 : ℝ))) := by
    intro ε ⟨hε, hε1⟩
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    obtain ⟨hne, hlog⟩ := log_lpBracketingNumber_monotoneUnitClass_le (Q := Q)
      (by norm_num : (1 : ℝ) ≤ 2) hε hε1
    rw [l2BracketingNumber_eq_lpBracketingNumber, h2]
    simp only [entropyIntegrand, hne, ite_false]
    refine ENNReal.ofReal_le_ofReal ?_
    set n := (lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε) monotoneUnitClass).toNat
    set u := ε⁻¹ with hudef
    have hu1 : 1 ≤ u := one_le_inv_iff₀.2 ⟨hε, hε1⟩
    have hu0 : 0 ≤ u := by linarith
    set v := u ^ (1 / 4 : ℝ) with hvdef
    have hv1 : 1 ≤ v := Real.one_le_rpow hu1 (by norm_num)
    have hvpow : ∀ k : ℕ, v ^ k = u ^ ((k : ℝ) / 4) := by
      intro k
      rw [hvdef, ← Real.rpow_natCast, ← Real.rpow_mul hu0]
      ring_nf
    have hv4 : u = v ^ 4 := by rw [hvpow]; norm_num
    have hv2 : u ^ (1 / 2 : ℝ) = v ^ 2 := by rw [hvpow]; norm_num
    have hv3 : ε ^ (-(3 / 4 : ℝ)) = v ^ 3 := by
      rw [hvpow, Real.rpow_neg hε.le, ← Real.inv_rpow hε.le, hudef]; norm_num
    have hlogu : Real.log u ≤ 2 * v ^ 2 := by
      have := Real.log_le_rpow_div hu0 (by norm_num : (0 : ℝ) < 1 / 2)
      rw [hv2] at this
      linarith
    have hkey : 1 + Real.log n ≤ (10 * v ^ 3) ^ 2 := by
      have h46 : v ^ 4 ≤ v ^ 6 := pow_le_pow_right₀ hv1 (by norm_num)
      have h06 : 1 ≤ v ^ 6 := one_le_pow₀ hv1
      have : Real.log n ≤ 16 * 2 * u * (1 + Real.log u) := hlog
      rw [hv4] at this
      have hlogu' : Real.log (v ^ 4) ≤ 2 * v ^ 2 := hv4 ▸ hlogu
      nlinarith [pow_pos (by linarith : (0 : ℝ) < v) 4]
    rw [hv3]
    calc Real.sqrt (1 + Real.log n) ≤ Real.sqrt ((10 * v ^ 3) ^ 2) := Real.sqrt_le_sqrt hkey
      _ = 10 * v ^ 3 := Real.sqrt_sq (by positivity)
  have hint : IntegrableOn (fun ε : ℝ => 10 * ε ^ (-(3 / 4 : ℝ))) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 10)
  refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne ?_
  exact setLIntegral_mono' measurableSet_Ioc hb

end Main

/-! ### Consequences -/

/-- **The monotone class is Glivenko–Cantelli** (via Theorem 2.4.1, p. 185): for an identically
distributed, pairwise independent (weaker than i.i.d.) real sample with law `P`, there are
measurable `Δₙ ≥ ‖ℙₙ − P‖_𝓕` with `Δₙ → 0` almost surely,
for `𝓕` the monotone functions `ℝ → [0, 1]`. -/
theorem exists_measurable_majorant_tendsto_monotoneUnitClass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (⨆ f ∈ monotoneUnitClass, ENNReal.ofReal |empDev (μ.map (X 0)) X n f ω|) ≤
        Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  refine exists_measurable_majorant_tendsto_of_l1Bracketing μ X hX hind hid
    (fun f hf => hf.1.elim (fun h => h.measurable) fun h => h.measurable) fun ε hε => ?_
  rw [l1BracketingNumber_eq_lpBracketingNumber, ← ENNReal.ofReal_one]
  exact lpBracketingNumber_monotoneUnitClass_ne_top le_rfl hε

end EmpiricalProcess
