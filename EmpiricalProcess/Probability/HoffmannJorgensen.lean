/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Ottaviani, Lévy, and Hoffmann-Jørgensen inequalities

This file formalizes the inequalities for sums of independent processes of van der Vaart and
Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §A.1 "Inequalities"
(pp. 595–598), which §2.3.2 uses (Lemma 2.3.9 applies Lévy's inequality A.1.2, p. 177;
Lemma 2.3.11 applies Hoffmann-Jørgensen's inequality A.1.5, p. 178 (2.3.11 uses the mean-zero
case with `p = 1`; it is in `EmpiricalProcess.Symmetrization.HoffmannJorgensenApps`, derived
through symmetrization and `hoffmannJorgensen_moment_symm`); Lemma 2.3.9's use of Lévy's second form
matches `levy_maxTerm` for a countable class):

* Proposition A.1.1 (Ottaviani's inequality, p. 595): `ottaviani`, `ottaviani_div`;
* Proposition A.1.2 (Lévy's inequalities, p. 596): `levy_maxSum`, `levy_maxTerm`, and the
  reversed form used in the proof of A.1.4, `levy_reverse`;
* Proposition A.1.4 (Hoffmann-Jørgensen inequalities, p. 597): `hoffmannJorgensen`,
  `hoffmannJorgensen_symm`;
* Proposition A.1.5 (Hoffmann-Jørgensen inequalities for moments, p. 598), the general and the
  symmetric case: `hoffmannJorgensen_moment`, `hoffmannJorgensen_moment_symm`, through the
  abstract tail-to-moment step `lintegral_rpow_le_of_tail`.

## Setting and conventions (the library's own)

* The book's processes `X_1, …, X_n` are `X 1, …, X n` for a sequence `X : ℕ → Ω → E` of
  measurable maps into an additive group `E`; `X 0` is unused, `S_k = partialSum X k`
  `= X 1 + ⋯ + X k`, `maxSum N X n = max_{1 ≤ k ≤ n} ‖S_k‖`, and
  `maxTerm N X n = max_{1 ≤ k ≤ n} ‖X_k‖`. Independence is Mathlib's `iIndepFun X μ` for the
  whole sequence (a finite family can be padded with zeros, which are independent and
  symmetric).
* The book's `‖x‖ = sup_t |x(t)|` is an `ℝ≥0∞`-valued `N : E → ℝ≥0∞` satisfying
  `IsSupNormLike` (measurable, `N 0 = 0`, triangle inequality, `N (-x) = N x`,
  `N (x + x) = 2 N x`). The intended instance is `supNorm` on `T → ℝ` with `T` countable
  (`isSupNormLike_supNorm`), which covers real random variables (`T = Unit`) and
  `‖·‖_𝓕 = sup_{f ∈ 𝓕} |·|` for a countable class `𝓕` (for a pointwise measurable class one
  first passes to a countable subclass). Values in `ℝ≥0∞` let the supremum be infinite.
* The book works with outer probabilities and possibly nonmeasurable processes on product
  spaces; here every `X i` is measurable and all events are measurable, so outer probabilities
  are ordinary probabilities. The nonmeasurable case (outer probabilities on product spaces) is
  in `EmpiricalProcess.Maximal.OuterOttaviani` (Propositions A.1.1, A.1.2 and A.1.4, not A.1.5);
  its symmetric results assume `IsSignSymmetricUpTo`, a measure-preserving sign-flip bijection,
  which is strictly stronger than the symmetry in law used here.
* "Symmetric" is `IdentDistrib (X i) (-X i)`; together with independence this gives the book's
  formulation (the law is unchanged when some `X_i` are replaced by `-X_i`), proved as
  `map_negOn_eq`.
* Thresholds `λ, η, τ` range over `ℝ≥0∞`; the book's positivity assumptions are not needed,
  so the Lean statements are at least as strong as the book's.

## Deviations and gaps

* Proposition A.1.1 is stated in the multiplied-out form of its proof; the quotient form
  `ottaviani_div` needs `max_k P(‖S_n - S_k‖ > μ) < 1` (the book's `μ` is `eta`), left
  implicit in the book.
* Proposition A.1.5 is stated with an explicit threshold `τ` in place of the quantile
  `F^{-1}(u_p)`, with the constants of Problems and Complements A.1.1, p. 601
  (`C_p = 2 · 4^p`, `u_p = 1 - 4^{-p}/2`; `K_p = 2 · 3^p`, `v_p = 1 - 3^{-p}/8` for symmetric
  processes), which are those produced by the proof on p. 598. Any `τ ≥ F^{-1}(u_p)` (resp.
  `τ ≥ G^{-1}(v_p)`) satisfies the hypothesis; quantile functions themselves are not
  formalized. The symmetric case is proved in full here because the book only sketches it.
  The final rearrangement needs `E max_k ‖S_k‖^p < ∞`, which the book leaves implicit
  (routine); it is derived from `max_k ‖S_k‖ ≤ n max_k ‖X_k‖` (the claim being trivial when
  the right side has infinite moment).
* The mean-zero case of Proposition A.1.5 (`p ≥ 1`), Lemma 2.3.11 (ii) ⇒ (iii) and condition
  (2.3.8) are in `EmpiricalProcess.Symmetrization.HoffmannJorgensenApps`. Not formalized:
  Propositions A.1.3 and A.1.6–A.1.8 and Corollary 2.3.12 (Lemma 2.3.9: first assertion in
  `EmpiricalProcess.Symmetrization.UniformTail`, second in `...WeakSecondMoment`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace EmpiricalProcess

/-! ### The norm -/

section Norm

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E]

/-- The properties of the book's `‖x‖ = sup_t |x(t)|` (van der Vaart and Wellner (2023), §A.1,
p. 595) used in §A.1, for an `ℝ≥0∞`-valued function `N` on an additive group `E`: measurability,
`N 0 = 0`, the triangle inequality, `N (-x) = N x`, and `N (x + x) = 2 N x`. This packaging is
the library's own; `supNorm` on `T → ℝ` with `T` countable is the motivating instance
(`isSupNormLike_supNorm`). The norm `‖·‖ₑ` of a separable Banach space (Borel σ-algebra) also
satisfies it. The field `add_self` is used only in the direction `2 * N x ≤ N (x + x)`. -/
structure IsSupNormLike (N : E → ℝ≥0∞) : Prop where
  measurable : Measurable N
  map_zero : N 0 = 0
  add_le : ∀ x y, N (x + y) ≤ N x + N y
  neg : ∀ x, N (-x) = N x
  add_self : ∀ x, N (x + x) = 2 * N x

variable {N : E → ℝ≥0∞}

theorem IsSupNormLike.sub_le (hN : IsSupNormLike N) (x y : E) : N (x - y) ≤ N x + N y := by
  rw [sub_eq_add_neg]
  exact (hN.add_le _ _).trans_eq (by rw [hN.neg])

theorem IsSupNormLike.sum_le (hN : IsSupNormLike N) {ι : Type*} (s : Finset ι) (f : ι → E) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hN.map_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (hN.add_le _ _).trans (add_le_add le_rfl ih)

/-- If `a + a = b + d` and `c < N a`, then `c < N b` or `c < N d` (the step
`2‖S_k‖ ≤ ‖S_n‖ + ‖T_n‖` in the proof of Proposition A.1.2). -/
theorem IsSupNormLike.lt_or_lt (hN : IsSupNormLike N) {a b d : E} (h : a + a = b + d)
    {c : ℝ≥0∞} (hc : c < N a) : c < N b ∨ c < N d := by
  by_contra! h'
  have h2 : 2 * N a ≤ 2 * c := by
    rw [← hN.add_self, h, two_mul]
    exact (hN.add_le _ _).trans (add_le_add h'.1 h'.2)
  exact absurd ((ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2)
    (not_le.2 hc)

/-- The supremum norm `sup_t |x t|` of `x : T → ℝ`, valued in `ℝ≥0∞`. -/
noncomputable def supNorm {T : Type*} (x : T → ℝ) : ℝ≥0∞ := ⨆ t, ‖x t‖ₑ

theorem isSupNormLike_supNorm {T : Type*} [Countable T] :
    IsSupNormLike (supNorm (T := T)) where
  measurable := Measurable.iSup fun t => (measurable_pi_apply t).enorm
  map_zero := by simp [supNorm]
  add_le x y := iSup_le fun t => (enorm_add_le _ _).trans
    (add_le_add (le_iSup (fun t => ‖x t‖ₑ) t) (le_iSup (fun t => ‖y t‖ₑ) t))
  neg x := by simp [supNorm]
  add_self x := by
    have h2 : ‖(2 : ℝ)‖ₑ = 2 := by
      rw [Real.enorm_eq_ofReal (by norm_num)]
      exact ENNReal.ofReal_ofNat 2
    simp only [supNorm, Pi.add_apply, ← two_mul, enorm_mul, h2, ENNReal.mul_iSup]

end Norm

/-! ### Partial sums, maxima, and first-passage events -/

section Defs

variable {Ω E : Type*} [AddCommGroup E]

/-- `seqSum y k = y 1 + ⋯ + y k` (the coordinate `y 0` is not used). -/
def seqSum (y : ℕ → E) (k : ℕ) : E := ∑ i ∈ Ioc 0 k, y i

/-- The partial sum `S_k = X_1 + ⋯ + X_k` of §A.1 (p. 595). The sequence is indexed by `ℕ` and
`X 0` is not used, so that `X k` is the book's `X_k`. -/
def partialSum (X : ℕ → Ω → E) (k : ℕ) (ω : Ω) : E := seqSum (fun i => X i ω) k

/-- `max_{1 ≤ k ≤ n} ‖S_k‖`. -/
noncomputable def maxSum (N : E → ℝ≥0∞) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (Icc 1 n).sup fun k => N (partialSum X k ω)

/-- `max_{1 ≤ k ≤ n} ‖X_k‖`. -/
noncomputable def maxTerm (N : E → ℝ≥0∞) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (Icc 1 n).sup fun k => N (X k ω)

/-- The first-passage event `A_k` of the proofs in §A.1: `k` is the first index `≥ 1` with
`Y k > c`. -/
def firstPass {α : Type*} (Y : ℕ → α → ℝ≥0∞) (c : ℝ≥0∞) (k : ℕ) : Set α :=
  {a | (∀ j ∈ Ico 1 k, Y j a ≤ c) ∧ c < Y k a}

/-- Negate the coordinates `i` with `p i`. -/
def negOn (p : ℕ → Prop) [DecidablePred p] (y : ℕ → E) : ℕ → E :=
  fun i => if p i then -y i else y i

end Defs

section FirstPass

variable {α : Type*}

theorem firstPass_disjoint (Y : ℕ → α → ℝ≥0∞) (c : ℝ≥0∞) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hkl : k ≠ l) : Disjoint (firstPass Y c k) (firstPass Y c l) := by
  rw [Set.disjoint_left]
  rintro a ⟨hk1, hk2⟩ ⟨hl1, hl2⟩
  rcases lt_or_gt_of_ne hkl with h | h
  · exact absurd (hl1 k (mem_Ico.2 ⟨hk, h⟩)) (not_le.2 hk2)
  · exact absurd (hk1 l (mem_Ico.2 ⟨hl, h⟩)) (not_le.2 hl2)

theorem pairwiseDisjoint_firstPass (Y : ℕ → α → ℝ≥0∞) (c : ℝ≥0∞) (n : ℕ) :
    (↑(Icc 1 n) : Set ℕ).PairwiseDisjoint (firstPass Y c) := fun _ hk _ hl hkl =>
  firstPass_disjoint Y c (mem_Icc.1 (mem_coe.1 hk)).1 (mem_Icc.1 (mem_coe.1 hl)).1 hkl

theorem biUnion_firstPass (Y : ℕ → α → ℝ≥0∞) (c : ℝ≥0∞) (n : ℕ) :
    ⋃ k ∈ Icc 1 n, firstPass Y c k = {a | c < (Icc 1 n).sup fun k => Y k a} := by
  ext a
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.lt_sup_iff, exists_prop]
  constructor
  · rintro ⟨k, hk, -, h⟩
    exact ⟨k, hk, h⟩
  · rintro ⟨k, hk, h⟩
    classical
    have hP : ∃ j, 1 ≤ j ∧ c < Y j a := ⟨k, (mem_Icc.1 hk).1, h⟩
    refine ⟨Nat.find hP, ?_, ?_, (Nat.find_spec hP).2⟩
    · exact mem_Icc.2 ⟨(Nat.find_spec hP).1,
        (Nat.find_min' hP ⟨(mem_Icc.1 hk).1, h⟩).trans (mem_Icc.1 hk).2⟩
    · intro j hj
      rw [mem_Ico] at hj
      by_contra hc
      exact Nat.find_min hP hj.2 ⟨hj.1, not_le.1 hc⟩

theorem measurableSet_firstPass {m : MeasurableSpace α} {Y : ℕ → α → ℝ≥0∞} {c : ℝ≥0∞} {k : ℕ}
    (hY : ∀ j ≤ k, Measurable[m] (Y j)) : MeasurableSet[m] (firstPass Y c k) := by
  have : firstPass Y c k = (⋂ j ∈ Ico 1 k, {a | Y j a ≤ c}) ∩ {a | c < Y k a} := by
    ext; simp [firstPass]
  rw [this]
  exact (Finset.measurableSet_biInter _ fun j hj =>
    measurableSet_le (hY j (mem_Ico.1 hj).2.le) measurable_const).inter
    (measurableSet_lt measurable_const (hY k le_rfl))

theorem measurableSet_lt_sup {m : MeasurableSpace α} {Y : ℕ → α → ℝ≥0∞} (s : Finset ℕ)
    (c : ℝ≥0∞) (hY : ∀ k ∈ s, Measurable[m] (Y k)) :
    MeasurableSet[m] {a | c < s.sup fun k => Y k a} := by
  have : {a | c < s.sup fun k => Y k a} = ⋃ k ∈ s, {a | c < Y k a} := by
    ext; simp [Finset.lt_sup_iff]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun k hk => measurableSet_lt measurable_const (hY k hk)

/-- Decomposition over the first-passage events. -/
theorem measure_inter_lt_sup_eq_sum {mα : MeasurableSpace α} (ν : Measure α)
    {Y : ℕ → α → ℝ≥0∞} (hY : ∀ k, Measurable (Y k)) (c : ℝ≥0∞) (n : ℕ) {B : Set α}
    (hB : MeasurableSet B) :
    ν (B ∩ {a | c < (Icc 1 n).sup fun k => Y k a}) = ∑ k ∈ Icc 1 n, ν (B ∩ firstPass Y c k) := by
  rw [← biUnion_firstPass, Set.inter_iUnion₂, measure_biUnion_finset]
  · exact fun k hk l hl hkl =>
      (pairwiseDisjoint_firstPass Y c n hk hl hkl).mono inf_le_right inf_le_right
  · exact fun k _ => hB.inter (measurableSet_firstPass fun j _ => hY j)

theorem mem_firstPass_congr {Y : ℕ → α → ℝ≥0∞} {c : ℝ≥0∞} {k : ℕ} {a b : α}
    (h : ∀ j ≤ k, Y j a = Y j b) : a ∈ firstPass Y c k ↔ b ∈ firstPass Y c k := by
  show (∀ j ∈ Ico 1 k, Y j a ≤ c) ∧ c < Y k a ↔ (∀ j ∈ Ico 1 k, Y j b ≤ c) ∧ c < Y k b
  rw [h k le_rfl]
  exact and_congr_left' (forall₂_congr fun j hj => by rw [h j (mem_Ico.1 hj).2.le])

theorem measurable_finset_sup_ennreal {m : MeasurableSpace α} {Y : ℕ → α → ℝ≥0∞}
    (s : Finset ℕ) (hY : ∀ k ∈ s, Measurable (Y k)) : Measurable fun a => s.sup fun k => Y k a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact measurable_const
  | insert b s hb ih =>
    simp only [sup_insert]
    exact (hY b (mem_insert_self b s)).sup (ih fun k hk => hY k (mem_insert_of_mem hk))

end FirstPass

/-! ### Elementary identities for partial sums -/

section Sums

variable {Ω E : Type*} [AddCommGroup E]

theorem seqSum_add_sum_Ioc (y : ℕ → E) {k n : ℕ} (hkn : k ≤ n) :
    seqSum y k + ∑ i ∈ Ioc k n, y i = seqSum y n :=
  sum_Ioc_consecutive _ (Nat.zero_le k) hkn

theorem partialSum_sub (X : ℕ → Ω → E) {k n : ℕ} (hkn : k ≤ n) (ω : Ω) :
    partialSum X n ω - partialSum X k ω = ∑ i ∈ Ioc k n, X i ω := by
  rw [partialSum, partialSum, ← seqSum_add_sum_Ioc _ hkn, add_sub_cancel_left]

theorem partialSum_split (X : ℕ → Ω → E) {k j : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j) (ω : Ω) :
    partialSum X j ω = partialSum X (k - 1) ω + X k ω + ∑ i ∈ Ioc k j, X i ω := by
  rw [partialSum, ← seqSum_add_sum_Ioc _ hkj]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp [partialSum, seqSum, Finset.sum_Ioc_succ_top (Nat.zero_le m)]

theorem partialSum_zero (X : ℕ → Ω → E) (ω : Ω) : partialSum X 0 ω = 0 := by
  simp [partialSum, seqSum]

end Sums

/-! ### Measurability and independence of past and future -/

section Indep

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [AddCommGroup E] [mE : MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
  {N : E → ℝ≥0∞} {X : ℕ → Ω → E}

/-- `σ(X_i : i ≤ k)`. -/
abbrev pastSigma (X : ℕ → Ω → E) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ {i | i ≤ k}, MeasurableSpace.comap (X i) mE

/-- `σ(X_i : i > k)`. -/
abbrev futureSigma (X : ℕ → Ω → E) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ {i | k < i}, MeasurableSpace.comap (X i) mE

omit [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableNeg E] in
theorem indep_pastSigma_futureSigma (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (k : ℕ) : Indep (pastSigma X k) (futureSigma X k) μ :=
  indep_iSup_of_disjoint (fun i => (hXm i).comap_le) hX.iIndep
    (Set.disjoint_left.2 fun i h1 h2 => absurd (show k < i from h2) (not_lt.2 (show i ≤ k from h1)))

omit [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableNeg E] in
theorem measurable_pastSigma {k i : ℕ} (hi : i ≤ k) : Measurable[pastSigma X k] (X i) :=
  measurable_iff_comap_le.2
    (le_iSup₂ (f := fun i (_ : i ∈ {i | i ≤ k}) => MeasurableSpace.comap (X i) mE) i hi)

omit [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableNeg E] in
theorem measurable_futureSigma {k i : ℕ} (hi : k < i) : Measurable[futureSigma X k] (X i) :=
  measurable_iff_comap_le.2
    (le_iSup₂ (f := fun i (_ : i ∈ {i | k < i}) => MeasurableSpace.comap (X i) mE) i hi)

omit [MeasurableNeg E] in
theorem measurable_partialSum_pastSigma {k j : ℕ} (hj : j ≤ k) :
    Measurable[pastSigma X k] (partialSum X j) :=
  Finset.measurable_sum _ fun _ hi => measurable_pastSigma ((mem_Ioc.1 hi).2.trans hj)

omit [MeasurableNeg E] in
theorem measurable_sum_futureSigma (k j : ℕ) :
    Measurable[futureSigma X k] (fun ω => ∑ i ∈ Ioc k j, X i ω) :=
  Finset.measurable_sum _ fun _ hi => measurable_futureSigma (mem_Ioc.1 hi).1

omit [MeasurableNeg E] in
theorem measurable_partialSum (hXm : ∀ i, Measurable (X i)) (k : ℕ) :
    Measurable (partialSum X k) := by
  unfold partialSum seqSum
  exact Finset.measurable_sum _ fun i _ => hXm i

omit [MeasurableAdd₂ E] [MeasurableNeg E] in
/-- On the first-passage event `A_k` (`k ≥ 1`) for `‖S_j‖` above `λ`, for `j ≥ k`,
`‖S_j‖ ≤ λ + ‖X_k‖ + ‖S_j - S_k‖` (proof of Proposition A.1.4). -/
theorem le_of_mem_firstPass (hN : IsSupNormLike N) {k j : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j)
    {lam : ℝ≥0∞} {ω : Ω} (hA : ω ∈ firstPass (fun j ω => N (partialSum X j ω)) lam k) :
    N (partialSum X j ω) ≤ lam + N (X k ω) + N (∑ i ∈ Ioc k j, X i ω) := by
  have hprev : N (partialSum X (k - 1) ω) ≤ lam := by
    rcases eq_or_lt_of_le hk with h | h
    · rw [← h]; simp [partialSum_zero, hN.map_zero]
    · exact hA.1 (k - 1) (mem_Ico.2 ⟨by omega, by omega⟩)
  rw [partialSum_split X hk hkj]
  exact (hN.add_le _ _).trans (add_le_add ((hN.add_le _ _).trans (add_le_add hprev le_rfl)) le_rfl)

omit [MeasurableAdd₂ E] [MeasurableNeg E] in
theorem norm_partialSum_le_mul_maxTerm (hN : IsSupNormLike N) {k n : ℕ} (hkn : k ≤ n) (ω : Ω) :
    N (partialSum X k ω) ≤ n * maxTerm N X n ω := by
  calc N (partialSum X k ω) ≤ ∑ i ∈ Ioc 0 k, N (X i ω) := hN.sum_le (Ioc 0 k) fun i => X i ω
    _ ≤ ∑ _i ∈ Ioc 0 k, maxTerm N X n ω := sum_le_sum fun i hi =>
        le_sup (f := fun i => N (X i ω))
          (mem_Icc.2 ⟨(mem_Ioc.1 hi).1, (mem_Ioc.1 hi).2.trans hkn⟩)
    _ = k * maxTerm N X n ω := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
    _ ≤ n * maxTerm N X n ω := by gcongr

omit [MeasurableAdd₂ E] [MeasurableNeg E] in
theorem maxSum_le_mul_maxTerm (hN : IsSupNormLike N) (n : ℕ) (ω : Ω) :
    maxSum N X n ω ≤ n * maxTerm N X n ω :=
  Finset.sup_le fun _ hk => norm_partialSum_le_mul_maxTerm hN (mem_Icc.1 hk).2 ω

omit [MeasurableNeg E] in
theorem measurable_maxSum (hN : IsSupNormLike N) (hXm : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (maxSum N X n) :=
  measurable_finset_sup_ennreal _ fun k _ => hN.measurable.comp (measurable_partialSum hXm k)

omit [MeasurableAdd₂ E] [MeasurableNeg E] in
theorem measurable_maxTerm (hN : IsSupNormLike N) (hXm : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (maxTerm N X n) :=
  measurable_finset_sup_ennreal (Y := fun k ω => N (X k ω)) _
    fun k _ => hN.measurable.comp (hXm k)

/-! ### Ottaviani's inequality -/

omit [MeasurableNeg E] in
/-- **Ottaviani's inequality**, van der Vaart and Wellner (2023), Proposition A.1.1, p. 595, in
the multiplied-out form proved there:
`(1 - max_{k ≤ n} P(‖S_n - S_k‖ > μ)) P(max_{k ≤ n} ‖S_k‖ > λ + μ) ≤ P(‖S_n‖ > λ)`
(the book's `μ` is `eta`; `μ` here is the probability measure).
Real-valued `X_i` and `‖·‖ = sup_{t ∈ T} |·|` with `T` countable are covered through
`isSupNormLike_supNorm`; measurability replaces the book's outer probabilities. The book's
`λ, μ > 0` is not needed. See `ottaviani_div` for the quotient form. -/
theorem ottaviani [IsProbabilityMeasure μ] (hN : IsSupNormLike N) (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (n : ℕ) (lam eta : ℝ≥0∞) :
    (1 - (Icc 1 n).sup fun k => μ {ω | eta < N (partialSum X n ω - partialSum X k ω)}) *
      μ {ω | lam + eta < maxSum N X n ω} ≤ μ {ω | lam < N (partialSum X n ω)} := by
  set Y : ℕ → Ω → ℝ≥0∞ := fun j ω => N (partialSum X j ω) with hYdef
  have hYm : ∀ k, Measurable (Y k) := fun k => hN.measurable.comp (measurable_partialSum hXm k)
  set m := (Icc 1 n).sup fun k => μ {ω | eta < N (partialSum X n ω - partialSum X k ω)}
  set Bn := {ω | lam < N (partialSum X n ω)}
  have hBn : MeasurableSet Bn := measurableSet_lt measurable_const (hYm n)
  have hdec := measure_inter_lt_sup_eq_sum μ hYm (lam + eta) n MeasurableSet.univ
  simp only [Set.univ_inter] at hdec
  show (1 - m) * μ {ω | lam + eta < (Icc 1 n).sup fun k => Y k ω} ≤ μ Bn
  rw [hdec, mul_sum, ← Set.inter_univ Bn]
  calc ∑ k ∈ Icc 1 n, (1 - m) * μ (firstPass Y (lam + eta) k)
      ≤ ∑ k ∈ Icc 1 n, μ (Bn ∩ firstPass Y (lam + eta) k) := by
        refine sum_le_sum fun k hk => ?_
        have hkn : k ≤ n := (mem_Icc.1 hk).2
        set A := firstPass Y (lam + eta) k
        set C := {ω | eta < N (partialSum X n ω - partialSum X k ω)}
        have hAm : MeasurableSet[pastSigma X k] A :=
          measurableSet_firstPass fun j hj =>
            hN.measurable.comp (measurable_partialSum_pastSigma hj)
        have hCc : Cᶜ = {ω | N (∑ i ∈ Ioc k n, X i ω) ≤ eta} := by
          ext ω; simp [C, partialSum_sub X hkn]
        have hCm : MeasurableSet[futureSigma X k] Cᶜ := by
          rw [hCc]
          exact measurableSet_le (hN.measurable.comp (measurable_sum_futureSigma k n))
            measurable_const
        have hCm' : MeasurableSet C := by
          have := hCm.compl
          rw [compl_compl] at this
          exact (iSup₂_le fun i _ => (hXm i).comap_le : futureSigma X k ≤ mΩ) _ this
        have hind : μ (A ∩ Cᶜ) = μ A * μ Cᶜ :=
          (Indep_iff _ _ μ).1 (indep_pastSigma_futureSigma hXm hX k) A Cᶜ hAm hCm
        have hm : 1 - m ≤ μ Cᶜ := by
          rw [prob_compl_eq_one_sub hCm']
          exact tsub_le_tsub_left (le_sup (f := fun k =>
            μ {ω | eta < N (partialSum X n ω - partialSum X k ω)}) hk) 1
        have hsub : A ∩ Cᶜ ⊆ Bn ∩ A := by
          rintro ω ⟨hA, hC⟩
          refine ⟨?_, hA⟩
          have hC' : N (partialSum X n ω - partialSum X k ω) ≤ eta := not_lt.1 hC
          have h1 : N (partialSum X k ω) ≤
              N (partialSum X n ω) + N (partialSum X n ω - partialSum X k ω) := by
            have := hN.sub_le (partialSum X n ω) (partialSum X n ω - partialSum X k ω)
            rwa [sub_sub_cancel] at this
          by_contra hlt
          have h2 : N (partialSum X k ω) ≤ lam + eta :=
            h1.trans (add_le_add (not_lt.1 hlt) hC')
          exact absurd hA.2 (not_lt.2 h2)
        calc (1 - m) * μ A ≤ μ Cᶜ * μ A := by gcongr
          _ = μ (A ∩ Cᶜ) := by rw [hind, mul_comm]
          _ ≤ μ (Bn ∩ A) := measure_mono hsub
    _ = μ (Bn ∩ {ω | lam + eta < (Icc 1 n).sup fun k => Y k ω}) :=
        (measure_inter_lt_sup_eq_sum μ hYm (lam + eta) n hBn).symm
    _ ≤ μ (Bn ∩ Set.univ) := measure_mono (Set.inter_subset_inter_right _ (Set.subset_univ _))

omit [MeasurableNeg E] in
/-- Ottaviani's inequality in the quotient form of Proposition A.1.1, p. 595. The hypothesis
`max_k P(‖S_n - S_k‖ > μ) < 1` (the book's `μ` is `eta`) makes the book's denominator nonzero
(the book leaves this implicit). -/
theorem ottaviani_div [IsProbabilityMeasure μ] (hN : IsSupNormLike N)
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) (n : ℕ) (lam eta : ℝ≥0∞)
    (hlt : ((Icc 1 n).sup fun k =>
      μ {ω | eta < N (partialSum X n ω - partialSum X k ω)}) < 1) :
    μ {ω | lam + eta < maxSum N X n ω} ≤ μ {ω | lam < N (partialSum X n ω)} /
      (1 - (Icc 1 n).sup fun k => μ {ω | eta < N (partialSum X n ω - partialSum X k ω)}) := by
  have h : 1 - ((Icc 1 n).sup fun k =>
      μ {ω | eta < N (partialSum X n ω - partialSum X k ω)}) ≠ 0 :=
    (tsub_pos_iff_lt.2 hlt).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl h) (Or.inl (ne_top_of_le_ne_top ENNReal.one_ne_top
    tsub_le_self)), mul_comm]
  exact ottaviani hN hXm hX n lam eta

end Indep

/-! ### Sign flips and Lévy's inequalities -/

section Levy

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
  {N : E → ℝ≥0∞} {X : ℕ → Ω → E}

omit [MeasurableAdd₂ E] in
theorem measurable_negOn (p : ℕ → Prop) [DecidablePred p] :
    Measurable (negOn p : (ℕ → E) → ℕ → E) :=
  Measurable.of_eval fun i => by
    by_cases h : p i
    · simp only [negOn, h, ↓reduceIte]; exact (measurable_pi_apply i).neg
    · simp only [negOn, h, ↓reduceIte]; exact measurable_pi_apply i

omit [MeasurableNeg E] in
theorem measurable_seqSum (k : ℕ) : Measurable fun y : ℕ → E => seqSum y k :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

omit [MeasurableAdd₂ E] in
/-- For independent symmetric `X_i` (symmetric: `X_i` and `-X_i` have the same law), the law of
the sequence `(X_i)` is invariant under negating any set of coordinates. This is the book's
reading of symmetry for independent processes (§A.1, p. 595), derived here from
`IdentDistrib (X i) (-X i)` and independence. -/
theorem map_negOn_eq [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hsym : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ)
    (p : ℕ → Prop) [DecidablePred p] :
    (μ.map fun ω i => X i ω).map (negOn p) = μ.map fun ω i => X i ω := by
  have hV : Measurable fun ω i => X i ω := Measurable.of_eval hXm
  rw [Measure.map_map (measurable_negOn p) hV]
  let g : ℕ → E → E := fun i => if p i then Neg.neg else id
  have hg : ∀ i, Measurable (g i) := fun i => by
    by_cases h : p i
    · simp only [g, h, ↓reduceIte]; exact measurable_neg
    · simp only [g, h, ↓reduceIte]; exact measurable_id
  have h1 : negOn p ∘ (fun ω i => X i ω) = fun ω i => (g i ∘ X i) ω := by
    ext ω i; by_cases h : p i <;> simp [negOn, g, h]
  rw [h1, (hX.comp g hg).map_fun_eq_infinitePi_map (fun i => (hg i).comp (hXm i)),
    hX.map_fun_eq_infinitePi_map hXm]
  congr 1
  funext i
  by_cases h : p i
  · simp only [g, h, ↓reduceIte]; exact (hsym i).map_eq.symm
  · simp [g, h]

/-- The common core of the two Lévy inequalities, on the sequence space `ℕ → E`: if disjoint
events `A_k` are each invariant under a sign flip leaving the law `ν` invariant, and on `A_k`
either the sum `y_1 + ⋯ + y_n` or its flipped version exceeds `c`, then
`∑_k ν(A_k) ≤ 2 ν(‖y_1 + ⋯ + y_n‖ > c)`. -/
theorem levy_core {ν : Measure (ℕ → E)} (hN : Measurable N) (n : ℕ) (c : ℝ≥0∞)
    (A : ℕ → Set (ℕ → E)) (p : ℕ → ℕ → Prop) [∀ k, DecidablePred (p k)]
    (hflip : ∀ k, ν.map (negOn (p k)) = ν) (hAm : ∀ k, MeasurableSet (A k))
    (hdisj : (↑(Icc 1 n) : Set ℕ).PairwiseDisjoint A)
    (hAflip : ∀ k ∈ Icc 1 n, negOn (p k) ⁻¹' A k = A k)
    (hcover : ∀ k ∈ Icc 1 n, ∀ y ∈ A k,
      c < N (seqSum y n) ∨ c < N (seqSum (negOn (p k) y) n)) :
    ∑ k ∈ Icc 1 n, ν (A k) ≤ 2 * ν {y | c < N (seqSum y n)} := by
  set B := {y : ℕ → E | c < N (seqSum y n)}
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (hN.comp (measurable_seqSum n))
  have hk : ∀ k ∈ Icc 1 n, ν (A k) ≤ 2 * ν (A k ∩ B) := by
    intro k hk
    have h1 : A k ⊆ (A k ∩ B) ∪ (negOn (p k) ⁻¹' (A k ∩ B)) := by
      intro y hy
      rcases hcover k hk y hy with h | h
      · exact Or.inl ⟨hy, h⟩
      · refine Or.inr ⟨?_, h⟩
        rw [← Set.mem_preimage, hAflip k hk]
        exact hy
    have h2 : ν (negOn (p k) ⁻¹' (A k ∩ B)) = ν (A k ∩ B) := by
      rw [← Measure.map_apply (measurable_negOn _) ((hAm k).inter hBm), hflip k]
    calc ν (A k) ≤ ν (A k ∩ B) + ν (negOn (p k) ⁻¹' (A k ∩ B)) :=
          (measure_mono h1).trans (measure_union_le _ _)
      _ = 2 * ν (A k ∩ B) := by rw [h2, two_mul]
  calc ∑ k ∈ Icc 1 n, ν (A k) ≤ ∑ k ∈ Icc 1 n, 2 * ν (A k ∩ B) := sum_le_sum hk
    _ = 2 * ν (⋃ k ∈ Icc 1 n, A k ∩ B) := by
        rw [← mul_sum, measure_biUnion_finset]
        · exact fun k hk l hl hkl => (hdisj hk hl hkl).mono inf_le_left inf_le_left
        · exact fun k _ => (hAm k).inter hBm
    _ ≤ 2 * ν B := by
        gcongr
        exact Set.iUnion₂_subset fun k _ => Set.inter_subset_right

/-- **Lévy's inequality**, first form: van der Vaart and Wellner (2023), Proposition A.1.2,
p. 596: for independent symmetric `X_1, …, X_n`,
`P(max_{k ≤ n} ‖S_k‖ > λ) ≤ 2 P(‖S_n‖ > λ)`. Symmetry is `IdentDistrib (X i) (-X i)`;
measurability replaces outer probabilities; `λ > 0` is not needed. -/
theorem levy_maxSum [IsProbabilityMeasure μ] (hN : IsSupNormLike N)
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hsym : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ) (n : ℕ) (c : ℝ≥0∞) :
    μ {ω | c < maxSum N X n ω} ≤ 2 * μ {ω | c < N (partialSum X n ω)} := by
  set V : Ω → ℕ → E := fun ω i => X i ω
  have hV : Measurable V := Measurable.of_eval hXm
  have hY : ∀ j, Measurable fun y : ℕ → E => N (seqSum y j) := fun j =>
    hN.measurable.comp (measurable_seqSum j)
  have hL : μ {ω | c < maxSum N X n ω} =
      (μ.map V) {y | c < (Icc 1 n).sup fun k => N (seqSum y k)} := by
    rw [Measure.map_apply hV (measurableSet_lt_sup _ _ fun k _ => hY k)]; rfl
  have hR : μ {ω | c < N (partialSum X n ω)} = (μ.map V) {y | c < N (seqSum y n)} := by
    rw [Measure.map_apply hV (measurableSet_lt measurable_const (hY n))]; rfl
  rw [hL, hR, ← Set.univ_inter {y | _}, measure_inter_lt_sup_eq_sum _ hY c n MeasurableSet.univ]
  simp only [Set.univ_inter]
  refine levy_core hN.measurable n c _ (fun k i => k < i)
    (fun k => map_negOn_eq hXm hX hsym _)
    (fun k => measurableSet_firstPass fun j _ => hY j) (pairwiseDisjoint_firstPass _ c n) ?_ ?_
  · intro k _
    ext y
    rw [Set.mem_preimage]
    refine mem_firstPass_congr fun j hj => ?_
    exact congrArg N (sum_congr rfl fun i hi => by
      simp [negOn, show ¬ k < i from not_lt.2 ((mem_Ioc.1 hi).2.trans hj)])
  · intro k hk y hy
    have hkn := (mem_Icc.1 hk).2
    refine hN.lt_or_lt (a := seqSum y k) ?_ hy.2
    have h1 : seqSum (negOn (fun i => k < i) y) k = seqSum y k :=
      sum_congr rfl fun i hi => by simp [negOn, show ¬ k < i from not_lt.2 (mem_Ioc.1 hi).2]
    have h2 : ∑ i ∈ Ioc k n, negOn (fun i => k < i) y i = -∑ i ∈ Ioc k n, y i := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi => by simp [negOn, (mem_Ioc.1 hi).1]
    rw [← seqSum_add_sum_Ioc y hkn, ← seqSum_add_sum_Ioc _ hkn, h1, h2]
    abel

/-- **Lévy's inequality**, second form: van der Vaart and Wellner (2023), Proposition A.1.2,
p. 596: for independent symmetric `X_1, …, X_n`,
`P(max_{k ≤ n} ‖X_k‖ > λ) ≤ 2 P(‖S_n‖ > λ)`. -/
theorem levy_maxTerm [IsProbabilityMeasure μ] (hN : IsSupNormLike N)
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hsym : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ) (n : ℕ) (c : ℝ≥0∞) :
    μ {ω | c < maxTerm N X n ω} ≤ 2 * μ {ω | c < N (partialSum X n ω)} := by
  set V : Ω → ℕ → E := fun ω i => X i ω
  have hV : Measurable V := Measurable.of_eval hXm
  have hY : ∀ j, Measurable fun y : ℕ → E => N (y j) := fun j =>
    hN.measurable.comp (measurable_pi_apply j)
  have hS : Measurable fun y : ℕ → E => N (seqSum y n) := hN.measurable.comp (measurable_seqSum n)
  have hL : μ {ω | c < maxTerm N X n ω} =
      (μ.map V) {y | c < (Icc 1 n).sup fun k => N (y k)} := by
    rw [Measure.map_apply hV (measurableSet_lt_sup _ _ fun k _ => hY k)]; rfl
  have hR : μ {ω | c < N (partialSum X n ω)} = (μ.map V) {y | c < N (seqSum y n)} := by
    rw [Measure.map_apply hV (measurableSet_lt measurable_const hS)]; rfl
  rw [hL, hR, ← Set.univ_inter {y | _}, measure_inter_lt_sup_eq_sum _ hY c n MeasurableSet.univ]
  simp only [Set.univ_inter]
  refine levy_core hN.measurable n c _ (fun k i => i ≠ k)
    (fun k => map_negOn_eq hXm hX hsym _)
    (fun k => measurableSet_firstPass fun j _ => hY j) (pairwiseDisjoint_firstPass _ c n) ?_ ?_
  · intro k _
    ext y
    rw [Set.mem_preimage]
    refine mem_firstPass_congr fun j _ => ?_
    by_cases h : j ≠ k
    · simp [negOn, h, hN.neg]
    · simp [negOn, h]
  · intro k hk y hy
    have hkmem : k ∈ Ioc 0 n := mem_Ioc.2 ⟨(mem_Icc.1 hk).1, (mem_Icc.1 hk).2⟩
    refine hN.lt_or_lt (a := y k) ?_ hy.2
    have e1 : seqSum y n = y k + ∑ i ∈ (Ioc 0 n).erase k, y i := (add_sum_erase _ _ hkmem).symm
    have e2 : seqSum (negOn (fun i => i ≠ k) y) n = y k - ∑ i ∈ (Ioc 0 n).erase k, y i := by
      rw [seqSum, ← add_sum_erase _ _ hkmem, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      · simp [negOn]
      · exact sum_congr rfl fun i hi => by simp [negOn, (mem_erase.1 hi).1]
    rw [e1, e2]
    abel

/-- The involution of `ℕ` reversing `{1, …, n}` and fixing every other index. -/
def revIdx (n i : ℕ) : ℕ := if 1 ≤ i ∧ i ≤ n then n + 1 - i else i

theorem revIdx_revIdx (n i : ℕ) : revIdx n (revIdx n i) = i := by
  unfold revIdx
  split_ifs <;> omega

omit [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E] in
theorem partialSum_revIdx {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    partialSum (fun i => X (revIdx n i)) m ω = ∑ i ∈ Ioc (n - m) n, X i ω := by
  unfold partialSum seqSum
  refine sum_nbij' (fun i => n + 1 - i) (fun i => n + 1 - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Ioc] at hi ⊢; omega
  · intro i hi; simp only [mem_Ioc] at hi ⊢; omega
  · intro i hi; simp only [mem_Ioc] at hi; omega
  · intro i hi; simp only [mem_Ioc] at hi; omega
  · intro i hi
    simp only [mem_Ioc] at hi
    have : revIdx n i = n + 1 - i := by unfold revIdx; split_ifs <;> omega
    show X (revIdx n i) ω = X (n + 1 - i) ω
    rw [this]

/-- Lévy's inequality for the reversed partial sums `S_n - S_k = X_{k+1} + ⋯ + X_n`:
`P(max_{1 ≤ k ≤ n} ‖S_n - S_k‖ > λ) ≤ 2 P(‖S_n‖ > λ)`. This is the application of
Proposition A.1.2 to `X_n, …, X_2` in the proof of Proposition A.1.4, p. 598. -/
theorem levy_reverse [IsProbabilityMeasure μ] (hN : IsSupNormLike N)
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hsym : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ) (n : ℕ) (c : ℝ≥0∞) :
    μ {ω | c < (Icc 1 n).sup fun k => N (∑ i ∈ Ioc k n, X i ω)} ≤
      2 * μ {ω | c < N (partialSum X n ω)} := by
  let Z : ℕ → Ω → E := fun i => X (revIdx n i)
  have hinj : Function.Injective (revIdx n) :=
    Function.Involutive.injective (revIdx_revIdx n)
  have hZ : iIndepFun Z μ := hX.precomp hinj
  have key := levy_maxSum (X := Z) hN (fun i => hXm (revIdx n i)) hZ
    (fun i => hsym (revIdx n i)) n c
  have hSn : ∀ ω, partialSum Z n ω = partialSum X n ω := fun ω => by
    rw [partialSum_revIdx le_rfl, Nat.sub_self]; rfl
  simp only [hSn] at key
  have hle : ∀ ω, ((Icc 1 n).sup fun k => N (∑ i ∈ Ioc k n, X i ω)) ≤ maxSum N Z n ω := by
    intro ω
    refine Finset.sup_le fun k hk => ?_
    obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk
    rcases eq_or_lt_of_le hkn with h | h
    · simp [h, hN.map_zero]
    · have hm : n - k ∈ Icc 1 n := mem_Icc.2 ⟨by omega, by omega⟩
      have : ∑ i ∈ Ioc k n, X i ω = partialSum Z (n - k) ω := by
        rw [partialSum_revIdx (by omega), Nat.sub_sub_self hkn]
      rw [this]
      exact le_sup (f := fun k => N (partialSum Z k ω)) hm
  have hsub : {ω | c < (Icc 1 n).sup fun k => N (∑ i ∈ Ioc k n, X i ω)} ⊆
      {ω | c < maxSum N Z n ω} := by
    intro ω hω
    exact lt_of_lt_of_le hω (hle ω)
  exact (measure_mono hsub).trans key

end Levy

/-! ### Hoffmann-Jørgensen's inequalities for probabilities -/

section HJ

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
  {N : E → ℝ≥0∞} {X : ℕ → Ω → E}

omit [MeasurableNeg E] in
/-- **Hoffmann-Jørgensen's inequality**, first form: van der Vaart and Wellner (2023),
Proposition A.1.4, p. 597: for independent `X_1, …, X_n` and `λ, η`,
`P(max_{k ≤ n} ‖S_k‖ > 3λ + η) ≤ P(max_{k ≤ n} ‖S_k‖ > λ)² + P(max_{k ≤ n} ‖X_k‖ > η)`.
Measurability replaces outer probabilities; `λ, η > 0` is not needed. -/
theorem hoffmannJorgensen [IsProbabilityMeasure μ] (hN : IsSupNormLike N)
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) (n : ℕ) (lam eta : ℝ≥0∞) :
    μ {ω | 3 * lam + eta < maxSum N X n ω} ≤
      μ {ω | lam < maxSum N X n ω} ^ 2 + μ {ω | eta < maxTerm N X n ω} := by
  set Y : ℕ → Ω → ℝ≥0∞ := fun j ω => N (partialSum X j ω) with hYdef
  have hYm : ∀ k, Measurable (Y k) := fun k => hN.measurable.comp (measurable_partialSum hXm k)
  have hlam3 : lam ≤ 3 * lam + eta :=
    le_add_right (by simpa using mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 3 by norm_num) lam)
  set Bt := {ω | eta < maxTerm N X n ω}
  have hBtm : MeasurableSet Bt := measurableSet_lt measurable_const (measurable_maxTerm hN hXm n)
  set BM := {ω | 3 * lam + eta < (Icc 1 n).sup fun k => Y k ω}
  have hBMm : MeasurableSet BM := measurableSet_lt_sup _ _ fun k _ => hYm k
  set L := {ω | lam < (Icc 1 n).sup fun k => Y k ω}
  set PL := μ L
  show μ BM ≤ PL ^ 2 + μ Bt
  have h1 : μ BM = ∑ k ∈ Icc 1 n, μ (BM ∩ firstPass Y lam k) := by
    rw [← measure_inter_lt_sup_eq_sum μ hYm lam n hBMm]
    exact congrArg μ (Set.inter_eq_left.2 fun ω h => lt_of_le_of_lt hlam3 h).symm
  have h2 : ∀ k ∈ Icc 1 n, μ (BM ∩ firstPass Y lam k) ≤
      μ (Bt ∩ firstPass Y lam k) + μ (firstPass Y lam k) * PL := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk
    set A := firstPass Y lam k
    set BD := {ω | 2 * lam < (Icc 1 n).sup fun j => N (∑ i ∈ Ioc k j, X i ω)}
    have hAm : MeasurableSet[pastSigma X k] A :=
      measurableSet_firstPass fun j hj => hN.measurable.comp (measurable_partialSum_pastSigma hj)
    have hBDm : MeasurableSet[futureSigma X k] BD :=
      measurableSet_lt_sup _ _ fun j _ => hN.measurable.comp (measurable_sum_futureSigma k j)
    have hind : μ (A ∩ BD) = μ A * μ BD :=
      (Indep_iff _ _ μ).1 (indep_pastSigma_futureSigma hXm hX k) A BD hAm hBDm
    have hsub1 : BM ∩ A ⊆ (Bt ∩ A) ∪ (A ∩ BD) := by
      rintro ω ⟨hBM, hA⟩
      by_contra hcon
      simp only [Set.mem_union, Set.mem_inter_iff, not_or, not_and] at hcon
      have hT : maxTerm N X n ω ≤ eta := not_lt.1 fun h => hcon.1 h hA
      have hD : ((Icc 1 n).sup fun j => N (∑ i ∈ Ioc k j, X i ω)) ≤ 2 * lam :=
        not_lt.1 fun h => hcon.2 hA h
      have hBM' : 3 * lam + eta < (Icc 1 n).sup fun k => Y k ω := hBM
      obtain ⟨j, hj, hjlt⟩ := Finset.lt_sup_iff.1 hBM'
      rcases lt_or_ge j k with hjk | hkj
      · exact absurd (hA.1 j (mem_Ico.2 ⟨(mem_Icc.1 hj).1, hjk⟩))
          (not_le.2 (lt_of_le_of_lt hlam3 hjlt))
      · have : Y j ω ≤ 3 * lam + eta := by
          calc Y j ω ≤ lam + N (X k ω) + N (∑ i ∈ Ioc k j, X i ω) :=
                le_of_mem_firstPass hN hk1 hkj hA
            _ ≤ lam + eta + 2 * lam := by
                gcongr
                · exact (le_sup (f := fun k => N (X k ω)) hk).trans hT
                · exact (le_sup (f := fun j => N (∑ i ∈ Ioc k j, X i ω)) hj).trans hD
            _ = 3 * lam + eta := by ring
        exact absurd hjlt (not_lt.2 this)
    have hsub2 : BD ⊆ L := by
      intro ω hω
      have hω' : 2 * lam < (Icc 1 n).sup fun j => N (∑ i ∈ Ioc k j, X i ω) := hω
      obtain ⟨j, hj, hjlt⟩ := Finset.lt_sup_iff.1 hω'
      by_contra hM
      have hM' : ((Icc 1 n).sup fun k => Y k ω) ≤ lam := not_lt.1 hM
      have hYj : Y j ω ≤ lam := (le_sup (f := fun k => Y k ω) hj).trans hM'
      have hYk : Y k ω ≤ lam := (le_sup (f := fun k => Y k ω) hk).trans hM'
      rcases le_or_gt j k with hjk | hkj
      · rw [Finset.Ioc_eq_empty_of_le hjk, sum_empty, hN.map_zero] at hjlt
        exact absurd hjlt (not_lt.2 zero_le)
      · rw [← partialSum_sub X hkj.le] at hjlt
        have := (hN.sub_le _ _).trans (add_le_add hYj hYk)
        exact absurd hjlt (not_lt.2 (this.trans_eq (two_mul lam).symm))
    calc μ (BM ∩ A) ≤ μ (Bt ∩ A) + μ (A ∩ BD) := (measure_mono hsub1).trans (measure_union_le _ _)
      _ = μ (Bt ∩ A) + μ A * μ BD := by rw [hind]
      _ ≤ μ (Bt ∩ A) + μ A * PL := by gcongr; exact measure_mono hsub2
  calc μ BM = ∑ k ∈ Icc 1 n, μ (BM ∩ firstPass Y lam k) := h1
    _ ≤ ∑ k ∈ Icc 1 n, (μ (Bt ∩ firstPass Y lam k) + μ (firstPass Y lam k) * PL) :=
        sum_le_sum h2
    _ = μ (Bt ∩ L) + μ (Set.univ ∩ L) * PL := by
        rw [sum_add_distrib, ← sum_mul, measure_inter_lt_sup_eq_sum μ hYm lam n hBtm,
          measure_inter_lt_sup_eq_sum μ hYm lam n MeasurableSet.univ]
        simp only [Set.univ_inter]
    _ ≤ μ Bt + PL * PL := by
        rw [Set.univ_inter]
        gcongr
        exact Set.inter_subset_left
    _ = PL ^ 2 + μ Bt := by rw [sq, add_comm]

/-- **Hoffmann-Jørgensen's inequality**, second (symmetric) form: van der Vaart and Wellner
(2023), Proposition A.1.4, p. 597: for independent symmetric `X_1, …, X_n` and `λ, η`,
`P(‖S_n‖ > 2λ + η) ≤ 4 P(‖S_n‖ > λ)² + P(max_{k ≤ n} ‖X_k‖ > η)`. -/
theorem hoffmannJorgensen_symm [IsProbabilityMeasure μ] (hN : IsSupNormLike N)
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hsym : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ) (n : ℕ) (lam eta : ℝ≥0∞) :
    μ {ω | 2 * lam + eta < N (partialSum X n ω)} ≤
      4 * μ {ω | lam < N (partialSum X n ω)} ^ 2 + μ {ω | eta < maxTerm N X n ω} := by
  set Y : ℕ → Ω → ℝ≥0∞ := fun j ω => N (partialSum X j ω) with hYdef
  have hYm : ∀ k, Measurable (Y k) := fun k => hN.measurable.comp (measurable_partialSum hXm k)
  have hlam2 : lam ≤ 2 * lam + eta :=
    le_add_right (by simpa using mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 2 by norm_num) lam)
  set Bt := {ω | eta < maxTerm N X n ω}
  have hBtm : MeasurableSet Bt := measurableSet_lt measurable_const (measurable_maxTerm hN hXm n)
  set BS := {ω | 2 * lam + eta < Y n ω}
  have hBSm : MeasurableSet BS := measurableSet_lt measurable_const (hYm n)
  set L := {ω | lam < (Icc 1 n).sup fun k => Y k ω}
  set PS := μ {ω | lam < N (partialSum X n ω)}
  set R := μ {ω | lam < (Icc 1 n).sup fun k => N (∑ i ∈ Ioc k n, X i ω)}
  have hPL : μ L ≤ 2 * PS := levy_maxSum hN hXm hX hsym n lam
  have hR : R ≤ 2 * PS := levy_reverse hN hXm hX hsym n lam
  show μ BS ≤ 4 * PS ^ 2 + μ Bt
  have h1 : μ BS = ∑ k ∈ Icc 1 n, μ (BS ∩ firstPass Y lam k) := by
    rw [← measure_inter_lt_sup_eq_sum μ hYm lam n hBSm]
    refine congrArg μ (Set.inter_eq_left.2 fun ω h => ?_).symm
    have h' : 2 * lam + eta < Y n ω := h
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [hYdef, partialSum_zero, hN.map_zero] at h'
    · exact lt_of_lt_of_le (lt_of_le_of_lt hlam2 h')
        (le_sup (f := fun k => Y k ω) (mem_Icc.2 ⟨hn, le_rfl⟩))
  have h2 : ∀ k ∈ Icc 1 n, μ (BS ∩ firstPass Y lam k) ≤
      μ (Bt ∩ firstPass Y lam k) + μ (firstPass Y lam k) * R := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk
    set A := firstPass Y lam k
    set C := {ω | lam < N (∑ i ∈ Ioc k n, X i ω)}
    have hAm : MeasurableSet[pastSigma X k] A :=
      measurableSet_firstPass fun j hj => hN.measurable.comp (measurable_partialSum_pastSigma hj)
    have hCm : MeasurableSet[futureSigma X k] C :=
      measurableSet_lt measurable_const (hN.measurable.comp (measurable_sum_futureSigma k n))
    have hind : μ (A ∩ C) = μ A * μ C :=
      (Indep_iff _ _ μ).1 (indep_pastSigma_futureSigma hXm hX k) A C hAm hCm
    have hsub1 : BS ∩ A ⊆ (Bt ∩ A) ∪ (A ∩ C) := by
      rintro ω ⟨hBS, hA⟩
      by_contra hcon
      simp only [Set.mem_union, Set.mem_inter_iff, not_or, not_and] at hcon
      have hT : maxTerm N X n ω ≤ eta := not_lt.1 fun h => hcon.1 h hA
      have hC : N (∑ i ∈ Ioc k n, X i ω) ≤ lam := not_lt.1 fun h => hcon.2 hA h
      have : Y n ω ≤ 2 * lam + eta := by
        calc Y n ω ≤ lam + N (X k ω) + N (∑ i ∈ Ioc k n, X i ω) :=
              le_of_mem_firstPass hN hk1 hkn hA
          _ ≤ lam + eta + lam := by
              gcongr
              exact (le_sup (f := fun k => N (X k ω)) hk).trans hT
          _ = 2 * lam + eta := by ring
      exact absurd (show 2 * lam + eta < Y n ω from hBS) (not_lt.2 this)
    have hsub2 : C ⊆ {ω | lam < (Icc 1 n).sup fun k => N (∑ i ∈ Ioc k n, X i ω)} :=
      fun ω hω => lt_of_lt_of_le hω (le_sup (f := fun k => N (∑ i ∈ Ioc k n, X i ω)) hk)
    calc μ (BS ∩ A) ≤ μ (Bt ∩ A) + μ (A ∩ C) := (measure_mono hsub1).trans (measure_union_le _ _)
      _ = μ (Bt ∩ A) + μ A * μ C := by rw [hind]
      _ ≤ μ (Bt ∩ A) + μ A * R := by gcongr; exact measure_mono hsub2
  calc μ BS = ∑ k ∈ Icc 1 n, μ (BS ∩ firstPass Y lam k) := h1
    _ ≤ ∑ k ∈ Icc 1 n, (μ (Bt ∩ firstPass Y lam k) + μ (firstPass Y lam k) * R) :=
        sum_le_sum h2
    _ = μ (Bt ∩ L) + μ (Set.univ ∩ L) * R := by
        rw [sum_add_distrib, ← sum_mul, measure_inter_lt_sup_eq_sum μ hYm lam n hBtm,
          measure_inter_lt_sup_eq_sum μ hYm lam n MeasurableSet.univ]
        simp only [Set.univ_inter]
    _ ≤ μ Bt + (2 * PS) * (2 * PS) := by
        rw [Set.univ_inter]
        gcongr
        exact Set.inter_subset_left
    _ = 4 * PS ^ 2 + μ Bt := by ring

end HJ

/-! ### Hoffmann-Jørgensen's inequalities for moments -/

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem volume_Ioi_ofReal_lt (s : ℝ≥0∞) :
    volume.restrict (Set.Ioi (0 : ℝ)) {r | ENNReal.ofReal r < s} = s := by
  rw [Measure.restrict_apply' measurableSet_Ioi]
  rcases eq_or_ne s ⊤ with rfl | hs
  · simp
  · have : {r : ℝ | ENNReal.ofReal r < s} ∩ Set.Ioi 0 = Set.Ioo 0 s.toReal := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le hs).1 h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le hs).2 h2, h1⟩
    rw [this, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hs]

theorem volume_Ioi_ofReal_le (s : ℝ≥0∞) :
    volume.restrict (Set.Ioi (0 : ℝ)) {r | ENNReal.ofReal r ≤ s} = s := by
  rw [Measure.restrict_apply' measurableSet_Ioi]
  rcases eq_or_ne s ⊤ with rfl | hs
  · simp
  · have : {r : ℝ | ENNReal.ofReal r ≤ s} ∩ Set.Ioi 0 = Set.Ioc 0 s.toReal := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, (ENNReal.ofReal_le_iff_le_toReal hs).1 h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨(ENNReal.ofReal_le_iff_le_toReal hs).2 h2, h1⟩
    rw [this, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hs]

/-- Layer-cake formula for an `ℝ≥0∞`-valued function: `∫ Y dμ = ∫_0^∞ μ(Y > r) dr`. -/
theorem lintegral_eq_lintegral_meas_ofReal_lt [SFinite μ] {Y : Ω → ℝ≥0∞} (hY : Measurable Y) :
    ∫⁻ ω, Y ω ∂μ = ∫⁻ r in Set.Ioi (0 : ℝ), μ {ω | ENNReal.ofReal r < Y ω} := by
  set S : Set (Ω × ℝ) := {q | ENNReal.ofReal q.2 < Y q.1}
  have hS : MeasurableSet S :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hY.comp measurable_fst)
  have hmeas : Measurable (Function.uncurry fun ω r => S.indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, r)) :=
    measurable_one.indicator hS
  calc ∫⁻ ω, Y ω ∂μ = ∫⁻ ω, (∫⁻ r in Set.Ioi (0 : ℝ), S.indicator 1 (ω, r)) ∂μ := by
        refine lintegral_congr fun ω => (volume_Ioi_ofReal_lt (Y ω)).symm.trans ?_
        rw [← lintegral_indicator_one (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
        rfl
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ ω, S.indicator 1 (ω, r) ∂μ :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = _ := by
        refine lintegral_congr fun r => ?_
        rw [← lintegral_indicator_one (measurableSet_lt measurable_const hY)]
        rfl

/-- The step from a tail inequality to a moment inequality in the proof of Proposition A.1.5
(van der Vaart and Wellner (2023), p. 598), in abstract form: if
`P(Z > c t) ≤ a P(Z > t)² + P(W > t)` for every `t`, `c^p a P(Z > τ) ≤ 1/2`, and `E Z^p < ∞`,
then `E Z^p ≤ 2 c^p (τ^p + E W^p)`. -/
theorem lintegral_rpow_le_of_tail [IsProbabilityMeasure μ] {Z W : Ω → ℝ≥0∞} (hZ : Measurable Z)
    (hW : Measurable W) {p : ℝ} (hp : 0 < p) {c a τ : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (htail : ∀ t, μ {ω | c * t < Z ω} ≤ a * μ {ω | t < Z ω} ^ 2 + μ {ω | t < W ω})
    (hτ : c ^ p * a * μ {ω | τ < Z ω} ≤ 2⁻¹) (hfin : ∫⁻ ω, Z ω ^ p ∂μ ≠ ⊤) :
    ∫⁻ ω, Z ω ^ p ∂μ ≤ 2 * c ^ p * (τ ^ p + ∫⁻ ω, W ω ^ p ∂μ) := by
  set I := ∫⁻ ω, Z ω ^ p ∂μ
  set J := ∫⁻ ω, W ω ^ p ∂μ
  set q := μ {ω | τ < Z ω}
  let t : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r ^ p⁻¹
  have ht_mono : Monotone t := fun r s hrs =>
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hrs) (inv_nonneg.2 hp.le)
  have hanti : ∀ V : Ω → ℝ≥0∞, Antitone fun r => μ {ω | t r < V ω} := fun V r s hrs =>
    measure_mono fun ω h => lt_of_le_of_lt (ht_mono hrs) h
  have hLC : ∀ V : Ω → ℝ≥0∞, Measurable V →
      ∫⁻ ω, V ω ^ p ∂μ = ∫⁻ r in Set.Ioi (0 : ℝ), μ {ω | t r < V ω} := by
    intro V hV
    rw [lintegral_eq_lintegral_meas_ofReal_lt (hV.pow_const p)]
    refine lintegral_congr fun r => congrArg μ (Set.ext fun ω => ?_)
    exact (ENNReal.rpow_inv_lt_iff hp).symm
  have hZc : Measurable fun ω => Z ω / c := hZ.div_const c
  have hI : I = c ^ p * ∫⁻ ω, (Z ω / c) ^ p ∂μ := by
    rw [← lintegral_const_mul _ (hZc.pow_const p)]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_div_cancel hc0 hc]
  have hset2 : ∀ r, {ω | t r < Z ω / c} = {ω | c * t r < Z ω} := by
    intro r; ext ω
    simp only [Set.mem_ofPred_eq]
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hc), mul_comm]
  set ind : ℝ → ℝ≥0∞ := {r : ℝ | ENNReal.ofReal r ≤ τ ^ p}.indicator 1
  have hind_meas : Measurable ind :=
    measurable_one.indicator (measurableSet_le ENNReal.measurable_ofReal measurable_const)
  have hptw : ∀ r, μ {ω | c * t r < Z ω} ≤
      ind r + a * q * μ {ω | t r < Z ω} + μ {ω | t r < W ω} := by
    intro r
    by_cases hr : t r ≤ τ
    · have : ind r = 1 := by
        simp only [ind]
        rw [Set.indicator_of_mem (show r ∈ {r : ℝ | ENNReal.ofReal r ≤ τ ^ p} from
          (ENNReal.rpow_inv_le_iff hp).1 hr)]
        rfl
      rw [this]
      exact prob_le_one.trans (le_add_right (le_add_right le_rfl))
    · replace hr := not_le.1 hr
      have hmono : μ {ω | t r < Z ω} ≤ q := measure_mono fun ω h => lt_trans hr h
      calc μ {ω | c * t r < Z ω} ≤ a * μ {ω | t r < Z ω} ^ 2 + μ {ω | t r < W ω} := htail _
        _ ≤ a * q * μ {ω | t r < Z ω} + μ {ω | t r < W ω} := by
            rw [sq, ← mul_assoc]
            gcongr
        _ ≤ _ := add_le_add (le_add_left le_rfl) le_rfl
  have hint : ∫⁻ ω, (Z ω / c) ^ p ∂μ ≤ τ ^ p + a * q * I + J := by
    rw [hLC _ hZc]
    simp_rw [hset2]
    calc ∫⁻ r in Set.Ioi (0 : ℝ), μ {ω | c * t r < Z ω}
        ≤ ∫⁻ r in Set.Ioi (0 : ℝ), (ind r + a * q * μ {ω | t r < Z ω} + μ {ω | t r < W ω}) :=
          lintegral_mono hptw
      _ = (∫⁻ r in Set.Ioi (0 : ℝ), ind r) +
            a * q * (∫⁻ r in Set.Ioi (0 : ℝ), μ {ω | t r < Z ω}) +
            ∫⁻ r in Set.Ioi (0 : ℝ), μ {ω | t r < W ω} := by
          rw [lintegral_add_right _ (hanti W).measurable, lintegral_add_left hind_meas,
            lintegral_const_mul _ (hanti Z).measurable]
      _ = τ ^ p + a * q * I + J := by
          rw [← hLC Z hZ, ← hLC W hW,
            lintegral_indicator_one (measurableSet_le ENNReal.measurable_ofReal measurable_const),
            volume_Ioi_ofReal_le]
  have h3 : I ≤ c ^ p * (τ ^ p + J) + I / 2 := by
    calc I = c ^ p * ∫⁻ ω, (Z ω / c) ^ p ∂μ := hI
      _ ≤ c ^ p * (τ ^ p + a * q * I + J) := by gcongr
      _ = c ^ p * (τ ^ p + J) + (c ^ p * a * q) * I := by ring
      _ ≤ c ^ p * (τ ^ p + J) + 2⁻¹ * I := by gcongr
      _ = c ^ p * (τ ^ p + J) + I / 2 := by rw [ENNReal.div_eq_inv_mul]
  have h4 : I / 2 ≤ c ^ p * (τ ^ p + J) := by
    have h5 : I / 2 + I / 2 ≤ c ^ p * (τ ^ p + J) + I / 2 := by
      rw [ENNReal.add_halves]; exact h3
    exact ENNReal.le_of_add_le_add_right (ENNReal.div_ne_top hfin two_ne_zero) h5
  calc I = 2 * (I / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * (c ^ p * (τ ^ p + J)) := by gcongr
    _ = 2 * c ^ p * (τ ^ p + J) := by ring

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
  {N : E → ℝ≥0∞} {X : ℕ → Ω → E}

omit [MeasurableNeg E] in
/-- **Hoffmann-Jørgensen's inequality for moments**, first form: van der Vaart and Wellner
(2023), Proposition A.1.5, p. 598: for independent `X_1, …, X_n`, `0 < p < ∞`, and any `τ` with
`4^p P(max_{k ≤ n} ‖S_k‖ > τ) ≤ 1/2`,
`E max_{k ≤ n} ‖S_k‖^p ≤ 2 · 4^p (τ^p + E max_{k ≤ n} ‖X_k‖^p)`.

The book states this with `C_p` and `F^{-1}(u_p)^p`, `F^{-1}` the quantile function of
`max_k ‖S_k‖`. The constants are those of Problems and Complements A.1.1, p. 601
(`C_p = 2 · 4^p`, `u_p = 1 - 4^{-p}/2`), which are those produced by the proof on p. 598;
every `τ ≥ F^{-1}(u_p)` qualifies. The `τ`-form is from the book's proof; the quantile itself
is not formalized. The final "rearranging terms" needs `E max_k ‖S_k‖^p < ∞`, which the book
leaves implicit (routine); it follows from `max_k ‖S_k‖ ≤ n max_k ‖X_k‖` when the right side
is finite (and the claim is trivial otherwise). -/
theorem hoffmannJorgensen_moment [IsProbabilityMeasure μ] (hN : IsSupNormLike N)
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) (n : ℕ) {p : ℝ} (hp : 0 < p)
    {τ : ℝ≥0∞} (hτ : 4 ^ p * μ {ω | τ < maxSum N X n ω} ≤ 2⁻¹) :
    ∫⁻ ω, maxSum N X n ω ^ p ∂μ ≤ 2 * 4 ^ p * (τ ^ p + ∫⁻ ω, maxTerm N X n ω ^ p ∂μ) := by
  have hne : (2 : ℝ≥0∞) * 4 ^ p ≠ 0 :=
    mul_ne_zero two_ne_zero (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  rcases eq_or_ne (∫⁻ ω, maxTerm N X n ω ^ p ∂μ) ⊤ with hW | hW
  · rw [hW, add_top, ENNReal.mul_top hne]; exact le_top
  have hfin : ∫⁻ ω, maxSum N X n ω ^ p ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, ((n : ℝ≥0∞) * maxTerm N X n ω) ^ p ∂μ) ?_
      (lintegral_mono fun ω => ENNReal.rpow_le_rpow (maxSum_le_mul_maxTerm hN n ω) hp.le)
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    rw [lintegral_const_mul _ ((measurable_maxTerm hN hXm n).pow_const p)]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.natCast_ne_top n)) hW
  refine lintegral_rpow_le_of_tail (measurable_maxSum hN hXm n) (measurable_maxTerm hN hXm n) hp
    (by norm_num) (by norm_num) (a := 1) (fun t => ?_) (by rwa [mul_one]) hfin
  have h := hoffmannJorgensen hN hXm hX n t t
  rw [one_mul]
  rwa [show 3 * t + t = 4 * t by ring] at h

/-- **Hoffmann-Jørgensen's inequality for moments**, second (symmetric) form: van der Vaart and
Wellner (2023), Proposition A.1.5, p. 598: for independent symmetric `X_1, …, X_n`,
`0 < p < ∞`, and any `τ` with `4 · 3^p P(‖S_n‖ > τ) ≤ 1/2`,
`E ‖S_n‖^p ≤ 2 · 3^p (τ^p + E max_{k ≤ n} ‖X_k‖^p)`.
The constants are those of Problems and Complements A.1.1, p. 601 (`K_p = 2 · 3^p`,
`v_p = 1 - 3^{-p}/8` for symmetric processes), which are those produced by the proof on
p. 598; `τ` replaces `G^{-1}(v_p)` (any `τ ≥ G^{-1}(v_p)` qualifies). The book only sketches
this case ("in a similar manner"); the proof is carried out here with the second inequality of
Proposition A.1.4. -/
theorem hoffmannJorgensen_moment_symm [IsProbabilityMeasure μ] (hN : IsSupNormLike N)
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hsym : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ) (n : ℕ) {p : ℝ} (hp : 0 < p)
    {τ : ℝ≥0∞} (hτ : 3 ^ p * 4 * μ {ω | τ < N (partialSum X n ω)} ≤ 2⁻¹) :
    ∫⁻ ω, N (partialSum X n ω) ^ p ∂μ ≤
      2 * 3 ^ p * (τ ^ p + ∫⁻ ω, maxTerm N X n ω ^ p ∂μ) := by
  have hne : (2 : ℝ≥0∞) * 3 ^ p ≠ 0 :=
    mul_ne_zero two_ne_zero (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  rcases eq_or_ne (∫⁻ ω, maxTerm N X n ω ^ p ∂μ) ⊤ with hW | hW
  · rw [hW, add_top, ENNReal.mul_top hne]; exact le_top
  have hfin : ∫⁻ ω, N (partialSum X n ω) ^ p ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, ((n : ℝ≥0∞) * maxTerm N X n ω) ^ p ∂μ) ?_
      (lintegral_mono fun ω =>
        ENNReal.rpow_le_rpow (norm_partialSum_le_mul_maxTerm hN le_rfl ω) hp.le)
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    rw [lintegral_const_mul _ ((measurable_maxTerm hN hXm n).pow_const p)]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.natCast_ne_top n)) hW
  refine lintegral_rpow_le_of_tail (hN.measurable.comp (measurable_partialSum hXm n))
    (measurable_maxTerm hN hXm n) hp (by norm_num) (by norm_num) (a := 4) (fun t => ?_) hτ hfin
  have h := hoffmannJorgensen_symm hN hXm hX hsym n t t
  rwa [show 2 * t + t = 3 * t by ring] at h

end Moments

end EmpiricalProcess
