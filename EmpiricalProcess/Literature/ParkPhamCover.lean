/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ParkPhamSelector
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Park and Pham (2024): Theorem 1.3 (positive empirical processes) and Theorem 3.1

J. Park and H. T. Pham, *On a conjecture of Talagrand on selector processes and a consequence on
positive empirical processes*, Ann. of Math. (2) 199 (2024), 1293–1321. The statement
`PositiveEmpiricalCoverBound` (Theorem 1.3) and the witness-event bound
`sum_prod_witnessEvent_le` (displays (40)–(44)) are those of the companion files on this paper.

## Main results

* `multisetSelectorCoverBound_2048`: **Theorem 3.1** (restricted to samples of size `N`)
  (p. 1308), the multiset version of Theorem 1.2, with `L = 2048`, in the form
  `MultisetSelectorCoverBound`.
* `positiveEmpiricalCover_of_multisetSelectorCoverBound` (any measurable sample space) and
  `positiveEmpiricalCoverBound_of_multisetSelectorCoverBound`: **Section 3.2** (pp. 1309–1311):
  Theorem 3.1 with constant `L` gives Theorem 1.3 with constant `L + 1`, cells of `ν`-measure zero
  included (every `L' > L` is obtained in the module
  `EmpiricalProcess.Literature.ParkPhamDiscretization`).
* `positiveEmpiricalCoverBound_2049`, `exists_positiveEmpiricalCoverBound`: **Theorem 1.3**
  (p. 1295) with `L = 2049`.

Supporting results: the multiset Key Lemma `multinomial_badMultiset_le`; its expectation form
`quarter_le_sum_multinomialWeight_mul`; the passage between i.i.d. samples and the multinomial
law (`card_sampleCount_eq_mul_prod_factorial`, `sum_prod_mul_sampleCount`); subadditivity in the
sample size (`sampleSupMean_mul_le`); and the law of a discretized sample
(`measure_pi_comp_mem`, `integrable_integral_pi_comp`).

## Method

The paper proves Theorem 3.1 through Theorem 3.3, a multiset version of its fragment argument for
Theorem 1.5 (Section 3.3). This file follows instead W. Bednorz, R. Martynek and R. Meller,
*The suprema of selector processes with the application to positive infinitely divisible
processes*, arXiv:2212.14636v3 (2026), Section 5 (Theorems 5.9 and 5.11, Lemma 5.13). A
multiset `s : Ω → ℕ` is encoded as its staircase `{(x, k) : k < s(x)} ⊆ Ω × ℕ` (`staircase`), so
that the thresholds, minimal sets and witnesses of the set Key Lemma (companion file) apply
unchanged; only the final count differs, through the identity
`P_m(s) A(g) = m! a^{|g|} / (m + |g|)! · P_{m+|g|}(s + g) ∏_x C(s(x) + g(x), g(x))`
(`multinomialWeight_mul_multisetCost`).

## Deviations and findings

* Theorem 3.1 as printed has no positivity hypothesis; like Theorem 1.2 it fails when the
  expectation in (34) vanishes (the zero multiset is then in the family and every cover costs at
  least `1`). `MultisetSelectorCoverBound` assumes the expectation positive.
* `MultisetSelectorCoverBound` restricts the family (34) to the multisets of samples of size `N`,
  which is what Section 3.2 uses (p. 1309); the cover `G` is finite.
* Bad multisets (`IsBadMultiset`) are defined through the overlap `∑_x min(r(x), s(x)) ρ_r(x)`
  rather than `∑_x s(x) ρ_r(x)` (Bednorz–Martynek–Meller, Definition 5.12); this makes more
  multisets bad, so the Key Lemma proved here is the stronger statement.
* Section 3.2, display (41): the paper's `g̃_G(x) = log(N μ(x) / G(x))` is `-∞` on a cell with
  `μ(x) = 0 < G(x)`. The proof here discards every `G` meeting a null cell and adds one pair
  `(1_{T₀}, 1/N)`, `T₀` the union of the null cells, whose event has probability `0`.
* The events are those of Bednorz–Martynek–Meller (Theorem 5.10), `{∑_j g_G(Y_j) ≥ u_G}` with
  `g_G = log(1 + G / (N μ))` (`sum_prod_witnessEvent_le`), in place of the paper's (41); the
  pruning step (40) is then not needed.
* The discretization step is `δ = E/2` with `E = E sup_f Z_f`, which gives `L + 1` where the paper
  has `2L`; a smaller step gives every `L' > L` (module
  `EmpiricalProcess.Literature.ParkPhamDiscretization`).
  The topology of `T` is not used.

Theorem 3.1 for the full family (34) over all multisets, with `L = 2048`, is in the companion
module `EmpiricalProcess.Literature.ParkPhamFullFamily` (by truncating multiplicities; no
well-quasi-order argument is needed).

## Not formalized

Nothing further in this file. The paper's own proof of Theorem 3.3 (Propositions 3.6–3.9 and
Lemma 3.10, Section 3.3) is in the companion module
`EmpiricalProcess.Literature.ParkPhamFragments`, and Remark 3.2 for totally bounded classes in
`EmpiricalProcess.Literature.ParkPhamSubsampleNets`. Theorem 3.3 itself (by the
Bednorz–Martynek–Meller route), the paper's derivation of Theorem 3.1 from it, Remark 3.2 and the
extension of Theorem 1.3 to totally bounded classes (remark on p. 1295) are in the companion
module `EmpiricalProcess.Literature.ParkPhamInfinite`.
-/

open Finset

namespace EmpiricalProcess.ParkPham

open scoped NNReal

/-! ### Staircases: multisets as sets -/

section Stair

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The staircase `{(x, k) : k < s(x)}` of a multiset `s : Ω → ℕ`. Multiset inclusion is
inclusion of staircases, and the multiset is recovered by `columnCount`. -/
def staircase (s : Ω → ℕ) : Finset (Ω × ℕ) :=
  (univ ×ˢ range (univ.sup s)).filter fun i => i.2 < s i.1

/-- The multiplicity profile `x ↦ #{k : (x, k) ∈ I}` of a finite subset of `Ω × ℕ`. -/
def columnCount (I : Finset (Ω × ℕ)) (x : Ω) : ℕ := (I.filter fun i => i.1 = x).card

omit [DecidableEq Ω] in
@[simp] lemma mem_staircase {s : Ω → ℕ} {i : Ω × ℕ} : i ∈ staircase s ↔ i.2 < s i.1 := by
  unfold staircase
  simp only [mem_filter, mem_product, mem_univ, mem_range, true_and, and_iff_right_iff_imp]
  intro h
  exact h.trans_le (le_sup (f := s) (mem_univ _))

lemma filter_fst_staircase (s : Ω → ℕ) (x : Ω) :
    (staircase s).filter (fun i => i.1 = x) = (range (s x)).image (Prod.mk x) := by
  ext ⟨y, k⟩
  simp only [mem_filter, mem_staircase, mem_image, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨k, h, rfl, rfl⟩
  · rintro ⟨k', h, rfl, rfl⟩; exact ⟨h, rfl⟩

@[simp] lemma columnCount_staircase (s : Ω → ℕ) : columnCount (staircase s) = s := by
  funext x
  rw [columnCount, filter_fst_staircase, card_image_of_injective _ (Prod.mk_right_injective x),
    card_range]

lemma staircase_injective : Function.Injective (staircase : (Ω → ℕ) → Finset (Ω × ℕ)) :=
  fun s r h => by rw [← columnCount_staircase s, h, columnCount_staircase]

omit [Fintype Ω] in
lemma sum_fst_eq_sum_columnCount {M : Type*} [AddCommMonoid M] (I : Finset (Ω × ℕ)) (f : Ω → M) :
    ∑ i ∈ I, f i.1 = ∑ x ∈ I.image Prod.fst, (columnCount I x) • f x := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := I.image Prod.fst)
    (fun i hi => mem_image_of_mem _ hi)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const]
  rfl

lemma sum_fst_eq_sum_columnCount_univ {M : Type*} [AddCommMonoid M] (I : Finset (Ω × ℕ))
    (f : Ω → M) : ∑ i ∈ I, f i.1 = ∑ x, (columnCount I x) • f x := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := univ) (fun i _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const]
  rfl

lemma card_eq_sum_columnCount (I : Finset (Ω × ℕ)) : I.card = ∑ x, columnCount I x := by
  have h := sum_fst_eq_sum_columnCount_univ I (fun _ => (1 : ℕ))
  simpa using h

lemma sum_staircase_fst (s : Ω → ℕ) (f : Ω → ℝ) :
    ∑ i ∈ staircase s, f i.1 = ∑ x, (s x : ℝ) * f x := by
  rw [sum_fst_eq_sum_columnCount_univ, columnCount_staircase]
  simp [nsmul_eq_mul]

lemma card_staircase (s : Ω → ℕ) : (staircase s).card = ∑ x, s x := by
  rw [card_eq_sum_columnCount, columnCount_staircase]

omit [DecidableEq Ω] in
lemma staircase_subset_staircase {s r : Ω → ℕ} (h : s ≤ r) : staircase s ⊆ staircase r :=
  fun i hi =>
  mem_staircase.2 ((mem_staircase.1 hi).trans_le (h i.1))

omit [Fintype Ω] in
lemma columnCount_mono {I J : Finset (Ω × ℕ)} (h : I ⊆ J) : columnCount I ≤ columnCount J :=
  fun _ =>
  card_le_card (filter_subset_filter _ h)

lemma columnCount_le_of_subset_staircase {I : Finset (Ω × ℕ)} {r : Ω → ℕ}
    (h : I ⊆ staircase r) : columnCount I ≤ r := by
  have := columnCount_mono h
  rwa [columnCount_staircase] at this

lemma staircase_inter (s r : Ω → ℕ) :
    staircase s ∩ staircase r = staircase (fun x => min (s x) (r x)) := by
  ext i; simp [lt_min_iff]

lemma staircase_union (s r : Ω → ℕ) :
    staircase s ∪ staircase r = staircase (fun x => max (s x) (r x)) := by
  ext i; simp [lt_max_iff]

omit [DecidableEq Ω] in
lemma filter_staircase (r : Ω → ℕ) (P : Ω → Prop) [DecidablePred P] :
    (staircase r).filter (fun i => P i.1) = staircase (fun x => if P x then r x else 0) := by
  ext i; by_cases h : P i.1 <;> simp [h]

lemma columnCount_staircase_sdiff (h s : Ω → ℕ) :
    columnCount (staircase h \ staircase s) = fun x => h x - s x := by
  funext x
  have e : (staircase h \ staircase s).filter (fun i => i.1 = x) =
      (Ico (s x) (h x)).image (Prod.mk x) := by
    ext ⟨y, k⟩
    simp only [mem_filter, mem_sdiff, mem_staircase, not_lt, mem_image, mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨k, ⟨h2, h1⟩, rfl, rfl⟩
    · rintro ⟨k', ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨⟨h2, h1⟩, rfl⟩
  rw [columnCount, e, card_image_of_injective _ (Prod.mk_right_injective x), Nat.card_Ico]

/-- Adding the part of a staircase outside another: `staircase s ∪ (staircase h \ staircase s)`
is the staircase of `s + (h - s)`. -/
lemma staircase_union_sdiff (s h : Ω → ℕ) :
    staircase s ∪ (staircase h \ staircase s) =
      staircase (s + columnCount (staircase h \ staircase s)) := by
  rw [union_sdiff_self_eq_union, staircase_union, columnCount_staircase_sdiff]
  congr 1
  funext x
  simp only [Pi.add_apply]
  omega

end Stair

/-! ### Samples and the multinomial law -/

section Multinomial

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The multinomial probability `m! ∏_x μ(x)^{s(x)} / s(x)!` of the multiset `s` for `m` i.i.d.
draws from `μ` (Park–Pham 2024, Theorem 3.1, p. 1308). -/
noncomputable def multinomialWeight (μ : Ω → ℝ) (m : ℕ) (s : Ω → ℕ) : ℝ :=
  (m.factorial : ℝ) / (∏ x, ((s x).factorial : ℝ)) * ∏ x, μ x ^ s x

omit [DecidableEq Ω] in
lemma multinomialWeight_nonneg {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (m : ℕ) (s : Ω → ℕ) :
    0 ≤ multinomialWeight μ m s := by
  unfold multinomialWeight
  have : 0 ≤ ∏ x, μ x ^ s x := prod_nonneg fun x _ => pow_nonneg (hμ x) _
  positivity

omit [Fintype Ω] in
lemma sampleCount_cons {m : ℕ} (a : Ω) (y : Fin m → Ω) (x : Ω) :
    sampleCount (Fin.cons a y : Fin (m + 1) → Ω) x =
      sampleCount y x + if a = x then 1 else 0 := by
  unfold sampleCount
  rw [Fin.card_filter_univ_succ']
  simp only [Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> simp [add_comm]

lemma sum_sampleCount {m : ℕ} (y : Fin m → Ω) : ∑ x, sampleCount y x = m := by
  unfold sampleCount
  rw [← card_eq_sum_card_fiberwise (fun j _ => mem_univ (y j)), card_univ, Fintype.card_fin]

/-- The number of samples of size `m` with a given multiset `s` of size `m` is the multinomial
coefficient `m! / ∏_x s(x)!`. -/
theorem card_sampleCount_eq_mul_prod_factorial (m : ℕ) (s : Ω → ℕ) (hs : ∑ x, s x = m) :
    (univ.filter fun y : Fin m → Ω => sampleCount y = s).card * ∏ x, (s x).factorial =
      m.factorial := by
  induction m generalizing s with
  | zero =>
    have hs0 : s = 0 := funext fun x => by
      have := single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ x)
      simp only [Pi.zero_apply]; omega
    subst hs0
    have : (univ.filter fun y : Fin 0 → Ω => sampleCount y = 0) = univ := by
      ext y
      simp only [mem_filter, mem_univ, true_and, iff_true]
      funext x; simp [sampleCount]
    rw [this, card_univ]
    simp
  | succ m ih =>
    -- split the sample by its first draw
    have hsplit : (univ.filter fun y : Fin (m + 1) → Ω => sampleCount y = s).card =
        ∑ a, (univ.filter fun y : Fin m → Ω =>
          sampleCount y + (fun x => if a = x then 1 else 0) = s).card := by
      rw [card_eq_sum_ones, sum_filter,
        ← (Fin.consEquiv fun _ : Fin (m + 1) => Ω).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [card_eq_sum_ones, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      have : sampleCount ((Fin.consEquiv fun _ : Fin (m + 1) => Ω) (a, y)) =
          sampleCount y + fun x => if a = x then 1 else 0 := by
        funext x
        exact sampleCount_cons a y x
      rw [this]
    have hterm : ∀ a, (univ.filter fun y : Fin m → Ω =>
        sampleCount y + (fun x => if a = x then 1 else 0) = s).card * ∏ x, (s x).factorial =
          s a * m.factorial := by
      intro a
      rcases Nat.eq_zero_or_pos (s a) with h0 | hpos
      · rw [h0, zero_mul]
        convert zero_mul _
        rw [card_eq_zero, filter_eq_empty_iff]
        intro y _ hy
        have := congrFun hy a
        simp only [Pi.add_apply, ↓reduceIte] at this
        omega
      · set s' := Function.update s a (s a - 1) with hs'
        have hfib : (univ.filter fun y : Fin m → Ω =>
            sampleCount y + (fun x => if a = x then 1 else 0) = s) =
            univ.filter fun y : Fin m → Ω => sampleCount y = s' := by
          ext y
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · intro hy
            funext x
            have := congrFun hy x
            simp only [Pi.add_apply] at this
            by_cases hx : x = a
            · subst hx
              simp only [↓reduceIte] at this
              rw [hs', Function.update_self]; omega
            · simp only [Ne.symm hx, ↓reduceIte] at this
              rw [hs', Function.update_of_ne hx]; omega
          · intro hy
            funext x
            have := congrFun hy x
            simp only [Pi.add_apply]
            by_cases hx : x = a
            · subst hx
              rw [hs', Function.update_self] at this
              simp only [↓reduceIte]; omega
            · rw [hs', Function.update_of_ne hx] at this
              simp only [Ne.symm hx, ↓reduceIte]; omega
        have hsum' : ∑ x, s' x = m := by
          have h1 := Finset.sum_update_of_mem (mem_univ a) s (s a - 1)
          rw [← hs'] at h1
          rw [h1]
          have h2 := add_sum_erase univ s (mem_univ a)
          have h3 : univ \ {a} = univ.erase a := by ext; simp
          rw [h3]
          omega
        have hprod : ∏ x, (s x).factorial = s a * ∏ x, (s' x).factorial := by
          rw [← mul_prod_erase univ (fun x => (s x).factorial) (mem_univ a),
            ← mul_prod_erase univ (fun x => (s' x).factorial) (mem_univ a)]
          have he : ∏ x ∈ univ.erase a, (s' x).factorial = ∏ x ∈ univ.erase a, (s x).factorial :=
            prod_congr rfl fun x hx => by rw [hs', Function.update_of_ne (ne_of_mem_erase hx)]
          rw [he, hs', Function.update_self]
          conv_lhs => rw [show s a = (s a - 1) + 1 by omega, Nat.factorial_succ]
          rw [show s a - 1 + 1 = s a by omega]
          ring
        rw [hfib, hprod, mul_left_comm, ih s' hsum']
    have htot : (univ.filter fun y : Fin (m + 1) → Ω => sampleCount y = s).card *
        ∏ x, (s x).factorial = ∑ a, s a * m.factorial := by
      rw [hsplit, sum_mul]
      exact sum_congr rfl fun a _ => hterm a
    rw [htot, ← sum_mul, hs, Nat.factorial_succ]

/-- **Samples versus multisets.** For `m` i.i.d. draws from `μ`, the expectation of a function
of the sample's multiset is its expectation under the multinomial law. -/
theorem sum_prod_mul_sampleCount (μ : Ω → ℝ) (m : ℕ) (h : (Ω → ℕ) → ℝ) :
    ∑ y : Fin m → Ω, (∏ j, μ (y j)) * h (sampleCount y) =
      ∑ s ∈ piAntidiag univ m, multinomialWeight μ m s * h s := by
  rw [← sum_fiberwise_of_maps_to (g := fun y : Fin m → Ω => sampleCount y)
    (t := piAntidiag univ m) (fun y _ => mem_piAntidiag.2 ⟨sum_sampleCount y, by simp⟩)]
  refine sum_congr rfl fun s hs => ?_
  have hsum : ∑ x, s x = m := (mem_piAntidiag.1 hs).1
  have hprod : ∀ y ∈ univ.filter (fun y : Fin m → Ω => sampleCount y = s),
      (∏ j, μ (y j)) * h (sampleCount y) = (∏ x, μ x ^ s x) * h s := by
    intro y hy
    rw [(mem_filter.1 hy).2.symm]
    congr 1
    rw [← prod_fiberwise_of_maps_to (g := y) (t := univ) (fun j _ => mem_univ _)]
    refine prod_congr rfl fun x _ => ?_
    rw [prod_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], prod_const]
    rfl
  rw [sum_congr rfl hprod, sum_const, nsmul_eq_mul]
  have hc := card_sampleCount_eq_mul_prod_factorial m s hsum
  have hpos : (0 : ℝ) < ∏ x, ((s x).factorial : ℝ) :=
    prod_pos fun x _ => by exact_mod_cast Nat.factorial_pos _
  have hc' : ((univ.filter fun y : Fin m → Ω => sampleCount y = s).card : ℝ) =
      (m.factorial : ℝ) / ∏ x, ((s x).factorial : ℝ) := by
    rw [eq_div_iff hpos.ne']
    exact_mod_cast hc
  rw [hc', multinomialWeight]
  ring

omit [DecidableEq Ω] in
lemma sum_prod_sample (μ : Ω → ℝ) (hμ1 : ∑ x, μ x = 1) (m : ℕ) :
    ∑ y : Fin m → Ω, ∏ j, μ (y j) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : Ω) => μ x), hμ1, prod_const_one]

/-- The multinomial law is a probability on the multisets of size `m`. -/
theorem sum_multinomialWeight (μ : Ω → ℝ) (hμ1 : ∑ x, μ x = 1) (m : ℕ) :
    ∑ s ∈ piAntidiag univ m, multinomialWeight μ m s = 1 := by
  have h := sum_prod_mul_sampleCount μ m (fun _ => 1)
  simp only [mul_one] at h
  rw [← h, sum_prod_sample μ hμ1]

end Multinomial

/-! ### Multiset covers and the multiset Key Lemma -/

section MultisetCover

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The cost `∏_x (a μ(x))^{g(x)} / g(x)!` of a multiset `g`; with `a = e N` it is the summand of
display (35) of Park–Pham (2024, p. 1308). -/
noncomputable def multisetCost (a : ℝ) (μ : Ω → ℝ) (g : Ω → ℕ) : ℝ :=
  ∏ x, (a * μ x) ^ g x / ((g x).factorial : ℝ)

/-- `G` covers the family `F` of multisets: every member of `F` contains a member of `G`
(Park–Pham 2024, p. 1307). -/
def IsMultisetCover (G F : Finset (Ω → ℕ)) : Prop := ∀ r ∈ F, ∃ g ∈ G, g ≤ r

/-- `F` is small for the cost `multisetCost a μ`: it has a finite cover of total cost at most
`1/2` (Park–Pham 2024, display (35); Bednorz–Martynek–Meller 2026, Definition 5.8). -/
def IsMultisetSmall (a : ℝ) (μ : Ω → ℝ) (F : Finset (Ω → ℕ)) : Prop :=
  ∃ G : Finset (Ω → ℕ), IsMultisetCover G F ∧ ∑ g ∈ G, multisetCost a μ g ≤ 1 / 2

/-- The multiset `s` is `1/2`-bad for the weighted family `(F, ρ)`:
`∑_x min(r(x), s(x)) ρ_r(x) < 1/2` for every `r ∈ F` (Bednorz–Martynek–Meller 2026,
Definition 5.12, with the overlap `min(r, s)` in place of `s`, which makes more multisets bad). -/
def IsBadMultiset (F : Finset (Ω → ℕ)) (ρ : (Ω → ℕ) → Ω → ℝ) (s : Ω → ℕ) : Prop :=
  ∀ r ∈ F, ∑ x, ((min (r x) (s x) : ℕ) : ℝ) * ρ r x < 1 / 2

noncomputable instance (F : Finset (Ω → ℕ)) (ρ : (Ω → ℕ) → Ω → ℝ) :
    DecidablePred (IsBadMultiset F ρ) := fun s => by unfold IsBadMultiset; infer_instance

omit [DecidableEq Ω] in
lemma multisetCost_nonneg {a : ℝ} (ha : 0 ≤ a) {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (g : Ω → ℕ) :
    0 ≤ multisetCost a μ g :=
  prod_nonneg fun x _ => div_nonneg (pow_nonneg (mul_nonneg ha (hμ x)) _) (by positivity)

omit [DecidableEq Ω] in
@[simp] lemma multisetCost_zero (a : ℝ) (μ : Ω → ℝ) : multisetCost a μ 0 = 1 := by
  simp [multisetCost]

omit [DecidableEq Ω] in
/-- The multinomial weight of `s` times the cost of `g`, through the weight of `s + g`:
`P_m(s) A(g) = m! a^{|g|} / (m + |g|)! · P_{m+|g|}(s + g) ∏_x C(s(x) + g(x), g(x))`. -/
lemma multinomialWeight_mul_multisetCost (μ : Ω → ℝ) (a : ℝ) (m : ℕ) (s g : Ω → ℕ) :
    multinomialWeight μ m s * multisetCost a μ g =
      (m.factorial : ℝ) / ((m + ∑ x, g x).factorial : ℝ) * a ^ (∑ x, g x) *
        multinomialWeight μ (m + ∑ x, g x) (s + g) *
          ∏ x, (((s x + g x).choose (g x) : ℕ) : ℝ) := by
  have hf : ∀ x, ((s x + g x).choose (g x) : ℝ) * (s x).factorial * (g x).factorial =
      (s x + g x).factorial := fun x => by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (s x) (g x)
  have hpos : ∀ n : ℕ, (0 : ℝ) < n.factorial := fun n => by exact_mod_cast Nat.factorial_pos n
  unfold multinomialWeight multisetCost
  simp only [Pi.add_apply]
  rw [← prod_pow_eq_pow_sum]
  have e1 : ∏ x, ((s x + g x).factorial : ℝ) =
      (∏ x, ((s x + g x).choose (g x) : ℝ)) * (∏ x, ((s x).factorial : ℝ)) *
        ∏ x, ((g x).factorial : ℝ) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun x _ => (hf x).symm
  rw [e1]
  have h1 : (0 : ℝ) < ∏ x, ((s x).factorial : ℝ) := prod_pos fun x _ => hpos _
  have h2 : (0 : ℝ) < ∏ x, ((g x).factorial : ℝ) := prod_pos fun x _ => hpos _
  have h3 : (0 : ℝ) < ∏ x, ((s x + g x).choose (g x) : ℝ) :=
    prod_pos fun x _ => by exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)
  have h4 := hpos (m + ∑ x, g x)
  rw [prod_div_distrib]
  simp only [mul_pow, pow_add, prod_mul_distrib]
  field_simp

/-- The geometric tail `∑_{n ∈ [m+1, D]} r^{n-m} ≤ 2r` for `0 ≤ r ≤ 1/2`. -/
lemma sum_Ico_pow_sub_le (m D : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    ∑ n ∈ Ico (m + 1) (D + 1), r ^ (n - m) ≤ 2 * r := by
  rw [sum_Ico_eq_sum_range]
  calc ∑ k ∈ range (D + 1 - (m + 1)), r ^ (m + 1 + k - m)
      ≤ ∑ k ∈ range (D + 1 - (m + 1)), r * (1 / 2 : ℝ) ^ k := by
        refine sum_le_sum fun k _ => ?_
        rw [show m + 1 + k - m = k + 1 by omega, pow_succ']
        gcongr
    _ = r * ∑ k ∈ range (D + 1 - (m + 1)), (1 / 2 : ℝ) ^ k := by rw [mul_sum]
    _ ≤ r * 2 := by gcongr; exact sum_geometric_two_le _
    _ = 2 * r := by ring

/-- **The multiset Key Lemma** (Bednorz–Martynek–Meller 2026, Lemma 5.13, in the form needed for
Theorem 3.1 of Park–Pham 2024). Let `μ` be probability weights on a finite set `Ω`, `a ≥ 0`, and
`F` a finite family of multisets that is not small for the cost `multisetCost a μ`, each `r ∈ F`
carrying weights `ρ_r ≥ 0` with `∑_x r(x) ρ_r(x) = 1`. If `m ≥ 1` and `32 a ≤ m`, the
multinomial probability (sample size `m`) of the `1/2`-bad multisets is at most `64 a / m`.

The proof runs the set argument on staircases: a multiset `s` is the set `{(x, k) : k < s(x)}`,
the minimal sets and witnesses of the set Key Lemma apply verbatim, and only the final count
changes, through `multinomialWeight_mul_multisetCost`. -/
theorem multinomial_badMultiset_le {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    {a : ℝ} (ha : 0 ≤ a) {F : Finset (Ω → ℕ)} (hF : ¬ IsMultisetSmall a μ F)
    {ρ : (Ω → ℕ) → Ω → ℝ} (hρ0 : ∀ r ∈ F, ∀ x, 0 ≤ ρ r x)
    (hρ1 : ∀ r ∈ F, ∑ x, (r x : ℝ) * ρ r x = 1) {m : ℕ} (hm : 0 < m) (hma : 32 * a ≤ m) :
    ∑ s ∈ (piAntidiag univ m).filter (IsBadMultiset F ρ), multinomialWeight μ m s ≤
      64 * a / m := by
  classical
  set F' : Finset (Finset (Ω × ℕ)) := F.image staircase with hF'
  set μ' : Finset (Ω × ℕ) → Ω × ℕ → ℝ := fun I i => ρ (columnCount I) i.1 with hμ'
  have hμ'0 : ∀ I ∈ F', ∀ i ∈ I, 0 ≤ μ' I i := by
    intro I hI i _
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hI
    simp only [hμ', columnCount_staircase]
    exact hρ0 r hr _
  have hw : ∀ (Y J : Finset (Ω × ℕ)), J ∈ F' → ∃ J', IsMinimalSet F' μ' Y J J' :=
    fun Y J hJ => exists_isMinimalSet μ' Y hJ
  choose! wit hwit using hw
  set H : (Ω → ℕ) → (Ω → ℕ) → Finset (Ω × ℕ) :=
    fun s r => heavyPart μ' (wit (staircase s) (staircase r)) (staircase s) with hH
  set Gs : (Ω → ℕ) → (Ω → ℕ) → Finset (Ω × ℕ) := fun s r => H s r \ staircase s with hGs
  set w : (Ω → ℕ) → (Ω → ℕ) → Ω → ℕ := fun s r => columnCount (Gs s r) with hw
  set cov : (Ω → ℕ) → Finset (Ω → ℕ) := fun s => F.image (w s) with hcov
  set B := (piAntidiag univ m).filter (IsBadMultiset F ρ) with hB
  set P : (Ω → ℕ) → ℝ := fun s => multinomialWeight μ m s with hP
  set A : (Ω → ℕ) → ℝ := fun g => multisetCost a μ g with hA
  have hwitF : ∀ s, ∀ r ∈ F, wit (staircase s) (staircase r) ∈ F' := fun s r hr =>
    (hwit (staircase s) (staircase r) (mem_image_of_mem _ hr)).1
  -- the heavy parts of staircases are staircases
  have hHstaircase : ∀ s, ∀ r ∈ F, ∃ h r', r' ∈ F ∧ wit (staircase s) (staircase r) = staircase r' ∧
      H s r = staircase h := by
    intro s r hr
    obtain ⟨r', hr', he⟩ := mem_image.1 (hwitF s r hr)
    have key : H s r = (staircase r').filter (fun i =>
        weightThreshold (1 / 2) (fun i => ρ r' i.1) (staircase r') (staircase s) < ρ r' i.1) := by
      simp only [hH, heavyPart, topPart, ← he, hμ', columnCount_staircase]
    exact ⟨_, r', hr', he.symm, key.trans (filter_staircase r' (fun x =>
      weightThreshold (1 / 2) (fun i => ρ r' i.1) (staircase r') (staircase s) < ρ r' x))⟩
  have hcovle : ∀ s, ∀ r ∈ F, w s r ≤ r := fun s r hr =>
    columnCount_le_of_subset_staircase
      (hwit (staircase s) (staircase r) (mem_image_of_mem _ hr)).2.1
  have hcost : ∀ s, 1 / 2 < ∑ g ∈ cov s, A g := by
    intro s
    by_contra hle
    push Not at hle
    exact hF ⟨cov s, fun r hr => ⟨w s r, mem_image_of_mem _ hr, hcovle s r hr⟩, hle⟩
  have hbig : ∀ s ∈ B, ∀ r ∈ F, (H s r).card < 2 * (Gs s r).card := by
    intro s hs r hr
    obtain ⟨h, r', hr', he, -⟩ := hHstaircase s r hr
    have hsb := (mem_filter.1 hs).2
    set J' := wit (staircase s) (staircase r) with hJ'
    have hμJ : ∀ i, μ' J' i = ρ r' i.1 := fun i => by simp only [hμ', he, columnCount_staircase]
    have hsum1 : ∑ i ∈ J', μ' J' i = 1 := by
      rw [sum_congr rfl fun i _ => hμJ i, he, sum_staircase_fst, hρ1 r' hr']
    have hle1 : ∀ i ∈ J', μ' J' i ≤ 1 := by
      intro i hi
      rw [hμJ]
      have hi' : 1 ≤ r' i.1 := by rw [he, mem_staircase] at hi; omega
      have h1 : ρ r' i.1 ≤ (r' i.1 : ℝ) * ρ r' i.1 := by
        have : (1 : ℝ) ≤ r' i.1 := by exact_mod_cast hi'
        nlinarith [hρ0 r' hr' i.1]
      have h2 : (r' i.1 : ℝ) * ρ r' i.1 ≤ ∑ x, (r' x : ℝ) * ρ r' x :=
        single_le_sum (f := fun x => (r' x : ℝ) * ρ r' x)
          (fun x _ => mul_nonneg (Nat.cast_nonneg _) (hρ0 r' hr' x)) (mem_univ _)
      linarith [hρ1 r' hr']
    have hbad : ∑ i ∈ J' ∩ staircase s, μ' J' i < 1 / 2 * ∑ i ∈ J', μ' J' i := by
      rw [hsum1, mul_one, sum_congr rfl fun i _ => hμJ i, he, staircase_inter, sum_staircase_fst]
      exact hsb r' hr'
    have hc := card_topPart_inter_lt (fun i hi => hμ'0 J' (hwitF s r hr) i hi) hle1 hbad
    have hsum := card_sdiff_add_card_inter (H s r) (staircase s)
    have h' : ((H s r ∩ staircase s).card : ℝ) < 1 / 2 * (H s r).card := hc
    have h'' : 2 * (H s r ∩ staircase s).card < (H s r).card := by
      have : (2 * (H s r ∩ staircase s).card : ℝ) < (H s r).card := by linarith
      exact_mod_cast this
    simp only [hGs]
    omega
  have hunion : ∀ s, ∀ r ∈ F, staircase s ∪ H s r = staircase (s + w s r) := by
    intro s r hr
    obtain ⟨h, -, -, -, hHe⟩ := hHstaircase s r hr
    rw [← union_sdiff_self_eq_union]
    simp only [hw, hGs, hHe]
    exact staircase_union_sdiff s h
  have hcardB : ∀ s ∈ B, ∑ x, s x = m := fun s hs =>
    (mem_piAntidiag.1 (mem_filter.1 hs).1).1
  -- Step 1: every cover costs more than `1/2`
  have step1 : 1 / 2 * ∑ s ∈ B, P s ≤ ∑ s ∈ B, ∑ g ∈ cov s, P s * A g := by
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_left (hcost s).le (multinomialWeight_nonneg hμ0 m s)
  -- Step 2: regroup by `z = s + g`
  set Sg := B.sigma cov with hSg
  set Zs := Sg.image fun p => p.1 + p.2 with hZs
  have step2 : ∑ s ∈ B, ∑ g ∈ cov s, P s * A g =
      ∑ z ∈ Zs, ∑ p ∈ Sg.filter (fun p => p.1 + p.2 = z), P p.1 * A p.2 := by
    rw [sum_fiberwise_of_maps_to (g := fun p : (Σ _ : Ω → ℕ, Ω → ℕ) => p.1 + p.2)
      (fun p hp => mem_image_of_mem _ hp)]
    exact (sum_sigma B cov (fun p => P p.1 * A p.2)).symm
  -- Step 3: for fixed `z`, all pieces lie in one witness
  set r₀ : ℝ := 16 * a / (m + 1) with hr₀
  have step3 : ∀ z ∈ Zs, ∑ p ∈ Sg.filter (fun p => p.1 + p.2 = z), P p.1 * A p.2 ≤
      r₀ ^ (∑ x, z x - m) * multinomialWeight μ (∑ x, z x) z := by
    intro z hz
    obtain ⟨⟨s₀, g₀⟩, hp₀, hz₀⟩ := mem_image.1 hz
    obtain ⟨hs₀, hg₀⟩ := mem_sigma.1 hp₀
    simp only at hs₀ hg₀ hz₀
    obtain ⟨q₀, hq₀, rfl⟩ := mem_image.1 hg₀
    obtain ⟨h₀, -, -, -, hH₀⟩ := hHstaircase s₀ q₀ hq₀
    set t := (Gs s₀ q₀).card with ht
    have hbig₀ := hbig s₀ hs₀ q₀ hq₀
    have hzsum : ∑ x, z x = m + t := by
      rw [← hz₀, ht, card_eq_sum_columnCount]
      simp only [Pi.add_apply, sum_add_distrib, hcardB s₀ hs₀, hw]
    -- every piece lies in `H₀`
    have hsub : ∀ p ∈ Sg.filter (fun p => p.1 + p.2 = z),
        staircase z \ staircase p.1 ⊆ H s₀ q₀ ∧ ∑ x, p.2 x = t ∧ p.1 + p.2 = z ∧
          ∑ x, p.1 x = m := by
      rintro ⟨s, g⟩ hp
      obtain ⟨hpS, hpz⟩ := mem_filter.1 hp
      obtain ⟨hs, hg⟩ := mem_sigma.1 hpS
      simp only at hs hg hpz ⊢
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
      have hZ : staircase s₀ ∪ H s₀ q₀ = staircase s ∪ H s q := by
        rw [hunion s₀ q₀ hq₀, hunion s q hq, hz₀, hpz]
      have hsd := heavyPart_sdiff_subset hμ'0
        (hwit (staircase s₀) (staircase q₀) (mem_image_of_mem _ hq₀))
        (hwit (staircase s) (staircase q) (mem_image_of_mem _ hq))
        (by rw [card_staircase, card_staircase, hcardB s hs, hcardB s₀ hs₀]) hZ
      have hGeq : staircase z \ staircase s = Gs s q := by
        rw [← hpz, ← hunion s q hq, hGs, union_sdiff_left]
      refine ⟨hGeq ▸ hsd, ?_, hpz, hcardB s hs⟩
      have h1 : ∑ x, z x = m + ∑ x, w s q x := by
        rw [← hpz]; simp only [Pi.add_apply, sum_add_distrib, hcardB s hs]
      simp only [hw] at h1 ⊢
      omega
    -- the number of pieces
    have hcard : (Sg.filter (fun p => p.1 + p.2 = z)).card ≤ 2 ^ (H s₀ q₀).card := by
      rw [← card_powerset]
      refine card_le_card_of_injOn (fun p => staircase z \ staircase p.1)
        (fun p hp => mem_powerset.2 (hsub p hp).1) ?_
      rintro ⟨s, g⟩ hp ⟨s', g'⟩ hp' he
      obtain ⟨-, -, hz1, -⟩ := hsub _ hp
      obtain ⟨-, -, hz2, -⟩ := hsub _ hp'
      simp only at he hz1 hz2
      have hs1 : staircase s ⊆ staircase z :=
        staircase_subset_staircase (hz1 ▸ fun x => Nat.le_add_right _ _)
      have hs2 : staircase s' ⊆ staircase z :=
        staircase_subset_staircase (hz2 ▸ fun x => Nat.le_add_right _ _)
      have hss : s = s' := staircase_injective (by
        rw [← Finset.sdiff_sdiff_eq_self hs1, he, Finset.sdiff_sdiff_eq_self hs2])
      subst hss
      have hgg : g = g' := funext fun x => by
        have e1 := congrFun hz1 x
        have e2 := congrFun hz2 x
        simp only [Pi.add_apply] at e1 e2
        omega
      subst hgg
      rfl
    -- each term
    have hterm : ∀ p ∈ Sg.filter (fun p => p.1 + p.2 = z), P p.1 * A p.2 ≤
        (m.factorial : ℝ) / ((m + t).factorial : ℝ) * a ^ t *
          multinomialWeight μ (m + t) z * 2 ^ (H s₀ q₀).card := by
      intro p hp
      obtain ⟨hpH, hpt, hpz, hpm⟩ := hsub p hp
      have hid := multinomialWeight_mul_multisetCost μ a m p.1 p.2
      rw [hpt, hpz] at hid
      simp only [hP, hA, hid]
      have hnn : 0 ≤ (m.factorial : ℝ) / ((m + t).factorial : ℝ) * a ^ t *
          multinomialWeight μ (m + t) z := by
        have := multinomialWeight_nonneg hμ0 (m + t) z
        positivity
      refine mul_le_mul_of_nonneg_left ?_ hnn
      -- the binomial factors
      have hb : ∀ x, ((p.1 x + p.2 x).choose (p.2 x) : ℝ) ≤ 2 ^ h₀ x := by
        intro x
        rcases Nat.eq_zero_or_pos (p.2 x) with h0 | hpos
        · rw [h0, Nat.choose_zero_right, Nat.cast_one]
          exact one_le_pow₀ (by norm_num)
        · have hzx := congrFun hpz x
          simp only [Pi.add_apply] at hzx
          have hmem : (x, z x - 1) ∈ staircase z \ staircase p.1 := by
            simp only [mem_sdiff, mem_staircase]
            omega
          have hmem' := hpH hmem
          rw [hH₀, mem_staircase] at hmem'
          simp only at hmem'
          have h1 : (p.1 x + p.2 x).choose (p.2 x) ≤ 2 ^ h₀ x :=
            (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          exact_mod_cast h1
      calc ∏ x, (((p.1 x + p.2 x).choose (p.2 x) : ℕ) : ℝ) ≤ ∏ x, (2 : ℝ) ^ h₀ x :=
            prod_le_prod₀ (fun x _ => Nat.cast_nonneg _) (fun x _ => hb x)
        _ = 2 ^ (H s₀ q₀).card := by rw [prod_pow_eq_pow_sum, hH₀, card_staircase]
    have hfac : (m.factorial : ℝ) / ((m + t).factorial : ℝ) ≤ 1 / ((m : ℝ) + 1) ^ t := by
      have h1 := Nat.factorial_mul_pow_le_factorial (m := m) (n := t)
      have h1' : (m.factorial : ℝ) * ((m : ℝ) + 1) ^ t ≤ (m + t).factorial := by
        exact_mod_cast h1
      have hp1 : (0 : ℝ) < (m + t).factorial := by exact_mod_cast Nat.factorial_pos _
      have hp2 : (0 : ℝ) < ((m : ℝ) + 1) ^ t := by positivity
      rw [div_le_div_iff₀ hp1 hp2]
      linarith
    have h4 : (2 : ℝ) ^ (H s₀ q₀).card * 2 ^ (H s₀ q₀).card ≤ 16 ^ t := by
      calc (2 : ℝ) ^ (H s₀ q₀).card * 2 ^ (H s₀ q₀).card = 4 ^ (H s₀ q₀).card := by
            rw [← mul_pow]; norm_num
        _ ≤ 4 ^ (2 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 16 ^ t := by rw [pow_mul]; norm_num
    calc ∑ p ∈ Sg.filter (fun p => p.1 + p.2 = z), P p.1 * A p.2
        ≤ (Sg.filter (fun p => p.1 + p.2 = z)).card •
            ((m.factorial : ℝ) / ((m + t).factorial : ℝ) * a ^ t *
              multinomialWeight μ (m + t) z * 2 ^ (H s₀ q₀).card) :=
          sum_le_card_nsmul _ _ _ hterm
      _ ≤ (2 : ℝ) ^ (H s₀ q₀).card *
            ((m.factorial : ℝ) / ((m + t).factorial : ℝ) * a ^ t *
              multinomialWeight μ (m + t) z * 2 ^ (H s₀ q₀).card) := by
          rw [nsmul_eq_mul]
          have := multinomialWeight_nonneg hμ0 (m + t) z
          gcongr
          exact_mod_cast hcard
      _ = (m.factorial : ℝ) / ((m + t).factorial : ℝ) * a ^ t * multinomialWeight μ (m + t) z *
            (2 ^ (H s₀ q₀).card * 2 ^ (H s₀ q₀).card) := by ring
      _ ≤ 1 / ((m : ℝ) + 1) ^ t * a ^ t * multinomialWeight μ (m + t) z * 16 ^ t := by
          have := multinomialWeight_nonneg hμ0 (m + t) z
          gcongr
      _ = r₀ ^ (∑ x, z x - m) * multinomialWeight μ (∑ x, z x) z := by
          rw [hzsum, show m + t - m = t by omega, hr₀, div_pow, mul_pow]
          field_simp
  -- Step 4: sum over `z` by size
  set D := Zs.sup fun z => ∑ x, z x with hD
  have hZsize : ∀ z ∈ Zs, ∑ x, z x ∈ Ico (m + 1) (D + 1) := by
    intro z hz
    refine mem_Ico.2 ⟨?_, Nat.lt_succ_of_le (le_sup (f := fun z : Ω → ℕ => ∑ x, z x) hz)⟩
    obtain ⟨⟨s₀, g₀⟩, hp₀, hz₀⟩ := mem_image.1 hz
    obtain ⟨hs₀, hg₀⟩ := mem_sigma.1 hp₀
    simp only at hs₀ hg₀ hz₀
    obtain ⟨q₀, hq₀, rfl⟩ := mem_image.1 hg₀
    have hb := hbig s₀ hs₀ q₀ hq₀
    rw [← hz₀]
    simp only [Pi.add_apply, sum_add_distrib, hcardB s₀ hs₀]
    have : 0 < ∑ x, w s₀ q₀ x := by
      rw [hw]; simp only; rw [← card_eq_sum_columnCount]; omega
    omega
  have hr0 : 0 ≤ r₀ := by rw [hr₀]; positivity
  have hr1 : r₀ ≤ 1 / 2 := by
    rw [hr₀, div_le_iff₀ (by positivity)]
    linarith
  have step4 : ∑ z ∈ Zs, r₀ ^ (∑ x, z x - m) * multinomialWeight μ (∑ x, z x) z ≤ 2 * r₀ := by
    rw [← sum_fiberwise_of_maps_to (g := fun z : Ω → ℕ => ∑ x, z x) hZsize]
    calc ∑ n ∈ Ico (m + 1) (D + 1), ∑ z ∈ Zs.filter (fun z => ∑ x, z x = n),
          r₀ ^ (∑ x, z x - m) * multinomialWeight μ (∑ x, z x) z
        ≤ ∑ n ∈ Ico (m + 1) (D + 1), r₀ ^ (n - m) := by
          refine sum_le_sum fun n _ => ?_
          rw [sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2], ← mul_sum]
          calc r₀ ^ (n - m) * ∑ z ∈ Zs.filter (fun z => ∑ x, z x = n), multinomialWeight μ n z
              ≤ r₀ ^ (n - m) * ∑ z ∈ piAntidiag univ n, multinomialWeight μ n z := by
                refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
                  fun z _ _ => multinomialWeight_nonneg hμ0 n z) (pow_nonneg hr0 _)
                intro z hz
                exact mem_piAntidiag.2 ⟨(mem_filter.1 hz).2, by simp⟩
            _ = r₀ ^ (n - m) := by rw [sum_multinomialWeight μ hμ1, mul_one]
      _ ≤ 2 * r₀ := sum_Ico_pow_sub_le m D hr0 hr1
  have hall : 1 / 2 * ∑ s ∈ B, P s ≤ 2 * r₀ :=
    step1.trans (step2.le.trans ((sum_le_sum step3).trans step4))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hfin : 2 * r₀ ≤ 32 * a / m := by
    rw [hr₀, mul_div_assoc', div_le_div_iff₀ (by positivity) hm']
    nlinarith
  have h := hall.trans hfin
  have e : 64 * a / m = 2 * (32 * a / m) := by ring
  rw [e]
  linarith


/-- **The multiset analogue of Theorem 1.4** (Bednorz–Martynek–Meller 2026, Theorem 5.11, in the
form used for Theorem 3.1 of Park–Pham 2024). Under the hypotheses of
`multinomial_badMultiset_le` with `128 a ≤ m`, every nonnegative function `Φ` of the multiset
that is at least `1/2` off the bad multisets has multinomial mean at least `1/4`. -/
theorem quarter_le_sum_multinomialWeight_mul {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) {a : ℝ} (ha : 0 ≤ a) {F : Finset (Ω → ℕ)}
    (hF : ¬ IsMultisetSmall a μ F) {ρ : (Ω → ℕ) → Ω → ℝ} (hρ0 : ∀ r ∈ F, ∀ x, 0 ≤ ρ r x)
    (hρ1 : ∀ r ∈ F, ∑ x, (r x : ℝ) * ρ r x = 1) {m : ℕ} (hm : 0 < m) (hma : 128 * a ≤ m)
    {Φ : (Ω → ℕ) → ℝ} (hΦ0 : ∀ s, 0 ≤ Φ s) (hΦ : ∀ s, ¬ IsBadMultiset F ρ s → 1 / 2 ≤ Φ s) :
    1 / 4 ≤ ∑ s ∈ piAntidiag univ m, multinomialWeight μ m s * Φ s := by
  have hbad := multinomial_badMultiset_le hμ0 hμ1 ha hF hρ0 hρ1 hm (by linarith)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h64 : 64 * a / m ≤ 1 / 2 := by rw [div_le_iff₀ hm']; linarith
  have htot := sum_multinomialWeight μ hμ1 m
  rw [← sum_filter_add_sum_filter_not _ (IsBadMultiset F ρ)] at htot
  have hgood : 1 / 2 * ∑ s ∈ (piAntidiag univ m).filter (fun s => ¬ IsBadMultiset F ρ s),
      multinomialWeight μ m s ≤ ∑ s ∈ piAntidiag univ m, multinomialWeight μ m s * Φ s := by
    rw [mul_sum]
    calc ∑ s ∈ (piAntidiag univ m).filter (fun s => ¬ IsBadMultiset F ρ s),
          1 / 2 * multinomialWeight μ m s
        ≤ ∑ s ∈ (piAntidiag univ m).filter (fun s => ¬ IsBadMultiset F ρ s),
          multinomialWeight μ m s * Φ s := by
          refine sum_le_sum fun s hs => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hΦ s (mem_filter.1 hs).2)
            (multinomialWeight_nonneg hμ0 m s)
      _ ≤ ∑ s ∈ piAntidiag univ m, multinomialWeight μ m s * Φ s :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ =>
            mul_nonneg (multinomialWeight_nonneg hμ0 m s) (hΦ0 s)
  linarith

end MultisetCover

/-! ### Theorem 3.1: the multiset version of Theorem 1.2 -/

section MultisetSupremum

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- `sup_{λ ∈ Λ} ∑_x s(x) λ(x)` for a multiset `s` (Park–Pham 2024, display (34)). -/
noncomputable def multisetSup (Λ : Finset (Ω → ℝ≥0)) (s : Ω → ℕ) : ℝ≥0 :=
  Λ.sup fun l => ∑ x, (s x : ℝ≥0) * l x

/-- `sup_{λ ∈ Λ} ∑_{j ≤ N} λ(y_j)` for a sample `y` of size `N`. -/
noncomputable def sampleSup (Λ : Finset (Ω → ℝ≥0)) {N : ℕ} (y : Fin N → Ω) : ℝ≥0 :=
  Λ.sup fun l => ∑ j, l (y j)

/-- `E sup_{λ ∈ Λ} ∑_{j ≤ N} λ(Y_j)` for `Y_1, …, Y_N` i.i.d. `μ`, as the finite sum over
samples weighted by `∏_j μ(y_j)`; equivalently, the expectation in display (34) of Park–Pham
(2024) for the multinomial multiset `W` (`sum_prod_mul_sampleCount`). -/
noncomputable def sampleSupMean (μ : Ω → ℝ) (N : ℕ) (Λ : Finset (Ω → ℝ≥0)) : ℝ :=
  ∑ y : Fin N → Ω, (∏ j, μ (y j)) * (sampleSup Λ y : ℝ)

lemma sampleSup_eq_multisetSup (Λ : Finset (Ω → ℝ≥0)) {N : ℕ} (y : Fin N → Ω) :
    sampleSup Λ y = multisetSup Λ (sampleCount y) := by
  unfold sampleSup multisetSup
  congr 1
  funext l
  rw [← sum_fiberwise_of_maps_to (g := y) (t := univ) (fun j _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], sum_const, nsmul_eq_mul]
  rfl

omit [DecidableEq Ω] in
lemma sampleSupMean_nonneg {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (N : ℕ) (Λ : Finset (Ω → ℝ≥0)) :
    0 ≤ sampleSupMean μ N Λ :=
  sum_nonneg fun y _ => mul_nonneg (prod_nonneg fun _ _ => hμ0 _) (sampleSup Λ y).2

omit [DecidableEq Ω] in
/-- Subadditivity in the sample size: a sample of size `m + n` is two independent samples. -/
theorem sampleSupMean_add_le {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (m n : ℕ) (Λ : Finset (Ω → ℝ≥0)) :
    sampleSupMean μ (m + n) Λ ≤ sampleSupMean μ m Λ + sampleSupMean μ n Λ := by
  unfold sampleSupMean
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  have hsplit : ∀ (u : Fin m → Ω) (v : Fin n → Ω),
      (∏ j, μ (Fin.appendEquiv m n (u, v) j)) * (sampleSup Λ (Fin.appendEquiv m n (u, v)) : ℝ) ≤
        (∏ j, μ (u j)) * (∏ j, μ (v j)) * ((sampleSup Λ u : ℝ) + sampleSup Λ v) := by
    intro u v
    have hp : ∏ j, μ (Fin.appendEquiv m n (u, v) j) = (∏ j, μ (u j)) * ∏ j, μ (v j) := by
      rw [Fin.prod_univ_add]
      simp [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]
    have hs : sampleSup Λ (Fin.appendEquiv m n (u, v)) ≤ sampleSup Λ u + sampleSup Λ v := by
      refine Finset.sup_le fun l hl => ?_
      rw [Fin.sum_univ_add]
      simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]
      exact add_le_add (le_sup (f := fun l : Ω → ℝ≥0 => ∑ j, l (u j)) hl)
        (le_sup (f := fun l : Ω → ℝ≥0 => ∑ j, l (v j)) hl)
    rw [hp]
    have h0 : 0 ≤ (∏ j, μ (u j)) * ∏ j, μ (v j) :=
      mul_nonneg (prod_nonneg fun j _ => hμ0 _) (prod_nonneg fun j _ => hμ0 _)
    refine mul_le_mul_of_nonneg_left ?_ h0
    exact_mod_cast hs
  calc ∑ u : Fin m → Ω, ∑ v : Fin n → Ω,
        (∏ j, μ (Fin.appendEquiv m n (u, v) j)) * (sampleSup Λ (Fin.appendEquiv m n (u, v)) : ℝ)
      ≤ ∑ u : Fin m → Ω, ∑ v : Fin n → Ω,
          (∏ j, μ (u j)) * (∏ j, μ (v j)) * ((sampleSup Λ u : ℝ) + sampleSup Λ v) :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => hsplit u v
    _ = (∑ u : Fin m → Ω, (∏ j, μ (u j)) * (sampleSup Λ u : ℝ)) * ∑ v : Fin n → Ω, ∏ j, μ (v j) +
        (∑ u : Fin m → Ω, ∏ j, μ (u j)) *
          ∑ v : Fin n → Ω, (∏ j, μ (v j)) * (sampleSup Λ v : ℝ) := by
        rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun v _ => by ring
    _ = _ := by rw [sum_prod_sample μ hμ1, sum_prod_sample μ hμ1, mul_one, one_mul]

omit [DecidableEq Ω] in
theorem sampleSupMean_mul_le {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (k N : ℕ) (Λ : Finset (Ω → ℝ≥0)) :
    sampleSupMean μ (k * N) Λ ≤ k * sampleSupMean μ N Λ := by
  induction k with
  | zero =>
    simp only [zero_mul, Nat.cast_zero]
    unfold sampleSupMean sampleSup
    simp only [univ_eq_empty, sum_empty]
    rw [show (Λ.sup fun _ => (0 : ℝ≥0)) = 0 from
      le_antisymm (Finset.sup_le fun _ _ => le_rfl) zero_le]
    simp
  | succ k ih =>
    rw [Nat.succ_mul]
    calc sampleSupMean μ (k * N + N) Λ ≤ sampleSupMean μ (k * N) Λ + sampleSupMean μ N Λ :=
          sampleSupMean_add_le hμ0 hμ1 _ _ Λ
      _ ≤ k * sampleSupMean μ N Λ + sampleSupMean μ N Λ := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * sampleSupMean μ N Λ := by push_cast; ring

end MultisetSupremum

/-- **Theorem 3.1** of Park–Pham (2024, p. 1308), with constant `L`, as a predicate, in the form
used for Theorem 1.3. For probability weights `μ` on a finite set `Ω`, `N ≥ 1` and a finite
collection `Λ` of nonnegative weight functions with `E sup_{λ ∈ Λ} ∑_{j ≤ N} λ(Y_j) > 0`
(`Y_1, …, Y_N` i.i.d. `μ`), there is a finite family `G` of multisets such that every sample `y`
with `sup_λ ∑_j λ(y_j) ≥ L E sup_λ ∑_j λ(Y_j)` contains (as a multiset) a member of `G`, and
`∑_{g ∈ G} ∏_x (e N μ(x))^{g(x)} / g(x)! ≤ 1/2` (display (35)).

Deviations (the library's own): the family (34) is restricted to the multisets of samples of size
`N`, which is all that the proof of Theorem 1.3 uses (p. 1309) and makes the predicate weaker;
`G` is finite (stronger); `Λ` is finite; and the hypothesis `E > 0` is added, without which the
statement fails as Theorem 1.2 does (for the printed family the zero multiset is then a member;
the restricted form also fails, e.g. `Ω` a point and `Λ = {0}`, where every `g ≤ N δ` costs
`(e N)^k / k! ≥ 1`). -/
def MultisetSelectorCoverBound (L : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (μ : Ω → ℝ), (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 →
    ∀ N : ℕ, 0 < N → ∀ Λ : Finset (Ω → ℝ≥0), 0 < sampleSupMean μ N Λ →
      ∃ G : Finset (Ω → ℕ),
        (∀ y : Fin N → Ω, L * sampleSupMean μ N Λ ≤ (sampleSup Λ y : ℝ) →
          ∃ g ∈ G, ∀ x, g x ≤ sampleCount y x) ∧
        ∑ g ∈ G, multisetCost (Real.exp 1 * N) μ g ≤ 1 / 2

/-- **Theorem 3.1** of Park–Pham (2024, p. 1308) with `L = 2048`, in the form
`MultisetSelectorCoverBound`. The route is that of Bednorz–Martynek–Meller (2026, Section 5:
Theorems 5.9 and 5.11, Lemma 5.13): the multiset Key Lemma `multinomial_badMultiset_le` at sample
size `384 N`, and subadditivity in the sample size. -/
theorem multisetSelectorCoverBound_2048 : MultisetSelectorCoverBound 2048 := by
  intro Ω _ _ μ hμ0 hμ1 N hN Λ hE
  classical
  set E := sampleSupMean μ N Λ with hEdef
  set a : ℝ := Real.exp 1 * N with ha
  set Large := univ.filter fun y : Fin N → Ω => 2048 * E ≤ (sampleSup Λ y : ℝ) with hLarge
  set F := Large.image fun y => sampleCount y with hF
  by_cases hsmall : IsMultisetSmall a μ F
  · obtain ⟨G, hG, hc⟩ := hsmall
    refine ⟨G, fun y hy => ?_, hc⟩
    obtain ⟨g, hg, hle⟩ := hG _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ y, hy⟩))
    exact ⟨g, hg, hle⟩
  exfalso
  have hΛ : Λ.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    simp [hEdef, sampleSupMean, sampleSup] at hE
  have hτ : ∀ r : Ω → ℕ, ∃ l ∈ Λ, multisetSup Λ r = ∑ x, (r x : ℝ≥0) * l x :=
    fun r => exists_mem_eq_sup Λ hΛ _
  choose τ hτmem hτeq using hτ
  set ρ : (Ω → ℕ) → Ω → ℝ := fun r x => (τ r x : ℝ) / (multisetSup Λ r : ℝ) with hρ
  have hFsup : ∀ r ∈ F, 2048 * E ≤ (multisetSup Λ r : ℝ) := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hr
    rw [← sampleSup_eq_multisetSup]
    exact (mem_filter.1 hy).2
  have hτreal : ∀ r, (multisetSup Λ r : ℝ) = ∑ x, (r x : ℝ) * (τ r x : ℝ) := by
    intro r
    rw [hτeq r]
    push_cast
    rfl
  have hρ0 : ∀ r ∈ F, ∀ x, 0 ≤ ρ r x := fun r _ x => div_nonneg (τ r x).2 (multisetSup Λ r).2
  have hρ1 : ∀ r ∈ F, ∑ x, (r x : ℝ) * ρ r x = 1 := by
    intro r hr
    have hpos : (0 : ℝ) < multisetSup Λ r := by linarith [hFsup r hr]
    simp only [hρ, mul_div_assoc', ← sum_div, ← hτreal]
    exact div_self hpos.ne'
  set Φ : (Ω → ℕ) → ℝ := fun s => (multisetSup Λ s : ℝ) / (2048 * E) with hΦ
  have hΦ0 : ∀ s, 0 ≤ Φ s := fun s => div_nonneg (multisetSup Λ s).2 (by positivity)
  have hΦ1 : ∀ s, ¬ IsBadMultiset F ρ s → 1 / 2 ≤ Φ s := by
    intro s hs
    unfold IsBadMultiset at hs
    push Not at hs
    obtain ⟨r, hr, hge⟩ := hs
    have hpos : (0 : ℝ) < multisetSup Λ r := by linarith [hFsup r hr]
    have h1 : ∑ x, ((min (r x) (s x) : ℕ) : ℝ) * ρ r x ≤
        (multisetSup Λ s : ℝ) / multisetSup Λ r := by
      simp only [hρ, mul_div_assoc', ← sum_div]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      calc ∑ x, ((min (r x) (s x) : ℕ) : ℝ) * (τ r x : ℝ) ≤ ∑ x, (s x : ℝ) * (τ r x : ℝ) :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
              (by exact_mod_cast min_le_right _ _) (τ r x).2
        _ = ((∑ x, (s x : ℝ≥0) * τ r x : ℝ≥0) : ℝ) := by push_cast; rfl
        _ ≤ multisetSup Λ s := by
            exact_mod_cast le_sup (f := fun l : Ω → ℝ≥0 => ∑ x, (s x : ℝ≥0) * l x) (hτmem r)
    have h2 : (multisetSup Λ r : ℝ) / 2 ≤ multisetSup Λ s := by
      have := hge.trans h1
      rw [le_div_iff₀ hpos] at this
      linarith
    simp only [hΦ]
    rw [le_div_iff₀ (by positivity)]
    linarith [hFsup r hr]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hma : 128 * a ≤ ((384 * N : ℕ) : ℝ) := by
    rw [ha]; push_cast; nlinarith
  have hq := quarter_le_sum_multinomialWeight_mul hμ0 hμ1 (by positivity) hsmall hρ0 hρ1
    (by positivity : 0 < 384 * N) hma hΦ0 hΦ1
  rw [← sum_prod_mul_sampleCount μ (384 * N) Φ] at hq
  have hmean : ∑ y : Fin (384 * N) → Ω, (∏ j, μ (y j)) * Φ (sampleCount y) =
      sampleSupMean μ (384 * N) Λ / (2048 * E) := by
    rw [sampleSupMean, sum_div]
    refine sum_congr rfl fun y _ => ?_
    simp only [hΦ, sampleSup_eq_multisetSup]
    ring
  rw [hmean] at hq
  have hsub := sampleSupMean_mul_le hμ0 hμ1 384 N Λ
  rw [le_div_iff₀ (by positivity)] at hq
  push_cast at hsub
  nlinarith

/-! ### Section 3.2: from Theorem 3.1 to Theorem 1.3 -/

section Reduction

open MeasureTheory

variable {T : Type*} [MeasurableSpace T] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω]

omit [MeasurableSpace T] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- The cells `Set.pi univ (fun j => φ⁻¹{x_j})` of a sample space under a measurable map `φ` into a
finite set: the samples whose image is the sample `x`. -/
lemma setOf_comp_eq_pi {N : ℕ} (φ : T → Ω) (x : Fin N → Ω) :
    {y : Fin N → T | (fun j => φ (y j)) = x} = Set.pi Set.univ fun j => φ ⁻¹' {x j} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_preimage, Set.mem_singleton_iff,
    true_implies]
  exact funext_iff

/-- The law of the image of an i.i.d. sample under a measurable map `φ` into a finite set: the
probability that `(φ(Y_1), …, φ(Y_N)) ∈ S` is `∑_{x ∈ S} ∏_j ν(φ⁻¹{x_j})`. -/
theorem measure_pi_comp_mem (ν : Measure T) [IsProbabilityMeasure ν] {φ : T → Ω}
    (hφ : Measurable φ) {N : ℕ} (S : Set (Fin N → Ω)) [DecidablePred (· ∈ S)] :
    (Measure.pi fun _ : Fin N => ν) {y | (fun j => φ (y j)) ∈ S} =
      ENNReal.ofReal (∑ x : Fin N → Ω,
        (∏ j, (ν (φ ⁻¹' {x j})).toReal) * if x ∈ S then 1 else 0) := by
  classical
  have hset : {y : Fin N → T | (fun j => φ (y j)) ∈ S} =
      ⋃ x ∈ univ.filter (· ∈ S), {y : Fin N → T | (fun j => φ (y j)) = x} := by
    ext y; simp
  have hmeas : ∀ x : Fin N → Ω, MeasurableSet {y : Fin N → T | (fun j => φ (y j)) = x} :=
    fun x => by
      rw [setOf_comp_eq_pi]
      exact MeasurableSet.univ_pi fun j => hφ (measurableSet_singleton _)
  have hd : (↑(univ.filter (· ∈ S)) : Set (Fin N → Ω)).PairwiseDisjoint
      (fun x => {y : Fin N → T | (fun j => φ (y j)) = x}) := by
    intro x _ x' _ hne
    exact Set.disjoint_left.2 fun y h h' =>
      hne ((show (fun j => φ (y j)) = x from h).symm.trans h')
  rw [hset, measure_biUnion_finset hd fun x _ => hmeas x]
  rw [show (∑ x : Fin N → Ω, (∏ j, (ν (φ ⁻¹' {x j})).toReal) * if x ∈ S then 1 else 0) =
      ∑ x ∈ univ.filter (· ∈ S), ∏ j, (ν (φ ⁻¹' {x j})).toReal by
    rw [sum_filter]; exact sum_congr rfl fun x _ => by split_ifs <;> simp]
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => prod_nonneg fun j _ => ENNReal.toReal_nonneg]
  refine sum_congr rfl fun x _ => ?_
  rw [setOf_comp_eq_pi, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg fun j _ =>
    ENNReal.toReal_nonneg]
  refine prod_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Expectations of functions of the image sample: `E h(φ(Y_1), …, φ(Y_N))` is the finite sum
`∑_x ∏_j ν(φ⁻¹{x_j}) h(x)`, and the function is integrable. -/
theorem integrable_integral_pi_comp (ν : Measure T) [IsProbabilityMeasure ν] {φ : T → Ω}
    (hφ : Measurable φ) {N : ℕ} (h : (Fin N → Ω) → ℝ) :
    Integrable (fun y : Fin N → T => h fun j => φ (y j)) (Measure.pi fun _ => ν) ∧
      ∫ y, h (fun j => φ (y j)) ∂(Measure.pi fun _ => ν) =
        ∑ x : Fin N → Ω, (∏ j, (ν (φ ⁻¹' {x j})).toReal) * h x := by
  classical
  set A : (Fin N → Ω) → Set (Fin N → T) := fun x => {y | (fun j => φ (y j)) = x} with hA
  have hmeas : ∀ x, MeasurableSet (A x) := fun x => by
    simp only [hA]
    rw [setOf_comp_eq_pi]
    exact MeasurableSet.univ_pi fun j => hφ (measurableSet_singleton _)
  have hfun : (fun y : Fin N → T => h fun j => φ (y j)) =
      fun y => ∑ x : Fin N → Ω, (A x).indicator (fun _ => h x) y := by
    funext y
    rw [sum_eq_single (fun j => φ (y j))]
    · simp [hA]
    · intro x _ hx
      simp only [hA, Set.indicator_apply_eq_zero, Set.mem_ofPred_eq]
      exact fun h' => absurd h'.symm hx
    · simp
  have hint : ∀ x ∈ (univ : Finset (Fin N → Ω)),
      Integrable ((A x).indicator fun _ => h x) (Measure.pi fun _ : Fin N => ν) :=
    fun x _ => MeasureTheory.Integrable.indicator (MeasureTheory.integrable_const _) (hmeas x)
  refine ⟨hfun ▸ integrable_finsetSum _ hint, ?_⟩
  rw [hfun, integral_finsetSum _ hint]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_indicator_const _ (hmeas x), smul_eq_mul, measureReal_def]
  simp only [hA]
  rw [setOf_comp_eq_pi, Measure.pi_pi, ENNReal.toReal_prod]

/-- **Theorem 3.1 implies Theorem 1.3** (Park–Pham 2024, Section 3.2, pp. 1309–1311), with
`L + 1` in place of the paper's `2L`, and with cells of `ν`-measure zero handled (every `L' > L`
is `finiteClassCoverBound_of_multisetSelectorCoverBound_of_lt` in the module
`EmpiricalProcess.Literature.ParkPhamDiscretization`).

The proof discretizes: for `δ = E/2` (`E = E sup_f Z_f`) each `f ∈ F` is replaced by
`λ_f = δ ⌊f/δ⌋` on the finitely many cells of the level sets of `(⌊f/δ⌋)_{f ∈ F}`, the sample is
pushed to the cells, Theorem 3.1 gives a cover `G` of the large samples, and each `G` gives the
witness event of `sum_prod_witnessEvent_le`.

On null cells (a correction to p. 1310): the paper's `g̃_G(x) = log(N μ(x)/G(x))` is `-∞` when
`μ(x) = 0 < G(x)`. Here every `G` that meets a null cell is discarded, and one pair
`(1_{T₀}, 1/N)` is added, where `T₀` is the union of the null cells; its event
`{some Y_j ∈ T₀}` has probability `0`, and the inclusion of the large-supremum event in the union
of the events stays exact.

The sample space is any measurable space (in `Type`); no topology is used. The reading of
"`F ⊆ L^∞(T)`" as `ν`-essentially bounded follows by adding the same kind of null-set pair, with
the same constant (`positiveEmpiricalCover_of_aeBounded` in the module
`EmpiricalProcess.Literature.ParkPhamInfiniteClasses`). -/
theorem positiveEmpiricalCover_of_multisetSelectorCoverBound {L : ℝ} (hL : 0 ≤ L)
    (h : MultisetSelectorCoverBound L) {T : Type} [MeasurableSpace T] (ν : Measure T)
    [IsProbabilityMeasure ν] (N : ℕ) (hN : 0 < N) (F : Finset (T → ℝ≥0))
    (hF : ∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C)
    (hE : 0 < ∫ y, empSup N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    ∃ (κ : Type) (_ : Countable κ) (g : κ → T → ℝ≥0) (t : κ → ℝ),
      (∀ k, Measurable (g k)) ∧ (∀ k, 0 < t k) ∧
      {y | (L + 1) * ∫ y, empSup N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSup N F y} ⊆
        ⋃ k, {y | t k ≤ empZ N (g k) y} ∧
      ∑' k, (Measure.pi fun _ : Fin N => ν) {y | t k ≤ empZ N (g k) y} ≤ 1 / 2 := by
  classical
  set ν' := Measure.pi fun _ : Fin N => ν with hν'
  set E := ∫ y, empSup N F y ∂ν' with hEdef
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- a common bound and the discretization step
  have hb : ∀ f ∈ F, ∃ C : ℝ≥0, ∀ x, f x ≤ C := fun f hf => (hF f hf).2
  choose! Cf hCf using hb
  set C : ℝ≥0 := F.sup Cf with hC
  have hfC : ∀ f ∈ F, ∀ y, f y ≤ C := fun f hf y => (hCf f hf y).trans (le_sup hf)
  set δ : ℝ := E / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set K : ℕ := ⌊(C : ℝ) / δ⌋₊ with hK
  set Ω := {f // f ∈ F} → Fin (K + 1)
  set φ : T → Ω := fun y f => ⟨min ⌊(f.1 y : ℝ) / δ⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩
    with hφdef
  have hφ : Measurable φ := by
    refine measurable_pi_iff.2 fun f => ?_
    have h1 : Measurable fun y => ⌊(f.1 y : ℝ) / δ⌋₊ :=
      ((measurable_coe_nnreal_real.comp (hF f.1 f.2).1).div_const δ).nat_floor
    exact (measurable_of_countable (fun n : ℕ =>
      (⟨min n K, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (K + 1)))).comp h1
  have hfloor : ∀ y (f : {f // f ∈ F}), ((φ y f : ℕ) : ℝ) = ⌊(f.1 y : ℝ) / δ⌋₊ := by
    intro y f
    have : ⌊(f.1 y : ℝ) / δ⌋₊ ≤ K := by
      refine Nat.floor_le_floor ?_
      gcongr
      exact_mod_cast hfC f.1 f.2 y
    simp only [hφdef, min_eq_left this]
  set lam : {f // f ∈ F} → Ω → ℝ≥0 := fun f k => (Real.toNNReal δ) * ((k f : ℕ) : ℝ≥0) with hlam
  have hlamR : ∀ y f, (lam f (φ y) : ℝ) = δ * ⌊(f.1 y : ℝ) / δ⌋₊ := by
    intro y f
    simp only [hlam, NNReal.coe_mul, Real.coe_toNNReal _ hδ0.le, NNReal.coe_natCast]
    rw [hfloor]
  have hlo : ∀ y f, (lam f (φ y) : ℝ) ≤ f.1 y := by
    intro y f
    rw [hlamR]
    have := Nat.floor_le (div_nonneg (f.1 y).2 hδ0.le)
    calc δ * ⌊(f.1 y : ℝ) / δ⌋₊ ≤ δ * ((f.1 y : ℝ) / δ) := by gcongr; exact this
      _ = f.1 y := by field_simp
  have hhi : ∀ y f, (f.1 y : ℝ) ≤ lam f (φ y) + δ := by
    intro y f
    rw [hlamR]
    have := Nat.lt_floor_add_one ((f.1 y : ℝ) / δ)
    have h2 : (f.1 y : ℝ) = δ * ((f.1 y : ℝ) / δ) := by field_simp
    nlinarith
  set Λ : Finset (Ω → ℝ≥0) := univ.image lam with hΛ
  set μ : Ω → ℝ := fun k => (ν (φ ⁻¹' {k})).toReal with hμ
  have hμ0 : ∀ k, 0 ≤ μ k := fun k => ENNReal.toReal_nonneg
  have hμ1 : ∑ k, μ k = 1 := by
    simp only [hμ]
    rw [← ENNReal.toReal_sum fun k _ => measure_ne_top _ _,
      sum_measure_preimage_singleton _ fun k _ => hφ (measurableSet_singleton _)]
    simp
  -- the discrete supremum against the empirical supremum
  have hR1 : ∀ y : Fin N → T, (sampleSup Λ (fun j => φ (y j)) : ℝ) ≤ N * empSup N F y := by
    intro y
    have : sampleSup Λ (fun j => φ (y j)) ≤
        (N : ℝ≥0) * F.sup fun f => (N : ℝ≥0)⁻¹ * ∑ i, f (y i) := by
      refine Finset.sup_le fun l hl => ?_
      obtain ⟨f, -, rfl⟩ := mem_image.1 hl
      calc ∑ j, lam f (φ (y j)) ≤ ∑ j, f.1 (y j) := sum_le_sum fun j _ => by
            have := hlo (y j) f
            exact_mod_cast this
        _ = (N : ℝ≥0) * ((N : ℝ≥0)⁻¹ * ∑ i, f.1 (y i)) := by
            rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hN.ne'), one_mul]
        _ ≤ _ := by
            gcongr
            exact le_sup (f := fun f : T → ℝ≥0 => (N : ℝ≥0)⁻¹ * ∑ i, f (y i)) f.2
    unfold empSup
    exact_mod_cast this
  have hR2 : ∀ y : Fin N → T, empSup N F y ≤ (sampleSup Λ (fun j => φ (y j)) : ℝ) / N + δ := by
    intro y
    have : (F.sup fun f => (N : ℝ≥0)⁻¹ * ∑ i, f (y i)) ≤
        sampleSup Λ (fun j => φ (y j)) / N + Real.toNNReal δ := by
      refine Finset.sup_le fun f hf => ?_
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [Real.coe_toNNReal _ hδ0.le]
      have hs : (∑ j, (lam ⟨f, hf⟩ (φ (y j)) : ℝ)) ≤ sampleSup Λ (fun j => φ (y j)) := by
        have := le_sup (f := fun l : Ω → ℝ≥0 => ∑ j, l (φ (y j)))
          (mem_image_of_mem lam (mem_univ ⟨f, hf⟩))
        exact_mod_cast this
      calc (N : ℝ)⁻¹ * ∑ i, (f (y i) : ℝ) ≤ (N : ℝ)⁻¹ * ∑ i, ((lam ⟨f, hf⟩ (φ (y i)) : ℝ) + δ) := by
            gcongr with i
            exact hhi (y i) ⟨f, hf⟩
        _ = (N : ℝ)⁻¹ * ∑ i, (lam ⟨f, hf⟩ (φ (y i)) : ℝ) + δ := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
            field_simp
        _ ≤ (sampleSup Λ (fun j => φ (y j)) : ℝ) / N + δ := by
            rw [inv_mul_eq_div]
            gcongr
    unfold empSup
    have h' : (((sampleSup Λ (fun j => φ (y j)) / N + Real.toNNReal δ : ℝ≥0)) : ℝ) =
        (sampleSup Λ (fun j => φ (y j)) : ℝ) / N + δ := by
      push_cast
      rw [Real.coe_toNNReal _ hδ0.le]
    rw [← h']
    exact_mod_cast this
  -- the discrete mean
  set Ed := sampleSupMean μ N Λ with hEd
  have hEint : Integrable (empSup N F) ν' := Integrable.of_integral_ne_zero hE.ne'
  obtain ⟨hDint, hDeq⟩ := integrable_integral_pi_comp ν hφ (N := N)
    (fun x => (sampleSup Λ x : ℝ))
  have hEd_eq : Ed = ∫ y, (sampleSup Λ (fun j => φ (y j)) : ℝ) ∂ν' := by
    rw [hDeq, hEd, sampleSupMean]
  have hEd_le : Ed ≤ N * E := by
    rw [hEd_eq, hEdef, ← integral_const_mul]
    exact integral_mono hDint (hEint.const_mul _) hR1
  have hEd_ge : N * E / 2 ≤ Ed := by
    have hle : ∀ y, (N : ℝ) * empSup N F y - N * δ ≤ (sampleSup Λ (fun j => φ (y j)) : ℝ) := by
      intro y
      have := hR2 y
      have h2 : (N : ℝ) * ((sampleSup Λ (fun j => φ (y j)) : ℝ) / N) =
          sampleSup Λ (fun j => φ (y j)) := by field_simp
      nlinarith
    have hint : Integrable (fun y => (N : ℝ) * empSup N F y - N * δ) ν' :=
      (hEint.const_mul _).sub (integrable_const _)
    have := integral_mono hint hDint hle
    rw [integral_sub (hEint.const_mul _) (integrable_const _), integral_const_mul,
      integral_const] at this
    simp only [probReal_univ, one_smul] at this
    rw [hEd_eq]
    rw [hδ] at this
    linarith
  have hEdpos : 0 < Ed := by
    have : 0 < (N : ℝ) * E / 2 := by positivity
    linarith
  -- Theorem 3.1
  obtain ⟨G, hGcov, hGcost⟩ := h Ω μ hμ0 hμ1 N hN Λ hEdpos
  have hcost0 : ∀ g, 0 ≤ multisetCost (Real.exp 1 * N) μ g :=
    multisetCost_nonneg (by positivity) hμ0
  have hG0 : ∀ g ∈ G, g ≠ 0 := by
    rintro g hg rfl
    have := single_le_sum (fun g _ => hcost0 g) hg
    rw [multisetCost_zero] at this
    linarith
  set G' := G.filter fun g => ∀ x, 0 < g x → 0 < μ x with hG'
  -- the pairs `(g, t)`
  set gfun : Option {g // g ∈ G'} → T → ℝ≥0 := fun k => k.elim
    (fun y => if μ (φ y) = 0 then 1 else 0)
    (fun g y => (witnessFunction μ N g.1 (φ y)).toNNReal) with hgfun
  set tfun : Option {g // g ∈ G'} → ℝ := fun k => k.elim (1 / N)
    (fun g => witnessLevel μ N g.1 / N) with htfun
  -- the events in terms of the image sample
  have hevnone : ∀ y : Fin N → T, tfun none ≤ empZ N (gfun none) y ↔
      ∃ j, μ (φ (y j)) = 0 := by
    intro y
    simp only [htfun, hgfun, Option.elim, empZ]
    rw [show (1 : ℝ) / N = (N : ℝ)⁻¹ * 1 by ring, mul_le_mul_iff_of_pos_left (inv_pos.2 hN')]
    constructor
    · intro hs
      by_contra hne
      push Not at hne
      have : ∑ i, (((if μ (φ (y i)) = 0 then (1 : ℝ≥0) else 0) : ℝ≥0) : ℝ) = 0 :=
        sum_eq_zero fun i _ => by simp [hne i]
      linarith
    · rintro ⟨j, hj⟩
      have := single_le_sum (f := fun i => (((if μ (φ (y i)) = 0 then (1 : ℝ≥0) else 0) :
        ℝ≥0) : ℝ)) (fun i _ => by positivity) (mem_univ j)
      simpa [hj] using this
  have hevsome : ∀ (g : {g // g ∈ G'}) (y : Fin N → T), tfun (some g) ≤ empZ N (gfun (some g)) y ↔
      witnessLevel μ N g.1 ≤ ∑ j, witnessFunction μ N g.1 (φ (y j)) := by
    intro g y
    simp only [htfun, hgfun, Option.elim, empZ]
    rw [sum_congr rfl fun j _ => Real.coe_toNNReal _ (witnessFunction_nonneg hμ0 N g.1 _),
      div_eq_inv_mul]
    exact mul_le_mul_iff_of_pos_left (inv_pos.2 hN')
  refine ⟨Option {g // g ∈ G'}, inferInstance, gfun, tfun, fun k => ?_, fun k => ?_, ?_, ?_⟩
  · -- measurability
    cases k with
    | none => exact (measurable_of_countable (fun k : Ω =>
        if μ k = 0 then (1 : ℝ≥0) else 0)).comp hφ
    | some g => exact (measurable_of_countable (fun k : Ω =>
        (witnessFunction μ N g.1 k).toNNReal)).comp hφ
  · -- positivity of the levels
    cases k with
    | none => simp only [htfun, Option.elim]; positivity
    | some g =>
      simp only [htfun, Option.elim]
      refine div_pos ?_ hN'
      obtain ⟨x, hx⟩ : ∃ x, g.1 x ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hG0 g.1 (mem_filter.1 g.2).1 (funext hall)
      have hgx : 0 < g.1 x := Nat.pos_of_ne_zero hx
      have hμx : 0 < μ x := (mem_filter.1 g.2).2 x hgx
      have hwx : 0 < witnessFunction μ N g.1 x := by
        unfold witnessFunction
        refine Real.log_pos ?_
        have : 0 < (g.1 x : ℝ) / (N * μ x) := by
          have : (0 : ℝ) < g.1 x := by exact_mod_cast hgx
          positivity
        linarith
      unfold witnessLevel
      calc (0 : ℝ) < (g.1 x : ℝ) * witnessFunction μ N g.1 x := by
            have : (0 : ℝ) < g.1 x := by exact_mod_cast hgx
            positivity
        _ ≤ ∑ x, (g.1 x : ℝ) * witnessFunction μ N g.1 x :=
            single_le_sum (f := fun x => (g.1 x : ℝ) * witnessFunction μ N g.1 x)
              (fun x _ => mul_nonneg (Nat.cast_nonneg _) (witnessFunction_nonneg hμ0 N g.1 x))
              (mem_univ x)
  · -- the inclusion
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    have hlarge : L * Ed ≤ (sampleSup Λ (fun j => φ (y j)) : ℝ) := by
      have h2 := hR2 y
      have h3 : (N : ℝ) * ((sampleSup Λ (fun j => φ (y j)) : ℝ) / N) =
          sampleSup Λ (fun j => φ (y j)) := by field_simp
      have h4 : (N : ℝ) * ((L + 1) * E) - N * δ ≤ sampleSup Λ (fun j => φ (y j)) := by
        nlinarith
      have h5 : L * Ed ≤ L * (N * E) := mul_le_mul_of_nonneg_left hEd_le hL
      rw [hδ] at h4
      nlinarith
    obtain ⟨g, hg, hgle⟩ := hGcov _ hlarge
    by_cases hgG : ∀ x, 0 < g x → 0 < μ x
    · refine ⟨some ⟨g, mem_filter.2 ⟨hg, hgG⟩⟩, ?_⟩
      rw [hevsome]
      exact witnessLevel_le_of_le_sampleCount hμ0 hgle
    · refine ⟨none, ?_⟩
      rw [hevnone]
      push Not at hgG
      obtain ⟨x₀, hgx₀, hμx₀⟩ := hgG
      have hμ0' : μ x₀ = 0 := le_antisymm hμx₀ (hμ0 x₀)
      have hc := (hgx₀.trans_le (hgle x₀))
      unfold sampleCount at hc
      obtain ⟨j, hj⟩ := card_pos.1 hc
      have hj' := (mem_filter.1 hj).2
      simp only at hj'
      exact ⟨j, by rw [hj']; exact hμ0'⟩
  · -- the total probability
    have hπ : ∀ x : Fin N → Ω, ∏ j, (ν (φ ⁻¹' {x j})).toReal = ∏ j, μ (x j) := fun x => rfl
    have hnone : ν' {y | tfun none ≤ empZ N (gfun none) y} = 0 := by
      have hset : {y | tfun none ≤ empZ N (gfun none) y} =
          {y : Fin N → T | (fun j => φ (y j)) ∈ {x : Fin N → Ω | ∃ j, μ (x j) = 0}} := by
        ext y; simp only [Set.mem_ofPred_eq]; exact hevnone y
      rw [hset, hν', measure_pi_comp_mem ν hφ]
      rw [ENNReal.ofReal_eq_zero]
      refine (sum_eq_zero fun x _ => ?_).le
      split_ifs with hx
      · obtain ⟨j, hj⟩ := hx
        rw [hπ, prod_eq_zero (mem_univ j) hj, zero_mul]
      · rw [mul_zero]
    have hsome : ∀ g : {g // g ∈ G'}, ν' {y | tfun (some g) ≤ empZ N (gfun (some g)) y} ≤
        ENNReal.ofReal (multisetCost (Real.exp 1 * N) μ g.1) := by
      intro g
      have hset : {y | tfun (some g) ≤ empZ N (gfun (some g)) y} =
          {y : Fin N → T | (fun j => φ (y j)) ∈ {x : Fin N → Ω |
            witnessLevel μ N g.1 ≤ ∑ j, witnessFunction μ N g.1 (x j)}} := by
        ext y; simp only [Set.mem_ofPred_eq]; exact hevsome g y
      rw [hset, hν', measure_pi_comp_mem ν hφ]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hπ, Set.mem_ofPred_eq]
      exact sum_prod_witnessEvent_le hμ0 hμ1 hN (mem_filter.1 g.2).2
    rw [tsum_fintype, Fintype.sum_option, hnone, zero_add]
    calc ∑ g : {g // g ∈ G'}, ν' {y | tfun (some g) ≤ empZ N (gfun (some g)) y}
        ≤ ∑ g : {g // g ∈ G'}, ENNReal.ofReal (multisetCost (Real.exp 1 * N) μ g.1) :=
          sum_le_sum fun g _ => hsome g
      _ = ENNReal.ofReal (∑ g ∈ G', multisetCost (Real.exp 1 * N) μ g) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun g _ => hcost0 g]
          exact sum_coe_sort G' fun g => ENNReal.ofReal (multisetCost (Real.exp 1 * N) μ g)
      _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun g _ _ => hcost0 g).trans hGcost)
      _ = 1 / 2 := by
          rw [ENNReal.ofReal_div_of_pos two_pos]
          simp

/-- **Theorem 3.1 implies Theorem 1.3** in the form of the predicate `PositiveEmpiricalCoverBound`
(Polish sample space), a special case of `positiveEmpiricalCover_of_multisetSelectorCoverBound`. -/
theorem positiveEmpiricalCoverBound_of_multisetSelectorCoverBound {L : ℝ} (hL : 0 ≤ L)
    (h : MultisetSelectorCoverBound L) : PositiveEmpiricalCoverBound (L + 1) :=
  fun _ _ _ _ _ ν _ N hN F hF hE =>
    positiveEmpiricalCover_of_multisetSelectorCoverBound hL h ν N hN F hF hE

/-- **Theorem 1.3** of Park–Pham (2024, p. 1295) with `L = 2049`: positive empirical processes.
For a Borel probability `ν` on a Polish space, `N ≥ 1` and a finite class `F` of bounded
measurable nonnegative functions with `E sup_{f ∈ F} Z_f > 0`, the event
`{sup_f Z_f ≥ 2049 E sup_f Z_f}` is covered by events `{Z_g ≥ t}` (`g ≥ 0` measurable, `t > 0`)
of total probability at most `1/2`. The topology of the sample space is not used. -/
theorem positiveEmpiricalCoverBound_2049 : PositiveEmpiricalCoverBound 2049 := by
  have h := positiveEmpiricalCoverBound_of_multisetSelectorCoverBound (L := 2048) (by norm_num)
    multisetSelectorCoverBound_2048
  norm_num at h
  exact h

/-- **Theorem 1.3** of Park–Pham (2024, p. 1295) as stated: some universal `L > 0`. -/
theorem exists_positiveEmpiricalCoverBound : ∃ L : ℝ, 0 < L ∧ PositiveEmpiricalCoverBound L :=
  ⟨2049, by norm_num, positiveEmpiricalCoverBound_2049⟩

end Reduction

/-! ### Non-vacuity -/

section Examples

open MeasureTheory

/-- The weights `μ(true) = 1/4096`, `μ(false) = 4095/4096` on `Bool`. -/
private noncomputable def exWeight : Bool → ℝ := fun b => if b then 1 / 4096 else 4095 / 4096

/-- The single weight function `λ = 1_{true}` on `Bool`. -/
private noncomputable def exLambda : Finset (Bool → ℝ≥0) := {fun b => if b then 1 else 0}

private lemma sampleSupMean_exWeight : sampleSupMean exWeight 1 exLambda = 1 / 4096 := by
  unfold sampleSupMean sampleSup exLambda exWeight
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp

/-- Non-vacuity of Theorem 3.1 (`multisetSelectorCoverBound_2048`): for `Ω = Bool`,
`μ(true) = 1/4096`, `N = 1` and `Λ = {1_{true}}`, the mean is `1/4096 > 0` and the sample
`(true)` lies in the large family (`1 ≥ 2048/4096`), so the cover is nonempty. -/
theorem multisetSelectorCover_example :
    0 < sampleSupMean exWeight 1 exLambda ∧
      (2048 * sampleSupMean exWeight 1 exLambda ≤
        (sampleSup exLambda (fun _ : Fin 1 => true) : ℝ)) ∧
      ∃ G : Finset (Bool → ℕ),
        (∀ y : Fin 1 → Bool, 2048 * sampleSupMean exWeight 1 exLambda ≤
            (sampleSup exLambda y : ℝ) → ∃ g ∈ G, ∀ x, g x ≤ sampleCount y x) ∧
          ∑ g ∈ G, multisetCost (Real.exp 1 * (1 : ℕ)) exWeight g ≤ 1 / 2 := by
  have hE := sampleSupMean_exWeight
  have hpos : 0 < sampleSupMean exWeight 1 exLambda := by rw [hE]; norm_num
  refine ⟨hpos, ?_, multisetSelectorCoverBound_2048 Bool exWeight
    (fun b => by unfold exWeight; split_ifs <;> norm_num) (by simp [exWeight]; norm_num) 1
    one_pos exLambda hpos⟩
  rw [hE]
  simp [sampleSup, exLambda]
  norm_num

private lemma exWeight_nonneg (b : Bool) : 0 ≤ exWeight b := by
  unfold exWeight; split_ifs <;> norm_num

private lemma sum_exWeight : ∑ b, exWeight b = 1 := by simp [exWeight]; norm_num

/-- `ν = Bernoulli(1/4096)` on `Bool`, with masses `exWeight`. -/
private noncomputable def exMeasure : Measure Bool :=
  (PMF.ofFintype (fun b => ENNReal.ofReal (exWeight b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => exWeight_nonneg b, sum_exWeight,
      ENNReal.ofReal_one])).toMeasure

private instance : IsProbabilityMeasure exMeasure := by
  unfold exMeasure; infer_instance

/-- The class `F = {1_{true}}` on `Bool`. -/
private noncomputable def exClass : Finset (Bool → ℝ≥0) := {fun b => if b then 1 else 0}

private lemma exMeasure_singleton (b : Bool) : (exMeasure (id ⁻¹' {b})).toReal = exWeight b := by
  unfold exMeasure
  rw [Set.preimage_id, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (exWeight_nonneg b)]

private lemma integral_empSup_exClass :
    ∫ y, empSup 1 exClass y ∂(Measure.pi fun _ : Fin 1 => exMeasure) = 1 / 4096 := by
  have h := (integrable_integral_pi_comp exMeasure measurable_id (N := 1)
    (empSup 1 exClass)).2
  simp only [id] at h
  rw [h, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp only [Fintype.sum_bool, Equiv.funUnique_symm_apply, Fin.prod_univ_one,
    exMeasure_singleton]
  simp [empSup, exClass]
  unfold exWeight
  norm_num

/-- Non-vacuity of Theorem 1.3 (`positiveEmpiricalCoverBound_2049`): for `T = Bool`,
`ν = Bernoulli(1/4096)`, `N = 1` and `F = {1_{true}}`, the hypotheses hold
(`E sup_f Z_f = 1/4096`), and the large-supremum event `{sup_f Z_f ≥ 2049 E sup_f Z_f}` is
nonempty (it contains the sample `(true)`), so the cover is not trivially empty. -/
theorem positiveEmpiricalCover_example :
    (∀ f ∈ exClass, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) ∧
      0 < ∫ y, empSup 1 exClass y ∂(Measure.pi fun _ : Fin 1 => exMeasure) ∧
      (2049 * ∫ y, empSup 1 exClass y ∂(Measure.pi fun _ : Fin 1 => exMeasure) ≤
        empSup 1 exClass (fun _ => true)) ∧
      ∃ (κ : Type) (_ : Countable κ) (g : κ → Bool → ℝ≥0) (t : κ → ℝ),
        (∀ k, Measurable (g k)) ∧ (∀ k, 0 < t k) ∧
        {y | 2049 * ∫ y, empSup 1 exClass y ∂(Measure.pi fun _ : Fin 1 => exMeasure) ≤
            empSup 1 exClass y} ⊆ ⋃ k, {y | t k ≤ empZ 1 (g k) y} ∧
        ∑' k, (Measure.pi fun _ : Fin 1 => exMeasure) {y | t k ≤ empZ 1 (g k) y} ≤ 1 / 2 := by
  have hF : ∀ f ∈ exClass, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C := by
    intro f hf
    rw [exClass, mem_singleton] at hf
    subst hf
    exact ⟨measurable_of_countable _, 1, fun b => by cases b <;> simp⟩
  have hE := integral_empSup_exClass
  have hpos : 0 < ∫ y, empSup 1 exClass y ∂(Measure.pi fun _ : Fin 1 => exMeasure) := by
    rw [hE]; norm_num
  refine ⟨hF, hpos, ?_, positiveEmpiricalCoverBound_2049 Bool exMeasure 1 one_pos exClass hF hpos⟩
  rw [hE]
  simp [empSup, exClass]
  norm_num

/-- On a one-point set with `μ = 1` and `a = 1`, the family `{δ}` of the single point is not small:
any cover contains `0` or `δ`, each of cost `1 > 1/2`. -/
theorem not_isMultisetSmall_single_unit :
    ¬ IsMultisetSmall 1 (fun _ : Unit => (1 : ℝ)) {fun _ => 1} := by
  rintro ⟨G, hG, hc⟩
  obtain ⟨g, hg, hle⟩ := hG _ (mem_singleton_self _)
  have hcost : multisetCost 1 (fun _ : Unit => (1 : ℝ)) g = 1 := by
    have h1 : g () ≤ 1 := hle ()
    unfold multisetCost
    rw [Fintype.prod_unique]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h | h <;> simp [h]
  have := single_le_sum (f := fun g => multisetCost 1 (fun _ : Unit => (1 : ℝ)) g)
    (fun g _ => multisetCost_nonneg zero_le_one (fun _ => zero_le_one) g) hg
  simp only [hcost] at this
  linarith

/-- Non-vacuity of the multiset Key Lemma (`multinomial_badMultiset_le`): its hypotheses hold for
`Ω` a point, `μ = 1`, `a = 1`, `F = {δ}`, `ρ = 1` and `m = 32`. -/
example : ∑ s ∈ (piAntidiag univ 32).filter
      (IsBadMultiset {fun _ : Unit => 1} (fun _ _ => (1 : ℝ))),
      multinomialWeight (fun _ : Unit => (1 : ℝ)) 32 s ≤ 64 * 1 / (32 : ℕ) :=
  multinomial_badMultiset_le (fun _ => zero_le_one) (by simp) zero_le_one
    not_isMultisetSmall_single_unit (fun _ _ _ => zero_le_one)
    (fun r hr => by rw [mem_singleton.1 hr]; simp) (by norm_num) (by norm_num)

/-- Non-vacuity of `quarter_le_sum_multinomialWeight_mul`, with the same data, `m = 128` and
`Φ = 1`. -/
example : (1 : ℝ) / 4 ≤ ∑ s ∈ piAntidiag univ 128,
    multinomialWeight (fun _ : Unit => (1 : ℝ)) 128 s * 1 :=
  quarter_le_sum_multinomialWeight_mul (fun _ => zero_le_one) (by simp) zero_le_one
    not_isMultisetSmall_single_unit (fun _ _ _ => zero_le_one)
    (fun r hr => by rw [mem_singleton.1 hr]; simp) (by norm_num) (by norm_num)
    (fun _ => zero_le_one) (fun _ _ => by norm_num)

end Examples

end EmpiricalProcess.ParkPham
