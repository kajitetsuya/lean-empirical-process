/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.EntropyHerbst
import EmpiricalProcess.Maximal.TailBoundsTalagrand
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Maxima of sums of independent nonnegative variables

Sources:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: Lemmas 6.4 and 6.5 (p. 3650); the event (28) in
  the proof of Theorem 2.3 (p. 3644).
* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352: Lemmas E.3, E.4 and E.5 (pp. 2339–2340)
  and the proof of Lemma E.4 (pp. 2340–2341).
* van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
  Proposition 2.15.12 (p. 369) with `Sᵢ = 0` (the self-bounding case noted on p. 371), in the
  library's form.

## Setting

Independent rows are the coordinates of a finite product `∏ᵢ Eᵢ` of probability spaces
`(Eᵢ, Pᵢ)`, `i < n`; the nonnegative measurable functions `g_{ij} : Eᵢ → ℝ`, `j < p`, give the
entries `X_{ij} = g_{ij}(xᵢ)`. Write `Z = max_j ∑ᵢ X_{ij}` (`maxColSum`),
`Mᵢ = max_j X_{ij}` (`rowMax`) and `M = max_{i,j} X_{ij}` (`maxEntry`). Any family of
independent random vectors in the nonnegative orthant of `ℝᵖ` is of this form (with `Eᵢ = ℝᵖ`,
`Pᵢ` the law of the `i`-th vector and `g_{ij}` the `j`-th coordinate).

## Main results

1. **Independent events** (`sum_measureReal_le_two_mul`, `measureReal_two_mem_le`): for
   independent events `Bᵢ = {xᵢ ∈ Aᵢ}` with `q = P(⋃ᵢ Bᵢ) ≤ 1/2`, `∑ᵢ P(Bᵢ) ≤ 2q`; for all `q`,
   the probability that at least two of the `Bᵢ` occur is at most `4q²`.
2. **Bounded summands** (`measureReal_maxColSum_ge_le_of_le`; the analogue of [CCK17],
   Lemma E.5): if `X_{ij} ≤ B`, then `P(Z ≥ (1 + η) E Z + τ) ≤ exp(−3ητ/(2(3 + η)B))`.
   `Z/B` is self-bounding, and Proposition 2.15.12 applies with variance proxy `E Z/B + τ/(ηB)`.
   The constant is weaker than in [CCK17], Lemma E.5: the level for probability `e^{−t}` is
   `(1 + η) E Z + B(2/3 + 2/η) t` here and `(1 + η) E Z + B(2/3 + 1/η) t` there.
3. **[CCK16], Lemma 6.5** (= [CCK17], Lemma E.4(ii)): the truncation form
   (`measureReal_maxColSum_ge_le_trunc`): for every level `u > 0`,
   `P(Z ≥ (1 + η) E Z + t) ≤ exp(−3ηt/(4(3 + η)u)) + P(M ≥ t/2) + 4 P(M > u)²`;
   and the paper's form (`measureReal_maxColSum_ge_le_moment`): for `s ≥ 1`, `E[M^s] < ∞`,
   `η, t > 0`, `P(Z ≥ (1 + η) E Z + t) ≤ K(η, s) E[M^s]/t^s` with the explicit constant
   `K(η, s) = 4 + 2^s + (8s(3 + η)/(3eη))^{2s}` (`nonnegDevConst`).
4. **[CCK16], Lemma 6.4** (= [CCK17], Lemma E.3): the truncation form
   (`integral_maxColSum_le_trunc`): if `p ≥ 1` and `P(M > u) ≤ 1/2`,
   `E Z ≤ (e − 1) max_j ∑ᵢ E X_{ij} + u log p + 2 E M`; and the paper's form
   (`integral_maxColSum_le`): for `p ≥ 2`, `E Z ≤ 2 max_j ∑ᵢ E X_{ij} + 5 E[M] log p`.
5. **Toward the third-moment event (28) of [CCK16] for envelopes in `L^q`**
   (`measureReal_maxSum_ge_le_iid`): for i.i.d. data, nonnegative `G_j ≤ H` and `E H^s < ∞`,
   `P(max_j ∑ᵢ G_j(Xᵢ) ≥ (1 + η)(2n max_j E G_j + 5 (n E H^s)^{1/s} log p) + t)`
   `  ≤ K(η, s) n E H^s/t^s`.
   With `G_j = |f_j|³`, `H = F³`, `s = q/3` and `t = (n ‖F‖_q^q/γ)^{3/q}`, this is the uncentred
   event, of probability at least `1 − Kγ`, from which (28) (p. 3644) follows by the triangle
   inequality and `E|f_j|³ ≤ σ²b`; that last step, and the use of (28) in the coupling, are in
   `EmpiricalProcess.SupremumCoupling.EnvelopeEfronRates`.
6. **Non-vacuity** (`measureReal_maxSum_ge_le_example`): standard Gaussian data, `G = (x², |x|)`,
   the unbounded envelope `x² + 1`, `s = 2`.

## Proofs and relation to the sources

No literature result enters as a hypothesis. [CCK16] quote Lemmas 6.4 and 6.5 from [CCK15]
(Chernozhukov, Chetverikov and Kato (2015), *Probab. Theory Related Fields* 162, Lemma 9; not
consulted here) and [CCK17]. The proofs here differ from those cited.

* Lemma 6.5. [CCK17] truncate at `8 E M` and control the remainder by the Hoffmann-Jørgensen
  inequality and a moment inequality of Ledoux and Talagrand. Here the rows are truncated at a
  free level `u` (`truncRow`), the bounded part is handled by item 2, and the remainder
  `∑ᵢ Mᵢ 1{Mᵢ > u}` is at most `M` unless two rows exceed `u`, which has probability at most
  `4 P(M > u)²` by item 1. The level `u = t (E[M^s]/t^s)^{1/(2s)}` gives the paper's form.
* Lemma 6.4. The truncated part is bounded through Jensen's inequality and the moment
  generating function of each column (`integral_maxColSum_le_of_le`:
  `E Z ≤ u log p + (e − 1) max_j ∑ᵢ E X_{ij}` when `X_{ij} ≤ u`), and the remainder by the
  layer-cake formula and item 1 (`sum_lintegral_exceed_le`): `∑ᵢ E[Mᵢ 1{Mᵢ > u}] ≤ 2 E M`
  when `P(M > u) ≤ 1/2`. The level `u = 2 E M` (Markov) gives the paper's form.
* The universal constant of Lemma 6.4 is `K = 5` (with the factor `2` on the mean term); the
  constant of Lemma 6.5 is explicit.

Citation note (checked against the published version of [CCK17]): [CCK16] cite Lemma 6.5 as
"Lemma A.5 in [7]" and Lemma 6.6 as "Lemma A.8 in [7]", where [7] is [CCK17]; in the published
[CCK17] these results are Lemma E.4(ii) (p. 2340) and Lemma C.1 (p. 2332). The numbering cited
by [CCK16] is not that of the published version; the statements agree.

## Not formalized here

The use of item 5 inside the empirical bootstrap coupling of [CCK16], Theorem 2.3, with
envelopes in `L^q` is in `EmpiricalProcess.SupremumCoupling.EnvelopeEfronRates`, not here.
Lemma E.4(i) of [CCK17] (the `ψ_β` form) is not formalized. Lemma 6.6 of [CCK16]
(= [CCK17], Lemma C.1) is proved in `EmpiricalProcess.GaussianApproximation.CLTRectangles`
(`setIntegral_pow_three_le_of_exp_tail`), and in [CCK16]'s form in
`EmpiricalProcess.SupremumCoupling.LocalMaximal`.
-/

namespace EmpiricalProcess
namespace SupremumCoupling

open MeasureTheory ProbabilityTheory Real Set EmpiricalProcess.EntropyMethod
open scoped ENNReal

universe u

variable {n : ℕ} {E : Fin n → Type u}

/-! ### Independent events -/

section Events

variable [∀ i, MeasurableSpace (E i)] {P : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (P i)]

private lemma measureReal_forall_not_mem (A : ∀ i, Set (E i)) (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.pi P).real {x | ∀ i, x i ∉ A i} = ∏ i, (1 - (P i).real (A i)) := by
  have hset : {x : ∀ i, E i | ∀ i, x i ∉ A i} = Set.pi univ (fun i => (A i)ᶜ) := by
    ext x; simp
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← measureReal_def, measureReal_compl (hA i), probReal_univ]

private lemma measureReal_exists_mem (A : ∀ i, Set (E i)) (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.pi P).real {x | ∃ i, x i ∈ A i} = 1 - ∏ i, (1 - (P i).real (A i)) := by
  have hc : {x : ∀ i, E i | ∃ i, x i ∈ A i} = {x | ∀ i, x i ∉ A i}ᶜ := by
    ext x; simp
  have hm : MeasurableSet {x : ∀ i, E i | ∀ i, x i ∉ A i} := by
    have : {x : ∀ i, E i | ∀ i, x i ∉ A i} = ⋂ i, (fun x : ∀ i, E i => x i) ⁻¹' (A i)ᶜ := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i (hA i).compl
  rw [hc, measureReal_compl hm, probReal_univ, measureReal_forall_not_mem A hA]

/-- **Independent events whose union has probability at most `1/2`**: if `q = P(⋃ᵢ Bᵢ) ≤ 1/2`
for the independent events `Bᵢ = {xᵢ ∈ Aᵢ}`, then `∑ᵢ P(Bᵢ) ≤ q/(1 − q) ≤ 2q`. -/
theorem sum_measureReal_le_two_mul (A : ∀ i, Set (E i)) (hA : ∀ i, MeasurableSet (A i))
    (hq : (Measure.pi P).real {x | ∃ i, x i ∈ A i} ≤ 1 / 2) :
    ∑ i, (P i).real (A i) ≤ 2 * (Measure.pi P).real {x | ∃ i, x i ∈ A i} := by
  set q := (Measure.pi P).real {x | ∃ i, x i ∈ A i} with hqdef
  set S := ∑ i, (P i).real (A i) with hS
  have hq0 : 0 ≤ q := measureReal_nonneg
  have h1 : 1 - q ≤ exp (-S) := by
    rw [hqdef, measureReal_exists_mem A hA, sub_sub_cancel, hS, ← Finset.sum_neg_distrib,
      Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · linarith [measureReal_le_one (μ := P i) (s := A i)]
    · exact Real.one_sub_le_exp_neg _
  have h2 : S + 1 ≤ exp S := Real.add_one_le_exp S
  have hpos : 0 < 1 - q := by linarith
  have h3 : exp S * (1 - q) ≤ 1 := by
    calc exp S * (1 - q) ≤ exp S * exp (-S) :=
          mul_le_mul_of_nonneg_left h1 (exp_pos S).le
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  nlinarith

/-- **At least two of the independent events**: `P(∃ i ≠ k, xᵢ ∈ Aᵢ, x_k ∈ A_k) ≤ 4q²`,
`q = P(∃ i, xᵢ ∈ Aᵢ)`. -/
theorem measureReal_two_mem_le (A : ∀ i, Set (E i)) (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.pi P).real {x | ∃ i k, i ≠ k ∧ x i ∈ A i ∧ x k ∈ A k} ≤
      4 * (Measure.pi P).real {x | ∃ i, x i ∈ A i} ^ 2 := by
  set q := (Measure.pi P).real {x | ∃ i, x i ∈ A i} with hqdef
  have hsub : {x : ∀ i, E i | ∃ i k, i ≠ k ∧ x i ∈ A i ∧ x k ∈ A k} ⊆ {x | ∃ i, x i ∈ A i} :=
    fun x ⟨i, _, _, hi, _⟩ => ⟨i, hi⟩
  rcases le_or_gt q (1 / 2) with hq | hq
  · have hpair : ∀ i k, i ≠ k → (Measure.pi P).real {x : ∀ i, E i | x i ∈ A i ∧ x k ∈ A k}
        = (P i).real (A i) * (P k).real (A k) := by
      intro i k hik
      have hset : {x : ∀ i, E i | x i ∈ A i ∧ x k ∈ A k} = Set.pi univ
          (fun l => if l = i ∨ l = k then A l else univ) := by
        ext x
        simp only [mem_ofPred_eq, mem_pi, mem_univ, true_implies]
        constructor
        · rintro ⟨hi, hk⟩ l
          by_cases hli : l = i
          · subst hli; simpa using hi
          · by_cases hlk : l = k
            · subst hlk; simpa using hk
            · simp [hli, hlk]
        · intro h
          exact ⟨by simpa using h i, by simpa using h k⟩
      rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
        Finset.prod_eq_mul_of_mem i k (Finset.mem_univ _) (Finset.mem_univ _) hik]
      · simp [measureReal_def]
      · intro l _ hl
        simp [hl.1, hl.2]
    have hunion : {x : ∀ i, E i | ∃ i k, i ≠ k ∧ x i ∈ A i ∧ x k ∈ A k} ⊆
        ⋃ i, ⋃ k, ⋃ (_ : i ≠ k), {x | x i ∈ A i ∧ x k ∈ A k} := by
      rintro x ⟨i, k, hik, hi, hk⟩
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨i, k, hik, hi, hk⟩
    have hS := sum_measureReal_le_two_mul A hA hq
    have hnn : ∀ i, 0 ≤ (P i).real (A i) := fun i => measureReal_nonneg
    calc (Measure.pi P).real {x | ∃ i k, i ≠ k ∧ x i ∈ A i ∧ x k ∈ A k}
        ≤ ∑ i, ∑ k, (Measure.pi P).real
            (⋃ (_ : i ≠ k), {x : ∀ i, E i | x i ∈ A i ∧ x k ∈ A k}) := by
          refine (measureReal_mono hunion).trans ?_
          refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact measureReal_iUnion_fintype_le _
      _ ≤ ∑ i, ∑ k, (P i).real (A i) * (P k).real (A k) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
          by_cases hik : i = k
          · subst hik
            simp only [ne_eq, not_true_eq_false, iUnion_of_empty, measureReal_empty]
            exact mul_nonneg (hnn i) (hnn i)
          · simp only [ne_eq, hik, not_false_eq_true, iUnion_true]
            rw [hpair i k hik]
      _ = (∑ i, (P i).real (A i)) ^ 2 := by rw [sq, Finset.sum_mul_sum]
      _ ≤ (2 * q) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hnn i) hS 2
      _ = 4 * q ^ 2 := by ring
  · calc (Measure.pi P).real {x | ∃ i k, i ≠ k ∧ x i ∈ A i ∧ x k ∈ A k} ≤ q :=
          measureReal_mono hsub
      _ ≤ 4 * q ^ 2 := by nlinarith

end Events


/-! ### Maxima of sums of nonnegative variables -/

section MaxSums

variable {p : ℕ}

/-- `Z(x) = max_j ∑ᵢ g_{ij}(xᵢ)` (`0` if `p = 0`). -/
noncomputable def maxColSum (g : (i : Fin n) → Fin p → E i → ℝ) (x : ∀ i, E i) : ℝ :=
  ⨆ j, ∑ i, g i j (x i)

/-- `Mᵢ(y) = max_j g_{ij}(y)`. -/
noncomputable def rowMax (g : (i : Fin n) → Fin p → E i → ℝ) (i : Fin n) (y : E i) : ℝ :=
  ⨆ j, g i j y

/-- `M(x) = max_i Mᵢ(xᵢ) = max_{i,j} g_{ij}(xᵢ)`. -/
noncomputable def maxEntry (g : (i : Fin n) → Fin p → E i → ℝ) (x : ∀ i, E i) : ℝ :=
  ⨆ i, rowMax g i (x i)

/-- The sum with the `i`-th variable left out, `max_j ∑_{k ≠ i} g_{kj}(x_k)`. -/
private noncomputable def leaveOut (g : (i : Fin n) → Fin p → E i → ℝ) (i : Fin n)
    (x : ∀ i, E i) : ℝ :=
  ⨆ j, ∑ k ∈ Finset.univ.erase i, g k j (x k)

lemma le_maxColSum (g : (i : Fin n) → Fin p → E i → ℝ) (x : ∀ i, E i) (j : Fin p) :
    ∑ i, g i j (x i) ≤ maxColSum g x :=
  le_ciSup (f := fun j => ∑ i, g i j (x i)) (Finite.bddAbove_range _) j

lemma le_rowMax (g : (i : Fin n) → Fin p → E i → ℝ) (i : Fin n) (y : E i) (j : Fin p) :
    g i j y ≤ rowMax g i y :=
  le_ciSup (f := fun j => g i j y) (Finite.bddAbove_range _) j

lemma rowMax_le_maxEntry (g : (i : Fin n) → Fin p → E i → ℝ) (x : ∀ i, E i) (i : Fin n) :
    rowMax g i (x i) ≤ maxEntry g x :=
  le_ciSup (f := fun i => rowMax g i (x i)) (Finite.bddAbove_range _) i

lemma maxColSum_nonneg {g : (i : Fin n) → Fin p → E i → ℝ} (hg0 : ∀ i j y, 0 ≤ g i j y)
    (x : ∀ i, E i) : 0 ≤ maxColSum g x :=
  Real.iSup_nonneg fun j => Finset.sum_nonneg fun i _ => hg0 i j (x i)

lemma rowMax_nonneg {g : (i : Fin n) → Fin p → E i → ℝ} (hg0 : ∀ i j y, 0 ≤ g i j y)
    (i : Fin n) (y : E i) : 0 ≤ rowMax g i y :=
  Real.iSup_nonneg fun j => hg0 i j y

lemma maxEntry_nonneg {g : (i : Fin n) → Fin p → E i → ℝ} (hg0 : ∀ i j y, 0 ≤ g i j y)
    (x : ∀ i, E i) : 0 ≤ maxEntry g x :=
  Real.iSup_nonneg fun i => rowMax_nonneg hg0 i (x i)

lemma maxColSum_le_card_mul {g : (i : Fin n) → Fin p → E i → ℝ}
    (hg0 : ∀ i j y, 0 ≤ g i j y) (x : ∀ i, E i) : maxColSum g x ≤ n * maxEntry g x := by
  refine Real.iSup_le (fun j => ?_) (mul_nonneg (Nat.cast_nonneg n) (maxEntry_nonneg hg0 x))
  calc ∑ i, g i j (x i) ≤ ∑ _i : Fin n, maxEntry g x :=
        Finset.sum_le_sum fun i _ => (le_rowMax g i (x i) j).trans (rowMax_le_maxEntry g x i)
    _ = n * maxEntry g x := by simp

section Measurable

variable [∀ i, MeasurableSpace (E i)]

lemma measurable_rowMax {g : (i : Fin n) → Fin p → E i → ℝ}
    (hgm : ∀ i j, Measurable (g i j)) (i : Fin n) : Measurable (rowMax g i) :=
  Measurable.iSup fun j => hgm i j

lemma measurable_maxColSum {g : (i : Fin n) → Fin p → E i → ℝ}
    (hgm : ∀ i j, Measurable (g i j)) : Measurable (maxColSum g) :=
  Measurable.iSup fun j => Finset.measurable_sum _ fun i _ =>
    (hgm i j).comp (measurable_pi_apply i)

lemma measurable_maxEntry {g : (i : Fin n) → Fin p → E i → ℝ}
    (hgm : ∀ i j, Measurable (g i j)) : Measurable (maxEntry g) :=
  Measurable.iSup fun i => (measurable_rowMax hgm i).comp (measurable_pi_apply i)

end Measurable

private lemma leaveOut_le (g : (i : Fin n) → Fin p → E i → ℝ)
    (hg0 : ∀ i j y, 0 ≤ g i j y) (i : Fin n) (x : ∀ i, E i) :
    leaveOut g i x ≤ maxColSum g x := by
  refine Real.iSup_le (fun j => ?_) (maxColSum_nonneg hg0 x)
  refine le_trans ?_ (le_maxColSum g x j)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    fun k _ _ => hg0 k j (x k)

private lemma maxColSum_le_leaveOut_add (g : (i : Fin n) → Fin p → E i → ℝ)
    (hg0 : ∀ i j y, 0 ≤ g i j y) (i : Fin n) (x : ∀ i, E i) :
    maxColSum g x ≤ leaveOut g i x + rowMax g i (x i) := by
  refine Real.iSup_le (fun j => ?_) (add_nonneg
    (Real.iSup_nonneg fun j => Finset.sum_nonneg fun k _ => hg0 k j (x k))
    (rowMax_nonneg hg0 i (x i)))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
  exact add_le_add
    (le_ciSup (Finite.bddAbove_range (fun j => ∑ k ∈ Finset.univ.erase i, g k j (x k))) j)
    (le_rowMax g i (x i) j)

private lemma sum_sub_leaveOut_le (g : (i : Fin n) → Fin p → E i → ℝ)
    (x : ∀ i, E i) :
    ∑ i, (maxColSum g x - leaveOut g i x) ≤ maxColSum g x := by
  rcases isEmpty_or_nonempty (Fin p) with hp | hp
  · simp [maxColSum, leaveOut]
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ∑ i, g i j (x i))
  have hj' : maxColSum g x = ∑ i, g i j (x i) := hj.symm
  calc ∑ i, (maxColSum g x - leaveOut g i x) ≤ ∑ i, g i j (x i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hle : ∑ k ∈ Finset.univ.erase i, g k j (x k) ≤ leaveOut g i x :=
          le_ciSup (Finite.bddAbove_range (fun j => ∑ k ∈ Finset.univ.erase i, g k j (x k))) j
        have := Finset.add_sum_erase Finset.univ (fun k => g k j (x k)) (Finset.mem_univ i)
        rw [hj']
        linarith
    _ = maxColSum g x := hj'.symm

private lemma leaveOut_update (g : (i : Fin n) → Fin p → E i → ℝ) (i : Fin n)
    (x : ∀ i, E i) (a : E i) : leaveOut g i (Function.update x i a) = leaveOut g i x := by
  unfold leaveOut
  congr 1
  ext j
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private lemma maxColSum_le_mul_of_le {g : (i : Fin n) → Fin p → E i → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hgB : ∀ i j y, g i j y ≤ B) (x : ∀ i, E i) : maxColSum g x ≤ n * B := by
  refine Real.iSup_le (fun j => ?_) (by positivity)
  calc ∑ i, g i j (x i) ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => hgB i j (x i)
    _ = n * B := by simp

variable [∀ i, MeasurableSpace (E i)] {P : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (P i)]

/-- **Concentration for bounded nonnegative summands** (the analogue of [CCK17], Lemma E.5, in the
`(1 + η)`-form): if `0 ≤ g_{ij} ≤ B`, then for `η > 0` and `τ ≥ 0`,
`P(Z ≥ (1 + η) E Z + τ) ≤ exp(−3ητ/(2(3 + η)B))`. The variable `Z/B` is self-bounding, and the
bound comes from Proposition 2.15.12 of van der Vaart and Wellner (2023) with `Sᵢ = 0` and
variance proxy `E Z/B + τ/(ηB)`. -/
theorem measureReal_maxColSum_ge_le_of_le {g : (i : Fin n) → Fin p → E i → ℝ}
    (hgm : ∀ i j, Measurable (g i j)) (hg0 : ∀ i j y, 0 ≤ g i j y) {B : ℝ} (hB : 0 < B)
    (hgB : ∀ i j y, g i j y ≤ B) {η τ : ℝ} (hη : 0 < η) (hτ : 0 ≤ τ) :
    (Measure.pi P).real {x | (1 + η) * ∫ y, maxColSum g y ∂Measure.pi P + τ ≤ maxColSum g x}
      ≤ exp (-(3 * η * τ / (2 * (3 + η) * B))) := by
  rcases hτ.eq_or_lt with rfl | hτ
  · simp only [mul_zero, zero_div, neg_zero, exp_zero]
    exact measureReal_le_one
  set T : (∀ i, E i) → ℝ := fun x => maxColSum g x / B with hT
  set Ti : Fin n → (∀ i, E i) → ℝ := fun i x => leaveOut g i x / B with hTi
  have hrow : ∀ i y, rowMax g i y ≤ B := fun i y =>
    Real.iSup_le (fun j => hgB i j y) hB.le
  have hTb : IsBoundedMeasurable T := by
    refine ⟨(measurable_maxColSum hgm).div_const B, n, fun x => ?_⟩
    rw [abs_of_nonneg (div_nonneg (maxColSum_nonneg hg0 x) hB.le), div_le_iff₀ hB]
    exact maxColSum_le_mul_of_le hB.le hgB x
  have hTib : ∀ i, IsBoundedMeasurable (Ti i) := by
    intro i
    refine ⟨(Measurable.iSup fun j => Finset.measurable_sum _ fun k _ =>
      (hgm k j).comp (measurable_pi_apply k)).div_const B, n, fun x => ?_⟩
    have h0 : 0 ≤ leaveOut g i x :=
      Real.iSup_nonneg fun j => Finset.sum_nonneg fun k _ => hg0 k j (x k)
    rw [abs_of_nonneg (div_nonneg h0 hB.le), div_le_iff₀ hB]
    exact (leaveOut_le g hg0 i x).trans (maxColSum_le_mul_of_le hB.le hgB x)
  set a := ∫ y, T y ∂Measure.pi P with ha
  have hσ : 0 ≤ τ / B / η := by positivity
  have hH : SelfBoundingHyp P T Ti (fun _ _ => 0) 0 (τ / B / η) :=
    { bm_T := hTb
      bm_Ti := hTib
      bm_S := fun _ => IsBoundedMeasurable.const 0
      Ti_update := fun i x a => by simp only [hTi, leaveOut_update]
      S_le := fun i x => by
        simp only [hT, hTi, ← sub_div]
        exact div_nonneg (sub_nonneg.2 (leaveOut_le g hg0 i x)) hB.le
      sub_le_one := fun i x => by
        simp only [hT, hTi, ← sub_div]
        rw [div_le_one hB]
        linarith [maxColSum_le_leaveOut_add g hg0 i x, hrow i (x i)]
      coordInt_S_nonneg := fun i x => by simp [coordInt]
      S_le_u := fun _ _ => le_rfl
      u_nonneg := le_rfl
      sum_le := fun x => by
        simp only [hT, hTi, ← sub_div, ← Finset.sum_div]
        exact div_le_div_of_nonneg_right (sum_sub_leaveOut_le g x) hB.le
      sum_coordInt_sq_le := fun x => by simpa [coordInt] using hσ }
  have ha0 : 0 ≤ a := hH.integral_nonneg
  have hv : (1 + 0) * a + τ / B / η = a + τ / B / η := by ring
  have hmain := hH.measureReal_ge_le (t := η * (a + τ / B / η)) (by positivity)
  rw [hv] at hmain
  have hvpos : 0 < a + τ / B / η := by positivity
  have hdiv : η * (a + τ / B / η) / (a + τ / B / η) = η := by field_simp
  rw [hdiv] at hmain
  have hint : ∫ y, maxColSum g y ∂Measure.pi P = B * a := by
    rw [ha, hT, integral_div]; field_simp
  have hsub : {x | (1 + η) * ∫ y, maxColSum g y ∂Measure.pi P + τ ≤ maxColSum g x} ⊆
      {x | a + η * (a + τ / B / η) ≤ T x} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    rw [hint] at hx
    simp only [hT]
    rw [le_div_iff₀ hB]
    have : (a + η * (a + τ / B / η)) * B = (1 + η) * (B * a) + τ := by
      field_simp; ring
    linarith
  refine (measureReal_mono hsub).trans (hmain.trans ?_)
  refine exp_le_exp.2 ?_
  rw [neg_mul]
  refine neg_le_neg ?_
  have hh := TailBounds.sq_div_le_bennettH_one_add hη.le
  have hlow : 3 * η * τ / (2 * (3 + η) * B) ≤
      (a + τ / B / η) * (η ^ 2 / (2 * (1 + η / 3))) := by
    have e1 : (a + τ / B / η) * (η ^ 2 / (2 * (1 + η / 3)))
        = (a * η + τ / B) * (3 * η / (2 * (3 + η))) := by
      field_simp
    have e2 : 3 * η * τ / (2 * (3 + η) * B) = τ / B * (3 * η / (2 * (3 + η))) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  exact hlow.trans (mul_le_mul_of_nonneg_left hh hvpos.le)

end MaxSums

/-! ### Truncation of the rows -/

section Truncation

variable {p : ℕ}

/-- The truncation `g_{ij} 1{Mᵢ ≤ u}` of the `i`-th row at level `u`. -/
noncomputable def truncRow (g : (i : Fin n) → Fin p → E i → ℝ) (u : ℝ) :
    (i : Fin n) → Fin p → E i → ℝ :=
  fun i j y => if rowMax g i y ≤ u then g i j y else 0

/-- The part of the rows above level `u`, `∑ᵢ Mᵢ 1{Mᵢ > u}`. -/
noncomputable def exceedRows (g : (i : Fin n) → Fin p → E i → ℝ) (u : ℝ) (x : ∀ i, E i) : ℝ :=
  ∑ i, if u < rowMax g i (x i) then rowMax g i (x i) else 0

lemma truncRow_nonneg {g : (i : Fin n) → Fin p → E i → ℝ} (hg0 : ∀ i j y, 0 ≤ g i j y)
    (u : ℝ) (i : Fin n) (j : Fin p) (y : E i) : 0 ≤ truncRow g u i j y := by
  unfold truncRow; split_ifs <;> simp [hg0]

lemma truncRow_le {g : (i : Fin n) → Fin p → E i → ℝ} {u : ℝ} (hu : 0 ≤ u) (i : Fin n)
    (j : Fin p) (y : E i) : truncRow g u i j y ≤ u := by
  unfold truncRow; split_ifs with h
  · exact (le_rowMax g i y j).trans h
  · exact hu

lemma truncRow_le_self {g : (i : Fin n) → Fin p → E i → ℝ} (hg0 : ∀ i j y, 0 ≤ g i j y)
    (u : ℝ) (i : Fin n) (j : Fin p) (y : E i) : truncRow g u i j y ≤ g i j y := by
  unfold truncRow; split_ifs <;> simp [hg0]

lemma maxColSum_truncRow_le {g : (i : Fin n) → Fin p → E i → ℝ} (hg0 : ∀ i j y, 0 ≤ g i j y)
    (u : ℝ) (x : ∀ i, E i) : maxColSum (truncRow g u) x ≤ maxColSum g x :=
  Real.iSup_le (fun j => (Finset.sum_le_sum fun i _ => truncRow_le_self hg0 u i j (x i)).trans
    (le_maxColSum g x j)) (maxColSum_nonneg hg0 x)

/-- `Z ≤ Z_u + ∑ᵢ Mᵢ 1{Mᵢ > u}`. -/
lemma maxColSum_le_trunc_add (g : (i : Fin n) → Fin p → E i → ℝ) (hg0 : ∀ i j y, 0 ≤ g i j y)
    (u : ℝ) (x : ∀ i, E i) :
    maxColSum g x ≤ maxColSum (truncRow g u) x + exceedRows g u x := by
  have hE : 0 ≤ exceedRows g u x := Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact rowMax_nonneg hg0 i (x i)
    · exact le_rfl
  refine Real.iSup_le (fun j => ?_)
    (add_nonneg (maxColSum_nonneg (truncRow_nonneg hg0 u) x) hE)
  calc ∑ i, g i j (x i) = ∑ i, truncRow g u i j (x i) +
        ∑ i, (if rowMax g i (x i) ≤ u then 0 else g i j (x i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold truncRow; split_ifs <;> simp
    _ ≤ maxColSum (truncRow g u) x + exceedRows g u x := by
        refine add_le_add (le_maxColSum _ x j) (Finset.sum_le_sum fun i _ => ?_)
        split_ifs with h1 h2 h2
        · exact rowMax_nonneg hg0 i (x i)
        · exact le_rfl
        · exact le_rowMax g i (x i) j
        · exact absurd (not_le.1 h1) h2

/-- With at most one row above `u`, `∑ᵢ Mᵢ 1{Mᵢ > u} ≤ M`. -/
lemma exceedRows_le_maxEntry {g : (i : Fin n) → Fin p → E i → ℝ} (hg0 : ∀ i j y, 0 ≤ g i j y)
    (u : ℝ) (x : ∀ i, E i)
    (hx : ¬ ∃ i k, i ≠ k ∧ u < rowMax g i (x i) ∧ u < rowMax g k (x k)) :
    exceedRows g u x ≤ maxEntry g x := by
  by_cases h : ∃ i, u < rowMax g i (x i)
  · obtain ⟨i, hi⟩ := h
    unfold exceedRows
    rw [Finset.sum_eq_single i]
    · simp only [hi, ↓reduceIte]; exact rowMax_le_maxEntry g x i
    · intro k _ hk
      have hk' : ¬ u < rowMax g k (x k) := fun hk' => hx ⟨i, k, Ne.symm hk, hi, hk'⟩
      simp only [hk', ↓reduceIte]
    · simp
  · push Not at h
    unfold exceedRows
    rw [Finset.sum_eq_zero fun i _ => by simp only [not_lt.2 (h i), ↓reduceIte]]
    exact maxEntry_nonneg hg0 x

variable [∀ i, MeasurableSpace (E i)]

lemma measurable_truncRow {g : (i : Fin n) → Fin p → E i → ℝ}
    (hgm : ∀ i j, Measurable (g i j)) (u : ℝ) (i : Fin n) (j : Fin p) :
    Measurable (truncRow g u i j) :=
  Measurable.ite (measurableSet_le (measurable_rowMax hgm i) measurable_const) (hgm i j)
    measurable_const

end Truncation

/-! ### [CCK16], Lemma 6.5 -/

section Deviation

variable {p : ℕ} [∀ i, MeasurableSpace (E i)] {P : ∀ i, Measure (E i)}
  [∀ i, IsProbabilityMeasure (P i)]

/-- **Deviation inequality for maxima of sums of nonnegative variables, truncation form**: for
independent rows, `0 ≤ g_{ij}`, `Z = max_j ∑ᵢ g_{ij}(Xᵢ)` integrable, `M = max_{i,j} g_{ij}(Xᵢ)`,
and every truncation level `u > 0`, `η > 0`, `t ≥ 0`,
`P(Z ≥ (1 + η) E Z + t) ≤ exp(−3ηt/(4(3 + η)u)) + P(M ≥ t/2) + 4 P(M > u)²`. -/
theorem measureReal_maxColSum_ge_le_trunc {g : (i : Fin n) → Fin p → E i → ℝ}
    (hgm : ∀ i j, Measurable (g i j)) (hg0 : ∀ i j y, 0 ≤ g i j y)
    (hZ : Integrable (maxColSum g) (Measure.pi P)) {u : ℝ} (hu : 0 < u) {η t : ℝ}
    (hη : 0 < η) (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (1 + η) * ∫ y, maxColSum g y ∂Measure.pi P + t ≤ maxColSum g x}
      ≤ exp (-(3 * η * t / (4 * (3 + η) * u))) +
        (Measure.pi P).real {x | t / 2 ≤ maxEntry g x} +
        4 * (Measure.pi P).real {x | u < maxEntry g x} ^ 2 := by
  set Q := Measure.pi P
  set A : ∀ i, Set (E i) := fun i => {y | u < rowMax g i y} with hA
  have hAm : ∀ i, MeasurableSet (A i) := fun i =>
    measurableSet_lt measurable_const (measurable_rowMax hgm i)
  have hgu := truncRow_le (g := g) hu.le
  have hZu : Integrable (maxColSum (truncRow g u)) Q := by
    refine Integrable.of_bound (C := n * u)
      (measurable_maxColSum (measurable_truncRow hgm u)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (maxColSum_nonneg (truncRow_nonneg hg0 u) x)]
    refine Real.iSup_le (fun j => ?_) (by positivity)
    calc ∑ i, truncRow g u i j (x i) ≤ ∑ _i : Fin n, u :=
          Finset.sum_le_sum fun i _ => hgu i j (x i)
      _ = n * u := by simp
  have hEu : ∫ y, maxColSum (truncRow g u) y ∂Q ≤ ∫ y, maxColSum g y ∂Q :=
    integral_mono hZu hZ fun x => maxColSum_truncRow_le hg0 u x
  have hsub : {x | (1 + η) * ∫ y, maxColSum g y ∂Q + t ≤ maxColSum g x} ⊆
      {x | (1 + η) * ∫ y, maxColSum (truncRow g u) y ∂Q + t / 2 ≤ maxColSum (truncRow g u) x}
        ∪ {x | t / 2 ≤ maxEntry g x} ∪ {x | ∃ i k, i ≠ k ∧ x i ∈ A i ∧ x k ∈ A k} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have hR := exceedRows_le_maxEntry hg0 u x h3
    have hZle := maxColSum_le_trunc_add g hg0 u x
    nlinarith
  have hexc : {x : ∀ i, E i | ∃ i, x i ∈ A i} ⊆ {x | u < maxEntry g x} :=
    fun x ⟨i, hi⟩ => lt_of_lt_of_le hi (rowMax_le_maxEntry g x i)
  have hq := measureReal_mono (μ := Q) hexc
  have hq0 : 0 ≤ Q.real {x : ∀ i, E i | ∃ i, x i ∈ A i} := measureReal_nonneg
  have hb := measureReal_maxColSum_ge_le_of_le (P := P) (measurable_truncRow hgm u)
    (truncRow_nonneg hg0 u) hu hgu hη (τ := t / 2) (by positivity)
  have he : 3 * η * (t / 2) / (2 * (3 + η) * u) = 3 * η * t / (4 * (3 + η) * u) := by
    field_simp; ring
  rw [he] at hb
  calc Q.real {x | (1 + η) * ∫ y, maxColSum g y ∂Q + t ≤ maxColSum g x}
      ≤ Q.real {x | (1 + η) * ∫ y, maxColSum (truncRow g u) y ∂Q + t / 2 ≤
            maxColSum (truncRow g u) x} + Q.real {x | t / 2 ≤ maxEntry g x} +
          Q.real {x | ∃ i k, i ≠ k ∧ x i ∈ A i ∧ x k ∈ A k} :=
        (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
          (add_le_add (measureReal_union_le _ _) le_rfl))
    _ ≤ exp (-(3 * η * t / (4 * (3 + η) * u))) + Q.real {x | t / 2 ≤ maxEntry g x} +
          4 * Q.real {x | u < maxEntry g x} ^ 2 := by
        refine add_le_add (add_le_add hb le_rfl) ?_
        refine (measureReal_two_mem_le A hAm).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq 2) (by norm_num)

end Deviation

/-! ### Moment forms -/

section Moments

/-- `exp(−c/ρ) ≤ (2s/(ec))^{2s} ρ^{2s}` for `c, ρ, s > 0`. -/
private lemma exp_neg_div_le_rpow {c ρ s : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hs : 0 < s) :
    exp (-(c / ρ)) ≤ (2 * s / (exp 1 * c)) ^ (2 * s) * ρ ^ (2 * s) := by
  set w := c / (2 * s * ρ) with hw
  have hw0 : 0 < w := by positivity
  have h1 : w ≤ exp (w - 1) := by linarith [add_one_le_exp (w - 1)]
  have h2 : w ^ (2 * s) ≤ exp ((w - 1) * (2 * s)) := by
    rw [exp_mul]; exact rpow_le_rpow hw0.le h1 (by positivity)
  have h3 : (w - 1) * (2 * s) = c / ρ - 2 * s := by rw [hw]; field_simp
  rw [h3, exp_sub, le_div_iff₀ (exp_pos _)] at h2
  have hkey : (2 * s / (exp 1 * c)) ^ (2 * s) * ρ ^ (2 * s) =
      (exp (2 * s) * w ^ (2 * s))⁻¹ := by
    rw [← mul_rpow (by positivity) hρ.le]
    have : 2 * s / (exp 1 * c) * ρ = (exp 1 * w)⁻¹ := by rw [hw]; field_simp
    rw [this, inv_rpow (by positivity), mul_rpow (exp_pos 1).le hw0.le, exp_one_rpow]
  rw [hkey, exp_neg]
  exact inv_anti₀ (by positivity) (by linarith)

variable [∀ i, MeasurableSpace (E i)] {P : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (P i)]
  {p : ℕ}

/-- Markov's inequality for the `s`-th power: `P(a ≤ M) ≤ E[M^s]/a^s`. -/
lemma measureReal_le_maxEntry_le {g : (i : Fin n) → Fin p → E i → ℝ}
    (hg0 : ∀ i j y, 0 ≤ g i j y) {s : ℝ} (hs : 0 < s)
    (hMs : Integrable (fun x => maxEntry g x ^ s) (Measure.pi P)) {a : ℝ} (ha : 0 < a) :
    (Measure.pi P).real {x | a ≤ maxEntry g x} ≤
      (∫ x, maxEntry g x ^ s ∂Measure.pi P) / a ^ s := by
  have has : 0 < a ^ s := rpow_pos_of_pos ha s
  rw [le_div_iff₀ has, mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x => rpow_nonneg (maxEntry_nonneg hg0 x) s) hMs (a ^ s))
  refine mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => ?_) has.le
  exact rpow_le_rpow ha.le hx hs.le

/-- `M` is integrable when `M^s` is, `s ≥ 1`. -/
lemma integrable_maxEntry {g : (i : Fin n) → Fin p → E i → ℝ}
    (hgm : ∀ i j, Measurable (g i j)) (hg0 : ∀ i j y, 0 ≤ g i j y) {s : ℝ} (hs : 1 ≤ s)
    (hMs : Integrable (fun x => maxEntry g x ^ s) (Measure.pi P)) :
    Integrable (maxEntry g) (Measure.pi P) := by
  refine Integrable.mono' ((integrable_const 1).add hMs)
    (measurable_maxEntry hgm).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (maxEntry_nonneg hg0 x)]
  show maxEntry g x ≤ 1 + maxEntry g x ^ s
  rcases le_or_gt (maxEntry g x) 1 with h | h
  · linarith [rpow_nonneg (maxEntry_nonneg hg0 x) s]
  · have := self_le_rpow_of_one_le h.le hs
    linarith

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- `Z` is integrable when `M` is (`Z ≤ nM`). -/
lemma integrable_maxColSum {g : (i : Fin n) → Fin p → E i → ℝ}
    (hgm : ∀ i j, Measurable (g i j)) (hg0 : ∀ i j y, 0 ≤ g i j y)
    (hM : Integrable (maxEntry g) (Measure.pi P)) :
    Integrable (maxColSum g) (Measure.pi P) := by
  refine Integrable.mono' (hM.const_mul n) (measurable_maxColSum hgm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (maxColSum_nonneg hg0 x)]
  exact maxColSum_le_card_mul hg0 x

/-- The constant `4 + 2^s + (8s(3 + η)/(3eη))^{2s}` of `measureReal_maxColSum_ge_le_moment`. -/
noncomputable def nonnegDevConst (η s : ℝ) : ℝ :=
  4 + 2 ^ s + (8 * s * (3 + η) / (3 * exp 1 * η)) ^ (2 * s)

lemma four_le_nonnegDevConst {η s : ℝ} (hη : 0 < η) (hs : 0 < s) : 4 ≤ nonnegDevConst η s := by
  unfold nonnegDevConst
  have := rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) s
  have := rpow_nonneg (show 0 ≤ 8 * s * (3 + η) / (3 * exp 1 * η) by positivity) (2 * s)
  linarith

/-- **[CCK16], Lemma 6.5** (= [CCK17], Lemma E.4(ii)): for independent rows of nonnegative
variables, `Z = max_j ∑ᵢ g_{ij}(Xᵢ)`, `M = max_{i,j} g_{ij}(Xᵢ)` with `E[M^s] < ∞`, `s ≥ 1`, and
every `η > 0`, `t > 0`,
`P(Z ≥ (1 + η) E Z + t) ≤ K(η, s) E[M^s]/t^s`, `K(η, s) = nonnegDevConst η s`. -/
theorem measureReal_maxColSum_ge_le_moment {g : (i : Fin n) → Fin p → E i → ℝ}
    (hgm : ∀ i j, Measurable (g i j)) (hg0 : ∀ i j y, 0 ≤ g i j y) {s : ℝ} (hs : 1 ≤ s)
    (hMs : Integrable (fun x => maxEntry g x ^ s) (Measure.pi P)) {η t : ℝ} (hη : 0 < η)
    (ht : 0 < t) :
    (Measure.pi P).real {x | (1 + η) * ∫ y, maxColSum g y ∂Measure.pi P + t ≤ maxColSum g x}
      ≤ nonnegDevConst η s * (∫ x, maxEntry g x ^ s ∂Measure.pi P) / t ^ s := by
  set Q := Measure.pi P
  set m := ∫ x, maxEntry g x ^ s ∂Q with hm
  set L := Q.real {x | (1 + η) * ∫ y, maxColSum g y ∂Q + t ≤ maxColSum g x}
  have hs0 : 0 < s := by linarith
  have hts : 0 < t ^ s := rpow_pos_of_pos ht s
  have hm0 : 0 ≤ m := integral_nonneg fun x => rpow_nonneg (maxEntry_nonneg hg0 x) s
  have hZ := integrable_maxColSum hgm hg0 (integrable_maxEntry hgm hg0 hs hMs)
  have hK4 := four_le_nonnegDevConst hη hs0
  set c := 3 * η / (4 * (3 + η)) with hc
  have hc0 : 0 < c := by positivity
  have htrunc : ∀ u, 0 < u → L ≤ exp (-(c * (t / u))) + m / (t / 2) ^ s + 4 * (m / u ^ s) ^ 2 := by
    intro u hu
    have h := measureReal_maxColSum_ge_le_trunc (P := P) hgm hg0 hZ hu hη ht.le
    have he : 3 * η * t / (4 * (3 + η) * u) = c * (t / u) := by rw [hc]; field_simp
    rw [he] at h
    refine h.trans (add_le_add (add_le_add le_rfl
      (measureReal_le_maxEntry_le hg0 hs0 hMs (by positivity))) ?_)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg ?_ 2) (by norm_num)
    have hsub : {x | u < maxEntry g x} ⊆ {x | u ≤ maxEntry g x} :=
      fun x (hx : u < maxEntry g x) => (le_of_lt hx : u ≤ maxEntry g x)
    exact (measureReal_mono (μ := Q) hsub).trans (measureReal_le_maxEntry_le hg0 hs0 hMs hu)
  rcases hm0.eq_or_lt with hm0' | hmpos
  · -- `E[M^s] = 0`: let the truncation level tend to `0`.
    rw [← hm0', mul_zero, zero_div]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    rcases le_or_gt 1 ε with hε1 | hε1
    · exact measureReal_le_one.trans hε1
    have hlog : log ε < 0 := log_neg hε hε1
    have h := htrunc (c * t / -log ε) (by have := neg_pos.2 hlog; positivity)
    rw [← hm0', zero_div, zero_div] at h
    have : c * (t / (c * t / -log ε)) = -log ε := by field_simp
    rw [this, neg_neg, exp_log hε] at h
    simpa using h
  set r := m / t ^ s with hr
  have hr0 : 0 < r := div_pos hmpos hts
  rw [mul_div_assoc, ← hr]
  rcases le_or_gt (1 / 4) r with hr4 | hr4
  · calc L ≤ 1 := measureReal_le_one
      _ ≤ 4 * r := by linarith
      _ ≤ nonnegDevConst η s * r := mul_le_mul_of_nonneg_right hK4 hr0.le
  set ρ := r ^ (1 / (2 * s)) with hρ
  have hρ0 : 0 < ρ := rpow_pos_of_pos hr0 _
  have hρ2s : ρ ^ (2 * s) = r := by
    rw [hρ, ← rpow_mul hr0.le]; field_simp; exact rpow_one r
  have hρs : ρ ^ s = √r := by
    rw [hρ, ← rpow_mul hr0.le, sqrt_eq_rpow]; congr 1; field_simp
  have h := htrunc (t * ρ) (mul_pos ht hρ0)
  have e1 : c * (t / (t * ρ)) = c / ρ := by field_simp
  have e2 : m / (t / 2) ^ s = 2 ^ s * r := by
    rw [div_rpow ht.le (by norm_num), hr]; field_simp
  have e3 : m / (t * ρ) ^ s = √r := by
    rw [mul_rpow ht.le hρ0.le, hρs, ← div_div, ← hr]
    have := sqrt_pos.2 hr0
    rw [div_eq_iff this.ne']
    rw [mul_self_sqrt hr0.le]
  rw [e1, e2, e3, sq_sqrt hr0.le] at h
  have hexp := exp_neg_div_le_rpow hc0 hρ0 hs0
  rw [hρ2s] at hexp
  have hC : 2 * s / (exp 1 * c) = 8 * s * (3 + η) / (3 * exp 1 * η) := by
    rw [hc]; field_simp; ring
  rw [hC] at hexp
  calc L ≤ (8 * s * (3 + η) / (3 * exp 1 * η)) ^ (2 * s) * r + 2 ^ s * r + 4 * r := by
        linarith
    _ = nonnegDevConst η s * r := by unfold nonnegDevConst; ring

end Moments

/-! ### [CCK16], Lemma 6.4 -/

section Mean

variable [∀ i, MeasurableSpace (E i)] {P : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (P i)]
  {p : ℕ}

/-- `max_j ∑ᵢ E g_{ij}(Xᵢ)`. -/
noncomputable def colMeanMax (g : (i : Fin n) → Fin p → E i → ℝ) (P : ∀ i, Measure (E i)) : ℝ :=
  ⨆ j, ∑ i, ∫ y, g i j y ∂P i

/-- **Tails of independent variables**: for independent nonnegative `hᵢ(Xᵢ)` with
`P(max_i hᵢ(Xᵢ) > u) ≤ 1/2`, `∑ᵢ E[hᵢ 1{hᵢ > u}] ≤ 2 E max_i hᵢ(Xᵢ)` (in `ℝ≥0∞`). -/
theorem sum_lintegral_exceed_le (h : ∀ i, E i → ℝ) (hm : ∀ i, Measurable (h i))
    (hnn : ∀ i y, 0 ≤ h i y) {u : ℝ}
    (hq : (Measure.pi P).real {x | ∃ i, u < h i (x i)} ≤ 1 / 2) :
    ∑ i, ∫⁻ y, ENNReal.ofReal (if u < h i y then h i y else 0) ∂P i ≤
      2 * ∫⁻ x, ENNReal.ofReal (⨆ i, h i (x i)) ∂Measure.pi P := by
  set Q := Measure.pi P
  set k : ∀ i, E i → ℝ := fun i y => if u < h i y then h i y else 0 with hk
  have hkm : ∀ i, Measurable (k i) := fun i =>
    Measurable.ite (measurableSet_lt measurable_const (hm i)) (hm i) measurable_const
  have hk0 : ∀ i y, 0 ≤ k i y := fun i y => by
    simp only [hk]; split_ifs
    · exact hnn i y
    · exact le_rfl
  have hkh : ∀ i y, k i y ≤ h i y := fun i y => by
    simp only [hk]; split_ifs
    · exact le_rfl
    · exact hnn i y
  set H : (∀ i, E i) → ℝ := fun x => ⨆ i, h i (x i) with hH
  have hHm : Measurable H := Measurable.iSup fun i => (hm i).comp (measurable_pi_apply i)
  have hH0 : ∀ x, 0 ≤ H x := fun x => Real.iSup_nonneg fun i => hnn i (x i)
  have hhH : ∀ x i, h i (x i) ≤ H x := fun x i =>
    le_ciSup (f := fun i => h i (x i)) (Finite.bddAbove_range _) i
  have hcake : ∀ i, ∫⁻ y, ENNReal.ofReal (k i y) ∂P i =
      ∫⁻ t in Ioi 0, P i {y | t < k i y} := fun i =>
    lintegral_eq_lintegral_meas_lt (P i) (Filter.Eventually.of_forall (hk0 i))
      (hkm i).aemeasurable
  have hcakeH : ∫⁻ x, ENNReal.ofReal (H x) ∂Q = ∫⁻ t in Ioi 0, Q {x | t < H x} :=
    lintegral_eq_lintegral_meas_lt Q (Filter.Eventually.of_forall hH0) hHm.aemeasurable
  have hL0 : ∑ i, ∫⁻ y, ENNReal.ofReal (if u < h i y then h i y else 0) ∂P i =
      ∑ i, ∫⁻ t in Ioi 0, P i {y | t < k i y} := Finset.sum_congr rfl fun i _ => hcake i
  rw [hL0, show (fun x => ENNReal.ofReal (⨆ i, h i (x i))) = fun x => ENNReal.ofReal (H x)
    from rfl, hcakeH]
  rw [← lintegral_finsetSum' _ fun i _ => (Antitone.measurable fun a b hab =>
    measure_mono (show {y | b < k i y} ⊆ {y | a < k i y} from fun y hy =>
      lt_of_le_of_lt hab (show b < k i y from hy))).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  set A : ∀ i, Set (E i) := fun i => {y | t < k i y} with hA
  have hAm : ∀ i, MeasurableSet (A i) := fun i => measurableSet_lt measurable_const (hkm i)
  have hAu : ∀ i y, y ∈ A i → u < h i y := fun i y hy => by
    simp only [hA, hk, mem_ofPred_eq] at hy
    split_ifs at hy with h1
    · exact h1
    · exact absurd hy (not_lt.2 ht0.le)
  have hsub1 : {x : ∀ i, E i | ∃ i, x i ∈ A i} ⊆ {x | ∃ i, u < h i (x i)} :=
    fun x ⟨i, hi⟩ => ⟨i, hAu i (x i) hi⟩
  have hsub2 : {x : ∀ i, E i | ∃ i, x i ∈ A i} ⊆ {x | t < H x} :=
    fun x ⟨i, hi⟩ => lt_of_lt_of_le hi ((hkh i (x i)).trans (hhH x i))
  have hunion := sum_measureReal_le_two_mul (P := P) A hAm
    ((measureReal_mono hsub1).trans hq)
  have hreal : ∑ i, (P i).real (A i) ≤ 2 * Q.real {x | t < H x} :=
    hunion.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub2) (by norm_num))
  have hL : ∑ i, P i (A i) = ENNReal.ofReal (∑ i, (P i).real (A i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => measureReal_nonneg]
    exact Finset.sum_congr rfl fun i _ => (ofReal_measureReal).symm
  have hR : 2 * Q {x | t < H x} = ENNReal.ofReal (2 * Q.real {x | t < H x}) := by
    rw [ENNReal.ofReal_mul (by norm_num), ofReal_measureReal]; norm_num
  rw [hL, hR]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **The mean of the truncated maximum**: for `0 ≤ g_{ij} ≤ u`, `p ≥ 1`,
`E Z ≤ u log p + (e − 1) max_j ∑ᵢ E g_{ij}(Xᵢ)` (Jensen's inequality and the moment generating
function of each column). -/
theorem integral_maxColSum_le_of_le {g : (i : Fin n) → Fin p → E i → ℝ}
    (hgm : ∀ i j, Measurable (g i j)) (hg0 : ∀ i j y, 0 ≤ g i j y) {u : ℝ} (hu : 0 < u)
    (hgu : ∀ i j y, g i j y ≤ u) (hp : 0 < p) :
    ∫ x, maxColSum g x ∂Measure.pi P ≤ u * log p + (exp 1 - 1) * colMeanMax g P := by
  set Q := Measure.pi P
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hZb : ∀ x, maxColSum g x ≤ n * u := fun x => by
    refine Real.iSup_le (fun j => ?_) (by positivity)
    calc ∑ i, g i j (x i) ≤ ∑ _i : Fin n, u := Finset.sum_le_sum fun i _ => hgu i j (x i)
      _ = n * u := by simp
  have hZm := measurable_maxColSum (E := E) hgm
  have hZi : Integrable (fun x => maxColSum g x / u) Q := by
    refine Integrable.of_bound (C := n) (hZm.div_const u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (maxColSum_nonneg hg0 x) hu.le),
      div_le_iff₀ hu]
    exact hZb x
  have hexpi : Integrable (fun x => exp (maxColSum g x / u)) Q := by
    refine Integrable.of_bound (C := exp n) (hZm.div_const u).exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.2 (by rw [div_le_iff₀ hu]; exact hZb x)
  have hJ : exp (∫ x, maxColSum g x / u ∂Q) ≤ ∫ x, exp (maxColSum g x / u) ∂Q :=
    ConvexOn.map_integral_le convexOn_exp continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _) hZi hexpi
  have hcol : ∀ j, Integrable (fun x => exp (∑ i, g i j (x i) / u)) Q := fun j => by
    refine Integrable.of_bound (C := exp n) (Measurable.exp (Finset.measurable_sum _
      fun i _ => ((hgm i j).comp (measurable_pi_apply i)).div_const u)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    refine exp_le_exp.2 ?_
    calc ∑ i, g i j (x i) / u ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by rw [div_le_one hu]; exact hgu i j (x i)
      _ = n := by simp
  have hpt : ∀ x, exp (maxColSum g x / u) ≤ ∑ j, exp (∑ i, g i j (x i) / u) := fun x => by
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ∑ i, g i j (x i))
    have hj' : maxColSum g x = ∑ i, g i j (x i) := hj.symm
    rw [hj', Finset.sum_div]
    exact Finset.single_le_sum (f := fun j => exp (∑ i, g i j (x i) / u))
      (fun j _ => (exp_pos _).le) (Finset.mem_univ j)
  have hone : ∀ i j, ∫ y, exp (g i j y / u) ∂P i ≤
      exp ((exp 1 - 1) * (∫ y, g i j y ∂P i) / u) := by
    intro i j
    have hgi : Integrable (g i j) (P i) := by
      refine Integrable.of_bound (C := u) (hgm i j).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 i j y)]; exact hgu i j y
    have hpt1 : ∀ y, exp (g i j y / u) ≤ 1 + (exp 1 - 1) * (g i j y / u) := fun y => by
      have h0 : 0 ≤ g i j y / u := div_nonneg (hg0 i j y) hu.le
      have h1 : g i j y / u ≤ 1 := by rw [div_le_one hu]; exact hgu i j y
      have := convexOn_exp.2 (mem_univ 0) (mem_univ 1) (sub_nonneg.2 h1) h0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, exp_zero] at this
      linarith
    calc ∫ y, exp (g i j y / u) ∂P i ≤ ∫ y, (1 + (exp 1 - 1) * (g i j y / u)) ∂P i := by
          refine integral_mono ?_ ((integrable_const 1).add
            ((hgi.div_const u).const_mul _)) hpt1
          refine Integrable.of_bound (C := exp 1) ((hgm i j).div_const u).exp.aestronglyMeasurable
            (Filter.Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_exp.2 (by rw [div_le_one hu]; exact hgu i j y)
      _ = 1 + (exp 1 - 1) * (∫ y, g i j y ∂P i) / u := by
          rw [integral_add (integrable_const 1) ((hgi.div_const u).const_mul _),
            integral_const_mul, integral_div]
          simp [mul_div_assoc]
      _ ≤ exp ((exp 1 - 1) * (∫ y, g i j y ∂P i) / u) := by
          linarith [add_one_le_exp ((exp 1 - 1) * (∫ y, g i j y ∂P i) / u)]
  have hprod : ∀ j, ∫ x, exp (∑ i, g i j (x i) / u) ∂Q ≤
      exp ((exp 1 - 1) * colMeanMax g P / u) := fun j => by
    have hprod_eq : ∫ x, exp (∑ i, g i j (x i) / u) ∂Q = ∏ i, ∫ y, exp (g i j y / u) ∂P i := by
      simp_rw [exp_sum]
      exact integral_fintype_prod_eq_prod (fun i y => exp (g i j y / u))
    rw [hprod_eq]
    calc ∏ i, ∫ y, exp (g i j y / u) ∂P i
          ≤ ∏ i, exp ((exp 1 - 1) * (∫ y, g i j y ∂P i) / u) :=
          Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun y => (exp_pos _).le)
            fun i _ => hone i j
      _ = exp ((exp 1 - 1) * (∑ i, ∫ y, g i j y ∂P i) / u) := by
          rw [← exp_sum]; congr 1; rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ exp ((exp 1 - 1) * colMeanMax g P / u) := by
          refine exp_le_exp.2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
            (by linarith [add_one_le_exp (1 : ℝ)])) hu.le)
          exact le_ciSup (f := fun j => ∑ i, ∫ y, g i j y ∂P i) (Finite.bddAbove_range _) j
  have hsum : ∫ x, exp (maxColSum g x / u) ∂Q ≤ p * exp ((exp 1 - 1) * colMeanMax g P / u) := by
    calc ∫ x, exp (maxColSum g x / u) ∂Q ≤ ∫ x, ∑ j, exp (∑ i, g i j (x i) / u) ∂Q :=
          integral_mono hexpi (integrable_finsetSum _ fun j _ => hcol j) hpt
      _ = ∑ j, ∫ x, exp (∑ i, g i j (x i) / u) ∂Q :=
          integral_finsetSum _ fun j _ => hcol j
      _ ≤ ∑ _j : Fin p, exp ((exp 1 - 1) * colMeanMax g P / u) :=
          Finset.sum_le_sum fun j _ => hprod j
      _ = p * exp ((exp 1 - 1) * colMeanMax g P / u) := by simp
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hlog := log_le_log (exp_pos _) (hJ.trans hsum)
  rw [log_exp, log_mul hp'.ne' (exp_pos _).ne', log_exp, integral_div] at hlog
  rw [div_le_iff₀ hu] at hlog
  have : (log p + (exp 1 - 1) * colMeanMax g P / u) * u =
      u * log p + (exp 1 - 1) * colMeanMax g P := by field_simp
  linarith

end Mean

section MeanAssembled

variable [∀ i, MeasurableSpace (E i)] {P : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (P i)]
  {p : ℕ}

omit [∀ i, IsProbabilityMeasure (P i)] in
lemma colMeanMax_nonneg {g : (i : Fin n) → Fin p → E i → ℝ} (hg0 : ∀ i j y, 0 ≤ g i j y) :
    0 ≤ colMeanMax g P :=
  Real.iSup_nonneg fun j => Finset.sum_nonneg fun i _ => integral_nonneg fun y => hg0 i j y

/-- `M` is integrable when every `g_{ij}` is. -/
lemma integrable_maxEntry_of_integrable {g : (i : Fin n) → Fin p → E i → ℝ}
    (hgm : ∀ i j, Measurable (g i j)) (hg0 : ∀ i j y, 0 ≤ g i j y)
    (hint : ∀ i j, Integrable (g i j) (P i)) : Integrable (maxEntry g) (Measure.pi P) := by
  have hsum : Integrable (fun x : ∀ i, E i => ∑ i, ∑ j, g i j (x i)) (Measure.pi P) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_comp_eval (hint i j)
  refine Integrable.mono' hsum (measurable_maxEntry hgm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (maxEntry_nonneg hg0 x)]
  refine Real.iSup_le (fun i => ?_) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hg0 i j (x i))
  refine (Real.iSup_le (fun j => ?_) (Finset.sum_nonneg fun j _ => hg0 i j (x i))).trans
    (Finset.single_le_sum (f := fun i => ∑ j, g i j (x i))
      (fun i _ => Finset.sum_nonneg fun j _ => hg0 i j (x i)) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => g i j (x i)) (fun j _ => hg0 i j (x i))
    (Finset.mem_univ j)

/-- **[CCK16], Lemma 6.4, truncation form**: for independent rows of nonnegative integrable
variables, `p ≥ 1`, and every level `u > 0` with `P(M > u) ≤ 1/2`,
`E Z ≤ (e − 1) max_j ∑ᵢ E g_{ij}(Xᵢ) + u log p + 2 E M`. -/
theorem integral_maxColSum_le_trunc {g : (i : Fin n) → Fin p → E i → ℝ}
    (hgm : ∀ i j, Measurable (g i j)) (hg0 : ∀ i j y, 0 ≤ g i j y)
    (hint : ∀ i j, Integrable (g i j) (P i)) (hp : 0 < p) {u : ℝ} (hu : 0 < u)
    (hq : (Measure.pi P).real {x | u < maxEntry g x} ≤ 1 / 2) :
    ∫ x, maxColSum g x ∂Measure.pi P ≤
      (exp 1 - 1) * colMeanMax g P + u * log p + 2 * ∫ x, maxEntry g x ∂Measure.pi P := by
  set Q := Measure.pi P
  have hM := integrable_maxEntry_of_integrable hgm hg0 hint
  have hZ := integrable_maxColSum hgm hg0 hM
  set k : ∀ i, E i → ℝ := fun i y => if u < rowMax g i y then rowMax g i y else 0 with hk
  have hkm : ∀ i, Measurable (k i) := fun i =>
    Measurable.ite (measurableSet_lt measurable_const (measurable_rowMax hgm i))
      (measurable_rowMax hgm i) measurable_const
  have hk0 : ∀ i y, 0 ≤ k i y := fun i y => by
    simp only [hk]; split_ifs
    · exact rowMax_nonneg hg0 i y
    · exact le_rfl
  have hkrow : ∀ i y, k i y ≤ rowMax g i y := fun i y => by
    simp only [hk]; split_ifs
    · exact le_rfl
    · exact rowMax_nonneg hg0 i y
  have hrowi : ∀ i, Integrable (rowMax g i) (P i) := fun i => by
    refine Integrable.mono' (integrable_finsetSum (f := fun j y => g i j y) Finset.univ
      fun j _ => hint i j)
      (measurable_rowMax hgm i).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (rowMax_nonneg hg0 i y)]
    exact Real.iSup_le (fun j => Finset.single_le_sum (f := fun j => g i j y)
      (fun j _ => hg0 i j y) (Finset.mem_univ j)) (Finset.sum_nonneg fun j _ => hg0 i j y)
  have hki : ∀ i, Integrable (k i) (P i) := fun i =>
    Integrable.mono' (hrowi i) (hkm i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hk0 i y)]; exact hkrow i y)
  -- the exceedance part
  have hR : ∑ i, ∫ y, k i y ∂P i ≤ 2 * ∫ x, maxEntry g x ∂Q := by
    have hsub : {x : ∀ i, E i | ∃ i, u < rowMax g i (x i)} ⊆ {x | u < maxEntry g x} :=
      fun x ⟨i, hi⟩ => lt_of_lt_of_le hi (rowMax_le_maxEntry g x i)
    have hq' : Q.real {x | ∃ i, u < rowMax g i (x i)} ≤ 1 / 2 :=
      (measureReal_mono hsub).trans hq
    have hl := sum_lintegral_exceed_le (P := P) (rowMax g) (measurable_rowMax hgm)
      (rowMax_nonneg hg0) hq'
    have hl1 : ∑ i, ∫⁻ y, ENNReal.ofReal (k i y) ∂P i =
        ENNReal.ofReal (∑ i, ∫ y, k i y ∂P i) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg (hk0 i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hki i) (Filter.Eventually.of_forall (hk0 i))]
    have hl2 : 2 * ∫⁻ x, ENNReal.ofReal (⨆ i, rowMax g i (x i)) ∂Q =
        ENNReal.ofReal (2 * ∫ x, maxEntry g x ∂Q) := by
      rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal hM
        (Filter.Eventually.of_forall (maxEntry_nonneg hg0))]
      norm_num
      rfl
    have h3 : ENNReal.ofReal (∑ i, ∫ y, k i y ∂P i) ≤
        ENNReal.ofReal (2 * ∫ x, maxEntry g x ∂Q) := by
      rw [← hl1, ← hl2]; exact hl
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
      (integral_nonneg (maxEntry_nonneg hg0)))).1 h3
  have hRint : ∫ x, exceedRows g u x ∂Q = ∑ i, ∫ y, k i y ∂P i := by
    unfold exceedRows
    rw [integral_finsetSum _ fun i _ => integrable_comp_eval (hki i)]
    exact Finset.sum_congr rfl fun i _ => integral_comp_eval (hki i).aestronglyMeasurable
  have hRi : Integrable (exceedRows g u) Q :=
    integrable_finsetSum _ fun i _ => integrable_comp_eval (hki i)
  -- the truncated part
  have hZu := integral_maxColSum_le_of_le (P := P) (measurable_truncRow hgm u)
    (truncRow_nonneg hg0 u) hu (truncRow_le hu.le) hp
  have hcol : colMeanMax (truncRow g u) P ≤ colMeanMax g P := by
    refine Real.iSup_le (fun j => ?_) (colMeanMax_nonneg hg0)
    refine le_trans (Finset.sum_le_sum fun i _ => integral_mono ?_ (hint i j)
      fun y => truncRow_le_self hg0 u i j y) ?_
    · refine Integrable.of_bound (C := u) (measurable_truncRow hgm u i j).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (truncRow_nonneg hg0 u i j y)]
      exact truncRow_le hu.le i j y
    · exact le_ciSup (f := fun j => ∑ i, ∫ y, g i j y ∂P i) (Finite.bddAbove_range _) j
  have hZui : Integrable (maxColSum (truncRow g u)) Q := by
    refine Integrable.of_bound (C := n * u)
      (measurable_maxColSum (measurable_truncRow hgm u)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (maxColSum_nonneg (truncRow_nonneg hg0 u) x)]
    refine Real.iSup_le (fun j => ?_) (by positivity)
    calc ∑ i, truncRow g u i j (x i) ≤ ∑ _i : Fin n, u :=
          Finset.sum_le_sum fun i _ => truncRow_le hu.le i j (x i)
      _ = n * u := by simp
  have he1 : 0 ≤ exp 1 - 1 := by linarith [add_one_le_exp (1 : ℝ)]
  calc ∫ x, maxColSum g x ∂Q ≤ ∫ x, (maxColSum (truncRow g u) x + exceedRows g u x) ∂Q :=
        integral_mono hZ (hZui.add hRi) fun x => maxColSum_le_trunc_add g hg0 u x
    _ = ∫ x, maxColSum (truncRow g u) x ∂Q + ∑ i, ∫ y, k i y ∂P i := by
        rw [integral_add hZui hRi, hRint]
    _ ≤ u * log p + (exp 1 - 1) * colMeanMax g P + 2 * ∫ x, maxEntry g x ∂Q := by
        have := mul_le_mul_of_nonneg_left hcol he1
        linarith
    _ = (exp 1 - 1) * colMeanMax g P + u * log p + 2 * ∫ x, maxEntry g x ∂Q := by ring

/-- **[CCK16], Lemma 6.4** (= [CCK17], Lemma E.3; [CCK15], Lemma 9): for independent rows of
nonnegative integrable variables and `p ≥ 2`,
`E max_j ∑ᵢ g_{ij}(Xᵢ) ≤ 2 max_j ∑ᵢ E g_{ij}(Xᵢ) + 5 E[M] log p`, `M = max_{i,j} g_{ij}(Xᵢ)`. -/
theorem integral_maxColSum_le {g : (i : Fin n) → Fin p → E i → ℝ}
    (hgm : ∀ i j, Measurable (g i j)) (hg0 : ∀ i j y, 0 ≤ g i j y)
    (hint : ∀ i j, Integrable (g i j) (P i)) (hp : 2 ≤ p) :
    ∫ x, maxColSum g x ∂Measure.pi P ≤
      2 * colMeanMax g P + 5 * (∫ x, maxEntry g x ∂Measure.pi P) * log p := by
  set Q := Measure.pi P
  set m := ∫ x, maxEntry g x ∂Q with hm
  have hM := integrable_maxEntry_of_integrable hgm hg0 hint
  have hm0 : 0 ≤ m := integral_nonneg (maxEntry_nonneg hg0)
  have hc0 := colMeanMax_nonneg (P := P) hg0
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog2 : log 2 ≤ log p := log_le_log (by norm_num) hp'
  have hl2 := Real.log_two_gt_d9
  have hlogp : 0 ≤ log p := by linarith
  rcases hm0.eq_or_lt with hm0' | hmpos
  · have hZ := integrable_maxColSum hgm hg0 hM
    calc ∫ x, maxColSum g x ∂Q ≤ ∫ x, n * maxEntry g x ∂Q :=
          integral_mono hZ (hM.const_mul n) (maxColSum_le_card_mul hg0)
      _ = n * m := integral_const_mul _ _
      _ = 0 := by rw [← hm0', mul_zero]
      _ ≤ 2 * colMeanMax g P + 5 * m * log p := by rw [← hm0']; simp; linarith
  have hu : 0 < 2 * m := by linarith
  have hq : Q.real {x | 2 * m < maxEntry g x} ≤ 1 / 2 := by
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (maxEntry_nonneg hg0)) hM (2 * m)
    have hsub : {x | 2 * m < maxEntry g x} ⊆ {x | 2 * m ≤ maxEntry g x} :=
      fun x (hx : 2 * m < maxEntry g x) => (le_of_lt hx : 2 * m ≤ maxEntry g x)
    have := measureReal_mono (μ := Q) hsub
    rw [← hm] at hmk
    nlinarith
  have h := integral_maxColSum_le_trunc hgm hg0 hint (by omega) hu hq
  have he := Real.exp_one_lt_d9
  have h1 : (exp 1 - 1) * colMeanMax g P ≤ 2 * colMeanMax g P :=
    mul_le_mul_of_nonneg_right (by linarith) hc0
  have h2 : 2 * m ≤ 3 * m * log p := by nlinarith
  calc ∫ x, maxColSum g x ∂Q ≤ (exp 1 - 1) * colMeanMax g P + 2 * m * log p + 2 * m := h
    _ ≤ 2 * colMeanMax g P + 5 * m * log p := by nlinarith

end MeanAssembled

/-! ### Identically distributed rows: the third-moment event of [CCK16] -/

section IID

/-- **Lyapunov's inequality** `E f ≤ (E f^s)^{1/s}` for `f ≥ 0`, `s ≥ 1` (Jensen's inequality for
the convex function `x ↦ x^s` on `[0, ∞)`); `f` is integrable since `f ≤ 1 + f^s`. -/
lemma integral_le_integral_rpow_rpow {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hfm : Measurable f) {s : ℝ}
    (hs : 1 ≤ s) (hfs : Integrable (fun ω => f ω ^ s) ν) :
    ∫ ω, f ω ∂ν ≤ (∫ ω, f ω ^ s ∂ν) ^ (1 / s) := by
  have hs0 : 0 < s := by linarith
  have hfi : Integrable f ν := by
    refine Integrable.mono' ((integrable_const 1).add hfs) hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]
    show f ω ≤ 1 + f ω ^ s
    rcases le_or_gt (f ω) 1 with h | h
    · linarith [rpow_nonneg (hf0 ω) s]
    · linarith [self_le_rpow_of_one_le h.le hs]
  have hJ : (∫ ω, f ω ∂ν) ^ s ≤ ∫ ω, f ω ^ s ∂ν :=
    ConvexOn.map_integral_le (convexOn_rpow hs)
      (fun x _ => (continuousAt_rpow_const x s (by right; linarith)).continuousWithinAt)
      isClosed_Ici (Filter.Eventually.of_forall fun ω => mem_Ici.2 (hf0 ω)) hfi hfs
  have hI0 : 0 ≤ ∫ ω, f ω ∂ν := integral_nonneg hf0
  calc ∫ ω, f ω ∂ν = ((∫ ω, f ω ∂ν) ^ s) ^ (1 / s) := by
        rw [← rpow_mul hI0, mul_one_div_cancel hs0.ne', rpow_one]
    _ ≤ (∫ ω, f ω ^ s ∂ν) ^ (1 / s) := rpow_le_rpow (rpow_nonneg hI0 s) hJ (by positivity)

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {p : ℕ}

/-- **[CCK16], (28) (via Lemmas 6.4 and 6.5), for an envelope in `L^s`**: for i.i.d. `Xᵢ ∼ μ`,
nonnegative measurable `G_j ≤ H`, `p ≥ 2`, `E H(X)^s < ∞`, `s ≥ 1`, and every `η > 0`, `t > 0`,
`P(max_j ∑ᵢ G_j(Xᵢ) ≥ (1 + η)(2n max_j E G_j(X) + 5 (n E H(X)^s)^{1/s} log p) + t)`
`  ≤ K(η, s) n E H(X)^s / t^s`, `K(η, s) = nonnegDevConst η s`.
With `G_j = |f_j|³`, `H = F³` and `s = q/3` this is the uncentred event from which the event
(28) of [CCK16] (p. 3644) follows by the triangle inequality and `E|f_j|³ ≤ σ²b` (that step is
in `EmpiricalProcess.SupremumCoupling.EnvelopeEfronRates`), with probability `1 − Kγ` at
`t = (n ‖F‖_q^q/γ)^{3/q}`. -/
theorem measureReal_maxSum_ge_le_iid {n : ℕ} (hp : 2 ≤ p) {G : Fin p → S → ℝ}
    (hGm : ∀ j, Measurable (G j)) (hG0 : ∀ j y, 0 ≤ G j y) {H : S → ℝ} (hHm : Measurable H)
    (hGH : ∀ j y, G j y ≤ H y) {s : ℝ} (hs : 1 ≤ s)
    (hHs : Integrable (fun y => H y ^ s) μ) {η t : ℝ} (hη : 0 < η) (ht : 0 < t) :
    (Measure.pi fun _ : Fin n => μ).real {x | (1 + η) * (2 * (n * ⨆ j, ∫ y, G j y ∂μ) +
        5 * (n * ∫ y, H y ^ s ∂μ) ^ (1 / s) * log p) + t ≤ ⨆ j, ∑ i, G j (x i)}
      ≤ nonnegDevConst η s * (n * ∫ y, H y ^ s ∂μ) / t ^ s := by
  set Q := Measure.pi fun _ : Fin n => μ
  set g : (i : Fin n) → Fin p → S → ℝ := fun _ j y => G j y with hg
  have hgm : ∀ i j, Measurable (g i j) := fun _ j => hGm j
  have hg0 : ∀ i j y, 0 ≤ g i j y := fun _ j y => hG0 j y
  have hs0 : 0 < s := by linarith
  have hH0 : ∀ y, 0 ≤ H y := fun y => (hG0 ⟨0, by omega⟩ y).trans (hGH _ y)
  have hHi : Integrable H μ := by
    refine Integrable.mono' ((integrable_const 1).add hHs) hHm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hH0 y)]
    show H y ≤ 1 + H y ^ s
    rcases le_or_gt (H y) 1 with h | h
    · linarith [rpow_nonneg (hH0 y) s]
    · linarith [self_le_rpow_of_one_le h.le hs]
  have hGi : ∀ i j, Integrable (g i j) μ := fun _ j =>
    Integrable.mono' hHi (hGm j).aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG0 j y)]; exact hGH j y)
  -- the moment of `M`
  have hMpt : ∀ x : Fin n → S, maxEntry g x ^ s ≤ ∑ i, H (x i) ^ s := fun x => by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · simp [maxEntry, zero_rpow hs0.ne']
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => rowMax g i (x i))
    have hi' : maxEntry g x = rowMax g i (x i) := hi.symm
    have hrow : rowMax g i (x i) ≤ H (x i) :=
      Real.iSup_le (fun j => hGH j (x i)) (hH0 (x i))
    rw [hi']
    exact (rpow_le_rpow (rowMax_nonneg hg0 i (x i)) hrow hs0.le).trans
      (Finset.single_le_sum (f := fun i => H (x i) ^ s) (fun i _ => rpow_nonneg (hH0 _) s)
        (Finset.mem_univ i))
  have hsumi : Integrable (fun x : Fin n → S => ∑ i, H (x i) ^ s) Q :=
    integrable_finsetSum _ fun i _ => integrable_comp_eval (μ := fun _ : Fin n => μ) hHs
  have hMs : Integrable (fun x => maxEntry g x ^ s) Q := by
    refine Integrable.mono' hsumi ((measurable_maxEntry hgm).pow_const s).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (maxEntry_nonneg hg0 x) s)]
    exact hMpt x
  have hMsle : ∫ x, maxEntry g x ^ s ∂Q ≤ n * ∫ y, H y ^ s ∂μ := by
    refine (integral_mono hMs hsumi hMpt).trans (le_of_eq ?_)
    rw [integral_finsetSum _ fun i _ => integrable_comp_eval (μ := fun _ : Fin n => μ) hHs]
    simp_rw [integral_comp_eval (μ := fun _ : Fin n => μ) hHs.aestronglyMeasurable]
    simp
  -- the mean of `Z`
  have hEZ := integral_maxColSum_le (P := fun _ : Fin n => μ) hgm hg0 hGi hp
  have hcol : colMeanMax g (fun _ : Fin n => μ) = n * ⨆ j, ∫ y, G j y ∂μ := by
    unfold colMeanMax
    simp only [hg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (Real.mul_iSup_of_nonneg (Nat.cast_nonneg n) _).symm
  have hEM : ∫ x, maxEntry g x ∂Q ≤ (n * ∫ y, H y ^ s ∂μ) ^ (1 / s) :=
    (integral_le_integral_rpow_rpow (maxEntry_nonneg hg0) (measurable_maxEntry hgm) hs
      hMs).trans (rpow_le_rpow (integral_nonneg fun x =>
        rpow_nonneg (maxEntry_nonneg hg0 x) s) hMsle (by positivity))
  have hlogp : 0 ≤ log p := log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hbound : ∫ x, maxColSum g x ∂Q ≤ 2 * (n * ⨆ j, ∫ y, G j y ∂μ) +
      5 * (n * ∫ y, H y ^ s ∂μ) ^ (1 / s) * log p := by
    rw [← hcol]
    have := mul_le_mul_of_nonneg_right hEM hlogp
    linarith
  have hsub : {x : Fin n → S | (1 + η) * (2 * (n * ⨆ j, ∫ y, G j y ∂μ) +
        5 * (n * ∫ y, H y ^ s ∂μ) ^ (1 / s) * log p) + t ≤ ⨆ j, ∑ i, G j (x i)} ⊆
      {x | (1 + η) * ∫ y, maxColSum g y ∂Q + t ≤ maxColSum g x} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    have := mul_le_mul_of_nonneg_left hbound (by linarith : (0 : ℝ) ≤ 1 + η)
    exact le_trans (by linarith) hx
  refine (measureReal_mono hsub).trans ?_
  refine (measureReal_maxColSum_ge_le_moment hgm hg0 hs hMs hη ht).trans ?_
  have hK : 0 ≤ nonnegDevConst η s := by linarith [four_le_nonnegDevConst hη hs0]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMsle hK)
    (rpow_pos_of_pos ht s).le

end IID

/-! ### Non-vacuity -/

section Example

/-- The two functions `x²` and `|x|` with the unbounded envelope `x² + 1`. -/
noncomputable def nonnegExampleFun : Fin 2 → ℝ → ℝ := ![fun x => x ^ 2, fun x => |x|]

lemma nonnegExampleFun_le (j : Fin 2) (x : ℝ) : nonnegExampleFun j x ≤ x ^ 2 + 1 := by
  fin_cases j
  · simp [nonnegExampleFun]
  · simp only [nonnegExampleFun, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith [abs_nonneg x, sq_abs x]

lemma nonnegExampleFun_nonneg (j : Fin 2) (x : ℝ) : 0 ≤ nonnegExampleFun j x := by
  fin_cases j <;> simp [nonnegExampleFun, sq_nonneg, abs_nonneg]

lemma measurable_nonnegExampleFun (j : Fin 2) : Measurable (nonnegExampleFun j) := by
  fin_cases j
  · exact measurable_id.pow_const 2
  · exact continuous_abs.measurable

lemma integrable_nonnegExample_rpow :
    Integrable (fun x : ℝ => (x ^ 2 + 1) ^ (2 : ℝ)) (gaussianReal 0 1) := by
  have h4 : Integrable (fun x : ℝ => ‖x‖ ^ 4) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)).integrable_norm_pow
      (by norm_num)
  have h2 : Integrable (fun x : ℝ => ‖x‖ ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_norm_pow
      (by norm_num)
  refine ((h4.add (h2.const_mul 2)).add (integrable_const 1)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, rpow_two]
  rw [show |x| ^ 4 = (x ^ 2) ^ 2 by rw [← sq_abs x]; ring, sq_abs]
  ring

/-- **Non-vacuity of `measureReal_maxSum_ge_le_iid`** (hence of Lemmas 6.4 and 6.5, which it
applies): standard Gaussian data, the functions `x²` and `|x|`, the unbounded envelope
`H(x) = x² + 1` with `s = 2` (fourth moments), `η = 1`. -/
theorem measureReal_maxSum_ge_le_example (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real {x | (1 + 1) *
        (2 * (n * ⨆ j, ∫ y, nonnegExampleFun j y ∂gaussianReal 0 1) +
        5 * (n * ∫ y, (y ^ 2 + 1) ^ (2 : ℝ) ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) *
          log (2 : ℕ)) + t ≤ ⨆ j, ∑ i, nonnegExampleFun j (x i)}
      ≤ nonnegDevConst 1 2 * (n * ∫ y, (y ^ 2 + 1) ^ (2 : ℝ) ∂gaussianReal 0 1) / t ^ (2 : ℝ) :=
  measureReal_maxSum_ge_le_iid le_rfl measurable_nonnegExampleFun nonnegExampleFun_nonneg
    ((measurable_id.pow_const 2).add_const 1) nonnegExampleFun_le one_le_two
    integrable_nonnegExample_rpow one_pos ht

end Example
end SupremumCoupling
end EmpiricalProcess
