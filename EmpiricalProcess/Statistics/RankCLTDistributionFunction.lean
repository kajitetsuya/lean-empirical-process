/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RankCLT
import EmpiricalProcess.Statistics.CombinatorialCLT
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# The rank central limit theorem in the book's form

van der Vaart and Wellner (2023), Proposition A.5.3 (p. 627), with the setting of the
paragraph before it. For score vectors `a, b ∈ ℝᴺ` and a permutation `σ` uniformly distributed
on the `N!` permutations of `{1, …, N}`, the rank statistic is `S = ∑ᵢ aᵢ b_{σ i}`
(`rankStat`; the book writes `Sₙ = ∑ᵢ b_{ni} a_{n,R_{ni}}`, which has the same law). Its mean
is `E S = N ā b̄` and its variance is `var S = A² B²/(N − 1)`, where `ā = N⁻¹ ∑ aᵢ` and
`A² = ∑ (aᵢ − ā)²`, and likewise for `b`. Proposition A.5.3 states that, under the Noether
conditions `maxᵢ |aᵢ − ā|/A → 0` and `maxᵢ |bᵢ − b̄|/B → 0`, `(S − E S)/σ(S)` converges in
distribution to the standard normal law if and only if the Lindeberg-type condition
`∑_{(i,j) : √N |aᵢ − ā| |bⱼ − b̄| > ε A B} (aᵢ − ā)² (bⱼ − b̄)²/(A² B²) → 0` holds for every
`ε > 0`.

## Main results

* `integral_rankLaw`: `E S = N ā b̄`.
* `integral_sq_sub_rankLaw`: `var S = A² B²/(N − 1)` for `N ≥ 2`.
* `tendsto_rankStdLaw_of_lindeberg`: **Proposition A.5.3, the "if" direction, in the book's
  form**: general (uncentred) scores, standardization by the mean and standard deviation of
  `S`, and weak convergence of the law of `(S − E S)/σ(S)` to `N(0, 1)`.
* `tendsto_rankStdLaw_shiftedSigns`: non-vacuity, for the uncentred scores
  `aᵢ = 1 ± 1` and `bᵢ = ±1` on `2k` positions.

## Relation to the book

* The proof reduces to the centered case, proved in `Statistics/RankCLT.lean`
  (`tendsto_rankCharFun_of_lindeberg`, by Stein's method of exchangeable pairs on
  characteristic functions), and concludes by Lévy's continuity theorem. The book does not
  prove the proposition; it refers to Hájek (1961), "Some extensions of the
  Wald–Wolfowitz–Noether theorem", Ann. Math. Statist. 32, 506–523.
* The Noether conditions are not assumed: they are implied by the Lindeberg condition, which
  alone suffices (Motoo (1957), "On the Hoeffding's combinatorial central limit theorem",
  Ann. Inst. Statist. Math. 8, 145–154). The arrays are indexed along any countably
  generated filter with sizes `N n → ∞` (the book: the sequence `N n = n`), and
  nondegeneracy `A, B > 0` is needed only eventually
  (the book divides by `A B` and `σ(S)` without comment).

## The "only if" direction

The "only if" direction (necessity of the Lindeberg condition under the Noether conditions)
and the equivalence are proved in `Statistics/RankCLTConverse.lean`
(`tendsto_rankLindebergRatio_of_tendsto_rankStdLaw`, `tendsto_rankStdLaw_iff_lindeberg`),
following Hájek's route: a coupling of the uniform permutation with independent uniform
positions, an explicit projection bound `E (S − T)² ≤ 8 M ∑ a² (∑ c²)^{1/2}/(N − 1)` for
nondecreasing scores `c` with `|c| ≤ M`, and Feller's converse of the Lindeberg–Feller theorem
(`Probability/FellerConverse.lean`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped RealInnerProductSpace

section Moments

variable {N : ℕ}

/-- The mean `ā = N⁻¹ ∑ᵢ aᵢ` of a score vector (`0` for `N = 0`). -/
noncomputable def scoreMean (a : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, a i

/-- The centered scores `aᵢ − ā`. -/
noncomputable def centeredScores (a : Fin N → ℝ) : Fin N → ℝ :=
  fun i => a i - scoreMean a

/-- Centred scores sum to zero. -/
theorem sum_centeredScores (a : Fin N → ℝ) : ∑ i, centeredScores a i = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [centeredScores, scoreMean, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- `S − N ā b̄` is the rank statistic of the centered scores. -/
theorem rankStat_sub_eq (a b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    rankStat a b σ - N * scoreMean a * scoreMean b =
      rankStat (centeredScores a) (centeredScores b) σ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [rankStat, scoreMean]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hb : ∑ i, b (σ i) = ∑ i, b i := Equiv.sum_comp σ b
  simp only [rankStat, centeredScores]
  have e : ∀ i, (a i - scoreMean a) * (b (σ i) - scoreMean b) =
      a i * b (σ i) - scoreMean b * a i - scoreMean a * b (σ i) +
        scoreMean a * scoreMean b := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => e i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hb,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [scoreMean]
  field_simp
  ring

/-- The law of the rank statistic `S = ∑ᵢ aᵢ b_{σ i}` for `σ` uniform on the permutations of
`Fin N` (van der Vaart and Wellner (2023), p. 627). -/
noncomputable def rankLaw (a b : Fin N → ℝ) : Measure ℝ :=
  unifLaw (rankStat a b)

instance (a b : Fin N → ℝ) : IsProbabilityMeasure (rankLaw a b) :=
  isProbabilityMeasure_unifLaw _

/-- Integrals against `rankLaw` are averages over permutations. -/
theorem integral_rankLaw_eq (a b : Fin N → ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂rankLaw a b =
      (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), g (rankStat a b σ) := by
  rw [rankLaw, integral_unifLaw, smul_eq_mul, Fintype.card_perm, Fintype.card_fin]

/-- **The mean of the rank statistic** (p. 627): `E S = N ā b̄`. -/
theorem integral_rankLaw (a b : Fin N → ℝ) :
    ∫ x, x ∂rankLaw a b = N * scoreMean a * scoreMean b := by
  rw [integral_rankLaw_eq]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [rankStat, scoreMean]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hf : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  have h : ∑ σ : Equiv.Perm (Fin N), rankStat a b σ =
      (N.factorial : ℝ) / N * ((∑ i, a i) * ∑ k, b k) := by
    simp only [rankStat]
    rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, sum_perm_comp_eq b i]
    ring
  rw [h, scoreMean, scoreMean]
  field_simp

/-- The permutation average of the square of a rank statistic with centered scores:
`N!⁻¹ ∑_σ (∑ᵢ aᵢ b_{σ i})² = ∑ a² ∑ b²/(N − 1)` for `∑ a = ∑ b = 0` and `N ≥ 2`
(the variance formula of p. 627; `sum_perm_sq_sum_mul_le` is the upper bound for `∑ b = 0`
alone). -/
theorem avg_perm_rankStat_sq_eq (hN : 2 ≤ N) {a b : Fin N → ℝ} (ha : ∑ i, a i = 0)
    (hb : ∑ i, b i = 0) :
    (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), rankStat a b σ ^ 2 =
      (∑ i, a i ^ 2) * (∑ i, b i ^ 2) / (N - 1) := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hf : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  set A : ℝ := (N.factorial : ℝ) / N * ∑ k, b k ^ 2 with hA
  have hMij : ∀ i j : Fin N, ∑ τ : Equiv.Perm (Fin N), b (τ i) * b (τ j) =
      if i = j then A else -A / (N - 1) := by
    intro i j
    split_ifs with h
    · subst h
      rw [hA, ← sum_perm_sq_comp_eq b i]
      simp only [sq]
    · exact sum_perm_mul_comp_eq_of_ne b hb h
  have hexp : ∀ τ : Equiv.Perm (Fin N), rankStat a b τ ^ 2 =
      ∑ i, ∑ j, a i * a j * (b (τ i) * b (τ j)) := by
    intro τ
    rw [rankStat, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsum : ∑ τ : Equiv.Perm (Fin N), rankStat a b τ ^ 2 =
      ∑ i, ∑ j, a i * a j * (if i = j then A else -A / (N - 1)) := by
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, hMij]
  have hsplit : ∀ i j : Fin N, a i * a j * (if i = j then A else -A / (N - 1)) =
      -A / (N - 1) * (a i * a j) + if i = j then (A + A / (N - 1)) * a i ^ 2 else 0 := by
    intro i j
    split_ifs with h
    · subst h; ring
    · ring
  rw [hsum]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, ha, mul_zero, zero_add]
  rw [hA]
  field_simp
  ring

/-- **The variance of the rank statistic** (p. 627): `var S = A² B²/(N − 1)` for `N ≥ 2`,
with `A² = ∑ (aᵢ − ā)²` and `B² = ∑ (bᵢ − b̄)²`. -/
theorem integral_sq_sub_rankLaw (hN : 2 ≤ N) (a b : Fin N → ℝ) :
    ∫ x, (x - ∫ y, y ∂rankLaw a b) ^ 2 ∂rankLaw a b =
      (∑ i, centeredScores a i ^ 2) * (∑ i, centeredScores b i ^ 2) / (N - 1) := by
  rw [integral_rankLaw, integral_rankLaw_eq]
  simp_rw [rankStat_sub_eq]
  exact avg_perm_rankStat_sq_eq hN (sum_centeredScores a) (sum_centeredScores b)

end Moments

section Main

variable {N : ℕ}

/-- The law of the standardized rank statistic `(S − E S)/σ(S)`, `σ(S) = √var S`, for `σ`
uniform on the permutations of `Fin N`. -/
noncomputable def rankStdLaw (a b : Fin N → ℝ) : Measure ℝ :=
  unifLaw fun σ : Equiv.Perm (Fin N) => (rankStat a b σ - ∫ y, y ∂rankLaw a b) /
    √(∫ x, (x - ∫ y, y ∂rankLaw a b) ^ 2 ∂rankLaw a b)

instance (a b : Fin N → ℝ) : IsProbabilityMeasure (rankStdLaw a b) :=
  isProbabilityMeasure_unifLaw _

/-- The characteristic function of the standardized rank statistic is that of the centered
rank statistic at `t √(N − 1)/(A B)`. -/
theorem charFun_rankStdLaw (hN : 2 ≤ N) {a b : Fin N → ℝ}
    (hAB : 0 < (∑ i, centeredScores a i ^ 2) * ∑ i, centeredScores b i ^ 2) (t : ℝ) :
    charFun (rankStdLaw a b) t = rankCharFun (centeredScores a) (centeredScores b)
      (t * √((N : ℝ) - 1) /
        √((∑ l, centeredScores a l ^ 2) * ∑ l, centeredScores b l ^ 2)) := by
  set P := (∑ l, centeredScores a l ^ 2) * ∑ l, centeredScores b l ^ 2 with hP
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsd : √(∫ x, (x - ∫ y, y ∂rankLaw a b) ^ 2 ∂rankLaw a b) = √P / √((N : ℝ) - 1) := by
    rw [integral_sq_sub_rankLaw hN, ← hP, Real.sqrt_div' _ hN1.le]
  have hsP : 0 < √P := Real.sqrt_pos.2 hAB
  have hsN : 0 < √((N : ℝ) - 1) := Real.sqrt_pos.2 hN1
  rw [rankStdLaw, charFun_unifLaw, rankCharFun, Fintype.card_perm, Fintype.card_fin]
  apply congrArg (fun z : ℂ => (N.factorial : ℂ)⁻¹ * z)
  refine Finset.sum_congr rfl fun σ _ => ?_
  apply congrArg (fun z : ℝ => Complex.exp ((z : ℂ) * Complex.I))
  rw [hsd, integral_rankLaw, rankStat_sub_eq, Real.inner_apply, rankStat]
  field_simp

/-- **The rank central limit theorem, "if" direction, in the book's form** (van der Vaart and
Wellner (2023), Proposition A.5.3, p. 627; Hájek (1961)): along a countably generated filter
(for instance `atTop` on `ℕ`, the book's case), let `N n → ∞`, let
`a n, b n ∈ ℝ^{N n}` be score vectors with `A² = ∑ (aᵢ − ā)² > 0` and
`B² = ∑ (bᵢ − b̄)² > 0` eventually, and suppose the Lindeberg-type condition
`∑_{(i,j) : √N |aᵢ − ā| |bⱼ − b̄| > ε A B} (aᵢ − ā)² (bⱼ − b̄)²/(A² B²) → 0` for every
`ε > 0` (`rankLindebergRatio` of the centered scores). Then for `σ` uniform on the
permutations, the law of `(Sₙ − E Sₙ)/σ(Sₙ)`, `Sₙ = ∑ᵢ aₙᵢ b_{n, σ i}`, converges weakly to the
standard normal law.

Compared with the book: the Noether conditions `maxᵢ |aᵢ − ā|/A → 0`, `maxᵢ |bᵢ − b̄|/B → 0`
are not assumed (the Lindeberg condition implies them and alone suffices), the sizes `N n`
are any family tending to infinity along any countably generated filter (the book: the
sequence `N n = n`; countable generation is used because Lévy's continuity theorem is applied
along sequences). This is the "if" direction; the converse is
`tendsto_rankLindebergRatio_of_tendsto_rankStdLaw`. -/
theorem tendsto_rankStdLaw_of_lindeberg {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {N : ι → ℕ} (hN : Tendsto N l atTop)
    (a b : ∀ n, Fin (N n) → ℝ) (hA : ∀ᶠ n in l, 0 < ∑ i, centeredScores (a n) i ^ 2)
    (hB : ∀ᶠ n in l, 0 < ∑ i, centeredScores (b n) i ^ 2)
    (hL : ∀ ε > 0, Tendsto (fun n => rankLindebergRatio (centeredScores (a n))
      (centeredScores (b n)) ε) l (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨rankStdLaw (a n) (b n), inferInstance⟩)
      l (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  have hcf : ∀ t : ℝ, Tendsto (fun n => charFun (rankStdLaw (a n) (b n)) t) l
      (𝓝 (charFun (gaussianReal 0 1) t)) := by
    intro t
    rw [charFun_gaussianReal]
    have hlim : cexp (t * (0 : ℝ) * I - ((1 : NNReal) : ℝ) * t ^ 2 / 2) =
        (Real.exp (-(t ^ 2 / 2)) : ℂ) := by
      push_cast
      congr 1
      ring
    rw [hlim]
    refine (tendsto_rankCharFun_of_lindeberg (fun n => centeredScores (a n))
      (fun n => centeredScores (b n)) hN (Eventually.of_forall fun n => sum_centeredScores _)
      (Eventually.of_forall fun n => sum_centeredScores _) hA hB hL t).congr' ?_
    filter_upwards [hA, hB, hN.eventually_ge_atTop 2] with n hAn hBn hn
    exact (charFun_rankStdLaw hn (mul_pos hAn hBn) t).symm
  refine tendsto_of_seq_tendsto fun x hx => ?_
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  exact (hcf t).comp hx

end Main

section Example

/-- The centered scores of the two-sample signs shifted by a constant are the signs. -/
theorem centeredScores_twoSampleSigns_add (k : ℕ) (c : ℝ) :
    centeredScores (fun i => twoSampleSigns k i + c) = twoSampleSigns k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · funext i; exact i.elim0
  have hN : ((k + k : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((k + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + k)
    exact this.ne'
  have hm : scoreMean (fun i => twoSampleSigns k i + c) = c := by
    simp only [scoreMean, Finset.sum_add_distrib, sum_twoSampleSigns, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]
    field_simp
  funext i
  simp only [centeredScores, hm, add_sub_cancel_right]

/-- **Non-vacuity of `tendsto_rankStdLaw_of_lindeberg` with uncentred scores**: on `2k`
positions, `aᵢ = 1 + sᵢ` (scores `2` and `0`) and `bᵢ = sᵢ`, where `s = (1, …, 1, −1, …, −1)`;
the rank statistic is four times the number of the first `k` positions mapped into the first
`k`, minus `2k`, and its standardized law converges to `N(0, 1)`. -/
theorem tendsto_rankStdLaw_shiftedSigns :
    Tendsto (β := ProbabilityMeasure ℝ) (fun k => ⟨rankStdLaw (N := k + k)
        (fun i => twoSampleSigns k i + 1) (twoSampleSigns k), inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  have hb : ∀ k, centeredScores (twoSampleSigns k) = twoSampleSigns k := fun k => by
    simpa using centeredScores_twoSampleSigns_add k 0
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < ∑ i, twoSampleSigns k i ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [sum_twoSampleSigns_sq]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine tendsto_rankStdLaw_of_lindeberg (N := fun k => k + k) tendsto_add_self_atTop
    (fun k => fun i => twoSampleSigns k i + 1) twoSampleSigns ?_ ?_ ?_
  · simpa only [centeredScores_twoSampleSigns_add] using hpos
  · simpa only [hb] using hpos
  · intro ε hε
    simpa only [centeredScores_twoSampleSigns_add, hb] using
      tendsto_rankLindebergRatio_twoSampleSigns hε

end Example

end EmpiricalProcess
