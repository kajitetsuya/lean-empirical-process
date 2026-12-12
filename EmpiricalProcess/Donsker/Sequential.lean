/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Donsker.Reduction
import EmpiricalProcess.Donsker.IndependentProcesses
import EmpiricalProcess.Donsker.Equicontinuity
import EmpiricalProcess.Donsker.Unions
import EmpiricalProcess.Bootstrap.InProbability
import EmpiricalProcess.Probability.HoffmannJorgensen
import Mathlib.Probability.Moments.SubGaussian

/-!
# The sequential empirical process

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.12.1
"Sequential Empirical Process" (pp. 316–318). For i.i.d. `X₀, X₁, …` with law `P` and a class
`𝓕` of square-integrable measurable functions, the sequential empirical process is
`ℤₙ(s, f) = n^{-1/2} ∑_{i=1}^{⌊ns⌋} (f(Xᵢ) − Pf) = (⌊ns⌋/n)^{1/2} 𝔾_{⌊ns⌋} f` (the library
sums over the `0`-indexed `i < ⌊ns⌋`), indexed by `[0, 1] × 𝓕`. Its marginals converge to those
of the Kiefer–Müller process, with covariance
`(s ∧ t)(Pfg − PfPg)` (p. 317). Theorem 2.12.1 (p. 317) states that `𝓕` is functionally
Donsker (`ℤₙ` converges in `ℓ^∞([0, 1] × 𝓕)` to a tight limit) iff it is Donsker.

## Main results

* `exists_weakConv_seqEmpProcLInf`: **Theorem 2.12.1, "Donsker ⇒ functionally Donsker"**, for
  an i.i.d. sequence on an arbitrary probability space, under the hypotheses of the library's
  Donsker theorem `exists_weakConv_empProcLInf` (members in `L₂(P)`, an integrable envelope,
  total boundedness in `L₂(P)`, asymptotic `L₂(P)`-equicontinuity of `𝔾ₙ`) plus pointwise
  separability. The limit is tight, with the Kiefer–Müller marginals (`kieferMullerCov`).
* `IsDonskerL2.exists_weakConv_seqEmpProcLInf`: the same for `IsDonskerL2` classes on the
  canonical space `(𝒳^∞, P^∞)`.
* Non-vacuity: `exists_weakConv_seqEmpProcLInf_of_vc` (VC-subgraph classes),
  `exists_weakConv_seqEmpProcLInf_ratHalfLine` (the sequential empirical distribution function
  at rational points), `exists_weakConv_seqEmpProcLInf_of_finite` (finite classes) and
  `exists_weakConv_seqEmpProcLInf_id` (Donsker's classical invariance principle, `𝓕 = {id}` on
  `ℝ`).

Ingredients, each of independent use:
* `ottaviani_Ico`, `measure_lt_sup_le_two_mul`: Ottaviani's inequality (Proposition A.1.1,
  p. 595, in the library as `ottaviani`) for a block `Y_a, …, Y_{a+L-1}` of an independent
  sequence, and its form with denominators at most `1/2`.
* `measure_le_abs_sum_le_of_iIndepFun` (Chebyshev) and `measure_lt_abs_sum_le_of_subgaussian`
  (two-sided Hoeffding) for sums of independent variables; `exists_truncation` (the
  decomposition of a centred square-integrable i.i.d. sequence into a sub-Gaussian part and a
  part of small variance).
* `exists_blocks_measure_le`: the time increments of the partial-sum process of a real i.i.d.
  sequence within blocks of length `n/K`, a non-asymptotic bound (the first term of (2.12.2)).
* `eventually_measure_centredPartialSum_le`: `max_{k ≤ n} ‖∑_{i<k} (f − g)(Xᵢ) − P(f − g)‖`
  over `‖f − g‖_{P,2} < δ` is `o_P(√n)` uniformly as `δ → 0` (the second term of (2.12.2)).
* `weakConv_coordVec_seqEmpProcLInf`: marginal convergence, through the Lindeberg–Feller
  theorem (`weakConv_coordVec_multivariateGaussian_of_lindeberg`).
* `partitionCondition_seqEmpProcLInf`: the finite-approximation condition (1.5.5) of
  Theorem 1.5.6, from which tightness follows (`asymptoticallyTight_of_partition`).
* `seqEmpProc_one`: `ℤₙ(1, f) = 𝔾ₙ f`.

## Conventions (the library's own)

* The sample is `0`-indexed: `ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(Xᵢ) − Pf)` uses
  `X₀, …, X_{⌊ns⌋-1}`, so `ℤₙ(1, ·) = 𝔾ₙ` exactly (`seqEmpProc_one`). The index set is
  `Set.Icc 0 1 × 𝓕`; sample paths are bounded by `n^{-1/2} ∑_{i<n} (G(Xᵢ) + PG)` for an
  integrable envelope `G` (`seqEmpProcLInf`).
* i.i.d. is `iIndepFun X μ` with `μ.map (X i) = P`, an equivalent form of the library's
  `∀ i, IdentDistrib (X i) (X 0) μ μ` with `P = μ.map (X 0)`.
* `measure_le_abs_sum_le_of_iIndepFun`, `measure_lt_abs_sum_le_of_subgaussian` and
  `measure_le_le_ofReal_integral_div` are thin wrappers of Mathlib (Chebyshev, Hoeffding,
  Markov) that could later move to `Probability/`.
* Tightness is obtained from Theorem 1.5.6 with a cover of `[0, 1] × 𝓕` by cells
  `{s : min(⌊Ks⌋, K − 1) = j} × {f : ‖f − g_l‖_{P,2} < δ}`, instead of the book's route through
  asymptotic equicontinuity for the semimetric `|s − t| + ρ_P(f − g)` and the addendum of
  Theorem 1.5.7 (p. 317). No semimetric on `[0, 1] × 𝓕` is needed.

## Deviations from the book's proof

* **Measurability.** The book applies Ottaviani's inequality to outer probabilities of
  possibly nonmeasurable suprema. The library's Ottaviani inequality is for measurable maximal
  functions, so the class is assumed pointwise separable (`IsPointwiseSeparable`, p. 180): the
  supremum over close pairs in `𝓕` is replaced, off a null set, by one over a countable
  subclass. The hypothesis is the library's own; it holds for countable classes and, by
  dominated convergence, for pointwise measurable classes (`IsPointwiseMeasurable`) with a
  square-integrable envelope (`IsPointwiseMeasurable.exists_isPointwiseSeparable`). Under only
  an integrable envelope, pointwise measurability does not give the `L₂(P)` approximation.
* **Denominators.** The book bounds the terms `P*(√(k/n) ‖𝔾_k‖_{𝓕_δ} > ε)` of Ottaviani's
  denominator for `k ≤ n₀` by the envelope and for `k > n₀` by asymptotic equicontinuity. Here
  the denominator involves the tails `∑_{k ≤ i < n}`, which are compared with initial segments
  through stationarity (`measure_shift_sample_eq`), as the book does implicitly; the short tails
  are bounded by Markov's inequality for `∑_{i<n₀} (2|G(Xᵢ)| + 2P|G|)`.
* **Time increments.** The book uses the stationarity of increments, Ottaviani's inequality,
  the portmanteau theorem for the Gaussian limit, and the moments of the norm of a Brownian
  bridge (Proposition A.2.3, Problem A.2.5). The proof here does not use them (Proposition A.2.3
  for tight laws with centred Gaussian marginals is
  `exists_lintegral_exp_mul_sq_norm_lt_top_of_isGaussian` in
  `EmpiricalProcess.Symmetrization.DonskerEnvelopeTail`). It (`exists_blocks_measure_le`)
  instead approximates `𝓕` by a finite `δ`-net, so that
  only finitely many real partial-sum processes need time control, and handles each by
  truncation: the bounded part through Ottaviani's and Hoeffding's inequalities on each of the
  `K` blocks (sub-Gaussian tails `exp(−cK)` beat the factor `K`), the remainder of small
  variance through Ottaviani's and Chebyshev's inequalities over `[0, n]`. Only `P f² < ∞` is
  used, and the bound holds for every `n ≥ K`.
* **Marginals.** The book cites the multivariate central limit theorem; the library uses the
  Lindeberg–Feller theorem for the triangular array `n^{-1/2} 1{i < ⌊n s_j⌋} (f_j(Xᵢ) − Pf_j)`.

## Not formalized

* The description of the limit as a version with uniformly continuous paths for
  `|s − t| + ρ_P(f − g)`. (The converse half of Theorem 2.12.1, "functionally Donsker ⇒
  Donsker", is in `EmpiricalProcess.Donsker.SequentialConverse`.)
* The general (not pointwise separable) case is in `EmpiricalProcess.Donsker.SequentialDonsker`
  (`isFunctionalDonsker_iff_isDonsker`, for arbitrary Donsker classes on the canonical space,
  through Ottaviani's inequality for outer probabilities).
* §2.12.2 (partial-sum processes on lattices) is in `EmpiricalProcess.Donsker.PartialSum`
  (Theorem 2.12.6 and Example 2.12.3), Examples 2.12.4, 2.12.5, 2.12.8 in
  `EmpiricalProcess.Donsker.PartialSumExamples`, Example 2.12.9 and Problems 2.12.1–2.12.2 in
  `EmpiricalProcess.Donsker.PartialSumExamplesMore`. Problems 2.12.4, 2.12.7, 2.12.8 are in
  `EmpiricalProcess.Donsker.SequentialProblems`; the reductions toward Problems 2.12.3,
  2.12.5 and 2.12.6 are in `EmpiricalProcess.Donsker.SequentialProblemsMore`, Problem 2.12.3
  (through Theorem 2.11.9) in `EmpiricalProcess.Donsker.SequentialArray`, and Problems 2.12.5
  and 2.12.6 in `EmpiricalProcess.Donsker.SequentialHalfLine` and
  `EmpiricalProcess.Donsker.SequentialHalfLineLimit` (without pointwise separability in
  `EmpiricalProcess.Donsker.SequentialHalfLineDonsker`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Ottaviani's inequality on blocks -/

section Blocks

/-- An injective relabelling of `ℕ` sending `1, …, L` to `a, …, a + L - 1` (and `0` to
`a + L`, `i > L` to `a + i`), used to apply Ottaviani's inequality to the block
`Y_a, …, Y_{a+L-1}` of a `0`-indexed sequence. The library's own device. -/
def blockIdx (a L i : ℕ) : ℕ := if i = 0 then a + L else if i ≤ L then a + i - 1 else a + i

theorem blockIdx_injective (a L : ℕ) : Function.Injective (blockIdx a L) := by
  intro i j h
  unfold blockIdx at h
  split_ifs at h <;> omega

variable {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E]

theorem partialSum_blockIdx (Y : ℕ → Ω → E) (a L : ℕ) {k : ℕ} (hk : k ≤ L) (ω : Ω) :
    partialSum (fun i => Y (blockIdx a L i)) k ω = ∑ i ∈ Ico a (a + k), Y i ω := by
  revert hk
  induction k with
  | zero => intro _; simp [partialSum, seqSum]
  | succ k ih =>
    intro hk
    have h1 : partialSum (fun i => Y (blockIdx a L i)) (k + 1) ω =
        partialSum (fun i => Y (blockIdx a L i)) k ω + Y (blockIdx a L (k + 1)) ω := by
      simp only [partialSum, seqSum]
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le k)]
    have h2 : blockIdx a L (k + 1) = a + k := by
      rw [blockIdx, ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero k)),
        ite_eq_left_of_eq_true _ _ (eq_true hk)]
      omega
    rw [h1, ih (Nat.le_of_succ_le hk), h2, ← add_assoc,
      Finset.sum_Ico_succ_top (Nat.le_add_right a k)]

variable [MeasurableSpace E] [MeasurableAdd₂ E] {μ : Measure Ω} {N : E → ℝ≥0∞}
  {Y : ℕ → Ω → E}

/-- **Ottaviani's inequality for a block** `Y_a, …, Y_{a+L-1}` of an independent sequence
(Proposition A.1.1, p. 595, through `ottaviani`):
`(1 - max_{1 ≤ k ≤ L} P(‖∑_{a+k ≤ i < a+L} Yᵢ‖ > μ)) P(max_{1 ≤ k ≤ L} ‖∑_{a ≤ i < a+k} Yᵢ‖ > λ + μ)
≤ P(‖∑_{a ≤ i < a+L} Yᵢ‖ > λ)`. -/
theorem ottaviani_Ico [IsProbabilityMeasure μ] (hN : IsSupNormLike N)
    (hYm : ∀ i, Measurable (Y i)) (hY : iIndepFun Y μ) (a L : ℕ) (lam eta : ℝ≥0∞) :
    (1 - (Icc 1 L).sup fun k => μ {ω | eta < N (∑ i ∈ Ico (a + k) (a + L), Y i ω)}) *
      μ {ω | lam + eta < (Icc 1 L).sup fun k => N (∑ i ∈ Ico a (a + k), Y i ω)} ≤
      μ {ω | lam < N (∑ i ∈ Ico a (a + L), Y i ω)} := by
  have h := ottaviani (μ := μ) hN (fun i => hYm (blockIdx a L i))
    (hY.precomp (blockIdx_injective a L)) L lam eta
  have hS : ∀ k, k ≤ L → ∀ ω, partialSum (fun i => Y (blockIdx a L i)) k ω =
      ∑ i ∈ Ico a (a + k), Y i ω := fun k hk ω => partialSum_blockIdx Y a L hk ω
  have e1 : ((Icc 1 L).sup fun k => μ {ω | eta < N (partialSum (fun i => Y (blockIdx a L i)) L ω -
      partialSum (fun i => Y (blockIdx a L i)) k ω)}) =
      (Icc 1 L).sup fun k => μ {ω | eta < N (∑ i ∈ Ico (a + k) (a + L), Y i ω)} := by
    refine Finset.sup_congr rfl fun k hk => ?_
    have hkL := (mem_Icc.1 hk).2
    congr 1
    ext ω
    have hsub : ∑ i ∈ Ico a (a + L), Y i ω - ∑ i ∈ Ico a (a + k), Y i ω =
        ∑ i ∈ Ico (a + k) (a + L), Y i ω := by
      rw [sub_eq_iff_eq_add', Finset.sum_Ico_consecutive _ (Nat.le_add_right a k) (by omega)]
    simp only [Set.mem_ofPred_eq]
    rw [hS k hkL, hS L le_rfl, hsub]
  have e2 : ∀ ω, maxSum N (fun i => Y (blockIdx a L i)) L ω =
      (Icc 1 L).sup fun k => N (∑ i ∈ Ico a (a + k), Y i ω) := fun ω =>
    Finset.sup_congr rfl fun k hk => by rw [hS k (mem_Icc.1 hk).2]
  rw [e1] at h
  simp only [e2, hS L le_rfl] at h
  exact h

/-- Ottaviani's inequality for a block when every term of the maximum in the denominator is at
most `1/2`: `P(max_k ‖∑_{a ≤ i < a+k} Yᵢ‖ > λ + μ) ≤ 2 P(‖∑_{a ≤ i < a+L} Yᵢ‖ > λ)`. -/
theorem measure_lt_sup_le_two_mul [IsProbabilityMeasure μ] (hN : IsSupNormLike N)
    (hYm : ∀ i, Measurable (Y i)) (hY : iIndepFun Y μ) (a L : ℕ) (lam eta : ℝ≥0∞)
    (hden : ∀ k ∈ Icc 1 L, μ {ω | eta < N (∑ i ∈ Ico (a + k) (a + L), Y i ω)} ≤ 2⁻¹) :
    μ {ω | lam + eta < (Icc 1 L).sup fun k => N (∑ i ∈ Ico a (a + k), Y i ω)} ≤
      2 * μ {ω | lam < N (∑ i ∈ Ico a (a + L), Y i ω)} := by
  have h := ottaviani_Ico hN hYm hY a L lam eta
  have hm : (2 : ℝ≥0∞)⁻¹ ≤ 1 - (Icc 1 L).sup fun k =>
      μ {ω | eta < N (∑ i ∈ Ico (a + k) (a + L), Y i ω)} :=
    calc (2 : ℝ≥0∞)⁻¹ = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ _ := tsub_le_tsub_left (Finset.sup_le hden) 1
  set A := μ {ω | lam + eta < (Icc 1 L).sup fun k => N (∑ i ∈ Ico a (a + k), Y i ω)}
  calc A = 2 * (2⁻¹ * A) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * ((1 - (Icc 1 L).sup fun k =>
          μ {ω | eta < N (∑ i ∈ Ico (a + k) (a + L), Y i ω)}) * A) := by gcongr
    _ ≤ _ := by gcongr

end Blocks

/-- The extended norm of `ℝ` satisfies the axioms of `IsSupNormLike`. -/
theorem isSupNormLike_enorm_real : IsSupNormLike (fun x : ℝ => ‖x‖ₑ) where
  measurable := measurable_enorm
  map_zero := enorm_zero
  add_le x y := enorm_add_le x y
  neg x := enorm_neg x
  add_self x := by
    rw [← two_mul, enorm_mul]
    congr 1
    rw [Real.enorm_eq_ofReal (by norm_num)]
    exact ENNReal.ofReal_ofNat 2

/-! ### Partial sums of real i.i.d. variables: the time direction -/

section PartialSums

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Chebyshev's inequality for a sum of independent centred square-integrable variables:
`P(|∑_{i ∈ I} Zᵢ| ≥ c) ≤ ∑_{i ∈ I} Var Zᵢ / c²`. -/
theorem measure_le_abs_sum_le_of_iIndepFun {Z : ℕ → Ω → ℝ} (hind : iIndepFun Z μ)
    (h2 : ∀ i, MemLp (Z i) 2 μ) (h0 : ∀ i, ∫ ω, Z i ω ∂μ = 0) (I : Finset ℕ) {c : ℝ}
    (hc : 0 < c) :
    μ {ω | c ≤ |∑ i ∈ I, Z i ω|} ≤
      ENNReal.ofReal ((∑ i ∈ I, variance (Z i) μ) / c ^ 2) := by
  have hS : MemLp (∑ i ∈ I, Z i) 2 μ := memLp_finsetSum' I fun i _ => h2 i
  have hmean : μ[∑ i ∈ I, Z i] = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum I fun i _ => (h2 i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ => h0 i
  have hvar : variance (∑ i ∈ I, Z i) μ = ∑ i ∈ I, variance (Z i) μ :=
    IndepFun.variance_sum (fun i _ => h2 i) fun i _ j _ hij => hind.indepFun hij
  have h := meas_ge_le_variance_div_sq hS hc
  rw [hmean, hvar] at h
  simpa only [Finset.sum_apply, sub_zero] using h

/-- **Hoeffding's inequality, two-sided**, for independent sub-Gaussian variables with a common
parameter `c` (Mathlib's `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`):
`P(|∑_{i ∈ I} Zᵢ| > x) ≤ 2 exp(-x² / (2 L c))` whenever `#I ≤ L`. -/
theorem measure_lt_abs_sum_le_of_subgaussian {Z : ℕ → Ω → ℝ} (hind : iIndepFun Z μ)
    {c : ℝ≥0} (hsub : ∀ i, HasSubgaussianMGF (Z i) c μ) (I : Finset ℕ) {x L : ℝ}
    (hx : 0 ≤ x) (hL : (I.card : ℝ) ≤ L) (hcL : 0 < L * c) :
    μ {ω | x < |∑ i ∈ I, Z i ω|} ≤ ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * (L * c)))) := by
  rcases Nat.eq_zero_or_pos I.card with h0 | hpos
  · rw [Finset.card_eq_zero.1 h0]
    have : {ω : Ω | x < |∑ i ∈ (∅ : Finset ℕ), Z i ω|} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h => by simp at h; linarith
    rw [this, measure_empty]
    exact zero_le
  have hcard : (0 : ℝ) < I.card := by exact_mod_cast hpos
  have hc : (0 : ℝ) < c := by
    rcases (c.coe_nonneg).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hcL; exact absurd hcL (lt_irrefl 0)
  have hexp : ∀ r : ℝ, r ≤ Real.exp (-x ^ 2 / (2 * ((∑ _i ∈ I, c : ℝ≥0) : ℝ))) →
      r ≤ Real.exp (-x ^ 2 / (2 * (L * c))) := by
    intro r hr
    refine hr.trans (Real.exp_le_exp.2 ?_)
    simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg x) (mul_pos two_pos (mul_pos hcard hc))
      (by gcongr)
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (c := fun _ => c) (s := I)
    (fun i _ => hsub i) hx
  have hnind : iIndepFun (fun i => -Z i) μ :=
    hind.comp (fun _ x => -x) fun _ => measurable_neg
  have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hnind (c := fun _ => c) (s := I)
    (fun i _ => (hsub i).neg) hx
  have hsub_set : {ω | x < |∑ i ∈ I, Z i ω|} ⊆
      {ω | x ≤ ∑ i ∈ I, Z i ω} ∪ {ω | x ≤ ∑ i ∈ I, (-Z i) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply, Finset.sum_neg_distrib] at hω ⊢
    rcases lt_abs.1 hω with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  calc μ {ω | x < |∑ i ∈ I, Z i ω|}
      ≤ μ {ω | x ≤ ∑ i ∈ I, Z i ω} + μ {ω | x ≤ ∑ i ∈ I, (-Z i) ω} :=
        (measure_mono hsub_set).trans (measure_union_le _ _)
    _ = ENNReal.ofReal (μ.real {ω | x ≤ ∑ i ∈ I, Z i ω}) +
          ENNReal.ofReal (μ.real {ω | x ≤ ∑ i ∈ I, (-Z i) ω}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * (L * c)))) +
          ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * (L * c)))) :=
        add_le_add (ENNReal.ofReal_le_ofReal (hexp _ h1))
          (ENNReal.ofReal_le_ofReal (hexp _ h2))
    _ = ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * (L * c)))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

/-- Clipping at level `M ≥ 0` moves a point towards `0`: `|z - max(-M, min(M, z))| ≤ |z|`. -/
theorem abs_sub_clip_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : |z - max (-M) (min M z)| ≤ |z| := by
  have h1 := neg_abs_le z
  have h2 := le_abs_self z
  rcases le_total z M with hzM | hzM
  · rw [min_eq_right hzM]
    rcases le_total (-M) z with hz | hz
    · rw [max_eq_right hz, sub_self, abs_zero]; exact abs_nonneg z
    · rw [max_eq_left hz, abs_le]; constructor <;> linarith
  · rw [min_eq_left hzM, max_eq_right (by linarith), abs_le]; constructor <;> linarith

/-- The `L₂` truncation error tends to zero: `E (Z - max(-M, min(M, Z)))² → 0` as `M → ∞`
(dominated convergence). -/
theorem tendsto_integral_sub_clip_sq {Z : Ω → ℝ} (h2 : MemLp Z 2 μ) :
    Tendsto (fun M : ℕ => ∫ ω, (Z ω - max (-(M : ℝ)) (min (M : ℝ) (Z ω))) ^ 2 ∂μ) atTop
      (𝓝 0) := by
  have hcl : ∀ M : ℝ, Continuous fun x : ℝ => max (-M) (min M x) := fun M =>
    continuous_const.max (continuous_const.min continuous_id)
  have := tendsto_integral_of_dominated_convergence (fun ω => Z ω ^ 2)
    (F := fun (M : ℕ) ω => (Z ω - max (-(M : ℝ)) (min (M : ℝ) (Z ω))) ^ 2) (f := fun _ => 0)
    (fun M => ((h2.aestronglyMeasurable.sub
      ((hcl M).comp_aestronglyMeasurable h2.aestronglyMeasurable)).pow 2))
    h2.integrable_sq (fun M => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · simpa using this
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.2 (abs_sub_clip_le (Nat.cast_nonneg M) (Z ω))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|Z ω|⌉₊] with M hM
    have hM' : |Z ω| ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM)
    rw [min_eq_right (le_of_abs_le hM'), max_eq_right (neg_le_of_abs_le hM'), sub_self]
    simp

/-- `ofReal (1/2) = 2⁻¹`. -/
theorem ofReal_one_half : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- `exp(-x) ≤ 2 / x²` for `x > 0`. -/
theorem exp_neg_le_two_div_sq {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 2 / x ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hx.le
  rw [Real.exp_neg, ← inv_div]
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- **Truncation of an i.i.d. sequence** (the library's own device for §2.12): a centred square
integrable i.i.d. sequence splits as `Yᵢ = Uᵢ + Vᵢ` with `(Uᵢ)` independent and sub-Gaussian with
a common parameter (a centred truncation of `Yᵢ`) and `(Vᵢ)` independent, centred, with
variances at most a prescribed `τ > 0`. -/
theorem exists_truncation {Y : ℕ → Ω → ℝ} (hYm : ∀ i, Measurable (Y i)) (hY : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (h2 : MemLp (Y 0) 2 μ) (h0 : ∫ ω, Y 0 ω ∂μ = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (cU : ℝ≥0) (U V : ℕ → Ω → ℝ), 0 < cU ∧ (∀ i ω, Y i ω = U i ω + V i ω) ∧
      (∀ i, Measurable (U i)) ∧ (∀ i, Measurable (V i)) ∧ iIndepFun U μ ∧ iIndepFun V μ ∧
      (∀ i, HasSubgaussianMGF (U i) cU μ) ∧ (∀ i, MemLp (V i) 2 μ) ∧
      (∀ i, ∫ ω, V i ω ∂μ = 0) ∧ ∀ i, variance (V i) μ ≤ τ := by
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.1 ((tendsto_integral_sub_clip_sq h2).eventually
    (gt_mem_nhds hτ))
  set Mr : ℝ := ((M0 + 1 : ℕ) : ℝ) with hMrdef
  have hMr : 0 < Mr := by rw [hMrdef]; positivity
  have hτ' : ∫ ω, (Y 0 ω - max (-Mr) (min Mr (Y 0 ω))) ^ 2 ∂μ < τ :=
    hM0 (M0 + 1) (Nat.le_succ M0)
  set clip : ℝ → ℝ := fun x => max (-Mr) (min Mr x) with hclipdef
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hclipb : ∀ x, clip x ∈ Set.Icc (-Mr) Mr := fun x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  set m : ℝ := ∫ ω, clip (Y 0 ω) ∂μ with hmdef
  have hY2 : ∀ i, MemLp (Y i) 2 μ := fun i => (hid i).memLp_iff.2 h2
  have hclipm : ∀ i, Measurable fun ω => clip (Y i ω) := fun i =>
    hclip.measurable.comp (hYm i)
  have hclip2 : ∀ i, MemLp (fun ω => clip (Y i ω)) 2 μ := fun i =>
    memLp_of_bounded (ae_of_all _ fun ω => hclipb _) (hclipm i).aestronglyMeasurable 2
  have hclipint : ∀ i, ∫ ω, clip (Y i ω) ∂μ = m := fun i =>
    ((hid i).comp hclip.measurable).integral_eq
  refine ⟨(‖Mr - -Mr‖₊ / 2) ^ 2, fun i ω => clip (Y i ω) - m,
    fun i ω => Y i ω - clip (Y i ω) + m, ?_, fun i ω => by ring,
    fun i => (hclipm i).sub_const m, fun i => ((hYm i).sub (hclipm i)).add_const m,
    hY.comp (fun _ x => clip x - m) fun _ => hclip.measurable.sub_const m,
    hY.comp (fun _ x => x - clip x + m) fun _ =>
      (measurable_id.sub hclip.measurable).add_const m, fun i => ?_,
    fun i => ((hY2 i).sub (hclip2 i)).add (memLp_const m), fun i => ?_, fun i => ?_⟩
  · have : (0 : ℝ) < ((‖Mr - -Mr‖₊ / 2) ^ 2 : ℝ≥0) := by
      rw [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, sub_neg_eq_add,
        abs_of_pos (by linarith)]
      push_cast
      positivity
    exact_mod_cast this
  · have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun ω => clip (Y i ω)) (a := -Mr)
      (b := Mr) (hclipm i).aemeasurable (ae_of_all _ fun ω => hclipb _)
    rw [hclipint i] at h
    exact h
  · have hI1 : ∫ ω, (Y i ω - clip (Y i ω) + m) ∂μ =
        (∫ ω, (Y i ω - clip (Y i ω)) ∂μ) + ∫ _ω, m ∂μ :=
      integral_add (((hY2 i).sub (hclip2 i)).integrable one_le_two) (integrable_const m)
    have hI2 : ∫ ω, (Y i ω - clip (Y i ω)) ∂μ = (∫ ω, Y i ω ∂μ) - ∫ ω, clip (Y i ω) ∂μ :=
      integral_sub ((hY2 i).integrable one_le_two) ((hclip2 i).integrable one_le_two)
    rw [hI1, hI2, (hid i).integral_eq, h0, hclipint i, integral_const]
    simp
  · have h1 : variance (fun ω => Y i ω - clip (Y i ω) + m) μ =
        variance (fun ω => Y i ω - clip (Y i ω)) μ :=
      variance_add_const (((hY2 i).sub (hclip2 i)).aestronglyMeasurable) m
    rw [h1]
    refine (variance_le_expectation_sq ((hY2 i).sub (hclip2 i)).aestronglyMeasurable).trans
      (le_of_eq_of_le ?_ hτ'.le)
    exact ((hid i).comp ((measurable_id.sub hclip.measurable).pow_const 2)).integral_eq

/-- The deterministic step of `exists_blocks_measure_le`: if `yᵢ = uᵢ + vᵢ`, `a ≤ b ≤ n`, and
`|∑_{i<p} yᵢ − ∑_{i<q} yᵢ| > c` for some `p, q ∈ [a, b]`, then either
`max_{1 ≤ k ≤ n} |∑_{i<k} vᵢ| > c/8` or `max_{1 ≤ k ≤ b-a} |∑_{a ≤ i < a+k} uᵢ| > c/4`. -/
theorem block_dichotomy {y u v : ℕ → ℝ} (huv : ∀ i, y i = u i + v i) {a b n : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) {c : ℝ} (hc : 0 < c) {p q : ℕ} (hp : p ∈ Icc a b)
    (hq : q ∈ Icc a b) (hpq : c < |∑ i ∈ range p, y i - ∑ i ∈ range q, y i|) :
    ENNReal.ofReal (c / 16) + ENNReal.ofReal (c / 16) <
        (Icc 1 n).sup (fun k => ‖∑ i ∈ Ico 0 (0 + k), v i‖ₑ) ∨
      ENNReal.ofReal (c / 8) + ENNReal.ofReal (c / 8) <
        (Icc 1 (b - a)).sup (fun k => ‖∑ i ∈ Ico a (a + k), u i‖ₑ) := by
  have hsplit : ∀ r ∈ Icc a b, ∑ i ∈ range r, y i - ∑ i ∈ range a, y i =
      ∑ i ∈ Ico a r, y i := fun r hr => (Finset.sum_Ico_eq_sub _ (mem_Icc.1 hr).1).symm
  obtain ⟨r, hr, hrc⟩ : ∃ r ∈ Icc a b, c / 2 < |∑ i ∈ Ico a r, y i| := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon p hp
    have h2 := hcon q hq
    rw [← hsplit p hp] at h1
    rw [← hsplit q hq] at h2
    have h3 := abs_sub_le (∑ i ∈ range p, y i) (∑ i ∈ range a, y i) (∑ i ∈ range q, y i)
    rw [abs_sub_comm (∑ i ∈ range a, y i)] at h3
    linarith
  have hYUV : ∑ i ∈ Ico a r, y i = ∑ i ∈ Ico a r, u i + ∑ i ∈ Ico a r, v i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => huv i
  rw [hYUV] at hrc
  have habs := abs_add_le (∑ i ∈ Ico a r, u i) (∑ i ∈ Ico a r, v i)
  have hc8 : 0 < c / 8 := div_pos hc (by norm_num)
  have hc16 : 0 < c / 16 := div_pos hc (by norm_num)
  by_cases hU : c / 4 < |∑ i ∈ Ico a r, u i|
  · refine Or.inr ?_
    have hra : a < r := by
      by_contra h
      push Not at h
      have hr' : r = a := le_antisymm h (mem_Icc.1 hr).1
      rw [hr', Finset.Ico_self, Finset.sum_empty, abs_zero] at hU
      linarith
    have hrb := (mem_Icc.1 hr).2
    rw [← ENNReal.ofReal_add hc8.le hc8.le]
    refine lt_of_lt_of_le ?_ (Finset.le_sup (f := fun k => ‖∑ i ∈ Ico a (a + k), u i‖ₑ)
      (mem_Icc.2 ⟨(by omega : 1 ≤ r - a), (by omega : r - a ≤ b - a)⟩))
    simp only [Real.enorm_eq_ofReal_abs]
    rw [show a + (r - a) = r by omega]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  · refine Or.inl ?_
    push Not at hU
    have hV : c / 4 < |∑ i ∈ Ico a r, v i| := by linarith
    rw [Finset.sum_Ico_eq_sub _ (mem_Icc.1 hr).1] at hV
    have hle := abs_sub (∑ i ∈ range r, v i) (∑ i ∈ range a, v i)
    have hrn : r ≤ n := (mem_Icc.1 hr).2.trans hbn
    have han : a ≤ n := hab.trans hbn
    obtain ⟨r', hr'n, hr'⟩ : ∃ r' ≤ n, c / 8 < |∑ i ∈ range r', v i| := by
      by_contra hcon
      push Not at hcon
      have := hcon r hrn
      have := hcon a han
      linarith
    have hr'1 : 1 ≤ r' := by
      rcases Nat.eq_zero_or_pos r' with h | h
      · rw [h, Finset.range_zero, Finset.sum_empty, abs_zero] at hr'
        linarith
      · exact h
    rw [← ENNReal.ofReal_add hc16.le hc16.le]
    refine lt_of_lt_of_le ?_ (Finset.le_sup (f := fun k => ‖∑ i ∈ Ico 0 (0 + k), v i‖ₑ)
      (mem_Icc.2 ⟨hr'1, hr'n⟩))
    simp only [zero_add, ← Finset.range_eq_Ico, Real.enorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

/-- The remainder part of `exists_blocks_measure_le`: Ottaviani's inequality and Chebyshev's
inequality for independent centred variables with variances at most `v`, when `n v ≤ θ (c/16)²`
and `θ ≤ 1/2`. -/
theorem measure_remainder_le {V : ℕ → Ω → ℝ} (hVm : ∀ i, Measurable (V i))
    (hVind : iIndepFun V μ) (hV2 : ∀ i, MemLp (V i) 2 μ) (hV0 : ∀ i, ∫ ω, V i ω ∂μ = 0)
    {v θ c : ℝ} (hv : ∀ i, variance (V i) μ ≤ v) (hc : 0 < c) (n : ℕ)
    (hθ : n * v ≤ θ * (c / 16) ^ 2) (hθ1 : θ ≤ 1 / 2) :
    μ {ω | ENNReal.ofReal (c / 16) + ENNReal.ofReal (c / 16) <
      (Icc 1 n).sup fun k => ‖∑ i ∈ Ico 0 (0 + k), V i ω‖ₑ} ≤ 2 * ENNReal.ofReal θ := by
  have hc16 : 0 < c / 16 := by positivity
  have hVI : ∀ I : Finset ℕ, I.card ≤ n →
      μ {ω | ENNReal.ofReal (c / 16) < ‖∑ i ∈ I, V i ω‖ₑ} ≤ ENNReal.ofReal θ := by
    intro I hI
    refine (measure_mono fun ω hω => ?_).trans
      ((measure_le_abs_sum_le_of_iIndepFun hVind hV2 hV0 I hc16).trans
        (ENNReal.ofReal_le_ofReal ?_))
    · simp only [Set.mem_ofPred_eq, Real.enorm_eq_ofReal_abs] at hω ⊢
      exact ((ENNReal.ofReal_lt_ofReal_iff'.1 hω).1).le
    · have hv0 : 0 ≤ v := (variance_nonneg _ _).trans (hv 0)
      have hsum : ∑ i ∈ I, variance (V i) μ ≤ n * v :=
        calc ∑ i ∈ I, variance (V i) μ ≤ ∑ _i ∈ I, v := Finset.sum_le_sum fun i _ => hv i
          _ = I.card * v := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ n * v := by gcongr
      rw [div_le_iff₀ (by positivity)]
      exact hsum.trans hθ
  refine (measure_lt_sup_le_two_mul isSupNormLike_enorm_real hVm hVind 0 n _ _
    fun k hk => ?_).trans ?_
  · refine (hVI _ ?_).trans ((ENNReal.ofReal_le_ofReal hθ1).trans_eq ofReal_one_half)
    rw [Nat.card_Ico]
    omega
  · gcongr
    exact hVI _ (by rw [Nat.card_Ico]; omega)

/-- The bounded part of `exists_blocks_measure_le` on one block: Ottaviani's inequality and
Hoeffding's inequality for independent sub-Gaussian variables with parameter `cU`, for a block
of length `L ≤ Lr`, with `q = 2 exp(-(c/8)² / (2 Lr cU)) ≤ 1/2`. -/
theorem measure_block_le {U : ℕ → Ω → ℝ} (hUm : ∀ i, Measurable (U i)) (hUind : iIndepFun U μ)
    {cU : ℝ≥0} (hUsub : ∀ i, HasSubgaussianMGF (U i) cU μ) {c Lr : ℝ} (hc : 0 < c)
    (hLr : 0 < Lr * cU) (a L : ℕ) (hL : (L : ℝ) ≤ Lr)
    (hq : 2 * Real.exp (-(c / 8) ^ 2 / (2 * (Lr * cU))) ≤ 1 / 2) :
    μ {ω | ENNReal.ofReal (c / 8) + ENNReal.ofReal (c / 8) <
      (Icc 1 L).sup fun k => ‖∑ i ∈ Ico a (a + k), U i ω‖ₑ} ≤
      2 * ENNReal.ofReal (2 * Real.exp (-(c / 8) ^ 2 / (2 * (Lr * cU)))) := by
  have hc8 : 0 < c / 8 := by positivity
  have hUI : ∀ I : Finset ℕ, (I.card : ℝ) ≤ Lr →
      μ {ω | ENNReal.ofReal (c / 8) < ‖∑ i ∈ I, U i ω‖ₑ} ≤
        ENNReal.ofReal (2 * Real.exp (-(c / 8) ^ 2 / (2 * (Lr * cU)))) := by
    intro I hI
    refine (measure_mono fun ω hω => ?_).trans
      (measure_lt_abs_sum_le_of_subgaussian hUind hUsub I hc8.le hI hLr)
    simp only [Set.mem_ofPred_eq, Real.enorm_eq_ofReal_abs] at hω ⊢
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hω).1
  refine (measure_lt_sup_le_two_mul isSupNormLike_enorm_real hUm hUind a L _ _
    fun k hk => ?_).trans ?_
  · refine (hUI _ ?_).trans ((ENNReal.ofReal_le_ofReal hq).trans_eq ofReal_one_half)
    refine le_trans ?_ hL
    rw [Nat.card_Ico]
    exact_mod_cast (by omega : a + L - (a + k) ≤ L)
  · gcongr
    refine hUI _ (le_trans ?_ hL)
    rw [Nat.card_Ico]
    exact_mod_cast (by omega : a + L - a ≤ L)

/-- The block lengths: `min(n, ⌊n(j+1)/K⌋) - ⌊nj/K⌋ ≤ 2n/K` when `K ≤ n`. -/
theorem block_length_le {n K j : ℕ} (hK : 0 < K) (hKn : K ≤ n) :
    ((min n (n * (j + 1) / K) - n * j / K : ℕ) : ℝ) ≤ 2 * n / K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hbK : min n (n * (j + 1) / K) * K ≤ n * (j + 1) :=
    (Nat.mul_le_mul_right K (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have haK : n * j < (n * j / K + 1) * K := by
    have h1 := Nat.div_add_mod (n * j) K
    have h2 := Nat.mod_lt (n * j) hK
    rw [add_mul, one_mul, mul_comm (n * j / K) K]
    omega
  have hbK' : ((min n (n * (j + 1) / K) : ℕ) : ℝ) * K ≤ n * j + n := by
    have : ((min n (n * (j + 1) / K) : ℕ) : ℝ) * K ≤ (n : ℝ) * (j + 1) := by
      exact_mod_cast hbK
    linarith
  have haK' : (n : ℝ) * j < ((n * j / K : ℕ) : ℝ) * K + K := by
    have : ((n * j : ℕ) : ℝ) < (((n * j / K + 1) * K : ℕ) : ℝ) := by exact_mod_cast haK
    push_cast at this
    linarith
  have hnK : (K : ℝ) ≤ n := by exact_mod_cast hKn
  rw [le_div_iff₀ hKr]
  rcases le_total (n * j / K) (min n (n * (j + 1) / K)) with h | h
  · rw [Nat.cast_sub h, sub_mul]
    linarith
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul]
    positivity

/-- **Time increments of the partial-sum process of an i.i.d. sequence** (the first term of
(2.12.2) in the proof of Theorem 2.12.1, p. 318, for a single function). Let `Y₀, Y₁, …` be
i.i.d. real, centred and square integrable, and `S_p = ∑_{i < p} Yᵢ`. For every `ε, η > 0`
there is `K₀` such that for every `K ≥ K₀` (then `K ≥ 1`) and **every** `n ≥ K`, with the blocks
`[a_j, b_j] = [⌊nj/K⌋, min(n, ⌊n(j+1)/K⌋)]`,
`P(∃ j < K, ∃ p, q ∈ [a_j, b_j], |S_p − S_q| > ε√n) ≤ η`.

The book obtains this through Ottaviani's inequality, the portmanteau theorem and the moments
of the Gaussian limit (Proposition A.2.3). The proof here is the library's own and avoids the
Gaussian limit: truncate `Yᵢ` (`exists_truncation`); the bounded part is handled block by block
by Ottaviani's and Hoeffding's inequalities (each block has at most `2n/K` terms), the remainder
over the whole range `[0, n]` by Ottaviani's and Chebyshev's inequalities. The bound is
non-asymptotic. -/
theorem exists_blocks_measure_le {Y : ℕ → Ω → ℝ} (hYm : ∀ i, Measurable (Y i))
    (hY : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (h2 : MemLp (Y 0) 2 μ)
    (h0 : ∫ ω, Y 0 ω ∂μ = 0) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → 0 < K ∧ ∀ n, K ≤ n → μ {ω | ∃ j < K,
      ∃ p ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
      ∃ q ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
        ε * √(n : ℝ) < |∑ i ∈ range p, Y i ω - ∑ i ∈ range q, Y i ω|} ≤
      ENNReal.ofReal η := by
  set θ : ℝ := min (1 / 2) (η / 4) with hθdef
  have hθ0 : 0 < θ := lt_min (by norm_num) (by linarith)
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθ2 : θ ≤ η / 4 := min_le_right _ _
  obtain ⟨cU, U, V, hcU, hUV, hUm, hVm, hUind, hVind, hUsub, hV2, hV0, hVvar⟩ :=
    exists_truncation hYm hY hid h2 h0 (show (0 : ℝ) < ε ^ 2 * θ / 256 by positivity)
  have hcUr : (0 : ℝ) < cU := hcU
  set α : ℝ := ε ^ 2 / (256 * cU) with hαdef
  have hα : 0 < α := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (16 / (α ^ 2 * η) + 3 / α)
  refine ⟨K₀, fun K hK₀K => ?_⟩
  have hK : 16 / (α ^ 2 * η) + 3 / α < K := lt_of_lt_of_le hK₀ (by exact_mod_cast hK₀K)
  have h16 : 0 < 16 / (α ^ 2 * η) := by positivity
  have h3 : 0 < 3 / α := by positivity
  have hK1 : 16 / (α ^ 2 * η) < K := by linarith
  have hK2 : 3 / α < K := by linarith
  have hKr : (0 : ℝ) < K := by linarith
  have hKpos : 0 < K := by exact_mod_cast hKr
  set q : ℝ := 2 * Real.exp (-(α * K)) with hqdef
  have hαK : 3 < α * K := by rw [div_lt_iff₀ hα] at hK2; linarith
  have hexp := exp_neg_le_two_div_sq (show 0 < α * K by positivity)
  have hq_half : q ≤ 1 / 2 := by
    have h9 : 9 < (α * K) ^ 2 := by nlinarith
    calc q ≤ 2 * (2 / (α * K) ^ 2) := by rw [hqdef]; gcongr
      _ = 4 / (α * K) ^ 2 := by ring
      _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
  have hKq : (K : ℝ) * (2 * q) ≤ η / 2 := by
    have h16' : 16 < K * (α ^ 2 * η) := (div_lt_iff₀ (by positivity)).1 hK1
    calc (K : ℝ) * (2 * q) = 4 * K * Real.exp (-(α * K)) := by rw [hqdef]; ring
      _ ≤ 4 * K * (2 / (α * K) ^ 2) := by gcongr
      _ = 8 / (α ^ 2 * K) := by field_simp; ring
      _ ≤ η / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
  refine ⟨hKpos, fun n hn => ?_⟩
  have hn0 : 0 < n := lt_of_lt_of_le hKpos hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  set c : ℝ := ε * √(n : ℝ) with hcdef
  have hc : 0 < c := mul_pos hε (Real.sqrt_pos.2 hnr)
  have hc2 : c ^ 2 = ε ^ 2 * n := by rw [hcdef, mul_pow, Real.sq_sqrt hnr.le]
  -- the exponent of Hoeffding's bound for blocks of length at most `2n/K`
  have hqeq : 2 * Real.exp (-(c / 8) ^ 2 / (2 * (2 * n / K * cU))) = q := by
    rw [hqdef, div_pow, hc2, hαdef]
    congr 2
    field_simp
    ring
  have hLr : (0 : ℝ) < 2 * n / K * cU := by positivity
  have hsub : {ω | ∃ j < K, ∃ p ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
      ∃ q ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
        ε * √(n : ℝ) < |∑ i ∈ range p, Y i ω - ∑ i ∈ range q, Y i ω|} ⊆
      {ω | ENNReal.ofReal (c / 16) + ENNReal.ofReal (c / 16) <
          (Icc 1 n).sup fun k => ‖∑ i ∈ Ico 0 (0 + k), V i ω‖ₑ} ∪
        ⋃ j ∈ range K, {ω | ENNReal.ofReal (c / 8) + ENNReal.ofReal (c / 8) <
          (Icc 1 (min n (n * (j + 1) / K) - n * j / K)).sup
            fun k => ‖∑ i ∈ Ico (n * j / K) (n * j / K + k), U i ω‖ₑ} := by
    rintro ω ⟨j, hj, p, hp, q', hq', hpq⟩
    have hab : n * j / K ≤ min n (n * (j + 1) / K) :=
      le_min (Nat.div_le_of_le_mul (by rw [mul_comm K n]; exact Nat.mul_le_mul_left n hj.le))
        (Nat.div_le_div_right (Nat.mul_le_mul_left n (Nat.le_succ j)))
    rcases block_dichotomy (fun i => hUV i ω) hab (min_le_left _ _) hc hp hq' hpq with h | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, mem_range.2 hj, h⟩)
  have hrem := measure_remainder_le hVm hVind hV2 hV0 hVvar hc n
    (le_of_eq (by rw [div_pow, hc2]; ring)) hθ1
  calc μ _ ≤ μ ({ω | ENNReal.ofReal (c / 16) + ENNReal.ofReal (c / 16) <
          (Icc 1 n).sup fun k => ‖∑ i ∈ Ico 0 (0 + k), V i ω‖ₑ} ∪
        ⋃ j ∈ range K, {ω | ENNReal.ofReal (c / 8) + ENNReal.ofReal (c / 8) <
          (Icc 1 (min n (n * (j + 1) / K) - n * j / K)).sup
            fun k => ‖∑ i ∈ Ico (n * j / K) (n * j / K + k), U i ω‖ₑ}) :=
        measure_mono hsub
    _ ≤ 2 * ENNReal.ofReal θ + ∑ j ∈ range K, 2 * ENNReal.ofReal q := by
        refine (measure_union_le _ _).trans (add_le_add hrem ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        have h := measure_block_le hUm hUind hUsub hc hLr (n * j / K)
          (min n (n * (j + 1) / K) - n * j / K) (block_length_le hKpos hn)
          (hqeq.trans_le hq_half)
        rwa [hqeq] at h
    _ = ENNReal.ofReal (2 * θ) + ENNReal.ofReal (K * (2 * q)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (p := (K : ℝ)) hKr.le,
          ENNReal.ofReal_mul (p := (2 : ℝ)) (q := q) (by norm_num),
          ENNReal.ofReal_mul (p := (2 : ℝ)) (q := θ) (by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
        gcongr
        linarith
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end PartialSums

/-! ### The sequential empirical process -/

section Sequential

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The centred partial sum `∑_{i < k} (f(xᵢ) − Pf)` of the sample `x₀, x₁, …`. -/
noncomputable def centredPartialSum (P : Measure 𝒳) (f : 𝒳 → ℝ) (x : ℕ → 𝒳) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, (f (x i) - ∫ z, f z ∂P)

/-- **The sequential empirical process** (van der Vaart and Wellner (2023), §2.12.1, p. 316):
`ℤₙ(s, f) = n^{-1/2} ∑_{i=1}^{⌊ns⌋} (f(Xᵢ) − Pf)`. The sample is `0`-indexed, so the sum runs
over `i < ⌊ns⌋`, and `ℤₙ(1, f) = 𝔾ₙ f` (`seqEmpProc_one`). -/
noncomputable def seqEmpProc (P : Measure 𝒳) (n : ℕ) (x : ℕ → 𝒳) (s : ℝ) (f : 𝒳 → ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * centredPartialSum P f x ⌊n * s⌋₊

theorem empProc_eq_centredPartialSum (P : Measure 𝒳) (h : 𝒳 → ℝ) (x : ℕ → 𝒳) (n : ℕ) :
    empProc P h (fun i : Fin n => x i) = (√(n : ℝ))⁻¹ * centredPartialSum P h x n := by
  simp only [empProc, centredPartialSum]
  rw [Fin.sum_univ_eq_sum_range (fun i => h (x i) - ∫ z, h z ∂P)]

/-- `ℤₙ(1, f) = 𝔾ₙ f` (p. 316). -/
theorem seqEmpProc_one (P : Measure 𝒳) (n : ℕ) (x : ℕ → 𝒳) (f : 𝒳 → ℝ) :
    seqEmpProc P n x 1 f = empProc P f (fun i : Fin n => x i) := by
  rw [seqEmpProc, mul_one, Nat.floor_natCast, empProc_eq_centredPartialSum]

theorem centredPartialSum_sub {P : Measure 𝒳} {f g : 𝒳 → ℝ} (hf : Integrable f P)
    (hg : Integrable g P) (x : ℕ → 𝒳) (k : ℕ) :
    centredPartialSum P (f - g) x k = centredPartialSum P f x k - centredPartialSum P g x k := by
  simp only [centredPartialSum, Pi.sub_apply, integral_sub hf hg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem abs_centredPartialSum_le {P : Measure 𝒳} {G : 𝒳 → ℝ} (hGi : Integrable G P)
    {f : 𝒳 → ℝ} (hf : ∀ z, |f z| ≤ G z) (x : ℕ → 𝒳) {k n : ℕ} (hkn : k ≤ n) :
    |centredPartialSum P f x k| ≤ ∑ i ∈ range n, (G (x i) + ∫ z, G z ∂P) := by
  have hint : |∫ z, f z ∂P| ≤ ∫ z, G z ∂P :=
    (abs_integral_le_integral_abs).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) hGi
        (Eventually.of_forall hf))
  have hG0 : ∀ z, 0 ≤ G z := fun z => (abs_nonneg _).trans (hf z)
  have hGi0 : 0 ≤ ∫ z, G z ∂P := integral_nonneg hG0
  calc |centredPartialSum P f x k| ≤ ∑ i ∈ range k, |f (x i) - ∫ z, f z ∂P| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range k, (G (x i) + ∫ z, G z ∂P) :=
        Finset.sum_le_sum fun i _ => (abs_sub _ _).trans (add_le_add (hf _) hint)
    _ ≤ ∑ i ∈ range n, (G (x i) + ∫ z, G z ∂P) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hkn)
          fun i _ _ => add_nonneg (hG0 _) hGi0

theorem natFloor_mul_le {n : ℕ} {s : ℝ} (hs : s ≤ 1) : ⌊(n : ℝ) * s⌋₊ ≤ n :=
  (Nat.floor_le_floor (mul_le_of_le_one_right (Nat.cast_nonneg n) hs)).trans
    (Nat.floor_natCast n).le

/-- **The sequential empirical process as an element of `ℓ^∞([0, 1] × 𝓕)`**, for a class with an
integrable envelope `G` (the sample paths are bounded by `n^{-1/2} ∑_{i<n} (G(xᵢ) + PG)`). -/
noncomputable def seqEmpProcLInf (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (n : ℕ) (x : ℕ → 𝒳) :
    LInf (Set.Icc (0 : ℝ) 1 × 𝓕) :=
  ⟨fun p => seqEmpProc P n x p.1 p.2, memℓp_infty_iff.2
    ⟨(√(n : ℝ))⁻¹ * ∑ i ∈ range n, (G (x i) + ∫ z, G z ∂P), by
      rintro _ ⟨p, rfl⟩
      show ‖seqEmpProc P n x p.1 p.2‖ ≤ _
      rw [Real.norm_eq_abs, seqEmpProc, abs_mul,
        abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (abs_centredPartialSum_le hGi (hG p.2 p.2.2) x
        (natFloor_mul_le p.1.2.2)) (inv_nonneg.2 (Real.sqrt_nonneg _))⟩⟩

@[simp]
theorem seqEmpProcLInf_apply (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (n : ℕ) (x : ℕ → 𝒳)
    (p : Set.Icc (0 : ℝ) 1 × 𝓕) :
    seqEmpProcLInf P hGi hG n x p = seqEmpProc P n x p.1 p.2 := rfl

end Sequential


/-! ### The function direction: Ottaviani's inequality and asymptotic equicontinuity -/

section FunctionDirection

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Stationarity**: for an i.i.d. sequence, a measurable event defined through
`X_k, …, X_{k+m-1}` has the probability of the same event for `X_0, …, X_{m-1}`. -/
theorem measure_shift_sample_eq (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (k m : ℕ) {B : Set (Fin m → 𝒳)} (hB : MeasurableSet B) :
    μ {ω | (fun i : Fin m => X (k + i) ω) ∈ B} = μ {ω | (fun i : Fin m => X i ω) ∈ B} := by
  have h1 := map_sample_eq_pi (X := fun i => X (k + i)) (fun i => hX _)
    (hind.precomp (add_right_injective k)) (fun i => hlaw _) m
  have h2 := map_sample_eq_pi hX hind hlaw m
  have hm1 : Measurable fun ω (i : Fin m) => X (k + i) ω := measurable_pi_iff.2 fun i => hX _
  have hm2 : Measurable fun ω (i : Fin m) => X i ω := measurable_pi_iff.2 fun i => hX _
  calc μ {ω | (fun i : Fin m => X (k + i) ω) ∈ B}
      = μ.map (fun ω (i : Fin m) => X (k + i) ω) B := (Measure.map_apply hm1 hB).symm
    _ = μ.map (fun ω (i : Fin m) => X i ω) B := by rw [h1, h2]
    _ = _ := Measure.map_apply hm2 hB

/-- Markov's inequality for an integrable nonnegative variable, in `ℝ≥0∞`. -/
theorem measure_le_le_ofReal_integral_div {W : Ω → ℝ} (hW0 : ∀ ω, 0 ≤ W ω)
    (hWi : Integrable W μ) {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ W ω} ≤ ENNReal.ofReal ((∫ ω, W ω ∂μ) / c) := by
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hW0) hWi c
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hc).2 h)

omit [MeasurableSpace 𝒳] in
/-- `‖∑_{i ∈ I} φᵢ‖_∞ > r` iff some coordinate of the sum exceeds `r` in absolute value. -/
theorem ofReal_lt_supNorm_sum_iff {D : Type*} (φ : ℕ → D → ℝ) (I : Finset ℕ) {r : ℝ}
    (hr : 0 ≤ r) :
    ENNReal.ofReal r < supNorm (∑ i ∈ I, φ i) ↔ ∃ p, r < |∑ i ∈ I, φ i p| := by
  simp only [supNorm, lt_iSup_iff, Finset.sum_apply, Real.enorm_eq_ofReal_abs]
  exact exists_congr fun p => ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr

/-- The centred differences `(f - g)(x) - P(f - g)` indexed by the close pairs
`closePairs P 𝓖 δ`. -/
noncomputable def closePairDev (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) (δ : ℝ) (x : 𝒳)
    (p : closePairs P 𝓖 δ) : ℝ :=
  ((p : (𝒳 → ℝ) × (𝒳 → ℝ)).1 - (p : (𝒳 → ℝ) × (𝒳 → ℝ)).2) x -
    ∫ z, ((p : (𝒳 → ℝ) × (𝒳 → ℝ)).1 - (p : (𝒳 → ℝ) × (𝒳 → ℝ)).2) z ∂P

omit [IsProbabilityMeasure P] in
theorem measurable_closePairDev {𝓖 : Set (𝒳 → ℝ)} (hGm : ∀ f ∈ 𝓖, Measurable f) (δ : ℝ) :
    Measurable (closePairDev P 𝓖 δ) :=
  measurable_pi_iff.2 fun p => ((hGm _ p.2.1).sub (hGm _ p.2.2.1)).sub_const _

omit [IsProbabilityMeasure P] in
theorem sum_range_closePairDev (𝓖 : Set (𝒳 → ℝ)) (δ : ℝ) (x : ℕ → 𝒳) (k : ℕ)
    (p : closePairs P 𝓖 δ) :
    ∑ i ∈ range k, closePairDev P 𝓖 δ (x i) p =
      centredPartialSum P ((p : (𝒳 → ℝ) × (𝒳 → ℝ)).1 - (p : (𝒳 → ℝ) × (𝒳 → ℝ)).2) x k :=
  rfl

/-- **Countable reduction for the partial sums**: if a countable subclass `𝓖` approximates every
member of `𝓕` in `L₂(P)` and at the points `x₀, …, x_{n-1}`, a pair `f, g ∈ 𝓕` with
`‖f − g‖_{P,2} < δ` and `|∑_{i<k} ((f − g)(xᵢ) − P(f − g))| > c`, `k ≤ n`, can be replaced by a
pair in `𝓖` (through `exists_mem_of_pointwiseSeparable`). -/
theorem exists_closePair_of_approx {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {x : ℕ → 𝒳} {n : ℕ}
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      Tendsto (fun m => eLpNorm (g m - f) 2 P) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun m => g m (x i)) atTop (𝓝 (f (x i))))
    {δ c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hkn : k ≤ n) {f g : 𝒳 → ℝ} (hf : f ∈ 𝓕) (hg : g ∈ 𝓕)
    (hfg : eLpNorm (f - g) 2 P < ENNReal.ofReal δ)
    (hgt : c < |centredPartialSum P (f - g) x k|) :
    1 ≤ k ∧ ∃ p : closePairs P 𝓖 δ, c < |∑ i ∈ range k, closePairDev P 𝓖 δ (x i) p| := by
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hgt
      simp [centredPartialSum] at hgt
      linarith
    · exact h
  refine ⟨hk1, ?_⟩
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hkr
  have key : ∀ h : 𝒳 → ℝ, |empProc P h (fun i : Fin k => x i)| =
      |centredPartialSum P h x k| / √(k : ℝ) := fun h => by
    rw [empProc_eq_centredPartialSum P h x k, abs_mul, abs_inv, abs_of_pos hsk, inv_mul_eq_div]
  have happrox' : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      Tendsto (fun m => eLpNorm (g m - f) 2 P) atTop (𝓝 0) ∧
      ∀ i : Fin k, Tendsto (fun m => g m (x i)) atTop (𝓝 (f (x i))) := by
    intro f hf
    obtain ⟨g, hg𝓖, hgL, hgp⟩ := happrox f hf
    exact ⟨g, hg𝓖, hgL, fun i => hgp ⟨i, lt_of_lt_of_le i.2 hkn⟩⟩
  have hx : c / √(k : ℝ) < |empProc P (f - g) (fun i : Fin k => x i)| := by
    rw [key]
    exact div_lt_div_of_pos_right hgt hsk
  obtain ⟨f', hf', g', hg', hfg', hgt'⟩ :=
    exists_mem_of_pointwiseSeparable h𝓖 hf2 happrox' hf hg hfg hx
  rw [key] at hgt'
  exact ⟨⟨(f', g'), hf', hg', hfg'⟩, (div_lt_div_iff_of_pos_right hsk).1 hgt'⟩

/-- The tail sums of `closePairDev` over `[k, n)` in terms of the shifted sample. -/
theorem sum_Ico_closePairDev (𝓖 : Set (𝒳 → ℝ)) (δ : ℝ) (k n : ℕ) (ω : Ω) :
    ∑ i ∈ Ico (0 + k) (0 + n), (fun i ω => closePairDev P 𝓖 δ (X i ω)) i ω =
      ∑ i : Fin (n - k), closePairDev P 𝓖 δ ((fun i : Fin (n - k) => X (k + i) ω) i) := by
  rw [zero_add, zero_add, Finset.sum_Ico_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range (fun i => closePairDev P 𝓖 δ (X (k + i) ω))]

/-- The denominator in Ottaviani's inequality for the partial sums over a Donsker class: tails of
length at least `n₀` are controlled through stationarity by asymptotic equicontinuity at sample
size `m = n - k`; shorter tails by the envelope through the nonnegative variable
`W = ∑_{i < n₀} (2|G(Xᵢ)| + 2P|G|)`. -/
theorem measure_tail_closePairDev_le (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {δ δ' ε c : ℝ} (hδ : δ ≤ δ') (hε : 0 < ε) (hc : 0 < c)
    {n0 : ℕ}
    (hn0 : ∀ m, n0 ≤ m → μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ' ∧
        ε / 2 < |empProc P (f - g) (fun i : Fin m => X i ω)|} ≤ 2⁻¹)
    {n : ℕ} (hcn : ε / 2 * √(n : ℝ) ≤ c / 2)
    (hW : μ {ω | c / 2 ≤ ∑ i ∈ range n0, (2 * |G (X i ω)| + 2 * ∫ z, |G z| ∂P)} ≤ 2⁻¹)
    (k : ℕ) :
    μ {ω | ENNReal.ofReal (c / 2) < supNorm (∑ i ∈ Ico (0 + k) (0 + n),
      (fun i ω => closePairDev P 𝓖 δ (X i ω)) i ω)} ≤ 2⁻¹ := by
  have hGm : ∀ f ∈ 𝓖, Measurable f := fun f hf => hFm f (h𝓖 hf)
  have : Countable (closePairs P 𝓖 δ) :=
    (Set.Countable.mono (s₁ := closePairs P 𝓖 δ) (s₂ := 𝓖 ×ˢ 𝓖)
      (fun p hp => Set.mem_prod.2 ⟨hp.1, hp.2.1⟩)
      (h𝓖c.prod h𝓖c)).to_subtype
  have hc2 : 0 < c / 2 := half_pos hc
  set m := n - k with hmdef
  set Φ : (Fin m → 𝒳) → (closePairs P 𝓖 δ → ℝ) := fun y => ∑ i : Fin m, closePairDev P 𝓖 δ (y i)
    with hΦdef
  have hΦm : Measurable Φ :=
    Finset.measurable_sum _ fun i _ => (measurable_closePairDev hGm δ).comp (measurable_pi_apply i)
  set B : Set (Fin m → 𝒳) := {y | ENNReal.ofReal (c / 2) < supNorm (Φ y)} with hBdef
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const (isSupNormLike_supNorm.measurable.comp hΦm)
  have hshift : {ω | ENNReal.ofReal (c / 2) < supNorm (∑ i ∈ Ico (0 + k) (0 + n),
      (fun i ω => closePairDev P 𝓖 δ (X i ω)) i ω)} =
      {ω | (fun i : Fin m => X (k + i) ω) ∈ B} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hBdef, hΦdef]
    rw [sum_Ico_closePairDev]
  rw [hshift, measure_shift_sample_eq hX hind hlaw k m hB]
  have hΦval : ∀ ω (p : closePairs P 𝓖 δ), Φ (fun i : Fin m => X i ω) p =
      centredPartialSum P ((p : (𝒳 → ℝ) × (𝒳 → ℝ)).1 - (p : (𝒳 → ℝ) × (𝒳 → ℝ)).2)
        (fun i => X i ω) m := by
    intro ω p
    simp only [hΦdef, Finset.sum_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i => closePairDev P 𝓖 δ (X i ω) p)]
    rfl
  by_cases hm0 : n0 ≤ m
  · -- long tails: asymptotic equicontinuity
    refine (measure_mono fun ω hω => ?_).trans (hn0 m hm0)
    have hω' : ENNReal.ofReal (c / 2) < supNorm (Φ fun i : Fin m => X i ω) := hω
    simp only [supNorm, lt_iSup_iff, Real.enorm_eq_ofReal_abs] at hω'
    obtain ⟨p, hp⟩ := hω'
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc2.le, hΦval] at hp
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hp
        simp [centredPartialSum] at hp
        linarith
      · exact h
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
    have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 hmr
    have hmn : √(m : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n k)
    refine ⟨_, h𝓖 p.2.1, _, h𝓖 p.2.2.1,
      p.2.2.2.trans_le (ENNReal.ofReal_le_ofReal hδ), ?_⟩
    rw [empProc_eq_centredPartialSum P _ (fun i => X i ω) m, abs_mul, abs_inv, abs_of_pos hsm,
      inv_mul_eq_div, lt_div_iff₀ hsm]
    calc ε / 2 * √(m : ℝ) ≤ ε / 2 * √(n : ℝ) := by gcongr
      _ ≤ c / 2 := hcn
      _ < _ := hp
  · -- short tails: the envelope and Markov's inequality
    push Not at hm0
    refine (measure_mono fun ω hω => ?_).trans hW
    have hω' : ENNReal.ofReal (c / 2) < supNorm (Φ fun i : Fin m => X i ω) := hω
    obtain ⟨p, hp⟩ := (ofReal_lt_supNorm_sum_iff
      (fun i : ℕ => if h : i < m then closePairDev P 𝓖 δ (X i ω) else 0) (range m) hc2.le).1
        (by
          convert hω' using 2
          simp only [hΦdef]
          rw [Fin.sum_univ_eq_sum_range (fun i => closePairDev P 𝓖 δ (X i ω))]
          exact Finset.sum_congr rfl fun i hi => by rw [dif_pos (mem_range.1 hi)])
    have hp' : c / 2 < |centredPartialSum P ((p : (𝒳 → ℝ) × (𝒳 → ℝ)).1 -
        (p : (𝒳 → ℝ) × (𝒳 → ℝ)).2) (fun i => X i ω) m| := by
      rw [← sum_range_closePairDev]
      convert hp using 2
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [dif_pos (mem_range.1 hi)]
    have hh : ∀ z, |((p : (𝒳 → ℝ) × (𝒳 → ℝ)).1 - (p : (𝒳 → ℝ) × (𝒳 → ℝ)).2) z| ≤
        2 * |G z| := fun z => by
      have h1 := hG _ (h𝓖 p.2.1) z
      have h2 := hG _ (h𝓖 p.2.2.1) z
      have h3 := abs_sub ((p : (𝒳 → ℝ) × (𝒳 → ℝ)).1 z) ((p : (𝒳 → ℝ) × (𝒳 → ℝ)).2 z)
      have h4 := le_abs_self (G z)
      simp only [Pi.sub_apply]
      linarith
    have hint : |∫ z, ((p : (𝒳 → ℝ) × (𝒳 → ℝ)).1 - (p : (𝒳 → ℝ) × (𝒳 → ℝ)).2) z ∂P| ≤
        2 * ∫ z, |G z| ∂P := by
      rw [← integral_const_mul]
      exact (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
        (Eventually.of_forall fun z => abs_nonneg _) (hGi.abs.const_mul 2)
        (Eventually.of_forall hh))
    show c / 2 ≤ _
    refine hp'.le.trans ?_
    calc _ ≤ ∑ i ∈ range m, |((p : (𝒳 → ℝ) × (𝒳 → ℝ)).1 - (p : (𝒳 → ℝ) × (𝒳 → ℝ)).2) (X i ω) -
          ∫ z, ((p : (𝒳 → ℝ) × (𝒳 → ℝ)).1 - (p : (𝒳 → ℝ) × (𝒳 → ℝ)).2) z ∂P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range m, (2 * |G (X i ω)| + 2 * ∫ z, |G z| ∂P) :=
          Finset.sum_le_sum fun i _ => (abs_sub _ _).trans (add_le_add (hh _) hint)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 hm0.le) fun i _ _ =>
            add_nonneg (by positivity)
              (mul_nonneg zero_le_two (integral_nonneg fun z => abs_nonneg _))

/-- **Maximal inequality for the partial sums over a Donsker class** (the second term of
(2.12.2) in the proof of Theorem 2.12.1, p. 318): under asymptotic `L₂(P)`-equicontinuity of
`𝔾ₙ`, for every `ε, η > 0` there is `δ > 0` with, eventually,
`P*(max_{k ≤ n} sup_{‖f − g‖_{P,2} < δ} |∑_{i<k} ((f − g)(Xᵢ) − P(f − g))| > ε√n) ≤ η`.

As in the book, the proof applies Ottaviani's inequality (Proposition A.1.1) to the partial sums;
the denominator is controlled by asymptotic equicontinuity for long tails and by the envelope
for short ones (`measure_tail_closePairDev_le`). Ottaviani's inequality is formalized for
measurable maximal functions, so the supremum over `𝓕` is replaced by one over a countable
subclass through pointwise separability (`IsPointwiseSeparable`, p. 180); this hypothesis is the
library's own (the book works with outer probabilities instead). The tails are compared with
initial segments through stationarity (`measure_shift_sample_eq`). -/
theorem eventually_measure_centredPartialSum_le (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P 𝓕 𝓖)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, μ {ω | ∃ k ≤ n, ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
      eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        ε * √(n : ℝ) < |centredPartialSum P (f - g) (fun i => X i ω) k|} ≤
      ENNReal.ofReal η := by
  obtain ⟨δ1, hδ1, hev1⟩ := haec (ε / 2) (half_pos hε) (ENNReal.ofReal (η / 4))
    (ENNReal.ofReal_pos.2 (by linarith))
  obtain ⟨δ2, hδ2, hev2⟩ := haec (ε / 2) (half_pos hε) 2⁻¹
    (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top)
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hev2
  set δ := min δ1 δ2 with hδdef
  refine ⟨δ, lt_min hδ1 hδ2, ?_⟩
  have h𝓖 : 𝓖 ⊆ 𝓕 := hsep.1
  have hGm : ∀ f ∈ 𝓖, Measurable f := fun f hf => hFm f (h𝓖 hf)
  -- the envelope variable for short tails
  set W : Ω → ℝ := fun ω => ∑ i ∈ range n0, (2 * |G (X i ω)| + 2 * ∫ z, |G z| ∂P) with hWdef
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => Finset.sum_nonneg fun i _ =>
    add_nonneg (by positivity) (mul_nonneg zero_le_two (integral_nonneg fun z => abs_nonneg _))
  have hGX : ∀ i, Integrable (fun ω => G (X i ω)) μ := fun i =>
    (show Integrable G (μ.map (X i)) by rw [hlaw i]; exact hGi).comp_measurable (hX i)
  have hWi : Integrable W μ := integrable_finsetSum _ fun i _ =>
    ((hGX i).abs.const_mul 2).add (integrable_const _)
  have hMarkov : ∀ᶠ n : ℕ in atTop, (∫ ω, W ω ∂μ) / (ε * √(n : ℝ) / 2) ≤ 1 / 2 := by
    have hlim : Tendsto (fun n : ℕ => ε * √(n : ℝ) / 2) atTop atTop :=
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hε).atTop_div_const two_pos
    exact (tendsto_const_nhds.div_atTop hlim).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hev1, hMarkov, eventually_ge_atTop 1] with n hn1 hnM hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  set c : ℝ := ε * √(n : ℝ) with hcdef
  have hc : 0 < c := mul_pos hε hsn
  have hc2 : 0 < c / 2 := half_pos hc
  have : Countable (closePairs P 𝓖 δ) :=
    (Set.Countable.mono (s₁ := closePairs P 𝓖 δ) (s₂ := 𝓖 ×ˢ 𝓖)
      (fun p hp => Set.mem_prod.2 ⟨hp.1, hp.2.1⟩)
      (hsep.2.1.prod hsep.2.1)).to_subtype
  set Y' : ℕ → Ω → (closePairs P 𝓖 δ → ℝ) := fun i ω => closePairDev P 𝓖 δ (X i ω)
    with hY'def
  have hY'm : ∀ i, Measurable (Y' i) := fun i => (measurable_closePairDev hGm δ).comp (hX i)
  have hY'ind : iIndepFun Y' μ :=
    hind.comp (fun _ => closePairDev P 𝓖 δ) fun _ => measurable_closePairDev hGm δ
  -- (i) the main inclusion
  obtain ⟨Nn, hNn0, hNn⟩ := hsep.2.2 n
  have hincl : {ω | ∃ k ≤ n, ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
      ε * √(n : ℝ) < |centredPartialSum P (f - g) (fun i => X i ω) k|} ⊆
      {ω | ENNReal.ofReal (c / 2) + ENNReal.ofReal (c / 2) <
        (Icc 1 n).sup fun k => supNorm (∑ i ∈ Ico 0 (0 + k), Y' i ω)} ∪
      {ω | (fun i : Fin n => X i ω) ∈ Nn} := by
    rintro ω ⟨k, hkn, f, hf, g, hg, hfg, hgt⟩
    by_cases hy : (fun i : Fin n => X i ω) ∈ Nn
    · exact Or.inr hy
    refine Or.inl ?_
    obtain ⟨hk1, p, hp⟩ := exists_closePair_of_approx (x := fun i => X i ω) h𝓖 hf2
      (fun f hf => hNn _ hy f hf) hc.le hkn hf hg hfg hgt
    rw [Set.mem_ofPred_eq]
    rw [← ENNReal.ofReal_add hc2.le hc2.le, add_halves]
    refine lt_of_lt_of_le ?_ (Finset.le_sup
      (f := fun k => supNorm (∑ i ∈ Ico 0 (0 + k), Y' i ω)) (mem_Icc.2 ⟨hk1, hkn⟩))
    refine (ofReal_lt_supNorm_sum_iff (fun i => Y' i ω) _ hc.le).2 ⟨p, ?_⟩
    rw [zero_add, ← Finset.range_eq_Ico]
    exact hp
  -- (ii) the null set
  have hnull : μ {ω | (fun i : Fin n => X i ω) ∈ Nn} = 0 := by
    have hm : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX _
    refine le_antisymm ?_ zero_le
    calc μ {ω | (fun i : Fin n => X i ω) ∈ Nn} ≤ μ.map (fun ω (i : Fin n) => X i ω) Nn :=
          Measure.le_map_apply hm.aemeasurable Nn
      _ = 0 := by rw [map_sample_eq_pi hX hind hlaw n]; exact hNn0
  -- (iii) the numerator
  have hnum : μ {ω | ENNReal.ofReal (c / 2) < supNorm (∑ i ∈ Ico 0 (0 + n), Y' i ω)} ≤
      ENNReal.ofReal (η / 4) := by
    refine (measure_mono fun ω hω => ?_).trans hn1
    obtain ⟨p, hp⟩ := (ofReal_lt_supNorm_sum_iff (fun i => Y' i ω) _ hc2.le).1 hω
    rw [zero_add, ← Finset.range_eq_Ico, sum_range_closePairDev] at hp
    refine ⟨_, h𝓖 p.2.1, _, h𝓖 p.2.2.1,
      p.2.2.2.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)), ?_⟩
    rw [empProc_eq_centredPartialSum P _ (fun i => X i ω) n, abs_mul, abs_inv, abs_of_pos hsn,
      inv_mul_eq_div, lt_div_iff₀ hsn]
    calc ε / 2 * √(n : ℝ) = c / 2 := by rw [hcdef]; ring
      _ < _ := hp
  -- (iv) the denominator
  have hden : ∀ k ∈ Icc 1 n,
      μ {ω | ENNReal.ofReal (c / 2) < supNorm (∑ i ∈ Ico (0 + k) (0 + n), Y' i ω)} ≤ 2⁻¹ :=
    fun k _ => measure_tail_closePairDev_le hX hind hlaw h𝓖 hsep.2.1 hFm hGi hG
      (min_le_right δ1 δ2) hε
      hc hn0 (le_of_eq (by rw [hcdef]; ring))
      ((measure_le_le_ofReal_integral_div hW0 hWi hc2).trans
        ((ENNReal.ofReal_le_ofReal hnM).trans_eq ofReal_one_half)) k
  -- conclusion
  calc μ {ω | ∃ k ≤ n, ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        ε * √(n : ℝ) < |centredPartialSum P (f - g) (fun i => X i ω) k|}
      ≤ μ {ω | ENNReal.ofReal (c / 2) + ENNReal.ofReal (c / 2) <
          (Icc 1 n).sup fun k => supNorm (∑ i ∈ Ico 0 (0 + k), Y' i ω)} +
        μ {ω | (fun i : Fin n => X i ω) ∈ Nn} :=
        (measure_mono hincl).trans (measure_union_le _ _)
    _ ≤ 2 * ENNReal.ofReal (η / 4) + 0 := by
        rw [hnull]
        gcongr
        exact (measure_lt_sup_le_two_mul isSupNormLike_supNorm hY'm hY'ind 0 n _ _
          hden).trans (by gcongr)
    _ ≤ ENNReal.ofReal η := by
        rw [add_zero, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end FunctionDirection

/-! ### Marginals: the Kiefer–Müller covariance -/

section Marginals

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **The covariance function of the Kiefer–Müller process** (p. 317):
`cov(ℤ(s, f), ℤ(t, g)) = (s ∧ t)(Pfg − PfPg)`, written `(s ∧ t) P((f − Pf)(g − Pg))`. -/
noncomputable def kieferMullerCov (P : Measure 𝒳) (s t : ℝ) (f g : 𝒳 → ℝ) : ℝ :=
  min s t * ∫ x, (f x - ∫ z, f z ∂P) * (g x - ∫ z, g z ∂P) ∂P

omit [MeasurableSpace 𝒳] in
theorem sum_fin_indicator_mul (g : ℕ → ℝ) {a n : ℕ} (ha : a ≤ n) :
    ∑ i : Fin n, (if (i : ℕ) < a then (1 : ℝ) else 0) * g i = ∑ i ∈ range a, g i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (if i < a then (1 : ℝ) else 0) * g i)]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

omit [MeasurableSpace 𝒳] in
theorem sum_fin_indicator_mul_indicator {a b n : ℕ} (ha : a ≤ n) :
    ∑ i : Fin n, (if (i : ℕ) < a then (1 : ℝ) else 0) * (if (i : ℕ) < b then (1 : ℝ) else 0) =
      ((min a b : ℕ) : ℝ) := by
  rw [sum_fin_indicator_mul (fun i => if i < b then (1 : ℝ) else 0) ha, Finset.sum_boole]
  have : (Finset.range a).filter (fun i => i < b) = Finset.range (min a b) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

/-- **Marginal convergence of partial-sum vectors** (the multivariate central limit theorem
step of §2.12.1, p. 317), on the product space `𝒳ⁿ`: for centred square-integrable `g_j` and
times `s_j ∈ [0, 1]`, the vector `(n^{-1/2} ∑_{i < ⌊n s_j⌋} g_j(yᵢ))_j` converges weakly to
`N(0, ((s_j ∧ s_l) P g_j g_l)_{jl})`. The proof is the Lindeberg–Feller theorem in the form
`weakConv_coordVec_multivariateGaussian_of_lindeberg` (with index set `Fin k` and the envelope
`n^{-1/2} ∑_j |g_j|`). -/
theorem weakConv_pi_partialSumVec {k : ℕ} (s : Fin k → ℝ) (hs0 : ∀ j, 0 ≤ s j)
    (hs1 : ∀ j, s j ≤ 1) (g : Fin k → 𝒳 → ℝ) (hgm : ∀ j, Measurable (g j))
    (hg2 : ∀ j, MemLp (g j) 2 P) (hg0 : ∀ j, ∫ x, g j x ∂P = 0) :
    WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (WithLp.toLp 2 fun j => (√(n : ℝ))⁻¹ * ∑ i : Fin n,
        (if (i : ℕ) < ⌊(n : ℝ) * s j⌋₊ then (1 : ℝ) else 0) * g j (y i) :
          EuclideanSpace ℝ (Fin k)))
      atTop (multivariateGaussian 0
        (Matrix.of fun j l => min (s j) (s l) * ∫ x, g j x * g l x ∂P)) := by
  set ind : ℕ → Fin k → ℕ → ℝ := fun n j i => if i < ⌊(n : ℝ) * s j⌋₊ then 1 else 0
    with hinddef
  set Z : ∀ n : ℕ, Fin n → 𝒳 → Fin k → ℝ := fun n i y j => (√(n : ℝ))⁻¹ * (ind n j i * g j y)
    with hZdef
  have hZm : ∀ (n : ℕ) (i : Fin n) j, Measurable fun y => Z n i y j := fun n i j =>
    ((hgm j).const_mul _).const_mul _
  have hZ0 : ∀ (n : ℕ) (i : Fin n) j, ∫ y, Z n i y j ∂P = 0 := fun n i j => by
    simp only [hZdef]
    rw [integral_const_mul, integral_const_mul, hg0, mul_zero, mul_zero]
  have hmem : ∀ (n : ℕ) (x : Fin n → 𝒳),
      Memℓp (fun j : Fin k => ∑ i, (Z n i (x i) j - ∫ y, Z n i y j ∂P)) ∞ := fun n x =>
    memℓp_infty_iff.2 (Set.finite_range _).bddAbove
  set Xk : ∀ n : ℕ, (Fin n → 𝒳) → LInf (Fin k) := fun n x => ⟨_, hmem n x⟩ with hXkdef
  set H : 𝒳 → ℝ := fun y => ∑ j, |g j y| with hHdef
  have hH2 : MemLp H 2 P := by
    convert memLp_finsetSum' Finset.univ fun j (_ : j ∈ Finset.univ) => (hg2 j).abs using 1
    funext y
    simp [hHdef, Finset.sum_apply]
  have hH0 : ∀ y, 0 ≤ H y := fun y => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hsq : ∀ n : ℕ, (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := fun n => by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have h := weakConv_coordVec_multivariateGaussian_of_lindeberg (T := Fin k)
    (𝒳 := fun _ => 𝒳) (m := fun n => n) (P := fun _ _ => P) (Z := Z) (X := Xk)
    (fun n i t => hZm n i t) (fun n x t => rfl)
    (fun n _ y => (√(n : ℝ))⁻¹ * H y) (fun n _ => hH2.const_mul _)
    (fun n i y t => ?_) (fun ε hε => ?_)
    (K := fun j l => min (s j) (s l) * ∫ x, g j x * g l x ∂P) (fun j l => ?_) k (fun j => j)
  · have heq : (fun (n : ℕ) (x : Fin n → 𝒳) => coordVec (fun j : Fin k => j) (Xk n x)) =
        (fun (n : ℕ) (y : Fin n → 𝒳) => (WithLp.toLp 2 fun j => (√(n : ℝ))⁻¹ * ∑ i : Fin n,
          (if (i : ℕ) < ⌊(n : ℝ) * s j⌋₊ then (1 : ℝ) else 0) * g j (y i) :
            EuclideanSpace ℝ (Fin k))) := by
      funext n y
      simp only [coordVec, hXkdef]
      congr 1
      funext j
      show ∑ i, (Z n i (y i) j - ∫ y, Z n i y j ∂P) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hZ0 n i j, sub_zero]
    rw [heq] at h
    exact h
  · -- the envelope
    rw [hZ0, sub_zero]
    simp only [hZdef]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
    calc |ind n t i * g t y| ≤ |g t y| := by
          simp only [hinddef]
          split_ifs <;> simp
      _ ≤ H y := Finset.single_le_sum (f := fun j => |g j y|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ t)
  · -- the Lindeberg condition
    refine (tendsto_natCast_mul_integral_indicator_inv_sqrt_mul hH2 hε).congr fun n => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hv : 0 ≤ (√(n : ℝ))⁻¹ * H y := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hH0 y)
    simp only [Set.indicator, Set.mem_ofPred_eq, abs_of_nonneg hv]
  · -- the covariances
    have hC : ∀ n : ℕ, ∑ i : Fin n, ∫ y, (Z n i y j - ∫ y', Z n i y' j ∂P) *
        (Z n i y l - ∫ y', Z n i y' l ∂P) ∂P =
        ((⌊min (s j) (s l) * (n : ℝ)⌋₊ : ℝ) / n) * ∫ x, g j x * g l x ∂P := by
      intro n
      have hterm : ∀ i : Fin n, ∫ y, (Z n i y j - ∫ y', Z n i y' j ∂P) *
          (Z n i y l - ∫ y', Z n i y' l ∂P) ∂P =
          (n : ℝ)⁻¹ * (ind n j i * ind n l i) * ∫ x, g j x * g l x ∂P := by
        intro i
        rw [hZ0 n i j, hZ0 n i l, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [sub_zero, hZdef]
        rw [← hsq n]
        ring
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, ← Finset.mul_sum]
      simp only [hinddef]
      rw [sum_fin_indicator_mul_indicator (natFloor_mul_le (hs1 j))]
      have hmono : Monotone fun t : ℝ => ⌊(n : ℝ) * t⌋₊ := fun a b hab =>
        Nat.floor_le_floor (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n))
      rw [← hmono.map_min, mul_comm (min (s j) (s l)), div_eq_inv_mul]
    refine Tendsto.congr (fun n => (hC n).symm) ?_
    exact ((tendsto_nat_floor_mul_div_atTop (le_min (hs0 j) (hs0 l))).comp
      tendsto_natCast_atTop_atTop).mul_const _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳}

/-- Weak convergence on the product spaces `𝒳ⁿ` transfers to the first `n` observations of an
i.i.d. sequence, for measurable maps (outer expectations are then integrals). -/
theorem weakConv_sample_of_weakConv_pi {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {F : ∀ n : ℕ, (Fin n → 𝒳) → D}
    (hF : ∀ n, Measurable (F n)) {L : Measure D}
    (h : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P) F atTop L) :
    WeakConv (fun _ : ℕ => μ) (fun n ω => F n (fun i : Fin n => X i ω)) atTop L := by
  intro b
  refine (h b).congr fun n => ?_
  have hm : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX _
  have hbF : Measurable fun y => b (F n y) := b.continuous.measurable.comp (hF n)
  show outerExp (Measure.pi fun _ : Fin n => P) (fun y => b (F n y)) =
    outerExp μ (fun ω => b (F n fun i : Fin n => X i ω))
  rw [outerExp_eq_integral (isBoundedMap_comp b _) hbF,
    outerExp_eq_integral (isBoundedMap_comp b _) (hbF.comp hm),
    ← map_sample_eq_pi hX hind hlaw n, integral_map hm.aemeasurable hbF.aestronglyMeasurable]

/-- **Marginal convergence of the sequential empirical process** (p. 317): the marginals of
`ℤₙ` converge to the centred Gaussian laws with the Kiefer–Müller covariance
`(s ∧ t)(Pfg − PfPg)`. -/
theorem weakConv_coordVec_seqEmpProcLInf (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (k : ℕ) (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => coordVec c (seqEmpProcLInf P hGi hG n (fun i => X i ω))) atTop
      (multivariateGaussian 0
        (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) := by
  set g : Fin k → 𝒳 → ℝ := fun j x => ((c j).2 : 𝒳 → ℝ) x - ∫ z, ((c j).2 : 𝒳 → ℝ) z ∂P
    with hgdef
  have hgm : ∀ j, Measurable (g j) := fun j => (hFm _ (c j).2.2).sub_const _
  have hg2 : ∀ j, MemLp (g j) 2 P := fun j => (hf2 _ (c j).2.2).sub (memLp_const _)
  have hg0 : ∀ j, ∫ x, g j x ∂P = 0 := fun j => by
    simp only [hgdef]
    rw [integral_sub ((hf2 _ (c j).2.2).integrable one_le_two) (integrable_const _),
      integral_const]
    simp
  have hp := weakConv_pi_partialSumVec (P := P) (fun j => ((c j).1 : ℝ)) (fun j => (c j).1.2.1)
    (fun j => (c j).1.2.2) g hgm hg2 hg0
  have hF : ∀ n : ℕ, Measurable fun (y : Fin n → 𝒳) => (WithLp.toLp 2 fun j =>
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * ((c j).1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        g j (y i) : EuclideanSpace ℝ (Fin k)) := fun n =>
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
      (Finset.measurable_sum _ fun i _ => ((hgm j).comp (measurable_pi_apply i)).const_mul _
        ).const_mul _)
  have ht := weakConv_sample_of_weakConv_pi hX hind hlaw hF hp
  have heq : (fun (n : ℕ) (ω : Ω) => coordVec c (seqEmpProcLInf P hGi hG n (fun i => X i ω))) =
      fun (n : ℕ) (ω : Ω) => (WithLp.toLp 2 fun j => (√(n : ℝ))⁻¹ * ∑ i : Fin n,
        (if (i : ℕ) < ⌊(n : ℝ) * ((c j).1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
          g j (X i ω) : EuclideanSpace ℝ (Fin k)) := by
    funext n ω
    simp only [coordVec, seqEmpProcLInf_apply, seqEmpProc]
    congr 1
    funext j
    rw [sum_fin_indicator_mul (fun i => g j (X i ω)) (natFloor_mul_le (c j).1.2.2)]
    rfl
  rw [heq]
  exact ht

end Marginals

/-! ### Tightness: the partition condition -/

section Tightness

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- The time cells: if `min(⌊Ks⌋, K - 1) = j` and `s ∈ [0, 1]`, then
`⌊ns⌋ ∈ [⌊nj/K⌋, min(n, ⌊n(j+1)/K⌋)]`. -/
theorem natFloor_mem_block {K n j : ℕ} (hK : 0 < K) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hj : min ⌊(K : ℝ) * s⌋₊ (K - 1) = j) :
    ⌊(n : ℝ) * s⌋₊ ∈ Icc (n * j / K) (min n (n * (j + 1) / K)) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hKs : 0 ≤ (K : ℝ) * s := by positivity
  have hjle : j ≤ ⌊(K : ℝ) * s⌋₊ := hj ▸ min_le_left _ _
  have hjK : (j : ℝ) ≤ K * s := (Nat.cast_le.2 hjle).trans (Nat.floor_le hKs)
  have hup : (K : ℝ) * s ≤ j + 1 := by
    rcases le_total ⌊(K : ℝ) * s⌋₊ (K - 1) with h | h
    · rw [min_eq_left h] at hj
      rw [← hj]
      exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right h] at hj
      have : ((K - 1 : ℕ) : ℝ) + 1 = K := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hK.ne'), Nat.cast_one]; ring
      rw [← hj, this]
      nlinarith
  refine mem_Icc.2 ⟨Nat.le_floor ?_, le_min (natFloor_mul_le hs1) ?_⟩
  · calc ((n * j / K : ℕ) : ℝ) ≤ ((n * j : ℕ) : ℝ) / K := Nat.cast_div_le
      _ = n * (j / K) := by push_cast; ring
      _ ≤ n * s := by
          gcongr
          rw [div_le_iff₀ hKr]
          linarith
  · rw [Nat.le_div_iff_mul_le hK]
    have h1 : ((⌊(n : ℝ) * s⌋₊ : ℕ) : ℝ) * K ≤ n * (j + 1) := by
      calc ((⌊(n : ℝ) * s⌋₊ : ℕ) : ℝ) * K ≤ (n * s) * K := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = n * (K * s) := by ring
        _ ≤ n * (j + 1) := by gcongr
    exact_mod_cast h1

/-- The time direction for one function: `exists_blocks_measure_le` for `Yᵢ = g(Xᵢ) − Pg`. -/
theorem exists_blocks_centredPartialSum (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {g : 𝒳 → ℝ} (hgm : Measurable g) (hg2 : MemLp g 2 P)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → 0 < K ∧ ∀ n, K ≤ n → μ {ω | ∃ j < K,
      ∃ p ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
      ∃ q ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
        ε * √(n : ℝ) < |centredPartialSum P g (fun i => X i ω) p -
          centredPartialSum P g (fun i => X i ω) q|} ≤ ENNReal.ofReal η := by
  have hY0 : MemLp (fun ω => g (X 0 ω)) 2 μ := by
    have : MemLp g 2 (μ.map (X 0)) := by rw [hlaw 0]; exact hg2
    exact (memLp_map_measure_iff this.aestronglyMeasurable (hX 0).aemeasurable).1 this
  have hint : ∫ ω, g (X 0 ω) ∂μ = ∫ z, g z ∂P := by
    rw [← hlaw 0, integral_map (hX 0).aemeasurable hgm.aestronglyMeasurable]
  exact exists_blocks_measure_le (Y := fun i ω => g (X i ω) - ∫ z, g z ∂P)
    (fun i => (hgm.comp (hX i)).sub_const _)
    (hind.comp (fun _ x => g x - ∫ z, g z ∂P) fun _ => hgm.sub_const _)
    (fun i => (IdentDistrib.mk (hX i).aemeasurable (hX 0).aemeasurable
      (by rw [hlaw i, hlaw 0])).comp (hgm.sub_const _))
    (hY0.sub (memLp_const _))
    (by rw [integral_sub (hY0.integrable one_le_two) (integrable_const _), hint,
      integral_const]; simp) hε hη

/-- `ε < |a + b + c|` forces one of the three terms above `ε/3`. -/
theorem lt_abs_add_add {a b c ε : ℝ} (h : ε < |a + b + c|) :
    ε / 3 < |a| ∨ ε / 3 < |b| ∨ ε / 3 < |c| := by
  by_contra hcon
  push Not at hcon
  have h1 := abs_add_le (a + b) c
  have h2 := abs_add_le a b
  linarith [hcon.1, hcon.2.1, hcon.2.2]

/-- **The finite-approximation condition (1.5.5) for the sequential empirical process** (the
proof of Theorem 2.12.1, pp. 317–318): `[0, 1] × 𝓕` is covered by finitely many cells
`{s : min(⌊Ks⌋, K − 1) = j} × {f : ‖f − g_l‖_{P,2} < δ}`; on each cell the oscillation of `ℤₙ`
is at most
twice the partial-sum modulus over `𝓕_δ` (`eventually_measure_centredPartialSum_le`) plus the
time increments of `ℤₙ(·, g_l)` within a block (`exists_blocks_centredPartialSum`), as in
(2.12.2). -/
theorem partitionCondition_seqEmpProcLInf (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    PartitionCondition (fun _ : ℕ => μ)
      (fun n ω => seqEmpProcLInf P hGi hG n (fun i => X i ω)) atTop := by
  classical
  intro ε η hε hη
  obtain ⟨δ, hδ, hevA⟩ := eventually_measure_centredPartialSum_le hX hind hlaw hFm hf2 hGi hG
    hsep haec (by positivity : 0 < ε / 3) (by positivity : 0 < η / 4)
  obtain ⟨S, hS𝓕, hSnet⟩ := hnet δ hδ
  set η' : ℝ := η / (4 * (S.card + 1)) with hη'def
  have hη' : 0 < η' := by positivity
  have hB : ∀ g ∈ S, ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → 0 < K ∧ ∀ n, K ≤ n → μ {ω | ∃ j < K,
      ∃ p ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
      ∃ q ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
        ε / 3 * √(n : ℝ) < |centredPartialSum P g (fun i => X i ω) p -
          centredPartialSum P g (fun i => X i ω) q|} ≤ ENNReal.ofReal η' := fun g hg =>
    exists_blocks_centredPartialSum hX hind hlaw (hFm g (hS𝓕 hg)) (hf2 g (hS𝓕 hg))
      (by positivity) hη'
  choose! K₀ hK₀ using hB
  set K : ℕ := S.sup K₀ + 1 with hKdef
  have hK : 0 < K := Nat.succ_pos _
  have hKg : ∀ g ∈ S, K₀ g ≤ K := fun g hg => (Finset.le_sup hg).trans (Nat.le_succ _)
  set e := S.equivFin
  -- the cells
  let cell : Fin K × Fin S.card → Set (Set.Icc (0 : ℝ) 1 × 𝓕) := fun r =>
    {t | min ⌊(K : ℝ) * (t.1 : ℝ)⌋₊ (K - 1) = (r.1 : ℕ) ∧
      eLpNorm ((t.2 : 𝒳 → ℝ) - ((e.symm r.2 : S) : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ}
  refine ⟨K * S.card, fun r => cell (finProdFinEquiv.symm r), fun t => ?_, ?_⟩
  · obtain ⟨g, hgS, hg⟩ := hSnet t.2 t.2.2
    have hjK : min ⌊(K : ℝ) * (t.1 : ℝ)⌋₊ (K - 1) < K := (min_le_right _ _).trans_lt (by omega)
    refine ⟨finProdFinEquiv (⟨_, hjK⟩, e ⟨g, hgS⟩), ?_⟩
    show t ∈ cell (finProdFinEquiv.symm (finProdFinEquiv (⟨_, hjK⟩, e ⟨g, hgS⟩)))
    rw [Equiv.symm_apply_apply]
    refine ⟨rfl, ?_⟩
    simpa using hg
  · -- the probability of a large oscillation
    have hbound : ∀ᶠ n in atTop, μ {ω | OscEvent (fun r => cell (finProdFinEquiv.symm r)) ε
        (seqEmpProcLInf P hGi hG n (fun i => X i ω))} ≤ ENNReal.ofReal (η / 2) := by
      filter_upwards [hevA, eventually_ge_atTop K] with n hnA hnK
      have hnr : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hK hnK
      have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
      have hincl : {ω | OscEvent (fun r => cell (finProdFinEquiv.symm r)) ε
          (seqEmpProcLInf P hGi hG n (fun i => X i ω))} ⊆
          {ω | ∃ k ≤ n, ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
            ε / 3 * √(n : ℝ) < |centredPartialSum P (f - g) (fun i => X i ω) k|} ∪
          ⋃ g ∈ S, {ω | ∃ j < K, ∃ p ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
            ∃ q ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
              ε / 3 * √(n : ℝ) < |centredPartialSum P g (fun i => X i ω) p -
                centredPartialSum P g (fun i => X i ω) q|} := by
        rintro ω ⟨r, t1, ht1, t2, ht2, hgt⟩
        set x : ℕ → 𝒳 := fun i => X i ω with hxdef
        set g : 𝒳 → ℝ := ((e.symm (finProdFinEquiv.symm r).2 : S) : 𝒳 → ℝ) with hgdef
        have hgS : g ∈ S := (e.symm (finProdFinEquiv.symm r).2).2
        have hg𝓕 : g ∈ 𝓕 := hS𝓕 hgS
        set j : ℕ := ((finProdFinEquiv.symm r).1 : ℕ) with hjdef
        have hjK : j < K := (finProdFinEquiv.symm r).1.2
        obtain ⟨hj1, hd1⟩ := ht1
        obtain ⟨hj2, hd2⟩ := ht2
        have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf => (hf2 f hf).integrable one_le_two
        set p := ⌊(n : ℝ) * (t1.1 : ℝ)⌋₊ with hpdef
        set q := ⌊(n : ℝ) * (t2.1 : ℝ)⌋₊ with hqdef
        have hpn : p ≤ n := natFloor_mul_le t1.1.2.2
        have hqn : q ≤ n := natFloor_mul_le t2.1.2.2
        -- the decomposition (2.12.2)
        have hdec : seqEmpProcLInf P hGi hG n x t1 - seqEmpProcLInf P hGi hG n x t2 =
            (√(n : ℝ))⁻¹ * centredPartialSum P ((t1.2 : 𝒳 → ℝ) - g) x p +
            (√(n : ℝ))⁻¹ * (centredPartialSum P g x p - centredPartialSum P g x q) +
            -((√(n : ℝ))⁻¹ * centredPartialSum P ((t2.2 : 𝒳 → ℝ) - g) x q) := by
          simp only [seqEmpProcLInf_apply, seqEmpProc]
          rw [centredPartialSum_sub (hint _ t1.2.2) (hint g hg𝓕),
            centredPartialSum_sub (hint _ t2.2.2) (hint g hg𝓕)]
          ring
        change ε < |seqEmpProcLInf P hGi hG n x t1 - seqEmpProcLInf P hGi hG n x t2| at hgt
        rw [hdec] at hgt
        have habs : ∀ a : ℝ, |(√(n : ℝ))⁻¹ * a| = |a| / √(n : ℝ) := fun a => by
          rw [abs_mul, abs_inv, abs_of_pos hsn, inv_mul_eq_div]
        rcases lt_abs_add_add hgt with h | h | h
        · rw [habs, lt_div_iff₀ hsn] at h
          exact Or.inl ⟨p, hpn, _, t1.2.2, g, hg𝓕, hd1, h⟩
        · rw [habs, lt_div_iff₀ hsn] at h
          refine Or.inr (Set.mem_iUnion₂.2 ⟨g, hgS, j, hjK, p, ?_, q, ?_, h⟩)
          · exact natFloor_mem_block hK t1.1.2.1 t1.1.2.2 hj1
          · exact natFloor_mem_block hK t2.1.2.1 t2.1.2.2 hj2
        · rw [abs_neg, habs, lt_div_iff₀ hsn] at h
          exact Or.inl ⟨q, hqn, _, t2.2.2, g, hg𝓕, hd2, h⟩
      calc μ _ ≤ μ ({ω | ∃ k ≤ n, ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
            ε / 3 * √(n : ℝ) < |centredPartialSum P (f - g) (fun i => X i ω) k|} ∪
          ⋃ g ∈ S, {ω | ∃ j < K, ∃ p ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
            ∃ q ∈ Icc (n * j / K) (min n (n * (j + 1) / K)),
              ε / 3 * √(n : ℝ) < |centredPartialSum P g (fun i => X i ω) p -
                centredPartialSum P g (fun i => X i ω) q|}) := measure_mono hincl
        _ ≤ ENNReal.ofReal (η / 4) + ∑ _g ∈ S, ENNReal.ofReal η' := by
            refine (measure_union_le _ _).trans (add_le_add hnA ?_)
            refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)
            exact ((hK₀ g hg) K (hKg g hg)).2 n hnK
        _ = ENNReal.ofReal (η / 4) + ENNReal.ofReal (S.card * η') := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) := by
            gcongr
            rw [hη'def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
        _ = ENNReal.ofReal (η / 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf
    exact lt_of_le_of_lt (limsup_le_of_le (h := hbound))
      ((ENNReal.ofReal_lt_ofReal_iff hη).2 (half_lt_self hη))

end Tightness

/-! ### Theorem 2.12.1 -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Theorem 2.12.1, "Donsker ⇒ functionally Donsker"** (van der Vaart and Wellner (2023),
pp. 317–318), for an i.i.d. sequence `X₀, X₁, …` with law `P` on an arbitrary probability space.
Let `𝓕` be a nonempty class of measurable functions with an integrable envelope `G`, members in
`L₂(P)`, totally bounded in `L₂(P)` (`hnet`), with `𝔾ₙ` asymptotically `L₂(P)`-equicontinuous
in outer probability (`haec`): these are the hypotheses of `exists_weakConv_empProcLInf`
(Theorem 1.5.4 with Theorem 1.5.7), i.e. `𝓕` is Donsker in the library's `L₂` form. That form
is stronger than the book's "Donsker": it asks for measurable members, an integrable envelope
of the uncentred class, and total boundedness in `L₂(P)` rather than for `ρ_P`. Bracketing
Donsker classes (`isDonskerL2_of_l2Bracketing`) are covered only when they are also pointwise
separable. Suppose in
addition that `𝓕` is pointwise separable (`IsPointwiseSeparable`, p. 180; the library's own
hypothesis, used to apply Ottaviani's inequality to measurable suprema). Then the sequential
empirical process `ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(Xᵢ) − Pf)` converges weakly in
`ℓ^∞([0, 1] × 𝓕)` to a tight Borel probability measure, the law of the Kiefer–Müller process:
its marginals are centred Gaussian with covariance `(s ∧ t)(Pfg − PfPg)`
(`kieferMullerCov`). The proof is that of the book: (2.12.2), Ottaviani's inequality for the
`𝓕`-modulus (`eventually_measure_centredPartialSum_le`), and the time increments
(`exists_blocks_measure_le`, which replaces the book's appeal to the moments of the Brownian
bridge by truncation and Hoeffding's inequality), assembled through Theorem 1.5.6 and
Theorem 1.5.4. The converse direction ("functionally Donsker ⇒ Donsker", the restriction to
`s = 1`, `seqEmpProc_one`) is `exists_weakConv_empProcLInfOf_of_seqEmpProcLInf`; the form for
arbitrary Donsker classes, without pointwise separability, is
`IsDonsker.exists_weakConv_seqEmpProcLInfOf` (canonical space). -/
theorem exists_weakConv_seqEmpProcLInf (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖) :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => seqEmpProcLInf P hGi hG n (fun i => X i ω))
        atTop ν ∧
      ∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hmarg : ∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕), WeakConv (fun _ : ℕ => μ)
      (fun n ω => coordVec c (seqEmpProcLInf P hGi hG n (fun i => X i ω))) atTop
      (multivariateGaussian 0
        (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) :=
    weakConv_coordVec_seqEmpProcLInf hX hind hlaw hFm hf2 hGi hG
  have hcoord : ∀ t, AsymptoticallyTight (fun _ : ℕ => μ)
      (fun n ω => seqEmpProcLInf P hGi hG n (fun i => X i ω) t) atTop := fun t =>
    asymptoticallyTight_apply_of_weakConv t (hmarg 1 ![t])
  have htight := asymptoticallyTight_of_partition hcoord
    (partitionCondition_seqEmpProcLInf hX hind hlaw hFm hf2 hGi hG hnet hsep haec)
  exact exists_weakConv_of_asymptoticallyTight (T := Set.Icc (0 : ℝ) 1 × 𝓕)
    (X := fun n ω => seqEmpProcLInf P hGi hG n (fun i => X i ω))
    (fun k c => multivariateGaussian 0
      (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) htight hmarg

/-- **Theorem 2.12.1 for `IsDonskerL2` classes** on the canonical product space
`(𝒳^∞, P^∞)`: a nonempty pointwise separable `IsDonskerL2` class of measurable functions with
an integrable envelope is functionally Donsker, with the Kiefer–Müller process as limit. -/
theorem IsDonskerL2.exists_weakConv_seqEmpProcLInf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P 𝓕 𝓖) :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInf P hGi hG n (fun i => canonSample i ω)) atTop ν ∧
      ∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) := by
  obtain ⟨h2, hnet, haec⟩ := hD
  exact EmpiricalProcess.exists_weakConv_seqEmpProcLInf measurable_canonSample
    (iIndepFun_canonSample P)
    (map_canonSample P) hFm hGi hG h2 hnet haec hsep

end Main

/-! ### Non-vacuity -/

section Examples

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Non-vacuity: finite classes.** A nonempty finite class of measurable square-integrable
functions with an integrable envelope satisfies every hypothesis of
`IsDonskerL2.exists_weakConv_seqEmpProcLInf` (it is `IsDonskerL2` by `isDonskerL2_of_finite`
and pointwise separable through itself), so its sequential empirical process converges to the
Kiefer–Müller process. -/
theorem exists_weakConv_seqEmpProcLInf_of_finite {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hfin : 𝓕.Finite) (hFm : ∀ f ∈ 𝓕, Measurable f) (h2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInf P hGi hG n (fun i => canonSample i ω)) atTop ν ∧
      ∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) :=
  (isDonskerL2_of_finite hfin h2).exists_weakConv_seqEmpProcLInf hFm hGi hG
    (isPointwiseSeparable_of_forall subset_rfl hfin.countable fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩)

/-- **Non-vacuity: Donsker's invariance principle** (Donsker (1951), recalled on p. 316). For
real i.i.d. observations with finite variance, the class `{id}` (envelope `|x|`) is covered:
the partial-sum process `s ↦ n^{-1/2} ∑_{i < ⌊ns⌋} (Xᵢ − EX)` converges weakly in
`ℓ^∞([0, 1] × {id})` to a tight limit with covariance `(s ∧ t) Var X`, i.e. a scaled Brownian
motion. -/
theorem exists_weakConv_seqEmpProcLInf_id (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (h2 : MemLp id 2 Q) :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × ({id} : Set (ℝ → ℝ)))), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × ({id} : Set (ℝ → ℝ)))),
        IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw Q)
        (fun n ω => seqEmpProcLInf Q (h2.integrable one_le_two).abs
          (fun f hf z => by rw [Set.mem_singleton_iff.1 hf]) n
          (fun i => canonSample i ω)) atTop ν ∧
      ∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × ({id} : Set (ℝ → ℝ)))
        (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov Q (c j).1 (c l).1 (c j).2 (c l).2)) :=
  exists_weakConv_seqEmpProcLInf_of_finite (Set.finite_singleton id)
    (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact measurable_id)
    (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact h2) _ _

/-- **Pointwise measurable classes with a square-integrable envelope are pointwise separable.**
If a countable subclass `𝓖` approximates every member pointwise (`IsPointwiseMeasurable`) and
`|f| ≤ F` with `F ∈ L₂(P)`, then the approximations also converge in `L₂(P)` (dominated by
`2F`, `tendsto_eLpNorm_sub_of_dominated`), so `IsPointwiseSeparable P 𝓕 𝓖` holds with empty
null sets. -/
theorem IsPointwiseMeasurable.exists_isPointwiseSeparable {𝓕 : Set (𝒳 → ℝ)}
    (h : IsPointwiseMeasurable 𝓕) {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hF2 : MemLp F 2 P) : ∃ 𝓖 : Set (𝒳 → ℝ), IsPointwiseSeparable P 𝓕 𝓖 := by
  obtain ⟨hm, 𝓖, h𝓖, hc, ha⟩ := h
  refine ⟨𝓖, isPointwiseSeparable_of_forall h𝓖 hc fun f hf => ?_⟩
  obtain ⟨g, hg, hlim⟩ := ha f hf
  refine ⟨g, hg, tendsto_eLpNorm_sub_of_dominated (hF2.const_mul 2)
    (fun m => hm _ (h𝓖 (hg m))) (hm f hf) (fun m x => ?_) hlim, hlim⟩
  have h1 := hF _ (h𝓖 (hg m)) x
  have h2 := hF f hf x
  have h3 := abs_sub (g m x) (f x)
  linarith

/-- **Non-vacuity: VC-subgraph classes** (Theorem 2.12.1 combined with Theorems 2.5.2 and
2.6.8 through `isDonskerL2_of_vc`): a nonempty pointwise separable VC-subgraph class of
measurable functions with a measurable square-integrable envelope `F` is functionally Donsker. -/
theorem exists_weakConv_seqEmpProcLInf_of_vc {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hVC : IsVCClass (subgraph '' 𝓕)) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖) :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInf P (hF2.integrable one_le_two) hF n
          (fun i => canonSample i ω)) atTop ν ∧
      ∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) :=
  (isDonskerL2_of_vc hVC h𝓕m hFm hF hF2 hsep).exists_weakConv_seqEmpProcLInf h𝓕m
    (hF2.integrable one_le_two) hF hsep

/-- **Non-vacuity: the sequential empirical distribution function** (the sequential uniform
empirical process of Müller and of Kiefer, cf. Bickel and Wichura). For every law `Q` on `ℝ`,
the indicators `1{x ≥ q}` at rational `q` (`ratHalfLineClass`, a countable class with finite
`L₂` bracketing integral, hence `IsDonskerL2` and pointwise separable through itself) are
functionally Donsker: `n^{-1/2} ∑_{i < ⌊ns⌋} (1{Xᵢ ≥ q} − Q[q, ∞))` converges weakly in
`ℓ^∞([0, 1] × ratHalfLineClass)` to the Kiefer–Müller process. -/
theorem exists_weakConv_seqEmpProcLInf_ratHalfLine (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × ratHalfLineClass)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × ratHalfLineClass)),
        IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw Q)
        (fun n ω => seqEmpProcLInf Q ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one n (fun i => canonSample i ω)) atTop ν ∧
      ∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × ratHalfLineClass)
        (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov Q (c j).1 (c l).1 (c j).2 (c l).2)) := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hJ : l2BracketingIntegral Q 1 ratHalfLineClass ≠ ⊤ :=
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)
  have : Nonempty ratHalfLineClass := ⟨⟨_, Set.mem_range_self (0 : ℚ)⟩⟩
  exact (isDonskerL2_of_l2Bracketing hm hJ).exists_weakConv_seqEmpProcLInf hm _
    ratHalfLineClass_le_one (isPointwiseSeparable_of_forall subset_rfl (Set.countable_range _)
      fun f hf => ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩)


end Examples

end EmpiricalProcess
