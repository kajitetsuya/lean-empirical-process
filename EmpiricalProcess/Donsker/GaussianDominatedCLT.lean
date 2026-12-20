/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.MajorizingBracketCLT
import EmpiricalProcess.Donsker.MajorizingAdmissible
import EmpiricalProcess.Maximal.MajorizingMeasureEquivalence

/-!
# Theorem 2.11.11: the CLT for arrays under a majorizing measure

van der Vaart and Wellner (2023), §2.11.2, Theorem 2.11.11 (p. 303; proof pp. 307–310).

## Main declarations

* `exists_pos_le_measure_closedBall`, `exists_dist_le_of_majorizing`: under the continuity
  condition (2.11.22) every ball of a fixed radius has mass bounded below, and the space is
  bounded (the first step of the proof of Lemma 2.11.21, p. 310, which shows total
  boundedness).
* `partitionCondition_of_majorizing`: **Theorem 2.11.11, partition condition, with a majorizing
  measure**: the index set `(T, d)` carries a probability measure `μ` (for a σ-algebra
  containing the open sets) with (2.11.22), and
  the three displays of the theorem hold for `d` (with the measurable covers of the
  oscillations over open balls in the third).
* `asymptoticallyTight_of_majorizing`, `exists_weakConv_of_majorizing`: asymptotic tightness
  given tight coordinates, and weak convergence given convergent marginals.
* `IsGaussianDominated`: Gaussian-dominated semimetrics (pp. 302–303).
* `partitionCondition_of_gaussianDominated`, `exists_weakConv_of_gaussianDominated`:
  **Theorem 2.11.11 (CLT by Gaussian hypotheses)**, with Proposition 2.2.21 as the explicit
  hypothesis `GaussianContinuityMajorizingCriterion`.

## Relation to the book

The book assumes a Gaussian-dominated semimetric `ρ` and derives from Proposition 2.2.21 a
majorizing measure for the dominating Gaussian semimetric `σ ≥ ρ`. The theorem here is stated
for the semimetric `d` that carries the majorizing measure. This covers the book's statement
applied with `d = σ`: the book's second display `∑ᵢ E(Z_{ni}(f) − Z_{ni}(g))² ≤ ρ²(f, g)`
implies it with `σ`, and the third display for `ρ`-balls implies it for the smaller `σ`-balls.
The passage from a tight Gaussian process to the majorizing measure (Proposition 2.2.21, cited
from Ledoux and Talagrand (1991)) is the library's explicit hypothesis
`GaussianContinuityMajorizingCriterion`; it is applied in the Gaussian form of the theorem.

Further deviations:
* Asymptotic tightness is concluded only given tight coordinates; the book's unconditional
  claim (p. 303) is false (counterexample in `EmpiricalProcess.Donsker.MajorizingBracketCLT`).
  Weak convergence given convergent marginals is as in the book.
* The book's proof (pp. 307–310) runs the chaining along the nested partitions of
  Lemma 2.11.21 with the nonuniform weights of the majorizing measure. As written it has a gap:
  the indicator `B_q f` involves `a_q f`, which depends on the set of level `q + 1`, not of
  level `q` (p. 308), and the bound on p. 309 uses `μ(𝓕_{q+1} f) ≤ μ(𝓕_q f)` in the wrong
  direction (it needs `log(1/μ(𝓕_{q+1} f)) ≲ log(1/μ(𝓕_q f))`). Here the chaining runs along
  admissible partitions (`exists_admissible_tail_of_majorizing`), for which the weights are
  uniform at each level and double from level to level
  (`EmpiricalProcess.Donsker.WeakBracketChaining`).
* As in the book, the `L₂` and weak-`L₂` displays are required for every `n`; measurable
  majorants of the oscillations take the place of the book's outer probabilities.

## Related files and open items

* **Lemma 2.11.21** is `exists_nested_partition_of_majorizing`
  (`EmpiricalProcess.Donsker.MajorizingNestedPartition`). The proof here does not use it: its
  role is taken by `exists_admissible_tail_of_majorizing` (admissible partitions with vanishing
  chaining tails).
* **Corollary 2.11.12** is `isDonsker_of_gaussianDominated`
  (`EmpiricalProcess.Donsker.GaussianDominatedDonsker`). It replaces the book's hypothesis that
  `𝓕` is pre-Gaussian by its consequence `he` (the `L₂(P)` semimetric is Gaussian-dominated).
* The derivation of `he` from pre-Gaussianity, and Corollary 2.11.12 with the book's
  hypotheses, are `isGaussianDominatedBy_eLpNorm_of_tight` and `isDonsker_of_isPreGaussian`
  (`EmpiricalProcess.Donsker.PreGaussianDonsker`). Example 2.11.16 is `isDonsker_of_monotoneOn`
  (`EmpiricalProcess.Donsker.MonotoneProcessDonsker`); Example 2.11.14 fails without
  separability, `not_isDonsker_liouvilleShift` (`EmpiricalProcess.Donsker.MeanLipschitzProcess`),
  and holds for separable processes, `isDonsker_of_meanLipschitz_separable`
  (`EmpiricalProcess.Donsker.MeanLipschitzSeparable`). Example 2.11.15, (i) ⇔ (ii), is
  `isDonsker_scaledIocClass_iff` (`EmpiricalProcess.Donsker.WeightedIocDonsker`).

## Book notes (checked)

* Lemma 2.11.21 (p. 310): the sets `B(tᵢ, 2δ) − ⋃_{j<i} B(t_j, 2δ)` have diameter at most `4δ`,
  not `2δ`; diameters at most `2^{−q}` need `δ = 2^{−q−2}` instead of `δ = 2^{−q−1}`. The measure
  `m = ∑_q 2^{−q} m_q` of the proof is a subprobability measure, not a probability measure as
  stated (it can be completed by a point mass, which only increases `m(T_q t)`).
* Example 2.11.15 (p. 305): the majorant `ε 1_{(s,1]}/√(· − s) + ε 1_{(0,s]}/√s` bounds
  `|f_s − f_t|` only for `t > s` (the display's `sup_{s < t}`), while a `ρ`-ball about `f_s` also
  contains members with `t < s`. Those need `ε/√(s − y)` on `(t, s)`, `ε/√y` on `(0, t]` and a
  null-set term at `y = s`; with them the ball condition holds up to a constant
  (`abs_scaledIocIndicator_sub_le` in `EmpiricalProcess.Donsker.WeightedIocDonsker`).

## Non-vacuity

* `partitionCondition_bool_example`: all hypotheses of the partition form
  (`partitionCondition_of_weakBracket`) hold on `T = Bool` (one set at level `0`, singletons
  from level `1` on, `Z_{ni}(y, t) = 1{t ∧ y}/n`, `y` uniform on `Bool`).
* `partitionCondition_unit_example`, `tendsto_majorizing_dirac_unit`: all hypotheses of the
  majorizing-measure form (`partitionCondition_of_majorizing`) hold on `T = Unit` with the
  Dirac measure.

These index sets are finite. No formal example is given for the Gaussian form. The standard
example with a nontrivial (infinite-dimensional) conclusion is
the uniform empirical process `Z_{ni}(t) = n^{−1/2} 1{Uᵢ ≤ t}`, `t ∈ [0, 1]`, with
`d(s, t) = (2|s − t|)^{1/2}` (the standard deviation semimetric of `√2` times Brownian motion)
and `μ` Lebesgue measure: the `L₂` distances are `|s − t| ≤ d(s, t)²`, a `d`-ball of radius `r`
is an interval of length at most `r²`, so `x² ∑ᵢ P(n^{−1/2} 1{Uᵢ ∈ B} > x) ≤ r²`, and
`μ(B(t, ε)) ≥ min(ε²/2, 1)` gives (2.11.22). It is not formalized.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Real ProbabilityTheory Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### Consequences of the continuity condition (2.11.22) -/

section Bounded

variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]

/-- Under (2.11.22) the balls of some fixed radius `δ > 0` have masses bounded below by a
positive constant (proof of Lemma 2.11.21, p. 310). -/
theorem exists_pos_le_measure_closedBall (μ : Measure T)
    (hμ : Tendsto (fun δ : ℝ => ⨆ t, ∫⁻ ε in Ioo 0 δ, mmIntegrand μ t ε) (𝓝[>] 0) (𝓝 0)) :
    ∃ δ > 0, ∃ c > 0, ∀ t : T, ENNReal.ofReal c ≤ μ (closedBall t δ) := by
  have hev := hμ.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))
  obtain ⟨δ₀, hδ₀, hδ₀pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδ₀pos : (0 : ℝ) < δ₀ := hδ₀pos
  set a := δ₀ / 2 with ha
  have ha0 : 0 < a := by positivity
  have hx₀0 : (0 : ℝ) ≤ 2 / δ₀ + 1 := by
    have : 0 < 2 / δ₀ := div_pos two_pos hδ₀pos
    linarith
  set x₀ : ℝ≥0 := ⟨2 / δ₀ + 1, hx₀0⟩ with hx₀
  have hψ : 0 < psiExp 2 x₀ := by
    unfold psiExp
    have : (0 : ℝ) < (x₀ : ℝ) ^ (2 : ℝ) := by
      have : (0 : ℝ) < x₀ := by
        show (0 : ℝ) < 2 / δ₀ + 1
        have : 0 < 2 / δ₀ := div_pos two_pos hδ₀pos
        linarith
      positivity
    linarith [Real.add_one_lt_exp this.ne']
  refine ⟨a, ha0, 1 / psiExp 2 x₀, by positivity, fun t => ?_⟩
  -- the integrand at `a` is at most `2/δ₀`
  have hmono : ∀ ε ∈ Ioo (0 : ℝ) a, mmIntegrand μ t a ≤ mmIntegrand μ t ε := by
    intro ε hε
    unfold mmIntegrand
    refine youngInv_mono _ (ENNReal.inv_le_inv.2 (measure_mono ?_))
    rw [closedEBall_ofReal hε.1.le, closedEBall_ofReal ha0.le]
    exact closedBall_subset_closedBall hε.2.le
  have hint : ENNReal.ofReal a * mmIntegrand μ t a ≤ 1 := by
    calc ENNReal.ofReal a * mmIntegrand μ t a = ∫⁻ _ in Ioo 0 a, mmIntegrand μ t a := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
      _ ≤ ∫⁻ ε in Ioo 0 a, mmIntegrand μ t ε := setLIntegral_mono' measurableSet_Ioo hmono
      _ ≤ ∫⁻ ε in Ioo 0 δ₀, mmIntegrand μ t ε :=
          lintegral_mono_set (Ioo_subset_Ioo_right (by rw [ha]; linarith))
      _ ≤ ⨆ t, ∫⁻ ε in Ioo 0 δ₀, mmIntegrand μ t ε := le_iSup (fun t =>
          ∫⁻ ε in Ioo 0 δ₀, mmIntegrand μ t ε) t
      _ ≤ 1 := hδ₀
  have hle : mmIntegrand μ t a ≤ ENNReal.ofReal (2 / δ₀) := by
    have h1 : mmIntegrand μ t a ≤ 1 / ENNReal.ofReal a := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ha0).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hint
    refine h1.trans (le_of_eq ?_)
    rw [one_div, ← ENNReal.ofReal_inv_of_pos ha0, ha]
    congr 1
    field_simp
  -- hence `μ(B(t, a))⁻¹ < ψ₂(x₀)`
  have hlt : (μ (closedEBall t (ENNReal.ofReal a)))⁻¹ < youngExt (psiExp 2) x₀ := by
    by_contra h
    push Not at h
    have := (youngInv_le_iff.1 hle) x₀ h
    have h2 : ((x₀ : ℝ≥0∞)) = ENNReal.ofReal (2 / δ₀ + 1) := by
      rw [hx₀]
      exact (ENNReal.ofReal_eq_coe_nnreal hx₀0).symm
    rw [h2] at this
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
    linarith
  rw [youngExt_coe] at hlt
  rw [← closedEBall_ofReal ha0.le]
  have hne : μ (closedEBall t (ENNReal.ofReal a)) ≠ 0 := by
    intro h0
    rw [h0, ENNReal.inv_zero] at hlt
    exact absurd hlt (not_lt.2 le_top)
  rw [ENNReal.inv_lt_iff_inv_lt, ← ENNReal.ofReal_inv_of_pos hψ] at hlt
  rw [one_div]
  exact hlt.le

/-- **Boundedness under (2.11.22)** (the first step of the proof of Lemma 2.11.21, p. 310,
which shows total boundedness): if the balls of radius `δ` have masses at least `c > 0`, there
are fewer than `1/c` points at mutual distances `> 2δ`, so the space is bounded. -/
theorem exists_dist_le_of_majorizing [OpensMeasurableSpace T] (μ : Measure T)
    [IsProbabilityMeasure μ]
    (hμ : Tendsto (fun δ : ℝ => ⨆ t, ∫⁻ ε in Ioo 0 δ, mmIntegrand μ t ε) (𝓝[>] 0) (𝓝 0)) :
    ∃ R : ℝ, ∀ s t : T, dist s t ≤ R := by
  classical
  obtain ⟨δ, hδ, c, hc, hball⟩ := exists_pos_le_measure_closedBall μ hμ
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact ⟨0, fun s => isEmptyElim s⟩
  by_contra hunb
  push Not at hunb
  have hfar : ∀ R : ℝ, ∃ s : T, R < dist s t₀ := by
    intro R
    by_contra h
    push Not at h
    obtain ⟨s, t, hst⟩ := hunb (2 * R)
    have := dist_triangle_right s t t₀
    linarith [h s, h t]
  choose f hf using hfar
  let p : ℕ → T := fun n => Nat.rec t₀ (fun _ q => f (dist q t₀ + 2 * δ)) n
  have hp : ∀ n, dist (p n) t₀ + 2 * δ < dist (p (n + 1)) t₀ := fun n => hf _
  have hmono : ∀ m n, m < n → dist (p m) t₀ + 2 * δ < dist (p n) t₀ := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hmn with h | h
      · exact (ih h).trans (by linarith [hp n])
      · rw [h]; exact hp n
  have hsep : ∀ m n, m ≠ n → 2 * δ < dist (p m) (p n) := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · have := hmono m n h
      have := dist_triangle_right (p n) (p m) t₀
      rw [dist_comm] at this ⊢
      linarith [dist_triangle (p n) (p m) t₀, dist_comm (p m) (p n)]
    · have := hmono n m h
      linarith [dist_triangle (p m) (p n) t₀]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N)) fun n => closedBall (p n) δ := by
    intro m _ n _ hmn
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have := hsep m n hmn
    have := dist_triangle (p m) x (p n)
    rw [mem_closedBall] at hx hx'
    rw [dist_comm] at hx
    linarith
  have hsum := measure_biUnion_finset (μ := μ) hdisj fun n _ => measurableSet_closedBall
  have hle : ∑ n ∈ Finset.range N, μ (closedBall (p n) δ) ≤ 1 :=
    hsum ▸ prob_le_one
  have hge : (N : ℝ≥0∞) * ENNReal.ofReal c ≤ ∑ n ∈ Finset.range N, μ (closedBall (p n) δ) := by
    calc (N : ℝ≥0∞) * ENNReal.ofReal c = ∑ _n ∈ Finset.range N, ENNReal.ofReal c := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun n _ => hball (p n)
  have h1 : (N : ℝ≥0∞) * ENNReal.ofReal c ≤ 1 := hge.trans hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one] at h1
  rw [div_lt_iff₀ hc] at hN
  linarith

end Bounded

/-! ### From diameters to radii -/

section Radii

private theorem sum_Ioc_eq_sum_Ico_succ (f : ℕ → ℝ) (a b : ℕ) :
    ∑ j ∈ Finset.Ioc a b, f j = ∑ i ∈ Finset.Ico a b, f (i + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rcases le_or_gt a b with hab | hab
    · rw [Finset.sum_Ioc_succ_top hab, Finset.sum_Ico_succ_top hab, ih]
    · rw [Finset.Ioc_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]
      simp

private theorem sqrt_two_pow_eq (i : ℕ) : √((2 : ℝ) ^ i) = √2 ^ i := by
  rw [show (2 : ℝ) ^ i = (√2 ^ i) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]]
  exact Real.sqrt_sq (by positivity)

private theorem sqrt_two_pow_le (j : ℕ) : √((2 : ℝ) ^ j) ≤ (3 / 2) ^ j := by
  rw [Real.sqrt_le_left (by positivity)]
  rw [← pow_mul, mul_comm, pow_mul]
  gcongr
  norm_num

/-- The chaining tails of the radii `r_j(t) = 2 (Δ_j(t) + 2^{−j})` vanish when those of the
diameters `Δ_j(t)` do. -/
theorem tail_radii_of_tail {T : Type*} {Δ : ℕ → T → ℝ} (hΔ0 : ∀ j t, 0 ≤ Δ j t)
    (htail : ∀ η : ℝ, 0 < η → ∃ j₀, ∀ t q, ∑ i ∈ Finset.Ico j₀ q, Δ i t * √(2 ^ i) ≤ η) :
    ∀ B : ℝ, 0 < B → ∃ j₀, ∀ t q, ∑ j ∈ Finset.Ioc j₀ q,
      (2 * (Δ (j - 1) t + (1 / 2) ^ (j - 1)) + 2 * (Δ j t + (1 / 2) ^ j)) * √(2 ^ j) ≤ B := by
  intro B hB
  obtain ⟨j₁, hj₁⟩ := htail (B / 16) (by positivity)
  have h34 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num)).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < B / 48))
  obtain ⟨j₂, hj₂⟩ := h34.exists_forall_of_atTop
  refine ⟨max j₁ j₂, fun t q => ?_⟩
  set j₀ := max j₁ j₂
  have hs2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsplit : ∀ j ∈ Finset.Ioc j₀ q,
      (2 * (Δ (j - 1) t + (1 / 2) ^ (j - 1)) + 2 * (Δ j t + (1 / 2) ^ j)) * √(2 ^ j) ≤
        3 * (Δ (j - 1) t * √(2 ^ (j - 1))) + 2 * (Δ j t * √(2 ^ j)) + 6 * (3 / 4) ^ j := by
    intro j hj
    have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.1 hj).1; omega
    have hσ : √((2 : ℝ) ^ j) = √2 * √(2 ^ (j - 1)) := by
      rw [← Real.sqrt_mul (by norm_num), ← pow_succ', Nat.sub_add_cancel hj1]
    have hh : (1 / 2 : ℝ) ^ (j - 1) = 2 * (1 / 2) ^ j := by
      have hj' : j = (j - 1) + 1 := by omega
      conv_rhs => rw [hj', pow_succ]
      ring
    have hfl : (1 / 2 : ℝ) ^ j * √(2 ^ j) ≤ (3 / 4) ^ j := by
      calc (1 / 2 : ℝ) ^ j * √(2 ^ j) ≤ (1 / 2) ^ j * (3 / 2) ^ j := by
            gcongr; exact sqrt_two_pow_le j
        _ = (3 / 4) ^ j := by rw [← mul_pow]; norm_num
    have hΔ1 := hΔ0 (j - 1) t
    have hΔ2 := hΔ0 j t
    have hsq : 0 ≤ √((2 : ℝ) ^ (j - 1)) := Real.sqrt_nonneg _
    have hsqj : 0 ≤ √((2 : ℝ) ^ j) := Real.sqrt_nonneg _
    have e1 : 2 * Δ (j - 1) t * √(2 ^ j) ≤ 3 * (Δ (j - 1) t * √(2 ^ (j - 1))) := by
      rw [hσ]
      have := mul_le_mul_of_nonneg_right hs2 (mul_nonneg hΔ1 hsq)
      nlinarith
    calc (2 * (Δ (j - 1) t + (1 / 2) ^ (j - 1)) + 2 * (Δ j t + (1 / 2) ^ j)) * √(2 ^ j)
        = 2 * Δ (j - 1) t * √(2 ^ j) + 2 * (Δ j t * √(2 ^ j)) +
            6 * ((1 / 2) ^ j * √(2 ^ j)) := by rw [hh]; ring
      _ ≤ 3 * (Δ (j - 1) t * √(2 ^ (j - 1))) + 2 * (Δ j t * √(2 ^ j)) + 6 * (3 / 4) ^ j := by
          gcongr
  refine (Finset.sum_le_sum hsplit).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have h1 : ∑ j ∈ Finset.Ioc j₀ q, Δ (j - 1) t * √(2 ^ (j - 1)) ≤ B / 16 := by
    rw [sum_Ioc_eq_sum_Ico_succ (fun j => Δ (j - 1) t * √(2 ^ (j - 1)))]
    simp only [Nat.add_sub_cancel]
    refine le_trans ?_ (hj₁ t q)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (le_max_left _ _))
      fun i _ _ => mul_nonneg (hΔ0 i t) (Real.sqrt_nonneg _)
  have h2 : ∑ j ∈ Finset.Ioc j₀ q, Δ j t * √(2 ^ j) ≤ B / 16 := by
    refine le_trans ?_ (hj₁ t (q + 1))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
      fun i _ _ => mul_nonneg (hΔ0 i t) (Real.sqrt_nonneg _)
    simp only [Finset.mem_Ioc, Finset.mem_Ico] at hj ⊢
    constructor <;> omega
  have h3 : ∑ j ∈ Finset.Ioc j₀ q, (3 / 4 : ℝ) ^ j ≤ 4 * (3 / 4) ^ j₀ := by
    have hrec : ∀ n : ℕ, ∑ j ∈ Finset.Ioc j₀ (j₀ + n), (3 / 4 : ℝ) ^ j =
        3 * (3 / 4) ^ j₀ * (1 - (3 / 4) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih2 =>
        rw [show j₀ + (n + 1) = (j₀ + n) + 1 by ring, Finset.sum_Ioc_succ_top (by omega), ih2,
          pow_succ, pow_add, pow_succ]
        ring
    have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.Ioc j₀ (j₀ + n), (3 / 4 : ℝ) ^ j ≤ 4 * (3 / 4) ^ j₀ := by
      intro n
      rw [hrec n]
      have : (0 : ℝ) ≤ (3 / 4) ^ n := by positivity
      have : (0 : ℝ) ≤ (3 / 4) ^ j₀ := by positivity
      nlinarith
    rcases le_or_gt q j₀ with hq | hq
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
    · have := hgeom (q - j₀)
      rwa [Nat.add_sub_cancel' hq.le] at this
  have h4 : 4 * (3 / 4 : ℝ) ^ j₀ < B / 12 := by
    have := hj₂ j₀ (le_max_right _ _)
    linarith
  linarith

end Radii

/-! ### Theorem 2.11.11 with a majorizing measure -/

section Asymptotic

variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

/-- **Theorem 2.11.11, partition condition** (van der Vaart and Wellner (2023), p. 303; proof
pp. 307–310), with the majorizing measure of the proof. For each `n` let `Z_{n1}, …, Z_{nmₙ}` be
independent processes indexed by `(T, d)`, `Z_{ni}(t) = Z n i (xᵢ, t)` with measurable
coordinates, and `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})`. Assume:
* (Lindeberg) measurable envelopes `F_{ni} ≥ |Z_{ni}(·, t)|`, integrable for large `n`, with
  `∑ᵢ E F_{ni} 1{F_{ni} > η} → 0` for every `η > 0` (first display);
* (majorizing measure) a probability measure `μ` on `T` with
  `lim_{δ ↓ 0} sup_t ∫₀^δ ψ₂⁻¹(1/μ(B(t, ε))) dε = 0` (the condition (2.11.22) that the book's
  proof obtains from Proposition 2.2.21);
* (`L₂`) `∑ᵢ E (Z_{ni}(s) − Z_{ni}(t))² ≤ d(s, t)²` for every `n` (second display);
* (weak `L₂`) for every `n`, every open ball `B(t, r)` and every `ε > r`, a measurable majorant
  `D_{ni}` of `sup_{f, g ∈ B(t, r)} |Z_{ni}(f) − Z_{ni}(g)|` with
  `sup_{x>0} x² ∑ᵢ P(D_{ni} > x) ≤ ε²` (third display, for the measurable cover).
Then `Xₙ` satisfies the partition condition (1.5.5) of Theorem 1.5.6. -/
theorem partitionCondition_of_majorizing
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (μ : Measure T) [IsProbabilityMeasure μ]
    (hμ : Tendsto (fun δ : ℝ => ⨆ t, ∫⁻ ε in Ioo 0 δ, mmIntegrand μ t ε) (𝓝[>] 0) (𝓝 0))
    (hL2 : ∀ n s t,
      ∑ i, ∫⁻ y, ‖Z n i y s - Z n i y t‖ₑ ^ 2 ∂P n i ≤ ENNReal.ofReal (dist s t ^ 2))
    (hweak : ∀ n (t : T) (r ε : ℝ), 0 < r → r < ε → ∃ D : Fin (m n) → 𝒳 n → ℝ,
      (∀ i, Measurable (D i)) ∧
      (∀ i y f g, dist f t < r → dist g t < r → |Z n i y f - Z n i y g| ≤ D i y) ∧
      ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * ∑ i, P n i {y | x < D i y} ≤
        ENNReal.ofReal (ε ^ 2)) :
    PartitionCondition (fun n => Measure.pi (P n)) X atTop := by
  obtain ⟨c, hcn, hcc, htailE⟩ := exists_admissible_tail_of_majorizing μ hμ
  obtain ⟨R, hR⟩ := exists_dist_le_of_majorizing μ hμ
  set Δ : ℕ → T → ℝ := fun j t => (Metric.ediam {s | c j s = c j t}).toReal with hΔdef
  have hfin : ∀ j t, Metric.ediam {s | c j s = c j t} ≠ ⊤ := by
    intro j t
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := R)) (Metric.ediam_le fun x _ y _ => ?_)
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hR x y)
  have hdist : ∀ j s t, c j s = c j t → dist s t ≤ Δ j t := by
    intro j s t h
    have h1 : edist s t ≤ Metric.ediam {s' | c j s' = c j t} :=
      Metric.edist_le_ediam_of_mem h rfl
    rw [edist_dist] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin j t)).1 h1
  have hΔ0 : ∀ j t, 0 ≤ Δ j t := fun j t => ENNReal.toReal_nonneg
  have hΔc : ∀ j s t, c j s = c j t → Δ j s = Δ j t := by
    intro j s t h
    simp only [hΔdef, h]
  set r : ℕ → T → ℝ := fun j t => 2 * (Δ j t + (1 / 2) ^ j) with hrdef
  have hr : ∀ j t, 0 < r j t := fun j t => by
    have := hΔ0 j t
    simp only [hrdef]
    positivity
  have hrc : ∀ j s t, c j s = c j t → r j s = r j t := by
    intro j s t h
    simp only [hrdef, hΔc j s t h]
  -- the real chaining tails of the diameters
  have htailR : ∀ η : ℝ, 0 < η → ∃ j₀, ∀ t q, ∑ i ∈ Finset.Ico j₀ q, Δ i t * √(2 ^ i) ≤ η := by
    intro η hη
    obtain ⟨j₀, hj₀⟩ := htailE (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
    refine ⟨j₀, fun t q => ?_⟩
    have hterm : ∀ i, Δ i t * √(2 ^ i) = (Metric.ediam {s | c i s = c i t} *
        ENNReal.ofReal (2 ^ ((i : ℝ) / 2))).toReal := by
      intro i
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), two_rpow_half,
        sqrt_two_pow_eq]
    rcases le_or_gt q j₀ with hq | hq
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      exact hη.le
    have hre : ∑ i ∈ Finset.Ico j₀ q, Δ i t * √(2 ^ i) =
        ∑ k ∈ Finset.range (q - j₀), Δ (j₀ + k) t * √(2 ^ (j₀ + k)) := by
      exact Finset.sum_Ico_eq_sum_range _ _ _
    rw [hre]
    simp only [hterm]
    rw [← ENNReal.toReal_sum fun k _ => ENNReal.mul_ne_top (hfin _ _) ENNReal.ofReal_ne_top]
    refine ENNReal.toReal_le_of_le_ofReal hη.le (le_trans ?_ (hj₀ t))
    exact ENNReal.sum_le_tsum (f := fun k => Metric.ediam {s | c (j₀ + k) s = c (j₀ + k) t} *
      ENNReal.ofReal (2 ^ (((j₀ + k : ℕ) : ℝ) / 2))) _
  refine partitionCondition_of_weakBracket hZm hX F hFm hFi hZF hLind c hcn hcc r hr hrc
    (tail_radii_of_tail hΔ0 htailR) (fun n j s t h => ?_) (fun n j t => ?_)
  · refine (hL2 n s t).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := hdist j s t h
    have h2 := dist_nonneg (x := s) (y := t)
    have h3 : (0 : ℝ) < (1 / 2) ^ j := by positivity
    simp only [hrdef]
    nlinarith
  · have hpos : 0 < Δ j t + (1 / 2) ^ j := by have := hΔ0 j t; positivity
    obtain ⟨D, hDm, hDo, hDw⟩ := hweak n t (Δ j t + (1 / 2) ^ j) (r j t) hpos
      (by simp only [hrdef]; linarith)
    refine ⟨D, hDm, fun i y s hs => hDo i y s t ?_ (by rw [dist_self]; exact hpos), hDw⟩
    have := hdist j s t hs
    have h3 : (0 : ℝ) < (1 / 2) ^ j := by positivity
    linarith

/-- **Theorem 2.11.11, asymptotic tightness** (van der Vaart and Wellner (2023), p. 303), with
the majorizing measure of the proof: under the hypotheses of `partitionCondition_of_majorizing`,
if every coordinate `Xₙ(t)` is asymptotically tight then `Xₙ` is asymptotically tight in
`ℓ^∞(T)`. The coordinate condition cannot be dropped (see
`EmpiricalProcess.Donsker.MajorizingBracketCLT`). -/
theorem asymptoticallyTight_of_majorizing
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (μ : Measure T) [IsProbabilityMeasure μ]
    (hμ : Tendsto (fun δ : ℝ => ⨆ t, ∫⁻ ε in Ioo 0 δ, mmIntegrand μ t ε) (𝓝[>] 0) (𝓝 0))
    (hL2 : ∀ n s t,
      ∑ i, ∫⁻ y, ‖Z n i y s - Z n i y t‖ₑ ^ 2 ∂P n i ≤ ENNReal.ofReal (dist s t ^ 2))
    (hweak : ∀ n (t : T) (r ε : ℝ), 0 < r → r < ε → ∃ D : Fin (m n) → 𝒳 n → ℝ,
      (∀ i, Measurable (D i)) ∧
      (∀ i y f g, dist f t < r → dist g t < r → |Z n i y f - Z n i y g| ≤ D i y) ∧
      ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * ∑ i, P n i {y | x < D i y} ≤
        ENNReal.ofReal (ε ^ 2))
    (hcoord : ∀ t, AsymptoticallyTight (fun n => Measure.pi (P n)) (fun n x => X n x t) atTop) :
    AsymptoticallyTight (fun n => Measure.pi (P n)) X atTop :=
  asymptoticallyTight_of_partition hcoord
    (partitionCondition_of_majorizing hZm hX F hFm hFi hZF hLind μ hμ hL2 hweak)

/-- **Theorem 2.11.11, weak convergence** (van der Vaart and Wellner (2023), p. 303, "It
converges in distribution provided it converges marginally"), with the majorizing measure of the
proof: under the hypotheses of `partitionCondition_of_majorizing`, if the finite-dimensional
marginals of `Xₙ` converge weakly to laws `Lm k c`, then `Xₙ` converges weakly in `ℓ^∞(T)` to a
tight Borel probability measure with these marginals. -/
theorem exists_weakConv_of_majorizing [Nonempty T]
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (μ : Measure T) [IsProbabilityMeasure μ]
    (hμ : Tendsto (fun δ : ℝ => ⨆ t, ∫⁻ ε in Ioo 0 δ, mmIntegrand μ t ε) (𝓝[>] 0) (𝓝 0))
    (hL2 : ∀ n s t,
      ∑ i, ∫⁻ y, ‖Z n i y s - Z n i y t‖ₑ ^ 2 ∂P n i ≤ ENNReal.ofReal (dist s t ^ 2))
    (hweak : ∀ n (t : T) (r ε : ℝ), 0 < r → r < ε → ∃ D : Fin (m n) → 𝒳 n → ℝ,
      (∀ i, Measurable (D i)) ∧
      (∀ i y f g, dist f t < r → dist g t < r → |Z n i y f - Z n i y g| ≤ D i y) ∧
      ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * ∑ i, P n i {y | x < D i y} ≤
        ENNReal.ofReal (ε ^ 2))
    (Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)))
    (hmarg : ∀ k (c : Fin k → T),
      WeakConv (fun n => Measure.pi (P n)) (fun n x => coordVec c (X n x)) atTop (Lm k c)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      ∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(Lm k c) :=
  exists_weakConv_of_asymptoticallyTight Lm
    (asymptoticallyTight_of_majorizing hZm hX F hFm hFi hZF hLind μ hμ hL2 hweak
      fun t => asymptoticallyTight_apply_of_weakConv t (hmarg 1 ![t])) hmarg

end Asymptotic

/-! ### Theorem 2.11.11 with a Gaussian-dominated semimetric -/

section Gaussian

/-- **Gaussian-dominated semimetrics** (van der Vaart and Wellner (2023), pp. 302–303): the
distance `ρ` of `T` is bounded by the standard deviation semimetric
`σ(s, t) = sd(G_s − G_t)` of a zero-mean Gaussian process `G` (on a probability space in
`Type`) whose sample paths are almost surely bounded and uniformly `σ`-continuous, and which is
separable for `σ` in Doob's sense (a countable `D ⊆ T` such that almost surely every `G_t` is
the limit of `G_{tₙ}` along some sequence `tₙ ∈ D` converging to `t`).

The book asks for a tight Gaussian random element of `ℓ^∞(T)` with standard deviation
semimetric `σ`; such an element has a version with these properties (Example 1.5.10 and the
discussion of separable versions in §2.2), and conversely these properties make the paths a
tight random element of the space of uniformly `σ`-continuous functions provided `(T, σ)` is
totally bounded; that converse direction needs Sudakov's minoration and Fernique's theorem and
is not formalized. The index type `T` (as well as the probability space `Ω`) lives in `Type`,
as in `GaussianContinuityMajorizingCriterion`. The definition takes
the semimetric `σ` as a pseudometric structure on `T` (the triangle inequality for `σ` is part
of the data) so that the continuity and separability refer to its topology; these are the
hypotheses of Proposition 2.2.21 (`GaussianContinuityMajorizingCriterion`). -/
def IsGaussianDominated (T : Type) [ρT : PseudoMetricSpace T] : Prop :=
  ∃ (σ : PseudoMetricSpace T) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (G : T → Ω → ℝ),
    IsGaussianProcess G P ∧ (∀ t, ∫ ω, G t ω ∂P = 0) ∧
    (∀ s t, σ.dist s t = √(variance (fun ω => G s ω - G t ω) P)) ∧
    (∀ s t, @dist T ρT.toDist s t ≤ σ.dist s t) ∧
    (∃ D : Set T, D.Countable ∧ ∀ᵐ ω ∂P, ∀ t, ∃ u : ℕ → T, (∀ n, u n ∈ D) ∧
      Tendsto u atTop (@nhds T σ.toUniformSpace.toTopologicalSpace t) ∧
      Tendsto (fun n => G (u n) ω) atTop (𝓝 (G t ω))) ∧
    (∀ᵐ ω ∂P, @UniformContinuous T ℝ σ.toUniformSpace _ (fun t => G t ω) ∧
      BddAbove (range fun t => |G t ω|))

variable {T : Type} [ρT : PseudoMetricSpace T] [Nonempty T]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

/-- **Theorem 2.11.11 (CLT by Gaussian hypotheses), partition condition** (van der Vaart and
Wellner (2023), p. 303). Let `ρ` (the distance of `T`) be Gaussian-dominated
(`IsGaussianDominated`), and let the arrays satisfy the three displays of the theorem:
* (Lindeberg) measurable envelopes `F_{ni} ≥ |Z_{ni}(·, t)|`, integrable for large `n`, with
  `∑ᵢ E F_{ni} 1{F_{ni} > η} → 0` for every `η > 0`;
* (`L₂`) `∑ᵢ E (Z_{ni}(f) − Z_{ni}(g))² ≤ ρ(f, g)²` for every `n`;
* (weak `L₂`) for every `n`, every open `ρ`-ball `B(t, r)` and every `ε > r`, a measurable
  majorant `D_{ni}` of `sup_{f, g ∈ B(t, r)} |Z_{ni}(f) − Z_{ni}(g)|` with
  `sup_{x>0} x² ∑ᵢ P(D_{ni} > x) ≤ ε²` (the measurable cover of the book's oscillation).
Then `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})` satisfies the partition condition (1.5.5) of Theorem 1.5.6.
Proposition 2.2.21 (continuity of Gaussian processes through majorizing measures, cited by the
book from Ledoux and Talagrand (1991)) enters as the explicit hypothesis `hcrit`. -/
theorem partitionCondition_of_gaussianDominated (hcrit : GaussianContinuityMajorizingCriterion)
    (hG : IsGaussianDominated T)
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ n s t,
      ∑ i, ∫⁻ y, ‖Z n i y s - Z n i y t‖ₑ ^ 2 ∂P n i ≤ ENNReal.ofReal (dist s t ^ 2))
    (hweak : ∀ n (t : T) (r ε : ℝ), 0 < r → r < ε → ∃ D : Fin (m n) → 𝒳 n → ℝ,
      (∀ i, Measurable (D i)) ∧
      (∀ i y f g, dist f t < r → dist g t < r → |Z n i y f - Z n i y g| ≤ D i y) ∧
      ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * ∑ i, P n i {y | x < D i y} ≤
        ENNReal.ofReal (ε ^ 2)) :
    PartitionCondition (fun n => Measure.pi (P n)) X atTop := by
  obtain ⟨σ, Ω, _, P₀, _, G, hGP, hmean, hsd, hdom, hsep, hcont⟩ := hG
  have hL2σ : ∀ n s t, ∑ i, ∫⁻ y, ‖Z n i y s - Z n i y t‖ₑ ^ 2 ∂P n i ≤
      ENNReal.ofReal (σ.dist s t ^ 2) := fun n s t =>
    (hL2 n s t).trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (@dist_nonneg T ρT s t) (hdom s t) 2))
  have hweakσ : ∀ n (t : T) (r ε : ℝ), 0 < r → r < ε → ∃ D : Fin (m n) → 𝒳 n → ℝ,
      (∀ i, Measurable (D i)) ∧
      (∀ i y f g, σ.dist f t < r → σ.dist g t < r → |Z n i y f - Z n i y g| ≤ D i y) ∧
      ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * ∑ i, P n i {y | x < D i y} ≤
        ENNReal.ofReal (ε ^ 2) := by
    intro n t r ε hr hrε
    obtain ⟨D, hDm, hDo, hDw⟩ := hweak n t r ε hr hrε
    exact ⟨D, hDm, fun i y f g hf hg => hDo i y f g ((hdom f t).trans_lt hf)
      ((hdom g t).trans_lt hg), hDw⟩
  let _ : MeasurableSpace T := borel T
  have _ : @BorelSpace T σ.toUniformSpace.toTopologicalSpace (borel T) := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := (hcrit T Ω P₀ G hGP hmean hsd hsep).1 hcont
  exact partitionCondition_of_majorizing hZm hX F hFm hFi hZF hLind (μ : Measure T) hμ hL2σ
    hweakσ

/-- **Theorem 2.11.11 (CLT by Gaussian hypotheses), weak convergence** (van der Vaart and
Wellner (2023), p. 303, "It converges in distribution provided it converges marginally"): under
the hypotheses of `partitionCondition_of_gaussianDominated`, if the finite-dimensional
marginals of `Xₙ` converge weakly to laws `Lm k c`, then `Xₙ` converges weakly in `ℓ^∞(T)` to a
tight Borel probability measure with these marginals (Theorems 1.5.4 and 1.5.6). Asymptotic
tightness alone needs tight coordinates in addition (`asymptoticallyTight_of_partition`); the
book's unconditional claim of asymptotic tightness fails (see
`EmpiricalProcess.Donsker.MajorizingBracketCLT`). -/
theorem exists_weakConv_of_gaussianDominated (hcrit : GaussianContinuityMajorizingCriterion)
    (hG : IsGaussianDominated T)
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ n s t,
      ∑ i, ∫⁻ y, ‖Z n i y s - Z n i y t‖ₑ ^ 2 ∂P n i ≤ ENNReal.ofReal (dist s t ^ 2))
    (hweak : ∀ n (t : T) (r ε : ℝ), 0 < r → r < ε → ∃ D : Fin (m n) → 𝒳 n → ℝ,
      (∀ i, Measurable (D i)) ∧
      (∀ i y f g, dist f t < r → dist g t < r → |Z n i y f - Z n i y g| ≤ D i y) ∧
      ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * ∑ i, P n i {y | x < D i y} ≤
        ENNReal.ofReal (ε ^ 2))
    (Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)))
    (hmarg : ∀ k (c : Fin k → T),
      WeakConv (fun n => Measure.pi (P n)) (fun n x => coordVec c (X n x)) atTop (Lm k c)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      ∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(Lm k c) :=
  exists_weakConv_of_asymptoticallyTight Lm
    (asymptoticallyTight_of_partition
      (fun t => asymptoticallyTight_apply_of_weakConv t (hmarg 1 ![t]))
      (partitionCondition_of_gaussianDominated hcrit hG hZm hX F hFm hFi hZF hLind hL2 hweak))
    hmarg

end Gaussian

/-! ### Non-vacuity examples -/

section Examples

/-- The labelings of the example on `Bool`: one set at level `0`, singletons from level `1`
on. -/
def boolLabel (j : ℕ) (t : Bool) : ℕ := if j = 0 then 0 else if t then 1 else 0

/-- The process of the example: `Z_{ni}(y, t) = 1{t ∧ y}/n` for `y` uniform on `Bool`. -/
noncomputable def boolProc (n : ℕ) (y t : Bool) : ℝ := if (t && y) = true then 1 / (n : ℝ) else 0

/-- The law of the coordinates of the example: the uniform distribution on `Bool`. -/
noncomputable def boolLaw : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure boolLaw :=
  ⟨by rw [boolLaw, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ,
    smul_eq_mul, one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

/-- The centred sums `∑ᵢ (Z_{ni} − E Z_{ni})` of the example, in `ℓ^∞(Bool)`. -/
noncomputable def boolSum (n : ℕ) (x : Fin n → Bool) : LInf Bool :=
  ⟨fun t => ∑ i : Fin n, (boolProc n (x i) t - ∫ y, boolProc n y t ∂boolLaw),
    memℓp_infty (Set.finite_range _).bddAbove⟩

theorem boolProc_nonneg (n : ℕ) (y t : Bool) : 0 ≤ boolProc n y t := by
  unfold boolProc
  split_ifs <;> positivity

theorem boolProc_le (n : ℕ) (y t : Bool) : boolProc n y t ≤ 1 / (n : ℝ) := by
  unfold boolProc
  split_ifs
  · exact le_rfl
  · positivity

theorem abs_boolProc_sub_le (n : ℕ) (y s t : Bool) :
    |boolProc n y s - boolProc n y t| ≤ 1 / (n : ℝ) := by
  have := boolProc_nonneg n y s
  have := boolProc_nonneg n y t
  have := boolProc_le n y s
  have := boolProc_le n y t
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_boolLind {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => ∑ _i : Fin n, ∫⁻ _y : Bool,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (1 / (n : ℝ))) ∂boolLaw) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually (ge_mem_nhds hη)] with n hn
  have : {x : ℝ | η < x}.indicator id (1 / (n : ℝ)) = 0 :=
    Set.indicator_of_notMem (fun h => absurd hn (not_le.2 h)) _
  simp only [this, ENNReal.ofReal_zero, lintegral_zero, Finset.sum_const_zero]

theorem weak_const_le {n : ℕ} {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (x ^ 2) * ∑ _i : Fin n, boolLaw {_y | x < 1 / (n : ℝ)} ≤ 1 := by
  by_cases h : x < 1 / (n : ℝ)
  · have hn : 0 < (n : ℝ) := by
      by_contra h0
      have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg n)
      rw [this, div_zero] at h
      linarith
    rw [show {_y : Bool | x < 1 / (n : ℝ)} = univ from Set.eq_univ_of_forall fun _ => h]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one]
    have hx2 : x ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := pow_le_pow_left₀ hx.le h.le 2
    calc x ^ 2 * n ≤ (1 / (n : ℝ)) ^ 2 * n := by gcongr
      _ ≤ 1 := by
          rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
          have : (1 : ℝ) ≤ n := by
            have : (1 : ℕ) ≤ n := by exact_mod_cast hn
            exact_mod_cast this
          nlinarith
  · rw [show {_y : Bool | x < 1 / (n : ℝ)} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ hy => h hy]
    simp

theorem boolLabel_nested (j : ℕ) (s t : Bool) (h : boolLabel (j + 1) s = boolLabel (j + 1) t) :
    boolLabel j s = boolLabel j t := by
  rcases j with _ | j
  · simp [boolLabel]
  · simpa [boolLabel] using h

theorem eq_of_boolLabel {j : ℕ} (hj : j ≠ 0) {s t : Bool} (h : boolLabel j s = boolLabel j t) :
    s = t := by
  cases s <;> cases t <;> simp_all [boolLabel]

theorem boolLabel_card (j : ℕ) :
    ((range (boolLabel j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1) := by
  rcases j with _ | j
  · have : range (boolLabel 0) = {0} := by
      ext l
      simp [boolLabel]
    rw [this, Set.encard_singleton]
    have := Real.exp_one_gt_d9
    simp only [pow_zero, ENat.toENNReal_one]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have h2 : (range (boolLabel (j + 1))).encard ≤ 2 := by
      calc (range (boolLabel (j + 1))).encard ≤ (univ : Set Bool).encard :=
            Set.encard_le_encard (subset_univ _) |>.trans' (by
              rw [← Set.image_univ]; exact Set.encard_image_le _ _)
        _ = 2 := by
            rw [show (univ : Set Bool) = {false, true} by ext b; cases b <;> simp]
            exact Set.encard_pair (by decide)
    have h2' : ((range (boolLabel (j + 1))).encard : ℝ≥0∞) ≤ 2 := by exact_mod_cast h2
    refine h2'.trans ?_
    have h1 : (2 : ℝ) ^ (j + 1) + 1 ≤ Real.exp (2 ^ (j + 1)) := Real.add_one_le_exp _
    have h3 : (2 : ℝ) ≤ 2 ^ (j + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Non-vacuity of the partition form of Theorem 2.11.11** (`partitionCondition_of_weakBracket`):
on `T = Bool` with one set at level `0` and singletons from level `1` on, radii
`r_j = 2 · 2^{−j}`, `mₙ = n` and `Z_{ni}(y, t) = 1{t ∧ y}/n` with `y` uniform on `Bool`, all
hypotheses hold (the oscillation majorant is `1/n` at level `0` and `0` at the singleton levels).
The index set is finite, so the conclusion is an instance rather than an application. -/
theorem partitionCondition_bool_example :
    PartitionCondition (fun n => Measure.pi fun _ : Fin n => boolLaw) boolSum atTop := by
  have hr : ∀ j (t : Bool), 0 < 2 * ((0 : ℝ) + (1 / 2) ^ j) := fun j t => by positivity
  refine partitionCondition_of_weakBracket (𝒳 := fun _ => Bool) (m := fun n => n)
    (P := fun _ _ => boolLaw) (Z := fun n _ y t => boolProc n y t)
    (fun n i t => measurable_of_countable _) (fun n x t => rfl) (fun n _ _ => 1 / (n : ℝ))
    (fun n i => measurable_const) (Eventually.of_forall fun n i => integrable_const _)
    (fun n i y t => by rw [abs_of_nonneg (boolProc_nonneg _ _ _)]; exact boolProc_le _ _ _)
    (fun η hη => tendsto_boolLind hη) boolLabel boolLabel_nested boolLabel_card
    (fun j _ => 2 * ((0 : ℝ) + (1 / 2) ^ j)) hr (fun j s t _ => rfl)
    (tail_radii_of_tail (Δ := fun (_ : ℕ) (_ : Bool) => (0 : ℝ)) (fun _ _ => le_rfl)
      (fun η hη => ⟨0, fun t q => by simpa using hη.le⟩)) (fun n j s t hst => ?_)
    (fun n j t => ?_)
  · rcases j with _ | j
    · calc ∑ _i : Fin n, ∫⁻ y, ‖boolProc n y s - boolProc n y t‖ₑ ^ 2 ∂boolLaw
          ≤ ∑ _i : Fin n, ENNReal.ofReal ((1 / (n : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine (lintegral_mono fun y => ?_).trans (by rw [lintegral_const, measure_univ,
              mul_one])
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal
              (pow_le_pow_left₀ (abs_nonneg _) (abs_boolProc_sub_le n y s t) 2)
        _ = ENNReal.ofReal (n * (1 / (n : ℝ)) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal ((2 * ((0 : ℝ) + (1 / 2) ^ 0)) ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rcases Nat.eq_zero_or_pos n with h0 | hpos
            · simp [h0]
            · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
              rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
              nlinarith
    · have := eq_of_boolLabel (Nat.succ_ne_zero j) hst
      subst this
      simp
  · rcases j with _ | j
    · refine ⟨fun _ _ => 1 / (n : ℝ), fun i => measurable_const,
        fun i y s _ => abs_boolProc_sub_le n y s t, fun x hx => ?_⟩
      refine (weak_const_le hx).trans ?_
      norm_num
    · refine ⟨fun _ _ => 0, fun i => measurable_const, fun i y s hst => ?_, fun x hx => ?_⟩
      · have := eq_of_boolLabel (Nat.succ_ne_zero j) hst
        subst this
        simp
      · have : {_y : Bool | x < (0 : ℝ)} = ∅ := by
          ext y; simp [hx.le]
        simp [this]

/-- The centred sums of the example on `Unit`. -/
noncomputable def unitSum (n : ℕ) (x : Fin n → Bool) : LInf Unit :=
  ⟨fun _ => ∑ i : Fin n, (boolProc n (x i) true - ∫ y, boolProc n y true ∂boolLaw),
    memℓp_infty (Set.finite_range _).bddAbove⟩

/-- The Dirac measure on `Unit` satisfies the continuity condition (2.11.22). -/
theorem tendsto_majorizing_dirac_unit :
    Tendsto (fun δ : ℝ => ⨆ t : Unit, ∫⁻ ε in Ioo 0 δ, mmIntegrand (Measure.dirac ()) t ε)
      (𝓝[>] 0) (𝓝 0) := by
  have hc : youngInv (psiExp 2) 1 ≠ ⊤ := by
    rw [youngInv_psiExp (by norm_num) ENNReal.one_ne_top]
    exact ENNReal.ofReal_ne_top
  have heq : ∀ δ : ℝ, (⨆ t : Unit, ∫⁻ ε in Ioo 0 δ, mmIntegrand (Measure.dirac ()) t ε) =
      youngInv (psiExp 2) 1 * ENNReal.ofReal δ := by
    intro δ
    have hpt : ∀ ε, mmIntegrand (Measure.dirac ()) () ε = youngInv (psiExp 2) 1 := by
      intro ε
      unfold mmIntegrand
      rw [Measure.dirac_apply_of_mem (by simp), inv_one]
    simp only [ciSup_unique, hpt, setLIntegral_const, Real.volume_Ioo, sub_zero]
  simp only [heq]
  have h0 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using ENNReal.Tendsto.const_mul h0 (Or.inr hc)

/-- **Non-vacuity of the majorizing-measure form of Theorem 2.11.11**
(`partitionCondition_of_majorizing`): on `T = Unit` with `μ` the Dirac measure, `mₙ = n` and
`Z_{ni}(y) = 1{y}/n` with `y` uniform on `Bool`, all hypotheses hold. The index set is a single
point, so the conclusion is an instance rather than an application. -/
theorem partitionCondition_unit_example :
    PartitionCondition (fun n => Measure.pi fun _ : Fin n => boolLaw) unitSum atTop :=
  partitionCondition_of_majorizing (𝒳 := fun _ => Bool) (m := fun n => n)
    (P := fun _ _ => boolLaw) (Z := fun n _ y _ => boolProc n y true)
    (fun n i t => measurable_of_countable _) (fun n x t => rfl) (fun n _ _ => 1 / (n : ℝ))
    (fun n i => measurable_const) (Eventually.of_forall fun n i => integrable_const _)
    (fun n i y t => by rw [abs_of_nonneg (boolProc_nonneg _ _ _)]; exact boolProc_le _ _ _)
    (fun η hη => tendsto_boolLind hη) (Measure.dirac ()) tendsto_majorizing_dirac_unit
    (fun n s t => by simp) (fun n t r ε _ _ => ⟨fun _ _ => 0, fun i => measurable_const,
      fun i y f g _ _ => by simp, fun x hx => by
        have : {_y : Bool | x < (0 : ℝ)} = ∅ := by ext y; simp [hx.le]
        simp [this]⟩)

end Examples

end EmpiricalProcess
