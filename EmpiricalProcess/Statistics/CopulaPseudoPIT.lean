/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CopulaLimitPIT
import EmpiricalProcess.Statistics.CopulaSklar

/-!
# The empirical pseudo copula of the probability integral transforms

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.4, Example 3.10.31 (p. 538), second route to the limit of the empirical copula: "we may
first reduce the observations `(X_i, Y_i)` by the probability integral transformation to the
pairs `U_i = F(X_i)` and `V_i = G(Y_i)`, and next apply the lemma to the empirical distribution
of the sample `(U_1, V_1), …, (U_n, V_n)` from `C`. The empirical pseudo copula of the latter
variables can be seen to be identical to `ℂ_n`." This file proves that identity, in any finite
dimension.

The empirical copula `ℂ_n = φ(ℍ_n)` of a sample is written, as in
`Statistics/CopulaMapPiEmpirical.lean`, as
`copulaMapPi (X := fun _ => EReal) (erealCdfPi (empiricalMeasure x))`.

## Main declarations

* `le_ordQuantile_iff_forall_lt`: `a ≤ B⁻¹(u)` iff `B t < u` for every `t < a`.
* `coe_le_ordQuantile_empiricalMeasure_iff`: a sample value `x_{k,i}` lies below the empirical
  marginal quantile `𝔽_{n,i}⁻¹(u)` iff the fraction of sample values strictly below it is `< u`.
* `copulaMapPi_erealCdfPi_empiricalMeasure_eq_of_lt_iff`: **the empirical copula depends only on
  the coordinatewise ranks**: two samples of the same size with the same strict comparisons
  `x_{k,i} < x_{l,i}` in every coordinate have the same empirical copula on `(0, 1)^ι`.
  `copulaMapPi_erealCdfPi_empiricalMeasure_comp_eq`: invariance under strictly increasing
  transformations of the coordinates.
* `ae_lt_iff_copulaPIT_lt`: on the canonical i.i.d. sample from `P`, almost surely the
  probability integral transform `F_i` preserves and reflects the strict order of the `i`-th
  coordinates of all observations.
* **`ae_empiricalCopulaPi_copulaPIT_eq`**: almost surely, for every `n ≥ 1`, the empirical copula
  of `F(X_1), …, F(X_n)` (with `F = copulaPIT P`) equals the empirical copula `ℂ_n` of
  `X_1, …, X_n`.
* `map_canonLaw_copulaPIT`: the transformed sequence is the canonical i.i.d. sample from the law
  `C = P.map (copulaPIT P)` of the transforms.

## Deviations

* The book's example is bivariate; here the dimension is any finite index type `ι`.
* The book assumes continuous marginals. The identity holds for every law `P` on `ℝ^ι`: almost
  surely no two observations are separated only by a flat stretch of `F_i`, since a law puts no
  mass on a flat of its distribution function to the right of a point
  (`measure_setOf_lt_cdf_le_eq_zero`), and ties are preserved by any function. Hence no
  atomlessness hypothesis is made. (For atomic marginals the law of the transforms is not a
  copula, but the identity of the two empirical copulas still holds.)
* The probability integral transform uses the marginal distribution functions of `P` on real
  points, `F_i(t) = erealMargCdf P i t = P(u_i ≤ t)` (`copulaPIT`), and `C` is the law
  `P.map (copulaPIT P)`.
* The statement is almost sure on the canonical sample `(canonLaw P, ω)`, with one null set for
  all `n` simultaneously. It is restricted to `n ≥ 1`: `empiricalMeasureOr` sets `ℙ_0 = P`, and
  at `n = 0` the two sides are the copula maps of `C` and of `P`.
* Applying Lemma 3.10.30 to the transformed sample (the delta method along this route) is not
  repeated here; the end-to-end result is `weakConv_empiricalCopulaPi`
  (`Statistics/CopulaMapPiEmpirical.lean`), and the limit in the transform scale is
  `weakConv_empiricalCopulaPi_gaussian_pit` (`Statistics/CopulaLimitPIT.lean`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Function

/-! ### The empirical copula depends only on the coordinatewise ranks -/

section RankInvariance

variable {ι : Type*}

/-- The left-continuous quantile on `ℝ̄` lies above `a` iff `B < u` strictly below `a`. -/
theorem le_ordQuantile_iff_forall_lt {B : EReal → ℝ} {a : EReal} {u : ℝ} :
    a ≤ ordQuantile B u ↔ ∀ t, t < a → B t < u := by
  unfold ordQuantile
  rw [le_sInf_iff]
  constructor
  · intro h t ht
    by_contra hle
    exact absurd (h t (not_lt.1 hle)) (not_le.2 ht)
  · intro h t ht
    by_contra hlt
    exact absurd ht (not_le.2 (h t (not_le.1 hlt)))

private theorem measureReal_empiricalMeasure_eq_sum_pseudo {n : ℕ} (x : Fin n → ι → ℝ)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    (empiricalMeasure x).real S = (n : ℝ)⁻¹ * ∑ k, S.indicator 1 (x k) := by
  rw [← integral_indicator_one hS, integral_empiricalMeasure x (measurable_one.indicator hS)]

private theorem measureReal_empiricalMeasure_le_pseudo {n : ℕ} (x : Fin n → ι → ℝ)
    {S T : Set (ι → ℝ)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : ∀ k, x k ∈ S → x k ∈ T) :
    (empiricalMeasure x).real S ≤ (empiricalMeasure x).real T := by
  rw [measureReal_empiricalMeasure_eq_sum_pseudo x hS,
    measureReal_empiricalMeasure_eq_sum_pseudo x hT]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  by_cases hk : x k ∈ S
  · simp only [indicator_of_mem hk, indicator_of_mem (h k hk), le_refl]
  · rw [indicator_of_notMem hk]
    exact indicator_nonneg (fun _ _ => by simp) _

private theorem measureReal_empiricalMeasure_congr_pseudo {n : ℕ} (x y : Fin n → ι → ℝ)
    {S T : Set (ι → ℝ)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : ∀ k, x k ∈ S ↔ y k ∈ T) :
    (empiricalMeasure x).real S = (empiricalMeasure y).real T := by
  rw [measureReal_empiricalMeasure_eq_sum_pseudo x hS,
    measureReal_empiricalMeasure_eq_sum_pseudo y hT]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : x k ∈ S
  · simp only [indicator_of_mem hk, indicator_of_mem ((h k).1 hk), Pi.one_apply]
  · rw [indicator_of_notMem hk, indicator_of_notMem fun h' => hk ((h k).2 h')]

/-- **The empirical marginal quantile in terms of ranks**: a sample value `x_{k,i}` lies below
the empirical quantile `𝔽_{n,i}⁻¹(u)` iff the fraction of sample values strictly below `x_{k,i}`
in coordinate `i` is `< u`. -/
theorem coe_le_ordQuantile_empiricalMeasure_iff {n : ℕ} (x : Fin n → ι → ℝ) (i : ι)
    (k : Fin n) (u : ℝ) :
    ((x k i : ℝ) : EReal) ≤ ordQuantile (erealMargCdf (empiricalMeasure x) i) u ↔
      (empiricalMeasure x).real {v | v i < x k i} < u := by
  have hlt : MeasurableSet {v : ι → ℝ | v i < x k i} :=
    measurableSet_lt (measurable_pi_apply i) measurable_const
  have hle : ∀ t : EReal, MeasurableSet {v : ι → ℝ | (v i : EReal) ≤ t} := fun t =>
    measurableSet_le (measurable_coe_real_ereal.comp (measurable_pi_apply i)) measurable_const
  rw [le_ordQuantile_iff_forall_lt]
  constructor
  · intro h
    set t : EReal :=
      (Finset.univ.filter fun l => x l i < x k i).sup fun l => ((x l i : ℝ) : EReal) with ht_def
    have ht : t < (x k i : EReal) := by
      refine (Finset.sup_lt_iff (EReal.bot_lt_coe _)).2 fun l hl => ?_
      exact EReal.coe_lt_coe_iff.2 (Finset.mem_filter.1 hl).2
    refine lt_of_le_of_lt
      (measureReal_empiricalMeasure_le_pseudo x hlt (hle t) fun l hl => ?_) (h t ht)
    exact Finset.le_sup (f := fun l => ((x l i : ℝ) : EReal))
      (Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩)
  · intro h t ht
    refine lt_of_le_of_lt
      (measureReal_empiricalMeasure_le_pseudo x (hle t) hlt fun l hl => ?_) h
    exact EReal.coe_lt_coe_iff.1 (lt_of_le_of_lt hl ht)

variable [Fintype ι] [DecidableEq ι]

/-- **The empirical copula depends only on the coordinatewise ranks** (the mechanism behind
Example 3.10.31, p. 538): if two samples `x_1, …, x_n` and `y_1, …, y_n` in `ℝ^ι` have the same
strict comparisons `x_{k,i} < x_{l,i} ↔ y_{k,i} < y_{l,i}` in every coordinate, their empirical
copulas `ℍ_n(𝔽_{n1}⁻¹(u_1), …, 𝔽_{nd}⁻¹(u_d))` coincide on `(0, 1)^ι`. -/
theorem copulaMapPi_erealCdfPi_empiricalMeasure_eq_of_lt_iff {n : ℕ} (x y : Fin n → ι → ℝ)
    (h : ∀ i k l, x k i < x l i ↔ y k i < y l i) :
    copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi (empiricalMeasure x)) =
      copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi (empiricalMeasure y)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [empiricalMeasure_zero, empiricalMeasure_zero]
  have := isProbabilityMeasure_empiricalMeasure x hn
  have := isProbabilityMeasure_empiricalMeasure y hn
  refine lp.ext (funext fun z => ?_)
  rw [copulaMapPi_erealCdfPi_apply, copulaMapPi_erealCdfPi_apply]
  refine measureReal_empiricalMeasure_congr_pseudo x y (measurableSet_erealOrthant _)
    (measurableSet_erealOrthant _) fun k => ?_
  simp only [erealOrthant, mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  rw [coe_le_ordQuantile_empiricalMeasure_iff, coe_le_ordQuantile_empiricalMeasure_iff,
    measureReal_empiricalMeasure_congr_pseudo x y
      (measurableSet_lt (measurable_pi_apply i) measurable_const)
      (measurableSet_lt (measurable_pi_apply i) measurable_const) fun l => h i l k]

/-- **Invariance of the empirical copula under strictly increasing transformations of the
coordinates**: `ℂ_n` of `(g_1(x_{k,1}), …, g_d(x_{k,d}))_k` equals `ℂ_n` of `(x_k)_k`. -/
theorem copulaMapPi_erealCdfPi_empiricalMeasure_comp_eq {n : ℕ} (x : Fin n → ι → ℝ)
    {g : ι → ℝ → ℝ} (hg : ∀ i, StrictMono (g i)) :
    copulaMapPi (X := fun _ : ι => EReal)
        (erealCdfPi (empiricalMeasure fun k i => g i (x k i))) =
      copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi (empiricalMeasure x)) :=
  (copulaMapPi_erealCdfPi_empiricalMeasure_eq_of_lt_iff x _
    fun i _ _ => (hg i).lt_iff_lt.symm).symm

end RankInvariance

/-! ### The probability integral transform preserves the ranks almost surely -/

section PseudoPIT

variable {ι : Type*}

private theorem monotone_erealMargCdf_pseudo (P : Measure (ι → ℝ)) [IsFiniteMeasure P]
    (i : ι) : Monotone (erealMargCdf P i) := fun _ _ h =>
  measureReal_mono fun _ hu => le_trans hu h

private theorem erealMargCdf_coe_eq_cdf_pseudo (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (i : ι) (t : ℝ) : erealMargCdf P i (t : EReal) = cdf (P.map fun x => x i) t := by
  have hs : {x : ι → ℝ | (x i : EReal) ≤ (t : EReal)} = {x | x i ≤ t} := by
    ext x
    simp
  rw [erealMargCdf, hs, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_pi_apply i) measurableSet_Iic]
  rfl

/-- Almost surely, `F_i(q) < F_i(x_i)` for every rational `q < x_i`: `P` puts no mass on a flat
of `F_i` to the right of a point. -/
private theorem ae_erealMargCdf_rat_lt [Countable ι] (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] :
    ∀ᵐ x ∂P, ∀ i (q : ℚ), (q : ℝ) < x i →
      erealMargCdf P i ((q : ℝ) : EReal) < erealMargCdf P i (x i) := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun q => ?_
  have h0 := measure_setOf_lt_cdf_le_eq_zero (P.map fun x : ι → ℝ => x i) (q : ℝ)
  have h1 : ∀ᵐ z ∂(P.map fun x : ι → ℝ => x i), (q : ℝ) < z →
      cdf (P.map fun x : ι → ℝ => x i) q < cdf (P.map fun x : ι → ℝ => x i) z := by
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) h0
    simp only [mem_ofPred_eq, not_imp, not_lt] at hz ⊢
    exact hz
  filter_upwards [ae_of_ae_map (measurable_pi_apply i).aemeasurable h1] with x hx hq
  rw [erealMargCdf_coe_eq_cdf_pseudo, erealMargCdf_coe_eq_cdf_pseudo]
  exact hx hq

/-- **The probability integral transform preserves the ranks almost surely** (Example 3.10.31,
p. 538): on the canonical i.i.d. sample from any law `P` on `ℝ^ι`, almost surely
`X_{k,i} < X_{l,i} ↔ F_i(X_{k,i}) < F_i(X_{l,i})` for all coordinates `i` and indices `k, l`.
No continuity of the marginals is needed. -/
theorem ae_lt_iff_copulaPIT_lt [Countable ι] (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂canonLaw P, ∀ i (k l : ℕ),
      ω k i < ω l i ↔ copulaPIT P (ω k) i < copulaPIT P (ω l) i := by
  have hgood : ∀ᵐ ω ∂canonLaw P, ∀ k : ℕ, ∀ i (q : ℚ), (q : ℝ) < ω k i →
      erealMargCdf P i ((q : ℝ) : EReal) < erealMargCdf P i (ω k i) := by
    refine ae_all_iff.2 fun k => ?_
    have h : ∀ᵐ x ∂(canonLaw P).map (canonSample k), ∀ i (q : ℚ), (q : ℝ) < x i →
        erealMargCdf P i ((q : ℝ) : EReal) < erealMargCdf P i (x i) := by
      rw [map_canonSample]
      exact ae_erealMargCdf_rat_lt P
    exact ae_of_ae_map (measurable_canonSample k).aemeasurable h
  filter_upwards [hgood] with ω hω i k l
  have hmono := monotone_erealMargCdf_pseudo P i
  simp only [copulaPIT]
  constructor
  · intro hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact lt_of_le_of_lt (hmono (EReal.coe_le_coe_iff.2 hq1.le)) (hω l i q hq2)
  · intro hlt
    by_contra hle
    exact absurd hlt (not_lt.2 (hmono (EReal.coe_le_coe_iff.2 (not_lt.1 hle))))

/-- The transformed sequence `(F(X_k))_k` is the canonical i.i.d. sample from the law
`C = P.map (copulaPIT P)` of the transforms (the "sample from `C`" of p. 538). -/
theorem map_canonLaw_copulaPIT (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] :
    (canonLaw P).map (fun ω k => copulaPIT P (ω k)) = canonLaw (P.map (copulaPIT P)) :=
  Measure.infinitePi_map_pi (μ := fun _ : ℕ => P) fun _ => measurable_copulaPIT P

/-- **The empirical pseudo copula of the transforms is `ℂ_n`** (vdV&W (2023), Example 3.10.31,
p. 538): for any law `P` on `ℝ^ι`, almost surely on the canonical i.i.d. sample, for every
`n ≥ 1` the empirical copula of `F(X_1), …, F(X_n)`, with `F = copulaPIT P` the probability
integral transform, equals the empirical copula `ℂ_n` of `X_1, …, X_n`. -/
theorem ae_empiricalCopulaPi_copulaPIT_eq [Fintype ι] [DecidableEq ι] (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂canonLaw P, ∀ n, 0 < n →
      copulaMapPi (X := fun _ : ι => EReal)
          (erealCdfPi (empiricalMeasureOr (P.map (copulaPIT P)) n fun k => copulaPIT P (ω k))) =
        copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi (empiricalMeasureOr P n ω)) := by
  filter_upwards [ae_lt_iff_copulaPIT_lt P] with ω hω n hn
  simp only [empiricalMeasureOr, hn, ↓reduceIte]
  exact (copulaMapPi_erealCdfPi_empiricalMeasure_eq_of_lt_iff _ _ fun i k l => hω i k l).symm

end PseudoPIT

end EmpiricalProcess
