/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethodExamplesCov

/-!
# The stopped Kaplan–Meier estimator and the laws of the trimming limits

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
Example 3.10.33 (Kaplan–Meier, p. 540), Lemma 3.10.34 and Example 3.10.35 (multivariate trimming,
pp. 540–543) and the trimmed mean of p. 543, continuing `Statistics/DeltaMethodExamplesCLT.lean`
and `Statistics/DeltaMethodExamplesCov.lean`.

## Main declarations

* **The stopped Kaplan–Meier estimator** (Example 3.10.33). `kaplanMeierMap_censEmpPair`: for
  every sample `(Z_i, Δ_i)` (ties allowed, also between deaths and censorings),
  `φ(−Λ(H_n^{uc}, H̄_n))` of the empirical pair stopped at `τ` is
  `∏_s (1 − d(s)/r(s))` over the distinct uncensored times `s ≤ t ∧ τ`, with
  `d(s) = #{i : Δ_i = 1, Z_i = s}` and `r(s) = #{i : Z_i ≥ s}`.
  `kaplanMeierMap_censEmpPair_eq_stop`: it equals the unstopped estimator
  `φ(−Λ̂_n)` at `t ∧ τ`; `censEmpPair_eq_of_lt` (stopping beyond the last observation does
  nothing); it uses `empSubdistLInf_eq_pureJump` (`Statistics/ProductLimit.lean`).
* **Linear images of the half-space limit** (the input of Example 3.10.35).
  `sqrt_smul_halfSpaceCdf_empMeasureOr_sub` (`√n(ℙ_n − P) = n^{−1/2} Σ_i (δ_{X_i} − P)` in
  `ℓ^∞(ℋ)`), `halfSpaceProb_dirac`, `halfSpaceCdf_dirac_sub_apply`,
  `norm_halfSpaceCdf_dirac_sub_le`, and **`map_eq_multivariateGaussian_of_halfSpaceEmp`**: for a
  continuous linear `Λ : ℓ^∞(ℋ) → ℝ^k` whose influence function `x ↦ Λ(δ_x − P)` has measurable,
  centered coordinates, `L ∘ Λ⁻¹ = N(0, Cov(Λ(δ_X − P)))`.
* **Trimming** (Lemma 3.10.34, Example 3.10.35). `trimInfl` (the influence function
  `ψ_u(x) = φ'_P(δ_x − P)(u) = −(1{x ∈ H_P(u)} − P(H_P(u)))/d(u)`,
  `d(u) = V(u)'u · p(R(u)V(u)'u; V(u))`; `trimDeriv_halfSpaceCdf_dirac_sub`),
  `integral_trimInfl`, `covariance_trimInfl`
  (`cov(ψ_u, ψ_w) = (P(H_P(u) ∩ H_P(w)) − P(H_P(u))P(H_P(w)))/(d(u)d(w))`, through
  `covariance_indicator_one`), `TrimmingHyp.halfSpaceProb_level` (`P(H_P(u)) = 1 − α`),
  `TrimmingHyp.covariance_trimInfl` (the book's form, p. 543:
  `(P(H_P(u) ∩ H_P(w)) − (1 − α)²)/(d(u)d(w))`), `map_trimDeriv_coordVec_eq_gaussian` (for any
  weak limit `L` of the input) and **`weakConv_trimMap_empirical_marginals`**: the marginals of
  the limit `φ'_P(𝔾)` of `√n(R_{ℙ_n} − R_P)` are `N(0, (cov(ψ_{u_j}, ψ_{u_l}))_{jl})`.
* **The trimmed mean** (p. 543). `trimMeanInfl` (`IF(x) = T'_P(δ_x − P)`),
  `TrimmingHyp.trimMeanInfl_eq` (explicitly,
  `IF(x) = λ(K_P)⁻¹ ∫ ψ_u(x) R_P(u)^{d−1}(R_P(u)u − T(P)) dσ(u)`),
  `TrimmingHyp.measurable_trimInfl_prod`, `TrimmingHyp.stronglyMeasurable_trimMeanInfl`,
  `TrimmingHyp.integrable_trimMeanInfl`, `TrimmingHyp.integral_trimMeanInfl` (`P IF = 0`),
  `map_trimMeanDeriv_inner_eq_gaussian` (for any weak limit `L` of the input), and
  **`weakConv_trimmedMean_empirical_gaussian`**: the limit of `√n(T(ℙ_n) − T(P))` has, for all
  `a_1, …, a_k ∈ E`, `(a_j'Z)_j ∼ N(0, (cov(a_j'IF(X), a_l'IF(X)))_{jl})`; with an orthonormal
  basis this is `Z ∼ N(0, Cov(IF(X)))`.
* Non-vacuity: `kmTieSample` (observations `1, 1, 1⁺, 2`, one tied censoring) with
  `Ŝ_4(1) = 1 − 2/4` (`kaplanMeierMap_censEmpPair_kmTieSample`); for the uniform law on
  `[−1/2, 1/2]` with `α = 1/4` (`trimExample_hyp`): `trimExample_trimInfl`
  (`ψ_u(x) = 3/4 − 1{ux ≤ 1/4}`), `trimExample_trimMeanInfl`
  (`IF(x) = (1{x ≥ −1/4} − 1{x ≤ 1/4})/2`, which agrees `P`-a.e. with the influence function
  of the midpoint of the quartiles), and instances of both limit theorems.

## Method

The laws are identified as in `Statistics/DeltaMethodExamplesCov.lean`: the derivative, applied
to `√n(ℙ_n − P) = n^{−1/2} Σ_i (δ_{X_i} − P)`, is by linearity exactly a normalized sum of i.i.d.
centered influence values, so the multivariate central limit theorem and
`map_eq_of_weakConv_of_linearOn` (uniqueness of weak limits through a continuous linear map)
give the law of the image of the Brownian-bridge limit. For the trimmed mean the derivative
`Ψ'_{R_P}` is a Hahn–Banach extension known by its integral formula only on measurable
directions; `u ↦ φ'_P(δ_x − P)(u)` is measurable because `(x, u) ↦ 1{V(u)'x ≤ R(u)V(u)'u}` is
the indicator of a closed set and `u ↦ P(H_P(u))` is a measurable section measure, so the
formula applies, and Fubini on `P ⊗ σ` gives `P IF = 0`. The Kaplan–Meier identity applies the
pure-jump product-limit formula `kaplanMeierMap_eq_prod` to the stopped empirical
subdistribution function, whose jumps are at the uncensored times `≤ τ`.

## Deviations and generality

* Kaplan–Meier: no hypothesis on the sample; the classical product-limit form with ties
  (`d(s)` deaths among `r(s)` at risk) is proved, rather than the book's form for distinct
  observation times.
* Trimming: the book states the covariance on p. 543,
  `(P(H_P(u) ∩ H_P(v)) − (1 − α)²)/(g(u)g(v))`. `covariance_trimInfl` gives it for any `P`
  with `P(H_P(u))P(H_P(w))` in place of `(1 − α)²`; under `TrimmingHyp`, `P(H_P(u)) = 1 − α`
  (`TrimmingHyp.halfSpaceProb_level`) and `TrimmingHyp.covariance_trimInfl` is the book's
  form. The marginals are stated for finitely many directions; the
  identification of the limit as a process in `ℓ^∞(S^{d−1})` is not formalized. For the trimmed
  mean the joint law is stated through finitely many linear functionals `a_j'Z` (Cramér–Wold
  form), since the library's Gaussian laws live on `ℝ^k`; this file uses the covariance
  interface `Cov(IF(X))`. Its double-integral reduction and empirical consumer are in
  `Statistics/TrimmedMeanCovariance.lean` and `Statistics/TrimmedMeanCovarianceLimit.lean`.
* `E` is any nontrivial finite-dimensional real inner product space and `λ` any additive Haar
  measure, as in `Statistics/TrimmedMean.lean`.
* Half-spaces are closed, `H(v, r) = {x : v'x ≤ r}` (as in `Statistics/TrimmingMap.lean`), so
  influence functions involve `1{v'x ≤ r}`; at the boundary hyperplanes (which are `P`-null
  under `TrimmingHyp`, `TrimmingHyp.measure_hyperplane`) they may differ from versions with
  open half-spaces.
* In `map_eq_multivariateGaussian_of_halfSpaceEmp` the centring hypothesis `P Λ(δ_X − P) = 0`
  is implied by the other hypotheses (a nonzero mean would make `Λ(√n(ℙ_n − P))` diverge); it is
  kept as a hypothesis for convenience, and is discharged in each application.

## Covariance reduction

The double-integral trimmed-mean covariance is derived from the polar influence function
and `covariance_trimInfl` by proper Fubini in `Statistics/TrimmedMeanCovariance.lean`.
`Statistics/TrimmedMeanCovarianceLimit.lean` retains the same empirical Gaussian limit
with every finite covariance entry identified by that integral;
`Statistics/TrimmedMeanCovarianceExample.lean` evaluates the uniform example explicitly.

## See also

The variance of the example, `var IF(X) = 1/8`, is `variance_trimExample_trimMeanInfl`
(`Statistics/KaplanMeierFG.lean`). The identification of `φ(−Λ)` with the survival function
under independent censoring is `kaplanMeierMap_censPair_censLaw`
(`Statistics/KaplanMeierSurvival.lean`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function ProbabilityTheory
open scoped Finset

/-! ### The stopped Kaplan–Meier estimator -/

section StoppedKaplanMeier

/-- **The stopped Kaplan–Meier estimator in classical product-limit form** (van der Vaart and
Wellner (2023), Example 3.10.33, p. 540): for every sample `(Z_1, Δ_1), …, (Z_n, Δ_n)` (ties
between uncensored and censored observations allowed), the Kaplan–Meier map of the empirical
pair `(H_n^{uc}, H̄_n)` stopped at `τ` is
`Ŝ_n(t ∧ τ) = ∏_s (1 − d(s)/r(s))`, the product over the distinct uncensored times
`s ≤ t ∧ τ`, with `d(s) = #{i : Δ_i = 1, Z_i = s}` the number of deaths at `s` and
`r(s) = #{i : Z_i ≥ s}` the number at risk. -/
theorem kaplanMeierMap_censEmpPair (τ : ℝ) (n : ℕ) (ω : ℕ → ℝ × Bool) (t : ℝ) :
    kaplanMeierMap (censEmpPair τ n ω) t =
      ∏ s ∈ (Finset.univ.filter fun i : Fin n => (ω i).2 = true ∧ (ω i).1 ≤ min t τ).image
          (fun i : Fin n => (ω i).1),
        (1 - (#{i : Fin n | (ω i).2 = true ∧ (ω i).1 = s} : ℝ) /
          (#{i : Fin n | s ≤ (ω i).1} : ℝ)) := by
  classical
  set Z : Fin n → ℝ := fun i => (ω i).1 with hZ
  set e : Fin n → ℝ := fun i => if (ω i).2 = true ∧ (ω i).1 ≤ τ then 1 else 0 with he
  have hA : ∀ u, (censEmpPair τ n ω).1 u =
      0 + ∑ s ∈ Finset.univ.image Z with s ≤ u, (n : ℝ)⁻¹ * ∑ i with Z i = s, e i := by
    intro u
    rw [← empSubdistLInf_eq_pureJump]
    simp only [censEmpPair, stopLInf_apply, coe_empSubdistLInf]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hZ, he]
    by_cases hd : (ω i).2 = true <;> by_cases hτ' : (ω i).1 ≤ τ <;>
      by_cases hu : (ω i).1 ≤ u <;> simp [hd, hτ', hu]
  have hB2 : ∀ x, (censEmpPair τ n ω).2 x = (n : ℝ)⁻¹ *
      ((Finset.univ.filter fun j : Fin n => min x τ ≤ (ω j).1).card : ℝ) := fun x => by
    simp only [censEmpPair, stopLInf_apply, coe_empAtRiskLInf]
  have hB : ∀ x, |((censEmpPair τ n ω).2 x)⁻¹| ≤ n := fun x => by
    rw [hB2, mul_inv, inv_inv, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg n) (Nat.cast_inv_le_one _)
  have hp : censEmpPair τ n ω = ((censEmpPair τ n ω).1, (censEmpPair τ n ω).2) := rfl
  rw [hp, kaplanMeierMap_eq_prod hA hB t]
  set T := (Finset.univ.filter fun i : Fin n => (ω i).2 = true ∧ (ω i).1 ≤ min t τ).image
    (fun i : Fin n => (ω i).1) with hT
  have hsub : T ⊆ (Finset.univ.image Z).filter (· ≤ t) := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    have hi' : (ω i).2 = true ∧ (ω i).1 ≤ min t τ := (Finset.mem_filter.1 hi).2
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem Z (Finset.mem_univ i),
      (le_min_iff.1 hi'.2).1⟩
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun s hs => ?_
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hs
    have hi₀' : (ω i₀).2 = true ∧ (ω i₀).1 ≤ min t τ := (Finset.mem_filter.1 hi₀).2
    have hsτ : (ω i₀).1 ≤ τ := (le_min_iff.1 hi₀'.2).2
    have hnum : ∑ i with Z i = (ω i₀).1, e i =
        (#{i : Fin n | (ω i).2 = true ∧ (ω i).1 = (ω i₀).1} : ℝ) := by
      rw [Finset.sum_filter, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hZ, he]
      by_cases hz : (ω i).1 = (ω i₀).1
      · by_cases hd : (ω i).2 = true <;> simp [hz, hd, hsτ]
      · simp [hz]
    have hden : (censEmpPair τ n ω).2 (ω i₀).1 =
        (n : ℝ)⁻¹ * (#{i : Fin n | (ω i₀).1 ≤ (ω i).1} : ℝ) := by
      rw [hB2, min_eq_left hsτ]
    have hn : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (Fin.pos i₀).ne')
    rw [hnum, hden, mul_div_mul_left _ _ hn]
  · intro s hs hsT
    have hz : ∑ i with Z i = s, e i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hzi : (ω i).1 = s := (Finset.mem_filter.1 hi).2
      simp only [he]
      split_ifs with h
      · exfalso
        have hst : s ≤ t := (Finset.mem_filter.1 hs).2
        refine hsT ?_
        rw [hT]
        exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, h.1,
          le_min ((le_of_eq hzi).trans hst) h.2⟩, hzi⟩
      · rfl
    rw [hz, mul_zero, zero_div, sub_zero]

/-- Beyond the last observation, stopping does nothing: if every `Z_i < τ`, the stopped
empirical pair is the unstopped pair `(H_n^{uc}, H̄_n)`. -/
theorem censEmpPair_eq_of_lt {τ : ℝ} {n : ℕ} {ω : ℕ → ℝ × Bool}
    (h : ∀ i : Fin n, (ω i).1 < τ) :
    censEmpPair τ n ω = (empSubdistLInf (fun i : Fin n => (ω i).1)
      (fun i => if (ω i).2 then 1 else 0), empAtRiskLInf fun i : Fin n => (ω i).1) := by
  classical
  refine Prod.ext (lp.ext (funext fun u => ?_)) (lp.ext (funext fun u => ?_))
  · simp only [censEmpPair, stopLInf_apply, coe_empSubdistLInf]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (ω i).1 ≤ min u τ ↔ (ω i).1 ≤ u := ⟨fun h' => h'.trans (min_le_left _ _),
      fun h' => le_min h' (h i).le⟩
    simp only [this]
  · simp only [censEmpPair, stopLInf_apply, coe_empAtRiskLInf]
    congr 3
    refine Finset.filter_congr fun i _ => ?_
    rcases le_total u τ with hu | hu
    · rw [min_eq_left hu]
    · rw [min_eq_right hu]
      exact ⟨fun h' => absurd h' (not_le.2 (h i)), fun h' => absurd (hu.trans h')
        (not_le.2 (h i))⟩

/-- **`Ŝ_n` of the stopped pair is the stopped estimator**: the Kaplan–Meier map of the
empirical pair stopped at `τ` equals the classical Kaplan–Meier estimator `φ(−Λ̂_n)` of the
(unstopped) empirical pair evaluated at `t ∧ τ`. -/
theorem kaplanMeierMap_censEmpPair_eq_stop (τ : ℝ) (n : ℕ) (ω : ℕ → ℝ × Bool) (t : ℝ) :
    kaplanMeierMap (censEmpPair τ n ω) t =
      kaplanMeierMap (empSubdistLInf (fun i : Fin n => (ω i).1)
        (fun i => if (ω i).2 then 1 else 0), empAtRiskLInf fun i : Fin n => (ω i).1)
        (min t τ) := by
  set τ' : ℝ := |τ| + ∑ i : Fin n, |(ω i).1| + 1 with hτ'
  have hlt : ∀ i : Fin n, (ω i).1 < τ' := fun i => by
    have h1 : (ω i).1 ≤ ∑ j : Fin n, |(ω j).1| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j : Fin n => |(ω j).1|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    have h2 := abs_nonneg τ
    linarith
  have hττ' : τ ≤ τ' := by
    have h1 := le_abs_self τ
    have h2 : 0 ≤ ∑ i : Fin n, |(ω i).1| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  rw [← censEmpPair_eq_of_lt hlt, kaplanMeierMap_censEmpPair, kaplanMeierMap_censEmpPair,
    min_eq_left ((min_le_right t τ).trans hττ')]

end StoppedKaplanMeier

/-! ### Non-vacuity: a sample with ties -/

section KaplanMeierExample

/-- A sample of size `4` with tied observations at `1` (two deaths, one censored) and a death at
`2`. -/
noncomputable def kmTieSample : ℕ → ℝ × Bool
  | 0 => (1, true)
  | 1 => (1, true)
  | 2 => (1, false)
  | _ => (2, true)

/-- The stopped Kaplan–Meier estimator for `kmTieSample` at `t = 1` (any `τ ≥ 1`): at the tied
time `1` there are `d = 2` deaths among `r = 4` at risk, so `Ŝ_4(1) = 1 − 2/4 = 1/2`. -/
theorem kaplanMeierMap_censEmpPair_kmTieSample {τ : ℝ} (hτ : 1 ≤ τ) :
    kaplanMeierMap (censEmpPair τ 4 kmTieSample) 1 = 1 / 2 := by
  rw [kaplanMeierMap_censEmpPair, min_eq_left hτ]
  have hT : (Finset.univ.filter fun i : Fin 4 =>
      (kmTieSample i).2 = true ∧ (kmTieSample i).1 ≤ 1).image
        (fun i : Fin 4 => (kmTieSample i).1) = {1} := by
    ext x
    rw [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h2 := (Finset.mem_filter.1 hi).2.2
      fin_cases i <;> first | rfl | (norm_num [kmTieSample] at h2)
    · rintro rfl
      exact ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, le_of_eq rfl⟩, rfl⟩
  rw [hT, Finset.prod_singleton, Finset.card_filter, Finset.card_filter, Fin.sum_univ_four,
    Fin.sum_univ_four]
  norm_num [kmTieSample]

end KaplanMeierExample

/-! ### Laws of the trimming limits -/

section TrimmingLaws

open scoped RealInnerProductSpace

/-- The covariance of two indicators: `cov(1_A, 1_B) = P(A ∩ B) − P(A) P(B)`. -/
theorem covariance_indicator_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cov[A.indicator 1, B.indicator 1; P] = P.real (A ∩ B) - P.real A * P.real B := by
  have hmA : MemLp (A.indicator (1 : Ω → ℝ)) 2 P :=
    (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  have hmB : MemLp (B.indicator (1 : Ω → ℝ)) 2 P :=
    (memLp_const (1 : ℝ)).indicator hB.nullMeasurableSet
  rw [covariance_eq_sub hmA hmB, ← inter_indicator_one, integral_indicator_one (hA.inter hB),
    integral_indicator_one hA, integral_indicator_one hB]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option hygiene false in
/-- The unit sphere `S^{d−1}` of `E`, as a type. -/
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

omit [FiniteDimensional ℝ E] in
/-- A point mass on the half-spaces: `δ_x(H(v, r)) = 1{v'x ≤ r}`. -/
theorem halfSpaceProb_dirac (x : E) (q : 𝕊 × ℝ) :
    halfSpaceProb (Measure.dirac x) q = (trimHalfSpace (q.1 : E) q.2).indicator 1 x := by
  unfold halfSpaceProb
  rw [Measure.dirac_apply' _ (isClosed_trimHalfSpace _ _).measurableSet]
  by_cases h : x ∈ trimHalfSpace (q.1 : E) q.2 <;> simp [h]

omit [FiniteDimensional ℝ E] in
/-- The values of `δ_x − P` in `ℓ^∞(ℋ)`. -/
theorem halfSpaceCdf_dirac_sub_apply (μ : Measure E) [IsProbabilityMeasure μ] (x : E)
    (q : 𝕊 × ℝ) :
    (halfSpaceCdf (Measure.dirac x) - halfSpaceCdf μ) q =
      (trimHalfSpace (q.1 : E) q.2).indicator 1 x - halfSpaceProb μ q := by
  rw [FunLike.coe_sub, Pi.sub_apply, coe_halfSpaceCdf, coe_halfSpaceCdf, halfSpaceProb_dirac]

omit [FiniteDimensional ℝ E] in
theorem norm_halfSpaceCdf_dirac_sub_le (μ : Measure E) [IsProbabilityMeasure μ] (x : E) :
    ‖halfSpaceCdf (Measure.dirac x) - halfSpaceCdf μ‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun q => ?_
  rw [halfSpaceCdf_dirac_sub_apply, Real.norm_eq_abs, abs_le]
  have h1 := halfSpaceProb_nonneg μ q
  have h2 := halfSpaceProb_le_one (μ := μ) q
  by_cases h : x ∈ trimHalfSpace (q.1 : E) q.2 <;> simp only [h, indicator_of_mem,
    indicator_of_notMem, not_false_eq_true, Pi.one_apply] <;> constructor <;> linarith

omit [FiniteDimensional ℝ E] in
/-- **The empirical process on the half-spaces is a normalized sum**:
`√n(ℙ_n − P) = n^{−1/2} Σ_{i<n} (δ_{X_i} − P)` in `ℓ^∞(ℋ)`, for `n > 0`. -/
theorem sqrt_smul_halfSpaceCdf_empMeasureOr_sub (μ : Measure E) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (ω : ℕ → E) :
    Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ) =
      (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n,
        (halfSpaceCdf (Measure.dirac (ω i)) - halfSpaceCdf μ) := by
  refine lp.ext (funext fun q => ?_)
  have hH : MeasurableSet (trimHalfSpace (q.1 : E) q.2) :=
    (isClosed_trimHalfSpace _ _).measurableSet
  have he : halfSpaceProb (empMeasureOr μ n ω) q = (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, (trimHalfSpace (q.1 : E) q.2).indicator (1 : E → ℝ) (ω i) := by
    have hP : empMeasureOr μ n ω = empiricalMeasure (fun i : Fin n => ω i) := by
      simp [empMeasureOr, hn]
    rw [halfSpaceProb, hP, ← measureReal_def, ← integral_indicator_one hH,
      integral_empiricalMeasure _ (measurable_one.indicator hH),
      Fin.sum_univ_eq_sum_range (fun i => (trimHalfSpace (q.1 : E) q.2).indicator
        (1 : E → ℝ) (ω i)) n]
  rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply, coe_halfSpaceCdf,
    coe_halfSpaceCdf, he, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [halfSpaceCdf_dirac_sub_apply, smul_eq_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := Real.mul_self_sqrt hn'.le
  have hs0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  field_simp
  linear_combination (∑ i ∈ Finset.range n, (trimHalfSpace (q.1 : E) q.2).indicator
    (1 : E → ℝ) (ω i) - n * halfSpaceProb μ q) * hs

variable [Nontrivial E] (μ : Measure E) [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- **Finite-dimensional laws of linear images of the half-space limit.** Let `L` be the limit
of `√n(ℙ_n − P)` in `ℓ^∞(ℋ)` (`weakConv_halfSpaceEmp`), and `Λ : ℓ^∞(ℋ) → ℝ^k` continuous and
linear. If the coordinates of the influence function `x ↦ Λ(δ_x − P)` are measurable and
`P`-centered, then `L ∘ Λ⁻¹ = N(0, Σ)` with `Σ_{jl} = cov(Λ(δ_X − P)_j, Λ(δ_X − P)_l)`.
(The centring hypothesis `h0` is implied by `hconv` and `hm`, since a nonzero mean would make
`Λ(√n(ℙ_n − P))` diverge; it is kept for convenience and is easy to check in applications.)
Proof: `Λ(√n(ℙ_n − P)) = n^{−1/2} Σ_i Λ(δ_{X_i} − P)`
(`sqrt_smul_halfSpaceCdf_empMeasureOr_sub`), the multivariate central limit theorem and
`map_eq_of_weakConv_of_linearOn`. -/
theorem map_eq_multivariateGaussian_of_halfSpaceEmp {L : Measure (LInf (𝕊 × ℝ))}
    [IsProbabilityMeasure L]
    (hconv : WeakConv (fun _ : ℕ => canonLaw μ)
      (fun n ω => Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ)) atTop L)
    {k : ℕ} (Λ : LInf (𝕊 × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hm : ∀ j, Measurable fun x : E => Λ (halfSpaceCdf (Measure.dirac x) - halfSpaceCdf μ) j)
    (h0 : ∀ j, ∫ x, Λ (halfSpaceCdf (Measure.dirac x) - halfSpaceCdf μ) j ∂μ = 0) :
    L.map Λ = multivariateGaussian 0 (Matrix.of fun j l =>
      cov[fun x => Λ (halfSpaceCdf (Measure.dirac x) - halfSpaceCdf μ) j,
        fun x => Λ (halfSpaceCdf (Measure.dirac x) - halfSpaceCdf μ) l; μ]) := by
  set g : Fin k → E → ℝ := fun j x => Λ (halfSpaceCdf (Measure.dirac x) - halfSpaceCdf μ) j
    with hg
  have hb : ∀ j x, |g j x| ≤ ‖Λ‖ := fun j x => by
    calc |g j x| ≤ ‖Λ (halfSpaceCdf (Measure.dirac x) - halfSpaceCdf μ)‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ j
      _ ≤ ‖Λ‖ * ‖halfSpaceCdf (Measure.dirac x) - halfSpaceCdf μ‖ := Λ.le_opNorm _
      _ ≤ ‖Λ‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_halfSpaceCdf_dirac_sub_le μ x) (norm_nonneg _)
      _ = ‖Λ‖ := mul_one _
  have h2 : ∀ j, MemLp (g j) 2 μ := fun j =>
    MemLp.of_bound (hm j).aestronglyMeasurable ‖Λ‖ (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hb j x)
  have hN := weakConv_empiricalVec (μ := canonLaw μ) (X := canonSample) (f := g)
    (fun i => measurable_canonSample i) hm
    (fun j => memLp_comp_canonSample_zero (h2 j))
    (iIndepFun_canonSample μ) (identDistrib_canonSample μ)
  have hmean : ∀ j, ∫ ω, (g j ∘ canonSample 0) ω ∂(canonLaw μ) = 0 := by
    intro j
    have h := integral_map (μ := canonLaw μ) (measurable_canonSample 0).aemeasurable
      (hm j).aestronglyMeasurable
    rw [map_canonSample] at h
    rw [← h0 j, h]
    rfl
  have hψ := map_eq_of_weakConv_of_linearOn (ψ := ⇑Λ) hconv ⊤ (ae_of_all _ fun _ => trivial)
    ⟨fun x _ y _ => map_add Λ x y, fun c x _ => map_smul Λ c x⟩ Λ.continuous.continuousOn ?_ hN
  · rw [hψ]
    congr 1
    ext j l
    rw [empiricalCovMatrix_canonLaw_apply μ hm j l]
    rfl
  filter_upwards [eventually_gt_atTop 0] with n hn ω
  refine ⟨trivial, ?_⟩
  rw [sqrt_smul_halfSpaceCdf_empMeasureOr_sub μ hn, map_smul, map_sum]
  ext j
  simp only [empiricalVec, hmean, mul_zero, sub_zero, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.toLp_apply]
  rfl

variable {μ} {α ε : ℝ} {V : 𝕊 → 𝕊} {p : 𝕊 → ℝ → ℝ}

variable (μ α V p) in
/-- **The influence function of the trimming map** (Lemma 3.10.34 and Example 3.10.35):
`ψ_u(x) = φ'_P(δ_x − P)(u) = −(1{V(u)'x ≤ R(u)V(u)'u} − P(H_P(u))) /
(V(u)'u · p(R(u)V(u)'u; V(u)))`, with `H_P(u) = H(V(u), R(u)V(u)'u)`
(`trimDeriv_halfSpaceCdf_dirac_sub`). -/
noncomputable def trimInfl (u : 𝕊) (x : E) : ℝ :=
  -((trimHalfSpace (V u : E) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)).indicator 1 x -
      halfSpaceProb μ (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)) /
    (⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u))

omit [Nontrivial E] in
/-- The trimming derivative at `δ_x − P` is the influence function. -/
theorem trimDeriv_halfSpaceCdf_dirac_sub (H : TrimmingHyp μ α ε V p) (x : E) (u : 𝕊) :
    trimDeriv (trimRadius α (halfSpaceProb μ)) V p
        (halfSpaceCdf (Measure.dirac x) - halfSpaceCdf μ) u = trimInfl μ α V p u x := by
  obtain ⟨m, hm, hden⟩ := H.exists_denom_lower
  rw [trimDeriv_apply hm hden, halfSpaceCdf_dirac_sub_apply]
  rfl

omit [FiniteDimensional ℝ E] [Nontrivial E] [IsProbabilityMeasure μ] in
theorem measurable_trimInfl (u : 𝕊) : Measurable (trimInfl μ α V p u) :=
  ((measurable_one.indicator (isClosed_trimHalfSpace _ _).measurableSet).sub_const _).neg.div_const
    _

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- `P ψ_u = 0`. -/
theorem integral_trimInfl (u : 𝕊) : ∫ x, trimInfl μ α V p u x ∂μ = 0 := by
  have hH := (isClosed_trimHalfSpace (V u : E)
    (trimLevel (trimRadius α (halfSpaceProb μ)) V u)).measurableSet
  have hI : Integrable ((trimHalfSpace (V u : E)
      (trimLevel (trimRadius α (halfSpaceProb μ)) V u)).indicator (1 : E → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hH
  simp only [trimInfl]
  rw [integral_div, integral_neg, integral_sub hI (integrable_const _),
    integral_indicator_one hH, integral_const, probReal_univ, one_smul]
  simp [halfSpaceProb, measureReal_def]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- **The covariance of the trimming limit**:
`cov(ψ_u, ψ_w) = (P(H_P(u) ∩ H_P(w)) − P(H_P(u)) P(H_P(w))) / (d(u) d(w))`, with
`d(u) = V(u)'u · p(R(u)V(u)'u; V(u))`, for any `P`. The book states it on p. 543 with `(1 − α)²`
in place of `P(H_P(u)) P(H_P(w))`; under `TrimmingHyp` the two agree
(`TrimmingHyp.covariance_trimInfl`). -/
theorem covariance_trimInfl (u w : 𝕊) :
    cov[trimInfl μ α V p u, trimInfl μ α V p w; μ] =
      (μ.real (trimHalfSpace (V u : E) (trimLevel (trimRadius α (halfSpaceProb μ)) V u) ∩
          trimHalfSpace (V w : E) (trimLevel (trimRadius α (halfSpaceProb μ)) V w)) -
        μ.real (trimHalfSpace (V u : E) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)) *
          μ.real (trimHalfSpace (V w : E) (trimLevel (trimRadius α (halfSpaceProb μ)) V w))) /
      ((⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)) *
        (⟪(V w : E), (w : E)⟫ * p (V w) (trimLevel (trimRadius α (halfSpaceProb μ)) V w))) := by
  set R := trimRadius α (halfSpaceProb μ)
  set A := trimHalfSpace (V u : E) (trimLevel R V u)
  set B := trimHalfSpace (V w : E) (trimLevel R V w)
  have hA : MeasurableSet A := (isClosed_trimHalfSpace _ _).measurableSet
  have hB : MeasurableSet B := (isClosed_trimHalfSpace _ _).measurableSet
  set du := ⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel R V u)
  set dw := ⟪(V w : E), (w : E)⟫ * p (V w) (trimLevel R V w)
  have eu : trimInfl μ α V p u = fun x => (-du⁻¹) * (A.indicator 1 x - μ.real A) := by
    funext x; simp only [trimInfl, halfSpaceProb, measureReal_def]; ring
  have ew : trimInfl μ α V p w = fun x => (-dw⁻¹) * (B.indicator 1 x - μ.real B) := by
    funext x; simp only [trimInfl, halfSpaceProb, measureReal_def]; ring
  have hIA : Integrable (A.indicator (1 : E → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hA
  have hIB : Integrable (B.indicator (1 : E → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hB
  rw [eu, ew, covariance_const_mul_left, covariance_const_mul_right,
    covariance_sub_const_left hIA, covariance_sub_const_right hIB,
    covariance_indicator_one hA hB]
  field_simp

omit [Nontrivial E] in
/-- **`P(H_P(u)) = 1 − α`** under the hypotheses of Lemma 3.10.34: every half-space `H(V(u), r)`
with `r < R(u)V(u)'u` has mass `< 1 − α` (otherwise it would contain `K_P ∋ R(u)u`), and
`r ↦ P(H(V(u), r))` is left-continuous at the level by the slope condition, while
`P(H_P(u)) ≥ 1 − α` is `TrimmingHyp.level_mem`. -/
theorem TrimmingHyp.halfSpaceProb_level (H : TrimmingHyp μ α ε V p) (u : 𝕊) :
    halfSpaceProb μ (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u) = 1 - α := by
  set z := trimLevel (trimRadius α (halfSpaceProb μ)) V u with hz
  have hlt : ∀ r < z, halfSpaceProb μ (V u, r) < 1 - α := by
    intro r hr
    by_contra hge
    push Not at hge
    have h := inner_le_of_mem_trimRegion (trimRadius_smul_mem H.zero_mem (H.ne u)) hge
    rw [real_inner_smul_right] at h
    have : z ≤ r := by rw [hz, trimLevel]; exact h
    linarith
  refine le_antisymm ?_ (H.level_mem u)
  by_contra hgt
  push Not at hgt
  set c := p (V u) z
  set g := halfSpaceProb μ (V u, z) - (1 - α) with hg
  obtain ⟨δ, hδ, h⟩ := H.slope u 1 one_pos
  set s := min (δ / 2) (g / (2 * (|c| + 1))) with hsdef
  have hc1 : 0 < |c| + 1 := by positivity
  have hs : 0 < s := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have e := h (V u) (by rw [dist_self]; exact hδ) (z - s) z
    (by rw [show z - s - z = -s by ring, abs_neg, abs_of_pos hs]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    (by rw [sub_self, abs_zero]; exact hδ)
  rw [show z - (z - s) = s by ring, abs_of_pos hs, one_mul] at e
  have h1 := hlt (z - s) (by linarith)
  have h2 := (abs_le.1 e).2
  have h3 : s * (2 * (|c| + 1)) ≤ g := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h4 : c * s ≤ |c| * s := mul_le_mul_of_nonneg_right (le_abs_self c) hs.le
  nlinarith

omit [Nontrivial E] in
/-- **The covariance of the trimming limit in the book's form** (p. 543): under `TrimmingHyp`,
`cov(ψ_u, ψ_w) = (P(H_P(u) ∩ H_P(w)) − (1 − α)²) / (d(u) d(w))`
(`covariance_trimInfl` with `P(H_P(u)) = 1 − α`, `TrimmingHyp.halfSpaceProb_level`). -/
theorem TrimmingHyp.covariance_trimInfl (H : TrimmingHyp μ α ε V p) (u w : 𝕊) :
    cov[trimInfl μ α V p u, trimInfl μ α V p w; μ] =
      (μ.real (trimHalfSpace (V u : E) (trimLevel (trimRadius α (halfSpaceProb μ)) V u) ∩
          trimHalfSpace (V w : E) (trimLevel (trimRadius α (halfSpaceProb μ)) V w)) -
        (1 - α) ^ 2) /
      ((⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)) *
        (⟪(V w : E), (w : E)⟫ * p (V w) (trimLevel (trimRadius α (halfSpaceProb μ)) V w))) := by
  have hu : μ.real (trimHalfSpace (V u : E) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)) =
      1 - α := H.halfSpaceProb_level u
  have hw : μ.real (trimHalfSpace (V w : E) (trimLevel (trimRadius α (halfSpaceProb μ)) V w)) =
      1 - α := H.halfSpaceProb_level w
  rw [EmpiricalProcess.covariance_trimInfl, hu, hw]
  ring

omit [Nontrivial E] in
/-- **The marginals of the trimming limit, for any limit of the input.** If `L` is a weak limit
of `√n(ℙ_n − P)` in `ℓ^∞(ℋ)`, then under `TrimmingHyp` the marginals of `L ∘ φ'_P⁻¹` at
`u_1, …, u_k` are `N(0, (cov(ψ_{u_j}, ψ_{u_l}))_{jl})`, `ψ_u = trimInfl`. -/
theorem map_trimDeriv_coordVec_eq_gaussian (H : TrimmingHyp μ α ε V p)
    {L : Measure (LInf (𝕊 × ℝ))} [IsProbabilityMeasure L]
    (hconv : WeakConv (fun _ : ℕ => canonLaw μ)
      (fun n ω => Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ)) atTop L)
    {k : ℕ} (u : Fin k → 𝕊) :
    (L.map (trimDeriv (trimRadius α (halfSpaceProb μ)) V p)).map (coordVec u) =
      multivariateGaussian 0 (Matrix.of fun j l =>
        cov[trimInfl μ α V p (u j), trimInfl μ α V p (u l); μ]) := by
  obtain ⟨m, hm, hden⟩ := H.exists_denom_lower
  have hlin := isLinearOn_trimDeriv (V := V) (p := p) (R := trimRadius α (halfSpaceProb μ)) hm
    hden univ
  let Λ : LInf (𝕊 × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun h => coordVec u (trimDeriv (trimRadius α (halfSpaceProb μ)) V p h)
      map_add' := fun x y => by
        simp only [hlin.1 x (mem_univ _) y (mem_univ _), coordVec_add]
      map_smul' := fun c x => by
        simp only [hlin.2 c x (mem_univ _), coordVec_smul, RingHom.id_apply]
      cont := (continuous_coordVec u).comp (continuous_trimDeriv hm hden) }
  have hΛ : ∀ x j, Λ (halfSpaceCdf (Measure.dirac x) - halfSpaceCdf μ) j =
      trimInfl μ α V p (u j) x := fun x j => by
    change (coordVec u _) j = _
    simp only [coordVec, PiLp.toLp_apply]
    exact trimDeriv_halfSpaceCdf_dirac_sub H x (u j)
  have hmap : (L.map (trimDeriv (trimRadius α (halfSpaceProb μ)) V p)).map (coordVec u) =
      L.map Λ := by
    rw [Measure.map_map (continuous_coordVec u).measurable
      (continuous_trimDeriv hm hden).measurable]
    rfl
  rw [hmap, map_eq_multivariateGaussian_of_halfSpaceEmp μ hconv Λ
    (fun j => by simp only [hΛ]; exact measurable_trimInfl _)
    (fun j => by simp only [hΛ]; exact integral_trimInfl _)]
  simp only [hΛ]

/-- **Example 3.10.35: the finite-dimensional laws of the trimming limit.** Under the
hypotheses of Lemma 3.10.34 (`TrimmingHyp`), the limit `L ∘ φ'_P⁻¹` of `√n(R_{ℙ_n} − R_P)` in
`ℓ^∞(S^{d−1})` (`weakConv_trimMap_empirical`) has centered normal marginals: for directions
`u_1, …, u_k`, `(φ'_P(𝔾)(u_j))_j` is `N(0, (cov(ψ_{u_j}, ψ_{u_l}))_{jl})`, with the influence
functions `ψ_u = trimInfl` and the covariance in closed form `covariance_trimInfl`. -/
theorem weakConv_trimMap_empirical_marginals (H : TrimmingHyp μ α ε V p) :
    ∃ L : Measure (LInf (𝕊 × ℝ)), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw μ)
        (fun n ω => Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw μ) (fun n ω => Real.sqrt n •
        (trimMap α (halfSpaceCdf (empMeasureOr μ n ω)) - trimMap α (halfSpaceCdf μ))) atTop
        (L.map (trimDeriv (trimRadius α (halfSpaceProb μ)) V p)) ∧
      ∀ k (u : Fin k → 𝕊),
        (L.map (trimDeriv (trimRadius α (halfSpaceProb μ)) V p)).map (coordVec u) =
          multivariateGaussian 0 (Matrix.of fun j l =>
            cov[trimInfl μ α V p (u j), trimInfl μ α V p (u l); μ]) := by
  obtain ⟨L, -, hL, -, -, hconv, -, hconv'⟩ := weakConv_trimMap_empirical μ H
  exact ⟨L, hL, hconv, hconv', fun k u => map_trimDeriv_coordVec_eq_gaussian H hconv u⟩

end TrimmingLaws

/-! ### The law of the trimmed-mean limit -/

section TrimmedMeanLaw

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option hygiene false in
/-- The unit sphere `S^{d−1}` of `E`, as a type. -/
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

variable (lam : Measure E) [lam.IsAddHaarMeasure] {μ : Measure E} [IsProbabilityMeasure μ]
  {α ε : ℝ} {V : 𝕊 → 𝕊} {p : 𝕊 → ℝ → ℝ}

variable (μ α V p) in
/-- **The influence function of the trimmed mean**: `T'_P(δ_x − P) ∈ E`, the derivative
`T'_P = Ψ'_{R_P} ∘ φ'_P` of `hadamardDiff_trimmedMeanCdf` applied to `δ_x − P`. Under
`TrimmingHyp` it is
`λ(K_P)⁻¹ ∫ ψ_u(x) R_P(u)^{d−1}(R_P(u)u − T(P)) dσ(u)` (`TrimmingHyp.trimMeanInfl_eq`), with
`ψ_u = trimInfl` the influence function of the trimming map. -/
noncomputable def trimMeanInfl (x : E) : E :=
  trimMeanDeriv lam (trimMap α (halfSpaceCdf μ))
    (trimDeriv (trimRadius α (halfSpaceProb μ)) V p
      (halfSpaceCdf (Measure.dirac x) - halfSpaceCdf μ))

omit [lam.IsAddHaarMeasure] in
/-- `(x, u) ↦ ψ_u(x)` is jointly measurable: `H_P(u)` moves continuously with `u`. -/
theorem TrimmingHyp.measurable_trimInfl_prod (H : TrimmingHyp μ α ε V p) :
    Measurable fun q : E × 𝕊 => trimInfl μ α V p q.2 q.1 := by
  set R := trimRadius α (halfSpaceProb μ)
  have hV := H.continuous_radius_normal.2
  have hlev := H.continuous_level
  set S : Set (E × 𝕊) := {q | ⟪(V q.2 : E), q.1⟫ ≤ trimLevel R V q.2} with hSdef
  have hS : IsClosed S := isClosed_le
    ((continuous_subtypeVal.comp (hV.comp continuous_snd)).inner continuous_fst)
    (hlev.comp continuous_snd)
  have hSm : MeasurableSet S := hS.measurableSet
  have h1 : (fun q : E × 𝕊 => (trimHalfSpace (V q.2 : E) (trimLevel R V q.2)).indicator
      (1 : E → ℝ) q.1) = S.indicator 1 := by
    funext q
    by_cases h : q ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (show q.1 ∈ trimHalfSpace (V q.2 : E)
        (trimLevel R V q.2) from h)]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (show q.1 ∉ trimHalfSpace (V q.2 : E)
        (trimLevel R V q.2) from h)]
  have h2 : Measurable fun q : E × 𝕊 => halfSpaceProb μ (V q.2, trimLevel R V q.2) :=
    (measurable_measure_prodMk_right (μ := μ) hSm).ennreal_toReal.comp measurable_snd
  have h3 : Continuous fun q : E × 𝕊 =>
      ⟪(V q.2 : E), (q.2 : E)⟫ * p (V q.2) (trimLevel R V q.2) :=
    (((continuous_subtypeVal.comp hV).inner continuous_subtypeVal).mul
      H.continuous_density).comp continuous_snd
  have h0 : Measurable fun q : E × 𝕊 => (trimHalfSpace (V q.2 : E) (trimLevel R V q.2)).indicator
      (1 : E → ℝ) q.1 := by
    rw [h1]; exact measurable_one.indicator hSm
  exact ((h0.sub h2).neg).div h3.measurable

omit [FiniteDimensional ℝ E] [BorelSpace E] [lam.IsAddHaarMeasure] in
theorem abs_trimInfl_le {m : ℝ} (hm : 0 < m)
    (hden : ∀ u, m ≤ ⟪(V u : E), (u : E)⟫ *
      p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)) (u : 𝕊) (x : E) :
    |trimInfl μ α V p u x| ≤ 1 / m := by
  have hd := hden u
  have hpos := lt_of_lt_of_le hm hd
  have h1 := halfSpaceProb_nonneg μ (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)
  have h2 := halfSpaceProb_le_one (μ := μ) (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)
  have hab : |(trimHalfSpace (V u : E) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)).indicator
      (1 : E → ℝ) x - halfSpaceProb μ (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)| ≤
      1 := by
    rw [abs_le]
    by_cases h : x ∈ trimHalfSpace (V u : E) (trimLevel (trimRadius α (halfSpaceProb μ)) V u) <;>
      simp only [h, indicator_of_mem, indicator_of_notMem, not_false_eq_true, Pi.one_apply] <;>
      constructor <;> linarith
  rw [trimInfl, abs_div, abs_neg, abs_of_pos hpos]
  calc _ ≤ 1 / (⟪(V u : E), (u : E)⟫ *
        p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)) := by gcongr
    _ ≤ 1 / m := by gcongr

private lemma measurable_fixed_first {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (f : A → B → C) (hf : Measurable (uncurry f)) (a : A) :
    Measurable (f a) := by
  change Measurable ((Function.uncurry f) ∘ (Prod.mk a : B → A × B))
  exact hf.comp (measurable_prodMk_left (x := a) (β := B))

private lemma TrimmingHyp.measurable_trimInfl_section (H : TrimmingHyp μ α ε V p) (x : E) :
    Measurable fun u => trimInfl μ α V p u x :=
  measurable_fixed_first (fun (y : E) (u : 𝕊) => trimInfl μ α V p u y)
    H.measurable_trimInfl_prod x

/-- **The influence function of the trimmed mean, explicitly**:
`T'_P(δ_x − P) = λ(K_P)⁻¹ ∫ ψ_u(x) R_P(u)^{d−1}(R_P(u)u − T(P)) dσ(u)`, with
`λ(K_P) = trimMeanDen` and `T(P) = trimMeanMap` at `R_P` (the formula of
`TrimmingHyp.trimMeanDeriv_trimDeriv_apply`, valid here although `δ_x − P` is not in the tangent
set, because the integrand is measurable). -/
theorem TrimmingHyp.trimMeanInfl_eq (H : TrimmingHyp μ α ε V p) (x : E) :
    trimMeanInfl lam μ α V p x = (trimMeanDen lam (trimMap α (halfSpaceCdf μ)))⁻¹ •
      ∫ u, trimInfl μ α V p u x • trimMeanWeight lam (trimMap α (halfSpaceCdf μ)) u
        ∂lam.toSphere := by
  have hR : Measurable ⇑(trimMap α (halfSpaceCdf μ)) :=
    trimMap_mem_boundedMeasurable H.alpha_pos ⟨μ, inferInstance, rfl⟩
  have e : ⇑(trimDeriv (trimRadius α (halfSpaceProb μ)) V p
      (halfSpaceCdf (Measure.dirac x) - halfSpaceCdf μ)) = fun u => trimInfl μ α V p u x :=
    funext (trimDeriv_halfSpaceCdf_dirac_sub H x)
  have hm : Measurable fun u => trimInfl μ α V p u x :=
    H.measurable_trimInfl_section x
  rw [trimMeanInfl, trimMeanDeriv_apply lam hR (by rw [e]; exact hm), e]

theorem TrimmingHyp.stronglyMeasurable_trimMeanInfl (H : TrimmingHyp μ α ε V p) :
    StronglyMeasurable (trimMeanInfl lam μ α V p) := by
  have hR : Measurable ⇑(trimMap α (halfSpaceCdf μ)) :=
    trimMap_mem_boundedMeasurable H.alpha_pos ⟨μ, inferInstance, rfl⟩
  have hF : StronglyMeasurable (uncurry fun (x : E) (u : 𝕊) =>
      trimInfl μ α V p u x • trimMeanWeight lam (trimMap α (halfSpaceCdf μ)) u) :=
    H.measurable_trimInfl_prod.stronglyMeasurable.smul
      ((stronglyMeasurable_trimMeanWeight lam hR).comp_measurable measurable_snd)
  have := (hF.integral_prod_right (ν := lam.toSphere)).const_smul
    (trimMeanDen lam (trimMap α (halfSpaceCdf μ)))⁻¹
  convert this using 1
  funext x
  exact H.trimMeanInfl_eq lam x

theorem TrimmingHyp.norm_trimMeanInfl_le (H : TrimmingHyp μ α ε V p) :
    ∃ C, ∀ x, ‖trimMeanInfl lam μ α V p x‖ ≤ C := by
  obtain ⟨m, hm, hden⟩ := H.exists_denom_lower
  refine ⟨‖trimMeanDeriv lam (trimMap α (halfSpaceCdf μ))‖ * (1 / m), fun x => ?_⟩
  refine ((trimMeanDeriv lam _).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_
    (norm_nonneg _))
  refine (norm_trimDeriv_le hm hden _).trans ?_
  gcongr
  exact norm_halfSpaceCdf_dirac_sub_le μ x

theorem TrimmingHyp.integrable_trimMeanInfl (H : TrimmingHyp μ α ε V p) :
    Integrable (trimMeanInfl lam μ α V p) μ := by
  obtain ⟨C, hC⟩ := H.norm_trimMeanInfl_le lam
  exact Integrable.of_bound (H.stronglyMeasurable_trimMeanInfl lam).aestronglyMeasurable C
    (Eventually.of_forall hC)

/-- `P T'_P(δ_X − P) = 0` (Fubini over `P ⊗ σ`). -/
theorem TrimmingHyp.integral_trimMeanInfl (H : TrimmingHyp μ α ε V p) :
    ∫ x, trimMeanInfl lam μ α V p x ∂μ = 0 := by
  obtain ⟨m, hm, hden⟩ := H.exists_denom_lower
  have hR : Measurable ⇑(trimMap α (halfSpaceCdf μ)) :=
    trimMap_mem_boundedMeasurable H.alpha_pos ⟨μ, inferInstance, rfl⟩
  set w := trimMeanWeight lam (trimMap α (halfSpaceCdf μ))
  set C := ‖trimMap α (halfSpaceCdf μ)‖ ^ (Module.finrank ℝ E - 1) *
    (‖trimMap α (halfSpaceCdf μ)‖ + ‖trimMeanMap lam (trimMap α (halfSpaceCdf μ))‖)
  have hw : ∀ u, ‖w u‖ ≤ C := norm_trimMeanWeight_le lam _
  have hF : StronglyMeasurable (uncurry fun (x : E) (u : 𝕊) => trimInfl μ α V p u x • w u) :=
    H.measurable_trimInfl_prod.stronglyMeasurable.smul
      ((stronglyMeasurable_trimMeanWeight lam hR).comp_measurable measurable_snd)
  have hFi : Integrable (uncurry fun (x : E) (u : 𝕊) => trimInfl μ α V p u x • w u)
      (μ.prod lam.toSphere) := by
    refine Integrable.of_bound hF.aestronglyMeasurable (1 / m * C)
      (Eventually.of_forall fun q => ?_)
    simp only [uncurry, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_trimInfl_le hm hden q.2 q.1) (hw q.2) (norm_nonneg _) (by positivity)
  have hin : ∀ u, ∫ x, trimInfl μ α V p u x • w u ∂μ = 0 := fun u => by
    rw [integral_smul_const, integral_trimInfl, zero_smul]
  simp_rw [H.trimMeanInfl_eq lam]
  rw [integral_smul, integral_integral_swap hFi]
  simp only [hin, integral_zero, smul_zero]

/-- **The trimmed-mean limit law, for any limit of the input.** If `L` is a weak limit of
`√n(ℙ_n − P)` in `ℓ^∞(ℋ)`, then under `TrimmingHyp`, for `a_1, …, a_k ∈ E`, the law of
`(a_j'Z)_j`, `Z ∼ L ∘ T'_P⁻¹`, is `N(0, (cov(a_j'IF(X), a_l'IF(X)))_{jl})`. -/
theorem map_trimMeanDeriv_inner_eq_gaussian [Nontrivial E] (H : TrimmingHyp μ α ε V p)
    {L : Measure (LInf (𝕊 × ℝ))} [IsProbabilityMeasure L]
    (hconv : WeakConv (fun _ : ℕ => canonLaw μ)
      (fun n ω => Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ)) atTop L)
    {k : ℕ} (a : Fin k → E) :
    (L.map (trimMeanDeriv lam (trimMap α (halfSpaceCdf μ)) ∘
      trimDeriv (trimRadius α (halfSpaceProb μ)) V p)).map
        (fun y => WithLp.toLp 2 fun j => ⟪a j, y⟫) =
      multivariateGaussian 0 (Matrix.of fun j l =>
        cov[fun x => ⟪a j, trimMeanInfl lam μ α V p x⟫,
          fun x => ⟪a l, trimMeanInfl lam μ α V p x⟫; μ]) := by
  obtain ⟨m, hm, hden⟩ := H.exists_denom_lower
  have hlin := isLinearOn_trimDeriv (V := V) (p := p) (R := trimRadius α (halfSpaceProb μ)) hm
    hden univ
  set T' := trimMeanDeriv lam (trimMap α (halfSpaceCdf μ))
  have hψ : Continuous fun y : E => WithLp.toLp 2 fun j => ⟪a j, y⟫ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_const.inner continuous_id)
  let Λ : LInf (𝕊 × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun h => WithLp.toLp 2 fun j =>
        ⟪a j, T' (trimDeriv (trimRadius α (halfSpaceProb μ)) V p h)⟫
      map_add' := fun x y => by
        simp only [hlin.1 x (mem_univ _) y (mem_univ _), map_add, inner_add_right]
        rfl
      map_smul' := fun c x => by
        simp only [hlin.2 c x (mem_univ _), map_smul, inner_smul_right, RingHom.id_apply]
        rfl
      cont := hψ.comp (T'.continuous.comp (continuous_trimDeriv hm hden)) }
  have hΛ : ∀ x j, Λ (halfSpaceCdf (Measure.dirac x) - halfSpaceCdf μ) j =
      ⟪a j, trimMeanInfl lam μ α V p x⟫ := fun x j => rfl
  have hmap : (L.map (T' ∘ trimDeriv (trimRadius α (halfSpaceProb μ)) V p)).map
      (fun y => WithLp.toLp 2 fun j => ⟪a j, y⟫) = L.map Λ := by
    rw [Measure.map_map hψ.measurable
      (T'.continuous.comp (continuous_trimDeriv hm hden)).measurable]
    rfl
  have hIF := H.stronglyMeasurable_trimMeanInfl lam
  rw [hmap, map_eq_multivariateGaussian_of_halfSpaceEmp μ hconv Λ
    (fun j => by
      simp only [hΛ]
      exact (continuous_const.inner continuous_id).measurable.comp hIF.measurable)
    (fun j => by
      simp only [hΛ]
      rw [integral_inner (H.integrable_trimMeanInfl lam), H.integral_trimMeanInfl lam,
        inner_zero_right])]
  simp only [hΛ]

/-- **The trimmed mean (p. 543, Example 3.10.35): the limit law is normal.** Under the
hypotheses of Lemma 3.10.34 (`TrimmingHyp`), the limit `L ∘ T'_P⁻¹` of `√n(T(ℙ_n) − T(P))` in
`E` (`weakConv_trimmedMean_empirical`) is the centered normal law with the covariance of the
influence function `IF(x) = T'_P(δ_x − P)` (`trimMeanInfl`, explicitly
`TrimmingHyp.trimMeanInfl_eq`): for all `a_1, …, a_k ∈ E`, the law of
`(a_j'Z)_j`, `Z ∼ L ∘ T'_P⁻¹`, is `N(0, (cov(a_j'IF(X), a_l'IF(X)))_{jl})`
(`map_trimMeanDeriv_inner_eq_gaussian`). Taking an orthonormal
basis for the `a_j` identifies `L ∘ T'_P⁻¹` as `N(0, Cov(IF(X)))`. -/
theorem weakConv_trimmedMean_empirical_gaussian [Nontrivial E] (H : TrimmingHyp μ α ε V p) :
    ∃ L : Measure (LInf (𝕊 × ℝ)), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw μ)
        (fun n ω => Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw μ) (fun n ω => Real.sqrt n •
        (trimmedMean lam α (empMeasureOr μ n ω) - trimmedMean lam α μ)) atTop
        (L.map (trimMeanDeriv lam (trimMap α (halfSpaceCdf μ)) ∘
          trimDeriv (trimRadius α (halfSpaceProb μ)) V p)) ∧
      ∀ k (a : Fin k → E),
        (L.map (trimMeanDeriv lam (trimMap α (halfSpaceCdf μ)) ∘
          trimDeriv (trimRadius α (halfSpaceProb μ)) V p)).map
            (fun y => WithLp.toLp 2 fun j => ⟪a j, y⟫) =
          multivariateGaussian 0 (Matrix.of fun j l =>
            cov[fun x => ⟪a j, trimMeanInfl lam μ α V p x⟫,
              fun x => ⟪a l, trimMeanInfl lam μ α V p x⟫; μ]) := by
  obtain ⟨L, -, hL, -, -, hconv, -, hconv'⟩ := weakConv_trimmedMean_empirical μ lam H
  exact ⟨L, hL, hconv, hconv', fun k a => map_trimMeanDeriv_inner_eq_gaussian lam H hconv a⟩

end TrimmedMeanLaw

/-! ### Non-vacuity: the uniform law on `[−1/2, 1/2]` with `α = 1/4` -/

section TrimExampleLaws

theorem trimExample_halfSpaceProb_quarter (u : Metric.sphere (0 : ℝ) 1) :
    halfSpaceProb trimExampleMeasure (u, 1 / 4) = 3 / 4 := by
  rw [trimExample_prob u ⟨by norm_num, by norm_num⟩]
  norm_num

/-- The trimming influence function of the example: `ψ_u(x) = 3/4 − 1{ux ≤ 1/4}`. -/
theorem trimExample_trimInfl (u : Metric.sphere (0 : ℝ) 1) (x : ℝ) :
    trimInfl trimExampleMeasure (1 / 4) id (fun _ _ => 1) u x =
      3 / 4 - (trimHalfSpace (u : ℝ) (1 / 4)).indicator 1 x := by
  rw [trimInfl, trimExample_level, id, trimExample_halfSpaceProb_quarter,
    real_inner_self_eq_norm_sq, norm_coe_sphere]
  ring

/-- **The influence function of the trimmed mean in the example**:
`T'_P(δ_x − P) = (1{x ≥ −1/4} − 1{x ≤ 1/4})/2`: `−1/2` for `x < −1/4`, `0` for
`−1/4 < x ≤ 1/4`, `1/2` for `x > 1/4`, and `0` at `x = −1/4`. The trimmed mean is here the
midpoint of the two quartiles, whose influence function `(1 − 1{x ≤ −1/4} − 1{x ≤ 1/4})/2` is
`−1/2` at `x = −1/4`; the two differ only there (a consequence of the closed half-space
convention), so they agree `P`-almost everywhere. -/
theorem trimExample_trimMeanInfl (x : ℝ) :
    trimMeanInfl volume trimExampleMeasure (1 / 4) id (fun _ _ => 1) x =
      ((if -(1 / 4) ≤ x then 1 else 0) - (if x ≤ 1 / 4 then 1 else 0)) / 2 := by
  have hD : trimMeanDen volume (trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure)) = 1 / 2 := by
    rw [trimMeanDen_trimMap volume (by norm_num) trimExample_hyp.zero_mem, trimExample_region,
      Real.volume_real_Icc]
    norm_num
  have hT : trimMeanMap volume (trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure)) = 0 :=
    trimMeanExample_fun
  have hR : ∀ u, trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure) u = 1 / 4 := fun u => by
    rw [trimMap_halfSpaceCdf_apply (by norm_num), trimExample_radius]
  have hP1 : ((trimExampleP : Metric.sphere (0 : ℝ) 1) : ℝ) = 1 := rfl
  have hM1 : ((trimExampleM : Metric.sphere (0 : ℝ) 1) : ℝ) = -1 := rfl
  have h1 : (trimHalfSpace (1 : ℝ) (1 / 4)).indicator (1 : ℝ → ℝ) x =
      if x ≤ 1 / 4 then 1 else 0 := by
    simp [indicator, trimHalfSpace]
  have h2 : (trimHalfSpace (-1 : ℝ) (1 / 4)).indicator (1 : ℝ → ℝ) x =
      if -(1 / 4) ≤ x then 1 else 0 := by
    simp only [indicator, trimHalfSpace, trimExample_inner, mem_ofPred_eq, Pi.one_apply]
    congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  rw [trimExample_hyp.trimMeanInfl_eq volume x, trimExample_integral_toSphere,
    trimExample_trimInfl, trimExample_trimInfl, hP1, hM1, h1, h2]
  simp only [trimMeanWeight, hD, hT, hR, Module.finrank_self, smul_eq_mul, sub_zero, hP1, hM1]
  norm_num
  ring

/-- The main theorems apply to the example: the trimming limit has the normal marginals of
`weakConv_trimMap_empirical_marginals`, and the trimmed-mean limit is the normal law of
`weakConv_trimmedMean_empirical_gaussian`. -/
example : True := by
  have _ := weakConv_trimMap_empirical_marginals trimExample_hyp
  have _ := weakConv_trimmedMean_empirical_gaussian volume trimExample_hyp
  trivial

end TrimExampleLaws

end EmpiricalProcess
