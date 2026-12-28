/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LANDQM
import EmpiricalProcess.Probability.LindebergFeller
import Mathlib.MeasureTheory.Function.Floor

/-!
# Local asymptotic normality for triangular arrays

van der Vaart and Wellner (2023), §3.11.2 "Change-Point Alternatives", pp. 556–557: conditions
(3.11.14) and (3.11.15) and Lemma 3.11.16. For each `n` the observations `Xₙᵢ` are independent,
with law `Pₙᵢ` under the null and `Qₙᵢ` under the alternative. The book states Lemma 3.11.16 for
`Pₙᵢ = P`; its proof derives the convergence of variances and the Lindeberg condition from
(3.11.14)–(3.11.15) and then refers to van der Vaart (1988), Proposition A.8, Hájek and Šidák
(1967), Chapter VI, and Bickel et al. (1993), Appendix A.9, for the expansion itself. Here the
expansion is proved, for general triangular arrays.

## Main results

* `TriangularDQM P Q g σ²`: the Lindeberg-type differentiability conditions of a triangular
  array (rows indexed by finite types `κ n`, null laws `Pₙᵢ`, alternatives `Qₙᵢ`, scores `gₙᵢ`):
  `∑ᵢ dqmDefect(Pₙᵢ, Qₙᵢ, gₙᵢ) → 0`, centered `L₂` scores with `∑ᵢ Pₙᵢgₙᵢ² → σ²` and the
  Lindeberg condition.
* `TriangularDQM.tendsto_measure_pi_compl_remainder`: **the triangular expansion, null half**:
  `∑ᵢ log dQₙᵢ/dPₙᵢ(Xₙᵢ) = ∑ᵢ gₙᵢ(Xₙᵢ) − σ²/2 + Rₙ`, `Rₙ → 0` in `⊗ᵢ Pₙᵢ`-probability
  (`triangularLanRemainderSmall` is the event `{all ratios positive, |Rₙ| ≤ ε}`).
* `TriangularDQM.weakConv_sum` (Lindeberg–Feller), `TriangularDQM.weakConv_log_likelihoodRatio`
  (`log d⊗Qₙᵢ/d⊗Pₙᵢ ⇝ N(−σ²/2, σ²)`), `TriangularDQM.mutuallyContiguous` (Le Cam's first lemma)
  and `TriangularDQM.tendsto_measure_pi_alt_compl_remainder` (the expansion under `⊗ᵢ Qₙᵢ`).
* `ArrayDifferentiableInQuadraticMean` (**(3.11.14)**), `TendstoStepApprox` (**(3.11.15)**, with
  the discretization `stepApprox`), `triangularDQM_of_arrayDifferentiableInQuadraticMean` (the
  reduction in the book's proof of Lemma 3.11.16) and
  `lanExpansion_of_arrayDifferentiableInQuadraticMean` (**Lemma 3.11.16**).
* Tools: `likelihoodRatio_pi_ae_prod` (the likelihood ratio of a product of different laws),
  `measure_pi_le_abs_sum_sub_le`, `measure_pi_le_sum_le`, `measure_pi_exists_mem_le_sum`
  (Chebyshev, Markov and the union bound under `⊗ᵢ Pᵢ`), `tendsto_measure_pi_abs_sum_sq_sub`
  (the weak law of large numbers for the squares of a Lindeberg array),
  `triangular_lan_remainder_le_of_bounds` (the deterministic step), `lintegral_prod_natCeil_eq`
  and `integral_prod_natCeil_eq` (integrals of step functions in time),
  `tendsto_integral_sq_of_tendsto_lintegral_sq_sub` and
  `tendsto_integral_indicator_sq_of_tendsto_lintegral_sq_sub` (`L₂` convergence gives
  convergence of second moments and uniform integrability of squares).

## Proof outline

With `uₙᵢ = √(dQₙᵢ/dPₙᵢ) − 1` and `dₙᵢ = uₙᵢ − gₙᵢ/2`, the defect bounds `∑ᵢ Pₙᵢdₙᵢ²` and the
singular masses `∑ᵢ (1 − Pₙᵢ dQₙᵢ/dPₙᵢ)`; the identity
`2Pu = −(Pu² + 1 − P dQ/dP)` gives `2∑ᵢ Pₙᵢdₙᵢ + σ²/4 → 0`. On the event where
`maxᵢ |uₙᵢ(Xₙᵢ)|` is small (union bound and the Lindeberg condition), `∑ᵢ dₙᵢ(Xₙᵢ)` is near its
mean (Chebyshev), `∑ᵢ |uₙᵢ² − gₙᵢ²/4|(Xₙᵢ)` is small (Markov) and `∑ᵢ gₙᵢ²(Xₙᵢ)` is near `σ²`
(weak law), the second-order expansion of `log(1 + u)` gives `|Rₙ| ≤ ε`. This extends
van der Vaart (1998), *Asymptotic Statistics*, Theorem 7.2, to triangular arrays; the route is
the library's choice.

## Generality and deviations

* The general form allows arbitrary finite rows and row-dependent null laws `Pₙᵢ`; the book has
  `Pₙᵢ = P` (null) and rows `1, …, n`. Neither `Qₙᵢ ≪ Pₙᵢ` nor any moment condition beyond the
  listed ones is assumed.
* In `TriangularDQM` the centring, square integrability, variance convergence and Lindeberg
  condition are hypotheses; in the book's setting they are derived from (3.11.14)–(3.11.15)
  (`triangularDQM_of_arrayDifferentiableInQuadraticMean`).
* (3.11.14) is stated with square-root densities with respect to `P + Pₙᵢ` and a lower Lebesgue
  integral, as `DifferentiableInQuadraticMean` for (3.11.10). The library's `i ∈ Fin n` is the
  book's `i + 1`, so the time points are `(i + 1)/n`.
* The discretization `hₙ(x, t) = h(x, ⌈nt⌉₊/n)` agrees with the book's `hₙ` except at `t = 0`,
  a Lebesgue-null set.
* Lemma 3.11.16 additionally assumes that `h` is jointly measurable and that every slice
  `h(·, t)`, `t ∈ [0, 1]`, is in `L₂(P)`. The book's centring `∫ h(x, t) dP(x) = 0` presupposes
  integrable slices; `L₂` slices for every `t` is a strengthening, used so that the scores are
  in `L₂` for every `n`.
* The constants in the proof (`δ`, `η`, `12`) are the library's own.

## Related files

* Example 3.11.18 is in `EmpiricalProcess.Statistics.ChangePointAlternatives`; the first
  assertion of Theorem 3.11.17 is in `EmpiricalProcess.Statistics.ChangePointSequential` and its
  second assertion in `EmpiricalProcess.Statistics.ChangePointCentered`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

section PiTools

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι] {P : ι → Measure 𝒳}
  [∀ i, IsProbabilityMeasure (P i)]

/-- Union bound under a product of possibly different laws:
`(⊗ᵢ Pᵢ)(∃ i, yᵢ ∈ Aᵢ) ≤ ∑ᵢ Pᵢ(Aᵢ)`. -/
theorem measure_pi_exists_mem_le_sum {A : ι → Set 𝒳} (hA : ∀ i, MeasurableSet (A i)) :
    Measure.pi P {y | ∃ i, y i ∈ A i} ≤ ∑ i, P i (A i) := by
  have : {y : ι → 𝒳 | ∃ i, y i ∈ A i} = ⋃ i, (fun y : ι → 𝒳 => y i) ⁻¹' A i := by
    ext y; simp
  rw [this]
  refine (measure_iUnion_fintype_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (measurePreserving_eval P i).measure_preimage (hA i).nullMeasurableSet

/-- Chebyshev's inequality for `∑ᵢ fᵢ(yᵢ)` under `⊗ᵢ Pᵢ`, `fᵢ ∈ L₂(Pᵢ)`. -/
theorem measure_pi_le_abs_sum_sub_le {f : ι → 𝒳 → ℝ} (hfm : ∀ i, Measurable (f i))
    (hf2 : ∀ i, MemLp (f i) 2 (P i)) {t : ℝ} (ht : 0 < t) :
    Measure.pi P {y | t ≤ |∑ i, f i (y i) - ∑ i, ∫ x, f i x ∂P i|} ≤
      ENNReal.ofReal ((∑ i, ∫ x, f i x ^ 2 ∂P i) / t ^ 2) := by
  set μ := Measure.pi P
  set Y : ι → (ι → 𝒳) → ℝ := fun i y => f i (y i) with hYdef
  have hYm : ∀ i, Measurable (Y i) := fun i => (hfm i).comp (measurable_pi_apply i)
  have hY2 : ∀ i, MemLp (Y i) 2 μ := fun i =>
    (hf2 i).comp_measurePreserving (measurePreserving_eval P i)
  have hind : iIndepFun Y μ := iIndepFun_pi (μ := P) (X := f) fun i => (hfm i).aemeasurable
  have hvar : variance (∑ i, Y i) μ ≤ ∑ i, ∫ x, f i x ^ 2 ∂P i := by
    rw [IndepFun.variance_sum (fun i _ => hY2 i) (fun i _ j _ hij => hind.indepFun hij)]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := measurePreserving_eval P i
    have h := variance_map (X := f i) (Y := fun y : ι → 𝒳 => y i)
      (μ := Measure.pi P) (hfm i).aemeasurable hi.measurable.aemeasurable
    rw [hi.map_eq] at h
    exact h.symm.le.trans (variance_le_expectation_sq (hfm i).aestronglyMeasurable)
  have hmean : μ[∑ i, Y i] = ∑ i, ∫ x, f i x ∂P i := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hY2 i).integrable one_le_two]
    exact Finset.sum_congr rfl fun i _ =>
      integral_comp_eval (μ := P) (i := i) (hfm i).aestronglyMeasurable
  have hcheb := meas_ge_le_variance_div_sq (memLp_finsetSum' Finset.univ fun i _ => hY2 i) ht
  rw [hmean] at hcheb
  refine (measure_mono fun y hy => ?_).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  · simpa only [mem_ofPred_eq, Finset.sum_apply] using hy
  · exact div_le_div_of_nonneg_right hvar (sq_nonneg t)

/-- Markov's inequality for `∑ᵢ gᵢ(yᵢ)` under `⊗ᵢ Pᵢ`, `gᵢ ≥ 0` integrable. -/
theorem measure_pi_le_sum_le {g : ι → 𝒳 → ℝ} (hgm : ∀ i, Measurable (g i))
    (hgi : ∀ i, Integrable (g i) (P i)) (hg0 : ∀ i x, 0 ≤ g i x) {t : ℝ} (ht : 0 < t) :
    Measure.pi P {y | t ≤ ∑ i, g i (y i)} ≤
      ENNReal.ofReal ((∑ i, ∫ x, g i x ∂P i) / t) := by
  have hint : ∀ i, Integrable (fun y : ι → 𝒳 => g i (y i)) (Measure.pi P) := fun i =>
    memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 (hgi i)).comp_measurePreserving
      (measurePreserving_eval P i))
  have h := measure_le_le_ofReal_integral_div (μ := Measure.pi P)
    (W := fun y => ∑ i, g i (y i)) (fun y => Finset.sum_nonneg fun i _ => hg0 _ _)
    (integrable_finsetSum _ fun i _ => hint i) ht
  rw [integral_finsetSum _ fun i _ => hint i] at h
  rwa [Finset.sum_congr rfl fun i _ =>
    integral_comp_eval (μ := P) (i := i) (hgm i).aestronglyMeasurable] at h

end PiTools

/-- `f ∈ L₂(μ)` implies `f/2 ∈ L₂(μ)`. -/
theorem memLp_div_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : MemLp (fun x => f x / 2) 2 μ := by
  simpa only [div_eq_mul_inv] using hf.mul_const (2⁻¹ : ℝ)

section ProductLR

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]

/-- `⊗ᵢ (fᵢ Pᵢ) = (∏ᵢ fᵢ(xᵢ)) ⊗ᵢ Pᵢ`. -/
theorem measure_pi_withDensity_eq (P : ι → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)]
    {f : ι → 𝒳 → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, IsFiniteMeasure ((P i).withDensity (f i))] :
    Measure.pi (fun i => (P i).withDensity (f i)) =
      (Measure.pi P).withDensity fun x => ∏ i, f i (x i) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : iIndepFun (fun i (x : ι → 𝒳) => (s i).indicator (f i) (x i)) (Measure.pi P) :=
    iIndepFun_pi (μ := P) (X := fun i => (s i).indicator (f i))
      fun i => ((hf i).indicator (hs i)).aemeasurable
  calc ∫⁻ x in univ.pi s, ∏ i, f i (x i) ∂Measure.pi P
      = ∫⁻ x, ∏ i, (s i).indicator (f i) (x i) ∂Measure.pi P := by
        rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
        congr 1; funext x
        by_cases hx : x ∈ univ.pi s
        · rw [indicator_of_mem hx]
          exact Finset.prod_congr rfl fun i _ =>
            (indicator_of_mem (hx i (mem_univ i)) (f i)).symm
        · rw [indicator_of_notMem hx]
          simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hx
          obtain ⟨i, hi⟩ := hx
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi (f i))).symm
    _ = ∏ i, ∫⁻ x, (s i).indicator (f i) (x i) ∂Measure.pi P :=
        lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
          fun i => ((hf i).indicator (hs i)).comp (measurable_pi_apply i)
    _ = ∏ i, ((P i).withDensity (f i)) (s i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
        exact (measurePreserving_eval P i).lintegral_comp ((hf i).indicator (hs i))

/-- **The likelihood ratio of a product of possibly different laws** is the product of the
likelihood ratios: `d(⊗ᵢ Qᵢ)/d(⊗ᵢ Pᵢ)(x) = ∏ᵢ dQᵢ/dPᵢ(xᵢ)` for `⊗ᵢ Pᵢ`-almost every `x` (the
identity behind `log dPₙ/dPⁿ = ∑ᵢ log dPₙᵢ/dP(Xₙᵢ)` in Lemma 3.11.16, p. 556). -/
theorem likelihoodRatio_pi_ae_prod (P Q : ι → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    likelihoodRatio (Measure.pi Q) (Measure.pi P)
      =ᵐ[Measure.pi P] fun x => ∏ i, likelihoodRatio (Q i) (P i) (x i) := by
  classical
  set r : ι → 𝒳 → ℝ≥0∞ := fun i => (Q i).rnDeriv (P i)
  have hr : ∀ i, Measurable (r i) := fun i => Measure.measurable_rnDeriv _ _
  have hs : ∀ i, (Q i).singularPart (P i) ⟂ₘ P i := fun i =>
    Measure.mutuallySingular_singularPart _ _
  set S : ι → Set 𝒳 := fun i => (hs i).nullSet
  have hSm : ∀ i, MeasurableSet (S i) := fun i => (hs i).measurableSet_nullSet
  have hQsS : ∀ i, (Q i).singularPart (P i) (S i) = 0 := fun i => (hs i).measure_nullSet
  have hPS : ∀ i, P i (S i)ᶜ = 0 := fun i => (hs i).measure_compl_nullSet
  have hfin : ∀ i, IsFiniteMeasure ((P i).withDensity (r i)) := fun i =>
    isFiniteMeasure_of_le _ (Measure.withDensity_rnDeriv_le (Q i) (P i))
  have hQS : ∀ i, (Q i).restrict (S i) = (P i).withDensity (r i) := by
    intro i
    conv_lhs => rw [Measure.haveLebesgueDecomposition_add (Q i) (P i)]
    rw [Measure.restrict_add, Measure.restrict_eq_zero.2 (hQsS i), zero_add]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    exact (withDensity_absolutelyContinuous (P i) (r i)).ae_le
      (measure_eq_zero_iff_ae_notMem.1 (hPS i) |>.mono fun x hx => by simpa using hx)
  set B : Set (ι → 𝒳) := univ.pi S
  have hBm : MeasurableSet B := MeasurableSet.univ_pi hSm
  have hPB : (Measure.pi P) Bᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hBm, Measure.pi_pi]
    have : ∀ i, P i (S i) = 1 := fun i => by rw [← prob_compl_eq_zero_iff (hSm i)]; exact hPS i
    simp [this]
  have hdec : Measure.pi Q =
      (Measure.pi Q).restrict Bᶜ + (Measure.pi P).withDensity fun x => ∏ i, r i (x i) := by
    rw [← measure_pi_withDensity_eq P hr]
    simp_rw [← hQS]
    rw [← Measure.restrict_pi_pi, add_comm, Measure.restrict_add_restrict_compl hBm]
  have hsing : (Measure.pi Q).restrict Bᶜ ⟂ₘ Measure.pi P :=
    ⟨B, hBm, by rw [Measure.restrict_apply hBm, inter_compl_self, measure_empty], hPB⟩
  have heq := Measure.eq_rnDeriv (Finset.measurable_prod _ fun i _ =>
    (hr i).comp (measurable_pi_apply i)) hsing hdec
  filter_upwards [heq] with x hx
  simp only [likelihoodRatio, ← hx, ENNReal.toReal_prod]
  rfl

end ProductLR

section Pair

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The defect of the expansion `dQ^{1/2} ≈ dP^{1/2} (1 + g/2)`:
`∫ (dQ^{1/2} − dP^{1/2} − ½ g dP^{1/2})²`, with square-root densities taken with respect to
`P + Q` (a lower Lebesgue integral). For `Q = Pₙᵢ`, `P` and `g = n^{-1/2} h(·, i/n)` the sum over
`i` is the left side of (3.11.14) (van der Vaart and Wellner (2023), p. 556). -/
noncomputable def dqmDefect (P Q : Measure 𝒳) (g : 𝒳 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((Real.sqrt (Q.rnDeriv (P + Q) x).toReal -
    Real.sqrt (P.rnDeriv (P + Q) x).toReal -
      g x / 2 * Real.sqrt (P.rnDeriv (P + Q) x).toReal) ^ 2) ∂(P + Q)

/-- `√(dQ/dP) − 1`. -/
noncomputable def rootLRDev (Q P : Measure 𝒳) (x : 𝒳) : ℝ :=
  Real.sqrt (likelihoodRatio Q P x) - 1

theorem measurable_rootLRDev (Q P : Measure 𝒳) : Measurable (rootLRDev Q P) :=
  (measurable_likelihoodRatio Q P).sqrt.sub_const 1

variable (P Q : Measure 𝒳) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem memLp_rootLRDev : MemLp (rootLRDev Q P) 2 P :=
  (memLp_sqrt_likelihoodRatio Q).sub (memLp_const 1)

/-- `∫ (√(dQ/dP) − 1 − g/2)² dP` is at most the defect. -/
theorem lintegral_rootLRDev_sub_le_dqmDefect {g : 𝒳 → ℝ} (hgm : Measurable g) :
    ∫⁻ x, ENNReal.ofReal ((rootLRDev Q P x - g x / 2) ^ 2) ∂P ≤ dqmDefect P Q g := by
  have := lintegral_sqrt_likelihoodRatio_sub_le P Q hgm 1
  simpa only [one_mul, rootLRDev, dqmDefect] using this

/-- The mass of the `P`-singular part of `Q` is at most the defect. -/
theorem singularPart_univ_le_dqmDefect (g : 𝒳 → ℝ) :
    Q.singularPart P univ ≤ dqmDefect P Q g := by
  have := ofReal_sq_mul_singularPart_le P Q g 1
  simpa only [one_pow, ENNReal.ofReal_one, one_mul, dqmDefect] using this

/-- `1 − P(dQ/dP)` is the mass of the `P`-singular part of `Q`. -/
theorem one_sub_integral_likelihoodRatio_eq :
    1 - ∫ x, likelihoodRatio Q P x ∂P = (Q.singularPart P univ).toReal := by
  have hdec : Q.singularPart P univ + ∫⁻ x, Q.rnDeriv P x ∂P = 1 := by
    have := congrArg (fun μ : Measure 𝒳 => μ univ) (Measure.singularPart_add_rnDeriv Q P)
    simp only [_root_.add_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      measure_univ] at this
    exact this
  have hρ : ∫ x, likelihoodRatio Q P x ∂P = (∫⁻ x, Q.rnDeriv P x ∂P).toReal :=
    integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable (Measure.rnDeriv_lt_top _ _)
  have hS : Q.singularPart P univ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hdec ▸ le_self_add)
  have hL : ∫⁻ x, Q.rnDeriv P x ∂P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hdec ▸ le_add_self)
  have := congrArg ENNReal.toReal hdec
  rw [ENNReal.toReal_add hS hL, ENNReal.toReal_one] at this
  rw [hρ]
  linarith

/-- `2 P(√(dQ/dP) − 1) = −(P(√(dQ/dP) − 1)² + 1 − P(dQ/dP))`. -/
theorem two_mul_integral_rootLRDev :
    2 * ∫ x, rootLRDev Q P x ∂P =
      -(∫ x, rootLRDev Q P x ^ 2 ∂P + (1 - ∫ x, likelihoodRatio Q P x ∂P)) := by
  have hpt : ∀ x, 2 * rootLRDev Q P x + rootLRDev Q P x ^ 2 = likelihoodRatio Q P x - 1 :=
    fun x => by
      simp only [rootLRDev]
      have hs2 := Real.sq_sqrt (likelihoodRatio_nonneg Q P x)
      linear_combination hs2
  have hu := memLp_rootLRDev P Q
  have hint := integral_congr_ae (μ := P) (ae_of_all _ hpt)
  rw [integral_add ((hu.integrable one_le_two).const_mul _) hu.integrable_sq, integral_const_mul,
    integral_sub (integrable_likelihoodRatio_of_isFiniteMeasure _) (integrable_const 1),
    integral_const] at hint
  simp only [probReal_univ, smul_eq_mul, one_mul] at hint
  linarith

/-- If the defect is finite, `P(√(dQ/dP) − 1 − g/2)²` is at most its real value. -/
theorem integral_sq_rootLRDev_sub_le {g : 𝒳 → ℝ} (hgm : Measurable g)
    (hD : dqmDefect P Q g ≠ ∞) :
    ∫ x, (rootLRDev Q P x - g x / 2) ^ 2 ∂P ≤ (dqmDefect P Q g).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => (rootLRDev Q P x - g x / 2) ^ 2)
    (ae_of_all _ fun x => sq_nonneg _)
    (((measurable_rootLRDev Q P).sub (hgm.div_const 2)).pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_mono hD (lintegral_rootLRDev_sub_le_dqmDefect P Q hgm)

/-- If the defect is finite, `0 ≤ 1 − P(dQ/dP)` is at most its real value. -/
theorem one_sub_integral_likelihoodRatio_le (g : 𝒳 → ℝ) (hD : dqmDefect P Q g ≠ ∞) :
    0 ≤ 1 - ∫ x, likelihoodRatio Q P x ∂P ∧
      1 - ∫ x, likelihoodRatio Q P x ∂P ≤ (dqmDefect P Q g).toReal := by
  rw [one_sub_integral_likelihoodRatio_eq]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hD (singularPart_univ_le_dqmDefect P Q g)⟩

end Pair

section Algebra

/-- **The deterministic step of the triangular expansion.** For reals `rᵢ ≥ 0`, `gᵢ`, put
`uᵢ = √rᵢ − 1`. If all `|uᵢ| ≤ δ ≤ 1/2`, `∑ (uᵢ − gᵢ/2)` is within `ε/12` of `m` with
`|2m + β| ≤ ε/6`, `∑ |uᵢ² − gᵢ²/4| < η/2` and `|∑ gᵢ²/4 − β| < η/2` with `η ≤ min(1, ε/3)` and
`4δ(β + 1) ≤ ε/3`, then all `rᵢ > 0` and `|∑ log rᵢ − ∑ gᵢ + 2β| ≤ ε`. (The constants are the
library's own.) -/
theorem triangular_lan_remainder_le_of_bounds {ι : Type*} [Fintype ι] (r g : ι → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) {ε δ η β m : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hη1 : η ≤ 1)
    (hηε : η ≤ ε / 3) (hδε : 4 * δ * (β + 1) ≤ ε / 3)
    (hu : ∀ i, |Real.sqrt (r i) - 1| ≤ δ)
    (hB : |∑ i, (Real.sqrt (r i) - 1 - g i / 2) - m| < ε / 12)
    (hc : |2 * m + β| ≤ ε / 6)
    (hC1 : ∑ i, |(Real.sqrt (r i) - 1) ^ 2 - (g i / 2) ^ 2| < η / 2)
    (hC2 : |∑ i, (g i / 2) ^ 2 - β| < η / 2) :
    (∀ i, 0 < r i) ∧ |∑ i, Real.log (r i) - ∑ i, g i + 2 * β| ≤ ε := by
  set u : ι → ℝ := fun i => Real.sqrt (r i) - 1 with hudef
  have hs : ∀ i, Real.sqrt (r i) = 1 + u i := fun i => by simp [u]
  have hspos : ∀ i, 0 < 1 + u i := fun i => by
    have : -δ ≤ u i := (abs_le.1 (hu i)).1
    linarith
  have hrpos : ∀ i, 0 < r i := fun i => by
    have := hspos i
    rw [← hs i] at this
    exact Real.sqrt_pos.1 this
  refine ⟨hrpos, ?_⟩
  have hlog : ∀ i, Real.log (r i) = 2 * Real.log (1 + u i) := fun i => by
    rw [← hs i]
    conv_lhs => rw [← Real.sq_sqrt (hr0 i)]
    rw [Real.log_pow]
    push_cast
    ring
  set A := 2 * ∑ i, (Real.log (1 + u i) - u i + u i ^ 2 / 2) with hA
  have hsplit : ∑ i, Real.log (r i) - ∑ i, g i + 2 * β =
      A + 2 * (∑ i, (u i - g i / 2) - m) + (2 * m + β) + (β - ∑ i, u i ^ 2) := by
    have e1 : ∑ i, Real.log (r i) = 2 * ∑ i, Real.log (1 + u i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hlog i
    rw [e1, hA]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  have hsumsq : |∑ i, u i ^ 2 - β| < η := by
    have h1 : |∑ i, u i ^ 2 - ∑ i, (g i / 2) ^ 2| < η / 2 := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_lt hC1
    calc |∑ i, u i ^ 2 - β|
        ≤ |∑ i, u i ^ 2 - ∑ i, (g i / 2) ^ 2| + |∑ i, (g i / 2) ^ 2 - β| := abs_sub_le _ _ _
      _ < η / 2 + η / 2 := add_lt_add h1 hC2
      _ = η := by ring
  have hAb : |A| ≤ ε / 3 := by
    have hu2 : ∑ i, u i ^ 2 ≤ β + 1 := by
      have := (abs_lt.1 hsumsq).2
      linarith
    calc |A| = 2 * |∑ i, (Real.log (1 + u i) - u i + u i ^ 2 / 2)| := by
          rw [hA, abs_mul, abs_two]
      _ ≤ 2 * ∑ i, 2 * |u i| ^ 3 := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact abs_log_one_add_sub_le ((hu i).trans hδ)
      _ ≤ 2 * ∑ i, 2 * (δ * u i ^ 2) := by
          gcongr with i
          rw [pow_succ', ← sq_abs (u i)]
          exact mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)
      _ = 4 * δ * ∑ i, u i ^ 2 := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 4 * δ * (β + 1) := by gcongr
      _ ≤ ε / 3 := hδε
  have hBb : |2 * (∑ i, (u i - g i / 2) - m)| ≤ ε / 6 := by
    rw [abs_mul, abs_two]
    have : |∑ i, (u i - g i / 2) - m| < ε / 12 := by simpa [u] using hB
    linarith
  rw [hsplit]
  calc |A + 2 * (∑ i, (u i - g i / 2) - m) + (2 * m + β) + (β - ∑ i, u i ^ 2)|
      ≤ |A| + |2 * (∑ i, (u i - g i / 2) - m)| + |2 * m + β| + |β - ∑ i, u i ^ 2| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_three _ _ _
    _ ≤ ε / 3 + ε / 6 + ε / 6 + η := by
        gcongr
        rw [abs_sub_comm]; exact hsumsq.le
    _ ≤ ε := by linarith

end Algebra

section WLLN

variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] {𝒳 : Type*} [MeasurableSpace 𝒳]
  {P : ∀ n, κ n → Measure 𝒳} [∀ n i, IsProbabilityMeasure (P n i)]

omit [∀ n, Fintype (κ n)] [MeasurableSpace 𝒳] [∀ n i, IsProbabilityMeasure (P n i)] in
/-- The truncated square `y² 1{|y| ≤ τ} = y² − y² 1{|y| > τ}` lies in `[0, τ²]` and its square is
at most `τ² y²`. -/
theorem sq_sub_indicator_bounds (τ y : ℝ) :
    0 ≤ y ^ 2 - {z : ℝ | τ < |z|}.indicator (fun z => z ^ 2) y ∧
      (y ^ 2 - {z : ℝ | τ < |z|}.indicator (fun z => z ^ 2) y) ^ 2 ≤ τ ^ 2 * y ^ 2 ∧
      y ^ 2 - {z : ℝ | τ < |z|}.indicator (fun z => z ^ 2) y ≤ τ ^ 2 := by
  by_cases h : τ < |y|
  · rw [indicator_of_mem (by exact h), sub_self]
    exact ⟨le_rfl, by rw [zero_pow two_ne_zero]; positivity, by positivity⟩
  · rw [indicator_of_notMem (by exact h), sub_zero]
    have h2 : y ^ 2 ≤ τ ^ 2 := by
      rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) (not_lt.1 h) 2
    refine ⟨sq_nonneg _, ?_, h2⟩
    rw [pow_two (y ^ 2)]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-- **Weak law of large numbers for the squares of a Lindeberg array.** If, for each `n`, the
`Yₙᵢ = gₙᵢ(Xₙᵢ)` are independent (`Xₙᵢ ~ Pₙᵢ`) with `∑ᵢ E Yₙᵢ² → v` and the Lindeberg condition
`∑ᵢ E Yₙᵢ² 1{|Yₙᵢ| > ε} → 0` holds, then `∑ᵢ Yₙᵢ² → v` in probability. (Truncation at a level
`τ`: Chebyshev's inequality for the truncated part, Markov's for the rest.) -/
theorem tendsto_measure_pi_abs_sum_sq_sub {g : ∀ n, κ n → 𝒳 → ℝ}
    (hgm : ∀ n i, Measurable (g n i)) (hg2 : ∀ n i, MemLp (g n i) 2 (P n i)) {v : ℝ}
    (hv : Tendsto (fun n => ∑ i, ∫ x, g n i x ^ 2 ∂P n i) atTop (𝓝 v))
    (hL : ∀ ε > 0, Tendsto (fun n => ∑ i,
      ∫ x, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (g n i x) ∂P n i) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => Measure.pi (P n) {y | a ≤ |∑ i, g n i (y i) ^ 2 - v|}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro K hK
  obtain ⟨k, -, hk0, hkK⟩ := ENNReal.lt_iff_exists_real_btwn.1 hK
  have hk : 0 < k := ENNReal.ofReal_pos.1 hk0
  set C := |v| + a with hCdef
  have hC : 0 < C := by positivity
  set τ := Real.sqrt (k * a ^ 2 / (32 * C)) with hτdef
  have hτ0 : 0 < τ := Real.sqrt_pos.2 (by positivity)
  have hτ2 : τ ^ 2 = k * a ^ 2 / (32 * C) := Real.sq_sqrt (by positivity)
  set T : ∀ n, κ n → 𝒳 → ℝ := fun n i x =>
    {z : ℝ | τ < |z|}.indicator (fun z => z ^ 2) (g n i x) with hTdef
  set W : ∀ n, κ n → 𝒳 → ℝ := fun n i x => g n i x ^ 2 - T n i x with hWdef
  have hTm : ∀ n i, Measurable (T n i) := fun n i =>
    (measurable_indicator_abs_lt_sq τ).comp (hgm n i)
  have hTi : ∀ n i, Integrable (T n i) (P n i) := fun n i =>
    integrable_indicator_abs_lt_sq (hg2 n i) τ
  have hT0 : ∀ n i x, 0 ≤ T n i x := fun n i x =>
    indicator_nonneg (fun y _ => sq_nonneg y) _
  have hWm : ∀ n i, Measurable (W n i) := fun n i => ((hgm n i).pow_const 2).sub (hTm n i)
  have hWb := fun n i x => sq_sub_indicator_bounds τ (g n i x)
  have hW2 : ∀ n i, MemLp (W n i) 2 (P n i) := fun n i =>
    MemLp.of_bound (hWm n i).aestronglyMeasurable (τ ^ 2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hWb n i x).1]; exact (hWb n i x).2.2)
  have hgi : ∀ n i, Integrable (fun x => g n i x ^ 2) (P n i) := fun n i =>
    (hg2 n i).integrable_sq
  have hevV : ∀ᶠ n in atTop, |∑ i, ∫ x, g n i x ^ 2 ∂P n i - v| < a / 4 :=
    (Metric.tendsto_nhds.1 hv) (a / 4) (by positivity) |>.mono fun n hn => by
      rwa [Real.dist_eq] at hn
  have hevT : ∀ᶠ n in atTop, ∑ i, ∫ x, T n i x ∂P n i < min (a / 4) (k * a / 8) :=
    (tendsto_order.1 (hL τ hτ0)).2 _ (lt_min (by positivity) (by positivity))
  filter_upwards [hevV, hevT] with n hV hTs
  have hVC : ∑ i, ∫ x, g n i x ^ 2 ∂P n i ≤ C := by
    have := (abs_lt.1 hV).2
    have : v ≤ |v| := le_abs_self v
    linarith
  have hWint : ∀ i, ∫ x, W n i x ∂P n i = ∫ x, g n i x ^ 2 ∂P n i - ∫ x, T n i x ∂P n i :=
    fun i => integral_sub (hgi n i) (hTi n i)
  have hsub : {y : κ n → 𝒳 | a ≤ |∑ i, g n i (y i) ^ 2 - v|} ⊆
      {y | a / 4 ≤ |∑ i, W n i (y i) - ∑ i, ∫ x, W n i x ∂P n i|} ∪
        {y | a / 4 ≤ ∑ i, T n i (y i)} := by
    intro y hy
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hc hy
    have e1 : ∑ i, g n i (y i) ^ 2 = ∑ i, W n i (y i) + ∑ i, T n i (y i) := by
      rw [← Finset.sum_add_distrib]; simp [hWdef]
    have e2 : ∑ i, ∫ x, W n i x ∂P n i =
        ∑ i, ∫ x, g n i x ^ 2 ∂P n i - ∑ i, ∫ x, T n i x ∂P n i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => hWint i
    have hTy : 0 ≤ ∑ i, T n i (y i) := Finset.sum_nonneg fun i _ => hT0 n i _
    have hTs0 : 0 ≤ ∑ i, ∫ x, T n i x ∂P n i :=
      Finset.sum_nonneg fun i _ => integral_nonneg (hT0 n i)
    have hmin : ∑ i, ∫ x, T n i x ∂P n i < a / 4 := hTs.trans_le (min_le_left _ _)
    rw [e1] at hy
    rw [e2] at hc
    have h1 := abs_lt.1 hc.1
    have h2 := abs_lt.1 hV
    rcases le_abs'.1 hy with h | h <;> linarith
  calc Measure.pi (P n) {y | a ≤ |∑ i, g n i (y i) ^ 2 - v|}
      ≤ Measure.pi (P n) {y | a / 4 ≤ |∑ i, W n i (y i) - ∑ i, ∫ x, W n i x ∂P n i|} +
          Measure.pi (P n) {y | a / 4 ≤ ∑ i, T n i (y i)} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((∑ i, ∫ x, W n i x ^ 2 ∂P n i) / (a / 4) ^ 2) +
          ENNReal.ofReal ((∑ i, ∫ x, T n i x ∂P n i) / (a / 4)) :=
        add_le_add (measure_pi_le_abs_sum_sub_le (hWm n) (hW2 n) (by positivity))
          (measure_pi_le_sum_le (hTm n) (hTi n) (hT0 n) (by positivity))
    _ ≤ ENNReal.ofReal (k / 2) + ENNReal.ofReal (k / 2) := by
        refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
        · rw [div_le_iff₀ (by positivity)]
          calc ∑ i, ∫ x, W n i x ^ 2 ∂P n i ≤ ∑ i, ∫ x, τ ^ 2 * g n i x ^ 2 ∂P n i :=
                Finset.sum_le_sum fun i _ => integral_mono ((hW2 n i).integrable_sq)
                  ((hgi n i).const_mul _) fun x => (hWb n i x).2.1
            _ = τ ^ 2 * ∑ i, ∫ x, g n i x ^ 2 ∂P n i := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
            _ ≤ τ ^ 2 * C := by gcongr
            _ = k / 2 * (a / 4) ^ 2 := by rw [hτ2]; field_simp; ring
        · rw [div_le_iff₀ (by positivity)]
          have := hTs.trans_le (min_le_right _ _)
          linarith
    _ = ENNReal.ofReal k := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    _ ≤ K := hkK.le

end WLLN

section LAN

variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] {𝒳 : Type*} [MeasurableSpace 𝒳]
  {P Q : ∀ n, κ n → Measure 𝒳} [∀ n i, IsProbabilityMeasure (P n i)]
  [∀ n i, IsProbabilityMeasure (Q n i)] {g : ∀ n, κ n → 𝒳 → ℝ} {σ2 : ℝ}

/-- **Lindeberg-type differentiability in quadratic mean of a triangular array.** For each `n`
the observations `Xₙᵢ` (`i ∈ κ n`) are independent with law `Pₙᵢ` under the null and `Qₙᵢ` under
the alternative; `gₙᵢ` are the scores. The conditions are: the scores are measurable, in
`L₂(Pₙᵢ)` and centered; the summed defect `∑ᵢ ∫ (dQₙᵢ^{1/2} − dPₙᵢ^{1/2} − ½ gₙᵢ dPₙᵢ^{1/2})²`
tends to zero (`dqmDefect`); `∑ᵢ Pₙᵢ gₙᵢ² → σ²`; and the Lindeberg condition
`∑ᵢ Pₙᵢ gₙᵢ² 1{|gₙᵢ| > ε} → 0` holds for every `ε > 0`.

This is the general form behind Lemma 3.11.16 of van der Vaart and Wellner (2023), p. 556, whose
proof shows that (3.11.14) and (3.11.15) give these conditions for `Pₙᵢ = P`, `Qₙᵢ = Pₙᵢ` and
`gₙᵢ = n^{-1/2} h(·, i/n)` and then refers to van der Vaart (1988), Proposition A.8,
Hájek and Šidák (1967) and Bickel et al. (1993). -/
structure TriangularDQM (P Q : ∀ n, κ n → Measure 𝒳) (g : ∀ n, κ n → 𝒳 → ℝ) (σ2 : ℝ) :
    Prop where
  measurable : ∀ n i, Measurable (g n i)
  memLp : ∀ n i, MemLp (g n i) 2 (P n i)
  integral_eq_zero : ∀ n i, ∫ x, g n i x ∂P n i = 0
  tendsto_defect : Tendsto (fun n => ∑ i, dqmDefect (P n i) (Q n i) (g n i)) atTop (𝓝 0)
  tendsto_variance : Tendsto (fun n => ∑ i, ∫ x, g n i x ^ 2 ∂P n i) atTop (𝓝 σ2)
  lindeberg : ∀ ε > 0, Tendsto (fun n => ∑ i,
    ∫ x, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (g n i x) ∂P n i) atTop (𝓝 0)

/-- The event, in `∏ᵢ 𝒳`, that all likelihood ratios `dQᵢ/dPᵢ(xᵢ)` are positive and the
remainder `Rₙ = ∑ᵢ log dQᵢ/dPᵢ(xᵢ) − ∑ᵢ gᵢ(xᵢ) + σ²/2` of the expansion is at most `ε` in
absolute value. -/
def triangularLanRemainderSmall {ι : Type*} [Fintype ι] (P Q : ι → Measure 𝒳)
    (g : ι → 𝒳 → ℝ) (σ2 ε : ℝ) : Set (ι → 𝒳) :=
  {x | (∀ i, 0 < likelihoodRatio (Q i) (P i) (x i)) ∧
    |∑ i, Real.log (likelihoodRatio (Q i) (P i) (x i)) - ∑ i, g i (x i) + σ2 / 2| ≤ ε}

namespace TriangularDQM

variable (hT : TriangularDQM P Q g σ2)
include hT

omit [∀ n i, IsProbabilityMeasure (P n i)] [∀ n i, IsProbabilityMeasure (Q n i)] in
theorem nonneg_variance : 0 ≤ σ2 :=
  ge_of_tendsto' hT.tendsto_variance fun _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

omit [∀ n i, IsProbabilityMeasure (P n i)] [∀ n i, IsProbabilityMeasure (Q n i)] in
/-- Eventually every defect in the row is finite. -/
theorem eventually_dqmDefect_ne_top :
    ∀ᶠ n in atTop, ∀ i, dqmDefect (P n i) (Q n i) (g n i) ≠ ∞ := by
  filter_upwards [hT.tendsto_defect.eventually (gt_mem_nhds zero_lt_one)] with n hn i
  exact ne_top_of_le_ne_top (hn.trans ENNReal.one_lt_top).ne
    (Finset.single_le_sum (f := fun i => dqmDefect (P n i) (Q n i) (g n i))
      (fun _ _ => zero_le) (Finset.mem_univ i))

omit [∀ n i, IsProbabilityMeasure (P n i)] [∀ n i, IsProbabilityMeasure (Q n i)] in
/-- The real sum of the defects tends to zero. -/
theorem tendsto_sum_toReal_dqmDefect :
    Tendsto (fun n => ∑ i, (dqmDefect (P n i) (Q n i) (g n i)).toReal) atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT.tendsto_defect
  rw [ENNReal.toReal_zero] at h
  refine h.congr' ?_
  filter_upwards [hT.eventually_dqmDefect_ne_top] with n hn
  exact ENNReal.toReal_sum fun i _ => hn i

/-- `∑ᵢ Pₙᵢ (√(dQₙᵢ/dPₙᵢ) − 1 − gₙᵢ/2)² → 0`. -/
theorem tendsto_sum_integral_sq_rootLRDev_sub :
    Tendsto (fun n => ∑ i, ∫ x, (rootLRDev (Q n i) (P n i) x - g n i x / 2) ^ 2 ∂P n i)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hT.tendsto_sum_toReal_dqmDefect
    (Eventually.of_forall fun n => Finset.sum_nonneg fun i _ =>
      integral_nonneg fun x => sq_nonneg _) ?_
  filter_upwards [hT.eventually_dqmDefect_ne_top] with n hn
  exact Finset.sum_le_sum fun i _ =>
    integral_sq_rootLRDev_sub_le (P n i) (Q n i) (hT.measurable n i) (hn i)

/-- `∑ᵢ (1 − Pₙᵢ dQₙᵢ/dPₙᵢ) → 0`. -/
theorem tendsto_sum_one_sub_integral_likelihoodRatio :
    Tendsto (fun n => ∑ i, (1 - ∫ x, likelihoodRatio (Q n i) (P n i) x ∂P n i)) atTop
      (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hT.tendsto_sum_toReal_dqmDefect ?_ ?_
  · filter_upwards [hT.eventually_dqmDefect_ne_top] with n hn
    exact Finset.sum_nonneg fun i _ =>
      (one_sub_integral_likelihoodRatio_le (P n i) (Q n i) (g n i) (hn i)).1
  · filter_upwards [hT.eventually_dqmDefect_ne_top] with n hn
    exact Finset.sum_le_sum fun i _ =>
      (one_sub_integral_likelihoodRatio_le (P n i) (Q n i) (g n i) (hn i)).2

theorem memLp_rootLRDev_sub (n : ℕ) (i : κ n) :
    MemLp (fun x => rootLRDev (Q n i) (P n i) x - g n i x / 2) 2 (P n i) :=
  (memLp_rootLRDev (P n i) (Q n i)).sub (memLp_div_two (hT.memLp n i))

/-- `∑ᵢ Pₙᵢ |uₙᵢ² − gₙᵢ²/4| → 0` for `uₙᵢ = √(dQₙᵢ/dPₙᵢ) − 1`. -/
theorem tendsto_sum_integral_abs_rootLRDev_sq_sub :
    Tendsto (fun n => ∑ i, ∫ x, |rootLRDev (Q n i) (P n i) x ^ 2 - (g n i x / 2) ^ 2| ∂P n i)
      atTop (𝓝 0) := by
  set e := fun n => ∑ i, ∫ x, (rootLRDev (Q n i) (P n i) x - g n i x / 2) ^ 2 ∂P n i
  have he := hT.tendsto_sum_integral_sq_rootLRDev_sub
  have hσ := hT.nonneg_variance
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le
    (Finset.sum_nonneg fun i _ => integral_nonneg fun x => abs_nonneg _), fun k hk => ?_⟩
  -- `|u² − v²| ≤ (1 + 1/c) (u − v)² + c v²`
  set c := k / (4 * (σ2 + 1)) with hcdef
  have hc : 0 < c := by positivity
  have hev1 : ∀ᶠ n in atTop, (1 + 1 / c) * e n < k / 2 := by
    have := he.const_mul (1 + 1 / c)
    rw [mul_zero] at this
    exact (tendsto_order.1 this).2 _ (by positivity)
  have hev2 : ∀ᶠ n in atTop, ∑ i, ∫ x, g n i x ^ 2 ∂P n i < σ2 + 1 :=
    (tendsto_order.1 hT.tendsto_variance).2 _ (by linarith)
  filter_upwards [hev1, hev2] with n h1 h2
  have hpt : ∀ i x, |rootLRDev (Q n i) (P n i) x ^ 2 - (g n i x / 2) ^ 2| ≤
      (1 + 1 / c) * (rootLRDev (Q n i) (P n i) x - g n i x / 2) ^ 2 + c / 4 * g n i x ^ 2 := by
    intro i x
    set u := rootLRDev (Q n i) (P n i) x
    set w := g n i x / 2
    have hw : c / 4 * g n i x ^ 2 = c * w ^ 2 := by simp only [w]; ring
    rw [hw]
    have key : u ^ 2 - w ^ 2 = (u - w) ^ 2 + 2 * ((u - w) * w) := by ring
    have hamgm : 2 * |(u - w) * w| ≤ 1 / c * (u - w) ^ 2 + c * w ^ 2 := by
      rw [abs_mul]
      have h0 : 0 ≤ (|u - w| / c - |w|) ^ 2 * c := by positivity
      have e1 : (|u - w| / c - |w|) ^ 2 * c =
          1 / c * |u - w| ^ 2 - 2 * (|u - w| * |w|) + c * |w| ^ 2 := by
        field_simp; ring
      rw [e1, sq_abs, sq_abs] at h0
      linarith
    rw [key]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]
    linarith
  have hint : ∀ i, Integrable (fun x => (1 + 1 / c) *
      (rootLRDev (Q n i) (P n i) x - g n i x / 2) ^ 2 + c / 4 * g n i x ^ 2) (P n i) :=
    fun i => ((hT.memLp_rootLRDev_sub n i).integrable_sq.const_mul _).add
      ((hT.memLp n i).integrable_sq.const_mul _)
  have hfin : c / 4 * (σ2 + 1) ≤ k / 2 := by
    rw [hcdef]
    have : k / (4 * (σ2 + 1)) / 4 * (σ2 + 1) = k / 16 := by field_simp; ring
    rw [this]
    linarith
  calc ∑ i, ∫ x, |rootLRDev (Q n i) (P n i) x ^ 2 - (g n i x / 2) ^ 2| ∂P n i
      ≤ ∑ i, ∫ x, ((1 + 1 / c) * (rootLRDev (Q n i) (P n i) x - g n i x / 2) ^ 2 +
          c / 4 * g n i x ^ 2) ∂P n i :=
        Finset.sum_le_sum fun i _ => integral_mono_of_nonneg
          (ae_of_all _ fun x => abs_nonneg _) (hint i) (ae_of_all _ (hpt i))
    _ = (1 + 1 / c) * e n + c / 4 * ∑ i, ∫ x, g n i x ^ 2 ∂P n i := by
        simp only [e, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_add ((hT.memLp_rootLRDev_sub n i).integrable_sq.const_mul _)
          ((hT.memLp n i).integrable_sq.const_mul _), integral_const_mul, integral_const_mul]
    _ < k / 2 + c / 4 * (σ2 + 1) := by gcongr
    _ ≤ k := by linarith

/-- With `mₙ = ∑ᵢ Pₙᵢ(uₙᵢ − gₙᵢ/2)`, `2mₙ + σ²/4 → 0`. -/
theorem tendsto_two_mul_sum_integral_rootLRDev_sub_add :
    Tendsto (fun n => 2 * ∑ i, ∫ x, (rootLRDev (Q n i) (P n i) x - g n i x / 2) ∂P n i +
      σ2 / 4) atTop (𝓝 0) := by
  set E := fun n => ∑ i, ∫ x, (rootLRDev (Q n i) (P n i) x ^ 2 - (g n i x / 2) ^ 2) ∂P n i
  have hE : Tendsto E atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hT.tendsto_sum_integral_abs_rootLRDev_sq_sub
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact abs_integral_le_integral_abs
  have hV4 : Tendsto (fun n => ∑ i, ∫ x, (g n i x / 2) ^ 2 ∂P n i) atTop (𝓝 (σ2 / 4)) := by
    refine (hT.tendsto_variance.div_const 4).congr fun n => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_div]
    congr 1; funext x; ring
  have hlim := ((hV4.sub_const (σ2 / 4)).add hE |>.add
    hT.tendsto_sum_one_sub_integral_likelihoodRatio).neg
  rw [sub_self, add_zero, add_zero, neg_zero] at hlim
  refine hlim.congr fun n => ?_
  have hu := fun i => memLp_rootLRDev (P n i) (Q n i)
  have hpair : ∀ i, 2 * ∫ x, (rootLRDev (Q n i) (P n i) x - g n i x / 2) ∂P n i =
      -(∫ x, rootLRDev (Q n i) (P n i) x ^ 2 ∂P n i +
        (1 - ∫ x, likelihoodRatio (Q n i) (P n i) x ∂P n i)) := by
    intro i
    rw [integral_sub ((hu i).integrable one_le_two) ((memLp_div_two (hT.memLp n i)).integrable
      one_le_two), integral_div, hT.integral_eq_zero n i, zero_div, sub_zero,
      two_mul_integral_rootLRDev]
  have hsq : ∀ i, ∫ x, rootLRDev (Q n i) (P n i) x ^ 2 ∂P n i =
      ∫ x, (g n i x / 2) ^ 2 ∂P n i +
        ∫ x, (rootLRDev (Q n i) (P n i) x ^ 2 - (g n i x / 2) ^ 2) ∂P n i := by
    intro i
    rw [integral_sub (hu i).integrable_sq (memLp_div_two (hT.memLp n i)).integrable_sq]
    ring
  simp only [E, Finset.mul_sum, hpair, hsq, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  ring

/-- **The triangular local asymptotic normality expansion, null half.** Under `TriangularDQM`,
with probability tending to one under `⊗ᵢ Pₙᵢ` all likelihood ratios `dQₙᵢ/dPₙᵢ(Xₙᵢ)` are
positive and
`∑ᵢ log dQₙᵢ/dPₙᵢ(Xₙᵢ) = ∑ᵢ gₙᵢ(Xₙᵢ) − σ²/2 + Rₙ` with `|Rₙ| ≤ ε`.

This is the general Lindeberg-type expansion that van der Vaart and Wellner (2023) invoke in the
proof of Lemma 3.11.16 (p. 556) through van der Vaart (1988), Proposition A.8. The proof extends
van der Vaart (1998), Theorem 7.2, to triangular arrays: Chebyshev's inequality controls
`∑ᵢ (uₙᵢ − gₙᵢ/2)(Xₙᵢ)`, Markov's inequality `∑ᵢ |uₙᵢ² − gₙᵢ²/4|(Xₙᵢ)`, the weak law
`tendsto_measure_pi_abs_sum_sq_sub` the sum `∑ᵢ gₙᵢ²(Xₙᵢ)`, a union bound with the Lindeberg
condition `maxᵢ |uₙᵢ(Xₙᵢ)|`, and `triangular_lan_remainder_le_of_bounds` the second-order
expansion of the logarithm. -/
theorem tendsto_measure_pi_compl_remainder {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Measure.pi (P n) (triangularLanRemainderSmall (P n) (Q n) (g n) σ2 ε)ᶜ)
      atTop (𝓝 0) := by
  have hσ := hT.nonneg_variance
  set β := σ2 / 4 with hβdef
  have hβ0 : 0 ≤ β := by positivity
  set δ := min (1 / 2 : ℝ) (ε / (12 * (β + 1))) with hδdef
  set η := min (1 : ℝ) (ε / 3) with hηdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hδ : δ ≤ 1 / 2 := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / 3 := min_le_right _ _
  have hδε : 4 * δ * (β + 1) ≤ ε / 3 := by
    have h1 : δ ≤ ε / (12 * (β + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set u : ∀ n, κ n → 𝒳 → ℝ := fun n i => rootLRDev (Q n i) (P n i) with hudef
  set d : ∀ n, κ n → 𝒳 → ℝ := fun n i x => u n i x - g n i x / 2 with hddef
  have hum : ∀ n i, Measurable (u n i) := fun n i => measurable_rootLRDev _ _
  have hdm : ∀ n i, Measurable (d n i) := fun n i =>
    (hum n i).sub ((hT.measurable n i).div_const 2)
  have hd2 : ∀ n i, MemLp (d n i) 2 (P n i) := hT.memLp_rootLRDev_sub
  set e : ℕ → ℝ := fun n => ∑ i, ∫ x, d n i x ^ 2 ∂P n i with hedef
  have he : Tendsto e atTop (𝓝 0) := hT.tendsto_sum_integral_sq_rootLRDev_sub
  set E : ℕ → ℝ := fun n => ∑ i, ∫ x, |u n i x ^ 2 - (g n i x / 2) ^ 2| ∂P n i with hEdef
  have hE : Tendsto E atTop (𝓝 0) := hT.tendsto_sum_integral_abs_rootLRDev_sq_sub
  set Λ : ℕ → ℝ := fun n => ∑ i,
    ∫ x, {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (g n i x) ∂P n i with hΛdef
  have hΛ : Tendsto Λ atTop (𝓝 0) := hT.lindeberg δ hδ0
  have hcn := hT.tendsto_two_mul_sum_integral_rootLRDev_sub_add
  -- the bounds and their limits
  have hT1 : Tendsto (fun n => ENNReal.ofReal (e n / (δ ^ 2 / 4)) +
      ENNReal.ofReal (Λ n / δ ^ 2)) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal (he.div_const (δ ^ 2 / 4))
    have h2 := ENNReal.tendsto_ofReal (hΛ.div_const (δ ^ 2))
    rw [zero_div, ENNReal.ofReal_zero] at h1 h2
    simpa using h1.add h2
  have hT2 : Tendsto (fun n => ENNReal.ofReal (e n / (ε / 12) ^ 2)) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal (he.div_const ((ε / 12) ^ 2))
    rwa [zero_div, ENNReal.ofReal_zero] at h1
  have hT3 : Tendsto (fun n => ENNReal.ofReal (E n / (η / 2))) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal (hE.div_const (η / 2))
    rwa [zero_div, ENNReal.ofReal_zero] at h1
  have hT4 := tendsto_measure_pi_abs_sum_sq_sub hT.measurable hT.memLp hT.tendsto_variance
    hT.lindeberg (mul_pos two_pos hη0)
  have hsum := ((hT1.add hT2).add hT3).add hT4
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Metric.tendsto_nhds.1 hcn (ε / 6) (by positivity)] with n hcnn
  set μ := Measure.pi (P n) with hμdef
  set m := ∑ i, ∫ x, d n i x ∂P n i with hmdef
  set A1 : κ n → Set 𝒳 := fun i => {x | δ < |u n i x|} with hA1def
  have hA1m : ∀ i, MeasurableSet (A1 i) := fun i =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hum n i))
  set E1 : Set (κ n → 𝒳) := {y | ∃ i, y i ∈ A1 i}
  set E2 : Set (κ n → 𝒳) := {y | ε / 12 ≤ |∑ i, d n i (y i) - m|}
  set E3 : Set (κ n → 𝒳) := {y | η / 2 ≤ ∑ i, |u n i (y i) ^ 2 - (g n i (y i) / 2) ^ 2|}
  set E4 : Set (κ n → 𝒳) := {y | 2 * η ≤ |∑ i, g n i (y i) ^ 2 - σ2|}
  have hsub : (triangularLanRemainderSmall (P n) (Q n) (g n) σ2 ε)ᶜ ⊆ E1 ∪ E2 ∪ E3 ∪ E4 := by
    intro y hy
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    apply hy
    have hu' : ∀ i, |Real.sqrt (likelihoodRatio (Q n i) (P n i) (y i)) - 1| ≤ δ := fun i => by
      by_contra hi
      exact h1 ⟨i, not_le.1 hi⟩
    have hC2 : |∑ i, (g n i (y i) / 2) ^ 2 - β| < η / 2 := by
      have e1 : ∑ i, (g n i (y i) / 2) ^ 2 - β = (∑ i, g n i (y i) ^ 2 - σ2) / 4 := by
        rw [hβdef, sub_div, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have := not_le.1 (show ¬ (2 * η ≤ |∑ i, g n i (y i) ^ 2 - σ2|) from h4)
      linarith
    have hc' : |2 * m + β| ≤ ε / 6 := by
      have := hcnn.le
      rwa [Real.dist_eq, sub_zero] at this
    obtain ⟨hpos, hle⟩ := triangular_lan_remainder_le_of_bounds
      (fun i => likelihoodRatio (Q n i) (P n i) (y i)) (fun i => g n i (y i))
      (fun i => likelihoodRatio_nonneg _ _ _) hδ0.le hδ hη1 hηε hδε hu' (not_le.1 h2) hc'
      (not_le.1 h3) hC2
    refine ⟨hpos, ?_⟩
    have : σ2 / 2 = 2 * β := by rw [hβdef]; ring
    rw [this]
    exact hle
  have hA1 : ∀ i, A1 i ⊆ {x | δ ^ 2 / 4 ≤ d n i x ^ 2} ∪
      {x | δ ^ 2 ≤ {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (g n i x)} := by
    intro i x hx
    by_contra H
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at H
    have hd' : |d n i x| < δ / 2 := by
      refine abs_lt_of_sq_lt_sq ?_ (by positivity)
      rw [div_pow]; norm_num; linarith [H.1]
    have hg' : |g n i x| ≤ δ := by
      by_contra hg
      rw [indicator_of_mem (show g n i x ∈ {y : ℝ | δ < |y|} from not_le.1 hg)] at H
      have : δ ^ 2 < g n i x ^ 2 := by
        rw [← sq_abs (g n i x)]
        exact pow_lt_pow_left₀ (not_le.1 hg) hδ0.le two_ne_zero
      linarith [H.2]
    have hx' : δ < |u n i x| := hx
    have : u n i x = d n i x + g n i x / 2 := by simp [hddef]
    rw [this] at hx'
    have := (abs_add_le (d n i x) (g n i x / 2)).trans_lt' hx'
    rw [abs_div, abs_two] at this
    linarith
  have hLi : ∀ i, Integrable (fun x =>
      {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2) (g n i x)) (P n i) := fun i =>
    integrable_indicator_abs_lt_sq (hT.memLp n i) δ
  calc μ (triangularLanRemainderSmall (P n) (Q n) (g n) σ2 ε)ᶜ
      ≤ μ (E1 ∪ E2 ∪ E3 ∪ E4) := measure_mono hsub
    _ ≤ μ (E1 ∪ E2 ∪ E3) + μ E4 := measure_union_le _ _
    _ ≤ μ (E1 ∪ E2) + μ E3 + μ E4 := by gcongr; exact measure_union_le _ _
    _ ≤ μ E1 + μ E2 + μ E3 + μ E4 := by gcongr; exact measure_union_le _ _
    _ ≤ (ENNReal.ofReal (e n / (δ ^ 2 / 4)) + ENNReal.ofReal (Λ n / δ ^ 2)) +
          ENNReal.ofReal (e n / (ε / 12) ^ 2) + ENNReal.ofReal (E n / (η / 2)) +
          μ {y | 2 * η ≤ |∑ i, g n i (y i) ^ 2 - σ2|} := by
        gcongr ?_ + ?_ + ?_ + ?_
        · refine (measure_pi_exists_mem_le_sum hA1m).trans ?_
          calc ∑ i, P n i (A1 i)
              ≤ ∑ i, (ENNReal.ofReal ((∫ x, d n i x ^ 2 ∂P n i) / (δ ^ 2 / 4)) +
                  ENNReal.ofReal ((∫ x, {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2)
                    (g n i x) ∂P n i) / δ ^ 2)) := by
                refine Finset.sum_le_sum fun i _ => ?_
                refine (measure_mono (hA1 i)).trans ((measure_union_le _ _).trans ?_)
                refine add_le_add ?_ ?_
                · exact measure_le_le_ofReal_integral_div (fun x => sq_nonneg _)
                    (hd2 n i).integrable_sq (by positivity)
                · exact measure_le_le_ofReal_integral_div
                    (fun x => indicator_nonneg (fun y _ => sq_nonneg y) _) (hLi i)
                    (by positivity)
            _ = _ := by
                rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg
                  (fun i _ => div_nonneg (integral_nonneg fun x => sq_nonneg _)
                    (by positivity)),
                  ← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (integral_nonneg
                    fun x => indicator_nonneg (fun y _ => sq_nonneg y) _) (by positivity)),
                  ← Finset.sum_div, ← Finset.sum_div]
        · exact measure_pi_le_abs_sum_sub_le (P := P n) (hdm n) (hd2 n) (t := ε / 12)
            (by positivity)
        · exact measure_pi_le_sum_le (fun i => continuous_abs.measurable.comp
            (((hum n i).pow_const 2).sub (((hT.measurable n i).div_const 2).pow_const 2)))
            (fun i => ((memLp_rootLRDev (P n i) (Q n i)).integrable_sq.sub
              (memLp_div_two (hT.memLp n i)).integrable_sq).abs)
            (fun i x => abs_nonneg _) (by positivity)
        · exact le_rfl

end TriangularDQM

end LAN

section Contiguity

variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] {𝒳 : Type*} [MeasurableSpace 𝒳]
  {P Q : ∀ n, κ n → Measure 𝒳} [∀ n i, IsProbabilityMeasure (P n i)]
  [∀ n i, IsProbabilityMeasure (Q n i)] {g : ∀ n, κ n → 𝒳 → ℝ} {σ2 : ℝ}

namespace TriangularDQM

variable (hT : TriangularDQM P Q g σ2)
include hT

omit [∀ n i, IsProbabilityMeasure (Q n i)] in
/-- **The central limit theorem for the linear term** (the last assertion of Lemma 3.11.16,
p. 556): under `⊗ᵢ Pₙᵢ`, `∑ᵢ gₙᵢ(Xₙᵢ) ⇝ N(0, σ²)` (the Lindeberg–Feller theorem). -/
theorem weakConv_sum :
    WeakConv (fun n => Measure.pi (P n)) (fun n y => ∑ i, g n i (y i)) atTop
      (gaussianReal 0 σ2.toNNReal) := by
  have hclt := tendstoInDistribution_sum_gaussianReal_of_lindeberg
    (P := fun n => Measure.pi (P n)) (Y := fun n i y => g n i (y i))
    (fun n => iIndepFun_pi (μ := P n) (X := g n) fun i => (hT.measurable n i).aemeasurable)
    (fun n i => (hT.memLp n i).comp_measurePreserving (measurePreserving_eval (P n) i))
    (fun n i => by
      rw [integral_comp_eval (μ := P n) (i := i) (hT.measurable n i).aestronglyMeasurable]
      exact hT.integral_eq_zero n i)
    (hT.tendsto_variance.congr fun n => Finset.sum_congr rfl fun i _ =>
      (integral_comp_eval (μ := P n) (i := i) (f := fun x => g n i x ^ 2)
        ((hT.measurable n i).pow_const 2).aestronglyMeasurable).symm)
    (fun ε hε => (hT.lindeberg ε hε).congr fun n => Finset.sum_congr rfl fun i _ =>
      (integral_comp_eval (μ := P n) (i := i)
        (f := fun x => {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (g n i x))
        ((measurable_indicator_abs_lt_sq ε).comp
          (hT.measurable n i)).aestronglyMeasurable).symm)
  have hmeas : ∀ n, Measurable fun y : κ n → 𝒳 => ∑ i, g n i (y i) := fun n =>
    Finset.measurable_sum _ fun i _ => (hT.measurable n i).comp (measurable_pi_apply i)
  have := (weakConv_iff_tendstoInDistribution (μ := fun n => Measure.pi (P n)) hmeas
    measurable_id).2 hclt
  rwa [Measure.map_id] at this

/-- Off a `⊗ᵢ Pₙᵢ`-null set, on the event `triangularLanRemainderSmall` the likelihood ratio of
the products is positive and its logarithm is within `ε` of `∑ᵢ gₙᵢ(xᵢ) − σ²/2`. -/
theorem tendsto_measure_pi_bad {ε : ℝ} (hε : 0 < ε) (T : ∀ n, Set (κ n → 𝒳))
    (hTsub : ∀ n y, y ∈ T n → y ∈ triangularLanRemainderSmall (P n) (Q n) (g n) σ2 ε →
      likelihoodRatio (Measure.pi (Q n)) (Measure.pi (P n)) y =
        ∏ i, likelihoodRatio (Q n i) (P n i) (y i) → False) :
    Tendsto (fun n => Measure.pi (P n) (T n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hT.tendsto_measure_pi_compl_remainder hε) (fun _ => zero_le) fun n => ?_
  have hbad : Measure.pi (P n) {y | likelihoodRatio (Measure.pi (Q n)) (Measure.pi (P n)) y ≠
      ∏ i, likelihoodRatio (Q n i) (P n i) (y i)} = 0 :=
    ae_iff.1 (likelihoodRatio_pi_ae_prod (P n) (Q n))
  calc Measure.pi (P n) (T n)
      ≤ Measure.pi (P n) ((triangularLanRemainderSmall (P n) (Q n) (g n) σ2 ε)ᶜ ∪
          {y | likelihoodRatio (Measure.pi (Q n)) (Measure.pi (P n)) y ≠
            ∏ i, likelihoodRatio (Q n i) (P n i) (y i)}) := by
        refine measure_mono fun y hy => ?_
        by_contra hc
        simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hc
        exact hTsub n y hy hc.1 hc.2
    _ ≤ _ := (measure_union_le _ _).trans (by rw [hbad, add_zero])

omit [∀ n i, IsProbabilityMeasure (P n i)] [∀ n i, IsProbabilityMeasure (Q n i)] hT in
theorem log_likelihoodRatio_pi_close {n : ℕ} {y : κ n → 𝒳} {ε : ℝ}
    (hy : y ∈ triangularLanRemainderSmall (P n) (Q n) (g n) σ2 ε)
    (hLR : likelihoodRatio (Measure.pi (Q n)) (Measure.pi (P n)) y =
      ∏ i, likelihoodRatio (Q n i) (P n i) (y i)) :
    0 < likelihoodRatio (Measure.pi (Q n)) (Measure.pi (P n)) y ∧
      |(∑ i, g n i (y i) + -σ2 / 2) -
        Real.log (likelihoodRatio (Measure.pi (Q n)) (Measure.pi (P n)) y)| ≤ ε := by
  obtain ⟨hpos, hle⟩ := hy
  refine ⟨hLR ▸ Finset.prod_pos fun i _ => hpos i, ?_⟩
  rw [hLR, Real.log_prod fun i _ => (hpos i).ne', abs_sub_comm]
  convert hle using 2
  ring

/-- **The log likelihood ratio is asymptotically `N(−σ²/2, σ²)` under the null** (Lemma 3.11.16
with the last assertion, p. 556): `log d(⊗ᵢ Qₙᵢ)/d(⊗ᵢ Pₙᵢ) ⇝ N(−σ²/2, σ²)` under `⊗ᵢ Pₙᵢ`. -/
theorem weakConv_log_likelihoodRatio :
    WeakConv (fun n => Measure.pi (P n))
      (fun n y => Real.log (likelihoodRatio (Measure.pi (Q n)) (Measure.pi (P n)) y)) atTop
      (gaussianReal (-σ2 / 2) σ2.toNNReal) := by
  have hc : Continuous fun x : ℝ => x + -σ2 / 2 := by fun_prop
  have h1 := hT.weakConv_sum.map hc
  rw [gaussianReal_map_add_const, zero_add] at h1
  refine h1.of_distTendstoOuterProb fun ε hε => hT.tendsto_measure_pi_bad (half_pos hε) _ ?_
  intro n y hy hlan hLR
  have h2 := (log_likelihoodRatio_pi_close hlan hLR).2
  simp only [mem_ofPred_eq, Real.dist_eq] at hy
  linarith

/-- Under the null, `d(⊗ᵢ Qₙᵢ)/d(⊗ᵢ Pₙᵢ) ⇝ e^{N(−σ²/2, σ²)}`. -/
theorem weakConv_likelihoodRatio :
    WeakConv (fun n => Measure.pi (P n))
      (fun n y => likelihoodRatio (Measure.pi (Q n)) (Measure.pi (P n)) y) atTop
      ((gaussianReal (-σ2 / 2) σ2.toNNReal).map Real.exp) := by
  have h1 := hT.weakConv_log_likelihoodRatio.map Real.continuous_exp
  refine h1.of_distTendstoOuterProb fun ε hε => hT.tendsto_measure_pi_bad one_pos _ ?_
  intro n y hy hlan hLR
  have h2 := (log_likelihoodRatio_pi_close hlan hLR).1
  simp only [mem_ofPred_eq, Real.dist_eq, Real.exp_log h2, sub_self, abs_zero] at hy
  linarith

/-- **Mutual contiguity** (Le Cam's first lemma in its log-normal form, Example 3.11.6,
p. 552, applied to Lemma 3.11.16): `⊗ᵢ Qₙᵢ ◁▷ ⊗ᵢ Pₙᵢ`. -/
theorem mutuallyContiguous :
    MutuallyContiguous (fun n => Measure.pi (Q n)) (fun n => Measure.pi (P n)) atTop :=
  (contiguous_of_logNormal hT.weakConv_likelihoodRatio).2.2
    (by rw [Real.coe_toNNReal _ hT.nonneg_variance])

/-- **The triangular local asymptotic normality expansion, alternative half**: the remainder
also tends to zero in probability under `⊗ᵢ Qₙᵢ` (by contiguity). -/
theorem tendsto_measure_pi_alt_compl_remainder {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Measure.pi (Q n) (triangularLanRemainderSmall (P n) (Q n) (g n) σ2 ε)ᶜ)
      atTop (𝓝 0) :=
  hT.mutuallyContiguous.2.tendsto_measure le_rfl _ (hT.tendsto_measure_pi_compl_remainder hε)

end TriangularDQM

end Contiguity

section L2Approx

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- If `∫ (fₙ − f)² → 0` (lower integral) and `f ∈ L₂(ν)` with `fₙ` measurable, then
eventually `fₙ − f ∈ L₂(ν)` and `∫ (fₙ − f)² → 0` (real integral). -/
theorem eventually_memLp_sub_and_tendsto_integral_sq {f : ℕ → α → ℝ} {f₀ : α → ℝ}
    (hfm : ∀ n, Measurable (f n)) (hf₀ : MemLp f₀ 2 ν)
    (hlim : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal ((f n x - f₀ x) ^ 2) ∂ν) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, MemLp (fun x => f n x - f₀ x) 2 ν) ∧
      Tendsto (fun n => ∫ x, (f n x - f₀ x) ^ 2 ∂ν) atTop (𝓝 0) := by
  have hm : ∀ n, AEStronglyMeasurable (fun x => f n x - f₀ x) ν := fun n =>
    (hfm n).aestronglyMeasurable.sub hf₀.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    refine (memLp_two_iff_integrable_sq (hm n)).2 ⟨(hm n).pow 2, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)).2
      (hn.trans ENNReal.one_lt_top)
  · have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at this
    refine this.congr fun n => ?_
    rw [Function.comp_apply]
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      ((hm n).pow 2)).symm

/-- `L₂` convergence of `fₙ` to `f` gives convergence of the second moments. -/
theorem tendsto_integral_sq_of_tendsto_lintegral_sq_sub {f : ℕ → α → ℝ} {f₀ : α → ℝ}
    (hfm : ∀ n, Measurable (f n)) (hf₀ : MemLp f₀ 2 ν)
    (hlim : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal ((f n x - f₀ x) ^ 2) ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ^ 2 ∂ν) atTop (𝓝 (∫ x, f₀ x ^ 2 ∂ν)) := by
  obtain ⟨hd, he⟩ := eventually_memLp_sub_and_tendsto_integral_sq hfm hf₀ hlim
  have hdb := tendsto_integral_abs_mul_of_tendsto_integral_sq hd hf₀ he
  have hl : Tendsto (fun n => ∫ x, (f n x - f₀ x) ^ 2 ∂ν +
      2 * ∫ x, |(f n x - f₀ x) * f₀ x| ∂ν) atTop (𝓝 0) := by
    simpa using he.add (hdb.const_mul 2)
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ hl)
  filter_upwards [hd] with n hdn
  have hfn : MemLp (f n) 2 ν := (hdn.add hf₀).ae_eq (ae_of_all _ fun x => by simp)
  have hi1 : Integrable (fun x => 2 * |(f n x - f₀ x) * f₀ x|) ν :=
    ((hdn.integrable_mul hf₀).abs).const_mul 2
  rw [Real.norm_eq_abs, ← integral_sub hfn.integrable_sq hf₀.integrable_sq, ← integral_const_mul,
    ← integral_add hdn.integrable_sq hi1]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun x => abs_nonneg _) (hdn.integrable_sq.add hi1) (ae_of_all _ fun x => ?_))
  show |f n x ^ 2 - f₀ x ^ 2| ≤ (f n x - f₀ x) ^ 2 + 2 * |(f n x - f₀ x) * f₀ x|
  have : f n x ^ 2 - f₀ x ^ 2 = (f n x - f₀ x) ^ 2 + 2 * ((f n x - f₀ x) * f₀ x) := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]

omit [MeasurableSpace α] in
/-- `a² 1{|a| > c} ≤ 4 b² 1{|b| > c/2} + 4 (a − b)²` for `c ≥ 0`. -/
theorem indicator_sq_le_four_mul_add (c a b : ℝ) :
    {y : ℝ | c < |y|}.indicator (fun y => y ^ 2) a ≤
      4 * {y : ℝ | c / 2 < |y|}.indicator (fun y => y ^ 2) b + 4 * (a - b) ^ 2 := by
  have hI : 0 ≤ {y : ℝ | c / 2 < |y|}.indicator (fun y => y ^ 2) b :=
    indicator_nonneg (fun y _ => sq_nonneg y) _
  by_cases ha : c < |a|
  · rw [indicator_of_mem (show a ∈ {y : ℝ | c < |y|} from ha)]
    by_cases hb : c / 2 < |b|
    · rw [indicator_of_mem (show b ∈ {y : ℝ | c / 2 < |y|} from hb)]
      nlinarith [sq_nonneg (a - 2 * b), sq_nonneg (a + b), sq_nonneg (a - b)]
    · rw [indicator_of_notMem (show b ∉ {y : ℝ | c / 2 < |y|} from hb), mul_zero, zero_add]
      have h1 : |a| ≤ 2 * |a - b| := by
        have := abs_sub_abs_le_abs_sub a b
        linarith [not_lt.1 hb]
      have h2 : |a| ^ 2 ≤ (2 * |a - b|) ^ 2 := pow_le_pow_left₀ (abs_nonneg a) h1 2
      rw [sq_abs, mul_pow, sq_abs] at h2
      linarith
  · rw [indicator_of_notMem (show a ∉ {y : ℝ | c < |y|} from ha)]
    positivity

/-- **Dominated convergence for the Lindeberg function**: if `f ∈ L₂(ν)` and `cₙ → ∞` then
`∫ f² 1{|f| > cₙ} dν → 0`. -/
theorem tendsto_integral_indicator_sq_of_tendsto_atTop {f : α → ℝ} (hf : MemLp f 2 ν)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    Tendsto (fun n => ∫ x, {y : ℝ | c n < |y|}.indicator (fun y => y ^ 2) (f x) ∂ν) atTop
      (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := ν) (fun x => f x ^ 2)
    (F := fun n x => {y : ℝ | c n < |y|}.indicator (fun y => y ^ 2) (f x)) (f := fun _ => 0)
    (fun n => ((measurable_indicator_abs_lt_sq (c n)).comp_aemeasurable
      hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
    hf.integrable_sq
    (fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun y _ => sq_nonneg y) _)]
      exact indicator_le_self' (fun y _ => sq_nonneg y) _)
    (ae_of_all _ fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hc.eventually_ge_atTop |f x|] with n hn
      rw [indicator_of_notMem (show f x ∉ {y : ℝ | c n < |y|} from not_lt.2 hn)])
  simpa using this

/-- `L₂` convergence of `fₙ` to `f` and `cₙ → ∞` give `∫ fₙ² 1{|fₙ| > cₙ} → 0`
(uniform integrability of `fₙ²`). -/
theorem tendsto_integral_indicator_sq_of_tendsto_lintegral_sq_sub {f : ℕ → α → ℝ}
    {f₀ : α → ℝ} (hfm : ∀ n, Measurable (f n)) (hf₀ : MemLp f₀ 2 ν)
    (hlim : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal ((f n x - f₀ x) ^ 2) ∂ν) atTop (𝓝 0))
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    Tendsto (fun n => ∫ x, {y : ℝ | c n < |y|}.indicator (fun y => y ^ 2) (f n x) ∂ν) atTop
      (𝓝 0) := by
  obtain ⟨hd, he⟩ := eventually_memLp_sub_and_tendsto_integral_sq hfm hf₀ hlim
  have h1 := tendsto_integral_indicator_sq_of_tendsto_atTop hf₀
    (hc.atTop_div_const two_pos)
  have hl := (h1.const_mul 4).add (he.const_mul 4)
  rw [mul_zero, add_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun n => integral_nonneg fun x =>
      indicator_nonneg (fun y _ => sq_nonneg y) _) ?_
  filter_upwards [hd] with n hdn
  have hfn : MemLp (f n) 2 ν := (hdn.add hf₀).ae_eq (ae_of_all _ fun x => by simp)
  have hi1 : Integrable (fun x => 4 *
      {y : ℝ | c n / 2 < |y|}.indicator (fun y => y ^ 2) (f₀ x)) ν :=
    (integrable_indicator_abs_lt_sq hf₀ _).const_mul 4
  have hi2 : Integrable (fun x => 4 * (f n x - f₀ x) ^ 2) ν := hdn.integrable_sq.const_mul 4
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
  exact integral_mono (integrable_indicator_abs_lt_sq hfn _) (hi1.add hi2)
    fun x => indicator_sq_le_four_mul_add (c n) (f n x) (f₀ x)

end L2Approx

section Step

/-- On `((i)/n, (i+1)/n]` the step index `⌈nt⌉₊` equals `i + 1`. -/
theorem natCeil_mul_eq_of_mem_Ioc {n i : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) : ⌈(n : ℝ) * t⌉₊ = i + 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : (i : ℝ) < n * t := by
    have := ht.1; rw [div_lt_iff₀ hn0] at this; linarith
  have hle : n * t ≤ (i : ℝ) + 1 := by
    have := ht.2; rw [le_div_iff₀ hn0] at this; linarith
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero i)]
  refine ⟨?_, ?_⟩
  · rw [Nat.succ_sub_one]; exact hlt
  · push_cast; exact hle

theorem Ioc_zero_one_eq_iUnion {n : ℕ} (hn : 0 < n) :
    Ioc (0 : ℝ) 1 = ⋃ i : Fin n, Ioc (((i : ℕ) : ℝ) / n) ((((i : ℕ) : ℝ) + 1) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  ext t
  simp only [mem_Ioc, mem_iUnion]
  constructor
  · rintro ⟨ht0, ht1⟩
    set k := ⌈(n : ℝ) * t⌉₊ with hk
    have hnt : 0 < (n : ℝ) * t := mul_pos hn0 ht0
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (by
      rw [hk]; exact (Nat.ceil_pos.2 hnt).ne')
    have hkn : k ≤ n := Nat.ceil_le.2 (by nlinarith)
    have hle : (n : ℝ) * t ≤ k := Nat.le_ceil _
    have hlt : (k : ℝ) < n * t + 1 := Nat.ceil_lt_add_one hnt.le
    refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
    · rw [div_lt_iff₀ hn0, Nat.cast_sub hk1]; push_cast; linarith
    · rw [le_div_iff₀ hn0, Nat.cast_sub hk1]; push_cast; linarith
  · rintro ⟨i, h1, h2⟩
    have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    refine ⟨lt_of_le_of_lt (by positivity) h1, h2.trans ?_⟩
    rw [div_le_one hn0]; exact hi

/-- **Integrals of step functions in the time variable.** For `n ≥ 1` and any
`ψ : ℝ → ℝ≥0∞`, `∫_{[0,1]} ψ(⌈nt⌉₊/n) dt = n⁻¹ ∑_{i<n} ψ((i+1)/n)`. -/
theorem lintegral_Icc_natCeil_eq {n : ℕ} (hn : 0 < n) (ψ : ℝ → ℝ≥0∞) :
    ∫⁻ t in Icc (0 : ℝ) 1, ψ (⌈(n : ℝ) * t⌉₊ / n) =
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ψ ((((i : ℕ) : ℝ) + 1) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← setLIntegral_congr (Ioc_ae_eq_Icc (μ := volume)), Ioc_zero_one_eq_iUnion hn,
    lintegral_iUnion (fun i => measurableSet_Ioc) ?_, tsum_fintype, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [setLIntegral_congr_fun measurableSet_Ioc (fun t ht => by
      rw [natCeil_mul_eq_of_mem_Ioc hn ht]), setLIntegral_const, Real.volume_Ioc, mul_comm]
    congr 1
    rw [← sub_div, add_sub_cancel_left, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn0,
      one_div]
    push_cast
    ring_nf
  · intro i j hij
    refine Set.disjoint_left.2 fun t hti htj => hij ?_
    have h1 := natCeil_mul_eq_of_mem_Ioc hn hti
    have h2 := natCeil_mul_eq_of_mem_Ioc hn htj
    exact Fin.ext (by omega)

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- The step approximation `hₙ(x, t) = h(x, ⌈nt⌉₊/n)` of a function `h(x, t)` (for `t ∈ (0, 1]`
it is `h(x, i/n)` on `((i − 1)/n, i/n]`, the discretization of (3.11.15), van der Vaart and
Wellner (2023), p. 556; the value at `t = 0`, a null set, is `h(x, 0)` instead of the book's
`0`). -/
noncomputable def stepApprox (h : 𝒳 → ℝ → ℝ) (n : ℕ) (x : 𝒳) (t : ℝ) : ℝ :=
  h x (⌈(n : ℝ) * t⌉₊ / n)

theorem measurable_stepApprox {h : 𝒳 → ℝ → ℝ} (hhm : Measurable (Function.uncurry h))
    (n : ℕ) : Measurable (Function.uncurry (stepApprox h n)) :=
  hhm.comp (measurable_fst.prodMk ((measurable_from_nat (f := fun k : ℕ => (k : ℝ) / n)).comp
    (Measurable.nat_ceil (measurable_const.mul measurable_snd))))

omit [IsProbabilityMeasure P] in
/-- **Integrals of the step approximation**: for `n ≥ 1` and a measurable
`F : 𝒳 × ℝ → ℝ≥0∞`, `(P × λ)F(x, ⌈nt⌉₊/n) = n⁻¹ ∑_{i<n} P F(·, (i+1)/n)` (with `λ` Lebesgue
measure on `[0, 1]`). -/
theorem lintegral_prod_natCeil_eq {n : ℕ} (hn : 0 < n) {F : 𝒳 → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ z, F z.1 (⌈(n : ℝ) * z.2⌉₊ / n) ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) =
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ x, F x ((((i : ℕ) : ℝ) + 1) / n) ∂P := by
  have hm : Measurable fun z : 𝒳 × ℝ => F z.1 (⌈(n : ℝ) * z.2⌉₊ / n) :=
    hF.comp (measurable_fst.prodMk ((measurable_from_nat (f := fun k : ℕ => (k : ℝ) / n)).comp
      (Measurable.nat_ceil (measurable_const.mul measurable_snd))))
  have hFi : ∀ i : Fin n, Measurable fun x => F x ((((i : ℕ) : ℝ) + 1) / n) := fun i =>
    hF.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_Icc_natCeil_eq hn]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast hn.ne')),
    lintegral_finsetSum _ fun i _ => hFi i]

omit [IsProbabilityMeasure P] in
/-- The real form of `lintegral_prod_natCeil_eq` for a nonnegative `G` whose slices
`G(·, (i+1)/n)` are `P`-integrable. -/
theorem integral_prod_natCeil_eq {n : ℕ} (hn : 0 < n) {G : 𝒳 → ℝ → ℝ}
    (hG : Measurable (Function.uncurry G)) (hG0 : ∀ x t, 0 ≤ G x t)
    (hGi : ∀ i : Fin n, Integrable (fun x => G x ((((i : ℕ) : ℝ) + 1) / n)) P) :
    ∫ z, G z.1 (⌈(n : ℝ) * z.2⌉₊ / n) ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, G x ((((i : ℕ) : ℝ) + 1) / n) ∂P := by
  have hm : Measurable fun z : 𝒳 × ℝ => G z.1 (⌈(n : ℝ) * z.2⌉₊ / n) :=
    hG.comp (measurable_fst.prodMk ((measurable_from_nat (f := fun k : ℕ => (k : ℝ) / n)).comp
      (Measurable.nat_ceil (measurable_const.mul measurable_snd))))
  have hF : Measurable (Function.uncurry fun x t => ENNReal.ofReal (G x t)) :=
    ENNReal.measurable_ofReal.comp hG
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => hG0 _ _) hm.aestronglyMeasurable]
  have := lintegral_prod_natCeil_eq (P := P) hn hF
  have hfin : ∀ i : Fin n, ∫⁻ x, ENNReal.ofReal (G x ((((i : ℕ) : ℝ) + 1) / n)) ∂P ≠ ∞ :=
    fun i => (hGi i).lintegral_lt_top.ne
  rw [this, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ => hfin i]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => hG0 _ _)
    (hGi i).aestronglyMeasurable]

end Step

section Book

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Condition (3.11.14)** (van der Vaart and Wellner (2023), p. 556) for a triangular array
`Pₙᵢ` (`i ∈ Fin n`; the library's `i` is the book's `i + 1`) and a function `h(x, t)`:
`n⁻¹ ∑ᵢ ∫ [√n (dPₙᵢ^{1/2} − dP^{1/2}) − ½ h(·, i/n) dP^{1/2}]² → 0`. Square-root densities are
taken with respect to `P + Pₙᵢ` and the integral is a lower Lebesgue integral, as in
`DifferentiableInQuadraticMean`. -/
def ArrayDifferentiableInQuadraticMean (P : Measure 𝒳) (Pn : ∀ n, Fin n → Measure 𝒳)
    (h : 𝒳 → ℝ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ x, ENNReal.ofReal ((Real.sqrt n *
      (Real.sqrt ((Pn n i).rnDeriv (P + Pn n i) x).toReal -
        Real.sqrt (P.rnDeriv (P + Pn n i) x).toReal) -
      h x ((((i : ℕ) : ℝ) + 1) / n) / 2 * Real.sqrt (P.rnDeriv (P + Pn n i) x).toReal) ^ 2)
      ∂(P + Pn n i)) atTop (𝓝 0)

/-- **Condition (3.11.15)** (p. 556): the discretizations `hₙ(x, t) = h(x, ⌈nt⌉₊/n)`
(`stepApprox`) converge to `h` in `L₂(P × λ)`, `λ` Lebesgue measure on `[0, 1]`. -/
def TendstoStepApprox (P : Measure 𝒳) (h : 𝒳 → ℝ → ℝ) : Prop :=
  Tendsto (fun n => ∫⁻ z, ENNReal.ofReal ((stepApprox h n z.1 z.2 - h z.1 z.2) ^ 2)
    ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1)))) atTop (𝓝 0)

/-- The scores of the change-point array: `gₙᵢ = n^{-1/2} h(·, (i+1)/n)`. -/
noncomputable def arrayScore (h : 𝒳 → ℝ → ℝ) (n : ℕ) (i : Fin n) (x : 𝒳) : ℝ :=
  h x ((((i : ℕ) : ℝ) + 1) / n) / Real.sqrt n

theorem mem_Icc_succ_div {n : ℕ} (i : Fin n) : (((i : ℕ) : ℝ) + 1) / n ∈ Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  exact ⟨by positivity, (div_le_one hn).2 hi⟩

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {Pn : ∀ n, Fin n → Measure 𝒳}
  [∀ n i, IsProbabilityMeasure (Pn n i)] {h : 𝒳 → ℝ → ℝ}

omit [IsProbabilityMeasure P] [∀ n i, IsProbabilityMeasure (Pn n i)] in
/-- **Lemma 3.11.16, the reduction** (van der Vaart and Wellner (2023), p. 556, first part of the
proof): (3.11.14) and (3.11.15), with `h ∈ L₂(P × λ)` and `∫ h(x, t) dP(x) = 0` for every `t`,
give `TriangularDQM` for the null laws `P`, the alternatives `Pₙᵢ`, the scores
`n^{-1/2} h(·, i/n)` and `σ² = (P × λ)h²`; in particular `(P × λ)hₙ² → (P × λ)h²` and the
Lindeberg condition holds.

Hypotheses beyond the book: `h` is jointly measurable, and each slice `h(·, t)`, `t ∈ [0, 1]`, is
in `L₂(P)` (the book's centring presupposes integrable slices; `L₂` slices for every `t` is a
strengthening, used so that the scores are in `L₂` for every `n`). -/
theorem triangularDQM_of_arrayDifferentiableInQuadraticMean
    (hhm : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (hslice2 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (fun x => h x t) 2 P)
    (hslice0 : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x, h x t ∂P = 0)
    (h14 : ArrayDifferentiableInQuadraticMean P Pn h) (h15 : TendstoStepApprox P h) :
    TriangularDQM (fun n (_ : Fin n) => P) Pn (arrayScore h)
      (∫ z, h z.1 z.2 ^ 2 ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1)))) := by
  set ν := P.prod (volume.restrict (Icc (0 : ℝ) 1)) with hνdef
  have hsm : ∀ t, Measurable fun x => h x t := fun t =>
    hhm.comp (measurable_id.prodMk measurable_const)
  have hgm : ∀ n i, Measurable (arrayScore h n i) := fun n i => (hsm _).div_const _
  have hstepm := measurable_stepApprox hhm
  have hlim2 := tendsto_integral_sq_of_tendsto_lintegral_sq_sub (f₀ := Function.uncurry h)
    (f := fun n => Function.uncurry (stepApprox h n)) hstepm hh2 h15
  have hsl2 : ∀ n (i : Fin n), MemLp (fun x => h x ((((i : ℕ) : ℝ) + 1) / n)) 2 P := fun n i =>
    hslice2 _ (mem_Icc_succ_div i)
  refine ⟨hgm, fun n i => ?_, fun n i => ?_, ?_, ?_, ?_⟩
  · show MemLp (fun x => h x ((((i : ℕ) : ℝ) + 1) / n) / Real.sqrt n) 2 P
    simpa only [div_eq_mul_inv] using (hsl2 n i).mul_const (Real.sqrt n)⁻¹
  · show ∫ x, h x ((((i : ℕ) : ℝ) + 1) / n) / Real.sqrt n ∂P = 0
    rw [integral_div, hslice0 _ (mem_Icc_succ_div i), zero_div]
  · refine h14.congr fun n => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast i.pos
    have hq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    rw [dqmDefect, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast i.pos.ne'))]
    · refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn0,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hn0.le)]
      congr 1
      simp only [arrayScore]
      field_simp
      rw [Real.sq_sqrt hn0.le]
  · refine hlim2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine Eq.trans (b := ∫ z, h z.1 (⌈(n : ℝ) * z.2⌉₊ / n) ^ 2 ∂ν) rfl ?_
    rw [integral_prod_natCeil_eq (G := fun x t => h x t ^ 2) hn
      ((hhm.pow_const 2)) (fun x t => sq_nonneg _) fun i => (hsl2 n i).integrable_sq,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    congr 1; funext x
    simp only [arrayScore, div_pow, Real.sq_sqrt hn0.le]
    field_simp
  · intro ε hε
    have hc : Tendsto (fun n : ℕ => ε * Real.sqrt n) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
    have hL := tendsto_integral_indicator_sq_of_tendsto_lintegral_sq_sub (f₀ := Function.uncurry h)
      (f := fun n => Function.uncurry (stepApprox h n)) hstepm hh2 h15 hc
    refine hL.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    refine Eq.trans (b := ∫ z, {y : ℝ | ε * Real.sqrt n < |y|}.indicator (fun y => y ^ 2)
      (h z.1 (⌈(n : ℝ) * z.2⌉₊ / n)) ∂ν) rfl ?_
    rw [integral_prod_natCeil_eq (G := fun x t =>
        {y : ℝ | ε * Real.sqrt n < |y|}.indicator (fun y => y ^ 2) (h x t)) hn
      ((measurable_indicator_abs_lt_sq _).comp hhm)
      (fun x t => indicator_nonneg (fun y _ => sq_nonneg y) _)
      fun i => integrable_indicator_abs_lt_sq (hsl2 n i) _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    congr 1; funext x
    have := indicator_abs_lt_sq_const_mul (inv_pos.2 hq) ε (h x ((((i : ℕ) : ℝ) + 1) / n))
    simp only [arrayScore, div_eq_mul_inv, mul_comm _ (Real.sqrt n)⁻¹] at this ⊢
    rw [this, inv_pow, Real.sq_sqrt hn0.le, inv_inv]

/-- **Lemma 3.11.16** (van der Vaart and Wellner (2023), p. 556). Under (3.11.14) and (3.11.15),
with `h ∈ L₂(P × λ)` and `∫ h(x, t) dP(x) = 0` for every `t ∈ [0, 1]`:
`∑ᵢ log dPₙᵢ/dP(Xₙᵢ) = n^{-1/2} ∑ᵢ h(Xₙᵢ, i/n) − ½ (P × λ)h² + Rₙ` with `Rₙ → 0` in probability
under both `Pⁿ` and `Pₙ = ⊗ᵢ Pₙᵢ`, and `n^{-1/2} ∑ᵢ h(Xₙᵢ, i/n) ⇝ N(0, (P × λ)h²)` under `Pⁿ`;
moreover `Pₙ ◁▷ Pⁿ`. The library's `i ∈ Fin n` is the book's `i + 1`.

The book's proof derives the variance convergence and the Lindeberg condition and then refers to
van der Vaart (1988), Proposition A.8; here that step is the triangular expansion
`TriangularDQM.tendsto_measure_pi_compl_remainder`, proved in this file. Hypotheses beyond the
book are those of `triangularDQM_of_arrayDifferentiableInQuadraticMean`: joint measurability of
`h`, and `L₂(P)` slices for every `t` (the book's centring presupposes integrable slices; `L₂`
slices is a strengthening, used so that the scores are in `L₂` for every `n`). -/
theorem lanExpansion_of_arrayDifferentiableInQuadraticMean
    (hhm : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (hslice2 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (fun x => h x t) 2 P)
    (hslice0 : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x, h x t ∂P = 0)
    (h14 : ArrayDifferentiableInQuadraticMean P Pn h) (h15 : TendstoStepApprox P h) :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (triangularLanRemainderSmall
        (fun _ => P) (Pn n) (arrayScore h n)
        (∫ z, h z.1 z.2 ^ 2 ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1)))) ε)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n => Measure.pi (Pn n) (triangularLanRemainderSmall
        (fun _ => P) (Pn n) (arrayScore h n)
        (∫ z, h z.1 z.2 ^ 2 ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1)))) ε)ᶜ) atTop (𝓝 0)) ∧
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y => ∑ i, arrayScore h n i (y i)) atTop
      (gaussianReal 0 (∫ z, h z.1 z.2 ^ 2 ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1)))).toNNReal) ∧
    MutuallyContiguous (fun n => Measure.pi (Pn n)) (fun n => Measure.pi fun _ : Fin n => P)
      atTop := by
  have hT := triangularDQM_of_arrayDifferentiableInQuadraticMean hhm hh2 hslice2 hslice0 h14 h15
  exact ⟨fun ε hε => ⟨hT.tendsto_measure_pi_compl_remainder hε,
    hT.tendsto_measure_pi_alt_compl_remainder hε⟩, hT.weakConv_sum, hT.mutuallyContiguous⟩

end Book

end EmpiricalProcess
