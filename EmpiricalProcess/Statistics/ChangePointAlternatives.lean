/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LANTriangular
import EmpiricalProcess.Statistics.ContiguousAlternativesCentred
import EmpiricalProcess.Literature.FangSantosContiguity

/-!
# Change-point alternatives

van der Vaart and Wellner (2023), §3.11.2, pp. 556–558: Theorem 3.11.17 (in part) and
Example 3.11.18. The triangular local asymptotic normality expansion (Lemma 3.11.16) and the
conditions (3.11.14)–(3.11.15) are in `EmpiricalProcess.Statistics.LANTriangular`.

## Main results

* **Example 3.11.18**: `changePointArray P Pₙ t` (`Pₙᵢ = P` for `i ≤ ⌊nt⌋`, `Pₙ` after) and
  `changePointScore h t` (`h(x, s) = h(x) 1{s > t}`) satisfy (3.11.14)
  (`arrayDifferentiableInQuadraticMean_changePoint`) and (3.11.15)
  (`tendstoStepApprox_changePointScore`) when `Pₙ` satisfies (3.11.10); hence
  `triangularDQM_changePoint` with `σ² = (1 − t)Ph²` (`integral_sq_changePointScore`) and
  `lanExpansion_changePoint` (Lemma 3.11.16 for change-point alternatives, with
  `Pₙ ◁▷ Pⁿ`).
* `exists_triangularDQM_changePoint`: non-vacuity, a change-point array with `σ² = 1/2`.
* `TriangularDQM.weakConv_alt_of_weakConv_joint`: **Le Cam's third lemma for triangular arrays
  with a Gaussian joint limit** in a separable Banach space `D`: if under the null
  `(Xₙ, ∑ᵢ gₙᵢ(Xₙᵢ)) ⇝ N` (centred Gaussian on `D × ℝ`) and `K` represents the covariance with
  the second coordinate, then `Xₙ ⇝ X + K` under the alternatives. This is the step from the
  joint display before Theorem 3.11.17 (p. 556) to `ℤₙ(s, f) ⇝ N(c(s, f), sP(f − Pf)²)` under
  the alternatives (p. 557), for finitely many `(s, f)` at once (`D = ℝᵏ`).
  `TriangularDQM.weakConv_sum_alt` is its non-vacuity example (`∑ᵢ gₙᵢ(Xₙᵢ) ⇝ N(σ², σ²)` under
  the alternatives).

## Deviations

* Example 3.11.18 allows `t ∈ (0, 1]` (the book has `t ∈ (0, 1)`); for (3.11.14) no restriction
  on `t` is needed. The library's `i ∈ Fin n` is the book's `i + 1`.
* `TriangularDQM.weakConv_alt_of_weakConv_joint` is stated for a general triangular array and a
  general statistic with values in a separable Banach space, with the joint convergence under
  the null as a hypothesis.

## Theorem 3.11.17

The first assertion of Theorem 3.11.17 (the joint convergence under the null, the covariance
limit, and the identification of the limit under the alternatives in `ℓ^∞([0, 1] × 𝓕)`) is in
`EmpiricalProcess.Statistics.ChangePointSequential`.

The second assertion of Theorem 3.11.17 (`n^{-1/2} ∑_{i ≤ ns} (δ_{Xₙᵢ} − Pₙᵢ)f ⇝ Z` under
`‖P̄ₙ f²‖_𝓕 = O(1)`) and its uniform drift bound are in
`EmpiricalProcess.Statistics.ChangePointCentred`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

section ChangePoint

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **The change-point array** of Example 3.11.18 (van der Vaart and Wellner (2023), p. 558):
`Pₙᵢ = P` for `i ≤ ⌊nt⌋` and `Pₙᵢ = Pₙ` for `i > ⌊nt⌋` (book indices `i = 1, …, n`; the
library's `i ∈ Fin n` is the book's `i + 1`, and `i + 1 ≤ ⌊nt⌋` iff `i + 1 ≤ nt`). -/
noncomputable def changePointArray (P : Measure 𝒳) (Pn : ℕ → Measure 𝒳) (t₀ : ℝ) (n : ℕ)
    (i : Fin n) : Measure 𝒳 :=
  if (((i : ℕ) : ℝ) + 1) ≤ n * t₀ then P else Pn n

/-- The score of the change-point array, `h(x, s) = h(x) 1{s > t}` (Example 3.11.18, p. 558). -/
noncomputable def changePointScore (h : 𝒳 → ℝ) (t₀ : ℝ) (x : 𝒳) (s : ℝ) : ℝ :=
  if t₀ < s then h x else 0

instance isProbabilityMeasure_changePointArray {P : Measure 𝒳} [IsProbabilityMeasure P]
    {Pn : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (Pn n)] {t₀ : ℝ} {n : ℕ} {i : Fin n} :
    IsProbabilityMeasure (changePointArray P Pn t₀ n i) := by
  unfold changePointArray
  split_ifs <;> infer_instance

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {Pn : ℕ → Measure 𝒳}
  [∀ n, IsProbabilityMeasure (Pn n)] {h : 𝒳 → ℝ} {t₀ : ℝ}

omit [IsProbabilityMeasure P] [∀ n, IsProbabilityMeasure (Pn n)] in
/-- **Example 3.11.18, condition (3.11.14)** (p. 558): if `Pₙ` satisfies (3.11.10) with score
`h`, the change-point array satisfies (3.11.14) with `h(x, s) = h(x) 1{s > t}`. The summand
vanishes for `i ≤ ⌊nt⌋` and equals the integral of (3.11.10) otherwise, so the average is at
most the latter. No restriction on `t` is needed. -/
theorem arrayDifferentiableInQuadraticMean_changePoint
    (hdqm : DifferentiableInQuadraticMean P Pn h) :
    ArrayDifferentiableInQuadraticMean P (changePointArray P Pn t₀) (changePointScore h t₀) := by
  unfold ArrayDifferentiableInQuadraticMean
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdqm
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  set D := ∫⁻ x, ENNReal.ofReal ((Real.sqrt n *
      (Real.sqrt ((Pn n).rnDeriv (P + Pn n) x).toReal - Real.sqrt (P.rnDeriv (P + Pn n) x).toReal)
      - h x / 2 * Real.sqrt (P.rnDeriv (P + Pn n) x).toReal) ^ 2) ∂(P + Pn n) with hD
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ i : Fin n, ∫⁻ x, ENNReal.ofReal ((Real.sqrt n *
      (Real.sqrt ((changePointArray P Pn t₀ n i).rnDeriv (P + changePointArray P Pn t₀ n i)
        x).toReal - Real.sqrt (P.rnDeriv (P + changePointArray P Pn t₀ n i) x).toReal) -
      changePointScore h t₀ x ((((i : ℕ) : ℝ) + 1) / n) / 2 *
        Real.sqrt (P.rnDeriv (P + changePointArray P Pn t₀ n i) x).toReal) ^ 2)
      ∂(P + changePointArray P Pn t₀ n i) ≤ D := by
    intro i
    by_cases hA : (((i : ℕ) : ℝ) + 1) ≤ n * t₀
    · have hs : ¬ t₀ < (((i : ℕ) : ℝ) + 1) / n := by
        rw [not_lt, div_le_iff₀ hn0]; linarith
      simp only [changePointArray, hA, changePointScore, hs, ↓reduceIte, sub_self, mul_zero,
        zero_div, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        ENNReal.ofReal_zero, lintegral_const, zero_mul]
      exact zero_le
    · have hs : t₀ < (((i : ℕ) : ℝ) + 1) / n := by
        rw [lt_div_iff₀ hn0]; linarith [not_le.1 hA]
      simp only [changePointArray, hA, changePointScore, hs, ↓reduceIte]
      exact le_rfl
  calc (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, _ ≤ (n : ℝ≥0∞)⁻¹ * ∑ _i : Fin n, D := by
        gcongr with i; exact hterm i
    _ = D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn))
            (ENNReal.natCast_ne_top n), one_mul]

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure P] [∀ n, IsProbabilityMeasure (Pn n)] in
/-- The pointwise bound behind (3.11.15) for the change-point score: for `n ≥ 1` and `t > 0`,
`(hₙ − h)²(x, s) ≤ h(x)² 1{t − 1/n < s ≤ t}`. -/
theorem ofReal_sq_stepApprox_changePointScore_sub_le {n : ℕ} (hn : 0 < n) (ht₀ : 0 < t₀)
    (x : 𝒳) (s : ℝ) :
    ENNReal.ofReal ((stepApprox (changePointScore h t₀) n x s - changePointScore h t₀ x s) ^ 2)
      ≤ ENNReal.ofReal (h x ^ 2) * (Ioc (t₀ - 1 / n) t₀).indicator 1 s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℝ := (⌈(n : ℝ) * s⌉₊ : ℝ) / n with ha
  have hsa : s ≤ a := by
    rw [ha, le_div_iff₀ hn0, mul_comm]; exact Nat.le_ceil _
  simp only [stepApprox, changePointScore]
  rw [← ha]
  by_cases h1 : t₀ < a <;> by_cases h2 : t₀ < s
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte, sub_zero]
    have hs0 : 0 ≤ s := by
      by_contra hneg
      have : ⌈(n : ℝ) * s⌉₊ = 0 := Nat.ceil_eq_zero.2 (by nlinarith)
      rw [ha, this] at h1
      simp at h1
      linarith
    have hlt : (⌈(n : ℝ) * s⌉₊ : ℝ) < n * s + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmem : s ∈ Ioc (t₀ - 1 / n) t₀ := by
      refine ⟨?_, not_lt.1 h2⟩
      have : a < s + 1 / n := by
        rw [ha, div_lt_iff₀ hn0]
        have : (s + 1 / n) * n = n * s + 1 := by field_simp
        linarith
      linarith
    rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
  · exact absurd (h2.trans_le hsa) h1
  · simp [h1, h2]

omit [IsProbabilityMeasure P] [∀ n, IsProbabilityMeasure (Pn n)] in
/-- **Example 3.11.18, condition (3.11.15)** (p. 558): for `t > 0` and `h ∈ L₂(P)` measurable,
the discretizations of `h(x, s) = h(x) 1{s > t}` converge in `L₂(P × λ)`: the squared error is
at most `Ph²/n`. -/
theorem tendstoStepApprox_changePointScore (hhm : Measurable h) (hh2 : MemLp h 2 P)
    (ht₀ : 0 < t₀) : TendstoStepApprox P (changePointScore h t₀) := by
  unfold TendstoStepApprox
  set C := ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂P with hC
  have hCfin : C ≠ ∞ := hh2.integrable_sq.lintegral_lt_top.ne
  have hlim : Tendsto (fun n : ℕ => C * ENNReal.ofReal (1 / n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / n)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal tendsto_one_div_atTop_nhds_zero_nat
      rwa [ENNReal.ofReal_zero] at this
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hCfin)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hgm : Measurable fun y : ℝ => (Ioc (t₀ - 1 / n) t₀).indicator (1 : ℝ → ℝ≥0∞) y :=
    measurable_one.indicator measurableSet_Ioc
  calc ∫⁻ z, ENNReal.ofReal ((stepApprox (changePointScore h t₀) n z.1 z.2 -
        changePointScore h t₀ z.1 z.2) ^ 2) ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1)))
      ≤ ∫⁻ z, ENNReal.ofReal (h z.1 ^ 2) * (Ioc (t₀ - 1 / n) t₀).indicator 1 z.2
          ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
        lintegral_mono fun z => ofReal_sq_stepApprox_changePointScore_sub_le hn ht₀ z.1 z.2
    _ = C * (volume.restrict (Icc (0 : ℝ) 1)) (Ioc (t₀ - 1 / n) t₀) := by
        rw [lintegral_prod_mul (f := fun x => ENNReal.ofReal (h x ^ 2))
          (ENNReal.measurable_ofReal.comp (hhm.pow_const 2)).aemeasurable hgm.aemeasurable,
          lintegral_indicator_one measurableSet_Ioc]
    _ ≤ C * ENNReal.ofReal (1 / n) := by
        gcongr
        refine (Measure.restrict_le_self _).trans (le_of_eq ?_)
        rw [Real.volume_Ioc]
        congr 1
        ring

omit [IsProbabilityMeasure P] [∀ n, IsProbabilityMeasure (Pn n)] in
/-- The change-point score is in `L₂(P × λ)`. -/
theorem memLp_changePointScore (hhm : Measurable h) (hh2 : MemLp h 2 P) :
    MemLp (Function.uncurry (changePointScore h t₀)) 2
      (P.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine (hh2.comp_fst (volume.restrict (Icc (0 : ℝ) 1))).of_le ?_ (ae_of_all _ fun z => ?_)
  · exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (hhm.comp measurable_fst) measurable_const).aestronglyMeasurable
  · simp only [Function.uncurry, changePointScore]
    split_ifs <;> simp

omit [∀ n, IsProbabilityMeasure (Pn n)] in
/-- `(P × λ) h(x)² 1{s > t} = (1 − t) Ph²` for `t ∈ [0, 1]`. -/
theorem integral_sq_changePointScore (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ∫ z, changePointScore h t₀ z.1 z.2 ^ 2 ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) =
      (1 - t₀) * ∫ x, h x ^ 2 ∂P := by
  have hpt : ∀ z : 𝒳 × ℝ, changePointScore h t₀ z.1 z.2 ^ 2 =
      h z.1 ^ 2 * (Ioi t₀).indicator 1 z.2 := by
    intro z
    simp only [changePointScore]
    by_cases hz : t₀ < z.2
    · simp only [hz, ↓reduceIte]
      rw [indicator_of_mem (show z.2 ∈ Ioi t₀ from hz), Pi.one_apply, mul_one]
    · simp only [hz, ↓reduceIte]
      rw [indicator_of_notMem (show z.2 ∉ Ioi t₀ from hz)]; simp
  have hset : Ioi t₀ ∩ Icc (0 : ℝ) 1 = Ioc t₀ 1 :=
    Set.ext fun s => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ => ⟨h1, ht₀.1.trans h1.le, h2⟩⟩
  simp_rw [hpt]
  rw [integral_prod_mul (fun x => h x ^ 2) ((Ioi t₀).indicator 1),
    integral_indicator_one measurableSet_Ioi, measureReal_restrict_apply measurableSet_Ioi,
    hset, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [ht₀.2]),
    mul_comm]

end ChangePoint

section ChangePointLAN

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pn : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (Pn n)] {h : 𝒳 → ℝ} {t₀ : ℝ}

/-- **Example 3.11.18** (van der Vaart and Wellner (2023), p. 558): change-point alternatives
satisfy the conditions of Lemma 3.11.16 and Theorem 3.11.17. If `Pₙ` satisfies (3.11.10) with a
measurable score `h` and `t ∈ (0, 1]`, the array `Pₙᵢ = P` (`i ≤ ⌊nt⌋`), `Pₙᵢ = Pₙ`
(`i > ⌊nt⌋`) satisfies `TriangularDQM` with the scores `n^{-1/2} h(·, i/n)`,
`h(x, s) = h(x) 1{s > t}`, and `σ² = (1 − t) Ph²`; (3.11.14) and (3.11.15) themselves are
`arrayDifferentiableInQuadraticMean_changePoint` and `tendstoStepApprox_changePointScore`.
The book takes `t ∈ (0, 1)`; `t = 1` is allowed here (then `σ² = 0`). -/
theorem triangularDQM_changePoint (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1) :
    TriangularDQM (fun n (_ : Fin n) => P) (changePointArray P Pn t₀)
      (arrayScore (changePointScore h t₀)) ((1 - t₀) * ∫ x, h x ^ 2 ∂P) := by
  have hh2 := memLp_two_of_differentiableInQuadraticMean hhm hdqm
  have hh0 := integral_eq_zero_of_differentiableInQuadraticMean hhm hdqm
  have hT := triangularDQM_of_arrayDifferentiableInQuadraticMean (P := P)
    (Pn := changePointArray P Pn t₀) (h := changePointScore h t₀)
    (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (hhm.comp measurable_fst) measurable_const)
    (memLp_changePointScore hhm hh2)
    (fun t _ => by
      by_cases ht : t₀ < t
      · simpa only [changePointScore, ht, ↓reduceIte] using hh2
      · simpa only [changePointScore, ht, ↓reduceIte] using memLp_const (0 : ℝ))
    (fun t _ => by
      by_cases ht : t₀ < t
      · simpa only [changePointScore, ht, ↓reduceIte] using hh0
      · simp only [changePointScore, ht, ↓reduceIte, integral_zero])
    (arrayDifferentiableInQuadraticMean_changePoint hdqm)
    (tendstoStepApprox_changePointScore hhm hh2 ht₀.1)
  rwa [integral_sq_changePointScore ⟨ht₀.1.le, ht₀.2⟩] at hT

/-- **Example 3.11.18 with Lemma 3.11.16** (pp. 556, 558): for change-point alternatives the
log likelihood ratio of `Pₙ = ⊗ᵢ Pₙᵢ` against `Pⁿ` is
`n^{-1/2} ∑_{i > ⌊nt⌋} h(Xₙᵢ) − ½ (1 − t) Ph² + Rₙ`, `Rₙ → 0` in probability under both
`Pⁿ` and `Pₙ`, the linear term is asymptotically `N(0, (1 − t)Ph²)` under `Pⁿ`, and
`Pₙ ◁▷ Pⁿ`. -/
theorem lanExpansion_changePoint (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1) :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (triangularLanRemainderSmall
        (fun _ => P) (changePointArray P Pn t₀ n) (arrayScore (changePointScore h t₀) n)
        ((1 - t₀) * ∫ x, h x ^ 2 ∂P) ε)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n => Measure.pi (changePointArray P Pn t₀ n) (triangularLanRemainderSmall
        (fun _ => P) (changePointArray P Pn t₀ n) (arrayScore (changePointScore h t₀) n)
        ((1 - t₀) * ∫ x, h x ^ 2 ∂P) ε)ᶜ) atTop (𝓝 0)) ∧
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y => ∑ i, arrayScore (changePointScore h t₀) n i (y i)) atTop
      (gaussianReal 0 ((1 - t₀) * ∫ x, h x ^ 2 ∂P).toNNReal) ∧
    MutuallyContiguous (fun n => Measure.pi (changePointArray P Pn t₀ n))
      (fun n => Measure.pi fun _ : Fin n => P) atTop := by
  have hT := triangularDQM_changePoint hhm hdqm ht₀
  exact ⟨fun ε hε => ⟨hT.tendsto_measure_pi_compl_remainder hε,
    hT.tendsto_measure_pi_alt_compl_remainder hε⟩, hT.weakConv_sum, hT.mutuallyContiguous⟩

end ChangePointLAN

section NonVacuity

/-- **Non-vacuity of Example 3.11.18 and Lemma 3.11.16.** There are a probability measure `P`
on `ℝ`, a path `Pₙ` satisfying (3.11.10) with a measurable score `h`, `Ph² = 1`, such that the
change-point array at `t = 1/2` satisfies `TriangularDQM` with `σ² = 1/2 > 0` (so the log
likelihood ratios have the nondegenerate limit `N(−1/4, 1/2)`), and `Pₙ ◁▷ Pⁿ`. (`P = ½(δ₀ + δ₁)`,
`dPₙ = (1 + h/√n) dP` with `h = ±1`.) -/
theorem exists_triangularDQM_changePoint :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (Pn : ℕ → Measure ℝ)
      (_ : ∀ n, IsProbabilityMeasure (Pn n)) (h : ℝ → ℝ),
      Measurable h ∧ DifferentiableInQuadraticMean P Pn h ∧ ∫ x, h x ^ 2 ∂P = 1 ∧
      TriangularDQM (fun n (_ : Fin n) => P) (changePointArray P Pn (1 / 2))
        (arrayScore (changePointScore h (1 / 2))) (1 / 2) ∧
      MutuallyContiguous (fun n => Measure.pi (changePointArray P Pn (1 / 2) n))
        (fun n => Measure.pi fun _ : Fin n => P) atTop := by
  obtain ⟨P, hP, g, hgm, hg1, hg0, hg2⟩ := exists_linPath_score_nontrivial
  have hPn : ∀ n, IsProbabilityMeasure (linPath P g n) :=
    isProbabilityMeasure_linPath hgm hg1 hg0
  have hdqm := differentiableInQuadraticMean_linPath (P := P) hgm hg1
  have hT := triangularDQM_changePoint hgm hdqm (t₀ := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hg2, show (1 - 1 / 2 : ℝ) * 1 = 1 / 2 by norm_num] at hT
  exact ⟨P, hP, linPath P g, hPn, g, hgm, hdqm, hg2, hT, hT.mutuallyContiguous⟩

end NonVacuity

section LeCamThird

variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] {𝒳 : Type*} [MeasurableSpace 𝒳]
  {P Q : ∀ n, κ n → Measure 𝒳} [∀ n i, IsProbabilityMeasure (P n i)]
  [∀ n i, IsProbabilityMeasure (Q n i)] {g : ∀ n, κ n → 𝒳 → ℝ} {σ2 : ℝ}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]

namespace TriangularDQM

variable (hT : TriangularDQM P Q g σ2)
include hT

/-- **Le Cam's third lemma for triangular arrays with a Gaussian joint limit** (the step
"In view of Le Cam's third lemma" before Theorem 3.11.17, van der Vaart and Wellner (2023),
pp. 556–557).
Let `Xₙ : ∏ᵢ 𝒳 → D` be statistics with values in a separable Banach space such that under the
null `(Xₙ, ∑ᵢ gₙᵢ(Xₙᵢ))` converges weakly to a centred Gaussian law `N` on `D × ℝ`, and let
`K ∈ D` represent the covariance with the second coordinate:
`Cov_N(b(x), v) = b(K)` for `b ∈ D*`. Then under the alternatives `⊗ᵢ Qₙᵢ`, `Xₙ ⇝ X + K`,
`X ∼ N ∘ fst⁻¹`.

For the sequential empirical process at finitely many points `(sⱼ, fⱼ)` (`D = ℝᵏ`) the joint
convergence is the display before Theorem 3.11.17 and `K = (c(sⱼ, fⱼ))ⱼ`. The full first
assertion of Theorem 3.11.17 takes `D = ℓ^∞([0, 1] × 𝓕)`, which is not separable; that case is
`TriangularDQM.weakConv_lInf_alt_of_weakConv_sumLInf` in
`EmpiricalProcess.Statistics.ChangePointSequential`. -/
theorem weakConv_alt_of_weakConv_joint [SecondCountableTopology D] [CompleteSpace D]
    {X : ∀ n, (κ n → 𝒳) → D} (N : Measure (D × ℝ)) [IsGaussian N]
    (hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0) {K : D}
    (hcov : ∀ b : StrongDual ℝ D, cov[fun p => b p.1, Prod.snd; N] = b K)
    (hjoint : WeakConv (fun n => Measure.pi (P n)) (fun n y => (X n y, ∑ i, g n i (y i))) atTop
      N) :
    WeakConv (fun n => Measure.pi (Q n)) X atTop ((N.map Prod.fst).map fun x => x + K) := by
  -- the second marginal of `N` is `N(0, σ²)`
  have hsnd : N.map Prod.snd = gaussianReal 0 σ2.toNNReal :=
    WeakConv.unique (hjoint.map continuous_snd) hT.weakConv_sum
  have hvar : Var[Prod.snd; N] = σ2 := by
    have := variance_map (μ := N) (X := id) (Y := Prod.snd) measurable_id.aemeasurable
      measurable_snd.aemeasurable
    rw [hsnd, variance_id_gaussianReal, Real.coe_toNNReal _ hT.nonneg_variance] at this
    exact this.symm
  -- Slutsky: `(Xₙ, log dQₙ/dPₙ)` and `(Xₙ, dQₙ/dPₙ)`
  set Φ : D × ℝ → D × ℝ := fun p => (p.1, p.2 - σ2 / 2) with hΦ
  have hΦc : Continuous Φ := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have h1 := hjoint.map hΦc
  have hstep4 : WeakConv (fun n => Measure.pi (P n))
      (fun n y => (X n y, Real.log (likelihoodRatio (Measure.pi (Q n)) (Measure.pi (P n)) y)))
      atTop (N.map Φ) := by
    refine h1.of_distTendstoOuterProb fun ε hε => hT.tendsto_measure_pi_bad (half_pos hε) _ ?_
    intro n y hy hlan hLR
    have h2 := (log_likelihoodRatio_pi_close hlan hLR).2
    simp only [mem_ofPred_eq, Prod.dist_eq, dist_self, Real.dist_eq, hΦ] at hy
    rw [max_eq_right (abs_nonneg _)] at hy
    have : ∑ i, g n i (y i) - σ2 / 2 = ∑ i, g n i (y i) + -σ2 / 2 := by ring
    rw [this] at hy
    linarith
  have hψ : Continuous fun p : D × ℝ => (p.1, Real.exp p.2) :=
    continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)
  have hMeq : (N.map Φ).map (fun p : D × ℝ => (p.1, Real.exp p.2)) =
      N.map (logNormalTilt σ2) := by
    rw [Measure.map_map hψ.measurable hΦc.measurable]
    rfl
  have hstep5 : WeakConv (fun n => Measure.pi (P n))
      (fun n y => (X n y, likelihoodRatio (Measure.pi (Q n)) (Measure.pi (P n)) y)) atTop
      (N.map (logNormalTilt σ2)) := by
    have h5 := hstep4.map hψ
    rw [hMeq] at h5
    refine h5.of_distTendstoOuterProb fun ε hε => hT.tendsto_measure_pi_bad one_pos _ ?_
    intro n y hy hlan hLR
    have h2 := (log_likelihoodRatio_pi_close hlan hLR).1
    simp only [mem_ofPred_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.exp_log h2, sub_self,
      abs_zero, max_self] at hy
    linarith
  -- Le Cam's third lemma and the Gaussian shift
  obtain ⟨-, hLw⟩ := hT.mutuallyContiguous.2.leCam_third (X := X) hstep5
  have hshift := leCamLaw_map_logNormalTilt_eq N hcent hcov
  rw [hvar] at hshift
  rwa [hshift] at hLw

end TriangularDQM

/-- **Non-vacuity of `TriangularDQM.weakConv_alt_of_weakConv_joint`**: for `Xₙ = ∑ᵢ gₙᵢ(Xₙᵢ)`
itself (`D = ℝ`), the joint limit is the law `N` of `(Z, Z)`, `Z ∼ N(0, σ²)`, with `K = σ²`, and
the theorem gives the classical `∑ᵢ gₙᵢ(Xₙᵢ) ⇝ N(σ², σ²)` under the alternatives. -/
theorem TriangularDQM.weakConv_sum_alt (hT : TriangularDQM P Q g σ2) :
    WeakConv (fun n => Measure.pi (Q n)) (fun n y => ∑ i, g n i (y i)) atTop
      (gaussianReal σ2 σ2.toNNReal) := by
  have hσ := hT.nonneg_variance
  obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] ℝ × ℝ, ∀ v, L v = (v, v) :=
    ⟨(ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ), fun v => rfl⟩
  have hjoint : WeakConv (fun n => Measure.pi (P n))
      (fun n y => (∑ i, g n i (y i), ∑ i, g n i (y i))) atTop
      ((gaussianReal 0 σ2.toNNReal).map L) := by
    have := hT.weakConv_sum.map L.continuous
    simpa only [hL] using this
  have hγ1 : Integrable (fun v : ℝ => v) (gaussianReal 0 σ2.toNNReal) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hcent : ∀ ℓ : StrongDual ℝ (ℝ × ℝ),
      ∫ p, ℓ p ∂((gaussianReal 0 σ2.toNNReal).map L) = 0 := by
    intro ℓ
    rw [integral_map L.continuous.measurable.aemeasurable ℓ.continuous.aestronglyMeasurable]
    have : ∫ v, ℓ (L v) ∂(gaussianReal 0 σ2.toNNReal) =
        (ℓ.comp L) (∫ v, v ∂(gaussianReal 0 σ2.toNNReal)) :=
      (ℓ.comp L).integral_comp_comm hγ1
    rw [this, integral_id_gaussianReal, map_zero]
  have hcov : ∀ b : StrongDual ℝ ℝ,
      cov[fun p => b p.1, Prod.snd; (gaussianReal 0 σ2.toNNReal).map L] = b σ2 := by
    intro b
    have hb : ∀ v : ℝ, b v = b 1 * v := fun v => by
      rw [mul_comm, ← smul_eq_mul, ← b.map_smul, smul_eq_mul, mul_one]
    rw [covariance_map (by fun_prop) (by fun_prop) L.continuous.aemeasurable]
    have e1 : (fun p : ℝ × ℝ => b p.1) ∘ L = fun v => b 1 * id v := by
      funext v; simp only [Function.comp_apply, hL, id, hb v]
    have e2 : (Prod.snd ∘ L : ℝ → ℝ) = id := by funext v; simp only [Function.comp_apply, hL, id]
    rw [e1, e2, covariance_const_mul_left, covariance_self (by fun_prop),
      variance_id_gaussianReal, Real.coe_toNNReal _ hσ, hb σ2]
  have := hT.weakConv_alt_of_weakConv_joint (X := fun n y => ∑ i, g n i (y i))
    ((gaussianReal 0 σ2.toNNReal).map L) hcent hcov hjoint
  have hfst : ((gaussianReal 0 σ2.toNNReal).map L).map Prod.fst =
      gaussianReal 0 σ2.toNNReal := by
    rw [Measure.map_map measurable_fst L.continuous.measurable]
    have : (Prod.fst ∘ L : ℝ → ℝ) = id := by funext v; simp only [Function.comp_apply, hL, id]
    rw [this, Measure.map_id]
  rwa [hfst, gaussianReal_map_add_const, zero_add] at this

end LeCamThird

end EmpiricalProcess
