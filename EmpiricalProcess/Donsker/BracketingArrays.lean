/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Maximal
import EmpiricalProcess.Bracketing.L2Truncation
import EmpiricalProcess.Donsker.ChangingClasses
import EmpiricalProcess.Donsker.Permanence

/-!
# The bracketing central limit theorem for triangular arrays (Theorems 2.11.9 and 2.11.25)

van der Vaart and Wellner (2023), §2.11.2 "Bracketing" (pp. 301–310) and §2.11.3 (pp. 311–312).
For
each `n`, `Z_{n1}, …, Z_{nmₙ}` are independent processes indexed by a semimetric space `(T, ρ)`,
`Z_{ni}(t) = Z n i (xᵢ, t)` on `(𝒳ₙ^{mₙ}, ⊗ᵢ P_{ni})` (the convention of
`Donsker/IndependentProcesses.lean`), and `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})`.

## Main declarations

* `arrayMeasure`, `arrayClass`: the measure `νₙ = ∑ᵢ δᵢ ⊗ P_{ni}` on `{1, …, mₙ} × 𝒳ₙ` and the
  class `{(i, y) ↦ Z_{ni}(y, t) : t ∈ T}`. `L₂(νₙ)` brackets of this class are the bracket form of
  the book's `N_[](ε, 𝓕, Lⁿ₂)` (p. 301): `‖g‖²_{L₂(νₙ)} = ∑ᵢ E g(i, X_{ni})²`
  (`eLpNorm_arrayMeasure`).
* `outerLIntegral_arrayProcSup_le`: **the bracketing maximal inequality for arrays**,
  `E* sup_𝓗 |∑ᵢ (h − Eh)(i, X_{ni})| ≤ 77 J + 6 M J²/δ²` for classes bounded by `M` with
  `L₂(νₙ)`-radius `δ`, `J = J_[](δ, 𝓗, L₂(νₙ))`: the array form of Theorem 2.14.17′ (p. 338).
* `measure_closePairs_le_of_bracketing`: the estimate at a fixed `n` behind Theorem 2.11.9.
* `asymptoticallyEquicontinuous_of_bracketing` (`ε`-`δ` hypotheses) and
  `asymptoticallyEquicontinuous_of_bracketing_of_tendsto` (the book's "for every `δₙ ↓ 0`"):
  **Theorem 2.11.9, asymptotic equicontinuity**.
* `exists_weakConv_of_bracketing`: **Theorem 2.11.9** (asymptotic tightness and weak convergence
  given marginal convergence); `exists_weakConv_of_bracketing_of_lindeberg`: with Gaussian
  marginals from the Lindeberg–Feller theorem and convergence of covariances.
* `exists_weakConv_changingClasses_of_bracketing`, `ChangingClassBracketing.exists_weakConv`:
  **Theorem 2.11.25** (changing classes, bracketing), through Theorem 2.11.9 as in the book.

## Conventions and deviations (the library's own)

* Bracketing numbers are `L₂(νₙ)` bracketing numbers of `arrayClass` (measurable,
  square-integrable endpoints) rather than the book's partitions with outer second moments of the
  oscillations; the two are comparable within a factor `2` in `ε`, the bracket-to-partition
  direction in general and the converse given finite second moments and a measurable real
  envelope
  (`EmpiricalProcess.Donsker.BracketingArraysPartition`). Integrals use
  `√(1 + log N)` (`l2BracketingIntegral`) instead of `√(log N)`; the conditions
  `∫₀^{δₙ} → 0` are equivalent.
* The Lindeberg condition on norms is stated for measurable envelopes `F_{ni} ≥ |Z_{ni}(·, t)|`
  (the book's `E*` is the expectation of the measurable cover of `‖Z_{ni}‖_T`).
* No measurability of suprema is assumed anywhere: the maximal inequality bounds outer
  expectations, and the class is only required to consist of measurable functions.
* **Proof.** The book proves Theorem 2.11.9 by chaining with majorizing measures, Bernstein's
  inequality and Lemmas 2.11.17 and 2.11.21 (pp. 306–310). Here the chaining is the library's
  Bernstein-bracketing chaining of Theorem 2.14.18′ (`Bracketing/Chaining.lean`,
  `Bracketing/Maximal.lean`), run on `{1, …, mₙ} × 𝒳ₙ` with an mgf bound for independent
  coordinates (`lintegral_exp_arrayProc_le`), combined with a single truncation at a fixed level
  and Markov's inequality for the tail.
* The constants (`77`, `6`, `308√2`, `96`, `16`) are the library's own.

## Elsewhere

* The partition form of `N_[](ε, 𝓕, Lⁿ₂)`, its comparison with the bracket form, Theorem 2.11.9
  in partition form, and the remark that the second condition of Theorem 2.11.9 is unnecessary
  for partitions independent of `n` (p. 302): `EmpiricalProcess.Donsker.BracketingArraysPartition`.
* Lemma 2.11.17 is in `EmpiricalProcess.Donsker.BernsteinTailIndicator`; Theorem 2.11.11 in
  `EmpiricalProcess.Donsker.GaussianDominatedCLT`; Lemma 2.11.21 in
  `EmpiricalProcess.Donsker.MajorizingNestedPartition`; Corollary 2.11.12 in
  `EmpiricalProcess.Donsker.GaussianDominatedDonsker` and
  `EmpiricalProcess.Donsker.PreGaussianDonsker`; a counterexample to Example 2.11.14 as stated
  in `EmpiricalProcess.Donsker.MeanLipschitzProcess`, and Example 2.11.14 under a separability
  assumption in `EmpiricalProcess.Donsker.MeanLipschitzSeparable`; Example 2.11.16 in
  `EmpiricalProcess.Donsker.MonotoneProcessDonsker`; Example 2.11.15 in
  `EmpiricalProcess.Donsker.WeightedIocDonsker`, `EmpiricalProcess.Donsker.WeightedIocIntegralTest`
  and `EmpiricalProcess.Donsker.WeightedIocMetric`.
* Theorem 2.11.25 under the book's normalized bracketing condition, and its comparison with the
  unnormalized one used here: `EmpiricalProcess.Donsker.ChangingClassesNormalized`.

## Not formalized

* The `L₂,∞` refinement of Theorem 2.11.9 with `n`-dependent partitions (p. 302) and the
  majorizing-measure condition (2.11.10). Related versions:
  `EmpiricalProcess.Donsker.MajorizingBracketCLT` (fixed admissible partitions with weak-`L₂`
  brackets) and `EmpiricalProcess.Donsker.GaussianDominatedCLT` (the ball condition (2.11.22)).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### The array measure and the array process -/

section ArrayProcess

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}

/-- The measure `νₙ = ∑ᵢ δᵢ ⊗ P_{ni}` on `{1, …, mₙ} × 𝒳`. For a function `g(i, y)`,
`∫ g² dνₙ = ∑ᵢ E g(i, X_{ni})²`, so `L₂(νₙ)` brackets are the brackets of the book's
`N_[](ε, 𝓕, Lⁿ₂)` (van der Vaart and Wellner (2023), p. 301) in bracket form; the encoding
through a measure is the library's own. -/
noncomputable def arrayMeasure (P : Fin m → Measure 𝒳) : Measure (Fin m × 𝒳) :=
  ∑ i, (P i).map (Prod.mk i)

theorem lintegral_arrayMeasure (P : Fin m → Measure 𝒳) {g : Fin m × 𝒳 → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ p, g p ∂arrayMeasure P = ∑ i, ∫⁻ y, g (i, y) ∂P i := by
  rw [arrayMeasure, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun i _ => lintegral_map hg measurable_prodMk_left

instance isFiniteMeasure_arrayMeasure (P : Fin m → Measure 𝒳) [∀ i, IsFiniteMeasure (P i)] :
    IsFiniteMeasure (arrayMeasure P) := by
  refine ⟨?_⟩
  have h := lintegral_arrayMeasure P (g := fun _ => (1 : ℝ≥0∞)) measurable_const
  rw [lintegral_one] at h
  rw [h]
  simp only [lintegral_one]
  exact ENNReal.sum_lt_top.2 fun i _ => measure_lt_top _ _

/-- `‖g‖²_{L₂(νₙ)} = ∑ᵢ E g(i, X_{ni})²`, in extended values. -/
theorem eLpNorm_arrayMeasure (P : Fin m → Measure 𝒳) {g : Fin m × 𝒳 → ℝ}
    (hg : Measurable g) :
    eLpNorm g 2 (arrayMeasure P) =
      (∑ i, ∫⁻ y, ‖g (i, y)‖ₑ ^ (2 : ℝ) ∂P i) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hg.aestronglyMeasurable, ENNReal.toReal_ofNat,
    lintegral_arrayMeasure P (hg.eNorm.pow_const _)]

theorem integrable_slice_of_abs_le (Q : Measure 𝒳) [IsFiniteMeasure Q]
    {g : Fin m × 𝒳 → ℝ} (hg : Measurable g) {c : ℝ} (hb : ∀ p, |g p| ≤ c) (i : Fin m) :
    Integrable (fun y => g (i, y)) Q :=
  Integrable.of_bound (hg.comp measurable_prodMk_left).aestronglyMeasurable c
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb (i, y))

/-- Every slice `y ↦ g(i, y)` is `P_{ni}`-integrable. -/
def SliceIntegrable (P : Fin m → Measure 𝒳) (g : Fin m × 𝒳 → ℝ) : Prop :=
  ∀ i, Integrable (fun y => g (i, y)) (P i)

theorem SliceIntegrable.add {P : Fin m → Measure 𝒳} {g h : Fin m × 𝒳 → ℝ}
    (hg : SliceIntegrable P g) (hh : SliceIntegrable P h) : SliceIntegrable P (g + h) :=
  fun i => (hg i).add (hh i)

theorem SliceIntegrable.finset_sum {P : Fin m → Measure 𝒳} {ι : Type*} (s : Finset ι)
    {g : ι → Fin m × 𝒳 → ℝ} (hg : ∀ k ∈ s, SliceIntegrable P (g k)) :
    SliceIntegrable P (∑ k ∈ s, g k) := by
  intro i
  simp only [Finset.sum_apply]
  exact integrable_finsetSum s fun k hk => hg k hk i

theorem sliceIntegrable_of_abs_le (P : Fin m → Measure 𝒳) [∀ i, IsFiniteMeasure (P i)]
    {g : Fin m × 𝒳 → ℝ} (hg : Measurable g) {c : ℝ} (hb : ∀ p, |g p| ≤ c) :
    SliceIntegrable P g :=
  fun i => integrable_slice_of_abs_le (P i) hg hb i

theorem integral_arrayMeasure (P : Fin m → Measure 𝒳) [∀ i, IsFiniteMeasure (P i)]
    {g : Fin m × 𝒳 → ℝ} (hg : Measurable g) {c : ℝ} (hb : ∀ p, |g p| ≤ c) :
    ∫ p, g p ∂arrayMeasure P = ∑ i, ∫ y, g (i, y) ∂P i := by
  rw [arrayMeasure, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun i _ =>
      integral_map measurable_prodMk_left.aemeasurable hg.aestronglyMeasurable
  · intro i _
    exact Integrable.of_bound hg.aestronglyMeasurable c
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hb p)

/-- The book's `∑ᵢ E g(i, X_{ni})²` (p. 301), for a function `g` on `{1, …, mₙ} × 𝒳`. -/
noncomputable def arraySq (P : Fin m → Measure 𝒳) (g : Fin m × 𝒳 → ℝ) : ℝ :=
  ∑ i, ∫ y, g (i, y) ^ 2 ∂P i

theorem arraySq_nonneg (P : Fin m → Measure 𝒳) (g : Fin m × 𝒳 → ℝ) : 0 ≤ arraySq P g :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

@[simp] theorem arraySq_zero (P : Fin m → Measure 𝒳) : arraySq P 0 = 0 := by
  simp [arraySq]

theorem arraySq_neg (P : Fin m → Measure 𝒳) (g : Fin m × 𝒳 → ℝ) :
    arraySq P (-g) = arraySq P g := by
  simp [arraySq]

/-- For a bounded measurable `g`, `‖g‖_{L₂(νₙ)} = (∑ᵢ E g(i, X_{ni})²)^{1/2}`. -/
theorem eLpNorm_arrayMeasure_eq (P : Fin m → Measure 𝒳) [∀ i, IsFiniteMeasure (P i)]
    {g : Fin m × 𝒳 → ℝ} (hg : Measurable g) {c : ℝ} (hb : ∀ p, |g p| ≤ c) :
    eLpNorm g 2 (arrayMeasure P) = ENNReal.ofReal √(arraySq P g) := by
  have hL : MemLp g 2 (arrayMeasure P) := MemLp.of_bound hg.aestronglyMeasurable c
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hb p)
  rw [hL.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have h2 := integral_arrayMeasure P (g := fun p => g p ^ 2) (hg.pow_const 2) (c := c ^ 2)
    (fun p => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb p) 2)
  have heq : ∫ p, ‖g p‖ ^ (ENNReal.toReal 2) ∂arrayMeasure P = arraySq P g := by
    rw [arraySq, ← h2]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [heq, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]

theorem arraySq_lt_of_eLpNorm_lt (P : Fin m → Measure 𝒳) [∀ i, IsFiniteMeasure (P i)]
    {g : Fin m × 𝒳 → ℝ} (hg : Measurable g) {c : ℝ} (hb : ∀ p, |g p| ≤ c) {ε : ℝ}
    (hε : 0 < ε) (h : eLpNorm g 2 (arrayMeasure P) < ENNReal.ofReal ε) :
    arraySq P g < ε ^ 2 := by
  rw [eLpNorm_arrayMeasure_eq P hg hb, ENNReal.ofReal_lt_ofReal_iff hε] at h
  exact (Real.sqrt_lt' hε).1 h

theorem arraySq_le_of_eLpNorm_le (P : Fin m → Measure 𝒳) [∀ i, IsFiniteMeasure (P i)]
    {g : Fin m × 𝒳 → ℝ} (hg : Measurable g) {c : ℝ} (hb : ∀ p, |g p| ≤ c) {ε : ℝ}
    (hε : 0 ≤ ε) (h : eLpNorm g 2 (arrayMeasure P) ≤ ENNReal.ofReal ε) :
    arraySq P g ≤ ε ^ 2 := by
  rw [eLpNorm_arrayMeasure_eq P hg hb, ENNReal.ofReal_le_ofReal_iff hε] at h
  exact (Real.sqrt_le_iff.1 h).2

theorem arraySq_mono (P : Fin m → Measure 𝒳) [∀ i, IsFiniteMeasure (P i)]
    {g h : Fin m × 𝒳 → ℝ} (hg : Measurable g) (hh : Measurable h) {c : ℝ}
    (hb : ∀ p, |h p| ≤ c) (hgh : ∀ p, |g p| ≤ |h p|) : arraySq P g ≤ arraySq P h := by
  have hsq : ∀ {k : Fin m × 𝒳 → ℝ}, Measurable k → (∀ p, |k p| ≤ c) →
      ∀ i, Integrable (fun y => k (i, y) ^ 2) (P i) := fun {k} hk hkb i =>
    integrable_slice_of_abs_le (P i) (g := fun p => k p ^ 2) (hk.pow_const 2) (c := c ^ 2)
      (fun p => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hkb p) 2) i
  refine Finset.sum_le_sum fun i _ => integral_mono (hsq hg (fun p => (hgh p).trans (hb p)) i)
    (hsq hh hb i) fun y => ?_
  exact sq_le_sq.2 (hgh (i, y))

/-- The centered sum `∑ᵢ (g(i, xᵢ) − E g(i, X_{ni}))` of the array `Z_{ni} = g(i, X_{ni})`
(p. 301), at the sample `x = (x₁, …, x_{mₙ})`. -/
noncomputable def arrayProc (P : Fin m → Measure 𝒳) (g : Fin m × 𝒳 → ℝ) (x : Fin m → 𝒳) :
    ℝ :=
  ∑ i, (g (i, x i) - ∫ y, g (i, y) ∂P i)

/-- `sup_{g ∈ 𝓗} |∑ᵢ (g(i, xᵢ) − E g(i, X_{ni}))|`, in `[0, ∞]` (`0` for an empty class). -/
noncomputable def arrayProcSup (P : Fin m → Measure 𝒳) (H : Set (Fin m × 𝒳 → ℝ))
    (x : Fin m → 𝒳) : ℝ≥0∞ :=
  ⨆ g ∈ H, ENNReal.ofReal |arrayProc P g x|

theorem arrayProc_congr (P : Fin m → Measure 𝒳) {g h : Fin m × 𝒳 → ℝ} (hgh : g = h)
    (x : Fin m → 𝒳) : arrayProc P g x = arrayProc P h x := by rw [hgh]

theorem arrayProc_neg (P : Fin m → Measure 𝒳) (g : Fin m × 𝒳 → ℝ) (x : Fin m → 𝒳) :
    arrayProc P (-g) x = -arrayProc P g x := by
  simp only [arrayProc, Pi.neg_apply, integral_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem arrayProc_add (P : Fin m → Measure 𝒳) {g h : Fin m × 𝒳 → ℝ}
    (hg : SliceIntegrable P g) (hh : SliceIntegrable P h) (x : Fin m → 𝒳) :
    arrayProc P (g + h) x = arrayProc P g x + arrayProc P h x := by
  simp only [arrayProc, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (hg i) (hh i)]
  ring

theorem arrayProc_finset_sum (P : Fin m → Measure 𝒳) {ι : Type*} (s : Finset ι)
    {g : ι → Fin m × 𝒳 → ℝ} (hg : ∀ k ∈ s, SliceIntegrable P (g k)) (x : Fin m → 𝒳) :
    arrayProc P (∑ k ∈ s, g k) x = ∑ k ∈ s, arrayProc P (g k) x := by
  simp only [arrayProc, Finset.sum_apply]
  have hint : ∀ i, ∫ y, ∑ k ∈ s, g k (i, y) ∂P i = ∑ k ∈ s, ∫ y, g k (i, y) ∂P i :=
    fun i => integral_finsetSum s fun k hk => hg k hk i
  simp_rw [hint, ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

theorem measurable_arrayProc (P : Fin m → Measure 𝒳) {g : Fin m × 𝒳 → ℝ}
    (hg : Measurable g) : Measurable fun x : Fin m → 𝒳 => arrayProc P g x := by
  unfold arrayProc
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (hg.comp (measurable_const.prodMk (measurable_pi_apply i))).sub measurable_const

/-- The domination step: `|g| ≤ h` gives
`|∑ᵢ (g − Eg)(i, xᵢ)| ≤ |∑ᵢ (h − Eh)(i, xᵢ)| + 2 ∑ᵢ E h(i, X_{ni})`. -/
theorem abs_arrayProc_le_of_abs_le (P : Fin m → Measure 𝒳) {g h : Fin m × 𝒳 → ℝ}
    (hg : SliceIntegrable P g) (hh : SliceIntegrable P h) (hgh : ∀ p, |g p| ≤ h p)
    (x : Fin m → 𝒳) :
    |arrayProc P g x| ≤ |arrayProc P h x| + 2 * ∑ i, ∫ y, h (i, y) ∂P i := by
  have h1 : |arrayProc P g x| ≤ ∑ i, (h (i, x i) + ∫ y, h (i, y) ∂P i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (abs_sub _ _).trans (add_le_add (hgh _) ?_)
    exact abs_integral_le_integral_abs.trans
      (integral_mono (hg i).abs (hh i) fun y => hgh (i, y))
  have h2 : ∑ i, (h (i, x i) + ∫ y, h (i, y) ∂P i) =
      arrayProc P h x + 2 * ∑ i, ∫ y, h (i, y) ∂P i := by
    simp only [arrayProc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  linarith [le_abs_self (arrayProc P h x)]

/-- `|g| ≤ c` gives `|∑ᵢ (g − Eg)(i, xᵢ)| ≤ 2 mₙ c`. -/
theorem abs_arrayProc_le_of_bounded (P : Fin m → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)]
    {g : Fin m × 𝒳 → ℝ} {c : ℝ} (hb : ∀ p, |g p| ≤ c) (x : Fin m → 𝒳) :
    |arrayProc P g x| ≤ 2 * m * c := by
  calc |arrayProc P g x| ≤ ∑ i, |g (i, x i) - ∫ y, g (i, y) ∂P i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, 2 * c := Finset.sum_le_sum fun i _ => by
        have h1 := hb (i, x i)
        have h2 := norm_integral_le_of_norm_le_const (μ := P i) (f := fun y => g (i, y))
          (C := c) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb (i, y))
        rw [probReal_univ, mul_one, Real.norm_eq_abs] at h2
        linarith [abs_sub (g (i, x i)) (∫ y, g (i, y) ∂P i)]
    _ = 2 * m * c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Lemma G (b) for arrays**: if `|g| ≤ K` and `0 ≤ λ ≤ 1/K`, then
`E exp(λ ∑ᵢ (g − Eg)(i, X_{ni})) ≤ exp(λ² ∑ᵢ E g(i, X_{ni})²)` under `⊗ᵢ P_{ni}`. -/
theorem lintegral_exp_arrayProc_le (P : Fin m → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)]
    {g : Fin m × 𝒳 → ℝ} (hg : Measurable g) {K : ℝ} (hK : 0 < K) (hbd : ∀ p, |g p| ≤ K)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1 / K) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (l * arrayProc P g x)) ∂Measure.pi P ≤
      ENNReal.ofReal (Real.exp (l ^ 2 * arraySq P g)) := by
  have hgi : ∀ i, Measurable fun y => g (i, y) := fun i => hg.comp measurable_prodMk_left
  have hone : ∀ i,
      Integrable (fun y => Real.exp (l * (g (i, y) - ∫ z, g (i, z) ∂P i))) (P i) ∧
      ∫ y, Real.exp (l * (g (i, y) - ∫ z, g (i, z) ∂P i)) ∂P i ≤
        Real.exp (l ^ 2 * ∫ y, g (i, y) ^ 2 ∂P i) := by
    intro i
    have h0 : 0 ≤ ∫ y, g (i, y) ^ 2 ∂P i := integral_nonneg fun y => sq_nonneg _
    have h2 : ∫ y, g (i, y) ^ 2 ∂P i ≤ (√(∫ y, g (i, y) ^ 2 ∂P i)) ^ 2 := by
      rw [Real.sq_sqrt h0]
    have := mgf_le_of_bounded (P i) (hgi i) hK (fun y => hbd (i, y)) h2 hl0 hl1
    rwa [Real.sq_sqrt h0] at this
  have hexp : ∀ x, Real.exp (l * arrayProc P g x) =
      ∏ i, Real.exp (l * (g (i, x i) - ∫ z, g (i, z) ∂P i)) := by
    intro x
    rw [← Real.exp_sum, arrayProc, Finset.mul_sum]
  simp_rw [hexp]
  have hprod := Integrable.fintype_prod (μ := P)
    (f := fun i y => Real.exp (l * (g (i, y) - ∫ z, g (i, z) ∂P i))) (fun i => (hone i).1)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le),
    integral_fintype_prod_eq_prod (fun i y => Real.exp (l * (g (i, y) - ∫ z, g (i, z) ∂P i)))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [arraySq, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    fun i _ => (hone i).2

/-- **Lemma M\* (b) for arrays** (the log-sum-exp maximal inequality,
`EmpiricalProcess.Bracketing.Mgf`): for finitely many measurable `g_k` with `|g_k| ≤ K` and
`∑ᵢ E g_k(i, X_{ni})² ≤ σ²`,
`E max_k |∑ᵢ (g_k − E g_k)(i, X_{ni})| ≤ 2σ√(1 + log N) + 2K(1 + log N)`. This plays the role
of Bernstein's inequality (Lemma 2.2.10, p. 152) and Lemma 2.2.13 in the final
finite maximum estimate in the proof of Theorem 2.11.9 (p. 309). -/
theorem lintegral_iSup_arrayProc_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Fin m → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)] (g : ι → Fin m × 𝒳 → ℝ)
    (hg : ∀ k, Measurable (g k)) {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K)
    (hbd : ∀ k p, |g k p| ≤ K) (h2 : ∀ k, arraySq P (g k) ≤ σ ^ 2) :
    ∫⁻ x, (⨆ k, ENNReal.ofReal |arrayProc P (g k) x|) ∂Measure.pi P ≤
      ENNReal.ofReal (2 * σ * √(1 + Real.log (Fintype.card ι)) +
        2 * K * (1 + Real.log (Fintype.card ι))) := by
  have hT : 0 < 1 / K := one_div_pos.2 hK
  have hm1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hfin := (lintegral_iSup_abs_le_of_mgf (Measure.pi P) (fun k => arrayProc P (g k))
    (fun k => measurable_arrayProc P (hg k)) hσ hT ?_).trans
    (ENNReal.ofReal_le_ofReal (bound_le_of_log_two_mul hm1 hσ hT))
  · rwa [one_div_one_div] at hfin
  intro t ht htT k
  have hexp : Real.exp (t ^ 2 * arraySq P (g k)) ≤ Real.exp (t ^ 2 * σ ^ 2) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h2 k) (sq_nonneg t))
  constructor
  · exact (lintegral_exp_arrayProc_le P (hg k) hK (hbd k) ht.le htT).trans
      (ENNReal.ofReal_le_ofReal hexp)
  · have hneg : ∀ x, (-t) * arrayProc P (g k) x = t * arrayProc P (-g k) x := fun x => by
      rw [arrayProc_neg]; ring
    simp_rw [hneg]
    refine (lintegral_exp_arrayProc_le P (hg k).neg hK
      (fun p => by simpa only [Pi.neg_apply, abs_neg] using hbd k p) ht.le htT).trans ?_
    rw [arraySq_neg]
    exact ENNReal.ofReal_le_ofReal hexp

theorem measurable_iSup_abs_arrayProc (P : Fin m → Measure 𝒳) {ι : Type*} [Countable ι]
    (g : ι → Fin m × 𝒳 → ℝ) (hg : ∀ k, Measurable (g k)) :
    Measurable fun x : Fin m → 𝒳 => ⨆ k, ENNReal.ofReal |arrayProc P (g k) x| :=
  Measurable.iSup fun k =>
    (continuous_abs.measurable.comp (measurable_arrayProc P (hg k))).ennreal_ofReal

end ArrayProcess

/-! ### Bracketing chains for arrays -/

namespace BracketChain

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ} {H : Set (Fin m × 𝒳 → ℝ)}
  {C : BracketChain H} (t : ℕ → ℝ) {P : Fin m → Measure 𝒳} [∀ i, IsProbabilityMeasure (P i)]
  {M δ : ℝ}

section ArrayBounds

variable (hF : ∀ f ∈ H, Measurable f ∧ (∀ p, |f p| ≤ M) ∧ arraySq P f ≤ δ ^ 2)
  (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i))
  (hb : ∀ q i p, |C.l q i p| ≤ M ∧ |C.u q i p| ≤ M)
  (hs : ∀ q i, arraySq P (C.u q i - C.l q i) ≤ (δ / 2 ^ q) ^ 2)

omit [∀ i, IsProbabilityMeasure (P i)] in
include hF in
theorem abs_rep_le_of_bounded (hM : 0 ≤ M) (q : ℕ) (k : Tup C.N q) (p : Fin m × 𝒳) :
    |C.rep q k p| ≤ M := by
  by_cases h : C.Realized q k
  · exact (hF _ (C.rep_mem h)).2.1 p
  · rw [C.rep_of_not_realized h]
    simpa using hM

omit [MeasurableSpace 𝒳] [∀ i, IsProbabilityMeasure (P i)] in
include hb in
theorem abs_bracket_sub_le (q : ℕ) (i : Fin (C.N q)) (p : Fin m × 𝒳) :
    |(C.u q i - C.l q i) p| ≤ 2 * M := by
  have h1 := abs_le.1 (hb q i p).1
  have h2 := abs_le.1 (hb q i p).2
  rw [Pi.sub_apply, abs_le]
  constructor <;> linarith

omit [MeasurableSpace 𝒳] [∀ i, IsProbabilityMeasure (P i)] in
include hb in
theorem abs_gB_zero_le_of_bounded (hM : 0 ≤ M) (k : Tup C.N 0) (p : Fin m × 𝒳) :
    |C.gB t 0 k p| ≤ 2 * M := by
  unfold gB
  split_ifs with h
  · obtain ⟨f, rfl⟩ := h
    rw [abs_of_nonneg (C.termB_idx_nonneg t 0 f p)]
    exact (C.termB_idx_le t 0 f p).trans ((le_abs_self _).trans (abs_bracket_sub_le hb 0 _ p))
  · simp only [Pi.zero_apply, abs_zero]
    linarith

omit [∀ i, IsProbabilityMeasure (P i)] in
include hm in
theorem measurable_bracket_sub (q : ℕ) (i : Fin (C.N q)) : Measurable (C.u q i - C.l q i) :=
  (hm q i).2.sub (hm q i).1

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- Measurability of the link family from measurability of the class (the Bernstein bound in
the hypothesis of `measurable_gL` is not needed). -/
theorem measurable_gL_of_measurable (hFm : ∀ g ∈ H, Measurable g)
    (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i)) (q : ℕ) (k : Tup C.N q) :
    Measurable (C.gL t q k) := by
  unfold gL
  split_ifs
  · exact measurable_link t hFm hm q k
  · exact measurable_const

include hm hb hs in
theorem arraySq_gB_le (q : ℕ) (k : Tup C.N q) : arraySq P (C.gB t q k) ≤ (δ / 2 ^ q) ^ 2 := by
  unfold gB
  split_ifs with h
  · obtain ⟨f, rfl⟩ := h
    refine (arraySq_mono P (measurable_termB t hm q _) (measurable_bracket_sub hm q _)
      (abs_bracket_sub_le hb q _) fun p => ?_).trans (hs q (C.cell q f))
    rw [abs_of_nonneg (C.termB_idx_nonneg t q f p)]
    exact (C.termB_idx_le t q f p).trans (le_abs_self _)
  · rw [arraySq_zero]
    positivity

include hF hm hb hs in
theorem arraySq_gL_le (q : ℕ) (k : Tup C.N q) :
    arraySq P (C.gL t q k) ≤ (δ / 2 ^ (q - 1)) ^ 2 := by
  unfold gL
  split_ifs with h
  · obtain ⟨f, rfl⟩ := h
    refine (arraySq_mono P (measurable_link t (fun g hg => (hF g hg).1) hm q _)
      (measurable_bracket_sub hm (q - 1) _) (abs_bracket_sub_le hb (q - 1) _)
      fun p => ?_).trans (hs (q - 1) (C.cell (q - 1) f))
    exact (C.abs_link_idx_le t q f p).trans (le_abs_self _)
  · rw [arraySq_zero]
    positivity

omit [∀ i, IsProbabilityMeasure (P i)] in
include hF in
theorem arraySq_rep_le (q : ℕ) (k : Tup C.N q) : arraySq P (C.rep q k) ≤ δ ^ 2 := by
  by_cases h : C.Realized q k
  · exact (hF _ (C.rep_mem h)).2.2
  · rw [C.rep_of_not_realized h, arraySq_zero]
    positivity

include hm hb hs in
/-- The centring of the `B`-pieces: `∑ᵢ E h_q(i, X_{ni}) ≤ (δ/2^q)²/t_q`. -/
theorem sum_integral_termB_idx_le {q : ℕ} (ht : 0 < t q) (f : H) :
    ∑ i, ∫ y, C.termB t q (C.idx q f) (i, y) ∂P i ≤ (δ / 2 ^ q) ^ 2 / t q := by
  have hD := measurable_bracket_sub hm q (C.cell q f)
  have hDb := abs_bracket_sub_le hb q (C.cell q f)
  have hT : ∀ p, |C.termB t q (C.idx q f) p| ≤ 2 * M := fun p => by
    rw [abs_of_nonneg (C.termB_idx_nonneg t q f p)]
    exact (C.termB_idx_le t q f p).trans ((le_abs_self _).trans (hDb p))
  have hbsq : ∀ p, |(C.u q (C.cell q f) - C.l q (C.cell q f)) p ^ 2 / t q| ≤
      (2 * M) ^ 2 / t q := fun p => by
    have h0 := sq_nonneg ((C.u q (C.cell q f) - C.l q (C.cell q f)) p)
    rw [abs_of_nonneg (div_nonneg h0 ht.le)]
    refine div_le_div_of_nonneg_right ?_ ht.le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hDb p) 2
  have hsq : ∀ i, Integrable (fun y => (C.u q (C.cell q f) - C.l q (C.cell q f)) (i, y) ^ 2 /
      t q) (P i) := fun i =>
    integrable_slice_of_abs_le (P i)
      (g := fun p => (C.u q (C.cell q f) - C.l q (C.cell q f)) p ^ 2 / t q)
      ((hD.pow_const 2).div_const _) hbsq i
  calc ∑ i, ∫ y, C.termB t q (C.idx q f) (i, y) ∂P i
      ≤ ∑ i, ∫ y, (C.u q (C.cell q f) - C.l q (C.cell q f)) (i, y) ^ 2 / t q ∂P i := by
        refine Finset.sum_le_sum fun i _ => integral_mono
          (integrable_slice_of_abs_le (P i) (measurable_termB t hm q _) hT i) (hsq i)
          fun y => ?_
        refine (C.termB_le_sq_div t ht _ (i, y)).trans ?_
        gcongr
        · exact C.width_idx_nonneg q f (i, y)
        · exact C.width_idx_le q f (i, y)
    _ = arraySq P (C.u q (C.cell q f) - C.l q (C.cell q f)) / t q := by
        rw [arraySq, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => integral_div _ _
    _ ≤ (δ / 2 ^ q) ^ 2 / t q := by
        gcongr
        exact hs q _

/-! #### Expectations of the maxima -/

include hF in
theorem lintegral_iSup_arrayProc_rep_le (hM : 0 < M) (hδ : 0 < δ) [Nonempty (Tup C.N 0)] :
    ∫⁻ x, (⨆ k : Tup C.N 0, ENNReal.ofReal |arrayProc P (C.rep 0 k) x|) ∂Measure.pi P ≤
      ENNReal.ofReal (2 * δ * √(1 + Real.log (Fintype.card (Tup C.N 0))) +
        2 * M * (1 + Real.log (Fintype.card (Tup C.N 0)))) :=
  lintegral_iSup_arrayProc_le P (C.rep 0) (measurable_rep (fun g hg => (hF g hg).1) 0) hδ hM
    (fun k p => abs_rep_le_of_bounded hF hM.le 0 k p) (fun k => arraySq_rep_le hF 0 k)

include hm hb hs in
theorem lintegral_iSup_arrayProc_gB_zero_le (hM : 0 < M) (hδ : 0 < δ)
    [Nonempty (Tup C.N 0)] :
    ∫⁻ x, (⨆ k : Tup C.N 0, ENNReal.ofReal |arrayProc P (C.gB t 0 k) x|) ∂Measure.pi P ≤
      ENNReal.ofReal (2 * δ * √(1 + Real.log (Fintype.card (Tup C.N 0))) +
        2 * (2 * M) * (1 + Real.log (Fintype.card (Tup C.N 0)))) :=
  lintegral_iSup_arrayProc_le P (C.gB t 0) (fun k => measurable_gB t hm 0 k) hδ
    (by positivity) (fun k p => abs_gB_zero_le_of_bounded t hb hM.le k p)
    (fun k => by simpa using arraySq_gB_le t hm hb hs 0 k)

include hm hb hs in
theorem lintegral_iSup_arrayProc_gB_le (hδ : 0 < δ) {q : ℕ} (hq : 1 ≤ q)
    (ht : 0 < t (q - 1)) [Nonempty (Tup C.N q)] :
    ∫⁻ x, (⨆ k : Tup C.N q, ENNReal.ofReal |arrayProc P (C.gB t q k) x|) ∂Measure.pi P ≤
      ENNReal.ofReal (2 * (δ / 2 ^ q) * √(1 + Real.log (Fintype.card (Tup C.N q))) +
        2 * t (q - 1) * (1 + Real.log (Fintype.card (Tup C.N q)))) :=
  lintegral_iSup_arrayProc_le P (C.gB t q) (fun k => measurable_gB t hm q k) (by positivity) ht
    (fun k p => abs_gB_le t hq ht.le k p) (fun k => arraySq_gB_le t hm hb hs q k)

include hF hm hb hs in
theorem lintegral_iSup_arrayProc_gL_le (hδ : 0 < δ) {q : ℕ} (ht : 0 < t (q - 1))
    [Nonempty (Tup C.N q)] :
    ∫⁻ x, (⨆ k : Tup C.N q, ENNReal.ofReal |arrayProc P (C.gL t q k) x|) ∂Measure.pi P ≤
      ENNReal.ofReal (2 * (δ / 2 ^ (q - 1)) * √(1 + Real.log (Fintype.card (Tup C.N q))) +
        2 * t (q - 1) * (1 + Real.log (Fintype.card (Tup C.N q)))) :=
  lintegral_iSup_arrayProc_le P (C.gL t q)
    (fun k => measurable_gL_of_measurable t (fun g hg => (hF g hg).1) hm q k)
    (by positivity) ht (fun k p => abs_gL_le t ht.le k p)
    (fun k => arraySq_gL_le t hF hm hb hs q k)

/-! #### The pointwise chaining bound -/

include hF hm hb hs in
/-- The chain decomposition (`BracketChain.sub_proj_zero_eq`), linearity, and the bounds on the
root term, the `B`-pieces, the links and the remainder, pointwise in the sample. -/
theorem abs_arrayProc_le_chain (ht : ∀ q, 0 < t q) (Q : ℕ) (f : H)
    (x : Fin m → 𝒳) :
    |arrayProc P (f : Fin m × 𝒳 → ℝ) x| ≤
      |arrayProc P (C.rep 0 (C.idx 0 f)) x|
      + ∑ q ∈ Finset.range (Q + 1), |arrayProc P (C.gB t q (C.idx q f)) x|
      + ∑ q ∈ Finset.Ico 1 (Q + 1), |arrayProc P (C.gL t q (C.idx q f)) x|
      + (∑ q ∈ Finset.range (Q + 1), 2 * ((δ / 2 ^ q) ^ 2 / t q) + 2 * m * t Q) := by
  have hFm : ∀ g ∈ H, Measurable g := fun g hg => (hF g hg).1
  have hfb : ∀ p, |(f : Fin m × 𝒳 → ℝ) p| ≤ M := (hF f f.2).2.1
  have hpb : ∀ q p, |C.proj q f p| ≤ M := fun q p => (hF _ (C.proj_mem q f)).2.1 p
  have hdiff : ∀ (a b ind : Fin m × 𝒳 → ℝ), (∀ p, |a p| ≤ M) → (∀ p, |b p| ≤ M) →
      (∀ p, 0 ≤ ind p) → (∀ p, ind p ≤ 1) → ∀ p, |(a p - b p) * ind p| ≤ 2 * M := by
    intro a b ind ha hb' h0 h1 p
    rw [abs_mul, abs_of_nonneg (h0 p)]
    calc |a p - b p| * ind p ≤ |a p - b p| * 1 :=
          mul_le_mul_of_nonneg_left (h1 p) (abs_nonneg _)
      _ ≤ 2 * M := by rw [mul_one]; linarith [abs_sub (a p) (b p), ha p, hb' p]
  have hp : ∀ q, SliceIntegrable P (C.proj q f) := fun q =>
    sliceIntegrable_of_abs_le P (measurable_proj hFm q f) (hpb q)
  have hpB : ∀ q, SliceIntegrable P (fun y => ((f : Fin m × 𝒳 → ℝ) y - C.proj q f y) *
      C.indB t q (C.idx q f) y) := fun q =>
    sliceIntegrable_of_abs_le P (measurable_sub_proj_mul_indB t hFm hm q f)
      (hdiff _ _ _ hfb (hpb q) (C.indB_nonneg t q _) (C.indB_le_one t q _))
  have hpL : ∀ q, SliceIntegrable P (fun y => (C.proj q f y - C.proj (q - 1) f y) *
      C.indA t (q - 1) (C.idx (q - 1) f) y) := fun q =>
    sliceIntegrable_of_abs_le P (measurable_proj_sub_proj_mul_indA t hFm hm q f)
      (hdiff _ _ _ (hpb q) (hpb (q - 1)) (C.indA_nonneg t _ _) (C.indA_le_one t _ _))
  have hrem : SliceIntegrable P (fun y => ((f : Fin m × 𝒳 → ℝ) y - C.proj Q f y) *
      C.indA t Q (C.idx Q f) y) :=
    sliceIntegrable_of_abs_le P (measurable_sub_proj_mul_indA t hFm hm Q f)
      (hdiff _ _ _ hfb (hpb Q) (C.indA_nonneg t _ _) (C.indA_le_one t _ _))
  have htB : ∀ q, SliceIntegrable P (C.termB t q (C.idx q f)) := fun q =>
    sliceIntegrable_of_abs_le P (measurable_termB t hm q _) (fun p => by
      rw [abs_of_nonneg (C.termB_idx_nonneg t q f p)]
      exact (C.termB_idx_le t q f p).trans ((le_abs_self _).trans (abs_bracket_sub_le hb q _ p)))
  have hdecomp : (f : Fin m × 𝒳 → ℝ) = C.proj 0 f +
      ((∑ q ∈ Finset.range (Q + 1), fun y => ((f : Fin m × 𝒳 → ℝ) y - C.proj q f y) *
          C.indB t q (C.idx q f) y)
        + (∑ q ∈ Finset.Ico 1 (Q + 1), fun y => (C.proj q f y - C.proj (q - 1) f y) *
          C.indA t (q - 1) (C.idx (q - 1) f) y)
        + fun y => ((f : Fin m × 𝒳 → ℝ) y - C.proj Q f y) * C.indA t Q (C.idx Q f) y) := by
    funext y
    simp only [Pi.add_apply, Finset.sum_apply]
    linarith [C.sub_proj_zero_eq t f Q y]
  have hSB := SliceIntegrable.finset_sum (Finset.range (Q + 1)) fun q _ => hpB q
  have hSL := SliceIntegrable.finset_sum (Finset.Ico 1 (Q + 1)) fun q _ => hpL q
  rw [arrayProc_congr P hdecomp x,
    arrayProc_add P (hp 0) ((hSB.add hSL).add hrem),
    arrayProc_add P (hSB.add hSL) hrem, arrayProc_add P hSB hSL,
    arrayProc_finset_sum P _ (fun q _ => hpB q),
    arrayProc_finset_sum P _ (fun q _ => hpL q)]
  have hB : ∀ q, |arrayProc P (fun y => ((f : Fin m × 𝒳 → ℝ) y - C.proj q f y) *
      C.indB t q (C.idx q f) y) x| ≤
      |arrayProc P (C.gB t q (C.idx q f)) x| + 2 * ((δ / 2 ^ q) ^ 2 / t q) := by
    intro q
    refine (abs_arrayProc_le_of_abs_le P (hpB q) (htB q)
      (fun y => C.abs_sub_proj_mul_indB_le t q f y) x).trans ?_
    rw [gB_idx]
    gcongr
    exact sum_integral_termB_idx_le t hm hb hs (ht q) f
  have hL : ∀ q, arrayProc P (fun y => (C.proj q f y - C.proj (q - 1) f y) *
      C.indA t (q - 1) (C.idx (q - 1) f) y) x =
      arrayProc P (C.gL t q (C.idx q f)) x := by
    intro q
    rw [gL_idx]
    rfl
  have hR : |arrayProc P (fun y => ((f : Fin m × 𝒳 → ℝ) y - C.proj Q f y) *
      C.indA t Q (C.idx Q f) y) x| ≤ 2 * m * t Q :=
    abs_arrayProc_le_of_bounded P
      (fun y => C.abs_sub_proj_mul_indA_le_of_nonneg t (ht Q).le f y) x
  have h1 := Finset.abs_sum_le_sum_abs (fun q => arrayProc P (fun y =>
    ((f : Fin m × 𝒳 → ℝ) y - C.proj q f y) * C.indB t q (C.idx q f) y) x)
    (Finset.range (Q + 1))
  have h2 := Finset.abs_sum_le_sum_abs (fun q => arrayProc P (fun y =>
    (C.proj q f y - C.proj (q - 1) f y) * C.indA t (q - 1) (C.idx (q - 1) f) y) x)
    (Finset.Ico 1 (Q + 1))
  have h3 := Finset.sum_le_sum fun q (_ : q ∈ Finset.range (Q + 1)) => hB q
  rw [Finset.sum_add_distrib] at h3
  simp only [hL] at h2 ⊢
  have h4 : arrayProc P (C.proj 0 f) x = arrayProc P (C.rep 0 (C.idx 0 f)) x := rfl
  rw [h4]
  have habs := abs_add_four_le (arrayProc P (C.rep 0 (C.idx 0 f)) x)
    (∑ q ∈ Finset.range (Q + 1), arrayProc P (fun y =>
      ((f : Fin m × 𝒳 → ℝ) y - C.proj q f y) * C.indB t q (C.idx q f) y) x)
    (∑ q ∈ Finset.Ico 1 (Q + 1), arrayProc P (C.gL t q (C.idx q f)) x)
    (arrayProc P (fun y => ((f : Fin m × 𝒳 → ℝ) y - C.proj Q f y) *
      C.indA t Q (C.idx Q f) y) x)
  linarith

include hF hm hb hs in
/-- The array supremum is dominated pointwise by a measurable majorant. -/
theorem arrayProcSup_le_majorant (ht : ∀ q, 0 < t q) (Q : ℕ) (x : Fin m → 𝒳) :
    arrayProcSup P H x ≤
      (⨆ k : Tup C.N 0, ENNReal.ofReal |arrayProc P (C.rep 0 k) x|)
      + ∑ q ∈ Finset.range (Q + 1),
          (⨆ k : Tup C.N q, ENNReal.ofReal |arrayProc P (C.gB t q k) x|)
      + ∑ q ∈ Finset.Ico 1 (Q + 1),
          (⨆ k : Tup C.N q, ENNReal.ofReal |arrayProc P (C.gL t q k) x|)
      + ENNReal.ofReal (∑ q ∈ Finset.range (Q + 1), 2 * ((δ / 2 ^ q) ^ 2 / t q)
          + 2 * m * t Q) := by
  unfold arrayProcSup
  refine iSup₂_le fun g hg => ?_
  have h := abs_arrayProc_le_chain t hF hm hb hs ht Q ⟨g, hg⟩ x
  have hc : 0 ≤ ∑ q ∈ Finset.range (Q + 1), 2 * ((δ / 2 ^ q) ^ 2 / t q) + 2 * m * t Q := by
    have := ht Q
    refine add_nonneg (Finset.sum_nonneg fun q _ => ?_) (by positivity)
    have := ht q
    positivity
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_add (by positivity) hc,
    ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    ENNReal.ofReal_add (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  gcongr with q hq q hq
  · exact le_iSup (fun k => ENNReal.ofReal |arrayProc P (C.rep 0 k) x|) _
  · exact le_iSup (fun k => ENNReal.ofReal |arrayProc P (C.gB t q k) x|) _
  · exact le_iSup (fun k => ENNReal.ofReal |arrayProc P (C.gL t q k) x|) _

include hF hm hb hs in
/-- The outer expectation of the array supremum, bounded term by term. -/
theorem outerLIntegral_arrayProcSup_le_chain (hM : 0 < M) (hδ : 0 < δ) (ht : ∀ q, 0 < t q)
    (hne : ∀ q, Nonempty (Tup C.N q)) (Q : ℕ) :
    outerLIntegral (Measure.pi P) (arrayProcSup P H) ≤
      ENNReal.ofReal (2 * δ * √(1 + Real.log (Fintype.card (Tup C.N 0))) +
        2 * M * (1 + Real.log (Fintype.card (Tup C.N 0))))
      + (ENNReal.ofReal (2 * δ * √(1 + Real.log (Fintype.card (Tup C.N 0))) +
        2 * (2 * M) * (1 + Real.log (Fintype.card (Tup C.N 0))))
        + ∑ q ∈ Finset.Ico 1 (Q + 1), ENNReal.ofReal (2 * (δ / 2 ^ q) *
            √(1 + Real.log (Fintype.card (Tup C.N q))) +
          2 * t (q - 1) * (1 + Real.log (Fintype.card (Tup C.N q)))))
      + ∑ q ∈ Finset.Ico 1 (Q + 1), ENNReal.ofReal (2 * (δ / 2 ^ (q - 1)) *
            √(1 + Real.log (Fintype.card (Tup C.N q))) +
          2 * t (q - 1) * (1 + Real.log (Fintype.card (Tup C.N q))))
      + ENNReal.ofReal (∑ q ∈ Finset.range (Q + 1), 2 * ((δ / 2 ^ q) ^ 2 / t q)
          + 2 * m * t Q) := by
  have hFm : ∀ g ∈ H, Measurable g := fun g hg => (hF g hg).1
  have m0 := measurable_iSup_abs_arrayProc P (C.rep 0) (measurable_rep hFm 0)
  have mB : ∀ q, Measurable fun x : Fin m → 𝒳 =>
      ⨆ k : Tup C.N q, ENNReal.ofReal |arrayProc P (C.gB t q k) x| := fun q =>
    measurable_iSup_abs_arrayProc P (C.gB t q) (measurable_gB t hm q)
  have mL : ∀ q, Measurable fun x : Fin m → 𝒳 =>
      ⨆ k : Tup C.N q, ENNReal.ofReal |arrayProc P (C.gL t q k) x| := fun q =>
    measurable_iSup_abs_arrayProc P (C.gL t q) (measurable_gL_of_measurable t hFm hm q)
  have mSB := Finset.measurable_sum (Finset.range (Q + 1)) fun q _ => mB q
  have mSL := Finset.measurable_sum (Finset.Ico 1 (Q + 1)) fun q _ => mL q
  refine (outerLIntegral_le_lintegral (((m0.add mSB).add mSL).add measurable_const)
    fun x => arrayProcSup_le_majorant t hF hm hb hs ht Q x).trans ?_
  simp only [Pi.add_apply]
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ mSL,
    lintegral_add_right _ mSB, lintegral_finsetSum _ fun q _ => mB q,
    lintegral_finsetSum _ fun q _ => mL q, lintegral_const, measure_univ, mul_one]
  have hsplit : ∑ q ∈ Finset.range (Q + 1), ∫⁻ x, (⨆ k : Tup C.N q,
        ENNReal.ofReal |arrayProc P (C.gB t q k) x|) ∂Measure.pi P =
      ∫⁻ x, (⨆ k : Tup C.N 0, ENNReal.ofReal |arrayProc P (C.gB t 0 k) x|) ∂Measure.pi P
        + ∑ q ∈ Finset.Ico 1 (Q + 1), ∫⁻ x, (⨆ k : Tup C.N q,
          ENNReal.ofReal |arrayProc P (C.gB t q k) x|) ∂Measure.pi P := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [hsplit]
  have := hne 0
  gcongr with q hq q hq
  · exact lintegral_iSup_arrayProc_rep_le hF hM hδ
  · exact lintegral_iSup_arrayProc_gB_zero_le t hm hb hs hM hδ
  · have := hne q
    exact lintegral_iSup_arrayProc_gB_le t hm hb hs hδ (Finset.mem_Ico.1 hq).1 (ht _)
  · have := hne q
    exact lintegral_iSup_arrayProc_gL_le t hF hm hb hs hδ (ht _)

end ArrayBounds

end BracketChain

/-! ### The bracketing maximal inequality for arrays -/

/-- Clamping to `[−M, M]` is `1`-Lipschitz. -/
theorem abs_clamp_sub_clamp_le (M a b : ℝ) :
    |max (-M) (min a M) - max (-M) (min b M)| ≤ |a - b| :=
  calc |max (-M) (min a M) - max (-M) (min b M)|
      ≤ max |(-M) - (-M)| |min a M - min b M| := abs_max_sub_max_le_max _ _ _ _
    _ = |min a M - min b M| := by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    _ ≤ max |a - b| |M - M| := abs_min_sub_min_le_max _ _ _ _
    _ = |a - b| := by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

/-- `2m · (δ/2^{m+1})/s ≤ δ` for `s ≥ 1`: the remainder at the last chaining level. -/
theorem two_mul_natCast_mul_thr_le {m : ℕ} {δ s : ℝ} (hδ : 0 < δ) (hs : 1 ≤ s) :
    2 * (m : ℝ) * (δ / 2 ^ (m + 1) / s) ≤ δ := by
  have hm2 : ((2 * m : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    exact_mod_cast (by rw [pow_succ]; omega : 2 * m ≤ 2 ^ (m + 1))
  push_cast at hm2
  have hp : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have h1 : δ / 2 ^ (m + 1) / s ≤ δ / 2 ^ (m + 1) := div_le_self (by positivity) hs
  calc 2 * (m : ℝ) * (δ / 2 ^ (m + 1) / s) ≤ 2 * m * (δ / 2 ^ (m + 1)) := by gcongr
    _ = δ * (2 * m / 2 ^ (m + 1)) := by ring
    _ ≤ δ * 1 := by
        gcongr
        rw [div_le_one hp]
        exact hm2
    _ = δ := mul_one δ

/-- **The bracketing maximal inequality for triangular arrays**, with explicit constants: for
independent `X_{n1}, …, X_{nmₙ}` with laws `P_{ni}` and a class `𝓗` of measurable functions
`h(i, y)` with `|h| ≤ M` and `(∑ᵢ E h(i, X_{ni})²)^{1/2} ≤ δ`,
`E* sup_{h ∈ 𝓗} |∑ᵢ (h(i, X_{ni}) − E h(i, X_{ni}))| ≤ 77 J + 6 M J² / δ²`, where
`J = J_[](δ, 𝓗, L₂(νₙ))` is the bracketing integral (p. 338) for the array measure
`νₙ = ∑ᵢ δᵢ ⊗ P_{ni}` (`arrayMeasure`).

This is the array form of Theorem 2.14.17′ (van der Vaart and Wellner (2023), p. 338), and the
maximal inequality behind the chaining step (2.11.20) of the proof of Theorem 2.11.9
(pp. 307–309). It reduces to the i.i.d. form for `h(i, y) = f(y)/√n`, where `M = ‖f‖_∞/√n`. The
proof follows the library's proof of Theorem 2.14.18′ (`Bracketing/Maximal.lean`): Bernstein
chaining with the truncation thresholds `t_q = δ 2^{-q}/√(1 + log N_{q+1})` (`N_{q+1}` the number
of cells of the common refinement of the first `q + 2` bracket covers), with the mgf bound
`lintegral_exp_arrayProc_le` (independent coordinates) in place of the i.i.d. one, after
clamping the brackets to `[−M, M]`. The book's proof instead uses majorizing measures and
Lemma 2.11.17; the constants `77` and `6` are the library's own. -/
theorem outerLIntegral_arrayProcSup_le {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (P : Fin m → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)] (H : Set (Fin m × 𝒳 → ℝ))
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hH : ∀ h ∈ H, Measurable h ∧ (∀ p, |h p| ≤ M) ∧
      eLpNorm h 2 (arrayMeasure P) ≤ ENNReal.ofReal δ)
    (hJ : l2BracketingIntegral (arrayMeasure P) δ H ≠ ⊤) :
    outerLIntegral (Measure.pi P) (arrayProcSup P H) ≤
      ENNReal.ofReal (77 * (l2BracketingIntegral (arrayMeasure P) δ H).toReal +
        6 * M * (l2BracketingIntegral (arrayMeasure P) δ H).toReal ^ 2 / δ ^ 2) := by
  rcases Set.eq_empty_or_nonempty H with rfl | ⟨f₀, hf₀⟩
  · refine (outerLIntegral_le_lintegral (U := fun _ => 0) measurable_const fun x => ?_).trans ?_
    · simp [arrayProcSup]
    · simp
  set ν := arrayMeasure P with hν
  have hJ' : bracketingIntegral (L2Admissible ν) (l2BracketSize ν) δ H ≠ ⊤ := hJ
  let N : ℕ → ℕ := dyadicCount (L2Admissible ν) (l2BracketSize ν) δ H
  have hcov : ∀ q, ∃ b : Fin (N q) → (Fin m × 𝒳 → ℝ) × (Fin m × 𝒳 → ℝ),
      IsBracketCover (L2Admissible ν) (l2BracketSize ν) (ENNReal.ofReal (δ / 2 ^ q)) H b :=
    fun q => exists_cover_of_bracketingNumber_ne_top
      (bracketingNumber_ne_top_of_bracketingIntegral_ne_top hδ hJ' (by positivity))
  choose b hb using hcov
  set cl : ℝ → ℝ := fun v => max (-M) (min v M) with hcl
  have hclb : ∀ v, |cl v| ≤ M := fun v =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hclf : ∀ f ∈ H, ∀ p, cl (f p) = f p := fun f hf p => by
    have := abs_le.1 ((hH f hf).2.1 p)
    simp only [hcl]
    rw [min_eq_left this.2, max_eq_right this.1]
  have hclmono : Monotone cl := fun a b hab => max_le_max le_rfl (min_le_min hab le_rfl)
  let C : BracketChain H :=
    ⟨N, fun q i p => cl ((b q i).1 p), fun q i p => cl ((b q i).2 p), fun q f hf => by
      obtain ⟨i, hl, hu⟩ := (hb q).2 f hf
      refine ⟨i, fun p => ?_, fun p => ?_⟩
      · show cl ((b q i).1 p) ≤ f p
        rw [← hclf f hf p]
        exact hclmono (hl p)
      · show f p ≤ cl ((b q i).2 p)
        rw [← hclf f hf p]
        exact hclmono (hu p)⟩
  have hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i) := fun q i =>
    ⟨measurable_const.max (((hb q).1 i).1.1.min measurable_const),
      measurable_const.max (((hb q).1 i).1.2.1.min measurable_const)⟩
  have hbd : ∀ q i p, |C.l q i p| ≤ M ∧ |C.u q i p| ≤ M := fun q i p => ⟨hclb _, hclb _⟩
  have hs : ∀ q i, arraySq P (C.u q i - C.l q i) ≤ (δ / 2 ^ q) ^ 2 := by
    intro q i
    have hmeas : Measurable (C.u q i - C.l q i) := (hm q i).2.sub (hm q i).1
    have hbound : ∀ p, |(C.u q i - C.l q i) p| ≤ 2 * M := fun p => by
      have h1 := abs_le.1 (hbd q i p).1
      have h2 := abs_le.1 (hbd q i p).2
      rw [Pi.sub_apply, abs_le]
      constructor <;> linarith
    refine (arraySq_lt_of_eLpNorm_lt P hmeas hbound (by positivity) ?_).le
    refine lt_of_le_of_lt (eLpNorm_mono (f := C.u q i - C.l q i)
      (g := (b q i).2 - (b q i).1) hmeas.aestronglyMeasurable fun p => ?_) ((hb q).1 i).2.2
    show |cl ((b q i).2 p) - cl ((b q i).1 p)| ≤ |(b q i).2 p - (b q i).1 p|
    exact abs_clamp_sub_clamp_le M _ _
  have hF : ∀ f ∈ H, Measurable f ∧ (∀ p, |f p| ≤ M) ∧ arraySq P f ≤ δ ^ 2 := fun f hf =>
    ⟨(hH f hf).1, (hH f hf).2.1,
      arraySq_le_of_eLpNorm_le P (hH f hf).1 (hH f hf).2.1 hδ.le (hH f hf).2.2⟩
  have hne : ∀ q, Nonempty (Tup C.N q) := fun q => ⟨C.idx q ⟨f₀, hf₀⟩⟩
  have hcard : ∀ q, Fintype.card (Tup C.N q) =
      dyadicProd (L2Admissible ν) (l2BracketSize ν) δ H q := fun q => by
    rw [Tup.card]; exact Fin.prod_univ_eq_prod_range N (q + 1)
  set Mq := dyadicProd (L2Admissible ν) (l2BracketSize ν) δ H with hMq
  set J := (l2BracketingIntegral ν δ H).toReal with hJdef
  have hL1 : ∀ q, 1 ≤ entropyLog (Mq q) := fun q => one_le_entropyLog _
  have hsL1 : ∀ q, 1 ≤ √(entropyLog (Mq q)) := fun q => by
    rw [Real.one_le_sqrt]; exact hL1 q
  have hsL : ∀ q, 0 < √(entropyLog (Mq q)) := fun q => zero_lt_one.trans_le (hsL1 q)
  let t : ℕ → ℝ := fun q => (δ / 2 ^ q) / √(entropyLog (Mq (q + 1)))
  have ht : ∀ q, 0 < t q := fun q => by
    have := hsL (q + 1)
    show 0 < (δ / 2 ^ q) / √(entropyLog (Mq (q + 1)))
    positivity
  have hmain := BracketChain.outerLIntegral_arrayProcSup_le_chain t hF hm hbd hs hM hδ ht hne
    (m + 1)
  have hE : ∀ k : ℕ, 1 + Real.log (k : ℝ) = entropyLog k := fun k => rfl
  simp only [hcard, hE] at hmain
  refine hmain.trans ?_
  have hthr : ∀ r, 2 * t r * entropyLog (Mq (r + 1)) =
      2 * (δ / 2 ^ r * √(entropyLog (Mq (r + 1)))) := by
    intro r
    show 2 * ((δ / 2 ^ r) / √(entropyLog (Mq (r + 1)))) * entropyLog (Mq (r + 1)) = _
    calc 2 * ((δ / 2 ^ r) / √(entropyLog (Mq (r + 1)))) * entropyLog (Mq (r + 1))
        = 2 * (δ / 2 ^ r * (entropyLog (Mq (r + 1)) / √(entropyLog (Mq (r + 1))))) := by ring
      _ = 2 * (δ / 2 ^ r * √(entropyLog (Mq (r + 1)))) := by rw [Real.div_sqrt]
  have hhalf : ∀ r, δ / 2 ^ r = 2 * (δ / 2 ^ (r + 1)) := fun r => by
    rw [pow_succ]; field_simp
  have hB : ∀ q ∈ Finset.Ico 1 (m + 1 + 1), 2 * (δ / 2 ^ q) * √(entropyLog (Mq q)) +
      2 * t (q - 1) * entropyLog (Mq q) ≤ 6 * (δ / 2 ^ q * √(entropyLog (Mq q))) := by
    intro q hq
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := (Finset.mem_Ico.1 hq).1; omega⟩
    simp only [Nat.add_sub_cancel]
    rw [hthr r, hhalf r]
    have : 0 ≤ δ / 2 ^ (r + 1) * √(entropyLog (Mq (r + 1))) := by positivity
    linarith
  have hL : ∀ q ∈ Finset.Ico 1 (m + 1 + 1), 2 * (δ / 2 ^ (q - 1)) * √(entropyLog (Mq q)) +
      2 * t (q - 1) * entropyLog (Mq q) ≤ 8 * (δ / 2 ^ q * √(entropyLog (Mq q))) := by
    intro q hq
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := (Finset.mem_Ico.1 hq).1; omega⟩
    simp only [Nat.add_sub_cancel]
    rw [hthr r, hhalf r]
    have : 0 ≤ δ / 2 ^ (r + 1) * √(entropyLog (Mq (r + 1))) := by positivity
    linarith
  have hc : ∑ q ∈ Finset.range (m + 1 + 1), 2 * ((δ / 2 ^ q) ^ 2 / t q)
      + 2 * m * t (m + 1) ≤
      2 * ∑ q ∈ Finset.range (m + 1 + 1), δ / 2 ^ q * √(entropyLog (Mq (q + 1))) + δ := by
    have h1 : ∑ q ∈ Finset.range (m + 1 + 1), 2 * ((δ / 2 ^ q) ^ 2 / t q) =
        2 * ∑ q ∈ Finset.range (m + 1 + 1), δ / 2 ^ q * √(entropyLog (Mq (q + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have := hsL (q + 1)
      show 2 * ((δ / 2 ^ q) ^ 2 / ((δ / 2 ^ q) / √(entropyLog (Mq (q + 1))))) = _
      field_simp
    rw [h1]
    have h2 := two_mul_natCast_mul_thr_le (m := m) hδ (hsL1 (m + 1 + 1))
    have h3 : 2 * (m : ℝ) * t (m + 1) =
        2 * (m : ℝ) * (δ / 2 ^ (m + 1) / √(entropyLog (Mq (m + 1 + 1)))) := rfl
    linarith
  calc _ ≤ ENNReal.ofReal (2 * δ * √(entropyLog (Mq 0)) + 2 * M * entropyLog (Mq 0)) +
        (ENNReal.ofReal (2 * δ * √(entropyLog (Mq 0)) + 2 * (2 * M) * entropyLog (Mq 0)) +
          ∑ q ∈ Finset.Ico 1 (m + 1 + 1),
            ENNReal.ofReal (6 * (δ / 2 ^ q * √(entropyLog (Mq q))))) +
        ∑ q ∈ Finset.Ico 1 (m + 1 + 1),
          ENNReal.ofReal (8 * (δ / 2 ^ q * √(entropyLog (Mq q)))) +
        ENNReal.ofReal (2 * ∑ q ∈ Finset.range (m + 1 + 1),
          δ / 2 ^ q * √(entropyLog (Mq (q + 1))) + δ) := by
        gcongr with q hq q hq
        · exact hB q hq
        · exact hL q hq
    _ = ENNReal.ofReal ((2 * δ * √(entropyLog (Mq 0)) + 2 * M * entropyLog (Mq 0)) +
        ((2 * δ * √(entropyLog (Mq 0)) + 2 * (2 * M) * entropyLog (Mq 0)) +
          6 * ∑ q ∈ Finset.Ico 1 (m + 1 + 1), δ / 2 ^ q * √(entropyLog (Mq q))) +
        8 * ∑ q ∈ Finset.Ico 1 (m + 1 + 1), δ / 2 ^ q * √(entropyLog (Mq q)) +
        (2 * ∑ q ∈ Finset.range (m + 1 + 1), δ / 2 ^ q * √(entropyLog (Mq (q + 1))) + δ)) := by
        have hl0 := hL1 0
        rw [Finset.mul_sum _ _ (6 : ℝ), Finset.mul_sum _ _ (8 : ℝ),
          ← ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity),
          ← ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hS := sum_dyadic_prod_entropy_le hδ hJ' (m + 1)
        have hS' := sum_Ico_dyadic_prod_entropy_le_half (adm := L2Admissible ν)
          (size := l2BracketSize ν) hδ.le H (m + 1)
        have hF4 := mul_sqrt_entropyLog_dyadicCount_zero_le hδ hJ'
        have hδJ := le_toReal_bracketingIntegral (adm := L2Admissible ν)
          (size := l2BracketSize ν) δ hJ'
        have hM0 : Mq 0 = dyadicCount (L2Admissible ν) (l2BracketSize ν) δ H 0 := by
          simp [hMq, dyadicProd]
        rw [← hM0] at hF4
        rw [← hMq] at hS hS'
        change _ ≤ J at hF4 hδJ
        change _ ≤ 8 * J at hS
        have hl0 : 0 ≤ entropyLog (Mq 0) := zero_le_one.trans (hL1 0)
        have hsq : √(entropyLog (Mq 0)) ^ 2 = entropyLog (Mq 0) := Real.sq_sqrt hl0
        have hds : 0 ≤ δ * √(entropyLog (Mq 0)) := by positivity
        have hL0 : M * entropyLog (Mq 0) ≤ M * J ^ 2 / δ ^ 2 := by
          have hsq' : (δ * √(entropyLog (Mq 0))) ^ 2 ≤ J ^ 2 := pow_le_pow_left₀ hds hF4 2
          rw [mul_pow, hsq] at hsq'
          rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hM.le
          rw [le_div_iff₀ (by positivity)]
          linarith
        rw [show 6 * M * J ^ 2 / δ ^ 2 = 6 * (M * J ^ 2 / δ ^ 2) by ring]
        nlinarith

/-! ### Auxiliary facts on the array process -/

section ArrayAux

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}


/-- `(∑ᵢ E g(i, X_{ni})²)^{1/2} ≤ γ` gives `‖g‖_{L₂(νₙ)} ≤ γ`. -/
theorem eLpNorm_arrayMeasure_le_of_sum_lintegral_sq_le (P : Fin m → Measure 𝒳)
    {g : Fin m × 𝒳 → ℝ} (hg : Measurable g) {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∑ i, ∫⁻ y, ENNReal.ofReal (g (i, y) ^ 2) ∂P i ≤ ENNReal.ofReal (γ ^ 2)) :
    eLpNorm g 2 (arrayMeasure P) ≤ ENNReal.ofReal γ := by
  rw [eLpNorm_arrayMeasure P hg]
  simp_rw [enorm_rpow_two_eq_ofReal_sq]
  calc (∑ i, ∫⁻ y, ENNReal.ofReal (g (i, y) ^ 2) ∂P i) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (γ ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal γ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq hγ]

theorem arrayProc_const_mul (P : Fin m → Measure 𝒳) (c : ℝ) (g : Fin m × 𝒳 → ℝ)
    (x : Fin m → 𝒳) : arrayProc P (fun p => c * g p) x = c * arrayProc P g x := by
  simp only [arrayProc, integral_const_mul, Finset.mul_sum, mul_sub]

/-- For `g ≥ 0`, `|∑ᵢ (g − Eg)(i, xᵢ)| ≤ ∑ᵢ g(i, xᵢ) + ∑ᵢ E g(i, X_{ni})`. -/
theorem abs_arrayProc_le_of_nonneg (P : Fin m → Measure 𝒳) {g : Fin m × 𝒳 → ℝ}
    (hg0 : ∀ p, 0 ≤ g p) (x : Fin m → 𝒳) :
    |arrayProc P g x| ≤ ∑ i, g (i, x i) + ∑ i, ∫ y, g (i, y) ∂P i := by
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 := hg0 (i, x i)
  have h2 : 0 ≤ ∫ y, g (i, y) ∂P i := integral_nonneg fun y => hg0 (i, y)
  rw [abs_le]
  constructor <;> linarith

end ArrayAux

/-! ### Theorem 2.11.9: asymptotic equicontinuity -/

/-- The class `{(i, y) ↦ Wᵢ(y, t) : t ∈ T}` of functions on `{1, …, mₙ} × 𝒳` of an array of
processes `Wᵢ(·, t)`. Its `L₂(νₙ)` bracketing numbers (`arrayMeasure`) are the bracket form of
the book's `N_[](ε, 𝓕, Lⁿ₂)` (p. 301). -/
def arrayClass {T 𝒳 : Type*} {k : ℕ} (W : Fin k → 𝒳 → T → ℝ) : Set (Fin k × 𝒳 → ℝ) :=
  range fun t (p : Fin k × 𝒳) => W p.1 p.2 t

section Equicontinuity

variable {T : Type*} [PseudoMetricSpace T]

/-- **The key estimate for Theorem 2.11.9 at a fixed `n`.** Let `Wᵢ(·, t)` be independent
processes with laws `Qᵢ` and measurable integrable envelopes `Gᵢ ≥ |Wᵢ(·, t)|`, and let
`Y(x, t) = ∑ᵢ (Wᵢ(xᵢ, t) − E Wᵢ(·, t))`. Fix a truncation level `K > 0`. If
`‖W(s) − W(t)‖_{L₂(νₙ)} ≤ γ` whenever `ρ(s, t) < δ`, and `J_[](γ, 𝓦, L₂(νₙ)) ≤ b` for the class
`𝓦 = arrayClass W`, then
`P(∃ s, t : ρ(s, t) < δ, |Y(s) − Y(t)| > ε)
  ≤ (308√2 b + 96 K b²/γ²)/ε + (16/ε) ∑ᵢ E Gᵢ 1{Gᵢ > K/2}`.
The proof truncates the differences at `2G ≤ K` (`truncLow`/`truncHigh` of
`Bracketing/L2Truncation.lean`), applies the array maximal inequality
`outerLIntegral_arrayProcSup_le` to the truncated part (the class of truncated differences scaled
by `(2K)⁻¹`, at radius `γ/(2K)`), whose bracketing integral is at most
`2√2 (2K)⁻¹ J_[](γ, 𝓦)`, and Markov's inequality to the tail. The form and the constants are the
library's own; the book's proof truncates at a sequence `ηₙ ↓ 0` (p. 307). -/
theorem measure_closePairs_le_of_bracketing {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    (Q : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (Q i)] (W : Fin k → 𝒳 → T → ℝ)
    (hWm : ∀ i t, Measurable fun y => W i y t)
    (hWi : ∀ i t, Integrable (fun y => W i y t) (Q i))
    (G : Fin k → 𝒳 → ℝ) (hGm : ∀ i, Measurable (G i)) (hGi : ∀ i, Integrable (G i) (Q i))
    (hWG : ∀ i y t, |W i y t| ≤ G i y)
    (Y : (Fin k → 𝒳) → T → ℝ) (hY : ∀ x t, Y x t = ∑ i, (W i (x i) t - ∫ y, W i y t ∂Q i))
    {K δ γ b ε : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hb : 0 ≤ b) (hε : 0 < ε)
    (hL2 : ∀ s t, dist s t < δ →
      eLpNorm (fun p : Fin k × 𝒳 => W p.1 p.2 s - W p.1 p.2 t) 2 (arrayMeasure Q) ≤
        ENNReal.ofReal γ)
    (hJ : l2BracketingIntegral (arrayMeasure Q) γ (arrayClass W) ≤ ENNReal.ofReal b) :
    Measure.pi Q {x | ∃ s t, dist s t < δ ∧ ε < |Y x s - Y x t|} ≤
      ENNReal.ofReal ((308 * √2 * b + 96 * K * b ^ 2 / γ ^ 2) / ε) +
      ENNReal.ofReal (16 / ε) *
        ∑ i, ∫⁻ y, ENNReal.ofReal ({x : ℝ | K / 2 < x}.indicator id (G i y)) ∂Q i := by
  set ν := arrayMeasure Q with hν
  set G' : Fin k × 𝒳 → ℝ := fun p => G p.1 p.2 with hG'
  have hG'm : Measurable G' := measurable_from_prod_countable_right fun i => hGm i
  set fW : T → Fin k × 𝒳 → ℝ := fun t p => W p.1 p.2 t with hfW
  have hfWm : ∀ t, Measurable (fW t) := fun t =>
    measurable_from_prod_countable_right fun i => hWm i t
  set H : Set (Fin k × 𝒳 → ℝ) :=
    (fun st : T × T => truncLow G' K (fW st.1 - fW st.2)) '' {st | dist st.1 st.2 < δ} with hH
  have hHsub : H ⊆ truncDiffs G' K (arrayClass W) := by
    rintro _ ⟨st, -, rfl⟩
    exact ⟨(fW st.1, fW st.2), ⟨⟨st.1, rfl⟩, ⟨st.2, rfl⟩⟩, rfl⟩
  have hdG : ∀ s t p, |(fW s - fW t) p| ≤ 2 * G' p := fun s t p => by
    have h1 := hWG p.1 p.2 s
    have h2 := hWG p.1 p.2 t
    have h3 := abs_sub (W p.1 p.2 s) (W p.1 p.2 t)
    show |W p.1 p.2 s - W p.1 p.2 t| ≤ 2 * G p.1 p.2
    linarith
  set r : ℝ := (2 * K)⁻¹ * γ with hr
  have hr0 : 0 < r := by positivity
  have hHp : ∀ h ∈ H, Measurable h ∧ (∀ p, |h p| ≤ 1 / 2) ∧
      eLpNorm h 2 ν ≤ ENNReal.ofReal r := by
    rintro _ ⟨⟨s, t⟩, hst, rfl⟩
    refine ⟨measurable_truncLow hG'm K ((hfWm s).sub (hfWm t)),
      fun p => abs_truncLow_le hK (hdG s t) p, ?_⟩
    refine (eLpNorm_truncLow_le hG'm hK ((hfWm s).sub (hfWm t))).trans ?_
    rw [hr, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact hL2 s t hst
  set b' : ℝ := 2 * √2 * (2 * K)⁻¹ * b with hb'
  have hJH : l2BracketingIntegral ν r H ≤ ENNReal.ofReal b' := by
    calc l2BracketingIntegral ν r H
        ≤ l2BracketingIntegral ν r (truncDiffs G' K (arrayClass W)) :=
          bracketingIntegral_mono_set hHsub
      _ ≤ ENNReal.ofReal (2 * √2 * (2 * K)⁻¹) * l2BracketingIntegral ν γ (arrayClass W) :=
          l2BracketingIntegral_truncDiffs_le hG'm hK _ hγ
      _ ≤ ENNReal.ofReal (2 * √2 * (2 * K)⁻¹) * ENNReal.ofReal b := by gcongr
      _ = ENNReal.ofReal b' := (ENNReal.ofReal_mul (by positivity)).symm
  have hJHt : l2BracketingIntegral ν r H ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJH
  have hb'0 : 0 ≤ b' := by positivity
  have hJr : (l2BracketingIntegral ν r H).toReal ≤ b' := ENNReal.toReal_le_of_le_ofReal hb'0 hJH
  have hmax : outerLIntegral (Measure.pi Q) (arrayProcSup Q H) ≤
      ENNReal.ofReal (77 * b' + 3 * (b' ^ 2 / r ^ 2)) := by
    refine (outerLIntegral_arrayProcSup_le Q H (M := 1 / 2) (by norm_num) hr0 hHp hJHt).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h0 : 0 ≤ (l2BracketingIntegral ν r H).toReal := ENNReal.toReal_nonneg
    have h2 : (l2BracketingIntegral ν r H).toReal ^ 2 ≤ b' ^ 2 := pow_le_pow_left₀ h0 hJr 2
    have h3 := div_le_div_of_nonneg_right h2 (sq_nonneg r)
    calc 77 * (l2BracketingIntegral ν r H).toReal +
          6 * (1 / 2) * (l2BracketingIntegral ν r H).toReal ^ 2 / r ^ 2
        = 77 * (l2BracketingIntegral ν r H).toReal +
          3 * ((l2BracketingIntegral ν r H).toReal ^ 2 / r ^ 2) := by ring
      _ ≤ 77 * b' + 3 * (b' ^ 2 / r ^ 2) := by linarith
  -- the tail majorant
  set Gh : Fin k × 𝒳 → ℝ := {z | K < 2 * G' z}.indicator (fun z => 2 * G' z) with hGh
  have hGhm : Measurable Gh :=
    (hG'm.const_mul 2).indicator (measurableSet_lt measurable_const (hG'm.const_mul 2))
  have hGh0 : ∀ p, 0 ≤ Gh p := fun p => by
    simp only [hGh, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h
    · linarith
    · exact le_rfl
  have hGhle : ∀ p, Gh p ≤ |2 * G' p| := fun p => by
    simp only [hGh, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h
    · exact le_abs_self _
    · exact abs_nonneg _
  have hGhi : SliceIntegrable Q Gh := fun i =>
    ((hGi i).const_mul 2).mono (hGhm.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hGh0 (i, y))]
        exact hGhle (i, y))
  set R : (Fin k → 𝒳) → ℝ := fun x => ∑ i, Gh (i, x i) + 3 * ∑ i, ∫ y, Gh (i, y) ∂Q i
    with hR
  have hpt : ∀ x s t, |Y x s - Y x t| ≤
      2 * K * |arrayProc Q (truncLow G' K (fW s - fW t)) x| + R x := by
    intro x s t
    have hYd : Y x s - Y x t = arrayProc Q (fW s - fW t) x := by
      rw [hY, hY, arrayProc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hfW, Pi.sub_apply]
      rw [integral_sub (hWi i s) (hWi i t)]
      ring
    have hhm : Measurable (fW s - fW t) := (hfWm s).sub (hfWm t)
    have hsplit : fW s - fW t = (fun p => 2 * K * truncLow G' K (fW s - fW t) p) +
        truncHigh G' K (fW s - fW t) := by
      funext p
      simp only [Pi.add_apply]
      exact (truncLow_add_truncHigh G' hK (fW s - fW t) p).symm
    have htl : SliceIntegrable Q (fun p => 2 * K * truncLow G' K (fW s - fW t) p) :=
      sliceIntegrable_of_abs_le Q ((measurable_truncLow hG'm K hhm).const_mul _)
        (c := 2 * K * (1 / 2)) (fun p => by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * K)]
          exact mul_le_mul_of_nonneg_left (abs_truncLow_le hK (hdG s t) p) (by positivity))
    have hthb : ∀ p, |truncHigh G' K (fW s - fW t) p| ≤ Gh p := fun p =>
      abs_truncHigh_le (hdG s t) p
    have hth : SliceIntegrable Q (truncHigh G' K (fW s - fW t)) := fun i =>
      (hGhi i).mono
        ((measurable_truncHigh hG'm K hhm).comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hGh0 (i, y))]
          exact hthb (i, y))
    rw [hYd, arrayProc_congr Q hsplit x, arrayProc_add Q htl hth, arrayProc_const_mul]
    have h1 := abs_arrayProc_le_of_abs_le Q hth hGhi hthb x
    have h2 := abs_arrayProc_le_of_nonneg Q hGh0 x
    have h3 := abs_add_le (2 * K * arrayProc Q (truncLow G' K (fW s - fW t)) x)
      (arrayProc Q (truncHigh G' K (fW s - fW t)) x)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * K)] at h3
    simp only [hR]
    linarith
  have hsub : {x | ∃ s t, dist s t < δ ∧ ε < |Y x s - Y x t|} ⊆
      {x | ENNReal.ofReal (ε / (4 * K)) < arrayProcSup Q H x} ∪
        {x | ENNReal.ofReal (ε / 2) < ENNReal.ofReal (R x)} := by
    rintro x ⟨s, t, hst, hlt⟩
    have hp := hpt x s t
    by_cases hR2 : R x ≤ ε / 2
    · left
      have ha : ε / (4 * K) < |arrayProc Q (truncLow G' K (fW s - fW t)) x| := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff
        (lt_of_le_of_lt (by positivity) ha)).2 ha) ?_
      exact le_iSup₂ (f := fun g (_ : g ∈ H) => ENNReal.ofReal |arrayProc Q g x|) _
        ⟨(s, t), hst, rfl⟩
    · right
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (not_le.1 hR2)
  have hRm : Measurable fun x => ENNReal.ofReal (R x) := by
    refine (Measurable.add ?_ measurable_const).ennreal_ofReal
    exact Finset.measurable_sum Finset.univ fun i _ =>
      hGhm.comp ((measurable_const (a := i)).prodMk (measurable_pi_apply i))
  have hint : ∀ i, ENNReal.ofReal (∫ y, Gh (i, y) ∂Q i) = ∫⁻ y, ENNReal.ofReal (Gh (i, y)) ∂Q i :=
    fun i => ofReal_integral_eq_lintegral_ofReal (hGhi i) (ae_of_all _ fun y => hGh0 _)
  have heval : ∀ i, ∫⁻ x, ENNReal.ofReal (Gh (i, x i)) ∂Measure.pi Q =
      ∫⁻ y, ENNReal.ofReal (Gh (i, y)) ∂Q i := fun i =>
    (measurePreserving_eval Q i).lintegral_comp (f := fun y => ENNReal.ofReal (Gh (i, y)))
      (hGhm.comp measurable_prodMk_left).ennreal_ofReal
  have hlintR : ∫⁻ x, ENNReal.ofReal (R x) ∂Measure.pi Q =
      4 * ∑ i, ∫⁻ y, ENNReal.ofReal (Gh (i, y)) ∂Q i := by
    have hS0 : ∀ x : Fin k → 𝒳, 0 ≤ ∑ i, Gh (i, x i) := fun x =>
      Finset.sum_nonneg fun i _ => hGh0 _
    have hI0 : 0 ≤ ∑ i, ∫ y, Gh (i, y) ∂Q i :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun y => hGh0 _
    calc ∫⁻ x, ENNReal.ofReal (R x) ∂Measure.pi Q
        = ∫⁻ x, (∑ i, ENNReal.ofReal (Gh (i, x i)) +
            ENNReal.ofReal (3 * ∑ i, ∫ y, Gh (i, y) ∂Q i)) ∂Measure.pi Q := by
          refine lintegral_congr fun x => ?_
          simp only [hR]
          rw [ENNReal.ofReal_add (hS0 x) (by positivity),
            ENNReal.ofReal_sum_of_nonneg fun i _ => hGh0 _]
      _ = ∑ i, ∫⁻ y, ENNReal.ofReal (Gh (i, y)) ∂Q i +
            3 * ∑ i, ∫⁻ y, ENNReal.ofReal (Gh (i, y)) ∂Q i := by
          have hmi : ∀ i, Measurable fun x : Fin k → 𝒳 => ENNReal.ofReal (Gh (i, x i)) :=
            fun i => (hGhm.comp (measurable_const.prodMk (measurable_pi_apply i))).ennreal_ofReal
          rw [lintegral_add_right _ measurable_const, lintegral_finsetSum _ (fun i _ => hmi i),
            lintegral_const, measure_univ, mul_one]
          congr 1
          · exact Finset.sum_congr rfl fun i _ => heval i
          · rw [ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun y => hGh0 _,
              ENNReal.ofReal_ofNat]
            simp_rw [hint]
      _ = 4 * ∑ i, ∫⁻ y, ENNReal.ofReal (Gh (i, y)) ∂Q i := by ring
  have hGhG : ∀ i y, ENNReal.ofReal (Gh (i, y)) =
      2 * ENNReal.ofReal ({x : ℝ | K / 2 < x}.indicator id (G i y)) := by
    intro i y
    simp only [hGh, hG', Set.indicator_apply, Set.mem_ofPred_eq, id]
    by_cases h1 : K < 2 * G i y
    · have h2 : K / 2 < G i y := by linarith
      simp only [h1, h2, ↓reduceIte]
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    · have h2 : ¬ K / 2 < G i y := fun h => h1 (by linarith)
      simp [h1, h2]
  set L := ∑ i, ∫⁻ y, ENNReal.ofReal ({x : ℝ | K / 2 < x}.indicator id (G i y)) ∂Q i with hL
  have hsumGh : ∑ i, ∫⁻ y, ENNReal.ofReal (Gh (i, y)) ∂Q i = 2 * L := by
    simp_rw [hGhG]
    rw [hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact lintegral_const_mul _ ((measurable_id.indicator measurableSet_Ioi).comp
      (hGm i)).ennreal_ofReal
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb'sq : b' ^ 2 = (2 * K)⁻¹ ^ 2 * (8 * b ^ 2) := by
    calc b' ^ 2 = (2 * K)⁻¹ ^ 2 * (4 * √2 ^ 2 * b ^ 2) := by rw [hb']; ring
      _ = (2 * K)⁻¹ ^ 2 * (8 * b ^ 2) := by rw [hs2]; ring
  have hfirst : (77 * b' + 3 * (b' ^ 2 / r ^ 2)) / (ε / (4 * K)) =
      (308 * √2 * b + 96 * K * b ^ 2 / γ ^ 2) / ε := by
    rw [hb'sq, hr, hb']
    field_simp
    ring
  calc Measure.pi Q {x | ∃ s t, dist s t < δ ∧ ε < |Y x s - Y x t|}
      ≤ Measure.pi Q {x | ENNReal.ofReal (ε / (4 * K)) < arrayProcSup Q H x} +
          Measure.pi Q {x | ENNReal.ofReal (ε / 2) < ENNReal.ofReal (R x)} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ outerLIntegral (Measure.pi Q) (arrayProcSup Q H) / ENNReal.ofReal (ε / (4 * K)) +
          outerLIntegral (Measure.pi Q) (fun x => ENNReal.ofReal (R x)) /
            ENNReal.ofReal (ε / 2) := by
        gcongr
        · exact measure_lt_le_outerLIntegral_div _ _
            (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
        · exact measure_lt_le_outerLIntegral_div _ _
            (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (77 * b' + 3 * (b' ^ 2 / r ^ 2)) / ENNReal.ofReal (ε / (4 * K)) +
          4 * (2 * L) / ENNReal.ofReal (ε / 2) := by
        rw [outerLIntegral_of_measurable hRm, hlintR, hsumGh]
        gcongr
    _ = ENNReal.ofReal ((308 * √2 * b + 96 * K * b ^ 2 / γ ^ 2) / ε) +
          ENNReal.ofReal (16 / ε) * L := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity), hfirst]
        congr 1
        rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by positivity), ← mul_assoc,
          show (4 : ℝ≥0∞) * 2 = ENNReal.ofReal 8 by norm_num, mul_comm _ L, mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num), mul_comm L]
        congr 2
        field_simp
        norm_num

end Equicontinuity

/-! ### Theorem 2.11.9 -/

section BracketingCLT

variable {T : Type*} [PseudoMetricSpace T] {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

/-- **Theorem 2.11.9, asymptotic equicontinuity** (van der Vaart and Wellner (2023), §2.11.2,
pp. 301–302; proof pp. 307–310), in `ε`-`δ` form. For each `n`, let `Z_{n1}, …, Z_{nmₙ}` be
independent processes indexed by a semimetric space `(T, ρ)`, `Z_{ni}(t) = Z n i (xᵢ, t)` on
`(𝒳ₙ^{mₙ}, ⊗ᵢ P_{ni})` (the convention of `Donsker/IndependentProcesses.lean`), with
`Z_{ni}(·, t)` measurable, and integrable for all large `n`, and let `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})`.
Assume:
* (Lindeberg condition on norms, first display of Theorem 2.11.9) measurable envelopes
  `F_{ni} ≥ |Z_{ni}(·, t)|`, integrable for all large `n`, with `∑ᵢ E F_{ni} 1{F_{ni} > η} → 0`
  for every `η > 0`;
* (`L₂`-equicontinuity, second display) for every `γ > 0` there is `δ > 0` with
  `(∑ᵢ E (Z_{ni}(s) − Z_{ni}(t))²)^{1/2} ≤ γ` whenever `ρ(s, t) < δ`, eventually, written as the
  `L₂(νₙ)` norm for `νₙ = arrayMeasure (P n)` (`eLpNorm_arrayMeasure`);
* (bracketing entropy, third display) for every `b > 0` there is `γ > 0` with
  `J_[](γ, 𝓩ₙ, L₂(νₙ)) ≤ b` eventually, for `𝓩ₙ = arrayClass (Z n)`.
Then `Xₙ` is asymptotically uniformly `ρ`-equicontinuous in probability.

**Compared with the book.** The book's `N_[](ε, 𝓕, Lⁿ₂)` counts partitions `𝓕 = ∪ⱼ 𝓕_{εj}` with
`∑ᵢ E* sup_{f,g ∈ 𝓕_{εj}} |Z_{ni}(f) − Z_{ni}(g)|² ≤ ε²` (p. 301). Here brackets for the
functions `(i, y) ↦ Z_{ni}(y, t)` in `L₂(νₙ)` are used instead. A partition at level `ε` gives
brackets of twice the width (`2ε`): centre at a member of each set, which must be in `L₂(νₙ)`,
and half-width a measurable majorant of the oscillation, which exists because of the outer
expectation and is finite given a measurable real envelope. Brackets give partitions of the
same size, so the two numbers are comparable within a factor `2` in `ε`
(`EmpiricalProcess.Donsker.BracketingArraysPartition`, where Theorem 2.11.9 is also stated with
the partition form). The
envelope `F_{ni}` stands for the measurable cover of `‖Z_{ni}‖_T` in the book's `E*`. The book's
"for every `δₙ ↓ 0`" forms are `asymptoticallyEquicontinuous_of_bracketing_of_tendsto`; its
`√(log N)` is the library's `√(1 + log N)` (`l2BracketingIntegral`), and the two conditions
`∫₀^{δₙ} → 0` are equivalent. The book's finite second moments are not assumed separately; for
large `n` they are implied by the bracketing condition (a finite `L₂(νₙ)` bracket cover forces
square integrability). The gains over the book are the bracket form and that no measurability of
suprema is assumed: the maximal inequality bounds outer expectations. The book also notes
(p. 302) that the second display is unnecessary for partitions independent of `n`; that is
`partitionCondition_of_uniformPartitions` in `EmpiricalProcess.Donsker.BracketingArraysPartition`.

**Proof.** Not the book's majorizing-measure chaining (Lemmas 2.11.17, 2.11.21). Truncate at a
fixed level `K` (chosen after the radius `γ`), bound the truncated part by the array maximal
inequality `outerLIntegral_arrayProcSup_le` (Bernstein-type chaining with mgf bounds), and the
tail by Markov's inequality and the Lindeberg condition (`measure_closePairs_le_of_bracketing`). -/
theorem asymptoticallyEquicontinuous_of_bracketing
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hZi : ∀ᶠ n in atTop, ∀ i t, Integrable (fun y => Z n i y t) (P n i))
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ γ : ℝ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ s t, dist s t < δ →
      eLpNorm (fun p : Fin (m n) × 𝒳 n => Z n p.1 p.2 s - Z n p.1 p.2 t) 2
        (arrayMeasure (P n)) ≤ ENNReal.ofReal γ)
    (hJ : ∀ b : ℝ, 0 < b → ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop,
      l2BracketingIntegral (arrayMeasure (P n)) γ (arrayClass (Z n)) ≤ ENNReal.ofReal b) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi (P n)) X atTop := by
  intro ε η hε hη
  set b : ℝ := ε * η / 2048 with hbdef
  have hb : 0 < b := by positivity
  obtain ⟨γ, hγ, hJev⟩ := hJ b hb
  set K : ℝ := ε * η * γ ^ 2 / (384 * b ^ 2) with hKdef
  have hK : 0 < K := by positivity
  obtain ⟨δ, hδ, hL2ev⟩ := hL2 γ hγ
  have hLev := (hLind (K / 2) (by positivity)).eventually
    (ge_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < ε * η / 64)))
  have hs2 : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have e1 : (308 * √2 * b + 96 * K * b ^ 2 / γ ^ 2) / ε ≤ η / 2 := by
    have hKb : 96 * K * b ^ 2 / γ ^ 2 = ε * η / 4 := by
      rw [hKdef]
      field_simp
      ring
    rw [div_le_iff₀ hε, hKb, hbdef]
    nlinarith [mul_pos hε hη]
  refine ⟨δ, hδ, lt_of_le_of_lt (limsup_le_of_le (h := ?_)
    (a := ENNReal.ofReal (3 * η / 4))) ((ENNReal.ofReal_lt_ofReal_iff hη).2 (by linarith))⟩
  filter_upwards [hJev, hL2ev, hLev, hZi, hFi] with n hJn hL2n hLn hZin hFin
  calc Measure.pi (P n) {ω | ∃ s t, dist s t < δ ∧ ε < |X n ω s - X n ω t|}
      ≤ ENNReal.ofReal ((308 * √2 * b + 96 * K * b ^ 2 / γ ^ 2) / ε) +
        ENNReal.ofReal (16 / ε) *
          ∑ i, ∫⁻ y, ENNReal.ofReal ({x : ℝ | K / 2 < x}.indicator id (F n i y)) ∂P n i :=
        measure_closePairs_le_of_bracketing (P n) (Z n) (hZm n) hZin (F n) (hFm n) hFin
          (hZF n) (fun x t => X n x t) (hX n) hK hγ hb.le hε hL2n hJn
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (16 / ε) * ENNReal.ofReal (ε * η / 64) := by
        gcongr
    _ = ENNReal.ofReal (3 * η / 4) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        field_simp
        ring

/-- **Theorem 2.11.9, asymptotic equicontinuity, with the book's "for every `δₙ ↓ 0`"
conditions** (van der Vaart and Wellner (2023), p. 301):
`sup_{ρ(s,t)<δₙ} ∑ᵢ E (Z_{ni}(s) − Z_{ni}(t))² → 0` and `J_[](δₙ, 𝓩ₙ, L₂(νₙ)) → 0` for every
nonincreasing `δₙ → 0` of positive numbers, with the Lindeberg condition of
`asymptoticallyEquicontinuous_of_bracketing`. -/
theorem asymptoticallyEquicontinuous_of_bracketing_of_tendsto
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hZi : ∀ᶠ n in atTop, ∀ i t, Integrable (fun y => Z n i y t) (P n i))
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ∑ i, ∫⁻ y, ENNReal.ofReal ((Z n i y s - Z n i y t) ^ 2) ∂P n i) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => l2BracketingIntegral (arrayMeasure (P n)) (δ n) (arrayClass (Z n)))
        atTop (𝓝 0)) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi (P n)) X atTop := by
  refine asymptoticallyEquicontinuous_of_bracketing hZm hZi hX F hFm hFi hZF hLind
    (fun γ hγ => ?_) (fun b hb => ?_)
  · obtain ⟨δ, hδ, hev⟩ := exists_pos_eventually_le_of_forall_antitone
      (u := fun n δ => ⨆ (s : T) (t : T) (_ : dist s t < δ),
        ∑ i, ∫⁻ y, ENNReal.ofReal ((Z n i y s - Z n i y t) ^ 2) ∂P n i) hL2
      (η := ENNReal.ofReal (γ ^ 2)) (ENNReal.ofReal_pos.2 (by positivity))
    refine ⟨δ, by exact_mod_cast hδ, ?_⟩
    filter_upwards [hev] with n hn s t hst
    have hle : ∑ i, ∫⁻ y, ENNReal.ofReal ((Z n i y s - Z n i y t) ^ 2) ∂P n i ≤
        ⨆ (s : T) (t : T) (_ : dist s t < (δ : ℝ)),
          ∑ i, ∫⁻ y, ENNReal.ofReal ((Z n i y s - Z n i y t) ^ 2) ∂P n i :=
      le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hst le_rfl))
    exact eLpNorm_arrayMeasure_le_of_sum_lintegral_sq_le (P n)
      (measurable_from_prod_countable_right fun i => (hZm n i s).sub (hZm n i t)) hγ.le
      (hle.trans hn)
  · obtain ⟨γ, hγ, hev⟩ := exists_pos_eventually_le_of_forall_antitone
      (u := fun n γ => l2BracketingIntegral (arrayMeasure (P n)) γ (arrayClass (Z n))) hJ
      (η := ENNReal.ofReal b) (ENNReal.ofReal_pos.2 hb)
    exact ⟨γ, by exact_mod_cast hγ, hev⟩

/-- **Theorem 2.11.9** (van der Vaart and Wellner (2023), p. 301): under the hypotheses of
`asymptoticallyEquicontinuous_of_bracketing_of_tendsto` on a totally bounded `(T, ρ)`, `Xₙ` is
asymptotically tight in `ℓ^∞(T)`, and if its finite-dimensional marginals converge weakly to laws
`Lm k c`, then it converges weakly to a tight Borel law with these marginals, almost all of whose
paths are uniformly `ρ`-continuous. -/
theorem exists_weakConv_of_bracketing [Nonempty T] (hT : TotallyBounded (univ : Set T))
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hZi : ∀ᶠ n in atTop, ∀ i t, Integrable (fun y => Z n i y t) (P n i))
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ∑ i, ∫⁻ y, ENNReal.ofReal ((Z n i y s - Z n i y t) ^ 2) ∂P n i) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => l2BracketingIntegral (arrayMeasure (P n)) (δ n) (arrayClass (Z n)))
        atTop (𝓝 0))
    (Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)))
    (hmarg : ∀ k (c : Fin k → T),
      WeakConv (fun n => Measure.pi (P n)) (fun n x => coordVec c (X n x)) atTop (Lm k c)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(Lm k c)) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε :=
  exists_weakConv_of_equicontinuous hT
    (asymptoticallyEquicontinuous_of_bracketing_of_tendsto hZm hZi hX F hFm hFi hZF hLind hL2 hJ)
    Lm hmarg

omit [∀ n i, IsProbabilityMeasure (P n i)] in
/-- The Lindeberg condition `∑ᵢ E G² 1{G > η} → 0` implies its first-moment form
`∑ᵢ E G 1{G > η} → 0` (the form of the first display of Theorem 2.11.9, p. 301). -/
theorem tendsto_sum_lintegral_indicator_of_sq {G : ∀ n, Fin (m n) → 𝒳 n → ℝ}
    (hGm : ∀ n i, Measurable (G n i)) (hG2 : ∀ n i, MemLp (G n i) 2 (P n i))
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (G n i y)) ∂P n i) atTop (𝓝 0) := by
  have hpt : ∀ a : ℝ, ENNReal.ofReal ({x : ℝ | η < x}.indicator id a) ≤
      ENNReal.ofReal η⁻¹ * ENNReal.ofReal ({x : ℝ | η < x}.indicator (fun x => x ^ 2) a) := by
    intro a
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, id]
    split_ifs with h
    · rw [inv_mul_eq_div, le_div_iff₀ hη]
      nlinarith
    · simp
  have hmeas : ∀ n i, Measurable fun y => {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) :=
    fun n i => ((measurable_id.pow_const 2).indicator measurableSet_Ioi).comp (hGm n i)
  have hnn : ∀ a : ℝ, 0 ≤ {x : ℝ | η < x}.indicator (fun x => x ^ 2) a := fun a =>
    Set.indicator_nonneg (fun x _ => sq_nonneg x) a
  have hint : ∀ n i, Integrable (fun y => {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y))
      (P n i) := by
    intro n i
    refine (hG2 n i).integrable_sq.mono (hmeas n i).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnn _), abs_of_nonneg (sq_nonneg _)]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hbound : ∀ n, ∑ i, ∫⁻ y, ENNReal.ofReal ({x : ℝ | η < x}.indicator id (G n i y)) ∂P n i ≤
      ENNReal.ofReal η⁻¹ * ENNReal.ofReal (∑ i,
        ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) := by
    intro n
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun y => hnn _), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hint n i) (ae_of_all _ fun y => hnn _),
      ← lintegral_const_mul _ (hmeas n i).ennreal_ofReal]
    exact lintegral_mono fun y => hpt _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    hbound
  have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal η⁻¹)
    (ENNReal.tendsto_ofReal (hGL η hη)) (Or.inr ENNReal.ofReal_ne_top)
  simpa using this

/-- **Theorem 2.11.9 with Gaussian marginals** (van der Vaart and Wellner (2023), p. 301, with the
marginal convergence from the Lindeberg–Feller theorem as in Theorem 2.11.1): let `Gₙᵢ` be
square-integrable measurable envelopes with `∑ᵢ E G²_{ni} 1{G_{ni} > η} → 0` for every `η > 0`,
let the covariances `∑ᵢ cov(Z_{ni}(s), Z_{ni}(t))` converge to `K(s, t)`, and assume the
`L₂`-equicontinuity and bracketing conditions of
`asymptoticallyEquicontinuous_of_bracketing_of_tendsto` on a totally bounded `(T, ρ)`. Then
`Xₙ` converges weakly in `ℓ^∞(T)` to a tight Borel law with marginals `N(0, (K(tⱼ, tₗ))ⱼₗ)`,
almost all of whose paths are uniformly `ρ`-continuous. -/
theorem exists_weakConv_of_bracketing_of_lindeberg [Nonempty T]
    (hT : TotallyBounded (univ : Set T))
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hGm : ∀ n i, Measurable (G n i))
    (hG2 : ∀ n i, MemLp (G n i) 2 (P n i)) (hZG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ∑ i, ∫⁻ y, ENNReal.ofReal ((Z n i y s - Z n i y t) ^ 2) ∂P n i) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => l2BracketingIntegral (arrayMeasure (P n)) (δ n) (arrayClass (Z n)))
        atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, ∫ y, (Z n i y s - ∫ y', Z n i y' s ∂P n i) *
      (Z n i y t - ∫ y', Z n i y' t ∂P n i) ∂P n i) atTop (𝓝 (K s t))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have hZi : ∀ n i t, Integrable (fun y => Z n i y t) (P n i) := fun n i t =>
    (memLp_two_of_abs_le_envelope (W := Z n i) (hZm n i) (hG2 n i) (hZG n i) t).integrable
      one_le_two
  exact exists_weakConv_of_bracketing hT hZm (Eventually.of_forall hZi) hX G hGm
    (Eventually.of_forall fun n i => (hG2 n i).integrable one_le_two) hZG
    (fun η hη => tendsto_sum_lintegral_indicator_of_sq hGm hG2 hGL hη) hL2 hJ _
    (fun k c => weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope hZm hX G hG2 hZG
      hGL hK k c)

end BracketingCLT

/-! ### Theorem 2.11.25: changing classes under bracketing -/

section ChangingClassesBracketing

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {T : Type*}

/-- For the i.i.d. array `(i, y) ↦ n^{-1/2} h(y)`, `‖·‖_{L₂(νₙ)} = ‖h‖_{P,2}` (`n ≥ 1`). -/
theorem eLpNorm_arrayMeasure_inv_sqrt_mul {n : ℕ} (hn : 0 < n) (P : Measure 𝒳) {h : 𝒳 → ℝ}
    (hh : Measurable h) :
    eLpNorm (fun p : Fin n × 𝒳 => (√n)⁻¹ * h p.2) 2 (arrayMeasure fun _ => P) =
      eLpNorm h 2 P := by
  have hm : Measurable fun p : Fin n × 𝒳 => (√n)⁻¹ * h p.2 :=
    measurable_const.mul (hh.comp measurable_snd)
  rw [eLpNorm_arrayMeasure _ hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hh.aestronglyMeasurable, ENNReal.toReal_ofNat]
  congr 1
  simp_rw [enorm_rpow_two_eq_ofReal_sq]
  have hpt : ∀ y, ENNReal.ofReal (((√n)⁻¹ * h y) ^ 2) =
      ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal (h y ^ 2) := by
    intro y
    rw [← ENNReal.ofReal_mul (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [hpt, lintegral_const_mul _ (hh.pow_const 2).ennreal_ofReal, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_inv_cancel₀ (by exact_mod_cast hn.ne'), ENNReal.ofReal_one, one_mul]

/-- **Bracketing numbers of the i.i.d. array** (proof of Theorem 2.11.25, p. 312: "an immediate
consequence of Theorem 2.11.9"): an `L₂(P)` bracket `[l, u]` for `f_{n,t}` gives the
`L₂(νₙ)` bracket `[n^{-1/2} l, n^{-1/2} u]` of the same size for `Z_{ni}(t) = f_{n,t}/√n`, so
`N_[](ε, 𝓩ₙ, L₂(νₙ)) ≤ N_[](ε, 𝓕ₙ, L₂(P))` (`n ≥ 1`). -/
theorem l2BracketingNumber_arrayClass_changingClassArray_le {n : ℕ} (hn : 0 < n)
    (P : Measure 𝒳) (f : ℕ → T → 𝒳 → ℝ) (ε : ℝ≥0∞) :
    l2BracketingNumber (arrayMeasure fun _ : Fin n => P) ε
        (arrayClass (changingClassArray f n)) ≤
      l2BracketingNumber P ε (range (f n)) := by
  have hc : (0 : ℝ) ≤ (√n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hsc : ∀ g : 𝒳 → ℝ, Measurable g → MemLp g 2 P →
      MemLp (fun p : Fin n × 𝒳 => (√n)⁻¹ * g p.2) 2 (arrayMeasure fun _ => P) := by
    intro g hg hgL
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_arrayMeasure_inv_sqrt_mul hn P hg]
    exact hgL.eLpNorm_lt_top
  refine le_iInf₂ fun N ⟨b, hb⟩ => iInf₂_le_of_le N ⟨fun j =>
    ((fun p => (√n)⁻¹ * (b j).1 p.2), (fun p => (√n)⁻¹ * (b j).2 p.2)), fun j => ?_, ?_⟩ le_rfl
  · obtain ⟨⟨hl, hu, hLl, hLu⟩, hle, hs⟩ := hb.1 j
    refine ⟨⟨measurable_const.mul (hl.comp measurable_snd),
      measurable_const.mul (hu.comp measurable_snd), hsc _ hl hLl, hsc _ hu hLu⟩,
      fun p => mul_le_mul_of_nonneg_left (hle p.2) hc, ?_⟩
    have heq : (fun p : Fin n × 𝒳 => (√n)⁻¹ * (b j).2 p.2) -
        (fun p => (√n)⁻¹ * (b j).1 p.2) = fun p => (√n)⁻¹ * ((b j).2 - (b j).1) p.2 := by
      funext p
      simp only [Pi.sub_apply]
      ring
    show eLpNorm _ 2 _ < ε
    rw [heq, eLpNorm_arrayMeasure_inv_sqrt_mul hn P (hu.sub hl)]
    exact hs
  · rintro _ ⟨t, rfl⟩
    obtain ⟨j, hl, hu⟩ := hb.2 (f n t) ⟨t, rfl⟩
    exact ⟨j, fun p => mul_le_mul_of_nonneg_left (hl p.2) hc,
      fun p => mul_le_mul_of_nonneg_left (hu p.2) hc⟩

/-- `J_[](δ, 𝓩ₙ, L₂(νₙ)) ≤ J_[](δ, 𝓕ₙ, L₂(P))` for the i.i.d. array (`n ≥ 1`). -/
theorem l2BracketingIntegral_arrayClass_changingClassArray_le {n : ℕ} (hn : 0 < n)
    (P : Measure 𝒳) (f : ℕ → T → 𝒳 → ℝ) (δ : ℝ) :
    l2BracketingIntegral (arrayMeasure fun _ : Fin n => P) δ
        (arrayClass (changingClassArray f n)) ≤
      l2BracketingIntegral P δ (range (f n)) :=
  lintegral_mono fun _ =>
    entropyIntegrand_mono (l2BracketingNumber_arrayClass_changingClassArray_le hn P f _)

/-- `∑_{i ≤ n} E(Z_{ni}(s) − Z_{ni}(t))² ≤ P(f_{n,s} − f_{n,t})²` for the i.i.d. array, in
extended values (equality for `n ≥ 1`). -/
theorem sum_lintegral_sq_changingClassArray_le (P : Measure 𝒳) (f : ℕ → T → 𝒳 → ℝ)
    (n : ℕ) (s t : T) (hint : Integrable (fun z => (f n s z - f n t z) ^ 2) P) :
    ∑ i : Fin n, ∫⁻ y, ENNReal.ofReal
        ((changingClassArray f n i y s - changingClassArray f n i y t) ^ 2) ∂P ≤
      ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P) := by
  simp only [changingClassArray]
  have hpt : ∀ y, ENNReal.ofReal (((√n)⁻¹ * f n s y - (√n)⁻¹ * f n t y) ^ 2) =
      ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal ((f n s y - f n t y) ^ 2) := by
    intro y
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_sub, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [hpt]
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => sq_nonneg _)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
  refine mul_le_of_le_one_left zero_le ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_inv_cancel₀ (by exact_mod_cast hn.ne'), ENNReal.ofReal_one]

variable [PseudoMetricSpace T]

/-- **Theorem 2.11.25** (van der Vaart and Wellner (2023), §2.11.3, pp. 311–312: changing classes
under a bracketing condition). Let `X₁, X₂, …` be i.i.d. with law `P` and, for each `n`, let
`𝓕ₙ = {f_{n,t} : t ∈ T}` be measurable functions indexed by a totally bounded semimetric space
`(T, ρ)`, with measurable square-integrable envelopes `Fₙ ≥ |f_{n,t}|`. Assume the Lindeberg
condition `P Fₙ² 1{Fₙ > η√n} → 0` and `sup_{ρ(s,t)<δₙ} P(f_{n,s} − f_{n,t})² → 0` of (2.11.23)
(p. 311), and the bracketing condition `J_[](δₙ, 𝓕ₙ, L₂(P)) → 0`, both for every `δₙ ↓ 0`. If
the covariances `P f_{n,s} f_{n,t} − P f_{n,s} P f_{n,t}` converge pointwise to `K`, then
`𝔾ₙ f_{n,t}` converges weakly in `ℓ^∞(T)` to a tight Borel law with marginals
`N(0, (K(tⱼ, tₗ))ⱼₗ)`, almost all of whose paths are uniformly `ρ`-continuous.

**Compared with the book.** The book assumes, besides (2.11.23) with `P* Fₙ² = O(1)`, the
normalized condition `∫₀^{δₙ} √(log N_[](ε ‖Fₙ‖_{P,2}, 𝓕ₙ, L₂(P))) dε → 0`. With
`‖Fₙ‖_{P,2} = O(1)` (and `Fₙ` replaced by `Fₙ ∨ 1`, which only decreases the bracketing numbers in
the normalized integral) it implies the unnormalized condition used here, whose integrand is the
library's `√(1 + log N)` (`tendsto_l2BracketingIntegral_of_normalized`; the theorem under the
book's condition is `exists_weakConv_changingClasses_of_normalizedBracketing`, both in
`EmpiricalProcess.Donsker.ChangingClassesNormalized`). `P Fₙ² = O(1)` itself is not needed
here; only `Fₙ ∈ L₂(P)` for each `n` is used. No measurability of the classes is needed (as in
the book).
**Proof**: the book's ("an immediate consequence of Theorem 2.11.9"): Theorem 2.11.9 for the
array `Z_{ni} = f_{n,t}(Xᵢ)/√n` (`exists_weakConv_of_bracketing_of_lindeberg`), with
`N_[](ε, 𝓩ₙ, L₂(νₙ)) ≤ N_[](ε, 𝓕ₙ, L₂(P))`
(`l2BracketingNumber_arrayClass_changingClassArray_le`). -/
theorem exists_weakConv_changingClasses_of_bracketing [Nonempty T]
    (hT : TotallyBounded (univ : Set T))
    (P : Measure 𝒳) [IsProbabilityMeasure P] {f : ℕ → T → 𝒳 → ℝ}
    (hfm : ∀ n t, Measurable (f n t)) {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n))
    (hfF : ∀ n t z, |f n t z| ≤ F n z) (hF2 : ∀ n, MemLp (F n) 2 P)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => l2BracketingIntegral P (δ n) (range (f n))) atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∫ z, (f n s z - ∫ z', f n s z' ∂P) *
      (f n t z - ∫ z', f n t z' ∂P) ∂P) atTop (𝓝 (K s t)))
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (f n t (x i) - ∫ z, f n t z ∂P)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have hX' : ∀ n x t, X n x t = ∑ i, (changingClassArray f n i (x i) t -
      ∫ y, changingClassArray f n i y t ∂P) := fun n x t => by
    rw [hX, sum_changingClassArray_sub]
  have hf2 : ∀ n t, MemLp (f n t) 2 P := fun n t =>
    memLp_two_of_abs_le_envelope (W := fun y t => f n t y) (fun t => hfm n t) (hF2 n)
      (fun y t => hfF n t y) t
  refine exists_weakConv_of_bracketing_of_lindeberg (𝒳 := fun _ => 𝒳) (m := fun n => n)
    (P := fun _ _ => P) (Z := changingClassArray f) hT (fun n i t => (hfm n t).const_mul _) hX'
    (fun n _ y => (Real.sqrt n)⁻¹ * F n y) (fun n _ => (hFm n).const_mul _)
    (fun n _ => (hF2 n).const_mul _) (fun n i y t => ?_) (fun η hη => ?_)
    (fun δ hδa hδp hδ0 => ?_) (fun δ hδa hδp hδ0 => ?_) (fun s t => ?_)
  · simp only [changingClassArray]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hfF n t y) (inv_nonneg.2 (Real.sqrt_nonneg _))
  · refine (hLind η hη).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (sum_integral_indicator_changingClassArray P F hn η).symm
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL2 δ hδa hδp hδ0)
      (fun _ => zero_le) fun n => ?_
    refine iSup_mono fun s => iSup_mono fun t => iSup_mono fun _ => ?_
    exact sum_lintegral_sq_changingClassArray_le P f n s t ((hf2 n s).sub (hf2 n t)).integrable_sq
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hJ δ hδa hδp hδ0)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact l2BracketingIntegral_arrayClass_changingClassArray_le hn P f _
  · refine (hK s t).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (sum_integral_cov_changingClassArray P f hn s t).symm

/-- **The hypotheses of Theorem 2.11.25** (p. 312) on a changing class `𝓕ₙ = {f_{n,t} : t ∈ T}`
of measurable functions on `(𝒳, P)`, in the form of
`exists_weakConv_changingClasses_of_bracketing`: measurable square-integrable envelopes `Fₙ` with
the Lindeberg condition of (2.11.23), the `L₂` condition of (2.11.23), and the bracketing
condition `J_[](δₙ, 𝓕ₙ, L₂(P)) → 0` for every `δₙ ↓ 0`. The bundle is the library's own device,
parallel to `ChangingClassUniformEntropy`; the covariance condition and total boundedness of `T`
are kept separate. -/
structure ChangingClassBracketing (P : Measure 𝒳) (f : ℕ → T → 𝒳 → ℝ) : Prop where
  measurable : ∀ n t, Measurable (f n t)
  exists_envelope : ∃ F : ℕ → 𝒳 → ℝ, (∀ n, Measurable (F n)) ∧
    (∀ n t z, |f n t z| ≤ F n z) ∧ (∀ n, MemLp (F n) 2 P) ∧
    ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P) atTop (𝓝 0)
  L2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
    Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
      ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P)) atTop (𝓝 0)
  bracketing : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
    Tendsto (fun n => l2BracketingIntegral P (δ n) (range (f n))) atTop (𝓝 0)

/-- **Theorem 2.11.25** with the hypotheses bundled (`ChangingClassBracketing`). -/
theorem ChangingClassBracketing.exists_weakConv [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) {P : Measure 𝒳} [IsProbabilityMeasure P]
    {f : ℕ → T → 𝒳 → ℝ} (hf : ChangingClassBracketing P f) {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∫ z, (f n s z - ∫ z', f n s z' ∂P) *
      (f n t z - ∫ z', f n t z' ∂P) ∂P) atTop (𝓝 (K s t)))
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (f n t (x i) - ∫ z, f n t z ∂P)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  obtain ⟨F, hFm, hfF, hF2, hLind⟩ := hf.exists_envelope
  exact exists_weakConv_changingClasses_of_bracketing hT P hf.measurable hFm hfF hF2 hLind hf.L2
    hf.bracketing hK hX

end ChangingClassesBracketing

end EmpiricalProcess
