/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesUnboundedStability

/-!
# The strong law of large numbers for empirical measures in `W₂`

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951, use in the proof of Theorem 3.2 (p. 940)
that, with probability one, `W₂(Pₙ, P) → 0` for the empirical measures `Pₙ` of an i.i.d. sample
with a finite second moment. `EmpiricalProcess.Literature.DelBarrioLoubesUnboundedStability`
states this as the hypothesis `EmpiricalQuadStrongLaw`. This file proves it, in greater
generality, and restates the theorems of that file without it.

## Main declarations

* `ae_tendsto_quadTransportCost_empiricalMeasure` — **the strong law in `W₂`**: on a separable
  normed additive group with its Borel σ-algebra, for pairwise independent identically
  distributed `X₀, X₁, …` with `E d(X₀, o)² < ∞`, almost surely `W₂²(Pₙ, P) → 0`
  (`quadTransportCost`, the infimum of `∫ ‖x − y‖² dπ` over couplings).
* `quadTransportCost_le_of_simpleFunc` — a deterministic quantization bound for `W₂²(μ, ν)`
  through a simple function `T`, by the cell masses of `μ` and `ν` and the approximation errors
  `∫ ‖x − Tx‖²`.
* `empiricalQuadStrongLaw` — `EmpiricalQuadStrongLaw E` holds for every finite-dimensional real
  inner product space `E` with its Borel σ-algebra.
* `tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier'`,
  `tendsto_mul_variance_empiricalTransportCost_of_brenier'`,
  `tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier'` — **Theorems 3.2 and
  4.1 for `W₂²(Pₙ, Q)` with unbounded supports** under moments of order `2p > 4`, (3) for `P`, a
  Brenier potential and `E|a₀(X₀)|^p < ∞`, with no stability hypothesis and with the strong law
  discharged.
* `tendsto_mul_variance_empiricalTransportCost_self_gaussian'`,
  `tendstoInDistribution_empiricalTransportCost_shift_gaussian'` — the Gaussian non-vacuity
  examples (`P = Q = N(1, 1)`; `Q` the translate of `P = N(1, 1)` by `v`, limit `N(0, 4v²)`)
  with every hypothesis discharged.

## Proof

The classical route combines Varadarajan's theorem (almost sure weak convergence of `Pₙ`), the
strong law for the second moments, and the characterization of `W₂` convergence by weak
convergence and convergence of second moments. Here a direct quantization argument is used
instead, which needs neither weak convergence nor the gluing of couplings.

1. **A deterministic bound** (`quadTransportCost_le_of_simpleFunc`). For probability measures
   `μ`, `ν` and a simple function `T` (finitely many values `z`, cells `{T = z}`),
   `W₂²(μ, ν) ≤ 3 ∫ ‖x − Tx‖² dμ + 3 ∫ ‖y − Ty‖² dν + 3 K_T ∑_z |μ(T = z) − ν(T = z)|` with
   `K_T = ∑_{z, z'} ‖z − z'‖²`. The coupling is `∑_{z, z'} w_{z z'} μ(·|T = z) ⊗ ν(·|T = z')`
   for a coupling matrix `w` of the cell masses with diagonal `min(μ(T = z), ν(T = z))` and
   off-diagonal mass at most the `ℓ¹` distance of the cell masses
   (`exists_couplingMatrix_offDiag_le`), and `‖x − y‖² ≤ 3‖x − Tx‖² + 3‖Tx − Ty‖² + 3‖Ty − y‖²`.
2. **Approximation.** The simple functions `T_m = approxOn id` (Mathlib's nearest-point
   approximation on a countable dense set, base point `o`) satisfy `‖x − T_m x‖ ≤ d(x, o)` and
   `T_m x → x`, so `∫ ‖x − T_m x‖² dP → 0` by dominated convergence.
3. **Strong law.** For each `m`, the strong law of large numbers for pairwise independent
   identically distributed real variables (Etemadi's form, Mathlib's `strong_law_ae_real`)
   gives almost surely `∫ ‖x − T_m x‖² dPₙ → ∫ ‖x − T_m x‖² dP` and `Pₙ(T_m = z) → P(T_m = z)`
   for the finitely many values `z`. On the intersection of these countably many events,
   `limsup W₂²(Pₙ, P) ≤ 6 ∫ ‖x − T_m x‖² dP` for every `m`, hence `W₂²(Pₙ, P) → 0`.

## Deviations and what is not formalized

* The strong law is proved for separable normed additive groups (no inner product and no finite
  dimension) and for pairwise independent sequences; `EmpiricalQuadStrongLaw` is the special
  case of an i.i.d. sequence in a finite-dimensional inner product space.
* The theorems restated here keep the population Brenier hypotheses of
  `EmpiricalProcess.Literature.DelBarrioLoubesUnboundedStability` (a convex potential `φ₀` whose
  gradient plan is the unique optimal plan, measurability of `φ₀`, `E|a₀(X₀)|^p < ∞`). The moment
  bound for `a₀` is proved, and the theorems restated without it, in
  `EmpiricalProcess.Literature.DelBarrioLoubesPotentialMoment`; Brenier's theorem under (3) is
  proved in `EmpiricalProcess.Literature.DelBarrioLoubesBrenier`, and the theorems are restated with
  the potential constructed in `EmpiricalProcess.Literature.DelBarrioLoubesBrenierCLT`.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

section Deterministic

/-- A coupling matrix of two nonnegative vectors with equal sums whose off-diagonal mass is at
most the `ℓ¹` distance of the vectors: the diagonal `min(aᵢ, bᵢ)` plus the normalized product
of the residuals. -/
private theorem exists_couplingMatrix_offDiag_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∑ i ∈ s, a i = ∑ i ∈ s, b i) {d : ι → ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd0 : ∀ i, d i i = 0) (hdM : ∀ i ∈ s, ∀ j ∈ s, d i j ≤ M) :
    ∃ w : ι → ι → ℝ, (∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j) ∧ (∀ i ∈ s, ∑ j ∈ s, w i j = a i) ∧
      (∀ j ∈ s, ∑ i ∈ s, w i j = b j) ∧
      ∑ i ∈ s, ∑ j ∈ s, w i j * d i j ≤ M * ∑ i ∈ s, |a i - b i| := by
  set c : ι → ℝ := fun i => min (a i) (b i) with hc
  set r : ι → ℝ := fun i => a i - c i with hr
  set r' : ι → ℝ := fun i => b i - c i with hr'
  set m : ℝ := ∑ i ∈ s, r i with hm
  have hr0 : ∀ i, 0 ≤ r i := fun i => by simp only [hr, hc]; linarith [min_le_left (a i) (b i)]
  have hr'0 : ∀ i, 0 ≤ r' i := fun i => by
    simp only [hr', hc]; linarith [min_le_right (a i) (b i)]
  have hc0 : ∀ i ∈ s, 0 ≤ c i := fun i hi => le_min (ha i hi) (hb i hi)
  have hm0 : 0 ≤ m := sum_nonneg fun i _ => hr0 i
  have hm' : ∑ i ∈ s, r' i = m := by
    simp only [hm, hr, hr', sum_sub_distrib, hab]
  have hzero : m = 0 → (∀ i ∈ s, r i = 0) ∧ ∀ i ∈ s, r' i = 0 := fun h0 =>
    ⟨(sum_eq_zero_iff_of_nonneg fun i _ => hr0 i).1 h0,
      (sum_eq_zero_iff_of_nonneg fun i _ => hr'0 i).1 (hm'.trans h0)⟩
  refine ⟨fun i j => (if i = j then c i else 0) + r i * (r' j / m), ?_, ?_, ?_, ?_⟩
  · intro i hi j _
    have : 0 ≤ r i * (r' j / m) := mul_nonneg (hr0 i) (div_nonneg (hr'0 j) hm0)
    dsimp only
    split_ifs
    · linarith [hc0 i hi]
    · linarith
  · intro i hi
    rw [sum_add_distrib, ← mul_sum, ← sum_div, hm']
    simp only [sum_ite_eq, hi, ↓reduceIte]
    rcases eq_or_ne m 0 with h0 | h0
    · have h := (hzero h0).1 i hi
      rw [h, zero_mul, add_zero]; simp only [hr] at h; linarith
    · rw [div_self h0, mul_one]; simp [hr]
  · intro j hj
    rw [sum_add_distrib, ← sum_mul, ← hm]
    simp only [sum_ite_eq', hj, ↓reduceIte]
    rcases eq_or_ne m 0 with h0 | h0
    · have h := (hzero h0).2 j hj
      rw [h, zero_div, mul_zero, add_zero]; simp only [hr'] at h; linarith
    · rw [mul_div_cancel₀ _ h0]; simp [hr']
  · have hpt : ∀ i ∈ s, ∀ j ∈ s,
        ((if i = j then c i else 0) + r i * (r' j / m)) * d i j ≤ r i * (r' j / m) * M := by
      intro i hi j hj
      rw [add_mul]
      have h1 : (if i = j then c i else 0) * d i j = 0 := by
        split_ifs with h
        · rw [h, hd0, mul_zero]
        · rw [zero_mul]
      rw [h1, zero_add]
      exact mul_le_mul_of_nonneg_left (hdM i hi j hj)
        (mul_nonneg (hr0 i) (div_nonneg (hr'0 j) hm0))
    refine (sum_le_sum fun i hi => sum_le_sum fun j hj => hpt i hi j hj).trans ?_
    have e : ∀ i, ∑ j ∈ s, r i * (r' j / m) * M = r i * (M / m) * ∑ j ∈ s, r' j := fun i => by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun i _ => e i, ← sum_mul, ← sum_mul, hm', ← hm]
    have hmle : m ≤ ∑ i ∈ s, |a i - b i| := sum_le_sum fun i _ => by
      simp only [hr, hc]
      rcases le_total (a i) (b i) with h | h
      · rw [min_eq_left h, sub_self]; exact abs_nonneg _
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
      exact mul_nonneg hM (sum_nonneg fun i _ => abs_nonneg _)
    · rw [show m * (M / m) * m = M * m by field_simp]
      exact mul_le_mul_of_nonneg_left hmle hM

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The three-term bound `‖x − y‖² ≤ 3‖x − Tx‖² + 3‖Tx − Ty‖² + 3‖y − Ty‖²`. -/
private theorem enorm_sub_sq_le_three (T : E → E) (x y : E) :
    ‖x - y‖ₑ ^ 2 ≤ 3 * ‖x - T x‖ₑ ^ 2 + 3 * ‖T x - T y‖ₑ ^ 2 + 3 * ‖y - T y‖ₑ ^ 2 := by
  have h1 : ‖x - y‖ ≤ ‖x - T x‖ + ‖T x - T y‖ + ‖y - T y‖ := by
    calc ‖x - y‖ = ‖(x - T x) + (T x - T y) - (y - T y)‖ := by congr 1; abel
      _ ≤ ‖(x - T x) + (T x - T y)‖ + ‖y - T y‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have h2 : ‖x - y‖ ^ 2 ≤ 3 * ‖x - T x‖ ^ 2 + 3 * ‖T x - T y‖ ^ 2 + 3 * ‖y - T y‖ ^ 2 := by
    have h0 := norm_nonneg (x - y)
    nlinarith [sq_nonneg (‖x - T x‖ - ‖T x - T y‖), sq_nonneg (‖x - T x‖ - ‖y - T y‖),
      sq_nonneg (‖T x - T y‖ - ‖y - T y‖), norm_nonneg (x - T x), norm_nonneg (T x - T y),
      norm_nonneg (y - T y)]
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h2

/-- **A quantization bound for the quadratic transport cost.** Let `E` be a separable normed
additive group with its Borel σ-algebra, `μ`, `ν` probability measures on `E`, and `T : E → E` a
simple function (finitely many values `z`, measurable cells `{T = z}`). Then
`W₂²(μ, ν) ≤ 3 ∫ ‖x − Tx‖² dμ + 3 ∫ ‖y − Ty‖² dν + 3 K_T ∑_z |μ(T = z) − ν(T = z)|`, where
`W₂²(μ, ν)` is `quadTransportCost μ ν` (the infimum of `∫ ‖x − y‖² dπ` over couplings `π` of
`μ` and `ν`), `K_T = ∑_{z, z'} ‖z − z'‖²`, and the sums run over the values of `T`. The
coupling is `∑_{z, z'} w_{z z'} μ(· | T = z) ⊗ ν(· | T = z')` for a coupling matrix `w` of the
cell masses with diagonal `min(μ(T = z), ν(T = z))` and off-diagonal mass at most
`∑_z |μ(T = z) − ν(T = z)|`; the bound follows from
`‖x − y‖² ≤ 3‖x − Tx‖² + 3‖Tx − Ty‖² + 3‖Ty − y‖²`. -/
theorem quadTransportCost_le_of_simpleFunc (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (T : MeasureTheory.SimpleFunc E E) :
    quadTransportCost μ ν ≤ 3 * ∫⁻ x, ‖x - T x‖ₑ ^ 2 ∂μ + 3 * ∫⁻ y, ‖y - T y‖ₑ ^ 2 ∂ν +
      3 * ENNReal.ofReal ((∑ z ∈ T.range, ∑ z' ∈ T.range, ‖z - z'‖ ^ 2) *
        ∑ z ∈ T.range, |μ.real (T ⁻¹' {z}) - ν.real (T ⁻¹' {z})|) := by
  classical
  set s := T.range with hs
  set A : E → Set E := fun z => T ⁻¹' {z} with hAdef
  have hA : ∀ z, MeasurableSet (A z) := fun z => T.measurableSet_fiber z
  have hsum : ∀ ρ : Measure E, ∑ z ∈ s, ρ (A z) = ρ Set.univ := fun ρ => by
    rw [hAdef, T.sum_measure_preimage_singleton, hs, MeasureTheory.SimpleFunc.coe_range,
      Set.preimage_range]
  have hsum1 : ∀ ρ : Measure E, IsProbabilityMeasure ρ → ∑ z ∈ s, ρ.real (A z) = 1 :=
    fun ρ _ => by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum fun z _ => measure_ne_top ρ _, hsum, measure_univ,
        ENNReal.toReal_one]
  set K : ℝ := ∑ z ∈ s, ∑ z' ∈ s, ‖z - z'‖ ^ 2 with hK
  obtain ⟨w, hw0, hrow, hcol, hwd⟩ := exists_couplingMatrix_offDiag_le s
    (a := fun z => μ.real (A z)) (b := fun z => ν.real (A z)) (fun _ _ => measureReal_nonneg)
    (fun _ _ => measureReal_nonneg) ((hsum1 μ inferInstance).trans (hsum1 ν inferInstance).symm)
    (d := fun z z' => ‖z - z'‖ ^ 2) (M := K) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sq_nonneg _) (fun z => by simp)
    (fun z hz z' hz' => by
      rw [hK]
      exact (single_le_sum (f := fun z' => ‖z - z'‖ ^ 2) (fun _ _ => sq_nonneg _) hz').trans
        (single_le_sum (f := fun z => ∑ z' ∈ s, ‖z - z'‖ ^ 2)
          (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hz))
  -- cancellations for null cells
  have hcr : ∀ z ∈ s, ∀ z' ∈ s,
      ENNReal.ofReal (w z z') * ((ν (A z'))⁻¹ * ν (A z')) = ENNReal.ofReal (w z z') := by
    intro z hz z' hz'
    by_cases h : ν (A z') = 0
    · have hb : ν.real (A z') = 0 := by rw [measureReal_def, h, ENNReal.toReal_zero]
      have hle : w z z' ≤ ∑ i ∈ s, w i z' :=
        single_le_sum (f := fun i => w i z') (fun i hi => hw0 i hi z' hz') hz
      rw [hcol z' hz', hb] at hle
      rw [le_antisymm hle (hw0 z hz z' hz'), ENNReal.ofReal_zero, zero_mul]
    · rw [ENNReal.inv_mul_cancel h (measure_ne_top ν _), mul_one]
  have hcl : ∀ z ∈ s, ∀ z' ∈ s,
      ENNReal.ofReal (w z z') * ((μ (A z))⁻¹ * μ (A z)) = ENNReal.ofReal (w z z') := by
    intro z hz z' hz'
    by_cases h : μ (A z) = 0
    · have ha : μ.real (A z) = 0 := by rw [measureReal_def, h, ENNReal.toReal_zero]
      have hle : w z z' ≤ ∑ j ∈ s, w z j :=
        single_le_sum (f := fun j => w z j) (fun j hj => hw0 z hz j hj) hz'
      rw [hrow z hz, ha] at hle
      rw [le_antisymm hle (hw0 z hz z' hz'), ENNReal.ofReal_zero, zero_mul]
    · rw [ENNReal.inv_mul_cancel h (measure_ne_top μ _), mul_one]
  have hrowE : ∀ z ∈ s, ∑ z' ∈ s, ENNReal.ofReal (w z z') = μ (A z) := fun z hz => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z' hz' => hw0 z hz z' hz', hrow z hz,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hcolE : ∀ z' ∈ s, ∑ z ∈ s, ENNReal.ofReal (w z z') = ν (A z') := fun z' hz' => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z hz => hw0 z hz z' hz', hcol z' hz',
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hrestr : ∀ (ρ : Measure E) [IsFiniteMeasure ρ] (t : Set E), MeasurableSet t →
      ∑ z ∈ s, ρ (A z) * ((ρ (A z))⁻¹ * ρ (t ∩ A z)) = ρ t := by
    intro ρ _ t ht
    have e : ∀ z, ρ (A z) * ((ρ (A z))⁻¹ * ρ (t ∩ A z)) = ρ (A z ∩ t) := fun z => by
      rw [Set.inter_comm]
      by_cases h : ρ (A z) = 0
      · rw [h, zero_mul, measure_mono_null Set.inter_subset_left h]
      · rw [← mul_assoc, ENNReal.mul_inv_cancel h (measure_ne_top ρ _), one_mul]
    simp_rw [e]
    have := hsum (ρ.restrict t)
    simp only [Measure.restrict_apply (hA _), Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at this
    exact this
  -- the coupling
  set π : Measure (E × E) := ∑ z ∈ s, ∑ z' ∈ s,
    (ENNReal.ofReal (w z z') * (μ (A z))⁻¹ * (ν (A z'))⁻¹) •
      (μ.restrict (A z)).prod (ν.restrict (A z')) with hπ
  have hfst : π.map Prod.fst = μ := by
    ext t ht
    rw [Measure.map_apply measurable_fst ht, ← Set.prod_univ, hπ]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.prod_prod, Measure.restrict_apply ht, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
    rw [← hrestr μ t ht]
    refine sum_congr rfl fun z hz => ?_
    refine (sum_congr rfl fun z' _ => ?_ : _ = ∑ z' ∈ s, ENNReal.ofReal (w z z') *
      ((ν (A z'))⁻¹ * ν (A z')) * ((μ (A z))⁻¹ * μ (t ∩ A z))).trans ?_
    · ring
    rw [← sum_mul, sum_congr rfl fun z' hz' => hcr z hz z' hz', hrowE z hz]
  have hsnd : π.map Prod.snd = ν := by
    ext t ht
    rw [Measure.map_apply measurable_snd ht, ← Set.univ_prod, hπ]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.prod_prod, Measure.restrict_apply ht, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
    rw [← hrestr ν t ht, sum_comm]
    refine sum_congr rfl fun z' hz' => ?_
    refine (sum_congr rfl fun z _ => ?_ : _ = ∑ z ∈ s, ENNReal.ofReal (w z z') *
      ((μ (A z))⁻¹ * μ (A z)) * ((ν (A z'))⁻¹ * ν (t ∩ A z'))).trans ?_
    · ring
    rw [← sum_mul, sum_congr rfl fun z hz => hcl z hz z' hz', hcolE z' hz']
  -- the cost
  have hTm : Measurable T := T.measurable
  have hm1 : Measurable fun x : E => ‖x - T x‖ₑ ^ 2 := by fun_prop
  have hm2 : Measurable fun p : E × E => ‖T p.1 - T p.2‖ₑ ^ 2 := by fun_prop
  have hm3 : Measurable fun p : E × E => ‖p.2 - T p.2‖ₑ ^ 2 := by fun_prop
  have e1 : ∫⁻ p, ‖p.1 - T p.1‖ₑ ^ 2 ∂π = ∫⁻ x, ‖x - T x‖ₑ ^ 2 ∂μ := by
    conv_rhs => rw [← hfst]
    rw [lintegral_map hm1 measurable_fst]
  have e3 : ∫⁻ p, ‖p.2 - T p.2‖ₑ ^ 2 ∂π = ∫⁻ y, ‖y - T y‖ₑ ^ 2 ∂ν := by
    conv_rhs => rw [← hsnd]
    rw [lintegral_map hm1 measurable_snd]
  have hcell : ∀ z z', ∫⁻ p, ‖T p.1 - T p.2‖ₑ ^ 2 ∂((μ.restrict (A z)).prod (ν.restrict (A z')))
      = ‖z - z'‖ₑ ^ 2 * (μ (A z) * ν (A z')) := by
    intro z z'
    rw [Measure.prod_restrict, setLIntegral_congr_fun ((hA z).prod (hA z'))
      (g := fun _ => ‖z - z'‖ₑ ^ 2) ?_, setLIntegral_const, Measure.prod_prod]
    rintro p ⟨hp1, hp2⟩
    simp only [hAdef, Set.mem_preimage, Set.mem_singleton_iff] at hp1 hp2
    simp only [hp1, hp2]
  have e2 : ∫⁻ p, ‖T p.1 - T p.2‖ₑ ^ 2 ∂π ≤ ENNReal.ofReal (K *
      ∑ z ∈ s, |μ.real (A z) - ν.real (A z)|) := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hwd)
    rw [hπ, lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg fun z hz =>
      sum_nonneg fun z' hz' => mul_nonneg (hw0 z hz z' hz') (sq_nonneg _)]
    refine sum_congr rfl fun z hz => ?_
    rw [lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg fun z' hz' =>
      mul_nonneg (hw0 z hz z' hz') (sq_nonneg _)]
    refine sum_congr rfl fun z' hz' => ?_
    rw [lintegral_smul_measure, hcell, smul_eq_mul,
      show ENNReal.ofReal (w z z') * (μ (A z))⁻¹ * (ν (A z'))⁻¹ * (‖z - z'‖ₑ ^ 2 *
        (μ (A z) * ν (A z'))) = ENNReal.ofReal (w z z') * ((μ (A z))⁻¹ * μ (A z)) *
          ((ν (A z'))⁻¹ * ν (A z')) * ‖z - z'‖ₑ ^ 2 by ring,
      hcl z hz z' hz', hcr z hz z' hz', ENNReal.ofReal_mul (hw0 z hz z' hz'),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcost : quadPlanCost π ≤ 3 * ∫⁻ p, ‖p.1 - T p.1‖ₑ ^ 2 ∂π +
      3 * ∫⁻ p, ‖T p.1 - T p.2‖ₑ ^ 2 ∂π + 3 * ∫⁻ p, ‖p.2 - T p.2‖ₑ ^ 2 ∂π := by
    calc quadPlanCost π ≤ ∫⁻ p, (3 * ‖p.1 - T p.1‖ₑ ^ 2 + 3 * ‖T p.1 - T p.2‖ₑ ^ 2 +
          3 * ‖p.2 - T p.2‖ₑ ^ 2) ∂π :=
          lintegral_mono fun p => enorm_sub_sq_le_three T p.1 p.2
      _ = _ := by
          rw [lintegral_add_right _ (hm3.const_mul 3), lintegral_add_right _ (hm2.const_mul 3),
            lintegral_const_mul' _ _ (by norm_num : (3 : ℝ≥0∞) ≠ ∞),
            lintegral_const_mul' _ _ (by norm_num : (3 : ℝ≥0∞) ≠ ∞),
            lintegral_const_mul' _ _ (by norm_num : (3 : ℝ≥0∞) ≠ ∞)]
  have hle : quadTransportCost μ ν ≤ quadPlanCost π := by
    unfold quadTransportCost
    exact iInf₂_le (f := fun π (_ : IsCoupling π μ ν) => quadPlanCost π) π ⟨hfst, hsnd⟩
  refine hle.trans (hcost.trans ?_)
  rw [e1, e3, add_right_comm]
  gcongr

end Deterministic

section StrongLaw

variable {E : Type*} [MeasurableSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → E}

/-- The strong law of large numbers in empirical-measure form: `∫ g dPₙ → ∫ g dP` almost
surely for pairwise independent identically distributed observations and `g(X₀)` integrable. -/
private theorem ae_tendsto_integral_empiricalMeasure (hXm : ∀ i, Measurable (X i))
    (hX : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {g : E → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (X 0 ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∫ x, g x ∂(empiricalMeasure fun j : Fin n => X j ω))
      atTop (𝓝 (∫ x, g x ∂(μ.map (X 0)))) := by
  have h := strong_law_ae_real (fun i ω => g (X i ω)) hgi (fun i j hij => (hX hij).comp hg hg)
    (fun i => (hident i).comp hg)
  filter_upwards [h] with ω hω
  rw [integral_map (hXm 0).aemeasurable hg.aestronglyMeasurable]
  refine hω.congr fun n => ?_
  rw [integral_empiricalMeasure _ hg, Fin.sum_univ_eq_sum_range (fun j => g (X j ω)) n,
    div_eq_inv_mul]

variable [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E]

/-- The `m`-th simple-function approximation of the identity used below (values in a countable
dense set, `approxOn` with base point `o`). -/
private noncomputable abbrev idApprox (o : E) (m : ℕ) : MeasureTheory.SimpleFunc E E :=
  MeasureTheory.SimpleFunc.approxOn id measurable_id Set.univ o (Set.mem_univ o) m

private theorem dist_idApprox_le (o x : E) (m : ℕ) : ‖x - idApprox o m x‖ ≤ dist x o := by
  have h := MeasureTheory.SimpleFunc.edist_approxOn_le measurable_id (Set.mem_univ o) x m
  rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h
  rw [← dist_eq_norm, dist_comm, dist_comm x o]
  exact h

/-- **The strong law of large numbers for empirical measures in `W₂`** on a separable normed
group: for pairwise independent identically distributed `X₀, X₁, …` with
`E d(X₀, o)² < ∞`, almost surely `W₂²(Pₙ, P) → 0`, `Pₙ` the empirical measure of
`X₀, …, X_{n−1}` and `P` the law of `X₀`. -/
theorem ae_tendsto_quadTransportCost_empiricalMeasure [IsProbabilityMeasure μ]
    (hXm : ∀ i, Measurable (X i))
    (hX : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {o : E}
    (h2 : Integrable (fun ω => dist (X 0 ω) o ^ 2) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => quadTransportCost
      (empiricalMeasure (fun j : Fin n => X j ω)) (μ.map (X 0))) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  set T : ℕ → MeasureTheory.SimpleFunc E E := idApprox o with hT
  have hTm : ∀ m, Measurable (T m) := fun m => (T m).measurable
  have hgm : ∀ m, Measurable fun x : E => ‖x - T m x‖ ^ 2 := fun m => by
    have := hTm m; fun_prop
  have hP2 : Integrable (fun x => dist x o ^ 2) P := by
    rw [hP, integrable_map_measure (by fun_prop) (hXm 0).aemeasurable]
    exact h2
  have hgP : ∀ m, Integrable (fun x : E => ‖x - T m x‖ ^ 2) P := fun m =>
    hP2.mono' (hgm m).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (dist_idApprox_le o x m) 2)
  have hgX : ∀ m, Integrable (fun ω => ‖X 0 ω - T m (X 0 ω)‖ ^ 2) μ := fun m => by
    have := hgP m
    rw [hP, integrable_map_measure (hgm m).aestronglyMeasurable (hXm 0).aemeasurable] at this
    exact this
  have henorm : ∀ (ρ : Measure E) m, Integrable (fun x : E => ‖x - T m x‖ ^ 2) ρ →
      ∫⁻ x, ‖x - T m x‖ₑ ^ 2 ∂ρ = ENNReal.ofReal (∫ x, ‖x - T m x‖ ^ 2 ∂ρ) := by
    intro ρ m hρ
    rw [ofReal_integral_eq_lintegral_ofReal hρ (Eventually.of_forall fun x => sq_nonneg _)]
    congr 1
    funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  -- the approximation error tends to zero
  set e : ℕ → ℝ≥0∞ := fun m => ∫⁻ x, ‖x - T m x‖ₑ ^ 2 ∂P with he_def
  have he : Tendsto e atTop (𝓝 0) := by
    have hfin : ∫⁻ x, ‖x - o‖ₑ ^ 2 ∂P ≠ ∞ := by
      have := hP2.lintegral_lt_top
      refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) this)
      congr 1
      funext x
      rw [dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have h := tendsto_lintegral_of_dominated_convergence (fun x => ‖x - o‖ₑ ^ 2)
      (F := fun m x => ‖x - T m x‖ₑ ^ 2) (f := fun _ => 0)
      (fun m => by have := hTm m; fun_prop)
      (fun m => Eventually.of_forall fun x => by
        have h := dist_idApprox_le o x m
        rw [dist_eq_norm] at h
        simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h 2))
      hfin (Eventually.of_forall fun x => by
        have h1 : Tendsto (fun m => T m x) atTop (𝓝 x) :=
          MeasureTheory.SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ o)
            (by simp)
        have h2 : Tendsto (fun m => x - T m x) atTop (𝓝 (x - x)) := tendsto_const_nhds.sub h1
        rw [sub_self] at h2
        have h3 := (continuous_eNorm.tendsto (0 : E)).comp h2
        rw [enorm_zero] at h3
        simpa using ENNReal.Tendsto.pow (n := 2) h3)
    simpa using h
  -- the almost sure events
  have hA : ∀ m, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      ∫ x, ‖x - T m x‖ ^ 2 ∂(empiricalMeasure fun j : Fin n => X j ω)) atTop
      (𝓝 (∫ x, ‖x - T m x‖ ^ 2 ∂P)) := fun m =>
    ae_tendsto_integral_empiricalMeasure hXm hX hident (hgm m) (hgX m)
  have hB : ∀ m, ∀ᵐ ω ∂μ, ∀ z ∈ (T m).range, Tendsto (fun n : ℕ =>
      (empiricalMeasure fun j : Fin n => X j ω).real (T m ⁻¹' {z})) atTop
      (𝓝 (P.real (T m ⁻¹' {z}))) := fun m => by
    rw [eventually_all_finset]
    intro z _
    have hs : MeasurableSet (T m ⁻¹' {z}) := (T m).measurableSet_fiber z
    have hind : Measurable ((T m ⁻¹' {z}).indicator (1 : E → ℝ)) :=
      measurable_const.indicator hs
    have h := ae_tendsto_integral_empiricalMeasure hXm hX hident hind
      (Integrable.of_bound (hind.comp (hXm 0)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by
          simp only [Set.indicator, Pi.one_apply]
          split_ifs <;> simp))
    filter_upwards [h] with ω hω
    simpa only [integral_indicator_one hs] using hω
  filter_upwards [ae_all_iff.2 hA, ae_all_iff.2 hB] with ω hωA hωB
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h6 : Tendsto (fun m => 6 * e m) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul he (Or.inr (by norm_num : (6 : ℝ≥0∞) ≠ ∞))
  obtain ⟨m, hm⟩ := (h6.eventually (gt_mem_nhds hε)).exists
  set K : ℝ := ∑ z ∈ (T m).range, ∑ z' ∈ (T m).range, ‖z - z'‖ ^ 2
  set Pn : ℕ → Measure E := fun n => empiricalMeasure fun j : Fin n => X j ω with hPn
  have hR : Tendsto (fun n => 3 * ∫⁻ x, ‖x - T m x‖ₑ ^ 2 ∂(Pn n) + 3 * e m +
      3 * ENNReal.ofReal (K * ∑ z ∈ (T m).range,
        |(Pn n).real (T m ⁻¹' {z}) - P.real (T m ⁻¹' {z})|)) atTop (𝓝 (6 * e m)) := by
    have h1 : Tendsto (fun n => ∫⁻ x, ‖x - T m x‖ₑ ^ 2 ∂(Pn n)) atTop (𝓝 (e m)) := by
      have : (fun n => ∫⁻ x, ‖x - T m x‖ₑ ^ 2 ∂(Pn n)) =
          fun n => ENNReal.ofReal (∫ x, ‖x - T m x‖ ^ 2 ∂(Pn n)) := by
        funext n
        exact henorm _ m (integrable_empiricalMeasure _ (hgm m))
      rw [this, he_def]
      simp only
      rw [henorm P m (hgP m)]
      exact (ENNReal.continuous_ofReal.tendsto _).comp (hωA m)
    have h2 : Tendsto (fun n => ENNReal.ofReal (K * ∑ z ∈ (T m).range,
        |(Pn n).real (T m ⁻¹' {z}) - P.real (T m ⁻¹' {z})|)) atTop (𝓝 0) := by
      have : Tendsto (fun n => K * ∑ z ∈ (T m).range,
          |(Pn n).real (T m ⁻¹' {z}) - P.real (T m ⁻¹' {z})|) atTop (𝓝 (K * 0)) := by
        refine tendsto_const_nhds.mul ?_
        rw [show (0 : ℝ) = ∑ z ∈ (T m).range, |P.real (T m ⁻¹' {z}) - P.real (T m ⁻¹' {z})| by
          simp]
        exact tendsto_finsetSum _ fun z hz => ((hωB m z hz).sub tendsto_const_nhds).abs
      rw [mul_zero] at this
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto _).comp this
    have h3 := ((ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num : (3 : ℝ≥0∞) ≠ ∞))).add
      (tendsto_const_nhds (x := 3 * e m))).add
        (ENNReal.Tendsto.const_mul h2 (Or.inr (by norm_num : (3 : ℝ≥0∞) ≠ ∞)))
    convert h3 using 2
    rw [mul_zero, add_zero, ← add_mul]
    norm_num
  filter_upwards [hR.eventually (gt_mem_nhds hm), eventually_ge_atTop 1] with n hn hn1
  have : IsProbabilityMeasure (Pn n) := isProbabilityMeasure_empiricalMeasure _ hn1
  exact ((quadTransportCost_le_of_simpleFunc (Pn n) P (T m)).trans hn.le).trans le_rfl

end StrongLaw

/-! ### The strong law hypothesis discharged -/

section Brenier

universe u v

/-- **`EmpiricalQuadStrongLaw` holds**: for a finite-dimensional real inner product space with
its Borel σ-algebra, every i.i.d. sequence with a finite second moment satisfies
`W₂²(Pₙ, P) → 0` almost surely (`ae_tendsto_quadTransportCost_empiricalMeasure`). -/
theorem empiricalQuadStrongLaw (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    EmpiricalQuadStrongLaw.{u, v} E := by
  intro Ω _ μ _ X hXm hX hident ⟨o, h2⟩
  exact ae_tendsto_quadTransportCost_empiricalMeasure hXm (fun i j hij => hX.indepFun hij)
    hident h2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → E}

/-- **Theorem 3.2** (p. 940) **for `W₂²(Pₙ, Q)` with unbounded supports**, with no stability
hypothesis and with the strong law discharged: for i.i.d. `X₀, X₁, …` in a finite-dimensional
real inner product space, `Q` with a set `S` carrying it, moments of order `2p > 4` of `P` (the
law of `X₀`) and `Q`, `P` satisfying (3) relative to a convex `S_P` (`PosDensityOnConvex`), and a
Brenier potential `φ₀` (convex on the interior of `S_P`, with `π = (Id, ∇φ₀)_# P` the unique
optimal plan from `P` to `Q`), with `a₀ = ‖·‖² − 2φ₀` measurable and `E|a₀(X₀)|^p < ∞`,
`n Var (W₂²(Pₙ, Q) − n⁻¹ ∑ a₀(Xⱼ)) → 0`. -/
theorem tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier'
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hφ₀m : Measurable φ₀)
    (ha₀p : Integrable (fun ω => |‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω)| ^ p) μ)
    {π : ProbabilityMeasure (E × E)} (hπ : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder (empiricalTransportCost Q)
      (fun y => ‖y‖ ^ 2 - 2 * φ₀ y) n (fun j => X j ω) - ∫ ω', remainder
        (empiricalTransportCost Q) (fun y => ‖y‖ ^ 2 - 2 * φ₀ y) n (fun j => X j ω') ∂μ) ^ 2
          ∂μ) atTop (𝓝 0) :=
  tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier hXm hX hident hp hQq hPq hS
    μH hP hφ₀ hφ₀m ha₀p hπ huniq hgrad (empiricalQuadStrongLaw E)

/-- **Theorem 4.1** (p. 944), **variance limit, for `W₂²(Pₙ, Q)` with unbounded supports**, with
no stability hypothesis and with the strong law discharged: under the hypotheses of
`tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier'`,
`n Var W₂²(Pₙ, Q) → Var(‖X₀‖² − 2φ₀(X₀)) = σ²(P, Q)`. -/
theorem tendsto_mul_variance_empiricalTransportCost_of_brenier'
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hφ₀m : Measurable φ₀)
    (ha₀p : Integrable (fun ω => |‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω)| ^ p) μ)
    {π : ProbabilityMeasure (E × E)} (hπ : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      Var[fun ω => empiricalTransportCost Q n (fun j => X j ω); μ]) atTop
      (𝓝 (Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ])) :=
  tendsto_mul_variance_empiricalTransportCost_of_brenier hXm hX hident hp hQq hPq hS μH hP hφ₀
    hφ₀m ha₀p hπ huniq hgrad (empiricalQuadStrongLaw E)

/-- **Theorem 4.1** (p. 944), **CLT, for `W₂²(Pₙ, Q)` with unbounded supports**, with no
stability hypothesis and with the strong law discharged: under the hypotheses of
`tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier'`,
`√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, σ²(P, Q))`, `σ²(P, Q) = Var(‖X₀‖² − 2φ₀(X₀))`. -/
theorem tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier'
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hφ₀m : Measurable φ₀)
    (ha₀p : Integrable (fun ω => |‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω)| ^ p) μ)
    {π : ProbabilityMeasure (E × E)} (hπ : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      (Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (empiricalTransportCost Q n (fun j => X j ω) -
        ∫ ω', empiricalTransportCost Q n (fun j => X j ω') ∂μ)) atTop Y (fun _ => μ) P' :=
  tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier hXm hX hident hp hQq hPq
    hS μH hP hφ₀ hφ₀m ha₀p hπ huniq hgrad (empiricalQuadStrongLaw E) hY

end Brenier

/-! ### Non-vacuity with the strong law discharged -/

section GaussianExamples

/-- **Non-vacuity with a nonzero remainder, unconditionally**: for i.i.d. `N(1, 1)`
observations and `Q = P = N(1, 1)`, `n Var W₂²(Pₙ, P) → 0`
(`tendsto_mul_variance_empiricalTransportCost_self_gaussian` with the strong law discharged).
Here `a₀ = 0`, so the remainder is the nonlinear statistic `W₂²(Pₙ, P)` itself. -/
theorem tendsto_mul_variance_empiricalTransportCost_self_gaussian' :
    Tendsto (fun n : ℕ => (n : ℝ) *
      Var[fun ω : ℕ → ℝ => empiricalTransportCost (gaussianReal 1 1) n (fun j => ω j);
        iidGaussianLaw]) atTop (𝓝 0) :=
  tendsto_mul_variance_empiricalTransportCost_self_gaussian (empiricalQuadStrongLaw ℝ)

/-- **Non-vacuity with a nondegenerate limit for `v ≠ 0`, unconditionally**: for i.i.d.
`N(1, 1)` observations and the target `Q = N(1, 1)` translated by `v`,
`√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, 4v²)`
(`tendstoInDistribution_empiricalTransportCost_shift_gaussian` with the strong law
discharged). The statistic `W₂²(Pₙ, Q)` is not linear in the sample. -/
theorem tendstoInDistribution_empiricalTransportCost_shift_gaussian' (v : ℝ) {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (4 * v ^ 2).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) => Real.sqrt n *
      (empiricalTransportCost ((gaussianReal 1 1).map fun x => x + v) n (fun j => ω j) -
        ∫ ω', empiricalTransportCost ((gaussianReal 1 1).map fun x => x + v) n
          (fun j => ω' j) ∂iidGaussianLaw)) atTop Y (fun _ => iidGaussianLaw) P' :=
  tendstoInDistribution_empiricalTransportCost_shift_gaussian (empiricalQuadStrongLaw ℝ) v hY

end GaussianExamples

end EmpiricalProcess.DelBarrioLoubes
