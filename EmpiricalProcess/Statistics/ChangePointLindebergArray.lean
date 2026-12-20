/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ChangePointLindeberg
import EmpiricalProcess.Statistics.QMDPath
import Mathlib.Data.Rat.Denumerable

/-!
# Problem 3.11.3 (i) under (3.11.14): the Lindeberg condition in expectation can fail

van der Vaart and Wellner (2023), §3.11.2 (pp. 556–557) and Problems and Complements 3
(p. 558). For independent `Xₙ₁, …, Xₙₙ` with laws `Pₙᵢ` and a function `h(x, t)` on
`𝒳 × [0, 1]`, condition (3.11.14) is

  `n⁻¹ ∑ᵢ ∫ [√n (dPₙᵢ^{1/2} − dP^{1/2}) − ½ h(·, i/n) dP^{1/2}]² → 0`

(`ArrayDifferentiableInQuadraticMean`), and (3.11.15) is the `L₂(P × λ)` convergence of the
discretizations `hₙ(x, t) = h(x, ⌈nt⌉/n)` to `h` (`TendstoStepApprox`). Problem 3.11.3 (i)
asserts that `Aₙ(1) = n⁻¹ ∑ᵢ h²(Xₙᵢ, i/n) → A(1) = (P × λ)h²` in probability together with
`hₙ → h` in `P × λ`-measure implies the Lindeberg condition. Here the convergence of `Aₙ(1)` is
taken in `Pⁿ`-probability (under the null hypothesis). The Lindeberg condition of the
proof of Lemma 3.11.16 (p. 556) is the condition in expectation,
`n⁻¹ ∑ᵢ P h²(·, i/n) 𝟙{|h(·, i/n)| > ε√n} → 0` for every `ε > 0`.

## Main results

* `quadTiltArray`, `isProbabilityMeasure_quadTiltArray`,
  `arrayDifferentiableInQuadraticMean_quadTiltArray`: **(3.11.14) restricts `h` only through
  its slices.** If the slices `h(·, t)`, `t ∈ [0, 1]`, are measurable, `P`-centred, with
  `P h²(·, t) ≤ B` and `h ≥ −C`, the array `dPₙᵢ ∝ (1 + h(·, i/n)/(2√n))² dP` consists of
  probability measures and satisfies (3.11.14) with `h`; the average in (3.11.14) is at most
  `B²/(16n)` once `2√n ≥ C`. No regularity of `t ↦ h(·, t)` is involved.
* `exists_counterexample_lindeberg_of_arrayDifferentiableInQuadraticMean` (**Problem 3.11.3 (i)
  is false for the Lindeberg condition in expectation, also under (3.11.14)**): with `P` the
  uniform law on `[0, 1]`, the function `ratSpikeFun` and the array `ratSpikeArray` satisfy
  (3.11.14), `h` is jointly measurable, in `L₂(P × λ)`, with bounded, measurable, centred slices,
  `Aₙ(1) → A(1)` in `Pⁿ`-probability and `hₙ → h` in `P × λ`-measure, but the Lindeberg sums in
  expectation are at least `27/64` along `n = 4^{L+1}` (`lindebergSum_ratSpikeFun_ge`,
  `not_lindeberg_ratSpikeFun`). (3.11.15) fails (`not_tendstoStepApprox_ratSpikeFun`), as it
  must by Problem 3.11.3 (ii).

## Status of Problem 3.11.3 (i)

Problem 3.11.3 (i) holds when "the Lindeberg condition" is read in probability, plausibly the
form of the hint's reference (not checked against the source)
(`tendsto_measure_pi_lindebergSum_of_tendstoInMeasure`, which needs neither
(3.11.14) nor centring), and fails when it is read in expectation, with or without the standing
assumption (3.11.14). Since the problem's hypotheses are statements in probability and in
measure, the in-probability reading is the one under which it is true; this is a reading issue,
not an error in the problem.

## The counterexample

Enumerate the rationals as `τ₀, τ₁, …` (`ratSpikeTime`). At `t = τₖ` let
`h(x, t) = sₖ(x) = 2^{k+1} 𝟙_{[0, 4^{−(k+1)})}(x) − 2^{−(k+1)}` (centred, `P sₖ² = 1 − 4^{−(k+1)}`,
`sₖ ≥ −1/2`), and `h(x, t) = 0` at irrational `t`. The rationals are Lebesgue-null, so `h = 0`
a.e. and `A(1) = 0`. Every grid time `i/n` is rational; distinct grid times have distinct
indices, so at most `K` of them have index below `K` (`card_filter_ratSpikeIndex_lt`). Hence:
`Aₙ(1)` is small unless an observation with index `k ≥ K` falls in its spike set (probability at
most `2^{1−K}`); `|hₙ| ≥ ε` only on the spike sets and on the `K` cells with `2^{−(k+1)} ≥ ε`; and
at `n = 4^{L+1}` all but `L + 1` grid times carry a spike of height above `√n`, each contributing
at least `9/(16n)` to the Lindeberg sum. (3.11.14) holds for the quadratic-tilt array because
the slices are centred, bounded below by `−1` and have `P h²(·, t) ≤ 1`.

## Deviations

* `h` is a function on `ℝ × ℝ` and its values matter at the grid times `i/n`, as in the book's
  discretization `hₙ`; the book's `h ∈ L₂(P × λ)` is read as a jointly measurable function, as
  elsewhere in the library.
* The library's `i ∈ Fin n` is the book's `i + 1`; time points are `(i + 1)/n`.
* Square-root densities in (3.11.14) are taken with respect to `P + Pₙᵢ`, as in
  `ArrayDifferentiableInQuadraticMean`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

section QuadTilt

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- The density `(1 + h(·, i/n)/(2√n))² / (1 + P h²(·, i/n)/(4n))` of the quadratic tilt of `P`
in the direction `h(·, i/n)` (the library's `i ∈ Fin n` is the book's `i + 1`). -/
noncomputable def quadTiltDensity (P : Measure 𝒳) (h : 𝒳 → ℝ → ℝ) (n : ℕ) (i : Fin n)
    (x : 𝒳) : ℝ :=
  (1 + h x ((((i : ℕ) : ℝ) + 1) / n) / (2 * Real.sqrt n)) ^ 2 /
    (1 + (∫ y, h y ((((i : ℕ) : ℝ) + 1) / n) ^ 2 ∂P) / (4 * n))

/-- **The quadratic-tilt array** `dPₙᵢ = (1 + h(·, i/n)/(2√n))² dP / cₙᵢ`,
`cₙᵢ = 1 + P h²(·, i/n)/(4n)`: its square-root density is `(1 + h(·, i/n)/(2√n))/√cₙᵢ` where
`h(·, i/n) ≥ −2√n`. -/
noncomputable def quadTiltArray (P : Measure 𝒳) (h : 𝒳 → ℝ → ℝ) (n : ℕ) (i : Fin n) :
    Measure 𝒳 :=
  P.withDensity fun x => ENNReal.ofReal (quadTiltDensity P h n i x)

omit [IsProbabilityMeasure P] in
private theorem quadTilt_sq_eq {n : ℕ} (hn : 0 < n) (a : ℝ) :
    (1 + a / (2 * Real.sqrt n)) ^ 2 =
      1 + ((Real.sqrt n)⁻¹ * a + (4 * (n : ℝ))⁻¹ * a ^ 2) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [show (4 * (n : ℝ)) = 4 * Real.sqrt n ^ 2 by rw [Real.sq_sqrt (Nat.cast_nonneg n)]]
  field_simp
  ring

private theorem integral_quadTilt_sq {g : 𝒳 → ℝ} (hg2 : MemLp g 2 P) (hg0 : ∫ x, g x ∂P = 0)
    {n : ℕ} (hn : 0 < n) :
    ∫ x, (1 + g x / (2 * Real.sqrt n)) ^ 2 ∂P = 1 + (∫ x, g x ^ 2 ∂P) / (4 * n) := by
  simp_rw [quadTilt_sq_eq hn]
  have hi1 : Integrable g P := hg2.integrable one_le_two
  have hi2 : Integrable (fun x => g x ^ 2) P := hg2.integrable_sq
  rw [integral_add (f := fun _ => (1 : ℝ))
      (g := fun x => (Real.sqrt n)⁻¹ * g x + (4 * (n : ℝ))⁻¹ * g x ^ 2) (integrable_const 1)
      ((hi1.const_mul _).add (hi2.const_mul _)),
    integral_add (f := fun x => (Real.sqrt n)⁻¹ * g x)
      (g := fun x => (4 * (n : ℝ))⁻¹ * g x ^ 2) (hi1.const_mul _) (hi2.const_mul _),
    integral_const_mul, integral_const_mul, hg0, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul, mul_zero, zero_add]
  ring

private theorem memLp_quadTilt {g : 𝒳 → ℝ} (hg2 : MemLp g 2 P) (n : ℕ) :
    MemLp (fun x => 1 + g x / (2 * Real.sqrt n)) 2 P :=
  (memLp_const 1).add ((hg2.const_mul (2 * Real.sqrt n)⁻¹).ae_eq
    (ae_of_all _ fun x => by
      change (2 * Real.sqrt n)⁻¹ * g x = g x / (2 * Real.sqrt n)
      rw [div_eq_inv_mul]))

/-- The quadratic-tilt array consists of probability measures when the slices `h(·, t)`,
`t ∈ [0, 1]`, are square integrable and `P`-centred. -/
theorem isProbabilityMeasure_quadTiltArray {h : 𝒳 → ℝ → ℝ}
    (hslice2 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (fun x => h x t) 2 P)
    (hslice0 : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x, h x t ∂P = 0) (n : ℕ) (i : Fin n) :
    IsProbabilityMeasure (quadTiltArray P h n i) := by
  constructor
  have hn : 0 < n := i.pos
  set t : ℝ := (((i : ℕ) : ℝ) + 1) / n with ht
  have htI : t ∈ Icc (0 : ℝ) 1 := mem_Icc_succ_div i
  have hc : 0 < 1 + (∫ y, h y t ^ 2 ∂P) / (4 * n) := by
    have : 0 ≤ ∫ y, h y t ^ 2 ∂P := integral_nonneg fun y => sq_nonneg _
    positivity
  have hint : Integrable (quadTiltDensity P h n i) P :=
    (memLp_quadTilt (hslice2 t htI) n).integrable_sq.div_const _
  rw [quadTiltArray, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => div_nonneg (sq_nonneg _) hc.le)]
  simp only [quadTiltDensity, ← ht]
  rw [integral_div, integral_quadTilt_sq (hslice2 t htI) (hslice0 t htI) hn, div_self hc.ne',
    ENNReal.ofReal_one]

omit [IsProbabilityMeasure P] in
private theorem quadTilt_dev_eq {s u a : ℝ} (hs : 0 < s) (hu : 0 < u) :
    s * ((1 + a / (2 * s)) / u - 1) - a / 2 = (1 / u - 1) * (s + a / 2) := by
  field_simp
  ring

/-- **Condition (3.11.14) for the quadratic-tilt array.** Let the slices `h(·, t)`,
`t ∈ [0, 1]`, be measurable, square integrable and `P`-centred, with `P h²(·, t) ≤ B` and
`h ≥ −C` on `𝒳 × [0, 1]`. Then the quadratic-tilt array `quadTiltArray P h` satisfies (3.11.14)
(`ArrayDifferentiableInQuadraticMean`): for `2√n ≥ C` the `i`-th integral in (3.11.14) equals
`n(√cₙᵢ − 1)² ≤ (P h²(·, i/n))²/(16n) ≤ B²/(16n)`, so the average is at most `B²/(16n)`. In
particular (3.11.14) imposes no regularity in `t` on `h`. -/
theorem arrayDifferentiableInQuadraticMean_quadTiltArray {h : 𝒳 → ℝ → ℝ}
    (hhm : ∀ t, Measurable fun x => h x t)
    (hslice2 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (fun x => h x t) 2 P)
    (hslice0 : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x, h x t ∂P = 0) {B C : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x, h x t ^ 2 ∂P ≤ B)
    (hC : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, -C ≤ h x t) :
    ArrayDifferentiableInQuadraticMean P (quadTiltArray P h) h := by
  have hprob := isProbabilityMeasure_quadTiltArray hslice2 hslice0
  have hsum : ∀ n : ℕ, 0 < n → C ≤ 2 * Real.sqrt n → ∀ i : Fin n,
      ∫⁻ x, ENNReal.ofReal ((Real.sqrt n *
        (Real.sqrt ((quadTiltArray P h n i).rnDeriv (P + quadTiltArray P h n i) x).toReal -
          Real.sqrt (P.rnDeriv (P + quadTiltArray P h n i) x).toReal) -
        h x ((((i : ℕ) : ℝ) + 1) / n) / 2 *
          Real.sqrt (P.rnDeriv (P + quadTiltArray P h n i) x).toReal) ^ 2)
        ∂(P + quadTiltArray P h n i) ≤ ENNReal.ofReal (B ^ 2 / (16 * n)) := by
    intro n hn hCn i
    have := hprob n i
    have htI : (((i : ℕ) : ℝ) + 1) / n ∈ Icc (0 : ℝ) 1 := mem_Icc_succ_div i
    set t : ℝ := (((i : ℕ) : ℝ) + 1) / n with ht
    set a : ℝ := ∫ y, h y t ^ 2 ∂P with ha
    have ha0 : 0 ≤ a := integral_nonneg fun y => sq_nonneg _
    have haB : a ≤ B := hB t htI
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set c : ℝ := 1 + a / (4 * n) with hc
    have hc1 : 1 ≤ c := by
      have : 0 ≤ a / (4 * n) := by positivity
      linarith
    set s := Real.sqrt n with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hn0
    have hsn : s ^ 2 = n := Real.sq_sqrt hn0.le
    set u := Real.sqrt c with hu
    have hu1 : 1 ≤ u := Real.one_le_sqrt.2 hc1
    have hu0 : 0 < u := by linarith
    have huc : u ^ 2 = c := Real.sq_sqrt (by linarith)
    have hpm : Measurable (quadTiltDensity P h n i) :=
      ((measurable_const.add ((hhm t).div_const _)).pow_const 2).div_const _
    have hp0 : ∀ x, 0 ≤ quadTiltDensity P h n i x := fun x =>
      div_nonneg (sq_nonneg _) (by linarith)
    have key := lintegral_dqmPath_withDensity (Q := quadTiltArray P h n i) hpm hp0 rfl
      (hhm t) s⁻¹
    have hL : ∫⁻ x, ENNReal.ofReal ((s *
        (Real.sqrt ((quadTiltArray P h n i).rnDeriv (P + quadTiltArray P h n i) x).toReal -
          Real.sqrt (P.rnDeriv (P + quadTiltArray P h n i) x).toReal) -
        h x t / 2 * Real.sqrt (P.rnDeriv (P + quadTiltArray P h n i) x).toReal) ^ 2)
        ∂(P + quadTiltArray P h n i) =
        ∫⁻ x, ENNReal.ofReal ((1 / u - 1) ^ 2 * (s + h x t / 2) ^ 2) ∂P := by
      simp only [div_inv_eq_mul, mul_comm _ s] at key
      rw [key]
      refine lintegral_congr fun x => ?_
      have hnn : 0 ≤ 1 + h x t / (2 * s) := by
        have h1 : 0 ≤ 2 * s + h x t := by linarith [hC x t htI]
        have h2 : 1 + h x t / (2 * s) = (2 * s + h x t) / (2 * s) := by field_simp
        rw [h2]; positivity
      have hsqrt : Real.sqrt (quadTiltDensity P h n i x) = (1 + h x t / (2 * s)) / u := by
        simp only [quadTiltDensity, ← ht]
        rw [Real.sqrt_div' _ (by linarith : (0 : ℝ) ≤ c), Real.sqrt_sq hnn]
      rw [hsqrt, quadTilt_dev_eq hs0 hu0, mul_pow]
    have hint : ∫ x, (s + h x t / 2) ^ 2 ∂P = n * c := by
      have e : ∀ x, (s + h x t / 2) ^ 2 = (n : ℝ) * (1 + h x t / (2 * s)) ^ 2 := fun x => by
        rw [← hsn]; field_simp
      simp_rw [e]
      rw [integral_const_mul, integral_quadTilt_sq (hslice2 t htI) (hslice0 t htI) hn]
    have hmem : MemLp (fun x => s + h x t / 2) 2 P :=
      (memLp_const s).add ((hslice2 t htI).const_mul 2⁻¹ |>.ae_eq
        (ae_of_all _ fun x => by simp only [div_eq_inv_mul, mul_comm]))
    rw [hL, ← ofReal_integral_eq_lintegral_ofReal (hmem.integrable_sq.const_mul _)
      (ae_of_all _ fun x => by positivity), integral_const_mul, hint]
    refine ENNReal.ofReal_le_ofReal ?_
    have e2 : (1 / u - 1) ^ 2 * (n * c) = n * (u - 1) ^ 2 := by
      rw [← huc]; field_simp; ring
    have h3 : u - 1 ≤ a / (4 * n) := by nlinarith
    have h4 : (u - 1) ^ 2 ≤ (a / (4 * n)) ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
    have h5 : a ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ ha0 haB 2
    rw [e2]
    calc (n : ℝ) * (u - 1) ^ 2 ≤ n * (a / (4 * n)) ^ 2 := mul_le_mul_of_nonneg_left h4 hn0.le
      _ = a ^ 2 / (16 * n) := by field_simp; ring
      _ ≤ B ^ 2 / (16 * n) := div_le_div_of_nonneg_right h5 (by positivity)
  unfold ArrayDifferentiableInQuadraticMean
  have hup : Tendsto (fun n : ℕ => ENNReal.ofReal (B ^ 2 / (16 * n))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (B ^ 2 / 16)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  have hCn : ∀ᶠ n : ℕ in atTop, C ≤ 2 * Real.sqrt n :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      two_pos).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop 1, hCn] with n hn hCn
  calc (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, _ ≤ (n : ℝ≥0∞)⁻¹ * ∑ _i : Fin n,
        ENNReal.ofReal (B ^ 2 / (16 * n)) :=
        mul_le_mul_right (Finset.sum_le_sum fun i _ => hsum n hn hCn i) _
    _ = ENNReal.ofReal (B ^ 2 / (16 * n)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn))
            (ENNReal.natCast_ne_top n), one_mul]

end QuadTilt

section RatSpike

/-- An enumeration of the rationals, as real times: `τₖ = e⁻¹(k)` for a bijection
`e : ℚ ≃ ℕ`. -/
noncomputable def ratSpikeTime (k : ℕ) : ℝ := (((Denumerable.eqv ℚ).symm k : ℚ) : ℝ)

theorem ratSpikeTime_injective : Function.Injective ratSpikeTime :=
  Rat.cast_injective.comp (Denumerable.eqv ℚ).symm.injective

/-- The index `k` of the grid time `(i + 1)/n` in the enumeration `τ`. -/
noncomputable def ratSpikeIndex (n : ℕ) (i : Fin n) : ℕ :=
  Denumerable.eqv ℚ ((((i : ℕ) : ℚ) + 1) / n)

theorem ratSpikeTime_ratSpikeIndex {n : ℕ} (i : Fin n) :
    ratSpikeTime (ratSpikeIndex n i) = (((i : ℕ) : ℝ) + 1) / n := by
  simp only [ratSpikeTime, ratSpikeIndex, Equiv.symm_apply_apply]
  push_cast
  rfl

theorem ratSpikeIndex_injective (n : ℕ) : Function.Injective (ratSpikeIndex n) := by
  intro i j hij
  have h1 : ((((i : ℕ) : ℚ) + 1) / n : ℚ) = ((((j : ℕ) : ℚ) + 1) / n : ℚ) :=
    (Denumerable.eqv ℚ).injective hij
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast i.pos.ne'
  rw [div_left_inj' hn, add_left_inj] at h1
  exact Fin.ext (by exact_mod_cast h1)

/-- At most `K` grid times have index below `K`. -/
theorem card_filter_ratSpikeIndex_lt (n K : ℕ) :
    (Finset.univ.filter fun i : Fin n => ratSpikeIndex n i < K).card ≤ K := by
  refine (Finset.card_le_card_of_injOn (ratSpikeIndex n) (t := Finset.range K)
    (fun i hi => ?_) (ratSpikeIndex_injective n).injOn).trans (Finset.card_range K).le
  exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2

/-- The one-sided centred spike `sₖ = 2^{k+1} 𝟙_{[0, wₖ)} − 2^{−(k+1)}`, `wₖ = 4^{−(k+1)}`: under
the uniform law on `[0, 1]` it is centred with `P sₖ² = 1 − 4^{−(k+1)}`, and `sₖ ≥ −1/2`. -/
noncomputable def ratSpike (k : ℕ) (x : ℝ) : ℝ :=
  (Ico 0 (spikeWidth k)).indicator (fun _ => (2 : ℝ) ^ (k + 1)) x - ((2 : ℝ) ^ (k + 1))⁻¹

/-- The counterexample: `h(x, t) = s_k(x)` at `t = τₖ` (every rational time), `0` otherwise. -/
noncomputable def ratSpikeFun (x t : ℝ) : ℝ :=
  ∑' k, if t = ratSpikeTime k then ratSpike k x else 0

theorem spikeWidth_eq_inv_sq (k : ℕ) : spikeWidth k = (((2 : ℝ) ^ (k + 1)) ^ 2)⁻¹ := by
  rw [spikeWidth, ← pow_mul, mul_comm, pow_mul]
  norm_num

theorem ratSpike_of_mem {k : ℕ} {x : ℝ} (hx : x ∈ Ico 0 (spikeWidth k)) :
    ratSpike k x = (2 : ℝ) ^ (k + 1) - ((2 : ℝ) ^ (k + 1))⁻¹ := by
  rw [ratSpike, indicator_of_mem hx]

theorem ratSpike_of_notMem {k : ℕ} {x : ℝ} (hx : x ∉ Ico 0 (spikeWidth k)) :
    ratSpike k x = -((2 : ℝ) ^ (k + 1))⁻¹ := by
  rw [ratSpike, indicator_of_notMem hx, zero_sub]

theorem measurable_ratSpike (k : ℕ) : Measurable (ratSpike k) :=
  (measurable_const.indicator measurableSet_Ico).sub measurable_const

theorem ratSpike_sq (k : ℕ) (x : ℝ) :
    ratSpike k x ^ 2 = (Ico 0 (spikeWidth k)).indicator
      (fun _ => ((2 : ℝ) ^ (k + 1)) ^ 2 - 2) x + (((2 : ℝ) ^ (k + 1))⁻¹) ^ 2 := by
  have hb : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  by_cases hx : x ∈ Ico 0 (spikeWidth k)
  · rw [ratSpike_of_mem hx, indicator_of_mem hx]
    field_simp
    ring
  · rw [ratSpike_of_notMem hx, indicator_of_notMem hx, zero_add, neg_sq]

theorem neg_one_le_ratSpike (k : ℕ) (x : ℝ) : -1 ≤ ratSpike k x := by
  have hb : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hi : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have := indicator_nonneg (s := Ico 0 (spikeWidth k))
    (f := fun _ => (2 : ℝ) ^ (k + 1)) (fun _ _ => by positivity) x
  rw [ratSpike]
  linarith

theorem abs_ratSpike_le (k : ℕ) (x : ℝ) : |ratSpike k x| ≤ (2 : ℝ) ^ (k + 1) := by
  have hb : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hi : 0 < ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
  have hi1 : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  by_cases hx : x ∈ Ico 0 (spikeWidth k)
  · rw [ratSpike_of_mem hx, abs_of_nonneg (by linarith)]
    linarith
  · rw [ratSpike_of_notMem hx, abs_neg, abs_of_pos hi]
    linarith

theorem integral_ratSpike (k : ℕ) : ∫ x, ratSpike k x ∂spikeUniform = 0 := by
  have hw := spikeWidth_pos k
  have hw1 := spikeWidth_le_one k
  have hb : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  simp only [ratSpike]
  rw [integral_sub ((integrable_const _).indicator measurableSet_Ico) (integrable_const _),
    integral_indicator_const _ measurableSet_Ico, integral_const, measureReal_def,
    spikeUniform_Ico le_rfl hw1, sub_zero, ENNReal.toReal_ofReal hw.le]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  rw [spikeWidth_eq_inv_sq]
  field_simp
  ring

theorem integral_ratSpike_sq (k : ℕ) :
    ∫ x, ratSpike k x ^ 2 ∂spikeUniform = 1 - (((2 : ℝ) ^ (k + 1))⁻¹) ^ 2 := by
  have hw := spikeWidth_pos k
  have hw1 := spikeWidth_le_one k
  have hb : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  simp_rw [ratSpike_sq]
  rw [integral_add ((integrable_const _).indicator measurableSet_Ico) (integrable_const _),
    integral_indicator_const _ measurableSet_Ico, integral_const, measureReal_def,
    spikeUniform_Ico le_rfl hw1, sub_zero, ENNReal.toReal_ofReal hw.le]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  rw [spikeWidth_eq_inv_sq]
  field_simp
  ring

theorem integral_ratSpike_sq_le (k : ℕ) : ∫ x, ratSpike k x ^ 2 ∂spikeUniform ≤ 1 := by
  rw [integral_ratSpike_sq]
  have := sq_nonneg ((2 : ℝ) ^ (k + 1))⁻¹
  linarith

theorem ratSpikeFun_eq_of_eq {x t : ℝ} {k : ℕ} (ht : t = ratSpikeTime k) :
    ratSpikeFun x t = ratSpike k x := by
  rw [ratSpikeFun, tsum_eq_single k fun m hm => ite_eq_right ?_, ite_eq_left ht]
  rw [ht]; exact fun h => hm (ratSpikeTime_injective h).symm

theorem ratSpikeFun_eq_zero {x t : ℝ} (ht : t ∉ range ratSpikeTime) : ratSpikeFun x t = 0 := by
  rw [ratSpikeFun]
  convert tsum_zero with k
  exact ite_eq_right fun h => ht ⟨k, h.symm⟩

theorem ratSpikeFun_grid {n : ℕ} (i : Fin n) (x : ℝ) :
    ratSpikeFun x ((((i : ℕ) : ℝ) + 1) / n) = ratSpike (ratSpikeIndex n i) x :=
  ratSpikeFun_eq_of_eq (ratSpikeTime_ratSpikeIndex i).symm

theorem hasSum_ratSpikeFun (x t : ℝ) :
    HasSum (fun k => if t = ratSpikeTime k then ratSpike k x else 0) (ratSpikeFun x t) := by
  by_cases ht : t ∈ range ratSpikeTime
  · obtain ⟨k, rfl⟩ := ht
    rw [ratSpikeFun_eq_of_eq rfl]
    convert hasSum_single (f := fun m => if ratSpikeTime k = ratSpikeTime m then ratSpike m x
      else 0) k (fun m hm => ite_eq_right fun h => hm (ratSpikeTime_injective h).symm) using 1
    simp
  · rw [ratSpikeFun_eq_zero ht]
    convert hasSum_zero with k
    exact ite_eq_right fun h => ht ⟨k, h.symm⟩

theorem measurable_ratSpikeFun : Measurable (Function.uncurry ratSpikeFun) := by
  refine measurable_of_tendsto_metrizable (f := fun N z => ∑ k ∈ Finset.range N,
    if z.2 = ratSpikeTime k then ratSpike k z.1 else 0) (fun N => ?_) ?_
  · refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_
      ((measurable_ratSpike k).comp measurable_fst) measurable_const
    exact (measurableSet_singleton _).preimage measurable_snd
  · exact tendsto_pi_nhds.2 fun z => (hasSum_ratSpikeFun z.1 z.2).tendsto_sum_nat

theorem measurable_ratSpikeFun_slice (t : ℝ) : Measurable fun x => ratSpikeFun x t :=
  measurable_ratSpikeFun.comp (measurable_id.prodMk measurable_const)

theorem ratSpikeFun_ae_eq_zero :
    Function.uncurry ratSpikeFun =ᵐ[spikeUniform.prod spikeUniform] 0 := by
  have hnull : (spikeUniform.prod spikeUniform) (univ ×ˢ range ratSpikeTime) = 0 := by
    rw [Measure.prod_prod, (countable_range ratSpikeTime).measure_zero, mul_zero]
  refine measure_mono_null (fun z hz => ?_) hnull
  refine ⟨mem_univ _, ?_⟩
  by_contra ht
  exact hz (ratSpikeFun_eq_zero ht)

theorem memLp_ratSpikeFun :
    MemLp (Function.uncurry ratSpikeFun) 2 (spikeUniform.prod spikeUniform) :=
  MemLp.zero.ae_eq ratSpikeFun_ae_eq_zero.symm

theorem integral_ratSpikeFun_sq :
    ∫ z, Function.uncurry ratSpikeFun z ^ 2 ∂(spikeUniform.prod spikeUniform) = 0 :=
  integral_eq_zero_of_ae (ratSpikeFun_ae_eq_zero.mono fun z hz => by simp [hz])

theorem integral_ratSpikeFun (t : ℝ) : ∫ x, ratSpikeFun x t ∂spikeUniform = 0 := by
  by_cases ht : t ∈ range ratSpikeTime
  · obtain ⟨k, rfl⟩ := ht
    simp_rw [ratSpikeFun_eq_of_eq rfl]
    exact integral_ratSpike k
  · simp [ratSpikeFun_eq_zero ht]

theorem integral_ratSpikeFun_sq_le (t : ℝ) : ∫ x, ratSpikeFun x t ^ 2 ∂spikeUniform ≤ 1 := by
  by_cases ht : t ∈ range ratSpikeTime
  · obtain ⟨k, rfl⟩ := ht
    simp_rw [ratSpikeFun_eq_of_eq rfl]
    exact integral_ratSpike_sq_le k
  · simp [ratSpikeFun_eq_zero ht]

theorem neg_one_le_ratSpikeFun (x t : ℝ) : -1 ≤ ratSpikeFun x t := by
  by_cases ht : t ∈ range ratSpikeTime
  · obtain ⟨k, rfl⟩ := ht
    rw [ratSpikeFun_eq_of_eq rfl]
    exact neg_one_le_ratSpike k x
  · rw [ratSpikeFun_eq_zero ht]; norm_num

theorem exists_abs_ratSpikeFun_le (t : ℝ) : ∃ C, ∀ x, |ratSpikeFun x t| ≤ C := by
  by_cases ht : t ∈ range ratSpikeTime
  · obtain ⟨k, rfl⟩ := ht
    exact ⟨(2 : ℝ) ^ (k + 1), fun x => by
      rw [ratSpikeFun_eq_of_eq rfl]; exact abs_ratSpike_le k x⟩
  · exact ⟨0, fun x => by simp [ratSpikeFun_eq_zero ht]⟩

theorem memLp_ratSpikeFun_slice (t : ℝ) : MemLp (fun x => ratSpikeFun x t) 2 spikeUniform := by
  obtain ⟨C, hC⟩ := exists_abs_ratSpikeFun_le t
  exact MemLp.of_bound (measurable_ratSpikeFun_slice t).aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)

end RatSpike

section RatSpikeHypotheses

/-- `Aₙ(1) → A(1) = 0` in `Pⁿ`-probability for `ratSpikeFun`: off the event that some observation
with grid index `k ≥ K` falls in its spike set (probability at most `2^{1−K}`),
`Aₙ(1) ≤ n⁻¹ K 4^K + 4^{−K}`. -/
theorem tendsto_measure_pi_ratSpikeFun_sq :
    ∀ δ > 0, Tendsto (fun n => Measure.pi (fun _ : Fin n => spikeUniform)
      {y | δ ≤ |(n : ℝ)⁻¹ * ∑ i, ratSpikeFun (y i) ((((i : ℕ) : ℝ) + 1) / n) ^ 2 -
        ∫ z, Function.uncurry ratSpikeFun z ^ 2 ∂(spikeUniform.prod spikeUniform)|})
      atTop (𝓝 0) := by
  intro δ hδ
  rw [integral_ratSpikeFun_sq, ENNReal.tendsto_nhds_zero]
  intro η hη
  have hKt : Tendsto (fun K : ℕ => (2⁻¹ : ℝ≥0∞) ^ K * 2) atTop (𝓝 0) := by
    rw [← zero_mul (2 : ℝ≥0∞)]
    exact ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num)) (Or.inr ENNReal.ofNat_ne_top)
  have hK4 : Tendsto (fun K : ℕ => ((4 : ℝ) ^ K)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨K, hK1, hK2⟩ := ((hKt.eventually (gt_mem_nhds hη)).and
    (hK4.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2)))).exists
  have hn : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * (K * (4 : ℝ) ^ K) < δ / 2 := by
    have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      ((K : ℝ) * (4 : ℝ) ^ K)
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hn, eventually_ge_atTop 1] with n hnδ hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set k := ratSpikeIndex n with hk
  set D : Fin n → Set ℝ := fun i => if K ≤ k i then Ico 0 (spikeWidth (k i)) else ∅ with hD
  have hDm : ∀ i, MeasurableSet (D i) := fun i => by
    simp only [hD]; split_ifs
    exacts [measurableSet_Ico, MeasurableSet.empty]
  refine (measure_mono (t := {y | ∃ i, y i ∈ D i}) fun y hy => ?_).trans
    ((measure_pi_exists_mem_le_sum hDm).trans ?_)
  · -- off the bad event, `Aₙ(1) < δ`
    by_contra hall
    simp only [mem_ofPred_eq, not_exists] at hall hy
    have hpt : ∀ i, ratSpikeFun (y i) ((((i : ℕ) : ℝ) + 1) / n) ^ 2 ≤
        (if k i < K then (4 : ℝ) ^ K else 0) + ((4 : ℝ) ^ K)⁻¹ := by
      intro i
      rw [ratSpikeFun_grid, ratSpike_sq]
      have hb : ((2 : ℝ) ^ (k i + 1)) ^ 2 = (4 : ℝ) ^ (k i + 1) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hbi : (((2 : ℝ) ^ (k i + 1))⁻¹) ^ 2 = ((4 : ℝ) ^ (k i + 1))⁻¹ := by
        rw [inv_pow, hb]
      rw [hb, hbi]
      by_cases hkK : K ≤ k i
      · have hx : y i ∉ Ico 0 (spikeWidth (k i)) := fun hx => hall i (by
          simp only [hD, ite_eq_left hkK]; exact hx)
        rw [indicator_of_notMem hx, zero_add, ite_eq_right (not_lt.2 hkK), zero_add]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      · rw [ite_eq_left (not_le.1 hkK)]
        have h1 : (Ico 0 (spikeWidth (k i))).indicator
            (fun _ => (4 : ℝ) ^ (k i + 1) - 2) (y i) ≤ (4 : ℝ) ^ K - 1 := by
          refine (indicator_le_self' fun _ _ => by
            have : (4 : ℝ) ≤ 4 ^ (k i + 1) := le_self_pow₀ (by norm_num) (by omega)
            linarith) _ |>.trans ?_
          have : (4 : ℝ) ^ (k i + 1) ≤ 4 ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have h2 : ((4 : ℝ) ^ (k i + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        have h3 : (0 : ℝ) ≤ ((4 : ℝ) ^ K)⁻¹ := by positivity
        linarith
    have hsum : ∑ i, ratSpikeFun (y i) ((((i : ℕ) : ℝ) + 1) / n) ^ 2 ≤
        K * (4 : ℝ) ^ K + n * ((4 : ℝ) ^ K)⁻¹ := by
      refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_fin]
      gcongr
      exact_mod_cast card_filter_ratSpikeIndex_lt n K
    have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ i, ratSpikeFun (y i) ((((i : ℕ) : ℝ) + 1) / n) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [sub_zero, abs_of_nonneg hnn] at hy
    have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn0.le)
    have e : (n : ℝ)⁻¹ * (K * (4 : ℝ) ^ K + n * ((4 : ℝ) ^ K)⁻¹) =
        (n : ℝ)⁻¹ * (K * (4 : ℝ) ^ K) + ((4 : ℝ) ^ K)⁻¹ := by
      field_simp
    rw [e] at h1
    linarith
  · -- the probability of the bad event
    have hf : ∀ m : ℕ, spikeUniform (if K ≤ m then Ico 0 (spikeWidth m) else ∅) ≤
        (2⁻¹ : ℝ≥0∞) ^ K * (2⁻¹ : ℝ≥0∞) ^ m := by
      intro m
      by_cases hKm : K ≤ m
      · rw [ite_eq_left hKm]
        refine (spikeUniform_spikeSet_le m).trans ?_
        exact mul_le_mul_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hKm) _
      · rw [ite_eq_right hKm, measure_empty]; exact zero_le
    calc ∑ i, spikeUniform (D i)
        = ∑ m ∈ Finset.univ.image k,
            spikeUniform (if K ≤ m then Ico 0 (spikeWidth m) else ∅) :=
          (Finset.sum_image (f := fun m => spikeUniform
            (if K ≤ m then Ico 0 (spikeWidth m) else ∅))
            fun i _ j _ hij => ratSpikeIndex_injective n hij).symm
      _ ≤ ∑' m, spikeUniform (if K ≤ m then Ico 0 (spikeWidth m) else ∅) :=
          ENNReal.sum_le_tsum _
      _ ≤ ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ K * (2⁻¹ : ℝ≥0∞) ^ m := ENNReal.tsum_le_tsum hf
      _ = (2⁻¹ : ℝ≥0∞) ^ K * 2 := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      _ ≤ η := hK1.le

/-- `hₙ → h` in `P × λ`-measure for `ratSpikeFun`: `h = 0` a.e., and `|hₙ| ≥ ε` only on the
spike sets (measure at most `2/n`) and on the cells of the `K` grid indices with
`2^{−(k+1)} ≥ ε` (measure at most `K/n`). -/
theorem tendstoInMeasure_stepApprox_ratSpikeFun :
    TendstoInMeasure (spikeUniform.prod spikeUniform)
      (fun n => Function.uncurry (stepApprox ratSpikeFun n)) atTop
      (Function.uncurry ratSpikeFun) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  set ν := spikeUniform.prod spikeUniform
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ((2 : ℝ) ^ (K + 1))⁻¹ < ε := by
    have : Tendsto (fun K : ℕ => ((2 : ℝ) ^ (K + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
    exact (this.eventually (gt_mem_nhds hε)).exists
  set S : ℕ → ℕ → Set ℝ := fun n k => {t | (⌈(n : ℝ) * t⌉₊ : ℝ) / n = ratSpikeTime k}
  have hbound : ∀ n : ℕ, 0 < n → ν {z | ε ≤ dist (Function.uncurry (stepApprox ratSpikeFun n) z)
      (Function.uncurry ratSpikeFun z)} ≤ ENNReal.ofReal (1 / n) * 2 +
        K * ENNReal.ofReal (1 / n) := by
    intro n hn
    have hsub : {z | ε ≤ dist (Function.uncurry (stepApprox ratSpikeFun n) z)
        (Function.uncurry ratSpikeFun z)} ⊆
        ((⋃ k, Ico 0 (spikeWidth k) ×ˢ S n k) ∪ ⋃ k ∈ Finset.range K, univ ×ˢ S n k) ∪
          {z | Function.uncurry ratSpikeFun z ≠ 0} := by
      intro z hz
      by_cases h0 : Function.uncurry ratSpikeFun z = 0
      · left
        simp only [mem_ofPred_eq] at hz
        simp only [Function.uncurry] at hz h0
        rw [h0, Real.dist_eq, sub_zero] at hz
        by_cases hr : (⌈(n : ℝ) * z.2⌉₊ : ℝ) / n ∈ range ratSpikeTime
        · obtain ⟨k, hk⟩ := hr
          have hv : stepApprox ratSpikeFun n z.1 z.2 = ratSpike k z.1 := by
            rw [stepApprox, ratSpikeFun_eq_of_eq hk.symm]
          rw [hv] at hz
          by_cases hx : z.1 ∈ Ico 0 (spikeWidth k)
          · exact Or.inl (mem_iUnion.2 ⟨k, ⟨hx, hk.symm⟩⟩)
          · right
            refine mem_iUnion₂.2 ⟨k, Finset.mem_range.2 ?_, ⟨mem_univ _, hk.symm⟩⟩
            by_contra hkK
            rw [ratSpike_of_notMem hx, abs_neg, abs_of_pos (by positivity)] at hz
            have : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ ((2 : ℝ) ^ (K + 1))⁻¹ :=
              inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
            linarith
        · rw [stepApprox, ratSpikeFun_eq_zero hr, abs_zero] at hz
          linarith
      · exact Or.inr h0
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    have hN : ν {z | Function.uncurry ratSpikeFun z ≠ 0} = 0 := by
      have := ratSpikeFun_ae_eq_zero
      rw [Filter.EventuallyEq, ae_iff] at this
      simpa using this
    rw [hN, add_zero]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (measure_iUnion_le _).trans ?_
      simp only [ν, Measure.prod_prod]
      calc ∑' k, spikeUniform (Ico 0 (spikeWidth k)) * spikeUniform (S n k)
          ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * ENNReal.ofReal (1 / n) := by
            refine ENNReal.tsum_le_tsum fun k => mul_le_mul' ?_
              (spikeUniform_natCeil_div_eq_le hn _)
            refine (spikeUniform_spikeSet_le k).trans ?_
            exact mul_le_of_le_one_right' (pow_le_one₀ zero_le (by norm_num))
        _ = ENNReal.ofReal (1 / n) * 2 := by
            rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
              inv_inv, mul_comm]
    · refine (measure_biUnion_finset_le _ _).trans ?_
      simp only [ν, Measure.prod_prod, measure_univ, one_mul]
      calc ∑ k ∈ Finset.range K, spikeUniform (S n k)
          ≤ ∑ _k ∈ Finset.range K, ENNReal.ofReal (1 / n) :=
            Finset.sum_le_sum fun k _ => spikeUniform_natCeil_div_eq_le hn _
        _ = K * ENNReal.ofReal (1 / n) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / n) * 2 + K * ENNReal.ofReal (1 / n))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / n)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_atTop_nhds_zero_nat
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    have h3 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.natCast_ne_top K))
    rw [zero_mul] at h2
    rw [mul_zero] at h3
    simpa using h2.add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hbound n hn

/-- At `n = 4^{L+1}` the Lindeberg sum in expectation (`ε = 1`) of `ratSpikeFun` is at least
`27/64`: every grid time with index `k ≥ L + 1` carries a spike of height
`2^{k+1} − 2^{−(k+1)} > √n` and contributes `(1 − 4^{−(k+1)})²/n ≥ 9/(16n)`, and at most
`L + 1` grid times have a smaller index. -/
theorem lindebergSum_ratSpikeFun_ge (L : ℕ) :
    (27 / 64 : ℝ) ≤ ∑ i : Fin (4 ^ (L + 1)), ∫ x, {y : ℝ | 1 < |y|}.indicator (fun y => y ^ 2)
      (arrayScore ratSpikeFun (4 ^ (L + 1)) i x) ∂spikeUniform := by
  set n := 4 ^ (L + 1) with hndef
  have hnR : (n : ℝ) = (4 : ℝ) ^ (L + 1) := by rw [hndef]; push_cast; rfl
  have hn0 : (0 : ℝ) < n := by rw [hnR]; positivity
  have hsqrt : Real.sqrt n = (2 : ℝ) ^ (L + 1) := by
    rw [hnR, show (4 : ℝ) ^ (L + 1) = ((2 : ℝ) ^ (L + 1)) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact Real.sqrt_sq (by positivity)
  set k := ratSpikeIndex n with hk
  set F : Finset (Fin n) := Finset.univ.filter fun i => L + 1 ≤ k i with hF
  have hterm : ∀ i ∈ F, (9 / 16 : ℝ) / n ≤ ∫ x, {y : ℝ | 1 < |y|}.indicator (fun y => y ^ 2)
      (arrayScore ratSpikeFun n i x) ∂spikeUniform := by
    intro i hi
    have hki : L + 1 ≤ k i := (Finset.mem_filter.1 hi).2
    set b : ℝ := (2 : ℝ) ^ (k i + 1) with hb
    have hb2 : 2 * (2 : ℝ) ^ (L + 1) ≤ b := by
      rw [hb, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hL1 : (1 : ℝ) ≤ (2 : ℝ) ^ (L + 1) := one_le_pow₀ (by norm_num)
    have hb0 : 0 < b := by linarith
    have hbi : b⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hpt : ∀ x, {y : ℝ | 1 < |y|}.indicator (fun y => y ^ 2)
        (arrayScore ratSpikeFun n i x) =
        (Ico 0 (spikeWidth (k i))).indicator (fun _ => (b - b⁻¹) ^ 2 / n) x := by
      intro x
      have harr : arrayScore ratSpikeFun n i x = ratSpike (k i) x / Real.sqrt n := by
        rw [arrayScore, ratSpikeFun_grid]
      rw [harr, hsqrt]
      by_cases hx : x ∈ Ico 0 (spikeWidth (k i))
      · rw [ratSpike_of_mem hx, indicator_of_mem hx]
        have hgt : 1 < |(b - b⁻¹) / (2 : ℝ) ^ (L + 1)| := by
          rw [abs_of_pos (div_pos (by linarith) (by positivity)), one_lt_div (by positivity)]
          linarith
        rw [indicator_of_mem (show (b - b⁻¹) / (2 : ℝ) ^ (L + 1) ∈ {y : ℝ | 1 < |y|} from hgt),
          div_pow, ← hsqrt, Real.sq_sqrt hn0.le]
      · rw [ratSpike_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem]
        simp only [mem_ofPred_eq, not_lt]
        rw [abs_div, abs_neg, abs_of_pos (inv_pos.2 hb0), abs_of_pos (by positivity),
          div_le_one (by positivity)]
        linarith
    simp_rw [hpt]
    rw [integral_indicator_const _ measurableSet_Ico, measureReal_def,
      spikeUniform_Ico le_rfl (spikeWidth_le_one _), sub_zero,
      ENNReal.toReal_ofReal (spikeWidth_pos _).le, smul_eq_mul, spikeWidth_eq_inv_sq, ← hb]
    have e : (b ^ 2)⁻¹ * ((b - b⁻¹) ^ 2 / n) = (1 - (b⁻¹) ^ 2) ^ 2 / n := by
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hn0.le
    have : (b⁻¹) ^ 2 ≤ 1 / 4 := by
      have h0 : 0 ≤ b⁻¹ := inv_nonneg.2 hb0.le
      nlinarith
    nlinarith
  have hcard : (n : ℝ) - (L + 1) ≤ F.card := by
    set G : Finset (Fin n) := Finset.univ.filter fun i => k i < L + 1 with hG
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ F ∪ G := fun i _ => by
      rcases le_or_gt (L + 1) (k i) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le F G)
    have h2 : G.card ≤ L + 1 := card_filter_ratSpikeIndex_lt n (L + 1)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have : n ≤ F.card + (L + 1) := by omega
    have : (n : ℝ) ≤ F.card + (L + 1) := by exact_mod_cast this
    linarith
  have hLn : 4 * ((L : ℝ) + 1) ≤ n := by
    rw [hnR, pow_succ']
    have h1 : ((L : ℝ) + 1) ≤ 2 ^ L := by
      have := Nat.lt_two_pow_self (n := L)
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ L ≤ 4 ^ L := pow_le_pow_left₀ (by norm_num) (by norm_num) L
    linarith
  calc (27 / 64 : ℝ) ≤ F.card * ((9 / 16 : ℝ) / n) := by
        rw [mul_div_assoc', le_div_iff₀ hn0]
        nlinarith
    _ = ∑ _i ∈ F, (9 / 16 : ℝ) / n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ F, ∫ x, {y : ℝ | 1 < |y|}.indicator (fun y => y ^ 2)
          (arrayScore ratSpikeFun n i x) ∂spikeUniform := Finset.sum_le_sum hterm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun i _ _ =>
          integral_nonneg fun x => indicator_nonneg (fun y _ => sq_nonneg y) _

/-- **The Lindeberg condition in expectation fails for `ratSpikeFun`.** -/
theorem not_lindeberg_ratSpikeFun :
    ¬ ∀ ε > 0, Tendsto (fun n => ∑ i, ∫ x, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2)
      (arrayScore ratSpikeFun n i x) ∂spikeUniform) atTop (𝓝 0) := by
  intro h
  have hg : Tendsto (fun L : ℕ => 4 ^ (L + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨L, hL⟩ := ((h 1 one_pos).comp hg |>.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 27 / 64))).exists
  have := lindebergSum_ratSpikeFun_ge L
  simp only [Function.comp_apply] at hL
  linarith

end RatSpikeHypotheses

section Counterexample

/-- The quadratic-tilt array of `ratSpikeFun` under the uniform law on `[0, 1]`. -/
noncomputable abbrev ratSpikeArray : ∀ n, Fin n → Measure ℝ :=
  quadTiltArray spikeUniform ratSpikeFun

theorem isProbabilityMeasure_ratSpikeArray (n : ℕ) (i : Fin n) :
    IsProbabilityMeasure (ratSpikeArray n i) :=
  isProbabilityMeasure_quadTiltArray (fun t _ => memLp_ratSpikeFun_slice t)
    (fun t _ => integral_ratSpikeFun t) n i

/-- **`ratSpikeFun` satisfies (3.11.14)** with the array `ratSpikeArray`. -/
theorem arrayDifferentiableInQuadraticMean_ratSpikeArray :
    ArrayDifferentiableInQuadraticMean spikeUniform ratSpikeArray ratSpikeFun :=
  arrayDifferentiableInQuadraticMean_quadTiltArray measurable_ratSpikeFun_slice
    (fun t _ => memLp_ratSpikeFun_slice t) (fun t _ => integral_ratSpikeFun t) (B := 1) (C := 1)
    (fun t _ => integral_ratSpikeFun_sq_le t) (fun x t _ => neg_one_le_ratSpikeFun x t)

/-- `ratSpikeFun` violates (3.11.15): otherwise Problem 3.11.3 (ii)
(`lindeberg_arrayScore_of_tendstoStepApprox`) would give the Lindeberg condition. -/
theorem not_tendstoStepApprox_ratSpikeFun : ¬ TendstoStepApprox spikeUniform ratSpikeFun :=
  fun h15 => not_lindeberg_ratSpikeFun (lindeberg_arrayScore_of_tendstoStepApprox
    measurable_ratSpikeFun memLp_ratSpikeFun (fun t _ => memLp_ratSpikeFun_slice t) h15)

/-- **Problem 3.11.3 (i) is false for the Lindeberg condition in expectation, also under
(3.11.14)** (van der Vaart and Wellner (2023), p. 558, with the condition in expectation of the
proof of Lemma 3.11.16, p. 556, and the standing assumption (3.11.14), p. 556). With `P` the
uniform law on `[0, 1]` there are a jointly measurable `h : ℝ × [0, 1] → ℝ` in `L₂(P × λ)`, with
bounded, measurable, `P`-centred slices `h(·, t)` for every `t`, and a triangular array of
probability measures `Pₙᵢ` satisfying (3.11.14) with this `h`, such that `Aₙ(1) → A(1)` in
`Pⁿ`-probability (under the null) and `hₙ → h` in `P × λ`-measure (the hypotheses of (i)), while
`n⁻¹ ∑ᵢ P h²(·, i/n) 𝟙{|h(·, i/n)| > √n}` does not tend to `0` (it is at least `27/64` at
`n = 4^{L+1}`); (3.11.15) fails, as it must by Problem 3.11.3 (ii). The witnesses are
`ratSpikeFun` and `ratSpikeArray`. The Lindeberg condition in probability does hold
(`tendsto_measure_pi_lindebergSum_of_tendstoInMeasure`; see the example below), so (i) is true
only in that reading. The counterexample uses the null reading of the hypothesis on `Aₙ(1)`:
under `⊗ᵢ Pₙᵢ` with `Pₙᵢ = ratSpikeArray n i`, `Aₙ(1)` does not tend to `A(1)` (with probability
bounded away from zero some observation falls in a spike much higher than `√n`; this is not
formalized). -/
theorem exists_counterexample_lindeberg_of_arrayDifferentiableInQuadraticMean :
    ∃ h : ℝ → ℝ → ℝ, ∃ Pn : ∀ n, Fin n → Measure ℝ,
      (∀ n i, IsProbabilityMeasure (Pn n i)) ∧
      ArrayDifferentiableInQuadraticMean spikeUniform Pn h ∧
      Measurable (Function.uncurry h) ∧
      MemLp (Function.uncurry h) 2 (spikeUniform.prod spikeUniform) ∧
      (∀ t, Measurable fun x => h x t) ∧ (∀ t, ∃ C, ∀ x, |h x t| ≤ C) ∧
      (∀ t, ∫ x, h x t ∂spikeUniform = 0) ∧
      (∀ δ > 0, Tendsto (fun n => Measure.pi (fun _ : Fin n => spikeUniform)
        {y | δ ≤ |(n : ℝ)⁻¹ * ∑ i, h (y i) ((((i : ℕ) : ℝ) + 1) / n) ^ 2 -
          ∫ z, Function.uncurry h z ^ 2 ∂(spikeUniform.prod spikeUniform)|}) atTop (𝓝 0)) ∧
      TendstoInMeasure (spikeUniform.prod spikeUniform)
        (fun n => Function.uncurry (stepApprox h n)) atTop (Function.uncurry h) ∧
      ¬ TendstoStepApprox spikeUniform h ∧
      ¬ ∀ ε > 0, Tendsto (fun n => ∑ i, ∫ x, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2)
        (arrayScore h n i x) ∂spikeUniform) atTop (𝓝 0) :=
  ⟨ratSpikeFun, ratSpikeArray, isProbabilityMeasure_ratSpikeArray,
    arrayDifferentiableInQuadraticMean_ratSpikeArray, measurable_ratSpikeFun,
    memLp_ratSpikeFun, measurable_ratSpikeFun_slice, exists_abs_ratSpikeFun_le,
    integral_ratSpikeFun, tendsto_measure_pi_ratSpikeFun_sq,
    tendstoInMeasure_stepApprox_ratSpikeFun, not_tendstoStepApprox_ratSpikeFun,
    not_lindeberg_ratSpikeFun⟩

/-- For `ratSpikeFun` the Lindeberg condition in probability holds
(`tendsto_measure_pi_lindebergSum_of_tendstoInMeasure`), in contrast with the condition in
expectation. -/
example : ∀ ε > 0, ∀ δ > 0, Tendsto (fun n => Measure.pi (fun _ : Fin n => spikeUniform)
    {y | δ ≤ ∑ i, {s : ℝ | ε < |s|}.indicator (fun s => s ^ 2)
      (arrayScore ratSpikeFun n i (y i))}) atTop (𝓝 0) :=
  tendsto_measure_pi_lindebergSum_of_tendstoInMeasure measurable_ratSpikeFun memLp_ratSpikeFun
    tendsto_measure_pi_ratSpikeFun_sq tendstoInMeasure_stepApprox_ratSpikeFun

end Counterexample

end EmpiricalProcess
