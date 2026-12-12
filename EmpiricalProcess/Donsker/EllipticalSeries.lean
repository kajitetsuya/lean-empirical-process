/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Elliptical

/-!
# The series representation of the Kolmogorov–Smirnov statistic of an elliptical class

van der Vaart and Wellner (2023), §2.13.2, the display after Theorem 2.13.2 (p. 325): for an
elliptical class `𝓕 = {∑ cᵢ fᵢ : ∑ cᵢ² ≤ 1}`,
`‖𝔾ₙ‖²_𝓕 = sup_{f ∈ 𝓕} (∑ᵢ cᵢ 𝔾ₙ(fᵢ))² = ∑ᵢ 𝔾ₙ(fᵢ)²`
by the Cauchy–Schwarz inequality. (The book writes the class with an orthonormal `ψᵢ` and
weights `bᵢ`, `fᵢ = bᵢ ψᵢ`; the identity needs no orthogonality.) This is the representation
behind Examples 2.13.3–2.13.5.

## Main results

* `summable_empProc_sq`: `∑ᵢ 𝔾ₙ(fᵢ)² < ∞` at every sample, when `∑ᵢ P fᵢ² < ∞` and
  `∑ᵢ fᵢ(x)² < ∞` for every `x`.
* `isGreatest_empProc_sq_ellipticalClass`: **the series representation** (p. 325): at every
  sample `y`, `∑ᵢ 𝔾ₙ(fᵢ)²` is the largest value of `𝔾ₙ(h)²` over the elliptical class (so it is
  `‖𝔾ₙ‖²_𝓕`, and the supremum is attained), under the added hypothesis `∑ᵢ fᵢ(x)² < ∞` for
  every `x` (the book gives it only as a sufficient condition for convergence, p. 325).

## Not formalized

The limit law `∑ bᵢ² Zᵢ²`. The identification of the Cramér–von Mises, Watson and
Anderson–Darling statistics with `‖𝔾ₙ‖²_𝓕` for specific elliptical classes
(Examples 2.13.3–2.13.5) is not in this file: it is in
`EmpiricalProcess.Donsker.EllipticalExamples` (Examples 2.13.3–2.13.4) and
`EmpiricalProcess.Donsker.AndersonDarling` (Example 2.13.5).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- `(Pg)² ≤ P g²` for a probability measure (`Var g ≥ 0`). -/
theorem sq_integral_le_integral_sq {g : 𝒳 → ℝ} (hg : MemLp g 2 P) :
    (∫ x, g x ∂P) ^ 2 ≤ ∫ x, g x ^ 2 ∂P := by
  have h := variance_nonneg g P
  rw [variance_eq_sub hg] at h
  simpa [Pi.pow_apply] using h

/-- `𝔾ₙ(fᵢ)² ≤ 2 ∑ⱼ (fᵢ(yⱼ)² + P fᵢ²)`: summability of `∑ᵢ 𝔾ₙ(fᵢ)²` at a fixed sample. -/
theorem summable_empProc_sq {f : ℕ → 𝒳 → ℝ} (h2 : ∀ i, MemLp (f i) 2 P)
    (hs : Summable fun i => ∫ x, f i x ^ 2 ∂P) (hpt : ∀ x, Summable fun i => f i x ^ 2)
    {n : ℕ} (y : Fin n → 𝒳) : Summable fun i => empProc P (f i) y ^ 2 := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
    ((summable_sum fun j _ => ((hpt (y j)).add hs).mul_left 2) :
      Summable fun i => ∑ j : Fin n, 2 * (f i (y j) ^ 2 + ∫ x, f i x ^ 2 ∂P))
  rw [empProc, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun j : Fin n => f i (y j) - ∫ x, f i x ∂P)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hJ := sq_integral_le_integral_sq (h2 i)
  calc (n : ℝ)⁻¹ * (∑ j, (f i (y j) - ∫ x, f i x ∂P)) ^ 2
      ≤ (n : ℝ)⁻¹ * (n * ∑ j, (f i (y j) - ∫ x, f i x ∂P) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ∑ j, (f i (y j) - ∫ x, f i x ∂P) ^ 2 := by field_simp
    _ ≤ ∑ j : Fin n, 2 * (f i (y j) ^ 2 + ∫ x, f i x ^ 2 ∂P) :=
        Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (f i (y j) + ∫ x, f i x ∂P)]

/-- **The series representation of `‖𝔾ₙ‖²` over an elliptical class** (van der Vaart and
Wellner (2023), p. 325). If `fᵢ ∈ L₂(P)`, `∑ᵢ P fᵢ² < ∞` and `∑ᵢ fᵢ(x)² < ∞` for every `x`, then
at every sample `y`, `∑ᵢ 𝔾ₙ(fᵢ)²` is the greatest value of `𝔾ₙ(h)²` over `h` in the elliptical
class `{∑ cᵢ fᵢ : ∑ cᵢ² ≤ 1}`: `‖𝔾ₙ‖²_𝓕 = ∑ᵢ 𝔾ₙ(fᵢ)²`, with the supremum attained at
`cᵢ ∝ 𝔾ₙ(fᵢ)`. No orthogonality is needed.

**Added hypothesis.** `hpt` (`∑ᵢ fᵢ(x)² < ∞` for every `x`) is not in the book: the book's
class consists of all pointwise convergent series and mentions this condition only as a
sufficient one for convergence (p. 325). Here it is needed for the maximiser `∑ cᵢ fᵢ` with
`cᵢ ∝ 𝔾ₙ(fᵢ)` to converge pointwise, hence to lie in the class, and for `∑ᵢ 𝔾ₙ(fᵢ)² < ∞`. -/
theorem isGreatest_empProc_sq_ellipticalClass {f : ℕ → 𝒳 → ℝ} (h2 : ∀ i, MemLp (f i) 2 P)
    (hs : Summable fun i => ∫ x, f i x ^ 2 ∂P) (hpt : ∀ x, Summable fun i => f i x ^ 2)
    {n : ℕ} (y : Fin n → 𝒳) :
    IsGreatest ((fun h => empProc P h y ^ 2) '' ellipticalClass f)
      (∑' i, empProc P (f i) y ^ 2) := by
  set a : ℕ → ℝ := fun i => empProc P (f i) y with ha
  have hsa : Summable fun i => a i ^ 2 := summable_empProc_sq h2 hs hpt y
  have hS0 : 0 ≤ ∑' i, a i ^ 2 := tsum_nonneg fun i => sq_nonneg _
  constructor
  · -- attained
    rcases hS0.eq_or_lt with h0 | h0
    · refine ⟨0, zero_mem_ellipticalClass f, ?_⟩
      rw [← h0]
      simp [empProc]
    set s := √(∑' i, a i ^ 2) with hs_def
    have hs0 : 0 < s := Real.sqrt_pos.2 h0
    set c : ℕ → ℝ := fun i => a i / s with hc
    have hc2 : (fun i => c i ^ 2) = fun i => a i ^ 2 / s ^ 2 := by
      funext i; rw [hc, div_pow]
    have hcs : Summable fun i => c i ^ 2 := by rw [hc2]; exact hsa.div_const _
    have hc1 : ∑' i, c i ^ 2 = 1 := by
      rw [hc2, tsum_div_const, hs_def, Real.sq_sqrt hS0, div_self h0.ne']
    have habs : ∀ x, Summable fun i => c i * f i x := fun x =>
      Summable.of_norm_bounded ((hcs.add (hpt x)).div_const 2) fun i => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_abs (c i), sq_abs (f i x), sq_nonneg (|c i| - |f i x|)]
    refine ⟨fun x => ∑' i, c i * f i x, ⟨c, hcs, hc1.le, fun x => (habs x).hasSum.tendsto_sum_nat⟩,
      ?_⟩
    have hlim := tendsto_sum_mul_empProc h2 hs hcs (fun x => (habs x).hasSum.tendsto_sum_nat) y
    have hca : Summable fun i => c i * a i := by
      have : (fun i => c i * a i) = fun i => a i ^ 2 / s := by
        funext i; rw [hc]; ring
      rw [this]; exact hsa.div_const _
    have heq := tendsto_nhds_unique hlim hca.hasSum.tendsto_sum_nat
    show empProc P (fun x => ∑' i, c i * f i x) y ^ 2 = ∑' i, a i ^ 2
    rw [heq]
    have : (fun i => c i * a i) = fun i => a i ^ 2 / s := by funext i; rw [hc]; ring
    rw [this, tsum_div_const, div_pow, hs_def, Real.sq_sqrt hS0, sq, mul_div_assoc,
      div_self h0.ne', mul_one]
  · -- upper bound
    rintro _ ⟨h, ⟨c, hc, hc1, hcx⟩, rfl⟩
    have hlim := tendsto_sum_mul_empProc h2 hs hc hcx y
    refine le_of_tendsto ((continuous_pow 2).tendsto _ |>.comp hlim)
      (Eventually.of_forall fun N => ?_)
    calc (∑ i ∈ Finset.range N, c i * a i) ^ 2
        ≤ (∑ i ∈ Finset.range N, c i ^ 2) * ∑ i ∈ Finset.range N, a i ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ 1 * ∑' i, a i ^ 2 :=
          mul_le_mul ((hc.sum_le_tsum _ fun i _ => sq_nonneg _).trans hc1)
            (hsa.sum_le_tsum _ fun i _ => sq_nonneg _)
            (Finset.sum_nonneg fun i _ => sq_nonneg _) zero_le_one
      _ = ∑' i, a i ^ 2 := one_mul _

end EmpiricalProcess
