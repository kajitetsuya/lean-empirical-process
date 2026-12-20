/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Log-concave measures and Borell's lemma

A measure `μ` on a real topological vector space `E` is **log-concave** if
`μ(λA + (1 − λ)B) ≥ μ(A)^λ μ(B)^{1−λ}` for all compact `A, B ⊆ E` and `λ ∈ (0, 1)`
(`IsLogConcaveMeasure`; this is the definition recalled in Chernozhukov, Chetverikov and Kato
(2017), *Ann. Probab.* 45, p. 2316). For finite measures that are inner
regular for compact sets (every finite Borel measure on `ℝᵖ`) the inequality extends to Borel
`A, B`, with any superset of `λA + (1 − λ)B` on the left (`IsLogConcaveMeasure.rpow_mul_rpow_le`).

## Main results

* `IsLogConcaveMeasure.measureReal_compl_smul_le`: **Borell's lemma** (C. Borell (1974), Convex
  measures on locally convex spaces, *Ark. Mat.* 12, 239–252, Lemma 3.1, as cited by
  Chernozhukov, Chetverikov and Kato (2017), p. 2335; the locator in Borell's paper was not
  checked against a copy of it). It is proved here, not assumed. For a log-concave
  probability measure `μ`, a convex symmetric Borel set `K` with `θ = μ(K) > 0` and `t ≥ 1`,
  `μ((tK)ᶜ) ≤ θ ((1 − θ)/θ)^{(t+1)/2}`.
* `IsLogConcaveMeasure.measureReal_lt_abs_le`: the same for the slabs `K = {|f| ≤ a}` of a
  linear functional `f`: `μ(|f| > ta) ≤ θ ((1 − θ)/θ)^{(t+1)/2}`.
* `IsLogConcaveMeasure.integrable_exp_abs_div`: if `a > 0` and `μ(|f| ≤ a) ≥ 24/25`, then
  `E e^{|f|/(4a)} ≤ 3/2` (and the exponential moment is finite). With Chebyshev's inequality this
  gives the `ψ₁`–`L²` comparison of linear functionals of log-concave vectors
  (`EmpiricalProcess.Literature.HighDimLogConcave`).
* `isLogConcaveMeasure_of_measureReal`: a criterion for finite measures in real form.

## Method

Borell's argument: for `λ = 2/(t + 1)`, `λ (tK)ᶜ + (1 − λ)K ⊆ Kᶜ` by convexity and symmetry, so
`1 − θ ≥ μ((tK)ᶜ)^λ θ^{1−λ}`. The exponential moment is bounded by summing the tails over the
grid `ka`: `e^{|y|/(4a)} ≤ e^{1/4} + ∑_{k ≥ 1} e^{(k+1)/4} 1{|y| > ka}`.

## Conventions

* Compact sets only enter the definition, so that `λA + (1 − λ)B` is compact, hence Borel in a
  Hausdorff space; this is the weakest form of the hypothesis. The extension to Borel sets
  bounds the measure of every superset of `λA + (1 − λ)B`, measurable or not.
* The measure is not assumed to have a density; degenerate measures (e.g. Dirac measures, or
  laws supported on a subspace) are allowed.
-/

namespace EmpiricalProcess
namespace LogConcave

open MeasureTheory Set Filter Real
open scoped ENNReal Pointwise Topology

section Def

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [MeasurableSpace E]

/-- **Log-concave measure**: `μ(λA + (1 − λ)B) ≥ μ(A)^λ μ(B)^{1−λ}` for all compact `A, B` and
`0 < λ < 1` (the definition recalled in Chernozhukov, Chetverikov and Kato (2017), p. 2316). -/
def IsLogConcaveMeasure (μ : Measure E) : Prop :=
  ∀ ⦃A B : Set E⦄, IsCompact A → IsCompact B → ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
    μ A ^ lam * μ B ^ (1 - lam) ≤ μ (lam • A + (1 - lam) • B)

/-- **A homogeneity argument.** If `a^λ b^{1−λ} ≤ M` whenever `0 < a < α` and `0 < b < β`, then
`α^λ β^{1−λ} ≤ M` (for `α, β ≥ 0`, `M ≥ 0`, `0 < λ < 1`). -/
theorem rpow_mul_rpow_le_of_forall_lt {α β M lam : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hl0 : 0 < lam) (hl1 : lam < 1)
    (h : ∀ a b, 0 < a → a < α → 0 < b → b < β → a ^ lam * b ^ (1 - lam) ≤ M) :
    α ^ lam * β ^ (1 - lam) ≤ M := by
  rcases hα.eq_or_lt with hα0 | hα0
  · rw [← hα0, Real.zero_rpow hl0.ne', zero_mul]; exact hM
  rcases hβ.eq_or_lt with hβ0 | hβ0
  · rw [← hβ0, Real.zero_rpow (by linarith), mul_zero]; exact hM
  set F := α ^ lam * β ^ (1 - lam)
  have hF : 0 < F := mul_pos (Real.rpow_pos_of_pos hα0 _) (Real.rpow_pos_of_pos hβ0 _)
  have hs : ∀ s, 0 < s → s < 1 → s * F ≤ M := fun s hs0 hs1 => by
    have e : (s * α) ^ lam * (s * β) ^ (1 - lam) = s * F := by
      rw [Real.mul_rpow hs0.le hα, Real.mul_rpow hs0.le hβ]
      have : s ^ lam * s ^ (1 - lam) = s := by
        rw [← Real.rpow_add hs0, add_sub_cancel, Real.rpow_one]
      calc s ^ lam * α ^ lam * (s ^ (1 - lam) * β ^ (1 - lam))
          = (s ^ lam * s ^ (1 - lam)) * F := by ring
        _ = s * F := by rw [this]
    rw [← e]
    exact h _ _ (mul_pos hs0 hα0) (by nlinarith) (mul_pos hs0 hβ0) (by nlinarith)
  by_contra hlt
  push Not at hlt
  have h1 := hs ((M / F + 1) / 2) (by positivity) (by
    have : M / F < 1 := (div_lt_one hF).2 hlt
    linarith)
  have e : (M / F + 1) / 2 * F = (M + F) / 2 := by field_simp
  rw [e] at h1
  linarith

/-- **Criterion in real form.** A finite measure is log-concave if
`μ(A)^λ μ(B)^{1−λ} ≤ μ(λA + (1 − λ)B)` (real values) for compact `A, B`. -/
theorem isLogConcaveMeasure_of_measureReal {μ : Measure E} [IsFiniteMeasure μ]
    (h : ∀ ⦃A B : Set E⦄, IsCompact A → IsCompact B → ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
      μ.real A ^ lam * μ.real B ^ (1 - lam) ≤ μ.real (lam • A + (1 - lam) • B)) :
    IsLogConcaveMeasure μ := by
  intro A B hA hB lam hl0 hl1
  have h' := h hA hB hl0 hl1
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A), ← ENNReal.ofReal_toReal (measure_ne_top μ B),
    ← ENNReal.ofReal_toReal (measure_ne_top μ (lam • A + (1 - lam) • B)),
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hl0.le,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h'

/-- The defining inequality in real form, with any superset of `λA + (1 − λ)B`. -/
theorem IsLogConcaveMeasure.measureReal_le {μ : Measure E} [IsFiniteMeasure μ]
    (h : IsLogConcaveMeasure μ) {A B S : Set E} (hA : IsCompact A) (hB : IsCompact B)
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hS : lam • A + (1 - lam) • B ⊆ S) :
    μ.real A ^ lam * μ.real B ^ (1 - lam) ≤ μ.real S := by
  have h1 := (h hA hB hl0 hl1).trans (measure_mono hS)
  have h2 := ENNReal.toReal_mono (measure_ne_top μ S) h1
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h2

/-- **Extension to Borel sets.** For a finite log-concave measure that is inner regular for
compact sets (e.g. every finite Borel measure on `ℝᵖ`), Borel `A, B`, `0 < λ < 1` and any set
`S ⊇ λA + (1 − λ)B`: `μ(A)^λ μ(B)^{1−λ} ≤ μ(S)` (`S` need not be measurable). -/
theorem IsLogConcaveMeasure.rpow_mul_rpow_le {μ : Measure E} [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] (h : IsLogConcaveMeasure μ) {A B S : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hS : lam • A + (1 - lam) • B ⊆ S) :
    μ.real A ^ lam * μ.real B ^ (1 - lam) ≤ μ.real S := by
  have hcpt : ∀ {T : Set E}, MeasurableSet T → ∀ q, q < μ.real T →
      ∃ K ⊆ T, IsCompact K ∧ q < μ.real K := by
    intro T hT q hq
    obtain ⟨K, hKT, hKc, hKm⟩ := hT.exists_isCompact_lt_add (measure_ne_top μ T)
      (ENNReal.ofReal_pos.2 (sub_pos.2 hq)).ne'
    refine ⟨K, hKT, hKc, ?_⟩
    have := ENNReal.toReal_strict_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top μ K,
      ENNReal.ofReal_ne_top⟩) hKm
    rw [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_pos.2 hq).le] at this
    change μ.real T < μ.real K + (μ.real T - q) at this
    linarith
  refine rpow_mul_rpow_le_of_forall_lt measureReal_nonneg measureReal_nonneg measureReal_nonneg
    hl0 hl1 fun a b ha haA hb hbB => ?_
  obtain ⟨C, hCA, hCc, hCm⟩ := hcpt hA a haA
  obtain ⟨D, hDB, hDc, hDm⟩ := hcpt hB b hbB
  have hsub : lam • C + (1 - lam) • D ⊆ S :=
    (Set.add_subset_add (Set.smul_set_mono hCA) (Set.smul_set_mono hDB)).trans hS
  calc a ^ lam * b ^ (1 - lam) ≤ μ.real C ^ lam * μ.real D ^ (1 - lam) :=
        mul_le_mul (Real.rpow_le_rpow ha.le hCm.le hl0.le)
          (Real.rpow_le_rpow hb.le hDm.le (by linarith)) (Real.rpow_nonneg hb.le _)
          (Real.rpow_nonneg measureReal_nonneg _)
    _ ≤ μ.real S := h.measureReal_le hCc hDc hl0 hl1 hsub

end Def

/-! ### Borell's lemma -/

section Borell

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [MeasurableSpace E]

omit [TopologicalSpace E] [MeasurableSpace E] in
/-- The containment of Borell's argument: for convex symmetric `K`, `t > 1` and
`λ = 2/(t + 1)`, `λ (tK)ᶜ + (1 − λ)K ⊆ Kᶜ`. -/
private lemma smul_compl_smul_add_smul_subset_compl {K : Set E} (hKc : Convex ℝ K)
    (hKs : ∀ x ∈ K, -x ∈ K) {t : ℝ} (ht : 1 < t) :
    (2 / (t + 1)) • (t • K)ᶜ + (1 - 2 / (t + 1)) • K ⊆ Kᶜ := by
  rintro _ ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩ hx
  apply hy
  have ht0 : 0 < t := by linarith
  have hw : ((t + 1) / (2 * t)) • ((2 / (t + 1)) • y + (1 - 2 / (t + 1)) • z)
      + ((t - 1) / (2 * t)) • (-z) ∈ K :=
    hKc hx (hKs z hz) (by positivity) (div_nonneg (by linarith) (by positivity))
      (by field_simp; ring)
  refine ⟨_, hw, ?_⟩
  simp only [smul_add, smul_smul, smul_neg]
  have e1 : t * ((t + 1) / (2 * t) * (2 / (t + 1))) = 1 := by field_simp
  have e2 : t * ((t + 1) / (2 * t) * (1 - 2 / (t + 1))) = t * ((t - 1) / (2 * t)) := by
    field_simp; ring
  rw [e1, e2, one_smul, add_neg_cancel_right]

/-- **Borell's lemma** (Borell (1974), Lemma 3.1). Let `μ` be a log-concave probability measure,
inner regular for compact sets, `K` a convex symmetric Borel set with `θ = μ(K) > 0`, and
`t ≥ 1` with `tK` Borel. Then `μ((tK)ᶜ) ≤ θ ((1 − θ)/θ)^{(t+1)/2}`. -/
theorem IsLogConcaveMeasure.measureReal_compl_smul_le {μ : Measure E} [IsProbabilityMeasure μ]
    [μ.InnerRegularCompactLTTop] (h : IsLogConcaveMeasure μ) {K : Set E}
    (hKc : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K) (hK : MeasurableSet K) {t : ℝ} (ht : 1 ≤ t)
    (htK : MeasurableSet (t • K)) (hθ : 0 < μ.real K) :
    μ.real (t • K)ᶜ ≤ μ.real K * ((1 - μ.real K) / μ.real K) ^ ((t + 1) / 2) := by
  set θ := μ.real K with hθdef
  have hθ1 : θ ≤ 1 := measureReal_le_one
  have hc : μ.real Kᶜ = 1 - θ := probReal_compl_eq_one_sub hK
  rcases ht.eq_or_lt with rfl | ht1
  · rw [one_smul, hc, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one]
    apply le_of_eq
    field_simp
  set lam := 2 / (t + 1) with hlam
  have hl0 : 0 < lam := by positivity
  have hl1 : lam < 1 := by rw [hlam, div_lt_one (by linarith)]; linarith
  set β := μ.real (t • K)ᶜ
  have hβ : 0 ≤ β := measureReal_nonneg
  have key : β ^ lam * θ ^ (1 - lam) ≤ 1 - θ := by
    rw [← hc]
    exact h.rpow_mul_rpow_le htK.compl hK hl0 hl1
      (smul_compl_smul_add_smul_subset_compl hKc hKs ht1)
  set q := (t + 1) / 2 with hq
  have hq0 : 0 < q := by positivity
  have hlq : lam * q = 1 := by rw [hlam, hq]; field_simp
  have hθp : 0 < θ ^ (1 - lam) := Real.rpow_pos_of_pos hθ _
  have key' : β ^ lam ≤ (1 - θ) / θ ^ (1 - lam) := by rw [le_div_iff₀ hθp]; exact key
  have hβe : β = (β ^ lam) ^ q := by
    rw [← Real.rpow_mul hβ, hlq, Real.rpow_one]
  have h1θ : 0 ≤ 1 - θ := by linarith
  calc β = (β ^ lam) ^ q := hβe
    _ ≤ ((1 - θ) / θ ^ (1 - lam)) ^ q :=
        Real.rpow_le_rpow (Real.rpow_nonneg hβ _) key' hq0.le
    _ = θ * ((1 - θ) / θ) ^ q := by
        rw [Real.div_rpow h1θ hθp.le, Real.div_rpow h1θ hθ.le, ← Real.rpow_mul hθ.le]
        have e : (1 - lam) * q = q - 1 := by
          rw [sub_mul, one_mul, hlq]
        rw [e, Real.rpow_sub_one hθ.ne']
        field_simp

/-- **Borell's lemma for slabs.** For a log-concave probability measure `μ` (inner regular for
compact sets), a measurable linear functional `f`, a real `a` with `θ = μ(|f| ≤ a) > 0` and
`t ≥ 1`: `μ(|f| > ta) ≤ θ ((1 − θ)/θ)^{(t+1)/2}`. -/
theorem IsLogConcaveMeasure.measureReal_lt_abs_le {μ : Measure E} [IsProbabilityMeasure μ]
    [μ.InnerRegularCompactLTTop] (h : IsLogConcaveMeasure μ) (f : E →ₗ[ℝ] ℝ) (hf : Measurable f)
    (a : ℝ) {t : ℝ} (ht : 1 ≤ t) (hθ : 0 < μ.real {x | |f x| ≤ a}) :
    μ.real {x | t * a < |f x|} ≤ μ.real {x | |f x| ≤ a}
      * ((1 - μ.real {x | |f x| ≤ a}) / μ.real {x | |f x| ≤ a}) ^ ((t + 1) / 2) := by
  set K := {x | |f x| ≤ a}
  have ht0 : 0 < t := by linarith
  have hmeas : ∀ r : ℝ, MeasurableSet {x | |f x| ≤ r} := fun r =>
    measurableSet_le (continuous_abs.measurable.comp hf) measurable_const
  have htK : t • K = {x | |f x| ≤ t * a} := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht0.ne']
    simp only [K, mem_ofPred_eq, map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht0]
    rw [inv_mul_le_iff₀ ht0]
  have hcompl : (t • K)ᶜ = {x | t * a < |f x|} := by
    rw [htK]; ext x; simp
  have hKc : Convex ℝ K := by
    intro x hx y hy p q hp hq hpq
    simp only [K, mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    calc |p * f x + q * f y| ≤ |p * f x| + |q * f y| := abs_add_le _ _
      _ = p * |f x| + q * |f y| := by rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
      _ ≤ p * a + q * a := by gcongr
      _ = a := by rw [← add_mul, hpq, one_mul]
  have hKs : ∀ x ∈ K, -x ∈ K := fun x hx => by
    simpa only [K, mem_ofPred_eq, map_neg, abs_neg] using hx
  have := h.measureReal_compl_smul_le hKc hKs (hmeas a) ht (by rw [htK]; exact hmeas _) hθ
  rwa [hcompl] at this

end Borell

/-! ### Exponential moments from geometric tails -/

section ExpMoment

/-- `e^{1/4} ≤ 4/3`. -/
private lemma exp_quarter_le : rexp (1 / 4) ≤ 4 / 3 := by
  have h4 : rexp (1 / 4) ^ 4 = rexp 1 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have he : rexp 1 ≤ (4 / 3) ^ 4 := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  rw [← h4] at he
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).1 he

/-- The grid bound `e^{y/(4a)} ≤ e^{1/4} + ∑ₖ e^{(k+2)/4} 1{y > (k + 1)a}` for `y ≥ 0`, `a > 0`. -/
private lemma ofReal_exp_le_tsum {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    ENNReal.ofReal (rexp (y / (4 * a))) ≤ ENNReal.ofReal (rexp (1 / 4)) +
      ∑' k : ℕ, {r : ℝ | ((k : ℝ) + 1) * a < r}.indicator
        (fun _ => ENNReal.ofReal (rexp (((k : ℝ) + 2) / 4))) y := by
  by_cases hya : y ≤ a
  · refine le_add_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  push Not at hya
  set m := ⌈y / a⌉₊ with hm
  have hle : y / a ≤ m := Nat.le_ceil _
  have hlt : (m : ℝ) < y / a + 1 := Nat.ceil_lt_add_one (div_nonneg hy ha.le)
  have h1 : 1 < y / a := by rw [lt_div_iff₀ ha]; linarith
  have hm2 : 2 ≤ m := by
    have : (1 : ℝ) < m := h1.trans_le hle
    exact_mod_cast (show (1 : ℕ) < m by exact_mod_cast this)
  set k := m - 2 with hk
  have hkm : (k : ℝ) + 2 = m := by
    rw [hk, Nat.cast_sub hm2]; push_cast; ring
  refine le_add_left (le_trans ?_ (ENNReal.le_tsum k))
  have hmem : y ∈ {r : ℝ | ((k : ℝ) + 1) * a < r} := by
    show ((k : ℝ) + 1) * a < y
    have : (k : ℝ) + 1 = m - 1 := by linarith
    rw [this]
    have := (lt_div_iff₀ ha).1 (show (m : ℝ) - 1 < y / a by linarith)
    linarith
  rw [Set.indicator_of_mem hmem]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [hkm, div_le_div_iff₀ (by positivity) (by norm_num)]
  have := (div_le_iff₀ ha).1 hle
  nlinarith

/-- **Exponential moment from geometric tails.** If `g` is measurable on a probability space,
`a > 0` and `P(|g| > (k + 1)a) ≤ (1/4)^{k+2}` for all `k ∈ ℕ`, then `e^{|g|/(4a)}` is integrable
and `E e^{|g|/(4a)} ≤ 3/2`. -/
private theorem integrable_exp_abs_div_of_tail {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg : Measurable g) {a : ℝ} (ha : 0 < a)
    (htail : ∀ k : ℕ, ν.real {x | ((k : ℝ) + 1) * a < |g x|} ≤ (1 / 4) ^ (k + 2)) :
    Integrable (fun x => rexp (|g x| / (4 * a))) ν ∧
      ∫ x, rexp (|g x| / (4 * a)) ∂ν ≤ 3 / 2 := by
  have hgm : Measurable fun x => |g x| := continuous_abs.measurable.comp hg
  have hS : ∀ k : ℕ, MeasurableSet {x | ((k : ℝ) + 1) * a < |g x|} := fun k =>
    measurableSet_lt measurable_const hgm
  have hpt : ∀ x, ENNReal.ofReal (rexp (|g x| / (4 * a))) ≤ ENNReal.ofReal (rexp (1 / 4)) +
      ∑' k : ℕ, {x | ((k : ℝ) + 1) * a < |g x|}.indicator
        (fun _ => ENNReal.ofReal (rexp (((k : ℝ) + 2) / 4))) x := fun x => by
    have := ofReal_exp_le_tsum ha (abs_nonneg (g x))
    simpa only [Set.indicator, mem_ofPred_eq] using this
  have hterm : ∀ k : ℕ, ENNReal.ofReal (rexp (((k : ℝ) + 2) / 4))
      * ν {x | ((k : ℝ) + 1) * a < |g x|} ≤ ENNReal.ofReal ((1 / 3) ^ (k + 2)) := fun k => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : rexp (((k : ℝ) + 2) / 4) = rexp (1 / 4) ^ (k + 2) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [he]
    calc rexp (1 / 4) ^ (k + 2) * (ν {x | ((k : ℝ) + 1) * a < |g x|}).toReal
        ≤ rexp (1 / 4) ^ (k + 2) * (1 / 4) ^ (k + 2) :=
          mul_le_mul_of_nonneg_left (htail k) (pow_nonneg (Real.exp_pos _).le _)
      _ = (rexp (1 / 4) * (1 / 4)) ^ (k + 2) := (mul_pow _ _ _).symm
      _ ≤ (1 / 3) ^ (k + 2) := pow_le_pow_left₀ (by positivity) (by
          have := exp_quarter_le; linarith) _
  have hgeom : ∑' k : ℕ, ((1 : ℝ) / 3) ^ (k + 2) = 1 / 6 := by
    simp_rw [pow_add]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hsum : Summable fun k : ℕ => ((1 : ℝ) / 3) ^ (k + 2) := by
    simp_rw [pow_add]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hlint : ∫⁻ x, ENNReal.ofReal (rexp (|g x| / (4 * a))) ∂ν ≤ ENNReal.ofReal (3 / 2) := by
    calc ∫⁻ x, ENNReal.ofReal (rexp (|g x| / (4 * a))) ∂ν
        ≤ ∫⁻ x, (ENNReal.ofReal (rexp (1 / 4)) + ∑' k : ℕ,
            {x | ((k : ℝ) + 1) * a < |g x|}.indicator
              (fun _ => ENNReal.ofReal (rexp (((k : ℝ) + 2) / 4))) x) ∂ν := lintegral_mono hpt
      _ = ENNReal.ofReal (rexp (1 / 4)) + ∑' k : ℕ, ENNReal.ofReal (rexp (((k : ℝ) + 2) / 4))
            * ν {x | ((k : ℝ) + 1) * a < |g x|} := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun k => (measurable_const.indicator (hS k)).aemeasurable]
          simp_rw [lintegral_indicator_const (hS _)]
      _ ≤ ENNReal.ofReal (4 / 3) + ENNReal.ofReal (1 / 6) := by
          gcongr
          · exact exp_quarter_le
          · rw [← hgeom, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
            exact ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (3 / 2) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hm : Measurable fun x => rexp (|g x| / (4 * a)) :=
    Real.measurable_exp.comp (hgm.div_const _)
  have hnn : 0 ≤ᵐ[ν] fun x => rexp (|g x| / (4 * a)) := ae_of_all _ fun x => (Real.exp_pos _).le
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2
    (hlint.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hlint

end ExpMoment

/-! ### Exponential moments of linear functionals of log-concave measures -/

section LinearFunctional

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [MeasurableSpace E]

/-- **`ψ₁` bound for linear functionals of a log-concave measure.** Let `μ` be a log-concave
probability measure (inner regular for compact sets), `f` a measurable linear functional and
`a > 0` with `μ(|f| ≤ a) ≥ 24/25`. Then `e^{|f|/(4a)}` is `μ`-integrable and
`∫ e^{|f|/(4a)} dμ ≤ 3/2`. -/
theorem IsLogConcaveMeasure.integrable_exp_abs_div {μ : Measure E} [IsProbabilityMeasure μ]
    [μ.InnerRegularCompactLTTop] (h : IsLogConcaveMeasure μ) (f : E →ₗ[ℝ] ℝ) (hf : Measurable f)
    {a : ℝ} (ha : 0 < a) (hθ : 24 / 25 ≤ μ.real {x | |f x| ≤ a}) :
    Integrable (fun x => rexp (|f x| / (4 * a))) μ ∧ ∫ x, rexp (|f x| / (4 * a)) ∂μ ≤ 3 / 2 := by
  refine integrable_exp_abs_div_of_tail hf ha fun k => ?_
  set θ := μ.real {x | |f x| ≤ a}
  have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) hθ
  have hθ1 : θ ≤ 1 := measureReal_le_one
  have hb := h.measureReal_lt_abs_le f hf a (t := (k : ℝ) + 1) (by
    have := Nat.cast_nonneg (α := ℝ) k; linarith) hθ0
  set r := (1 - θ) / θ
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hθ0.le
  have hr : r ≤ (1 / 4) ^ 2 := by
    rw [div_le_iff₀ hθ0]; nlinarith
  have he : ((k : ℝ) + 1 + 1) / 2 = ((k + 2 : ℕ) : ℝ) * (1 / 2) := by push_cast; ring
  calc μ.real {x | ((k : ℝ) + 1) * a < |f x|} ≤ θ * r ^ (((k : ℝ) + 1 + 1) / 2) := hb
    _ ≤ 1 * ((1 / 4 : ℝ) ^ 2) ^ (((k : ℝ) + 1 + 1) / 2) :=
        mul_le_mul hθ1 (Real.rpow_le_rpow hr0 hr (by positivity))
          (Real.rpow_nonneg hr0 _) zero_le_one
    _ = (1 / 4) ^ (k + 2) := by
        rw [one_mul, he, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast]
        congr 1
        push_cast; ring

end LinearFunctional

end LogConcave
end EmpiricalProcess
