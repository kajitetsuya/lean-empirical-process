/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.Inequality
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Logic.Function.DependsOn
import Mathlib.Algebra.Order.Chebyshev

/-!
# Rademacher averages along a sample: the limsup and the expected supremum

Let `X₀, X₁, …` be i.i.d. with values in `𝒳`, let `𝓗` be a countable class of measurable
functions with measurable envelope `F` (`|h| ≤ F` for `h ∈ 𝓗`), and let
`U_k = E_e sup_{h ∈ 𝓗} |k^{-1/2} ∑_{i < k} eᵢ h(Xᵢ)|` be the Rademacher average of the first
`k` observations, the expectation being over independent uniform signs `e` (`radSup`). For
Rademacher multipliers this file proves the two assertions of van der Vaart and Wellner (2023),
Corollary 2.9.9 (p. 274), by the route of Problems 2.9.7–2.9.8 (pp. 277–279), with this
library's explicit constants:

* `ae_limsup_radSup_le`: if `E F(X₀)² < ∞`, then almost surely
  `limsup_k U_k ≤ 3 limsup_k E U_k` (the constant `3` improves the `6√2` of the first display
  of Corollary 2.9.9, so that display follows for Rademacher multipliers);
* `lintegral_iSup_radSup_le`: `E sup_k U_k ≤ 12 sup_k E U_k + 17 (E F(X₀)²)^{1/2}` (the book's
  constant `C` is an unspecified universal constant).

## Proof

Write `S_N = √N U_N = E_e ‖∑_{i < N} eᵢ δ_{Xᵢ}‖_𝓗` (`radAvg`).

1. *Contraction.* Dropping positions does not increase the Rademacher average, by Jensen's
   inequality over the dropped signs (`radAvg_mono`). In particular `S_N` is nondecreasing in
   `N`, and `U_k ≤ √2 U_{2^{m+1}}` for `2^m ≤ k < 2^{m+1}` (`radSup_le_sqrt_two_mul`), so it
   suffices to consider the dyadic sizes `N = 2^m`.
2. *Truncation.* Let `S̃` be `S_N` with the terms `F(Xᵢ) > τ` removed, where `τ = t 2^{m/2}`.
   Then `S̃ = S_N` unless some `F(Xᵢ) > τ`, `i < N`, and `∑_m 2^m P(F(X₀) > t 2^{m/2}) ≤
   2 E F(X₀)² / t²` (`tsum_ite_two_pow_le`).
3. *Squaring the tail.* Every term of `S̃` is at most `τ`; splitting the sum at the first index at
   which the partial average exceeds `s` and using independence of the two blocks gives
   `P(S̃ > 2s + τ) ≤ P(S̃ > s)²` (`measure_radTr_gt_le_sq`).
4. *Variance.* The leave-one-out differences `Cᵢ = S̃ - S̃^{(i)}` satisfy
   `0 ≤ Cᵢ ≤ F(Xᵢ) 1{F(Xᵢ) ≤ τ}` and `∑ᵢ Cᵢ ≤ S̃` (the triangle inequality; a pointwise form
   of Problem 2.9.9, p. 279). The Efron–Stein inequality `Var S̃ ≤ ∑ᵢ E Cᵢ²` (`efronStein`),
   `(E Cᵢ²)² ≤ E Cᵢ³ E Cᵢ` and the Cauchy–Schwarz inequality over `i` give
   `(Var S̃)² ≤ N E[F(X₀)³ 1{F(X₀) ≤ τ}] E S_N`. With Chebyshev's inequality and step 3,
   `P(S̃ > 2 E S_N + 3τ) ≤ N E[F(X₀)³ 1{F(X₀) ≤ τ}] E S_N / τ⁴` (`measure_lt_sRad_le`).
5. *Summation.* Since `∑_m 2^{-m/2} F³ 1{F ≤ t 2^{m/2}} ≤ 4 t F²` (`tsum_ite_div_dyRoot_le`),
   `∑_m P(U_{2^m} > 2 E U_{2^m} + 3t) ≤ (2/t² + 4B/t³) E F(X₀)²` whenever `E U_{2^m} ≤ B` for
   all `m` (`tsum_measure_dyEvent_le`; compare Problem 2.9.8, pp. 278–279). The Borel–Cantelli
   lemma then gives the limsup bound, and a discrete layer-cake formula (`le_add_tsum_ite`)
   gives the bound for the supremum.

## Implementation notes

The Rademacher averages are finite uniform averages over `e : Fin N → Bool` (`unifAvg`) and the
suprema over `𝓗` are taken in `ℝ≥0∞` (`supAbs`); with `𝓗` countable all quantities are
measurable. The sample is the map `ω ↦ (i ↦ Xᵢ ω)` into `ℕ → 𝒳`, and independence is used only
through functions of the sample that depend on disjoint finite sets of coordinates
(`indepFun_of_dependsOn`). `radSup` agrees with the average of
`sup_{h ∈ 𝓗} |k^{-1/2} ∑_{i < k} eᵢ h(yᵢ)|` over all `2^k` sign vectors; for `k = 0` it is `0`.
In place of the isoperimetric inequality of Lemma 2.9.8, the concentration step uses the
Efron–Stein inequality, which is proved here by integrating out one coordinate at a time.
The constants `3 ≥ 2√2`, `12 ≥ 8√2` and `17 ≥ 12√2` are this library's; the book states
`6√2` in the first assertion and an unspecified universal constant in the second.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

variable {𝒳 : Type*}

/-! ### Rademacher averages of a finite sample -/

/-- The Rademacher average `E_e sup_{h ∈ 𝓗} |k^{-1/2} ∑_{i < k} eᵢ h(yᵢ)|` of `y : Fin k → 𝒳`. -/
noncomputable def radSup (𝓗 : Set (𝒳 → ℝ)) {k : ℕ} (y : Fin k → 𝒳) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ k)⁻¹ * ∑ e : Fin k → Bool,
    ⨆ h ∈ 𝓗, ENNReal.ofReal |(√(k : ℝ))⁻¹ * ∑ i, boolSign (e i) * h (y i)|

/-- The unnormalized Rademacher average `E_e ‖∑_{i ∈ A} eᵢ δ_{xᵢ}‖_𝓗` over the positions
`A ⊆ {0, …, N - 1}`, with signs `e : Fin N → Bool`. -/
noncomputable def radAvg (𝓗 : Set (𝒳 → ℝ)) (N : ℕ) (A : Finset (Fin N)) (x : ℕ → 𝒳) : ℝ≥0∞ :=
  unifAvg fun e : Fin N → Bool => supAbs 𝓗 fun h => ∑ i ∈ A, boolSign (e i) * h (x i)

variable {𝓗 : Set (𝒳 → ℝ)} {N : ℕ}

/-- The uniform average is invariant under a bijection of finite sets. -/
theorem unifAvg_comp_equiv {W V : Type*} [Fintype W] [Fintype V] (σ : W ≃ V) (f : V → ℝ≥0∞) :
    unifAvg (fun w => f (σ w)) = unifAvg f := by
  simp only [unifAvg, Fintype.card_congr σ, Equiv.sum_comp σ f]

/-- Dropping one position does not increase the Rademacher average (Jensen over that sign). -/
theorem radAvg_erase_le (A : Finset (Fin N)) (j : Fin N) (x : ℕ → 𝒳) :
    radAvg 𝓗 N (A.erase j) x ≤ radAvg 𝓗 N A x := by
  by_cases hj : j ∈ A
  · have := unifAvg_supAbs_le_flip (𝓗 := 𝓗) j
      (fun e h => ∑ i ∈ A.erase j, boolSign (e i) * h (x i)) (fun _ h => h (x j)) ?_ (fun _ => rfl)
    · refine this.trans (le_of_eq ?_)
      refine congrArg unifAvg (funext fun e => congrArg (supAbs 𝓗) (funext fun h => ?_))
      rw [← Finset.add_sum_erase A _ hj]
    · intro e
      funext h
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [flipAt_of_ne (Finset.ne_of_mem_erase hi)]
  · rw [Finset.erase_eq_of_notMem hj]

/-- **Contraction**: the Rademacher average is monotone in the set of positions. -/
theorem radAvg_mono {A B : Finset (Fin N)} (hAB : A ⊆ B) (x : ℕ → 𝒳) :
    radAvg 𝓗 N A x ≤ radAvg 𝓗 N B x := by
  classical
  have key : ∀ C : Finset (Fin N), radAvg 𝓗 N A x ≤ radAvg 𝓗 N (A ∪ C) x := by
    intro C
    induction C using Finset.induction_on with
    | empty => simp
    | insert c C hc ih =>
      refine ih.trans ?_
      rw [Finset.union_insert]
      by_cases hc' : c ∈ A ∪ C
      · rw [Finset.insert_eq_of_mem hc']
      · calc radAvg 𝓗 N (A ∪ C) x = radAvg 𝓗 N ((insert c (A ∪ C)).erase c) x := by
              rw [Finset.erase_insert hc']
          _ ≤ _ := radAvg_erase_le _ _ _
  simpa [Finset.union_sdiff_of_subset hAB] using key (B \ A)

/-- Subadditivity over a disjoint union of positions. -/
theorem radAvg_union_le {A B : Finset (Fin N)} (hAB : Disjoint A B) (x : ℕ → 𝒳) :
    radAvg 𝓗 N (A ∪ B) x ≤ radAvg 𝓗 N A x + radAvg 𝓗 N B x := by
  rw [radAvg, radAvg, radAvg, ← unifAvg_add]
  refine unifAvg_mono fun e => ?_
  simp only [Finset.sum_union hAB]
  exact supAbs_add_le _ _

/-- A single position contributes at most `‖δ_{xᵢ}‖_𝓗`. -/
theorem radAvg_singleton_le (i : Fin N) (x : ℕ → 𝒳) :
    radAvg 𝓗 N {i} x ≤ supAbs 𝓗 fun h => h (x i) := by
  have hne : Nonempty (Fin N → Bool) := ⟨fun _ => true⟩
  calc radAvg 𝓗 N {i} x ≤ unifAvg fun _ : Fin N → Bool => supAbs 𝓗 fun h => h (x i) := by
        refine unifAvg_mono fun e => supAbs_mono fun h _ => ?_
        rw [Finset.sum_singleton, abs_mul, abs_boolSign, one_mul]
    _ = _ := unifAvg_const _

/-- The Rademacher average over the empty set of positions vanishes. -/
@[simp] theorem radAvg_empty (x : ℕ → 𝒳) : radAvg 𝓗 N ∅ x = 0 := by
  simp [radAvg, supAbs, unifAvg]

/-- The leave-one-out inequality `(#A - 1) R(A) ≤ ∑_{i ∈ A} R(A ∖ {i})` (triangle inequality
for the sum over `i` of the leave-one-out sums). -/
theorem card_sub_one_mul_radAvg_le (A : Finset (Fin N)) (x : ℕ → 𝒳) :
    ((A.card - 1 : ℕ) : ℝ≥0∞) * radAvg 𝓗 N A x ≤ ∑ i ∈ A, radAvg 𝓗 N (A.erase i) x := by
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · simp [h0]
  have hc : (0 : ℝ) ≤ (A.card : ℝ) - 1 := by
    have : (1 : ℝ) ≤ A.card := by exact_mod_cast hpos
    linarith
  have hcast : ((A.card - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal |(A.card : ℝ) - 1| := by
    rw [abs_of_nonneg hc, ← ENNReal.ofReal_natCast, Nat.cast_sub hpos, Nat.cast_one]
  simp only [radAvg]
  rw [hcast, ← unifAvg_const_mul, ← unifAvg_sum]
  refine unifAvg_mono fun e => ?_
  rw [← supAbs_const_mul]
  refine le_trans (le_of_eq ?_) (supAbs_sum_le _ _)
  congr 1
  funext h
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_erase_eq_sub (f := fun j =>
    boolSign (e j) * h (x j)) hi, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- `R(A)` depends on the sample only through the positions in `A`. -/
theorem radAvg_dependsOn (A : Finset (Fin N)) :
    DependsOn (radAvg 𝓗 N A) ((fun i : Fin N => (i : ℕ)) '' (A : Set (Fin N))) := by
  intro x y hxy
  refine congrArg unifAvg (funext fun e => congrArg (supAbs 𝓗) (funext fun h => ?_))
  exact Finset.sum_congr rfl fun i hi => by rw [hxy i ⟨i, hi, rfl⟩]

/-- Adding a position that carries no data: averaging over a dummy last sign. -/
theorem radAvg_map_castSucc (A : Finset (Fin N)) (x : ℕ → 𝒳) :
    radAvg 𝓗 (N + 1) (A.map Fin.castSuccEmb) x = radAvg 𝓗 N A x := by
  have hne : Nonempty Bool := ⟨true⟩
  let G : (Fin N → Bool) → ℝ≥0∞ := fun e => supAbs 𝓗 fun h => ∑ i ∈ A, boolSign (e i) * h (x i)
  have h1 : radAvg 𝓗 (N + 1) (A.map Fin.castSuccEmb) x =
      unifAvg fun e => G (Fin.init (α := fun _ => Bool) e) := by
    simp only [radAvg, Finset.sum_map, G]
    rfl
  rw [h1, ← unifAvg_comp_equiv (Fin.snocEquiv fun _ => Bool), unifAvg_prod]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.init_snoc]
  rw [unifAvg_const]
  rfl

/-- The unnormalized Rademacher average `√N · U_N` is nondecreasing in the sample size. -/
theorem radAvg_univ_le_succ (x : ℕ → 𝒳) :
    radAvg 𝓗 N Finset.univ x ≤ radAvg 𝓗 (N + 1) Finset.univ x := by
  rw [← radAvg_map_castSucc]
  exact radAvg_mono (Finset.subset_univ _) x

/-- Monotonicity of `N ↦ √N · U_N`. -/
theorem radAvg_univ_mono (x : ℕ → 𝒳) : Monotone fun N => radAvg 𝓗 N Finset.univ x :=
  monotone_nat_of_le_succ fun _ => radAvg_univ_le_succ x

/-- `radSup` is the normalized Rademacher average over all positions. -/
theorem radSup_eq {k : ℕ} (x : ℕ → 𝒳) :
    radSup 𝓗 (fun i : Fin k => x i) = ENNReal.ofReal (√(k : ℝ))⁻¹ * radAvg 𝓗 k Finset.univ x := by
  rw [radAvg, ← unifAvg_const_mul, unifAvg, radSup]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show ENNReal.ofReal (√(k : ℝ))⁻¹ = ENNReal.ofReal |(√(k : ℝ))⁻¹| by
    rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))], ← supAbs_const_mul]
  rfl

/-- Positions in `B` at which the envelope is at most `τ`. -/
noncomputable def truncSet (F : 𝒳 → ℝ) (τ : ℝ) (B : Finset (Fin N)) (x : ℕ → 𝒳) : Finset (Fin N) :=
  B.filter fun i => F (x i) ≤ τ

/-- The truncated Rademacher average `E_e ‖∑_{i ∈ B, F(xᵢ) ≤ τ} eᵢ δ_{xᵢ}‖_𝓗`. -/
noncomputable def radTr (𝓗 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (τ : ℝ) (N : ℕ) (B : Finset (Fin N))
    (x : ℕ → 𝒳) : ℝ≥0∞ :=
  radAvg 𝓗 N (truncSet F τ B x) x

theorem radTr_dependsOn (F : 𝒳 → ℝ) (τ : ℝ) (B : Finset (Fin N)) :
    DependsOn (radTr 𝓗 F τ N B) ((fun i : Fin N => (i : ℕ)) '' (B : Set (Fin N))) := by
  intro x y hxy
  have hT : truncSet F τ B x = truncSet F τ B y :=
    Finset.filter_congr fun i hi => by rw [hxy i ⟨i, hi, rfl⟩]
  rw [radTr, radTr, hT]
  refine radAvg_dependsOn _ fun j hj => ?_
  obtain ⟨i, hi, rfl⟩ := hj
  exact hxy i ⟨i, (Finset.mem_filter.1 hi).1, rfl⟩

theorem radTr_mono (F : 𝒳 → ℝ) (τ : ℝ) {B C : Finset (Fin N)} (hBC : B ⊆ C) (x : ℕ → 𝒳) :
    radTr 𝓗 F τ N B x ≤ radTr 𝓗 F τ N C x :=
  radAvg_mono (Finset.filter_subset_filter _ hBC) x

theorem radTr_le_radAvg (F : 𝒳 → ℝ) (τ : ℝ) (B : Finset (Fin N)) (x : ℕ → 𝒳) :
    radTr 𝓗 F τ N B x ≤ radAvg 𝓗 N B x :=
  radAvg_mono (Finset.filter_subset _ _) x

theorem radTr_union_le (F : 𝒳 → ℝ) (τ : ℝ) {B C : Finset (Fin N)} (hBC : Disjoint B C)
    (x : ℕ → 𝒳) : radTr 𝓗 F τ N (B ∪ C) x ≤ radTr 𝓗 F τ N B x + radTr 𝓗 F τ N C x := by
  rw [radTr, truncSet, Finset.filter_union]
  exact radAvg_union_le (Finset.disjoint_filter_filter hBC) x

/-- No truncation takes place when the envelope is at most `τ` on `B`. -/
theorem radTr_eq_radAvg (F : 𝒳 → ℝ) (τ : ℝ) (B : Finset (Fin N)) (x : ℕ → 𝒳)
    (hx : ∀ i ∈ B, F (x i) ≤ τ) : radTr 𝓗 F τ N B x = radAvg 𝓗 N B x := by
  rw [radTr, truncSet, Finset.filter_true_of_mem hx]

/-- With envelope `F`, a single truncated position contributes at most `F(xᵢ) 1{F(xᵢ) ≤ τ}`. -/
theorem radTr_singleton_le {F : 𝒳 → ℝ} (hF : ∀ h ∈ 𝓗, ∀ y, |h y| ≤ F y) (τ : ℝ) (i : Fin N)
    (x : ℕ → 𝒳) :
    radTr 𝓗 F τ N {i} x ≤ if F (x i) ≤ τ then ENNReal.ofReal (F (x i)) else 0 := by
  rw [radTr, truncSet, Finset.filter_singleton]
  split_ifs with hi
  · exact (radAvg_singleton_le i x).trans
      (iSup₂_le fun h hh => ENNReal.ofReal_le_ofReal (hF h hh _))
  · simp

/-- Comparison with the next dyadic sample size: for `2^m ≤ k < 2^{m+1}`,
`U_k ≤ √2 · U_{2^{m+1}}`. -/
theorem radSup_le_sqrt_two_mul (x : ℕ → 𝒳) {k : ℕ} (hk : k ≠ 0) :
    radSup 𝓗 (fun i : Fin k => x i) ≤
      ENNReal.ofReal √2 * radSup 𝓗 (fun i : Fin (2 ^ (Nat.log 2 k + 1)) => x i) := by
  rw [radSup_eq, radSup_eq, ← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  set m := Nat.log 2 k
  have h1 : 2 ^ m ≤ k := Nat.pow_log_le_self 2 hk
  have h2 : k ≤ 2 ^ (m + 1) := (Nat.lt_pow_succ_log_self (by norm_num) k).le
  have hpos : (0 : ℝ) < √((2 : ℝ) ^ m) := Real.sqrt_pos.2 (by positivity)
  have hid : √2 * (√((2 ^ (m + 1) : ℕ) : ℝ))⁻¹ = (√((2 : ℝ) ^ m))⁻¹ := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, Real.sqrt_mul (by positivity), mul_inv]
    field_simp
  rw [hid]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (radAvg_univ_mono x h2)
  refine inv_anti₀ hpos (Real.sqrt_le_sqrt ?_)
  exact_mod_cast h1

/-! ### Measurability -/

section Measurability

variable [MeasurableSpace 𝒳]

theorem measurable_radTr (h𝓗c : 𝓗.Countable) (h𝓗m : ∀ h ∈ 𝓗, Measurable h) {F : 𝒳 → ℝ}
    (hF : Measurable F) (τ : ℝ) (B : Finset (Fin N)) : Measurable (radTr 𝓗 F τ N B) := by
  have : radTr 𝓗 F τ N B = fun x => unifAvg fun e : Fin N → Bool => supAbs 𝓗 fun h =>
      ∑ i ∈ B, if F (x i) ≤ τ then boolSign (e i) * h (x i) else 0 := by
    funext x
    simp only [radTr, radAvg, truncSet, Finset.sum_filter]
  rw [this]
  refine Measurable.const_mul (Finset.measurable_sum _ fun e _ => ?_) _
  refine Measurable.biSup _ h𝓗c fun h hh => ?_
  refine ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ?_)
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le (hF.comp (measurable_pi_apply _)) measurable_const
  · exact ((h𝓗m h hh).comp (measurable_pi_apply _)).const_mul _

theorem measurable_radAvg (h𝓗c : 𝓗.Countable) (h𝓗m : ∀ h ∈ 𝓗, Measurable h)
    (A : Finset (Fin N)) : Measurable (radAvg 𝓗 N A) := by
  refine Measurable.const_mul (Finset.measurable_sum _ fun e _ => ?_) _
  refine Measurable.biSup _ h𝓗c fun h hh => ?_
  refine ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ?_)
  exact Finset.measurable_sum _ fun i _ => ((h𝓗m h hh).comp (measurable_pi_apply _)).const_mul _

end Measurability

/-! ### Independence and integration of one coordinate -/

section Probability

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- Functions of the sample depending on disjoint finite sets of coordinates are independent. -/
theorem indepFun_of_dependsOn (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {Φ : (ℕ → 𝒳) → β}
    {Ψ : (ℕ → 𝒳) → γ} (hΦ : Measurable Φ) (hΨ : Measurable Ψ) {S T : Finset ℕ}
    (hST : Disjoint S T) (hΦS : DependsOn Φ (S : Set ℕ)) (hΨT : DependsOn Ψ (T : Set ℕ)) :
    IndepFun (fun ω => Φ fun i => X i ω) (fun ω => Ψ fun i => X i ω) μ := by
  classical
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  let ext : (S : Finset ℕ) → (S → 𝒳) → ℕ → 𝒳 := fun S z i =>
    if h : i ∈ S then z ⟨i, h⟩ else X i ω₀
  have hext : ∀ S, Measurable (ext S) := fun S => measurable_pi_iff.2 fun i => by
    by_cases h : i ∈ S
    · simp only [ext, h, dite_true]
      exact measurable_pi_apply _
    · simp only [ext, h, dite_false]
      exact measurable_const
  have h1 : (fun ω => Φ fun i => X i ω) = fun ω => (Φ ∘ ext S) fun i : S => X i ω :=
    funext fun ω => hΦS fun i hi => by simp [ext, Finset.mem_coe.1 hi]
  have h2 : (fun ω => Ψ fun i => X i ω) = fun ω => (Ψ ∘ ext T) fun i : T => X i ω :=
    funext fun ω => hΨT fun i hi => by simp [ext, Finset.mem_coe.1 hi]
  rw [h1, h2]
  exact (hX.indepFun_finset S T hST hXm).comp (hΦ.comp (hext S)) (hΨ.comp (hext T))

/-- A bounded measurable real function is integrable for a finite measure. -/
theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hC x)

/-- Integration of the coordinate `N` against the law of `X_N`. -/
noncomputable def avgAt (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (N : ℕ) (Φ : (ℕ → 𝒳) → ℝ)
    (x : ℕ → 𝒳) : ℝ :=
  ∫ z, Φ (Function.update x N z) ∂(μ.map (X N))

theorem measurable_avgAt {N : ℕ} {Φ : (ℕ → 𝒳) → ℝ} (hΦ : Measurable Φ) :
    Measurable (avgAt μ X N Φ) := by
  classical
  have : StronglyMeasurable fun p : (ℕ → 𝒳) × 𝒳 => Φ (Function.update p.1 N p.2) :=
    (hΦ.comp measurable_update').stronglyMeasurable
  exact (this.integral_prod_right' (ν := μ.map (X N))).measurable

theorem abs_avgAt_le {N : ℕ} {Φ : (ℕ → 𝒳) → ℝ} {C : ℝ}
    (hC : ∀ x, |Φ x| ≤ C) (x : ℕ → 𝒳) : |avgAt μ X N Φ x| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ.map (X N))
    (f := fun z => Φ (Function.update x N z)) (C := C)
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC _)
  simpa [Real.norm_eq_abs, avgAt] using this

omit [IsProbabilityMeasure μ] in
theorem avgAt_dependsOn {N : ℕ} {Φ : (ℕ → 𝒳) → ℝ} {s : Set ℕ}
    (hΦ : DependsOn Φ (insert N s)) : DependsOn (avgAt μ X N Φ) s := by
  intro x y hxy
  refine congrArg (fun g => ∫ z, g z ∂(μ.map (X N))) (funext fun z => hΦ fun i hi => ?_)
  rcases eq_or_ne i N with rfl | hiN
  · simp
  · simp only [Function.update_of_ne hiN]
    exact hxy i ((Set.mem_insert_iff.1 hi).resolve_left hiN)

/-- Fubini over the last coordinate: for `Φ` depending on the coordinates `< N + 1`,
`E Φ(X) = E ∫ Φ(X with Xₙ replaced by z) dP_{X_N}(z)`. -/
theorem integral_eq_integral_avgAt (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {N : ℕ} {Φ : (ℕ → 𝒳) → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ x, |Φ x| ≤ C)
    (hdep : DependsOn Φ (Finset.range (N + 1) : Set ℕ)) :
    ∫ ω, Φ (fun i => X i ω) ∂μ = ∫ ω, avgAt μ X N Φ (fun i => X i ω) ∂μ := by
  classical
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  let mask : (ℕ → 𝒳) → ℕ → 𝒳 := fun x i => if i < N then x i else X i ω₀
  have hmask : Measurable mask := measurable_pi_iff.2 fun i => by
    by_cases h : i < N
    · simp only [mask, h, ite_true]
      exact measurable_pi_apply _
    · simp only [mask, h, ite_false]
      exact measurable_const
  have hmaskd : DependsOn mask (Finset.range N : Set ℕ) := by
    intro x y hxy
    funext i
    by_cases h : i < N
    · simp [mask, h, hxy i (by simpa using h)]
    · simp [mask, h]
  have hind := indepFun_of_dependsOn hXm hX hmask (measurable_pi_apply N)
    (S := Finset.range N) (T := {N}) (by simp) hmaskd (by
      intro x y hxy
      exact hxy N (by simp))
  set Y : Ω → ℕ → 𝒳 := fun ω => mask fun i => X i ω
  have hY : Measurable Y := hmask.comp (measurable_pi_iff.2 fun i => hXm i)
  let G : (ℕ → 𝒳) × 𝒳 → ℝ := fun p => Φ (Function.update p.1 N p.2)
  have hG : Measurable G := hΦ.comp measurable_update'
  have hupd : ∀ (x y : ℕ → 𝒳) (z : 𝒳), (∀ i < N, x i = y i) →
      Φ (Function.update x N z) = Φ (Function.update y N z) := by
    intro x y z hxy
    refine hdep fun i hi => ?_
    have hi : i < N + 1 := by simpa using hi
    rcases eq_or_ne i N with rfl | hiN
    · simp
    · simp only [Function.update_of_ne hiN]
      exact hxy i (by omega)
  have hYX : ∀ ω, ∀ i < N, Y ω i = X i ω := fun ω i hi => by simp [Y, mask, hi]
  have hL : ∀ ω, Φ (fun i => X i ω) = G (Y ω, X N ω) := by
    intro ω
    simp only [G]
    rw [hupd (Y ω) (fun i => X i ω) (X N ω) (hYX ω)]
    congr 1
    funext i
    rcases eq_or_ne i N with rfl | hiN
    · simp
    · simp [Function.update_of_ne hiN]
  have hmapprod := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable
    (hXm N).aemeasurable).1 hind
  have hGint : Integrable G ((μ.map Y).prod (μ.map (X N))) :=
    integrable_of_abs_le hG fun p => hC _
  calc ∫ ω, Φ (fun i => X i ω) ∂μ = ∫ ω, G (Y ω, X N ω) ∂μ := by simp_rw [hL]
    _ = ∫ p, G p ∂(μ.map fun ω => (Y ω, X N ω)) :=
        (integral_map (hY.prodMk (hXm N)).aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ y, ∫ z, G (y, z) ∂(μ.map (X N)) ∂(μ.map Y) := by
        rw [hmapprod, integral_prod G hGint]
    _ = ∫ ω, ∫ z, G (Y ω, z) ∂(μ.map (X N)) ∂μ := by
        refine integral_map hY.aemeasurable ?_
        exact (hG.stronglyMeasurable.integral_prod_right' (ν := μ.map (X N))).aestronglyMeasurable
    _ = ∫ ω, avgAt μ X N Φ (fun i => X i ω) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [avgAt, G]
        exact congrArg (fun g => ∫ z, g z ∂(μ.map (X N)))
          (funext fun z => hupd _ _ z (hYX ω))

end Probability

/-! ### The Efron–Stein inequality -/

section EfronStein

theorem abs_sub_le_add_of_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub _ _).trans (add_le_add ha hb)

theorem abs_mul_le_of_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem abs_sq_le_of_le {a A : ℝ} (ha : |a| ≤ A) : |a ^ 2| ≤ A ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ha 2

/-- `E(φ - c)² = E(φ - Eφ)² + (Eφ - c)²` for a bounded measurable `φ`. -/
theorem integral_sub_sq_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {φ : α → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C)
    (c : ℝ) :
    ∫ z, (φ z - c) ^ 2 ∂ν = ∫ z, (φ z - ∫ w, φ w ∂ν) ^ 2 ∂ν + (∫ w, φ w ∂ν - c) ^ 2 := by
  set m := ∫ w, φ w ∂ν
  have hm : |m| ≤ |m| := le_rfl
  have hφi : Integrable φ ν := integrable_of_abs_le hφ hC
  have h1 : Integrable (fun z => (φ z - m) ^ 2) ν :=
    integrable_of_abs_le ((hφ.sub measurable_const).pow_const 2) fun z =>
      abs_sq_le_of_le (abs_sub_le_add_of_le (hC z) hm)
  have h2 : Integrable (fun z => 2 * (m - c) * (φ z - m)) ν :=
    (hφi.sub (integrable_const m)).const_mul _
  have hexp : ∀ z, (φ z - c) ^ 2 = ((φ z - m) ^ 2 + 2 * (m - c) * (φ z - m)) + (m - c) ^ 2 :=
    fun z => by ring
  simp_rw [hexp]
  rw [integral_add (f := fun z => (φ z - m) ^ 2 + 2 * (m - c) * (φ z - m))
    (g := fun _ => (m - c) ^ 2) (h1.add h2) (integrable_const _),
    integral_add (f := fun z => (φ z - m) ^ 2) (g := fun z => 2 * (m - c) * (φ z - m)) h1 h2,
    integral_const_mul, integral_sub hφi (integrable_const m)]
  simp [m]

/-- Jensen: `(Eφ)² ≤ Eφ²`. -/
theorem sq_integral_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {φ : α → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    (∫ w, φ w ∂ν) ^ 2 ≤ ∫ z, φ z ^ 2 ∂ν := by
  have := integral_sub_sq_eq (ν := ν) hφ hC 0
  simp only [sub_zero] at this
  rw [this]
  have : 0 ≤ ∫ z, (φ z - ∫ w, φ w ∂ν) ^ 2 ∂ν := integral_nonneg fun z => sq_nonneg _
  linarith

/-- The mean minimizes the mean squared deviation. -/
theorem integral_sub_integral_sq_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {φ : α → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C)
    (c : ℝ) : ∫ z, (φ z - ∫ w, φ w ∂ν) ^ 2 ∂ν ≤ ∫ z, (φ z - c) ^ 2 ∂ν := by
  rw [integral_sub_sq_eq hφ hC c]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

theorem integrable_comp_sample (hXm : ∀ i, Measurable (X i)) {Φ : (ℕ → 𝒳) → ℝ}
    (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ x, |Φ x| ≤ C) :
    Integrable (fun ω => Φ fun i => X i ω) μ :=
  integrable_of_abs_le (hΦ.comp (measurable_pi_iff.2 hXm)) fun _ => hC _

omit [MeasurableSpace 𝒳] in
theorem dependsOn_update_eq {Φ : (ℕ → 𝒳) → ℝ} {s : Set ℕ} {N : ℕ} (hΦ : DependsOn Φ s)
    (hN : N ∉ s) (x : ℕ → 𝒳) (z : 𝒳) : Φ (Function.update x N z) = Φ x :=
  hΦ fun i hi => Function.update_of_ne (by rintro rfl; exact hN hi) _ _

/-- **Efron–Stein inequality.** For independent `X₀, X₁, …`, a bounded measurable `f` of
`X₀, …, X_{N-1}` and bounded measurable `gᵢ` depending only on `X_j`, `j < N`, `j ≠ i`,
`Var f(X) ≤ ∑_{i < N} E (f(X) - gᵢ(X))²`. -/
theorem efronStein (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) :
    ∀ (N : ℕ) (f : (ℕ → 𝒳) → ℝ) (g : ℕ → (ℕ → 𝒳) → ℝ) (C : ℝ), Measurable f →
      (∀ x, |f x| ≤ C) → DependsOn f (Finset.range N : Set ℕ) → (∀ i, Measurable (g i)) →
      (∀ i x, |g i x| ≤ C) →
      (∀ i ∈ Finset.range N, DependsOn (g i) ((Finset.range N).erase i : Set ℕ)) →
      ∫ ω, (f (fun i => X i ω) - ∫ ω', f (fun i => X i ω') ∂μ) ^ 2 ∂μ ≤
        ∑ i ∈ Finset.range N, ∫ ω, (f (fun i => X i ω) - g i (fun i => X i ω)) ^ 2 ∂μ := by
  intro N
  induction N with
  | zero =>
    intro f g C hf hfC hfd _ _ _
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
    have hc : ∀ x, f x = f (fun i => X i ω₀) := fun x => hfd fun i hi => by simp at hi
    simp [hc]
  | succ N ih =>
    intro f g C hf hfC hfd hg hgC hgd
    set fb := avgAt μ X N f with hfb_def
    set gb := fun i => avgAt μ X N (g i) with hgb_def
    have hfbm : Measurable fb := measurable_avgAt hf
    have hfbC : ∀ x, |fb x| ≤ C := abs_avgAt_le hfC
    have hfd' : DependsOn f (insert N (Finset.range N : Set ℕ)) :=
      hfd.mono (by intro j hj; simp at hj ⊢; omega)
    have hfbd : DependsOn fb (Finset.range N : Set ℕ) := avgAt_dependsOn hfd'
    have hNr : N ∉ ((Finset.range N : Finset ℕ) : Set ℕ) := by simp
    have hfbu : ∀ x z, fb (Function.update x N z) = fb x := dependsOn_update_eq hfbd hNr
    have hgN : ∀ x z, g N (Function.update x N z) = g N x :=
      dependsOn_update_eq (hgd N (by simp)) (by simp)
    -- the induction hypothesis
    have hIH := ih fb gb C hfbm hfbC hfbd (fun i => measurable_avgAt (hg i))
      (fun i => abs_avgAt_le (hgC i)) (fun i hi => avgAt_dependsOn ((hgd i (by
        simp at hi ⊢; omega)).mono (by
          intro j hj
          simp only [Finset.coe_erase, Finset.coe_range, Set.mem_sdiff, Set.mem_Iio,
            Set.mem_singleton_iff, Set.mem_insert_iff] at hj ⊢
          omega)))
    set a := ∫ ω, f (fun i => X i ω) ∂μ
    have hfa : ∫ ω, fb (fun i => X i ω) ∂μ = a :=
      (integral_eq_integral_avgAt hXm hX hf hfC hfd).symm
    rw [hfa] at hIH
    have hupdφ : ∀ x : ℕ → 𝒳, Measurable fun z => f (Function.update x N z) :=
      fun x => hf.comp (measurable_update x)
    -- orthogonality of `f - fb` and `fb - a`
    have hcross : ∫ ω, (f (fun i => X i ω) - fb (fun i => X i ω)) *
        (fb (fun i => X i ω) - a) ∂μ = 0 := by
      have hΦd : DependsOn (fun x => (f x - fb x) * (fb x - a)) (Finset.range (N + 1) : Set ℕ) := by
        intro x y hxy
        have h1 := hfd hxy
        have h2 := hfbd fun i hi => hxy i (by simp at hi ⊢; omega)
        simp only [h1, h2]
      rw [integral_eq_integral_avgAt (Φ := fun x => (f x - fb x) * (fb x - a)) hXm hX
        ((hf.sub hfbm).mul (hfbm.sub measurable_const))
        (fun x => abs_mul_le_of_le (abs_sub_le_add_of_le (hfC x) (hfbC x))
          (abs_sub_le_add_of_le (hfbC x) (le_refl |a|))) hΦd]
      have : ∀ x, avgAt μ X N (fun x => (f x - fb x) * (fb x - a)) x = 0 := by
        intro x
        simp only [avgAt, hfbu]
        rw [integral_mul_const, integral_sub (integrable_of_abs_le (hupdφ x) fun z => hfC _)
          (integrable_const _), integral_const]
        simp [fb, avgAt]
      simp [this]
    have hdecomp : ∫ ω, (f (fun i => X i ω) - a) ^ 2 ∂μ =
        ∫ ω, (f (fun i => X i ω) - fb (fun i => X i ω)) ^ 2 ∂μ +
          ∫ ω, (fb (fun i => X i ω) - a) ^ 2 ∂μ := by
      have hexp : ∀ ω, (f (fun i => X i ω) - a) ^ 2 =
          ((f (fun i => X i ω) - fb (fun i => X i ω)) ^ 2 +
            2 * ((f (fun i => X i ω) - fb (fun i => X i ω)) * (fb (fun i => X i ω) - a))) +
          (fb (fun i => X i ω) - a) ^ 2 := fun ω => by ring
      have i1 := integrable_comp_sample (μ := μ) hXm ((hf.sub hfbm).pow_const 2)
        fun x => abs_sq_le_of_le (abs_sub_le_add_of_le (hfC x) (hfbC x))
      have i2 := (integrable_comp_sample (μ := μ) hXm
        ((hf.sub hfbm).mul (hfbm.sub measurable_const))
        fun x => abs_mul_le_of_le (abs_sub_le_add_of_le (hfC x) (hfbC x))
          (abs_sub_le_add_of_le (hfbC x) (le_refl |a|))).const_mul 2
      have i3 := integrable_comp_sample (μ := μ) hXm ((hfbm.sub measurable_const).pow_const 2)
        fun x => abs_sq_le_of_le (abs_sub_le_add_of_le (hfbC x) (le_refl |a|))
      simp_rw [hexp]
      rw [integral_add (f := fun ω => (f (fun i => X i ω) - fb (fun i => X i ω)) ^ 2 +
            2 * ((f (fun i => X i ω) - fb (fun i => X i ω)) * (fb (fun i => X i ω) - a)))
          (g := fun ω => (fb (fun i => X i ω) - a) ^ 2) (i1.add i2) i3,
        integral_add (f := fun ω => (f (fun i => X i ω) - fb (fun i => X i ω)) ^ 2)
          (g := fun ω => 2 * ((f (fun i => X i ω) - fb (fun i => X i ω)) *
            (fb (fun i => X i ω) - a))) i1 i2, integral_const_mul, hcross]
      ring
    -- the last coordinate
    have hlast : ∫ ω, (f (fun i => X i ω) - fb (fun i => X i ω)) ^ 2 ∂μ ≤
        ∫ ω, (f (fun i => X i ω) - g N (fun i => X i ω)) ^ 2 ∂μ := by
      have hd1 : DependsOn (fun x => (f x - fb x) ^ 2) (Finset.range (N + 1) : Set ℕ) := by
        intro x y hxy
        have h1 := hfd hxy
        have h2 := hfbd fun i hi => hxy i (by simp at hi ⊢; omega)
        simp only [h1, h2]
      have hd2 : DependsOn (fun x => (f x - g N x) ^ 2) (Finset.range (N + 1) : Set ℕ) := by
        intro x y hxy
        have h1 := hfd hxy
        have h2 := hgd N (by simp) fun i hi => hxy i (by simp at hi ⊢; omega)
        simp only [h1, h2]
      rw [integral_eq_integral_avgAt (Φ := fun x => (f x - fb x) ^ 2) hXm hX
          ((hf.sub hfbm).pow_const 2)
          (fun x => abs_sq_le_of_le (abs_sub_le_add_of_le (hfC x) (hfbC x))) hd1,
        integral_eq_integral_avgAt (Φ := fun x => (f x - g N x) ^ 2) hXm hX
          ((hf.sub (hg N)).pow_const 2)
          (fun x => abs_sq_le_of_le (abs_sub_le_add_of_le (hfC x) (hgC N x))) hd2]
      refine integral_mono (integrable_comp_sample hXm (measurable_avgAt
          ((hf.sub hfbm).pow_const 2)) fun x => abs_avgAt_le
            (fun x => abs_sq_le_of_le (abs_sub_le_add_of_le (hfC x) (hfbC x))) x)
        (integrable_comp_sample hXm (measurable_avgAt ((hf.sub (hg N)).pow_const 2))
          fun x => abs_avgAt_le
            (fun x => abs_sq_le_of_le (abs_sub_le_add_of_le (hfC x) (hgC N x))) x) fun ω => ?_
      simp only [avgAt, hfbu, hgN]
      exact integral_sub_integral_sq_le (hupdφ _) (fun z => hfC _) _
    -- the other coordinates
    have hother : ∀ i ∈ Finset.range N,
        ∫ ω, (fb (fun i => X i ω) - gb i (fun i => X i ω)) ^ 2 ∂μ ≤
          ∫ ω, (f (fun i => X i ω) - g i (fun i => X i ω)) ^ 2 ∂μ := by
      intro i hi
      have hd : DependsOn (fun x => (f x - g i x) ^ 2) (Finset.range (N + 1) : Set ℕ) := by
        intro x y hxy
        have h1 := hfd hxy
        have h2 := hgd i (by simp at hi ⊢; omega) fun j hj => hxy j (by simp at hj ⊢; omega)
        simp only [h1, h2]
      rw [integral_eq_integral_avgAt (Φ := fun x => (f x - g i x) ^ 2) hXm hX
          ((hf.sub (hg i)).pow_const 2)
          (fun x => abs_sq_le_of_le (abs_sub_le_add_of_le (hfC x) (hgC i x))) hd]
      refine integral_mono (integrable_comp_sample hXm
          ((hfbm.sub (measurable_avgAt (hg i))).pow_const 2) fun x =>
            abs_sq_le_of_le (abs_sub_le_add_of_le (hfbC x) (abs_avgAt_le (hgC i) x)))
        (integrable_comp_sample hXm (measurable_avgAt ((hf.sub (hg i)).pow_const 2))
          fun x => abs_avgAt_le
            (fun x => abs_sq_le_of_le (abs_sub_le_add_of_le (hfC x) (hgC i x))) x) fun ω => ?_
      have hgi : ∀ x : ℕ → 𝒳, Measurable fun z => g i (Function.update x N z) :=
        fun x => (hg i).comp (measurable_update x)
      simp only [fb, gb, avgAt]
      rw [← integral_sub (integrable_of_abs_le (hupdφ _) fun z => hfC _)
        (integrable_of_abs_le (hgi _) fun z => hgC i _)]
      exact sq_integral_le ((hupdφ _).sub (hgi _))
        (fun z => abs_sub_le_add_of_le (hfC _) (hgC i _))
    calc ∫ ω, (f (fun i => X i ω) - a) ^ 2 ∂μ
        = ∫ ω, (f (fun i => X i ω) - fb (fun i => X i ω)) ^ 2 ∂μ +
          ∫ ω, (fb (fun i => X i ω) - a) ^ 2 ∂μ := hdecomp
      _ ≤ ∫ ω, (f (fun i => X i ω) - g N (fun i => X i ω)) ^ 2 ∂μ +
          ∑ i ∈ Finset.range N, ∫ ω, (f (fun i => X i ω) - g i (fun i => X i ω)) ^ 2 ∂μ :=
        add_le_add hlast (hIH.trans (Finset.sum_le_sum hother))
      _ = _ := by rw [Finset.sum_range_succ, add_comm]

end EfronStein

/-! ### Squaring the tail probability -/

section Squaring

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- The positions `i < k`. -/
def finPrefix (N k : ℕ) : Finset (Fin N) := Finset.univ.filter fun i : Fin N => (i : ℕ) < k

/-- The positions `i > k`. -/
def finSuffix (N k : ℕ) : Finset (Fin N) := Finset.univ.filter fun i : Fin N => k < (i : ℕ)

theorem finPrefix_mono {k l : ℕ} (hkl : k ≤ l) : finPrefix N k ⊆ finPrefix N l := by
  intro i hi
  simp only [finPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

omit [MeasurableSpace 𝒳] in
theorem dependsOn_image_val {f : (ℕ → 𝒳) → ℝ≥0∞} {B : Finset (Fin N)} {S : Finset ℕ}
    (hf : DependsOn f ((fun i : Fin N => (i : ℕ)) '' (B : Set (Fin N))))
    (hBS : ∀ i ∈ B, (i : ℕ) ∈ S) : DependsOn f (S : Set ℕ) :=
  hf.mono fun j hj => by
    obtain ⟨i, hi, rfl⟩ := hj
    exact hBS i hi

/-- The truncated Rademacher average of the sample `X(ω)` over the positions `B`. -/
noncomputable def sRad (𝓗 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (τ : ℝ) (N : ℕ) (X : ℕ → Ω → 𝒳)
    (B : Finset (Fin N)) (ω : Ω) : ℝ≥0∞ :=
  radTr 𝓗 F τ N B fun i => X i ω

/-- **Squaring the tail** (compare Problem 2.9.7, p. 278): for the truncated Rademacher average
`S̃ = E_e ‖∑_{i < N, F(Xᵢ) ≤ τ} eᵢ δ_{Xᵢ}‖_𝓗`, whose single terms are at most `τ`,
`P(S̃ > 2s + τ) ≤ P(S̃ > s)²`. This generalizes the squaring step of the hint, with the levels
`2s + τ → s` in place of `5 → 2`. -/
theorem measure_radTr_gt_le_sq (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (h𝓗c : 𝓗.Countable) (h𝓗m : ∀ h ∈ 𝓗, Measurable h) {F : 𝒳 → ℝ} (hF : Measurable F)
    (hFenv : ∀ h ∈ 𝓗, ∀ y, |h y| ≤ F y) (τ : ℝ) (s : ℝ≥0∞) :
    μ {ω | 2 * s + ENNReal.ofReal τ < radTr 𝓗 F τ N Finset.univ fun i => X i ω} ≤
      μ {ω | s < radTr 𝓗 F τ N Finset.univ fun i => X i ω} ^ 2 := by
  classical
  have hXs : Measurable fun ω (i : ℕ) => X i ω := measurable_pi_iff.2 hXm
  have hQm : ∀ B, Measurable (sRad 𝓗 F τ N X B) := fun B =>
    (measurable_radTr h𝓗c h𝓗m hF τ B).comp hXs
  set p := μ {ω | s < sRad 𝓗 F τ N X Finset.univ ω}
  let E : Fin N → Set Ω := fun k =>
    {ω | sRad 𝓗 F τ N X (finPrefix N k) ω ≤ s ∧ s < sRad 𝓗 F τ N X (finPrefix N (k + 1)) ω}
  let B : Fin N → Set Ω := fun k => {ω | s < sRad 𝓗 F τ N X (finSuffix N k) ω}
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    (measurableSet_le (hQm _) measurable_const).inter (measurableSet_lt measurable_const (hQm _))
  -- covering
  have hcover : {ω | 2 * s + ENNReal.ofReal τ < sRad 𝓗 F τ N X Finset.univ ω} ⊆ ⋃ k, E k ∩ B k := by
    intro ω hω
    change 2 * s + ENNReal.ofReal τ < sRad 𝓗 F τ N X Finset.univ ω at hω
    have hsle : s ≤ 2 * s + ENNReal.ofReal τ := by
      rw [two_mul, add_assoc]
      exact le_self_add
    have hNu : finPrefix N N = Finset.univ := Finset.filter_true_of_mem fun i _ => i.isLt
    have hPN : s < sRad 𝓗 F τ N X (finPrefix N N) ω := by
      rw [hNu]
      exact lt_of_le_of_lt hsle hω
    have hP : ∃ n, s < sRad 𝓗 F τ N X (finPrefix N n) ω := ⟨N, hPN⟩
    set n0 := Nat.find hP with hn0def
    have hn0 : s < sRad 𝓗 F τ N X (finPrefix N n0) ω := Nat.find_spec hP
    have hn0N : n0 ≤ N := Nat.find_min' hP hPN
    have hn00 : n0 ≠ 0 := by
      intro h0
      have : finPrefix N 0 = ∅ := Finset.filter_false_of_mem fun i _ => Nat.not_lt_zero _
      rw [h0, this] at hn0
      simp [sRad, radTr, truncSet] at hn0
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn00
    have hkN : k < N := by omega
    have hpre : sRad 𝓗 F τ N X (finPrefix N k) ω ≤ s := not_lt.1 (Nat.find_min hP (by omega))
    refine Set.mem_iUnion.2 ⟨⟨k, hkN⟩, ⟨hpre, ?_⟩, ?_⟩
    · rw [hk] at hn0
      exact hn0
    · show s < sRad 𝓗 F τ N X (finSuffix N k) ω
      by_contra hsuf
      rw [not_lt] at hsuf
      have hsplit : (Finset.univ : Finset (Fin N)) =
          (finPrefix N k ∪ {⟨k, hkN⟩}) ∪ finSuffix N k := by
        ext i
        simp only [finPrefix, finSuffix, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          true_and, Finset.mem_singleton, true_iff]
        rcases lt_trichotomy (i : ℕ) k with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Fin.ext h))
        · exact Or.inr h
      have hd1 : Disjoint (finPrefix N k) {⟨k, hkN⟩} := by
        simp [finPrefix]
      have hd2 : Disjoint (finPrefix N k ∪ {⟨k, hkN⟩}) (finSuffix N k) := by
        rw [Finset.disjoint_left]
        intro i hi hi'
        simp only [finPrefix, finSuffix, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton] at hi hi'
        rcases hi with h | rfl
        · omega
        · simp at hi'
      have hsing : sRad 𝓗 F τ N X {⟨k, hkN⟩} ω ≤ ENNReal.ofReal τ := by
        refine (radTr_singleton_le hFenv τ _ _).trans ?_
        split_ifs with h
        · exact ENNReal.ofReal_le_ofReal h
        · exact bot_le
      have : sRad 𝓗 F τ N X Finset.univ ω ≤ 2 * s + ENNReal.ofReal τ := by
        calc sRad 𝓗 F τ N X Finset.univ ω ≤ sRad 𝓗 F τ N X (finPrefix N k) ω +
              sRad 𝓗 F τ N X {⟨k, hkN⟩} ω + sRad 𝓗 F τ N X (finSuffix N k) ω := by
              simp only [sRad]
              have h1 := radTr_union_le (𝓗 := 𝓗) F τ hd2 (fun i => X i ω)
              have h2 := radTr_union_le (𝓗 := 𝓗) F τ hd1 (fun i => X i ω)
              rw [← hsplit] at h1
              exact h1.trans (add_le_add h2 le_rfl)
          _ ≤ s + ENNReal.ofReal τ + s := add_le_add (add_le_add hpre hsing) hsuf
          _ = 2 * s + ENNReal.ofReal τ := by ring
      exact (not_lt.2 this) hω
  -- independence of the two blocks
  have hindep : ∀ k : Fin N, μ (E k ∩ B k) = μ (E k) * μ (B k) := by
    intro k
    have hd1 : DependsOn (fun x => (radTr 𝓗 F τ N (finPrefix N k) x,
        radTr 𝓗 F τ N (finPrefix N (k + 1)) x)) (Finset.range (k + 1) : Set ℕ) := by
      intro x y hxy
      have h1 := dependsOn_image_val (radTr_dependsOn (𝓗 := 𝓗) F τ (finPrefix N k))
        (S := Finset.range (k + 1))
        (fun i hi => by simp [finPrefix] at hi ⊢; omega) hxy
      have h2 := dependsOn_image_val (radTr_dependsOn (𝓗 := 𝓗) F τ (finPrefix N (k + 1)))
        (S := Finset.range (k + 1)) (fun i hi => by simp [finPrefix] at hi ⊢; omega) hxy
      simp only [h1, h2]
    have hd2 := dependsOn_image_val (radTr_dependsOn (𝓗 := 𝓗) F τ (finSuffix N k))
      (S := Finset.Ioo (k : ℕ) N) (fun i hi => by simp [finSuffix] at hi ⊢; omega)
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ioo (k : ℕ) N) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      simp at hi hi'
      omega
    have hind := indepFun_of_dependsOn hXm hX ((measurable_radTr h𝓗c h𝓗m hF τ _).prodMk
      (measurable_radTr h𝓗c h𝓗m hF τ _)) (measurable_radTr h𝓗c h𝓗m hF τ _) hdisj hd1 hd2
    have := hind.measure_inter_preimage_eq_mul {p : ℝ≥0∞ × ℝ≥0∞ | p.1 ≤ s ∧ s < p.2}
      (Set.Ioi s) ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const measurable_snd)) measurableSet_Ioi
    exact this
  have hBle : ∀ k, μ (B k) ≤ p := fun k => measure_mono fun ω (hω : s < _) =>
    show s < sRad 𝓗 F τ N X Finset.univ ω from
      lt_of_lt_of_le hω (radTr_mono F τ (Finset.subset_univ _) _)
  have hEdisj : Pairwise (Function.onFun Disjoint E) := by
    intro k l hkl
    wlog h : k < l generalizing k l
    · exact (this hkl.symm (lt_of_le_of_ne (not_lt.1 h) hkl.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro ω hk hl
    have h1 : sRad 𝓗 F τ N X (finPrefix N (k + 1)) ω ≤ sRad 𝓗 F τ N X (finPrefix N l) ω :=
      radTr_mono F τ (finPrefix_mono (by omega)) _
    exact absurd (lt_of_lt_of_le hk.2 (h1.trans hl.1)) (lt_irrefl _)
  have hEsum : ∑ k, μ (E k) ≤ p := by
    rw [← measure_biUnion_finset (fun k _ l _ hkl => hEdisj hkl) fun k _ => hEm k]
    refine measure_mono (Set.iUnion₂_subset fun k _ ω hω => ?_)
    exact lt_of_lt_of_le hω.2 (radTr_mono F τ (Finset.subset_univ _) _)
  calc μ {ω | 2 * s + ENNReal.ofReal τ < sRad 𝓗 F τ N X Finset.univ ω} ≤ μ (⋃ k, E k ∩ B k) :=
        measure_mono hcover
    _ ≤ ∑ k, μ (E k ∩ B k) := measure_iUnion_fintype_le _ _
    _ = ∑ k, μ (E k) * μ (B k) := Finset.sum_congr rfl fun k _ => hindep k
    _ ≤ ∑ k, μ (E k) * p := Finset.sum_le_sum fun k _ => by gcongr; exact hBle k
    _ = (∑ k, μ (E k)) * p := (Finset.sum_mul _ _ _).symm
    _ ≤ p * p := by gcongr
    _ = p ^ 2 := (sq p).symm

end Squaring

/-! ### Variance of the truncated Rademacher average -/

section Variance

/-- The truncated envelope `F 1{F ≤ τ}` (with `F` replaced by `max F 0`). -/
noncomputable def truncEnv (F : 𝒳 → ℝ) (τ : ℝ) (y : 𝒳) : ℝ :=
  if F y ≤ τ then max (F y) 0 else 0

theorem truncEnv_nonneg (F : 𝒳 → ℝ) (τ : ℝ) (y : 𝒳) : 0 ≤ truncEnv F τ y := by
  unfold truncEnv
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

theorem truncEnv_le (F : 𝒳 → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (y : 𝒳) : truncEnv F τ y ≤ τ := by
  unfold truncEnv
  split_ifs with h
  · exact max_le h hτ
  · exact hτ

theorem toReal_ite_ofReal (F : 𝒳 → ℝ) (τ : ℝ) (y : 𝒳) :
    (if F y ≤ τ then ENNReal.ofReal (F y) else 0).toReal = truncEnv F τ y := by
  unfold truncEnv
  split_ifs <;> simp [ENNReal.toReal_ofReal']

theorem measurable_truncEnv [MeasurableSpace 𝒳] {F : 𝒳 → ℝ} (hF : Measurable F) (τ : ℝ) :
    Measurable (truncEnv F τ) :=
  Measurable.ite (measurableSet_le hF measurable_const) (hF.max measurable_const) measurable_const

/-- A truncated Rademacher average over `B` is at most `#B · τ`. -/
theorem radTr_le_card_mul {F : 𝒳 → ℝ} (hFenv : ∀ h ∈ 𝓗, ∀ y, |h y| ≤ F y) (τ : ℝ)
    (B : Finset (Fin N)) (x : ℕ → 𝒳) :
    radTr 𝓗 F τ N B x ≤ B.card * ENNReal.ofReal τ := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [radTr, truncSet]
  | insert a B ha ih =>
    rw [Finset.insert_eq, Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.2 ha),
      Finset.card_singleton, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (radTr_union_le F τ (Finset.disjoint_singleton_left.2 ha) x).trans
      (add_le_add ?_ ih)
    refine (radTr_singleton_le hFenv τ a x).trans ?_
    split_ifs with h
    · exact ENNReal.ofReal_le_ofReal h
    · exact bot_le

/-- Removing one position decreases the truncated average by at most the truncated envelope. -/
theorem radTr_univ_le_erase_add {F : 𝒳 → ℝ} (hFenv : ∀ h ∈ 𝓗, ∀ y, |h y| ≤ F y) (τ : ℝ)
    (i : Fin N) (x : ℕ → 𝒳) :
    radTr 𝓗 F τ N Finset.univ x ≤ radTr 𝓗 F τ N (Finset.univ.erase i) x +
      (if F (x i) ≤ τ then ENNReal.ofReal (F (x i)) else 0) := by
  classical
  have hu : (Finset.univ : Finset (Fin N)) = Finset.univ.erase i ∪ {i} := by
    rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase (Finset.mem_univ i)]
  have hd : Disjoint (Finset.univ.erase i) {i} := Finset.disjoint_singleton_right.2 (by simp)
  have := radTr_union_le (𝓗 := 𝓗) F τ hd x
  rw [← hu] at this
  exact this.trans (add_le_add le_rfl (radTr_singleton_le hFenv τ i x))

/-- The leave-one-out inequality for the truncated average over all positions. -/
theorem card_sub_one_mul_radTr_le (F : 𝒳 → ℝ) (τ : ℝ) (x : ℕ → 𝒳) :
    ((N - 1 : ℕ) : ℝ≥0∞) * radTr 𝓗 F τ N Finset.univ x ≤
      ∑ i, radTr 𝓗 F τ N (Finset.univ.erase i) x := by
  classical
  set T := truncSet F τ (Finset.univ : Finset (Fin N)) x
  have herase : ∀ i, truncSet F τ (Finset.univ.erase i) x = T.erase i := fun i =>
    Finset.filter_erase _ _ _
  simp only [radTr, herase]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
  have h1 : ∑ i ∈ Finset.univ.filter (· ∈ T), radAvg 𝓗 N (T.erase i) x =
      ∑ i ∈ T, radAvg 𝓗 N (T.erase i) x := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : ∑ i ∈ Finset.univ.filter (· ∉ T), radAvg 𝓗 N (T.erase i) x =
      ((Finset.univ.filter (· ∉ T)).card : ℝ≥0∞) * radAvg 𝓗 N T x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => by
      rw [Finset.erase_eq_of_notMem (Finset.mem_filter.1 hi).2]
  rw [h1, h2]
  refine le_trans ?_ (add_le_add (card_sub_one_mul_radAvg_le T x) le_rfl)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  have hc : (Finset.univ.filter (· ∉ T)).card = N - T.card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
  rw [hc]
  have : T.card ≤ N := (Finset.card_le_univ T).trans (by simp)
  exact_mod_cast (by omega : N - 1 ≤ T.card - 1 + (N - T.card))

/-- Cauchy–Schwarz in the form `(E C²)² ≤ E C³ · E C` for a bounded measurable `C ≥ 0`. -/
theorem sq_integral_sq_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {c : α → ℝ} (hc : Measurable c) (hc0 : ∀ x, 0 ≤ c x) {K : ℝ} (hK : ∀ x, c x ≤ K) :
    (∫ x, c x ^ 2 ∂ν) ^ 2 ≤ (∫ x, c x ^ 3 ∂ν) * ∫ x, c x ∂ν := by
  have hb : ∀ x, |c x| ≤ K := fun x => by rw [abs_of_nonneg (hc0 x)]; exact hK x
  have i1 : Integrable c ν := integrable_of_abs_le hc hb
  have i2 : Integrable (fun x => c x ^ 2) ν :=
    integrable_of_abs_le (hc.pow_const 2) fun x => abs_sq_le_of_le (hb x)
  have i3 : Integrable (fun x => c x ^ 3) ν := integrable_of_abs_le (hc.pow_const 3) fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 3
  have hq : ∀ t : ℝ, 0 ≤ (∫ x, c x ∂ν) * (t * t) + (-2 * ∫ x, c x ^ 2 ∂ν) * t +
      ∫ x, c x ^ 3 ∂ν := by
    intro t
    have hpt : ∀ x, c x * (c x - t) ^ 2 = (c x ^ 3 + (-2 * t) * c x ^ 2) + (t * t) * c x :=
      fun x => by ring
    have hnn : 0 ≤ ∫ x, c x * (c x - t) ^ 2 ∂ν :=
      integral_nonneg fun x => mul_nonneg (hc0 x) (sq_nonneg _)
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_add (f := fun x => c x ^ 3 + (-2 * t) * c x ^ 2) (g := fun x => (t * t) * c x)
        (i3.add (i2.const_mul _)) (i1.const_mul _),
      integral_add (f := fun x => c x ^ 3) (g := fun x => (-2 * t) * c x ^ 2) i3
        (i2.const_mul _), integral_const_mul, integral_const_mul] at hnn
    linarith
  have := discrim_le_zero hq
  rw [discrim] at this
  nlinarith

end Variance

/-! ### The tail bound for one sample size -/

section Tail

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- The tail bound for the truncated Rademacher average of `N` observations at level `τ > 0`:
with `S = E_e ‖∑_{i < N} eᵢ δ_{Xᵢ}‖_𝓗` and `S̃` its truncation at `F ≤ τ`,
`P(S̃ > 2 E S + 3τ) ≤ N E[F(X₀)³ 1{F(X₀) ≤ τ}] E S / τ⁴`.
This combines the squaring of the tail, Chebyshev's inequality, the Efron–Stein inequality with
the leave-one-out averages, and `(E C²)² ≤ E C³ E C` (compare Problem 2.9.7, p. 278: the
squaring step generalizes the hint, with `2s + τ → s` in place of `5 → 2`, and the Efron–Stein
inequality replaces the hint's martingale differences). -/
theorem measure_lt_sRad_le (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (h𝓗c : 𝓗.Countable) (h𝓗m : ∀ h ∈ 𝓗, Measurable h) {F : 𝒳 → ℝ} (hF : Measurable F)
    (hFenv : ∀ h ∈ 𝓗, ∀ y, |h y| ≤ F y) {τ : ℝ} (hτ : 0 < τ) :
    μ {ω | 2 * ∫⁻ ω', radAvg 𝓗 N Finset.univ (fun i => X i ω') ∂μ + 3 * ENNReal.ofReal τ <
        sRad 𝓗 F τ N X Finset.univ ω} ≤
      ENNReal.ofReal (N * (∫ ω, truncEnv F τ (X 0 ω) ^ 3 ∂μ) *
        (∫⁻ ω, radAvg 𝓗 N Finset.univ (fun i => X i ω) ∂μ).toReal / τ ^ 4) := by
  classical
  have hXs : Measurable fun ω (i : ℕ) => X i ω := measurable_pi_iff.2 hXm
  set ES := ∫⁻ ω, radAvg 𝓗 N Finset.univ (fun i => X i ω) ∂μ with hES_def
  by_cases hESt : ES = ∞
  · have : {ω | 2 * ES + 3 * ENNReal.ofReal τ < sRad 𝓗 F τ N X Finset.univ ω} = ∅ := by
      ext ω
      simp [hESt, ENNReal.mul_top]
    rw [this, measure_empty]
    exact bot_le
  set f : (ℕ → 𝒳) → ℝ := fun x => (radTr 𝓗 F τ N Finset.univ x).toReal with hf_def
  set g : ℕ → (ℕ → 𝒳) → ℝ := fun i x =>
    if h : i < N then (radTr 𝓗 F τ N (Finset.univ.erase ⟨i, h⟩) x).toReal else 0 with hg_def
  have hfin : ∀ B x, radTr 𝓗 F τ N B x ≠ ∞ := fun B x =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      (radTr_le_card_mul hFenv τ B x)
  have hbound : ∀ B x, (radTr 𝓗 F τ N B x).toReal ≤ N * τ := fun B x => by
    have h1 := radTr_le_card_mul (𝓗 := 𝓗) hFenv τ B x
    have hc : (B.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ B).trans (by simp)
    calc (radTr 𝓗 F τ N B x).toReal ≤ (B.card * ENNReal.ofReal τ).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            ENNReal.ofReal_ne_top) h1
      _ = B.card * τ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ.le]; simp
      _ ≤ N * τ := mul_le_mul_of_nonneg_right hc hτ.le
  have hNτ : 0 ≤ (N : ℝ) * τ := by positivity
  have hfC : ∀ x, |f x| ≤ N * τ := fun x => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact hbound _ _
  have hgC : ∀ i x, |g i x| ≤ N * τ := fun i x => by
    simp only [g]
    split_ifs
    · rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact hbound _ _
    · simpa using hNτ
  have hfm : Measurable f := (measurable_radTr h𝓗c h𝓗m hF τ _).ennreal_toReal
  have hgm : ∀ i, Measurable (g i) := fun i => by
    by_cases h : i < N
    · simp only [g, h, dite_eq_left]
      exact (measurable_radTr h𝓗c h𝓗m hF τ _).ennreal_toReal
    · simp only [g, h, dite_eq_right, not_false_eq_true]
      exact measurable_const
  have hfd : DependsOn f (Finset.range N : Set ℕ) := fun x y hxy => by
    simp only [f]
    rw [dependsOn_image_val (radTr_dependsOn (𝓗 := 𝓗) F τ Finset.univ) (S := Finset.range N)
      (fun i _ => by simp) hxy]
  have hgd : ∀ i ∈ Finset.range N, DependsOn (g i) ((Finset.range N).erase i : Set ℕ) := by
    intro i hi x y hxy
    have h : i < N := by simpa using hi
    simp only [g, h, dite_eq_left]
    rw [dependsOn_image_val (radTr_dependsOn (𝓗 := 𝓗) F τ (Finset.univ.erase ⟨i, h⟩))
      (S := (Finset.range N).erase i) (fun j hj => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_range] at hj ⊢
        exact ⟨fun h' => hj (Fin.ext h'), j.isLt⟩) hxy]
  have hES := efronStein hXm hX N f g (N * τ) hfm hfC hfd hgm hgC hgd
  rw [Finset.sum_range] at hES
  set C : Fin N → Ω → ℝ := fun i ω => f (fun j => X j ω) -
    (radTr 𝓗 F τ N (Finset.univ.erase i) fun j => X j ω).toReal with hC_def
  have hgC' : ∀ (i : Fin N) ω, g i (fun j => X j ω) =
      (radTr 𝓗 F τ N (Finset.univ.erase i) fun j => X j ω).toReal := fun i ω => by
    simp only [g, i.isLt, dite_eq_left, Fin.eta]
  simp only [hgC'] at hES
  set V := ∫ ω, (f (fun j => X j ω) - ∫ ω', f (fun j => X j ω') ∂μ) ^ 2 ∂μ with hV_def
  have hVle : V ≤ ∑ i, ∫ ω, C i ω ^ 2 ∂μ := hES
  have hV0 : 0 ≤ V := integral_nonneg fun ω => sq_nonneg _
  have hC0 : ∀ i ω, 0 ≤ C i ω := fun i ω => sub_nonneg.2 (ENNReal.toReal_mono (hfin _ _)
    (radTr_mono F τ (Finset.erase_subset _ _) _))
  have hCle : ∀ i ω, C i ω ≤ truncEnv F τ (X i ω) := fun i ω => by
    have h1 := radTr_univ_le_erase_add (𝓗 := 𝓗) hFenv τ i (fun j => X j ω)
    have hne : (if F (X i ω) ≤ τ then ENNReal.ofReal (F (X i ω)) else 0) ≠ ∞ := by
      split_ifs <;> simp
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin _ _, hne⟩) h1
    rw [ENNReal.toReal_add (hfin _ _) hne, toReal_ite_ofReal] at h2
    simp only [C, f]
    linarith
  have hCm : ∀ i, Measurable (C i) := fun i =>
    (hfm.comp hXs).sub ((measurable_radTr h𝓗c h𝓗m hF τ _).ennreal_toReal.comp hXs)
  have hCK : ∀ i ω, C i ω ≤ τ := fun i ω => (hCle i ω).trans (truncEnv_le F hτ.le _)
  have hCabs : ∀ i ω, |C i ω| ≤ τ := fun i ω => by
    rw [abs_of_nonneg (hC0 i ω)]
    exact hCK i ω
  have hsumC : ∀ ω, ∑ i, C i ω ≤ f (fun j => X j ω) := by
    intro ω
    have h1 := card_sub_one_mul_radTr_le (𝓗 := 𝓗) (N := N) F τ (fun j => X j ω)
    have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => hfin _ _) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun i _ => hfin _ _)] at h2
    simp only [ENNReal.toReal_natCast] at h2
    simp only [C, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, CharP.cast_eq_zero, zero_mul, sub_zero]
      exact ENNReal.toReal_nonneg
    · rw [Nat.cast_sub hpos, Nat.cast_one] at h2
      simp only [f] at h2 ⊢
      linarith
  set A := ∫ ω, truncEnv F τ (X 0 ω) ^ 3 ∂μ with hA_def
  have hA0 : 0 ≤ A := integral_nonneg fun ω => pow_nonneg (truncEnv_nonneg F τ _) 3
  have hA : ∀ i : Fin N, ∫ ω, truncEnv F τ (X i ω) ^ 3 ∂μ = A := fun i => by
    have := ((hident i).comp ((measurable_truncEnv hF τ).pow_const 3)).integral_eq
    simpa [Function.comp_def] using this
  have hTabs : ∀ (i : ℕ) ω, |truncEnv F τ (X i ω) ^ 3| ≤ τ ^ 3 := fun i ω => by
    rw [abs_pow, abs_of_nonneg (truncEnv_nonneg F τ _)]
    exact pow_le_pow_left₀ (truncEnv_nonneg F τ _) (truncEnv_le F hτ.le _) 3
  have hw : ∀ i, (∫ ω, C i ω ^ 2 ∂μ) ^ 2 ≤ A * ∫ ω, C i ω ∂μ := fun i => by
    refine (sq_integral_sq_le (hCm i) (hC0 i) (hCK i)).trans
      (mul_le_mul_of_nonneg_right ?_ (integral_nonneg (hC0 i)))
    rw [← hA i]
    refine integral_mono (integrable_of_abs_le (C := τ ^ 3) ((hCm i).pow_const 3) fun ω => ?_)
      (integrable_of_abs_le (((measurable_truncEnv hF τ).comp (hXm i)).pow_const 3)
        (hTabs i)) fun ω => pow_le_pow_left₀ (hC0 i ω) (hCle i ω) 3
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hCabs i ω) 3
  have hESfin : ∫⁻ ω, sRad 𝓗 F τ N X Finset.univ ω ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hESt (lintegral_mono fun ω => radTr_le_radAvg F τ _ _)
  have hEf : ∫ ω, f (fun j => X j ω) ∂μ = (∫⁻ ω, sRad 𝓗 F τ N X Finset.univ ω ∂μ).toReal :=
    integral_toReal ((measurable_radTr h𝓗c h𝓗m hF τ _).comp hXs).aemeasurable
      (Eventually.of_forall fun ω => (hfin _ _).lt_top)
  have hint_f : ∫ ω, f (fun j => X j ω) ∂μ ≤ ES.toReal := by
    rw [hEf]
    exact ENNReal.toReal_mono hESt (lintegral_mono fun ω => radTr_le_radAvg F τ _ _)
  have hsum_int : ∑ i, ∫ ω, C i ω ∂μ ≤ ES.toReal := by
    rw [← integral_finsetSum _ fun i _ => integrable_of_abs_le (hCm i) (hCabs i)]
    exact (integral_mono_of_nonneg (Eventually.of_forall fun ω =>
      Finset.sum_nonneg fun i _ => hC0 i ω) (integrable_comp_sample hXm hfm hfC)
        (Eventually.of_forall hsumC)).trans hint_f
  have hV2 : V ^ 2 ≤ N * A * ES.toReal := by
    calc V ^ 2 ≤ (∑ i, ∫ ω, C i ω ^ 2 ∂μ) ^ 2 := pow_le_pow_left₀ hV0 hVle 2
      _ ≤ (Finset.univ : Finset (Fin N)).card * ∑ i, (∫ ω, C i ω ^ 2 ∂μ) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ N * ∑ i, A * ∫ ω, C i ω ∂μ := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hw i) (by positivity)
      _ ≤ N * A * ES.toReal := by
          rw [← Finset.mul_sum, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_int hA0)
            (by positivity)
  have hmem : MemLp (fun ω => f (fun j => X j ω)) 2 μ :=
    MemLp.of_bound (hfm.comp hXs).aestronglyMeasurable (N * τ)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hfC _)
  have hcheb := meas_ge_le_variance_div_sq hmem hτ
  rw [variance_eq_integral (X := fun ω => f fun j => X j ω) (hfm.comp hXs).aemeasurable] at hcheb
  set ESt := ∫⁻ ω, sRad 𝓗 F τ N X Finset.univ ω ∂μ with hESt_def
  have hsub : {ω | ESt + ENNReal.ofReal τ < radTr 𝓗 F τ N Finset.univ fun i => X i ω} ⊆
      {ω | τ ≤ |f (fun j => X j ω) - ∫ ω', f (fun j => X j ω') ∂μ|} := by
    intro ω hω
    have hω' : ESt + ENNReal.ofReal τ < radTr 𝓗 F τ N Finset.univ fun i => X i ω := hω
    have h1 := (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hESfin, ENNReal.ofReal_ne_top⟩)
      (hfin _ _)).2 hω'
    rw [ENNReal.toReal_add hESfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hτ.le] at h1
    show τ ≤ |f (fun j => X j ω) - ∫ ω', f (fun j => X j ω') ∂μ|
    rw [hEf, abs_of_nonneg (by simp only [f]; linarith)]
    simp only [f]
    linarith
  have hsq := measure_radTr_gt_le_sq (𝓗 := 𝓗) (N := N) hXm hX h𝓗c h𝓗m hF hFenv τ
    (ESt + ENNReal.ofReal τ)
  have hsub2 : {ω | 2 * ES + 3 * ENNReal.ofReal τ < sRad 𝓗 F τ N X Finset.univ ω} ⊆
      {ω | 2 * (ESt + ENNReal.ofReal τ) + ENNReal.ofReal τ <
        radTr 𝓗 F τ N Finset.univ fun i => X i ω} := by
    intro ω hω
    refine lt_of_le_of_lt ?_ (show _ < sRad 𝓗 F τ N X Finset.univ ω from hω)
    have hle : ESt ≤ ES := lintegral_mono fun ω => radTr_le_radAvg F τ _ _
    calc 2 * (ESt + ENNReal.ofReal τ) + ENNReal.ofReal τ = 2 * ESt + 3 * ENNReal.ofReal τ := by
          ring
      _ ≤ 2 * ES + 3 * ENNReal.ofReal τ := by gcongr
  have hτ2 : (0 : ℝ) < τ ^ 2 := by positivity
  calc μ {ω | 2 * ES + 3 * ENNReal.ofReal τ < sRad 𝓗 F τ N X Finset.univ ω}
      ≤ μ {ω | ESt + ENNReal.ofReal τ < radTr 𝓗 F τ N Finset.univ fun i => X i ω} ^ 2 :=
        (measure_mono hsub2).trans hsq
    _ ≤ ENNReal.ofReal (V / τ ^ 2) ^ 2 := by
        gcongr
        exact (measure_mono hsub).trans hcheb
    _ = ENNReal.ofReal ((V / τ ^ 2) ^ 2) := (ENNReal.ofReal_pow (by positivity) 2).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_pow, ← pow_mul]
        exact div_le_div_of_nonneg_right hV2 (by positivity)

end Tail

/-! ### Dyadic series -/

section Series

/-- `√(2^m)`, the normalization at the dyadic sample size `2^m`. -/
noncomputable def dyRoot (m : ℕ) : ℝ := √((2 ^ m : ℕ) : ℝ)

theorem dyRoot_pos (m : ℕ) : 0 < dyRoot m := Real.sqrt_pos.2 (by positivity)

theorem dyRoot_sq (m : ℕ) : dyRoot m ^ 2 = 2 ^ m := by
  rw [dyRoot, Real.sq_sqrt (by positivity)]
  push_cast
  rfl

theorem dyRoot_add (k m : ℕ) : dyRoot (k + m) = √((2 : ℝ) ^ k) * dyRoot m := by
  rw [dyRoot, dyRoot, ← Real.sqrt_mul (by positivity)]
  push_cast
  rw [pow_add]

theorem sqrt_two_pow (k : ℕ) : √((2 : ℝ) ^ k) = √2 ^ k := by
  rw [show (2 : ℝ) ^ k = (√2 ^ k) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)], Real.sqrt_sq (by positivity)]

/-- `∑_m 2^m 1{2^m < b} ≤ 2b`. -/
theorem tsum_ite_two_pow_le (b : ℝ) :
    ∑' m : ℕ, ENNReal.ofReal (if (2 : ℝ) ^ m < b then 2 ^ m else 0) ≤ ENNReal.ofReal (2 * b) := by
  classical
  have hex : ∃ m : ℕ, b ≤ (2 : ℝ) ^ m := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  set M := Nat.find hex
  have hzero : ∀ m ∉ Finset.range M,
      ENNReal.ofReal (if (2 : ℝ) ^ m < b then 2 ^ m else 0) = 0 := by
    intro m hm
    have hmM : M ≤ m := by simpa using hm
    have : b ≤ (2 : ℝ) ^ m := (Nat.find_spec hex).trans (pow_le_pow_right₀ (by norm_num) hmM)
    simp [not_lt.2 this]
  rw [tsum_eq_sum hzero]
  rcases Nat.eq_zero_or_pos M with h0 | hM
  · rw [h0, Finset.range_zero, Finset.sum_empty]
    exact bot_le
  have hpos : ∀ m ∈ Finset.range M,
      ENNReal.ofReal (if (2 : ℝ) ^ m < b then 2 ^ m else 0) = ENNReal.ofReal ((2 : ℝ) ^ m) := by
    intro m hm
    have : ¬ b ≤ (2 : ℝ) ^ m := Nat.find_min hex (Finset.mem_range.1 hm)
    simp [lt_of_not_ge this]
  rw [Finset.sum_congr rfl hpos, ← ENNReal.ofReal_sum_of_nonneg fun m _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have hgeom : ∑ m ∈ Finset.range M, (2 : ℝ) ^ m = 2 ^ M - 1 := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  rw [hgeom]
  have hlt : (2 : ℝ) ^ (M - 1) < b := lt_of_not_ge (Nat.find_min hex (by omega))
  have : (2 : ℝ) ^ M = 2 * 2 ^ (M - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  linarith

/-- `∑_m (a / √(2^m)) 1{a ≤ √(2^m)} ≤ 4`. -/
theorem tsum_ite_div_dyRoot_le {a : ℝ} (ha : 0 ≤ a) :
    ∑' m : ℕ, ENNReal.ofReal (if a ≤ dyRoot m then a / dyRoot m else 0) ≤ 4 := by
  classical
  have hex : ∃ m : ℕ, a ≤ dyRoot m := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a ^ 2) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    rw [dyRoot, Real.le_sqrt ha (by positivity)]
    push_cast
    exact hn.le
  set M := Nat.find hex
  set f : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (if a ≤ dyRoot m then a / dyRoot m else 0)
  have hzero : ∀ m ∈ Finset.range M, f m = 0 := by
    intro m hm
    have : ¬ a ≤ dyRoot m := Nat.find_min hex (Finset.mem_range.1 hm)
    simp [f, this]
  set q : ℝ := (√2)⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hsq : (4 : ℝ) / 3 ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hq1 : q ≤ 3 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hshift : ∀ k, f (k + M) ≤ ENNReal.ofReal (q ^ k) := by
    intro k
    simp only [f]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with h
    · rw [dyRoot_add, sqrt_two_pow, div_le_iff₀ (mul_pos (by positivity) (dyRoot_pos M))]
      have hM := Nat.find_spec hex
      calc a ≤ dyRoot M := hM
        _ = q ^ k * (√2 ^ k * dyRoot M) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]
    · positivity
  have hsum : ∑' k, (f (k + M)) ≤ 4 := by
    refine (ENNReal.tsum_le_tsum hshift).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_geometric_of_lt_one hq0 (by linarith)), tsum_geometric_of_lt_one hq0
        (by linarith)]
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  rw [← (ENNReal.summable).sum_add_tsum_nat_add' (k := M), Finset.sum_eq_zero hzero, zero_add]
  exact hsum

end Series

/-! ### Summing the tail bounds over the dyadic sample sizes -/

section DyadicSum

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- The event `U_{2^m} > 2 E U_{2^m} + 3t`. -/
def dyEvent (μ : Measure Ω) (𝓗 : Set (𝒳 → ℝ)) (X : ℕ → Ω → 𝒳) (t : ℝ) (m : ℕ) : Set Ω :=
  {ω | 2 * ∫⁻ ω', radSup 𝓗 (fun i : Fin (2 ^ m) => X i ω') ∂μ + 3 * ENNReal.ofReal t <
    radSup 𝓗 (fun i : Fin (2 ^ m) => X i ω)}

omit [MeasurableSpace 𝒳] in
theorem ofReal_sq_eq (y : ℝ) : ENNReal.ofReal y ^ 2 = ENNReal.ofReal (max y 0 ^ 2) := by
  rw [ENNReal.ofReal_pow (le_max_right _ _)]
  congr 1
  rcases le_total y 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  · rw [max_eq_left h]

theorem measure_dyEvent_le (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (h𝓗c : 𝓗.Countable) (h𝓗m : ∀ h ∈ 𝓗, Measurable h) {F : 𝒳 → ℝ} (hF : Measurable F)
    (hFenv : ∀ h ∈ 𝓗, ∀ y, |h y| ≤ F y) {t : ℝ} (ht : 0 < t) {B : ℝ} (m : ℕ)
    (hB : (∫⁻ ω, radSup 𝓗 (fun i : Fin (2 ^ m) => X i ω) ∂μ).toReal ≤ B) :
    μ (dyEvent μ 𝓗 X t m) ≤ 2 ^ m * μ {ω | t * dyRoot m < F (X 0 ω)} +
      ENNReal.ofReal (B / t ^ 4) *
        ENNReal.ofReal ((∫ ω, truncEnv F (t * dyRoot m) (X 0 ω) ^ 3 ∂μ) / dyRoot m) := by
  classical
  have hXs : Measurable fun ω (i : ℕ) => X i ω := measurable_pi_iff.2 hXm
  set N := 2 ^ m with hN
  set r := dyRoot m with hr
  have hr0 : 0 < r := dyRoot_pos m
  set S : Ω → ℝ≥0∞ := fun ω => radAvg 𝓗 N Finset.univ fun i => X i ω with hS
  have hSm : Measurable S := (measurable_radAvg h𝓗c h𝓗m _).comp hXs
  set c := ENNReal.ofReal r⁻¹ with hc
  have hc0 : c ≠ 0 := by simpa [hc] using hr0
  have hcT : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hU : ∀ ω, radSup 𝓗 (fun i : Fin N => X i ω) = c * S ω := fun ω =>
    radSup_eq (x := fun i => X i ω)
  have hEU : ∫⁻ ω, radSup 𝓗 (fun i : Fin N => X i ω) ∂μ = c * ∫⁻ ω, S ω ∂μ := by
    simp_rw [hU]
    exact lintegral_const_mul _ hSm
  set τ := t * r with hτ
  have hτ0 : 0 < τ := mul_pos ht hr0
  have hcτ : c * ENNReal.ofReal τ = ENNReal.ofReal t := by
    rw [hc, ← ENNReal.ofReal_mul (by positivity), hτ]
    congr 1
    field_simp
  have hsub : dyEvent μ 𝓗 X t m ⊆ (⋃ i : Fin N, {ω | τ < F (X i ω)}) ∪
      {ω | 2 * ∫⁻ ω', S ω' ∂μ + 3 * ENNReal.ofReal τ < sRad 𝓗 F τ N X Finset.univ ω} := by
    intro ω hω
    have hω' : 2 * ∫⁻ ω', radSup 𝓗 (fun i : Fin N => X i ω') ∂μ + 3 * ENNReal.ofReal t <
        radSup 𝓗 (fun i : Fin N => X i ω) := hω
    by_cases hall : ∀ i : Fin N, F (X i ω) ≤ τ
    · right
      show 2 * ∫⁻ ω', S ω' ∂μ + 3 * ENNReal.ofReal τ < sRad 𝓗 F τ N X Finset.univ ω
      rw [sRad, radTr_eq_radAvg F τ _ _ fun i _ => hall i]
      rw [hEU, hU, ← hcτ, show 2 * (c * ∫⁻ ω', S ω' ∂μ) + 3 * (c * ENNReal.ofReal τ) =
        c * (2 * ∫⁻ ω', S ω' ∂μ + 3 * ENNReal.ofReal τ) by ring] at hω'
      exact lt_of_not_ge fun hle => absurd hω' (not_lt.2 (mul_le_mul_of_nonneg_left hle bot_le))
    · left
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact Set.mem_iUnion.2 ⟨i, hi⟩
  have hFi : ∀ i : Fin N, μ {ω | τ < F (X i ω)} = μ {ω | τ < F (X 0 ω)} := fun i =>
    (hident i).measure_mem_eq (s := F ⁻¹' Set.Ioi τ) (hF measurableSet_Ioi)
  have hkey := measure_lt_sRad_le (N := N) hXm hX hident h𝓗c h𝓗m hF hFenv hτ0
  set A := ∫ ω, truncEnv F τ (X 0 ω) ^ 3 ∂μ with hA
  have hA0 : 0 ≤ A := integral_nonneg fun ω => pow_nonneg (truncEnv_nonneg F τ _) 3
  have hES : (∫⁻ ω, S ω ∂μ).toReal =
      r * (∫⁻ ω, radSup 𝓗 (fun i : Fin N => X i ω) ∂μ).toReal := by
    rw [hEU, ENNReal.toReal_mul, hc, ENNReal.toReal_ofReal (by positivity), ← mul_assoc,
      mul_inv_cancel₀ hr0.ne', one_mul]
  have hNr : ((N : ℕ) : ℝ) = r ^ 2 := by
    rw [hr, dyRoot_sq, hN]
    push_cast
    rfl
  have hkey' : ENNReal.ofReal (N * A * (∫⁻ ω, S ω ∂μ).toReal / τ ^ 4) ≤
      ENNReal.ofReal (B / t ^ 4) * ENNReal.ofReal (A / r) := by
    rw [← ENNReal.ofReal_mul (by
      have : 0 ≤ (∫⁻ ω, radSup 𝓗 (fun i : Fin N => X i ω) ∂μ).toReal := ENNReal.toReal_nonneg
      have : 0 ≤ B := this.trans hB
      positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hES, hNr, hτ]
    have heq : r ^ 2 * A * (r * (∫⁻ ω, radSup 𝓗 (fun i : Fin N => X i ω) ∂μ).toReal) /
        (t * r) ^ 4 = (∫⁻ ω, radSup 𝓗 (fun i : Fin N => X i ω) ∂μ).toReal / t ^ 4 * (A / r) := by
      field_simp
    rw [heq]
    gcongr
  calc μ (dyEvent μ 𝓗 X t m)
      ≤ μ (⋃ i : Fin N, {ω | τ < F (X i ω)}) +
        μ {ω | 2 * ∫⁻ ω', S ω' ∂μ + 3 * ENNReal.ofReal τ < sRad 𝓗 F τ N X Finset.univ ω} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ∑ i : Fin N, μ {ω | τ < F (X i ω)} + ENNReal.ofReal (B / t ^ 4) * ENNReal.ofReal (A / r) :=
        add_le_add (measure_iUnion_fintype_le _ _) (hkey.trans hkey')
    _ = _ := by
        rw [Finset.sum_congr rfl fun i _ => hFi i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hN]
        push_cast
        rfl

/-- Summation of the tail bounds over the dyadic sample sizes `2^m`, for a level `t > 0` and a
bound `B` on the expectations `E U_{2^m}`. -/
theorem tsum_measure_dyEvent_le (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (h𝓗c : 𝓗.Countable) (h𝓗m : ∀ h ∈ 𝓗, Measurable h) {F : 𝒳 → ℝ} (hF : Measurable F)
    (hFenv : ∀ h ∈ 𝓗, ∀ y, |h y| ≤ F y) {t : ℝ} (ht : 0 < t) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m, (∫⁻ ω, radSup 𝓗 (fun i : Fin (2 ^ m) => X i ω) ∂μ).toReal ≤ B) :
    ∑' m, μ (dyEvent μ 𝓗 X t m) ≤ (ENNReal.ofReal (2 / t ^ 2) + ENNReal.ofReal (4 * B / t ^ 3)) *
      ∫⁻ ω, ENNReal.ofReal (F (X 0 ω)) ^ 2 ∂μ := by
  classical
  have hF0 : Measurable fun ω => F (X 0 ω) := hF.comp (hXm 0)
  have hσm : Measurable fun ω => ENNReal.ofReal (F (X 0 ω)) ^ 2 :=
    (ENNReal.measurable_ofReal.comp hF0).pow_const 2
  set σ2 := ∫⁻ ω, ENNReal.ofReal (F (X 0 ω)) ^ 2 ∂μ
  -- the first series
  have hs : ∀ m : ℕ, MeasurableSet {ω | t * dyRoot m < F (X 0 ω)} := fun m =>
    measurableSet_lt measurable_const hF0
  have h1 : ∑' m : ℕ, (2 : ℝ≥0∞) ^ m * μ {ω | t * dyRoot m < F (X 0 ω)} ≤
      ENNReal.ofReal (2 / t ^ 2) * σ2 := by
    have heq : ∀ m : ℕ, (2 : ℝ≥0∞) ^ m * μ {ω | t * dyRoot m < F (X 0 ω)} =
        ∫⁻ ω, Set.indicator {ω | t * dyRoot m < F (X 0 ω)} (fun _ => (2 : ℝ≥0∞) ^ m) ω ∂μ :=
      fun m => (lintegral_indicator_const (hs m) _).symm
    simp_rw [heq]
    rw [← lintegral_tsum fun m => (measurable_const.indicator (hs m)).aemeasurable,
      ← lintegral_const_mul _ hσm]
    refine lintegral_mono fun ω => ?_
    set y := max (F (X 0 ω)) 0
    have hpt : ∀ m : ℕ, Set.indicator {ω | t * dyRoot m < F (X 0 ω)} (fun _ => (2 : ℝ≥0∞) ^ m) ω
        ≤ ENNReal.ofReal (if (2 : ℝ) ^ m < (y / t) ^ 2 then 2 ^ m else 0) := by
      intro m
      by_cases hm : t * dyRoot m < F (X 0 ω)
      · rw [Set.indicator_of_mem (show ω ∈ {ω | t * dyRoot m < F (X 0 ω)} from hm)]
        have hy : F (X 0 ω) = y := (max_eq_left (le_trans (by
          have := dyRoot_pos m; positivity) hm.le)).symm
        have hlt : dyRoot m < y / t := by
          rw [lt_div_iff₀ ht, ← hy, mul_comm]
          exact hm
        have h2 : (2 : ℝ) ^ m < (y / t) ^ 2 := by
          rw [← dyRoot_sq]
          exact pow_lt_pow_left₀ hlt (dyRoot_pos m).le (by norm_num)
        rw [ite_eq_left h2, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | t * dyRoot m < F (X 0 ω)} from hm)]
        exact bot_le
    refine (ENNReal.tsum_le_tsum hpt).trans ((tsum_ite_two_pow_le _).trans (le_of_eq ?_))
    rw [ofReal_sq_eq, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [y]
    field_simp
  -- the second series
  have h2 : ∑' m : ℕ, ENNReal.ofReal (B / t ^ 4) *
      ENNReal.ofReal ((∫ ω, truncEnv F (t * dyRoot m) (X 0 ω) ^ 3 ∂μ) / dyRoot m) ≤
      ENNReal.ofReal (4 * B / t ^ 3) * σ2 := by
    rw [ENNReal.tsum_mul_left]
    have hint : ∀ m : ℕ, ENNReal.ofReal ((∫ ω, truncEnv F (t * dyRoot m) (X 0 ω) ^ 3 ∂μ) /
        dyRoot m) = ∫⁻ ω, ENNReal.ofReal (truncEnv F (t * dyRoot m) (X 0 ω) ^ 3 / dyRoot m) ∂μ := by
      intro m
      rw [← integral_div]
      refine ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun ω => by
        have := truncEnv_nonneg F (t * dyRoot m) (X 0 ω)
        have := dyRoot_pos m
        positivity)
      refine integrable_of_abs_le ((((measurable_truncEnv hF _).comp (hXm 0)).pow_const 3).div_const
        _) (C := (t * dyRoot m) ^ 3 / dyRoot m) fun ω => ?_
      have h0 := truncEnv_nonneg F (t * dyRoot m) (X 0 ω)
      have hle := truncEnv_le F (mul_pos ht (dyRoot_pos m)).le (X 0 ω)
      rw [abs_of_nonneg (by have := dyRoot_pos m; positivity)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hle 3) (dyRoot_pos m).le
    simp_rw [hint]
    rw [← lintegral_tsum (f := fun m ω =>
      ENNReal.ofReal (truncEnv F (t * dyRoot m) (X 0 ω) ^ 3 / dyRoot m)) fun m =>
      (ENNReal.measurable_ofReal.comp
      ((((measurable_truncEnv hF _).comp (hXm 0)).pow_const 3).div_const _)).aemeasurable]
    have hpt : ∀ ω, ∑' m : ℕ, ENNReal.ofReal (truncEnv F (t * dyRoot m) (X 0 ω) ^ 3 / dyRoot m) ≤
        ENNReal.ofReal (4 * t) * ENNReal.ofReal (F (X 0 ω)) ^ 2 := by
      intro ω
      set y := max (F (X 0 ω)) 0
      have hy0 : 0 ≤ y := le_max_right _ _
      have hterm : ∀ m : ℕ, ENNReal.ofReal (truncEnv F (t * dyRoot m) (X 0 ω) ^ 3 / dyRoot m) ≤
          ENNReal.ofReal (t * y ^ 2) *
            ENNReal.ofReal (if y / t ≤ dyRoot m then y / t / dyRoot m else 0) := by
        intro m
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hr := dyRoot_pos m
        unfold truncEnv
        split_ifs with h1 h2
        · rw [show max (F (X 0 ω)) 0 = y from rfl]
          field_simp
          rfl
        · exfalso
          apply h2
          rw [div_le_iff₀ ht, mul_comm]
          exact max_le h1 (by positivity)
        · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
          positivity
        · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
            le_refl]
      refine (ENNReal.tsum_le_tsum hterm).trans ?_
      rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul_of_nonneg_left (tsum_ite_div_dyRoot_le (by positivity)) bot_le).trans
        (le_of_eq ?_)
      rw [ofReal_sq_eq, ← ENNReal.ofReal_mul (by positivity),
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    refine (mul_le_mul_of_nonneg_left (lintegral_mono hpt) bot_le).trans (le_of_eq ?_)
    rw [lintegral_const_mul _ hσm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  calc ∑' m, μ (dyEvent μ 𝓗 X t m)
      ≤ ∑' m : ℕ, ((2 : ℝ≥0∞) ^ m * μ {ω | t * dyRoot m < F (X 0 ω)} +
        ENNReal.ofReal (B / t ^ 4) *
          ENNReal.ofReal ((∫ ω, truncEnv F (t * dyRoot m) (X 0 ω) ^ 3 ∂μ) / dyRoot m)) :=
        ENNReal.tsum_le_tsum fun m => measure_dyEvent_le hXm hX hident h𝓗c h𝓗m hF hFenv ht m
          (hB m)
    _ = _ := ENNReal.tsum_add
    _ ≤ ENNReal.ofReal (2 / t ^ 2) * σ2 + ENNReal.ofReal (4 * B / t ^ 3) * σ2 := add_le_add h1 h2
    _ = _ := (add_mul _ _ _).symm

end DyadicSum

/-! ### The limsup bound -/

section Limsup

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] in
/-- An eventual bound along the dyadic sizes `2^m` gives an eventual bound for all sizes,
up to the factor `√2`. -/
theorem eventually_radSup_le_of_dyadic {ω : Ω} {c : ℝ≥0∞}
    (h : ∀ᶠ m in atTop, radSup 𝓗 (fun i : Fin (2 ^ m) => X i ω) ≤ c) :
    ∀ᶠ k in atTop, radSup 𝓗 (fun i : Fin k => X i ω) ≤ ENNReal.ofReal √2 * c := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨2 ^ M, fun k hk => ?_⟩
  have hk0 : k ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos M) hk).ne'
  refine (radSup_le_sqrt_two_mul (fun i => X i ω) hk0).trans ?_
  have : M ≤ Nat.log 2 k + 1 := (Nat.le_log_of_pow_le (by norm_num) hk).trans (Nat.le_succ _)
  exact mul_le_mul_of_nonneg_left (hM _ this) bot_le

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] in
theorem eventually_dyadic_of_eventually {p : ℕ → Prop} (h : ∀ᶠ k in atTop, p k) :
    ∀ᶠ m in atTop, p (2 ^ m) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨K, fun m hm => hK _ (hm.trans (Nat.lt_two_pow_self).le)⟩

theorem sqrt_two_mul_two_le_three : ENNReal.ofReal √2 * 2 ≤ 3 := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- **Problem 2.9.7** (pp. 277–278) of van der Vaart and Wellner (2023), for Rademacher
multipliers and a countable class with square-integrable envelope: almost surely,
`limsup_k U_k ≤ 3 limsup_k E U_k`, where `U_k = E_e sup_{h ∈ 𝓗} |k^{-1/2} ∑_{i<k} eᵢ h(Xᵢ)|`
is the Rademacher average of the first `k` observations, with the constant `K = 3` (this
library's; it improves the `6√2` of Corollary 2.9.9's first display, so that display follows
for Rademacher multipliers). Specialized to Rademacher multipliers and to processes
`Zᵢ = (h(Xᵢ))_{h∈𝓗}` with countable `𝓗`; countability makes `U_k` measurable, so the book's
outer expectations are ordinary integrals, and the envelope condition is equivalent to
`E*‖Z₁‖²_𝓗 < ∞`. -/
theorem ae_limsup_radSup_le (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (h𝓗c : 𝓗.Countable) (h𝓗m : ∀ h ∈ 𝓗, Measurable h) {F : 𝒳 → ℝ} (hF : Measurable F)
    (hFenv : ∀ h ∈ 𝓗, ∀ y, |h y| ≤ F y)
    (hF2 : ∫⁻ ω, ENNReal.ofReal (F (X 0 ω)) ^ 2 ∂μ < ⊤) :
    ∀ᵐ ω ∂μ, limsup (fun k => radSup 𝓗 (fun i : Fin k => X i ω)) atTop ≤
      3 * limsup (fun k => ∫⁻ ω, radSup 𝓗 (fun i : Fin k => X i ω) ∂μ) atTop := by
  classical
  set u : ℕ → ℝ≥0∞ := fun k => ∫⁻ ω, radSup 𝓗 (fun i : Fin k => X i ω) ∂μ with hu
  set L := limsup u atTop with hL_def
  by_cases hL : L = ∞
  · refine Eventually.of_forall fun ω => ?_
    rw [hL, ENNReal.mul_top (by norm_num)]
    exact le_top
  -- a uniform bound for the expectations along the dyadic sizes
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ m, (u (2 ^ m)).toReal ≤ B := by
    have hlt : L < L + 1 := ENNReal.lt_add_right hL one_ne_zero
    obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlt)
    refine ⟨(L + 1).toReal + ∑ k ∈ Finset.range K, (u k).toReal, by positivity, fun m => ?_⟩
    by_cases hm : K ≤ 2 ^ m
    · exact (ENNReal.toReal_mono (by simpa using hL) (hK _ hm).le).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (Finset.single_le_sum (f := fun k => (u k).toReal) (fun k _ => ENNReal.toReal_nonneg)
        (Finset.mem_range.2 (not_le.1 hm))).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  -- Borel–Cantelli at the levels `t = 1/(n+1)`
  have hBC : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ω ∉ dyEvent μ 𝓗 X (1 / ((n : ℝ) + 1)) m := by
    intro n
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (tsum_measure_dyEvent_le hXm hX hident
      h𝓗c h𝓗m hF hFenv (by positivity) hB0 hB))
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      hF2.ne
  filter_upwards [ae_all_iff.2 hBC] with ω hω
  set e : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1)) with he
  have hbound : ∀ n, limsup (fun k => radSup 𝓗 (fun i : Fin k => X i ω)) atTop ≤
      ENNReal.ofReal √2 * (2 * (L + e n) + 3 * e n) := by
    intro n
    have hpos : 0 < e n := ENNReal.ofReal_pos.2 (by positivity)
    have hlt : L < L + e n := ENNReal.lt_add_right hL hpos.ne'
    have hev := eventually_dyadic_of_eventually (eventually_lt_of_limsup_lt hlt)
    have hdy : ∀ᶠ m in atTop,
        radSup 𝓗 (fun i : Fin (2 ^ m) => X i ω) ≤ 2 * (L + e n) + 3 * e n := by
      filter_upwards [hω n, hev] with m hm hm'
      have hm2 : ¬ (2 * u (2 ^ m) + 3 * e n < radSup 𝓗 (fun i : Fin (2 ^ m) => X i ω)) := hm
      refine (not_lt.1 hm2).trans ?_
      gcongr
    exact limsup_le_of_le (h := eventually_radSup_le_of_dyadic hdy)
  have hlim : Tendsto (fun n => ENNReal.ofReal √2 * (2 * (L + e n) + 3 * e n)) atTop
      (𝓝 (ENNReal.ofReal √2 * (2 * (L + 0) + 3 * 0))) := by
    have h0 : Tendsto e atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [he] using this
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
    exact (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h0) (Or.inr (by norm_num))).add
      (ENNReal.Tendsto.const_mul h0 (Or.inr (by norm_num)))
  refine (ge_of_tendsto' hlim hbound).trans ?_
  simp only [add_zero, mul_zero]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right sqrt_two_mul_two_le_three bot_le

end Limsup

/-! ### The bound for the expected supremum -/

section Supremum

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

theorem geom_two_add_one (J : ℕ) : ∑ j ∈ Finset.range J, (2 : ℝ≥0∞) ^ j + 1 = 2 ^ J := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ, mul_two]

/-- A discrete layer-cake bound: `y ≤ c₀ + d + ∑_j d 2^j 1{y > c₀ + d 2^j}`. -/
theorem le_add_tsum_ite {y c₀ d : ℝ≥0∞} (hc₀ : c₀ ≠ ∞) (hd0 : d ≠ 0) (hdt : d ≠ ∞) :
    y ≤ c₀ + d + ∑' j : ℕ, if c₀ + d * 2 ^ j < y then d * 2 ^ j else 0 := by
  classical
  by_cases h : y ≤ c₀ + d
  · exact le_add_right h
  push Not at h
  by_cases hy : y = ∞
  · have hall : ∀ j : ℕ, (if c₀ + d * 2 ^ j < y then d * 2 ^ j else 0) = d * 2 ^ j := fun j => by
      rw [hy, ite_eq_left (lt_top_iff_ne_top.2 (ENNReal.add_ne_top.2
        ⟨hc₀, ENNReal.mul_ne_top hdt (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)⟩))]
    have htop : ∑' j : ℕ, d * 2 ^ j = ∞ := by
      refine top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero hd0).symm.le.trans
        (ENNReal.tsum_le_tsum fun j => ?_))
      exact le_mul_of_one_le_right bot_le (one_le_pow₀ (by norm_num))
    simp_rw [hall, htop, add_top]
    exact le_top
  have hex : ∃ J : ℕ, y ≤ c₀ + d * 2 ^ J := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (y.toReal / d.toReal) (by norm_num : (1 : ℝ) < 2)
    refine ⟨J, le_trans ?_ le_add_self⟩
    have hdpos : 0 < d.toReal := ENNReal.toReal_pos hd0 hdt
    rw [← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_toReal hdt,
      show (2 : ℝ≥0∞) ^ J = ENNReal.ofReal (2 ^ J) by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_lt_iff₀ hdpos] at hJ
    linarith
  set J := Nat.find hex
  have hJ : y ≤ c₀ + d * 2 ^ J := Nat.find_spec hex
  have hlt : ∀ j ∈ Finset.range J, (if c₀ + d * 2 ^ j < y then d * 2 ^ j else 0) = d * 2 ^ j :=
    fun j hj => ite_eq_left (lt_of_not_ge (Nat.find_min hex (Finset.mem_range.1 hj)))
  calc y ≤ c₀ + d * 2 ^ J := hJ
    _ = c₀ + d + ∑ j ∈ Finset.range J, d * 2 ^ j := by
        rw [← geom_two_add_one J, mul_add, mul_one, Finset.mul_sum]
        ring
    _ = c₀ + d + ∑ j ∈ Finset.range J, (if c₀ + d * 2 ^ j < y then d * 2 ^ j else 0) := by
        rw [Finset.sum_congr rfl hlt]
    _ ≤ _ := add_le_add le_rfl (ENNReal.sum_le_tsum _)

omit [MeasurableSpace 𝒳] in
theorem radSup_fin_zero (x : ℕ → 𝒳) : radSup 𝓗 (fun i : Fin 0 => x i) = 0 := by
  simp [radSup]

theorem measurable_radSup (h𝓗c : 𝓗.Countable) (h𝓗m : ∀ h ∈ 𝓗, Measurable h)
    (hXm : ∀ i, Measurable (X i)) (k : ℕ) :
    Measurable fun ω => radSup 𝓗 (fun i : Fin k => X i ω) := by
  have : (fun ω => radSup 𝓗 (fun i : Fin k => X i ω)) = fun ω =>
      ENNReal.ofReal (√(k : ℝ))⁻¹ * radAvg 𝓗 k Finset.univ (fun i => X i ω) :=
    funext fun ω => radSup_eq (fun i => X i ω)
  rw [this]
  exact ((measurable_radAvg h𝓗c h𝓗m _).comp (measurable_pi_iff.2 hXm)).const_mul _

/-- **Corollary 2.9.9**, second assertion (p. 274), of van der Vaart and Wellner (2023), for
Rademacher multipliers and a countable class with envelope `F`:
`E sup_k U_k ≤ 12 sup_k E U_k + 17 (E F(X₀)²)^{1/2}`,
where `U_k = E_e sup_{h ∈ 𝓗} |k^{-1/2} ∑_{i<k} eᵢ h(Xᵢ)|`, with `C₁ = 12`, `C₂ = 17` (this
library's constants; the book's `C` is an unspecified universal constant), proved by the route
of Problems 2.9.7–2.9.8 (pp. 277–279) and a discrete layer-cake bound. Specialized to
Rademacher multipliers and to processes `Zᵢ = (h(Xᵢ))_{h∈𝓗}` with countable `𝓗`; countability
makes `U_k` measurable, so the book's outer expectations are ordinary integrals, and the
envelope condition is equivalent to `E*‖Z₁‖²_𝓗 < ∞`. -/
theorem lintegral_iSup_radSup_le (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (h𝓗c : 𝓗.Countable) (h𝓗m : ∀ h ∈ 𝓗, Measurable h) {F : 𝒳 → ℝ} (hF : Measurable F)
    (hFenv : ∀ h ∈ 𝓗, ∀ y, |h y| ≤ F y) :
    ∫⁻ ω, ⨆ k, radSup 𝓗 (fun i : Fin k => X i ω) ∂μ ≤
      12 * (⨆ k, ∫⁻ ω, radSup 𝓗 (fun i : Fin k => X i ω) ∂μ) +
        17 * (∫⁻ ω, ENNReal.ofReal (F (X 0 ω)) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  classical
  set M := ⨆ k, ∫⁻ ω, radSup 𝓗 (fun i : Fin k => X i ω) ∂μ with hM_def
  set σ2 := ∫⁻ ω, ENNReal.ofReal (F (X 0 ω)) ^ 2 ∂μ with hσ2_def
  by_cases hM : M = ∞
  · rw [hM, ENNReal.mul_top (by norm_num), top_add]
    exact le_top
  by_cases hσ : σ2 = ∞
  · rw [hσ, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (by norm_num), add_top]
    exact le_top
  set Y : Ω → ℝ≥0∞ := fun ω => ⨆ m, radSup 𝓗 (fun i : Fin (2 ^ m) => X i ω) with hY
  have hYm : Measurable Y := Measurable.iSup fun m => measurable_radSup h𝓗c h𝓗m hXm _
  have hsupU : ∀ ω, ⨆ k, radSup 𝓗 (fun i : Fin k => X i ω) ≤ ENNReal.ofReal √2 * Y ω := by
    intro ω
    refine iSup_le fun k => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · rw [radSup_fin_zero (fun i => X i ω)]
      exact bot_le
    · exact (radSup_le_sqrt_two_mul (fun i => X i ω) hk).trans
        (mul_le_mul_of_nonneg_left (le_iSup (fun m => radSup 𝓗 (fun i : Fin (2 ^ m) =>
          X i ω)) _) bot_le)
  set B := M.toReal with hB_def
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hBm : ∀ m, (∫⁻ ω, radSup 𝓗 (fun i : Fin (2 ^ m) => X i ω) ∂μ).toReal ≤ B := fun m =>
    ENNReal.toReal_mono hM (le_iSup (fun k => ∫⁻ ω, radSup 𝓗 (fun i : Fin k => X i ω) ∂μ) _)
  -- the tail bound for the dyadic supremum
  have hT : ∀ t : ℝ, 0 < t → μ {ω | 2 * M + 3 * ENNReal.ofReal t < Y ω} ≤
      (ENNReal.ofReal (2 / t ^ 2) + ENNReal.ofReal (4 * B / t ^ 3)) * σ2 := by
    intro t ht
    refine le_trans (measure_mono ?_) ((measure_iUnion_le _).trans
      (tsum_measure_dyEvent_le hXm hX hident h𝓗c h𝓗m hF hFenv ht hB0 hBm))
    intro ω hω
    obtain ⟨m, hm⟩ := lt_iSup_iff.1 (show 2 * M + 3 * ENNReal.ofReal t < Y ω from hω)
    refine Set.mem_iUnion.2 ⟨m, lt_of_le_of_lt ?_ hm⟩
    gcongr
    exact le_iSup (fun k => ∫⁻ ω, radSup 𝓗 (fun i : Fin k => X i ω) ∂μ) _
  -- the layer-cake bound for every scale `a > 0`
  have hEY : ∀ a : ℝ, 0 < a → ∫⁻ ω, Y ω ∂μ ≤
      2 * M + 3 * ENNReal.ofReal a + 2 * ENNReal.ofReal (6 / a + 12 * B / a ^ 2) * σ2 := by
    intro a ha
    set d := 3 * ENNReal.ofReal a with hd
    have hd0 : d ≠ 0 := by simp [hd, ha]
    have hdt : d ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    have hc0 : 2 * M ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hM
    have hdj : ∀ j : ℕ, d * 2 ^ j = 3 * ENNReal.ofReal (a * 2 ^ j) := fun j => by
      rw [hd, mul_assoc, ENNReal.ofReal_mul ha.le, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]
    have hs : ∀ j : ℕ, MeasurableSet {ω | 2 * M + d * 2 ^ j < Y ω} := fun j =>
      measurableSet_lt measurable_const hYm
    have hpt : ∀ ω, Y ω ≤ 2 * M + d + ∑' j : ℕ,
        Set.indicator {ω | 2 * M + d * 2 ^ j < Y ω} (fun _ => d * 2 ^ j) ω := by
      intro ω
      refine (le_add_tsum_ite hc0 hd0 hdt).trans (le_of_eq ?_)
      congr 1
      refine tsum_congr fun j => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    have hterm : ∀ j : ℕ, d * 2 ^ j * μ {ω | 2 * M + d * 2 ^ j < Y ω} ≤
        ENNReal.ofReal (6 / a + 12 * B / a ^ 2) * σ2 * 2⁻¹ ^ j := by
      intro j
      have hj : 0 < a * 2 ^ j := by positivity
      rw [hdj]
      refine (mul_le_mul_of_nonneg_left (hT _ hj) bot_le).trans ?_
      rw [show 3 * ENNReal.ofReal (a * 2 ^ j) * ((ENNReal.ofReal (2 / (a * 2 ^ j) ^ 2) +
          ENNReal.ofReal (4 * B / (a * 2 ^ j) ^ 3)) * σ2) = 3 * ENNReal.ofReal (a * 2 ^ j) *
          (ENNReal.ofReal (2 / (a * 2 ^ j) ^ 2) + ENNReal.ofReal (4 * B / (a * 2 ^ j) ^ 3)) * σ2
          by ring, show ENNReal.ofReal (6 / a + 12 * B / a ^ 2) * σ2 * 2⁻¹ ^ j =
          ENNReal.ofReal (6 / a + 12 * B / a ^ 2) * 2⁻¹ ^ j * σ2 by ring]
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      rw [show (2⁻¹ : ℝ≥0∞) ^ j = ENNReal.ofReal ((1 / 2) ^ j) by
          rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
            ENNReal.ofReal_ofNat],
        show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have hpow : ((1 : ℝ) / 2) ^ j = 1 / 2 ^ j := by rw [div_pow, one_pow]
      rw [hpow]
      have h4 : (2 : ℝ) ^ j ≤ (2 ^ j) ^ 2 := by nlinarith
      have key : 3 * (a * 2 ^ j) * (2 / (a * 2 ^ j) ^ 2 + 4 * B / (a * 2 ^ j) ^ 3) =
          6 / a * (1 / 2 ^ j) + 12 * B / a ^ 2 * (1 / (2 ^ j) ^ 2) := by
        field_simp
        ring
      rw [key, add_mul]
      gcongr
    calc ∫⁻ ω, Y ω ∂μ ≤ ∫⁻ ω, (2 * M + d + ∑' j : ℕ,
          Set.indicator {ω | 2 * M + d * 2 ^ j < Y ω} (fun _ => d * 2 ^ j) ω) ∂μ :=
          lintegral_mono hpt
      _ = 2 * M + d + ∑' j : ℕ, d * 2 ^ j * μ {ω | 2 * M + d * 2 ^ j < Y ω} := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun j =>
              (measurable_const.indicator (hs j)).aemeasurable]
          simp_rw [lintegral_indicator_const (hs _)]
      _ ≤ 2 * M + d + ∑' j : ℕ, ENNReal.ofReal (6 / a + 12 * B / a ^ 2) * σ2 * 2⁻¹ ^ j :=
          add_le_add le_rfl (ENNReal.tsum_le_tsum hterm)
      _ = 2 * M + 3 * ENNReal.ofReal a + 2 * ENNReal.ofReal (6 / a + 12 * B / a ^ 2) * σ2 := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, hd]
          ring
  -- choice of the scale
  set s := √σ2.toReal with hs_def
  have hσs : σ2 = ENNReal.ofReal (s ^ 2) := by
    rw [hs_def, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hσ]
  have hσr : σ2 ^ (1 / 2 : ℝ) = ENNReal.ofReal s := by
    rw [hσs, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hMB : ENNReal.ofReal B = M := ENNReal.ofReal_toReal hM
  have hY8 : ∫⁻ ω, Y ω ∂μ ≤ 8 * M + 12 * ENNReal.ofReal s := by
    rcases (Real.sqrt_nonneg σ2.toReal).eq_or_lt with h0 | hpos
    · -- `σ2 = 0`
      have hσ0 : σ2 = 0 := by
        rw [hσs, show s = 0 from h0.symm]
        simp
      have h2M : ∫⁻ ω, Y ω ∂μ ≤ 2 * M := by
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        have h3 : (0 : ℝ) < ε / 3 := by positivity
        calc ∫⁻ ω, Y ω ∂μ ≤ 2 * M + 3 * ENNReal.ofReal (ε / 3) +
              2 * ENNReal.ofReal (6 / (ε / 3) + 12 * B / (ε / 3) ^ 2) * σ2 := hEY _ h3
          _ = 2 * M + ε := by
              rw [hσ0, mul_zero, add_zero, ← ENNReal.ofReal_coe_nnreal,
                show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
              congr 2
              field_simp
      calc ∫⁻ ω, Y ω ∂μ ≤ 2 * M := h2M
        _ ≤ 8 * M := mul_le_mul_of_nonneg_right (by norm_num) bot_le
        _ ≤ 8 * M + 12 * ENNReal.ofReal s := le_add_right le_rfl
    · have hs0 : 0 < s := hpos
      have e1 : 3 * ENNReal.ofReal (2 * s) = 6 * ENNReal.ofReal s := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← mul_assoc]
        norm_num
      have e2 : 2 * ENNReal.ofReal (6 / (2 * s) + 12 * B / (2 * s) ^ 2) * σ2 =
          6 * ENNReal.ofReal s + 6 * M := by
        rw [hσs, ← hMB, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 1
        field_simp
        ring
      calc ∫⁻ ω, Y ω ∂μ ≤ 2 * M + 3 * ENNReal.ofReal (2 * s) +
            2 * ENNReal.ofReal (6 / (2 * s) + 12 * B / (2 * s) ^ 2) * σ2 := hEY _ (by positivity)
        _ = 8 * M + 12 * ENNReal.ofReal s := by
            rw [e1, e2]
            ring
  calc ∫⁻ ω, ⨆ k, radSup 𝓗 (fun i : Fin k => X i ω) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal √2 * Y ω ∂μ :=
        lintegral_mono hsupU
    _ = ENNReal.ofReal √2 * ∫⁻ ω, Y ω ∂μ := lintegral_const_mul _ hYm
    _ ≤ ENNReal.ofReal √2 * (8 * M + 12 * ENNReal.ofReal s) :=
        mul_le_mul_of_nonneg_left hY8 bot_le
    _ ≤ 12 * M + 17 * σ2 ^ (1 / 2 : ℝ) := by
        rw [hσr, mul_add, ← mul_assoc, ← mul_assoc]
        have h8 : ENNReal.ofReal √2 * 8 ≤ 12 := by
          rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
            ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by
              norm_num]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
        have h12 : ENNReal.ofReal √2 * 12 ≤ 17 := by
          rw [show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,
            ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), show (17 : ℝ≥0∞) = ENNReal.ofReal 17 by
              norm_num]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
        exact add_le_add (mul_le_mul_of_nonneg_right h8 bot_le)
          (mul_le_mul_of_nonneg_right h12 bot_le)

end Supremum

end EmpiricalProcess
