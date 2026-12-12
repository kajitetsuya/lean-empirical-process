/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.PartitionExamples
import EmpiricalProcess.Symmetrization.Multiplier

/-!
# Monotone functions under an `L_{2,1}` envelope (Example 2.10.30)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10.6,
Example 2.10.30 (p. 294): the class of all nondecreasing `f : ℝ → ℝ` with `0 ≤ f ≤ F`, for a given
nondecreasing `F`, is `P`-Donsker provided `‖F‖_{2,1} < ∞`. Here
`‖F‖_{2,1} = ∫₀^∞ P(|F| > t)^{1/2} dt` (p. 267), the library's `lorentzNorm (P.map F) 2`.

The library's form of the example, `isDonskerL2_monotoneEnvelopeClass`, assumes the series
condition `∑ⱼ F(xⱼ) P(Xⱼ)^{1/2} < ∞` for the cells `X₀ = (−∞, x₀]`, `X_{j+1} = (xⱼ, x_{j+1}]` of
a nondecreasing sequence `xⱼ → ∞`. This file derives that condition from `‖F‖_{2,1} < ∞`, which
proves the book's statement.

## Main results

* `tsum_dyadic_rpow_half_le`: `∑_{j : 2^{−j−1} ≤ q} 2^{−j/2} ≤ C q^{1/2}` with
  `C = 2 (1 − 2^{−1/2})⁻¹`.
* `exists_dyadic_upperQuantiles`: for a law `P` on `ℝ` whose support is unbounded above, a
  nondecreasing sequence `yⱼ → ∞` with `P(yⱼ, ∞) ≤ 2^{−j−1} ≤ P[yⱼ, ∞)` (the upper quantiles
  `yⱼ = Q(1 − 2^{−j−1})`).
* `tsum_ofReal_mul_rpow_le_lorentzNorm`: for such `yⱼ` and nondecreasing `F`,
  `∑ⱼ F(yⱼ) 2^{−j/2} ≤ C ‖F‖_{2,1}`.
* `isDonskerL2_monotoneEnvelopeClass_of_lorentzNorm`: **Example 2.10.30** in the book's form.

## The proof

The book reduces to the uniform law by the quantile transformation and uses the dyadic cells
`(1 − 2^{−j}, 1 − 2^{−j−1}]`; the condition becomes `∑ⱼ F(Q(1 − 2^{−j−1})) 2^{−j/2} < ∞`, which
"by partial integration" is equivalent to `‖F‖_{2,1} < ∞` (p. 294). Here the cells are taken
directly on `ℝ` at the upper quantiles `yⱼ`, and partial integration is replaced by Tonelli's
theorem: `F(yⱼ) 2^{−j/2} = ∫₀^∞ 1{t < F(yⱼ)} 2^{−j/2} dt`, and if `t < F(yⱼ)` then
`P(F > t) ≥ P[yⱼ, ∞) ≥ 2^{−j−1}`, so `∑_{j : t < F(yⱼ)} 2^{−j/2} ≤ C P(F > t)^{1/2}`
(`tsum_dyadic_rpow_half_le`). If the support of `P` is bounded above, `P(b, ∞) = 0`, the cells
`xⱼ = b + j` make the series a single term.

## Deviations from the book

* Only the implication `‖F‖_{2,1} < ∞ ⇒` (series condition) is used; the converse, which the book
  also asserts ("if and only if", p. 294), is not formalized.
* The conclusion is `IsDonskerL2` (the library's `L₂(P)` form of the Donsker property, which
  implies the book's with an integrable envelope), as in `isDonskerL2_monotoneEnvelopeClass`.
* No sign condition on `F` is assumed: if `F < 0` somewhere the class is empty.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EmpiricalProcess

/-! ### A geometric sum -/

/-- `∑_{j : 2^{−j−1} ≤ q} (2^{−j})^{1/2} ≤ 2 (1 − 2^{−1/2})⁻¹ q^{1/2}`: the indices with
`2^{−j−1} ≤ q` form a tail `j ≥ j₀` with `2^{−j₀−1} ≤ q`. -/
theorem tsum_dyadic_rpow_half_le (q : ℝ≥0∞) :
    ∑' j : ℕ, (if (2⁻¹ : ℝ≥0∞) ^ (j + 1) ≤ q then ((2⁻¹ : ℝ≥0∞) ^ j) ^ (2⁻¹ : ℝ) else 0) ≤
      2 * (1 - (2⁻¹ : ℝ≥0∞) ^ (2⁻¹ : ℝ))⁻¹ * q ^ (2⁻¹ : ℝ) := by
  classical
  set s : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (2⁻¹ : ℝ) with hsdef
  set g : ℕ → ℝ≥0∞ := fun j =>
    if (2⁻¹ : ℝ≥0∞) ^ (j + 1) ≤ q then ((2⁻¹ : ℝ≥0∞) ^ j) ^ (2⁻¹ : ℝ) else 0 with hgdef
  by_cases h : ∃ j, (2⁻¹ : ℝ≥0∞) ^ (j + 1) ≤ q
  swap
  · push Not at h
    have h0 : g = 0 := funext fun j => by simp [hgdef, not_le.2 (h j)]
    rw [h0, Pi.zero_def, tsum_zero]
    exact zero_le
  set j₀ := Nat.find h with hj₀def
  have hj₀ : (2⁻¹ : ℝ≥0∞) ^ (j₀ + 1) ≤ q := Nat.find_spec h
  have hlt : ∀ i < j₀, g i = 0 := fun i hi => by simp [hgdef, Nat.find_min h hi]
  have hshift : ∑' j, g j = ∑' j, g (j + j₀) := by
    have := (ENNReal.summable (f := fun j => g (j + j₀))).hasSum.sum_range_add
    rw [this.tsum_eq, Finset.sum_eq_zero (fun i hi => hlt i (Finset.mem_range.1 hi)), zero_add]
  have h2 : ((2⁻¹ : ℝ≥0∞) ^ j₀) = 2 * (2⁻¹ : ℝ≥0∞) ^ (j₀ + 1) := by
    rw [pow_succ, mul_comm, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      mul_one]
  have h2le : (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 2 := by
    calc (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 2 ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := ENNReal.rpow_one 2
  have hterm : ∀ j, g (j + j₀) ≤ (2 * q ^ (2⁻¹ : ℝ)) * s ^ j := by
    intro j
    simp only [hgdef]
    split_ifs
    · rw [pow_add, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_comm (_ ^ (2⁻¹ : ℝ))]
      gcongr
      · rw [h2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        gcongr
      · rw [hsdef, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_comm]
    · exact zero_le
  rw [hshift]
  calc ∑' j, g (j + j₀) ≤ ∑' j, (2 * q ^ (2⁻¹ : ℝ)) * s ^ j := ENNReal.tsum_le_tsum hterm
    _ = 2 * (1 - s)⁻¹ * q ^ (2⁻¹ : ℝ) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        ring

/-! ### Upper quantiles at dyadic levels -/

/-- **Upper quantiles at the levels `1 − 2^{−j−1}`**: if `P(b, ∞) > 0` for every `b`, the points
`yⱼ = inf{x : P(x, ∞) ≤ 2^{−j−1}}` are nondecreasing, tend to `∞`, and satisfy
`P(yⱼ, ∞) ≤ 2^{−j−1} ≤ P[yⱼ, ∞)`. -/
theorem exists_dyadic_upperQuantiles (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : ∀ b, P (Ioi b) ≠ 0) :
    ∃ y : ℕ → ℝ, Monotone y ∧ Tendsto y atTop atTop ∧
      (∀ j, P (Ioi (y j)) ≤ (2⁻¹ : ℝ≥0∞) ^ (j + 1)) ∧
      ∀ j, (2⁻¹ : ℝ≥0∞) ^ (j + 1) ≤ P (Ici (y j)) := by
  set S : ℕ → Set ℝ := fun j => {x | P (Ioi x) ≤ (2⁻¹ : ℝ≥0∞) ^ (j + 1)} with hSdef
  have hpos : ∀ j, (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (j + 1) := fun j =>
    ENNReal.pow_pos (by norm_num) _
  have hup : ∀ j x x', x ∈ S j → x ≤ x' → x' ∈ S j := fun j x x' hx hxx' =>
    (measure_mono (Ioi_subset_Ioi hxx')).trans hx
  -- `P(x, ∞) → 0` as `x → ∞`
  have htop : Tendsto (fun x : ℝ => P (Ioi x)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (s := fun x : ℝ => Ioi x)
      (fun _ => measurableSet_Ioi.nullMeasurableSet) (fun a b hab => Ioi_subset_Ioi hab)
      ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ x : ℝ, Ioi x) = ∅ := by
      ext z
      simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact ⟨z, le_rfl⟩
    rwa [hempty, measure_empty] at h
  have hne : ∀ j, (S j).Nonempty := fun j =>
    let ⟨x, hx⟩ := (htop.eventually (gt_mem_nhds (hpos j))).exists
    ⟨x, hx.le⟩
  -- a common lower bound
  obtain ⟨b, hb⟩ : ∃ b : ℝ, (2⁻¹ : ℝ≥0∞) < P (Ici b) := by
    have h := tendsto_measure_Ici_atBot P
    rw [measure_univ] at h
    exact (h.eventually (lt_mem_nhds (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))).exists
  have hlow : ∀ j, ∀ x ∈ S j, b ≤ x := by
    intro j x hx
    by_contra hxb
    push Not at hxb
    have h1 : P (Ici b) ≤ P (Ioi x) := measure_mono (Ici_subset_Ioi.2 hxb)
    have h2 : (2⁻¹ : ℝ≥0∞) ^ (j + 1) ≤ 2⁻¹ :=
      pow_le_of_le_one (a := (2⁻¹ : ℝ≥0∞)) zero_le (by norm_num) (Nat.succ_ne_zero j)
    exact absurd (hb.trans_le (h1.trans hx)) (not_lt.2 h2)
  have hbdd : ∀ j, BddBelow (S j) := fun j => ⟨b, hlow j⟩
  set y : ℕ → ℝ := fun j => sInf (S j) with hydef
  have hmem : ∀ j, y j ∈ S j := by
    intro j
    have hm : ∀ m : ℕ, y j + 1 / ((m : ℝ) + 1) ∈ S j := fun m => by
      obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt (hne j)
        (lt_add_of_pos_right (y j) (Nat.one_div_pos_of_nat (α := ℝ) (n := m)))
      exact hup j s _ hs hslt.le
    have hunion : Ioi (y j) = ⋃ m : ℕ, Ioi (y j + 1 / ((m : ℝ) + 1)) := by
      ext z
      simp only [mem_Ioi, mem_iUnion]
      constructor
      · intro hz
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
        exact ⟨m, by linarith⟩
      · rintro ⟨m, hm⟩
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
        linarith
    have hmono : Monotone fun m : ℕ => Ioi (y j + 1 / ((m : ℝ) + 1)) := fun m m' hmm' =>
      Ioi_subset_Ioi (add_le_add_right (Nat.one_div_le_one_div hmm') _)
    have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
    rw [← hunion] at hlim
    exact le_of_tendsto' hlim fun m => hm m
  refine ⟨y, fun j k hjk => csInf_le_csInf (hbdd j) (hne k) fun x hx =>
    hx.trans (pow_le_pow_right_of_le_one' (a := (2⁻¹ : ℝ≥0∞)) (by norm_num) (by omega)), ?_,
    hmem, fun j => ?_⟩
  · refine tendsto_atTop.2 fun c => ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt (hP c)
    refine eventually_atTop.2 ⟨n, fun k hk => le_csInf (hne k) fun x hx => ?_⟩
    by_contra hxc
    push Not at hxc
    have h1 : P (Ioi c) ≤ P (Ioi x) := measure_mono (Ioi_subset_Ioi hxc.le)
    have h2 : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≤ 2⁻¹ ^ n :=
      pow_le_pow_right_of_le_one' (a := (2⁻¹ : ℝ≥0∞)) (by norm_num) (by omega)
    exact absurd (hn.trans_le (h1.trans (hx.trans h2))) (lt_irrefl _)
  · -- `P[yⱼ, ∞) ≥ 2^{−j−1}` by continuity from above
    have hm : ∀ m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) ≤ P (Ioi (y j - 1 / ((m : ℝ) + 1))) := by
      intro m
      have hnot : y j - 1 / ((m : ℝ) + 1) ∉ S j := notMem_of_lt_csInf
        (sub_lt_self _ Nat.one_div_pos_of_nat) (hbdd j)
      simp only [hSdef, mem_ofPred_eq, not_le] at hnot
      exact hnot.le
    have hinter : Ici (y j) = ⋂ m : ℕ, Ioi (y j - 1 / ((m : ℝ) + 1)) := by
      ext z
      simp only [mem_Ici, mem_iInter, mem_Ioi]
      constructor
      · intro hz m
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
        linarith
      · intro hz
        by_contra hzy
        push Not at hzy
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hzy)
        have := hz m
        linarith
    have hanti : Antitone fun m : ℕ => Ioi (y j - 1 / ((m : ℝ) + 1)) := fun m m' hmm' =>
      Ioi_subset_Ioi (sub_le_sub_left (Nat.one_div_le_one_div hmm') _)
    have hlim := tendsto_measure_iInter_atTop (μ := P)
      (fun _ => measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [← hinter] at hlim
    exact ge_of_tendsto' hlim fun m => hm m

/-! ### The series condition from `‖F‖_{2,1} < ∞` -/

/-- **The series bound behind Example 2.10.30** (p. 294): if `2^{−j−1} ≤ P[yⱼ, ∞)` for all `j` and
`F` is nondecreasing, then `∑ⱼ F(yⱼ)⁺ (2^{−j})^{1/2} ≤ C ‖F‖_{2,1}` with
`C = 2 (1 − 2^{−1/2})⁻¹`, where
`‖F‖_{2,1} = ∫₀^∞ P(|F| > t)^{1/2} dt`. The book's "partial integration" is replaced by Tonelli's
theorem. -/
theorem tsum_ofReal_mul_rpow_le_lorentzNorm (P : Measure ℝ) [IsProbabilityMeasure P]
    {F : ℝ → ℝ} (hFmono : Monotone F) {y : ℕ → ℝ}
    (hy : ∀ j, (2⁻¹ : ℝ≥0∞) ^ (j + 1) ≤ P (Ici (y j))) :
    ∑' j, ENNReal.ofReal (F (y j)) * ((2⁻¹ : ℝ≥0∞) ^ j) ^ (2⁻¹ : ℝ) ≤
      2 * (1 - (2⁻¹ : ℝ≥0∞) ^ (2⁻¹ : ℝ))⁻¹ * lorentzNorm (P.map F) 2 := by
  have hFm : Measurable F := hFmono.measurable
  set c : ℕ → ℝ≥0∞ := fun j => ((2⁻¹ : ℝ≥0∞) ^ j) ^ (2⁻¹ : ℝ) with hcdef
  have hrepr : ∀ j, ENNReal.ofReal (F (y j)) * c j =
      ∫⁻ t in Ioi 0, (Iio (F (y j))).indicator (fun _ => c j) t := by
    intro j
    rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ioi, Real.volume_Ioo, sub_zero, mul_comm]
  have hC : 2 * (1 - (2⁻¹ : ℝ≥0∞) ^ (2⁻¹ : ℝ))⁻¹ ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.2 ?_)
    refine (tsub_pos_of_lt ?_).ne'
    exact ENNReal.rpow_lt_one (by norm_num) (by norm_num)
  rw [tsum_congr hrepr, ← lintegral_tsum fun j =>
    (measurable_const.indicator measurableSet_Iio).aemeasurable, lorentzNorm,
    ← lintegral_const_mul' _ _ hC]
  refine lintegral_mono fun t => ?_
  have hq : ∀ j, t < F (y j) → (2⁻¹ : ℝ≥0∞) ^ (j + 1) ≤ (P.map F) {x | t < |x|} := by
    intro j ht
    rw [Measure.map_apply hFm (measurableSet_lt measurable_const continuous_abs.measurable)]
    refine (hy j).trans (measure_mono fun z hz => ?_)
    show t < |F z|
    exact ht.trans_le ((hFmono hz).trans (le_abs_self _))
  refine (ENNReal.tsum_le_tsum fun j => ?_).trans
    (tsum_dyadic_rpow_half_le ((P.map F) {x | t < |x|}))
  by_cases ht : t < F (y j)
  · rw [indicator_of_mem (show t ∈ Iio (F (y j)) from ht)]
    simp only [hq j ht, ↓reduceIte, hcdef, le_refl]
  · rw [indicator_of_notMem (show t ∉ Iio (F (y j)) from ht)]
    exact zero_le

/-- **Example 2.10.30** (van der Vaart and Wellner 2023, p. 294), in the book's form: if
`F : ℝ → ℝ` is nondecreasing and `‖F‖_{2,1} = ∫₀^∞ P(|F| > t)^{1/2} dt < ∞`, then
the class of all nondecreasing `f` with `0 ≤ f ≤ F` is `P`-Donsker (`IsDonskerL2`). The cells
are taken at the upper quantiles `yⱼ = Q(1 − 2^{−j−1})` of `P` (or at `b + j` if
`P(b, ∞) = 0`) instead of the book's quantile transformation; the series condition of
`isDonskerL2_monotoneEnvelopeClass` follows from `tsum_ofReal_mul_rpow_le_lorentzNorm`. -/
theorem isDonskerL2_monotoneEnvelopeClass_of_lorentzNorm (P : Measure ℝ)
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hFmono : Monotone F)
    (hL : lorentzNorm (P.map F) 2 ≠ ⊤) :
    IsDonskerL2 P (monotoneEnvelopeClass F) := by
  by_cases hF0 : ∀ y, 0 ≤ F y
  swap
  · -- some `F y < 0`: the class is empty
    push Not at hF0
    obtain ⟨y₀, hy₀⟩ := hF0
    have hempty : monotoneEnvelopeClass F = ∅ :=
      eq_empty_of_forall_notMem fun f hf => absurd ((hf.2 y₀).1.trans (hf.2 y₀).2) (not_le.2 hy₀)
    rw [hempty]
    exact isDonskerL2_empty
  by_cases hb : ∃ b, P (Ioi b) = 0
  · -- support bounded above: a single nonzero term
    obtain ⟨b, hb⟩ := hb
    refine isDonskerL2_monotoneEnvelopeClass P hFmono hF0 (x := fun j => b + j)
      (fun i j hij => by simp only [add_le_add_iff_left, Nat.cast_le]; exact hij)
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop) ?_
    refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by simp at hj; omega⟩
    have h0 : P (rightClosedCell (fun j => b + (j : ℝ)) (k + 1)) = 0 := by
      refine measure_mono_null (fun z hz => ?_) hb
      have h1 : b + (k : ℝ) < z := hz.1
      have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      show b < z
      linarith
    simp [h0]
  push Not at hb
  obtain ⟨y, hym, hyt, hyIoi, hyIci⟩ := exists_dyadic_upperQuantiles P hb
  refine isDonskerL2_monotoneEnvelopeClass P hFmono hF0 hym hyt ?_
  set a : ℕ → ℝ := fun j => F (y j) * √(P (rightClosedCell y j)).toReal with hadef
  have ha0 : ∀ j, 0 ≤ a j := fun j => mul_nonneg (hF0 _) (Real.sqrt_nonneg _)
  suffices h : ∑' j, ENNReal.ofReal (a j) ≠ ⊤ by
    exact (ENNReal.summable_toReal h).congr fun j => ENNReal.toReal_ofReal (ha0 j)
  set u : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (F (y j)) * ((2⁻¹ : ℝ≥0∞) ^ j) ^ (2⁻¹ : ℝ)
    with hudef
  have hofReal : ∀ j, ENNReal.ofReal (a j) =
      ENNReal.ofReal (F (y j)) * P (rightClosedCell y j) ^ (2⁻¹ : ℝ) := by
    intro j
    rw [hadef, ENNReal.ofReal_mul (hF0 _), ← one_div,
      rpow_half_eq_ofReal_sqrt (measure_ne_top P _)]
  have hcell : ∀ j, P (rightClosedCell y (j + 1)) ≤ (2⁻¹ : ℝ≥0∞) ^ (j + 1) := fun j =>
    (measure_mono (show rightClosedCell y (j + 1) ⊆ Ioi (y j) from fun z hz => hz.1)).trans
      (hyIoi j)
  have hsucc : ∀ j, ENNReal.ofReal (a (j + 1)) ≤ u (j + 1) := fun j => by
    rw [hofReal]
    exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hcell j) (by norm_num))
  have hu : ∑' j, u j ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.2
      (tsub_pos_of_lt (ENNReal.rpow_lt_one (by norm_num) (by norm_num))).ne')) hL)
    (tsum_ofReal_mul_rpow_le_lorentzNorm P hFmono hyIci)
  have hsplit : ∀ v : ℕ → ℝ≥0∞, ∑' j, v j = v 0 + ∑' j, v (j + 1) := fun v => by
    have := (ENNReal.summable (f := fun j => v (j + 1))).hasSum.sum_range_add
    rw [this.tsum_eq, Finset.sum_range_one]
  rw [hsplit]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ne_top_of_le_ne_top ?_
    (ENNReal.tsum_le_tsum hsucc)⟩
  rw [hsplit u] at hu
  exact (ENNReal.add_ne_top.1 hu).2

/-- **Non-vacuity of Example 2.10.30 in the book's form**: under the law `∑ₖ 2^{−k−1} δₖ` the
bounded envelope `F = 1` has `‖F‖_{2,1} = 1 < ∞`, so the nondecreasing `f : ℝ → [0, 1]` form a
`P`-Donsker class. -/
example : IsDonskerL2 geometricPointMasses (monotoneEnvelopeClass fun _ => 1) := by
  refine isDonskerL2_monotoneEnvelopeClass_of_lorentzNorm _ monotone_const ?_
  rw [lorentzNorm, Measure.map_const, measure_univ, one_smul]
  refine ne_top_of_le_ne_top (b := ∫⁻ t in Ioi 0, (Iio (1 : ℝ)).indicator 1 t) ?_
    (lintegral_mono fun t => ?_)
  · rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ioi, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  · by_cases ht : t < 1
    · rw [indicator_of_mem (show t ∈ Iio (1 : ℝ) from ht), Pi.one_apply]
      exact ENNReal.rpow_le_one prob_le_one (by norm_num)
    · have h1 : (1 : ℝ) ∉ {x : ℝ | t < |x|} := by
        simp only [mem_ofPred_eq, abs_one, not_lt]
        exact not_lt.1 ht
      rw [Measure.dirac_apply' _ (measurableSet_lt measurable_const continuous_abs.measurable),
        indicator_of_notMem h1, ENNReal.zero_rpow_of_pos (by norm_num)]
      exact zero_le

/-- The tail of `∑ₖ 2^{−k−1} δₖ`: `P(m, ∞) ≤ 2^{−m−1}` for `m ∈ ℕ`. -/
theorem geometricPointMasses_Ioi_le (m : ℕ) :
    geometricPointMasses (Ioi (m : ℝ)) ≤ (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
  classical
  rw [geometricPointMasses, Measure.sum_apply _ measurableSet_Ioi]
  set g : ℕ → ℝ≥0∞ := fun k =>
    ((2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac (k : ℝ)) (Ioi (m : ℝ)) with hgdef
  have hlow : ∀ k < m + 1, g k = 0 := fun k hk => by
    have hk' : ¬ ((m : ℝ) < k) := by
      rw [not_lt]; exact_mod_cast Nat.lt_succ_iff.1 hk
    simp [hgdef, Measure.dirac_apply' _ measurableSet_Ioi, hk']
  have hshift : ∑' k, g k = ∑' j, g (j + (m + 1)) := by
    have := (ENNReal.summable (f := fun j => g (j + (m + 1)))).hasSum.sum_range_add
    rw [this.tsum_eq, Finset.sum_eq_zero (fun i hi => hlow i (Finset.mem_range.1 hi)), zero_add]
  rw [hshift]
  calc ∑' j, g (j + (m + 1)) ≤ ∑' j, (2⁻¹ : ℝ≥0∞) ^ (m + 2) * (2⁻¹ : ℝ≥0∞) ^ j := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        simp only [hgdef, Measure.smul_apply, smul_eq_mul]
        calc (2⁻¹ : ℝ≥0∞) ^ (j + (m + 1) + 1) * Measure.dirac _ (Ioi (m : ℝ))
            ≤ (2⁻¹ : ℝ≥0∞) ^ (j + (m + 1) + 1) * 1 := by gcongr; exact prob_le_one
          _ = (2⁻¹ : ℝ≥0∞) ^ (m + 2) * (2⁻¹ : ℝ≥0∞) ^ j := by
              rw [mul_one, ← pow_add]; ring_nf
    _ = (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          pow_succ, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- **Example 2.10.30 with an unbounded envelope**: under `∑ₖ 2^{−k−1} δₖ`, the envelope
`F(y) = max(y, 0)` has `‖F‖_{2,1} ≤ ∑ₘ 2^{−(m+1)/2} < ∞` (on `(m, m + 1]`,
`P(F > t) ≤ P(m, ∞) ≤ 2^{−m−1}`), so the nondecreasing `f` with `0 ≤ f ≤ F` form a `P`-Donsker
class. -/
example : IsDonskerL2 geometricPointMasses (monotoneEnvelopeClass fun y => max y 0) := by
  refine isDonskerL2_monotoneEnvelopeClass_of_lorentzNorm _
    (fun a b h => max_le_max h le_rfl) ?_
  set s : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (2⁻¹ : ℝ) with hsdef
  have hs : s < 1 := ENNReal.rpow_lt_one (by norm_num) (by norm_num)
  have hcover : Ioi (0 : ℝ) ⊆ ⋃ m : ℕ, Ioc (m : ℝ) ((m : ℝ) + 1) := by
    intro t ht
    have hc : 1 ≤ ⌈t⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ht).ne'
    refine mem_iUnion.2 ⟨⌈t⌉₊ - 1, ?_, ?_⟩
    · rw [Nat.cast_sub hc, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (le_of_lt (mem_Ioi.1 ht))]
    · rw [Nat.cast_sub hc, Nat.cast_one, sub_add_cancel]
      exact Nat.le_ceil t
  have hbound : ∀ m : ℕ, ∀ t ∈ Ioc (m : ℝ) ((m : ℝ) + 1),
      (geometricPointMasses.map fun y : ℝ => max y 0) {x | t < |x|} ^ (2 : ℝ)⁻¹ ≤ s ^ (m + 1) := by
    intro m t ht
    rw [Measure.map_apply (show Measurable fun y : ℝ => max y 0 by fun_prop)
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    have hsub : (fun y : ℝ => max y 0) ⁻¹' {x | t < |x|} ⊆ Ioi (m : ℝ) := by
      intro y hy
      simp only [mem_preimage, mem_ofPred_eq] at hy
      have ht0 : (0 : ℝ) < t := lt_of_le_of_lt (Nat.cast_nonneg m) ht.1
      have hy0 : 0 < max y 0 := lt_of_lt_of_le ht0 (hy.le.trans (le_of_eq (abs_of_nonneg
        (le_max_right _ _))))
      have hy' : t < y := by
        rw [abs_of_nonneg (le_max_right _ _)] at hy
        rcases le_total y 0 with h | h
        · rw [max_eq_right h] at hy0; exact absurd hy0 (lt_irrefl _)
        · rwa [max_eq_left h] at hy
      exact ht.1.trans hy'
    calc geometricPointMasses ((fun y : ℝ => max y 0) ⁻¹' {x | t < |x|}) ^ (2 : ℝ)⁻¹
        ≤ ((2⁻¹ : ℝ≥0∞) ^ (m + 1)) ^ (2 : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow ((measure_mono hsub).trans (geometricPointMasses_Ioi_le m))
            (by norm_num)
      _ = s ^ (m + 1) := by
          rw [hsdef, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, mul_comm]
  rw [lorentzNorm]
  refine ne_top_of_le_ne_top (b := ∑' m : ℕ, s ^ (m + 1)) ?_ ?_
  · rw [ENNReal.tsum_geometric_add_one]
    exact ENNReal.mul_ne_top (hs.trans ENNReal.one_lt_top).ne
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hs).ne')
  · refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le _ _).trans
      (ENNReal.tsum_le_tsum fun m => ?_))
    calc ∫⁻ t in Ioc (m : ℝ) ((m : ℝ) + 1),
          (geometricPointMasses.map fun y : ℝ => max y 0) {x | t < |x|} ^ (2 : ℝ)⁻¹
        ≤ ∫⁻ _ in Ioc (m : ℝ) ((m : ℝ) + 1), s ^ (m + 1) :=
          setLIntegral_mono' measurableSet_Ioc (hbound m)
      _ = s ^ (m + 1) := by
          rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one,
            mul_one]

end EmpiricalProcess
