/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ClassificationUniformEntropy
import EmpiricalProcess.SupremumCoupling.Moduli
import EmpiricalProcess.Entropy.Haussler
import EmpiricalProcess.Entropy.SubgraphReduction
import Mathlib.Probability.Distributions.Geometric

/-!
# Classification over VC classes (Example 3.4.24)

van der Vaart and Wellner (2023), §3.4.11, Example 3.4.24 (p. 459): for a VC class of
classifiers the uniform entropy integral of Theorem 3.4.23 is of the order `δ √(V log(1/δ))`,
which leads to an excess risk `P(m_θ̂ − m_θ₀)` of the order `(log n/n)^{(ϰ+1)/(ϰ+2)}` and a
discrepancy `‖θ̂ − θ₀‖_{P,1}` of the order `(log n/n)^{ϰ/(ϰ+2)}`.

## Main results

* `lpPackingNumber_lossDiff_le_setPackingNumber`: the `L₂(Q)` packing numbers of the zero-one
  loss differences `m_θ₀ − m_θ` (`θ ∈ S`) are at most those of the classifier sets
  `{θ = 1}` in `L₂(Q_X)`, `Q_X` the first marginal of `Q`; in fact the distances agree.
* `uniformEntropyIntegral_lossDiff_le_of_vc`: if the sets `{θ = 1}`, `θ ∈ S`, shatter no set
  of more than `V` points, then for every `t > 0` the uniform entropy integral of every
  subclass of the loss differences, with envelope `1`, satisfies
  `J(t) ≤ t (√(log (1 + 2(4e)^V)) + √(2V log (max(1, t)/t)) + 2√(2V))`, the order
  `t √(V log(1/t))` of the book for small `t`.
* `classification_rate_vc`: **Example 3.4.24, excess risk**: for a countable VC class
  containing the Bayes classifier, under the book's margin condition
  `μ(|η − 1/2| < t) ≤ C t^ϰ`, a near-minimizer of the empirical risk satisfies
  `P(m_θ̂ₙ − m_θ₀)^{1/2} = O*_P((log n/n)^{(ϰ+1)/(2(ϰ+2))})`, i.e.
  `P(m_θ̂ₙ − m_θ₀) = O*_P((log n/n)^{(ϰ+1)/(ϰ+2)})`.
* `classification_disagreement_rate_vc`: **Example 3.4.24, discrepancy**:
  `μ(θ̂ₙ ≠ θ₀) = ‖θ̂ₙ − θ₀‖_{P,1}/2 = O*_P((log n/n)^{ϰ/(ϰ+2)})`.
* `exists_forall_sum_zeroOneLoss_le`, `ermClassifierOfSet`,
  `boundedOuterProb_ermClassifierOfSet_near`: an exact empirical risk minimizer exists over
  every nonempty class of classifiers (the empirical risk depends on `θ` only through its values
  at the `n` inputs), and it satisfies the near-minimization hypothesis.
* `classification_rate_vc_nonvacuous`: an infinite VC class (all thresholds `1{x ≥ k}`,
  `k ∈ ℕ`, on `ℕ`, VC dimension `1`), geometric inputs, `η = 3/4` on `{x ≥ 1}` and `1/4` at `0`,
  i.i.d. data and the exact empirical risk minimizer: every hypothesis is discharged and the
  excess risk is `O*_P((log n/n)^{2/3})`.

## Relation to the book

* The model is countable, in place of the book's "suitable measurability" (the library's
  Theorem 2.14.2 is for countable classes), and the VC condition is the book's: the sets
  `{θ = 1}` shatter no set of more than `V` points. The entropy bound is proved (Theorem 2.6.4
  through the explicit Haussler bound `D(ε) ≤ 2(4e)^V (1/ε)^{2V}` in `L₂`), not assumed.
* The book's `log(1/δ)` is meaningful only for `δ < 1`; the bound here holds for every `t > 0`
  with `log (max(1, t)/t)`, which is needed because Theorem 3.4.23 evaluates the entropy integral
  at radii `ρ(δ) ≍ δ^{ϰ/(ϰ+1)}` for all `δ > δₙ`.
* The rates are the book's. They are stated for the root excess risk divided by
  `δₙ = (log n/n)^{(ϰ+1)/(2(ϰ+2))}`, the form of Theorem 3.4.23 in the library.
-/

namespace EmpiricalProcess.RateApplications

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open MEstimators (BoundedOuterProb)
open SupportVectorMachines (condProb)

variable {X : Type*} [MeasurableSpace X]

/-! ### Packing numbers of the loss differences of a VC class -/

/-- The `L₂(Q)` distance of two zero-one loss differences is the `L₂(Q_X)` distance of the
indicators of the classifier sets, `Q_X` the first marginal of `Q`. -/
theorem eLpNorm_lossDiff_sub_eq (Q : Measure (X × Bool)) {θ θ' : X → Bool} (θ0 : X → Bool)
    (hθ : Measurable θ) (hθ' : Measurable θ') :
    eLpNorm ((fun z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) -
        fun z => -zeroOneLoss θ' z - -zeroOneLoss θ0 z) 2 Q =
      eLpNorm ({x | θ x = true}.indicator (1 : X → ℝ) -
        {x | θ' x = true}.indicator (1 : X → ℝ)) 2 (Q.map Prod.fst) := by
  have hA : MeasurableSet {x | θ x = true} := hθ (measurableSet_singleton true)
  have hA' : MeasurableSet {x | θ' x = true} := hθ' (measurableSet_singleton true)
  have hg : Measurable ({x | θ x = true}.indicator (1 : X → ℝ) -
      {x | θ' x = true}.indicator (1 : X → ℝ)) :=
    (measurable_const.indicator hA).sub (measurable_const.indicator hA')
  have hdiff : ((fun z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) -
      fun z => -zeroOneLoss θ' z - -zeroOneLoss θ0 z) =
      fun z => zeroOneLoss θ' z - zeroOneLoss θ z := by
    funext z; simp only [Pi.sub_apply]; ring
  rw [hdiff, eLpNorm_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable]
  refine eLpNorm_congr_norm_ae
    ((measurable_zeroOneLoss hθ').sub (measurable_zeroOneLoss hθ)).aestronglyMeasurable
    (hg.comp measurable_fst).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rcases z with ⟨x, y⟩
  simp only [Pi.sub_apply, Function.comp_apply, zeroOneLoss, Set.indicator, mem_ofPred_eq,
    Pi.one_apply, Real.norm_eq_abs]
  cases y <;> cases θ x <;> cases θ' x <;> norm_num

omit [MeasurableSpace X] in
private theorem lossDiff_sub_eq (θ θ' θ0 : X → Bool) :
    ((fun z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) -
      fun z => -zeroOneLoss θ' z - -zeroOneLoss θ0 z) =
      fun z => zeroOneLoss θ' z - zeroOneLoss θ z := by
  funext z; simp only [Pi.sub_apply]; ring

/-- **Packing numbers of the loss differences** (p. 458): for every `ε`,
`D(ε, {m_θ₀ − m_θ : θ ∈ S}, L₂(Q)) ≤ D(ε, {{θ = 1} : θ ∈ S}, L₂(Q_X))`, `Q_X` the first marginal
of `Q`. The map `m_θ₀ − m_θ ↦ 1{θ = 1}` preserves `L₂` distances
(`eLpNorm_lossDiff_sub_eq`). -/
theorem lpPackingNumber_lossDiff_le_setPackingNumber (Q : Measure (X × Bool))
    (S : Set (X → Bool)) (hSm : ∀ θ ∈ S, Measurable θ) (θ0 : X → Bool) (ε : ℝ≥0∞) :
    lpPackingNumber 2 Q ε ((fun θ z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) '' S) ≤
      setPackingNumber 2 (Q.map Prod.fst) ε ((fun θ => {x | θ x = true}) '' S) := by
  have hφ : ∀ θ : X → Bool,
      (fun x => 1 + (-zeroOneLoss θ (x, true) - -zeroOneLoss θ0 (x, true)) -
        zeroOneLoss θ0 (x, true)) = {x | θ x = true}.indicator (1 : X → ℝ) := by
    intro θ; funext x
    simp only [zeroOneLoss, Set.indicator, mem_ofPred_eq, Pi.one_apply]
    cases θ x <;> cases θ0 x <;> norm_num
  refine lpPackingNumber_le_of_mapsTo
    (fun f x => 1 + f (x, true) - zeroOneLoss θ0 (x, true)) ?_ ?_
  · rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨{x | θ x = true}, ⟨θ, hθ, rfl⟩, (hφ θ).symm⟩
  · rintro _ ⟨θ, hθ, rfl⟩ _ ⟨θ', hθ', rfl⟩ h
    beta_reduce
    rw [hφ θ, hφ θ', ← eLpNorm_lossDiff_sub_eq Q θ0 (hSm θ hθ) (hSm θ' hθ')]
    exact h

/-- A class whose pairwise `L_r(Q)` distances are at most `ε` has packing number at most `1`. -/
private theorem lpPackingNumber_le_one_of_forall_le {α : Type*} [MeasurableSpace α]
    {r : ℝ≥0∞} {Q : Measure α} {ε : ℝ≥0∞} {𝓕 : Set (α → ℝ)}
    (h : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (f - g) r Q ≤ ε) : lpPackingNumber r Q ε 𝓕 ≤ 1 := by
  refine iSup_le fun T => iSup_le fun hT => iSup_le fun hsep => ?_
  refine encard_le_one_iff_subsingleton.2 fun f hf g hg => ?_
  by_contra hne
  exact absurd (hsep hf hg hne) (not_lt.2 (h f (hT hf) g (hT hg)))

/-- The packing bound of a VC class of classifiers, in the polynomial form used by the entropy
integral: for `0 < u ≤ s`, `s ≥ 1`,
`D(u, {m_θ₀ − m_θ : θ ∈ S}, L₂(Q)) ≤ 2(4e)^V (s/u)^{2V}`. For `u < 1` this is Theorem 2.6.4
(`setPackingNumber_le_haussler`); for `u ≥ 1` the packing number is at most `1`, since the loss
differences are at `L₂(Q)` distance at most `1`. -/
private theorem lpPackingNumber_lossDiff_le_of_vc (Q : Measure (X × Bool))
    [IsProbabilityMeasure Q] (S : Set (X → Bool)) (hSm : ∀ θ ∈ S, Measurable θ)
    (θ0 : X → Bool) {V : ℕ}
    (hV : ∀ s : Finset X, Shatters ((fun θ => {x | θ x = true}) '' S) s → s.card ≤ V)
    {u s : ℝ} (hu : 0 < u) (hus : u ≤ s) (hs : 1 ≤ s) :
    (lpPackingNumber 2 Q (ENNReal.ofReal u)
        ((fun θ z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) '' S) : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * (4 * Real.exp 1) ^ V * (s / u) ^ (2 * (V : ℝ))) := by
  rcases lt_or_ge u 1 with hu1 | hu1
  · have h := setPackingNumber_le_haussler (Q.map Prod.fst) ((fun θ => {x | θ x = true}) '' S)
      (by rintro _ ⟨θ, hθ, rfl⟩; exact hSm θ hθ (measurableSet_singleton true)) hV
      (r := 2) one_le_two hu hu1
    rw [ENNReal.ofReal_ofNat] at h
    refine (ENat.toENNReal_le.2
      (lpPackingNumber_lossDiff_le_setPackingNumber Q S hSm θ0 _)).trans
      (h.trans (ENNReal.ofReal_le_ofReal ?_))
    have h1 : (1 / u) ^ (2 * (V : ℝ)) ≤ (s / u) ^ (2 * (V : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by linarith) hu.le)
        (by positivity)
    have h2 : 0 ≤ 2 * (4 * Real.exp 1) ^ V := by positivity
    exact mul_le_mul_of_nonneg_left h1 h2
  · refine (ENat.toENNReal_le.2 (lpPackingNumber_le_one_of_forall_le ?_)).trans ?_
    · rintro _ ⟨θ, hθ, rfl⟩ _ ⟨θ', hθ', rfl⟩
      rw [lossDiff_sub_eq]
      refine (eLpNorm_le_of_ae_bound
        ((measurable_zeroOneLoss (hSm θ' hθ')).sub
          (measurable_zeroOneLoss (hSm θ hθ))).aestronglyMeasurable
        (C := 1) (Eventually.of_forall fun z => ?_)).trans ?_
      · rw [Real.norm_eq_abs, Pi.sub_apply, abs_zeroOneLoss_sub]; split_ifs <;> norm_num
      · rw [measure_univ, ENNReal.one_rpow, one_mul]
        exact ENNReal.ofReal_le_ofReal hu1
    · have hsu : 1 ≤ s / u := by rw [le_div_iff₀ hu]; linarith
      have h1 : 1 ≤ (s / u) ^ (2 * (V : ℝ)) := Real.one_le_rpow hsu (by positivity)
      have h2 : 1 ≤ (4 * Real.exp 1) ^ V :=
        one_le_pow₀ (by linarith [Real.add_one_le_exp (1 : ℝ)])
      rw [ENat.toENNReal_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- **The uniform entropy integral of a VC class of classifiers** (Example 3.4.24, p. 459): if the
sets `{θ = 1}`, `θ ∈ S`, shatter no set of more than `V` points, then every subclass `𝓓` of the
loss differences `{m_θ₀ − m_θ : θ ∈ S}` satisfies, for every `t > 0`, with envelope `1`,
`J(t, 𝓓 | 1) ≤ t (√(log (1 + 2(4e)^V)) + √(2V log (max(1, t)/t)) + 2√(2V))`.
For `t ≤ 1` this is the book's order `t √(V log(1/t))`; for `t ≥ 1` the logarithm vanishes. -/
theorem uniformEntropyIntegral_lossDiff_le_of_vc (S : Set (X → Bool))
    (hSm : ∀ θ ∈ S, Measurable θ) (θ0 : X → Bool) {𝓓 : Set (X × Bool → ℝ)}
    (h𝓓 : 𝓓 ⊆ (fun θ z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) '' S) {V : ℕ}
    (hV : ∀ s : Finset X, Shatters ((fun θ => {x | θ x = true}) '' S) s → s.card ≤ V)
    {t : ℝ} (ht : 0 < t) :
    uniformEntropyIntegral 𝓓 (fun _ => 1) t ≤
      ENNReal.ofReal (t * (Real.sqrt (Real.log (1 + 2 * (4 * Real.exp 1) ^ V)) +
        Real.sqrt (2 * V * Real.log (max 1 t / t)) + 2 * Real.sqrt (2 * V))) := by
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp [empiricalMeasure_zero]) hy
    · exact h
  have := isProbabilityMeasure_empiricalMeasure y hn
  have hnorm : (eLpNorm (fun _ : X × Bool => (1 : ℝ)) 2 (empiricalMeasure y)).toReal = 1 := by
    rw [eLpNorm_const (1 : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero _)]; simp
  unfold sampleEntropyIntegral
  simp only [hnorm, mul_one]
  refine SupremumCoupling.setLIntegral_youngInv_psiExp_two_le_log (K := 2 * (4 * Real.exp 1) ^ V)
    (c := 2 * V) (s := max 1 t) (by positivity) (by positivity) ht (le_max_right _ _)
    (fun u hu hus => ?_)
  exact (ENat.toENNReal_le.2 (lpPackingNumber_mono h𝓓)).trans
    (lpPackingNumber_lossDiff_le_of_vc _ S hSm θ0 hV hu hus (le_max_left _ _))

/-! ### The rate of Example 3.4.24 -/

/-- The rate `δₙ = (log n/n)^{(ϰ+1)/(2(ϰ+2))}` of Example 3.4.24: the excess risk is of the order
`δₙ² = (log n/n)^{(ϰ+1)/(ϰ+2)}`. -/
noncomputable def vcClassificationRate (kap : ℝ) (n : ℕ) : ℝ :=
  (Real.log n / n) ^ ((kap + 1) / (2 * (kap + 2)))

/-- `x ↦ log (max(1, x)/x)` is antitone on `(0, ∞)`. -/
private theorem log_max_one_div_anti {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    Real.log (max 1 x / x) ≤ Real.log (max 1 y / y) := by
  have hx : 0 < x := hy.trans_le hyx
  have hy1 : 0 ≤ Real.log (max 1 y / y) :=
    Real.log_nonneg (by rw [le_div_iff₀ hy]; simp)
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [max_eq_left hx1, max_eq_left (hyx.trans hx1)]
    exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le hy hyx)
  · rw [max_eq_right hx1.le, div_self hx.ne', Real.log_one]
    exact hy1

private theorem log_div_natCast_nonneg (n : ℕ) : 0 ≤ Real.log n / n :=
  div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)

private theorem vcClassificationRate_pos {kap : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    0 < vcClassificationRate kap n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  exact Real.rpow_pos_of_pos (div_pos (Real.log_pos hn1) (by linarith)) _

private theorem vcClassificationRate_le_one {kap : ℝ} (hkap : 0 < kap) (n : ℕ) :
    vcClassificationRate kap n ≤ 1 := by
  refine Real.rpow_le_one (log_div_natCast_nonneg n) ?_ (by positivity)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one hn0]
    have := Real.log_le_sub_one_of_pos hn0
    linarith

/-- `−log δₙ ≤ log n` for `n ≥ 3`. -/
private theorem neg_log_vcClassificationRate_le {kap : ℝ} (hkap : 0 < kap) {n : ℕ}
    (hn : 3 ≤ n) : -Real.log (vcClassificationRate kap n) ≤ Real.log n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    linarith [Real.exp_one_lt_d9]
  have hl0 : 0 < Real.log n := by linarith
  have he0 : 0 ≤ (kap + 1) / (2 * (kap + 2)) := by positivity
  have he1 : (kap + 1) / (2 * (kap + 2)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hll : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hl1
  unfold vcClassificationRate
  rw [Real.log_rpow (div_pos hl0 hn0), Real.log_div hl0.ne' hn0.ne']
  nlinarith

/-- The rate identity of Example 3.4.24: `√n δₙ² = δₙ^{ϰ/(ϰ+1)} (log n)^{1/2}` for `n ≥ 2`. -/
private theorem sqrt_mul_vcClassificationRate_sq {kap : ℝ} (hkap : 0 < kap) {n : ℕ}
    (hn : 2 ≤ n) :
    Real.sqrt n * vcClassificationRate kap n ^ 2 =
      vcClassificationRate kap n ^ (kap / (kap + 1)) * Real.sqrt (Real.log n) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl0 : 0 < Real.log n := Real.log_pos hn1
  set q := Real.log n / n with hq
  have hq0 : 0 < q := div_pos hl0 hn0
  set e := (kap + 1) / (2 * (kap + 2)) with he
  have hsq : vcClassificationRate kap n ^ 2 = q ^ (e * (kap / (kap + 1))) * q ^ (1 / 2 : ℝ) := by
    unfold vcClassificationRate
    rw [← Real.rpow_add hq0, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    congr 1
    rw [he]; field_simp; ring
  have hγ : vcClassificationRate kap n ^ (kap / (kap + 1)) = q ^ (e * (kap / (kap + 1))) := by
    unfold vcClassificationRate
    rw [← Real.rpow_mul hq0.le]
  have hhalf : q ^ (1 / 2 : ℝ) = Real.sqrt (Real.log n) / Real.sqrt n := by
    rw [← Real.sqrt_eq_rpow, hq, Real.sqrt_div' _ hn0.le]
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  rw [hsq, hγ, hhalf]
  field_simp

/-- **Example 3.4.24, excess risk** (p. 459), as a corollary of the uniform-entropy version of
Theorem 3.4.23 (`classification_rate_uniformEntropy_bayes`). Let `P = μ ⊗ κ` be the law of
`(X, Y)` on `X × Bool`, `η(x) = κ(x)({1})`, with the book's margin condition
`μ(|η − 1/2| < t) ≤ C t^ϰ` (`t > 0`), and let `S` be a countable class of measurable classifiers
containing the Bayes classifier whose sets `{θ = 1}` shatter no set of more than `V` points (a
VC class). If `θ̂ₙ ∈ S` nearly minimizes the empirical risk,
`ℙₙ m_θ̂ₙ ≤ ℙₙ m_θ₀ + O*_P(δₙ²)` with `δₙ = (log n/n)^{(ϰ+1)/(2(ϰ+2))}`, then
`P(m_θ̂ₙ − m_θ₀)^{1/2} = O*_P(δₙ)`, i.e. the excess risk is `O*_P((log n/n)^{(ϰ+1)/(ϰ+2)})`.
The uniform entropy integral is bounded through `uniformEntropyIntegral_lossDiff_le_of_vc`. -/
theorem classification_rate_vc {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) (S : Set (X → Bool))
    (hSc : S.Countable) (hSm : ∀ θ ∈ S, Measurable θ) (hθ0 : bayesClassifier κ ∈ S) {V : ℕ}
    (hV : ∀ s : Finset X, Shatters ((fun θ => {x | θ x = true}) '' S) s → s.card ≤ V)
    (θh : ℕ → Ω → X → Bool) (hθh : ∀ n ω, θh n ω ∈ S) {C kap : ℝ} (hC : 0 < C)
    (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          vcClassificationRate kap n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) / vcClassificationRate kap n := by
  set γ := kap / (kap + 1) with hγ
  set cK := 2 * (2 * (C / 2 ^ kap)) ^ (1 / kap) with hcK
  have hcK0 : 0 < cK := by positivity
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by rw [hγ, div_lt_one (by linarith)]; linarith
  set ρ : ℝ → ℝ := fun δ' => Real.sqrt (2 * (cK * δ' ^ 2) ^ γ) with hρ
  set r1 := ρ 1 with hr1
  have hr1pos : 0 < r1 := Real.sqrt_pos.2 (by positivity)
  have hρeq : ∀ δ', 0 < δ' → ρ δ' = δ' ^ γ * r1 := fun δ' hδ' => by
    have := sqrt_two_mul_rpow_scale (γ := γ) (δ := 1) hcK0.le hδ'
    rw [mul_one] at this
    exact this
  set K₂ : ℝ := (rademacherConst : ℝ) with hK₂
  have hK₂0 : 0 ≤ K₂ := NNReal.coe_nonneg _
  set m := 2 * r1 with hm
  have hm0 : 0 < m := by positivity
  set b := Real.log (max 1 m / m) with hb
  have hb0 : 0 ≤ b := Real.log_nonneg (by rw [le_div_iff₀ hm0]; simp)
  set a := Real.sqrt (Real.log (1 + 2 * (4 * Real.exp 1) ^ V)) with ha
  set w : ℝ := 2 * V with hw
  have hw0 : 0 ≤ w := by positivity
  set L : ℕ → ℝ := fun n => a + Real.sqrt (w * (b + Real.log n)) + 2 * Real.sqrt w with hL
  set M := a + Real.sqrt (w * (b + 1)) + 2 * Real.sqrt w with hM
  have hL0 : ∀ n, 0 ≤ L n := fun n => by simp only [hL]; positivity
  set δ := vcClassificationRate kap with hδdef
  have hev3 : ∀ᶠ n : ℕ in atTop, 3 ≤ n := eventually_ge_atTop 3
  refine classification_rate_uniformEntropy_bayes μ κ hZ hind hlaw S hSc hSm hθ0 θh hθh hC hkap
    hT δ (fun n δ' => ρ δ' * (1 + 2 * K₂ * L n))
    (fun n δ' => mul_nonneg (Real.sqrt_nonneg _) (by have := hL0 n; positivity)) (β := γ)
    (C₀ := r1 * (1 + 2 * K₂ * M)) (by linarith) (by linarith) (by positivity) ?_ ?_ ?_ ?_
    (Eventually.of_forall fun n => vcClassificationRate_le_one hkap n) hnear
  · -- the uniform entropy condition
    filter_upwards [hev3] with n hn δ' hδ'
    have hδn : 0 < δ n := vcClassificationRate_pos (by omega)
    have hδn1 : δ n ≤ 1 := vcClassificationRate_le_one hkap n
    have hδ'0 : 0 < δ' := hδn.trans hδ'
    have hx : 0 < 2 * ρ δ' := by rw [hρeq δ' hδ'0]; positivity
    -- the logarithm at the radius
    have hy : m * δ n ≤ 2 * ρ δ' := by
      rw [hρeq δ' hδ'0, hm]
      have h1 : δ n ≤ δ n ^ γ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hδn hδn1 hγ1.le
      have h2 : δ n ^ γ ≤ δ' ^ γ := Real.rpow_le_rpow hδn.le hδ'.le hγ0.le
      nlinarith
    have hlog : Real.log (max 1 (2 * ρ δ') / (2 * ρ δ')) ≤ b + Real.log n := by
      refine (log_max_one_div_anti (by positivity) hy).trans ?_
      have hmδ : 0 < m * δ n := by positivity
      rw [Real.log_div (by positivity) hmδ.ne', Real.log_mul hm0.ne' hδn.ne', hb,
        Real.log_div (by positivity) hm0.ne']
      have hmax : Real.log (max 1 (m * δ n)) ≤ Real.log (max 1 m) :=
        Real.log_le_log (by positivity)
          (max_le_max le_rfl (by nlinarith))
      have := neg_log_vcClassificationRate_le hkap hn
      linarith
    have hJ := uniformEntropyIntegral_lossDiff_le_of_vc S hSm (bayesClassifier κ)
      (𝓓 := (fun θ z => -zeroOneLoss θ z - -zeroOneLoss (bayesClassifier κ) z) ''
        {θ | θ ∈ S ∧ Real.sqrt (∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) -
          ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) < δ'})
      (by rintro _ ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ.1, rfl⟩) hV hx
    have hJ' : Real.sqrt (Real.log (1 + 2 * (4 * Real.exp 1) ^ V)) +
        Real.sqrt (2 * V * Real.log (max 1 (2 * ρ δ') / (2 * ρ δ'))) +
        2 * Real.sqrt (2 * V) ≤ L n := by
      simp only [hL, ha, hw]
      gcongr
    have hρ0 : 0 ≤ ρ δ' := Real.sqrt_nonneg _
    calc ENNReal.ofReal (ρ δ') + (rademacherConst : ℝ≥0∞) * uniformEntropyIntegral _
          (fun _ => 1) (2 * ρ δ')
        ≤ ENNReal.ofReal (ρ δ') + ENNReal.ofReal K₂ *
            ENNReal.ofReal (2 * ρ δ' * L n) := by
          rw [hK₂, ENNReal.ofReal_coe_nnreal]
          gcongr
          exact hJ.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hJ' (by positivity)))
      _ = ENNReal.ofReal (ρ δ' * (1 + 2 * K₂ * L n)) := by
          rw [← ENNReal.ofReal_mul hK₂0, ← ENNReal.ofReal_add hρ0 (by have := hL0 n; positivity)]
          congr 1
          ring
  · -- scaling
    filter_upwards [hev3] with n hn t ht
    have hδn : 0 < δ n := vcClassificationRate_pos (by omega)
    refine le_of_eq ?_
    simp only [hρ]
    rw [sqrt_two_mul_rpow_scale hcK0.le (by linarith)]
    ring
  · -- the rate equation
    filter_upwards [hev3] with n hn
    have hδn : 0 < δ n := vcClassificationRate_pos (by omega)
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hl1 : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hs1 : 1 ≤ Real.sqrt (Real.log n) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hl1
    have hLM : L n ≤ M * Real.sqrt (Real.log n) := by
      have hsq : Real.sqrt (w * (b + Real.log n)) ≤
          Real.sqrt (w * (b + 1)) * Real.sqrt (Real.log n) := by
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have : b + Real.log n ≤ (b + 1) * Real.log n := by nlinarith
        nlinarith
      simp only [hL, hM]
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have hw' : 0 ≤ Real.sqrt w := Real.sqrt_nonneg _
      nlinarith
    rw [mul_assoc (r1 * _), sqrt_mul_vcClassificationRate_sq hkap (by omega), hρeq _ hδn]
    have hdγ : 0 < δ n ^ γ := Real.rpow_pos_of_pos hδn _
    have key : 1 + 2 * K₂ * L n ≤ (1 + 2 * K₂ * M) * Real.sqrt (Real.log n) := by
      have := mul_le_mul_of_nonneg_left hLM (by positivity : 0 ≤ 2 * K₂)
      nlinarith
    calc δ n ^ γ * r1 * (1 + 2 * K₂ * L n)
        ≤ δ n ^ γ * r1 * ((1 + 2 * K₂ * M) * Real.sqrt (Real.log n)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by ring
  · filter_upwards [hev3] with n hn
    exact vcClassificationRate_pos (by omega)

/-- **Example 3.4.24, discrepancy** (p. 459): under the hypotheses of `classification_rate_vc`,
`μ(θ̂ₙ ≠ θ₀) = ‖θ̂ₙ − θ₀‖_{P,1}/2 = O*_P((log n/n)^{ϰ/(ϰ+2)})`, through Lemma 3.4.22
(`classification_disagreement_rate_bayes`). -/
theorem classification_disagreement_rate_vc {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) (S : Set (X → Bool))
    (hSc : S.Countable) (hSm : ∀ θ ∈ S, Measurable θ) (hθ0 : bayesClassifier κ ∈ S) {V : ℕ}
    (hV : ∀ s : Finset X, Shatters ((fun θ => {x | θ x = true}) '' S) s → s.card ≤ V)
    (θh : ℕ → Ω → X → Bool) (hθh : ∀ n ω, θh n ω ∈ S) {C kap : ℝ} (hC : 0 < C)
    (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          vcClassificationRate kap n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      μ.real {x | θh n ω x ≠ bayesClassifier κ x} / (Real.log n / n) ^ (kap / (kap + 2)) := by
  have h := classification_disagreement_rate_bayes μ κ S hSm hθ0 θh hθh hC hkap hT
    (vcClassificationRate kap) ((eventually_ge_atTop 2).mono fun n hn =>
      vcClassificationRate_pos hn)
    (classification_rate_vc μ κ hZ hind hlaw S hSc hSm hθ0 hV θh hθh hC hkap hT hnear)
  have heq : ∀ n : ℕ, (vcClassificationRate kap n ^ 2) ^ (kap / (kap + 1)) =
      (Real.log n / n) ^ (kap / (kap + 2)) := fun n => by
    have hq := log_div_natCast_nonneg n
    unfold vcClassificationRate
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq, ← Real.rpow_mul hq]
    congr 1
    field_simp
    ring
  simpa only [heq] using h

/-! ### Exact empirical risk minimizers over arbitrary classes -/

omit [MeasurableSpace X] in
/-- An exact empirical risk minimizer exists over every nonempty class of classifiers: the
empirical risk `∑ᵢ m_θ(zᵢ)` depends on `θ` only through `(θ(x₁), …, θ(xₙ)) ∈ Boolⁿ`. -/
theorem exists_forall_sum_zeroOneLoss_le (S : Set (X → Bool)) (hS : S.Nonempty) {n : ℕ}
    (z : Fin n → X × Bool) :
    ∃ θ ∈ S, ∀ θ' ∈ S, ∑ i, zeroOneLoss θ (z i) ≤ ∑ i, zeroOneLoss θ' (z i) := by
  classical
  set p : (X → Bool) → Fin n → Bool := fun θ i => θ (z i).1 with hp
  have hfin : (p '' S).Finite := Set.toFinite _
  obtain ⟨b, hb, hmin⟩ := hfin.toFinset.exists_min_image
    (fun b => ∑ i, if (z i).2 = b i then (0 : ℝ) else 1)
    (by obtain ⟨b, hb⟩ := hS.image p; exact ⟨b, hfin.mem_toFinset.2 hb⟩)
  obtain ⟨θ, hθ, rfl⟩ := hfin.mem_toFinset.1 hb
  refine ⟨θ, hθ, fun θ' hθ' => ?_⟩
  simpa [zeroOneLoss, hp] using hmin (p θ') (hfin.mem_toFinset.2 ⟨θ', hθ', rfl⟩)

/-- An empirical risk minimizer over a nonempty class `S` of classifiers (not necessarily
finite), for data `z : Fin n → X × Bool`. -/
noncomputable def ermClassifierOfSet (S : Set (X → Bool)) (hS : S.Nonempty) {n : ℕ}
    (z : Fin n → X × Bool) : X → Bool :=
  (exists_forall_sum_zeroOneLoss_le S hS z).choose

omit [MeasurableSpace X] in
theorem ermClassifierOfSet_mem (S : Set (X → Bool)) (hS : S.Nonempty) {n : ℕ}
    (z : Fin n → X × Bool) : ermClassifierOfSet S hS z ∈ S :=
  (exists_forall_sum_zeroOneLoss_le S hS z).choose_spec.1

omit [MeasurableSpace X] in
/-- The empirical risk minimizer over `S` satisfies the near-minimization condition of
Theorem 3.4.23 trivially: `max(0, (ℙₙ m_θ̂ₙ − ℙₙ m_θ₀)/Dₙ) = 0` for `θ₀ ∈ S`, `Dₙ ≥ 0`. -/
theorem boundedOuterProb_ermClassifierOfSet_near {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} (S : Set (X → Bool)) (hS : S.Nonempty) {θ0 : X → Bool} (hθ0 : θ0 ∈ S)
    {Z : ℕ → Ω → X × Bool} (D : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n) :
    BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n,
          zeroOneLoss (ermClassifierOfSet S hS fun i : Fin n => Z i ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss θ0 (Z i ω)) / D n) := by
  intro ε hε
  refine ⟨0, Eventually.of_forall fun n => ?_⟩
  have hempty : {ω | (0 : ℝ) < |max 0 (((n : ℝ)⁻¹ * ∑ i : Fin n,
      zeroOneLoss (ermClassifierOfSet S hS fun i : Fin n => Z i ω) (Z i ω) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss θ0 (Z i ω)) / D n)|} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    have hle := (exists_forall_sum_zeroOneLoss_le S hS fun i : Fin n => Z i ω).choose_spec.2
      θ0 hθ0
    have hnum : (n : ℝ)⁻¹ * ∑ i : Fin n,
        zeroOneLoss (ermClassifierOfSet S hS fun i : Fin n => Z i ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss θ0 (Z i ω) ≤ 0 := by
      rw [← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by unfold ermClassifierOfSet; linarith)
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hnum (hD n)), abs_zero]
  rw [hempty, measure_empty]
  exact zero_le

/-! ### Non-vacuity: thresholds on `ℕ` -/

/-- The threshold classifier `x ↦ 1{x ≥ k}` on `ℕ`. -/
def natThreshold (k : ℕ) (x : ℕ) : Bool := decide (k ≤ x)

/-- The class of all thresholds on `ℕ`, an infinite VC class of index `1`. -/
def natThresholdClass : Set (ℕ → Bool) := range natThreshold

/-- The sets `{x ≥ k}` shatter no set of more than one point. -/
theorem card_le_one_of_shatters_natThreshold (s : Finset ℕ)
    (hs : Shatters ((fun θ => {x | θ x = true}) '' natThresholdClass) s) : s.card ≤ 1 := by
  have key : ∀ a ∈ s, ∀ b ∈ s, a < b → False := by
    intro a ha b hb hab
    obtain ⟨c, ⟨θ, ⟨k, rfl⟩, rfl⟩, hc⟩ := hs {a} (Finset.singleton_subset_iff.2 ha)
    have ha' : a ∈ (↑s : Set ℕ) ∩ {x | natThreshold k x = true} := by rw [hc]; simp
    have hka : k ≤ a := by simpa [natThreshold] using ha'.2
    have hb' : b ∈ (↑s : Set ℕ) ∩ {x | natThreshold k x = true} :=
      ⟨hb, by simp only [natThreshold, mem_ofPred_eq, decide_eq_true_eq]; omega⟩
    rw [hc] at hb'
    simp only [Finset.coe_singleton, mem_singleton_iff] at hb'
    omega
  by_contra h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 h)
  rcases lt_or_gt_of_ne hab with h' | h'
  · exact key a ha b hb h'
  · exact key b hb a ha h'

/-- The law on `Bool` giving `true` probability `p`. -/
private noncomputable def boolLawVC (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private theorem isProbabilityMeasure_boolLawVC {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (boolLawVC p) := by
  refine ⟨?_⟩
  simp only [boolLawVC, _root_.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  norm_num

/-- The label kernel of the threshold example: `η(x) = 3/4` for `x ≥ 1` and `η(0) = 1/4`. -/
noncomputable def thresholdLabelKernel : Kernel ℕ Bool :=
  Kernel.ofFunOfCountable fun x => boolLawVC (if 1 ≤ x then 3 / 4 else 1 / 4)

instance : IsMarkovKernel thresholdLabelKernel :=
  ⟨fun x => by
    change IsProbabilityMeasure (boolLawVC (if 1 ≤ x then 3 / 4 else 1 / 4))
    exact isProbabilityMeasure_boolLawVC (by split_ifs <;> norm_num)
      (by split_ifs <;> norm_num)⟩

theorem condProb_thresholdLabelKernel (x : ℕ) :
    condProb thresholdLabelKernel x = if 1 ≤ x then 3 / 4 else 1 / 4 := by
  change (boolLawVC (if 1 ≤ x then 3 / 4 else 1 / 4) {true}).toReal = _
  simp only [boolLawVC, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_singleton true)]
  rw [Measure.dirac_apply' _ (measurableSet_singleton true)]
  simp only [Set.indicator, mem_singleton_iff, Bool.false_eq_true, ite_false, Pi.one_apply,
    mul_zero, add_zero, mul_one]
  rw [ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

/-- In the threshold example the Bayes classifier is the threshold at `1`. -/
theorem bayesClassifier_thresholdLabelKernel :
    bayesClassifier thresholdLabelKernel = natThreshold 1 := by
  funext x
  simp only [bayesClassifier, condProb_thresholdLabelKernel, natThreshold]
  split_ifs with h <;> simp [h] <;> norm_num

/-- The input law of the threshold example: geometric with success probability `1/2`,
`μ{x} = 2^{−(x+1)}`; every input has positive probability. -/
noncomputable def thresholdInputLaw : Measure ℕ :=
  geometricMeasure ⟨1 / 2, by norm_num, by norm_num⟩

instance : IsProbabilityMeasure thresholdInputLaw := by
  unfold thresholdInputLaw; infer_instance

/-- The margin condition of the threshold example holds with `C = 4`, `ϰ = 1`. -/
theorem measureReal_threshold_margin_le (t : ℝ) (ht : 0 < t) :
    thresholdInputLaw.real {x | |condProb thresholdLabelKernel x - 1 / 2| < t} ≤
      4 * t ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  have habs : ∀ x, |condProb thresholdLabelKernel x - 1 / 2| = 1 / 4 := fun x => by
    rw [condProb_thresholdLabelKernel]; split_ifs <;> norm_num [abs_of_pos, abs_of_neg]
  by_cases h : t ≤ 1 / 4
  · have : {x | |condProb thresholdLabelKernel x - 1 / 2| < t} = ∅ := by
      ext x; simp only [habs, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact h
    rw [this, measureReal_empty]; positivity
  · exact measureReal_le_one.trans (by linarith)

/-- **Non-vacuity of `classification_rate_vc`** (Example 3.4.24 for an infinite VC class): the
class of all thresholds `1{x ≥ k}`, `k ∈ ℕ`, on `ℕ` (VC dimension `1`), geometric inputs
`μ{x} = 2^{−(x+1)}`, `η = 3/4` on `{x ≥ 1}` and `η(0) = 1/4` (Bayes classifier `1{x ≥ 1}`, margin
condition with `ϰ = 1`), i.i.d. observations under the infinite product measure, and the exact
empirical risk minimizer over the infinite class. Every hypothesis is discharged; the excess risk
is `O*_P((log n/n)^{2/3})`. Since `|η − 1/2| = 1/4` everywhere, the margin condition holds
trivially (`μ(|η − 1/2| < t) = 0` for `t ≤ 1/4`); the example does not exercise a genuine
margin with `η` crossing `1/2`. -/
theorem classification_rate_vc_nonvacuous :
    BoundedOuterProb
      (fun _ => Measure.infinitePi fun _ : ℕ => thresholdInputLaw ⊗ₘ thresholdLabelKernel)
      fun n (ω : ℕ → ℕ × Bool) =>
        Real.sqrt (∫ z, zeroOneLoss (ermClassifierOfSet natThresholdClass
            ⟨_, mem_range_self 0⟩ fun i : Fin n => ω i) z
              ∂(thresholdInputLaw ⊗ₘ thresholdLabelKernel) -
          ∫ z, zeroOneLoss (bayesClassifier thresholdLabelKernel) z
            ∂(thresholdInputLaw ⊗ₘ thresholdLabelKernel)) / vcClassificationRate 1 n := by
  have hZ : ∀ i, Measurable fun ω : ℕ → ℕ × Bool => ω i := fun i => measurable_pi_apply i
  have hind : iIndepFun (fun i (ω : ℕ → ℕ × Bool) => ω i)
      (Measure.infinitePi fun _ : ℕ => thresholdInputLaw ⊗ₘ thresholdLabelKernel) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => thresholdInputLaw ⊗ₘ thresholdLabelKernel)
      (X := fun _ => id) fun _ => measurable_id
  have hlaw : ∀ i, (Measure.infinitePi fun _ : ℕ =>
      thresholdInputLaw ⊗ₘ thresholdLabelKernel).map (fun ω : ℕ → ℕ × Bool => ω i) =
      thresholdInputLaw ⊗ₘ thresholdLabelKernel :=
    fun i => Measure.infinitePi_map_eval _ i
  have hθ0 : bayesClassifier thresholdLabelKernel ∈ natThresholdClass := by
    rw [bayesClassifier_thresholdLabelKernel]; exact mem_range_self 1
  have hnear := boundedOuterProb_ermClassifierOfSet_near
    (Pr := Measure.infinitePi fun _ : ℕ => thresholdInputLaw ⊗ₘ thresholdLabelKernel)
    (Z := fun i (ω : ℕ → ℕ × Bool) => ω i) natThresholdClass ⟨_, mem_range_self 0⟩ hθ0
    (fun n : ℕ => vcClassificationRate 1 n ^ 2) fun _ => sq_nonneg _
  exact classification_rate_vc thresholdInputLaw thresholdLabelKernel hZ hind hlaw
    natThresholdClass (countable_range _) (fun θ _ => measurable_of_countable θ) hθ0
    card_le_one_of_shatters_natThreshold
    (fun n (ω : ℕ → ℕ × Bool) =>
      ermClassifierOfSet natThresholdClass ⟨_, mem_range_self 0⟩ fun i : Fin n => ω i)
    (fun n ω => ermClassifierOfSet_mem _ _ _) (C := 4) (kap := 1) (by norm_num) one_pos
    measureReal_threshold_margin_le hnear

end EmpiricalProcess.RateApplications
