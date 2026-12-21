/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorMedianNormality

/-!
# Z-estimators: consistency and the near-zero property of the sample median and MAD

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.3.1,
Example 3.3.9 (p. 421), with Theorem 3.3.1 (p. 418): the median and the median deviation
are Z-estimators of `(μ, σ)` for `ψ_{μ,σ}(x) = (sign((x − μ)/σ), sign(|(x − μ)/σ| − β))`
(`medianPsi`, Mathlib's `sign`, `sign 0 = 0`). Theorem 3.3.1 assumes that the estimators are
consistent and satisfy `Ψₙ(θ̂ₙ) = o_{P*}(n^{-1/2})`. This file proves both properties for the
sample median and the sample median absolute deviation (MAD), and so removes them from the
asymptotic normality result.

A *sample median* of `x₀, …, x_{n−1}` is any `m` with at most half of the points strictly below
`m` and at most half strictly above (`IsSampleMedian`); one always exists
(`exists_isSampleMedian`; the lower median is one). The estimator is
`θ̂ₙ = (m̂ₙ, d̂ₙ/β)`, where `m̂ₙ` is a sample median of `X₀, …, X_{n−1}` and `d̂ₙ` a sample median
of `|X₀ − m̂ₙ|, …, |X_{n−1} − m̂ₙ|`; any such choice is allowed, measurable or not.

## Main results

* `abs_sum_sign_sub_le`: for a sample median `m`, `|∑ⱼ sign(xⱼ − m)| ≤ #{j : xⱼ = m}`.
* `ae_injective_of_noAtoms`: i.i.d. observations from a law without atoms are almost surely
  pairwise distinct, so the right side is at most `1` (and at most `2` for the absolute
  deviations, `card_filter_abs_sub_eq_le_two`).
* `tendsto_measure_two_mul_card_le`: the law of large numbers in the form used for consistency.
* `tendsto_measure_sampleMedian_sub`, `tendsto_measure_sampleMAD_sub`: **consistency** of `m̂ₙ`
  and `d̂ₙ` under the identifiability conditions that `μ₀` is the unique median of `P` and `d₀`
  the unique median of `|X − μ₀|`.
* `median_identifiable_of_hasDerivAt`, `mad_identifiable_of_hasDerivAt`: these conditions follow
  from the differentiability hypotheses of Example 3.3.9 and `Pψ_{θ₀} = 0`.
* `tendsto_measure_sampleMedianMAD_sub`: **consistency** `θ̂ₙ → θ₀` in outer probability.
* `norm_sqrt_smul_medianPsi_le`, `tendsto_measure_sqrt_smul_medianPsi_sampleMedianMAD`:
  **the near-zero property**, `‖√nΨₙ(θ̂ₙ)‖ ≤ 2/√n` almost surely for `n ≥ 3`, so
  `√nΨₙ(θ̂ₙ) → 0` in outer probability.
* `weakConv_sampleMedianMAD`: **asymptotic normality of the sample median and MAD**:
  `√n(θ̂ₙ − θ₀)` converges weakly to the image of `N(0, S)`, `S = Cov(ψ_{θ₀}(X₀))`, under
  `v ↦ G(−v)` for a continuous left inverse `G` of `Ψ̇`; no estimator hypothesis remains.

## Hypotheses and deviations from the book

* The law `P` of `X₀` is assumed to have no atoms. This is used for the near-zero property
  (ties among the observations have probability zero) and for `d̂ₙ > 0` when `n ≥ 3`
  (`pos_of_isSampleMedian_abs_sub`), which keeps the estimator in the parameter set. The
  differentiability hypotheses already exclude atoms at `μ₀` and `μ₀ ± βσ₀`, so the addition
  concerns atoms elsewhere only. With such atoms the sign sums need not be `o(√n)` uniformly in
  the location of the estimator, and this case is not treated.
* The analytic hypotheses are those of `weakConv_median_gaussian` (the distribution function
  is differentiable at `μ₀`, `μ₀ ± βσ₀` with `f(μ₀) ≠ 0`, `f(μ₀ − βσ₀) + f(μ₀ + βσ₀) ≠ 0`, and
  `Pψ_{θ₀} = 0`, `σ₀ > 0`, `β > 0`); they also give the identifiability used for consistency.
* For `n ≤ 2` the sample MAD may vanish, so `θ̂ₙ` need not lie in the parameter set
  `ℝ × (0, ∞)`. The proof applies the normality theorem to the estimator with `σ` replaced by
  `1` when `d̂ₙ ≤ 0`, which agrees with `θ̂ₙ` almost surely for `n ≥ 3`, and transfers the
  limit (Lemma 1.10.2 (i)).
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ### Sample medians -/

section SampleMedian

/-- `m` is a **sample median** of `x 0, …, x (n − 1)`: at most half of the points lie strictly
below `m` and at most half strictly above. -/
def IsSampleMedian (n : ℕ) (x : ℕ → ℝ) (m : ℝ) : Prop :=
  2 * ((Finset.range n).filter fun j => x j < m).card ≤ n ∧
    2 * ((Finset.range n).filter fun j => m < x j).card ≤ n

/-- **A sample median exists**: the smallest sample point `xᵢ` with `#{j : xⱼ ≤ xᵢ} ≥ n/2` (the
lower median) is one. -/
theorem exists_isSampleMedian (n : ℕ) (x : ℕ → ℝ) : ∃ m, IsSampleMedian n x m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [IsSampleMedian]⟩
  set S := (Finset.range n).filter fun i =>
    n ≤ 2 * ((Finset.range n).filter fun j => x j ≤ x i).card with hS
  have hSne : S.Nonempty := by
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range n) x ⟨0, Finset.mem_range.2 hn⟩
    refine ⟨i, Finset.mem_filter.2 ⟨hi, ?_⟩⟩
    rw [Finset.filter_true_of_mem fun j hj => hmax j hj, Finset.card_range]
    omega
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image S x hSne
  obtain ⟨-, hi0c⟩ := Finset.mem_filter.1 hi0
  refine ⟨x i0, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hne : ((Finset.range n).filter fun j => x j < x i0).Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image _ x hne
    obtain ⟨hkr, hklt⟩ := Finset.mem_filter.1 hk
    have heq : ((Finset.range n).filter fun j => x j ≤ x k) =
        (Finset.range n).filter fun j => x j < x i0 := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj, hjk⟩
        exact ⟨hj, lt_of_le_of_lt hjk hklt⟩
      · rintro ⟨hj, hji⟩
        exact ⟨hj, hkmax j (Finset.mem_filter.2 ⟨hj, hji⟩)⟩
    have hkS : k ∈ S := Finset.mem_filter.2 ⟨hkr, by rw [heq]; omega⟩
    exact absurd (hmin k hkS) (not_le.2 hklt)
  · have hc := Finset.card_filter_add_card_filter_not (s := Finset.range n)
      (fun j => x j ≤ x i0)
    rw [Finset.card_range] at hc
    have h2 : ((Finset.range n).filter fun j => x i0 < x j) =
        (Finset.range n).filter fun j => ¬x j ≤ x i0 := by
      ext j
      simp [not_le]
    rw [h2]
    omega

/-- **The sign sum at a sample median is bounded by the number of ties**:
`|∑_{j<n} sign(xⱼ − m)| ≤ #{j < n : xⱼ = m}`. -/
theorem abs_sum_sign_sub_le {n : ℕ} {x : ℕ → ℝ} {m : ℝ} (h : IsSampleMedian n x m) :
    |∑ j ∈ Finset.range n, Real.sign (x j - m)| ≤
      (((Finset.range n).filter fun j => x j = m).card : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  have e1 := Finset.natCast_card_filter (R := ℝ) (fun j => x j < m) (Finset.range n)
  have e2 := Finset.natCast_card_filter (R := ℝ) (fun j => x j = m) (Finset.range n)
  have e3 := Finset.natCast_card_filter (R := ℝ) (fun j => m < x j) (Finset.range n)
  have hsum : ∑ j ∈ Finset.range n, Real.sign (x j - m) =
      ∑ j ∈ Finset.range n, ((if m < x j then (1 : ℝ) else 0) - if x j < m then 1 else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy (x j) m with hj | hj | hj
    · simp [Real.sign_of_neg (sub_neg.2 hj), hj, not_lt.2 hj.le]
    · simp [hj]
    · simp [Real.sign_of_pos (sub_pos.2 hj), hj, not_lt.2 hj.le]
  have htot : (n : ℝ) = ∑ j ∈ Finset.range n, ((if x j < m then (1 : ℝ) else 0) +
      (if x j = m then 1 else 0) + if m < x j then 1 else 0) := by
    rw [Finset.sum_congr rfl fun j _ => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    rcases lt_trichotomy (x j) m with hj | hj | hj
    · simp [hj, hj.ne, not_lt.2 hj.le]
    · simp [hj]
    · simp [hj, hj.ne', not_lt.2 hj.le]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← e1, ← e2, ← e3] at htot
  rw [hsum, Finset.sum_sub_distrib, ← e1, ← e3]
  have h1' : (2 : ℝ) * ((Finset.range n).filter fun j => x j < m).card ≤ n := by exact_mod_cast h1
  have h2' : (2 : ℝ) * ((Finset.range n).filter fun j => m < x j).card ≤ n := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- With pairwise distinct points there is at most one tie: `#{j < n : xⱼ = m} ≤ 1`. -/
theorem card_filter_eq_le_one {n : ℕ} {x : ℕ → ℝ} (hx : Function.Injective x) (m : ℝ) :
    ((Finset.range n).filter fun j => x j = m).card ≤ 1 :=
  Finset.card_le_one.2 fun _ ha _ hb =>
    hx ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)

/-- With pairwise distinct points at most two absolute deviations from `m` equal `d`. -/
theorem card_filter_abs_sub_eq_le_two {n : ℕ} {x : ℕ → ℝ} (hx : Function.Injective x)
    (m d : ℝ) : ((Finset.range n).filter fun j => |x j - m| = d).card ≤ 2 := by
  calc ((Finset.range n).filter fun j => |x j - m| = d).card
      ≤ (((Finset.range n).filter fun j => x j = m + d) ∪
          (Finset.range n).filter fun j => x j = m - d).card := by
        refine Finset.card_le_card fun j hj => ?_
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases le_or_gt 0 (x j - m) with h | h
        · rw [abs_of_nonneg h] at hj
          exact Or.inl ⟨hj.1, by linarith [hj.2]⟩
        · rw [abs_of_neg h] at hj
          exact Or.inr ⟨hj.1, by linarith [hj.2]⟩
    _ ≤ ((Finset.range n).filter fun j => x j = m + d).card +
          ((Finset.range n).filter fun j => x j = m - d).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := add_le_add (card_filter_eq_le_one hx _) (card_filter_eq_le_one hx _)

/-- With `n ≥ 3` pairwise distinct points, a sample median of the absolute deviations from a
sample median is positive. -/
theorem pos_of_isSampleMedian_abs_sub {n : ℕ} (hn : 3 ≤ n) {x : ℕ → ℝ}
    (hx : Function.Injective x) {m d : ℝ} (hd : IsSampleMedian n (fun j => |x j - m|) d) :
    0 < d := by
  by_contra hle
  push Not at hle
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.range n)
    (fun j => x j = m)
  rw [Finset.card_range] at hc
  have hsub : ((Finset.range n).filter fun j => ¬x j = m) ⊆
      (Finset.range n).filter fun j => d < |x j - m| := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_le_of_lt hle (abs_pos.2 (sub_ne_zero.2 hj.2))⟩
  have h1 := Finset.card_le_card hsub
  have h2 := card_filter_eq_le_one (n := n) hx m
  have h3 : 2 * ((Finset.range n).filter fun j => d < |x j - m|).card ≤ n := hd.2
  omega

end SampleMedian

/-! ### Probability tools -/

section Tools

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **Ties have probability zero**: pairwise independent, identically distributed real
observations whose law has no atoms are almost surely pairwise distinct. -/
theorem ae_injective_of_noAtoms [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hatom : ∀ x, μ.map (X 0) {x} = 0) :
    ∀ᵐ ω ∂μ, Function.Injective fun j => X j ω := by
  have hnull : ∀ i j, i ≠ j → μ {ω | X i ω = X j ω} = 0 := by
    intro i j hij
    have hprod := (hind hij).map_prod_eq_prod_map_map (hX i).aemeasurable (hX j).aemeasurable
    have hset : {ω | X i ω = X j ω} = (fun ω => (X i ω, X j ω)) ⁻¹' Set.diagonal ℝ := rfl
    have hzero : ∀ x, (μ.map (X j)) (Prod.mk x ⁻¹' Set.diagonal ℝ) = 0 := fun x => by
      have : Prod.mk x ⁻¹' Set.diagonal ℝ = {x} := by
        ext y
        simp [Set.mem_diagonal_iff, eq_comm]
      rw [this, (hid j).map_eq]
      exact hatom x
    rw [hset, ← Measure.map_apply ((hX i).prodMk (hX j)) measurableSet_diagonal, hprod,
      Measure.prod_apply measurableSet_diagonal]
    simp [hzero]
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ i, ⋃ j, {ω | i ≠ j ∧ X i ω = X j ω}) ?_ ?_
  · intro ω hω
    have hω' : ¬Function.Injective fun j => X j ω := hω
    simp only [Function.Injective] at hω'
    push Not at hω'
    obtain ⟨i, j, hij, hne⟩ := hω'
    exact Set.mem_iUnion₂.2 ⟨i, j, hne, hij⟩
  · refine measure_iUnion_null fun i => measure_iUnion_null fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · exact measure_mono_null (fun ω hω => hω.2) (hnull i j hij)

open Classical in
/-- **The law of large numbers in counting form**: if `P(A) > 1/2`, the probability that at most
half of `X₀, …, X_{n−1}` fall in `A` tends to zero (Etemadi's strong law, Mathlib's
`strong_law_ae_real`). -/
theorem tendsto_measure_two_mul_card_le [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {A : Set ℝ} (hA : MeasurableSet A)
    (hPA : 1 / 2 < (μ.map (X 0)).real A) :
    Tendsto (fun n : ℕ => μ {ω | 2 * ((Finset.range n).filter fun j => X j ω ∈ A).card ≤ n})
      atTop (𝓝 0) := by
  set g : ℝ → ℝ := A.indicator fun _ => 1 with hg
  have hgm : Measurable g := measurable_const.indicator hA
  have hint : Integrable (fun ω => g (X 0 ω)) μ :=
    Integrable.of_bound (hgm.comp (hX 0)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      simp only [hg, Real.norm_eq_abs]
      by_cases h : X 0 ω ∈ A <;> simp [h])
  have hs := strong_law_ae_real (fun i ω => g (X i ω)) hint
    (fun i j hij => (hind hij).comp hgm hgm) (fun i => (hid i).comp hgm)
  have hmean : μ[fun ω => g (X 0 ω)] = (μ.map (X 0)).real A := by
    rw [← integral_map (f := g) (hX 0).aemeasurable hgm.aestronglyMeasurable]
    exact integral_indicator_one hA
  rw [hmean] at hs
  have hm := tendstoInMeasure_of_tendsto_ae
    (f := fun (n : ℕ) ω => (∑ i ∈ Finset.range n, g (X i ω)) / n)
    (g := fun _ => (μ.map (X 0)).real A)
    (fun n => ((Finset.measurable_sum _ fun i _ => hgm.comp (hX i)).div_const _
      ).aestronglyMeasurable) hs
  set δ := (μ.map (X 0)).real A - 1 / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hm (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδpos)) (Eventually.of_forall fun n => zero_le)
    ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine measure_mono fun ω hω => ?_
  have hω' : 2 * ((Finset.range n).filter fun j => X j ω ∈ A).card ≤ n := hω
  have hcount : ∑ i ∈ Finset.range n, g (X i ω) =
      (((Finset.range n).filter fun j => X j ω ∈ A).card : ℝ) := by
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hg, Set.indicator_apply]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (∑ i ∈ Finset.range n, g (X i ω)) / n ≤ 1 / 2 := by
    rw [hcount, div_le_iff₀ hnpos]
    have : (2 : ℝ) * ((Finset.range n).filter fun j => X j ω ∈ A).card ≤ n := by
      exact_mod_cast hω'
    linarith
  show ENNReal.ofReal δ ≤ edist _ _
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_sub_comm, abs_of_pos (by linarith)]
  linarith

end Tools

/-! ### Consistency -/

section Consistency

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

open Classical in
/-- **Consistency of the sample median**: if `μ₀` is the unique median of `P` in the sense that
`P(−∞, μ₀ + ε] > 1/2` and `P[μ₀ − ε, ∞) > 1/2` for every `ε > 0`, every sample median `m̂ₙ`
converges to `μ₀` in outer probability. -/
theorem tendsto_measure_sampleMedian_sub [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {m0 : ℝ}
    (hup : ∀ ε : ℝ, 0 < ε → 1 / 2 < (μ.map (X 0)).real (Iic (m0 + ε)))
    (hlo : ∀ ε : ℝ, 0 < ε → 1 / 2 < (μ.map (X 0)).real (Ici (m0 - ε)))
    {m : ℕ → Ω → ℝ} (hm : ∀ n ω, IsSampleMedian n (fun j => X j ω) (m n ω)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε < |m n ω - m0|}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_measure_of_subset_union_two (fun n => ?_)
    (tendsto_measure_two_mul_card_le hX hind hid measurableSet_Iic (hup ε hε))
    (tendsto_measure_two_mul_card_le hX hind hid measurableSet_Ici (hlo ε hε))
  intro ω hω
  have hω' : ε < |m n ω - m0| := hω
  rcases lt_abs.1 hω' with h | h
  · left
    show 2 * ((Finset.range n).filter fun j => X j ω ∈ Iic (m0 + ε)).card ≤ n
    refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => ?_)) (hm n ω).1
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_le_of_lt (mem_Iic.1 hj.2) (by linarith)⟩
  · right
    show 2 * ((Finset.range n).filter fun j => X j ω ∈ Ici (m0 - ε)).card ≤ n
    refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => ?_)) (hm n ω).2
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_lt_of_le (by linarith) (mem_Ici.1 hj.2)⟩

open Classical in
/-- **Consistency of the sample median absolute deviation**: if `m̂ₙ → μ₀` in outer probability
and `d₀` is the unique median of `|X − μ₀|` in the sense that `P(|X − μ₀| ≤ d₀ + ε) > 1/2` and
`P(|X − μ₀| ≥ d₀ − ε) > 1/2` for every `ε > 0`, every sample median `d̂ₙ` of
`|X₀ − m̂ₙ|, …, |X_{n−1} − m̂ₙ|` converges to `d₀` in outer probability. -/
theorem tendsto_measure_sampleMAD_sub [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {m0 d0 : ℝ}
    (hup : ∀ ε : ℝ, 0 < ε → 1 / 2 < (μ.map (X 0)).real {z | |z - m0| ≤ d0 + ε})
    (hlo : ∀ ε : ℝ, 0 < ε → 1 / 2 < (μ.map (X 0)).real {z | d0 - ε ≤ |z - m0|})
    {m d : ℕ → Ω → ℝ}
    (hmcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε < |m n ω - m0|}) atTop (𝓝 0))
    (hd : ∀ n ω, IsSampleMedian n (fun j => |X j ω - m n ω|) (d n ω)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε < |d n ω - d0|}) atTop (𝓝 0) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have habs : Measurable fun z : ℝ => |z - m0| :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
  refine tendsto_measure_of_subset_union_two (fun n => ?_) (hmcons (ε / 2) hε2)
    (tendsto_measure_of_subset_union_two (fun n => subset_rfl)
      (tendsto_measure_two_mul_card_le hX hind hid (measurableSet_le habs measurable_const)
        (hup (ε / 2) hε2))
      (tendsto_measure_two_mul_card_le hX hind hid (measurableSet_le measurable_const habs)
        (hlo (ε / 2) hε2)))
  intro ω hω
  have hω' : ε < |d n ω - d0| := hω
  by_cases hmω : ε / 2 < |m n ω - m0|
  · exact Or.inl hmω
  right
  push Not at hmω
  have htri : ∀ j, abs (abs (X j ω - m n ω) - abs (X j ω - m0)) ≤ ε / 2 := fun j => by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [show X j ω - m n ω - (X j ω - m0) = -(m n ω - m0) by ring, abs_neg]
    exact hmω
  rcases lt_abs.1 hω' with h | h
  · left
    show 2 * ((Finset.range n).filter fun j => X j ω ∈ {z | |z - m0| ≤ d0 + ε / 2}).card ≤ n
    refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => ?_)) (hd n ω).1
    rw [Finset.mem_filter] at hj ⊢
    have h1 : |X j ω - m0| ≤ d0 + ε / 2 := hj.2
    have h2 := (abs_le.1 (htri j)).2
    exact ⟨hj.1, by linarith⟩
  · right
    show 2 * ((Finset.range n).filter fun j => X j ω ∈ {z | d0 - ε / 2 ≤ |z - m0|}).card ≤ n
    refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => ?_)) (hd n ω).2
    rw [Finset.mem_filter] at hj ⊢
    have h1 : d0 - ε / 2 ≤ |X j ω - m0| := hj.2
    have h2 := (abs_le.1 (htri j)).1
    exact ⟨hj.1, by linarith⟩

end Consistency

/-! ### Identifiability from the differentiability hypotheses -/

section Identifiability

/-- The derivative of a distribution function is nonnegative. -/
theorem nonneg_of_hasDerivAt_cdf {P : Measure ℝ} [IsProbabilityMeasure P] {f t : ℝ}
    (h : HasDerivAt (cdf P) f t) : 0 ≤ f := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h) (Eventually.of_forall fun y => ?_)
  rw [slope_def_field]
  rcases le_total y t with hy | hy
  · exact div_nonneg_of_nonpos (sub_nonpos.2 ((cdf P).mono hy)) (sub_nonpos.2 hy)
  · exact div_nonneg (sub_nonneg.2 ((cdf P).mono hy)) (sub_nonneg.2 hy)

/-- A distribution function with a positive derivative at `t` is strictly larger to the right of
`t` and strictly smaller to the left. -/
theorem cdf_lt_of_hasDerivAt_pos {P : Measure ℝ} [IsProbabilityMeasure P] {f t : ℝ}
    (h : HasDerivAt (cdf P) f t) (hf : 0 < f) {ε : ℝ} (hε : 0 < ε) :
    cdf P (t - ε) < cdf P t ∧ cdf P t < cdf P (t + ε) := by
  have hs := hasDerivAt_iff_tendsto_slope.1 h
  have hev : ∀ᶠ y in 𝓝[≠] t, 0 < slope (cdf P) t y := hs.eventually (lt_mem_nhds hf)
  constructor
  · have hl : ∀ᶠ y in 𝓝[<] t, 0 < slope (cdf P) t y :=
      hev.filter_mono (nhdsWithin_mono _ (show Iio t ⊆ {t}ᶜ from fun _ hy => ne_of_lt hy))
    obtain ⟨y, hy, hyI⟩ := (hl.and (Ioo_mem_nhdsLT (show t - ε < t by linarith))).exists
    rw [slope_def_field] at hy
    have hyt : y - t < 0 := sub_neg.2 hyI.2
    have : cdf P y - cdf P t < 0 := by
      by_contra hc
      push Not at hc
      have := div_nonpos_of_nonneg_of_nonpos hc hyt.le
      linarith
    linarith [(cdf P).mono hyI.1.le]
  · have hr : ∀ᶠ y in 𝓝[>] t, 0 < slope (cdf P) t y :=
      hev.filter_mono (nhdsWithin_mono _ (show Ioi t ⊆ {t}ᶜ from fun _ hy => ne_of_gt hy))
    obtain ⟨y, hy, hyI⟩ := (hr.and (Ioo_mem_nhdsGT (show t < t + ε by linarith))).exists
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.2 hyI.1)] at hy
    linarith [(cdf P).mono hyI.2.le]

/-- Without an atom at `t`, `P(−∞, t) = F(t)`. -/
theorem measureReal_Iio_eq_cdf {P : Measure ℝ} [IsProbabilityMeasure P] {t : ℝ} (ht : P {t} = 0) :
    P.real (Iio t) = cdf P t := by
  rw [cdf_eq_real]
  exact measureReal_congr (Iio_ae_eq_Iic' ht)

/-- `P(a, b] = F(b) − F(a)` for `a ≤ b`. -/
theorem measureReal_Ioc_eq_cdf_sub {P : Measure ℝ} [IsProbabilityMeasure P] {a b : ℝ}
    (hab : a ≤ b) : P.real (Ioc a b) = cdf P b - cdf P a := by
  have h := (cdf P).measure_Ioc a b
  rw [measure_cdf] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal (sub_nonneg.2 ((cdf P).mono hab))]

/-- **Identifiability of the median** in Example 3.3.9: if the distribution function has a
nonzero derivative at `μ₀` and `Psign(· − μ₀) = 0`, then `P(−∞, μ₀ + ε] > 1/2` and
`P[μ₀ − ε, ∞) > 1/2` for every `ε > 0`. -/
theorem median_identifiable_of_hasDerivAt {P : Measure ℝ} [IsProbabilityMeasure P] {f0 m0 : ℝ}
    (hd : HasDerivAt (cdf P) f0 m0) (hf0 : f0 ≠ 0)
    (hmean : ∫ z, Real.sign (z - m0) ∂P = 0) :
    ∀ ε : ℝ, 0 < ε → 1 / 2 < P.real (Iic (m0 + ε)) ∧ 1 / 2 < P.real (Ici (m0 - ε)) := by
  intro ε hε
  have hF : cdf P m0 = 1 / 2 := by
    rw [integral_sign_sub_eq, measureReal_Iio_eq_cdf (measure_singleton_eq_zero_of_hasDerivAt hd)]
      at hmean
    linarith
  have hpos : 0 < f0 := lt_of_le_of_ne (nonneg_of_hasDerivAt_cdf hd) (Ne.symm hf0)
  obtain ⟨hl, hr⟩ := cdf_lt_of_hasDerivAt_pos hd hpos hε
  constructor
  · rw [← cdf_eq_real]
    linarith
  · rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
    have : P.real (Iio (m0 - ε)) ≤ cdf P (m0 - ε) := by
      rw [cdf_eq_real]
      exact measureReal_mono Iio_subset_Iic_self
    linarith

/-- **Identifiability of the median absolute deviation** in Example 3.3.9: with `r > 0`, if the
distribution function has derivatives `f_a`, `f_b` at `a = μ₀ − r`, `b = μ₀ + r` with
`f_a + f_b ≠ 0` and `Psign(· − b) − Psign(· − a) + 1 = 0`, then `P(|X − μ₀| ≤ r + ε) > 1/2` and
`P(|X − μ₀| ≥ r − ε) > 1/2` for every `ε > 0`. -/
theorem mad_identifiable_of_hasDerivAt {P : Measure ℝ} [IsProbabilityMeasure P]
    {fa fb m0 r : ℝ} (hr : 0 < r) (hda : HasDerivAt (cdf P) fa (m0 - r))
    (hdb : HasDerivAt (cdf P) fb (m0 + r)) (hfab : fa + fb ≠ 0)
    (hmean : ∫ z, Real.sign (z - (m0 + r)) ∂P - ∫ z, Real.sign (z - (m0 - r)) ∂P + 1 = 0) :
    ∀ ε : ℝ, 0 < ε → 1 / 2 < P.real {z | |z - m0| ≤ r + ε} ∧
      1 / 2 < P.real {z | r - ε ≤ |z - m0|} := by
  intro ε hε
  set a := m0 - r with ha
  set b := m0 + r with hb
  have hF : cdf P b - cdf P a = 1 / 2 := by
    rw [integral_sign_sub_eq, integral_sign_sub_eq,
      measureReal_Iio_eq_cdf (measure_singleton_eq_zero_of_hasDerivAt hda),
      measureReal_Iio_eq_cdf (measure_singleton_eq_zero_of_hasDerivAt hdb)] at hmean
    linarith
  have hfa := nonneg_of_hasDerivAt_cdf hda
  have hfb := nonneg_of_hasDerivAt_cdf hdb
  -- the two one-sided increments, at least one of them strict
  have hinc : ∀ δ : ℝ, 0 < δ →
      cdf P (b - δ) - cdf P (a + δ) < cdf P b - cdf P a ∧
        cdf P b - cdf P a < cdf P (b + δ) - cdf P (a - δ) := by
    intro δ hδ
    have m1 := (cdf P).mono (show a - δ ≤ a by linarith)
    have m2 := (cdf P).mono (show a ≤ a + δ by linarith)
    have m3 := (cdf P).mono (show b - δ ≤ b by linarith)
    have m4 := (cdf P).mono (show b ≤ b + δ by linarith)
    rcases lt_or_eq_of_le hfa with hpa | hpa
    · obtain ⟨l, r'⟩ := cdf_lt_of_hasDerivAt_pos hda hpa hδ
      constructor <;> linarith
    · have hpb : 0 < fb := lt_of_le_of_ne hfb (by intro h; apply hfab; rw [← hpa, ← h]; ring)
      obtain ⟨l, r'⟩ := cdf_lt_of_hasDerivAt_pos hdb hpb hδ
      constructor <;> linarith
  constructor
  · have hsub : Ioc (a - ε) (b + ε) ⊆ {z | |z - m0| ≤ r + ε} := fun z hz => by
      rw [mem_Ioc] at hz
      show |z - m0| ≤ r + ε
      rw [abs_le]
      constructor <;> linarith
    have := measureReal_mono (μ := P) hsub
    rw [measureReal_Ioc_eq_cdf_sub (by linarith)] at this
    linarith [(hinc ε hε).2]
  · have hcompl : {z | r - ε ≤ |z - m0|} = {z | |z - m0| < r - ε}ᶜ := by
      ext z
      simp [not_lt]
    have habs : Measurable fun z : ℝ => |z - m0| :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_lt habs measurable_const)]
    by_cases hεr : ε < r
    · have hsub : {z | |z - m0| < r - ε} ⊆ Ioc (a + ε) (b - ε) := fun z hz => by
        have hz' : |z - m0| < r - ε := hz
        rw [abs_lt] at hz'
        rw [mem_Ioc]
        constructor <;> linarith
      have := measureReal_mono (μ := P) hsub
      rw [measureReal_Ioc_eq_cdf_sub (by linarith)] at this
      linarith [(hinc ε hε).1]
    · have hempty : {z | |z - m0| < r - ε} = ∅ := by
        ext z
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact le_trans (by linarith) (abs_nonneg _)
      rw [hempty, measureReal_empty]
      norm_num

end Identifiability

/-! ### The near-zero property -/

section NearZero

/-- For `σ > 0`, `sign(|(z − μ)/σ| − β) = sign(|z − μ| − βσ)`. -/
theorem medianScore₂_eq_sign_abs_sub (β μ z : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    medianScore₂ β μ σ z = Real.sign (|z - μ| - β * σ) := by
  have : |(z - μ) / σ| - β = (|z - μ| - β * σ) / σ := by
    rw [abs_div, abs_of_pos hσ]
    field_simp
  simp only [medianScore₂]
  rw [this, real_sign_div_of_pos _ hσ]

/-- **The near-zero property, deterministic form**: if `x₀, …, x_{n−1}` are pairwise distinct,
`m` is a sample median and `d > 0` a sample median of `|x₀ − m|, …, |x_{n−1} − m|`, then
`θ = (m, d/β)` satisfies `‖√n ℙₙψ_θ‖ ≤ 2/√n`, where `ℙₙψ_θ = n⁻¹∑_{i<n} ψ_θ(xᵢ)`. -/
theorem norm_sqrt_smul_medianPsi_le {β : ℝ} (hβ : 0 < β) {n : ℕ} {x : ℕ → ℝ}
    (hx : Function.Injective x) {m d : ℝ} (hdpos : 0 < d) (hm : IsSampleMedian n x m)
    (hd : IsSampleMedian n (fun j => |x j - m|) d) {v : LInf (Fin 2)}
    (hv : ∀ h, v h = (n : ℝ)⁻¹ * ∑ i : Fin n, medianPsi β (m, d / β) h (x i)) :
    ‖Real.sqrt n • v‖ ≤ 2 / Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hσ : 0 < d / β := div_pos hdpos hβ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcoord : ∀ h, |∑ i : Fin n, medianPsi β (m, d / β) h (x i)| ≤ 2 := by
    intro h
    rw [Fin.sum_univ_eq_sum_range (fun i => medianPsi β (m, d / β) h (x i))]
    fin_cases h
    · have hfun : ∀ i, medianPsi β (m, d / β) 0 (x i) = Real.sign (x i - m) := fun i => by
        simp only [medianPsi, Matrix.cons_val_zero, medianScore₁_eq_of_pos _ hσ]
      show |∑ i ∈ Finset.range n, medianPsi β (m, d / β) 0 (x i)| ≤ 2
      simp only [hfun]
      have h1 : (((Finset.range n).filter fun j => x j = m).card : ℝ) ≤ 1 := by
        exact_mod_cast card_filter_eq_le_one (n := n) hx m
      linarith [abs_sum_sign_sub_le hm]
    · have hfun : ∀ i, medianPsi β (m, d / β) 1 (x i) = Real.sign (|x i - m| - d) := fun i => by
        simp only [medianPsi, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [medianScore₂_eq_sign_abs_sub _ _ _ hσ, mul_div_cancel₀ _ hβ.ne']
      show |∑ i ∈ Finset.range n, medianPsi β (m, d / β) 1 (x i)| ≤ 2
      simp only [hfun]
      have h2 : (((Finset.range n).filter fun j => |x j - m| = d).card : ℝ) ≤ 2 := by
        exact_mod_cast card_filter_abs_sub_eq_le_two (n := n) hx m d
      linarith [abs_sum_sign_sub_le hd]
  have hv' : ‖v‖ ≤ 2 / n := by
    refine lp.norm_le_of_forall_le (by positivity) fun h => ?_
    rw [hv, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hcoord h) hnpos.le
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
  calc Real.sqrt n * ‖v‖ ≤ Real.sqrt n * (2 / n) := mul_le_mul_of_nonneg_left hv' hs.le
    _ = 2 / Real.sqrt n := by
      rw [eq_div_iff hs.ne', mul_right_comm, hss]
      field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **The near-zero property of the sample median and MAD** (the condition
`Ψₙ(θ̂ₙ) = o_{P*}(n^{-1/2})` of Theorem 3.3.1, p. 418): for i.i.d. observations whose law has no
atoms, every sample median `m̂ₙ` and every sample median `d̂ₙ` of the `|Xⱼ − m̂ₙ|` give
`√nℙₙψ_{(m̂ₙ, d̂ₙ/β)} → 0` in outer probability; indeed the norm is at most `2/√n` almost surely
for `n ≥ 3`. -/
theorem tendsto_measure_sqrt_smul_medianPsi_sampleMedianMAD [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hatom : ∀ x, μ.map (X 0) {x} = 0)
    {β : ℝ} (hβ : 0 < β) {Ψn : ℕ → Ω → ℝ × ℝ → LInf (Fin 2)}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, medianPsi β θ h (X i ω))
    {m d : ℕ → Ω → ℝ} (hm : ∀ n ω, IsSampleMedian n (fun j => X j ω) (m n ω))
    (hd : ∀ n ω, IsSampleMedian n (fun j => |X j ω - m n ω|) (d n ω)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      μ {ω | ε < ‖Real.sqrt n • Ψn n ω (m n ω, d n ω / β)‖}) atTop (𝓝 0) := by
  intro ε hε
  have hnull : μ {ω | ¬Function.Injective fun j => X j ω} = 0 :=
    ae_iff.1 (ae_injective_of_noAtoms hX hind hid hatom)
  have hsqrt : Tendsto (fun n : ℕ => 2 / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 3, hsqrt.eventually (gt_mem_nhds hε)] with n hn3 hnε
  refine (measure_mono_null (fun ω hω => ?_) hnull).symm
  change ¬Function.Injective fun j => X j ω
  intro hinj
  have hω' : ε < ‖Real.sqrt n • Ψn n ω (m n ω, d n ω / β)‖ := hω
  have := norm_sqrt_smul_medianPsi_le hβ hinj (pos_of_isSampleMedian_abs_sub hn3 hinj (hd n ω))
    (hm n ω) (hd n ω) (hΨn n ω _)
  exact absurd (lt_of_lt_of_le hω' (this.trans hnε.le)) (lt_irrefl _)

end NearZero

/-! ### Consistency of `θ̂ₙ` and asymptotic normality -/

section Normality

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **Consistency of the sample median and MAD in Example 3.3.9**: under the differentiability
hypotheses of the example (`f(μ₀) ≠ 0`, `f(a₀) + f(b₀) ≠ 0`, `a₀, b₀ = μ₀ ∓ βσ₀`) and
`Pψ_{θ₀} = 0`, every sample median `m̂ₙ` and every sample median `d̂ₙ` of the `|Xⱼ − m̂ₙ|` give
`θ̂ₙ = (m̂ₙ, d̂ₙ/β) → θ₀` in outer probability. -/
theorem tendsto_measure_sampleMedianMAD_sub [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {β : ℝ} (hβ : 0 < β) {θ0 : ℝ × ℝ}
    (hσ0 : 0 < θ0.2) {f0 fa fb : ℝ} (hd0 : HasDerivAt (cdf (μ.map (X 0))) f0 θ0.1)
    (hda : HasDerivAt (cdf (μ.map (X 0))) fa (θ0.1 - β * θ0.2))
    (hdb : HasDerivAt (cdf (μ.map (X 0))) fb (θ0.1 + β * θ0.2)) (hf0 : f0 ≠ 0)
    (hfab : fa + fb ≠ 0) (hmean : ∀ h, ∫ x, medianPsi β θ0 h x ∂(μ.map (X 0)) = 0)
    {m d : ℕ → Ω → ℝ} (hm : ∀ n ω, IsSampleMedian n (fun j => X j ω) (m n ω))
    (hd : ∀ n ω, IsSampleMedian n (fun j => |X j ω - m n ω|) (d n ω)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖(m n ω, d n ω / β) - θ0‖}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have hmed := median_identifiable_of_hasDerivAt hd0 hf0
    (by rw [← integral_medianPsi_zero _ β hσ0]; exact hmean 0)
  have hmad := mad_identifiable_of_hasDerivAt (mul_pos hβ hσ0) hda hdb hfab
    (by rw [← integral_medianPsi_one _ hβ hσ0]; exact hmean 1)
  have hmc := tendsto_measure_sampleMedian_sub hX hind hid (fun ε hε => (hmed ε hε).1)
    (fun ε hε => (hmed ε hε).2) hm
  have hdc := tendsto_measure_sampleMAD_sub hX hind hid (fun ε hε => (hmad ε hε).1)
    (fun ε hε => (hmad ε hε).2) hmc hd
  intro ε hε
  refine tendsto_measure_of_subset_union_two (fun n => ?_) (hmc ε hε)
    (hdc (β * ε) (mul_pos hβ hε))
  intro ω hω
  have hω' : ε < ‖(m n ω, d n ω / β) - θ0‖ := hω
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs,
    lt_max_iff] at hω'
  rcases hω' with h | h
  · exact Or.inl h
  · right
    show β * ε < |d n ω - β * θ0.2|
    rw [show d n ω - β * θ0.2 = β * (d n ω / β - θ0.2) by field_simp, abs_mul, abs_of_pos hβ]
    exact mul_lt_mul_of_pos_left h hβ

/-- **Example 3.3.9: asymptotic normality of the sample median and MAD** (p. 421 with
Theorem 3.3.1, p. 418), with no estimator hypothesis. Let `X₀, X₁, …` be i.i.d. real with law
`P` without atoms, `β > 0`, `θ₀ = (μ₀, σ₀)` with `σ₀ > 0` and `Pψ_{θ₀} = 0`, and suppose the
distribution function of `P` has derivatives `f(μ₀) ≠ 0`, `f(a₀)`, `f(b₀)` at `μ₀`,
`a₀ = μ₀ − βσ₀`, `b₀ = μ₀ + βσ₀`, with `f(a₀) + f(b₀) ≠ 0`. Let `G` be a continuous left inverse
of `Ψ̇ = medianDeriv β f(μ₀) f(a₀) f(b₀)` (one exists: `medianDeriv_injective`,
`exists_continuousLinearMap_leftInverse`). If `m̂ₙ` is any sample median of `X₀, …, X_{n−1}`
and `d̂ₙ` any sample median of `|X₀ − m̂ₙ|, …, |X_{n−1} − m̂ₙ|`, then `√n((m̂ₙ, d̂ₙ/β) − θ₀)`
converges weakly to the image of `N(0, S)`, `S = Cov(ψ_{θ₀}(X₀))`, under `v ↦ G(−v)`. -/
theorem weakConv_sampleMedianMAD [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hatom : ∀ x, μ.map (X 0) {x} = 0)
    {β : ℝ} (hβ : 0 < β) {θ0 : ℝ × ℝ} (hσ0 : 0 < θ0.2) {f0 fa fb : ℝ}
    (hd0 : HasDerivAt (cdf (μ.map (X 0))) f0 θ0.1)
    (hda : HasDerivAt (cdf (μ.map (X 0))) fa (θ0.1 - β * θ0.2))
    (hdb : HasDerivAt (cdf (μ.map (X 0))) fb (θ0.1 + β * θ0.2)) (hf0 : f0 ≠ 0)
    (hfab : fa + fb ≠ 0) {Ψn : ℕ → Ω → ℝ × ℝ → LInf (Fin 2)} {Ψ : ℝ × ℝ → LInf (Fin 2)}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, medianPsi β θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, medianPsi β θ h x ∂(μ.map (X 0))) (hzero : Ψ θ0 = 0)
    {G : LInf (Fin 2) → ℝ × ℝ} (hG : Continuous G)
    (hGinv : ∀ v, G (medianDeriv β f0 fa fb v) = v)
    {m d : ℕ → Ω → ℝ} (hm : ∀ n ω, IsSampleMedian n (fun j => X j ω) (m n ω))
    (hd : ∀ n ω, IsSampleMedian n (fun j => |X j ω - m n ω|) (d n ω)) :
    WeakConv (fun _ : ℕ => μ) (fun (n : ℕ) ω => Real.sqrt n • ((m n ω, d n ω / β) - θ0)) atTop
      ((multivariateGaussian 0 (empiricalCovMatrix μ X (medianPsi β θ0))).map
        fun v => G (-euclideanLInfCLM 2 v)) := by
  have hpair : Pairwise fun i j => IndepFun (X i) (X j) μ := fun i j hij => hind.indepFun hij
  have hmean : ∀ h, ∫ x, medianPsi β θ0 h x ∂(μ.map (X 0)) = 0 := fun h => by
    rw [← hΨ, hzero]
    rfl
  have hcons := tendsto_measure_sampleMedianMAD_sub hX hpair hid hβ hσ0 hd0 hda hdb hf0 hfab
    hmean hm hd
  have hnear := tendsto_measure_sqrt_smul_medianPsi_sampleMedianMAD hX hpair hid hatom hβ hΨn
    hm hd
  have hinj := ae_injective_of_noAtoms hX hpair hid hatom
  -- the estimator with `σ` replaced by `1` when the sample MAD is not positive
  set θt : ℕ → Ω → ℝ × ℝ := fun n ω => (m n ω, if 0 < d n ω then d n ω / β else 1) with hθt
  have hmem : ∀ n ω, θt n ω ∈ {θ : ℝ × ℝ | 0 < θ.2} := fun n ω => by
    show 0 < (if 0 < d n ω then d n ω / β else 1)
    split_ifs with h
    · exact div_pos h hβ
    · exact one_pos
  have heq : ∀ n, 3 ≤ n → ∀ ω, (Function.Injective fun j => X j ω) →
      θt n ω = (m n ω, d n ω / β) := fun n hn ω hω => by
    simp only [hθt, pos_of_isSampleMedian_abs_sub hn hω (hd n ω), ite_true]
  have hcons' : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θt n ω - θ0‖}) atTop (𝓝 0) := fun ε hε => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hcons ε hε)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    refine measure_mono_ae ?_
    filter_upwards [hinj] with ω hω hmemω
    have hmemω' : ε < ‖θt n ω - θ0‖ := hmemω
    rw [heq n hn ω hω] at hmemω'
    exact hmemω'
  have hnear' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      μ {ω | ε < ‖Real.sqrt n • Ψn n ω (θt n ω)‖}) atTop (𝓝 0) := fun ε hε => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hnear ε hε)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    refine measure_mono_ae ?_
    filter_upwards [hinj] with ω hω hmemω
    have hmemω' : ε < ‖Real.sqrt n • Ψn n ω (θt n ω)‖ := hmemω
    rw [heq n hn ω hω] at hmemω'
    exact hmemω'
  have key := weakConv_median_gaussian hX hind hid hβ (Θ := {θ : ℝ × ℝ | 0 < θ.2})
    (fun θ hθ => hθ) (show θ0 ∈ {θ : ℝ × ℝ | 0 < θ.2} from hσ0) hd0 hda hdb hΨn hΨ hzero hG
    hGinv hmem hcons' hnear'
  have : IsProbabilityMeasure ((multivariateGaussian 0
      (empiricalCovMatrix μ X (medianPsi β θ0))).map fun v => G (-euclideanLInfCLM 2 v)) :=
    (Measure.isProbabilityMeasure_map_iff
      (hG.comp (continuous_neg.comp (euclideanLInfCLM 2).continuous)).measurable.aemeasurable).2
      inferInstance
  refine key.of_distTendstoOuterProb fun ε hε => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  refine (measure_mono_null (fun ω hω => ?_) (ae_iff.1 hinj)).symm
  change ¬Function.Injective fun j => X j ω
  intro hω'
  have hω'' : ε < dist (Real.sqrt n • (θt n ω - θ0))
      (Real.sqrt n • ((m n ω, d n ω / β) - θ0)) := hω
  rw [heq n hn ω hω', dist_self] at hω''
  exact absurd hε (not_lt.2 hω''.le)

end Normality

/-! ### Non-vacuity -/

section Examples

attribute [local instance] isProbabilityMeasure_restrict_unitIcc

/-- The uniform law on `[0, 1]` has no atoms. -/
theorem uniform_unitIcc_measure_singleton_eq_zero (x : ℝ) :
    volume.restrict (Icc (0 : ℝ) 1) {x} = 0 := by
  rw [Measure.restrict_apply (measurableSet_singleton _)]
  exact measure_mono_null inter_subset_left Real.volume_singleton

/-- **Non-vacuity of `weakConv_sampleMedianMAD`**: for i.i.d. uniform observations on `[0, 1]`
(the coordinates of the product law on `ℝ^ℕ`), `β = 1` and `θ₀ = (1/2, 1/4)`, every hypothesis
is discharged: no atoms, the differentiability of the distribution function at `1/2, 1/4, 3/4`
(derivative `1`), `Pψ_{θ₀} = 0`, a continuous linear left inverse of `Ψ̇`, and sample medians
`m̂ₙ`, `d̂ₙ` (chosen by `exists_isSampleMedian`). The limit is not degenerate: `S₁₁ = 1`. -/
example : ∃ (m d : ℕ → (ℕ → ℝ) → ℝ) (G : LInf (Fin 2) →L[ℝ] ℝ × ℝ),
    WeakConv (fun _ : ℕ => canonLaw (volume.restrict (Icc (0 : ℝ) 1)))
      (fun (n : ℕ) ω => Real.sqrt n • ((m n ω, d n ω / 1) - ((1 / 2, 1 / 4) : ℝ × ℝ))) atTop
      ((multivariateGaussian 0 (empiricalCovMatrix (canonLaw (volume.restrict (Icc (0 : ℝ) 1)))
        canonSample (medianPsi 1 (1 / 2, 1 / 4)))).map fun v => G (-euclideanLInfCLM 2 v)) ∧
    empiricalCovMatrix (canonLaw (volume.restrict (Icc (0 : ℝ) 1))) canonSample
      (medianPsi 1 (1 / 2, 1 / 4)) 0 0 = 1 := by
  set U := volume.restrict (Icc (0 : ℝ) 1) with hU
  have hX : ∀ i, Measurable (canonSample (𝒳 := ℝ) i) := measurable_canonSample
  have hmap : (canonLaw U).map (canonSample 0) = U := map_canonSample U 0
  choose m hm using fun (n : ℕ) (ω : ℕ → ℝ) => exists_isSampleMedian n fun j => canonSample j ω
  choose d hd using fun (n : ℕ) (ω : ℕ → ℝ) =>
    exists_isSampleMedian n fun j => |canonSample j ω - m n ω|
  obtain ⟨G, hG⟩ := exists_continuousLinearMap_leftInverse
    (medianDeriv_injective (β := 1) (f0 := 1) (fa := 1) (fb := 1) one_ne_zero one_ne_zero
      (by norm_num))
  have hzeroint : ∀ h, ∫ x, medianPsi 1 (1 / 2, 1 / 4) h x ∂U = 0 := fun h => by
    fin_cases h
    · show ∫ x, medianPsi 1 (1 / 2, 1 / 4) 0 x ∂U = 0
      rw [integral_medianPsi_zero _ _ (by norm_num), integral_sign_sub_uniform
        ⟨by norm_num, by norm_num⟩]
      norm_num
    · show ∫ x, medianPsi 1 (1 / 2, 1 / 4) 1 x ∂U = 0
      rw [integral_medianPsi_one _ one_pos (by norm_num), integral_sign_sub_uniform
        ⟨by norm_num, by norm_num⟩, integral_sign_sub_uniform ⟨by norm_num, by norm_num⟩]
      norm_num
  refine ⟨m, d, G, ?_, ?_⟩
  · refine weakConv_sampleMedianMAD hX (iIndepFun_canonSample U) (identDistrib_canonSample U)
      (fun x => by rw [hmap]; exact uniform_unitIcc_measure_singleton_eq_zero x) one_pos
      (θ0 := (1 / 2, 1 / 4))
      (by norm_num) (f0 := 1) (fa := 1) (fb := 1) ?_ ?_ ?_ one_ne_zero (by norm_num)
      (Ψn := fun n ω θ => euclideanLInfCLM 2 (WithLp.toLp 2 fun h =>
        (n : ℝ)⁻¹ * ∑ i : Fin n, medianPsi 1 θ h (canonSample i ω)))
      (Ψ := fun θ => euclideanLInfCLM 2 (WithLp.toLp 2 fun h =>
        ∫ x, medianPsi 1 θ h x ∂((canonLaw U).map (canonSample 0))))
      (fun n ω θ h => by simp) (fun θ h => by simp) ?_ G.continuous hG hm hd
    · rw [hmap]; exact hasDerivAt_cdf_uniform ⟨by norm_num, by norm_num⟩
    · rw [hmap]; exact hasDerivAt_cdf_uniform ⟨by norm_num, by norm_num⟩
    · rw [hmap]; exact hasDerivAt_cdf_uniform ⟨by norm_num, by norm_num⟩
    · ext h
      simp only [euclideanLInfCLM_apply, hmap]
      rw [hzeroint h]
      rfl
  · refine empiricalCovMatrix_medianPsi_zero_zero (hX 0) 1 (by norm_num) ?_ ?_
    · rw [hmap]; exact uniform_unitIcc_measure_singleton_eq_zero _
    · rw [hmap]; exact hzeroint 0

end Examples

end ZEstimator

end EmpiricalProcess
