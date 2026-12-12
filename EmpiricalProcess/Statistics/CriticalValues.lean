/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.BL
import EmpiricalProcess.Weak.ConditionalWeakConvergence
import EmpiricalProcess.Weak.Portmanteau
import EmpiricalProcess.Weak.AlmostSureRepresentation

/-!
# Data-dependent critical values: convergence, asymptotic level, consistency

van der Vaart and Wellner (2023), §3.8 (pp. 506–507, 509, 511) and §3.9 (pp. 514, 516).

The book sets critical values for the two-sample Kolmogorov–Smirnov test and for the test of
independence as upper `α`-quantiles `ĉ = inf {t : P(T̂ > t) ≤ α}` of the conditional law of a
permutation or bootstrap statistic `T̂`, and then argues: (i) if the conditional laws converge
weakly to a limit `L` whose distribution function is continuous and strictly increasing at its
upper `α`-quantile `c`, then `ĉ → c` (in probability or almost surely); (ii) if the test
statistic `T` converges weakly to `L` and `ĉ → c` in probability, the test `T > ĉ` has
asymptotic level `α`; (iii) if `T → ∞` in probability and `ĉ` is bounded in probability, the
test is consistent. This file proves these three steps in general form.

## Main results

* `upperQuantile`: `inf {t : ν(t, ∞) ≤ α}` for a measure `ν` on `ℝ`; `IsStrictUpperQuantile`:
  `L(c + ε, ∞) < α < L(c − ε, ∞)` for every `ε > 0`.
* `exists_pos_forall_dBL_lt_abs_upperQuantile_sub_le` (the step "`c̃_{m,n} → c_H`", p. 509,
  and "`ĉ_n → …`", p. 516, quantitative form): the upper quantile is continuous at `L` for the
  bounded Lipschitz distance. `tendsto_upperQuantile_of_tendsto_dBL`,
  `CondWeakConvOuterProb.tendstoOuterProb_upperQuantile`, `ae_tendsto_upperQuantile`: the
  deterministic, in-outer-probability and almost sure forms. `CondWeakConvOuterProb.map`:
  conditional weak convergence is preserved by Lipschitz maps (e.g. the norm), so the results
  apply to conditional laws of processes in `ℓ^∞(𝓕)`.
* `limsup_measure_lt_le_of_weakConv`, `le_liminf_measure_lt_of_weakConv`,
  `tendsto_measure_lt_of_weakConv` (asymptotic level, pp. 506–507 and 516): if `T ⇝ L` and
  `ĉ → c` in outer probability, then `limsup P*(T > ĉ) ≤ L[c, ∞)`,
  `liminf P*(T > ĉ) ≥ L(c, ∞)`, and `P*(T > ĉ) → L(c, ∞)` when `L{c} = 0`.
* `tendsto_measure_le_of_tendsto_atTop` (consistency, pp. 506–507, 514, 516): if
  `P*(T ≤ M) → 0` for every `M` and `ĉ` is bounded in outer probability, then
  `P*(T ≤ ĉ) → 0`. `TendstoOuterProb.boundedInOuterProb`: convergent critical values are
  bounded in outer probability.
* `tendsto_measure_norm_add_smul_le` (the divergence `D_{m,n} → ∞`, p. 507, and `Kₙ → ∞`,
  p. 514): if `Xα` is asymptotically tight in a normed space, `aα → ∞` and `v ≠ 0`, then
  `P*(‖Xα + aα v‖ ≤ M) → 0` for every `M`.
* Non-vacuity: `isStrictUpperQuantile_uniform` (the uniform law on `[0, 1]` crosses `α` strictly
  at `1 − α`), `upperQuantile_uniform`, `tendsto_upperQuantile_uniform`,
  `tendsto_measure_lt_const_dirac`, `tendsto_measure_norm_smul_le`, and the degenerate
  `isStrictUpperQuantile_dirac_zero` (`δ₀` crosses `α ∈ (0, 1)` strictly at `0`).

## Deviations from the book

* The book asserts `ĉ → c` using that `‖𝔾_H‖_𝓕` has a positive density (p. 509, citing Beran
  and Millar (1986)). Here the only condition on the limit is `IsStrictUpperQuantile L α c`
  (the tail function crosses `α` strictly at `c`), which that property implies; no density is
  assumed. The positivity of the density of the norm of a tight Gaussian process is not
  formalized; in applications `IsStrictUpperQuantile` is a hypothesis.
* All probabilities of events in the data are outer probabilities (`μ` of arbitrary sets), the
  library's convention; no measurability of the statistics or the critical values is assumed.
* The book's asymptotic level is `limsup P(T > ĉ) ≤ α`; the library proves the two-sided bounds,
  and the limit `L(c, ∞)` when `L` has no atom at `c`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise

/-! ### The upper quantile and its continuity in the bounded Lipschitz distance -/

section Quantile

/-- **The upper `α`-quantile** `inf {t : ν(t, ∞) ≤ α}` of a measure `ν` on `ℝ` (the book's
`c_P` on p. 507, `c̃_{m,n}` in (3.8.3), `ĉ_{m,n}` on p. 511; on p. 516 the book restricts to
`t > 0`, which changes nothing for nonnegative statistics and `α < 1`). Junk value `0` when the
set is empty or unbounded below. -/
noncomputable def upperQuantile (ν : Measure ℝ) (α : ℝ) : ℝ :=
  sInf {t : ℝ | ν (Ioi t) ≤ ENNReal.ofReal α}

/-- **Strict crossing at the upper `α`-quantile**: `L(c + ε, ∞) < α < L(c − ε, ∞)` for every
`ε > 0`. Then `c = upperQuantile L α`; it holds when the distribution function of `L` is
continuous at `c` with `L(c, ∞) = α` and strictly increasing at `c`, e.g. when `L` has a
positive density near `c` (the book's condition, p. 509). It suffices for the convergence of
critical values; an exact asymptotic level `α` needs in addition that `L` has no atom at `c`
(`tendsto_measure_lt_of_weakConv`, `IsStrictUpperQuantile.measure_Ioi_eq`). -/
def IsStrictUpperQuantile (L : Measure ℝ) (α c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → L (Ioi (c + ε)) < ENNReal.ofReal α ∧ ENNReal.ofReal α < L (Ioi (c - ε))

/-- The upper quantile lies in `[a, b]` when `ν(b, ∞) ≤ α < ν(a, ∞)`. -/
theorem upperQuantile_mem_Icc {ν : Measure ℝ} {α a b : ℝ} (hb : ν (Ioi b) ≤ ENNReal.ofReal α)
    (ha : ENNReal.ofReal α < ν (Ioi a)) : upperQuantile ν α ∈ Icc a b := by
  have hlow : ∀ t ∈ {t : ℝ | ν (Ioi t) ≤ ENNReal.ofReal α}, a ≤ t := by
    intro t ht
    by_contra h
    push Not at h
    exact absurd ((measure_mono (Ioi_subset_Ioi h.le)).trans ht) (not_le.2 ha)
  exact ⟨le_csInf ⟨b, hb⟩ hlow, csInf_le ⟨a, hlow⟩ hb⟩

/-- The upper quantile of a strict crossing point is that point. -/
theorem IsStrictUpperQuantile.upperQuantile_eq {L : Measure ℝ} {α c : ℝ}
    (h : IsStrictUpperQuantile L α c) : upperQuantile L α = c := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_pos_le_add fun ε hε => ?_)
  · exact (upperQuantile_mem_Icc (h ε hε).1.le (h ε hε).2).2
  · have := (upperQuantile_mem_Icc (h ε hε).1.le (h ε hε).2).1
    linarith

/-- **Scaling the statistic scales the upper quantile**: for `s > 0`,
`upperQuantile (ν ∘ (s ·)⁻¹) α = s · upperQuantile ν α` (the critical value of `s T` is `s`
times that of `T`; used for `D̃_{m,n} = (1 − λ_N)^{-1/2} ‖√m(ℙ̃_{m,N} − ℍ_N)‖_𝓕`, p. 509). -/
theorem upperQuantile_map_const_mul (ν : Measure ℝ) (α : ℝ) {s : ℝ} (hs : 0 < s) :
    upperQuantile (ν.map fun x => s * x) α = s * upperQuantile ν α := by
  have hm : Measurable fun x : ℝ => s * x := measurable_const_mul s
  have hset : {t : ℝ | ν.map (fun x => s * x) (Ioi t) ≤ ENNReal.ofReal α} =
      s • {t : ℝ | ν (Ioi t) ≤ ENNReal.ofReal α} := by
    ext t
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne', mem_ofPred_eq, mem_ofPred_eq,
      Measure.map_apply hm measurableSet_Ioi]
    have : (fun x : ℝ => s * x) ⁻¹' Ioi t = Ioi (s⁻¹ • t) := by
      ext x
      simp only [mem_preimage, mem_Ioi, smul_eq_mul]
      rw [inv_mul_lt_iff₀ hs]
    rw [this]
  rw [upperQuantile, hset, Real.sInf_smul_of_nonneg hs.le, smul_eq_mul, upperQuantile]

variable {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- **Comparison of tails through the bounded Lipschitz distance.** For `a < b`,
`μ₁[b, ∞) ≤ μ₂(a, ∞) + max(1, 1/(b − a)) d_BL(μ₁, μ₂)` (a ramp from `a` to `b` scaled into
`BL₁`). -/
theorem measureReal_Ici_le_add_dBL {a b : ℝ} (hab : a < b) :
    μ₁.real (Ici b) ≤ μ₂.real (Ioi a) + max 1 (1 / (b - a)) * dBL μ₁ μ₂ := by
  set s : ℝ := max 1 (1 / (b - a)) with hs
  have hba : 0 < b - a := sub_pos.2 hab
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hsb : 1 / (b - a) ≤ s := le_max_right _ _
  set h : ℝ → ℝ := fun x => max (min ((x - a) / (b - a)) 1) 0 with hh
  have h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1 := fun x =>
    ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  have hlip : ∀ x y, |h x - h y| ≤ |x - y| / (b - a) := by
    intro x y
    calc |h x - h y| ≤ |min ((x - a) / (b - a)) 1 - min ((y - a) / (b - a)) 1| :=
          abs_max_sub_max_le_abs _ _ _
      _ ≤ |(x - a) / (b - a) - (y - a) / (b - a)| := abs_min_sub_min_le_max _ _ _ _ |>.trans
          (by simp)
      _ = |x - y| / (b - a) := by
          rw [← sub_div, abs_div, abs_of_pos hba]; ring_nf
  have hcont : Continuous h := by
    simp only [hh]; fun_prop
  have hBL : (fun x => h x / s) ∈ BL1 ℝ := by
    refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [abs_div, abs_of_pos hs0, div_le_one hs0, abs_of_nonneg (h01 x).1]
      exact (h01 x).2.trans hs1
    · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hs0, NNReal.coe_one, one_mul,
        Real.dist_eq, div_le_iff₀ hs0]
      calc |h x - h y| ≤ |x - y| / (b - a) := hlip x y
        _ = |x - y| * (1 / (b - a)) := by ring
        _ ≤ |x - y| * s := mul_le_mul_of_nonneg_left hsb (abs_nonneg _)
  have hd := abs_integral_sub_le_dBL (μ := μ₁) (ν := μ₂) hBL
  rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hs0, div_le_iff₀ hs0] at hd
  have hint : ∀ ν : Measure ℝ, [IsProbabilityMeasure ν] → Integrable h ν := fun ν _ =>
    Integrable.of_bound (C := 1) hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]; exact (h01 x).2)
  have h1 : μ₁.real (Ici b) ≤ ∫ x, h x ∂μ₁ := by
    rw [← integral_indicator_one measurableSet_Ici]
    refine integral_mono ((integrable_const 1).indicator measurableSet_Ici) (hint μ₁) fun x => ?_
    by_cases hx : x ∈ Ici b
    · rw [indicator_of_mem hx]
      have : 1 ≤ (x - a) / (b - a) := by
        rw [le_div_iff₀ hba]; simp only [mem_Ici] at hx; linarith
      simp [hh, min_eq_right this]
    · rw [indicator_of_notMem hx]; exact (h01 x).1
  have h2 : ∫ x, h x ∂μ₂ ≤ μ₂.real (Ioi a) := by
    rw [← integral_indicator_one measurableSet_Ioi]
    refine integral_mono (hint μ₂) ((integrable_const 1).indicator measurableSet_Ioi) fun x => ?_
    by_cases hx : x ∈ Ioi a
    · rw [indicator_of_mem hx]; exact (h01 x).2
    · rw [indicator_of_notMem hx]
      have : (x - a) / (b - a) ≤ 0 := by
        simp only [mem_Ioi, not_lt] at hx
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
      simp [hh, min_eq_left (this.trans zero_le_one), max_eq_right this]
  have := le_abs_self (∫ x, h x ∂μ₁ - ∫ x, h x ∂μ₂)
  nlinarith

end Quantile

section QuantileContinuity

variable {L : Measure ℝ} [IsProbabilityMeasure L] {α c : ℝ}

/-- **Continuity of the upper quantile in the bounded Lipschitz distance** (the step
"`c̃_{m,n} → c_H`" on p. 509, "`ĉ_{m,n} → c_H`" on p. 511 and "`ĉ_n → …`" on p. 516, in
quantitative form). If `c` is a strict crossing point of the tail of `L` at level `α`, then
for every `ε > 0` there is `δ > 0` such that every probability measure `ν` on `ℝ` with
`d_BL(ν, L) < δ` has `|upperQuantile ν α − c| ≤ ε`. -/
theorem exists_pos_forall_dBL_lt_abs_upperQuantile_sub_le (hc : IsStrictUpperQuantile L α c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν : Measure ℝ, IsProbabilityMeasure ν → dBL ν L < δ →
      |upperQuantile ν α - c| ≤ ε := by
  have hη : 0 < ε / 2 := half_pos hε
  obtain ⟨hup, hlo⟩ := hc (ε / 2) hη
  set s : ℝ := max 1 (1 / (ε / 2)) with hs
  have hs0 : 0 < s := one_pos.trans_le (le_max_left _ _)
  -- real forms of the two strict inequalities
  have hα : 0 < α := by
    by_contra h; push Not at h
    rw [ENNReal.ofReal_of_nonpos h] at hup; exact absurd hup (not_lt_zero)
  have hup' : L.real (Ioi (c + ε / 2)) < α := by
    rw [measureReal_def]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hup |>.trans_eq
      (ENNReal.toReal_ofReal hα.le)
  have hlo' : α < L.real (Ioi (c - ε / 2)) := by
    rcases le_or_gt α 0 with h | h
    · have := (ENNReal.ofReal_of_nonpos h ▸ hlo : (0 : ℝ≥0∞) < L (Ioi (c - ε / 2)))
      rw [measureReal_def]
      exact h.trans_lt (ENNReal.toReal_pos this.ne' (measure_ne_top _ _))
    · rw [measureReal_def]
      exact (ENNReal.ofReal_lt_iff_lt_toReal h.le (measure_ne_top _ _)).1 hlo
  refine ⟨min (α - L.real (Ioi (c + ε / 2))) (L.real (Ioi (c - ε / 2)) - α) / s,
    div_pos (lt_min (sub_pos.2 hup') (sub_pos.2 hlo')) hs0, fun ν hν hd => ?_⟩
  have hd1 : s * dBL ν L < α - L.real (Ioi (c + ε / 2)) := by
    rw [lt_div_iff₀ hs0] at hd; linarith [min_le_left (α - L.real (Ioi (c + ε / 2)))
      (L.real (Ioi (c - ε / 2)) - α)]
  have hd2 : s * dBL ν L < L.real (Ioi (c - ε / 2)) - α := by
    rw [lt_div_iff₀ hs0] at hd; linarith [min_le_right (α - L.real (Ioi (c + ε / 2)))
      (L.real (Ioi (c - ε / 2)) - α)]
  -- the upper tail: `ν(c + ε, ∞) ≤ α`
  have hb : ν (Ioi (c + ε)) ≤ ENNReal.ofReal α := by
    have h1 := measureReal_Ici_le_add_dBL (μ₁ := ν) (μ₂ := L)
      (show c + ε / 2 < c + ε by linarith)
    have e : c + ε - (c + ε / 2) = ε / 2 := by ring
    rw [e, ← hs] at h1
    have h2 : ν.real (Ioi (c + ε)) ≤ ν.real (Ici (c + ε)) :=
      measureReal_mono Ioi_subset_Ici_self
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the lower tail: `α < ν(c − ε, ∞)`
  have ha : ENNReal.ofReal α < ν (Ioi (c - ε)) := by
    have h1 := measureReal_Ici_le_add_dBL (μ₁ := L) (μ₂ := ν)
      (show c - ε < c - ε / 2 by linarith)
    have e : c - ε / 2 - (c - ε) = ε / 2 := by ring
    rw [e, dBL_comm, ← hs] at h1
    have h2 : L.real (Ioi (c - ε / 2)) ≤ L.real (Ici (c - ε / 2)) :=
      measureReal_mono Ioi_subset_Ici_self
    rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hmem := upperQuantile_mem_Icc hb ha
  rw [abs_le]
  constructor <;> linarith [hmem.1, hmem.2]

/-- **Convergence of upper quantiles** (deterministic form): if `d_BL(νᵢ, L) → 0` and `c` is a
strict crossing point of `L` at level `α`, then `upperQuantile νᵢ α → c`, along any filter. -/
theorem tendsto_upperQuantile_of_tendsto_dBL (hc : IsStrictUpperQuantile L α c) {ι : Type*}
    {l : Filter ι} {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (h : Tendsto (fun i => dBL (ν i) L) l (𝓝 0)) :
    Tendsto (fun i => upperQuantile (ν i) α) l (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hq⟩ := exists_pos_forall_dBL_lt_abs_upperQuantile_sub_le hc (half_pos hε)
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with i hi
  rw [Real.dist_eq]
  exact (hq (ν i) inferInstance hi).trans_lt (half_lt_self hε)

/-- **Critical values from conditional laws converging almost surely** (the "almost surely"
halves of the statements on pp. 509, 511 and 516): if `d_BL(κᵢ(ω), L) → 0` for almost every
`ω`, then `upperQuantile κᵢ(ω) α → c` for almost every `ω`. -/
theorem ae_tendsto_upperQuantile (hc : IsStrictUpperQuantile L α c) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} {l : Filter ι} {κ : ι → Ω → Measure ℝ}
    [∀ i ω, IsProbabilityMeasure (κ i ω)]
    (h : ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (κ i ω) L) l (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => upperQuantile (κ i ω) α) l (𝓝 c) :=
  h.mono fun _ hω => tendsto_upperQuantile_of_tendsto_dBL hc hω

/-- **Critical values from conditional laws converging in outer probability** (the "in
probability" halves of the statements on pp. 509 and 511): if the random laws `κᵢ(ω)` converge
conditionally to `L` in outer probability (`CondWeakConvOuterProb`), then the upper quantiles
`upperQuantile κᵢ(ω) α` converge to `c` in outer probability. -/
theorem CondWeakConvOuterProb.tendstoOuterProb_upperQuantile (hc : IsStrictUpperQuantile L α c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} {l : Filter ι}
    {κ : ι → Ω → Measure ℝ} [∀ i ω, IsProbabilityMeasure (κ i ω)]
    (h : CondWeakConvOuterProb μ κ l L) :
    TendstoOuterProb μ (fun i ω => upperQuantile (κ i ω) α) l fun _ => c := by
  intro ε hε
  obtain ⟨δ, hδ, hq⟩ := exists_pos_forall_dBL_lt_abs_upperQuantile_sub_le hc hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((condWeakConvOuterProb_iff.1 h) (δ / 2) (half_pos hδ)) (fun _ => bot_le) fun i =>
      measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  exact absurd (hq _ inferInstance (hlt.trans_lt (half_lt_self hδ))) (not_le.2 hω)

end QuantileContinuity

/-! ### Lipschitz images of conditional laws -/

section Map

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} {l : Filter ι}
  {D C : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [PseudoMetricSpace C]
  [MeasurableSpace C] [OpensMeasurableSpace C]

/-- **Conditional weak convergence is preserved by Lipschitz maps** (the library's own lemma,
used for the statistics `‖·‖_𝓕` of conditional processes): if `κᵢ(ω) → L` conditionally in
outer probability and `g` is Lipschitz and measurable, then `κᵢ(ω) ∘ g⁻¹ → L ∘ g⁻¹`. -/
theorem CondWeakConvOuterProb.map {κ : ι → Ω → Measure D} [∀ i ω, IsProbabilityMeasure (κ i ω)]
    {L : Measure D} [IsProbabilityMeasure L] (h : CondWeakConvOuterProb μ κ l L) {g : D → C}
    {K : ℝ≥0} (hg : LipschitzWith K g) (hgm : Measurable g) :
    CondWeakConvOuterProb μ (fun i ω => (κ i ω).map g) l (L.map g) := by
  rw [condWeakConvOuterProb_iff] at h ⊢
  intro ε hε
  have hc : (0 : ℝ) < max (K : ℝ) 1 := lt_max_of_lt_right one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (ε / max (K : ℝ) 1) (div_pos hε hc)) (fun _ => bot_le) fun i =>
      measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  have := dBL_map_le_of_lipschitzWith (μ := κ i ω) (ν := L) hg hgm
  rw [div_lt_iff₀ hc]
  nlinarith

/-- The almost sure form of `CondWeakConvOuterProb.map`. -/
theorem ae_tendsto_dBL_map {κ : ι → Ω → Measure D} [∀ i ω, IsProbabilityMeasure (κ i ω)]
    {L : Measure D} [IsProbabilityMeasure L]
    (h : ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (κ i ω) L) l (𝓝 0)) {g : D → C} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hgm : Measurable g) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL ((κ i ω).map g) (L.map g)) l (𝓝 0) := by
  filter_upwards [h] with ω hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hω.const_mul (max (K : ℝ) 1)) (fun _ => dBL_nonneg _ _) fun i =>
      dBL_map_le_of_lipschitzWith hg hgm

end Map

/-! ### Asymptotic level and consistency of tests with data-dependent critical values -/

section Tests

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} {l : Filter ι}
  {T ĉ : ι → Ω → ℝ} {c : ℝ}

/-- **Asymptotic level, upper bound** (pp. 506–507, 509, 516): if the statistics `Tᵢ` converge
weakly to `L` and the critical values `ĉᵢ` converge to `c` in outer probability, then
`limsup P*(Tᵢ > ĉᵢ) ≤ L[c, ∞)`. With `L[c, ∞) = α` this is the book's "asymptotically of
level `α`". -/
theorem limsup_measure_lt_le_of_weakConv [IsProbabilityMeasure μ] {L : Measure ℝ}
    [IsProbabilityMeasure L]
    (hT : WeakConv (fun _ : ι => μ) T l L) (hĉ : TendstoOuterProb μ ĉ l fun _ => c) :
    limsup (fun i => μ {ω | ĉ i ω < T i ω}) l ≤ L (Ici c) := by
  have hη : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have hbound : ∀ n : ℕ, limsup (fun i => μ {ω | ĉ i ω < T i ω}) l ≤
      L (Ici (c - 1 / ((n : ℝ) + 1))) := by
    intro n
    set η := 1 / ((n : ℝ) + 1)
    have : ∀ _ : ι, IsProbabilityMeasure μ := fun _ => inferInstance
    calc limsup (fun i => μ {ω | ĉ i ω < T i ω}) l
        ≤ limsup ((fun i => μ {ω | T i ω ∈ Ici (c - η)}) +
            fun i => μ {ω | η < dist (ĉ i ω) c}) l := by
          refine limsup_le_limsup (Eventually.of_forall fun i => ?_)
          refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
          simp only [mem_ofPred_eq, mem_union, mem_Ici, Real.dist_eq] at hω ⊢
          by_contra hne
          push Not at hne
          have := neg_abs_le (ĉ i ω - c)
          linarith [hne.1, hne.2]
      _ = limsup (fun i => μ {ω | T i ω ∈ Ici (c - η)}) l :=
          ENNReal.limsup_add_of_right_tendsto_zero (hĉ η (hη n)) _
      _ ≤ L (Ici (c - η)) := hT.limsup_measure_le_of_isClosed isClosed_Ici
  have hlim : Tendsto (fun n : ℕ => L (Ici (c - 1 / ((n : ℝ) + 1)))) atTop (𝓝 (L (Ici c))) := by
    have hanti : Antitone fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) := by
      intro m n hmn
      refine Ici_subset_Ici.2 (sub_le_sub_left ?_ c)
      exact Nat.one_div_le_one_div hmn
    have hinter : (⋂ n : ℕ, Ici (c - 1 / ((n : ℝ) + 1))) = Ici c := by
      ext x
      simp only [mem_iInter, mem_Ici]
      refine ⟨fun h => le_of_forall_pos_lt_add fun ε hε => ?_, fun h n =>
        (sub_le_self c (hη n).le).trans h⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [h n]
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun _ => measurableSet_Ici.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  exact ge_of_tendsto' hlim hbound

/-- **Asymptotic level, lower bound**: under the hypotheses of
`limsup_measure_lt_le_of_weakConv`, `L(c, ∞) ≤ liminf P*(Tᵢ > ĉᵢ)`. -/
theorem le_liminf_measure_lt_of_weakConv [IsProbabilityMeasure μ] {L : Measure ℝ}
    [IsProbabilityMeasure L] (hT : WeakConv (fun _ : ι => μ) T l L)
    (hĉ : TendstoOuterProb μ ĉ l fun _ => c) :
    L (Ioi c) ≤ liminf (fun i => μ {ω | ĉ i ω < T i ω}) l := by
  have hη : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have hbound : ∀ n : ℕ, L (Ioi (c + 1 / ((n : ℝ) + 1))) ≤
      liminf (fun i => μ {ω | ĉ i ω < T i ω}) l := by
    intro n
    set η := 1 / ((n : ℝ) + 1)
    have : ∀ _ : ι, IsProbabilityMeasure μ := fun _ => inferInstance
    calc L (Ioi (c + η)) ≤ liminf (fun i => 1 - μ {ω | T i ω ∉ Ioi (c + η)}) l :=
          hT.le_liminf_one_sub_measure_of_isOpen isOpen_Ioi
      _ ≤ liminf ((fun i => μ {ω | ĉ i ω < T i ω}) +
            fun i => μ {ω | η < dist (ĉ i ω) c}) l := by
          refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
          rw [tsub_le_iff_right]
          calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
            _ ≤ μ ({ω | ĉ i ω < T i ω} ∪ {ω | η < dist (ĉ i ω) c} ∪
                  {ω | T i ω ∉ Ioi (c + η)}) := measure_mono fun ω _ => by
                simp only [mem_union, mem_ofPred_eq, mem_Ioi, Real.dist_eq]
                by_contra hne
                push Not at hne
                have := le_abs_self (ĉ i ω - c)
                linarith [hne.1.1, hne.1.2, hne.2]
            _ ≤ μ ({ω | ĉ i ω < T i ω} ∪ {ω | η < dist (ĉ i ω) c}) +
                  μ {ω | T i ω ∉ Ioi (c + η)} := measure_union_le _ _
            _ ≤ (μ {ω | ĉ i ω < T i ω} + μ {ω | η < dist (ĉ i ω) c}) +
                  μ {ω | T i ω ∉ Ioi (c + η)} := by gcongr; exact measure_union_le _ _
      _ = liminf (fun i => μ {ω | ĉ i ω < T i ω}) l :=
          ENNReal.liminf_add_of_right_tendsto_zero (hĉ η (hη n)) _
  have hlim : Tendsto (fun n : ℕ => L (Ioi (c + 1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (L (Ioi c))) := by
    have hmono : Monotone fun n : ℕ => Ioi (c + 1 / ((n : ℝ) + 1)) := by
      intro m n hmn
      exact Ioi_subset_Ioi (add_le_add_right (Nat.one_div_le_one_div hmn) c)
    have hunion : (⋃ n : ℕ, Ioi (c + 1 / ((n : ℝ) + 1))) = Ioi c := by
      ext x
      simp only [mem_iUnion, mem_Ioi]
      refine ⟨fun ⟨n, hn⟩ => (lt_add_of_pos_right c (hη n)).trans hn, fun h => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨n, by linarith⟩
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  exact le_of_tendsto' hlim hbound

/-- **Asymptotic level** (pp. 506–507, 509, 511, 516): if `Tᵢ ⇝ L`, `ĉᵢ → c` in outer
probability and `L` has no atom at `c`, then `P*(Tᵢ > ĉᵢ) → L(c, ∞)`; with
`IsStrictUpperQuantile L α c` and no atom this limit is `α` (see
`IsStrictUpperQuantile.measure_Ioi_eq`). -/
theorem tendsto_measure_lt_of_weakConv [IsProbabilityMeasure μ] {L : Measure ℝ}
    [IsProbabilityMeasure L] (hT : WeakConv (fun _ : ι => μ) T l L)
    (hĉ : TendstoOuterProb μ ĉ l fun _ => c) (hatom : L {c} = 0) :
    Tendsto (fun i => μ {ω | ĉ i ω < T i ω}) l (𝓝 (L (Ioi c))) := by
  have hIci : L (Ici c) = L (Ioi c) := by
    refine le_antisymm ((measure_mono fun x hx => ?_).trans ((measure_union_le {c} (Ioi c)).trans
      (by rw [hatom, zero_add]))) (measure_mono Ioi_subset_Ici_self)
    rcases (mem_Ici.1 hx).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  exact tendsto_of_le_liminf_of_limsup_le (le_liminf_measure_lt_of_weakConv hT hĉ)
    ((limsup_measure_lt_le_of_weakConv hT hĉ).trans_eq hIci)

/-- At a strict crossing point without an atom, the tail is exactly `α`:
`L(c, ∞) = α` for `0 ≤ α`. -/
theorem IsStrictUpperQuantile.measure_Ioi_eq {L : Measure ℝ} [IsProbabilityMeasure L] {α : ℝ}
    (h : IsStrictUpperQuantile L α c) (hatom : L {c} = 0) :
    L (Ioi c) = ENNReal.ofReal α := by
  refine le_antisymm ?_ ?_
  · -- `L(c, ∞) = sup_n L(c + 1/(n+1), ∞) ≤ α`
    have hunion : (⋃ n : ℕ, Ioi (c + 1 / ((n : ℝ) + 1))) = Ioi c := by
      ext x
      simp only [mem_iUnion, mem_Ioi]
      refine ⟨fun ⟨n, hn⟩ => (lt_add_of_pos_right c Nat.one_div_pos_of_nat).trans hn,
        fun hx => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact ⟨n, by linarith⟩
    have hmono : Monotone fun n : ℕ => Ioi (c + 1 / ((n : ℝ) + 1)) := fun m n hmn =>
      Ioi_subset_Ioi (add_le_add_right (Nat.one_div_le_one_div hmn) c)
    rw [← hunion]
    exact le_of_tendsto' (tendsto_measure_iUnion_atTop hmono) fun n =>
      (h _ Nat.one_div_pos_of_nat).1.le
  · -- `L[c, ∞) = inf_n L(c − 1/(n+1), ∞) ≥ α`
    have hinter : (⋂ n : ℕ, Ioi (c - 1 / ((n : ℝ) + 1))) = Ici c := by
      ext x
      simp only [mem_iInter, mem_Ioi, mem_Ici]
      refine ⟨fun hx => le_of_forall_pos_lt_add fun ε hε => ?_, fun hx n =>
        (sub_lt_self c Nat.one_div_pos_of_nat).trans_le hx⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [hx n]
    have hanti : Antitone fun n : ℕ => Ioi (c - 1 / ((n : ℝ) + 1)) := fun m n hmn =>
      Ioi_subset_Ioi (sub_le_sub_left (Nat.one_div_le_one_div hmn) c)
    have hIci : L (Ici c) = L (Ioi c) := by
      refine le_antisymm ((measure_mono fun x hx => ?_).trans
        ((measure_union_le {c} (Ioi c)).trans (by rw [hatom, zero_add])))
        (measure_mono Ioi_subset_Ici_self)
      rcases (mem_Ici.1 hx).eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    rw [← hIci, ← hinter]
    exact ge_of_tendsto' (tendsto_measure_iInter_atTop
      (fun _ => measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩)
      fun n => (h _ Nat.one_div_pos_of_nat).2.le

/-- **Bounded in outer probability**: for every `η > 0` there is `M` with
`P*(ĉᵢ > M) ≤ η` eventually. -/
def BoundedInOuterProb (μ : Measure Ω) (ĉ : ι → Ω → ℝ) (l : Filter ι) : Prop :=
  ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, ∀ᶠ i in l, μ {ω | M < ĉ i ω} ≤ η

/-- Critical values converging in outer probability are bounded in outer probability. -/
theorem TendstoOuterProb.boundedInOuterProb (hĉ : TendstoOuterProb μ ĉ l fun _ => c) :
    BoundedInOuterProb μ ĉ l := by
  intro η hη
  refine ⟨c + 1, ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hĉ 1 one_pos) η hη] with i hi
  refine (measure_mono fun ω hω => ?_).trans hi
  simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- **Consistency** (pp. 506–507, 514, 516): if the statistics diverge in outer probability
(`P*(Tᵢ ≤ M) → 0` for every `M`) and the critical values are bounded in outer probability,
then `P*(Tᵢ ≤ ĉᵢ) → 0`; for probability measures the power `P*(Tᵢ > ĉᵢ)` then tends to `1`
(`tendsto_measure_lt_one_of_tendsto_atTop`). -/
theorem tendsto_measure_le_of_tendsto_atTop
    (hT : ∀ M : ℝ, Tendsto (fun i => μ {ω | T i ω ≤ M}) l (𝓝 0))
    (hĉ : BoundedInOuterProb μ ĉ l) :
    Tendsto (fun i => μ {ω | T i ω ≤ ĉ i ω}) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨M, hM⟩ := hĉ (ε / 2) hε2
  filter_upwards [hM, ENNReal.tendsto_nhds_zero.1 (hT M) (ε / 2) hε2] with i h1 h2
  calc μ {ω | T i ω ≤ ĉ i ω} ≤ μ ({ω | T i ω ≤ M} ∪ {ω | M < ĉ i ω}) :=
        measure_mono fun ω hω => by
          simp only [mem_ofPred_eq, mem_union] at hω ⊢
          by_contra hne; push Not at hne; linarith [hne.1, hne.2]
    _ ≤ μ {ω | T i ω ≤ M} + μ {ω | M < ĉ i ω} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h2 h1
    _ = ε := ENNReal.add_halves ε

/-- **Consistency, power form**: under the hypotheses of `tendsto_measure_le_of_tendsto_atTop`
and for a probability measure, `P*(Tᵢ > ĉᵢ) → 1`. -/
theorem tendsto_measure_lt_one_of_tendsto_atTop [IsProbabilityMeasure μ]
    (hT : ∀ M : ℝ, Tendsto (fun i => μ {ω | T i ω ≤ M}) l (𝓝 0))
    (hĉ : BoundedInOuterProb μ ĉ l) :
    Tendsto (fun i => μ {ω | ĉ i ω < T i ω}) l (𝓝 1) := by
  have h0 := tendsto_measure_le_of_tendsto_atTop hT hĉ
  have hle : ∀ i, 1 - μ {ω | T i ω ≤ ĉ i ω} ≤ μ {ω | ĉ i ω < T i ω} := fun i => by
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ ≤ μ ({ω | ĉ i ω < T i ω} ∪ {ω | T i ω ≤ ĉ i ω}) := measure_mono fun ω _ => by
          simp only [mem_union, mem_ofPred_eq]; exact lt_or_ge _ _
      _ ≤ _ := measure_union_le _ _
  have hlim : Tendsto (fun i => 1 - μ {ω | T i ω ≤ ĉ i ω}) l (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hle
    fun i => prob_le_one

end Tests

/-! ### Divergence of drifted statistics -/

section Divergence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} {l : Filter ι}
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Divergence under alternatives** (the library's general form of "`D_{m,n} → ∞` in
probability if `‖P − Q‖_𝓕 > 0`", p. 507, and "`Kₙ → ∞` … if `‖H − P × Q‖_{𝓕×𝓖} > 0`",
p. 514): if `Xᵢ` is asymptotically tight in a normed space, `aᵢ → ∞` and `‖v‖ > 0`, then
`P*(‖Xᵢ + aᵢ v‖ ≤ M) → 0` for every `M`. The book's statistics are
`D_{m,n} = ‖𝕏_{m,n} + √(mn/N)(P − Q)‖_𝓕` and `Kₙ = ‖ℤₙ + √n(H − P × Q)‖_{𝓕×𝓖}`. -/
theorem tendsto_measure_norm_add_smul_le {X : ι → Ω → E}
    (hX : AsymptoticallyTight (fun _ : ι => μ) X l) {a : ι → ℝ} (ha : Tendsto a l atTop)
    {v : E} (hv : 0 < ‖v‖) (M : ℝ) :
    Tendsto (fun i => μ {ω | ‖X i ω + a i • v‖ ≤ M}) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨J, hJ⟩ := exists_ofReal_one_div_lt hη
  obtain ⟨K, hK, hlim⟩ := hX _ (Nat.one_div_pos_of_nat (n := J))
  obtain ⟨R, hR⟩ := (hK.isBounded.thickening (δ := 1)).subset_closedBall (0 : E)
  have hev : ∀ᶠ i in l, (M + R) / ‖v‖ < a i := ha.eventually (eventually_gt_atTop _)
  have hlt := eventually_lt_of_limsup_lt ((hlim 1 one_pos).trans_lt (hJ J le_rfl))
  filter_upwards [hev, hlt] with i hi hlti
  refine (measure_mono fun ω hω => ?_).trans hlti.le
  simp only [mem_ofPred_eq] at hω ⊢
  intro hmem
  have hb := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  have h1 : a i * ‖v‖ > M + R := by rwa [div_lt_iff₀ hv] at hi
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hb
  have ha0 : 0 ≤ a i := by
    by_contra h; push Not at h
    have : a i * ‖v‖ < 0 := mul_neg_of_neg_of_pos h hv
    linarith [norm_nonneg (X i ω + a i • v)]
  have h2 : ‖a i • v‖ ≤ ‖X i ω + a i • v‖ + ‖X i ω‖ := by
    calc ‖a i • v‖ = ‖(X i ω + a i • v) - X i ω‖ := by abel_nf
      _ ≤ _ := norm_sub_le _ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0] at h2
  linarith

end Divergence

/-! ### Non-vacuity -/

section Examples

/-- The uniform law on `[0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_volume_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

attribute [local instance] isProbabilityMeasure_volume_restrict_Icc_zero_one

/-- **Non-vacuity of `IsStrictUpperQuantile`**: for `0 < α < 1`, the uniform law on `[0, 1]`
crosses `α` strictly at `1 − α`. -/
theorem isStrictUpperQuantile_uniform {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsStrictUpperQuantile (volume.restrict (Icc (0 : ℝ) 1)) α (1 - α) := by
  intro ε hε
  rw [Measure.restrict_apply measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi]
  constructor
  · calc volume (Ioi (1 - α + ε) ∩ Icc (0 : ℝ) 1) ≤ volume (Icc (1 - α + ε) 1) :=
          measure_mono fun x hx => ⟨hx.1.le, hx.2.2⟩
      _ = ENNReal.ofReal (α - ε) := by rw [Real.volume_Icc]; ring_nf
      _ < ENNReal.ofReal α := (ENNReal.ofReal_lt_ofReal_iff hα0).2 (by linarith)
  · calc ENNReal.ofReal α < ENNReal.ofReal (1 - max (1 - α - ε) 0) :=
          (ENNReal.ofReal_lt_ofReal_iff (by
            rcases le_total (1 - α - ε) 0 with h | h
            · rw [max_eq_right h]; norm_num
            · rw [max_eq_left h]; linarith)).2 (by
            rcases le_total (1 - α - ε) 0 with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h]; linarith)
      _ = volume (Ioo (max (1 - α - ε) 0) 1) := by rw [Real.volume_Ioo]
      _ ≤ volume (Ioi (1 - α - ε) ∩ Icc (0 : ℝ) 1) := measure_mono fun x hx =>
          ⟨(le_max_left _ _).trans_lt hx.1, (le_max_right _ _).trans hx.1.le, hx.2.le⟩

/-- The upper `α`-quantile of the uniform law on `[0, 1]` is `1 − α`. -/
theorem upperQuantile_uniform {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    upperQuantile (volume.restrict (Icc (0 : ℝ) 1)) α = 1 - α :=
  (isStrictUpperQuantile_uniform hα0 hα1).upperQuantile_eq

/-- **Non-vacuity of `tendsto_upperQuantile_of_tendsto_dBL`**: laws converging to the uniform law
in `d_BL` (here, mixtures `(1 − tᵢ) U + tᵢ δ₀` with `tᵢ → 0`) have upper quantiles converging to
`1 − α`. -/
theorem tendsto_upperQuantile_uniform {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ≥0∞}
    (ht1 : ∀ n, t n ≤ 1) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => upperQuantile ((1 - t n) • volume.restrict (Icc (0 : ℝ) 1) +
      t n • Measure.dirac 0) α) atTop (𝓝 (1 - α)) := by
  set U := volume.restrict (Icc (0 : ℝ) 1)
  have hprob : ∀ n, IsProbabilityMeasure ((1 - t n) • U + t n • Measure.dirac (0 : ℝ)) :=
    fun n => ⟨by simp [tsub_add_cancel_of_le (ht1 n)]⟩
  refine tendsto_upperQuantile_of_tendsto_dBL (isStrictUpperQuantile_uniform hα0 hα1)
    (h := ?_)
  -- `d_BL(νₙ, U) ≤ 2 tₙ`
  have hle : ∀ n, dBL ((1 - t n) • U + t n • Measure.dirac (0 : ℝ)) U ≤ 2 * (t n).toReal := by
    intro n
    refine Real.iSup_le (fun f => ?_) (by positivity)
    have hfi : Integrable (f : ℝ → ℝ) U := (BL1.toBCF f.2).integrable U
    have hfd : Integrable (f : ℝ → ℝ) (Measure.dirac (0 : ℝ)) :=
      (BL1.toBCF f.2).integrable _
    have htt : t n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ht1 n)
    rw [integral_add_measure (hfi.smul_measure (by simp)) (hfd.smul_measure htt),
      integral_smul_measure, integral_smul_measure, integral_dirac,
      ENNReal.toReal_sub_of_le (ht1 n) ENNReal.one_ne_top, ENNReal.toReal_one, smul_eq_mul,
      smul_eq_mul]
    have h1 := abs_integral_BL1_le_one (μ := U) f.2
    have h2 := f.2.1 0
    have ht0 : 0 ≤ (t n).toReal := ENNReal.toReal_nonneg
    rw [show (1 - (t n).toReal) * ∫ x, (f : ℝ → ℝ) x ∂U + (t n).toReal * (f : ℝ → ℝ) 0 -
        ∫ x, (f : ℝ → ℝ) x ∂U = (t n).toReal * ((f : ℝ → ℝ) 0 - ∫ x, (f : ℝ → ℝ) x ∂U) by ring,
      abs_mul, abs_of_nonneg ht0]
    have := abs_sub ((f : ℝ → ℝ) 0) (∫ x, (f : ℝ → ℝ) x ∂U)
    nlinarith
  have h0 : Tendsto (fun n => 2 * (t n).toReal) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp ht).const_mul 2
  exact squeeze_zero (fun n => dBL_nonneg _ _) hle h0

/-- **Non-vacuity of the asymptotic level theorems**: a constant statistic `T = 1`, which
converges weakly to `δ₁`, and constant critical values `c = 0`, which converge in outer
probability; `δ₁` has no atom at `0`, and the rejection probability tends to `δ₁(0, ∞) = 1`. -/
theorem tendsto_measure_lt_const_dirac {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    Tendsto (fun _ : ℕ => μ {_ω : Ω | (0 : ℝ) < 1}) atTop
      (𝓝 (Measure.dirac (1 : ℝ) (Ioi 0))) :=
  tendsto_measure_lt_of_weakConv (T := fun _ _ => (1 : ℝ)) (ĉ := fun _ _ => (0 : ℝ))
    (weakConv_const_dirac (μ := fun _ : ℕ => μ) (1 : ℝ)) (tendstoOuterProb_const _)
    (by simp)

/-- **Non-vacuity of `tendsto_measure_norm_add_smul_le`**: the zero process is asymptotically
tight, `n → ∞` and `‖1‖ > 0`, and the conclusion `P*(‖0 + n · 1‖ ≤ M) → 0` holds. This shows
that the divergence hypothesis `hT` of `tendsto_measure_le_of_tendsto_atTop` is satisfiable. -/
theorem tendsto_measure_norm_smul_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : ℝ) :
    Tendsto (fun n : ℕ => μ {_ω : Ω | ‖(0 : ℝ) + (n : ℝ) • (1 : ℝ)‖ ≤ M}) atTop (𝓝 0) := by
  refine tendsto_measure_norm_add_smul_le (X := fun _ _ => (0 : ℝ))
    (fun ε hε => ⟨{0}, isCompact_singleton, fun δ hδ => ?_⟩)
    tendsto_natCast_atTop_atTop (by norm_num) M
  simp [not_le.2 hδ]

/-- **A degenerate strict crossing**: for `0 < α < 1`, the point mass `δ₀` crosses `α` strictly
at `0` (`δ₀(ε, ∞) = 0 < α < 1 = δ₀(−ε, ∞)`); it has an atom at `0`, so it gives convergent
critical values but not an exact level. -/
theorem isStrictUpperQuantile_dirac_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsStrictUpperQuantile (Measure.dirac (0 : ℝ)) α 0 := by
  intro ε hε
  have h1 : (0 : ℝ) ∉ Ioi (0 + ε) := by simp [hε.le]
  have h2 : (0 : ℝ) ∈ Ioi (0 - ε) := by simp [hε]
  rw [Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply_of_mem h2,
    indicator_of_notMem h1]
  exact ⟨ENNReal.ofReal_pos.2 hα0, by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hα1⟩

end Examples

end EmpiricalProcess
