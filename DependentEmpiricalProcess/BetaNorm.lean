/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.AbsoluteRegularity
import StrongMixing.Truncation
import StrongMixing.Conditions

/-!
# The norm of Doukhan, Massart, and Rio

For rates `b` of absolute regularity and a function `h` with quantile function `Q` under `P`, the squared norm is
`∑_{k ≥ 0} ∫₀^{b k} Q u ^ 2 du`, with `b 0` replaced by one. It dominates the second moment (`k = 0`), it controls the
variances of partial sums, and it balances truncation against the length of blocks: this is what a chaining argument
needs.

* `betaNormSq`, `betaNorm`: the norm and its square; `betaNormSq_eq`: the series.
* `IsBlockLength`: the length `r` of blocks for a sample of size `n` and an entropy `L`; it is the smallest one with
  `b r ≤ r L / n`.
* `setLIntegral_lt_le_of_isBlockLength`: the mean of `h` above the level `2 s √(n / L) / r` is at most `s √(L / n) / 2`,
  if the norm of `h` is at most `s`.
* `integral_sum_sub_sq_le`: the variance of a sum of `m` terms is at most `4 m` times the squared norm.
-/

open MeasureTheory ProbabilityTheory Set StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {𝒳 : Type*} {m𝒳 : MeasurableSpace 𝒳} {P : Measure 𝒳} {b : ℕ → ℝ} {g h : 𝒳 → ℝ}

/-- The number of lags `k ≥ 0` with `u < b k`, where `b 0` is replaced by one. -/
noncomputable def betaLength (b : ℕ → ℝ) (u : ℝ) : ℝ≥0∞ := mixingLength (fun k => b (k + 1) / 2) u

/-- The square of the norm of Doukhan, Massart, and Rio. -/
noncomputable def betaNormSq (P : Measure 𝒳) (b : ℕ → ℝ) (h : 𝒳 → ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioo 0 1, betaLength b u * normQuantile P h u ^ 2

/-- The norm of Doukhan, Massart, and Rio (1995) for absolutely regular sequences with rates `b`. -/
noncomputable def betaNorm (P : Measure 𝒳) (b : ℕ → ℝ) (h : 𝒳 → ℝ) : ℝ≥0∞ := betaNormSq P b h ^ (1 / 2 : ℝ)

theorem betaNorm_le_ofReal_iff {s : ℝ} (hs : 0 ≤ s) :
    betaNorm P b h ≤ ENNReal.ofReal s ↔ betaNormSq P b h ≤ ENNReal.ofReal (s ^ 2) := by
  rw [betaNorm, show ENNReal.ofReal s = ENNReal.ofReal (s ^ 2) ^ (1 / 2 : ℝ) by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hs]]
  exact ENNReal.rpow_le_rpow_iff (by norm_num)

theorem measurable_betaLength (b : ℕ → ℝ) : Measurable (betaLength b) := (antitone_mixingLength _).measurable

theorem betaNormSq_mono_ae (hgh : ∀ᵐ x ∂P, |g x| ≤ |h x|) : betaNormSq P b g ≤ betaNormSq P b h := by
  refine lintegral_mono fun u => mul_le_mul' le_rfl (pow_le_pow_left ?_ 2)
  refine tailQuantile_mono_ae (hgh.mono fun x hx => ?_) u
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hx

theorem betaNorm_mono_ae (hgh : ∀ᵐ x ∂P, |g x| ≤ |h x|) : betaNorm P b g ≤ betaNorm P b h :=
  ENNReal.rpow_le_rpow (betaNormSq_mono_ae hgh) (by norm_num)

theorem betaNormSq_map {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → 𝒳} (hX : Measurable X)
    (hh : Measurable h) : betaNormSq (μ.map X) b h = betaNormSq μ b fun ω => h (X ω) := by
  have h1 : normQuantile (μ.map X) h = normQuantile μ fun ω => h (X ω) := tailQuantile_eq_of_tail_eq fun t => by
    rw [Measure.map_apply hX (measurableSet_lt measurable_const hh.eNorm)]; rfl
  simp only [betaNormSq, h1]

section Prob

variable [IsProbabilityMeasure P]

theorem normQuantile_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) : normQuantile P h u = 0 := by
  refine le_antisymm (tailQuantile_le_iff.2 (prob_le_one.trans ?_)) zero_le
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hu

theorem lintegral_normQuantile_sq (hh : Measurable h) :
    ∫⁻ u in Ioo 0 1, normQuantile P h u ^ 2 = ∫⁻ x, ‖h x‖ₑ ^ 2 ∂P := by
  rw [← lintegral_tailQuantile_of_measure_univ_le (a := 1) (by simp) (hh.eNorm.pow_const 2).aemeasurable]
  refine lintegral_congr fun u => ?_
  have := tailQuantile_rpow (μ := P) (fun x => ‖h x‖ₑ) (p := 2) two_pos u
  simpa only [ENNReal.rpow_two] using this.symm

/-- Restricting the quantile function to `(0, 1)` loses nothing. -/
theorem setLIntegral_Ioo_le (c : ℝ) (w : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioo 0 c, w u * normQuantile P h u ^ 2 ≤ ∫⁻ u in Ioo 0 1, w u * normQuantile P h u ^ 2 := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun u => ?_
  by_cases hu : u ∈ Ioo 0 c
  · rw [indicator_of_mem hu]
    by_cases hu1 : u < 1
    · rw [indicator_of_mem (show u ∈ Ioo 0 1 from ⟨hu.1, hu1⟩)]
    · rw [normQuantile_eq_zero_of_one_le (not_lt.1 hu1)]; simp
  · rw [indicator_of_notMem hu]; exact zero_le

/-- The squared norm is the second moment plus the mixing integral over the lags `k ≥ 1`. -/
theorem betaNormSq_eq (hh : Measurable h) :
    betaNormSq P b h = ∫⁻ x, ‖h x‖ₑ ^ 2 ∂P + ∑' k, ∫⁻ u in Ioo 0 (b (k + 1)), normQuantile P h u ^ 2 := by
  have hQ : Measurable fun u => normQuantile P h u ^ 2 := (measurable_tailQuantile _ _).pow_const 2
  have hI : ∀ k, Measurable ((Iio (b (k + 1))).indicator (1 : ℝ → ℝ≥0∞)) := fun k =>
    measurable_one.indicator measurableSet_Iio
  have e : ∀ u, betaLength b u * normQuantile P h u ^ 2 = normQuantile P h u ^ 2 +
      ∑' k, (Iio (b (k + 1))).indicator 1 u * normQuantile P h u ^ 2 := fun u => by
    rw [betaLength, mixingLength, add_mul, one_mul, ENNReal.tsum_mul_right]
    simp only [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  rw [betaNormSq]
  simp_rw [e]
  rw [lintegral_add_left hQ, lintegral_normQuantile_sq hh,
    lintegral_tsum (f := fun k u => (Iio (b (k + 1))).indicator 1 u * normQuantile P h u ^ 2)
      fun k => ((hI k).mul hQ).aemeasurable]
  congr 1
  refine tsum_congr fun k => ?_
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun u => ?_
  by_cases hu0 : 0 < u
  · by_cases hu : u < b (k + 1)
    · rw [indicator_of_mem (show u ∈ Ioo 0 (b (k + 1)) from ⟨hu0, hu⟩)]
      by_cases hu1 : u < 1
      · rw [indicator_of_mem (show u ∈ Ioo 0 1 from ⟨hu0, hu1⟩), indicator_of_mem (mem_Iio.2 hu)]; simp
      · rw [normQuantile_eq_zero_of_one_le (not_lt.1 hu1), indicator_of_notMem (show u ∉ Ioo 0 1 from fun h => hu1 h.2)]; simp
    · rw [indicator_of_notMem (show u ∉ Ioo 0 (b (k + 1)) from fun h => hu h.2)]
      by_cases hu1 : u ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hu1, indicator_of_notMem (by simpa using hu)]; simp
      · rw [indicator_of_notMem hu1]
  · rw [indicator_of_notMem (show u ∉ Ioo 0 1 from fun h => hu0 h.1),
      indicator_of_notMem (show u ∉ Ioo 0 (b (k + 1)) from fun h => hu0 h.1)]

theorem lintegral_sq_le_betaNormSq (hh : Measurable h) : ∫⁻ x, ‖h x‖ₑ ^ 2 ∂P ≤ betaNormSq P b h := by
  rw [betaNormSq_eq hh]; exact le_self_add

theorem eLpNorm_two_le_betaNorm (hh : Measurable h) : eLpNorm h 2 P ≤ betaNorm P b h := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact ENNReal.rpow_le_rpow (lintegral_sq_le_betaNormSq hh) (by norm_num)

theorem lintegral_eNorm_le_betaNorm (hh : Measurable h) : ∫⁻ x, ‖h x‖ₑ ∂P ≤ betaNorm P b h :=
  (lintegral_eNorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)).trans
    (eLpNorm_two_le_betaNorm hh)

theorem memLp_two_of_betaNorm_ne_top (hh : Measurable h) (hb : betaNorm P b h ≠ ∞) : MemLp h 2 P :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((eLpNorm_two_le_betaNorm hh).trans_lt hb.lt_top)

end Prob

/-! ### The length of blocks -/

/-- The length of blocks for the rates `b`, the entropy `L`, and the sample size `n`: `b r ≤ r L / n`, and `r` is
minimal. -/
structure IsBlockLength (b : ℕ → ℝ) (L : ℝ) (n r : ℕ) : Prop where
  one_le : 1 ≤ r
  le_nat : r ≤ n
  rate_le : b r ≤ r * L / n
  eq_one_or_lt : r = 1 ∨ r * L / (2 * n) < b (r - 1)

theorem exists_isBlockLength (hb1 : ∀ k, b k ≤ 1) {L : ℝ} (hL : 1 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    ∃ r, IsBlockLength b L n r := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hex : ∃ r : ℕ, 1 ≤ r ∧ b r ≤ r * L / n := ⟨n, hn, (hb1 n).trans (by rwa [mul_div_assoc, mul_div_cancel₀ _ hn0.ne'])⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨hn, (hb1 n).trans
    (by rwa [mul_div_assoc, mul_div_cancel₀ _ hn0.ne'])⟩, (Nat.find_spec hex).2, ?_⟩
  set r := Nat.find hex with hr
  have hr1 : 1 ≤ r := (Nat.find_spec hex).1
  rcases eq_or_lt_of_le hr1 with h1 | h1
  · exact .inl h1.symm
  · refine .inr ?_
    have h2 := Nat.find_min hex (show r - 1 < r by omega)
    push Not at h2
    refine lt_of_le_of_lt ?_ (h2 (by omega))
    have h3 : (r : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hr1]; have : (2 : ℝ) ≤ r := by exact_mod_cast h1
      push_cast; linarith
    rw [div_le_div_iff₀ (by positivity) hn0]
    have : 0 ≤ L * n := by positivity
    nlinarith

/-- If the rates tend to zero, the blocks are short compared with the sample. -/
theorem IsBlockLength.eventually_div_le {L : ℝ} (hL : 1 ≤ L) (hb : Filter.Tendsto b Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in Filter.atTop, ∀ r, IsBlockLength b L n r → (r : ℝ) / n ≤ ε := by
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 (hb.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))
  have h1 := tendsto_const_div_atTop_nhds_zero_nat ((R : ℝ) + 1)
  filter_upwards [h1.eventually (gt_mem_nhds hε), Filter.eventually_ge_atTop 1] with n hn hn1 r hr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  by_cases hrR : r ≤ R + 1
  · refine le_trans ?_ hn.le
    gcongr; exact_mod_cast hrR
  · rcases hr.eq_one_or_lt with h | h
    · omega
    · have h2 := h.trans (hR (r - 1) (by omega))
      rw [div_lt_iff₀ (by positivity)] at h2
      rw [div_le_iff₀ hn0]
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith

theorem natCast_le_betaLength (hb : Antitone b) {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : r = 1 ∨ u < b (r - 1)) :
    (r : ℝ≥0∞) ≤ betaLength b u := by
  rcases hu with rfl | hu
  · rw [Nat.cast_one]; exact one_le_mixingLength _ _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [betaLength, mixingLength, Nat.cast_add, Nat.cast_one, add_comm]
    refine add_le_add le_rfl (le_trans ?_ (sum_le_tsum (Finset.range m)))
    have : ∀ k ∈ Finset.range m, (Iio (2 * (b (k + 1) / 2))).indicator (1 : ℝ → ℝ≥0∞) u = 1 := fun k hk => by
      rw [indicator_of_mem]; · rfl
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
      exact hu.trans_le (hb (by have := Finset.mem_range.1 hk; omega))
    rw [Finset.sum_congr rfl this]; simp

theorem natCast_mul_setLIntegral_le (hb : Antitone b) {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : r = 1 ∨ p ≤ b (r - 1)) :
    r * ∫⁻ u in Ioo 0 p, normQuantile P h u ^ 2 ≤ ∫⁻ u in Ioo 0 p, betaLength b u * normQuantile P h u ^ 2 := by
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top r)]
  refine setLIntegral_mono' measurableSet_Ioo fun u hu => mul_le_mul' ?_ le_rfl
  exact natCast_le_betaLength hb hr (hp.imp_right fun h => hu.2.trans_le h)

section Tail

variable [IsProbabilityMeasure P] {L s : ℝ} {n r : ℕ}

/-- The truncation level for a function of norm at most `s`. -/
noncomputable def truncLevel (s L : ℝ) (n r : ℕ) : ℝ := 2 * s * √(n / L) / r

theorem truncLevel_pos (hs : 0 < s) (hL : 1 ≤ L) (hr : IsBlockLength b L n r) : 0 < truncLevel s L n r := by
  have h1 : (0 : ℝ) < r := by exact_mod_cast hr.one_le
  have h2 : (0 : ℝ) < n := by exact_mod_cast hr.one_le.trans hr.le_nat
  unfold truncLevel; positivity

theorem truncLevel_sq (hL : 1 ≤ L) (hr : IsBlockLength b L n r) :
    truncLevel s L n r ^ 2 * (r * L / (4 * n)) * r = s ^ 2 := by
  have h1 : (0 : ℝ) < r := by exact_mod_cast hr.one_le
  have h2 : (0 : ℝ) < n := by exact_mod_cast hr.one_le.trans hr.le_nat
  have h3 : 0 < L := by linarith
  rw [truncLevel, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp; ring

/-- The probability that `h` exceeds the truncation level. -/
theorem measure_truncLevel_lt_le (hb : Antitone b) (hs : 0 < s) (hL : 1 ≤ L) (hr : IsBlockLength b L n r)
    (hh : betaNormSq P b h ≤ ENNReal.ofReal (s ^ 2)) :
    P {x | truncLevel s L n r < |h x|} ≤ ENNReal.ofReal (r * L / (4 * n)) := by
  have h1 : (0 : ℝ) < r := by exact_mod_cast hr.one_le
  have h2 : (0 : ℝ) < n := by exact_mod_cast hr.one_le.trans hr.le_nat
  have h3 : 0 < L := by linarith
  set a := truncLevel s L n r with ha
  have ha0 : 0 < a := truncLevel_pos hs hL hr
  set p := P.real {x | a < |h x|} with hp
  set t := min p (r * L / (2 * n)) with ht
  have ht0 : 0 ≤ t := le_min measureReal_nonneg (by positivity)
  have hset : {x | a < |h x|} = {x | ENNReal.ofReal a < ‖h x‖ₑ} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0.le]
  -- on `(0, t)` the quantile function exceeds the level
  have h4 : ENNReal.ofReal (a ^ 2 * t) ≤ ∫⁻ u in Ioo 0 t, normQuantile P h u ^ 2 := by
    calc ENNReal.ofReal (a ^ 2 * t) = ∫⁻ _ in Ioo 0 t, ENNReal.ofReal a ^ 2 := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow ha0.le]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun u hu => by
          refine pow_le_pow_left (le_of_lt (lt_tailQuantile_iff.2 ?_)) 2
          rw [← hset, ← ofReal_measureReal (measure_ne_top _ _)]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.1.le).2 (hu.2.trans_le (min_le_left _ _))
  have h5 : ENNReal.ofReal (r * (a ^ 2 * t)) ≤ ENNReal.ofReal (s ^ 2) := by
    rw [ENNReal.ofReal_mul h1.le, ENNReal.ofReal_natCast]
    refine (mul_le_mul' le_rfl h4).trans ((natCast_mul_setLIntegral_le hb hr.one_le
      (hr.eq_one_or_lt.imp_right fun h => (min_le_right _ _).trans h.le)).trans ((setLIntegral_Ioo_le _ _).trans hh))
  have h6 : r * (a ^ 2 * t) ≤ s ^ 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
  have h7 : t ≤ r * L / (4 * n) := by
    have h7 := truncLevel_sq (s := s) hL hr
    rw [← ha] at h7
    rw [← h7] at h6
    have : 0 < a ^ 2 * r := by positivity
    nlinarith
  have h8 : r * L / (4 * n) < r * L / (2 * n) := by
    apply div_lt_div_of_pos_left <;> first | positivity | linarith
  have h9 : p ≤ r * L / (4 * n) := by
    rcases min_choice p (r * L / (2 * n)) with h | h
    · rw [← h]; exact h7
    · rw [ht, h] at h7; linarith
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h9

/-- The mean of `h` above the truncation level, in terms of the quantile function near zero. -/
theorem setLIntegral_lt_le_mul (hb : Antitone b) (hs : 0 < s) (hL : 1 ≤ L) (hr : IsBlockLength b L n r)
    (hhm : Measurable h) (hh : betaNormSq P b h ≤ ENNReal.ofReal (s ^ 2)) :
    ∫⁻ x in {x | truncLevel s L n r < |h x|}, ‖h x‖ₑ ∂P ≤ ENNReal.ofReal (√(L / n) / (2 * s)) *
      ∫⁻ u in Ioo 0 (r * L / (4 * n)), betaLength b u * normQuantile P h u ^ 2 := by
  have h1 : (0 : ℝ) < r := by exact_mod_cast hr.one_le
  have h2 : (0 : ℝ) < n := by exact_mod_cast hr.one_le.trans hr.le_nat
  have h3 : 0 < L := by linarith
  have hp := measure_truncLevel_lt_le hb hs hL hr hh
  set a := truncLevel s L n r with ha
  have ha0 : 0 < a := truncLevel_pos hs hL hr
  have hc : √(L / n) / (2 * s) * (r * a) = 1 := by
    have : √(L / n) * √(n / L) = 1 := by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ h2.ne', div_self h3.ne', Real.sqrt_one]
    rw [ha, truncLevel]; field_simp; linarith
  have hm : MeasurableSet {x | a < |h x|} := measurableSet_lt measurable_const (continuous_abs.measurable.comp hhm)
  have h4 : ENNReal.ofReal a * ∫⁻ x in {x | a < |h x|}, ‖h x‖ₑ ∂P ≤
      ∫⁻ u in Ioo 0 (r * L / (4 * n)), normQuantile P h u ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ x in {x | a < |h x|}, ENNReal.ofReal a * ‖h x‖ₑ ∂P
        ≤ ∫⁻ x in {x | a < |h x|}, ‖h x‖ₑ * ‖h x‖ₑ ∂P := setLIntegral_mono' hm fun x hx => by
          refine mul_le_mul' ?_ le_rfl
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
      _ ≤ _ := setLIntegral_mul_le_tailQuantile hp hhm.eNorm.aemeasurable hhm.eNorm.aemeasurable
      _ = _ := by simp only [sq]
  have h5 : r * L / (4 * n) ≤ r * L / (2 * n) := by
    apply div_le_div_of_nonneg_left <;> first | positivity | linarith
  have h6 := (mul_le_mul' (le_refl (r : ℝ≥0∞)) h4).trans (natCast_mul_setLIntegral_le hb hr.one_le
    (hr.eq_one_or_lt.imp_right fun h => h5.trans h.le))
  calc ∫⁻ x in {x | a < |h x|}, ‖h x‖ₑ ∂P
      = ENNReal.ofReal (√(L / n) / (2 * s)) * (r * (ENNReal.ofReal a * ∫⁻ x in {x | a < |h x|}, ‖h x‖ₑ ∂P)) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast, mul_assoc (ENNReal.ofReal _),
          ← ENNReal.ofReal_mul h1.le, ← ENNReal.ofReal_mul (by positivity), hc, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl h6

theorem setLIntegral_lt_le_of_isBlockLength (hb : Antitone b) (hs : 0 < s) (hL : 1 ≤ L) (hr : IsBlockLength b L n r)
    (hhm : Measurable h) (hh : betaNormSq P b h ≤ ENNReal.ofReal (s ^ 2)) :
    ∫⁻ x in {x | truncLevel s L n r < |h x|}, ‖h x‖ₑ ∂P ≤ ENNReal.ofReal (s * √(L / n) / 2) := by
  refine (setLIntegral_lt_le_mul hb hs hL hr hhm hh).trans
    ((mul_le_mul' le_rfl ((setLIntegral_Ioo_le _ _).trans hh)).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

end Tail

/-! ### Variances of partial sums -/

section Variance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 ℱ : ℕ → MeasurableSpace Ω}
  {Y : ℕ → Ω → ℝ} {a s : ℝ}

/-- The distance between two times. -/
def timeDist (i j : ℕ) : ℕ := (i - j) + (j - i)

theorem timeDist_comm (i j : ℕ) : timeDist i j = timeDist j i := add_comm _ _

theorem two_mul_le_sq_add_sq (x y : ℝ≥0∞) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  rcases eq_or_ne x ∞ with rfl | hx
  · simp
  rcases eq_or_ne y ∞ with rfl | hy
  · simp
  lift x to NNReal using hx
  lift y to NNReal using hy
  exact_mod_cast two_mul_le_add_sq x y

/-- A sum over a set of times of a function of the distance to `i`. -/
theorem sum_dist_le (G : ℕ → ℝ≥0∞) (i : ℕ) (J : Finset ℕ) : ∑ j ∈ J, G (timeDist i j) ≤ 2 * ∑' k, G k := by
  rw [← Finset.sum_filter_add_sum_filter_not J (i ≤ ·), two_mul]
  refine add_le_add ?_ ?_ <;>
  · rw [← Finset.sum_image (f := G) (g := fun j => timeDist i j) fun j hj j' hj' h => by
      simp only [Finset.coe_filter, mem_ofPred_eq, timeDist] at hj hj' h; omega]
    exact sum_le_tsum _

/-- **Variances of partial sums** of an absolutely regular sequence, for bounded variables. -/
theorem integral_sum_sub_sq_le (h𝒢 : ∀ t, 𝒢 t ≤ mΩ) (hℱ : ∀ t, ℱ t ≤ mΩ) (hY𝒢 : ∀ i, Measurable[𝒢 i] (Y i))
    (hYℱ : ∀ i, Measurable[ℱ i] (Y i)) (hmix : ∀ t k, AbsolutelyRegularLE μ (𝒢 t) (ℱ (t + k)) (b k))
    (hYa : ∀ i ω, |Y i ω| ≤ a) (hY : ∀ i, betaNormSq μ b (Y i) ≤ ENNReal.ofReal (s ^ 2)) (J : Finset ℕ) :
    ∫ ω, (∑ i ∈ J, (Y i ω - ∫ ω, Y i ω ∂μ)) ^ 2 ∂μ ≤ J.card * (4 * s ^ 2) := by
  have hm : ∀ i, Measurable (Y i) := fun i => (hY𝒢 i).mono (h𝒢 i) le_rfl
  have hI : ∀ i, Integrable (Y i) μ := fun i => .of_bound (hm i).aestronglyMeasurable a (.of_forall fun ω => hYa i ω)
  have hII : ∀ i j, Integrable (fun ω => Y i ω * Y j ω) μ := fun i j =>
    (hI j).bdd_mul (hm i).aestronglyMeasurable (.of_forall fun ω => hYa i ω)
  set C : ℕ → ℕ → ℝ := fun i j => ∫ ω, Y i ω * Y j ω ∂μ - (∫ ω, Y i ω ∂μ) * ∫ ω, Y j ω ∂μ with hC
  have hCsymm : ∀ i j, C i j = C j i := fun i j => by simp only [hC, mul_comm]
  have hCi : ∀ i j, Integrable (fun ω => (Y i ω - ∫ ω, Y i ω ∂μ) * (Y j ω - ∫ ω, Y j ω ∂μ)) μ := fun i j => by
    have : ∀ ω, (Y i ω - ∫ ω, Y i ω ∂μ) * (Y j ω - ∫ ω, Y j ω ∂μ) = Y i ω * Y j ω - Y i ω * ∫ ω, Y j ω ∂μ -
        (∫ ω, Y i ω ∂μ) * (Y j ω - ∫ ω, Y j ω ∂μ) := fun ω => by ring
    simp only [this]
    exact ((hII i j).sub ((hI i).mul_const _)).sub (((hI j).sub (integrable_const _)).const_mul _)
  have hCe : ∀ i j, ∫ ω, (Y i ω - ∫ ω, Y i ω ∂μ) * (Y j ω - ∫ ω, Y j ω ∂μ) ∂μ = C i j := fun i j => by
    have h2 : ∀ i, MemLp (Y i) 2 μ := fun i => .of_bound (hm i).aestronglyMeasurable a (.of_forall fun ω => hYa i ω)
    exact covariance_eq_sub (h2 i) (h2 j)
  set G : ℕ → ℕ → ℝ≥0∞ := fun i k => if k = 0 then ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂μ else
    ∫⁻ u in Ioo 0 (b k), normQuantile μ (Y i) u ^ 2 with hG
  have hGsum : ∀ i, ∑' k, G i k ≤ ENNReal.ofReal (s ^ 2) := fun i => by
    refine le_trans (le_of_eq ?_) (hY i)
    have h1 : ∑' k, G i k = G i 0 + ∑' k, G i (k + 1) :=
      tsum_eq_zero_add' CompleteLattice.summable
    rw [betaNormSq_eq (hm i), h1]
    simp [hG]
  have hQm : ∀ i, Measurable fun u => normQuantile μ (Y i) u ^ 2 := fun i => (measurable_tailQuantile _ _).pow_const 2
  -- the covariances
  have hcov : ∀ i k, ENNReal.ofReal |C i (i + k)| ≤ G i k + G (i + k) k := fun i k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine le_trans ?_ le_self_add
      have h1 : 0 ≤ C i (i + 0) := by
        rw [← hCe]; exact integral_nonneg fun ω => mul_self_nonneg _
      have h2 : C i (i + 0) ≤ ∫ ω, Y i ω ^ 2 ∂μ := by
        simp only [hC, add_zero, ← sq]; linarith [sq_nonneg (∫ ω, Y i ω ∂μ)]
      rw [abs_of_nonneg h1]
      refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
      rw [ofReal_integral_eq_lintegral_ofReal (by simpa only [sq] using hII i i) (.of_forall fun _ => sq_nonneg _)]
      simp only [hG, ite_true]
      refine lintegral_congr fun ω => ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    · have h1 := (((hmix i k).alphaMixingLE (h𝒢 _) (hℱ _)).levelMixingLE (hYℱ (i + k))).tailMixingLE (hY𝒢 i)
      refine (h1.ofReal_abs_covariance_le (hm i) (hm _) (hI i) (hI _) (hII _ _)).trans ?_
      simp only [hG, hk.ne', ite_false, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
      rw [← lintegral_add_left (hQm i), ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      refine lintegral_mono fun u => ?_
      rw [← mul_assoc]
      exact two_mul_le_sq_add_sq _ _
  have hcov' : ∀ i j, ENNReal.ofReal |C i j| ≤ G i (timeDist i j) + G j (timeDist i j) := fun i j => by
    rcases le_total i j with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have : timeDist i (i + k) = k := by simp [timeDist]
      rw [this]; exact hcov i k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have : timeDist (j + k) j = k := by simp [timeDist]
      rw [this, hCsymm, add_comm (G (j + k) k)]; exact hcov j k
  have hexp : ∫ ω, (∑ i ∈ J, (Y i ω - ∫ ω, Y i ω ∂μ)) ^ 2 ∂μ = ∑ i ∈ J, ∑ j ∈ J, C i j := by
    simp only [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hCi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hCi i j]
    exact Finset.sum_congr rfl fun j _ => hCe i j
  have key : ENNReal.ofReal (∑ i ∈ J, ∑ j ∈ J, C i j) ≤ ENNReal.ofReal (J.card * (4 * s ^ 2)) := by
    calc ENNReal.ofReal (∑ i ∈ J, ∑ j ∈ J, C i j) ≤ ENNReal.ofReal (∑ i ∈ J, ∑ j ∈ J, |C i j|) :=
          ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_abs_self _)
      _ = ∑ i ∈ J, ∑ j ∈ J, ENNReal.ofReal |C i j| := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _]
          exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _
      _ ≤ ∑ i ∈ J, ∑ j ∈ J, (G i (timeDist i j) + G j (timeDist i j)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcov' i j
      _ = 2 * ∑ i ∈ J, ∑ j ∈ J, G i (timeDist i j) := by
          simp only [Finset.sum_add_distrib]
          rw [two_mul]; congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [timeDist_comm]
      _ ≤ 2 * ∑ i ∈ J, 2 * ENNReal.ofReal (s ^ 2) := by
          gcongr with i hi
          exact (sum_dist_le (G i) i J).trans (mul_le_mul' le_rfl (hGsum i))
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring
  rw [hexp]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

end Variance

end DependentEmpiricalProcess
