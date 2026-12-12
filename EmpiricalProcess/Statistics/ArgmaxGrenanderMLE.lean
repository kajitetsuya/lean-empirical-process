/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxGrenander

/-!
# The Grenander estimator is the maximum likelihood estimator

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.14 (p. 403): "the maximum likelihood
estimator of a nonincreasing density is the left derivative of the least concave majorant of the
empirical distribution function". This file proves that statement for the estimator
`MonotoneDensity.grenanderEstimator` (the left derivative of the least concave majorant of `𝔽ₙ`
on `[0, ∞)`), for every sample of positive observations.

## Main declarations

* `MonotoneDensity.antitoneOn_grenanderEstimator`: `f̂ₙ` is nonincreasing on `(0, ∞)`.
* `MonotoneDensity.sum_inv_grenanderEstimator_le`: `∑_{yᵢ ≤ r} 1/f̂ₙ(yᵢ) ≤ n r` for `r ≥ 0`.
* `MonotoneDensity.sum_mul_inv_grenanderEstimator_le`: `∑ᵢ f(yᵢ)/f̂ₙ(yᵢ) ≤ n` for every
  nonnegative `f`, nonincreasing on `(0, ∞)`, with `∫_{(0,∞)} f ≤ 1`.
* `MonotoneDensity.prod_le_prod_grenanderEstimator`: the likelihood inequality
  `∏ᵢ f(yᵢ) ≤ ∏ᵢ f̂ₙ(yᵢ)`; `MonotoneDensity.eq_grenanderEstimator_of_prod_eq`: equality forces
  `f = f̂ₙ` at the observations.
* `MonotoneDensity.lintegral_grenanderEstimator`: `∫_{(0,∞)} f̂ₙ = 1`.
* `MonotoneDensity.grenanderEstimator_isMLE`: **the Grenander estimator is the maximum likelihood
  estimator** over nonincreasing (sub-)densities on `(0, ∞)`;
  `MonotoneDensity.grenanderEstimator_isMLE_example`: non-vacuity.

## Compared with the book

* The observations are assumed positive (an event of probability one under a density). If some
  observation is `0`, the likelihood is unbounded over densities nonincreasing on `(0, ∞)` (the
  value at `0` is unconstrained), and no maximizer exists.
* The competitors are nonnegative functions, nonincreasing on `(0, ∞)`, with integral at most `1`
  over `(0, ∞)`; densities are the case of integral `1`. The estimator itself has integral `1`.
* The proof is direct (the switching relation, a counting inequality on the blocks of `f̂ₙ`, the
  layer-cake formula and `z ≤ exp(z − 1)`); no external result is used.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MonotoneDensity

variable {n : ℕ} (y : Fin n → ℝ)

/-- The Grenander estimator is nonincreasing on `(0, ∞)`, for every sample. -/
theorem antitoneOn_grenanderEstimator : AntitoneOn (grenanderEstimator y) (Ioi 0) := by
  intro s hs t ht hst
  by_contra hlt
  push Not at hlt
  have h0 := grenanderEstimator_nonneg y (show (0 : ℝ) < s from hs)
  obtain ⟨a, has, hat⟩ := exists_between hlt
  have ha : 0 < a := h0.trans_lt has
  have h1 := (grenanderEstimator_lt_iff y ha hs).1 has
  have h2 := (grenanderEstimator_lt_iff y ha ht).2 (h1.trans_le hst)
  linarith

private theorem halfLine_le_one' (s x : ℝ) : halfLine s x ≤ 1 := by
  simp only [halfLine]; exact indicator_le_self' (fun _ _ => zero_le_one) _

private theorem halfLine_nonneg' (s x : ℝ) : 0 ≤ halfLine s x := by
  simp only [halfLine]; exact indicator_nonneg (fun _ _ => zero_le_one) _

private theorem halfLine_of_le' {s x : ℝ} (h : x ≤ s) : halfLine s x = 1 := by
  simp [halfLine, h]

private theorem halfLine_of_lt' {s x : ℝ} (h : s < x) : halfLine s x = 0 := by
  simp [halfLine, not_le.2 h]

private theorem halfLine_mono' {s s' : ℝ} (h : s ≤ s') (x : ℝ) : halfLine s x ≤ halfLine s' x := by
  by_cases hx : x ≤ s
  · rw [halfLine_of_le' hx, halfLine_of_le' (hx.trans h)]
  · rw [halfLine_of_lt' (not_le.1 hx)]; exact halfLine_nonneg' _ _

/-- With positive observations, the Grenander estimator is positive on `(0, max yᵢ]`. -/
theorem grenanderEstimator_pos (hy : ∀ i, 0 < y i) {i₀ : Fin n} (hmax : ∀ i, y i ≤ y i₀)
    {t : ℝ} (ht : 0 < t) (hti : t ≤ y i₀) : 0 < grenanderEstimator y t := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i₀.pos
  set m := y i₀ with hm
  have hm0 : 0 < m := hy i₀
  set a : ℝ := 1 / (2 * n * m) with ha
  have ha0 : 0 < a := by positivity
  have hnot : ¬ lastSwitchingArgmax y a < m := by
    intro hσ
    set σ := lastSwitchingArgmax y a
    have hσ0 : 0 ≤ σ := lastSwitchingArgmax_nonneg y
    have hspec := (lastSwitchingArgmax_spec y ha0).1 m hm0.le
    have hFm : (n : ℝ)⁻¹ * ∑ i, halfLine m (y i) = 1 := by
      rw [Finset.sum_congr rfl fun i _ => halfLine_of_le' (hmax i)]
      simp [hn.ne']
    have hsum : ∑ i, halfLine σ (y i) ≤ (n : ℝ) - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), halfLine_of_lt' hσ]
      have h2 : ∑ i ∈ Finset.univ.erase i₀, halfLine σ (y i) ≤
          ∑ i ∈ Finset.univ.erase i₀, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => halfLine_le_one' _ _
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
      have h3 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
        rw [Nat.cast_sub (by have := i₀.pos; omega)]; simp
      rw [h3] at h2
      linarith
    have hFσ : (n : ℝ)⁻¹ * ∑ i, halfLine σ (y i) ≤ 1 - 1 / n := by
      have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn.le)
      rw [mul_sub, inv_mul_cancel₀ hn.ne', mul_one] at this
      rw [one_div]; exact this
    have ham : a * m = 1 / (2 * n) := by
      rw [ha]; field_simp
    have h4 : 0 ≤ a * σ := mul_nonneg ha0.le hσ0
    have h5 : 1 / (2 * (n : ℝ)) < 1 / n := by
      rw [div_lt_div_iff₀ (by positivity) hn]; linarith
    linarith
  have hge : a ≤ grenanderEstimator y m := by
    by_contra hlt
    push Not at hlt
    exact hnot ((grenanderEstimator_lt_iff y ha0 hm0).1 hlt)
  exact ha0.trans_le (hge.trans (antitoneOn_grenanderEstimator y ht hm0 hti))

/-- **The key inequality**: with positive observations, for every `r ≥ 0`,
`∑_{yᵢ ≤ r} 1/f̂ₙ(yᵢ) ≤ n r`. On each block where `f̂ₙ` is constant, the number of observations
is at most `n` times the block length times the slope; the proof uses only the switching relation
and the maximizing property of `ŝₙ(a)`. -/
theorem sum_inv_grenanderEstimator_le (hy : ∀ i, 0 < y i) {r : ℝ} (hr : 0 ≤ r) :
    ∑ i ∈ Finset.univ.filter (fun i => y i ≤ r), (grenanderEstimator y (y i))⁻¹ ≤ n * r := by
  classical
  set D := grenanderEstimator y with hD
  suffices H : ∀ N : ℕ, ∀ r : ℝ, 0 ≤ r → (Finset.univ.filter (fun i => y i ≤ r)).card ≤ N →
      ∑ i ∈ Finset.univ.filter (fun i => y i ≤ r), (D (y i))⁻¹ ≤ n * r from
    H _ r hr le_rfl
  intro N
  induction N with
  | zero =>
    intro r hr hc
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc), Finset.sum_empty]
    positivity
  | succ N ih =>
    intro r hr hc
    rcases (Finset.univ.filter (fun i => y i ≤ r)).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty]; positivity
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image _ y hne
    have hjr : y j ≤ r := (Finset.mem_filter.1 hj).2
    have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
    set r' := y j with hr'
    set c := D r' with hc
    have hc0 : 0 ≤ c := grenanderEstimator_nonneg y (hy j)
    have hmemr : ∀ i, y i ≤ r ↔ y i ≤ r' := fun i =>
      ⟨fun h => hjmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), fun h => h.trans hjr⟩
    have hev : ∀ᶠ a in 𝓝[>] c, ∀ i, D (y i) < a → D (y i) ≤ c := by
      rw [eventually_all]
      intro i
      by_cases hi : D (y i) ≤ c
      · exact Eventually.of_forall fun _ _ => hi
      · push Not at hi
        filter_upwards [Ioo_mem_nhdsGT hi] with a ha hlt
        exact absurd hlt (not_lt.2 ha.2.le)
    have hbound : ∀ᶠ a in 𝓝[>] c,
        ∑ i ∈ Finset.univ.filter (fun i => y i ≤ r), (D (y i))⁻¹ ≤
          n * r' + n * (max 0 (a * c⁻¹ - 1) * r') := by
      filter_upwards [hev, self_mem_nhdsWithin] with a hva (hca : c < a)
      have ha0 : 0 < a := hc0.trans_lt hca
      set σ := lastSwitchingArgmax y a with hσdef
      have hσ0 : 0 ≤ σ := lastSwitchingArgmax_nonneg y
      have hσr : σ < r' := (grenanderEstimator_lt_iff y ha0 (hy j)).1 hca
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => y i ≤ σ)]
      have hf1 : (Finset.univ.filter (fun i => y i ≤ r)).filter (fun i => y i ≤ σ) =
          Finset.univ.filter (fun i => y i ≤ σ) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h.trans (hσr.le.trans hjr), h⟩⟩
      rw [hf1]
      -- the induction hypothesis below `σ`
      have hlt : (Finset.univ.filter (fun i => y i ≤ σ)).card <
          (Finset.univ.filter (fun i => y i ≤ r)).card := by
        refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.trans (hσr.le.trans hjr)
        · have := Finset.mem_filter.1 (hsub hj)
          exact absurd this.2 (not_le.2 hσr)
      have h1 := ih σ hσ0 (by omega)
      -- the block `(σ, r']`
      set S2 := (Finset.univ.filter (fun i => y i ≤ r)).filter (fun i => ¬ y i ≤ σ) with hS2
      have hS2c : ∀ i ∈ S2, D (y i) = c := by
        intro i hi
        simp only [hS2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt' : D (y i) < a :=
          (grenanderEstimator_lt_iff y ha0 (hy i)).2 (not_le.1 hi.2)
        refine le_antisymm (hva i hlt') ?_
        exact antitoneOn_grenanderEstimator y (hy i) (hy j) ((hmemr i).1 hi.1)
      have h2 : ∑ i ∈ S2, (D (y i))⁻¹ = S2.card * c⁻¹ := by
        rw [Finset.sum_congr rfl fun i hi => by rw [hS2c i hi], Finset.sum_const, nsmul_eq_mul]
      have hcard : (S2.card : ℝ) ≤ n * (a * (r' - σ)) := by
        have hspec := (lastSwitchingArgmax_spec y ha0).1 r' (hy j).le
        have h3 : (S2.card : ℝ) ≤ ∑ i, (halfLine r' (y i) - halfLine σ (y i)) := by
          calc (S2.card : ℝ) = ∑ i ∈ S2, (halfLine r' (y i) - halfLine σ (y i)) := by
                rw [Finset.card_eq_sum_ones, Nat.cast_sum]
                refine Finset.sum_congr rfl fun i hi => ?_
                simp only [hS2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                rw [halfLine_of_le' ((hmemr i).1 hi.1), halfLine_of_lt' (not_le.1 hi.2)]
                norm_num
            _ ≤ ∑ i, (halfLine r' (y i) - halfLine σ (y i)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
                  sub_nonneg.2 (halfLine_mono' hσr.le _)
        rw [Finset.sum_sub_distrib] at h3
        have h4 : (n : ℝ)⁻¹ * ∑ i, halfLine r' (y i) - (n : ℝ)⁻¹ * ∑ i, halfLine σ (y i) ≤
            a * (r' - σ) := by linarith
        rw [← mul_sub, inv_mul_le_iff₀ hn] at h4
        linarith
      rw [h2]
      have hσr' : σ ≤ r' := hσr.le
      rcases hc0.eq_or_lt with hc00 | hcpos
      · rw [← hc00, inv_zero, mul_zero, add_zero]
        have : 0 ≤ (n : ℝ) * (max 0 (a * 0⁻¹ - 1) * r') :=
          mul_nonneg hn.le (mul_nonneg (le_max_left _ _) (hy j).le)
        nlinarith
      · have hk : S2.card * c⁻¹ ≤ n * (a * (r' - σ)) * c⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (inv_nonneg.2 hcpos.le)
        have hac : 1 ≤ a * c⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hcpos]; linarith
        have he : n * (a * (r' - σ)) * c⁻¹ = n * (r' - σ) + n * ((a * c⁻¹ - 1) * (r' - σ)) := by
          ring
        have hm : (a * c⁻¹ - 1) * (r' - σ) ≤ max 0 (a * c⁻¹ - 1) * r' := by
          rw [max_eq_right (by linarith)]
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have := mul_le_mul_of_nonneg_left hm hn.le
        nlinarith
    have hlim : Tendsto (fun a => (n : ℝ) * r' + n * (max 0 (a * c⁻¹ - 1) * r')) (𝓝[>] c)
        (𝓝 (n * r')) := by
      have hcont : Continuous fun a : ℝ => (n : ℝ) * r' + n * (max 0 (a * c⁻¹ - 1) * r') := by
        fun_prop
      have h := (hcont.tendsto c).mono_left (nhdsWithin_le_nhds (s := Ioi c))
      have hval : max 0 (c * c⁻¹ - 1) = 0 := by
        rcases hc0.eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · rw [mul_inv_cancel₀ hpos.ne']; simp
      rwa [hval, zero_mul, mul_zero, add_zero] at h
    have := ge_of_tendsto hlim hbound
    nlinarith [mul_le_mul_of_nonneg_left hjr hn.le]


/-- **The likelihood-equation inequality**: if all observations are positive and `f ≥ 0` is
nonincreasing on `(0, ∞)` with `∫_{(0,∞)} f ≤ 1`, then `∑ᵢ f(yᵢ)/f̂ₙ(yᵢ) ≤ n`. The proof is a
layer-cake argument: each level set `{f > s}` is an interval `(0, r]` or `(0, r)`, and
`sum_inv_grenanderEstimator_le` bounds the observations in it. -/
theorem sum_mul_inv_grenanderEstimator_le (hy : ∀ i, 0 < y i) {f : ℝ → ℝ}
    (hf0 : ∀ u, 0 < u → 0 ≤ f u) (hf : AntitoneOn f (Ioi 0))
    (hint : ∫⁻ u in Ioi 0, ENNReal.ofReal (f u) ≤ 1) :
    ∑ i, f (y i) * (grenanderEstimator y (y i))⁻¹ ≤ n := by
  classical
  set D := grenanderEstimator y with hD
  set g : Fin n → ℝ := fun i => (D (y i))⁻¹ with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i => inv_nonneg.2 (grenanderEstimator_nonneg y (hy i))
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  have hlayer : ∀ c : ℝ, 0 ≤ c →
      ENNReal.ofReal c = ∫⁻ s, (Iio c).indicator (1 : ℝ → ℝ≥0∞) s ∂μ := by
    intro c hc
    rw [lintegral_indicator_one measurableSet_Iio, hμ, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      ∑ i, ENNReal.ofReal (g i) * (Iio (f (y i))).indicator (1 : ℝ → ℝ≥0∞) s ≤
        n * μ {u | s < f u} := by
    intro s _
    set J := Finset.univ.filter (fun i => s < f (y i)) with hJ
    have hsumJ : ∑ i, ENNReal.ofReal (g i) * (Iio (f (y i))).indicator (1 : ℝ → ℝ≥0∞) s =
        ∑ i ∈ J, ENNReal.ofReal (g i) := by
      rw [hJ, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : s < f (y i)
      · simp [h]
      · simp [h]
    rw [hsumJ]
    rcases J.eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty]; exact bot_le
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image J y hne
    have hjs : s < f (y j) := (Finset.mem_filter.1 hj).2
    have h1 : ∑ i ∈ J, ENNReal.ofReal (g i) = ENNReal.ofReal (∑ i ∈ J, g i) :=
      (ENNReal.ofReal_sum_of_nonneg fun i _ => hg0 i).symm
    have h2 : ∑ i ∈ J, g i ≤ ∑ i ∈ Finset.univ.filter (fun i => y i ≤ y j), g i :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hjmax i hi⟩) (fun i _ _ => hg0 i)
    have h3 := sum_inv_grenanderEstimator_le y hy (hy j).le
    have h4 : ENNReal.ofReal (y j) ≤ μ {u | s < f u} := by
      calc ENNReal.ofReal (y j) = μ (Ioc 0 (y j)) := by
            rw [hμ, Measure.restrict_apply measurableSet_Ioc,
              inter_eq_left.2 Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
        _ ≤ μ {u | s < f u} := measure_mono fun u hu => hjs.trans_le (hf hu.1 (hy j) hu.2)
    rw [h1]
    calc ENNReal.ofReal (∑ i ∈ J, g i) ≤ ENNReal.ofReal (n * y j) :=
          ENNReal.ofReal_le_ofReal (h2.trans h3)
      _ = n * ENNReal.ofReal (y j) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
      _ ≤ n * μ {u | s < f u} := by gcongr
  have hmain : ENNReal.ofReal (∑ i, f (y i) * g i) ≤ n := by
    calc ENNReal.ofReal (∑ i, f (y i) * g i)
        = ∑ i, ENNReal.ofReal (g i) * ENNReal.ofReal (f (y i)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hf0 _ (hy i)) (hg0 i)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm, ENNReal.ofReal_mul (hg0 i)]
      _ = ∑ i, ∫⁻ s, ENNReal.ofReal (g i) * (Iio (f (y i))).indicator (1 : ℝ → ℝ≥0∞) s ∂μ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hlayer _ (hf0 _ (hy i)), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ s, ∑ i, ENNReal.ofReal (g i) * (Iio (f (y i))).indicator (1 : ℝ → ℝ≥0∞) s ∂μ := by
          rw [lintegral_finsetSum]
          intro i _
          exact (measurable_const.indicator measurableSet_Iio).const_mul _
      _ ≤ ∫⁻ s in Ioi 0, n * μ {u | s < f u} := by
          rw [hμ]; exact setLIntegral_mono' measurableSet_Ioi hpt
      _ = n * ∫⁻ u, ENNReal.ofReal (f u) ∂μ := by
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n),
            lintegral_eq_lintegral_meas_lt μ
              (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => hf0 u hu)
              (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hf)]
      _ ≤ n * 1 := by gcongr
      _ = n := mul_one _
  rw [← ENNReal.ofReal_natCast] at hmain
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)).1 hmain

/-- The ratios `zᵢ = f(yᵢ)/f̂ₙ(yᵢ)` of a competitor: `∏ zᵢ ≤ exp(∑ (zᵢ − 1)) ≤ 1`. -/
private theorem prod_ratio_le_one (hy : ∀ i, 0 < y i) {f : ℝ → ℝ}
    (hf0 : ∀ u, 0 < u → 0 ≤ f u) (hf : AntitoneOn f (Ioi 0))
    (hint : ∫⁻ u in Ioi 0, ENNReal.ofReal (f u) ≤ 1) :
    ∏ i, f (y i) * (grenanderEstimator y (y i))⁻¹ ≤
      Real.exp (∑ i, (f (y i) * (grenanderEstimator y (y i))⁻¹ - 1)) ∧
    Real.exp (∑ i, (f (y i) * (grenanderEstimator y (y i))⁻¹ - 1)) ≤ 1 := by
  have hz0 : ∀ i, 0 ≤ f (y i) * (grenanderEstimator y (y i))⁻¹ := fun i =>
    mul_nonneg (hf0 _ (hy i)) (inv_nonneg.2 (grenanderEstimator_nonneg y (hy i)))
  have hsum := sum_mul_inv_grenanderEstimator_le y hy hf0 hf hint
  refine ⟨?_, ?_⟩
  · rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => hz0 i) fun i _ => by
      linarith [Real.add_one_le_exp (f (y i) * (grenanderEstimator y (y i))⁻¹ - 1)]
  · rw [Real.exp_le_one_iff, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith

/-- The Grenander estimator is positive at every observation, if all observations are
positive. -/
theorem grenanderEstimator_pos_of_mem (hy : ∀ i, 0 < y i) (i : Fin n) :
    0 < grenanderEstimator y (y i) := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ y ⟨i, Finset.mem_univ i⟩
  exact grenanderEstimator_pos y hy (fun j => hi₀ j (Finset.mem_univ _)) (hy i)
    (hi₀ i (Finset.mem_univ _))

/-- **The Grenander estimator maximizes the likelihood**: if all observations are positive and
`f ≥ 0` is nonincreasing on `(0, ∞)` with `∫_{(0,∞)} f ≤ 1`, then
`∏ᵢ f(yᵢ) ≤ ∏ᵢ f̂ₙ(yᵢ)`. -/
theorem prod_le_prod_grenanderEstimator (hy : ∀ i, 0 < y i) {f : ℝ → ℝ}
    (hf0 : ∀ u, 0 < u → 0 ≤ f u) (hf : AntitoneOn f (Ioi 0))
    (hint : ∫⁻ u in Ioi 0, ENNReal.ofReal (f u) ≤ 1) :
    ∏ i, f (y i) ≤ ∏ i, grenanderEstimator y (y i) := by
  have hDpos := grenanderEstimator_pos_of_mem y hy
  obtain ⟨h1, h2⟩ := prod_ratio_le_one y hy hf0 hf hint
  have he : ∏ i, f (y i) =
      (∏ i, f (y i) * (grenanderEstimator y (y i))⁻¹) * ∏ i, grenanderEstimator y (y i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [inv_mul_cancel_right₀ (hDpos i).ne']
  have hD : 0 ≤ ∏ i, grenanderEstimator y (y i) := Finset.prod_nonneg fun i _ => (hDpos i).le
  rw [he]
  nlinarith

/-- **Uniqueness at the observations**: a competitor `f` as in `prod_le_prod_grenanderEstimator`
with the same likelihood agrees with the Grenander estimator at every observation. -/
theorem eq_grenanderEstimator_of_prod_eq (hy : ∀ i, 0 < y i) {f : ℝ → ℝ}
    (hf0 : ∀ u, 0 < u → 0 ≤ f u) (hf : AntitoneOn f (Ioi 0))
    (hint : ∫⁻ u in Ioi 0, ENNReal.ofReal (f u) ≤ 1)
    (heq : ∏ i, f (y i) = ∏ i, grenanderEstimator y (y i)) (i : Fin n) :
    f (y i) = grenanderEstimator y (y i) := by
  have hDpos := grenanderEstimator_pos_of_mem y hy
  set z : Fin n → ℝ := fun i => f (y i) * (grenanderEstimator y (y i))⁻¹ with hz
  obtain ⟨h1, h2⟩ := prod_ratio_le_one y hy hf0 hf hint
  have hD : 0 < ∏ i, grenanderEstimator y (y i) := Finset.prod_pos fun i _ => hDpos i
  have hz1 : ∏ i, z i = 1 := by
    have he : ∏ i, f (y i) = (∏ i, z i) * ∏ i, grenanderEstimator y (y i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [hz, inv_mul_cancel_right₀ (hDpos i).ne']
    rw [heq] at he
    have := mul_right_cancel₀ hD.ne' (he.symm.trans (one_mul _).symm)
    exact this
  have hzpos : ∀ i, 0 < z i := by
    intro i
    refine lt_of_le_of_ne (mul_nonneg (hf0 _ (hy i)) (inv_nonneg.2 (hDpos i).le)) fun h0 => ?_
    have : ∏ i, z i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
    rw [hz1] at this; exact one_ne_zero this
  by_contra hne
  have hzi : z i ≠ 1 := by
    intro h1'
    apply hne
    have := (mul_inv_eq_one₀ (hDpos i).ne').1 h1'
    exact this
  have hlt : ∏ i, z i < ∏ i, Real.exp (z i - 1) :=
    Finset.prod_lt_prod₀ (fun j _ => hzpos j)
      (fun j _ => by linarith [Real.add_one_le_exp (z j - 1)])
      ⟨i, Finset.mem_univ i, by
        have := Real.add_one_lt_exp (sub_ne_zero.2 hzi)
        linarith⟩
  rw [← Real.exp_sum] at hlt
  linarith

private theorem differentiableWithinAt_Iio_lcm {C : ℝ → ℝ} (hC : ConcaveOn ℝ (Ici 0) C)
    {t : ℝ} (ht : 0 < t) : DifferentiableWithinAt ℝ C (Iio t) t := by
  have h := hC.neg.differentiableWithinAt_Iio_of_mem_interior (by rwa [interior_Ici])
  simpa using h.neg

/-- **The Grenander estimator is a probability density on `(0, ∞)`**: for a nonempty sample of
positive observations, `∫_{(0,∞)} f̂ₙ = 1`. The least concave majorant `Ĉ` of `𝔽ₙ` is continuous
on `[0, max yᵢ]` with `Ĉ(0) = 0` and `Ĉ(max yᵢ) = 1`, and `f̂ₙ` is its left derivative, `0` beyond
`max yᵢ`. -/
theorem lintegral_grenanderEstimator (hy : ∀ i, 0 < y i) (hn : 0 < n) :
    ∫⁻ u in Ioi 0, ENNReal.ofReal (grenanderEstimator y u) = 1 := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ y hne
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image Finset.univ y hne
  set m := y i₀ with hmdef
  set m₀ := y k₀ with hm₀def
  have hm0 : 0 < m₀ := hy k₀
  have hm : 0 < m := hy i₀
  set Fn : ℝ → ℝ := fun s => (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) with hFn
  set C := leastConcaveMajorant (Ici 0) Fn with hC
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hFn0 : ∀ s, 0 ≤ Fn s := fun s =>
    mul_nonneg (inv_nonneg.2 hnR.le) (Finset.sum_nonneg fun i _ => halfLine_nonneg' _ _)
  have hFn1 : ∀ s, Fn s ≤ 1 := fun s => by
    have h : ∑ i, halfLine s (y i) ≤ n := by
      calc ∑ i, halfLine s (y i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => halfLine_le_one' _ _
        _ = n := by simp
    calc Fn s ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hnR.le)
      _ = 1 := inv_mul_cancel₀ hnR.ne'
  have hFnm : ∀ s, m ≤ s → Fn s = 1 := fun s hs => by
    simp only [hFn]
    rw [Finset.sum_congr rfl fun i _ => halfLine_of_le' ((hi₀ i (Finset.mem_univ _)).trans hs)]
    simp [hnR.ne']
  have hFnlt : ∀ s, s < m₀ → Fn s = 0 := fun s hs => by
    simp only [hFn]
    rw [Finset.sum_congr rfl fun i _ =>
      halfLine_of_lt' (hs.trans_le (hk₀ i (Finset.mem_univ _)))]
    simp
  have hq1 : ∀ u ∈ Ici (0 : ℝ), Fn u ≤ ((1 : ℝ), (0 : ℝ)).1 + ((1 : ℝ), (0 : ℝ)).2 * u :=
    fun u _ => by simp only [zero_mul, add_zero]; exact hFn1 u
  have hex : ∃ q : ℝ × ℝ, ∀ u ∈ Ici (0 : ℝ), Fn u ≤ q.1 + q.2 * u := ⟨_, hq1⟩
  have hconc : ConcaveOn ℝ (Ici 0) C := concaveOn_leastConcaveMajorant (convex_Ici 0) hex
  have hCge : ∀ u, 0 ≤ u → Fn u ≤ C u := fun u hu => le_leastConcaveMajorant hex hu
  have hCle1 : ∀ u, 0 ≤ u → C u ≤ 1 := fun u hu => by
    have := leastConcaveMajorant_le (S := Ici 0) (F := Fn) hu hq1
    simpa using this
  have hqlin : ∀ u ∈ Ici (0 : ℝ), Fn u ≤ ((0 : ℝ), 1 / m₀).1 + ((0 : ℝ), 1 / m₀).2 * u := by
    intro u hu
    simp only [zero_add]
    rcases lt_or_ge u m₀ with h | h
    · rw [hFnlt u h]; exact mul_nonneg (by positivity) hu
    · have h1 : 1 ≤ 1 / m₀ * u := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm0]; linarith
      linarith [hFn1 u]
  have hCle : ∀ u, 0 ≤ u → C u ≤ 1 / m₀ * u := fun u hu => by
    have := leastConcaveMajorant_le (S := Ici 0) (F := Fn) hu hqlin
    simpa using this
  have hC0 : C 0 = 0 :=
    le_antisymm (by simpa using hCle 0 le_rfl) ((hFn0 0).trans (hCge 0 le_rfl))
  have hCm : ∀ t, m ≤ t → C t = 1 := fun t ht =>
    le_antisymm (hCle1 t (hm.le.trans ht)) (by rw [← hFnm t ht]; exact hCge t (hm.le.trans ht))
  have hdiff : ∀ t, 0 < t → DifferentiableWithinAt ℝ C (Iio t) t := fun t ht =>
    differentiableWithinAt_Iio_lcm hconc ht
  have hDdef : ∀ t, grenanderEstimator y t = derivWithin C (Iio t) t := fun t => rfl
  have hDle : ∀ t, 0 < t → grenanderEstimator y t ≤ 1 / m₀ := fun t ht => by
    rw [hDdef]
    have h := hconc.leftDeriv_le_slope (show (0 : ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl)
      (show t ∈ Ici 0 from ht.le) ht (hdiff t ht)
    rw [slope_def_field, hC0, sub_zero, sub_zero] at h
    refine h.trans ?_
    rw [div_le_iff₀ ht]
    have := hCle t ht.le
    linarith
  have hD0 : ∀ t, m < t → grenanderEstimator y t = 0 := fun t ht => by
    refine le_antisymm ?_ (grenanderEstimator_nonneg y (hm.trans ht))
    rw [hDdef]
    have h := hconc.leftDeriv_le_slope (show m ∈ Ici 0 from hm.le)
      (show t ∈ Ici 0 from (hm.trans ht).le) ht (hdiff t (hm.trans ht))
    rw [slope_def_field, hCm t ht.le, hCm m le_rfl, sub_self, zero_div] at h
    exact h
  -- continuity of `C` on `[0, m]`
  have hcont : ContinuousOn C (Icc 0 m) := by
    intro u hu
    rcases hu.1.eq_or_lt with h0 | hpos
    · subst h0
      rw [ContinuousWithinAt, hC0]
      have hup : Tendsto (fun u : ℝ => 1 / m₀ * u) (𝓝[Icc 0 m] 0) (𝓝 0) := by
        have hc : Continuous fun u : ℝ => 1 / m₀ * u := by fun_prop
        have := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Icc 0 m))
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact (hFn0 u).trans (hCge u hu.1)
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact hCle u hu.1
    · have hint : u ∈ interior (Ici (0 : ℝ)) := by rwa [interior_Ici]
      exact (hconc.continuousOn_interior.continuousAt
        (isOpen_interior.mem_nhds hint)).continuousWithinAt
  -- integrability
  have hDint : IntegrableOn (grenanderEstimator y) (Ioc 0 m) := by
    refine Integrable.mono' (integrable_const (1 / m₀)) ?_ ?_
    · exact (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
        ((antitoneOn_grenanderEstimator y).mono Ioc_subset_Ioi_self)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (grenanderEstimator_nonneg y hu.1)]
      exact hDle u hu.1
  -- the fundamental theorem of calculus, through the reflection `x ↦ C(−x)`
  have hFTC : ∫ u in (0 : ℝ)..m, grenanderEstimator y u = 1 := by
    have hII : IntervalIntegrable (grenanderEstimator y) volume 0 m :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hm.le).2 hDint
    have hII' : IntervalIntegrable (fun x => -grenanderEstimator y (-x)) volume (-m) 0 := by
      have h := (IntervalIntegrable.iff_comp_neg (a := 0) (b := m)
        (f := grenanderEstimator y)).1 hII
      have h2 := h.symm.neg
      rw [neg_zero] at h2
      exact h2
    have hderiv : ∀ x ∈ Ioo (-m) 0,
        HasDerivWithinAt (fun x => C (-x)) (-grenanderEstimator y (-x)) (Ioi x) x := by
      intro x hx
      have ht : 0 < -x := neg_pos.2 hx.2
      have h1 : HasDerivWithinAt C (grenanderEstimator y (-x)) (Iio (-x)) (-x) :=
        (hdiff (-x) ht).hasDerivWithinAt
      have h2 : HasDerivWithinAt (fun x : ℝ => -x) (-1) (Ioi x) x :=
        (hasDerivAt_neg x).hasDerivWithinAt
      have h3 := h1.comp x h2 (fun u hu => mem_Iio.2 (neg_lt_neg hu))
      exact h3.congr_deriv (by ring)
    have hcont' : ContinuousOn (fun x => C (-x)) (Icc (-m) 0) :=
      hcont.comp continuous_neg.continuousOn fun u hu =>
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (by linarith : -m ≤ 0) hcont' hderiv hII'
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg] at h
    simp only [neg_zero, neg_neg] at h
    rw [hC0, hCm m le_rfl] at h
    linarith
  rw [← Ioc_union_Ioi_eq_Ioi hm.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have h2 : ∫⁻ u in Ioi m, ENNReal.ofReal (grenanderEstimator y u) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)
      (fun u hu => by simp [hD0 u hu])]
    simp
  have h1 : ∫⁻ u in Ioc 0 m, ENNReal.ofReal (grenanderEstimator y u) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hDint ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun u hu => grenanderEstimator_nonneg y hu.1)),
      ← intervalIntegral.integral_of_le hm.le, hFTC, ENNReal.ofReal_one]
  rw [h1, h2, add_zero]

/-- **The Grenander estimator is the maximum likelihood estimator of a nonincreasing density**
(van der Vaart and Wellner (2023), Example 3.2.14, p. 403). For a nonempty sample of positive
observations `y₁, …, yₙ`, the Grenander estimator `f̂ₙ` (the left derivative of the least concave
majorant of `𝔽ₙ` on `[0, ∞)`) is a nonnegative function, nonincreasing on `(0, ∞)`, with
`∫_{(0,∞)} f̂ₙ = 1`; and every nonnegative `f`, nonincreasing on `(0, ∞)` with
`∫_{(0,∞)} f ≤ 1`, has likelihood `∏ᵢ f(yᵢ) ≤ ∏ᵢ f̂ₙ(yᵢ)`. Equality forces `f(yᵢ) = f̂ₙ(yᵢ)` for
every `i` (`eq_grenanderEstimator_of_prod_eq`). -/
theorem grenanderEstimator_isMLE (hy : ∀ i, 0 < y i) (hn : 0 < n) :
    (∀ u, 0 < u → 0 ≤ grenanderEstimator y u) ∧ AntitoneOn (grenanderEstimator y) (Ioi 0) ∧
    ∫⁻ u in Ioi 0, ENNReal.ofReal (grenanderEstimator y u) = 1 ∧
    ∀ f : ℝ → ℝ, (∀ u, 0 < u → 0 ≤ f u) → AntitoneOn f (Ioi 0) →
      ∫⁻ u in Ioi 0, ENNReal.ofReal (f u) ≤ 1 →
        ∏ i, f (y i) ≤ ∏ i, grenanderEstimator y (y i) :=
  ⟨fun _ hu => grenanderEstimator_nonneg y hu, antitoneOn_grenanderEstimator y,
    lintegral_grenanderEstimator y hy hn,
    fun _ hf0 hf hint => prod_le_prod_grenanderEstimator y hy hf0 hf hint⟩

/-- **Non-vacuity of `grenanderEstimator_isMLE`**: for the sample `(1, 2)` the conclusions hold,
and the uniform density on `(0, 2]` is an admissible competitor, so its likelihood `1/4` is at
most that of the Grenander estimator. -/
theorem grenanderEstimator_isMLE_example :
    (∫⁻ u in Ioi 0, ENNReal.ofReal (grenanderEstimator ![(1 : ℝ), 2] u) = 1) ∧
    (1 / 4 : ℝ) ≤ ∏ i, grenanderEstimator ![(1 : ℝ), 2] (![(1 : ℝ), 2] i) := by
  have hy : ∀ i, 0 < ![(1 : ℝ), 2] i := fun i => by fin_cases i <;> norm_num
  obtain ⟨-, -, h1, h2⟩ := grenanderEstimator_isMLE ![(1 : ℝ), 2] hy (by norm_num)
  refine ⟨h1, ?_⟩
  set f : ℝ → ℝ := (Ioc 0 2).indicator fun _ => (1 / 2 : ℝ) with hf
  have hf0 : ∀ u, 0 < u → 0 ≤ f u := fun u _ =>
    indicator_nonneg (fun _ _ => by norm_num) _
  have hfa : AntitoneOn f (Ioi 0) := by
    intro a ha b _ hab
    by_cases hb : b ∈ Ioc (0 : ℝ) 2
    · have ha' : a ∈ Ioc (0 : ℝ) 2 := ⟨ha, hab.trans hb.2⟩
      simp [hf, indicator_of_mem hb, indicator_of_mem ha']
    · rw [hf, indicator_of_notMem hb]
      exact hf0 a ha
  have hfint : ∫⁻ u in Ioi 0, ENNReal.ofReal (f u) ≤ 1 := by
    have e : (fun u => ENNReal.ofReal (f u)) =
        (Ioc 0 2).indicator fun _ => ENNReal.ofReal (1 / 2) := by
      ext u
      by_cases hu : u ∈ Ioc (0 : ℝ) 2 <;> simp [hf, hu]
    rw [e, lintegral_indicator measurableSet_Ioc, setLIntegral_const,
      Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
      Real.volume_Ioc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h := h2 f hf0 hfa hfint
  have hv : ∏ i, f (![(1 : ℝ), 2] i) = 1 / 4 := by
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hf]
    rw [indicator_of_mem (show (1 : ℝ) ∈ Ioc 0 2 by norm_num),
      indicator_of_mem (show (2 : ℝ) ∈ Ioc 0 2 by norm_num)]
    norm_num
  rw [hv] at h
  exact h

end MonotoneDensity

end EmpiricalProcess
