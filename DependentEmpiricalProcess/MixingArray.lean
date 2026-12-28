/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BetaNormAdd

/-!
# Envelopes for triangular arrays under mixing

* `IsUniformEnvelope`: the condition of Doukhan, Massart, and Rio on the envelope of a class, uniformly over the
  distributions of the rows of a triangular array.
* `isUniformEnvelope_of_betaNormSq_ne_top`: one distribution, under the condition for the central limit theorem.
* `isUniformEnvelope_of_bounded`: bounded envelopes, under summable mixing coefficients.
* `isUniformEnvelope_of_moment`: envelopes with bounded moments of order `p > 2`.
* `IsUniformEnvelope.exists_blockLength`: block lengths for which both the mixing coefficients and the envelope are
  negligible.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology StrongMixing LongRunVariance
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {𝒳 ι : Type*} [MeasurableSpace 𝒳] {P : ι → Measure 𝒳} {b : ℕ → ℝ} {F : 𝒳 → ℝ}

/-- The function `F` satisfies the condition of Doukhan, Massart, and Rio (1994) for the mixing rate `b` uniformly over
the distributions `P i`: the integrals over `(0, b k)` of the squared quantile functions of `F` are dominated by a
summable sequence, the same for all `i`, and the squares of `F` are uniformly integrable. -/
structure IsUniformEnvelope (P : ι → Measure 𝒳) (b : ℕ → ℝ) (F : 𝒳 → ℝ) : Prop where
  measurable : Measurable F
  nonneg : ∀ x, 0 ≤ F x
  dominated : ∃ g : ℕ → ℝ, (∀ k, 0 ≤ g k) ∧ Summable g ∧
    ∀ i k, ∫⁻ u in Ioo 0 (b k), normQuantile (P i) F u ^ 2 ≤ ENNReal.ofReal (g k)
  small : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∫⁻ u in Ioo 0 δ, normQuantile (P i) F u ^ 2 ≤ ENNReal.ofReal ε

theorem setLIntegral_betaLength_mul_eq (Q : Measure 𝒳) (h : 𝒳 → ℝ) (b : ℕ → ℝ) (s : ℝ) :
    ∫⁻ u in Ioo 0 s, betaLength b u * normQuantile Q h u ^ 2 =
      (∫⁻ u in Ioo 0 s, normQuantile Q h u ^ 2) + ∑' k, ∫⁻ u in Ioo 0 (min s (b (k + 1))), normQuantile Q h u ^ 2 := by
  have hQ : Measurable fun u => normQuantile Q h u ^ 2 := (measurable_tailQuantile _ _).pow_const 2
  have hI : ∀ k, Measurable ((Iio (b (k + 1))).indicator fun u => normQuantile Q h u ^ 2) := fun k =>
    hQ.indicator measurableSet_Iio
  have e : ∀ u, betaLength b u * normQuantile Q h u ^ 2 = normQuantile Q h u ^ 2 +
      ∑' k, (Iio (b (k + 1))).indicator (fun u => normQuantile Q h u ^ 2) u := fun u => by
    rw [betaLength, mixingLength, add_mul, one_mul, ← ENNReal.tsum_mul_right]
    refine congrArg (_ + ·) (tsum_congr fun k => ?_)
    by_cases hu : u < b (k + 1)
    · rw [indicator_of_mem (show u ∈ Iio (b (k + 1)) from hu)]
      rw [indicator_of_mem (by simpa [mul_div_cancel₀] using hu)]; simp
    · rw [indicator_of_notMem (show u ∉ Iio (b (k + 1)) from hu)]
      rw [indicator_of_notMem (by simpa [mul_div_cancel₀] using hu)]; simp
  simp_rw [e]
  rw [lintegral_add_left hQ, lintegral_tsum (f := fun k u => (Iio (b (k + 1))).indicator (fun u => normQuantile Q h u ^ 2) u)
    fun k => (hI k).aemeasurable]
  refine congrArg (_ + ·) (tsum_congr fun k => ?_)
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  congr 2
  ext u; simp only [mem_inter_iff, mem_Iio, mem_Ioo, lt_min_iff]; tauto

namespace IsUniformEnvelope

/-- The second moments are bounded. -/
theorem second_moment [∀ i, IsProbabilityMeasure (P i)] (hF : IsUniformEnvelope P b F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∫⁻ x, ‖F x‖ₑ ^ 2 ∂P i ≤ ENNReal.ofReal C := by
  obtain ⟨δ, hδ, h⟩ := hF.small 1 one_pos
  set d := min δ 1 with hd
  have hd0 : 0 < d := lt_min hδ one_pos
  have h' : ∀ i, ∫⁻ u in Ioo 0 d, normQuantile (P i) F u ^ 2 ≤ ENNReal.ofReal 1 := fun i =>
    (lintegral_mono_set (Ioo_subset_Ioo le_rfl (min_le_left _ _))).trans (h i)
  refine ⟨1 + 1 / d, by positivity, fun i => ?_⟩
  have h1 : normQuantile (P i) F d ^ 2 ≤ ENNReal.ofReal (1 / d) := by
    have h2 : normQuantile (P i) F d ^ 2 * ENNReal.ofReal d ≤ ENNReal.ofReal 1 := by
      refine le_trans ?_ (h' i)
      rw [← sub_zero d, ← Real.volume_Ioo, ← setLIntegral_const, sub_zero]
      exact setLIntegral_mono' measurableSet_Ioo fun u hu => pow_le_pow_left (tailQuantile_antitone _ _ hu.2.le) 2
    rw [ENNReal.ofReal_div_of_pos hd0]
    exact (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hd0).ne') (.inl ENNReal.ofReal_ne_top)).2 h2
  rw [← lintegral_normQuantile_sq hF.measurable]
  have h3 : Ioo (0 : ℝ) 1 ⊆ Ioo 0 d ∪ Ico d 1 := fun u hu => (lt_or_ge u d).elim (fun h => .inl ⟨hu.1, h⟩) fun h => .inr ⟨h, hu.2⟩
  refine (lintegral_mono_set h3).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [ENNReal.ofReal_add zero_le_one (by positivity)]
  refine add_le_add (h' i) ?_
  calc ∫⁻ u in Ico d 1, normQuantile (P i) F u ^ 2 ≤ ∫⁻ _ in Ico d 1, ENNReal.ofReal (1 / d) :=
        setLIntegral_mono' measurableSet_Ico fun u hu => (pow_le_pow_left (tailQuantile_antitone _ _ hu.1) 2).trans h1
    _ ≤ ENNReal.ofReal (1 / d) := by
        rw [setLIntegral_const, Real.volume_Ico]
        exact mul_le_of_le_one_right (by positivity) (ENNReal.ofReal_le_one.2 (by linarith))

theorem exists_forall_betaNormSq_le [∀ i, IsProbabilityMeasure (P i)] (hF : IsUniformEnvelope P b F) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, betaNormSq (P i) b F ≤ ENNReal.ofReal C := by
  obtain ⟨g, hg0, hg, hgle⟩ := hF.dominated
  obtain ⟨C, hC0, hC⟩ := hF.second_moment
  have hS : 0 ≤ ∑' k, g (k + 1) := tsum_nonneg fun _ => hg0 _
  refine ⟨C + ∑' k, g (k + 1) + 1, by positivity, fun i => ?_⟩
  rw [betaNormSq_eq hF.measurable]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  rw [ENNReal.ofReal_add hC0 hS, ENNReal.ofReal_tsum_of_nonneg (fun _ => hg0 _) ((summable_nat_add_iff 1).2 hg)]
  exact add_le_add (hC i) (tsum_le_tsum fun k => hgle i (k + 1))

/-- The integrals near zero of the squared quantile functions, weighted by the length of the blocks, are uniformly
small. -/
theorem exists_small (hF : IsUniformEnvelope P b F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∫⁻ u in Ioo 0 δ, betaLength b u * normQuantile (P i) F u ^ 2 ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hg0, hg, hgle⟩ := hF.dominated
  obtain ⟨K, hK⟩ := ((tendsto_order.1 (tendsto_sum_nat_add g)).2 (ε / 2) (by positivity)).exists
  have hgK : Summable fun k => g (k + K) := (summable_nat_add_iff K).2 hg
  obtain ⟨δ, hδ, h⟩ := hF.small (ε / (2 * (K + 1))) (by positivity)
  refine ⟨δ, hδ, fun i => ?_⟩
  rw [setLIntegral_betaLength_mul_eq]
  have hle : ∀ s, ∫⁻ u in Ioo 0 (min δ s), normQuantile (P i) F u ^ 2 ≤ ENNReal.ofReal (ε / (2 * (K + 1))) := fun s =>
    (lintegral_mono_set (Ioo_subset_Ioo le_rfl (min_le_left _ _))).trans (h i)
  have h1 : ∑' k, ∫⁻ u in Ioo 0 (min δ (b (k + 1))), normQuantile (P i) F u ^ 2 ≤
      K * ENNReal.ofReal (ε / (2 * (K + 1))) + ENNReal.ofReal (ε / 2) := by
    have hsplit : ∀ f : ℕ → ℝ≥0∞, ∑ k ∈ Finset.range K, f k + ∑' k, f (k + K) = ∑' k, f k := fun f =>
      CompleteLattice.summable.sum_add_tsum_nat_add'
    rw [← hsplit]
    refine add_le_add ((Finset.sum_le_sum fun k _ => hle _).trans (by simp)) ?_
    calc ∑' k, ∫⁻ u in Ioo 0 (min δ (b (k + K + 1))), normQuantile (P i) F u ^ 2
        ≤ ∑' k, ENNReal.ofReal (g (k + 1 + K)) := tsum_le_tsum fun k => by
          rw [show k + 1 + K = k + K + 1 by ring]
          exact (lintegral_mono_set (Ioo_subset_Ioo le_rfl (min_le_right _ _))).trans (hgle i _)
      _ ≤ ∑' k, ENNReal.ofReal (g (k + K)) :=
          tsum_comp_le_tsum_of_injective (add_left_injective 1) fun k => ENNReal.ofReal (g (k + K))
      _ = ENNReal.ofReal (∑' k, g (k + K)) := (ENNReal.ofReal_tsum_of_nonneg (fun _ => hg0 _) hgK).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hK.le
  refine (add_le_add (h i) h1).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; field_simp; ring

/-- **Block lengths.** For all large `n` there is a block length `q ≤ n` such that `n b(q) / q` is small, and the
envelope above the level `ε √n / q` has a mean of smaller order than `n ^ (-1/2)`. -/
theorem exists_blockLength [∀ i, IsProbabilityMeasure (P i)] (hF : IsUniformEnvelope P b F) (hb : Antitone b)
    (hb0 : Tendsto b atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ i, ∃ q : ℕ, 0 < q ∧ q ≤ n ∧ n * b q ≤ ε * q ∧
      ENNReal.ofReal √n * ∫⁻ x in {x | ε * √n / q < F x}, ENNReal.ofReal (F x) ∂P i ≤ ENNReal.ofReal ε := by
  classical
  set τ := min (ε ^ 3 / 4) (ε ^ 2) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
  obtain ⟨δ, hδ, hsmall⟩ := hF.exists_small hτ0
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hb0.eventually (gt_mem_nhds (lt_min hε hδ)))
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((R + 1) * ε / (2 * δ))
  refine ⟨max (max R n₁) 1, by simp, fun n hn i => ?_⟩
  have hnR : R ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnn₁ : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hex : ∃ q : ℕ, 0 < q ∧ n * b q ≤ ε * q := ⟨n, hn1, by
    have := (hR n hnR).trans_le (min_le_left _ _)
    nlinarith⟩
  obtain ⟨hq0, hqb⟩ := Nat.find_spec hex
  have hqmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  have hqn : Nat.find hex ≤ n := Nat.find_min' hex ⟨hn1, by
    have := (hR n hnR).trans_le (min_le_left _ _)
    nlinarith⟩
  set q := Nat.find hex
  have hq : (0 : ℝ) < q := by exact_mod_cast hq0
  refine ⟨q, hq0, hqn, hqb, ?_⟩
  set u := q * ε / (2 * n) with hu
  have hu0 : 0 < u := by positivity
  have hcase : q = 1 ∨ u ≤ b (q - 1) := by
    rcases Nat.lt_or_ge q 2 with h | h
    · left; omega
    · right
      have h1 := hqmin (q - 1) (by omega)
      rw [not_and] at h1
      have h2 := not_le.1 (h1 (by omega))
      have h3 : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub hq0]; simp
      have h4 : (2 : ℝ) ≤ q := by exact_mod_cast h
      rw [h3] at h2
      rw [hu, div_le_iff₀ (by positivity)]
      nlinarith
  have huδ : u ≤ δ := by
    rcases Nat.lt_or_ge R q with h | h
    · rcases hcase with h1 | h1
      · have : (q : ℝ) ≤ R + 1 := by rw [h1]; simp
        rw [hu, div_le_iff₀ (by positivity)]
        have h2 : (R + 1) * ε / (2 * δ) ≤ n := hn₁.trans hnn₁
        rw [div_le_iff₀ (by positivity)] at h2
        nlinarith
      · exact h1.trans ((hR _ (by omega)).le.trans (min_le_right _ _))
    · have : (q : ℝ) ≤ R + 1 := by have : (q : ℝ) ≤ R := by exact_mod_cast h
                                   linarith
      rw [hu, div_le_iff₀ (by positivity)]
      have h2 : (R + 1) * ε / (2 * δ) ≤ n := hn₁.trans hnn₁
      rw [div_le_iff₀ (by positivity)] at h2
      nlinarith
  set M := ε * √n / q with hM
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hM0 : 0 < M := by positivity
  have hT : ∫⁻ v in Ioo 0 u, betaLength b v * normQuantile (P i) F v ^ 2 ≤ ENNReal.ofReal τ :=
    (lintegral_mono_set (Ioo_subset_Ioo le_rfl huδ)).trans (hsmall i)
  have hqT : q * ∫⁻ v in Ioo 0 u, normQuantile (P i) F v ^ 2 ≤ ENNReal.ofReal τ :=
    (natCast_mul_setLIntegral_le hb hq0 hcase).trans hT
  have hset : ∀ x, ENNReal.ofReal M < ‖F x‖ₑ ↔ M < F x := fun x => by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF.nonneg x), ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM0.le]
  have hset' : {x | M < F x} = {x | ENNReal.ofReal M < ‖F x‖ₑ} := by ext x; exact (hset x).symm
  have hp : P i {x | M < F x} ≤ ENNReal.ofReal u := by
    by_contra hcon
    rw [not_le, hset', ← lt_tailQuantile_iff] at hcon
    have h1 : ENNReal.ofReal (M ^ 2 * u) ≤ ∫⁻ v in Ioo 0 u, normQuantile (P i) F v ^ 2 := by
      calc ENNReal.ofReal (M ^ 2 * u) = ∫⁻ _ in Ioo 0 u, ENNReal.ofReal M ^ 2 := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow hM0.le]
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun v hv =>
            pow_le_pow_left (hcon.le.trans (tailQuantile_antitone _ _ hv.2.le)) 2
    have h2 := (mul_le_mul_right h1 (q : ℝ≥0∞)).trans hqT
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hq.le, ENNReal.ofReal_le_ofReal_iff hτ0.le] at h2
    have h3 : (q : ℝ) * (M ^ 2 * u) = ε ^ 3 / 2 := by
      rw [hM, hu, div_pow, mul_pow, Real.sq_sqrt hn0.le]; field_simp
    have h4 : τ ≤ ε ^ 3 / 4 := min_le_left _ _
    have : 0 < ε ^ 3 := by positivity
    linarith
  have hFe : ∀ x, ENNReal.ofReal (F x) = ‖F x‖ₑ := fun x => by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF.nonneg x)]
  have h5 : ENNReal.ofReal M * ∫⁻ x in {x | M < F x}, ENNReal.ofReal (F x) ∂P i ≤
      ∫⁻ v in Ioo 0 u, normQuantile (P i) F v ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ x in {x | M < F x}, ENNReal.ofReal M * ENNReal.ofReal (F x) ∂P i
        ≤ ∫⁻ x in {x | M < F x}, ‖F x‖ₑ * ‖F x‖ₑ ∂P i :=
          setLIntegral_mono' (measurableSet_lt measurable_const hF.measurable) fun x hx => by
            rw [hFe]; exact mul_le_mul' ((hset x).2 hx).le le_rfl
      _ ≤ _ := setLIntegral_mul_le_tailQuantile hp hF.measurable.eNorm.aemeasurable hF.measurable.eNorm.aemeasurable
      _ = _ := by simp only [sq]
  have hc : √(n : ℝ) = ε⁻¹ * (q * M) := by rw [hM]; field_simp
  calc ENNReal.ofReal √n * ∫⁻ x in {x | M < F x}, ENNReal.ofReal (F x) ∂P i
      = ENNReal.ofReal ε⁻¹ * (q * (ENNReal.ofReal M * ∫⁻ x in {x | M < F x}, ENNReal.ofReal (F x) ∂P i)) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast, mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul hq.le,
          ← ENNReal.ofReal_mul (by positivity), ← hc]
    _ ≤ ENNReal.ofReal ε⁻¹ * ENNReal.ofReal τ := mul_le_mul_right ((mul_le_mul_right h5 _).trans hqT) _
    _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : τ ≤ ε ^ 2 := min_le_right _ _
        rw [inv_mul_le_iff₀ hε]; nlinarith

theorem mono {G : 𝒳 → ℝ} (hF : IsUniformEnvelope P b F) (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (h : ∀ x, G x ≤ F x) :
    IsUniformEnvelope P b G := by
  have h1 : ∀ i u, normQuantile (P i) G u ≤ normQuantile (P i) F u := fun i u => tailQuantile_mono_ae
    (.of_forall fun x => by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hG0 x), abs_of_nonneg (hF.nonneg x)]
      exact ENNReal.ofReal_le_ofReal (h x)) u
  have h2 : ∀ i s, ∫⁻ u in Ioo 0 s, normQuantile (P i) G u ^ 2 ≤ ∫⁻ u in Ioo 0 s, normQuantile (P i) F u ^ 2 := fun i s =>
    lintegral_mono fun u => pow_le_pow_left (h1 i u) 2
  obtain ⟨g, hg0, hg, hgle⟩ := hF.dominated
  refine ⟨hG, hG0, ⟨g, hg0, hg, fun i k => (h2 i _).trans (hgle i k)⟩, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := hF.small ε hε
  exact ⟨δ, hδ, fun i => (h2 i _).trans (hd i)⟩

/-- Envelopes stay envelopes under affine maps. -/
theorem mul_add [∀ i, IsProbabilityMeasure (P i)] (hF : IsUniformEnvelope P b F) (hb0 : ∀ k, 0 ≤ b k) (hb : Summable b)
    {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) : IsUniformEnvelope P b fun x => c * (F x + m) := by
  have hle : ∀ i u, normQuantile (P i) (fun x => c * (F x + m)) u ≤
      ENNReal.ofReal c * (normQuantile (P i) F u + ENNReal.ofReal m) := fun i u => by
    refine tailQuantile_le_iff.2 (le_trans (measure_mono fun x hx => ?_) (tailQuantile_le_iff.1 (le_refl (normQuantile (P i) F u))))
    change normQuantile (P i) F u < ‖F x‖ₑ
    change _ < ‖c * (F x + m)‖ₑ at hx
    have hFx := hF.nonneg x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ENNReal.ofReal_mul hc, ENNReal.ofReal_add hFx hm] at hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hFx]
    by_contra hcon
    exact absurd hx (not_lt.2 (mul_le_mul_right (add_le_add (not_lt.1 hcon) le_rfl) _))
  have hsq : ∀ x y : ℝ≥0∞, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y => by
    calc (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring
      _ ≤ x ^ 2 + (x ^ 2 + y ^ 2) + y ^ 2 := by gcongr; exact two_mul_le_sq_add_sq x y
      _ = _ := by ring
  have h2 : ∀ i s, ∫⁻ u in Ioo 0 s, normQuantile (P i) (fun x => c * (F x + m)) u ^ 2 ≤
      ENNReal.ofReal (2 * c ^ 2) * ((∫⁻ u in Ioo 0 s, normQuantile (P i) F u ^ 2) + ENNReal.ofReal (m ^ 2 * s)) := fun i s => by
    calc ∫⁻ u in Ioo 0 s, normQuantile (P i) (fun x => c * (F x + m)) u ^ 2
        ≤ ∫⁻ u in Ioo 0 s, ENNReal.ofReal (2 * c ^ 2) * (normQuantile (P i) F u ^ 2 + ENNReal.ofReal (m ^ 2)) := by
          refine lintegral_mono fun u => (pow_le_pow_left (hle i u) 2).trans ?_
          rw [mul_pow, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow hc, ENNReal.ofReal_pow hm, ENNReal.ofReal_ofNat,
            mul_comm (2 : ℝ≥0∞), mul_assoc]
          exact mul_le_mul_right (hsq _ _) _
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const, setLIntegral_const,
            Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul (sq_nonneg m)]
  obtain ⟨g, hg0, hg, hgle⟩ := hF.dominated
  have hbd : ∀ i s r, ∫⁻ u in Ioo 0 s, normQuantile (P i) F u ^ 2 ≤ ENNReal.ofReal r → 0 ≤ r → 0 ≤ s →
      ∫⁻ u in Ioo 0 s, normQuantile (P i) (fun x => c * (F x + m)) u ^ 2 ≤ ENNReal.ofReal (2 * c ^ 2 * (r + m ^ 2 * s)) :=
    fun i s r h hr hs => by
      refine (h2 i s).trans ?_
      rw [ENNReal.ofReal_mul (q := r + m ^ 2 * s) (by positivity), ENNReal.ofReal_add hr (by positivity)]
      gcongr
  have hmeas : Measurable fun x => c * (F x + m) := (hF.measurable.add_const m).const_mul c
  refine ⟨hmeas, fun x => mul_nonneg hc (add_nonneg (hF.nonneg x) hm),
    ⟨fun k => 2 * c ^ 2 * (g k + m ^ 2 * b k), fun k => by have := hg0 k; have := hb0 k; positivity,
      (hg.add (hb.mul_left _)).mul_left _, fun i k => hbd i _ _ (hgle i k) (hg0 k) (hb0 k)⟩, fun ε hε => ?_⟩
  · obtain ⟨δ, hδ, hd⟩ := hF.small (ε / (4 * c ^ 2 + 1)) (by positivity)
    refine ⟨min δ (ε / ((4 * c ^ 2 + 1) * (m ^ 2 + 1))), lt_min hδ (by positivity), fun i => (hbd i _ (ε / (4 * c ^ 2 + 1))
      ((lintegral_mono_set (Ioo_subset_Ioo le_rfl (min_le_left _ _))).trans (hd i)) (by positivity) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
    have h3 : m ^ 2 * min δ (ε / ((4 * c ^ 2 + 1) * (m ^ 2 + 1))) ≤ ε / (4 * c ^ 2 + 1) := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg m)).trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hε (show (0 : ℝ) < 4 * c ^ 2 + 1 by positivity)]
    calc 2 * c ^ 2 * (ε / (4 * c ^ 2 + 1) + m ^ 2 * min δ (ε / ((4 * c ^ 2 + 1) * (m ^ 2 + 1))))
        ≤ 2 * c ^ 2 * (ε / (4 * c ^ 2 + 1) + ε / (4 * c ^ 2 + 1)) := by gcongr
      _ = 4 * c ^ 2 * ε / (4 * c ^ 2 + 1) := by ring
      _ ≤ ε := by rw [div_le_iff₀ (by positivity)]; nlinarith

/-- The squares of the envelope are uniformly integrable. -/
theorem exists_tail [∀ i, IsProbabilityMeasure (P i)] (hF : IsUniformEnvelope P b F) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℝ, 0 < z ∧ ∀ i, ∫⁻ x in {x | z < F x}, ‖F x‖ₑ ^ 2 ∂P i ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hd⟩ := hF.small ε hε
  obtain ⟨C, hC0, hC⟩ := hF.second_moment
  refine ⟨√((C + 1) / δ), Real.sqrt_pos.2 (by positivity), fun i => ?_⟩
  set z := √((C + 1) / δ) with hz
  have hz0 : 0 < z := Real.sqrt_pos.2 (by positivity)
  have hz2 : z ^ 2 = (C + 1) / δ := Real.sq_sqrt (by positivity)
  have h1 : P i {x | z < F x} ≤ ENNReal.ofReal δ := by
    have h2 := mul_meas_ge_le_lintegral₀ (μ := P i) (hF.measurable.eNorm.pow_const 2).aemeasurable (ENNReal.ofReal (z ^ 2))
    have h3 : P i {x | z < F x} ≤ P i {x | ENNReal.ofReal (z ^ 2) ≤ ‖F x‖ₑ ^ 2} := measure_mono fun x hx => by
      change ENNReal.ofReal (z ^ 2) ≤ ‖F x‖ₑ ^ 2
      rw [ENNReal.ofReal_pow hz0.le, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF.nonneg x)]
      exact pow_le_pow_left (ENNReal.ofReal_le_ofReal (le_of_lt hx)) 2
    have h4 := ((mul_le_mul_right h3 _).trans h2).trans (hC i)
    rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul (sq_nonneg z), ENNReal.ofReal_le_ofReal_iff hC0, hz2] at h4
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h4
    have : 0 ≤ (P i).real {x | z < F x} := measureReal_nonneg
    nlinarith
  calc ∫⁻ x in {x | z < F x}, ‖F x‖ₑ ^ 2 ∂P i = ∫⁻ x in {x | z < F x}, ‖F x‖ₑ * ‖F x‖ₑ ∂P i := by simp only [sq]
    _ ≤ _ := setLIntegral_mul_le_tailQuantile h1 hF.measurable.eNorm.aemeasurable hF.measurable.eNorm.aemeasurable
    _ = ∫⁻ u in Ioo 0 δ, normQuantile (P i) F u ^ 2 := by simp only [sq]
    _ ≤ _ := hd i

theorem memLp_two [∀ i, IsProbabilityMeasure (P i)] (hF : IsUniformEnvelope P b F) (i : ι) : MemLp F 2 (P i) := by
  obtain ⟨C, -, hC⟩ := hF.second_moment
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF.measurable.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC i))

theorem exists_forall_integral_le [∀ i, IsProbabilityMeasure (P i)] (hF : IsUniformEnvelope P b F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∫ x, F x ∂P i ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hF.second_moment
  refine ⟨C + 1, by positivity, fun i => ?_⟩
  have h1 : ∫ x, F x ^ 2 ∂P i ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) (hF.measurable.pow_const 2).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hC0 (le_trans (le_of_eq (lintegral_congr fun x => ?_)) (hC i))
    rw [ENNReal.ofReal_pow (hF.nonneg x), Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF.nonneg x)]
  have hFi := (hF.memLp_two i).integrable one_le_two
  calc ∫ x, F x ∂P i ≤ ∫ x, (F x ^ 2 + 1) ∂P i :=
        integral_mono hFi ((hF.memLp_two i).integrable_sq.add (integrable_const _)) fun x => by
          simp only; nlinarith [sq_nonneg (F x - 1 / 2)]
    _ ≤ _ := by rw [integral_add (hF.memLp_two i).integrable_sq (integrable_const _)]; simpa using h1

end IsUniformEnvelope

/-- The envelope satisfies the condition for the central limit theorem under each of the distributions. -/
theorem IsUniformEnvelope.betaNormSq_ne_top [∀ i, IsProbabilityMeasure (P i)] (hF : IsUniformEnvelope P b F) (i : ι) :
    betaNormSq (P i) b F ≠ ∞ := by
  obtain ⟨g, hg0, hg, hle⟩ := hF.dominated
  obtain ⟨C, -, hC⟩ := hF.second_moment
  rw [betaNormSq_eq hF.measurable]
  refine ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC i), ?_⟩
  exact ne_top_of_le_ne_top ((summable_nat_add_iff 1).2 hg).tsum_ofReal_ne_top (tsum_le_tsum fun k => hle i (k + 1))

/-- **One distribution.** The condition for the central limit theorem suffices. -/
theorem isUniformEnvelope_of_betaNormSq_ne_top {Q : Measure 𝒳} [IsProbabilityMeasure Q] (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hF : betaNormSq Q b F ≠ ∞) : IsUniformEnvelope (fun _ : ι => Q) b F := by
  have h2 : ∫⁻ x, ‖F x‖ₑ ^ 2 ∂Q ≠ ∞ := ne_top_of_le_ne_top hF (lintegral_sq_le_betaNormSq hFm)
  have hle : ∀ s, ∫⁻ u in Ioo 0 s, normQuantile Q F u ^ 2 ≤ ∫⁻ x, ‖F x‖ₑ ^ 2 ∂Q := fun s => by
    rw [← lintegral_normQuantile_sq hFm]
    simpa using setLIntegral_Ioo_le (P := Q) (h := F) s fun _ => 1
  rw [betaNormSq_eq hFm] at hF
  have hts := (ENNReal.add_ne_top.1 hF).2
  have hfin : ∀ k, ∫⁻ u in Ioo 0 (b k), normQuantile Q F u ^ 2 ≠ ∞ := fun k => ne_top_of_le_ne_top h2 (hle _)
  refine ⟨hFm, hF0, ⟨fun k => (∫⁻ u in Ioo 0 (b k), normQuantile Q F u ^ 2).toReal, fun _ => ENNReal.toReal_nonneg,
    (summable_nat_add_iff 1).1 (ENNReal.summable_toReal hts), fun _ k => (ENNReal.ofReal_toReal (hfin k)).ge⟩,
    fun ε hε => ?_⟩
  have h1 : ∫⁻ u in Ioo (0 : ℝ) 1, normQuantile Q F u ^ 2 ≠ ∞ := ne_top_of_le_ne_top h2 (hle _)
  obtain ⟨δ, hδ, h⟩ := exists_pos_setLIntegral_lt_of_measure_lt h1 (ENNReal.ofReal_pos.2 hε).ne'
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ ENNReal.ofReal d < δ := by
    obtain ⟨d, h0, h1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
    exact ⟨d, by exact_mod_cast h0, by simpa using h1⟩
  refine ⟨min d 1, lt_min hd0 one_pos, fun _ => ?_⟩
  have h3 := h (Ioo 0 (min d 1)) (by
    refine lt_of_le_of_lt (Measure.restrict_le_self _) ?_
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hd)
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo le_rfl (min_le_right _ _))] at h3
  exact h3.le

/-- **Bounded envelopes**, under summable mixing coefficients. -/
theorem isUniformEnvelope_of_bounded [∀ i, IsProbabilityMeasure (P i)] (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {M : ℝ}
    (hM : ∀ x, F x ≤ M) (hM0 : 0 ≤ M) (hb0 : ∀ k, 0 ≤ b k) (hb : Summable b) : IsUniformEnvelope P b F := by
  have hq : ∀ i u, normQuantile (P i) F u ^ 2 ≤ ENNReal.ofReal (M ^ 2) := fun i u => by
    rw [ENNReal.ofReal_pow hM0]
    refine pow_le_pow_left (tailQuantile_le_of_ae_le (.of_forall fun x => ?_) u) 2
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF0 x)]; exact ENNReal.ofReal_le_ofReal (hM x)
  have hle : ∀ i s, ∫⁻ u in Ioo 0 s, normQuantile (P i) F u ^ 2 ≤ ENNReal.ofReal (M ^ 2 * s) := fun i s => by
    refine (lintegral_mono (hq i)).trans (le_of_eq ?_)
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul (by positivity)]
  refine ⟨hFm, hF0, ⟨fun k => M ^ 2 * b k, fun k => mul_nonneg (sq_nonneg _) (hb0 k), hb.mul_left _, fun i k => hle i _⟩,
    fun ε hε => ⟨ε / (M ^ 2 + 1), by positivity, fun i => (hle i _).trans (ENNReal.ofReal_le_ofReal ?_)⟩⟩
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg M]

/-- **Envelopes with bounded moments** of order `p > 2`, under the rate `∑ₖ b k ^ (1 - 2 / p) < ∞`. -/
theorem isUniformEnvelope_of_moment [∀ i, IsProbabilityMeasure (P i)] (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {p : ℝ}
    (hp : 2 < p) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i, ∫⁻ x, ‖F x‖ₑ ^ p ∂P i ≤ ENNReal.ofReal C) (hb0 : ∀ k, 0 ≤ b k)
    (hb : Summable fun k => b k ^ (1 - 2 / p)) : IsUniformEnvelope P b F := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < 1 - 2 / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have h2 : ∀ i s, 0 ≤ s → ∫⁻ u in Ioo 0 s, normQuantile (P i) F u ^ 2 ≤
      ENNReal.ofReal (s ^ (1 - 2 / p) * C ^ (2 / p)) := fun i s hs => by
    have h := lintegral_mul_normQuantile_sq_le (μ := P i) hFm.aestronglyMeasurable hp s (f := fun _ => 1) measurable_const
    simp only [one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero] at h
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hs hr.le,
      ← ENNReal.ofReal_rpow_of_nonneg hC0 (by positivity)]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow (hC i) (by positivity)) _
  refine ⟨hFm, hF0, ⟨fun k => b k ^ (1 - 2 / p) * C ^ (2 / p), fun k => by have := hb0 k; positivity, hb.mul_right _,
    fun i k => h2 i _ (hb0 k)⟩, fun ε hε => ?_⟩
  · have h3 : Tendsto (fun s : ℝ => s ^ (1 - 2 / p) * C ^ (2 / p)) (𝓝 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const (0 : ℝ) (1 - 2 / p) (.inr hr.le)).tendsto).mul_const (C ^ (2 / p))
      rwa [Real.zero_rpow hr.ne', zero_mul] at this
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 ((tendsto_order.1 h3).2 ε hε)
    refine ⟨δ / 2, by positivity, fun i => (h2 i _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (h ?_).le)⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith

end DependentEmpiricalProcess
