/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.WeakEnvelopeDonsker
import EmpiricalProcess.Symmetrization.MultiplierEnvelopeExample
import EmpiricalProcess.Donsker.EntropyBound

/-!
# The spike class as an instance of Theorem 2.5.8

van der Vaart and Wellner (2023), remark after Theorem 2.5.6 and Theorem 2.5.8 (pp. 194–195).
On `ℕ` with the geometric law `P{k} = 2^{-(k+1)}`, the spikes `f_k = c_k 1_{{k}}`,
`c_k² = 2^{k+1}/(k+1)` (`spikeClass`, `EmpiricalProcess.Symmetrization.MultiplierEnvelopeExample`)
have no square-integrable envelope (`not_memLp_two_of_spikeClass_envelope`). They satisfy every
hypothesis of Theorem 2.5.8:

* the envelope `k ↦ c_k` has a weak second moment, `x² P(c > x) ≤ 2/(m+1)` with `m` the least
  index with `c_m > x` (`hasWeakSecondMoment_spikeWeight`);
* `N_[](ε, 𝓕, L_{2,∞}(P)) ≤ 2/ε² + 2`: one degenerate bracket `[f_k, f_k]` for each `k < K` and
  one bracket `[0, c 1_{[K, ∞)}]` of weak `L₂` size at most `(2/(K+1))^{1/2}`
  (`weakL2BracketingNumber_spikeClass_le`);
* `D(ε, 𝓕, L₂(P)) ≤ 4/ε² + 2`: since `‖f_k‖_{P,2} = (k+1)^{-1/2}`, two members with
  `‖f_k‖_{P,2} ≤ ε/2` are within `ε`, so an `ε`-separated set has at most one of them
  (`lpPackingNumber_spikeClass_le`);
* both entropy integrals are finite, since `√(1 + log(K/ε²)) ≤ 1 + (2√K)^{1/2} ε^{-1/2}`
  (`lintegral_entropyIntegrand_ne_top_of_le_div_sq`).

Hence the spike class is Donsker by Theorem 2.5.8 (`isDonsker_spikeClass_of_weakL2Bracketing`),
which re-derives `isDonsker_spikeClass` (proved there directly by a fourth-moment bound). This is
also the non-vacuity example for `isDonsker_of_weakL2Bracketing`: its hypotheses hold for a class
with no square-integrable envelope.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Entropy integrals under a polynomial bound -/

/-- If `N(ε) ≤ K / ε²` for `0 < ε ≤ 1`, then `∫₀¹ √(1 + log N(ε)) dε < ∞`. -/
theorem lintegral_entropyIntegrand_ne_top_of_le_div_sq {N : ℝ → ℕ∞} {K : ℝ}
    (hN : ∀ ε ∈ Ioc (0 : ℝ) 1, N ε ≠ ⊤ ∧ ((N ε).toNat : ℝ) ≤ K / ε ^ 2) :
    ∫⁻ ε in Ioc (0 : ℝ) 1, entropyIntegrand (N ε) ≠ ⊤ := by
  set b := √(2 * √K)
  have hpt : ∀ ε ∈ Ioc (0 : ℝ) 1, entropyIntegrand (N ε) ≤
      ENNReal.ofReal 1 + ENNReal.ofReal b * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) := by
    intro ε hε
    obtain ⟨hNt, hNK⟩ := hN ε hε
    have hε0 := hε.1
    rw [entropyIntegrand_eq_of_ne_top hNt, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set m : ℝ := ((N ε).toNat : ℝ)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hlog0 : 0 ≤ Real.log m := Real.log_natCast_nonneg _
    have hlog : Real.log m ≤ 2 * √K / ε := by
      have h1 := Real.log_le_rpow_div hm0 (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h1
      have h2 : √m ≤ √K / ε := by
        rw [show √K / ε = √(K / ε ^ 2) by
          rw [Real.sqrt_div' _ (sq_nonneg ε), Real.sqrt_sq hε0.le]]
        exact Real.sqrt_le_sqrt hNK
      calc Real.log m ≤ √m / (1 / 2) := h1
        _ = 2 * √m := by ring
        _ ≤ 2 * (√K / ε) := by linarith
        _ = 2 * √K / ε := by ring
    have hsq : √(Real.log m) ≤ b * ε ^ (-(1 / 2 : ℝ)) := by
      have : √(2 * √K / ε) = b * ε ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_div' _ hε0.le, Real.sqrt_eq_rpow ε, Real.rpow_neg hε0.le, div_eq_mul_inv]
      rw [← this]
      exact Real.sqrt_le_sqrt hlog
    calc √(entropyLog (N ε).toNat) = √(1 + Real.log m) := rfl
      _ ≤ 1 + √(Real.log m) := by
          rw [Real.sqrt_le_left (by positivity)]
          have := Real.sq_sqrt hlog0
          nlinarith [Real.sqrt_nonneg (Real.log m)]
      _ ≤ 1 + b * ε ^ (-(1 / 2 : ℝ)) := by linarith
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc hpt)
  rw [lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_rpow_neg_half zero_le_one]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

/-! ### Weak `L₂` tails of the spike heights -/

/-- `weakL2NormSq P f < e²` gives `‖f‖_{P,2,∞} < e`. -/
theorem weakL2Norm_lt_of_weakL2NormSq_lt {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    {f : 𝒳 → ℝ} {e : ℝ} (he : 0 ≤ e) (h : weakL2NormSq P f < ENNReal.ofReal (e ^ 2)) :
    weakL2Norm P f < ENNReal.ofReal e := by
  by_contra hle
  push Not at hle
  rw [weakL2NormSq_eq_sq, ENNReal.ofReal_pow he] at h
  exact absurd (pow_le_pow_left₀ zero_le hle 2) (not_le.2 h)

/-- `x² P(k ≥ K, c_k > x) ≤ 2 / (K + 1)` for every `x ≥ 0`: the least such `k = m` has
`x < c_m`, the set lies in `[m, ∞)` of mass `2^{-m}`, and `c_m² 2^{-m} = 2/(m+1)`. -/
theorem sq_mul_geometricHalfLaw_tail_le (K : ℕ) (x : ℝ≥0) :
    (x : ℝ≥0∞) ^ 2 * geometricHalfLaw {j | K ≤ j ∧ (x : ℝ) < spikeWeight j} ≤
      ENNReal.ofReal (2 / ((K : ℝ) + 1)) := by
  classical
  by_cases hex : ∃ j, K ≤ j ∧ (x : ℝ) < spikeWeight j
  · set m := Nat.find hex
    have hm := Nat.find_spec hex
    have hsub : {j | K ≤ j ∧ (x : ℝ) < spikeWeight j} ⊆ Ici m := fun j hj =>
      Nat.find_min' hex hj
    have hPm : geometricHalfLaw (Ici m) = ENNReal.ofReal ((1 / 2) ^ m) := by
      rw [← ofReal_measureReal, geometricHalfLaw_real_Ici]
    have hx2 : (x : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (2 ^ (m + 1) / ((m : ℝ) + 1)) := by
      rw [← spikeWeight_sq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg x)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ x.2 hm.2.le 2)
    calc (x : ℝ≥0∞) ^ 2 * geometricHalfLaw {j | K ≤ j ∧ (x : ℝ) < spikeWeight j}
        ≤ ENNReal.ofReal (2 ^ (m + 1) / ((m : ℝ) + 1)) * ENNReal.ofReal ((1 / 2) ^ m) := by
          rw [← hPm]; exact mul_le_mul' hx2 (measure_mono hsub)
      _ = ENNReal.ofReal (2 / ((m : ℝ) + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [pow_succ, one_div_pow]
          field_simp
      _ ≤ ENNReal.ofReal (2 / ((K : ℝ) + 1)) := by
          refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by norm_num)
            (by positivity) ?_)
          exact_mod_cast Nat.succ_le_succ hm.1
  · push Not at hex
    have : {j | K ≤ j ∧ (x : ℝ) < spikeWeight j} = ∅ := by
      ext j; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      exact hex j
    rw [this, measure_empty, mul_zero]
    exact zero_le

/-- **The spike envelope has a weak second moment**: `x² P(c > x) → 0`. -/
theorem hasWeakSecondMoment_spikeWeight : HasWeakSecondMoment geometricHalfLaw spikeWeight := by
  rw [HasWeakSecondMoment, ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show 0 < ε.toReal / 2 from
    half_pos (ENNReal.toReal_pos hε.ne' hεt))
  set M : ℝ := ∑ j ∈ Finset.range K, spikeWeight j with hM
  filter_upwards [eventually_ge_atTop M.toNNReal] with x hx
  have hxM : M ≤ (x : ℝ) := Real.toNNReal_le_iff_le_coe.1 hx
  have hsub : {z | (x : ℝ) < spikeWeight z} ⊆ {j | K ≤ j ∧ (x : ℝ) < spikeWeight j} := by
    intro j hj
    refine ⟨?_, hj⟩
    by_contra hjK
    push Not at hjK
    have : spikeWeight j ≤ M := Finset.single_le_sum (f := spikeWeight)
      (fun i _ => spikeWeight_nonneg i) (Finset.mem_range.2 hjK)
    exact absurd hj (not_lt.2 (this.trans hxM))
  calc (x : ℝ≥0∞) ^ 2 * geometricHalfLaw {z | (x : ℝ) < spikeWeight z}
      ≤ (x : ℝ≥0∞) ^ 2 * geometricHalfLaw {j | K ≤ j ∧ (x : ℝ) < spikeWeight j} := by
        gcongr
    _ ≤ ENNReal.ofReal (2 / ((K : ℝ) + 1)) := sq_mul_geometricHalfLaw_tail_le K x
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (by
        have : 2 / ((K : ℝ) + 1) = 2 * (1 / ((K : ℝ) + 1)) := by ring
        rw [this]; linarith)
    _ = ε := ENNReal.ofReal_toReal hεt

/-! ### Weak `L₂` brackets for the spikes -/

/-- The tail `c 1_{[K, ∞)}` of the spike envelope. -/
noncomputable def spikeTail (K : ℕ) (j : ℕ) : ℝ := if K ≤ j then spikeWeight j else 0

theorem spikeTail_nonneg (K j : ℕ) : 0 ≤ spikeTail K j := by
  unfold spikeTail; split_ifs
  · exact spikeWeight_nonneg j
  · exact le_rfl

theorem weakL2NormSq_zero {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) :
    weakL2NormSq P (0 : 𝒳 → ℝ) = 0 := by
  refine le_antisymm (iSup_le fun x => ?_) zero_le
  have : {z : 𝒳 | (x : ℝ) < |(0 : 𝒳 → ℝ) z|} = ∅ := by
    ext z; simp only [Pi.zero_apply, abs_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_lt]; exact x.2
  rw [this, measure_empty, mul_zero]

/-- `‖c 1_{[K, ∞)}‖²_{P,2,∞} ≤ 2 / (K + 1)`. -/
theorem weakL2NormSq_spikeTail_le (K : ℕ) :
    weakL2NormSq geometricHalfLaw (spikeTail K) ≤ ENNReal.ofReal (2 / ((K : ℝ) + 1)) := by
  refine iSup_le fun x => ?_
  have : {z | (x : ℝ) < |spikeTail K z|} = {j | K ≤ j ∧ (x : ℝ) < spikeWeight j} := by
    ext j
    simp only [mem_ofPred_eq, spikeTail]
    split_ifs with h
    · rw [abs_of_nonneg (spikeWeight_nonneg j)]; exact ⟨fun hx => ⟨h, hx⟩, fun hx => hx.2⟩
    · simp only [abs_zero, h, false_and, iff_false, not_lt]; exact x.2
  rw [this]
  exact sq_mul_geometricHalfLaw_tail_le K x

/-- **Weak `L₂` bracketing numbers of the spikes**: `N_[](ε) ≤ ⌊2/ε²⌋ + 2`, with the brackets
`[f_k, f_k]` for `k < K` and `[0, c 1_{[K, ∞)}]`, `K = ⌊2/ε²⌋ + 1`. -/
theorem weakL2BracketingNumber_spikeClass_le {ε : ℝ} (hε : 0 < ε) :
    weakL2BracketingNumber geometricHalfLaw (ENNReal.ofReal ε) spikeClass ≤
      ((⌊2 / ε ^ 2⌋₊ + 2 : ℕ) : ℕ∞) := by
  classical
  set K := ⌊2 / ε ^ 2⌋₊ + 1 with hKdef
  have hK : 2 / ε ^ 2 < K := by rw [hKdef]; push_cast; exact Nat.lt_floor_add_one _
  set b : Fin (K + 1) → (ℕ → ℝ) × (ℕ → ℝ) := fun i =>
    if (i : ℕ) < K then (spikeIndicator i, spikeIndicator i) else (0, spikeTail K) with hb
  have hcover : IsBracketCover (WeakL2Admissible geometricHalfLaw)
      (weakL2BracketSize geometricHalfLaw) (ENNReal.ofReal ε) spikeClass b := by
    refine ⟨fun i => ⟨⟨measurable_of_countable _, measurable_of_countable _⟩, ?_, ?_⟩, ?_⟩
    · simp only [hb]; split_ifs
      · exact le_rfl
      · exact fun j => spikeTail_nonneg K j
    · simp only [hb, weakL2BracketSize]
      refine weakL2Norm_lt_of_weakL2NormSq_lt hε.le ?_
      split_ifs
      · rw [sub_self, weakL2NormSq_zero]; exact ENNReal.ofReal_pos.2 (by positivity)
      · rw [sub_zero]
        refine (weakL2NormSq_spikeTail_le K).trans_lt ((ENNReal.ofReal_lt_ofReal_iff
          (by positivity)).2 ?_)
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hK
        nlinarith [pow_pos hε 2]
    · rintro _ ⟨k, rfl⟩
      by_cases hk : k < K
      · refine ⟨⟨k, by omega⟩, ?_⟩
        simp only [hb, hk, ite_true]
        exact ⟨le_rfl, le_rfl⟩
      · refine ⟨Fin.last K, ?_⟩
        simp only [hb, Fin.val_last, lt_irrefl, ite_false]
        refine ⟨fun j => ?_, fun j => ?_⟩
        · rw [spikeIndicator_apply]; split_ifs
          · exact spikeWeight_nonneg k
          · exact le_rfl
        · rw [spikeIndicator_apply, spikeTail]; split_ifs with h1 h2
          · subst h1; exact le_rfl
          · subst h1; omega
          · exact spikeWeight_nonneg j
          · exact le_rfl
  exact iInf₂_le_of_le (K + 1) ⟨b, hcover⟩ le_rfl

/-- **`L₂(P)` packing numbers of the spikes**: `D(ε) ≤ ⌊4/ε²⌋ + 2`. -/
theorem lpPackingNumber_spikeClass_le {ε : ℝ} (hε : 0 < ε) :
    lpPackingNumber 2 geometricHalfLaw (ENNReal.ofReal ε) spikeClass ≤
      ((⌊4 / ε ^ 2⌋₊ + 2 : ℕ) : ℕ∞) := by
  classical
  refine lpPackingNumber_le_of_forall_finset fun S hS hsep => ?_
  set idx : (ℕ → ℝ) → ℕ := fun f => if h : f ∈ spikeClass then Classical.choose h else 0
  have hidx : ∀ f ∈ spikeClass, spikeIndicator (idx f) = f := fun f hf => by
    simp only [idx, hf, ↓reduceDIte]; exact Classical.choose_spec hf
  set p : (ℕ → ℝ) → Prop := fun f => ((idx f : ℝ) + 1) * ε ^ 2 < 4
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := p)
  have h1 : (S.filter p).card ≤ ⌊4 / ε ^ 2⌋₊ + 1 := by
    have := Finset.card_le_card_of_injOn idx (s := S.filter p)
      (t := Finset.range (⌊4 / ε ^ 2⌋₊ + 1)) (fun f hf => by
        rw [Finset.mem_coe, Finset.mem_filter] at hf
        rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (by positivity)]
        have := hf.2
        simp only [p] at this
        nlinarith [sq_nonneg ε])
      (fun f hf g hg hfg => by
        rw [Finset.mem_coe, Finset.mem_filter] at hf hg
        rw [← hidx f (hS hf.1), ← hidx g (hS hg.1), hfg])
    simpa using this
  have h2 : (S.filter fun f => ¬ p f).card ≤ 1 := by
    refine Finset.card_le_one.2 fun f hf g hg => ?_
    by_contra hfg
    rw [Finset.mem_filter] at hf hg
    have hsmall : ∀ u ∈ S, ¬ p u → eLpNorm u 2 geometricHalfLaw ≤ ENNReal.ofReal (ε / 2) := by
      intro u hu hpu
      rw [← hidx u (hS hu), eLpNorm_spikeIndicator]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
      simp only [p, not_lt] at hpu
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hlt := hsep (Finset.mem_coe.2 hf.1) (Finset.mem_coe.2 hg.1) hfg
    have hle : eLpNorm (f - g) 2 geometricHalfLaw ≤ ENNReal.ofReal ε :=
      calc eLpNorm (f - g) 2 geometricHalfLaw
          ≤ eLpNorm f 2 geometricHalfLaw + eLpNorm g 2 geometricHalfLaw :=
            eLpNorm_sub_le one_le_two
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
            add_le_add (hsmall f hf.1 hf.2) (hsmall g hg.1 hg.2)
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact absurd hlt (not_lt.2 hle)
  omega

/-- The weak `L₂` bracketing integral of the spikes is finite. -/
theorem weakL2BracketingIntegral_spikeClass_ne_top :
    weakL2BracketingIntegral geometricHalfLaw 1 spikeClass ≠ ⊤ := by
  refine lintegral_entropyIntegrand_ne_top_of_le_div_sq (K := 4)
    (N := fun ε => weakL2BracketingNumber geometricHalfLaw (ENNReal.ofReal ε) spikeClass)
    fun ε hε => ?_
  have h := weakL2BracketingNumber_spikeClass_le hε.1
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) h, ?_⟩
  have h1 := ENat.toNat_le_toNat h (ENat.natCast_ne_top _)
  rw [ENat.toNat_natCast] at h1
  have h2 : ((⌊2 / ε ^ 2⌋₊ : ℕ) : ℝ) ≤ 2 / ε ^ 2 := Nat.floor_le (by positivity)
  have h3 : 1 ≤ 1 / ε ^ 2 := by
    rw [le_div_iff₀ (pow_pos hε.1 2)]; nlinarith [hε.1, hε.2]
  calc (((weakL2BracketingNumber geometricHalfLaw (ENNReal.ofReal ε) spikeClass).toNat : ℕ) : ℝ)
      ≤ ((⌊2 / ε ^ 2⌋₊ + 2 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ 2 / ε ^ 2 + 2 := by push_cast; linarith
    _ ≤ 4 / ε ^ 2 := by
        have : 4 / ε ^ 2 = 2 / ε ^ 2 + 2 * (1 / ε ^ 2) := by ring
        rw [this]; linarith

/-- The `L₂(P)` packing integral of the spikes is finite. -/
theorem l2PackingIntegral_spikeClass_ne_top :
    l2PackingIntegral geometricHalfLaw 1 spikeClass ≠ ⊤ := by
  refine lintegral_entropyIntegrand_ne_top_of_le_div_sq (K := 6)
    (N := fun ε => lpPackingNumber 2 geometricHalfLaw (ENNReal.ofReal ε) spikeClass)
    fun ε hε => ?_
  have h := lpPackingNumber_spikeClass_le hε.1
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) h, ?_⟩
  have h1 := ENat.toNat_le_toNat h (ENat.natCast_ne_top _)
  rw [ENat.toNat_natCast] at h1
  have h2 : ((⌊4 / ε ^ 2⌋₊ : ℕ) : ℝ) ≤ 4 / ε ^ 2 := Nat.floor_le (by positivity)
  have h3 : 1 ≤ 1 / ε ^ 2 := by
    rw [le_div_iff₀ (pow_pos hε.1 2)]; nlinarith [hε.1, hε.2]
  calc (((lpPackingNumber 2 geometricHalfLaw (ENNReal.ofReal ε) spikeClass).toNat : ℕ) : ℝ)
      ≤ ((⌊4 / ε ^ 2⌋₊ + 2 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ 4 / ε ^ 2 + 2 := by push_cast; linarith
    _ ≤ 6 / ε ^ 2 := by
        have : 6 / ε ^ 2 = 4 / ε ^ 2 + 2 * (1 / ε ^ 2) := by ring
        rw [this]; linarith

/-! ### The spikes are Donsker by Theorem 2.5.8 -/

/-- **The spike class satisfies Theorem 2.5.8** (p. 195), `L₂(P)` form: re-derivation of
`isDonskerL2_spikeClass` from `isDonskerL2_of_weakL2Bracketing`. -/
theorem isDonskerL2_spikeClass_of_weakL2Bracketing :
    IsDonskerL2 geometricHalfLaw spikeClass :=
  isDonskerL2_of_weakL2Bracketing (fun f _ => measurable_of_countable f)
    (by rintro _ ⟨k, rfl⟩; exact memLp_spikeIndicator k)
    weakL2BracketingIntegral_spikeClass_ne_top l2PackingIntegral_spikeClass_ne_top
    (measurable_of_countable _) spikeClass_le_spikeWeight hasWeakSecondMoment_spikeWeight

/-- **The spike class is Donsker by Theorem 2.5.8** (p. 195): re-derivation of
`isDonsker_spikeClass` (remark after Theorem 2.5.6, p. 194) as an instance of
`isDonsker_of_weakL2Bracketing`. No envelope of the class is square integrable
(`not_memLp_two_of_spikeClass_envelope`), so Theorem 2.5.6 does not apply; this is the
non-vacuity example for Theorem 2.5.8. -/
theorem isDonsker_spikeClass_of_weakL2Bracketing : IsDonsker geometricHalfLaw spikeClass := by
  have : Nonempty spikeClass := ⟨⟨spikeIndicator 0, 0, rfl⟩⟩
  exact isDonsker_of_weakL2Bracketing (fun f _ => measurable_of_countable f)
    (by rintro _ ⟨k, rfl⟩; exact memLp_spikeIndicator k)
    weakL2BracketingIntegral_spikeClass_ne_top l2PackingIntegral_spikeClass_ne_top
    (measurable_of_countable _) spikeClass_le_spikeWeight hasWeakSecondMoment_spikeWeight


end EmpiricalProcess
