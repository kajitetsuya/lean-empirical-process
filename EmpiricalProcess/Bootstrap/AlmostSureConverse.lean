/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.MultiplierAlmostSureConverse
import EmpiricalProcess.Bootstrap.AlmostSureOuter

/-!
# Theorem 3.7.2: the almost sure bootstrap, the converse and the equivalence

van der Vaart and Wellner (2023), Theorem 3.7.2 (p. 494) and its proof (pp. 494–496, shared with
Theorem 3.7.1), on the canonical space `(𝒳^∞, P^∞)`, with Theorem 2.9.7 (p. 273) and
Problem 2.9.4 (p. 277). Page numbers are printed pages.

The direction (i) ⇒ (iii) is `exists_weakConv_and_prodCondWeakConvOuterAS_bootProcLInf`
(`EmpiricalProcess.Bootstrap.AlmostSureOuter`), stated there through `L₂(P)`-nets and asymptotic
equicontinuity; here it is restated for the predicate `IsDonsker` with the moment condition.
The new part is the moment condition in the converse (iii) ⇒ (i).

## Main results

* `forall_envSup_le_of_bootLawLInf_lt`: given the data, if `P_M(‖Ĝₙ‖_{ℓ^∞(𝓕)} > t) < 1/16`
  and at most half of the `F(x_b)` exceed `2 t √n`, then every `F(xₐ) ≤ 4 t √n` (the Lévy-type
  inequality and Problem 2.3.2 as used on p. 496).
* `lintegral_envSup_sq_ne_top_of_ae_tendsto_dBL_bootLawLInf`: **if `d_BL(L(Ĝₙ | X), ν) → 0`
  for almost every data sequence, then `P F² < ∞`** for the envelope `F = sup_{g ∈ 𝓖} |g|` of a
  countable class `𝓖 ⊆ 𝓕`.
* `exists_memLp_two_envelope_of_ae_tendsto_dBL_bootLawLInf`,
  `lintegral_centeredSup_sq_ne_top_of_prodCondWeakConvOuterAS_bootProcLInf`: **Theorem 3.7.2,
  (iii) ⇒ (i), the moment condition** `P‖f − Pf‖²_𝓕 < ∞`, under the book's finite envelope.
* `isDonsker_and_lintegral_centeredSup_sq_of_prodCondWeakConvOuterAS_bootProcLInf`:
  **(iii) ⇒ (i)**;
  `IsDonsker.exists_prodCondWeakConvOuterAS_bootProcLInf_of_lintegral_centeredSup_sq`:
  **(i) ⇒ (iii)**;
  `isDonsker_and_lintegral_centeredSup_sq_iff_exists_prodCondWeakConvOuterAS_bootProcLInf`:
  (i) ⇔ (iii).
* `tfae_isDonsker_poissonMultProc_bootProcLInf_outerAS_of_envelope`: **Theorem 3.7.2**,
  (i) ⇔ (ii) ⇔ (iii), under the book's finite envelope.
* Non-vacuity: `tfae_isDonsker_poissonMultProc_bootProcLInf_outerAS_ratHalfLine_of_envelope`.

## The moment condition in (iii) ⇒ (i)

The book derives (iii) ⇒ (i) by showing that (iii) makes `𝓕` Glivenko–Cantelli (the argument
for Theorem 3.7.1, pp. 495–496), that (ii) and (iii) are then equivalent through the Poisson
coupling, and that (ii) gives (i) by Theorem 2.9.7. Here the moment condition is derived from
the first clause of (iii) directly, by an almost sure form of the Lévy-type argument that the
book uses on p. 496 for `P*Fᵖ < ∞`, `p < 2`, under Theorem 3.7.1 (iii). Write `F = envSup 𝓖`
for a countable dense subclass `𝓖`.

1. `L(‖z‖ > t) ≤ ν(‖z‖ > t − 1) + d_BL(L, ν)` (`measureReal_lt_norm_le_add_dBL`), so for a fixed
   `t`, almost surely `P_M(‖Ĝₙ‖_{ℓ^∞(𝓕)} > t) < 1/16` eventually.
2. The strong law of large numbers for `1{F > m₀}` with `P(F > m₀) < 1/2` (`F` is finite):
   almost surely, eventually fewer than half of `F(X₀), …, F(X_{n−1})` exceed `2 t √n`.
3. Given the data, the Lévy-type inequality and Problem 2.3.2
   (`forall_le_two_mul_of_measure_lt_sum_resample`) give `max_{a<n} F(Xₐ) ≤ 4 t √n`.
4. Problem 2.9.4 in the form `lintegral_ne_top_of_ae_eventually_lt`, for `V = F² / (32 t²)`,
   gives `P F² < ∞`, and `F` is an envelope of `𝓕` in `L₂(P)`.

The Donsker property in (iii) ⇒ (i) is Theorem 3.7.1, (iii) ⇒ (i), under the book's finite
envelope (`isDonsker_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope`), since the outer
almost sure mode implies the one in outer probability
(`ProdCondWeakConvOuterAS.prodCondWeakConvOuterProb`).

## Deviations from the book

* Pointwise measurability (Example 2.3.4, p. 174) and a nonempty class are assumed (the book:
  measurable members). The envelope `G` is only assumed finite (real valued), as in the book.
* The limit in (ii) and (iii) is any tight Borel law (the book: the `P`-Brownian bridge); in
  the direction (i) ⇒ (iii) the statement asserts only some tight limit (the proof's witness
  is the Donsker limit, not recorded). The moment condition uses only the first clause of (iii)
  and any Borel probability limit.
* Statement (ii) places `Ŷₙ` in `ℓ^∞(𝓕)` through an integrable envelope `H` (the library's
  `multProcCenteredLInf`, as in `tfae_isDonsker_poissonMultProc_bootProcLInf_of_envelope` for
  Theorem 3.7.1); its values do not depend on `H`, and under (i) or (iii) such an `H` exists.
  The book's (ii) assumes only the finite envelope.
* (i) ⇔ (ii) is Theorem 2.9.7 for the multipliers `Po(1) − 1`, as in the book; the Poisson
  coupling of (ii) and (iii) in the almost sure mode is not used: (i) ⇔ (iii) is proved
  directly (see above).

## Not covered

* Classes that are not pointwise measurable.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### Given the data: no large observation when the bootstrap process is small -/

section Deterministic

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

omit [MeasurableSpace 𝒳] in
/-- Given the data `x`, the resampling probability of `√n ‖Ĝₙ‖_𝓖 > t √n` is at most the
conditional probability `P_M(‖Ĝₙ‖_{ℓ^∞(𝓕)} > t)`, for a subclass `𝓖 ⊆ 𝓕`. -/
theorem unifLaw_lt_bootSupSum_le_bootLawLInf (h𝓖𝓕 : 𝓖 ⊆ 𝓕)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} [NeZero n] (x : Fin n → 𝒳) (t : ℝ) :
    unifLaw (id : (Fin n → Fin n) → _)
        {I | ENNReal.ofReal (t * √(n : ℝ)) < bootSupSum 𝓖 x I} ≤
      bootLawLInf hG x {z | t < ‖z‖} := by
  have hS : MeasurableSet {z : LInf 𝓕 | t < ‖z‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hlaw : bootLawLInf hG x =
      (unifLaw (id : (Fin n → Fin n) → _)).map (bootProcLInf hG x) := by
    rw [map_unifLaw _ (measurable_of_countable _)]
    rfl
  rw [hlaw, Measure.map_apply (measurable_of_countable _) hS]
  refine measure_mono fun I hI => ?_
  simp only [mem_ofPred_eq, mem_preimage] at hI ⊢
  have hs : 0 < √(n : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
  have hb := bootSupSum_le_ofReal_sqrt_mul_enorm h𝓖𝓕 hG x I
  have hlt : ENNReal.ofReal (t * √(n : ℝ)) <
      ENNReal.ofReal (√(n : ℝ) * ‖bootProcLInf hG x I‖) := by
    refine hI.trans_le (hb.trans_eq ?_)
    rw [ENNReal.ofReal_mul hs.le, ofReal_norm]
  rw [ENNReal.ofReal_lt_ofReal_iff'] at hlt
  have := hlt.1
  rw [mul_comm] at this
  exact lt_of_mul_lt_mul_left this hs.le

omit [MeasurableSpace 𝒳] in
/-- **No large observation when the bootstrap process is small, given the data** (the
deterministic core of the proof of Theorem 3.7.1, p. 496, used here almost surely): for data
`x : Fin n → 𝒳` and a countable subclass `𝓖 ⊆ 𝓕` with `F = envSup 𝓖`, if
`P_M(‖Ĝₙ‖_{ℓ^∞(𝓕)} > t) < 1/16` and at most half of the `F(x_b)` exceed `2 t √n`, then every
`F(x_a) ≤ 4 t √n`. Proof: the symmetrized bootstrap sum is bounded by two bootstrap sums
(`supNorm_sum_classVals_sub_le`), so it exceeds `2 t √n` with conditional probability below
`1/8`, and the Lévy-type inequality with Problem 2.3.2
(`forall_le_two_mul_of_measure_lt_sum_resample`) applies. -/
theorem forall_envSup_le_of_bootLawLInf_lt (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} [NeZero n] (x : Fin n → 𝒳) (t : ℝ)
    (hL : bootLawLInf hG x {z | t < ‖z‖} < 16⁻¹)
    (hB : 2 * (Finset.univ.filter fun b => 2 * ENNReal.ofReal (t * √(n : ℝ)) <
      envSup 𝓖 (x b)).card ≤ n) (a : Fin n) :
    envSup 𝓖 (x a) ≤ 4 * ENNReal.ofReal (t * √(n : ℝ)) := by
  classical
  have := h𝓖c.to_subtype
  set U := unifLaw (id : (Fin n → Fin n) → _) with hU
  set c : ℝ≥0∞ := 2 * ENNReal.ofReal (t * √(n : ℝ)) with hc
  have hc2 : c / 2 = ENNReal.ofReal (t * √(n : ℝ)) := by
    rw [hc, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  set S := {p : (Fin n → Fin n) × (Fin n → Fin n) |
    c < supNorm (∑ j, (classVals 𝓖 x (p.1 j) - classVals 𝓖 x (p.2 j)))} with hS
  set T := {I : Fin n → Fin n | ENNReal.ofReal (t * √(n : ℝ)) < bootSupSum 𝓖 x I} with hT
  have hsub : S ⊆ (T ×ˢ univ) ∪ (univ ×ˢ T) := by
    intro p hp
    by_contra hp'
    simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or, hT, mem_ofPred_eq,
      not_lt] at hp'
    have := (supNorm_sum_classVals_sub_le x p.1 p.2).trans (add_le_add hp'.1 hp'.2)
    rw [← hc2, ENNReal.add_halves] at this
    exact absurd hp (not_lt.2 this)
  have hUS : (U.prod U) S ≤ 2 * U T := by
    calc (U.prod U) S ≤ (U.prod U) (T ×ˢ univ) + (U.prod U) (univ ×ˢ T) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = 2 * U T := by
          rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul, two_mul]
  have hUT : U T ≤ bootLawLInf hG x {z | t < ‖z‖} :=
    unifLaw_lt_bootSupSum_le_bootLawLInf h𝓖𝓕 hG x t
  have hq : 8 * (U.prod U) S < 1 := by
    calc 8 * (U.prod U) S ≤ 8 * (2 * bootLawLInf hG x {z | t < ‖z‖}) := by
          gcongr
          exact hUS.trans (by gcongr)
      _ = 16 * bootLawLInf hG x {z | t < ‖z‖} := by rw [← mul_assoc]; norm_num
      _ < 16 * 16⁻¹ := ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hL
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hB' : 2 * (Finset.univ.filter fun b => c < supNorm (classVals 𝓖 x b)).card ≤ n := by
    simp only [supNorm_classVals]
    exact hB
  have h := forall_le_two_mul_of_measure_lt_sum_resample isSupNormLike_supNorm
    (classVals 𝓖 x) c hq hB' a
  rw [supNorm_classVals] at h
  calc envSup 𝓖 (x a) ≤ 2 * c := h
    _ = 4 * ENNReal.ofReal (t * √(n : ℝ)) := by rw [hc, ← mul_assoc]; norm_num

end Deterministic

/-! ### The envelope is square integrable under statement (iii) -/

section Core

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **The envelope is square integrable when the bootstrap converges almost surely**
(van der Vaart and Wellner (2023), Theorem 3.7.2, (iii) ⇒ (i), the moment condition; the
almost sure form of the argument on p. 496): on the canonical space, let `𝓖 ⊆ 𝓕` be a
countable class of measurable functions, `G` a finite envelope of `𝓕`, and suppose that for
almost every data sequence the conditional law of the Efron bootstrap process `Ĝₙ` given the
data converges to some Borel probability measure `ν` in the bounded Lipschitz metric. Then
`P F² < ∞` for `F = envSup 𝓖`.

Proof: fix `t` with `ν(‖z‖ > t − 1) < 1/32` and `m₀` with `P(F > m₀) < 1/2`. Almost surely,
eventually `P_M(‖Ĝₙ‖ > t) < 1/16` (`measureReal_lt_norm_le_add_dBL`) and, by the strong law
of large numbers for `1{F > m₀}`, fewer than half of `F(X₀), …, F(X_{n−1})` exceed `m₀`, hence
fewer than half exceed `2 t √n ≥ m₀`. Given the data, `forall_envSup_le_of_bootLawLInf_lt`
gives `F(Xₐ) ≤ 4 t √n` for every `a < n`, so `F(Xₙ)² / (32 t²) < n + 1` eventually, and
Problem 2.9.4 (`lintegral_ne_top_of_ae_eventually_lt`) concludes. -/
theorem lintegral_envSup_sq_ne_top_of_ae_tendsto_dBL_bootLawLInf (h𝓖𝓕 : 𝓖 ⊆ 𝓕)
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h : ∀ᵐ ω ∂canonLaw P, Tendsto (fun n =>
      dBL (bootLawLInf hG (fun i : Fin n => canonSample i ω)) ν) atTop (𝓝 0)) :
    ∫⁻ z, envSup 𝓖 z ^ 2 ∂P ≠ ∞ := by
  set F := envSup 𝓖 with hF
  have hFm : Measurable F := measurable_envSup h𝓖c h𝓖m
  have hFfin : ∀ z, F z ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (envSup_le_ofReal h𝓖𝓕 hG z)
  -- the level `t`
  set e0 : ℝ≥0∞ := 16⁻¹ / 2 with he0_def
  have he0 : 0 < e0 := ENNReal.div_pos (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
    ENNReal.ofNat_ne_top
  have he0t : e0 ≠ ⊤ := ENNReal.div_ne_top (ENNReal.inv_ne_top.2 (by norm_num)) two_ne_zero
  obtain ⟨k0, hk0⟩ : ∃ k : ℕ, ν {z | (k : ℝ) < ‖z‖} < e0 := by
    have hanti : Antitone fun k : ℕ => {z : LInf 𝓕 | (k : ℝ) < ‖z‖} := fun a b hab z hz => by
      simp only [mem_ofPred_eq] at hz ⊢
      exact lt_of_le_of_lt (by exact_mod_cast hab) hz
    have hI : (⋂ k : ℕ, {z : LInf 𝓕 | (k : ℝ) < ‖z‖}) = ∅ := by
      ext z
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      exact exists_nat_ge ‖z‖
    have ht := tendsto_measure_iInter_atTop (μ := ν) (fun k =>
      (measurableSet_lt measurable_const continuous_norm.measurable).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [hI, measure_empty] at ht
    exact (ht.eventually (gt_mem_nhds he0)).exists
  set t : ℝ := k0 + 1 with ht_def
  have ht1 : 1 ≤ t := by rw [ht_def]; linarith [(Nat.cast_nonneg k0 : (0 : ℝ) ≤ k0)]
  have ht0 : 0 < t := by linarith
  -- the level `m₀` for the count
  obtain ⟨m0, hm0⟩ : ∃ m : ℕ, P {z | (m : ℝ≥0∞) < F z} < 2⁻¹ := by
    have hT := tendsto_measure_iInter_atTop (μ := P) (s := fun m : ℕ => {z | (m : ℝ≥0∞) <
      F z}) (fun m => (measurableSet_lt measurable_const hFm).nullMeasurableSet)
      (fun m m' hmm' z hz => (show (m : ℝ≥0∞) < F z from
        lt_of_le_of_lt (by exact_mod_cast hmm') hz)) ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ m : ℕ, {z | (m : ℝ≥0∞) < F z}) = ∅ := by
      ext z
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (hFfin z)
      exact ⟨m, hm.le⟩
    rw [hempty, measure_empty] at hT
    exact (hT.eventually (gt_mem_nhds (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top))).exists
  set A : Set 𝒳 := {z | (m0 : ℝ≥0∞) < F z} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hFm
  have hPA : P.real A < 1 / 2 := by
    rw [measureReal_def, one_div]
    have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
      (ENNReal.inv_ne_top.2 two_ne_zero)).2 hm0
    rwa [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at this
  -- the strong law for `1{F > m₀}`
  set Y : ℕ → (ℕ → 𝒳) → ℝ := fun i ω => A.indicator 1 (canonSample i ω) with hY
  have hIm : Measurable (A.indicator (1 : 𝒳 → ℝ)) := measurable_one.indicator hAm
  have hYint : Integrable (Y 0) (canonLaw P) :=
    Integrable.of_bound (hIm.comp (measurable_canonSample 0)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        by_cases hω : canonSample 0 ω ∈ A <;> simp [hY, hω])
  have hslln := strong_law_ae_real Y hYint
    (fun i j hij => ((iIndepFun_canonSample P).comp (fun _ => A.indicator (1 : 𝒳 → ℝ))
      (fun _ => hIm)).indepFun hij)
    (fun i => (identDistrib_canonSample P i).comp hIm)
  have hmean : ∫ ω, Y 0 ω ∂canonLaw P = P.real A := by
    have h1 := integral_map (μ := canonLaw P) (measurable_canonSample 0).aemeasurable
      (f := A.indicator (1 : 𝒳 → ℝ)) hIm.aestronglyMeasurable
    rw [map_canonSample, integral_indicator_one hAm] at h1
    exact h1.symm
  -- the normalized square of the envelope
  set V : 𝒳 → ℝ≥0∞ := fun z => ENNReal.ofReal ((F z).toReal ^ 2 / (32 * t ^ 2)) with hV
  have hVm : Measurable V :=
    ((hFm.ennreal_toReal.pow_const 2).div_const _).ennreal_ofReal
  have hgrow : ∀ᵐ ω ∂canonLaw P, ∀ᶠ n : ℕ in atTop, V (ω n) < n + 1 := by
    filter_upwards [h, hslln] with ω hω hsω
    rw [hmean] at hsω
    have hd := (hω.comp (tendsto_add_atTop_nat 1)).eventually
      (gt_mem_nhds (ENNReal.toReal_pos he0.ne' he0t))
    have hs := (hsω.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hPA)
    filter_upwards [hd, hs, eventually_ge_atTop (m0 ^ 2)] with n hdn hsn hmn
    simp only [Function.comp_apply] at hdn hsn
    set x : Fin (n + 1) → 𝒳 := fun i => canonSample i ω with hx
    -- the conditional law of the bootstrap process puts mass `< 1/16` beyond `t`
    have hL : bootLawLInf hG x {z | t < ‖z‖} < 16⁻¹ := by
      have h1 := measureReal_lt_norm_le_add_dBL (bootLawLInf hG x) ν t
      have ht1' : t - 1 = (k0 : ℝ) := by rw [ht_def]; ring
      rw [ht1'] at h1
      calc bootLawLInf hG x {z | t < ‖z‖}
          = ENNReal.ofReal ((bootLawLInf hG x).real {z | t < ‖z‖}) :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (ν.real {z | (k0 : ℝ) < ‖z‖} + dBL (bootLawLInf hG x) ν) :=
            ENNReal.ofReal_le_ofReal h1
        _ ≤ ν {z | (k0 : ℝ) < ‖z‖} + ENNReal.ofReal (dBL (bootLawLInf hG x) ν) := by
            rw [ENNReal.ofReal_add measureReal_nonneg (dBL_nonneg _ _), measureReal_def,
              ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ < e0 + e0 := by
            refine ENNReal.add_lt_add hk0 ?_
            rw [← ENNReal.ofReal_toReal he0t]
            exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos he0.ne' he0t)).2 hdn
        _ = 16⁻¹ := ENNReal.add_halves _
    -- fewer than half of the observations are large
    have hsqrt : (m0 : ℝ) ≤ t * √((n + 1 : ℕ) : ℝ) := by
      have h1 : (m0 : ℝ) ≤ √((n + 1 : ℕ) : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        exact_mod_cast (hmn.trans (Nat.le_succ n))
      exact h1.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) ht1)
    have hcard : ((Finset.univ.filter fun b : Fin (n + 1) => x b ∈ A).card : ℝ) =
        ∑ i ∈ Finset.range (n + 1), Y i ω := by
      rw [Finset.card_filter, Nat.cast_sum,
        ← Fin.sum_univ_eq_sum_range (fun i => Y i ω) (n + 1)]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb' : canonSample (b : ℕ) ω ∈ A <;> simp [hY, hx, hb']
    have hsubF : (Finset.univ.filter fun b : Fin (n + 1) =>
        2 * ENNReal.ofReal (t * √((n + 1 : ℕ) : ℝ)) < envSup 𝓖 (x b)) ⊆
        Finset.univ.filter fun b : Fin (n + 1) => x b ∈ A := by
      intro b hb'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
      show (m0 : ℝ≥0∞) < F (x b)
      refine lt_of_le_of_lt ?_ hb'
      calc (m0 : ℝ≥0∞) = ENNReal.ofReal (m0 : ℝ) := (ENNReal.ofReal_natCast m0).symm
        _ ≤ ENNReal.ofReal (t * √((n + 1 : ℕ) : ℝ)) := ENNReal.ofReal_le_ofReal hsqrt
        _ ≤ 2 * ENNReal.ofReal (t * √((n + 1 : ℕ) : ℝ)) :=
            le_mul_of_one_le_left' one_le_two
    have h2 : 2 * ((Finset.univ.filter fun b : Fin (n + 1) => x b ∈ A).card : ℝ) <
        ((n + 1 : ℕ) : ℝ) := by
      rw [hcard]
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hpos] at hsn
      linarith
    have h3 : 2 * (Finset.univ.filter fun b : Fin (n + 1) => x b ∈ A).card ≤ n + 1 := by
      exact_mod_cast h2.le
    have hB : 2 * (Finset.univ.filter fun b : Fin (n + 1) =>
        2 * ENNReal.ofReal (t * √((n + 1 : ℕ) : ℝ)) < envSup 𝓖 (x b)).card ≤ n + 1 :=
      le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsubF)) h3
    -- every observation, in particular the last, is at most `4 t √(n + 1)`
    have hlast := forall_envSup_le_of_bootLawLInf_lt h𝓖𝓕 h𝓖c hG x t hL hB (Fin.last n)
    have hxl : x (Fin.last n) = ω n := rfl
    rw [hxl] at hlast
    have hr : (F (ω n)).toReal ≤ 4 * (t * √((n + 1 : ℕ) : ℝ)) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      exact hlast
    have hsq : (F (ω n)).toReal ^ 2 ≤ 16 * t ^ 2 * ((n : ℝ) + 1) := by
      have h0 : 0 ≤ (F (ω n)).toReal := ENNReal.toReal_nonneg
      have h1 := pow_le_pow_left₀ h0 hr 2
      have h2 : (4 * (t * √((n + 1 : ℕ) : ℝ))) ^ 2 = 16 * t ^ 2 * ((n : ℝ) + 1) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        push_cast
        ring
      linarith
    show ENNReal.ofReal ((F (ω n)).toReal ^ 2 / (32 * t ^ 2)) < (n : ℝ≥0∞) + 1
    have hn1 : ((n : ℝ≥0∞) + 1) = ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    rw [hn1, ENNReal.ofReal_lt_ofReal_iff (by positivity), div_lt_iff₀ (by positivity)]
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    nlinarith [pow_pos ht0 2]
  have hfin := lintegral_ne_top_of_ae_eventually_lt P hVm hgrow
  have hFV : (fun z => F z ^ 2) = fun z => ENNReal.ofReal (32 * t ^ 2) * V z := by
    funext z
    simp only [hV]
    rw [← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hFfin z)]
  rw [hFV, lintegral_const_mul _ hVm]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin

end Core

/-! ### Theorem 3.7.2, (iii) ⇒ (i) -/

section Converse

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- An envelope `H ∈ L₂(P)` gives `P‖f − Pf‖²_𝓕 < ∞`, through
`‖f − Pf‖_𝓕 ≤ H + P H` (`centeredSup_le_ofReal_of_envelope`). -/
theorem lintegral_centeredSup_sq_ne_top_of_memLp_two_envelope {H : 𝒳 → ℝ} (hH2 : MemLp H 2 P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) : ∫⁻ z, centeredSup P 𝓕 z ^ 2 ∂P ≠ ∞ := by
  have hHi : Integrable H P := hH2.integrable one_le_two
  set c := ∫ y, H y ∂P with hc
  have hint : Integrable (fun z => (H z + c) ^ 2) P := (hH2.add (memLp_const c)).integrable_sq
  refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne (lintegral_mono fun z => ?_)
  have h1 := centeredSup_le_ofReal_of_envelope hHi hH subset_rfl z
  show centeredSup P 𝓕 z ^ 2 ≤ ENNReal.ofReal ((H z + c) ^ 2)
  by_cases hz : 0 ≤ H z + c
  · rw [ENNReal.ofReal_pow hz]
    gcongr
  · have h0 : centeredSup P 𝓕 z = 0 :=
      nonpos_iff_eq_zero.1 (h1.trans_eq (ENNReal.ofReal_eq_zero.2 (not_le.1 hz).le))
    rw [h0]
    simp

/-- **An envelope in `L₂(P)` from the almost sure bootstrap** (Theorem 3.7.2, (iii) ⇒ (i),
p. 494, the moment condition): for a pointwise measurable class (Example 2.3.4, p. 174) with a
finite envelope `G`, if for almost every data sequence `d_BL(L(Ĝₙ | X), ν) → 0` for some Borel
probability measure `ν`, then `F = sup_{g ∈ 𝓖} |g|` over the countable subclass `𝓖` is an
envelope of `𝓕` in `L₂(P)` (`lintegral_envSup_sq_ne_top_of_ae_tendsto_dBL_bootLawLInf`; every
`f ∈ 𝓕` is a pointwise limit of members of `𝓖`). -/
theorem exists_memLp_two_envelope_of_ae_tendsto_dBL_bootLawLInf
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h : ∀ᵐ ω ∂canonLaw P, Tendsto (fun n =>
      dBL (bootLawLInf hG (fun i : Fin n => canonSample i ω)) ν) atTop (𝓝 0)) :
    ∃ H : 𝒳 → ℝ, MemLp H 2 P ∧ ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z := by
  obtain ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have h𝓖m : ∀ g ∈ 𝓖, Measurable g := fun g hg => hFm g (h𝓖𝓕 hg)
  have hF2 := lintegral_envSup_sq_ne_top_of_ae_tendsto_dBL_bootLawLInf h𝓖𝓕 h𝓖c h𝓖m hG h
  have hFm' : Measurable (envSup 𝓖) := measurable_envSup h𝓖c h𝓖m
  have hFfin : ∀ z, envSup 𝓖 z ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (envSup_le_ofReal h𝓖𝓕 hG z)
  refine ⟨fun z => (envSup 𝓖 z).toReal, ?_, fun f hf z => ?_⟩
  · rw [memLp_two_iff_integrable_sq hFm'.ennreal_toReal.aestronglyMeasurable]
    have hint := integrable_toReal_of_lintegral_ne_top (hFm'.pow_const 2).aemeasurable hF2
    refine hint.congr (Eventually.of_forall fun z => ?_)
    simp only [ENNReal.toReal_pow]
  · obtain ⟨g, hg𝓖, hgf⟩ := happrox f hf
    have hle : ∀ m, |g m z| ≤ (envSup 𝓖 z).toReal := fun m => by
      have h1 : ‖g m z‖ₑ ≤ envSup 𝓖 z :=
        le_iSup₂_of_le (f := fun (g : 𝒳 → ℝ) (_ : g ∈ 𝓖) => ‖g z‖ₑ) (g m) (hg𝓖 m) le_rfl
      rw [← Real.norm_eq_abs, ← toReal_eNorm]
      exact ENNReal.toReal_mono (hFfin z) h1
    exact le_of_tendsto' ((continuous_abs.tendsto _).comp (hgf z)) hle

/-- **Theorem 3.7.2, (iii) ⇒ (i), the moment condition** (van der Vaart and Wellner (2023),
p. 494): for a pointwise measurable class (Example 2.3.4, p. 174) with a finite envelope `G`,
if the Efron bootstrap process satisfies `ProdCondWeakConvOuterAS` for some Borel probability
measure `ν`, then `P‖f − Pf‖²_𝓕 < ∞`. Only the first clause
(`sup_{h ∈ BL₁} |E_M h(Ĝₙ) − ∫ h dν| →as* 0`) is used; the a.e. form of that clause alone is
`exists_memLp_two_envelope_of_ae_tendsto_dBL_bootLawLInf`. -/
theorem lintegral_centeredSup_sq_ne_top_of_prodCondWeakConvOuterAS_bootProcLInf
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h : ProdCondWeakConvOuterAS (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
      (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν) :
    ∫⁻ z, centeredSup P 𝓕 z ^ 2 ∂P ≠ ∞ := by
  have hae : ∀ᵐ ω ∂canonLaw P, Tendsto (fun n =>
      dBL (bootLawLInf hG (fun i : Fin n => canonSample i ω)) ν) atTop (𝓝 0) := by
    filter_upwards [(TendstoAlmostUniformly.tendstoOuterAS (μ := canonLaw P) h.1).tendstoAS]
      with ω hω
    refine hω.congr fun n => ?_
    exact condBLDist_bootProcLInf hG (fun ω (i : Fin n) => canonSample i ω) ν ω
  obtain ⟨H, hH2, hH⟩ := exists_memLp_two_envelope_of_ae_tendsto_dBL_bootLawLInf hpm hG hae
  exact lintegral_centeredSup_sq_ne_top_of_memLp_two_envelope hH2 hH

/-- **Theorem 3.7.2, (iii) ⇒ (i)** (van der Vaart and Wellner (2023), p. 494), under the book's
finite envelope: for a nonempty pointwise measurable class (Example 2.3.4, p. 174) with a
finite envelope `G`, if the Efron bootstrap process satisfies `ProdCondWeakConvOuterAS` (both
clauses of (iii)) with a tight Borel limit `ν`, then `𝓕` is `P`-Donsker and
`P‖f − Pf‖²_𝓕 < ∞`. The Donsker property is Theorem 3.7.1, (iii) ⇒ (i)
(`isDonsker_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope`), reached through
`ProdCondWeakConvOuterAS.prodCondWeakConvOuterProb`; the moment condition is
`lintegral_centeredSup_sq_ne_top_of_prodCondWeakConvOuterAS_bootProcLInf`. -/
theorem isDonsker_and_lintegral_centeredSup_sq_of_prodCondWeakConvOuterAS_bootProcLInf
    [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : ProdCondWeakConvOuterAS (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
      (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν) :
    IsDonsker P 𝓕 ∧ ∫⁻ z, centeredSup P 𝓕 z ^ 2 ∂P ≠ ∞ :=
  ⟨isDonsker_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope hpm hG htight
    (h.prodCondWeakConvOuterProb (Eventually.of_forall fun n ω =>
      aemeasurable_bootProcLInf (X := canonSample) hG n ω)),
    lintegral_centeredSup_sq_ne_top_of_prodCondWeakConvOuterAS_bootProcLInf hpm hG h⟩

end Converse

/-! ### Theorem 3.7.2 -/

section Equivalence

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **Theorem 3.7.2, (i) ⇒ (iii), for the predicate `IsDonsker`** (van der Vaart and Wellner
(2023), p. 494): for a nonempty pointwise measurable class (Example 2.3.4, p. 174) with a
finite envelope `G`, if `𝓕` is `P`-Donsker and `P‖f − Pf‖²_𝓕 < ∞`, then the Efron bootstrap
process satisfies `ProdCondWeakConvOuterAS` with some tight Borel limit (in the proof, the
Donsker limit; the statement does not record this). Proof:
the Donsker property gives an integrable envelope `H`
(`IsDonsker.exists_integrable_envelope_of_envelope`), so `‖f − Pf‖_𝓕 + P H` is an envelope in
`L₂(P)`, `𝓕` is `IsDonskerL2` (`IsDonsker.isDonskerL2`), and
`exists_weakConv_and_prodCondWeakConvOuterAS_bootProcLInf` applies. The bootstrap process
does not depend on the envelope used to place it in `ℓ^∞(𝓕)`. -/
theorem IsDonsker.exists_prodCondWeakConvOuterAS_bootProcLInf_of_lintegral_centeredSup_sq
    [Nonempty 𝓕] (hD : IsDonsker P 𝓕) (hc2 : ∫⁻ z, centeredSup P 𝓕 z ^ 2 ∂P ≠ ∞)
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ProdCondWeakConvOuterAS (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
        (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν := by
  obtain ⟨H, hHi, hH⟩ := hD.exists_integrable_envelope_of_envelope hpm hG
  -- an envelope in `L₂(P)`: `‖f − Pf‖_𝓕 + P H`
  set c := centeredSup P 𝓕 with hc
  have hcm : Measurable c := measurable_centeredSup_of_envelope hpm hHi hH
  have hcfin : ∀ z, c z ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (centeredSup_le_ofReal_of_envelope hHi hH subset_rfl z)
  set H' : 𝒳 → ℝ := fun z => (c z).toReal + ∫ y, H y ∂P with hH'def
  have hH' : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H' z := fun f hf z => by
    calc |f z| ≤ |f z - ∫ y, f y ∂P| + |∫ y, f y ∂P| := by
          have := abs_add_le (f z - ∫ y, f y ∂P) (∫ y, f y ∂P)
          simpa using this
      _ ≤ H' z := add_le_add (abs_sub_integral_le_toReal_centeredSup hf (hcfin z))
          (abs_integral_le_integral_of_envelope hHi hH hf)
  have hcL2 : MemLp (fun z => (c z).toReal) 2 P := by
    rw [memLp_two_iff_integrable_sq hcm.ennreal_toReal.aestronglyMeasurable]
    have hint := integrable_toReal_of_lintegral_ne_top ((hcm.pow_const 2).aemeasurable) hc2
    refine hint.congr (Eventually.of_forall fun z => ?_)
    simp only [ENNReal.toReal_pow]
  have hH'2 : MemLp H' 2 P := hcL2.add (memLp_const _)
  -- the `L₂(P)` form of the Donsker property
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hpm.1 f hf)
  obtain ⟨-, hnet, haec⟩ := hD.isDonskerL2 hpm.1 hf2
    (fun f hf => abs_integral_le_integral_of_envelope hHi hH hf)
  have hP0 : (canonLaw P).map (canonSample 0) = P := map_canonSample P 0
  obtain ⟨ν, hν, htight, -, hboot⟩ := exists_weakConv_and_prodCondWeakConvOuterAS_bootProcLInf
    measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P) hpm
    (by rw [hP0]; exact hH'2) hH' (by rw [hP0]; exact hnet) (by rw [hP0]; exact haec)
  exact ⟨ν, hν, htight, hboot⟩

/-- **Theorem 3.7.2, (i) ⇔ (iii)** (van der Vaart and Wellner (2023), p. 494), under the book's
finite envelope: for a nonempty pointwise measurable class (Example 2.3.4, p. 174) with a
finite envelope `G`, `𝓕` is `P`-Donsker with `P‖f − Pf‖²_𝓕 < ∞` if and only if the Efron
bootstrap process satisfies `ProdCondWeakConvOuterAS` (both clauses of (iii), in the book's
outer almost sure modes) with a tight Borel limit (the book: the `P`-Brownian bridge). -/
theorem isDonsker_and_lintegral_centeredSup_sq_iff_exists_prodCondWeakConvOuterAS_bootProcLInf
    [Nonempty 𝓕] (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    (IsDonsker P 𝓕 ∧ ∫⁻ z, centeredSup P 𝓕 z ^ 2 ∂P ≠ ∞) ↔
      ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterAS (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
          (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν := by
  constructor
  · rintro ⟨hD, hc2⟩
    exact hD.exists_prodCondWeakConvOuterAS_bootProcLInf_of_lintegral_centeredSup_sq hc2 hpm hG
  · rintro ⟨ν, hν, htight, h⟩
    have : IsProbabilityMeasure ν := hν
    exact isDonsker_and_lintegral_centeredSup_sq_of_prodCondWeakConvOuterAS_bootProcLInf hpm hG
      htight h

/-- **Theorem 3.7.2** (van der Vaart and Wellner (2023), p. 494), under the book's finite
envelope: for a nonempty pointwise measurable class (Example 2.3.4, p. 174) with a finite
envelope `G`, the following are equivalent: (i) `𝓕` is `P`-Donsker (`IsDonsker`, p. 130) and
`P‖f − Pf‖²_𝓕 < ∞`; (ii) for some integrable envelope `H` (which only places the process in
`ℓ^∞(𝓕)`), the Poisson multiplier process `Ŷₙ = n^{-1/2} ∑ (M_{Nₙ,i} − 1)(δ_{Xᵢ} − P)`
satisfies `ProdCondWeakConvOuterAS` with a tight Borel limit; (iii) the Efron bootstrap process
`Ĝₙ` satisfies `ProdCondWeakConvOuterAS` with a tight Borel limit.

(i) ⇔ (ii) is Theorem 2.9.7 for the multipliers `Po(1) − 1`
(`isDonsker_and_lintegral_centeredSup_sq_iff_exists_prodCondWeakConvOuterAS`), as in the book;
(i) ⇔ (iii) is
`isDonsker_and_lintegral_centeredSup_sq_iff_exists_prodCondWeakConvOuterAS_bootProcLInf`.
Deviations: pointwise measurability and nonemptiness, the integrable envelope in (ii), and a
tight limit in place of the `P`-Brownian bridge (as for Theorem 3.7.1,
`tfae_isDonsker_poissonMultProc_bootProcLInf_of_envelope`). -/
theorem tfae_isDonsker_poissonMultProc_bootProcLInf_outerAS_of_envelope [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    List.TFAE [IsDonsker P 𝓕 ∧ ∫⁻ z, centeredSup P 𝓕 z ^ 2 ∂P ≠ ∞,
      ∃ H : 𝒳 → ℝ, ∃ hHi : Integrable H P, ∃ hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z,
        ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterAS (canonLaw P)
          (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
          (fun n ω ξ => multProcCenteredLInf P hHi hH
            (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν,
      ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterAS (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
          (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν] := by
  tfae_have 1 → 2 := fun ⟨hD, hc2⟩ => by
    obtain ⟨H, hHi, hH⟩ := hD.exists_integrable_envelope_of_envelope hpm hG
    exact ⟨H, hHi, hH, (isDonsker_and_lintegral_centeredSup_sq_iff_exists_prodCondWeakConvOuterAS
      hpm hHi hH poissonMultLaw integral_poissonMultLaw integral_sq_poissonMultLaw
      lorentzNorm_poissonMultLaw_ne_top).1 ⟨hD, hc2⟩⟩
  tfae_have 2 → 1 := fun ⟨H, hHi, hH, h⟩ =>
    (isDonsker_and_lintegral_centeredSup_sq_iff_exists_prodCondWeakConvOuterAS hpm hHi hH
      poissonMultLaw integral_poissonMultLaw integral_sq_poissonMultLaw
      lorentzNorm_poissonMultLaw_ne_top).2 h
  tfae_have 1 ↔ 3 :=
    isDonsker_and_lintegral_centeredSup_sq_iff_exists_prodCondWeakConvOuterAS_bootProcLInf hpm hG
  tfae_finish

end Equivalence

/-! ### Non-vacuity -/

section Examples

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

/-- **Non-vacuity of Theorem 3.7.2 under a finite envelope**
(`tfae_isDonsker_poissonMultProc_bootProcLInf_outerAS_of_envelope`): for every law `P` on `ℝ`,
the rational half-line indicators `1_{[q, ∞)}` with the finite envelope `G(z) = 1 + z²` (not
`P`-integrable when `P` is, for instance, a Cauchy law) satisfy its hypotheses, and all three
statements hold: the class is `P`-Donsker with `P‖f − Pf‖²_𝓕 < ∞`
(`isDonsker_and_exists_prodCondWeakConvOuterAS_ratHalfLine`), the Poisson multiplier process
and the Efron bootstrap process converge conditionally outer almost surely. In particular the
hypotheses of the converse
`isDonsker_and_lintegral_centeredSup_sq_of_prodCondWeakConvOuterAS_bootProcLInf` are
satisfiable with a non-integrable envelope argument `G` (non-integrability for a Cauchy law is
not proved here). The class also has the integrable envelope `1`, so this does not exercise a
class without an integrable envelope. -/
theorem tfae_isDonsker_poissonMultProc_bootProcLInf_outerAS_ratHalfLine_of_envelope
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    (IsDonsker P ratHalfLineClass ∧ ∫⁻ z, centeredSup P ratHalfLineClass z ^ 2 ∂P ≠ ∞) ∧
      (∃ H : ℝ → ℝ, ∃ hHi : Integrable H P, ∃ hH : ∀ f ∈ ratHalfLineClass, ∀ z, |f z| ≤ H z,
        ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterAS (canonLaw P)
          (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
          (fun n ω ξ => multProcCenteredLInf P hHi hH
            (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν) ∧
      ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterAS (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
          (fun n ω I => bootProcLInf ratHalfLineClass_le_one_add_sq
            (fun i : Fin n => canonSample i ω) I) atTop ν := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  have hpm := (isPointwiseMeasurable_ratHalfLineClass_and_isDonsker P).1
  have h1 := (isDonsker_and_exists_prodCondWeakConvOuterAS_ratHalfLine P).1
  have h := tfae_isDonsker_poissonMultProc_bootProcLInf_outerAS_of_envelope (P := P) hpm
    ratHalfLineClass_le_one_add_sq
  exact ⟨h1, (h.out 1 2).1 h1, (h.out 1 3).1 h1⟩

end Examples

end EmpiricalProcess
