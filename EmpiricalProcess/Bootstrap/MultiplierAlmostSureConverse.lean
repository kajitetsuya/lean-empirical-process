/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.MultiplierAlmostSure
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeIff
import EmpiricalProcess.Donsker.GlivenkoCantelliEnvelope
import EmpiricalProcess.Donsker.CharacterizationMeanPointwise

/-!
# The conditional multiplier CLT almost surely: the converse and the equivalence

van der Vaart and Wellner (2023), Theorem 2.9.7, (ii) ⇒ (i) (p. 273), and the theorem as an
equivalence, on the canonical space `(𝒳^∞, P^∞)`, with Problem 2.9.4 (p. 277) in the form used.
Page numbers are printed pages.

## Method (the book's)

Write `Zᵢ = δ_{Xᵢ} − P` and `c(x) = ‖f(x) − Pf‖_𝓕` (`centeredSup`).

1. `L(‖z‖ > t) ≤ ν(‖z‖ > t − 1) + d_BL(L, ν)` for laws `L`, `ν` on `ℓ^∞(𝓕)`
   (`measureReal_lt_norm_le_add_dBL`; the book uses Lipschitz approximations of the indicator
   and the portmanteau theorem).
2. `ξₙ Zₙ = √(n+1) 𝔾'ₙ₊₁ − √n 𝔾'ₙ`, so
   `P_ξ(|ξₙ| c(Xₙ) > 2t √(n+1)) ≤ P_ξ(‖𝔾'ₙ₊₁‖ > t) + P_ξ(‖𝔾'ₙ‖ > t)`
   (`measure_lt_enorm_mul_centeredSup_le`).
3. Under the first clause of (ii), almost surely the right side is eventually below
   `P(ξ ≠ 0)/2` for a fixed large `t`, hence `c(Xₙ) < M √(n+1)` eventually for a fixed `M`.
4. The second Borel–Cantelli lemma and `V ≤ 1 + ∑ₙ 1{V ≥ n + 1}` give `P c² < ∞`
   (`lintegral_ne_top_of_ae_eventually_lt`, Problem 2.9.4).

## Main results

* `lintegral_centeredSup_sq_ne_top_of_ae_tendsto_dBL_multCondLaw`,
  `lintegral_centeredSup_sq_ne_top_of_prodCondWeakConvOuterAS`: **Theorem 2.9.7, (ii) ⇒ (i),
  the envelope condition** `P‖f − Pf‖²_𝓕 < ∞`.
* `isDonsker_and_lintegral_centeredSup_sq_iff_exists_prodCondWeakConvOuterAS`:
  **Theorem 2.9.7**, both directions.
* `isDonsker_and_exists_prodCondWeakConvOuterAS_ratHalfLine`: non-vacuity (rational half-line
  indicators, any `P` on `ℝ`, envelope `1`, Rademacher multipliers; both sides hold).

## A gap in the book's proof

The book concludes from `lim sup_n P_ξ(|ξₙ| ‖Zₙ‖_𝓕 > t √n) < 1` almost surely, for large `t`,
that `lim sup ‖Zₙ‖_𝓕 / √n < ∞` almost surely, "since `ξₙ` is distributed as `ξ₁`". This does
not follow when `ξ` has an atom at zero: for the law `(δ_{−√2} + 2 δ₀ + δ_{√2})/4` (mean zero,
variance one, bounded) `P(|ξ| a > t) ≤ 1/2 < 1` for every `a` and `t`, whatever the size of `a`.
The argument is repaired by using that the bound obtained, `2 P(‖𝔾‖_𝓕 ≥ t − 1)`, tends to zero
as `t → ∞`, and choosing `t` with it below `P(ξ ≠ 0)/2` (step 3); this is what is formalized.

## Deviations from the book

* Pointwise measurability (Example 2.3.4, p. 174) and an integrable envelope `H` (which places
  the process in `ℓ^∞(𝓕)`; under the Donsker property one exists whenever a finite envelope
  does, `IsDonsker.exists_integrable_envelope_of_envelope`) are assumed. The centered supremum is
  then measurable, so the book's `P*` is an ordinary integral.
* The envelope part uses only the first clause of (ii), only `P(ξ ≠ 0) > 0` of the multipliers,
  and any limit law `ν`.
* The Donsker part of (ii) ⇒ (i) is the in-probability converse (Theorem 2.9.6,
  `isDonsker_iff_exists_prodCondWeakConvOuterProb_multProcCenteredLInf_of_integrable`), reached
  through `ProdCondWeakConvOuterAS.prodCondWeakConvOuterProb`, as in the book.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### A tail bound from the bounded Lipschitz distance -/

section Tail

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- `L(‖z‖ > t) ≤ ν(‖z‖ > t − 1) + d_BL(L, ν)`, through the bounded Lipschitz function
`z ↦ max(0, min(1, ‖z‖ − t + 1))` (as in the proof of the portmanteau theorem). -/
theorem measureReal_lt_norm_le_add_dBL (L ν : Measure E) [IsProbabilityMeasure L]
    [IsProbabilityMeasure ν] (t : ℝ) :
    L.real {z | t < ‖z‖} ≤ ν.real {z | t - 1 < ‖z‖} + dBL L ν := by
  set h : E → ℝ := fun z => max 0 (min 1 (‖z‖ - (t - 1))) with hh
  have hLip0 : LipschitzWith 1 fun z : E => ‖z‖ - (t - 1) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right, dist_eq_norm]
      exact abs_norm_sub_norm_le a b
  have hLip : LipschitzWith 1 h := (hLip0.const_min 1).const_max 0
  have hb : ∀ z, |h z| ≤ 1 := fun z => by
    rw [abs_le]; constructor
    · linarith [le_max_left 0 (min 1 (‖z‖ - (t - 1)))]
    · exact max_le zero_le_one (min_le_left _ _)
  have hBL : h ∈ BL1 E := ⟨hb, hLip⟩
  have hm : Measurable h := hLip.continuous.measurable
  have hi : ∀ ρ : Measure E, IsProbabilityMeasure ρ → Integrable h ρ := fun ρ _ =>
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hS : MeasurableSet {z : E | t < ‖z‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hS' : MeasurableSet {z : E | t - 1 < ‖z‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have h1 : L.real {z | t < ‖z‖} ≤ ∫ z, h z ∂L := by
    rw [← integral_indicator_one hS]
    refine integral_mono ((integrable_const 1).indicator hS) (hi L inferInstance) fun z => ?_
    by_cases hz : z ∈ {z : E | t < ‖z‖}
    · rw [indicator_of_mem hz, Pi.one_apply]
      have : (1 : ℝ) ≤ ‖z‖ - (t - 1) := by simp only [mem_ofPred_eq] at hz; linarith
      simp only [hh, min_eq_left this, max_eq_right zero_le_one, le_refl]
    · rw [indicator_of_notMem hz]
      exact le_max_left _ _
  have h2 : ∫ z, h z ∂ν ≤ ν.real {z | t - 1 < ‖z‖} := by
    rw [← integral_indicator_one hS']
    refine integral_mono (hi ν inferInstance) ((integrable_const 1).indicator hS') fun z => ?_
    by_cases hz : z ∈ {z : E | t - 1 < ‖z‖}
    · rw [indicator_of_mem hz, Pi.one_apply]
      exact max_le zero_le_one (min_le_left _ _)
    · rw [indicator_of_notMem hz]
      have : ‖z‖ - (t - 1) ≤ 0 := by simp only [mem_ofPred_eq, not_lt] at hz; linarith
      simp only [hh]
      exact max_le le_rfl ((min_le_right _ _).trans this)
  have h3 := (abs_le.1 (abs_integral_sub_le_dBL (μ := L) (ν := ν) hBL)).2
  linarith

end Tail

/-! ### One multiplier term from two consecutive multiplier processes -/

section Increment

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {H : 𝒳 → ℝ}

/-- `√n 𝔾'ₙ f = ∑ᵢ ξᵢ (f(xᵢ) − Pf)`. -/
theorem sqrt_mul_multProcCenteredLInf_apply (hHi : Integrable H P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) {n : ℕ} (ξ : Fin n → ℝ) (x : Fin n → 𝒳) (f : 𝓕) :
    √(n : ℝ) * multProcCenteredLInf P hHi hH (fun i => (ξ i, x i)) f =
      ∑ i, ξ i * ((f : 𝒳 → ℝ) (x i) - ∫ y, (f : 𝒳 → ℝ) y ∂P) := by
  rw [multProcCenteredLInf_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne', one_mul]

/-- **One multiplier term** (proof of Theorem 2.9.7, (ii) ⇒ (i), p. 273): since
`ξₙ (δ_{xₙ} − P) = √(n+1) 𝔾'ₙ₊₁ − √n 𝔾'ₙ`, the event
`|ξₙ| ‖f(xₙ) − Pf‖_𝓕 > 2t √(n+1)` has conditional probability at most
`P_ξ(‖𝔾'ₙ₊₁‖ > t) + P_ξ(‖𝔾'ₙ‖ > t)`. -/
theorem measure_lt_enorm_mul_centeredSup_le (hHi : Integrable H P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) (R : Measure ℝ) [IsProbabilityMeasure R]
    (x : ℕ → 𝒳) (n : ℕ) (t : ℝ) :
    R {s | ENNReal.ofReal (2 * t * √((n : ℝ) + 1)) < ‖s‖ₑ * centeredSup P 𝓕 (x n)} ≤
      multCondLaw P hHi hH R (fun i : Fin (n + 1) => x i) {z | t < ‖z‖} +
        multCondLaw P hHi hH R (fun i : Fin n => x i) {z | t < ‖z‖} := by
  set ρ := Measure.pi fun _ : Fin (n + 1) => R with hρ
  set G1 : (Fin (n + 1) → ℝ) → LInf 𝓕 := fun ξ =>
    multProcCenteredLInf P hHi hH (fun i : Fin (n + 1) => (ξ i, x i)) with hG1
  set G0 : (Fin n → ℝ) → LInf 𝓕 := fun η =>
    multProcCenteredLInf P hHi hH (fun i : Fin n => (η i, x i)) with hG0
  have hG1c : Continuous G1 := continuous_multProcCenteredLInf_weights hHi hH _
  have hG0c : Continuous G0 := continuous_multProcCenteredLInf_weights hHi hH _
  have hS : MeasurableSet {z : LInf 𝓕 | t < ‖z‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hev : MeasurableSet {s : ℝ | ENNReal.ofReal (2 * t * √((n : ℝ) + 1)) <
      ‖s‖ₑ * centeredSup P 𝓕 (x n)} :=
    measurableSet_lt measurable_const (measurable_eNorm.mul_const _)
  -- the multiplier law as the law of the last coordinate
  have hlast : R {s | ENNReal.ofReal (2 * t * √((n : ℝ) + 1)) <
      ‖s‖ₑ * centeredSup P 𝓕 (x n)} = ρ {ξ | ENNReal.ofReal (2 * t * √((n : ℝ) + 1)) <
      ‖ξ (Fin.last n)‖ₑ * centeredSup P 𝓕 (x n)} :=
    ((measurePreserving_eval (fun _ : Fin (n + 1) => R) (Fin.last n)).measure_preimage
      hev.nullMeasurableSet).symm
  -- the first `n` coordinates
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n) with he
  have hmp : MeasurePreserving e ρ (R.prod (Measure.pi fun _ : Fin n => R)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => R) (Fin.last n)
  have hB : ρ {ξ | t < ‖G0 (Fin.init ξ)‖} =
      multCondLaw P hHi hH R (fun i : Fin n => x i) {z | t < ‖z‖} := by
    have hpre : {ξ : Fin (n + 1) → ℝ | t < ‖G0 (Fin.init ξ)‖} =
        e ⁻¹' (univ ×ˢ (G0 ⁻¹' {z | t < ‖z‖})) := by
      ext ξ
      simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, true_and]
      have : (e ξ).2 = Fin.init ξ := by
        funext j
        simp [he, Fin.init]
      rw [this]
    rw [hpre, hmp.measure_preimage (MeasurableSet.univ.prod (hS.preimage hG0c.measurable)
      |>.nullMeasurableSet), Measure.prod_prod, measure_univ, one_mul, multCondLaw,
      Measure.map_apply hG0c.measurable hS]
  have hA : ρ {ξ | t < ‖G1 ξ‖} =
      multCondLaw P hHi hH R (fun i : Fin (n + 1) => x i) {z | t < ‖z‖} := by
    rw [multCondLaw, Measure.map_apply hG1c.measurable hS]
    rfl
  rw [hlast, ← hA, ← hB]
  refine (measure_mono fun ξ hξ => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hξ ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h0⟩ := hcon
  rw [centeredSup, ENNReal.mul_iSup] at hξ
  obtain ⟨f, hξ⟩ := lt_iSup_iff.1 hξ
  rw [ENNReal.mul_iSup] at hξ
  obtain ⟨hf, hξ⟩ := lt_iSup_iff.1 hξ
  rw [← eNorm_mul, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff'] at hξ
  have hid : ξ (Fin.last n) * (f (x n) - ∫ y, f y ∂P) =
      √((n : ℝ) + 1) * G1 ξ ⟨f, hf⟩ - √(n : ℝ) * G0 (Fin.init ξ) ⟨f, hf⟩ := by
    rw [hG1, hG0, sqrt_mul_multProcCenteredLInf_apply, ← Nat.cast_succ,
      sqrt_mul_multProcCenteredLInf_apply, Fin.sum_univ_castSucc]
    simp [Fin.init]
  have hn1 : √(n : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hc1 : |G1 ξ ⟨f, hf⟩| ≤ t := by
    have := lp.norm_apply_le_norm ENNReal.top_ne_zero (G1 ξ) ⟨f, hf⟩
    rw [Real.norm_eq_abs] at this
    linarith
  have hc0 : |G0 (Fin.init ξ) ⟨f, hf⟩| ≤ t := by
    have := lp.norm_apply_le_norm ENNReal.top_ne_zero (G0 (Fin.init ξ)) ⟨f, hf⟩
    rw [Real.norm_eq_abs] at this
    linarith
  have ht : 0 ≤ t := (abs_nonneg _).trans hc1
  have hbound : |ξ (Fin.last n) * (f (x n) - ∫ y, f y ∂P)| ≤ 2 * t * √((n : ℝ) + 1) := by
    rw [hid]
    calc |√((n : ℝ) + 1) * G1 ξ ⟨f, hf⟩ - √(n : ℝ) * G0 (Fin.init ξ) ⟨f, hf⟩|
        ≤ |√((n : ℝ) + 1) * G1 ξ ⟨f, hf⟩| + |√(n : ℝ) * G0 (Fin.init ξ) ⟨f, hf⟩| :=
          abs_sub _ _
      _ = √((n : ℝ) + 1) * |G1 ξ ⟨f, hf⟩| + √(n : ℝ) * |G0 (Fin.init ξ) ⟨f, hf⟩| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (Real.sqrt_nonneg (n : ℝ))]
      _ ≤ √((n : ℝ) + 1) * t + √((n : ℝ) + 1) * t := by
          gcongr
      _ = 2 * t * √((n : ℝ) + 1) := by ring
  exact absurd hξ.1 (not_lt.2 hbound)

end Increment

/-! ### Almost sure growth and square integrability -/

section Growth

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]

/-- **Problem 2.9.4** (p. 277) in the form used here: if `V(Xₙ) < n + 1` eventually, almost
surely, for i.i.d. `Xₙ` with law `P` and measurable `V ≥ 0`, then `P V < ∞` (the second
Borel–Cantelli lemma and `V ≤ 1 + ∑ₙ 1{V ≥ n + 1}`). -/
theorem lintegral_ne_top_of_ae_eventually_lt {V : 𝒳 → ℝ≥0∞} (hV : Measurable V)
    (h : ∀ᵐ ω ∂canonLaw P, ∀ᶠ n : ℕ in atTop, V (ω n) < n + 1) : ∫⁻ x, V x ∂P ≠ ∞ := by
  set A : ℕ → Set (ℕ → 𝒳) := fun n => {ω | (n : ℝ≥0∞) + 1 ≤ V (ω n)} with hAdef
  have hBm : ∀ n : ℕ, MeasurableSet {x : 𝒳 | (n : ℝ≥0∞) + 1 ≤ V x} := fun n =>
    measurableSet_le measurable_const hV
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le measurable_const (hV.comp (measurable_pi_apply n))
  have hlim : canonLaw P (limsup A atTop) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h] with ω hω
    rw [mem_limsup_iff_frequently_mem, not_frequently]
    filter_upwards [hω] with n hn
    simp only [hAdef, mem_ofPred_eq, not_le]
    exact hn
  have hind : iIndepSet A (canonLaw P) := by
    rw [iIndepSet_iff_iIndep]
    refine iIndep_of_iIndep_of_le ((iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_canonSample P))
      fun i => MeasurableSpace.generateFrom_le ?_
    rintro _ rfl
    exact ⟨_, hBm i, rfl⟩
  have hsum : ∑' n, canonLaw P (A n) ≠ ∞ := by
    intro htop
    have := measure_limsup_eq_one hAm hind htop
    rw [hlim] at this
    exact zero_ne_one this
  have hAP : ∀ n : ℕ, canonLaw P (A n) = P {x | (n : ℝ≥0∞) + 1 ≤ V x} := fun n => by
    have h := Measure.map_apply (μ := canonLaw P) (measurable_canonSample n) (hBm n)
    rw [map_canonSample P n] at h
    exact h.symm
  simp only [hAP] at hsum
  refine (lt_of_le_of_lt ?_ (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
    lt_top_iff_ne_top.2 hsum⟩)).ne
  calc ∫⁻ x, V x ∂P
      ≤ ∫⁻ x, (1 + ∑' n : ℕ, {y | (n : ℝ≥0∞) + 1 ≤ V y}.indicator 1 x) ∂P := by
        refine lintegral_mono fun x => (le_one_add_tsum_indicator (V x)).trans_eq ?_
        congr 1
        refine tsum_congr fun n => ?_
        by_cases hx : (n : ℝ≥0∞) + 1 ≤ V x
        · simp only [hx, ↓reduceIte,
            indicator_of_mem (show x ∈ {y | (n : ℝ≥0∞) + 1 ≤ V y} from hx), Pi.one_apply]
        · simp only [hx, ↓reduceIte,
            indicator_of_notMem (show x ∉ {y | (n : ℝ≥0∞) + 1 ≤ V y} from hx)]
    _ = 1 + ∑' n : ℕ, P {x | (n : ℝ≥0∞) + 1 ≤ V x} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun n => (measurable_one.indicator (hBm n)).aemeasurable]
        simp only [lintegral_indicator_one (hBm _)]

end Growth

/-! ### Theorem 2.9.7, (ii) ⇒ (i): the envelope -/

section Converse

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

omit [IsProbabilityMeasure P] in
/-- The centered supremum is bounded by `H + P H` for an envelope `H`. -/
theorem centeredSup_le_ofReal_of_envelope {H : 𝒳 → ℝ} (hHi : Integrable H P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) {𝓗 : Set (𝒳 → ℝ)} (h𝓗 : 𝓗 ⊆ 𝓕) (z : 𝒳) :
    centeredSup P 𝓗 z ≤ ENNReal.ofReal (H z + ∫ y, H y ∂P) := by
  refine iSup₂_le fun f hf => ?_
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  calc |f z - ∫ y, f y ∂P| ≤ |f z| + |∫ y, f y ∂P| := abs_sub _ _
    _ ≤ H z + ∫ y, H y ∂P :=
        add_le_add (hH f (h𝓗 hf) z) (abs_integral_le_integral_of_envelope hHi hH (h𝓗 hf))

/-- For a pointwise measurable class (Example 2.3.4, p. 174) with an integrable envelope, the
centered supremum `‖f − Pf‖_𝓕` is measurable (it equals the supremum over the countable
subclass). -/
theorem measurable_centeredSup_of_envelope (hpm : IsPointwiseMeasurable 𝓕) {H : 𝒳 → ℝ}
    (hHi : Integrable H P) (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) :
    Measurable (centeredSup P 𝓕) := by
  obtain ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have h𝓖m : ∀ g ∈ 𝓖, Measurable g := fun g hg => hFm g (h𝓖𝓕 hg)
  have hVm := measurable_centeredSup (P := P) h𝓖c h𝓖m
  have hVi : ∫⁻ z, centeredSup P 𝓖 z ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (hHi.add (integrable_const (∫ y, H y ∂P))).lintegral_lt_top.ne
      (lintegral_mono fun z => centeredSup_le_ofReal_of_envelope hHi hH h𝓖𝓕 z)
  have hVne : ∀ z, centeredSup P 𝓖 z ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (centeredSup_le_ofReal_of_envelope hHi hH h𝓖𝓕 z)
  rw [centeredSup_eq_centeredSup_of_pointwise h𝓖𝓕 h𝓖m happrox hVm hVi hVne]
  exact hVm

/-- **Theorem 2.9.7, (ii) ⇒ (i), the envelope condition** (van der Vaart and Wellner (2023),
p. 273): on the canonical space, let `𝓕` be pointwise measurable (Example 2.3.4, p. 174) with an
integrable envelope `H`, let the multiplier law `R` put positive mass off zero, and suppose that
for almost every data sequence the conditional law of `𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` given
the data converges to some law `ν` in the bounded Lipschitz metric. Then
`P ‖f − Pf‖²_𝓕 < ∞`. The proof follows the book, with the gap recorded in the module docstring
repaired (step 3). -/
theorem lintegral_centeredSup_sq_ne_top_of_ae_tendsto_dBL_multCondLaw
    (hpm : IsPointwiseMeasurable 𝓕) {H : 𝒳 → ℝ} (hHi : Integrable H P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) (R : Measure ℝ) [IsProbabilityMeasure R]
    (hR : R {0}ᶜ ≠ 0) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h : ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => dBL (multCondLaw P hHi hH R
      (fun i : Fin n => canonSample i ω)) ν) atTop (𝓝 0)) :
    ∫⁻ z, centeredSup P 𝓕 z ^ 2 ∂P ≠ ∞ := by
  have hcm := measurable_centeredSup_of_envelope hpm hHi hH
  set c := centeredSup P 𝓕 with hc
  -- the constants `s₀`, `t`, `M`
  set q := R {0}ᶜ with hq
  have hq1 : q ≠ ∞ := measure_ne_top _ _
  obtain ⟨s0, hs0, hRs0⟩ : ∃ s0 : ℝ, 0 < s0 ∧ q / 2 < R {s | s0 < |s|} := by
    have hmono : Monotone fun k : ℕ => {s : ℝ | 1 / ((k : ℝ) + 1) < |s|} := by
      intro a b hab s hs
      simp only [mem_ofPred_eq] at hs ⊢
      refine lt_of_le_of_lt ?_ hs
      gcongr
    have hU : (⋃ k : ℕ, {s : ℝ | 1 / ((k : ℝ) + 1) < |s|}) = {0}ᶜ := by
      ext s
      simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro ⟨k, hk⟩ rfl
        rw [abs_zero] at hk
        exact absurd hk (not_lt.2 (by positivity))
      · intro hs
        exact exists_nat_one_div_lt (abs_pos.2 hs)
    have ht := tendsto_measure_iUnion_atTop (μ := R) hmono
    rw [hU] at ht
    obtain ⟨k, hk⟩ := (ht.eventually (lt_mem_nhds (ENNReal.half_lt_self hR hq1))).exists
    exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩
  have hq8 : (0 : ℝ≥0∞) < q / 2 / 2 / 2 := by
    exact ENNReal.div_pos (ENNReal.div_pos (ENNReal.div_pos hR (by simp)).ne' (by simp)).ne'
      (by simp)
  have hq8t : q / 2 / 2 / 2 ≠ ∞ := by
    simp only [ne_eq, ENNReal.div_eq_top_iff]; simp [hq1]
  obtain ⟨k0, hk0⟩ : ∃ k : ℕ, ν {z | (k : ℝ) < ‖z‖} < q / 2 / 2 / 2 := by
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
    exact (ht.eventually (gt_mem_nhds hq8)).exists
  set t : ℝ := k0 + 1 with ht_def
  have ht0 : 0 < t := by positivity
  set M : ℝ := 2 * t / s0 with hM_def
  have hM : 0 < M := by positivity
  have hM2 : ENNReal.ofReal (M ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  set V : 𝒳 → ℝ≥0∞ := fun z => c z ^ 2 / ENNReal.ofReal (M ^ 2) with hV
  -- almost surely, `c(Xₙ) < M √(n + 1)` eventually
  have hgrow : ∀ᵐ ω ∂canonLaw P, ∀ᶠ n : ℕ in atTop, V (ω n) < n + 1 := by
    filter_upwards [h] with ω hω
    set L : ℕ → Measure (LInf 𝓕) := fun n =>
      multCondLaw P hHi hH R (fun i : Fin n => canonSample i ω) with hLdef
    have hr : (0 : ℝ) < (q / 2 / 2 / 2).toReal := ENNReal.toReal_pos hq8.ne' hq8t
    have hL : ∀ᶠ n in atTop, L n {z | t < ‖z‖} < q / 2 / 2 := by
      filter_upwards [hω.eventually (gt_mem_nhds hr)] with n hn
      have h1 := measureReal_lt_norm_le_add_dBL (L n) ν t
      have ht1 : t - 1 = (k0 : ℝ) := by rw [ht_def]; ring
      rw [ht1] at h1
      calc L n {z | t < ‖z‖} = ENNReal.ofReal ((L n).real {z | t < ‖z‖}) :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (ν.real {z | (k0 : ℝ) < ‖z‖} + dBL (L n) ν) :=
            ENNReal.ofReal_le_ofReal h1
        _ ≤ ν {z | (k0 : ℝ) < ‖z‖} + ENNReal.ofReal (dBL (L n) ν) := by
            rw [ENNReal.ofReal_add measureReal_nonneg (dBL_nonneg _ _), measureReal_def,
              ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ < q / 2 / 2 / 2 + q / 2 / 2 / 2 := by
            refine ENNReal.add_lt_add hk0 ?_
            rw [← ENNReal.ofReal_toReal hq8t]
            exact (ENNReal.ofReal_lt_ofReal_iff hr).2 hn
        _ = q / 2 / 2 := ENNReal.add_halves _
    have hE : ∀ᶠ n : ℕ in atTop, R {s | ENNReal.ofReal (2 * t * √((n : ℝ) + 1)) <
        ‖s‖ₑ * c (ω n)} < q / 2 := by
      filter_upwards [hL, (tendsto_add_atTop_nat 1).eventually hL] with n h0 h1
      calc _ ≤ L (n + 1) {z | t < ‖z‖} + L n {z | t < ‖z‖} :=
            measure_lt_enorm_mul_centeredSup_le hHi hH R ω n t
        _ < q / 2 / 2 + q / 2 / 2 := ENNReal.add_lt_add h1 h0
        _ = q / 2 := ENNReal.add_halves _
    filter_upwards [hE] with n hn
    have hsq : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hlt : c (ω n) < ENNReal.ofReal (M * √((n : ℝ) + 1)) := by
      by_contra hge
      push Not at hge
      refine absurd (hRs0.trans_le (measure_mono fun s hs => ?_)) (not_lt.2 hn.le)
      simp only [mem_ofPred_eq] at hs ⊢
      have hpos : 0 < M * √((n : ℝ) + 1) := mul_pos hM hsq
      calc ENNReal.ofReal (2 * t * √((n : ℝ) + 1))
          = ENNReal.ofReal s0 * ENNReal.ofReal (M * √((n : ℝ) + 1)) := by
            rw [← ENNReal.ofReal_mul hs0.le, hM_def]
            congr 1
            field_simp
        _ < ‖s‖ₑ * ENNReal.ofReal (M * √((n : ℝ) + 1)) := by
            rw [ENNReal.mul_lt_mul_iff_left (ENNReal.ofReal_pos.2 hpos).ne'
              ENNReal.ofReal_ne_top, Real.eNorm_eq_ofReal_abs]
            exact (ENNReal.ofReal_lt_ofReal_iff (hs0.trans hs)).2 hs
        _ ≤ ‖s‖ₑ * c (ω n) := by gcongr
    have hc2 : c (ω n) ^ 2 < ENNReal.ofReal (M ^ 2) * (n + 1) := by
      calc c (ω n) ^ 2 < ENNReal.ofReal (M * √((n : ℝ) + 1)) ^ 2 := by
            have hfin : c (ω n) ≠ ⊤ := ne_top_of_lt hlt
            rw [← ENNReal.ofReal_toReal hfin] at hlt ⊢
            rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ← ENNReal.ofReal_pow (mul_pos hM hsq).le]
            have hlt' := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hM hsq)).1 hlt
            exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
              (pow_lt_pow_left₀ hlt' ENNReal.toReal_nonneg two_ne_zero)
        _ = ENNReal.ofReal (M ^ 2) * (n + 1) := by
            rw [← ENNReal.ofReal_pow (mul_pos hM hsq).le, mul_pow,
              Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one]
    show c (ω n) ^ 2 / ENNReal.ofReal (M ^ 2) < n + 1
    rw [ENNReal.div_lt_iff (Or.inl hM2) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hc2
  have hVmeas : Measurable V := (hcm.pow_const 2).div_const _
  have hfin := lintegral_ne_top_of_ae_eventually_lt P hVmeas hgrow
  have hcV : (fun z => c z ^ 2) = fun z => ENNReal.ofReal (M ^ 2) * V z := by
    funext z
    simp only [hV]
    rw [ENNReal.mul_div_cancel hM2 ENNReal.ofReal_ne_top]
  rw [hcV, lintegral_const_mul _ hVmeas]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin

end Converse

/-! ### Theorem 2.9.7 as an equivalence -/

section Equivalence

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- A multiplier law with positive second moment is not concentrated at zero. -/
theorem measure_compl_zero_ne_zero_of_integral_sq (R : Measure ℝ) (hR1 : ∫ x, x ^ 2 ∂R ≠ 0) :
    R {0}ᶜ ≠ 0 := by
  intro h0
  have hae : ∀ᵐ x ∂R, x = 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h0
    simpa using hx
  refine hR1 ?_
  rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hae.mono fun x hx => by simp [hx])]
  simp

/-- **Theorem 2.9.7, (ii) ⇒ (i), envelope part, in the product-space mode** (p. 273): if the
multiplier process satisfies the first clause of `ProdCondWeakConvOuterAS`, then
`P ‖f − Pf‖²_𝓕 < ∞`. -/
theorem lintegral_centeredSup_sq_ne_top_of_prodCondWeakConvOuterAS
    (hpm : IsPointwiseMeasurable 𝓕) {H : 𝒳 → ℝ} (hHi : Integrable H P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) (R : Measure ℝ) [IsProbabilityMeasure R]
    (hR : R {0}ᶜ ≠ 0) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h : ProdCondWeakConvOuterAS (canonLaw P) (fun n => Measure.pi fun _ : Fin n => R)
      (fun n ω ξ => multProcCenteredLInf P hHi hH (fun i : Fin n => (ξ i, canonSample i ω)))
      atTop ν) :
    ∫⁻ z, centeredSup P 𝓕 z ^ 2 ∂P ≠ ∞ := by
  refine lintegral_centeredSup_sq_ne_top_of_ae_tendsto_dBL_multCondLaw (ν := ν) hpm hHi hH R hR ?_
  filter_upwards [(TendstoAlmostUniformly.tendstoOuterAS (μ := canonLaw P) h.1).tendstoAS]
    with ω hω
  refine hω.congr fun n => ?_
  exact condBLDist_multProcCenteredLInf hHi hH R (fun ω (i : Fin n) => canonSample i ω) ν ω

/-- **Theorem 2.9.7** (van der Vaart and Wellner (2023), p. 273), both directions, on the
canonical space: for a nonempty pointwise measurable class (Example 2.3.4, p. 174) with an
integrable envelope `H` and i.i.d. multipliers with mean zero, variance one and
`‖ξ‖_{2,1} < ∞`, `𝓕` is `P`-Donsker with `P‖f − Pf‖²_𝓕 < ∞` if and only if the multiplier
process satisfies `ProdCondWeakConvOuterAS` (both clauses of (ii)) with a tight Borel limit. In
the direction (i) ⇒ (ii) the witness is the Donsker limit, and `‖f − Pf‖_𝓕 + P H` serves as an
envelope in `L₂(P)` for `IsDonsker.prodCondWeakConvOuterAS_multProcCenteredLInf`. Deviations:
pointwise measurability and an integrable envelope are assumed (see the module docstring);
the book's (ii) does not name the limit, here it is any tight law. -/
theorem isDonsker_and_lintegral_centeredSup_sq_iff_exists_prodCondWeakConvOuterAS [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {H : 𝒳 → ℝ} (hHi : Integrable H P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) (R : Measure ℝ) [IsProbabilityMeasure R]
    (hR0 : ∫ x, x ∂R = 0) (hR1 : ∫ x, x ^ 2 ∂R = 1) (hL : lorentzNorm R 2 ≠ ∞) :
    (IsDonsker P 𝓕 ∧ ∫⁻ z, centeredSup P 𝓕 z ^ 2 ∂P ≠ ∞) ↔
      ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterAS (canonLaw P) (fun n => Measure.pi fun _ : Fin n => R)
          (fun n ω ξ => multProcCenteredLInf P hHi hH (fun i : Fin n => (ξ i, canonSample i ω)))
          atTop ν := by
  constructor
  · rintro ⟨hD, hc2⟩
    obtain ⟨hB, ν, hν, htight, hw⟩ := id hD
    have : IsProbabilityMeasure ν := hν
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
      have hint := integrable_toReal_of_lintegral_ne_top
        ((hcm.pow_const 2).aemeasurable) hc2
      refine hint.congr (Eventually.of_forall fun z => ?_)
      simp only [ENNReal.toReal_pow]
    have hH'2 : MemLp H' 2 P := hcL2.add (memLp_const _)
    have hY : (fun (n : ℕ) (ω : ℕ → 𝒳) (ξ : Fin n → ℝ) => multProcCenteredLInf P hHi hH
        (fun i : Fin n => (ξ i, canonSample i ω))) = fun (n : ℕ) (ω : ℕ → 𝒳) (ξ : Fin n → ℝ) =>
        multProcCenteredLInf P (hH'2.integrable one_le_two) hH'
          (fun i : Fin n => (ξ i, canonSample i ω)) := by
      funext n ω ξ
      exact multProcCenteredLInf_congr_envelope (hH'2.integrable one_le_two) hH' hHi hH _
    refine ⟨ν, hν, htight, ?_⟩
    rw [hY]
    exact hD.prodCondWeakConvOuterAS_multProcCenteredLInf hpm hH'2 hH' hB hw R hR0 hR1 hL
  · rintro ⟨ν, hν, htight, h⟩
    have : IsProbabilityMeasure ν := hν
    have hR : R {0}ᶜ ≠ 0 := measure_compl_zero_ne_zero_of_integral_sq R (by rw [hR1]; simp)
    refine ⟨(isDonsker_iff_exists_prodCondWeakConvOuterProb_multProcCenteredLInf_of_integrable
      hpm hHi hH R hR0 hR1 hL).2 ⟨ν, hν, htight, h.prodCondWeakConvOuterProb
        (Eventually.of_forall fun n ω =>
          (continuous_multProcCenteredLInf_weights hHi hH _).measurable.aemeasurable)⟩, ?_⟩
    exact lintegral_centeredSup_sq_ne_top_of_prodCondWeakConvOuterAS hpm hHi hH R hR h

/-- **Non-vacuity of Theorem 2.9.7 as an equivalence**: for every law `P` on `ℝ`, the rational
half-line indicators with the envelope `1` and Rademacher multipliers satisfy the hypotheses of
`isDonsker_and_lintegral_centeredSup_sq_iff_exists_prodCondWeakConvOuterAS`, and both sides
hold: the class is `P`-Donsker with `P‖f − Pf‖²_𝓕 < ∞`, and the multiplier process satisfies
`ProdCondWeakConvOuterAS` with a tight limit. -/
theorem isDonsker_and_exists_prodCondWeakConvOuterAS_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    (IsDonsker P ratHalfLineClass ∧ ∫⁻ z, centeredSup P ratHalfLineClass z ^ 2 ∂P ≠ ∞) ∧
      ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterAS (canonLaw P) (fun n => Measure.pi fun _ : Fin n => radLaw)
          (fun n ω ξ => multProcCenteredLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
            ratHalfLineClass_le_one (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  have hL : lorentzNorm radLaw 2 ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lorentzNorm_le_of_ae_abs_le (c := 1) ?_)
    filter_upwards [radLaw_abs_eq_one] with x hx
    exact hx.le
  obtain ⟨-, ν, hν, htight, -, h⟩ :=
    exists_prodCondWeakConvOuterAS_multProcCenteredLInf_ratHalfLine P
  have hR : ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ProdCondWeakConvOuterAS (canonLaw P) (fun n => Measure.pi fun _ : Fin n => radLaw)
        (fun n ω ξ => multProcCenteredLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν :=
    ⟨ν, hν, htight, h⟩
  exact ⟨(isDonsker_and_lintegral_centeredSup_sq_iff_exists_prodCondWeakConvOuterAS hpm
    ((memLp_const (1 : ℝ)).integrable one_le_two) ratHalfLineClass_le_one radLaw
    integral_radLaw integral_sq_radLaw hL).2 hR, hR⟩

end Equivalence

end EmpiricalProcess
