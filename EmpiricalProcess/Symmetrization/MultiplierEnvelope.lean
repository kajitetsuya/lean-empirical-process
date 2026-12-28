/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeIff

/-!
# The envelope from the multiplier convergence

van der Vaart and Wellner (2023), proof of Theorem 2.9.2 (p. 269): "By the same lemma
[Lemma 2.3.9] convergence of the multiplier processes to a tight limit implies
`P*(|ξ F| > x) = o(x⁻²)`. In particular, `P*F < ∞`." This file formalizes that step and with it
the converse of Theorem 2.9.2, Theorem 2.9.6 and Theorem 3.7.1 (ii) ⇒ (i) at the book's
finite-envelope strength.

## The multiplier process without an integrable envelope

The library's `multProcCenteredLInf` places `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` in `ℓ^∞(𝓕)` through an
integrable envelope. Here `multProcCenteredLInfOf` does so under pointwise finiteness
`sup_f |f(x) − Pf| < ∞` only (`IsPointwiseCenteredBounded`, the requirement of the definition
of a Donsker class, p. 130), as the book's statements presuppose. Both agree whenever both are
defined (`multProcCenteredLInfOf_eq`).

## Main results

* `isDonsker_centeredMultClass_of_weakConv_multProcCenteredLInfOf`: weak convergence of the
  multiplier process to a tight limit makes the centered pair class
  `{(t, x) ↦ t (f(x) − Pf)}` `Q ⊗ P`-Donsker, with no envelope at all.
* `tendsto_sq_mul_measure_lt_enorm_mul_centeredEnvSup_of_weakConv_multProcCenteredLInfOf`:
  **the book's `P*(|ξ F| > x) = o(x⁻²)`** for `F = ‖f − Pf‖_𝓖` on a countable subclass `𝓖`.
* `lintegral_centeredEnvSup_ne_top_of_weakConv_multProcCenteredLInfOf`: hence `P F < ∞`.
* `exists_integrable_envelope_of_weakConv_multProcCenteredLInfOf`: a pointwise measurable class
  with a finite envelope whose multiplier process converges has an integrable envelope.
* `isDonskerL2_of_weakConv_multProcCenteredLInfOf`,
  `isDonsker_iff_exists_weakConv_multProcCenteredLInfOf`: **Theorem 2.9.2** under the book's
  finite envelope.
* `isDonsker_iff_exists_prodCondWeakConvOuterProb_multProcCenteredLInfOf`: **Theorem 2.9.6**
  (first clause, as an equivalence) under the book's finite envelope.
* `isDonskerL2_of_prodCondWeakConvOuterProb_poissonMultProcOf`,
  `tfae_isDonsker_poissonMultProcOf_bootProcLInf`: **Theorem 3.7.1, (ii) ⇒ (i), and the
  equivalence (i) ⇔ (ii) ⇔ (iii)**, under the book's finite envelope; no auxiliary integrable
  envelope in (ii).

Non-vacuity, with a class none of whose envelopes is in `L₂(P)` (the remark after
Theorem 2.5.6, p. 194), is in `EmpiricalProcess.Symmetrization.MultiplierEnvelopeExample`:
`exists_weakConv_multProcCenteredLInfOf_spikeClass` (the hypotheses of the envelope step and of
Theorem 2.9.2 hold) and `tfae_isDonsker_poissonMultProcOf_bootProcLInf_spikeClass` (all three
statements of Theorem 3.7.1 hold).

## Deviations from the book

* Pointwise measurability (Example 2.3.4, p. 174) is assumed throughout (the book: measurable
  members), and the outer probability `P*` of the book is an ordinary measure of the supremum
  over a countable subclass.
* The tail statement is proved for `|ξ| ‖f − Pf‖_𝓖`, the centered class, as in the book's proof
  (which reduces to `Pf = 0`). Passing to `‖f‖_𝓕` uses the finite envelope to bound the means.
* The multipliers need only `E|ξ| > 0` for the envelope step and `E ξ² < ∞`, `E|ξ| > 0` for the
  converse of Theorem 2.9.2 (the book: mean zero, variance one, `‖ξ‖_{2,1} < ∞`); the limit is
  any tight Borel law (the book's addenda identify it as a `P`-Brownian bridge).
* The statements with the process in `ℓ^∞(𝓕)` assume or assert pointwise finiteness
  `sup_f |f(x) − Pf| < ∞` (`IsPointwiseCenteredBounded`); the book presupposes it.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### The multiplier process under pointwise finiteness -/

section Process

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}

/-- The centered multiplier process `f ↦ n^{-1/2} ∑ᵢ ξᵢ (f(Xᵢ) − Pf)` at the pairs
`zᵢ = (ξᵢ, Xᵢ)`, as an element of `ℓ^∞(𝓕)` under pointwise finiteness
`sup_f |f(x) − Pf| < ∞` (p. 130): the book's `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` (§2.9, p. 269),
without an integrable envelope. -/
noncomputable def multProcCenteredLInfOf (P : Measure 𝒳) (hB : IsPointwiseCenteredBounded P 𝓕)
    {n : ℕ} (z : Fin n → ℝ × 𝒳) : LInf 𝓕 :=
  ⟨fun f => (√(n : ℝ))⁻¹ * ∑ i, (z i).1 * ((f : 𝒳 → ℝ) (z i).2 - ∫ x, (f : 𝒳 → ℝ) x ∂P),
    memℓp_infty_iff.2 ⟨(√(n : ℝ))⁻¹ * ∑ i, |(z i).1| * (hB (z i).2).choose, by
      rintro _ ⟨f, rfl⟩
      show ‖(√(n : ℝ))⁻¹ * ∑ i, (z i).1 * ((f : 𝒳 → ℝ) (z i).2 -
        ∫ x, (f : 𝒳 → ℝ) x ∂P)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hB (z i).2).choose_spec (mem_range_self f))
        (abs_nonneg _)⟩⟩

@[simp]
theorem multProcCenteredLInfOf_apply (hB : IsPointwiseCenteredBounded P 𝓕) {n : ℕ}
    (z : Fin n → ℝ × 𝒳) (f : 𝓕) :
    multProcCenteredLInfOf P hB z f =
      (√(n : ℝ))⁻¹ * ∑ i, (z i).1 * ((f : 𝒳 → ℝ) (z i).2 - ∫ x, (f : 𝒳 → ℝ) x ∂P) := rfl

/-- `multProcCenteredLInfOf` agrees with the library's `multProcCenteredLInf` whenever an
integrable envelope is available. -/
theorem multProcCenteredLInfOf_eq (hB : IsPointwiseCenteredBounded P 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (z : Fin n → ℝ × 𝒳) :
    multProcCenteredLInfOf P hB z = multProcCenteredLInf P hGi hG z := by
  ext f
  rw [multProcCenteredLInfOf_apply, multProcCenteredLInf_apply]

/-- For fixed data the multiplier process is linear in the multipliers. -/
theorem isLinearMap_multProcCenteredLInfOf (hB : IsPointwiseCenteredBounded P 𝓕) {n : ℕ}
    (x : Fin n → 𝒳) :
    IsLinearMap ℝ fun ξ : Fin n → ℝ => multProcCenteredLInfOf P hB (fun i => (ξ i, x i)) := by
  refine ⟨fun a b => ?_, fun c a => ?_⟩
  · ext f
    simp only [FunLike.coe_add, Pi.add_apply, multProcCenteredLInfOf_apply, add_mul,
      Finset.sum_add_distrib, mul_add]
  · ext f
    simp only [FunLike.coe_smul, Pi.smul_apply, multProcCenteredLInfOf_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem continuous_multProcCenteredLInfOf_weights (hB : IsPointwiseCenteredBounded P 𝓕) {n : ℕ}
    (x : Fin n → 𝒳) :
    Continuous fun ξ : Fin n → ℝ => multProcCenteredLInfOf P hB (fun i => (ξ i, x i)) :=
  ((isLinearMap_multProcCenteredLInfOf hB x).mk' _).continuous_of_finiteDimensional

/-- Pointwise finiteness passes to the centered pair class `{(t, x) ↦ t (f(x) − Pf)}` under
`Q ⊗ P`, whose members have mean zero. -/
theorem isPointwiseCenteredBounded_centeredMultClass (hB : IsPointwiseCenteredBounded P 𝓕)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    IsPointwiseCenteredBounded (Q.prod P) (centeredMultClass P 𝓕) := by
  intro y
  refine ⟨|y.1| * (hB y.2).choose, ?_⟩
  rintro _ ⟨⟨_, f, hf, rfl⟩, rfl⟩
  simp only [integral_prod_mul_sub_integral Q, sub_zero]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((hB y.2).choose_spec (mem_range_self (⟨f, hf⟩ : 𝓕))) (abs_nonneg _)

end Process

/-! ### The tail of the envelope from the multiplier convergence -/

section Envelope

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **The multiplier convergence makes the centered pair class Donsker, without an envelope**:
if `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` converges weakly in `ℓ^∞(𝓕)` (`multProcCenteredLInfOf`) to a
tight Borel law, then `centeredMultClass P 𝓕 = {(t, x) ↦ t (f(x) − Pf)}` is `Q ⊗ P`-Donsker
(`IsDonsker`, p. 130). This is `isDonsker_centeredMultClass_of_weakConv` with its integrable
envelope and the integrability of `ξ` removed: the multiplier process is the empirical process
of the pairs `(ξᵢ, Xᵢ)` indexed by the pair class, reindexed continuously. -/
theorem isDonsker_centeredMultClass_of_weakConv_multProcCenteredLInfOf
    (hB : IsPointwiseCenteredBounded P 𝓕) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
      (fun n ω => multProcCenteredLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν) :
    IsDonsker (Q.prod P) (centeredMultClass P 𝓕) := by
  classical
  have hB' := isPointwiseCenteredBounded_centeredMultClass hB Q
  set s : centeredMultClass P 𝓕 → 𝓕 := fun h => ⟨h.2.choose, h.2.choose_spec.1⟩ with hsdef
  have hs : ∀ h : centeredMultClass P 𝓕, (fun y : ℝ × 𝒳 =>
      y.1 * ((s h : 𝒳 → ℝ) y.2 - ∫ x, (s h : 𝒳 → ℝ) x ∂P)) = h := fun h => h.2.choose_spec.2
  have hΦ : Continuous (lInfPrecomp s) := continuous_lInfPrecomp s
  have heq : ∀ n (z : Fin n → ℝ × 𝒳),
      lInfPrecomp s (multProcCenteredLInfOf P hB z) = empProcLInfOf (Q.prod P) hB' z := by
    intro n z
    ext h
    rw [lInfPrecomp_apply, multProcCenteredLInfOf_apply, empProcLInfOf_apply, empProc]
    conv_rhs => rw [← hs h]
    simp only [integral_prod_mul_sub_integral Q, sub_zero]
  refine ⟨hB', ν.map (lInfPrecomp s),
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance,
    isTight_map_of_continuous htight hΦ, ?_⟩
  have hw' := hw.map hΦ
  simp only [heq] at hw'
  exact hw'

/-- The centered envelope `x ↦ ‖f(x) − Pf‖_𝓖 = sup_{g ∈ 𝓖} |g(x) − Pg|` of a class `𝓖`. -/
noncomputable def centeredEnvSup (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) (x : 𝒳) : ℝ≥0∞ :=
  supNorm fun g : 𝓖 => (g : 𝒳 → ℝ) x - ∫ z, (g : 𝒳 → ℝ) z ∂P

omit [IsProbabilityMeasure P] in
theorem measurable_centeredEnvSup {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g) : Measurable (centeredEnvSup P 𝓖) := by
  have : Countable 𝓖 := h𝓖c.to_subtype
  exact Measurable.iSup fun g => ((h𝓖m g g.2).sub_const _).eNorm

omit [IsProbabilityMeasure P] in
theorem centeredEnvSup_le_ofReal (hB : IsPointwiseCenteredBounded P 𝓕) {𝓖 : Set (𝒳 → ℝ)}
    (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (x : 𝒳) : centeredEnvSup P 𝓖 x ≤ ENNReal.ofReal (hB x).choose :=
  iSup_le fun g => by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hB x).choose_spec (mem_range_self (⟨g, h𝓖𝓕 g.2⟩ : 𝓕)))

/-- **`P*(|ξ F| > x) = o(x⁻²)` from the multiplier convergence** (van der Vaart and Wellner
(2023), proof of Theorem 2.9.2, p. 269, via Lemma 2.3.9, p. 177): if the centered multiplier
process `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` converges weakly in `ℓ^∞(𝓕)` to a tight Borel law, then
for every countable subclass `𝓖 ⊆ 𝓕` the envelope `F = ‖f − Pf‖_𝓖` satisfies
`t² (Q ⊗ P)(|ξ| F(X) > t) → 0`.

Proof: the centered pair class is `Q ⊗ P`-Donsker
(`isDonsker_centeredMultClass_of_weakConv_multProcCenteredLInfOf`); its members are in
`L₂(Q ⊗ P)` (`IsDonsker.memLp_two`) and its tight Gaussian limit has a finite second moment
(Proposition A.2.3, p. 605), so Lemma 2.3.9 applies to the countable subclass
`{(t, x) ↦ t (g(x) − Pg) : g ∈ 𝓖}`, whose supremum at `(t, x)` dominates `|t| F(x)`.

Deviations: the class `𝓕` need only have measurable members; the outer probability of the book
is replaced by the measure of the countable supremum; no moment of `ξ` is used; the limit is any
tight Borel law. -/
theorem tendsto_sq_mul_measure_lt_enorm_mul_centeredEnvSup_of_weakConv_multProcCenteredLInfOf
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hB : IsPointwiseCenteredBounded P 𝓕)
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
      (fun n ω => multProcCenteredLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 *
      (Q.prod P) {y | (t : ℝ≥0∞) < ‖y.1‖ₑ * centeredEnvSup P 𝓖 y.2}) atTop (𝓝 0) := by
  classical
  have hD := isDonsker_centeredMultClass_of_weakConv_multProcCenteredLInfOf hB Q htight hw
  have hcm : ∀ h ∈ centeredMultClass P 𝓕, Measurable h := by
    rintro _ ⟨f, hf, rfl⟩
    exact measurable_fst.mul (((hFm f hf).sub_const _).comp measurable_snd)
  have hc2 : ∀ h ∈ centeredMultClass P 𝓕, MemLp h 2 (Q.prod P) := fun h hh =>
    hD.memLp_two hh (hcm h hh)
  obtain ⟨hB', ν', hν', ht', hw'⟩ := hD
  have : IsProbabilityMeasure ν' := hν'
  have hν2 := lintegral_enorm_sq_ne_top_of_weakConv_empProcLInfOf hB' hcm hc2 ht' hw'
  set φ : (𝒳 → ℝ) → ℝ × 𝒳 → ℝ := fun f y => y.1 * (f y.2 - ∫ x, f x ∂P) with hφ
  set 𝓖' : Set (ℝ × 𝒳 → ℝ) := φ '' 𝓖 with h𝓖'def
  have h𝓖'𝓕 : 𝓖' ⊆ centeredMultClass P 𝓕 := image_mono h𝓖𝓕
  have h𝓖'c : 𝓖'.Countable := h𝓖c.image _
  have h𝓖'm : ∀ h ∈ 𝓖', Measurable h := fun h hh => hcm h (h𝓖'𝓕 hh)
  have h := tendsto_sq_mul_measure_lt_supNorm_centeredEval_of_empProcLInfOf hB' h𝓖'𝓕 h𝓖'c
    h𝓖'm hw' hν2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun t => ?_
  refine mul_le_mul' le_rfl ?_
  have hVm := measurable_centeredEnvSup (P := P) h𝓖c fun g hg => hFm g (h𝓖𝓕 hg)
  have hSm : MeasurableSet {y : ℝ × 𝒳 | (t : ℝ≥0∞) < ‖y.1‖ₑ * centeredEnvSup P 𝓖 y.2} :=
    measurableSet_lt measurable_const (measurable_fst.eNorm.mul (hVm.comp measurable_snd))
  calc (Q.prod P) {y : ℝ × 𝒳 | (t : ℝ≥0∞) < ‖y.1‖ₑ * centeredEnvSup P 𝓖 y.2}
      = ((canonLaw (Q.prod P)).map (canonSample 0))
          {y : ℝ × 𝒳 | (t : ℝ≥0∞) < ‖y.1‖ₑ * centeredEnvSup P 𝓖 y.2} := by
        rw [map_canonSample]
    _ = _ := Measure.map_apply (measurable_canonSample 0) hSm
    _ ≤ _ := ?_
  refine measure_mono ?_
  intro ω hω
  change (t : ℝ≥0∞) < _ at hω
  show (t : ℝ≥0∞) < supNorm (centeredEval (Q.prod P) 𝓖' canonSample 0 ω)
  refine hω.trans_le ?_
  rw [centeredEnvSup, supNorm, ENNReal.mul_iSup]
  refine iSup_le fun g => ?_
  refine le_trans ?_ (le_iSup _ (⟨φ g, mem_image_of_mem φ g.2⟩ : 𝓖'))
  have hint : ∫ y, y.1 * ((g : 𝒳 → ℝ) y.2 - ∫ x, (g : 𝒳 → ℝ) x ∂P) ∂(Q.prod P) = 0 :=
    integral_prod_mul_sub_integral Q (g : 𝒳 → ℝ)
  simp only [centeredEval, hφ, hint, sub_zero, eNorm_mul]
  exact le_rfl

/-- **`P F < ∞` from the multiplier convergence** (proof of Theorem 2.9.2, p. 269: "In
particular, `P*F < ∞`"): under the hypotheses of
`tendsto_sq_mul_measure_lt_enorm_mul_centeredEnvSup_of_weakConv_multProcCenteredLInfOf` and
`E|ξ| > 0`, the centered envelope `‖f − Pf‖_𝓖` of every countable subclass is `P`-integrable.
The weak second moment of `|ξ| F` gives `E|ξ| · P F = E(|ξ| F) < ∞` (Tonelli). -/
theorem lintegral_centeredEnvSup_ne_top_of_weakConv_multProcCenteredLInfOf
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hB : IsPointwiseCenteredBounded P 𝓕)
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ1 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
      (fun n ω => multProcCenteredLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν) :
    ∫⁻ x, centeredEnvSup P 𝓖 x ∂P ≠ ⊤ := by
  have hVm := measurable_centeredEnvSup (P := P) h𝓖c fun g hg => hFm g (h𝓖𝓕 hg)
  have hW := tendsto_sq_mul_measure_lt_enorm_mul_centeredEnvSup_of_weakConv_multProcCenteredLInfOf
    hFm hB h𝓖𝓕 h𝓖c Q htight hw
  have hWi : ∫⁻ y, ‖y.1‖ₑ * centeredEnvSup P 𝓖 y.2 ∂(Q.prod P) ≠ ⊤ :=
    lintegral_ne_top_of_tendsto_sq_mul_measure_lt (P := Q.prod P)
      (measurable_fst.eNorm.mul (hVm.comp measurable_snd)) hW
  rw [show ∫⁻ y, ‖y.1‖ₑ * centeredEnvSup P 𝓖 y.2 ∂(Q.prod P) = _ from
    lintegral_prod_mul (f := fun t : ℝ => ‖t‖ₑ) measurable_eNorm.aemeasurable
      hVm.aemeasurable] at hWi
  intro htop
  rw [htop, ENNReal.mul_top hQ1] at hWi
  exact hWi rfl

/-- **An integrable envelope from the multiplier convergence** (proof of Theorem 2.9.2, p. 269,
"`P*F < ∞`", for the class itself): if `𝓕` is pointwise measurable (Example 2.3.4, p. 174) with
a finite (real-valued) envelope `G`, pointwise finite in the sense `sup_f |f(x) − Pf| < ∞`, and
the centered multiplier process converges weakly in `ℓ^∞(𝓕)` to a tight Borel law, with
multipliers satisfying `E|ξ| > 0`, then `𝓕` has a `P`-integrable envelope. The envelope is
`‖f − Pf‖_𝓖 + M` for the countable subclass `𝓖`, with `M = G(x₀) + sup_f |f(x₀) − Pf|` bounding
the means. -/
theorem exists_integrable_envelope_of_weakConv_multProcCenteredLInfOf
    (hpm : IsPointwiseMeasurable 𝓕) (hB : IsPointwiseCenteredBounded P 𝓕) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ1 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
      (fun n ω => multProcCenteredLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν) :
    ∃ H : 𝒳 → ℝ, Integrable H P ∧ ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z := by
  obtain ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have hVm := measurable_centeredEnvSup (P := P) h𝓖c fun g hg => hFm g (h𝓖𝓕 hg)
  have hVi := lintegral_centeredEnvSup_ne_top_of_weakConv_multProcCenteredLInfOf hFm hB h𝓖𝓕 h𝓖c
    Q hQ1 htight hw
  have hVne : ∀ z, centeredEnvSup P 𝓖 z ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (centeredEnvSup_le_ofReal hB h𝓖𝓕 z)
  obtain ⟨x₀⟩ := P.nonempty_of_neZero
  set M := G x₀ + (hB x₀).choose with hM
  have hmean : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M := fun f hf => by
    have h1 := (hB x₀).choose_spec (mem_range_self (⟨f, hf⟩ : 𝓕))
    calc |∫ x, f x ∂P| = |f x₀ - (f x₀ - ∫ x, f x ∂P)| := by rw [sub_sub_cancel]
      _ ≤ |f x₀| + |f x₀ - ∫ x, f x ∂P| := abs_sub _ _
      _ ≤ M := add_le_add (hG f hf x₀) h1
  refine ⟨fun z => (centeredEnvSup P 𝓖 z).toReal + M,
    (integrable_toReal_of_lintegral_ne_top hVm.aemeasurable hVi).add (integrable_const M),
    fun f hf z => ?_⟩
  have hgle : ∀ g ∈ 𝓖, |g z| ≤ (centeredEnvSup P 𝓖 z).toReal + M := fun g hg => by
    have h1 : |g z - ∫ y, g y ∂P| ≤ (centeredEnvSup P 𝓖 z).toReal := by
      rw [← Real.norm_eq_abs, ← toReal_eNorm]
      exact ENNReal.toReal_mono (hVne z)
        (le_iSup (fun g' : 𝓖 => ‖(g' : 𝒳 → ℝ) z - ∫ y, (g' : 𝒳 → ℝ) y ∂P‖ₑ) ⟨g, hg⟩)
    calc |g z| = |(g z - ∫ y, g y ∂P) + ∫ y, g y ∂P| := by rw [sub_add_cancel]
      _ ≤ |g z - ∫ y, g y ∂P| + |∫ y, g y ∂P| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 (hmean g (h𝓖𝓕 hg))
  obtain ⟨g, hg𝓖, hgf⟩ := happrox f hf
  exact le_of_tendsto' ((continuous_abs.tendsto _).comp (hgf z)) fun m => hgle _ (hg𝓖 m)

end Envelope

/-! ### Theorems 2.9.2 and 2.9.6 under the book's finite envelope -/

section Multiplier

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **Theorem 2.9.2, multiplier CLT ⇒ Donsker, under the book's finite envelope** (van der
Vaart and Wellner (2023), p. 269): if the pointwise measurable class `𝓕` (Example 2.3.4,
p. 174) has a finite envelope `G` (no measurability or integrability of `G`) and the centered
multiplier process `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` converges weakly in `ℓ^∞(𝓕)` to a tight Borel
law, with i.i.d. multipliers `ξᵢ ∼ Q` independent of the data satisfying `E ξ² < ∞` and
`E|ξ| > 0`, then `𝓕` is `P`-Donsker (`IsDonskerL2`).

Proof, as in the book: the multiplier convergence gives `P*(|ξ F| > x) = o(x⁻²)`, hence an
integrable envelope (`exists_integrable_envelope_of_weakConv_multProcCenteredLInfOf`), and then
the converse with an integrable envelope applies
(`isDonskerL2_of_weakConv_multProcCenteredLInf_of_integrable`).

Deviations: pointwise measurability (the book: measurable members); pointwise finiteness
`sup_f |f(x) − Pf| < ∞` (`hB`), which the book presupposes in placing the process in
`ℓ^∞(𝓕)`; the multiplier conditions are weaker than the book's (mean zero, variance one,
`‖ξ‖_{2,1} < ∞`); any tight limit. This removes the integrable envelope of
`isDonskerL2_of_weakConv_multProcCenteredLInf_of_integrable`. -/
theorem isDonskerL2_of_weakConv_multProcCenteredLInfOf (hpm : IsPointwiseMeasurable 𝓕)
    (hB : IsPointwiseCenteredBounded P 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ2 : MemLp id 2 Q) (hQ1 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
      (fun n ω => multProcCenteredLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν) :
    IsDonskerL2 P 𝓕 := by
  obtain ⟨H, hHi, hH⟩ :=
    exists_integrable_envelope_of_weakConv_multProcCenteredLInfOf hpm hB hG Q hQ1 htight hw
  simp only [multProcCenteredLInfOf_eq hB hHi hH] at hw
  exact isDonskerL2_of_weakConv_multProcCenteredLInf_of_integrable hpm hHi hH Q hQ2 hQ1 htight hw

/-- **Theorem 2.9.2, multiplier CLT ⇒ Donsker, under the book's finite envelope, for the
predicate `IsDonsker`** (p. 130): under the hypotheses of
`isDonskerL2_of_weakConv_multProcCenteredLInfOf` and `𝓕` nonempty, `𝓕` is `P`-Donsker. -/
theorem isDonsker_of_weakConv_multProcCenteredLInfOf [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) (hB : IsPointwiseCenteredBounded P 𝓕) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) (hQ1 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
      (fun n ω => multProcCenteredLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν) :
    IsDonsker P 𝓕 := by
  obtain ⟨H, hHi, hH⟩ :=
    exists_integrable_envelope_of_weakConv_multProcCenteredLInfOf hpm hB hG Q hQ1 htight hw
  exact (isDonskerL2_of_weakConv_multProcCenteredLInfOf hpm hB hG Q hQ2 hQ1 htight
    hw).isDonsker hpm.1 hHi hH

/-- **Theorem 2.9.2**, both directions, under the book's finite envelope (van der Vaart and
Wellner (2023), p. 269), for the predicate `IsDonsker` (p. 130): for a nonempty pointwise
measurable class (Example 2.3.4, p. 174) with a finite envelope `G` and i.i.d. multipliers with
mean zero, variance one and `‖ξ‖_{2,1} < ∞`, independent of the data, `𝓕` is `P`-Donsker if and
only if `sup_f |f(x) − Pf| < ∞` for every `x` and the centered multiplier process
`n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` converges weakly in `ℓ^∞(𝓕)` to a tight Borel law. In the direction
Donsker ⇒ multiplier CLT the witness is the Donsker limit
(`isDonsker_iff_exists_weakConv_multProcCenteredLInf_of_integrable`, with the integrable envelope
of `IsDonsker.exists_integrable_envelope_of_envelope`); the converse is
`isDonsker_of_weakConv_multProcCenteredLInfOf`. Deviations: pointwise measurability; any tight
limit (the book's addendum identifying the limit as a `P`-Brownian bridge is not part of this
statement). This removes the integrable envelope of
`isDonsker_iff_exists_weakConv_multProcCenteredLInf_of_integrable`. -/
theorem isDonsker_iff_exists_weakConv_multProcCenteredLInfOf [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0)
    (hQ1 : ∫ x, x ^ 2 ∂Q = 1) (hL : lorentzNorm Q 2 ≠ ∞) :
    IsDonsker P 𝓕 ↔ ∃ hB : IsPointwiseCenteredBounded P 𝓕, ∃ ν : Measure (LInf 𝓕),
      IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => multProcCenteredLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν := by
  constructor
  · intro hD
    obtain ⟨H, hHi, hH⟩ := hD.exists_integrable_envelope_of_envelope hpm hG
    obtain ⟨hB, -⟩ := id hD
    obtain ⟨ν, hν, htight, hw⟩ :=
      (isDonsker_iff_exists_weakConv_multProcCenteredLInf_of_integrable hpm hHi hH Q hQ0 hQ1
        hL).1 hD
    refine ⟨hB, ν, hν, htight, ?_⟩
    simp only [multProcCenteredLInfOf_eq hB hHi hH]
    exact hw
  · rintro ⟨hB, ν, hν, htight, hw⟩
    have : IsProbabilityMeasure ν := hν
    exact isDonsker_of_weakConv_multProcCenteredLInfOf hpm hB hG Q
      (memLp_id_two_of_lorentzNorm_ne_top Q hL)
      (lintegral_enorm_ne_zero_of_integral_sq_pos (by rw [hQ1]; exact one_pos)) htight hw

/-- **Theorem 2.9.6, (ii) ⇒ (i), under the book's finite envelope** (van der Vaart and Wellner
(2023), p. 271; proof p. 272): on `(𝒳^∞, P^∞)` with i.i.d. multipliers with law `Q` on
`(ℝⁿ, Qⁿ)`, if the multiplier process `𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` (placed in `ℓ^∞(𝓕)`
under pointwise finiteness only) satisfies `sup_{h ∈ BL₁} |E_ξ h(𝔾'ₙ) − ∫ h dν| →P* 0` and is
asymptotically measurable jointly in the data and the multipliers
(`ProdCondWeakConvOuterProb`), for a tight Borel law `ν`, then the pointwise measurable class
`𝓕` with a finite envelope `G` is `P`-Donsker (`IsDonskerL2`). The multipliers need only
`E ξ² < ∞` and `E|ξ| > 0`. This removes the integrable envelope of
`isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInf_of_integrable`. -/
theorem isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInfOf
    (hpm : IsPointwiseMeasurable 𝓕) (hB : IsPointwiseCenteredBounded P 𝓕) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) (hQ1 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : ProdCondWeakConvOuterProb (canonLaw P) (fun n => Measure.pi fun _ : Fin n => Q)
      (fun n ω ξ => multProcCenteredLInfOf P hB (fun i : Fin n => (ξ i, canonSample i ω)))
      atTop ν) :
    IsDonskerL2 P 𝓕 := by
  have hw := h.weakConv_prod fun n ω =>
    (continuous_multProcCenteredLInfOf_weights hB _).measurable.aemeasurable
  have hw' := (weakConv_canonLaw_prod_pi_pairs_iff P Q
    (Z := fun n z => multProcCenteredLInfOf P hB z)).1 hw
  exact isDonskerL2_of_weakConv_multProcCenteredLInfOf hpm hB hG Q hQ2 hQ1 htight hw'

/-- **Theorem 2.9.6, (ii) ⇒ (i), under the book's finite envelope, for the predicate
`IsDonsker`** (p. 130), for a nonempty class. -/
theorem isDonsker_of_prodCondWeakConvOuterProb_multProcCenteredLInfOf [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) (hB : IsPointwiseCenteredBounded P 𝓕) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) (hQ1 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : ProdCondWeakConvOuterProb (canonLaw P) (fun n => Measure.pi fun _ : Fin n => Q)
      (fun n ω ξ => multProcCenteredLInfOf P hB (fun i : Fin n => (ξ i, canonSample i ω)))
      atTop ν) :
    IsDonsker P 𝓕 := by
  have hw := h.weakConv_prod fun n ω =>
    (continuous_multProcCenteredLInfOf_weights hB _).measurable.aemeasurable
  have hw' := (weakConv_canonLaw_prod_pi_pairs_iff P Q
    (Z := fun n z => multProcCenteredLInfOf P hB z)).1 hw
  exact isDonsker_of_weakConv_multProcCenteredLInfOf hpm hB hG Q hQ2 hQ1 htight hw'

/-- **Theorem 2.9.6** (first clause, in the product-space mode), both directions, under the
book's finite envelope (van der Vaart and Wellner (2023), p. 271), for the predicate `IsDonsker`
(p. 130): for a nonempty pointwise measurable class (Example 2.3.4, p. 174) with a finite
envelope `G` and i.i.d. multipliers with mean zero, variance one and `‖ξ‖_{2,1} < ∞`, `𝓕` is
`P`-Donsker if and only if `sup_f |f(x) − Pf| < ∞` for every `x` and the multiplier process
satisfies `ProdCondWeakConvOuterProb` with a tight Borel limit. This removes the integrable
envelope of `isDonsker_iff_exists_prodCondWeakConvOuterProb_multProcCenteredLInf_of_integrable`.
Deviations: pointwise measurability; any tight limit (the book: the `P`-Brownian bridge). -/
theorem isDonsker_iff_exists_prodCondWeakConvOuterProb_multProcCenteredLInfOf [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0)
    (hQ1 : ∫ x, x ^ 2 ∂Q = 1) (hL : lorentzNorm Q 2 ≠ ∞) :
    IsDonsker P 𝓕 ↔ ∃ hB : IsPointwiseCenteredBounded P 𝓕, ∃ ν : Measure (LInf 𝓕),
      IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ProdCondWeakConvOuterProb (canonLaw P) (fun n => Measure.pi fun _ : Fin n => Q)
        (fun n ω ξ => multProcCenteredLInfOf P hB (fun i : Fin n => (ξ i, canonSample i ω)))
        atTop ν := by
  constructor
  · intro hD
    obtain ⟨H, hHi, hH⟩ := hD.exists_integrable_envelope_of_envelope hpm hG
    obtain ⟨hB, -⟩ := id hD
    obtain ⟨ν, hν, htight, h⟩ :=
      (isDonsker_iff_exists_prodCondWeakConvOuterProb_multProcCenteredLInf_of_integrable hpm hHi
        hH Q hQ0 hQ1 hL).1 hD
    refine ⟨hB, ν, hν, htight, ?_⟩
    simp only [multProcCenteredLInfOf_eq hB hHi hH]
    exact h
  · rintro ⟨hB, ν, hν, htight, h⟩
    have : IsProbabilityMeasure ν := hν
    exact isDonsker_of_prodCondWeakConvOuterProb_multProcCenteredLInfOf hpm hB hG Q
      (memLp_id_two_of_lorentzNorm_ne_top Q hL)
      (lintegral_enorm_ne_zero_of_integral_sq_pos (by rw [hQ1]; exact one_pos)) htight h

end Multiplier

/-! ### Theorem 3.7.1 under the book's finite envelope -/

section Bootstrap

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **Theorem 3.7.1, (ii) ⇒ (i), under the book's finite envelope** (van der Vaart and Wellner
(2023), p. 494; the book: "an immediate consequence of" Theorem 2.9.6): if the Poisson
multiplier process `Ŷₙ = n^{-1/2} ∑ (M_{Nₙ,i} − 1)(δ_{Xᵢ} − P)` (multipliers i.i.d. with law
`poissonMultLaw`, Poisson(1) shifted by `−1`), placed in `ℓ^∞(𝓕)` under pointwise finiteness
only, satisfies `ProdCondWeakConvOuterProb` with a tight Borel limit `ν`, then the pointwise
measurable class `𝓕` with a finite envelope `G` is `P`-Donsker (`IsDonskerL2`). This removes the
auxiliary integrable envelope `H` of
`isDonskerL2_of_prodCondWeakConvOuterProb_poissonMultProc_of_integrable`; the integrable
envelope is derived from the multiplier convergence as in the proof of Theorem 2.9.2 (p. 269).
Deviations: pointwise measurability; any tight limit (the book: the `P`-Brownian bridge). -/
theorem isDonskerL2_of_prodCondWeakConvOuterProb_poissonMultProcOf
    (hpm : IsPointwiseMeasurable 𝓕) (hB : IsPointwiseCenteredBounded P 𝓕) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : ProdCondWeakConvOuterProb (canonLaw P)
      (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
      (fun n ω ξ => multProcCenteredLInfOf P hB (fun i : Fin n => (ξ i, canonSample i ω)))
      atTop ν) :
    IsDonskerL2 P 𝓕 :=
  isDonskerL2_of_prodCondWeakConvOuterProb_multProcCenteredLInfOf hpm hB hG poissonMultLaw
    (memLp_id_two_of_lorentzNorm_ne_top _ lorentzNorm_poissonMultLaw_ne_top)
    (lintegral_enorm_ne_zero_of_integral_sq_pos (by rw [integral_sq_poissonMultLaw]; exact one_pos))
    htight h

/-- **Theorem 3.7.1 under the book's finite envelope** (van der Vaart and Wellner (2023),
p. 494): for a nonempty pointwise measurable class (Example 2.3.4, p. 174) with a finite
envelope `G` (no measurability or integrability of `G`), the following are equivalent:
(i) `𝓕` is `P`-Donsker (`IsDonsker`, p. 130);
(ii) `sup_f |f(x) − Pf| < ∞` for every `x` and the Poisson multiplier process
`Ŷₙ = n^{-1/2} ∑ (M_{Nₙ,i} − 1)(δ_{Xᵢ} − P)` satisfies `ProdCondWeakConvOuterProb` with a tight
Borel limit;
(iii) the Efron bootstrap process `Ĝₙ` satisfies `ProdCondWeakConvOuterProb` with a tight
Borel limit.
This removes the auxiliary integrable envelope `H` in (ii) of
`tfae_isDonsker_poissonMultProc_bootProcLInf_of_envelope`: (ii) ⇒ (i) is
`isDonskerL2_of_prodCondWeakConvOuterProb_poissonMultProcOf`.

Deviations: pointwise measurability and nonemptiness (the book: measurable members); in (ii)
the pointwise finiteness that the book presupposes for `Ŷₙ ∈ ℓ^∞(𝓕)` is stated explicitly (it is
part of (i) by definition, p. 130); a tight limit in place of the `P`-Brownian bridge. -/
theorem tfae_isDonsker_poissonMultProcOf_bootProcLInf [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    List.TFAE [IsDonsker P 𝓕,
      ∃ hB : IsPointwiseCenteredBounded P 𝓕, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterProb (canonLaw P)
          (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
          (fun n ω ξ => multProcCenteredLInfOf P hB
            (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν,
      ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
          (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν] := by
  have h := tfae_isDonsker_poissonMultProc_bootProcLInf_of_envelope (P := P) hpm hG
  tfae_have 1 → 2 := fun hD => by
    obtain ⟨H, hHi, hH, ν, hν, htight, hmult⟩ := (h.out 1 2).1 hD
    obtain ⟨hB, -⟩ := id hD
    refine ⟨hB, ν, hν, htight, ?_⟩
    simp only [multProcCenteredLInfOf_eq hB hHi hH]
    exact hmult
  tfae_have 2 → 1 := fun ⟨hB, ν, hν, htight, hmult⟩ => by
    have : IsProbabilityMeasure ν := hν
    have hw := hmult.weakConv_prod fun n ω =>
      (continuous_multProcCenteredLInfOf_weights hB _).measurable.aemeasurable
    have hw' := (weakConv_canonLaw_prod_pi_pairs_iff P poissonMultLaw
      (Z := fun n z => multProcCenteredLInfOf P hB z)).1 hw
    exact isDonsker_of_weakConv_multProcCenteredLInfOf hpm hB hG poissonMultLaw
      (memLp_id_two_of_lorentzNorm_ne_top _ lorentzNorm_poissonMultLaw_ne_top)
      (lintegral_enorm_ne_zero_of_integral_sq_pos
        (by rw [integral_sq_poissonMultLaw]; exact one_pos)) htight hw'
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_finish

end Bootstrap

end EmpiricalProcess
