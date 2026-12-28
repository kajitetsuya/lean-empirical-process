/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.Multiplier
import EmpiricalProcess.Bootstrap.FiniteEnvelope
import EmpiricalProcess.Bootstrap.VC
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Statistics.TwoSample
import EmpiricalProcess.DoubleML.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The unconditional multiplier central limit theorem

van der Vaart and Wellner (2023), Theorem 2.9.2 (p. 269), "if" direction: for a Donsker class
`𝓕` and i.i.d. multipliers `ξᵢ` with mean zero, variance one and `‖ξ‖_{2,1} < ∞`, independent
of the data, the multiplier process `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` converges in `ℓ^∞(𝓕)` to the
same limit as the empirical process (a `P`-Brownian bridge).

## Setting (the library's own encoding)

The pairs `(ξᵢ, Xᵢ)` are the coordinates of `((ℝ × 𝒳)^∞, (Q ⊗ P)^∞)` (`canonLaw (Q.prod P)`),
so the multipliers are i.i.d. with law `Q` and independent of the i.i.d. data. Two processes
appear:
* `multProcLInf`: the **uncentred** multiplier process `f ↦ n^{-1/2} ∑ᵢ ξᵢ f(Xᵢ)`, the book's
  `n^{-1/2} ∑ ξᵢ δ_{Xᵢ}`. It differs from the book's process by `(n^{-1/2} ∑ ξᵢ) · Pf`, which is
  `O_P(1)` and does not vanish; its limit has covariance `E ξ² · P(fg)`, not
  `E ξ² · (P(fg) − Pf Pg)`. It equals the book's process when `Pf = 0` for every `f`.
* `multProcCenteredLInf`: the **book's** process `f ↦ n^{-1/2} ∑ᵢ ξᵢ (f(Xᵢ) − Pf)`.

For centered `ξ` the uncentred process is the empirical process of the pairs indexed by
`multClass 𝓕 = {(t, x) ↦ t f(x)}`, whose members are `Q ⊗ P`-centered (`multProcLInf_eq`); the
library's Donsker theorem `IsDonskerL2.exists_weakConv` then gives its weak convergence and
Gaussian marginals. The book's process is the image of the uncentred process on `𝓕 ∪ {1}` under
the continuous centring map `z ↦ (f ↦ z(f) − z(1) Pf)` (`centreLInf`,
`centreLInf_multProcLInf`), and `𝓕 ∪ {1}` is again `L₂`-Donsker (`IsDonskerL2.adjoin`).

## Main results

* `eventually_measure_multiplierSum_le`: **asymptotic `L₂(P)`-equicontinuity in probability of
  the multiplier process** from asymptotic equicontinuity in mean of the Rademacher process
  (`hrad`), for centered multipliers with `‖ξ‖_{2,1} < ∞`. This is the core of the proof of
  Theorem 2.9.2: Lemma 2.9.1 (in the library's form `limsup_signedMean_le`,
  `lintegral_weightedMean_le_two_mul`) applied to the countable classes `𝓕_δ`, then Markov's
  inequality.
* `isDonskerL2_multClass`: the pair class is `L₂(Q ⊗ P)`-Donsker (`IsDonskerL2`); the
  `L₂(Q ⊗ P)` distance of `t f(x)` and `t g(x)` is `‖ξ‖₂ ‖f − g‖_{P,2}`.
* `exists_weakConv_multProcLInf`, `IsDonskerL2.exists_weakConv_multProcLInf`,
  `IsDonskerL2.exists_weakConv_multProcLInf_of_weakMoment`: **a variant of Theorem 2.9.2 for the
  uncentred multiplier process**: `multProcLInf` converges weakly in `ℓ^∞(𝓕)` to a tight law
  with centered Gaussian marginals of covariance `E ξ² · P(fg)`.
* `exists_weakConv_multProcCenteredLInf_of_insert`,
  `IsDonskerL2.exists_weakConv_multProcCenteredLInf`,
  `IsDonskerL2.exists_weakConv_multProcCenteredLInf_of_weakMoment`: **Theorem 2.9.2, "if"
  direction, for the book's process**: `multProcCenteredLInf` converges weakly to a tight law with
  centered Gaussian marginals of covariance `E ξ² · (P(fg) − Pf Pg)`.
* `IsDonskerL2.exists_weakConv_empProcLInf_and_multProcCenteredLInf` and its `_of_weakMoment`
  version: **Theorem 2.9.2, "if" direction, in the book's form** (`E ξ² = 1`): the empirical
  process and the book's multiplier process converge to the **same** tight limit (equality of the
  limits by Lemma 1.5.3, `measure_eq_of_map_coordVec_eq_of_isTight`).
* `IsDonskerL2.adjoin`: adjoining one `L₂(P)` function preserves `IsDonskerL2` (Chebyshev's
  inequality for the new pairs).
* `lintegral_enorm_sq_le_lorentzNorm`, `memLp_id_two_of_lorentzNorm_ne_top`:
  `E ξ² ≤ 2 ‖ξ‖²_{2,1}` (the book's remark on p. 269 that `‖ξ‖_{2,1} < ∞` gives a second
  moment).
* `exists_weakConv_multProcLInf_ratHalfLine`,
  `exists_weakConv_empProcLInf_and_multProcCenteredLInf_ratHalfLine`: non-vacuity, for the rational
  half-line indicators under any law on `ℝ` with Rademacher multipliers (via Theorem 2.5.6 and the
  bracketing bound for monotone functions).

## Deviations from the book

* The book takes "`𝓕` Donsker" with outer probabilities and no measurability; here the Donsker
  property is `IsDonskerL2` (with `L₂(P)` total boundedness), with pointwise measurability
  (Example 2.3.4, p. 174) and an envelope (square-integrable, or integrable plus the weak second
  moment `hwm`). The book derives `P*(F > x) = o(x⁻²)` from the Donsker property by Lemma 2.3.9
  (p. 177); in the integrable-envelope versions it is the hypothesis `hwm`, as elsewhere in the
  library. Under the library's Donsker conditions `hwm` follows from the other hypotheses by
  `tendsto_sq_mul_measure_lt_iSup_centered_of_donsker`
  (`EmpiricalProcess.Symmetrization.DonskerEnvelopeTail`, via Proposition A.2.3 for the tight
  limit).
* Variance one is generalized to `0 < E ξ²` (the covariance is scaled by `E ξ²`). Finiteness of
  `E ξ²` follows from `‖ξ‖_{2,1} < ∞` (`memLp_id_two_of_lorentzNorm_ne_top`); the hypothesis
  `0 < ∫ t² dQ` is only non-degeneracy (it excludes `Q = δ₀`, for which every multiplier process
  vanishes almost surely). The book-form theorems assume `∫ t² dQ = 1`.
* The constant in the transfer is `2 ‖ξ‖_{2,1}` (the library's Lemma 2.9.1 with constant `2`),
  in place of the book's `2√2 ‖ξ‖_{2,1}`; only its finiteness matters.
* The book's proof passes from the mean to the probability versions in both directions by
  Lemma 2.3.11. In the "if" direction (this file), mean ⇒ probability for the multiplier process
  is Markov's inequality, and probability ⇒ mean for the empirical process is the library's
  Lemma 2.3.11 ((ii) ⇒ (iii), p. 178) with desymmetrization (Lemma 2.3.6, p. 175).
  The "only if" direction
  (`Symmetrization.MultiplierCLTConverse`) uses the same Lemma 2.3.11 for the pair class and
  symmetrization (Lemma 2.3.1) with Markov's inequality.
* The book reduces to `Pf = 0` by reindexing with `{f − Pf}`; here the centring is done instead
  by adjoining the constant `1` and the continuous map `centreLInf`, which avoids the `ρ_P` form
  of the Donsker property (Problem 2.1.2 itself is formalized as `isDonsker_iff_isDonskerL2` in
  `Donsker.Characterization`). The marginals of the book's process
  are identified by the finite-dimensional CLT (`weakConv_empiricalVec`) and uniqueness of weak
  limits.

## Formalized elsewhere

* The converse ("only if") direction of Theorem 2.9.2 and the equivalence are in
  `EmpiricalProcess.Symmetrization.MultiplierCLTConverse`
  (`isDonskerL2_of_weakConv_multProcCenteredLInf`,
  `isDonskerL2_iff_exists_weakConv_multProcCenteredLInf`,
  `isDonsker_iff_exists_weakConv_multProcCenteredLInf`), under an envelope in `L₂(P)` and
  pointwise measurability.
* Corollaries 2.9.3 and 2.9.4 (p. 270) are in
  `EmpiricalProcess.Symmetrization.MultiplierCorollaries`
  (`IsDonskerL2.exists_weakConv_jointMultProcLInf`,
  `IsDonskerL2.exists_weakConv_nonCenteredMultProcLInf`), with the limits given by their
  Gaussian marginals.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

section Bridge

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓗 : Set (𝒳 → ℝ)}

/-- `|k^{-1/2} S|` in `[0, ∞]`, for a sum `S` that vanishes when `k = 0`. -/
theorem ofReal_abs_inv_sqrt_mul (k : ℕ) (S : ℝ) (hS : k = 0 → S = 0) :
    ENNReal.ofReal |(√(k : ℝ))⁻¹ * S| = (ENNReal.ofReal √(k : ℝ))⁻¹ * ‖S‖ₑ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hS rfl]
  have hs : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  rw [abs_mul, abs_of_pos (inv_pos.2 hs), ENNReal.ofReal_mul (inv_nonneg.2 hs.le),
    ENNReal.ofReal_inv_of_pos hs, Real.eNorm_eq_ofReal_abs]

/-- The two encodings of the normalized Rademacher mean agree for a countable class of
measurable functions: `∫ radSupMean 𝓗 dPᵏ = k^{-1/2} radMean P 𝓗 k`, i.e.
`E E_ε ‖k^{-1/2} ∑_{i ≤ k} εᵢ Zᵢ‖_𝓗` (the bootstrap files' form) equals the multiplier file's
form. -/
theorem lintegral_radSupMean_eq (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) (k : ℕ) :
    ∫⁻ y, radSupMean 𝓗 y ∂(Measure.pi fun _ : Fin k => P) =
      (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [radSupMean, unifAvg]
  have hs : ENNReal.ofReal √(k : ℝ) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff] at *; exact Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hJ : Measurable fun q : (Fin k → 𝒳) × (Fin k → Bool) =>
      wSup 𝓗 (fun i => boolSign (q.2 i)) q.1 :=
    measurable_wSup hc hm (fun i => boolSign_measurable.comp
      ((measurable_pi_apply i).comp measurable_snd))
      (fun i => (measurable_pi_apply i).comp measurable_fst)
  have hpt : ∀ y : Fin k → 𝒳, radSupMean 𝓗 y = (ENNReal.ofReal √(k : ℝ))⁻¹ *
      ∫⁻ e, wSup 𝓗 (fun i => boolSign (e i)) y ∂(Measure.pi fun _ : Fin k => boolUniform) := by
    intro y
    rw [← rademacherMeasure_eq_pi, lintegral_rademacherMeasure_eq_unifAvg, radSupMean,
      unifAvg, unifAvg, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [wSup, ENNReal.mul_iSup]
    refine iSup_congr fun h => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ => ?_
    exact ofReal_abs_inv_sqrt_mul k _ fun h0 => absurd h0 hk.ne'
  simp_rw [hpt]
  rw [lintegral_const_mul _ hJ.lintegral_prod_right', radMean, signedMean_eq_lintegral hc hm,
    lintegral_lintegral_swap]
  · simp only [one_mul]
    rfl
  · exact hJ.aemeasurable

end Bridge

section Core

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- `‖t h(x)‖_{L₂(Q ⊗ P)} = ‖ξ‖_{L₂(Q)} ‖h‖_{L₂(P)}`. -/
theorem eLpNorm_two_mul_prod (Q : Measure ℝ) [SFinite Q] {h : 𝒳 → ℝ} (hh : Measurable h) :
    eLpNorm (fun y : ℝ × 𝒳 => y.1 * h y.2) 2 (Q.prod P) = eLpNorm id 2 Q * eLpNorm h 2 P := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (f := fun y : ℝ × 𝒳 => y.1 * h y.2)
      (measurable_fst.mul (hh.comp measurable_snd)).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      measurable_id.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hh.aestronglyMeasurable, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← lintegral_prod_mul (measurable_id.eNorm.pow_const _).aemeasurable
      (hh.eNorm.pow_const _).aemeasurable]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  rfl

/-- The multiplier means are asymptotically controlled by the Rademacher means: for centered
multipliers with `‖ξ‖_{2,1} < ∞`, `limsupₙ E‖n^{-1/2} ∑ ξᵢ Zᵢ‖_𝓗 ≤
2 ‖ξ‖_{2,1} limsupₖ E‖k^{-1/2} ∑_{i ≤ k} εᵢ Zᵢ‖_𝓗` (proof of Theorem 2.9.2, p. 269, first display,
upper inequality, with the library's constant `2` for centered multipliers). -/
theorem limsup_weightedMean_le {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) (hi : ∀ h ∈ 𝓗, Integrable h P) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    (hE : envMean P 𝓗 ≠ ∞) :
    limsup (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
        ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q)) atTop ≤
      2 * lorentzNorm Q 2 *
        limsup (fun k : ℕ => (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 k) atTop := by
  have hQ := integrable_of_lorentzNorm_ne_top Q hL
  calc _ ≤ limsup (fun n : ℕ => 2 * ((ENNReal.ofReal √(n : ℝ))⁻¹ *
        ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q))) atTop := by
        refine limsup_le_limsup (Eventually.of_forall fun n => ?_) (by isBoundedDefault)
          (by isBoundedDefault)
        rw [mul_left_comm]
        exact mul_le_mul_right (lintegral_weightedMean_le_two_mul hc hm hi Q hQ hQ0 n) _
    _ = 2 * limsup (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
        ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q)) atTop :=
        ENNReal.limsup_const_mul_of_ne_top (by norm_num)
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_right (limsup_signedMean_le hc hm Q hL hE) _

omit [MeasurableSpace 𝒳] in
/-- `radSupMean` is monotone in the class. -/
theorem radSupMean_mono_class {𝓗 𝓗' : Set (𝒳 → ℝ)} (h : 𝓗 ⊆ 𝓗') {k : ℕ} (y : Fin k → 𝒳) :
    radSupMean 𝓗 y ≤ radSupMean 𝓗' y :=
  unifAvg_mono fun _ => iSup₂_mono' fun f hf => ⟨f, h hf, le_rfl⟩

/-- **Asymptotic equicontinuity of the multiplier process** (proof of Theorem 2.9.2, p. 269):
if the Rademacher means of the pair differences of a pointwise measurable class `𝓕` are
asymptotically small in mean (`hrad`: for every `ε > 0` there is `δ > 0` with
`E E_ε ‖k^{-1/2} ∑ εᵢ Zᵢ‖_{𝓕_δ} ≤ ε` for all large `k`, `𝓕_δ = {f − g : ‖f − g‖_{P,2} < δ}`),
then for i.i.d. multipliers with `E ξ = 0` and `‖ξ‖_{2,1} < ∞`, independent of the data, for
every `x > 0` and `η > 0` there is `δ > 0` with
`P*(sup_{‖f − g‖_{P,2} < δ} |n^{-1/2} ∑ ξᵢ (f − g)(Xᵢ)| > x) ≤ η` for all large `n`. -/
theorem eventually_measure_multiplierSum_le {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      canonLaw (Q.prod P) {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |(√(n : ℝ))⁻¹ * ∑ i : Fin n, (ω i).1 * (f - g) (ω i).2|} ≤ η := by
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have h𝓖m : ∀ f ∈ 𝓖, Measurable f := fun f hf => h𝓕m f (h𝓖𝓕 hf)
  set L := lorentzNorm Q 2
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact ⟨1, one_pos, Eventually.of_forall fun n => le_top⟩
  set c := η * ENNReal.ofReal x
  have hx0 : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx).ne'
  have hc0 : 0 < c := ENNReal.mul_pos hη.ne' hx0
  have hten : Tendsto (fun ε : ℝ => 2 * L * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.mul_ne_top (by norm_num) hL))
  obtain ⟨ε, hεc, hε⟩ := ((hten.eventually (gt_mem_nhds hc0)).and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, K₀, hK₀⟩ := hrad ε hε
  refine ⟨δ, hδ, ?_⟩
  set 𝓗 := pairDiff 𝓖 P δ with h𝓗
  have hc𝓗 : 𝓗.Countable := countable_pairDiff h𝓖c δ
  have hm𝓗 : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨f, hf, g, hg, -, rfl⟩
    exact (h𝓖m f hf).sub (h𝓖m g hg)
  have hi𝓗 : ∀ h ∈ 𝓗, Integrable h P := by
    rintro _ ⟨f, hf, g, hg, -, rfl⟩
    exact ((hf2 f (h𝓖𝓕 hf)).integrable one_le_two).sub
      ((hf2 g (h𝓖𝓕 hg)).integrable one_le_two)
  have hE : envMean P 𝓗 ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ z, ENNReal.ofReal (2 * G z) ∂P)
      (hGi.const_mul 2).lintegral_lt_top.ne ?_
    refine lintegral_mono fun z => iSup₂_le fun h hh => ?_
    obtain ⟨f, hf, g, hg, -, rfl⟩ := hh
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hG f (h𝓖𝓕 hf) z
    have h2 := hG g (h𝓖𝓕 hg) z
    simp only [Pi.sub_apply]
    calc |f z - g z| ≤ |f z| + |g z| := abs_sub _ _
      _ ≤ 2 * G z := by linarith
  have hr : limsup (fun k : ℕ => (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 k) atTop ≤
      ENNReal.ofReal ε := by
    refine limsup_le_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨K₀, fun k hk => ?_⟩)
    rw [← lintegral_radSupMean_eq hc𝓗 hm𝓗 k]
    refine (lintegral_mono fun y => radSupMean_mono_class ?_ y).trans (hK₀ k hk)
    rintro _ ⟨f, hf, g, hg, hfg, rfl⟩
    exact ⟨f, h𝓖𝓕 hf, g, h𝓖𝓕 hg, hfg, rfl⟩
  have hlt : limsup (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q)) atTop < c :=
    ((limsup_weightedMean_le hc𝓗 hm𝓗 hi𝓗 Q hQ0 hL hE).trans
      (by gcongr)).trans_lt hεc
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
  have hWm' : Measurable fun y : Fin n → ℝ × 𝒳 =>
      wSup 𝓗 (fun i => (y i).1) (fun i => (y i).2) :=
    measurable_wSup hc𝓗 hm𝓗 (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i))
  have hWm0 : Measurable fun ω : ℕ → ℝ × 𝒳 =>
      wSup 𝓗 (fun i : Fin n => (ω i).1) (fun i => (ω i).2) :=
    measurable_wSup hc𝓗 hm𝓗 (fun i => measurable_fst.comp (measurable_pi_apply _))
      (fun i => measurable_snd.comp (measurable_pi_apply _))
  set W : (ℕ → ℝ × 𝒳) → ℝ≥0∞ := fun ω => (ENNReal.ofReal √(n : ℝ))⁻¹ *
    wSup 𝓗 (fun i : Fin n => (ω i).1) (fun i => (ω i).2) with hW
  have hWm : Measurable W := hWm0.const_mul _
  have hsub : {ω : ℕ → ℝ × 𝒳 | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
      x < |(√(n : ℝ))⁻¹ * ∑ i : Fin n, (ω i).1 * (f - g) (ω i).2|} ⊆
      {ω | ENNReal.ofReal x ≤ W ω} := by
    rintro ω ⟨f, hf, g, hg, hfg, hlt⟩
    set F : (𝒳 → ℝ) → ℝ := fun h => (√(n : ℝ))⁻¹ * ∑ i : Fin n, (ω i).1 * h (ω i).2
    have h1 : ENNReal.ofReal x ≤ supAbs (pairDiff 𝓕 P δ) F :=
      (ENNReal.ofReal_le_ofReal hlt.le).trans
        (le_iSup₂_of_le (f := fun h _ => ENNReal.ofReal |F h|) (f - g)
          ⟨f, hf, g, hg, hfg, rfl⟩ le_rfl)
    rw [supAbs_pairDiff_eq_of_net h𝓕m hf2 hnet h𝓖𝓕 happrox δ
      (fun i => (√(n : ℝ))⁻¹ * (ω i).1) (fun i => (ω i).2) (F := F) (fun h => by
        simp only [F, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring)] at h1
    refine h1.trans_eq ?_
    simp only [supAbs, hW, wSup, ENNReal.mul_iSup, F]
    refine iSup_congr fun h => iSup_congr fun _ => ?_
    exact ofReal_abs_inv_sqrt_mul n _ fun h0 => by subst h0; simp
  have hint : ∫⁻ ω, W ω ∂canonLaw (Q.prod P) = (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) := by
    have hlaw : (canonLaw (Q.prod P)).map (fun ω (i : Fin n) => canonSample i ω) =
        Measure.pi fun _ : Fin n => Q.prod P :=
      map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample _) (map_canonSample _) n
    simp only [hW]
    rw [lintegral_const_mul _ hWm0, ← lintegral_pairs_eq hc𝓗 hm𝓗 Q n, ← hlaw,
      lintegral_map hWm' (measurable_pi_iff.2 fun i => measurable_canonSample i)]
    rfl
  calc _ ≤ canonLaw (Q.prod P) {ω | ENNReal.ofReal x ≤ W ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, W ω ∂canonLaw (Q.prod P)) / ENNReal.ofReal x :=
        meas_ge_le_lintegral_div hWm.aemeasurable hx0 ENNReal.ofReal_ne_top
    _ ≤ η := by
        rw [hint]
        exact ENNReal.div_le_of_le_mul hn.le

end Core

section PairClass

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [MeasurableSpace 𝒳] in
/-- `t f(x) − t g(x) = t (f − g)(x)`. -/
theorem mul_sub_mul_fun (f g : 𝒳 → ℝ) :
    ((fun y : ℝ × 𝒳 => y.1 * f y.2) - fun y => y.1 * g y.2) = fun y => y.1 * (f - g) y.2 := by
  funext y
  simp only [Pi.sub_apply]
  ring

/-- For centered multipliers the pair empirical process at `(t, x) ↦ t u(x)` is the multiplier
sum `n^{-1/2} ∑ ξᵢ u(Xᵢ)`. -/
theorem empProc_prod_mul {Q : Measure ℝ} [SFinite Q] (hQ0 : ∫ x, x ∂Q = 0) (u : 𝒳 → ℝ) {n : ℕ}
    (z : Fin n → ℝ × 𝒳) :
    empProc (Q.prod P) (fun y => y.1 * u y.2) z = (√(n : ℝ))⁻¹ * ∑ i, (z i).1 * u (z i).2 := by
  rw [empProc, integral_prod_mul (fun t : ℝ => t) u, hQ0, zero_mul]
  simp

/-- **The multiplier class is `L₂`-Donsker**: if the Rademacher means of a pointwise measurable
class `𝓕` are asymptotically `L₂(P)`-equicontinuous (`hrad`), then for centered multipliers with
`‖ξ‖_{2,1} < ∞` and `0 < Eξ² < ∞` the pair class `{(t, x) ↦ t f(x)}` satisfies `IsDonskerL2`
under `Q ⊗ P`. -/
theorem isDonskerL2_multClass {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    (hQ2 : MemLp id 2 Q) (hσ : eLpNorm id 2 Q ≠ 0) :
    IsDonskerL2 (Q.prod P) (multClass 𝓕) := by
  classical
  have h𝓕m := hpm.1
  set σ := eLpNorm id 2 Q with hσdef
  have hσt : σ ≠ ⊤ := hQ2.eLpNorm_ne_top
  have hσr : 0 < σ.toReal := ENNReal.toReal_pos hσ hσt
  have hσeq : ENNReal.ofReal σ.toReal = σ := ENNReal.ofReal_toReal hσt
  have hnorm : ∀ f g, Measurable f → Measurable g →
      eLpNorm ((fun y : ℝ × 𝒳 => y.1 * f y.2) - fun y => y.1 * g y.2) 2 (Q.prod P) =
        σ * eLpNorm (f - g) 2 P := fun f g hf hg => by
    rw [mul_sub_mul_fun, eLpNorm_two_mul_prod Q (hf.sub hg)]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    show MemLp (fun y : ℝ × 𝒳 => y.1 * f y.2) 2 (Q.prod P)
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_two_mul_prod Q (h𝓕m f hf)]
    exact ENNReal.mul_lt_top hσt.lt_top (hf2 f hf).eLpNorm_lt_top
  · intro ε hε
    obtain ⟨S, hS𝓕, hS⟩ := hnet (ε / σ.toReal) (div_pos hε hσr)
    refine ⟨S.image fun f y => y.1 * f y.2, ?_, ?_⟩
    · intro h hh
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hh
      exact ⟨f, hS𝓕 hf, rfl⟩
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨g, hgS, hfg⟩ := hS f hf
      refine ⟨fun y => y.1 * g y.2, Finset.mem_image_of_mem _ hgS, ?_⟩
      rw [hnorm f g (h𝓕m f hf) (h𝓕m g (hS𝓕 hgS))]
      calc σ * eLpNorm (f - g) 2 P < σ * ENNReal.ofReal (ε / σ.toReal) :=
            ENNReal.mul_lt_mul_right hσ hσt hfg
        _ = ENNReal.ofReal ε := by
            have hε' : ε = σ.toReal * (ε / σ.toReal) := by field_simp
            conv_rhs => rw [hε', ENNReal.ofReal_mul hσr.le, hσeq]
  · intro x hx η hη
    obtain ⟨δ, hδ, hev⟩ := eventually_measure_multiplierSum_le hpm hf2 hnet hGi hG hrad Q hQ0 hL
      hx hη
    refine ⟨σ.toReal * δ, mul_pos hσr hδ, hev.mono fun n hn => (measure_mono ?_).trans hn⟩
    rintro ω ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, hfg, hlt⟩
    refine ⟨f, hf, g, hg, ?_, ?_⟩
    · rw [hnorm f g (h𝓕m f hf) (h𝓕m g hg), ENNReal.ofReal_mul hσr.le, hσeq] at hfg
      exact (ENNReal.mul_lt_mul_iff_right hσ hσt).1 hfg
    · rw [mul_sub_mul_fun, empProc_prod_mul hQ0] at hlt
      exact hlt

end PairClass

section WeakConvergence

/-- Finite-dimensional projections commute with reindexing. -/
theorem coordVec_lInfPrecomp {S T : Type*} (m : S → T) {k : ℕ} (c : Fin k → S) (z : LInf T) :
    coordVec c (lInfPrecomp m z) = coordVec (m ∘ c) z := rfl

/-- The multiplier process `f ↦ n^{-1/2} ∑ᵢ ξᵢ f(Xᵢ)` at the pairs `zᵢ = (ξᵢ, Xᵢ)`, as an element
of `ℓ^∞(𝓕)` (bounded by `n^{-1/2} ∑ |ξᵢ| G(Xᵢ)` for an envelope `G`). -/
noncomputable def multProcLInf {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {n : ℕ} (z : Fin n → ℝ × 𝒳) : LInf 𝓕 :=
  ⟨fun f => (√(n : ℝ))⁻¹ * ∑ i, (z i).1 * (f : 𝒳 → ℝ) (z i).2,
    memℓp_infty_iff.2 ⟨(√(n : ℝ))⁻¹ * ∑ i, |(z i).1| * G (z i).2, by
      rintro _ ⟨f, rfl⟩
      show ‖(√(n : ℝ))⁻¹ * ∑ i, (z i).1 * (f : 𝒳 → ℝ) (z i).2‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hG f f.2 _) (abs_nonneg _)⟩⟩

omit [MeasurableSpace 𝒳] in
@[simp]
theorem multProcLInf_apply {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {n : ℕ} (z : Fin n → ℝ × 𝒳) (f : 𝓕) :
    multProcLInf hG z f = (√(n : ℝ))⁻¹ * ∑ i, (z i).1 * (f : 𝒳 → ℝ) (z i).2 := rfl

/-- The index map `f ↦ ((t, x) ↦ t f(x))` from `𝓕` onto `multClass 𝓕`. -/
def multIndex (𝓕 : Set (𝒳 → ℝ)) (f : 𝓕) : multClass 𝓕 :=
  ⟨fun y => y.1 * (f : 𝒳 → ℝ) y.2, f, f.2, rfl⟩

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [MeasurableSpace 𝒳] in
/-- `|t| G(x)` is an envelope of `multClass 𝓕` when `G` is one of `𝓕`. -/
theorem multClass_envelope {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∀ h ∈ multClass 𝓕, ∀ y : ℝ × 𝒳, |h y| ≤ |y.1| * G y.2 := by
  rintro _ ⟨f, hf, rfl⟩ y
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hG f hf y.2) (abs_nonneg _)

/-- The multiplier process is the pair empirical process reindexed by `multIndex`. -/
theorem multProcLInf_eq {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {Q : Measure ℝ} [SFinite Q] (hQ0 : ∫ x, x ∂Q = 0)
    (hGi' : Integrable (fun y : ℝ × 𝒳 => |y.1| * G y.2) (Q.prod P)) {n : ℕ}
    (z : Fin n → ℝ × 𝒳) :
    multProcLInf hG z =
      lInfPrecomp (multIndex 𝓕) (empProcLInf (Q.prod P) hGi' (multClass_envelope hG) z) := by
  ext f
  simp only [multProcLInf_apply, lInfPrecomp_apply, empProcLInf_apply, multIndex]
  exact (empProc_prod_mul hQ0 _ z).symm

/-- The covariance of `ξ f(X)` and `ξ g(X)` for centered `ξ` independent of `X`:
`E ξ² · P(fg)`. -/
theorem covariance_canonSample_mul {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) {f g : 𝒳 → ℝ} (hf : Measurable f) (hg : Measurable g) :
    cov[(fun y : ℝ × 𝒳 => y.1 * f y.2) ∘ canonSample 0,
        (fun y : ℝ × 𝒳 => y.1 * g y.2) ∘ canonSample 0; canonLaw (Q.prod P)] =
      (∫ t, t ^ 2 ∂Q) * ∫ x, f x * g x ∂P := by
  have hmap := map_canonSample (Q.prod P) 0
  have h0 := (measurable_canonSample (𝒳 := ℝ × 𝒳) 0).aemeasurable (μ := canonLaw (Q.prod P))
  have key : ∀ F : ℝ × 𝒳 → ℝ, Measurable F →
      ∫ ω, F (canonSample 0 ω) ∂canonLaw (Q.prod P) = ∫ y, F y ∂(Q.prod P) := fun F hF => by
    conv_rhs => rw [← hmap]
    rw [integral_map h0 hF.aestronglyMeasurable]
  have hF : ∀ u : 𝒳 → ℝ, Measurable u → ∫ ω, ((fun y : ℝ × 𝒳 => y.1 * u y.2) ∘
      canonSample 0) ω ∂canonLaw (Q.prod P) = 0 := fun u hu => by
    rw [show (∫ ω, ((fun y : ℝ × 𝒳 => y.1 * u y.2) ∘ canonSample 0) ω
        ∂canonLaw (Q.prod P)) = ∫ ω, (fun y : ℝ × 𝒳 => y.1 * u y.2) (canonSample 0 ω)
        ∂canonLaw (Q.prod P) from rfl,
      key (fun y : ℝ × 𝒳 => y.1 * u y.2) (measurable_fst.mul (hu.comp measurable_snd)),
      integral_prod_mul (fun t : ℝ => t) u, hQ0, zero_mul]
  rw [covariance, hF f hf, hF g hg]
  simp only [sub_zero, Function.comp_apply]
  rw [key (fun y : ℝ × 𝒳 => (y.1 * f y.2) * (y.1 * g y.2))
    ((measurable_fst.mul (hf.comp measurable_snd)).mul
      (measurable_fst.mul (hg.comp measurable_snd)))]
  rw [← integral_prod_mul (fun t : ℝ => t ^ 2) (fun x => f x * g x)]
  congr 1
  funext y
  ring

end WeakConvergence

section Main

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **`‖ξ‖_{2,1} < ∞` gives a second moment** (stated without proof on p. 269):
`E ξ² ≤ 2 ‖ξ‖²_{2,1}`. By the layer-cake formula `E ξ² = 2 ∫₀^∞ t P(|ξ| > t) dt`, and
`t P(|ξ| > t)^{1/2} ≤ ∫₀^t P(|ξ| > s)^{1/2} ds ≤ ‖ξ‖_{2,1}` since the integrand is
nonincreasing. The constant `2` is the library's own. -/
theorem lintegral_enorm_sq_le_lorentzNorm (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂Q ≤ 2 * lorentzNorm Q 2 ^ 2 := by
  set L := lorentzNorm Q 2 with hLdef
  rcases eq_or_ne L ⊤ with hL | hL
  · rw [hL]
    simp
  have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul (μ := Q) (f := fun x : ℝ => |x|)
    (Eventually.of_forall fun x => abs_nonneg x) continuous_abs.measurable.aemeasurable
    (p := 2) two_pos
  have heq : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂Q = ∫⁻ x, ENNReal.ofReal (|x| ^ (2 : ℝ)) ∂Q :=
    lintegral_congr fun x => by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) (by norm_num)]
  rw [heq, hlc]
  have hpt : ∀ t ∈ Ioi (0 : ℝ), Q {a | t < |a|} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) ≤
      L * Q {a | t < |a|} ^ (2 : ℝ)⁻¹ := by
    intro t ht
    set q := Q {a | t < |a|}
    have hsq : q = q ^ (2 : ℝ)⁻¹ * q ^ (2 : ℝ)⁻¹ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, ENNReal.rpow_one]
    have hb : ENNReal.ofReal t * q ^ (2 : ℝ)⁻¹ ≤ L := by
      calc ENNReal.ofReal t * q ^ (2 : ℝ)⁻¹ = ∫⁻ _ in Ioo 0 t, q ^ (2 : ℝ)⁻¹ := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
        _ ≤ ∫⁻ s in Ioo 0 t, Q {a | s < |a|} ^ (2 : ℝ)⁻¹ :=
            lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2
              (Eventually.of_forall fun s hs => ENNReal.rpow_le_rpow
                (measure_mono fun a ha => lt_trans hs.2 ha) (by norm_num)))
        _ ≤ L := lintegral_mono_set Ioo_subset_Ioi_self
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    calc q * ENNReal.ofReal t = q ^ (2 : ℝ)⁻¹ * (ENNReal.ofReal t * q ^ (2 : ℝ)⁻¹) := by
          conv_lhs => rw [hsq]
          ring
      _ ≤ q ^ (2 : ℝ)⁻¹ * L := by gcongr
      _ = L * q ^ (2 : ℝ)⁻¹ := mul_comm _ _
  calc ENNReal.ofReal 2 * ∫⁻ t in Ioi 0, Q {a | t < |a|} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1))
      ≤ ENNReal.ofReal 2 * ∫⁻ t in Ioi 0, L * Q {a | t < |a|} ^ (2 : ℝ)⁻¹ := by
        exact mul_le_mul_right (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall hpt))) _
    _ = 2 * L ^ 2 := by
        rw [lintegral_const_mul' _ _ hL]
        change ENNReal.ofReal 2 * (L * L) = 2 * L ^ 2
        rw [ENNReal.ofReal_ofNat, sq]

/-- `‖ξ‖_{2,1} < ∞` implies `ξ ∈ L₂` (`lintegral_enorm_sq_le_lorentzNorm`). -/
theorem memLp_id_two_of_lorentzNorm_ne_top (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hL : lorentzNorm Q 2 ≠ ∞) : MemLp id 2 Q := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    measurable_id.aestronglyMeasurable, ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hL))
    (lintegral_enorm_sq_le_lorentzNorm Q)

/-- `0 < E ξ²` gives `ξ ∈ L₂` and `‖ξ‖₂ ≠ 0` (a Bochner integral of a non-integrable function is
`0`). -/
theorem memLp_id_two_of_integral_sq_pos {Q : Measure ℝ} (h : 0 < ∫ t, t ^ 2 ∂Q) :
    MemLp id 2 Q ∧ eLpNorm id 2 Q ≠ 0 := by
  have hi : Integrable (fun t : ℝ => t ^ 2) Q := by
    by_contra hni
    rw [integral_undef hni] at h
    exact lt_irrefl _ h
  refine ⟨(memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hi, fun h0 => ?_⟩
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h0
  have : ∫ t, t ^ 2 ∂Q = 0 := by
    rw [integral_congr_ae (h0.mono fun t ht => show t ^ 2 = (0 : ℝ → ℝ) t by
      have ht' : t = 0 := by simpa using ht
      simp [ht'])]
    simp
  linarith

/-- **A variant of Theorem 2.9.2 for the uncentred multiplier process** (van der Vaart and
Wellner (2023), p. 269, "if" direction, with `n^{-1/2} ∑ ξᵢ δ_{Xᵢ}` in place of the book's
`n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)`; the two coincide when `Pf = 0` for every `f`): under
the hypotheses of `eventually_measure_multiplierSum_le`, an integrable envelope and
`0 < E ξ²`, the multiplier process converges weakly in `ℓ^∞(𝓕)` to a tight Borel probability
measure whose marginals are centered Gaussian with covariance `E ξ² · P(fg)` (not the
Brownian-bridge covariance `E ξ² · (P(fg) − Pf Pg)` unless `Pf = 0`; for the book's process see
`exists_weakConv_multProcCenteredLInf_of_insert`). -/
theorem exists_weakConv_multProcLInf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    (hQ2 : 0 < ∫ t, t ^ 2 ∂Q) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => multProcLInf hG (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (Matrix.of fun j l => (∫ t, t ^ 2 ∂Q) * ∫ x, (φ j : 𝒳 → ℝ) x * (φ l : 𝒳 → ℝ) x ∂P) := by
  obtain ⟨hQm, hσ⟩ := memLp_id_two_of_integral_sq_pos hQ2
  have hQ := integrable_of_lorentzNorm_ne_top Q hL
  have hGi' : Integrable (fun y : ℝ × 𝒳 => |y.1| * G y.2) (Q.prod P) := hQ.abs.mul_prod hGi
  have hD := isDonskerL2_multClass hpm hf2 hnet hGi hG hrad Q hQ0 hL hQm hσ
  have : Nonempty (multClass 𝓕) := ⟨multIndex 𝓕 (Classical.arbitrary 𝓕)⟩
  have hFm : ∀ h ∈ multClass 𝓕, Measurable h := by
    rintro _ ⟨f, hf, rfl⟩
    exact measurable_fst.mul ((hpm.1 f hf).comp measurable_snd)
  obtain ⟨ν₀, hν₀, ht₀, hw₀, hm₀⟩ := hD.exists_weakConv hFm hGi' (multClass_envelope hG)
  have hc := continuous_lInfPrecomp (multIndex 𝓕)
  have hνp : IsProbabilityMeasure (ν₀.map (lInfPrecomp (multIndex 𝓕))) :=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2 hν₀
  refine ⟨ν₀.map (lInfPrecomp (multIndex 𝓕)), hνp, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨K, hK, hνK⟩ := ht₀ ε hε
    refine ⟨_, hK.image hc, hνK.trans ?_⟩
    exact (measure_mono (subset_preimage_image _ _)).trans
      (Measure.le_map_apply hc.measurable.aemeasurable _)
  · have heq : (fun n (ω : ℕ → ℝ × 𝒳) => multProcLInf hG (fun i : Fin n => canonSample i ω)) =
        fun n ω => lInfPrecomp (multIndex 𝓕)
          (empProcLInf (Q.prod P) hGi' (multClass_envelope hG)
            (fun i : Fin n => canonSample i ω)) := by
      funext n ω
      exact multProcLInf_eq hG hQ0 hGi' _
    rw [heq]
    exact hw₀.map hc
  · intro k φ
    refine map_coordVec_eq fun g => ?_
    rw [integral_map (f := fun z => g (coordVec φ z)) hc.measurable.aemeasurable
      (g.continuous.comp (continuous_coordVec φ)).aestronglyMeasurable]
    simp_rw [coordVec_lInfPrecomp]
    rw [hm₀ k (multIndex 𝓕 ∘ φ) g]
    congr 3
    ext j l
    exact covariance_canonSample_mul hQ0 (hpm.1 _ (φ j).2) (hpm.1 _ (φ l).2)

end Main

section Donsker

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- The Rademacher hypothesis `hrad` in the product-space form from the library's form on the
canonical sequence space. -/
theorem lintegral_radSupMean_pi_le {𝓗 : Set (𝒳 → ℝ)} (k : ℕ) :
    ∫⁻ y, radSupMean 𝓗 y ∂(Measure.pi fun _ : Fin k => P) ≤
      ∫⁻ ω, radSupMean 𝓗 (fun i : Fin k => canonSample i ω) ∂canonLaw P := by
  rw [← map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample P) (map_canonSample P) k]
  exact lintegral_map_le _
    (measurable_pi_iff.2 fun i : Fin k => measurable_canonSample (i : ℕ)).aemeasurable

/-- **`hrad` for `L₂`-Donsker classes with a square-integrable envelope** (Lemma 2.3.11,
(ii) ⇒ (iii), p. 178, with desymmetrization, Lemma 2.3.6, p. 175), from
`exists_lintegral_radSupMean_pairDiff_le_of_donsker`. -/
theorem IsDonskerL2.exists_lintegral_radSupMean_le_of_memLp {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε := by
  have hmap := map_canonSample P 0
  have h := exists_lintegral_radSupMean_pairDiff_le_of_donsker measurable_canonSample
    (iIndepFun_canonSample P) (identDistrib_canonSample P) hpm (by rw [hmap]; exact hG2) hG
    (by rw [hmap]; exact hD.2.2)
  rw [hmap] at h
  intro ε hε
  obtain ⟨δ, hδ, K₀, hK⟩ := h ε hε
  exact ⟨δ, hδ, K₀, fun k hk => (lintegral_radSupMean_pi_le k).trans (hK k hk)⟩

/-- **`hrad` for `L₂`-Donsker classes with an integrable envelope and the weak second moment
`t² P*(‖f(X₀) − Pf‖_𝓕 > t) → 0`** (the conclusion of Lemma 2.3.9, p. 177, assumed), from
`exists_lintegral_radSupMean_pairDiff_le_of_weakMoment`. -/
theorem IsDonskerL2.exists_lintegral_radSupMean_le_of_weakMoment {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * canonLaw P {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (canonSample 0 ω) - ∫ y, f y ∂P‖ₑ}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε := by
  have hmap := map_canonSample P 0
  have h := exists_lintegral_radSupMean_pairDiff_le_of_weakMoment measurable_canonSample
    (iIndepFun_canonSample P) (identDistrib_canonSample P) hpm (by rw [hmap]; exact hGi) hG
    (by rw [hmap]; exact hD.1) (by rw [hmap]; exact hD.2.1) (by rw [hmap]; exact hwm)
    (by rw [hmap]; exact hD.2.2)
  rw [hmap] at h
  intro ε hε
  obtain ⟨δ, hδ, K₀, hK⟩ := h ε hε
  exact ⟨δ, hδ, K₀, fun k hk => (lintegral_radSupMean_pi_le k).trans (hK k hk)⟩

/-- **The uncentred variant of Theorem 2.9.2** (p. 269; see `exists_weakConv_multProcLInf`) for
`L₂`-Donsker classes with a square-integrable envelope. -/
theorem IsDonskerL2.exists_weakConv_multProcLInf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞) (hQ2 : 0 < ∫ t, t ^ 2 ∂Q) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => multProcLInf hG (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (Matrix.of fun j l => (∫ t, t ^ 2 ∂Q) * ∫ x, (φ j : 𝒳 → ℝ) x * (φ l : 𝒳 → ℝ) x ∂P) :=
  EmpiricalProcess.exists_weakConv_multProcLInf hpm hD.1 hD.2.1 (hG2.integrable one_le_two) hG
    (hD.exists_lintegral_radSupMean_le_of_memLp hpm hG2 hG) Q hQ0 hL hQ2

/-- **The uncentred variant of Theorem 2.9.2** (p. 269; see `exists_weakConv_multProcLInf`) for
`L₂`-Donsker classes with an integrable envelope and the weak second moment `hwm` (the
conclusion of Lemma 2.3.9, p. 177, assumed). -/
theorem IsDonskerL2.exists_weakConv_multProcLInf_of_weakMoment {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * canonLaw P {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (canonSample 0 ω) - ∫ y, f y ∂P‖ₑ}) atTop (𝓝 0))
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞) (hQ2 : 0 < ∫ t, t ^ 2 ∂Q) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => multProcLInf hG (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (Matrix.of fun j l => (∫ t, t ^ 2 ∂Q) * ∫ x, (φ j : 𝒳 → ℝ) x * (φ l : 𝒳 → ℝ) x ∂P) :=
  EmpiricalProcess.exists_weakConv_multProcLInf hpm hD.1 hD.2.1 hGi hG
    (hD.exists_lintegral_radSupMean_le_of_weakMoment hpm hGi hG hwm) Q hQ0 hL hQ2

/-- `cov(f(X₀), g(X₀)) = P((f − Pf)(g − Pg))` on the canonical sequence space. -/
theorem covariance_canonSample_eq {f g : 𝒳 → ℝ} (hf : Measurable f) (hg : Measurable g) :
    cov[f ∘ canonSample 0, g ∘ canonSample 0; canonLaw P] =
      ∫ x, (f x - ∫ y, f y ∂P) * (g x - ∫ y, g y ∂P) ∂P := by
  have hmap := map_canonSample P 0
  have h0 := (measurable_canonSample (𝒳 := 𝒳) 0).aemeasurable (μ := canonLaw P)
  have hF : ∀ u : 𝒳 → ℝ, Measurable u → ∫ ω, u (canonSample 0 ω) ∂canonLaw P =
      ∫ x, u x ∂P := fun u hu => by
    conv_rhs => rw [← hmap]
    rw [integral_map h0 hu.aestronglyMeasurable]
  rw [covariance]
  simp only [Function.comp_apply]
  rw [hF f hf, hF g hg]
  exact hF (fun x => (f x - ∫ y, f y ∂P) * (g x - ∫ y, g y ∂P))
    ((hf.sub_const _).mul (hg.sub_const _))

end Donsker

/-! ### The centered multiplier process `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` -/

section Centred

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- `∫ h² < δ²` when `‖h‖_{P,2} < δ`. -/
theorem integral_sq_lt_of_eLpNorm_lt {h : 𝒳 → ℝ} (hh : MemLp h 2 P) {δ : ℝ} (hδ : 0 < δ)
    (hlt : eLpNorm h 2 P < ENNReal.ofReal δ) : ∫ x, h x ^ 2 ∂P < δ ^ 2 := by
  rw [hh.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.ofReal_lt_ofReal_iff hδ] at hlt
  have heq : ∫ x, ‖h x‖ ^ (ENNReal.toReal 2) ∂P = ∫ x, h x ^ 2 ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [heq, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow,
    Real.sqrt_lt' hδ] at hlt
  exact hlt

/-- Chebyshev's inequality for `𝔾ₙ g` on the canonical sequence space (from
`measure_abs_empProc_ge_le`). -/
theorem measure_le_abs_empProc_canonSample_le {g : 𝒳 → ℝ} (hg : MemLp g 2 P) {ε : ℝ}
    (hε : 0 < ε) (n : ℕ) :
    canonLaw P {ω | ε ≤ |empProc P g (fun i : Fin n => canonSample i ω)|} ≤
      ENNReal.ofReal ((∫ x, g x ^ 2 ∂P) / ε ^ 2) := by
  have hm : Measurable fun ω (i : Fin n) => canonSample (𝒳 := 𝒳) i ω :=
    measurable_pi_iff.2 fun i => measurable_canonSample (i : ℕ)
  refine (Measure.le_map_apply hm.aemeasurable {y | ε ≤ |empProc P g y|}).trans ?_
  rw [map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample P) (map_canonSample P) n]
  exact DoubleML.measure_abs_empProc_ge_le P hg hε n

/-- **Adding one function preserves the `L₂`-Donsker property**: if `𝓕` is `IsDonskerL2` and
`u ∈ L₂(P)`, so is `𝓕 ∪ {u}` (the library's own lemma; it is the step that lets the centring
constant `1` be adjoined to `𝓕`). The only new pairs are `(f, u)`: when `‖f − u‖_{P,2}` is
small, `f` is close to a fixed `f' ∈ 𝓕` with `‖f' − u‖_{P,2}` small, and `𝔾ₙ(f' − u)` is
controlled by Chebyshev's inequality. -/
theorem IsDonskerL2.adjoin {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓕) {u : 𝒳 → ℝ}
    (hu : MemLp u 2 P) :
    IsDonskerL2 P (insert u 𝓕) := by
  classical
  obtain ⟨h2, hnet, haec⟩ := hD
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    rcases hf with rfl | hf
    exacts [hu, h2 f hf]
  · intro ε hε
    obtain ⟨S, hS, hSn⟩ := hnet ε hε
    refine ⟨insert u S, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset_insert hS
    · intro f hf
      rcases hf with rfl | hf
      · refine ⟨f, Finset.mem_insert_self _ _, ?_⟩
        rw [sub_self, eLpNorm_zero]
        exact ENNReal.ofReal_pos.2 hε
      · obtain ⟨g, hg, hfg⟩ := hSn f hf
        exact ⟨g, Finset.mem_insert_of_mem hg, hfg⟩
  intro x hx η hη
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact ⟨1, one_pos, Eventually.of_forall fun _ => le_top⟩
  have hη2 : (0 : ℝ≥0∞) < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨δ₀, hδ₀, hev⟩ := haec (x / 2) (half_pos hx) (η / 2) hη2
  obtain ⟨r, -, hrpos, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη2
  have hr0 : 0 < r := ENNReal.ofReal_pos.1 hrpos
  set δ := min (δ₀ / 2) (x / 2 * √r) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (mul_pos (half_pos hx) (Real.sqrt_pos.2 hr0))
  have hδδ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (half_le_self hδ₀.le)
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf => (h2 f hf).integrable one_le_two
  have hui : Integrable u P := hu.integrable one_le_two
  have hzero : ∀ {n : ℕ} (y : Fin n → 𝒳), empProc P (u - u) y = 0 := fun y => by
    simp [empProc]
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with n hn
  set E₁ := {ω : ℕ → 𝒳 | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ₀ ∧
    x / 2 < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} with hE₁
  have hin : ∀ ω, ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ →
      x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)| → ω ∈ E₁ :=
    fun ω f hf g hg hfg hlt => ⟨f, hf, g, hg, hfg.trans_le (ENNReal.ofReal_le_ofReal hδδ₀),
      (half_lt_self hx).trans hlt⟩
  -- the sign flip for pairs `(u, g)`
  have hflip : ∀ {n : ℕ} (y : Fin n → 𝒳) (g : 𝒳 → ℝ), Integrable g P →
      |empProc P (u - g) y| = |empProc P (g - u) y| := fun y g hg => by
    rw [empProc_sub hui hg, empProc_sub hg hui, abs_sub_comm]
  by_cases hex : ∃ f' ∈ 𝓕, eLpNorm (f' - u) 2 P < ENNReal.ofReal δ
  · obtain ⟨f', hf', hf'u⟩ := hex
    set E₂ := {ω : ℕ → 𝒳 | x / 2 ≤ |empProc P (f' - u) (fun i : Fin n => canonSample i ω)|}
    have hE₂ : canonLaw P E₂ ≤ η / 2 := by
      refine (measure_le_abs_empProc_canonSample_le ((h2 f' hf').sub hu) (half_pos hx) n).trans
        (le_trans ?_ hr.le)
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq := integral_sq_lt_of_eLpNorm_lt ((h2 f' hf').sub hu) hδ hf'u
      rw [div_le_iff₀ (by positivity)]
      calc ∫ z, (f' - u) z ^ 2 ∂P ≤ δ ^ 2 := hsq.le
        _ ≤ (x / 2 * √r) ^ 2 := pow_le_pow_left₀ hδ.le (min_le_right _ _) 2
        _ = r * (x / 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt hr0.le]; ring
    -- pairs `(f, u)` with `f ∈ 𝓕`
    have hkey : ∀ ω, ∀ f ∈ 𝓕, eLpNorm (f - u) 2 P < ENNReal.ofReal δ →
        x < |empProc P (f - u) (fun i : Fin n => canonSample i ω)| → ω ∈ E₁ ∪ E₂ := by
      intro ω f hf hfu hlt
      have hff' : eLpNorm (f - f') 2 P < ENNReal.ofReal δ₀ := by
        have hsplit : f - f' = (f - u) + (u - f') := by abel
        calc eLpNorm (f - f') 2 P ≤ eLpNorm (f - u) 2 P + eLpNorm (u - f') 2 P := by
              rw [hsplit]; exact eLpNorm_add_le one_le_two
          _ < ENNReal.ofReal δ + ENNReal.ofReal δ := by
              rw [eLpNorm_sub_comm u f']
              exact ENNReal.add_lt_add hfu hf'u
          _ = ENNReal.ofReal (2 * δ) := by
              rw [← ENNReal.ofReal_add hδ.le hδ.le, two_mul]
          _ ≤ ENNReal.ofReal δ₀ := ENNReal.ofReal_le_ofReal (by
              have := min_le_left (δ₀ / 2) (x / 2 * √r); linarith)
      have hsum : empProc P (f - u) (fun i : Fin n => canonSample i ω) =
          empProc P (f - f') (fun i : Fin n => canonSample i ω) +
            empProc P (f' - u) (fun i : Fin n => canonSample i ω) := by
        rw [← empProc_add P ((hint f hf).sub (hint f' hf')) ((hint f' hf').sub hui)]
        congr 1
        abel
      by_cases h1 : x / 2 < |empProc P (f - f') (fun i : Fin n => canonSample i ω)|
      · exact Or.inl ⟨f, hf, f', hf', hff', h1⟩
      · refine Or.inr (show x / 2 ≤ _ from ?_)
        rw [hsum] at hlt
        have := abs_add_le (empProc P (f - f') (fun i : Fin n => canonSample i ω))
          (empProc P (f' - u) (fun i : Fin n => canonSample i ω))
        push Not at h1
        linarith
    refine (measure_mono (t := E₁ ∪ E₂) ?_).trans ((measure_union_le _ _).trans ?_)
    · rintro ω ⟨f, hf, g, hg, hfg, hlt⟩
      rcases hf with rfl | hf <;> rcases hg with rfl | hg
      · rw [hzero] at hlt
        exact absurd hlt (by simp [hx.le])
      · rw [hflip _ g (hint g hg)] at hlt
        rw [eLpNorm_sub_comm] at hfg
        exact hkey ω g hg hfg hlt
      · exact hkey ω f hf hfg hlt
      · exact Or.inl (hin ω f hf g hg hfg hlt)
    · calc canonLaw P E₁ + canonLaw P E₂ ≤ η / 2 + η / 2 := add_le_add hn hE₂
        _ = η := ENNReal.add_halves η
  · push Not at hex
    refine (measure_mono (t := E₁) ?_).trans (hn.trans ENNReal.half_le_self)
    rintro ω ⟨f, hf, g, hg, hfg, hlt⟩
    rcases hf with rfl | hf <;> rcases hg with rfl | hg
    · rw [hzero] at hlt
      exact absurd hlt (by simp [hx.le])
    · rw [eLpNorm_sub_comm] at hfg
      exact absurd hfg (not_lt.2 (hex g hg))
    · exact absurd hfg (not_lt.2 (hex f hf))
    · exact hin ω f hf g hg hfg hlt

/-- Adjoining a measurable function preserves pointwise measurability. -/
theorem IsPointwiseMeasurable.adjoin {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕)
    {u : 𝒳 → ℝ} (hum : Measurable u) : IsPointwiseMeasurable (insert u 𝓕) := by
  obtain ⟨hm, 𝓖, h𝓖, hc, happrox⟩ := hpm
  refine ⟨fun f hf => ?_, insert u 𝓖, Set.insert_subset_insert h𝓖, hc.insert u,
    fun f hf => ?_⟩
  · rcases hf with rfl | hf
    exacts [hum, hm f hf]
  · rcases hf with rfl | hf
    · exact ⟨fun _ => f, fun _ => Set.mem_insert _ _, fun _ => tendsto_const_nhds⟩
    · obtain ⟨g, hg, hlim⟩ := happrox f hf
      exact ⟨g, fun m => Set.mem_insert_of_mem _ (hg m), hlim⟩

/-- The means `f ↦ Pf` as an element of `ℓ^∞(𝓕)`, bounded by `PG`. -/
noncomputable def meanLInf (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) : LInf 𝓕 :=
  ⟨fun f => ∫ x, (f : 𝒳 → ℝ) x ∂P, memℓp_infty_iff.2 ⟨∫ x, G x ∂P, by
    rintro _ ⟨f, rfl⟩
    exact norm_integral_le_of_norm_le hGi (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hG f f.2 z)⟩⟩

omit [IsProbabilityMeasure P] in
@[simp]
theorem meanLInf_apply {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (f : 𝓕) :
    meanLInf P hGi hG f = ∫ x, (f : 𝒳 → ℝ) x ∂P := rfl

/-- Evaluation at a point is continuous on `ℓ^∞(T)`. -/
theorem continuous_lInf_eval {T : Type*} (t : T) : Continuous fun z : LInf T => z t :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun z w => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_apply_sub_le z w t).continuous

/-- **The centring map** `z ↦ (f ↦ z(f) − z(u) Pf)` from `ℓ^∞(𝓕 ∪ {u})` to `ℓ^∞(𝓕)`. With
`u = 1` it sends `n^{-1/2} ∑ ξᵢ δ_{Xᵢ}` on `𝓕 ∪ {1}` to `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` on `𝓕`. -/
noncomputable def centreLInf (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (u : 𝒳 → ℝ)
    (z : LInf (insert u 𝓕 : Set (𝒳 → ℝ))) : LInf 𝓕 :=
  lInfPrecomp (fun f : 𝓕 => (⟨f, Set.mem_insert_of_mem _ f.2⟩ : (insert u 𝓕 : Set _))) z -
    z ⟨u, Set.mem_insert _ _⟩ • meanLInf P hGi hG

omit [IsProbabilityMeasure P] in
theorem continuous_centreLInf {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (u : 𝒳 → ℝ) : Continuous (centreLInf P hGi hG u) :=
  (continuous_lInfPrecomp _).sub ((continuous_lInf_eval _).smul continuous_const)

/-- The centered multiplier process `f ↦ n^{-1/2} ∑ᵢ ξᵢ (f(Xᵢ) − Pf)` at the pairs
`zᵢ = (ξᵢ, Xᵢ)`, as an element of `ℓ^∞(𝓕)`: the book's `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)`. -/
noncomputable def multProcCenteredLInf (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (z : Fin n → ℝ × 𝒳) :
    LInf 𝓕 :=
  multProcLInf (𝓕 := 𝓕) hG z - ((√(n : ℝ))⁻¹ * ∑ i, (z i).1) • meanLInf P hGi hG

omit [IsProbabilityMeasure P] in
@[simp]
theorem multProcCenteredLInf_apply {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (z : Fin n → ℝ × 𝒳) (f : 𝓕) :
    multProcCenteredLInf P hGi hG z f =
      (√(n : ℝ))⁻¹ * ∑ i, (z i).1 * ((f : 𝒳 → ℝ) (z i).2 - ∫ x, (f : 𝒳 → ℝ) x ∂P) := by
  simp only [multProcCenteredLInf, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, multProcLInf_apply, meanLInf_apply]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

omit [IsProbabilityMeasure P] [MeasurableSpace 𝒳] in
/-- The envelope `|G| + 1` of `𝓕 ∪ {1}`. -/
theorem insert_one_envelope {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∀ f ∈ (insert (fun _ => (1 : ℝ)) 𝓕 : Set (𝒳 → ℝ)), ∀ z, |f z| ≤ ‖G z‖ + 1 := by
  intro f hf z
  rcases hf with rfl | hf
  · simp
  · rw [Real.norm_eq_abs]
    linarith [hG f hf z, le_abs_self (G z)]

omit [IsProbabilityMeasure P] in
/-- The centring map sends the multiplier process on `𝓕 ∪ {1}` to the centered one on `𝓕`. -/
theorem centreLInf_multProcLInf {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (z : Fin n → ℝ × 𝒳) :
    centreLInf P hGi hG (fun _ => 1) (multProcLInf (insert_one_envelope hG) z) =
      multProcCenteredLInf P hGi hG z := by
  ext f
  simp only [centreLInf, multProcCenteredLInf, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, lInfPrecomp_apply, multProcLInf_apply, mul_one]

/-- `E[ξ u(X)] = 0` for centered `ξ` independent of `X`. -/
theorem integral_canonSample_mul_eq_zero {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) {u : 𝒳 → ℝ} (hu : Measurable u) :
    ∫ ω, ((fun y : ℝ × 𝒳 => y.1 * u y.2) ∘ canonSample 0) ω ∂canonLaw (Q.prod P) = 0 := by
  have h0 := (measurable_canonSample (𝒳 := ℝ × 𝒳) 0).aemeasurable (μ := canonLaw (Q.prod P))
  have hmap := map_canonSample (Q.prod P) 0
  have key : ∫ ω, (fun y : ℝ × 𝒳 => y.1 * u y.2) (canonSample 0 ω) ∂canonLaw (Q.prod P) =
      ∫ y, y.1 * u y.2 ∂(Q.prod P) := by
    conv_rhs => rw [← hmap]
    rw [integral_map (f := fun y : ℝ × 𝒳 => y.1 * u y.2) h0
      (measurable_fst.mul (hu.comp measurable_snd)).aestronglyMeasurable]
  rw [show (∫ ω, ((fun y : ℝ × 𝒳 => y.1 * u y.2) ∘ canonSample 0) ω
      ∂canonLaw (Q.prod P)) = ∫ ω, (fun y : ℝ × 𝒳 => y.1 * u y.2) (canonSample 0 ω)
      ∂canonLaw (Q.prod P) from rfl, key, integral_prod_mul (fun t : ℝ => t) u, hQ0, zero_mul]

/-- **The centered multiplier CLT** (Theorem 2.9.2, p. 269, "if" direction, for the book's
process `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)`), from the hypotheses of `exists_weakConv_multProcLInf` for
the class `𝓕 ∪ {1}`: the centered multiplier process converges weakly in `ℓ^∞(𝓕)` to a tight
Borel law whose marginals are centered Gaussian with covariance
`E ξ² · (P(fg) − Pf Pg)`, i.e. `E ξ²` times the covariance of the `P`-Brownian bridge. The
proof applies `exists_weakConv_multProcLInf` to `𝓕 ∪ {1}`, the continuous centring map
`centreLInf`, and the finite-dimensional CLT for the marginals. -/
theorem exists_weakConv_multProcCenteredLInf_of_insert {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hD₁ : IsDonskerL2 P (insert (fun _ => (1 : ℝ)) 𝓕))
    (hrad₁ : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff (insert (fun _ => (1 : ℝ)) 𝓕) P δ) y
        ∂(Measure.pi fun _ : Fin k => P) ≤ ENNReal.ofReal ε)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    (hQ2 : 0 < ∫ t, t ^ 2 ∂Q) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => multProcCenteredLInf P hGi hG (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        ((∫ t, t ^ 2 ∂Q) • empiricalCovMatrix (canonLaw P) canonSample
          fun j => (φ j : 𝒳 → ℝ)) := by
  have hpm₁ := hpm.adjoin (u := fun _ => (1 : ℝ)) measurable_const
  have : Nonempty (insert (fun _ => (1 : ℝ)) 𝓕 : Set (𝒳 → ℝ)) := ⟨⟨_, Set.mem_insert _ _⟩⟩
  have hGi₁ : Integrable (fun x => ‖G x‖ + 1) P := hGi.norm.add (integrable_const 1)
  obtain ⟨ν', hp', ht', hw', -⟩ := exists_weakConv_multProcLInf hpm₁ hD₁.1 hD₁.2.1 hGi₁
    (insert_one_envelope hG) hrad₁ Q hQ0 hL hQ2
  have hΦ := continuous_centreLInf hGi hG (fun _ => (1 : ℝ))
  set ν := ν'.map (centreLInf P hGi hG fun _ => 1) with hνdef
  have hνp : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hΦ.measurable.aemeasurable).2 hp'
  have hw : WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
      (fun n ω => multProcCenteredLInf P hGi hG (fun i : Fin n => canonSample i ω)) atTop ν := by
    have heq : (fun n (ω : ℕ → ℝ × 𝒳) => multProcCenteredLInf P hGi hG
        (fun i : Fin n => canonSample i ω)) = fun n ω => centreLInf P hGi hG (fun _ => 1)
          (multProcLInf (insert_one_envelope hG) (fun i : Fin n => canonSample i ω)) := by
      funext n ω
      exact (centreLInf_multProcLInf hGi hG _).symm
    rw [heq]
    exact hw'.map hΦ
  refine ⟨ν, hνp, isTight_map_of_continuous ht' hΦ, hw, fun k φ => ?_⟩
  -- the marginals, through the finite-dimensional CLT for the pairs
  have hQm := (memLp_id_two_of_integral_sq_pos hQ2).1
  set c : Fin k → ℝ := fun j => ∫ x, (φ j : 𝒳 → ℝ) x ∂P
  set g : Fin k → ℝ × 𝒳 → ℝ := fun j y => y.1 * ((φ j : 𝒳 → ℝ) y.2 - c j)
  have hφm : ∀ j, Measurable (φ j : 𝒳 → ℝ) := fun j => hpm.1 _ (φ j).2
  have hgm : ∀ j, Measurable (g j) := fun j =>
    measurable_fst.mul (((hφm j).sub_const _).comp measurable_snd)
  have hg2 : ∀ j, MemLp (g j ∘ canonSample 0) 2 (canonLaw (Q.prod P)) := fun j => by
    have hm : MemLp (g j) 2 (Q.prod P) := by
      rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_two_mul_prod Q ((hφm j).sub_const _)]
      exact ENNReal.mul_lt_top hQm.eLpNorm_lt_top
        (((hD₁.1 _ (Set.mem_insert_of_mem _ (φ j).2)).sub (memLp_const (c j))).eLpNorm_lt_top)
    exact hm.comp_measurePreserving ⟨measurable_canonSample 0, map_canonSample _ 0⟩
  have hclt := weakConv_empiricalVec measurable_canonSample hgm hg2
    (iIndepFun_canonSample (Q.prod P)) (identDistrib_canonSample (Q.prod P))
  have hvec : empiricalVec (canonLaw (Q.prod P)) canonSample g = fun n ω =>
      coordVec φ (multProcCenteredLInf P hGi hG (fun i : Fin n => canonSample i ω)) := by
    funext n ω
    simp only [empiricalVec, coordVec, multProcCenteredLInf_apply]
    congr 1
    funext j
    have h0 : ∫ x, (g j ∘ canonSample 0) x ∂canonLaw (Q.prod P) = 0 :=
      integral_canonSample_mul_eq_zero (P := P) hQ0 ((hφm j).sub_const (c j))
    rw [h0, mul_zero, sub_zero, Finset.sum_range]
  rw [hvec] at hclt
  have hmarg := hw.map (continuous_coordVec φ)
  have : IsProbabilityMeasure (ν.map (coordVec φ)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_coordVec φ).measurable.aemeasurable).2 hνp
  rw [WeakConv.unique hmarg hclt]
  congr 1
  ext j l
  simp only [empiricalCovMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [covariance_canonSample_mul hQ0 ((hφm j).sub_const _) ((hφm l).sub_const _),
    covariance_canonSample_eq (hφm j) (hφm l)]

/-- **Theorem 2.9.2, "if" direction** (p. 269), for the book's process
`n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` and an `L₂`-Donsker class with a square-integrable envelope: the
centered multiplier process converges weakly in `ℓ^∞(𝓕)` to a tight Gaussian limit with
covariance `E ξ² (P(fg) − Pf Pg)`. -/
theorem IsDonskerL2.exists_weakConv_multProcCenteredLInf {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞) (hQ2 : 0 < ∫ t, t ^ 2 ∂Q) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => multProcCenteredLInf P (hG2.integrable one_le_two) hG
          (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        ((∫ t, t ^ 2 ∂Q) • empiricalCovMatrix (canonLaw P) canonSample
          fun j => (φ j : 𝒳 → ℝ)) := by
  have hD₁ := hD.adjoin (memLp_const (1 : ℝ))
  have hG₂ : MemLp (fun x => ‖G x‖ + 1) 2 P := hG2.norm.add (memLp_const 1)
  exact exists_weakConv_multProcCenteredLInf_of_insert hpm (hG2.integrable one_le_two) hG hD₁
    (hD₁.exists_lintegral_radSupMean_le_of_memLp (hpm.adjoin measurable_const) hG₂
      (insert_one_envelope hG)) Q hQ0 hL hQ2

/-- **Theorem 2.9.2, "if" direction** (p. 269), for the book's process, under an integrable
envelope and the weak second moment `hwm` (the conclusion of Lemma 2.3.9, p. 177, assumed). -/
theorem IsDonskerL2.exists_weakConv_multProcCenteredLInf_of_weakMoment {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * canonLaw P {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (canonSample 0 ω) - ∫ y, f y ∂P‖ₑ}) atTop (𝓝 0))
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞) (hQ2 : 0 < ∫ t, t ^ 2 ∂Q) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => multProcCenteredLInf P hGi hG (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        ((∫ t, t ^ 2 ∂Q) • empiricalCovMatrix (canonLaw P) canonSample
          fun j => (φ j : 𝒳 → ℝ)) := by
  have hD₁ := hD.adjoin (memLp_const (1 : ℝ))
  have hset : ∀ ω : ℕ → 𝒳, (⨆ f ∈ (insert (fun _ => (1 : ℝ)) 𝓕 : Set (𝒳 → ℝ)),
      ‖f (canonSample 0 ω) - ∫ y, f y ∂P‖ₑ) = ⨆ f ∈ 𝓕, ‖f (canonSample 0 ω) - ∫ y, f y ∂P‖ₑ :=
    fun ω => by rw [iSup_insert]; simp
  have hwm₁ : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * canonLaw P {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ (insert (fun _ => (1 : ℝ)) 𝓕 : Set (𝒳 → ℝ)),
        ‖f (canonSample 0 ω) - ∫ y, f y ∂P‖ₑ}) atTop (𝓝 0) := by
    simp_rw [hset]
    exact hwm
  exact exists_weakConv_multProcCenteredLInf_of_insert hpm hGi hG hD₁
    (hD₁.exists_lintegral_radSupMean_le_of_weakMoment (hpm.adjoin measurable_const)
      (hGi.norm.add (integrable_const 1)) (insert_one_envelope hG) hwm₁) Q hQ0 hL hQ2

/-- **Theorem 2.9.2, "if" direction, in the book's form** (p. 269): for an `L₂`-Donsker class
with a square-integrable envelope and multipliers with mean zero, variance one and
`‖ξ‖_{2,1} < ∞`, independent of the data, the empirical process `𝔾ₙ` and the multiplier
process `n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` converge weakly in `ℓ^∞(𝓕)` to the same tight limit `ν`
(the `P`-Brownian bridge; equality of the limits by Lemma 1.5.3). -/
theorem IsDonskerL2.exists_weakConv_empProcLInf_and_multProcCenteredLInf {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hQ1 : ∫ t, t ^ 2 ∂Q = 1)
    (hL : lorentzNorm Q 2 ≠ ∞) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P (hG2.integrable one_le_two) hG
          (fun i : Fin n => canonSample i ω)) atTop ν ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => multProcCenteredLInf P (hG2.integrable one_le_two) hG
          (fun i : Fin n => canonSample i ω)) atTop ν := by
  obtain ⟨ν₁, hp₁, ht₁, hw₁, hm₁⟩ := hD.exists_weakConv hpm.1 (hG2.integrable one_le_two) hG
  obtain ⟨ν₂, hp₂, ht₂, hw₂, hm₂⟩ := hD.exists_weakConv_multProcCenteredLInf hpm hG2 hG Q hQ0 hL
    (by rw [hQ1]; exact one_pos)
  have h12 : ν₂ = ν₁ := by
    refine measure_eq_of_map_coordVec_eq_of_isTight ht₂ ht₁ fun k φ => ?_
    rw [hm₂ k φ, map_coordVec_eq (hm₁ k φ), hQ1, one_smul]
  exact ⟨ν₁, hp₁, ht₁, hw₁, h12 ▸ hw₂⟩

/-- **Theorem 2.9.2, "if" direction, in the book's form, under an integrable envelope and the
weak second moment** `hwm` (the conclusion of Lemma 2.3.9, p. 177, assumed). -/
theorem IsDonskerL2.exists_weakConv_empProcLInf_and_multProcCenteredLInf_of_weakMoment
    {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * canonLaw P {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (canonSample 0 ω) - ∫ y, f y ∂P‖ₑ}) atTop (𝓝 0))
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0)
    (hQ1 : ∫ t, t ^ 2 ∂Q = 1) (hL : lorentzNorm Q 2 ≠ ∞) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P hGi hG (fun i : Fin n => canonSample i ω)) atTop ν ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => multProcCenteredLInf P hGi hG (fun i : Fin n => canonSample i ω)) atTop ν := by
  obtain ⟨ν₁, hp₁, ht₁, hw₁, hm₁⟩ := hD.exists_weakConv hpm.1 hGi hG
  obtain ⟨ν₂, hp₂, ht₂, hw₂, hm₂⟩ :=
    hD.exists_weakConv_multProcCenteredLInf_of_weakMoment hpm hGi hG hwm Q hQ0 hL
      (by rw [hQ1]; exact one_pos)
  have h12 : ν₂ = ν₁ := by
    refine measure_eq_of_map_coordVec_eq_of_isTight ht₂ ht₁ fun k φ => ?_
    rw [hm₂ k φ, map_coordVec_eq (hm₁ k φ), hQ1, one_smul]
  exact ⟨ν₁, hp₁, ht₁, hw₁, h12 ▸ hw₂⟩

end Centred

/-! ### Non-vacuity -/

section Example

/-- The indicators `1{x ≥ q}` of the half-lines at rational points (a countable subclass of the
monotone unit class, `ratHalfLineClass_subset`). -/
noncomputable def ratHalfLineClass : Set (ℝ → ℝ) := range fun q : ℚ => (Ici (q : ℝ)).indicator fun _ => 1

/-- Each `1{x ≥ q}` is monotone with values in `[0, 1]`. -/
theorem ratHalfLineClass_subset : ratHalfLineClass ⊆ monotoneUnitClass := by
  rintro _ ⟨q, rfl⟩
  dsimp only
  refine ⟨Or.inl fun a b hab => ?_, fun x => ?_⟩
  · by_cases ha : a ∈ Ici (q : ℝ)
    · rw [indicator_of_mem ha, indicator_of_mem (mem_Ici.2 ((mem_Ici.1 ha).trans hab))]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (fun _ _ => zero_le_one) b
  · by_cases hx : x ∈ Ici (q : ℝ)
    · rw [indicator_of_mem hx]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [indicator_of_notMem hx]
      exact ⟨le_rfl, zero_le_one⟩

/-- The constant `1` is an envelope. -/
theorem ratHalfLineClass_le_one : ∀ f ∈ ratHalfLineClass, ∀ z, |f z| ≤ (fun _ => (1 : ℝ)) z := by
  rintro _ ⟨q, rfl⟩ z
  by_cases hz : z ∈ Ici (q : ℝ) <;> simp [hz]

/-- Rademacher multipliers have variance one. -/
theorem integral_sq_radLaw : ∫ t, t ^ 2 ∂radLaw = 1 := by
  rw [integral_congr_ae (radLaw_abs_eq_one.mono fun x hx =>
    show x ^ 2 = (fun _ => (1 : ℝ)) x by rw [← sq_abs, hx]; norm_num)]
  simp

/-- **Non-vacuity of the uncentred variant**: for every law `P` on `ℝ`, the rational half-line
indicators with Rademacher multipliers satisfy all hypotheses of
`IsDonskerL2.exists_weakConv_multProcLInf`, so the uncentred multiplier process converges weakly
in `ℓ^∞` to a tight Gaussian limit with covariance `P(fg)`. -/
theorem exists_weakConv_multProcLInf_ratHalfLine (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (radLaw.prod P))
        (fun n ω => multProcLInf ratHalfLineClass_le_one
          (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ k (φ : Fin k → ratHalfLineClass), ν.map (coordVec φ) = multivariateGaussian 0
        (Matrix.of fun j l => ∫ x, (φ j : ℝ → ℝ) x * (φ l : ℝ → ℝ) x ∂P) := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have hJ : l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ :=
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨-, -, -, -, hL⟩ := radLaw_hypotheses
  have h := (isDonskerL2_of_l2Bracketing hm hJ).exists_weakConv_multProcLInf hpm
    (memLp_const 1) ratHalfLineClass_le_one radLaw integral_radLaw hL
    (by rw [integral_sq_radLaw]; exact one_pos)
  simpa only [integral_sq_radLaw, one_mul] using h

/-- **Non-vacuity of the book-form theorem**: for every law `P` on `ℝ`, with Rademacher
multipliers, the empirical process and the centered multiplier process of the rational half-line
indicators converge weakly to the same tight limit. -/
theorem exists_weakConv_empProcLInf_and_multProcCenteredLInf_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω)) atTop ν ∧
      WeakConv (fun _ : ℕ => canonLaw (radLaw.prod P))
        (fun n ω => multProcCenteredLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω)) atTop ν := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have hJ : l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ :=
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨-, -, -, -, hL⟩ := radLaw_hypotheses
  exact (isDonskerL2_of_l2Bracketing hm hJ).exists_weakConv_empProcLInf_and_multProcCenteredLInf
    hpm (memLp_const 1) ratHalfLineClass_le_one radLaw integral_radLaw integral_sq_radLaw hL

end Example

end EmpiricalProcess
