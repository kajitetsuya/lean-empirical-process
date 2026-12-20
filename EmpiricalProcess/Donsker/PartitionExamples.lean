/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.MaximalEnvelope
import EmpiricalProcess.Bracketing.MonotoneGeneral
import EmpiricalProcess.Donsker.EntropyBound
import EmpiricalProcess.Donsker.PermanenceMore

/-!
# Donsker classes from bracketing on the cells of a partition (Examples 2.10.28–2.10.30)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10.6,
Theorem 2.10.27 and Examples 2.10.28–2.10.30 (pp. 292–294). Each example combines
Theorem 2.10.27 with the last maximal inequality of Theorem 2.14.16 (p. 337),
`E* ‖𝔾ₙ‖_{𝓕ⱼ} ≲ J_[](1, 𝓕ⱼ | Fⱼ, L₂(P)) ‖Fⱼ‖_{P,2}`, and a bracketing entropy bound for the
restrictions `𝓕ⱼ = {f 1_{𝒳ⱼ} : f ∈ 𝓕}`.

## Main results

* `isDonskerL2_of_partition_l2Bracketing`: the common form of the three examples. For a
  measurable partition `𝒳 = ⋃ⱼ 𝒳ⱼ`, a class `𝓕` of measurable functions with measurable
  envelope `F`, and radii `rⱼ > 0` with `‖F 1_{𝒳ⱼ}‖_{P,2} ≤ rⱼ`, if
  `∑ⱼ J̃_[](rⱼ, 𝓕ⱼ, L₂(P)) < ∞` then `𝓕` satisfies `IsDonskerL2`.
* `isDonskerL2_of_partition_uniformBracketing`: the form used in the book's examples: if
  `J̃_[](rⱼ, 𝓕ⱼ, L₂(P)) / rⱼ ≤ C` for all `j` and `∑ⱼ rⱼ < ∞`.
* `isDonskerL2_monotoneEnvelopeClass`: **Example 2.10.30** in the library's form: the class of
  nondecreasing `f : ℝ → ℝ` with `0 ≤ f ≤ F`, `F` nondecreasing, is `P`-Donsker (`IsDonskerL2`)
  whenever `∑ⱼ F(xⱼ) P(Xⱼ)^{1/2} < ∞` for the cells `X₀ = (−∞, x₀]`,
  `X_{j+1} = (xⱼ, x_{j+1}]` of a nondecreasing sequence `xⱼ → ∞`.

## Deviations from the book (the library's own)

* The library's Theorem 2.10.27 (`isDonskerL2_of_partition`) assumes a square-integrable
  envelope (the book: integrable); here square integrability is not assumed but derived from
  `∑ⱼ ‖F 1_{𝒳ⱼ}‖_{P,2} < ∞` (`memLp_two_of_tsum_eLpNorm_indicator_ne_top`), which the
  summability hypotheses imply.
* Example 2.10.30: the book assumes `‖F‖_{2,1} < ∞` and reduces to uniform observations by the
  quantile transformation, with the dyadic cells `(1 − 2^{−j}, 1 − 2^{−j−1}]` of `[0, 1]`.
  Here no quantile transformation is used: the hypothesis is the series condition
  `∑ⱼ F(xⱼ) P(Xⱼ)^{1/2} < ∞` over a partition of `ℝ` into intervals, for any `P`. The book's
  `‖F‖_{2,1} < ∞` implies this condition for the quantile cells `xⱼ = Q(1 − 2^{−j−1})`, `Q` the
  quantile function of `P` (the book argues by monotonicity of `F` and partial integration,
  p. 294); that implication (proved by Tonelli's theorem instead), and with it the book's
  statement `‖F‖_{2,1} < ∞ ⇒ Donsker`, is `isDonskerL2_monotoneEnvelopeClass_of_lorentzNorm` in
  `EmpiricalProcess.Donsker.MonotoneLorentzEnvelope`.

## Not formalized

* Example 2.10.28 (smooth functions) is proved separately, with Theorem 2.7.1 for every `α > 0`:
  `isDonskerL2_jetPartition` and `isDonskerL2_holderPartition`.
* Example 2.10.29 (closed convex sets in `ℝ²`) is proved separately, with a bracketing bound
  for convex sets in a square proved without Lemma 2.7.12: `isDonskerL2_closedConvex` and
  `isDonskerL2_closedConvex_of_density` (`EmpiricalProcess.Donsker.ConvexSetsExample`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace EmpiricalProcess

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-! ### Bracketing integrals at different radii -/

omit [IsProbabilityMeasure P] in
/-- A bracketing integral finite at one radius `δ > 0` is finite at every radius. -/
theorem l2BracketingIntegral_ne_top_of_ne_top {𝓕 : Set (𝒳 → ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hJ : l2BracketingIntegral P δ 𝓕 ≠ ⊤) (δ' : ℝ) : l2BracketingIntegral P δ' 𝓕 ≠ ⊤ := by
  rcases le_total δ' δ with h | h
  · exact ne_top_of_le_ne_top hJ
      (bracketingIntegral_mono_radius (adm := L2Admissible P) (size := l2BracketSize P) 𝓕 h)
  have hN := bracketingNumber_ne_top_of_bracketingIntegral_ne_top (adm := L2Admissible P)
    (size := l2BracketSize P) hδ hJ hδ
  have hg : entropyIntegrand (bracketingNumber (L2Admissible P) (l2BracketSize P)
      (ENNReal.ofReal δ) 𝓕) ≠ ⊤ := by
    simp [entropyIntegrand, hN]
  unfold l2BracketingIntegral bracketingIntegral at hJ ⊢
  rw [← Ioc_union_Ioc_eq_Ioc hδ.le h]
  refine ne_top_of_le_ne_top ?_ (lintegral_union_le _ _ _)
  refine ENNReal.add_ne_top.2 ⟨hJ, ne_top_of_le_ne_top ?_
    (setLIntegral_mono' measurableSet_Ioc fun ε hε =>
      antitone_entropyIntegrand_bracketingNumber (adm := L2Admissible P)
        (size := l2BracketSize P) 𝓕 hε.1.le)⟩
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top hg (by simp [Real.volume_Ioc])

/-! ### The common form of Examples 2.10.28–2.10.30 -/

/-- The law of the first `n` coordinates of the canonical sequence is `Pⁿ`, so the measurable
cover of a functional of the sample integrates to its outer expectation under `Pⁿ`. -/
theorem lintegral_measurableCover_canonSample {n : ℕ} (T : (Fin n → 𝒳) → ℝ≥0∞) :
    ∫⁻ ω, measurableCover (Measure.pi fun _ : Fin n => P) T
        (fun i : Fin n => canonSample i ω) ∂canonLaw P =
      outerLIntegral (Measure.pi fun _ : Fin n => P) T := by
  have hX : Measurable fun ω (i : Fin n) => canonSample (𝒳 := 𝒳) i ω :=
    Measurable.of_eval fun i : Fin n => measurable_canonSample (i : ℕ)
  have hmap : (canonLaw P).map (fun ω (i : Fin n) => canonSample i ω) =
      Measure.pi fun _ : Fin n => P :=
    map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample P) (map_canonSample P) n
  rw [← lintegral_map (measurable_measurableCover _ T) hX, hmap,
    outerLIntegral_eq_lintegral_measurableCover]

omit [IsProbabilityMeasure P] in
/-- With no observations, `‖𝔾₀‖_𝓕 = 0`. -/
theorem empProcSup_fin_zero (𝓕 : Set (𝒳 → ℝ)) (x : Fin 0 → 𝒳) : empProcSup P 𝓕 x = 0 := by
  simp [empProcSup, empProc]

omit [IsProbabilityMeasure P] in
/-- An envelope whose restrictions to the cells of a measurable partition have summable
`L₂(P)` norms is square integrable: `‖F‖²_{P,2} = ∑ⱼ ‖F 1_{𝒳ⱼ}‖²_{P,2} ≤ (∑ⱼ ‖F 1_{𝒳ⱼ}‖_{P,2})²`. -/
theorem memLp_two_of_tsum_eLpNorm_indicator_ne_top {X : ℕ → Set 𝒳}
    (hXm : ∀ j, MeasurableSet (X j)) (hdisj : Pairwise (Function.onFun Disjoint X))
    (hcov : ⋃ j, X j = univ) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hsum : ∑' j, eLpNorm ((X j).indicator F) 2 P ≠ ⊤) : MemLp F 2 P := by
  have hsq : ∀ g : 𝒳 → ℝ, Measurable g →
      eLpNorm g 2 P ^ (2 : ℝ) = ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂P := fun g hg => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable, ← ENNReal.rpow_mul]
    norm_num
  have hcell : ∀ j, ∫⁻ z in X j, ‖F z‖ₑ ^ (2 : ℝ) ∂P =
      eLpNorm ((X j).indicator F) 2 P ^ (2 : ℝ) := fun j => by
    rw [hsq _ (hFm.indicator (hXm j)), ← lintegral_indicator (hXm j)]
    congr 1
    funext z
    by_cases hz : z ∈ X j
    · simp [hz]
    · simp [hz]
  set S := ∑' j, eLpNorm ((X j).indicator F) 2 P with hSdef
  have htot : ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) ∂P ≤ S * S := by
    calc ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) ∂P = ∫⁻ z in ⋃ j, X j, ‖F z‖ₑ ^ (2 : ℝ) ∂P := by
          rw [hcov, Measure.restrict_univ]
      _ = ∑' j, ∫⁻ z in X j, ‖F z‖ₑ ^ (2 : ℝ) ∂P := lintegral_iUnion hXm hdisj _
      _ = ∑' j, eLpNorm ((X j).indicator F) 2 P * eLpNorm ((X j).indicator F) 2 P := by
          refine tsum_congr fun j => ?_
          rw [hcell j, ENNReal.rpow_two, sq]
      _ ≤ ∑' j, eLpNorm ((X j).indicator F) 2 P * S := ENNReal.tsum_le_tsum fun j => by
          gcongr
          exact ENNReal.le_tsum (f := fun j => eLpNorm ((X j).indicator F) 2 P) j
      _ = S * S := ENNReal.tsum_mul_right
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hFm.aestronglyMeasurable).2 ?_
  simp only [ENNReal.toReal_ofNat]
  exact htot.trans_lt (ENNReal.mul_lt_top hsum.lt_top hsum.lt_top)

/-- **The common form of Examples 2.10.28–2.10.30** (van der Vaart and Wellner 2023, p. 293):
Theorem 2.10.27 (p. 292) with the mean bounds of the last inequality of Theorem 2.14.16
(p. 337). Let `𝒳 = ⋃ⱼ 𝒳ⱼ` be a measurable partition, `𝓕` a class of measurable functions with
a measurable envelope `F`, and `rⱼ > 0` with `‖F 1_{𝒳ⱼ}‖_{P,2} ≤ rⱼ`. If
`∑ⱼ J̃_[](rⱼ, 𝓕ⱼ, L₂(P)) < ∞` for the restrictions `𝓕ⱼ = {f 1_{𝒳ⱼ} : f ∈ 𝓕}`, then `𝓕`
satisfies `IsDonskerL2`. Square integrability of `F` follows from the hypotheses
(`‖F 1_{𝒳ⱼ}‖_{P,2} ≤ rⱼ ≤ J̃_[](rⱼ, 𝓕ⱼ, L₂(P))`).

Proof: each `𝓕ⱼ` has a finite bracketing integral, hence is Donsker (Theorem 2.5.6), and
`E* ‖𝔾ₙ‖_{𝓕ⱼ} ≤ 195 J̃_[](rⱼ, 𝓕ⱼ, L₂(P))` for every `n`
(`outerLIntegral_empProcSup_le_l2Bracketing_envelope_one`, envelope `F 1_{𝒳ⱼ}`); the measurable
covers of `‖𝔾ₙ‖_{𝓕ⱼ}` on the canonical sequence are the majorants `Dⱼ,ₙ` of the library's
Theorem 2.10.27 (`isDonskerL2_of_partition`). -/
theorem isDonskerL2_of_partition_l2Bracketing {𝓕 : Set (𝒳 → ℝ)} {X : ℕ → Set 𝒳}
    (hXm : ∀ j, MeasurableSet (X j)) (hdisj : Pairwise (Function.onFun Disjoint X))
    (hcov : ⋃ j, X j = univ) (hm : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hFr : ∀ j, eLpNorm ((X j).indicator F) 2 P ≤ ENNReal.ofReal (r j))
    (hJ : ∑' j, l2BracketingIntegral P (r j) ((fun f => (X j).indicator f) '' 𝓕) ≠ ⊤) :
    IsDonskerL2 P 𝓕 := by
  set 𝓕j : ℕ → Set (𝒳 → ℝ) := fun j => (fun f => (X j).indicator f) '' 𝓕 with h𝓕j
  have hJj : ∀ j, l2BracketingIntegral P (r j) (𝓕j j) ≠ ⊤ := fun j =>
    ENNReal.ne_top_of_tsum_ne_top hJ j
  have hF2 : MemLp F 2 P := memLp_two_of_tsum_eLpNorm_indicator_ne_top hXm hdisj hcov hFm
    (ne_top_of_le_ne_top hJ (ENNReal.tsum_le_tsum fun j => (hFr j).trans
      (ofReal_le_bracketingIntegral (adm := L2Admissible P) (size := l2BracketSize P) (r j) _)))
  have hmj : ∀ j, ∀ g ∈ 𝓕j j, Measurable g := by
    rintro j _ ⟨f, hf, rfl⟩
    exact (hm f hf).indicator (hXm j)
  have hD : ∀ j, IsDonskerL2 P (𝓕j j) := fun j =>
    isDonskerL2_of_l2Bracketing (hmj j) (l2BracketingIntegral_ne_top_of_ne_top (hr j) (hJj j) 1)
  set D : ℕ → ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun j n ω =>
    measurableCover (Measure.pi fun _ : Fin n => P) (empProcSup P (𝓕j j))
      (fun i : Fin n => canonSample i ω) with hDdef
  have hDm : ∀ j n, Measurable (D j n) := fun j n =>
    (measurable_measurableCover _ _).comp
      (Measurable.of_eval fun i : Fin n => measurable_canonSample (i : ℕ))
  have hDle : ∀ j n ω, ∀ f ∈ 𝓕, ENNReal.ofReal
      |empProc P ((X j).indicator f) (fun i : Fin n => canonSample i ω)| ≤ D j n ω := by
    intro j n ω f hf
    have h1 : ENNReal.ofReal |empProc P ((X j).indicator f) (fun i : Fin n => canonSample i ω)|
        ≤ empProcSup P (𝓕j j) (fun i : Fin n => canonSample i ω) :=
      le_iSup₂ (f := fun g (_ : g ∈ 𝓕j j) =>
        ENNReal.ofReal |empProc P g (fun i : Fin n => canonSample i ω)|)
        ((X j).indicator f) (mem_image_of_mem _ hf)
    exact h1.trans (le_measurableCover (Measure.pi fun _ : Fin n => P) (empProcSup P (𝓕j j))
      (fun i : Fin n => canonSample i ω))
  have hDc : ∀ j n, ∫⁻ ω, D j n ω ∂canonLaw P ≤
      195 * l2BracketingIntegral P (r j) (𝓕j j) := by
    intro j n
    rw [hDdef]
    simp only
    rw [lintegral_measurableCover_canonSample]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine (outerLIntegral_le_lintegral (U := fun _ => 0) measurable_const fun x => ?_).trans ?_
      · rw [empProcSup_fin_zero]
      · simp
    · refine outerLIntegral_empProcSup_le_l2Bracketing_envelope_one P (𝓕j j)
        (hFm.indicator (hXm j)) hn (hr j) (hFr j) ?_
      rintro _ ⟨f, hf, rfl⟩
      refine ⟨(hm f hf).indicator (hXm j), fun x => ?_⟩
      by_cases hx : x ∈ X j
      · simp only [indicator_of_mem hx]; exact hF f hf x
      · simp only [indicator_of_notMem hx, abs_zero, le_refl]
  refine isDonskerL2_of_partition hXm hdisj hcov hm hFm hF2 hF hD D hDm hDle hDc ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (by norm_num) hJ

/-- **The form of Theorem 2.10.27 used in Examples 2.10.28–2.10.30** (van der Vaart and Wellner
2023, pp. 293–294): with the setting of `isDonskerL2_of_partition_l2Bracketing`, if the
standardized bracketing integrals are uniformly bounded, `J̃_[](rⱼ, 𝓕ⱼ, L₂(P)) / rⱼ ≤ C`, and
`∑ⱼ rⱼ < ∞`, then `𝓕` satisfies `IsDonskerL2`. The book takes
`rⱼ = ‖Fⱼ‖_{P,2}`. -/
theorem isDonskerL2_of_partition_uniformBracketing {𝓕 : Set (𝒳 → ℝ)} {X : ℕ → Set 𝒳}
    (hXm : ∀ j, MeasurableSet (X j)) (hdisj : Pairwise (Function.onFun Disjoint X))
    (hcov : ⋃ j, X j = univ) (hm : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hFr : ∀ j, eLpNorm ((X j).indicator F) 2 P ≤ ENNReal.ofReal (r j)) {C : ℝ}
    (hJ : ∀ j, l2BracketingIntegral P (r j) ((fun f => (X j).indicator f) '' 𝓕) ≤
      ENNReal.ofReal (C * r j))
    (hsum : Summable r) :
    IsDonskerL2 P 𝓕 := by
  refine isDonskerL2_of_partition_l2Bracketing hXm hdisj hcov hm hFm hF hr hFr ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hJ)
  have hC : ∀ j, ENNReal.ofReal (C * r j) ≤ ENNReal.ofReal |C| * ENNReal.ofReal (r j) :=
    fun j => by
      rw [← ENNReal.ofReal_mul (abs_nonneg C)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (hr j).le)
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hC)
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun j => (hr j).le) hsum]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-! ### Example 2.10.30: monotone functions -/

section Monotone

open ProbabilityTheory

omit [IsProbabilityMeasure P] in
/-- `‖1_S h‖_{P,2} = P(S)^{1/2} ‖h‖_{P(·|S),2}` for measurable `S` with `0 < P(S) < ∞`. -/
theorem eLpNorm_indicator_eq_rpow_mul_cond {S : Set 𝒳} (hS : MeasurableSet S) (hPS : P S ≠ 0)
    (hPSt : P S ≠ ⊤) {h : 𝒳 → ℝ} (hh : AEStronglyMeasurable h (P[|S])) :
    eLpNorm (S.indicator h) 2 P = P S ^ (1 / 2 : ℝ) * eLpNorm h 2 (P[|S]) := by
  have hres : P.restrict S = P S • P[|S] := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hPS hPSt, one_smul]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, hres,
    eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ _ hh, smul_eq_mul]
  congr 2
  norm_num

omit [IsProbabilityMeasure P] in
/-- `P(S)^{1/2} = √(P(S))` in real terms, for `P(S) < ∞`. -/
theorem rpow_half_eq_ofReal_sqrt {S : Set 𝒳} (hPSt : P S ≠ ⊤) :
    P S ^ (1 / 2 : ℝ) = ENNReal.ofReal √(P S).toReal := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal hPSt]

/-- **Brackets of monotone functions on a cell.** Let `S ⊆ ℝ` be measurable with `P(S) > 0` and
`𝓖` a class of nondecreasing nonnegative functions bounded by `M > 0` on `S`. A bracket of
`L₂(P(·|S))`-size `< ε` for `min(g/M, 1)` in the monotone unit class gives a bracket of
`L₂(P)`-size `< M P(S)^{1/2} ε` for `g 1_S`:
`N_[](M P(S)^{1/2} ε, {g 1_S}, L₂(P)) ≤ N_[](ε, 𝓕₀, L₂(P(·|S)))`, `𝓕₀` the monotone functions
`ℝ → [0, 1]` of Theorem 2.7.9 (p. 239). -/
theorem l2BracketingNumber_indicator_monotone_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {S : Set ℝ} (hS : MeasurableSet S) (hPS : P S ≠ 0) {M : ℝ} (hM : 0 < M)
    {𝓖 : Set (ℝ → ℝ)} (h𝓖 : ∀ g ∈ 𝓖, Monotone g ∧ (∀ y, 0 ≤ g y) ∧ ∀ y ∈ S, g y ≤ M)
    (ε : ℝ) :
    l2BracketingNumber P (ENNReal.ofReal (M * √(P S).toReal * ε))
        ((fun g => S.indicator g) '' 𝓖) ≤
      lpBracketingNumber (P[|S]) (ENNReal.ofReal 2) (ENNReal.ofReal ε) monotoneUnitClass := by
  have hPSt : P S ≠ ⊤ := measure_ne_top P S
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  unfold l2BracketingNumber lpBracketingNumber bracketingNumber
  refine le_iInf₂ fun m ⟨b, hb⟩ => iInf₂_le_of_le m ?_ le_rfl
  have hres : P.restrict S = P S • P[|S] := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hPS hPSt, one_smul]
  have hmem : ∀ v : ℝ → ℝ, MemLp v 2 (P[|S]) → MemLp (S.indicator fun y => M * v y) 2 P :=
    fun v hv => (memLp_indicator_iff_restrict hS.nullMeasurableSet).2
      (by rw [hres]; exact (hv.const_mul M).smul_measure hPSt)
  refine ⟨fun i => (S.indicator (fun y => M * (b i).1 y), S.indicator (fun y => M * (b i).2 y)),
    fun i => ?_, ?_⟩
  · obtain ⟨⟨hl, hu, hl2, hu2⟩, hlu, hsize⟩ := hb.1 i
    rw [h2, ← memLp_iff_eLpNorm_of_ne_zero two_ne_zero] at hl2 hu2
    refine ⟨⟨(hl.const_mul M).indicator hS, (hu.const_mul M).indicator hS, hmem _ hl2,
      hmem _ hu2⟩, fun y => ?_, ?_⟩
    · by_cases hy : y ∈ S
      · simp only [indicator_of_mem hy]
        exact mul_le_mul_of_nonneg_left (hlu y) hM.le
      · simp only [indicator_of_notMem hy, le_refl]
    · show eLpNorm (S.indicator (fun y => M * (b i).2 y) - S.indicator (fun y => M * (b i).1 y))
        2 P < _
      have he : S.indicator (fun y => M * (b i).2 y) - S.indicator (fun y => M * (b i).1 y) =
          S.indicator (M • ((b i).2 - (b i).1)) := by
        funext y
        by_cases hy : y ∈ S <;> simp [hy, mul_sub]
      have hsz : eLpNorm ((b i).2 - (b i).1) 2 (P[|S]) < ENNReal.ofReal ε := by
        have := hsize
        simp only [lpBracketSize, h2] at this
        exact this
      rw [he, eLpNorm_indicator_eq_rpow_mul_cond hS hPS hPSt
          ((hu.sub hl).const_smul M).aestronglyMeasurable,
        eLpNorm_const_smul, Real.eNorm_eq_ofReal hM.le, rpow_half_eq_ofReal_sqrt hPSt,
        show M * √(P S).toReal * ε = √(P S).toReal * (M * ε) by ring,
        ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul hM.le]
      have hpos : ENNReal.ofReal √(P S).toReal ≠ 0 :=
        (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (ENNReal.toReal_pos hPS hPSt))).ne'
      have h1 := ENNReal.mul_lt_mul_left hpos ENNReal.ofReal_ne_top
        (ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 hM).ne' ENNReal.ofReal_ne_top hsz)
      convert h1 using 1 <;> ring
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨hgm, hg0, hgM⟩ := h𝓖 g hg
    set g' : ℝ → ℝ := fun y => min (g y / M) 1 with hg'
    have hg'mem : g' ∈ monotoneUnitClass := by
      refine ⟨Or.inl fun a c hac => ?_, fun y => ⟨le_min (div_nonneg (hg0 y) hM.le) zero_le_one,
        min_le_right _ _⟩⟩
      exact min_le_min_right _ (div_le_div_of_nonneg_right (hgm hac) hM.le)
    obtain ⟨i, hl, hu⟩ := hb.2 g' hg'mem
    have hgS : ∀ y ∈ S, g' y = g y / M := fun y hy =>
      min_eq_left ((div_le_one hM).2 (hgM y hy))
    refine ⟨i, fun y => ?_, fun y => ?_⟩
    · by_cases hy : y ∈ S
      · simp only [indicator_of_mem hy]
        have := hl y
        rw [hgS y hy, le_div_iff₀ hM] at this
        linarith
      · simp only [indicator_of_notMem hy, le_refl]
    · by_cases hy : y ∈ S
      · simp only [indicator_of_mem hy]
        have := hu y
        rw [hgS y hy, div_le_iff₀ hM] at this
        linarith
      · simp only [indicator_of_notMem hy, le_refl]

/-- **The bracketing integral of monotone functions on a cell.** Let `S ⊆ ℝ` be measurable,
`𝓖` a class of nondecreasing nonnegative functions bounded by `M ≥ 0` on `S`, and let `K ≥ 0`
be a constant of Theorem 2.7.9 (p. 239) for `L₂`: `log N_[](ε, 𝓕₀, L₂(Q)) ≤ K/ε` for every
probability measure `Q` on `ℝ` and `0 < ε ≤ 1`. Then for every `r > 0` with
`M P(S)^{1/2} ≤ r`: `J̃_[](r, {g 1_S : g ∈ 𝓖}, L₂(P)) ≤ 3 √(1 + K) r`. -/
theorem l2BracketingIntegral_indicator_monotone_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {S : Set ℝ} (hS : MeasurableSet S) {M : ℝ} (hM : 0 ≤ M)
    {𝓖 : Set (ℝ → ℝ)} (h𝓖 : ∀ g ∈ 𝓖, Monotone g ∧ (∀ y, 0 ≤ g y) ∧ ∀ y ∈ S, g y ≤ M)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (Q : Measure ℝ), IsProbabilityMeasure Q → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε) monotoneUnitClass ≠ ⊤ ∧
        Real.log (lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε)
          monotoneUnitClass).toNat ≤ K / ε)
    {r : ℝ} (hr : 0 < r) (hmr : M * √(P S).toReal ≤ r) :
    l2BracketingIntegral P r ((fun g => S.indicator g) '' 𝓖) ≤
      ENNReal.ofReal (3 * √(1 + K) * r) := by
  have hPSt : P S ≠ ⊤ := measure_ne_top P S
  set m := M * √(P S).toReal with hmdef
  set 𝓗 := (fun g => S.indicator g) '' 𝓖 with h𝓗
  have hm0 : 0 ≤ m := by positivity
  -- the bracketing numbers
  have hN : ∀ ε : ℝ, 0 < ε → ε ≤ r → l2BracketingNumber P (ENNReal.ofReal ε) 𝓗 ≠ ⊤ ∧
      1 + Real.log (l2BracketingNumber P (ENNReal.ofReal ε) 𝓗).toNat ≤ (1 + K) * (1 + r / ε) := by
    intro ε hε hεr
    have hre : 0 ≤ r / ε := by positivity
    rcases lt_or_ge m ε with hmε | hεm
    · -- one bracket `[0, M 1_S]`
      have h1 : l2BracketingNumber P (ENNReal.ofReal ε) 𝓗 ≤ 1 := by
        have hc : MemLp (S.indicator fun _ : ℝ => M) 2 P :=
          memLp_two_of_abs_le P (measurable_const.indicator hS) (K := M) fun y => by
            by_cases hy : y ∈ S
            · simp [hy, abs_of_nonneg hM]
            · simp [hy, hM]
        have hsize : l2BracketSize P 0 (S.indicator fun _ : ℝ => M) < ENNReal.ofReal ε := by
          rw [l2BracketSize, sub_zero, eLpNorm_indicator_const hS.nullMeasurableSet two_ne_zero
            ENNReal.ofNat_ne_top, Real.eNorm_eq_ofReal hM]
          have : P S ^ (1 / (2 : ℝ≥0∞).toReal) = P S ^ (1 / 2 : ℝ) := by norm_num
          rw [this, rpow_half_eq_ofReal_sqrt hPSt, ← ENNReal.ofReal_mul hM]
          exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hmε
        unfold l2BracketingNumber bracketingNumber
        refine (iInf₂_le 1 ⟨fun _ => (0, S.indicator fun _ => M), fun _ =>
          ⟨⟨measurable_const, measurable_const.indicator hS, MemLp.zero, hc⟩, fun y => ?_,
            hsize⟩, ?_⟩).trans (by simp)
        · by_cases hy : y ∈ S <;> simp [hy, hM]
        · rintro _ ⟨g, hg, rfl⟩
          obtain ⟨-, hg0, hgM⟩ := h𝓖 g hg
          refine ⟨0, fun y => ?_, fun y => ?_⟩
          · by_cases hy : y ∈ S <;> simp [hy, hg0 y]
          · by_cases hy : y ∈ S
            · simp [hy, hgM y hy]
            · simp [hy]
      have hne : l2BracketingNumber P (ENNReal.ofReal ε) 𝓗 ≠ ⊤ := ne_top_of_le_ne_top (by simp) h1
      refine ⟨hne, ?_⟩
      have hle : (l2BracketingNumber P (ENNReal.ofReal ε) 𝓗).toNat ≤ 1 := by
        have := ENat.toNat_le_toNat h1 (by simp)
        simpa using this
      have hlog : Real.log ((l2BracketingNumber P (ENNReal.ofReal ε) 𝓗).toNat : ℝ) ≤ 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h | h <;> simp [h]
      nlinarith
    · -- rescale to the unit class under `P(·|S)`
      have hmpos : 0 < m := hε.trans_le hεm
      have hMpos : 0 < M := by
        rcases hM.lt_or_eq with h | h
        · exact h
        · rw [hmdef, ← h, zero_mul] at hmpos; exact absurd hmpos (lt_irrefl 0)
      have hPS : P S ≠ 0 := by
        intro h0
        rw [hmdef, h0, ENNReal.toReal_zero, Real.sqrt_zero, mul_zero] at hmpos
        exact lt_irrefl 0 hmpos
      have := cond_isProbabilityMeasure (μ := P) hPS
      set ε' := ε / m with hε'
      have hε'0 : 0 < ε' := div_pos hε hmpos
      have hε'1 : ε' ≤ 1 := (div_le_one hmpos).2 hεm
      have heq : M * √(P S).toReal * ε' = ε := by
        rw [hε', ← hmdef]; field_simp
      have hle := l2BracketingNumber_indicator_monotone_le P hS hPS hMpos h𝓖 ε'
      rw [heq] at hle
      obtain ⟨hne, hlog⟩ := hK (P[|S]) inferInstance ε' hε'0 hε'1
      refine ⟨ne_top_of_le_ne_top hne hle, ?_⟩
      have hnat := ENat.toNat_le_toNat hle hne
      have hlog' : Real.log ((l2BracketingNumber P (ENNReal.ofReal ε) 𝓗).toNat : ℝ) ≤ K / ε' := by
        refine le_trans ?_ hlog
        rcases Nat.eq_zero_or_pos (l2BracketingNumber P (ENNReal.ofReal ε) 𝓗).toNat with h0 | hpos
        · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
        · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hnat)
      have hKε : K / ε' ≤ K * (r / ε) := by
        have h1 : K / ε' = K * (m / ε) := by rw [hε']; field_simp
        rw [h1]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmr hε.le) hK0
      nlinarith
  -- the integrand
  set c := √(1 + K) with hcdef
  have hc1 : 1 ≤ c := by rw [hcdef, Real.one_le_sqrt]; linarith
  have hpt : ∀ ε ∈ Ioc (0 : ℝ) r,
      entropyIntegrand (bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal ε) 𝓗)
        ≤ ENNReal.ofReal c + ENNReal.ofReal (c * √r) * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) := by
    rintro ε ⟨hε, hεr⟩
    obtain ⟨hne, hlog⟩ := hN ε hε hεr
    have hne' : bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal ε) 𝓗 ≠ ⊤ :=
      hne
    have he0 : 0 ≤ ε ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hε.le _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    simp only [entropyIntegrand, hne', ite_false]
    refine ENNReal.ofReal_le_ofReal ?_
    set s := √r * ε ^ (-(1 / 2 : ℝ)) with hsdef
    have hs0 : 0 ≤ s := by positivity
    have hs2 : s ^ 2 = r / ε := by
      rw [hsdef, mul_pow, Real.sq_sqrt hr.le, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
      norm_num
      rw [Real.rpow_neg_one, div_eq_mul_inv]
    have hT : 1 + Real.log ((bracketingNumber (L2Admissible P) (l2BracketSize P)
        (ENNReal.ofReal ε) 𝓗).toNat : ℝ) ≤ (c + c * s) ^ 2 := by
      have hc2 : c ^ 2 = 1 + K := Real.sq_sqrt (by linarith)
      have : (c + c * s) ^ 2 = c ^ 2 * (1 + 2 * s + s ^ 2) := by ring
      rw [this, hc2, hs2]
      have hlog' : 1 + Real.log ((bracketingNumber (L2Admissible P) (l2BracketSize P)
          (ENNReal.ofReal ε) 𝓗).toNat : ℝ) ≤ (1 + K) * (1 + r / ε) := hlog
      nlinarith
    calc √(1 + Real.log ((bracketingNumber (L2Admissible P) (l2BracketSize P)
          (ENNReal.ofReal ε) 𝓗).toNat : ℝ))
        ≤ √((c + c * s) ^ 2) := Real.sqrt_le_sqrt hT
      _ = c + c * s := Real.sqrt_sq (by positivity)
      _ = c + c * √r * ε ^ (-(1 / 2 : ℝ)) := by rw [hsdef]; ring
  have hmeas : Measurable fun ε : ℝ => ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  unfold l2BracketingIntegral bracketingIntegral
  calc ∫⁻ ε in Ioc 0 r, entropyIntegrand
        (bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal ε) 𝓗)
      ≤ ∫⁻ ε in Ioc 0 r, (ENNReal.ofReal c +
          ENNReal.ofReal (c * √r) * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ)))) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal c * ENNReal.ofReal r +
          ENNReal.ofReal (c * √r) * ENNReal.ofReal (2 * √r) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          lintegral_const_mul _ hmeas, lintegral_Ioc_rpow_neg_half hr.le]
    _ = ENNReal.ofReal (3 * c * r) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have : √r * √r = r := Real.mul_self_sqrt hr.le
        linear_combination (2 * c) * this

/-- The cells `X₀ = (−∞, x₀]`, `X_{j+1} = (xⱼ, x_{j+1}]` of a sequence `x : ℕ → ℝ`. -/
def rightClosedCell (x : ℕ → ℝ) : ℕ → Set ℝ
  | 0 => Iic (x 0)
  | j + 1 => Ioc (x j) (x (j + 1))

theorem measurableSet_rightClosedCell (x : ℕ → ℝ) (j : ℕ) :
    MeasurableSet (rightClosedCell x j) := by
  cases j
  · exact measurableSet_Iic
  · exact measurableSet_Ioc

theorem rightClosedCell_subset_Iic (x : ℕ → ℝ) (j : ℕ) : rightClosedCell x j ⊆ Iic (x j) := by
  cases j
  · exact subset_rfl
  · exact Ioc_subset_Iic_self

/-- For nondecreasing `x`, the cells are pairwise disjoint. -/
theorem pairwise_disjoint_rightClosedCell {x : ℕ → ℝ} (hx : Monotone x) :
    Pairwise (Function.onFun Disjoint (rightClosedCell x)) := by
  have key : ∀ i j, i < j → Disjoint (rightClosedCell x i) (rightClosedCell x j) := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine Set.disjoint_left.2 fun y hyi hyj => ?_
    have h1 : y ≤ x i := rightClosedCell_subset_Iic x i hyi
    have h2 : x k < y := hyj.1
    have h3 : x i ≤ x k := hx (by omega)
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

/-- For `xⱼ → ∞`, the cells cover `ℝ`. -/
theorem iUnion_rightClosedCell {x : ℕ → ℝ} (hxt : Tendsto x atTop atTop) :
    ⋃ j, rightClosedCell x j = univ := by
  classical
  refine eq_univ_of_forall fun y => ?_
  have hex : ∃ j, y ≤ x j := (hxt.eventually (eventually_ge_atTop y)).exists
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · exact mem_iUnion.2 ⟨0, show y ≤ x 0 from h0 ▸ Nat.find_spec hex⟩
  · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : x k < y := lt_of_not_ge (Nat.find_min hex (by omega))
    exact mem_iUnion.2 ⟨k + 1, show y ∈ Ioc (x k) (x (k + 1)) from ⟨hlt, hk ▸ Nat.find_spec hex⟩⟩

/-- The class of nondecreasing `f : ℝ → ℝ` with `0 ≤ f ≤ F` (Example 2.10.30, p. 294). -/
def monotoneEnvelopeClass (F : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {f | Monotone f ∧ ∀ y, 0 ≤ f y ∧ f y ≤ F y}

/-- **Example 2.10.30** (van der Vaart and Wellner 2023, p. 294), the library's form. Let `F` be
nondecreasing and nonnegative, `P` a probability measure on `ℝ`, and `x : ℕ → ℝ` nondecreasing with
`xⱼ → ∞`, cells `X₀ = (−∞, x₀]`, `X_{j+1} = (xⱼ, x_{j+1}]`. If `∑ⱼ F(xⱼ) P(Xⱼ)^{1/2} < ∞`, then the
class of nondecreasing `f` with `0 ≤ f ≤ F` satisfies `IsDonskerL2` (is `P`-Donsker). The book
assumes `‖F‖_{2,1} < ∞` and reduces to the uniform law by the quantile transformation. Here the
series condition is the hypothesis, for any partition of `ℝ` into intervals and any `P`. The book's
`‖F‖_{2,1} < ∞` implies it for the quantile cells `xⱼ = Q(1 − 2^{−j−1})` (the book argues by
monotonicity and partial integration, p. 294; proved here by Tonelli's theorem); the book's
statement `‖F‖_{2,1} < ∞ ⇒ Donsker` is `isDonskerL2_monotoneEnvelopeClass_of_lorentzNorm`.
Proof as in the book: on `Xⱼ` the class is bounded by `F(xⱼ)`,
Theorem 2.7.9 for `L₂` under `P(·|Xⱼ)` gives a uniform bound on the standardized bracketing
integrals, and Theorem 2.10.27 with the last inequality of Theorem 2.14.16 applies
(`isDonskerL2_of_partition_uniformBracketing`). -/
theorem isDonskerL2_monotoneEnvelopeClass (P : Measure ℝ) [IsProbabilityMeasure P] {F : ℝ → ℝ}
    (hFmono : Monotone F) (hF0 : ∀ y, 0 ≤ F y) {x : ℕ → ℝ}
    (hx : Monotone x) (hxt : Tendsto x atTop atTop)
    (hsum : Summable fun j => F (x j) * √(P (rightClosedCell x j)).toReal) :
    IsDonskerL2 P (monotoneEnvelopeClass F) := by
  obtain ⟨K₀, hK₀⟩ := exists_log_lpBracketingNumber_monotoneUnitClass_le
    (by norm_num : (1 : ℝ) ≤ 2)
  set K := max K₀ 0 with hKdef
  have hK : ∀ (Q : Measure ℝ), IsProbabilityMeasure Q → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε) monotoneUnitClass ≠ ⊤ ∧
        Real.log (lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε)
          monotoneUnitClass).toNat ≤ K / ε := fun Q hQ ε hε hε1 => by
    obtain ⟨h1, h2⟩ := hK₀ Q hQ ε hε hε1
    exact ⟨h1, h2.trans (div_le_div_of_nonneg_right (le_max_left _ _) hε.le)⟩
  have hXm := measurableSet_rightClosedCell x
  set r : ℕ → ℝ := fun j => F (x j) * √(P (rightClosedCell x j)).toReal + (1 / 2 : ℝ) ^ j with hrdef
  have hr : ∀ j, 0 < r j := fun j => by
    have := hF0 (x j)
    positivity
  have hFX : ∀ j, ∀ y ∈ rightClosedCell x j, F y ≤ F (x j) := fun j y hy =>
    hFmono (rightClosedCell_subset_Iic x j hy)
  refine isDonskerL2_of_partition_uniformBracketing (C := 3 * √(1 + K)) hXm
    (pairwise_disjoint_rightClosedCell hx) (iUnion_rightClosedCell hxt)
    (fun f hf => hf.1.measurable) hFmono.measurable
    (fun f hf y => by rw [abs_of_nonneg (hf.2 y).1]; exact (hf.2 y).2) hr (fun j => ?_)
    (fun j => ?_) (hsum.add summable_geometric_two)
  · -- the envelope on a cell
    have hPSt : P (rightClosedCell x j) ≠ ⊤ := measure_ne_top P _
    refine (eLpNorm_mono_real ((hFmono.measurable.indicator (hXm j)).aestronglyMeasurable)
      (g := (rightClosedCell x j).indicator fun _ => F (x j)) fun y => ?_).trans ?_
    · by_cases hy : y ∈ rightClosedCell x j
      · simp only [indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hF0 y)]
        exact hFX j y hy
      · simp [hy]
    · rw [eLpNorm_indicator_const (hXm j).nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top,
        Real.eNorm_eq_ofReal (hF0 _)]
      have : P (rightClosedCell x j) ^ (1 / (2 : ℝ≥0∞).toReal) =
          P (rightClosedCell x j) ^ (1 / 2 : ℝ) := by norm_num
      rw [this, rpow_half_eq_ofReal_sqrt hPSt, ← ENNReal.ofReal_mul (hF0 _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
      simp only [hrdef]
      linarith
  · -- the bracketing integral on a cell
    refine l2BracketingIntegral_indicator_monotone_le P (hXm j) (hF0 (x j))
      (by exact fun f hf => ⟨hf.1, fun y => (hf.2 y).1, fun y hy => (hf.2 y).2.trans (hFX j y hy)⟩)
      (le_max_right _ _) hK (hr j) ?_
    have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    simp only [hrdef]
    linarith

/-- **Example 2.10.30, degenerate case.** Under a point mass at `0`, with the cells of `xⱼ = j`,
the series has a single nonzero term. The conclusion is trivial here (`𝔾ₙ ≡ 0` almost surely);
see `isDonskerL2_monotoneEnvelopeClass_geometric` for a genuine example. -/
example {F : ℝ → ℝ} (hFmono : Monotone F) (hF0 : ∀ y, 0 ≤ F y) :
    IsDonskerL2 (Measure.dirac (0 : ℝ)) (monotoneEnvelopeClass F) := by
  refine isDonskerL2_monotoneEnvelopeClass _ hFmono hF0 (x := fun j => (j : ℝ))
    Nat.mono_cast tendsto_natCast_atTop_atTop ?_
  refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by simp at hj; omega⟩
  have h0 : (Measure.dirac (0 : ℝ)) (rightClosedCell (fun j => (j : ℝ)) (k + 1)) = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_rightClosedCell _ _)]
    have : (0 : ℝ) ∉ rightClosedCell (fun j => (j : ℝ)) (k + 1) := fun h =>
      absurd h.1 (not_lt.2 (Nat.cast_nonneg k))
    simp [this]
  simp [h0]

/-- **Non-vacuity of Theorem 2.14.16 for an infinite class.** For every probability measure `P` on
`ℝ`, the outer mean of `‖𝔾ₙ‖` over the nondecreasing functions `f : ℝ → [0, 1]` is bounded
uniformly in `n`: the third inequality of Theorem 2.14.16
(`outerLIntegral_empProcSup_le_l2Bracketing_envelope_one`, envelope `1`) with the bracketing
bound of Theorem 2.7.9 (`l2BracketingIntegral_indicator_monotone_le` on the cell `ℝ`). -/
theorem exists_bound_outerLIntegral_empProcSup_monotoneUnit (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      outerLIntegral (Measure.pi fun _ : Fin n => P)
        (empProcSup P (monotoneEnvelopeClass fun _ => 1)) ≤ ENNReal.ofReal C := by
  obtain ⟨K₀, hK₀⟩ := exists_log_lpBracketingNumber_monotoneUnitClass_le
    (by norm_num : (1 : ℝ) ≤ 2)
  set K := max K₀ 0 with hKdef
  have hK : ∀ (Q : Measure ℝ), IsProbabilityMeasure Q → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε) monotoneUnitClass ≠ ⊤ ∧
        Real.log (lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε)
          monotoneUnitClass).toNat ≤ K / ε := fun Q hQ ε hε hε1 => by
    obtain ⟨h1, h2⟩ := hK₀ Q hQ ε hε hε1
    exact ⟨h1, h2.trans (div_le_div_of_nonneg_right (le_max_left _ _) hε.le)⟩
  set 𝓕 := monotoneEnvelopeClass fun _ : ℝ => (1 : ℝ) with h𝓕
  have himg : (fun g => (univ : Set ℝ).indicator g) '' 𝓕 = 𝓕 := by
    simp only [indicator_univ, image_id']
  have hJ : l2BracketingIntegral P 1 𝓕 ≤ ENNReal.ofReal (3 * √(1 + K) * 1) := by
    have := l2BracketingIntegral_indicator_monotone_le P MeasurableSet.univ zero_le_one
      (𝓖 := 𝓕) (fun f hf => ⟨hf.1, fun y => (hf.2 y).1, fun y _ => (hf.2 y).2⟩)
      (le_max_right _ _) hK one_pos (by simp)
    rwa [himg] at this
  refine ⟨195 * (3 * √(1 + K) * 1), fun n hn => ?_⟩
  have hG2 : eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 P ≤ ENNReal.ofReal 1 := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P)]
    simp
  refine (outerLIntegral_empProcSup_le_l2Bracketing_envelope_one P 𝓕 measurable_const hn one_pos
    hG2 fun f hf => ⟨hf.1.measurable, fun y => by
      rw [abs_of_nonneg (hf.2 y).1]; exact (hf.2 y).2⟩).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  gcongr

/-- The law `∑ₖ 2^{−k−1} δₖ` on `ℝ`, a probability measure with infinite support. -/
noncomputable def geometricPointMasses : Measure ℝ :=
  Measure.sum fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac (k : ℝ)

instance : IsProbabilityMeasure geometricPointMasses := by
  constructor
  rw [geometricPointMasses, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- **Example 2.10.30, a genuine instance.** Under `P = ∑ₖ 2^{−k−1} δₖ` and the unbounded
envelope `F(y) = max(y, 0)`, with cells `xⱼ = j`, the series is `∑ⱼ j 2^{−(j+1)/2} < ∞`, so the
class of nondecreasing `f` with `0 ≤ f ≤ F` is `P`-Donsker. -/
theorem isDonskerL2_monotoneEnvelopeClass_geometric :
    IsDonskerL2 geometricPointMasses (monotoneEnvelopeClass fun y => max y 0) := by
  refine isDonskerL2_monotoneEnvelopeClass _ (fun a b h => max_le_max h le_rfl)
    (fun y => le_max_right _ _) (x := fun j => (j : ℝ)) Nat.mono_cast
    tendsto_natCast_atTop_atTop ?_
  -- the cell `(i, i + 1]` carries only the atom at `i + 1`
  have hcell : ∀ i : ℕ, geometricPointMasses (rightClosedCell (fun j => (j : ℝ)) (i + 1)) ≤
      (2⁻¹ : ℝ≥0∞) ^ (i + 2) := by
    intro i
    have hS := measurableSet_rightClosedCell (fun j => (j : ℝ)) (i + 1)
    rw [geometricPointMasses, Measure.sum_apply _ hS, tsum_eq_single (i + 1)]
    · rw [Measure.smul_apply, smul_eq_mul]
      calc (2⁻¹ : ℝ≥0∞) ^ (i + 1 + 1) * Measure.dirac ((i + 1 : ℕ) : ℝ) _
          ≤ (2⁻¹ : ℝ≥0∞) ^ (i + 1 + 1) * 1 := by gcongr; exact prob_le_one
        _ = (2⁻¹ : ℝ≥0∞) ^ (i + 2) := by rw [mul_one]
    · intro k hk
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS,
        indicator_of_notMem, mul_zero]
      intro hmem
      have h1 : (i : ℝ) < k := hmem.1
      have h2 : (k : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := hmem.2
      have h1' : i < k := by exact_mod_cast h1
      have h2' : k ≤ i + 1 := by exact_mod_cast h2
      exact hk (by omega)
  have hsum : Summable fun n : ℕ => (n : ℝ) ^ 1 * (3 / 4 : ℝ) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs]; norm_num)
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hsum
  cases j with
  | zero => simp
  | succ i =>
    have hmax : max ((i + 1 : ℕ) : ℝ) 0 = (i + 1 : ℕ) := max_eq_left (Nat.cast_nonneg _)
    simp only [hmax, pow_one]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have htr : (geometricPointMasses (rightClosedCell (fun j => (j : ℝ)) (i + 1))).toReal ≤
        (1 / 2 : ℝ) ^ (i + 2) := by
      refine (ENNReal.toReal_mono (by simp) (hcell i)).trans (le_of_eq ?_)
      rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    calc √(geometricPointMasses (rightClosedCell (fun j => (j : ℝ)) (i + 1))).toReal
        ≤ √((1 / 2 : ℝ) ^ (i + 2)) := Real.sqrt_le_sqrt htr
      _ ≤ √(((3 / 4 : ℝ) ^ (i + 1)) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [← pow_mul, pow_succ (1 / 2 : ℝ)]
          calc (1 / 2 : ℝ) ^ (i + 1) * (1 / 2) ≤ (1 / 2 : ℝ) ^ (i + 1) := by
                have : (0 : ℝ) ≤ (1 / 2) ^ (i + 1) := by positivity
                nlinarith
            _ ≤ ((3 / 4 : ℝ) ^ 2) ^ (i + 1) := by
                gcongr
                norm_num
            _ = (3 / 4 : ℝ) ^ ((i + 1) * 2) := by rw [← pow_mul, mul_comm]
      _ = (3 / 4 : ℝ) ^ (i + 1) := Real.sqrt_sq (by positivity)

end Monotone

end EmpiricalProcess
