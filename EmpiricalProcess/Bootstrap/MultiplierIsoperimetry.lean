/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.ProductIsoperimetry
import EmpiricalProcess.Bootstrap.DonskerBookLevy
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Multiplier averages along a sample: the isoperimetric bound

van der Vaart and Wellner (2023), Lemma 2.9.8 (printed p. 274), for general multipliers, by the
book's route through the isoperimetric inequality for product measures (Proposition A.4.1,
`EmpiricalProcess.Probability.ProductIsoperimetry`) and the dyadic summation of pp. 274–275.

## Setting

`𝓗` is a countable class of measurable functions on a measurable space `𝒳`, `P` a probability
measure on `𝒳` (the law of the observations), and `R` a probability measure on `ℝ` (the law of
the multipliers) with `∫ |ξ| dR < ∞` and `∫ ξ dR = 0`. For `x ∈ 𝒳ᴺ` let

* `multAvg R 𝓗 x = E_ξ sup_{h ∈ 𝓗} |∑_{i < N} ξᵢ h(xᵢ)|` (`ξ ∼ Rᴺ`), the book's
  `S_N = E_ξ‖∑ ξᵢ Zᵢ‖_𝓕` for the processes `Zᵢ = (h(xᵢ))_{h ∈ 𝓗}`;
* `envSup 𝓗 y = sup_{h ∈ 𝓗} |h(y)| = ‖Z‖_𝓗` (the library's pointwise envelope) and
  `m₁ = ∫ |ξ| dR`.

With `𝓗` countable all these maps are measurable, so the book's measurable majorants are not
needed. The `n`-th probability in Lemma 2.9.8 concerns `X₁, …, X_{2ⁿ}` only and is computed on
the canonical product `(𝒳^{2ⁿ}, P^{2ⁿ})`.

## Main results

* `multAvgOn_le_multAvg`: dropping terms does not increase `S_N` (Jensen's inequality over the
  dropped multipliers, which have mean zero).
* `multAvg_le_of_control`: if `x` is controlled by `y¹, …, y^q` except at the coordinates in
  `U`, then `S_N(x) ≤ m₁ ∑_{i ∈ U} ‖Z(xᵢ)‖ + ∑ₗ S_N(yˡ)` (the triangle inequality and the
  explanation after Proposition A.4.1, p. 624).
* `measure_multAvg_gt_le`: the bound in the proof of Lemma 2.9.8 for one sample size `N`: for
  every integer `k ≥ 3` and `τ ∈ [0, ∞]`,
  `P(S_N > 6 E S_N + τ) ≤ (2/3)^k + N P(W > τ/2) + (N P(k W > τ/2))²` with `W = m₁ ‖Z‖`.
* `tsum_dyadicTail_le`, `tsum_dyadicConv_le`, `two_pow_mul_measure_le_dyadicConv`,
  `le_mul_of_forall_le_two_div_three_pow`: the summation of p. 275 (the sequences `γ_n`, their
  convolution `β_n` with `(1/2)ⁿ`, the scaling `γ_n(t 2^{-l}) ≤ 2^{4l} β_n(t)` and the choice of
  `k`, taken here of the form `k = 2^l`).
* `tsum_measure_multAvg_gt_le`: **Lemma 2.9.8**: for every `t > 0`,
  `∑ₙ P(S_{2ⁿ} > 6 E S_{2ⁿ} + t 2^{n/2}) ≤ 2^{37} (E|ξ|)² E‖Z₁‖²_𝓗 / t²`.

## Deviations from the book

* Countable classes of measurable functions (this file's standing reduction for multiplier
  results); the book allows arbitrary classes and measurable majorants.
* The constant: the book's `K` is unspecified; here `K = 2^{37} (E|ξ|)²`, explicit and universal
  up to the factor `(E|ξ|)²`.
* **Book gap (p. 274, wording-level).** The displayed bound
  `S_{2ⁿ} ≤ ∑_{i < k} ‖Z_{[i]}‖* + 6 E S_{2ⁿ}` on `{f(A, A, A, Z) < k}` holds only with the factor
  `E|ξ|` on the first sum (each uncontrolled term contributes `E_ξ |ξᵢ| ‖Zᵢ‖`). Counterexample to
  the display as printed: `N = 1`, `𝓗 = {1_B}` with `P(B) = p < 1/12`, and `ξ = ±2` with
  probability `1/2` each. Then `S₁(x) = 2·1_B(x)`, `E S₁ = 2p`, the control set is
  `A = {S₁ ≤ 4p} = Bᶜ`, and every `x ∈ B` has `f(A, A, A, x) = 1 < 2 = k`; but
  `S₁(x) = 2 > 1 + 12p = ‖Z(x)‖ + 6 E S₁`. With the factor `E|ξ|` the argument goes through, and
  the lemma (whose constant is unspecified) is unaffected; `multAvg_le_of_control` and
  `measure_multAvg_gt_le` carry the factor. Under the normalisation of Theorem 2.9.7 (mean `0`,
  variance `1`) one has `E|ξ| ≤ (E ξ²)^{1/2} = 1`, and the display holds as printed.
* The uncontrolled part is bounded through the events "some `W(Xᵢ) > τ/2`" and "two distinct
  `k W(Xᵢ) > τ/2`" rather than through the order statistics `Z_{[1]}, Z_{[2]}`; the resulting
  bound is the book's.
-/

namespace EmpiricalProcess

open MeasureTheory Set Finset
open scoped ENNReal

universe u

variable {𝒳 : Type u} [MeasurableSpace 𝒳]

/-! ### Multiplier averages -/

/-- `sup_{h ∈ 𝓗} |∑_{i ∈ I} ξᵢ h(xᵢ)|`. -/
noncomputable def multSupOn (𝓗 : Set (𝒳 → ℝ)) {N : ℕ} (I : Finset (Fin N)) (x : Fin N → 𝒳)
    (ξ : Fin N → ℝ) : ℝ≥0∞ :=
  ⨆ h ∈ 𝓗, ‖∑ i ∈ I, ξ i * h (x i)‖ₑ

/-- `E_ξ sup_{h ∈ 𝓗} |∑_{i ∈ I} ξᵢ h(xᵢ)|` for `ξ ∼ Rᴺ`. -/
noncomputable def multAvgOn (R : Measure ℝ) (𝓗 : Set (𝒳 → ℝ)) {N : ℕ} (I : Finset (Fin N))
    (x : Fin N → 𝒳) : ℝ≥0∞ :=
  ∫⁻ ξ, multSupOn 𝓗 I x ξ ∂(Measure.pi fun _ : Fin N => R)

/-- The multiplier average `S_N(x) = E_ξ sup_{h ∈ 𝓗} |∑_{i < N} ξᵢ h(xᵢ)|`. -/
noncomputable def multAvg (R : Measure ℝ) (𝓗 : Set (𝒳 → ℝ)) {N : ℕ} (x : Fin N → 𝒳) : ℝ≥0∞ :=
  multAvgOn R 𝓗 Finset.univ x

variable {𝓗 : Set (𝒳 → ℝ)} {R : Measure ℝ}

theorem measurable_multSupOn_uncurry (h𝓗c : 𝓗.Countable) (h𝓗m : ∀ h ∈ 𝓗, Measurable h)
    {N : ℕ} (I : Finset (Fin N)) :
    Measurable fun p : (Fin N → 𝒳) × (Fin N → ℝ) => multSupOn 𝓗 I p.1 p.2 :=
  Measurable.biSup _ h𝓗c fun h hh => (Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_snd).mul
      ((h𝓗m h hh).comp ((measurable_pi_apply i).comp measurable_fst))).enorm

omit [MeasurableSpace 𝒳] in
theorem measurable_multSupOn (h𝓗c : 𝓗.Countable) {N : ℕ}
    (I : Finset (Fin N)) (x : Fin N → 𝒳) : Measurable (multSupOn 𝓗 I x) := by
  unfold multSupOn
  exact Measurable.biSup _ h𝓗c fun h _ =>
    (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _).enorm

theorem measurable_multAvgOn [SigmaFinite R] (h𝓗c : 𝓗.Countable) (h𝓗m : ∀ h ∈ 𝓗, Measurable h)
    {N : ℕ} (I : Finset (Fin N)) : Measurable (multAvgOn R 𝓗 I) :=
  (measurable_multSupOn_uncurry h𝓗c h𝓗m I).lintegral_prod_right'

theorem measurable_multAvg [SigmaFinite R] (h𝓗c : 𝓗.Countable) (h𝓗m : ∀ h ∈ 𝓗, Measurable h)
    {N : ℕ} : Measurable (multAvg (N := N) R 𝓗) :=
  measurable_multAvgOn h𝓗c h𝓗m _

/-- Mixing two independent multiplier vectors coordinatewise along `I` (`ξ` on `I`, `η` off
`I`) preserves the product law. -/
theorem measurePreserving_finsetMix {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q] (I : Finset ι) :
    MeasurePreserving (fun p : (ι → α) × (ι → α) => fun i => if i ∈ I then p.1 i else p.2 i)
      ((Measure.pi fun _ : ι => Q).prod (Measure.pi fun _ : ι => Q))
      (Measure.pi fun _ : ι => Q) := by
  have hmeas : Measurable fun p : (ι → α) × (ι → α) =>
      fun i => if i ∈ I then p.1 i else p.2 i := by
    refine measurable_pi_iff.2 fun i => ?_
    split_ifs
    exacts [(measurable_pi_apply i).comp measurable_fst,
      (measurable_pi_apply i).comp measurable_snd]
  refine ⟨hmeas, ?_⟩
  set e := MeasurableEquiv.arrowProdEquivProdArrow α α ι
  have hep : MeasurePreserving e (Measure.pi fun _ : ι => Q.prod Q)
      ((Measure.pi fun _ : ι => Q).prod (Measure.pi fun _ : ι => Q)) :=
    measurePreserving_arrowProdEquivProdArrow α α ι (fun _ => Q) (fun _ => Q)
  set f : ι → α × α → α := fun i => if i ∈ I then Prod.fst else Prod.snd with hf
  have hfm : ∀ i, Measurable (f i) := fun i => by
    simp only [hf]
    split_ifs
    exacts [measurable_fst, measurable_snd]
  have hcomp : (fun p : (ι → α) × (ι → α) => fun i => if i ∈ I then p.1 i else p.2 i) ∘ e =
      fun z i => f i (z i) := by
    funext z i
    simp only [Function.comp_apply, hf]
    split_ifs <;> rfl
  have hfP : ∀ i, (Q.prod Q).map (f i) = Q := fun i => by
    simp only [hf]
    split_ifs
    · simp [Measure.map_fst_prod]
    · simp [Measure.map_snd_prod]
  have : ∀ i, SigmaFinite ((Q.prod Q).map (f i)) := fun i => by rw [hfP i]; infer_instance
  rw [← hep.map_eq, Measure.map_map hmeas e.measurable, hcomp,
    Measure.pi_map_pi (fun i => (hfm i).aemeasurable)]
  simp only [hfP]

omit [MeasurableSpace 𝒳] in
/-- **Dropping terms does not increase the multiplier average**: for mean-zero integrable
multipliers, `E_ξ ‖∑_{i ∈ I} ξᵢ Zᵢ‖ ≤ E_ξ ‖∑ᵢ ξᵢ Zᵢ‖` (Jensen's inequality over the multipliers
off `I`; used in the explanation after Proposition A.4.1, p. 624, and in the proof of
Corollary 2.9.9, p. 275). -/
theorem multAvgOn_le_multAvg [IsProbabilityMeasure R] (hRi : Integrable (fun t : ℝ => t) R)
    (hR0 : ∫ t, t ∂R = 0) (h𝓗c : 𝓗.Countable) {N : ℕ}
    (I : Finset (Fin N)) (x : Fin N → 𝒳) :
    multAvgOn R 𝓗 I x ≤ multAvg R 𝓗 x := by
  classical
  set Rn := Measure.pi fun _ : Fin N => R
  set Φ := multSupOn 𝓗 Finset.univ x
  have hΦ : Measurable Φ := measurable_multSupOn h𝓗c _ x
  set mix : (Fin N → ℝ) × (Fin N → ℝ) → Fin N → ℝ :=
    fun p i => if i ∈ I then p.1 i else p.2 i with hmix
  have hmp := measurePreserving_finsetMix R I
  have hpt : ∀ ξ, multSupOn 𝓗 I x ξ ≤ ∫⁻ η, Φ (mix (ξ, η)) ∂Rn := by
    intro ξ
    refine iSup₂_le fun h hh => ?_
    have hint : ∀ i, Integrable (fun η : Fin N → ℝ => mix (ξ, η) i * h (x i)) Rn := fun i => by
      by_cases hi : i ∈ I
      · simp only [hmix, hi, ite_true]
        exact integrable_const _
      · simp only [hmix, hi, ite_false]
        exact (integrable_comp_eval (μ := fun _ : Fin N => R) (i := i) (f := fun t : ℝ => t)
          hRi).mul_const _
    have hrep : ∑ i ∈ I, ξ i * h (x i) = ∫ η, ∑ i, mix (ξ, η) i * h (x i) ∂Rn := by
      rw [integral_finsetSum _ fun i _ => hint i, ← Finset.sum_filter_add_sum_filter_not
        Finset.univ (· ∈ I)]
      have h0 : ∑ i ∈ Finset.univ.filter (· ∉ I), ∫ η, mix (ξ, η) i * h (x i) ∂Rn = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' : i ∉ I := (Finset.mem_filter.1 hi).2
        simp only [hmix, hi', ite_false]
        have hev := integral_comp_eval (μ := fun _ : Fin N => R) (i := i)
          (f := fun t : ℝ => t) aestronglyMeasurable_id
        rw [integral_mul_const, hev, hR0, zero_mul]
      rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [hmix, hi]
    have hkey : ∀ ζ : Fin N → ℝ, ‖∑ i, ζ i * h (x i)‖ₑ ≤ Φ ζ := fun ζ => by
      simp only [Φ, multSupOn]
      exact le_iSup₂_of_le h hh le_rfl
    rw [hrep]
    calc ‖∫ η, ∑ i, mix (ξ, η) i * h (x i) ∂Rn‖ₑ
        ≤ ∫⁻ η, ‖∑ i, mix (ξ, η) i * h (x i)‖ₑ ∂Rn := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ η, Φ (mix (ξ, η)) ∂Rn := lintegral_mono fun η => hkey (mix (ξ, η))
  calc multAvgOn R 𝓗 I x ≤ ∫⁻ ξ, ∫⁻ η, Φ (mix (ξ, η)) ∂Rn ∂Rn := lintegral_mono hpt
    _ = ∫⁻ p, Φ (mix p) ∂(Rn.prod Rn) :=
        (lintegral_prod _ (hΦ.comp hmp.measurable).aemeasurable).symm
    _ = ∫⁻ ζ, Φ ζ ∂Rn := hmp.lintegral_comp hΦ

omit [MeasurableSpace 𝒳] in
/-- Single terms: `E_ξ sup_h |∑_{i ∈ I} ξᵢ h(xᵢ)| ≤ m₁ ∑_{i ∈ I} ‖Z(xᵢ)‖`. -/
theorem multAvgOn_le_sum [IsProbabilityMeasure R] {N : ℕ} (I : Finset (Fin N))
    (x : Fin N → 𝒳) :
    multAvgOn R 𝓗 I x ≤ ∑ i ∈ I, (∫⁻ t, ‖t‖ₑ ∂R) * envSup 𝓗 (x i) := by
  have hpt : ∀ ξ, multSupOn 𝓗 I x ξ ≤ ∑ i ∈ I, ‖ξ i‖ₑ * envSup 𝓗 (x i) := by
    intro ξ
    refine iSup₂_le fun h hh => (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [enorm_mul]
    refine mul_le_mul_right ?_ _
    unfold envSup
    exact le_iSup₂_of_le h hh le_rfl
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_finsetSum _ fun i _ => ((measurable_pi_apply i).enorm).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_mul_const _ (measurable_pi_apply i).enorm]
  congr 1
  exact (measurePreserving_eval (fun _ : Fin N => R) i).lintegral_comp measurable_enorm

omit [MeasurableSpace 𝒳] in
open Classical in
/-- **Control decomposition** (p. 624): if `y¹, …, y^q` control all coordinates of `x` outside
`U = {i : yˡᵢ ≠ xᵢ for all l}`, then `S_N(x) ≤ m₁ ∑_{i ∈ U} ‖Z(xᵢ)‖ + ∑ₗ S_N(yˡ)`. -/
theorem multAvg_le_of_control [IsProbabilityMeasure R] (hRi : Integrable (fun t : ℝ => t) R)
    (hR0 : ∫ t, t ∂R = 0) (h𝓗c : 𝓗.Countable) {N q : ℕ}
    (x : Fin N → 𝒳) (y : Fin q → Fin N → 𝒳) :
    multAvg R 𝓗 x ≤
      ∑ i ∈ Finset.univ.filter (fun i => ∀ l, y l i ≠ x i),
          (∫⁻ t, ‖t‖ₑ ∂R) * envSup 𝓗 (x i) + ∑ l, multAvg R 𝓗 (y l) := by
  classical
  set σ : Fin N → Option (Fin q) := fun i =>
    if h : ∃ l, y l i = x i then some (Classical.choose h) else none with hσ
  set fib : Option (Fin q) → Finset (Fin N) := fun o => Finset.univ.filter fun i => σ i = o
  have hpt : ∀ ξ, multSupOn 𝓗 Finset.univ x ξ ≤ ∑ o, multSupOn 𝓗 (fib o) x ξ := by
    intro ξ
    refine iSup₂_le fun h hh => ?_
    rw [← Finset.sum_fiberwise Finset.univ σ]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => ?_)
    unfold multSupOn
    exact le_iSup₂_of_le h hh le_rfl
  have hsplit : multAvg R 𝓗 x ≤ ∑ o, multAvgOn R 𝓗 (fib o) x := by
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    exact lintegral_finsetSum _ fun o _ => measurable_multSupOn h𝓗c _ x
  refine hsplit.trans ?_
  rw [Fintype.sum_option, add_comm, add_comm _ (∑ l, multAvg R 𝓗 (y l))]
  refine add_le_add (Finset.sum_le_sum fun l _ => ?_) ?_
  · -- on the fiber of `l`, `x` agrees with `yˡ`
    have heq : multAvgOn R 𝓗 (fib (some l)) x = multAvgOn R 𝓗 (fib (some l)) (y l) := by
      unfold multAvgOn multSupOn
      congr 1
      funext ξ
      congr 1
      funext h
      congr 1
      funext _
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : σ i = some l := (Finset.mem_filter.1 hi).2
      simp only [hσ] at hi'
      split_ifs at hi' with hex
      · cases hi'
        rw [Classical.choose_spec hex]
    rw [heq]
    exact multAvgOn_le_multAvg hRi hR0 h𝓗c _ _
  · have hU : fib none = Finset.univ.filter (fun i => ∀ l, y l i ≠ x i) := by
      ext i
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, hσ]
      split_ifs with hex
      · simp only [false_iff, not_forall, not_not]
        exact hex
      · push Not at hex
        simpa using hex
    rw [hU]
    exact multAvgOn_le_sum _ _


/-! ### The bound for one sample size -/

/-- Markov's inequality in the form used for the control set: `P(f ≤ 2 E f) ≥ 1/2`. -/
theorem half_le_measure_le_two_mul_lintegral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    1 / 2 ≤ ν {ω | f ω ≤ 2 * ∫⁻ ω, f ω ∂ν} := by
  set E := ∫⁻ ω, f ω ∂ν
  have hs : MeasurableSet {ω | f ω ≤ 2 * E} := measurableSet_le hf measurable_const
  have hc : ν {ω | f ω ≤ 2 * E}ᶜ ≤ 1 / 2 := by
    have hcompl : {ω | f ω ≤ 2 * E}ᶜ = {ω | 2 * E < f ω} := by ext ω; simp
    rw [hcompl]
    by_cases hE0 : E = 0
    · have hae : f =ᵐ[ν] 0 := (lintegral_eq_zero_iff hf).1 hE0
      have : ν {ω | 2 * E < f ω} = 0 := by
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hae)
        simp only [mem_ofPred_eq, Pi.zero_apply, hE0, mul_zero] at hω ⊢
        exact hω.ne'
      rw [this]; exact zero_le
    by_cases hEt : E = ⊤
    · have : {ω | 2 * E < f ω} = ∅ := by
        ext ω; simp [hEt, ENNReal.mul_top two_ne_zero]
      rw [this, measure_empty]; exact zero_le
    have h2E0 : 2 * E ≠ 0 := mul_ne_zero two_ne_zero hE0
    have h2Et : 2 * E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hEt
    calc ν {ω | 2 * E < f ω} ≤ ν {ω | 2 * E ≤ f ω} := measure_mono fun ω hω => by
          simp only [mem_ofPred_eq] at hω ⊢; exact hω.le
      _ ≤ E / (2 * E) := meas_ge_le_lintegral_div hf.aemeasurable h2E0 h2Et
      _ = 1 / 2 := by
          rw [show E / (2 * E) = 1 * E / (2 * E) by rw [one_mul],
            ENNReal.mul_div_mul_right _ _ hE0 hEt]
  have h1 : ν {ω | f ω ≤ 2 * E} = 1 - ν {ω | f ω ≤ 2 * E}ᶜ := by
    rw [prob_compl_eq_one_sub hs, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  rw [h1, one_div, ← ENNReal.one_sub_inv_two]
  exact tsub_le_tsub_left (by simpa [one_div] using hc) 1

/-- A sum over at most `k` indices with `k wᵢ ≤ τ/2` is at most `τ/2`. -/
theorem sum_le_half_of_mul_le {ι : Type*} (s : Finset ι) {w : ι → ℝ≥0∞} {k : ℕ} (hk : k ≠ 0)
    {τ : ℝ≥0∞} (hs : s.card ≤ k) (hw : ∀ i ∈ s, k * w i ≤ τ / 2) :
    ∑ i ∈ s, w i ≤ τ / 2 := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  have hkt : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  rw [← ENNReal.mul_le_mul_iff_right hk0 hkt, Finset.mul_sum]
  calc ∑ i ∈ s, (k : ℝ≥0∞) * w i ≤ s.card • (τ / 2) := Finset.sum_le_card_nsmul _ _ _ hw
    _ = s.card * (τ / 2) := nsmul_eq_mul _ _
    _ ≤ k * (τ / 2) := mul_le_mul_left (by exact_mod_cast hs) _

/-- The uncontrolled terms: if fewer than `k` indices are uncontrolled, every `wᵢ ≤ τ/2`, and at
most one index has `k wᵢ > τ/2`, then `∑_{i ∈ U} wᵢ ≤ τ`. -/
theorem sum_le_of_le_half {ι : Type*} [DecidableEq ι] (U : Finset ι) {w : ι → ℝ≥0∞} {k : ℕ}
    {τ : ℝ≥0∞} (hU : U.card < k) (h1 : ∀ i, w i ≤ τ / 2)
    (h2 : ∀ i j, i ≠ j → τ / 2 < k * w i → τ / 2 < k * w j → False) :
    ∑ i ∈ U, w i ≤ τ := by
  have hk : k ≠ 0 := by omega
  by_cases hex : ∃ i₀ ∈ U, τ / 2 < k * w i₀
  · obtain ⟨i₀, hi₀, hlt⟩ := hex
    rw [← Finset.add_sum_erase U w hi₀]
    have hrest : ∑ i ∈ U.erase i₀, w i ≤ τ / 2 := by
      refine sum_le_half_of_mul_le _ hk ?_ fun i hi => ?_
      · rw [Finset.card_erase_of_mem hi₀]; omega
      · by_contra hcon
        exact h2 i i₀ (Finset.ne_of_mem_erase hi) (not_le.1 hcon) hlt
    calc w i₀ + ∑ i ∈ U.erase i₀, w i ≤ τ / 2 + τ / 2 := add_le_add (h1 i₀) hrest
      _ = τ := ENNReal.add_halves τ
  · push Not at hex
    calc ∑ i ∈ U, w i ≤ τ / 2 := sum_le_half_of_mul_le _ hk hU.le hex
      _ ≤ τ := ENNReal.half_le_self

/-- `Pⁿ(xᵢ ∈ D, xⱼ ∈ D) = P(D)²` for `i ≠ j`. -/
theorem pi_eval_mem_and_mem {N : ℕ} (P : Measure 𝒳) [IsProbabilityMeasure P] {i j : Fin N}
    (hij : i ≠ j) {D : Set 𝒳} :
    Measure.pi (fun _ : Fin N => P) {x | x i ∈ D ∧ x j ∈ D} = P D ^ 2 := by
  classical
  have hset : {x : Fin N → 𝒳 | x i ∈ D ∧ x j ∈ D} =
      Set.pi univ (fun m => if m = i ∨ m = j then D else univ) := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨hi, hj⟩ m
      split_ifs with hm
      · rcases hm with rfl | rfl <;> assumption
      · trivial
    · intro h
      exact ⟨by simpa using h i, by simpa using h j⟩
  rw [hset, Measure.pi_pi]
  have hfac : ∀ m, P (if m = i ∨ m = j then D else univ) =
      (if m = i then P D else 1) * (if m = j then P D else 1) := by
    intro m
    by_cases hmi : m = i
    · subst hmi; simp [hij]
    · by_cases hmj : m = j
      · subst hmj; simp [hmi]
      · simp [hmi, hmj]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq', sq]

/-- **The bound in the proof of Lemma 2.9.8 for one sample size** (p. 274): with
`S_N = E_ξ ‖∑_{i < N} ξᵢ Zᵢ‖_𝓗` and `W = m₁ ‖Z‖_𝓗`, for every integer `k ≥ 3` and `τ ≥ 0`,
`P(S_N > 6 E S_N + τ) ≤ (2/3)^k + N P(W > τ/2) + (N P(k W > τ/2))²`.
The book's display bounds the uncontrolled part by `Z_{[1]} + k Z_{[2]}`; here the events are
`some W(Xᵢ) > τ/2` and `two distinct k W(Xᵢ) > τ/2`, which give the same bound. -/
theorem measure_multAvg_gt_le (P : Measure 𝒳) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0) (h𝓗c : 𝓗.Countable)
    (h𝓗m : ∀ h ∈ 𝓗, Measurable h) {N k : ℕ} (hk : 3 ≤ k) (τ : ℝ≥0∞) :
    Measure.pi (fun _ : Fin N => P)
        {x | 6 * ∫⁻ z, multAvg R 𝓗 z ∂(Measure.pi fun _ : Fin N => P) + τ < multAvg R 𝓗 x} ≤
      (2 / 3) ^ k + N * P {y | τ / 2 < (∫⁻ t, ‖t‖ₑ ∂R) * envSup 𝓗 y} +
        (N * P {y | τ / 2 < k * ((∫⁻ t, ‖t‖ₑ ∂R) * envSup 𝓗 y)}) ^ 2 := by
  classical
  set ν := Measure.pi fun _ : Fin N => P
  set S := multAvg (N := N) R 𝓗
  set E := ∫⁻ z, S z ∂ν
  set m₁ := ∫⁻ t, ‖t‖ₑ ∂R
  set W : 𝒳 → ℝ≥0∞ := fun y => m₁ * envSup 𝓗 y with hWdef
  have hW : Measurable W := (measurable_envSup h𝓗c h𝓗m).const_mul _
  have hS : Measurable S := measurable_multAvg h𝓗c h𝓗m
  set A := {x : Fin N → 𝒳 | S x ≤ 2 * E}
  have hA : MeasurableSet A := measurableSet_le hS measurable_const
  have hA2 : 1 / 2 ≤ ν A := half_le_measure_le_two_mul_lintegral hS
  set D₁ := {y | τ / 2 < W y}
  set D₂ := {y | τ / 2 < k * W y}
  have hD₁ : MeasurableSet D₁ := measurableSet_lt measurable_const hW
  set C := {x : Fin N → 𝒳 | (k : ℕ∞) ≤ controlNumber (fun _ : Fin 3 => A) x}
  set B₁ := ⋃ i : Fin N, (fun x : Fin N → 𝒳 => x i) ⁻¹' D₁
  set B₂ := ⋃ i : Fin N, ⋃ j : Fin N, ({x : Fin N → 𝒳 | x i ∈ D₂ ∧ x j ∈ D₂} ∩ {_x | i ≠ j})
  have hsub : {x | 6 * E + τ < S x} ⊆ C ∪ B₁ ∪ B₂ := by
    intro x hx
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨hC, hB1⟩, hB2⟩ := hcon
    have hlt : controlNumber (fun _ : Fin 3 => A) x < k := not_le.1 hC
    obtain ⟨y, hy, hcount⟩ := exists_uncontrolledCount_eq (ne_top_of_lt hlt)
    have hcountk : uncontrolledCount y x < k := by
      rw [← hcount] at hlt; exact_mod_cast hlt
    have hctrl := multAvg_le_of_control hRi hR0 h𝓗c x y
    have hyl : ∑ l, S (y l) ≤ 6 * E := by
      calc ∑ l, S (y l) ≤ ∑ _l : Fin 3, 2 * E := Finset.sum_le_sum fun l _ => hy l
        _ = 6 * E := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
            norm_num
    have hU : ∑ i ∈ Finset.univ.filter (fun i => ∀ l, y l i ≠ x i), W (x i) ≤ τ := by
      refine sum_le_of_le_half _ (w := fun i => W (x i)) (k := k) ?_ (fun i => ?_) ?_
      · simpa [uncontrolledCount] using hcountk
      · by_contra h
        exact hB1 (mem_iUnion.2 ⟨i, not_le.1 h⟩)
      · intro i j hij hi hj
        exact hB2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, ⟨⟨hi, hj⟩, hij⟩⟩⟩)
    have : S x ≤ 6 * E + τ := by
      calc S x ≤ _ := hctrl
        _ ≤ τ + 6 * E := add_le_add hU hyl
        _ = 6 * E + τ := add_comm _ _
    exact absurd hx (not_lt.2 this)
  have hC : ν C ≤ (2 / 3) ^ k := by
    have := measure_le_controlNumber_le_pow (μ := P) (q := 3) (by norm_num) hA hA2 hk
    simpa only [Nat.cast_ofNat] using this
  have hB₁ : ν B₁ ≤ N * P D₁ := by
    refine (measure_iUnion_fintype_le _ _).trans (le_of_eq ?_)
    have hev : ∀ i : Fin N, ν ((fun x : Fin N → 𝒳 => x i) ⁻¹' D₁) = P D₁ := fun i =>
      (measurePreserving_eval (fun _ : Fin N => P) i).measure_preimage hD₁.nullMeasurableSet
    simp_rw [hev]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB₂ : ν B₂ ≤ (N * P D₂) ^ 2 := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc ∑ i : Fin N, ν (⋃ j : Fin N, ({x : Fin N → 𝒳 | x i ∈ D₂ ∧ x j ∈ D₂} ∩ {_x | i ≠ j}))
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, P D₂ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => (measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)
          by_cases hij : i = j
          · simp [hij]
          · rw [← pi_eval_mem_and_mem P hij]
            exact measure_mono inter_subset_left
      _ = (N * P D₂) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc ν {x | 6 * E + τ < S x} ≤ ν (C ∪ B₁ ∪ B₂) := measure_mono hsub
    _ ≤ ν C + ν B₁ + ν B₂ := (measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hC hB₁) hB₂


/-! ### Dyadic summation (the end of the proof of Lemma 2.9.8, pp. 274–275) -/

/-- `∑_{j ∈ ℤ} 2^j 1{2^j < y} ≤ 2y`. -/
theorem tsum_zpow_two_lt_le (y : ℝ≥0∞) :
    ∑' j : ℤ, (if (2 : ℝ≥0∞) ^ j < y then (2 : ℝ≥0∞) ^ j else 0) ≤ 2 * y := by
  by_cases hyt : y = ⊤
  · simp [hyt, ENNReal.mul_top two_ne_zero]
  by_cases hy0 : y = 0
  · simp [hy0]
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨n, hn1, hn2⟩ := ENNReal.exists_mem_Ioc_zpow hy0 hyt
    (by norm_num : (1 : ℝ≥0∞) < 2) h2t
  have hinj : Function.Injective (fun m : ℕ => n - (m : ℤ)) := fun a b h => by
    simpa using h
  have hsupp : Function.support (fun j : ℤ => if j ≤ n then (2 : ℝ≥0∞) ^ j else 0) ⊆
      Set.range (fun m : ℕ => n - (m : ℤ)) := by
    intro j hj
    have hjn : j ≤ n := by
      by_contra h
      exact hj (by simp [h])
    exact ⟨(n - j).toNat, by simp only; omega⟩
  calc ∑' j : ℤ, (if (2 : ℝ≥0∞) ^ j < y then (2 : ℝ≥0∞) ^ j else 0)
      ≤ ∑' j : ℤ, (if j ≤ n then (2 : ℝ≥0∞) ^ j else 0) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        split_ifs with h1 h3
        · exact le_rfl
        · exfalso
          apply h3
          by_contra hjn
          push Not at hjn
          have := ENNReal.zpow_le_of_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
            (show n + 1 ≤ j by omega)
          exact absurd h1 (not_lt.2 (hn2.trans this))
        · exact zero_le
        · exact le_rfl
    _ = ∑' m : ℕ, (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ m := by
        rw [← hinj.tsum_eq hsupp]
        refine tsum_congr fun m => ?_
        have hle : n - (m : ℤ) ≤ n := by omega
        simp only [hle, ↓reduceIte]
        rw [ENNReal.zpow_sub h2 h2t, zpow_natCast, ENNReal.inv_pow]
    _ = 2 ^ n * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    _ ≤ 2 * y := by
        rw [mul_comm 2 y]
        exact mul_le_mul_left hn1.le 2

/-- The dyadic tail `γ(j) = 2^j P(c 2^j < V)`, `j ∈ ℤ` (the book's `γ_n(t)` with `V = W²`,
`c = t²`). -/
noncomputable def dyadicTail (P : Measure 𝒳) (V : 𝒳 → ℝ≥0∞) (c : ℝ≥0∞) (j : ℤ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ j * P {y | c * 2 ^ j < V y}

/-- The convolution `β(n) = ∑_{l ≥ 0} 2^{-l} γ(n - l)` (p. 274). -/
noncomputable def dyadicConv (P : Measure 𝒳) (V : 𝒳 → ℝ≥0∞) (c : ℝ≥0∞) (n : ℤ) : ℝ≥0∞ :=
  ∑' l : ℕ, 2⁻¹ ^ l * dyadicTail P V c (n - l)

variable {P : Measure 𝒳} {V : 𝒳 → ℝ≥0∞} {c : ℝ≥0∞}

/-- `∑_{j ∈ ℤ} γ(j) ≤ 2 c⁻¹ E V` (p. 275). -/
theorem tsum_dyadicTail_le (hV : Measurable V) (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    ∑' j : ℤ, dyadicTail P V c j ≤ 2 * c⁻¹ * ∫⁻ y, V y ∂P := by
  have hterm : ∀ j : ℤ, dyadicTail P V c j =
      ∫⁻ y, (if c * 2 ^ j < V y then (2 : ℝ≥0∞) ^ j else 0) ∂P := by
    intro j
    have hs : MeasurableSet {y | c * 2 ^ j < V y} := measurableSet_lt measurable_const hV
    rw [dyadicTail, ← lintegral_indicator_const hs]
    refine lintegral_congr fun y => ?_
    simp [Set.indicator_apply]
  simp_rw [hterm]
  rw [← lintegral_tsum fun j => (Measurable.ite (measurableSet_lt measurable_const hV)
    measurable_const measurable_const).aemeasurable, ← lintegral_const_mul _ hV]
  refine lintegral_mono fun y => ?_
  have hcond : ∀ j : ℤ, (c * 2 ^ j < V y) ↔ (2 : ℝ≥0∞) ^ j < V y / c := fun j => by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hct), mul_comm]
  simp_rw [hcond]
  calc _ ≤ 2 * (V y / c) := tsum_zpow_two_lt_le _
    _ = 2 * c⁻¹ * V y := by rw [div_eq_mul_inv, mul_comm (V y), mul_assoc]

/-- `∑_{n ≥ 0} β(n) ≤ 2 ∑_{j ∈ ℤ} γ(j)` (p. 275). -/
theorem tsum_dyadicConv_le :
    ∑' n : ℕ, dyadicConv P V c n ≤ 2 * ∑' j : ℤ, dyadicTail P V c j := by
  calc ∑' n : ℕ, dyadicConv P V c n ≤ ∑' n : ℤ, dyadicConv P V c n :=
        ENNReal.tsum_comp_le_tsum_of_injective Nat.cast_injective _
    _ = ∑' l : ℕ, 2⁻¹ ^ l * ∑' n : ℤ, dyadicTail P V c (n - l) := by
        simp only [dyadicConv]
        rw [ENNReal.tsum_comm]
        simp_rw [ENNReal.tsum_mul_left]
    _ = ∑' l : ℕ, 2⁻¹ ^ l * ∑' n : ℤ, dyadicTail P V c n := by
        congr 1
        funext l
        congr 1
        exact (Equiv.subRight (l : ℤ)).tsum_eq (dyadicTail P V c)
    _ = 2 * ∑' j : ℤ, dyadicTail P V c j := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- `γ(n) ≤ β(n)`. -/
theorem dyadicTail_le_dyadicConv (n : ℤ) : dyadicTail P V c n ≤ dyadicConv P V c n := by
  calc dyadicTail P V c n = 2⁻¹ ^ (0 : ℕ) * dyadicTail P V c (n - (0 : ℕ)) := by simp
    _ ≤ dyadicConv P V c n :=
        ENNReal.le_tsum (f := fun l : ℕ => 2⁻¹ ^ l * dyadicTail P V c (n - l)) 0

/-- **Scaling** (p. 274): `2ⁿ P(c 2^{n-2l} < V) ≤ 2^{4l} β(n)`, the book's
`γ_n(t 2^{-l}) ≤ 2^{4l} β_n(t)`. -/
theorem two_pow_mul_measure_le_dyadicConv (n l : ℕ) :
    (2 : ℝ≥0∞) ^ n * P {y | c * 2 ^ ((n : ℤ) - (2 * l : ℕ)) < V y} ≤
      2 ^ (4 * l) * dyadicConv P V c n := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hle : 2⁻¹ ^ (2 * l) * dyadicTail P V c ((n : ℤ) - (2 * l : ℕ)) ≤ dyadicConv P V c n :=
    ENNReal.le_tsum (f := fun l : ℕ => 2⁻¹ ^ l * dyadicTail P V c (n - l)) (2 * l)
  have hsplit : (2 : ℝ≥0∞) ^ n =
      2 ^ (4 * l) * 2⁻¹ ^ (2 * l) * 2 ^ ((n : ℤ) - (2 * l : ℕ)) := by
    have h1 : (2 : ℝ≥0∞) ^ (4 * l) * 2⁻¹ ^ (2 * l) = 2 ^ (2 * l) := by
      rw [show 4 * l = 2 * l + 2 * l by ring, pow_add, mul_assoc, ← mul_pow,
        ENNReal.mul_inv_cancel h2 h2t, one_pow, mul_one]
    rw [h1, ← zpow_natCast (2 : ℝ≥0∞) (2 * l), ← ENNReal.zpow_add h2 h2t, ← zpow_natCast]
    congr 1
    ring
  rw [hsplit, mul_assoc, mul_assoc]
  refine mul_le_mul_right ?_ _
  exact hle

/-- `2^{2^l + 8l} ≤ 2^{23} 3^{2^l}` for every `l`. -/
theorem two_pow_le_three_pow (l : ℕ) : 2 ^ (2 ^ l + 8 * l) ≤ 2 ^ 23 * 3 ^ (2 ^ l) := by
  have aux : ∀ m, 14 ≤ m → 2 ^ m * 256 ≤ 3 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m _ ih =>
      rw [pow_succ, pow_succ]
      have h3 : 0 ≤ 3 ^ m := Nat.zero_le _
      calc 2 ^ m * 2 * 256 = 2 * (2 ^ m * 256) := by ring
        _ ≤ 2 * 3 ^ m := Nat.mul_le_mul_left _ ih
        _ ≤ 3 ^ m * 3 := by omega
  rcases Nat.lt_or_ge l 4 with hl | hl
  · interval_cases l <;> norm_num
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have hm : 14 ≤ 2 ^ l := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hl)
    have e1 : 2 ^ (l + 1) + 8 * (l + 1) = (2 ^ l + 8 * l) + (2 ^ l + 8) := by ring
    have e2 : 3 ^ 2 ^ (l + 1) = 3 ^ 2 ^ l * 3 ^ 2 ^ l := by rw [pow_succ, pow_mul, sq]
    rw [e1, e2, pow_add 2 (2 ^ l + 8 * l) (2 ^ l + 8), pow_add 2 (2 ^ l) 8]
    calc 2 ^ (2 ^ l + 8 * l) * (2 ^ 2 ^ l * 2 ^ 8)
        ≤ (2 ^ 23 * 3 ^ 2 ^ l) * 3 ^ 2 ^ l := Nat.mul_le_mul ih (aux _ hm)
      _ = 2 ^ 23 * (3 ^ 2 ^ l * 3 ^ 2 ^ l) := by ring

/-- `(2/3)^{2^l} ≤ 2^{23} 2^{-8l}`. -/
theorem two_div_three_pow_le (l : ℕ) :
    (2 / 3 : ℝ≥0∞) ^ (2 ^ l) ≤ 2 ^ 23 * ((2 : ℝ≥0∞) ^ (8 * l))⁻¹ := by
  have h8 : (2 : ℝ≥0∞) ^ (8 * l) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h8t : (2 : ℝ≥0∞) ^ (8 * l) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl h8) (Or.inl h8t), div_eq_mul_inv,
    mul_pow, ← ENNReal.inv_pow, mul_right_comm, ← pow_add, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  have := two_pow_le_three_pow l
  exact_mod_cast this

/-- **The choice of `k`** (p. 275, with `k = 2^l`): if `x ≤ 1` and
`x ≤ (2/3)^{2^l} + β + (2^{4l} β)²` for all `l ≥ 2`, then `x ≤ 2^{33} β`. -/
theorem le_mul_of_forall_le_two_div_three_pow {x β : ℝ≥0∞} (hx1 : x ≤ 1)
    (h : ∀ l : ℕ, 2 ≤ l → x ≤ (2 / 3) ^ (2 ^ l) + β + (2 ^ (4 * l) * β) ^ 2) :
    x ≤ 2 ^ 33 * β := by
  by_cases hβt : β = ⊤
  · simp [hβt, ENNReal.mul_top (pow_ne_zero _ two_ne_zero)]
  by_cases hbig : 1 ≤ 2 ^ 16 * β
  · calc x ≤ 1 := hx1
      _ ≤ 2 ^ 16 * β := hbig
      _ ≤ 2 ^ 33 * β := mul_le_mul_left (pow_le_pow_right₀ one_le_two (by norm_num)) _
  push Not at hbig
  by_cases hβ0 : β = 0
  · subst hβ0
    have htend : Filter.Tendsto (fun l : ℕ => (2 / 3 : ℝ≥0∞) ^ (2 ^ l)) Filter.atTop
        (nhds 0) := by
      have h23 : (2 / 3 : ℝ≥0∞) < 1 := by
        rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      exact (ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 h23).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
    have : x ≤ 0 := ge_of_tendsto htend (Filter.eventually_atTop.2 ⟨2, fun l hl => by
      simpa using h l hl⟩)
    simpa using this
  classical
  have hex : ∃ l : ℕ, 1 < 2 ^ (8 * (l + 1)) * β := by
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_two_pow_lt hβ0
    refine ⟨m, ?_⟩
    have h1 : (1 : ℝ≥0∞) = 2 ^ m * 2⁻¹ ^ m := by
      rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    calc (1 : ℝ≥0∞) = 2 ^ m * 2⁻¹ ^ m := h1
      _ < 2 ^ m * β := (ENNReal.mul_lt_mul_iff_right (pow_ne_zero _ two_ne_zero)
          (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).2 hm
      _ ≤ 2 ^ (8 * (m + 1)) * β :=
          mul_le_mul_left (pow_le_pow_right₀ one_le_two (by omega)) _
  set l := Nat.find hex with hl
  have hlspec : 1 < 2 ^ (8 * (l + 1)) * β := Nat.find_spec hex
  have hl2 : 2 ≤ l := by
    by_contra hlt
    push Not at hlt
    have : (2 : ℝ≥0∞) ^ (8 * (l + 1)) * β ≤ 2 ^ 16 * β :=
      mul_le_mul_left (pow_le_pow_right₀ one_le_two (by omega)) _
    exact absurd (hlspec.trans_le this) (not_lt.2 hbig.le)
  have hlle : 2 ^ (8 * l) * β ≤ 1 := by
    have hmin := Nat.find_min hex (show l - 1 < l by omega)
    rw [not_lt] at hmin
    rwa [show l - 1 + 1 = l by omega] at hmin
  have hinv : ((2 : ℝ≥0∞) ^ (8 * l))⁻¹ ≤ 2 ^ 8 * β := by
    rw [ENNReal.inv_le_iff_le_mul (fun _ => pow_ne_zero _ two_ne_zero)
      (fun h => absurd h (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
    calc (1 : ℝ≥0∞) ≤ 2 ^ (8 * (l + 1)) * β := hlspec.le
      _ = 2 ^ (8 * l) * (2 ^ 8 * β) := by ring
  have hsq : (2 ^ (4 * l) * β) ^ 2 ≤ β := by
    calc (2 ^ (4 * l) * β) ^ 2 = (2 ^ (8 * l) * β) * β := by ring
      _ ≤ 1 * β := mul_le_mul_left hlle _
      _ = β := one_mul β
  calc x ≤ (2 / 3) ^ (2 ^ l) + β + (2 ^ (4 * l) * β) ^ 2 := h l hl2
    _ ≤ 2 ^ 23 * (2 ^ 8 * β) + β + β := by
        gcongr
        exact (two_div_three_pow_le l).trans (mul_le_mul_right hinv _)
    _ = (2 ^ 31 + 2) * β := by ring
    _ ≤ 2 ^ 33 * β := mul_le_mul_left (by norm_num) _


/-! ### Lemma 2.9.8 -/

/-- The threshold `τ = t 2^{n/2}` satisfies `(τ/2)² = (t²/4) 2ⁿ`. -/
theorem ofReal_mul_sqrt_div_two_sq {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (ENNReal.ofReal (t * √(2 ^ n)) / 2) ^ 2 = ENNReal.ofReal (t ^ 2 / 4) * 2 ^ n := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, ← ENNReal.ofReal_div_of_pos two_pos, ← ENNReal.ofReal_pow
    (div_nonneg (mul_nonneg ht (Real.sqrt_nonneg _)) zero_le_two), ← ENNReal.ofReal_pow
    zero_le_two, ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg t) (by norm_num))]
  congr 1
  rw [div_pow, mul_pow, Real.sq_sqrt (pow_nonneg zero_le_two n)]
  ring

/-- **Lemma 2.9.8** (van der Vaart and Wellner 2023, p. 274), for a countable class `𝓗` of
measurable functions and i.i.d. multipliers with law `R`, `∫ |ξ| dR < ∞` and `∫ ξ dR = 0`:
for every `t > 0`,
`∑ₙ P(S_{2ⁿ} > 6 E S_{2ⁿ} + t 2^{n/2}) ≤ 2^{37} (E|ξ|)² E ‖Z₁‖²_𝓗 / t²`,
where `S_N = E_ξ ‖∑_{i < N} ξᵢ Zᵢ‖_𝓗`, `Zᵢ = δ_{Xᵢ}` and `X₁, X₂, …` are i.i.d. `P` (the `n`-th
probability is computed under `P^{2ⁿ}`). The book's constant `K` is unspecified; here it is the
universal constant `2^{37}` times `(E|ξ|)²`. -/
theorem tsum_measure_multAvg_gt_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    [IsProbabilityMeasure R] (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0)
    (h𝓗c : 𝓗.Countable) (h𝓗m : ∀ h ∈ 𝓗, Measurable h) {t : ℝ} (ht : 0 < t) :
    ∑' n : ℕ, Measure.pi (fun _ : Fin (2 ^ n) => P)
        {x | 6 * ∫⁻ z, multAvg R 𝓗 z ∂(Measure.pi fun _ : Fin (2 ^ n) => P) +
          ENNReal.ofReal (t * √(2 ^ n)) < multAvg R 𝓗 x} ≤
      2 ^ 37 * (∫⁻ s, ‖s‖ₑ ∂R) ^ 2 * (∫⁻ y, envSup 𝓗 y ^ 2 ∂P) / ENNReal.ofReal (t ^ 2) := by
  set m₁ := ∫⁻ s, ‖s‖ₑ ∂R
  set W : 𝒳 → ℝ≥0∞ := fun y => m₁ * envSup 𝓗 y with hWdef
  set V : 𝒳 → ℝ≥0∞ := fun y => W y ^ 2 with hVdef
  have hV : Measurable V := ((measurable_envSup h𝓗c h𝓗m).const_mul _).pow_const _
  set c : ℝ≥0∞ := ENNReal.ofReal (t ^ 2 / 4) with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef, ENNReal.ofReal_ne_zero_iff]  -- `0 < t²/4`
    positivity
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  -- the bound for one `n`
  have hn : ∀ n : ℕ, Measure.pi (fun _ : Fin (2 ^ n) => P)
      {x | 6 * ∫⁻ z, multAvg R 𝓗 z ∂(Measure.pi fun _ : Fin (2 ^ n) => P) +
        ENNReal.ofReal (t * √(2 ^ n)) < multAvg R 𝓗 x} ≤ 2 ^ 33 * dyadicConv P V c n := by
    intro n
    set τ := ENNReal.ofReal (t * √(2 ^ n))
    have hτ : (τ / 2) ^ 2 = c * 2 ^ n := ofReal_mul_sqrt_div_two_sq ht.le n
    refine le_mul_of_forall_le_two_div_three_pow prob_le_one fun l hl => ?_
    have hk : 3 ≤ 2 ^ l :=
      le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hl)
    have hA := measure_multAvg_gt_le (N := 2 ^ n) P hRi hR0 h𝓗c h𝓗m hk τ
    push_cast at hA
    refine hA.trans (add_le_add (add_le_add le_rfl ?_) ?_)
    · -- `2ⁿ P(W > τ/2) ≤ γ(n) ≤ β(n)`
      refine le_trans ?_ (dyadicTail_le_dyadicConv (n : ℤ))
      rw [dyadicTail, zpow_natCast]
      refine mul_le_mul_right (measure_mono fun y hy => ?_) _
      simp only [mem_ofPred_eq] at hy ⊢
      rw [← hτ]
      exact ENNReal.pow_lt_pow_left two_ne_zero hy
    · -- `2ⁿ P(2^l W > τ/2) ≤ 2^{4l} β(n)`
      refine pow_le_pow_left₀ zero_le ?_ 2
      refine le_trans ?_ (two_pow_mul_measure_le_dyadicConv n l)
      refine mul_le_mul_right (measure_mono fun y hy => ?_) _
      simp only [mem_ofPred_eq] at hy ⊢
      have hsq := ENNReal.pow_lt_pow_left two_ne_zero hy
      rw [hτ, mul_pow, ← pow_mul] at hsq
      have hsplit : (2 : ℝ≥0∞) ^ n = 2 ^ (2 * l) * 2 ^ ((n : ℤ) - (2 * l : ℕ)) := by
        rw [← zpow_natCast (2 : ℝ≥0∞) (2 * l), ← ENNReal.zpow_add h2 h2t, ← zpow_natCast]
        congr 1
        ring
      rw [hsplit, mul_left_comm] at hsq
      have h2l0 : (2 : ℝ≥0∞) ^ (2 * l) ≠ 0 := pow_ne_zero _ h2
      have h2lt : (2 : ℝ≥0∞) ^ (2 * l) ≠ ⊤ := ENNReal.pow_ne_top h2t
      rw [mul_comm l 2] at hsq
      exact (ENNReal.mul_lt_mul_iff_right h2l0 h2lt).1 hsq
  calc _ ≤ ∑' n : ℕ, 2 ^ 33 * dyadicConv P V c n := ENNReal.tsum_le_tsum hn
    _ = 2 ^ 33 * ∑' n : ℕ, dyadicConv P V c n := ENNReal.tsum_mul_left
    _ ≤ 2 ^ 33 * (2 * ∑' j : ℤ, dyadicTail P V c j) := mul_le_mul_right tsum_dyadicConv_le _
    _ ≤ 2 ^ 33 * (2 * (2 * c⁻¹ * ∫⁻ y, V y ∂P)) :=
        mul_le_mul_right (mul_le_mul_right (tsum_dyadicTail_le hV hc0 hct) _) _
    _ = 2 ^ 37 * m₁ ^ 2 * (∫⁻ y, envSup 𝓗 y ^ 2 ∂P) / ENNReal.ofReal (t ^ 2) := by
        have hVint : ∫⁻ y, V y ∂P = m₁ ^ 2 * ∫⁻ y, envSup 𝓗 y ^ 2 ∂P := by
          rw [← lintegral_const_mul _ ((measurable_envSup h𝓗c h𝓗m).pow_const _)]
          simp only [hVdef, hWdef, mul_pow]
        have hcinv : c⁻¹ = 4 * (ENNReal.ofReal (t ^ 2))⁻¹ := by
          rw [hcdef, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
            ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl (by simp)), div_eq_mul_inv]
          norm_num
        rw [hVint, hcinv, div_eq_mul_inv]
        ring

/-- Non-vacuity of Lemma 2.9.8: standard normal multipliers and the one-point class `{1}` on a
one-point space satisfy the hypotheses, and the right side `2^{37} (E|ξ|)² / t²` is finite and
tends to `0` as `t → ∞`. -/
example {t : ℝ} (ht : 0 < t) :
    ∑' n : ℕ, Measure.pi (fun _ : Fin (2 ^ n) => Measure.dirac ())
        {x | 6 * ∫⁻ z, multAvg (ProbabilityTheory.gaussianReal 0 1) {fun _ : Unit => (1 : ℝ)} z
            ∂(Measure.pi fun _ : Fin (2 ^ n) => Measure.dirac ()) +
          ENNReal.ofReal (t * √(2 ^ n)) <
            multAvg (ProbabilityTheory.gaussianReal 0 1) {fun _ : Unit => (1 : ℝ)} x} ≤
      2 ^ 37 * (∫⁻ s, ‖s‖ₑ ∂ProbabilityTheory.gaussianReal 0 1) ^ 2 *
        (∫⁻ y, envSup {fun _ : Unit => (1 : ℝ)} y ^ 2 ∂Measure.dirac ()) /
        ENNReal.ofReal (t ^ 2) :=
  tsum_measure_multAvg_gt_le _
    ((ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)
    (by simp) (Set.countable_singleton _) (by simp) ht

end EmpiricalProcess
