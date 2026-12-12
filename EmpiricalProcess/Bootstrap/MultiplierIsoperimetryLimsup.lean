/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.MultiplierIsoperimetry
import EmpiricalProcess.Donsker.Reduction
import EmpiricalProcess.Bootstrap.RademacherLimsup
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Multiplier averages along a sample: the limsup and the expected supremum

van der Vaart and Wellner (2023), Corollary 2.9.9 (printed p. 274), for general mean-zero
multipliers, by the book's route: Lemma 2.9.8 (`tsum_measure_multAvg_gt_le`), the Borel–Cantelli
lemma along the dyadic sample sizes, and the monotonicity of `S_n` in `n`.

## Setting

`X₀, X₁, …` are i.i.d. with law `P` on a probability space `(Ω, μ)` (`iIndepFun` and
`μ ∘ Xᵢ⁻¹ = P`), `𝓗` is a countable class of measurable functions with `E ‖Z₁‖²_𝓗 < ∞`
(`‖Z‖_𝓗 = envSup 𝓗`), and the multipliers have law `R` with `∫ |ξ| dR < ∞` and `∫ ξ dR = 0`.
`S_n(ω) = multAvg R 𝓗 (X₀(ω), …, X_{n-1}(ω)) = E_ξ ‖∑_{i < n} ξᵢ Zᵢ‖_𝓗`, so the book's
`E_ξ ‖n^{-1/2} ∑ ξᵢ Zᵢ‖*_𝓕` is `S_n / √n`.

## Main results

* `multAvg_castSucc_le`, `multAvg_mono_sample`: `S_n` is nondecreasing in `n` (Jensen's
  inequality, p. 275).
* `multAvg_div_sqrt_le`: `S_k/√k ≤ √2 S_{2^{j+1}}/2^{(j+1)/2}` for `2^j ≤ k < 2^{j+1}`.
* `ae_limsup_multAvg_le`: **Corollary 2.9.9**, first display:
  `limsup_n S_n/√n ≤ 6√2 limsup_n E S_n/√n` almost surely.
* `lintegral_iSup_multAvg_le`: **Corollary 2.9.9**, second display, with explicit constants:
  `E sup_n S_n/√n ≤ 9 sup_n E S_n/√n + 2^{21} (E|ξ|) (E‖Z₁‖²_𝓗)^{1/2}`.

## Deviations from the book

* Countable classes of measurable functions, as in `MultiplierIsoperimetry`; the book's outer
  expectations are then ordinary integrals.
* The constants are explicit: `9` in front of `sup_n E S_n/√n` and `2^{21} E|ξ|` in front of
  `(E‖Z₁‖²)^{1/2}`. The factor `E|ξ|` comes from Lemma 2.9.8 (see the book gap recorded in
  `MultiplierIsoperimetry`). Under the normalisation `E|ξ| ≤ 1` (for instance variance `1`, as
  in Theorem 2.9.7) this is the book's bound with a universal `C`; for general multipliers the
  bound carries `E|ξ|`, and whether a universal `C` exists without a normalisation is not
  decided here.
* `E‖Z₁‖²_𝓗 < ∞` is not assumed in the second display: if it fails, the right side is `∞`
  unless `E|ξ| = 0`, in which case `S_n ≡ 0`.
* The expected supremum is bounded through a discrete layer-cake inequality (`le_add_tsum_ite`)
  rather than the integral `∫₀^∞ (E‖Z‖²/t² ∧ 1) dt` of p. 275.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal Topology

universe u

variable {𝒳 : Type u} [MeasurableSpace 𝒳] {𝓗 : Set (𝒳 → ℝ)} {R : Measure ℝ}

/-! ### Monotonicity in the sample size -/

omit [MeasurableSpace 𝒳] in
/-- Adding an observation does not decrease the multiplier average:
`S_n(x₀, …, x_{n-1}) ≤ S_{n+1}(x₀, …, x_n)` (Jensen's inequality, p. 275). -/
theorem multAvg_castSucc_le [IsProbabilityMeasure R] (hRi : Integrable (fun t : ℝ => t) R)
    (hR0 : ∫ t, t ∂R = 0) (h𝓗c : 𝓗.Countable) {n : ℕ} (x : Fin (n + 1) → 𝒳) :
    multAvg R 𝓗 (fun j : Fin n => x (Fin.castSucc j)) ≤ multAvg R 𝓗 x := by
  classical
  set I : Finset (Fin (n + 1)) := Finset.univ.filter fun i => i ≠ Fin.last n
  refine le_trans (le_of_eq ?_) (multAvgOn_le_multAvg hRi hR0 h𝓗c I x)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => R) (Fin.last n)
  have hsnd : MeasurePreserving (Prod.snd : ℝ × (Fin n → ℝ) → Fin n → ℝ)
      (R.prod (Measure.pi fun _ : Fin n => R)) (Measure.pi fun _ : Fin n => R) :=
    measurePreserving_snd
  have hcomp := hsnd.comp hmp
  unfold multAvg multAvgOn
  rw [← hcomp.lintegral_comp
    (measurable_multSupOn h𝓗c Finset.univ (fun j : Fin n => x (Fin.castSucc j)))]
  refine lintegral_congr fun ξ => ?_
  unfold multSupOn
  congr 1
  funext h
  congr 1
  funext _
  congr 1
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [MeasurableEquiv.piFinSuccAbove, Fin.castSucc_ne_last, Fin.init]

omit [MeasurableSpace 𝒳] in
/-- `S_n` is nondecreasing along a sequence of observations. -/
theorem multAvg_mono_sample [IsProbabilityMeasure R] (hRi : Integrable (fun t : ℝ => t) R)
    (hR0 : ∫ t, t ∂R = 0) (h𝓗c : 𝓗.Countable) (x : ℕ → 𝒳) {n m : ℕ} (hnm : n ≤ m) :
    multAvg R 𝓗 (fun i : Fin n => x i) ≤ multAvg R 𝓗 (fun i : Fin m => x i) := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (multAvg_castSucc_le hRi hR0 h𝓗c (fun i : Fin (m + 1) => x i))

omit [MeasurableSpace 𝒳] in
/-- **Dyadic interpolation** (p. 275): for `k ≥ 1` and `j = ⌊log₂ k⌋`,
`S_k/√k ≤ √2 S_{2^{j+1}}/2^{(j+1)/2}`. -/
theorem multAvg_div_sqrt_le [IsProbabilityMeasure R] (hRi : Integrable (fun t : ℝ => t) R)
    (hR0 : ∫ t, t ∂R = 0) (h𝓗c : 𝓗.Countable) (x : ℕ → 𝒳) {k : ℕ} (hk : k ≠ 0) :
    multAvg R 𝓗 (fun i : Fin k => x i) / ENNReal.ofReal √k ≤
      ENNReal.ofReal √2 * (multAvg R 𝓗 (fun i : Fin (2 ^ (Nat.log 2 k + 1)) => x i) /
        ENNReal.ofReal √((2 : ℝ) ^ (Nat.log 2 k + 1))) := by
  set j := Nat.log 2 k
  have hk1 : 2 ^ j ≤ k := Nat.pow_log_le_self 2 hk
  have hk2 : k < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  set a := multAvg R 𝓗 (fun i : Fin (2 ^ (j + 1)) => x i)
  have hmono : multAvg R 𝓗 (fun i : Fin k => x i) ≤ a :=
    multAvg_mono_sample hRi hR0 h𝓗c x hk2.le
  have hsq : ENNReal.ofReal √((2 : ℝ) ^ j) ≤ ENNReal.ofReal √k := by
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    exact_mod_cast hk1
  have hsplit : ENNReal.ofReal √((2 : ℝ) ^ (j + 1)) =
      ENNReal.ofReal √2 * ENNReal.ofReal √((2 : ℝ) ^ j) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul zero_le_two, pow_succ,
      mul_comm]
  have h0 : ENNReal.ofReal √2 ≠ 0 := by simp
  have ht : ENNReal.ofReal √2 ≠ ⊤ := ENNReal.ofReal_ne_top
  calc multAvg R 𝓗 (fun i : Fin k => x i) / ENNReal.ofReal √k
      ≤ a / ENNReal.ofReal √((2 : ℝ) ^ j) := ENNReal.div_le_div hmono hsq
    _ = ENNReal.ofReal √2 * (a / ENNReal.ofReal √((2 : ℝ) ^ (j + 1))) := by
        rw [hsplit, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ h0 ht]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳} {P : Measure 𝒳}

/-! ### Corollary 2.9.9 -/

theorem ofReal_mul_sqrt_two_le {a b : ℝ} (hb : 0 ≤ b) (h : 3 * a ≤ 2 * b) :
    ENNReal.ofReal √2 * ENNReal.ofReal a ≤ ENNReal.ofReal b := by
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- **Corollary 2.9.9**, first display (van der Vaart and Wellner 2023, p. 274), for a countable
class `𝓗` of measurable functions with `E‖Z₁‖²_𝓗 < ∞` and i.i.d. mean-zero integrable
multipliers: almost surely,
`limsup_n E_ξ‖n^{-1/2} ∑_{i<n} ξᵢ Zᵢ‖_𝓗 ≤ 6√2 limsup_n E‖n^{-1/2} ∑_{i<n} ξᵢ Zᵢ‖_𝓗`. -/
theorem ae_limsup_multAvg_le [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) (hXP : ∀ i, μ.map (X i) = P)
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0) (h𝓗c : 𝓗.Countable)
    (h𝓗m : ∀ h ∈ 𝓗, Measurable h) (hZ : ∫⁻ y, envSup 𝓗 y ^ 2 ∂P ≠ ⊤) :
    ∀ᵐ ω ∂μ, limsup (fun k => multAvg R 𝓗 (fun i : Fin k => X i ω) / ENNReal.ofReal √k)
        atTop ≤
      ENNReal.ofReal (6 * √2) * limsup (fun k =>
        (∫⁻ ω, multAvg R 𝓗 (fun i : Fin k => X i ω) ∂μ) / ENNReal.ofReal √k) atTop := by
  set S : ℕ → Ω → ℝ≥0∞ := fun k ω => multAvg R 𝓗 (fun i : Fin k => X i ω) with hSdef
  set u : ℕ → ℝ≥0∞ := fun k => (∫⁻ ω, S k ω ∂μ) / ENNReal.ofReal √k with hu
  set L := limsup u atTop with hLdef
  by_cases hL : L = ⊤
  · refine Eventually.of_forall fun ω => ?_
    rw [hL, ENNReal.mul_top (by simp)]
    exact le_top
  have hsample : ∀ N, Measurable fun ω => (fun i : Fin N => X i ω) := fun N =>
    measurable_pi_iff.2 fun i => hXm i
  have hlaw := map_sample_eq_pi hXm hX hXP
  have hES : ∀ N, ∫⁻ ω, S N ω ∂μ =
      ∫⁻ x, multAvg R 𝓗 x ∂(Measure.pi fun _ : Fin N => P) := fun N => by
    rw [← hlaw N, lintegral_map (measurable_multAvg h𝓗c h𝓗m) (hsample N)]
  have hm₁ : ∫⁻ s, ‖s‖ₑ ∂R ≠ ⊤ := hRi.2.ne
  -- Borel–Cantelli along the dyadic sizes, at the levels `t = 1/(n+1)`
  have hBC : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ j in atTop,
      ¬ (6 * ∫⁻ ω, S (2 ^ j) ω ∂μ + ENNReal.ofReal (1 / ((n : ℝ) + 1) * √((2 : ℝ) ^ j)) <
        S (2 ^ j) ω) := by
    intro n
    have ht : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hsum := tsum_measure_multAvg_gt_le P hRi hR0 h𝓗c h𝓗m ht
    have hfin : 2 ^ 37 * (∫⁻ s, ‖s‖ₑ ∂R) ^ 2 * (∫⁻ y, envSup 𝓗 y ^ 2 ∂P) /
        ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2) ≠ ⊤ :=
      ENNReal.div_ne_top (by finiteness) (by simp; positivity)
    have heq : ∀ j : ℕ, μ {ω | 6 * ∫⁻ ω, S (2 ^ j) ω ∂μ +
        ENNReal.ofReal (1 / ((n : ℝ) + 1) * √((2 : ℝ) ^ j)) < S (2 ^ j) ω} =
        Measure.pi (fun _ : Fin (2 ^ j) => P) {x | 6 * ∫⁻ z, multAvg R 𝓗 z
          ∂(Measure.pi fun _ : Fin (2 ^ j) => P) +
          ENNReal.ofReal (1 / ((n : ℝ) + 1) * √((2 : ℝ) ^ j)) < multAvg R 𝓗 x} := by
      intro j
      rw [hES, ← hlaw, Measure.map_apply (hsample _)
        (measurableSet_lt measurable_const (measurable_multAvg h𝓗c h𝓗m))]
      rfl
    have hne : ∑' j : ℕ, μ {ω | 6 * ∫⁻ ω, S (2 ^ j) ω ∂μ +
        ENNReal.ofReal (1 / ((n : ℝ) + 1) * √((2 : ℝ) ^ j)) < S (2 ^ j) ω} ≠ ⊤ := by
      simp_rw [heq]
      exact ne_top_of_le_ne_top hfin hsum
    filter_upwards [ae_eventually_notMem hne] with ω hω
    simpa using hω
  filter_upwards [ae_all_iff.2 hBC] with ω hω
  set e : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1)) with he
  have hbound : ∀ n, limsup (fun k => S k ω / ENNReal.ofReal √k) atTop ≤
      ENNReal.ofReal √2 * (6 * (L + e n) + e n) := by
    intro n
    have hpos : 0 < e n := ENNReal.ofReal_pos.2 (by positivity)
    have hlt : L < L + e n := ENNReal.lt_add_right hL hpos.ne'
    have hev := eventually_dyadic_of_eventually (eventually_lt_of_limsup_lt hlt)
    have hdy : ∀ᶠ j in atTop,
        S (2 ^ j) ω / ENNReal.ofReal √((2 : ℝ) ^ j) ≤ 6 * (L + e n) + e n := by
      filter_upwards [hω n, hev] with j hj hj'
      have hc0 : ENNReal.ofReal √((2 : ℝ) ^ j) ≠ 0 := by simp
      have hct : ENNReal.ofReal √((2 : ℝ) ^ j) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hE : ∫⁻ ω, S (2 ^ j) ω ∂μ = u (2 ^ j) * ENNReal.ofReal √((2 : ℝ) ^ j) := by
        simp only [hu]
        push_cast
        rw [ENNReal.div_mul_cancel hc0 hct]
      rw [ENNReal.div_le_iff hc0 hct]
      refine (not_lt.1 hj).trans ?_
      rw [hE, ENNReal.ofReal_mul (by positivity), add_mul, mul_assoc]
      gcongr
    have hall : ∀ᶠ k in atTop, S k ω / ENNReal.ofReal √k ≤
        ENNReal.ofReal √2 * (6 * (L + e n) + e n) := by
      obtain ⟨J, hJ⟩ := eventually_atTop.1 hdy
      refine eventually_atTop.2 ⟨2 ^ J, fun k hk => ?_⟩
      have hk0 : k ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos J) hk).ne'
      refine (multAvg_div_sqrt_le hRi hR0 h𝓗c (fun i => X i ω) hk0).trans ?_
      have hJle : J ≤ Nat.log 2 k + 1 :=
        (Nat.le_log_of_pow_le (by norm_num) hk).trans (Nat.le_succ _)
      exact mul_le_mul_right (hJ _ hJle) _
    exact limsup_le_of_le (h := hall)
  have hlim : Tendsto (fun n => ENNReal.ofReal √2 * (6 * (L + e n) + e n)) atTop
      (𝓝 (ENNReal.ofReal √2 * (6 * (L + 0) + 0))) := by
    have h0 : Tendsto e atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [he] using this
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
    exact (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h0) (Or.inr (by norm_num))).add h0
  refine (ge_of_tendsto' hlim hbound).trans (le_of_eq ?_)
  simp only [add_zero]
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring

/-- **Corollary 2.9.9**, second display (van der Vaart and Wellner 2023, p. 274), with explicit
constants: `E sup_n E_ξ‖n^{-1/2} ∑_{i<n} ξᵢ Zᵢ‖_𝓗 ≤
9 sup_n E‖n^{-1/2} ∑_{i<n} ξᵢ Zᵢ‖_𝓗 + 2^{21} E|ξ| (E‖Z₁‖²_𝓗)^{1/2}`. For `E|ξ| ≤ 1` (e.g.
variance `1`) this is the book's display with a universal `C`; in general the second term
carries `E|ξ|`. No moment assumption on `‖Z₁‖_𝓗` is needed (the bound is trivial when
`E‖Z₁‖²_𝓗 = ∞` and `E|ξ| > 0`). -/
theorem lintegral_iSup_multAvg_le [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) (hXP : ∀ i, μ.map (X i) = P)
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0) (h𝓗c : 𝓗.Countable)
    (h𝓗m : ∀ h ∈ 𝓗, Measurable h) :
    ∫⁻ ω, ⨆ k, multAvg R 𝓗 (fun i : Fin k => X i ω) / ENNReal.ofReal √k ∂μ ≤
      9 * (⨆ k, (∫⁻ ω, multAvg R 𝓗 (fun i : Fin k => X i ω) ∂μ) / ENNReal.ofReal √k) +
        2 ^ 21 * (∫⁻ s, ‖s‖ₑ ∂R) * (∫⁻ y, envSup 𝓗 y ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  set S : ℕ → Ω → ℝ≥0∞ := fun k ω => multAvg R 𝓗 (fun i : Fin k => X i ω) with hSdef
  set u : ℕ → ℝ≥0∞ := fun k => (∫⁻ ω, S k ω ∂μ) / ENNReal.ofReal √k with hu
  set M := ⨆ k, u k with hMdef
  change ∫⁻ ω, ⨆ k, S k ω / ENNReal.ofReal √k ∂μ ≤ 9 * M +
    2 ^ 21 * (∫⁻ s, ‖s‖ₑ ∂R) * (∫⁻ y, envSup 𝓗 y ^ 2 ∂P) ^ (1 / 2 : ℝ)
  by_cases hM : M = ⊤
  · rw [hM, ENNReal.mul_top (by norm_num), top_add]
    exact le_top
  by_cases hZt : ∫⁻ y, envSup 𝓗 y ^ 2 ∂P = ⊤
  · by_cases hm0 : ∫⁻ s, ‖s‖ₑ ∂R = 0
    · have h0 : ∀ k ω, S k ω = 0 := fun k ω => le_antisymm
        ((multAvgOn_le_sum (𝓗 := 𝓗) Finset.univ (fun i : Fin k => X i ω)).trans
          (by simp [hm0])) bot_le
      simp [h0]
    · rw [hZt, ENNReal.top_rpow_of_pos (by norm_num),
        ENNReal.mul_top (mul_ne_zero (by norm_num) hm0), add_top]
      exact le_top
  have hZ : ∫⁻ y, envSup 𝓗 y ^ 2 ∂P ≠ ⊤ := hZt
  set m₁ := ∫⁻ s, ‖s‖ₑ ∂R
  set Z := ∫⁻ y, envSup 𝓗 y ^ 2 ∂P
  set σ := Z ^ (1 / 2 : ℝ)
  set K := 2 ^ 37 * m₁ ^ 2 * Z
  have hm₁ : m₁ ≠ ⊤ := hRi.2.ne
  have hσ : σ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hZ
  have hsample : ∀ N, Measurable fun ω => (fun i : Fin N => X i ω) := fun N =>
    measurable_pi_iff.2 fun i => hXm i
  have hSm : ∀ k, Measurable (S k) := fun k => (measurable_multAvg h𝓗c h𝓗m).comp (hsample k)
  have hlaw := map_sample_eq_pi hXm hX hXP
  have hES : ∀ N, ∫⁻ ω, S N ω ∂μ =
      ∫⁻ x, multAvg R 𝓗 x ∂(Measure.pi fun _ : Fin N => P) := fun N => by
    rw [← hlaw N, lintegral_map (measurable_multAvg h𝓗c h𝓗m) (hsample N)]
  set c : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal √((2 : ℝ) ^ j) with hc
  have hc0 : ∀ j, c j ≠ 0 := fun j => by simp [hc]
  have hct : ∀ j, c j ≠ ⊤ := fun j => ENNReal.ofReal_ne_top
  set y : Ω → ℝ≥0∞ := fun ω => ⨆ j, S (2 ^ j) ω / c j with hydef
  have hy : Measurable y := Measurable.iSup fun j => (hSm _).div_const _
  -- the supremum over all sizes is at most `√2` times the dyadic one
  have hpt : ∀ ω, ⨆ k, S k ω / ENNReal.ofReal √k ≤ ENNReal.ofReal √2 * y ω := by
    intro ω
    refine iSup_le fun k => ?_
    by_cases hk : k = 0
    · subst hk
      simp [hSdef, multAvg, multAvgOn, multSupOn]
    · refine (multAvg_div_sqrt_le hRi hR0 h𝓗c (fun i => X i ω) hk).trans ?_
      exact mul_le_mul_right (le_iSup (fun j => S (2 ^ j) ω / c j) _) _
  -- the tail of the dyadic supremum, by Lemma 2.9.8
  have htail : ∀ s : ℝ≥0∞, s ≠ 0 → s ≠ ⊤ → μ {ω | 6 * M + s < y ω} ≤ K / s ^ 2 := by
    intro s hs0 hst
    set t := s.toReal
    have ht : 0 < t := ENNReal.toReal_pos hs0 hst
    have hsub : {ω | 6 * M + s < y ω} ⊆ ⋃ j : ℕ, {ω | 6 * ∫⁻ ω, S (2 ^ j) ω ∂μ +
        ENNReal.ofReal (t * √((2 : ℝ) ^ j)) < S (2 ^ j) ω} := by
      intro ω hω
      have hω' : 6 * M + s < ⨆ j, S (2 ^ j) ω / c j := hω
      obtain ⟨j, hj⟩ := lt_iSup_iff.1 hω'
      refine mem_iUnion.2 ⟨j, ?_⟩
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (hc0 j)) (Or.inl (hct j))] at hj
      refine lt_of_le_of_lt ?_ hj
      have hE : ∫⁻ ω, S (2 ^ j) ω ∂μ = u (2 ^ j) * c j := by
        simp only [hu, hc]
        push_cast
        rw [ENNReal.div_mul_cancel (hc0 j) (hct j)]
      rw [hE, ENNReal.ofReal_mul ht.le, ENNReal.ofReal_toReal hst, add_mul, mul_assoc]
      gcongr
      exact le_iSup u _
    calc μ {ω | 6 * M + s < y ω} ≤ μ (⋃ j : ℕ, {ω | 6 * ∫⁻ ω, S (2 ^ j) ω ∂μ +
          ENNReal.ofReal (t * √((2 : ℝ) ^ j)) < S (2 ^ j) ω}) := measure_mono hsub
      _ ≤ ∑' j : ℕ, μ {ω | 6 * ∫⁻ ω, S (2 ^ j) ω ∂μ +
          ENNReal.ofReal (t * √((2 : ℝ) ^ j)) < S (2 ^ j) ω} := measure_iUnion_le _
      _ = ∑' j : ℕ, Measure.pi (fun _ : Fin (2 ^ j) => P) {x | 6 * ∫⁻ z, multAvg R 𝓗 z
            ∂(Measure.pi fun _ : Fin (2 ^ j) => P) +
            ENNReal.ofReal (t * √((2 : ℝ) ^ j)) < multAvg R 𝓗 x} := by
          refine tsum_congr fun j => ?_
          rw [hES, ← hlaw, Measure.map_apply (hsample _)
            (measurableSet_lt measurable_const (measurable_multAvg h𝓗c h𝓗m))]
          rfl
      _ ≤ K / ENNReal.ofReal (t ^ 2) := tsum_measure_multAvg_gt_le P hRi hR0 h𝓗c h𝓗m ht
      _ = K / s ^ 2 := by rw [ENNReal.ofReal_pow ht.le, ENNReal.ofReal_toReal hst]
  -- the discrete layer-cake bound
  have h6M : 6 * M ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hM
  have hlayer : ∀ d : ℝ≥0∞, d ≠ 0 → d ≠ ⊤ → ∫⁻ ω, y ω ∂μ ≤ 6 * M + d + 2 * K / d := by
    intro d hd0 hdt
    have hterm : ∀ i : ℕ, ∫⁻ ω, (if 6 * M + d * 2 ^ i < y ω then d * 2 ^ i else 0) ∂μ =
        d * 2 ^ i * μ {ω | 6 * M + d * 2 ^ i < y ω} := by
      intro i
      rw [← lintegral_indicator_const (measurableSet_lt measurable_const hy)]
      refine lintegral_congr fun ω => ?_
      simp [Set.indicator_apply]
    have hmeas : ∀ i : ℕ, Measurable fun ω =>
        (if 6 * M + d * 2 ^ i < y ω then d * 2 ^ i else (0 : ℝ≥0∞)) := fun i =>
      Measurable.ite (measurableSet_lt measurable_const hy) measurable_const measurable_const
    have hsumeq : ∀ i : ℕ, d * 2 ^ i * (K / (d * 2 ^ i) ^ 2) = K / d * 2⁻¹ ^ i := by
      intro i
      have ha0 : d * 2 ^ i ≠ 0 := mul_ne_zero hd0 (pow_ne_zero _ two_ne_zero)
      have hat : d * 2 ^ i ≠ ⊤ := ENNReal.mul_ne_top hdt (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      rw [div_eq_mul_inv, div_eq_mul_inv, sq, ENNReal.mul_inv (Or.inl ha0) (Or.inl hat),
        ENNReal.mul_inv (Or.inl hd0) (Or.inl hdt), ENNReal.inv_pow]
      calc d * 2 ^ i * (K * ((d⁻¹ * 2⁻¹ ^ i) * (d⁻¹ * 2⁻¹ ^ i)))
          = K * d⁻¹ * 2⁻¹ ^ i * ((d * 2 ^ i) * (d⁻¹ * 2⁻¹ ^ i)) := by ring
        _ = K * d⁻¹ * 2⁻¹ ^ i := by
            rw [← ENNReal.inv_pow, ← ENNReal.mul_inv (Or.inl hd0) (Or.inl hdt),
              ENNReal.mul_inv_cancel ha0 hat, mul_one]
    calc ∫⁻ ω, y ω ∂μ
        ≤ ∫⁻ ω, (6 * M + d + ∑' i : ℕ,
            if 6 * M + d * 2 ^ i < y ω then d * 2 ^ i else 0) ∂μ :=
          lintegral_mono fun ω => le_add_tsum_ite h6M hd0 hdt
      _ = 6 * M + d + ∑' i : ℕ, d * 2 ^ i * μ {ω | 6 * M + d * 2 ^ i < y ω} := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun i => (hmeas i).aemeasurable]
          simp_rw [hterm]
      _ ≤ 6 * M + d + ∑' i : ℕ, d * 2 ^ i * (K / (d * 2 ^ i) ^ 2) := by
          gcongr with i
          exact htail _ (mul_ne_zero hd0 (pow_ne_zero _ two_ne_zero))
            (ENNReal.mul_ne_top hdt (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
      _ = 6 * M + d + 2 * K / d := by
          simp_rw [hsumeq]
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
          simp only [K, div_eq_mul_inv]
          ring
  -- the choice of the level `d`
  set d₀ := 2 ^ 19 * m₁ * σ with hd₀
  have hK : 2 * K = d₀ ^ 2 := by
    have hσ2 : σ ^ 2 = Z := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hd₀, mul_pow, mul_pow, hσ2]
    ring
  have hy_le : ∫⁻ ω, y ω ∂μ ≤ 6 * M + 2 * d₀ := by
    by_cases hd0 : d₀ = 0
    · have hK0 : K = 0 := by
        have : 2 * K = 0 := by rw [hK, hd0]; simp
        simpa using this
      rw [hd0, mul_zero, add_zero]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have := hlayer ε (ENNReal.coe_ne_zero.2 hε.ne') ENNReal.coe_ne_top
      simpa [hK0] using this
    · have hdt : d₀ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hm₁) hσ
      have := hlayer d₀ hd0 hdt
      rwa [hK, sq, ENNReal.mul_div_cancel_right hd0 hdt, add_assoc, ← two_mul] at this
  calc ∫⁻ ω, ⨆ k, multAvg R 𝓗 (fun i : Fin k => X i ω) / ENNReal.ofReal √k ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal √2 * y ω ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal √2 * ∫⁻ ω, y ω ∂μ := lintegral_const_mul _ hy
    _ ≤ ENNReal.ofReal √2 * (6 * M + 2 * d₀) := mul_le_mul_right hy_le _
    _ = ENNReal.ofReal √2 * ENNReal.ofReal 6 * M +
          ENNReal.ofReal √2 * ENNReal.ofReal (2 ^ 20) * (m₁ * σ) := by
        rw [ENNReal.ofReal_ofNat, show ENNReal.ofReal (2 ^ 20) = 2 ^ 20 by
          rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat], hd₀]
        ring
    _ ≤ ENNReal.ofReal 9 * M + ENNReal.ofReal (2 ^ 21) * (m₁ * σ) := by
        gcongr
        · exact ofReal_mul_sqrt_two_le (by norm_num) (by norm_num)
        · exact ofReal_mul_sqrt_two_le (by norm_num) (by norm_num)
    _ = 9 * M + 2 ^ 21 * m₁ * σ := by
        rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
        ring

/-- Non-vacuity of Corollary 2.9.9: the canonical i.i.d. sequence on `Unit^ℕ`, standard normal
multipliers and the class `{1}` satisfy the hypotheses (here for the first display; the second
takes the same hypotheses). -/
example : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => Measure.dirac ()),
    limsup (fun k => multAvg (gaussianReal 0 1) {fun _ : Unit => (1 : ℝ)}
        (fun i : Fin k => (ω : ℕ → Unit) i) / ENNReal.ofReal √k) atTop ≤
      ENNReal.ofReal (6 * √2) * limsup (fun k =>
        (∫⁻ ω, multAvg (gaussianReal 0 1) {fun _ : Unit => (1 : ℝ)}
          (fun i : Fin k => (ω : ℕ → Unit) i)
          ∂(Measure.infinitePi fun _ : ℕ => Measure.dirac ())) / ENNReal.ofReal √k) atTop := by
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → Unit) => ω i)
      (Measure.infinitePi fun _ : ℕ => Measure.dirac ()) :=
    iIndepFun_infinitePi (P := fun _ => Measure.dirac ()) (X := fun _ x => x)
      fun _ => measurable_id
  have hmap : ∀ i, (Measure.infinitePi fun _ : ℕ => Measure.dirac ()).map
      (fun ω : ℕ → Unit => ω i) = Measure.dirac () := fun i =>
    Measure.infinitePi_map_eval _ i
  have hRi : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hZ : ∫⁻ y, envSup {fun _ : Unit => (1 : ℝ)} y ^ 2 ∂Measure.dirac () ≠ ⊤ := by
    simp [envSup]
  have hR0 : ∫ t, t ∂(gaussianReal 0 1) = 0 := by simp
  have h𝓗m : ∀ h ∈ ({fun _ : Unit => (1 : ℝ)} : Set (Unit → ℝ)), Measurable h := by simp
  exact ae_limsup_multAvg_le (μ := Measure.infinitePi fun _ : ℕ => Measure.dirac ())
    (P := Measure.dirac ()) (R := gaussianReal 0 1) (𝓗 := {fun _ : Unit => (1 : ℝ)})
    (X := fun i ω => ω i) (fun i => measurable_pi_apply i) hind hmap hRi hR0
    (Set.countable_singleton _) h𝓗m hZ

end EmpiricalProcess
