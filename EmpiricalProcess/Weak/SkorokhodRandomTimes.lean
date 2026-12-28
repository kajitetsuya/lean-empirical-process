/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Random-time inequalities for Skorokhod tightness

van der Vaart and Wellner (2023), §1.14.1, pp. 91–92 (PDF pp. 108–109): the two probability
inequalities used in the proof of Theorem 1.14.8 (tightness in `D[0, 1]` through stopping
times).

## Main declarations

* `measure_dist_ge_le_two_mul_iSup_add_iSup`: **Lemma 1.14.9** (p. 91) in a general form, with
  the sharper constant `2 (sup_σ + sup_τ)`; `measure_dist_ge_le_four_mul_max` is the book's
  form `4 max_{ρ ∈ {σ, τ}} sup_s`, for jointly measurable processes and measurable random times.
* `ofReal_mul_measure_le_sum_spacing`: the inequality behind **Lemma 1.14.10** (p. 92), with the
  factor `(kδ − T)⁺` for any level `T`; `measure_lt_le_two_mul_iSup_spacing` is Lemma 1.14.10
  itself, for any level `T` with `kδ ≥ 2T` (the book: `T = 1`, `kδ ≥ 2`).
* `mul_sub_le_sum_ite_spacing`: the deterministic counting inequality in the proof of
  Lemma 1.14.10.
* `measurableSet_dist_shift_ge`: the measurability hypothesis of the general Lemma 1.14.9 holds
  for a jointly measurable process and a measurable random time.

## Conventions and deviations

* Lemma 1.14.9: the process is any map `X : ℝ → Ω → E` into a pseudometric space (the book: a
  random element of `D[0, ∞)`, real-valued, extended as constant where needed); `σ ≤ τ ≤ σ + δ`
  pointwise, as in the book (the book also has `σ ≥ 0`, which is not needed). The book's case
  is `E = ℝ`. Instead of cadlag
  paths (which make the process progressively measurable), the proof needs only that the two
  sets `{(s, ω) : ε/2 ≤ d(X(ρ(ω) + s, ω), X(ρ(ω), ω))}`, `ρ ∈ {σ, τ}`, are measurable in
  `ℝ × Ω`, for Fubini's theorem; `A` is measurable and `μ` is s-finite. Probabilities of
  possibly nonmeasurable events are measures of sets (outer measures).
* Lemma 1.14.10: the book takes `0 = S₀ < S₁ < ⋯`; here `S₀ ≥ 0` and `S` is nondecreasing.
  Indices are shifted: the book's `S_i - S_{i-1}`, `1 ≤ i ≤ k`, is `S (i + 1) - S i`,
  `i ∈ Finset.range k`. The maximum over `1 ≤ i ≤ k` is a supremum over `Finset.range k`.

## Not formalized

Cadlag functions on a compact time set, the modulus `w(z, δ)` of (1.14.4) with `w(z, δ) → 0`
(Problem 1.14.11 (i)), Problem 1.14.1 and the second sentence of Addendum 1.14.3 are in
`EmpiricalProcess.Weak.Cadlag`; the space `D[a, b]` in `ℓ^∞[a, b]` with its uniform-norm ball
σ-field (Example 1.7.3, Problem 1.7.2) is in `EmpiricalProcess.Weak.SkorokhodSpace`. The Skorokhod
metric, the bounds (1.14.7) and separability are in `EmpiricalProcess.Weak.SkorokhodMetric`, and the
compactness criteria through `w'` in `EmpiricalProcess.Weak.SkorokhodTightness`. Lemma 1.14.1,
Theorems 1.14.2 and 1.14.5, Addendum 1.14.3 and the display (1.14.6) are in
`EmpiricalProcess.Weak.SkorokhodCompactness`, `EmpiricalProcess.Weak.SkorokhodWeakConvergence`
and `EmpiricalProcess.Weak.SkorokhodDenseMarginals`; the deterministic bound on `w'` from the
first step of the proof of Theorem 1.14.8 is in `EmpiricalProcess.Weak.SkorokhodStoppingTimes`,
and Theorem 1.14.8 itself in `EmpiricalProcess.Weak.SkorokhodAldous`. The space `D[0, ∞)`,
Lemma 1.14.12 ((i) ⇔ (ii)) and Theorem 1.14.13 are in `EmpiricalProcess.Weak.SkorokhodHalfLine`.
Lemma 1.14.12 (iii) is in `EmpiricalProcess.Weak.SkorokhodHalfLineTimeChange`; Lemma 1.14.14
and Addendum 1.14.16 in `EmpiricalProcess.Weak.SkorokhodHalfLineMeasurable`; Theorem 1.14.15 in
`EmpiricalProcess.Weak.SkorokhodHalfLineTight`; Theorem 1.14.17 in
`EmpiricalProcess.Weak.SkorokhodHalfLineCriteria`; Theorem 1.14.18 and Corollary 1.14.19 in
`EmpiricalProcess.Weak.SkorokhodHalfLineStoppingTightness` (and, under an additional bound on
`sup_{t ≤ T} ‖X(t)‖`, in `EmpiricalProcess.Weak.SkorokhodHalfLineStoppingCriteria`).
Corollary 1.14.20 and Example 1.14.21 are in `EmpiricalProcess.Weak.SkorokhodHalfLineConditional`;
Theorem 1.14.22, the display (1.14.23) and Problem 1.14.26 in
`EmpiricalProcess.Weak.SkorokhodIncrementBound`; Lemma 1.14.12 (iv) in the book's form,
Problems 1.14.12, 1.14.13 (i), 1.14.16 and 1.14.20 (for `D[0, ∞)`) and a counterexample to
Theorem 1.14.25 in `EmpiricalProcess.Weak.SkorokhodHalfLineCounterexamples`; Theorem 1.14.25 in
corrected form in `EmpiricalProcess.Weak.SkorokhodCounting`. Lenglart's inequality and the
predictable quadratic variation in discrete time are in `EmpiricalProcess.Weak.SkorokhodLenglart`;
Theorem 1.14.27 and Example 1.14.28 (first assertion, corrected) for step martingales in
`EmpiricalProcess.Weak.SkorokhodMartingale`, for continuous-time martingales in
`EmpiricalProcess.Weak.SkorokhodMartingaleJumps`; the second assertion of Example 1.14.28
(corrected) in `EmpiricalProcess.Weak.SkorokhodMartingaleGaussian`, given the martingale central
limit theorem, which is proved in `EmpiricalProcess.Weak.SkorokhodMartingaleFidiCLT`;
Theorem 1.14.29 in decomposition form in `EmpiricalProcess.Weak.SkorokhodSemimartingale`. Not
formalized: Examples 1.14.24, 1.14.26, and the remaining problems.
Aldous's condition (1.14.11) is in `EmpiricalProcess.Weak.SkorokhodAldousCondition`.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal

section Spacing

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The counting inequality in the proof of **Lemma 1.14.10** (p. 92), deterministic form: for
a nondecreasing sequence with `S₀ ≥ 0`, `kδ − S_k ≤ δ · #{i < k : S_{i+1} − S_i < δ}`. The book
writes `kδ ≤ δ ∑ 1{S_i − S_{i−1} < δ} + ∑ (S_i − S_{i−1})`; no sign condition on `δ` is
needed. -/
theorem mul_sub_le_sum_ite_spacing {S : ℕ → ℝ} (hS0 : 0 ≤ S 0)
    (hmono : ∀ i, S i ≤ S (i + 1)) (k : ℕ) (δ : ℝ) :
    k * δ - S k ≤ ∑ i ∈ Finset.range k, if S (i + 1) - S i < δ then δ else 0 := by
  have hterm : ∀ i, δ ≤ (if S (i + 1) - S i < δ then δ else 0) + (S (i + 1) - S i) := by
    intro i
    split_ifs with h
    · linarith [hmono i]
    · linarith [not_lt.1 h]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range k) => hterm i
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => S i), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  linarith

/-- **Lemma 1.14.10** (p. 92), general inequality: for measurable `S₀ ≥ 0` nondecreasing in `i`,
a measurable event `A`, any level `T` and any real `δ`,
`(kδ − T)⁺ P(S_k < T, A) ≤ δ ∑_{i<k} P(S_{i+1} − S_i < δ, S_k < T, A)`.
The book's proof: integrate the counting inequality over `{S_k < T} ∩ A`. -/
theorem ofReal_mul_measure_le_sum_spacing {S : ℕ → Ω → ℝ} (hSm : ∀ i, Measurable (S i))
    (hS0 : ∀ ω, 0 ≤ S 0 ω) (hmono : ∀ i ω, S i ω ≤ S (i + 1) ω) {A : Set Ω}
    (hA : MeasurableSet A) (k : ℕ) {δ T : ℝ} :
    ENNReal.ofReal (k * δ - T) * μ ({ω | S k ω < T} ∩ A) ≤
      ENNReal.ofReal δ * ∑ i ∈ Finset.range k,
        μ ({ω | S (i + 1) ω - S i ω < δ} ∩ ({ω | S k ω < T} ∩ A)) := by
  rcases lt_or_ge δ 0 with hδ | hδ
  · -- for `δ < 0` the left side vanishes: either `T ≤ 0 ≤ S₀ ≤ S_k`, or `kδ − T < 0`
    have hle : ENNReal.ofReal (k * δ - T) * μ ({ω | S k ω < T} ∩ A) = 0 := by
      rcases le_or_gt T 0 with hT | hT
      · have hS : ∀ ω, S 0 ω ≤ S k ω := fun ω =>
          monotone_nat_of_le_succ (fun i => hmono i ω) (Nat.zero_le k)
        have : {ω | S k ω < T} ∩ A = ∅ := by
          ext ω
          simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro h; linarith [hS ω, hS0 ω]
        rw [this, measure_empty, mul_zero]
      · have hk : (k : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hδ.le
        rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    rw [hle]; exact bot_le
  set B : Set Ω := {ω | S k ω < T} ∩ A with hB
  have hBm : MeasurableSet B := (measurableSet_lt (hSm k) measurable_const).inter hA
  have hCm : ∀ i, MeasurableSet ({ω | S (i + 1) ω - S i ω < δ} ∩ B) := fun i =>
    (measurableSet_lt ((hSm (i + 1)).sub (hSm i)) measurable_const).inter hBm
  have hpt : ∀ ω, B.indicator (fun _ => ENNReal.ofReal (k * δ - T)) ω ≤
      ∑ i ∈ Finset.range k, ({ω | S (i + 1) ω - S i ω < δ} ∩ B).indicator
        (fun _ => ENNReal.ofReal δ) ω := by
    intro ω
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω]
      have hreal := mul_sub_le_sum_ite_spacing (S := fun i => S i ω) (hS0 ω) (fun i => hmono i ω)
        k δ
      have hω1 : S k ω < T := hω.1
      have hT : k * δ - T ≤ k * δ - S k ω := by linarith
      calc ENNReal.ofReal (k * δ - T)
          ≤ ENNReal.ofReal (∑ i ∈ Finset.range k,
              if S (i + 1) ω - S i ω < δ then δ else 0) :=
            ENNReal.ofReal_le_ofReal (hT.trans hreal)
        _ = ∑ i ∈ Finset.range k, ENNReal.ofReal
              (if S (i + 1) ω - S i ω < δ then δ else 0) :=
            ENNReal.ofReal_sum_of_nonneg fun i _ => by split_ifs <;> simp [hδ]
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : S (i + 1) ω - S i ω < δ
            · simp only [hi, ↓reduceIte]
              rw [indicator_of_mem
                (show ω ∈ {ω | S (i + 1) ω - S i ω < δ} ∩ B from ⟨hi, hω⟩)]
            · simp only [hi, ↓reduceIte]
              rw [indicator_of_notMem
                (show ω ∉ {ω | S (i + 1) ω - S i ω < δ} ∩ B from fun h => hi h.1),
                ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hω]; exact bot_le
  calc ENNReal.ofReal (k * δ - T) * μ B
      = ∫⁻ ω, B.indicator (fun _ => ENNReal.ofReal (k * δ - T)) ω ∂μ :=
        (lintegral_indicator_const hBm _).symm
    _ ≤ ∫⁻ ω, ∑ i ∈ Finset.range k, ({ω | S (i + 1) ω - S i ω < δ} ∩ B).indicator
          (fun _ => ENNReal.ofReal δ) ω ∂μ := lintegral_mono hpt
    _ = ∑ i ∈ Finset.range k, ENNReal.ofReal δ * μ ({ω | S (i + 1) ω - S i ω < δ} ∩ B) := by
        rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (hCm i)]
        exact Finset.sum_congr rfl fun i _ => lintegral_indicator_const (hCm i) _
    _ = _ := by rw [Finset.mul_sum]

/-- **Lemma 1.14.10** (p. 92): if `δ ≥ 0` and `kδ ≥ 2T`, then
`P(S_k < T, A) ≤ 2 max_{i<k} P(S_{i+1} − S_i < δ, S_k < T, A)`. The book's statement is the
case `T = 1` (with `δ > 0`). If `T ≤ 0` (for instance `k = 0` or `δ = 0`), the left side
vanishes since `S_k ≥ S₀ ≥ 0`. -/
theorem measure_lt_le_two_mul_iSup_spacing {S : ℕ → Ω → ℝ} (hSm : ∀ i, Measurable (S i))
    (hS0 : ∀ ω, 0 ≤ S 0 ω) (hmono : ∀ i ω, S i ω ≤ S (i + 1) ω) {A : Set Ω}
    (hA : MeasurableSet A) {k : ℕ} {δ T : ℝ} (hδ : 0 ≤ δ) (hkδ : 2 * T ≤ k * δ) :
    μ ({ω | S k ω < T} ∩ A) ≤
      2 * ⨆ i ∈ Finset.range k, μ ({ω | S (i + 1) ω - S i ω < δ} ∩ ({ω | S k ω < T} ∩ A)) := by
  set M := ⨆ i ∈ Finset.range k, μ ({ω | S (i + 1) ω - S i ω < δ} ∩ ({ω | S k ω < T} ∩ A))
  rcases le_or_gt T 0 with hT | hT
  · have hS : ∀ ω, S 0 ω ≤ S k ω := fun ω =>
      monotone_nat_of_le_succ (fun i => hmono i ω) (Nat.zero_le k)
    have : {ω | S k ω < T} ∩ A = ∅ := by
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h; linarith [hS0 ω, hS ω]
    simp [this]
  have hkδ0 : 0 < (k : ℝ) * δ := by linarith
  have hmain := ofReal_mul_measure_le_sum_spacing μ hSm hS0 hmono hA k (δ := δ) (T := T)
  have hsum : ∑ i ∈ Finset.range k,
      μ ({ω | S (i + 1) ω - S i ω < δ} ∩ ({ω | S k ω < T} ∩ A)) ≤ k * M := by
    have := Finset.sum_le_card_nsmul (Finset.range k)
      (fun i => μ ({ω | S (i + 1) ω - S i ω < δ} ∩ ({ω | S k ω < T} ∩ A))) M
      fun i hi => le_iSup₂ (f := fun i (_ : i ∈ Finset.range k) =>
        μ ({ω | S (i + 1) ω - S i ω < δ} ∩ ({ω | S k ω < T} ∩ A))) i hi
    simpa [nsmul_eq_mul] using this
  set c : ℝ≥0∞ := ENNReal.ofReal (k * δ / 2) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hle1 : c ≤ ENNReal.ofReal (k * δ - T) := ENNReal.ofReal_le_ofReal (by linarith)
  have heq : ENNReal.ofReal δ * (k * M) = c * (2 * M) := by
    rw [hc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hδ]
    congr 2
    ring
  have : c * μ ({ω | S k ω < T} ∩ A) ≤ c * (2 * M) :=
    calc c * μ ({ω | S k ω < T} ∩ A) ≤ ENNReal.ofReal (k * δ - T) * μ ({ω | S k ω < T} ∩ A) :=
          by gcongr
      _ ≤ ENNReal.ofReal δ * ∑ i ∈ Finset.range k,
            μ ({ω | S (i + 1) ω - S i ω < δ} ∩ ({ω | S k ω < T} ∩ A)) := hmain
      _ ≤ ENNReal.ofReal δ * (k * M) := by gcongr
      _ = c * (2 * M) := heq
  calc μ ({ω | S k ω < T} ∩ A) = c⁻¹ * (c * μ ({ω | S k ω < T} ∩ A)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    _ ≤ c⁻¹ * (c * (2 * M)) := by gcongr
    _ = 2 * M := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

end Spacing

section RandomTimes

variable {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E] (μ : Measure Ω) [SFinite μ]

/-- **Lemma 1.14.9** (p. 91), general form: for random times `σ ≤ τ ≤ σ + δ`, `δ > 0`, a
measurable event `A`, and a process `X` for which the two shifted-increment sets are
measurable in `ℝ × Ω`,
`P(d(X(τ), X(σ)) ≥ ε, A) ≤ 2 (sup_{0≤s≤2δ} P(d(X(σ+s), X(σ)) ≥ ε/2, A)
  + sup_{0≤s≤2δ} P(d(X(τ+s), X(τ)) ≥ ε/2, A))`.
The book's proof: average the triangle inequality over `s ∈ [δ, 2δ]`, shift the second term by
`τ − σ`, and exchange the integrals. The book's bound `4 max_{ρ ∈ {σ, τ}}` follows
(`measure_dist_ge_le_four_mul_max`). -/
theorem measure_dist_ge_le_two_mul_iSup_add_iSup (X : ℝ → Ω → E) (σ τ : Ω → ℝ) {δ ε : ℝ}
    (hδ : 0 < δ) (hστ : ∀ ω, σ ω ≤ τ ω) (hτσ : ∀ ω, τ ω ≤ σ ω + δ) {A : Set Ω}
    (hA : MeasurableSet A)
    (hσm : MeasurableSet {p : ℝ × Ω | ε / 2 ≤ dist (X (σ p.2 + p.1) p.2) (X (σ p.2) p.2)})
    (hτm : MeasurableSet {p : ℝ × Ω | ε / 2 ≤ dist (X (τ p.2 + p.1) p.2) (X (τ p.2) p.2)}) :
    μ ({ω | ε ≤ dist (X (τ ω) ω) (X (σ ω) ω)} ∩ A) ≤
      2 * ((⨆ s ∈ Icc 0 (2 * δ), μ ({ω | ε / 2 ≤ dist (X (σ ω + s) ω) (X (σ ω) ω)} ∩ A)) +
        ⨆ s ∈ Icc 0 (2 * δ), μ ({ω | ε / 2 ≤ dist (X (τ ω + s) ω) (X (τ ω) ω)} ∩ A)) := by
  set I : Set ℝ := Icc 0 (2 * δ) with hI
  let P : (Ω → ℝ) → Set (ℝ × Ω) := fun ρ =>
    {p | ε / 2 ≤ dist (X (ρ p.2 + p.1) p.2) (X (ρ p.2) p.2)} ∩ (univ ×ˢ A)
  have hPm : ∀ ρ : Ω → ℝ,
      MeasurableSet {p : ℝ × Ω | ε / 2 ≤ dist (X (ρ p.2 + p.1) p.2) (X (ρ p.2) p.2)} →
        MeasurableSet (P ρ) := fun ρ h => h.inter (MeasurableSet.univ.prod hA)
  let G : (Ω → ℝ) → ℝ × Ω → ℝ≥0∞ := fun ρ => (P ρ).indicator 1
  let F : (Ω → ℝ) → Ω → ℝ≥0∞ := fun ρ ω => ∫⁻ s in I, G ρ (s, ω)
  let M : (Ω → ℝ) → ℝ≥0∞ := fun ρ =>
    ⨆ s ∈ I, μ ({ω | ε / 2 ≤ dist (X (ρ ω + s) ω) (X (ρ ω) ω)} ∩ A)
  have hFm : ∀ ρ, MeasurableSet (P ρ) → Measurable (F ρ) := fun ρ h =>
    (measurable_one.indicator h).lintegral_prod_left'
  have hFint : ∀ ρ, MeasurableSet (P ρ) →
      ∫⁻ ω, F ρ ω ∂μ ≤ M ρ * ENNReal.ofReal (2 * δ) := by
    intro ρ h
    have hswap : ∫⁻ ω, F ρ ω ∂μ = ∫⁻ s in I, ∫⁻ ω, G ρ (s, ω) ∂μ :=
      lintegral_lintegral_swap ((measurable_one.indicator h).comp measurable_swap).aemeasurable
    rw [hswap]
    calc ∫⁻ s in I, ∫⁻ ω, G ρ (s, ω) ∂μ ≤ ∫⁻ _ in I, M ρ :=
          setLIntegral_mono measurable_const fun s hs => by
            have hsec : MeasurableSet {ω | (s, ω) ∈ P ρ} := measurable_prodMk_left h
            have e : (fun ω => G ρ (s, ω)) = {ω | (s, ω) ∈ P ρ}.indicator 1 := by
              funext ω
              by_cases hω : (s, ω) ∈ P ρ
              · simp only [G, indicator_of_mem hω, indicator_of_mem (show ω ∈ {ω | (s, ω) ∈ P ρ}
                  from hω), Pi.one_apply]
              · simp only [G, indicator_of_notMem hω, indicator_of_notMem
                  (show ω ∉ {ω | (s, ω) ∈ P ρ} from hω)]
            rw [e, lintegral_indicator_one hsec]
            have e2 : {ω | (s, ω) ∈ P ρ} =
                {ω | ε / 2 ≤ dist (X (ρ ω + s) ω) (X (ρ ω) ω)} ∩ A := by
              ext ω; simp [P]
            rw [e2]
            exact le_iSup₂ (f := fun s (_ : s ∈ I) =>
              μ ({ω | ε / 2 ≤ dist (X (ρ ω + s) ω) (X (ρ ω) ω)} ∩ A)) s hs
      _ = M ρ * ENNReal.ofReal (2 * δ) := by
          rw [setLIntegral_const, hI, Real.volume_Icc, sub_zero]
  have hpt : ∀ ω, ω ∈ {ω | ε ≤ dist (X (τ ω) ω) (X (σ ω) ω)} ∩ A →
      ENNReal.ofReal δ ≤ F σ ω + F τ ω := by
    rintro ω ⟨hS, hωA⟩
    have hS' : ε ≤ dist (X (τ ω) ω) (X (σ ω) ω) := hS
    set c := τ ω - σ ω with hc
    have hc0 : 0 ≤ c := by linarith [hστ ω]
    have hcδ : c ≤ δ := by linarith [hτσ ω]
    let H : ℝ → ℝ≥0∞ := fun s => G τ (s - c, ω)
    have h1 : ∀ s, (1 : ℝ≥0∞) ≤ G σ (s, ω) + H s := by
      intro s
      have hσs : σ ω + s = τ ω + (s - c) := by rw [hc]; ring
      by_cases ha : ε / 2 ≤ dist (X (σ ω + s) ω) (X (σ ω) ω)
      · have : G σ (s, ω) = 1 :=
          indicator_of_mem (show (s, ω) ∈ P σ from ⟨ha, mem_univ _, hωA⟩) _
        rw [this]; exact le_self_add
      · have hb : ε / 2 ≤ dist (X (τ ω + (s - c)) ω) (X (τ ω) ω) := by
          rw [← hσs]
          have h3 := dist_triangle (X (τ ω) ω) (X (σ ω + s) ω) (X (σ ω) ω)
          have h4 := dist_comm (X (τ ω) ω) (X (σ ω + s) ω)
          linarith [not_le.1 ha]
        have : H s = 1 :=
          indicator_of_mem (show (s - c, ω) ∈ P τ from ⟨hb, mem_univ _, hωA⟩) _
        rw [this]; exact le_add_self
    have hGσm : Measurable fun s => G σ (s, ω) :=
      (measurable_one.indicator (hPm σ hσm)).comp measurable_prodMk_right
    have hH : ∫⁻ s in Icc δ (2 * δ), H s ≤ F τ ω := by
      change _ ≤ ∫⁻ s in I, G τ (s, ω)
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
        ← lintegral_add_right_eq_self (fun s => (Icc δ (2 * δ)).indicator H s) c]
      refine lintegral_mono fun s => ?_
      by_cases hs : s + c ∈ Icc δ (2 * δ)
      · rw [indicator_of_mem hs, indicator_of_mem
          (show s ∈ I from ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
        simp only [H, add_sub_cancel_right]
        exact le_rfl
      · rw [indicator_of_notMem hs]; exact bot_le
    calc ENNReal.ofReal δ = ∫⁻ _ in Icc δ (2 * δ), 1 := by
          rw [setLIntegral_const, Real.volume_Icc, one_mul]; congr 1; ring
      _ ≤ ∫⁻ s in Icc δ (2 * δ), (G σ (s, ω) + H s) := lintegral_mono h1
      _ = (∫⁻ s in Icc δ (2 * δ), G σ (s, ω)) + ∫⁻ s in Icc δ (2 * δ), H s :=
          lintegral_add_left (μ := volume.restrict (Icc δ (2 * δ))) hGσm H
      _ ≤ (∫⁻ s in I, G σ (s, ω)) + F τ ω :=
          add_le_add (lintegral_mono_set (Icc_subset_Icc_left hδ.le)) hH
      _ = F σ ω + F τ ω := rfl
  have hFσ := hFm σ (hPm σ hσm)
  have hFτ := hFm τ (hPm τ hτm)
  have hmark := mul_meas_ge_le_lintegral (μ := μ) (hFσ.add hFτ) (ENNReal.ofReal δ)
  simp only [Pi.add_apply] at hmark
  rw [lintegral_add_left hFσ] at hmark
  have h2δ : ENNReal.ofReal (2 * δ) = 2 * ENNReal.ofReal δ := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have key : ENNReal.ofReal δ * μ ({ω | ε ≤ dist (X (τ ω) ω) (X (σ ω) ω)} ∩ A) ≤
      ENNReal.ofReal δ * (2 * (M σ + M τ)) :=
    calc _ ≤ ENNReal.ofReal δ * μ {ω | ENNReal.ofReal δ ≤ F σ ω + F τ ω} :=
          by gcongr; exact fun ω h => hpt ω h
      _ ≤ ∫⁻ ω, F σ ω ∂μ + ∫⁻ ω, F τ ω ∂μ := hmark
      _ ≤ M σ * ENNReal.ofReal (2 * δ) + M τ * ENNReal.ofReal (2 * δ) :=
          add_le_add (hFint σ (hPm σ hσm)) (hFint τ (hPm τ hτm))
      _ = ENNReal.ofReal δ * (2 * (M σ + M τ)) := by rw [h2δ]; ring
  have h0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  calc μ ({ω | ε ≤ dist (X (τ ω) ω) (X (σ ω) ω)} ∩ A)
      = (ENNReal.ofReal δ)⁻¹ * (ENNReal.ofReal δ *
          μ ({ω | ε ≤ dist (X (τ ω) ω) (X (σ ω) ω)} ∩ A)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal δ)⁻¹ * (ENNReal.ofReal δ * (2 * (M σ + M τ))) := by gcongr
    _ = 2 * (M σ + M τ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]

end RandomTimes

/-- The measurability hypothesis of `measure_dist_ge_le_two_mul_iSup_add_iSup` holds for a
jointly measurable process `(t, ω) ↦ X t ω` (for instance a progressively measurable one, such
as a process with cadlag paths, p. 88) and a measurable random time `ρ`, when `E` is second
countable. -/
theorem measurableSet_dist_shift_ge {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {X : ℝ → Ω → E} (hX : Measurable (Function.uncurry X)) {ρ : Ω → ℝ} (hρ : Measurable ρ)
    (r : ℝ) :
    MeasurableSet {p : ℝ × Ω | r ≤ dist (X (ρ p.2 + p.1) p.2) (X (ρ p.2) p.2)} := by
  have h1 : Measurable fun p : ℝ × Ω => X (ρ p.2 + p.1) p.2 :=
    hX.comp (((hρ.comp measurable_snd).add measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun p : ℝ × Ω => X (ρ p.2) p.2 :=
    hX.comp ((hρ.comp measurable_snd).prodMk measurable_snd)
  exact measurableSet_le measurable_const (h1.dist h2)

/-- **Lemma 1.14.9** (p. 91), the book's form: for a jointly measurable process, measurable
random times `σ ≤ τ ≤ σ + δ` and a measurable event `A`,
`P(d(X(τ), X(σ)) ≥ ε, A) ≤ 4 max_{ρ ∈ {σ, τ}} sup_{0≤s≤2δ} P(d(X(ρ+s), X(ρ)) ≥ ε/2, A)`. -/
theorem measure_dist_ge_le_four_mul_max {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (μ : Measure Ω) [SFinite μ] {X : ℝ → Ω → E} (hX : Measurable (Function.uncurry X))
    {σ τ : Ω → ℝ} (hσ : Measurable σ) (hτ : Measurable τ) {δ ε : ℝ} (hδ : 0 < δ)
    (hστ : ∀ ω, σ ω ≤ τ ω) (hτσ : ∀ ω, τ ω ≤ σ ω + δ) {A : Set Ω} (hA : MeasurableSet A) :
    μ ({ω | ε ≤ dist (X (τ ω) ω) (X (σ ω) ω)} ∩ A) ≤
      4 * max (⨆ s ∈ Icc 0 (2 * δ), μ ({ω | ε / 2 ≤ dist (X (σ ω + s) ω) (X (σ ω) ω)} ∩ A))
        (⨆ s ∈ Icc 0 (2 * δ), μ ({ω | ε / 2 ≤ dist (X (τ ω + s) ω) (X (τ ω) ω)} ∩ A)) := by
  refine (measure_dist_ge_le_two_mul_iSup_add_iSup μ X σ τ hδ hστ hτσ hA
    (measurableSet_dist_shift_ge hX hσ _) (measurableSet_dist_shift_ge hX hτ _)).trans ?_
  set a := ⨆ s ∈ Icc 0 (2 * δ), μ ({ω | ε / 2 ≤ dist (X (σ ω + s) ω) (X (σ ω) ω)} ∩ A)
  set b := ⨆ s ∈ Icc 0 (2 * δ), μ ({ω | ε / 2 ≤ dist (X (τ ω + s) ω) (X (τ ω) ω)} ∩ A)
  calc 2 * (a + b) ≤ 2 * (max a b + max a b) := by
        gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = 4 * max a b := by ring



end EmpiricalProcess
