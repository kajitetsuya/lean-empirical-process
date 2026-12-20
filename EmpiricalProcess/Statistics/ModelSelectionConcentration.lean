/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ModelSelection
import EmpiricalProcess.Probability.BoundedDifference
import EmpiricalProcess.Probability.Talagrand

/-!
# Model selection with the concentration inequalities of §2.15

van der Vaart and Wellner (2023), §3.5 (printed pp. 476–486), combined with §2.15
(printed pp. 364–374).

`EmpiricalProcess.Statistics.ModelSelection` uses two statements from §2.15 as hypotheses:
`TalagrandSimplifiedBound P n` (Lemma 2.15.10) and `BoundedDifferenceSupBound P n` (the one-sided
Theorem 2.15.1, for every class, with outer expectations). This file connects them with
`EmpiricalProcess.Probability.BoundedDifference` and `EmpiricalProcess.Probability.Talagrand`.

## Main results

* `talagrandSimplifiedBound_of_bousquetBound`: Lemma 2.15.10 (`TalagrandSimplifiedBound`) follows
  from Theorem 2.15.5 (the hypothesis `BousquetBound`).
* `boundedDifferenceSupBound_countable`: `BoundedDifferenceSupBound` restricted to countable
  classes, proved outright (McDiarmid's inequality).
* `srm_conc_countable`, `structural_risk_minimization_countable`: the concentration step and
  **Theorem 3.5.11** (p. 483) for countable models with no concentration hypothesis.
* `oracle_inequality_excessRisk_of_bousquetBound`: **Theorem 3.5.4** (p. 479) in the book's form
  with `BousquetBound` in place of `TalagrandSimplifiedBound`.

## Elsewhere

`BoundedDifferenceSupBound` for every class (through Problem 2.15.1) is
`EmpiricalProcess.BoundedDifferenceOuter.boundedDifferenceSupBound`. Theorem 2.15.5 is proved in
`EmpiricalProcess.Probability.TalagrandProof` (`bousquetBound`), so the hypothesis
`BousquetBound` of the results here is always satisfied.
-/

namespace EmpiricalProcess.ModelSelectionConcentration

open MeasureTheory Set Real
open EmpiricalProcess.ModelSelection
open scoped ENNReal

variable {Θ K : Type*}

section Bridges

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

/-- **Lemma 2.15.10** (p. 368) from **Theorem 2.15.5** (p. 366): `BousquetBound P n` implies the
hypothesis `TalagrandSimplifiedBound P n` of the model-selection theorems. -/
theorem talagrandSimplifiedBound_of_bousquetBound (hB : Talagrand.BousquetBound P n) :
    TalagrandSimplifiedBound P n :=
  fun F M σ t hF hm hM hσ ht hFM hF2 =>
    Talagrand.talagrand_simplified hB F M σ t hF hm hM hσ ht hFM hF2

omit [IsProbabilityMeasure P] in
/-- `𝔾ₙ(−f) = −𝔾ₙ f`. -/
theorem empProc_neg' (f : 𝒳 → ℝ) (y : Fin n → 𝒳) :
    empProc P (fun x => -f x) y = -empProc P f y := by
  simp only [empProc, integral_neg]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Theorem 2.15.1** (p. 365), one-sided, for countable classes, in the exact form of the
hypothesis `BoundedDifferenceSupBound P n` (whose quantifier ranges over all classes): for every
countable class `F` of measurable functions with `f x − f x' ≤ c` and every `t ≥ 0`,
`Pⁿ(sup_F 𝔾ₙ f > E* sup_F 𝔾ₙ f + ct) ≤ e^{−2t²}`. -/
theorem boundedDifferenceSupBound_countable (F : Set (𝒳 → ℝ)) (c t : ℝ) (hF : F.Countable)
    (hm : ∀ f ∈ F, Measurable f) (hc : 0 ≤ c) (hr : ∀ f ∈ F, ∀ x x', f x - f x' ≤ c)
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | outerExp (Measure.pi fun _ : Fin n => P)
          (fun y' => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y') + c * t <
        ⨆ g : F, empProc P (g : 𝒳 → ℝ) y} ≤ ENNReal.ofReal (exp (-2 * t ^ 2)) := by
  have : Countable F := hF.to_subtype
  have habs : ∀ g : F, ∀ y : Fin n → 𝒳, |empProc P (g : 𝒳 → ℝ) y| ≤ √n * c := fun g y =>
    BoundedDifference.abs_empProc_le (hm g g.2) (hr g g.2) y
  have hbd : IsBoundedMap fun y : Fin n → 𝒳 => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y := by
    refine ⟨√n * c, fun y => ?_⟩
    show |⨆ g : F, empProc P (g : 𝒳 → ℝ) y| ≤ √n * c
    rcases isEmpty_or_nonempty F with hF0 | ⟨⟨g₀⟩⟩
    · rw [Real.iSup_of_isEmpty]; simp; positivity
    have : Nonempty F := ⟨g₀⟩
    have hbdd : BddAbove (range fun g : F => empProc P (g : 𝒳 → ℝ) y) :=
      ⟨√n * c, by rintro _ ⟨g, rfl⟩; exact (abs_le.1 (habs g y)).2⟩
    exact abs_le.2 ⟨(abs_le.1 (habs g₀ y)).1.trans (le_ciSup hbdd g₀),
      ciSup_le fun g => (abs_le.1 (habs g y)).2⟩
  have hmeas : Measurable fun y : Fin n → 𝒳 => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y :=
    Measurable.iSup fun g => by
      unfold empProc
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
        ((hm g g.2).comp (measurable_pi_apply i)).sub measurable_const)
  rw [outerExp_eq_integral hbd hmeas]
  exact BoundedDifference.measure_integral_iSup_empProc_add_lt_le hF hm hc hr ht

end Bridges

section SRM

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

/-- The concentration step of **Theorem 3.5.11** (p. 483) for a countable model `S`, with no
hypothesis: for `|m_θ| ≤ B` on `S`, with probability at least `1 − e^{−x−ξ}`,
`−𝔾ₙ m_θ ≤ E* sup_S 𝔾ₙ(−m_θ) + B√(2x + 2ξ)` for all `θ ∈ S` (cf. `srm_conc_of_boundedDifference`,
which assumes `BoundedDifferenceSupBound`). -/
theorem srm_conc_countable (S : Set Θ) (hS : S.Countable) {m : Θ → 𝒳 → ℝ}
    (hm : ∀ θ ∈ S, Measurable (m θ)) {B : ℝ} (hB : 0 ≤ B)
    (hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ B) {x ξ : ℝ} (hxξ : 0 ≤ x + ξ) :
    (Measure.pi fun _ : Fin n => P) {y | ∃ θ ∈ S,
      negContrastSupMean P n S m + B * √(2 * x + 2 * ξ) < -empProc P (m θ) y} ≤
      ENNReal.ofReal (exp (-(x + ξ))) := by
  have ht : 0 ≤ √((x + ξ) / 2) := Real.sqrt_nonneg _
  have hrange : ∀ f ∈ (fun θ z => -m θ z) '' S, ∀ z z', f z - f z' ≤ 2 * B := by
    rintro f ⟨θ, hθ, rfl⟩ z z'
    have := abs_le.1 (hmB θ hθ z); have := abs_le.1 (hmB θ hθ z')
    simp only; linarith
  have h := boundedDifferenceSupBound_countable (P := P) (n := n) ((fun θ z => -m θ z) '' S)
    (2 * B) (√((x + ξ) / 2)) (hS.image _)
    (by rintro f ⟨θ, hθ, rfl⟩; exact (hm θ hθ).neg) (by positivity) hrange ht
  have e1 : 2 * B * √((x + ξ) / 2) = B * √(2 * x + 2 * ξ) := by
    rw [show 2 * x + 2 * ξ = 2 ^ 2 * ((x + ξ) / 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    ring
  have e2 : -2 * √((x + ξ) / 2) ^ 2 = -(x + ξ) := by
    rw [Real.sq_sqrt (by positivity)]; ring
  rw [e1, e2] at h
  refine le_trans (measure_mono fun y hy => ?_) h
  obtain ⟨θ, hθ, hlt⟩ := hy
  simp only [mem_ofPred_eq]
  have hbdd : BddAbove (range fun g : ((fun θ z => -m θ z) '' S) =>
      empProc P (g : 𝒳 → ℝ) y) := by
    refine ⟨√n * (2 * B), ?_⟩
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨θ', hθ', rfl⟩ := hg
    exact (le_abs_self _).trans (BoundedDifference.abs_empProc_le (hm θ' hθ').neg
      (hrange _ ⟨θ', hθ', rfl⟩) y)
  have hle : empProc P (fun z => -m θ z) y ≤
      ⨆ g : ((fun θ z => -m θ z) '' S), empProc P (g : 𝒳 → ℝ) y :=
    le_ciSup (f := fun g : ((fun θ z => -m θ z) '' S) => empProc P (g : 𝒳 → ℝ) y) hbdd
      ⟨_, mem_image_of_mem _ hθ⟩
  rw [empProc_neg'] at hle
  exact lt_of_lt_of_le hlt hle

omit [IsProbabilityMeasure P] in
/-- `ℙₙ f = P f + 𝔾ₙ f / √n` (for `n ≥ 1`). -/
theorem mean_eq_integral_add_empProc (hn : 0 < n) (f : 𝒳 → ℝ) (y : Fin n → 𝒳) :
    (n : ℝ)⁻¹ * ∑ i, f (y i) = ∫ x, f x ∂P + empProc P f y / √n := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [empProc_eq_sqrt_mul P f y, mul_div_cancel_left₀ _ hs.ne']
  ring

/-- **Theorem 3.5.11** (p. 483) for countable models, with no concentration hypothesis: as
`structural_risk_minimization`, with `hΘc : ∀ k, (Θk k).Countable` in place of
`BoundedDifferenceSupBound P n`. -/
theorem structural_risk_minimization_countable [Countable K] (P : Measure 𝒳)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (Θk : K → Set Θ)
    (hΘc : ∀ k, (Θk k).Countable) (m : Θ → 𝒳 → ℝ) (hm : ∀ k, ∀ θ ∈ Θk k, Measurable (m θ))
    {B : ℝ} (hB : 0 ≤ B) (hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |m θ z| ≤ B)
    (J : (Fin n → 𝒳) → K → ℝ) (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K)
    (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i)) (J y) (ε y)
      (kh y) (θh y))
    {x : K → ℝ} (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1) {C : ℝ} (hC : 0 < C)
    (hpen : ∀ k ξ, 0 < ξ → (Measure.pi fun _ : Fin n => P)
      {y | √n * J y k < negContrastSupMean P n (Θk k) m + B * √(2 * x k) - C * √(2 * ξ)} ≤
      ENNReal.ofReal (exp (-(x k + ξ))))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (fun y => ENNReal.ofReal
      (∫ z, m (θh y) z ∂P - (∫ z, m θ z ∂P + J y k + ε y + empProc P (m θ) y / √n))) ≤
      ENNReal.ofReal (√(2 * π) * (B + C) / √n) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  refine srm_outerLIntegral Θk (fun θ => ∫ z, m θ z ∂P) (fun y θ => empProc P (m θ) y) hs J ε
    kh θh (fun y => (hsel y).congr fun k' θ' _ => mean_eq_integral_add_empProc hn (m θ') y) hx
    (fun k => negContrastSupMean P n (Θk k) m) hB (by linarith) (fun k ξ hξ => ?_) hpen hθ
  exact srm_conc_countable (Θk k) (hΘc k) (hm k) hB (hmB k)
    (by linarith [nonneg_of_tsum_exp_neg_le_one hx k])

end SRM

section Oracle

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace Θ] [Countable K]

/-- **Theorem 3.5.4** (p. 479) in the book's form, as `oracle_inequality_excessRisk`, with
Theorem 2.15.5 (`BousquetBound P n`) in place of Lemma 2.15.10 (`TalagrandSimplifiedBound P n`):
`E* P(m_θ̂ − m_θ*) ≤ 3 P(m_θ − m_θ*) + 4 J(k) + 12/n` for every `k` and `θ ∈ Θₖ`. -/
theorem oracle_inequality_excessRisk_of_bousquetBound (P : Measure 𝒳) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (hB : Talagrand.BousquetBound P n) (Θk : K → Set Θ)
    (hΘc : ∀ k, (Θk k).Countable)
    (m : Θ → 𝒳 → ℝ) (hm : ∀ k, ∀ θ ∈ Θk k, Measurable (m θ)) (θs : Θ) (θb : K → Θ)
    (hθb : ∀ k, θb k ∈ Θk k) (hproj : ∀ k, ∀ θ ∈ Θk k, dist (θb k) θs ≤ dist θ θs)
    (B C D δ x : K → ℝ) (φ : K → ℝ → ℝ) (hB0 : ∀ k, 0 ≤ B k) (hC0 : ∀ k, 0 < C k)
    (hδ0 : ∀ k, 0 < δ k)
    (hL2 : ∀ k k', ∀ θ ∈ Θk k, ∀ θ' ∈ Θk k', ∫ z, (m θ z - m θ' z) ^ 2 ∂P ≤ dist θ θ' ^ 2)
    (hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |m θ z| ≤ B k)
    (hCk : ∀ k, ∀ θ ∈ Θk k, dist θ θs ^ 2 ≤ C k * (∫ z, m θ z ∂P - ∫ z, m θs z ∂P))
    (hφ0 : ∀ k δ', δ k ≤ δ' → 0 ≤ φ k δ')
    (hφ : ∀ k δ' δ'', δ k ≤ δ' → δ' ≤ δ'' → φ k δ'' / δ'' ≤ φ k δ' / δ')
    (hmod : ∀ k δ', δ k ≤ δ' → ∫⁻ y, ⨆ θ ∈ Θk k ∩ {θ | dist θ (θb k) < δ'},
      ENNReal.ofReal (empProc P (fun z => m (θb k) z - m θ z) y)
        ∂(Measure.pi fun _ : Fin n => P) ≤ ENNReal.ofReal (φ k δ'))
    (hrate : ∀ k, φ k (δ k) ≤ D k * √n * δ k ^ 2)
    (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1)
    (hcoB : ∀ k k', x k * B k' ≤ max (x k * B k) (x k' * B k'))
    (hcoC : ∀ k k', x k * C k' ≤ max (x k * C k) (x k' * C k'))
    (J : K → ℝ)
    (hJ : ∀ k, 200000 * (δ k ^ 2 * (C k * D k ^ 2 + (C k)⁻¹) +
      (B k + C k) * (x k + logPos (B k + C k) + 1) / n) ≤ J k)
    (kh : (Fin n → 𝒳) → K) (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i)) J 0
      (kh y) (θh y))
    {k : K} {θc : Θ} (hθc : θc ∈ Θk k) :
    outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun y => ENNReal.ofReal (∫ z, m (θh y) z ∂P - ∫ z, m θs z ∂P)) ≤
      ENNReal.ofReal (3 * (∫ z, m θc z ∂P - ∫ z, m θs z ∂P) + 4 * J k + 12 / n) :=
  oracle_inequality_excessRisk P hn (talagrandSimplifiedBound_of_bousquetBound hB) Θk hΘc m hm
    θs θb hθb hproj B C D δ x φ hB0 hC0 hδ0 hL2 hmB hCk hφ0 hφ hmod hrate hx hcoB hcoC J hJ kh
    θh hsel hθc

end Oracle

end EmpiricalProcess.ModelSelectionConcentration
