/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SelectorProcess.Infinite

/-!
# Park and Pham (2024): Remark 3.2 for totally bounded classes

J. Park and H. T. Pham, *On a conjecture of Talagrand on selector processes and a consequence on
positive empirical processes*, Ann. of Math. (2) 199 (2024), 1293–1321. Notation (`empZ`,
`empSup`, `empSupSet`, `HasUniformNets`) is that of the companion files on this paper.

## Main results

* `symmetricSubsampleCover_hasUniformNets`: Remark 3.2 (pp. 1311–1312) for a class `F` of bounded
  measurable functions that is totally bounded for the everywhere-sup distance, for every `c > 0`
  and every `L > 8 (⌈128/c⌉ + 1) + 1` (the explicit constant of the finite-class form).
* `symmetricSubsampleCover_hasUniformNets_explicit`: the same with the explicit constant
  `L = 8 (⌈128/c⌉ + 1) + 2`.
* `exists_symmetricSubsampleCover_hasUniformNets`: for every `c > 0` there is one `L > 0`
  working uniformly in `T`, `ν`, `N` and `F`, the form in which the remark is stated.

As for Theorem 1.3 (remark on p. 1295, the extension to totally bounded classes), total
boundedness is taken in the everywhere-sup distance (`HasUniformNets`: finite `δ`-nets inside
`F` for every `δ > 0`), which is stronger than total boundedness in the paper's `L^∞(T)` with its
`ν`-essential-sup norm. Remark 3.2 itself is stated for the setting of Theorem 1.3; the paper does
not state the totally bounded form separately, and this file supplies it.

## Method

A finite `δ`-net `F' ⊆ F` with `δ = min((L - L₀) E, E/2)`, where `E = E sup_{f ∈ F} Z_f` and
`L₀ = 8 (⌈128/c⌉ + 1) + 1`, has `E' = E sup_{f ∈ F'} Z_f ∈ [E/2, E]`, and the event
`{sup_F Z_f ≥ L E}` lies in `{sup_{F'} Z_f ≥ L₀ E'}`. The finite-class form of Remark 3.2
(`symmetricSubsampleCover`) applied to `F'` gives the sets `V_k`; the probability bound on `V_k`
does not involve `F`. As in the finite-class form, `E > 0` is assumed (Remark 3.2 fails without
it) and the subsample length `k ≥ 1` is existential.
-/

open Finset MeasureTheory Filter

namespace EmpiricalProcess.SelectorProcess

open scoped NNReal ENNReal

/-- **Remark 3.2** of Park–Pham (2024, pp. 1311–1312) **for totally bounded classes**, for every
`c > 0` and every `L > 8 (⌈128/c⌉ + 1) + 1`. Let `ν` be a probability on a measurable space `T`,
`N ≥ 1`, and `F` a class of bounded measurable functions `T → ℝ≥0` that is totally bounded for
the everywhere-sup distance (`HasUniformNets F`; stronger than total boundedness for the
`ν`-essential sup), with `E = E sup_{f ∈ F} Z_f > 0`. There are measurable symmetric sets
`V_k ⊆ T^k` (invariant under permutations of coordinates) such that every sample
`(Y_1, …, Y_N)` in `{sup_{f ∈ F} Z_f ≥ L E}` has, for some `k ≥ 1`, a subsample
`(Y_{i_1}, …, Y_{i_k})` with `i_1 < ⋯ < i_k` in `V_k`, and
`P((Y_1, …, Y_k) ∈ V_k) ≤ (1/2) (c k / N)^k` for every `k` (`Y_j` i.i.d. `ν`).

`sup_{f ∈ F} Z_f` is measurable and bounded (`measurable_empSupSet`), so `E` is a genuine
expectation. The constant exceeds that of the finite-class form (`symmetricSubsampleCover`) by an
arbitrarily small amount. Readings as in the finite-class form: the subsample length `k` is
existential, and `E > 0` is assumed. -/
theorem symmetricSubsampleCover_hasUniformNets {c : ℝ} (hc : 0 < c) {L : ℝ}
    (hL : 8 * ((⌈128 / c⌉₊ + 1 : ℕ) : ℝ) + 1 < L) {T : Type} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) {F : Set (T → ℝ≥0)}
    (hF : ∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) (hnet : HasUniformNets F)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    ∃ V : (k : ℕ) → Set (Fin k → T),
      (∀ k, MeasurableSet (V k)) ∧
      (∀ k (σ : Equiv.Perm (Fin k)) (w : Fin k → T), (fun j => w (σ j)) ∈ V k ↔ w ∈ V k) ∧
      (∀ y : Fin N → T,
        L * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y →
          ∃ k, 0 < k ∧ ∃ ι : Fin k → Fin N, StrictMono ι ∧ (fun j => y (ι j)) ∈ V k) ∧
      ∀ k, (Measure.pi fun _ : Fin k => ν) (V k) ≤ ENNReal.ofReal (1 / 2 * (c * k / N) ^ k) := by
  set ν' := Measure.pi fun _ : Fin N => ν with hν'
  set E := ∫ y, empSupSet N F y ∂ν' with hEdef
  set L₀ : ℝ := 8 * ((⌈128 / c⌉₊ + 1 : ℕ) : ℝ) + 1 with hL₀
  have hL₀pos : 0 ≤ L₀ := by positivity
  obtain ⟨C, hC⟩ := hnet.exists_bound fun f hf => (hF f hf).2
  have hmeas : ∀ f ∈ F, Measurable f := fun f hf => (hF f hf).1
  set δ := min ((L - L₀) * E) (E / 2) with hδ
  have hδ0 : 0 < δ := lt_min (mul_pos (by linarith) hE) (by linarith)
  obtain ⟨F', hsub, hF'⟩ := hnet δ hδ0
  have hb := empSup_le_empSupSet_le hN hC hsub hδ0.le hF'
  have hint : Integrable (empSupSet N F) ν' := integrable_empSupSet hN hmeas hC hnet
  have hint' : Integrable (empSup N F') ν' :=
    Integrable.of_bound (measurable_empSup fun f hf => hmeas f (hsub hf)).aestronglyMeasurable C
      (Eventually.of_forall fun y => by
        have h0 : 0 ≤ empSup N F' y := NNReal.coe_nonneg _
        rw [Real.norm_of_nonneg h0]
        exact (hb y).1.trans (empSupSet_le hC y))
  set E' := ∫ y, empSup N F' y ∂ν' with hE'def
  have hE'le : E' ≤ E := integral_mono hint' hint fun y => (hb y).1
  have hE'ge : E - δ ≤ E' := by
    have hint2 : Integrable (fun y => empSupSet N F y - δ) ν' := hint.sub (integrable_const δ)
    have := integral_mono hint2 hint' fun y => by
      have := (hb y).2; simp only; linarith
    rw [integral_sub hint (integrable_const δ), integral_const] at this
    simpa using this
  have hE'pos : 0 < E' := by linarith [min_le_right ((L - L₀) * E) (E / 2)]
  obtain ⟨V, hVm, hVs, hVcov, hVp⟩ :=
    symmetricSubsampleCover hc ν hN (fun f hf => hF f (hsub hf)) hE'pos
  refine ⟨V, hVm, hVs, fun y hy => hVcov y ?_, hVp⟩
  have h1 := (hb y).2
  have h2 : δ ≤ (L - L₀) * E := min_le_left _ _
  have h3 : L₀ * E' ≤ L₀ * E := mul_le_mul_of_nonneg_left hE'le hL₀pos
  rw [← hL₀]
  nlinarith

/-- **Remark 3.2** of Park–Pham (2024, pp. 1311–1312) for totally bounded classes with the
explicit constant `L = 8 (⌈128/c⌉ + 1) + 2`; see `symmetricSubsampleCover_hasUniformNets` for the
setting and the readings. -/
theorem symmetricSubsampleCover_hasUniformNets_explicit {c : ℝ} (hc : 0 < c) {T : Type}
    [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N)
    {F : Set (T → ℝ≥0)} (hF : ∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C)
    (hnet : HasUniformNets F)
    (hE : 0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν)) :
    ∃ V : (k : ℕ) → Set (Fin k → T),
      (∀ k, MeasurableSet (V k)) ∧
      (∀ k (σ : Equiv.Perm (Fin k)) (w : Fin k → T), (fun j => w (σ j)) ∈ V k ↔ w ∈ V k) ∧
      (∀ y : Fin N → T,
        (8 * ((⌈128 / c⌉₊ + 1 : ℕ) : ℝ) + 2) *
            ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y →
          ∃ k, 0 < k ∧ ∃ ι : Fin k → Fin N, StrictMono ι ∧ (fun j => y (ι j)) ∈ V k) ∧
      ∀ k, (Measure.pi fun _ : Fin k => ν) (V k) ≤ ENNReal.ofReal (1 / 2 * (c * k / N) ^ k) :=
  symmetricSubsampleCover_hasUniformNets hc (by linarith) ν hN hF hnet hE

/-- **Remark 3.2** of Park–Pham (2024, pp. 1311–1312) for totally bounded classes, in the form of
the remark: for every `c > 0` there is `L > 0` with the property of
`symmetricSubsampleCover_hasUniformNets`, uniformly in `T`, `ν`, `N` and the class `F`. -/
theorem exists_symmetricSubsampleCover_hasUniformNets {c : ℝ} (hc : 0 < c) :
    ∃ L : ℝ, 0 < L ∧ ∀ (T : Type) [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
      (N : ℕ), 0 < N → ∀ F : Set (T → ℝ≥0),
      (∀ f ∈ F, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) → HasUniformNets F →
      0 < ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) →
      ∃ V : (k : ℕ) → Set (Fin k → T),
        (∀ k, MeasurableSet (V k)) ∧
        (∀ k (σ : Equiv.Perm (Fin k)) (w : Fin k → T), (fun j => w (σ j)) ∈ V k ↔ w ∈ V k) ∧
        (∀ y : Fin N → T,
          L * ∫ y, empSupSet N F y ∂(Measure.pi fun _ : Fin N => ν) ≤ empSupSet N F y →
            ∃ k, 0 < k ∧ ∃ ι : Fin k → Fin N, StrictMono ι ∧ (fun j => y (ι j)) ∈ V k) ∧
        ∀ k, (Measure.pi fun _ : Fin k => ν) (V k) ≤ ENNReal.ofReal (1 / 2 * (c * k / N) ^ k) :=
  ⟨8 * ((⌈128 / c⌉₊ + 1 : ℕ) : ℝ) + 2, by positivity,
    fun _ _ ν _ _ hN _ hF hnet hE => symmetricSubsampleCover_hasUniformNets_explicit hc ν hN hF
      hnet hE⟩

/-- Non-vacuity of `symmetricSubsampleCover_hasUniformNets_explicit` with `c = 1` (`L = 1034`):
for `T = Bool`, `ν = Bernoulli(1/4096)`, `N = 1` and the infinite class
`{(n / (n + 1)) 1_{true} : n ∈ ℕ}` (totally bounded for the uniform distance, supremum not
attained), the hypotheses hold and the large-supremum event contains the sample `(true)`, which
therefore has a subsample in some `V_k`. -/
theorem symmetricSubsampleCover_hasUniformNets_example :
    (∀ f ∈ ratioClass, Measurable f ∧ ∃ C : ℝ≥0, ∀ x, f x ≤ C) ∧ HasUniformNets ratioClass ∧
      0 < ∫ y, empSupSet 1 ratioClass y ∂(Measure.pi fun _ : Fin 1 => exBernMeasure) ∧
      (8 * ((⌈128 / (1 : ℝ)⌉₊ + 1 : ℕ) : ℝ) + 2) *
          ∫ y, empSupSet 1 ratioClass y ∂(Measure.pi fun _ : Fin 1 => exBernMeasure) ≤
        empSupSet 1 ratioClass (fun _ => true) := by
  obtain ⟨hF, hnet, hpos, hle⟩ := positiveEmpiricalCover_hasUniformNets_example
  refine ⟨hF, hnet, hpos, le_trans ?_ hle⟩
  have hc : ⌈(128 : ℝ) / 1⌉₊ = 128 := by
    rw [div_one]; exact_mod_cast Nat.ceil_natCast 128
  rw [hc]
  push_cast
  nlinarith

end EmpiricalProcess.SelectorProcess
