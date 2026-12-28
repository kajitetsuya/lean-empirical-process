/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.DoubleML.Example
import EmpiricalProcess.Donsker.GlivenkoCantelliUniformEntropy
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Double/debiased machine learning: the difference class from the entropy condition (3.12)

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

In the proof of Lemma 6.3 (Step 3, pp. C61–C62) the paper applies the maximal inequality
(Lemma 6.2) to the class
`𝓕₂ = {ψⱼ(·; θ, η̂₀) − ψⱼ(·; θ₀, η₀) : j ≤ d_θ, ‖θ − θ₀‖ ≤ τ_N}` with envelope
`F₂ = F_{1,η̂₀} + F_{1,η₀}`, and states that its entropy follows from the entropy condition
(3.12) of Assumption 3.4(b) on `𝓕_{1,η} = {ψⱼ(·; θ, η) : j ≤ d_θ, θ ∈ Θ}`. The library's
statements of Lemma 6.3 and Theorem 3.3 take the conditions on `𝓕₂` as a separate hypothesis
(`ScoreClassConditions` for the difference score). This file derives that hypothesis from the
conditions on `𝓕₁`.

## The argument

The function `ψⱼ(·; θ₀, η₀)` does not depend on `θ`, so the part of `𝓕₂` with index `j` is a
translate of a subset of `𝓕_{1,η̂₀}`. Translation does not change `L₂(Q)` distances, enlarging
the envelope only decreases packing numbers at the radius `ε ‖F₂‖_{Q,2}`, and `𝓕₂` is the union
of its `d` index parts. Hence if `𝓕₁` is VC-type with constants `(A, v)` (in the library's
packing form, `IsVCType`), then `𝓕₂` is VC-type with constants `(d^{1/v} A, v)` and envelope
`F₂` (`isVCType_scoreDiffClass`). The paper (Step 3, p. C62) instead bounds the entropy of
`𝓕₂ ⊆ 𝓕_{1,η̂₀} − 𝓕_{1,η₀}` by the argument of Andrews (1994b, proof of Theorem 3), which
gives exponent `2v` and constant `2a`; fixing `ψⱼ(·; θ₀, η₀)` for each `j` gives the sharper
`(d^{1/v} A, v)` and needs no result from Andrews.

## Main statements

* `lpPackingNumber_iUnion_le_sum`: packing numbers are subadditive over finite unions.
* `IsVCType.image_sub_const`: translating a subclass and enlarging the envelope preserves the
  VC-type constants.
* `IsVCType.iUnion_fin`: a union of `d` VC-type classes with constants `(A, v)` and a common
  envelope is VC-type with constants `(d^{1/v} A, v)`.
* `isVCType_scoreDiffClass`: **the entropy condition for `𝓕₂` derived from (3.12)**.
* `ScoreClassConditions.diffClass`: `ScoreClassConditions` for the difference score with
  envelope `F_{1,z} + F_{1,η₀}`, `‖F₂‖_{P,2} ≤ 2a`, `m_q` replaced by `2^q m_q`, derived from
  those for the score; the variance bound `σ₂` (the paper's `C r′_N`, Assumption 3.4(c)) and
  the pointwise separability of the difference class remain hypotheses here. Both are derived
  in `ScoreClassConditions.diffClass_of_rate`
  (`EmpiricalProcess.DoubleML.NonlinearRemainderRate`), from the definition of `r′_N`
  and the separability of the localized score class.
* Non-vacuity: `scoreClassConditions_diffClass_signLawPi` (the score `w − θ` on two-point data,
  with the conditions on `𝓕₁` from `scoreClassConditions_signLawPi_sub`).

## Deviations from the paper

* The paper's (3.12) bounds covering numbers by `(a/ε)^v` over all finitely discrete `Q`; the
  library's `IsVCType` bounds packing numbers over empirical measures (a covering bound `(a, v)`
  gives `(2a, v)` there). The derivation needs `A ≥ 1` (to cover samples on which `F₁`
  vanishes) and `v > 0`; the paper assumes `a > 1` and `v > 0`, so `A = 2a ≥ 1`.
* The constants for `𝓕₂` are `(d^{1/v} A, v)`, sharper than the paper's `(2a, 2v)` from
  Andrews (1994b); the factor `d^{1/v}` accounts for the union over the `d` coordinates.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open SupremumCoupling

section Packing

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Packing numbers are subadditive over finite unions:
`D(ε, ⋃ⱼ Tⱼ, L_r(Q)) ≤ ∑ⱼ D(ε, Tⱼ, L_r(Q))`. -/
theorem lpPackingNumber_iUnion_le_sum {ι : Type*} [Fintype ι] (r : ℝ≥0∞) (Q : Measure 𝒳)
    (ε : ℝ≥0∞) (T : ι → Set (𝒳 → ℝ)) :
    lpPackingNumber r Q ε (⋃ j, T j) ≤ ∑ j, lpPackingNumber r Q ε (T j) := by
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => ?_
  have hSU : S = ⋃ j, S ∩ T j := by
    rw [← inter_iUnion, inter_eq_left.2 hS]
  rw [hSU]
  refine (encard_iUnion_le_of_fintype _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact le_iSup_of_le (S ∩ T j) (le_iSup_of_le inter_subset_right
    (le_iSup_of_le (hsep.mono inter_subset_left) le_rfl))

/-- **Translation and a larger envelope preserve VC-type constants**: if `𝓕` is VC-type with
constants `(A, v)`, `A ≥ 1`, `v ≥ 0`, for a measurable envelope `F ≥ 0` of measurable
functions, `𝓖 ⊆ 𝓕`, and `G ≥ F` is measurable, then `{g − f₀ : g ∈ 𝓖}` is VC-type with the
same constants for the envelope `G`, for any fixed function `f₀`. -/
theorem _root_.EmpiricalProcess.SupremumCoupling.IsVCType.image_sub_const {𝓕 𝓖 : Set (𝒳 → ℝ)}
    {F G : 𝒳 → ℝ} {A v : ℝ} (h : IsVCType 𝓕 F A v) (h𝓖 : 𝓖 ⊆ 𝓕) (hA : 1 ≤ A) (hv : 0 ≤ v)
    (hm : ∀ f ∈ 𝓕, Measurable f) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hFG : ∀ x, F x ≤ G x) (hGm : Measurable G) (f₀ : 𝒳 → ℝ) :
    IsVCType ((fun f => f - f₀) '' 𝓖) G A v := by
  intro n y hy ε hε0 hε1
  set ρ : ℝ≥0∞ := ((ε * (eLpNorm G 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞)
  -- translation does not change packing numbers
  have hmap : lpPackingNumber 2 (empiricalMeasure y) ρ ((fun f => f - f₀) '' 𝓖) ≤
      lpPackingNumber 2 (empiricalMeasure y) ρ 𝓖 := by
    refine lpPackingNumber_le_of_mapsTo (fun g => g + f₀) ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩
      simpa using hf
    · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hlt
      have e : f - f₀ + f₀ - (g - f₀ + f₀) = f - f₀ - (g - f₀) := by abel
      rw [e]
      exact hlt
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((A / ε) ^ v) := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_rpow ?_ hv)
    rw [le_div_iff₀ hε0]
    linarith
  refine (ENat.toENNReal_le.2 hmap).trans ?_
  by_cases hF0' : eLpNorm F 2 (empiricalMeasure y) = 0
  · have h1 := lpPackingNumber_le_one_of_envelope_eLpNorm_eq_zero one_le_two
      (fun f hf => hm f (h𝓖 hf)) (fun f hf => hF f (h𝓖 hf)) hF0' ρ
    refine le_trans ?_ hone
    exact_mod_cast h1
  · -- the radius for `G` is at least the radius for `F`
    have hFG' : eLpNorm F 2 (empiricalMeasure y) ≤ eLpNorm G 2 (empiricalMeasure y) :=
      eLpNorm_mono_real hFm.aestronglyMeasurable fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]; exact hFG x
    have hGtop := eLpNorm_empiricalMeasure_ne_top y hGm
    have hρ : ((ε * (eLpNorm F 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) ≤ ρ := by
      refine ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal ?_)
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hGtop hFG') hε0.le
    refine (ENat.toENNReal_le.2 (lpPackingNumber_mono h𝓖)).trans ?_
    exact (ENat.toENNReal_le.2 (lpPackingNumber_anti hρ)).trans (h n y hF0' ε hε0 hε1)

/-- **Finite unions of VC-type classes**: if each of `d` classes `Tⱼ` is VC-type with
constants `(A, v)`, `A ≥ 0`, `v > 0`, for a common envelope `G`, then `⋃ⱼ Tⱼ` is VC-type with
constants `(d^{1/v} A, v)`. -/
theorem _root_.EmpiricalProcess.SupremumCoupling.IsVCType.iUnion_fin {d : ℕ}
    {T : Fin d → Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {A v : ℝ} (h : ∀ j, IsVCType (T j) G A v)
    (hA : 0 ≤ A) (hv : 0 < v) :
    IsVCType (⋃ j, T j) G ((d : ℝ) ^ (1 / v) * A) v := by
  intro n y hy ε hε0 hε1
  set ρ : ℝ≥0∞ := ((ε * (eLpNorm G 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞)
  have hsum := lpPackingNumber_iUnion_le_sum 2 (empiricalMeasure y) ρ T
  have hcast : ((∑ j, lpPackingNumber 2 (empiricalMeasure y) ρ (T j) : ℕ∞) : ℝ≥0∞) =
      ∑ j, ((lpPackingNumber 2 (empiricalMeasure y) ρ (T j) : ℕ∞) : ℝ≥0∞) :=
    map_sum ENat.toENNRealRingHom _ _
  have hx : 0 ≤ (A / ε) ^ v := Real.rpow_nonneg (div_nonneg hA hε0.le) _
  have hid : (d : ℝ) * (A / ε) ^ v = ((d : ℝ) ^ (1 / v) * A / ε) ^ v := by
    rw [mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      (div_nonneg hA hε0.le), ← Real.rpow_mul (Nat.cast_nonneg d), one_div_mul_cancel hv.ne',
      Real.rpow_one]
  refine (ENat.toENNReal_le.2 hsum).trans ?_
  rw [hcast]
  calc ∑ j, ((lpPackingNumber 2 (empiricalMeasure y) ρ (T j) : ℕ∞) : ℝ≥0∞)
      ≤ ∑ _j : Fin d, ENNReal.ofReal ((A / ε) ^ v) :=
        Finset.sum_le_sum fun j _ => h j n y hy ε hε0 hε1
    _ = ENNReal.ofReal ((d : ℝ) * (A / ε) ^ v) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (((d : ℝ) ^ (1 / v) * A / ε) ^ v) := by rw [hid]

end Packing

section DifferenceClass

variable {d : ℕ} {𝒲 𝒵 : Type*} [MeasurableSpace 𝒲]

/-- **The entropy condition for the difference class, derived from (3.12)** (Assumption
3.4(b), p. C28; used in Step 3 of the proof of Lemma 6.3, pp. C61–C62): if the score class
`𝓕_{1,z} = {ψⱼ(·; θ, z) : θ ∈ Θ, j ≤ d}` is VC-type with constants `(A, v)`, `A ≥ 1`, `v > 0`,
for a measurable envelope `F ≥ 0` of measurable functions, and `G ≥ F` is measurable, then for
any `θ₀`, `η₀` and `τ` the difference class
`{ψⱼ(·; θ, z) − ψⱼ(·; θ₀, η₀) : θ ∈ Θ, ‖θ − θ₀‖ ≤ τ, j ≤ d}` is VC-type with constants
`(d^{1/v} A, v)` for the envelope `G` (in the paper `G = F_{1,z} + F_{1,η₀}`). Non-vacuity:
through `scoreClassConditions_diffClass_signLawPi`. -/
theorem isVCType_scoreDiffClass {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ}
    {Θ : Set (Fin d → ℝ)} {z : 𝒵} {F G : 𝒲 → ℝ} {A v : ℝ}
    (h : IsVCType {f | ∃ θ ∈ Θ, ∃ j, f = fun w => ψ θ z w j} F A v) (hA : 1 ≤ A) (hv : 0 < v)
    (hm : ∀ θ ∈ Θ, ∀ j, Measurable fun w => ψ θ z w j)
    (hF : ∀ θ ∈ Θ, ∀ j w, |ψ θ z w j| ≤ F w) (hFm : Measurable F) (hF0 : ∀ w, 0 ≤ F w)
    (hFG : ∀ w, F w ≤ G w) (hGm : Measurable G) (θ₀ : Fin d → ℝ) (η₀ : 𝒵) (τ : ℝ) :
    IsVCType {f | ∃ θ ∈ Θ ∩ {θ | ‖θ - θ₀‖ ≤ τ}, ∃ j,
      f = fun w => ψ θ z w j - ψ θ₀ η₀ w j} G ((d : ℝ) ^ (1 / v) * A) v := by
  have hpart : ∀ j : Fin d, IsVCType ((fun f => f - fun w => ψ θ₀ η₀ w j) ''
      {f | ∃ θ ∈ Θ ∩ {θ | ‖θ - θ₀‖ ≤ τ}, f = fun w => ψ θ z w j}) G A v := fun j =>
    IsVCType.image_sub_const h (by rintro _ ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ.1, j, rfl⟩) hA hv.le
      (by rintro _ ⟨θ, hθ, i, rfl⟩; exact hm θ hθ i)
      (by rintro _ ⟨θ, hθ, i, rfl⟩ x; exact hF θ hθ i x) hFm hF0 hFG hGm _
  refine (IsVCType.iUnion_fin hpart (by linarith) hv).mono ?_
  rintro _ ⟨θ, hθ, j, rfl⟩
  exact mem_iUnion.2 ⟨j, ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩⟩

variable [MeasurableSpace 𝒵]

/-- For `a, b ≥ 0` and `q ≥ 1`, `(a + b)^q ≤ 2^{q − 1} (a^q + b^q)`. -/
lemma add_rpow_le_two_rpow_sub_one_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hq
  have h' := NNReal.coe_le_coe.2 h
  push_cast at h'
  exact h'

/-- **`ScoreClassConditions` for the difference class, derived from those for the score
class** (Assumption 3.4(b), p. C28, and Step 3 of the proof of Lemma 6.3, pp. C61–C62): if the
score class `{ψⱼ(·; θ, z) : θ ∈ Θₙ}` satisfies `ScoreClassConditions` with envelope `F₁ ≥ 0`,
VC-type constants `(A, v)` (`A ≥ 1`, `v > 0`), `‖F₁‖_{P,2} ≤ aₙ` and `Pₙ|F₁|^q ≤ m_q`, and
`η₀ₙ ∈ Tₙ`, `θ₀ₙ ∈ Θₙ`, then the difference class
`{ψⱼ(·; θ, z) − ψⱼ(·; θ₀, η₀) : θ ∈ Θₙ, ‖θ − θ₀‖ ≤ τₙ}` satisfies `ScoreClassConditions` with
envelope `F₂ = F_{1,z} + F_{1,η₀}`, VC-type constants `(d^{1/v} A, v)`, `‖F₂‖_{P,2} ≤ 2aₙ` and
`Pₙ|F₂|^q ≤ 2^q m_q`, given the variance bound `σ₂ₙ` (the paper's `C r′_N`) and the pointwise
separability of the difference class (both derived in `ScoreClassConditions.diffClass_of_rate`).
Non-vacuity: `scoreClassConditions_diffClass_signLawPi`. -/
theorem ScoreClassConditions.diffClass {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)]
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {Θ : ℕ → Set (Fin d → ℝ)} {T : ℕ → Set 𝒵}
    {F : ℕ → 𝒵 → 𝒲 → ℝ} {A v q mq : ℝ} {a σ : ℕ → ℝ}
    (hC : ScoreClassConditions P (fun _ => ψ) Θ T F A v q mq a σ) (hA : 1 ≤ A) (hv : 0 < v)
    (hF0 : ∀ n z w, 0 ≤ F n z w) {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵}
    (hη₀T : ∀ n, η₀ n ∈ T n) (hθ₀Θ : ∀ n, θ₀ n ∈ Θ n) {τ σ₂ : ℕ → ℝ}
    (hsep : ∀ n, ∃ D, ScoreSeparable (fun θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) (T n) D)
    (hσ₂ : ∀ n, 0 < σ₂ n)
    (hvar : ∀ n, ∀ z ∈ T n, ∀ θ ∈ Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}, ∀ j,
      ∫ w, (ψ θ z w j - ψ (θ₀ n) (η₀ n) w j) ^ 2 ∂(P n) ≤ σ₂ n ^ 2) :
    ScoreClassConditions P (fun n θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (fun n => Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) T (fun n z w => F n z w + F n (η₀ n) w)
      ((d : ℝ) ^ (1 / v) * A) v q (2 ^ q * mq) (fun n => 2 * a n) σ₂ where
  measurable_score n θ j := by
    have h1 := hC.measurable_score n θ j
    have h2 := (hC.measurable_score n (θ₀ n) j).comp
      (measurable_const.prodMk measurable_snd : Measurable fun p : 𝒵 × 𝒲 => (η₀ n, p.2))
    exact h1.sub h2
  separable := hsep
  measurable_envelope n z := (hC.measurable_envelope n z).add (hC.measurable_envelope n (η₀ n))
  memLp_envelope n z hz := (hC.memLp_envelope n z hz).add (hC.memLp_envelope n _ (hη₀T n))
  envelope n z hz θ hθ w j := by
    have h1 := hC.envelope n z hz θ hθ.1 w j
    have h2 := hC.envelope n (η₀ n) (hη₀T n) (θ₀ n) (hθ₀Θ n) w j
    simp only [Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  A_nonneg := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) (by linarith)
  v_nonneg := hv.le
  vcType n z hz := by
    have h := isVCType_scoreDiffClass (ψ := ψ) (hC.vcType n z hz) hA hv
      (fun θ _ j => (hC.measurable_score n θ j).comp
        (measurable_const.prodMk measurable_id : Measurable fun w : 𝒲 => (z, w)))
      (fun θ hθ j w => hC.envelope n z hz θ hθ w j) (hC.measurable_envelope n z)
      (hF0 n z) (fun w => le_add_of_nonneg_right (hF0 n (η₀ n) w))
      ((hC.measurable_envelope n z).add (hC.measurable_envelope n (η₀ n))) (θ₀ n) (η₀ n) (τ n)
    refine h.mono ?_
    rintro _ ⟨θ, hθ, j, rfl⟩
    exact ⟨θ, hθ, j, rfl⟩
  σ_pos := hσ₂
  norm_envelope_le n z hz := by
    have h1 := hC.memLp_envelope n z hz
    have h2 := hC.memLp_envelope n _ (hη₀T n)
    have hle : eLpNorm (fun w => F n z w + F n (η₀ n) w) 2 (P n) ≤
        eLpNorm (F n z) 2 (P n) + eLpNorm (F n (η₀ n)) 2 (P n) :=
      eLpNorm_add_le (f := F n z) (g := F n (η₀ n)) one_le_two
    have ht := ENNReal.add_ne_top.2 ⟨h1.eLpNorm_ne_top, h2.eLpNorm_ne_top⟩
    calc (eLpNorm (fun w => F n z w + F n (η₀ n) w) 2 (P n)).toReal
        ≤ (eLpNorm (F n z) 2 (P n) + eLpNorm (F n (η₀ n)) 2 (P n)).toReal :=
          ENNReal.toReal_mono ht hle
      _ = (eLpNorm (F n z) 2 (P n)).toReal + (eLpNorm (F n (η₀ n)) 2 (P n)).toReal :=
          ENNReal.toReal_add h1.eLpNorm_ne_top h2.eLpNorm_ne_top
      _ ≤ 2 * a n := by
          have := hC.norm_envelope_le n z hz
          have := hC.norm_envelope_le n _ (hη₀T n)
          linarith
  variance_le := hvar
  one_le_q := hC.one_le_q
  integrable_envelope_rpow n z hz := by
    have hq := hC.one_le_q
    have hi := ((hC.integrable_envelope_rpow n z hz).add
      (hC.integrable_envelope_rpow n _ (hη₀T n))).const_mul (2 ^ (q - 1))
    refine hi.mono' ?_ (Eventually.of_forall fun w => ?_)
    · exact ((continuous_abs.measurable.comp ((hC.measurable_envelope n z).add
        (hC.measurable_envelope n (η₀ n)))).pow_const q).aestronglyMeasurable
    · show ‖|F n z w + F n (η₀ n) w| ^ q‖ ≤ 2 ^ (q - 1) * (|F n z w| ^ q + |F n (η₀ n) w| ^ q)
      have h0 := hF0 n z w
      have h0' := hF0 n (η₀ n) w
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (add_nonneg h0 h0'), abs_of_nonneg h0, abs_of_nonneg h0']
      exact add_rpow_le_two_rpow_sub_one_mul h0 h0' hq
  mq_pos := mul_pos (Real.rpow_pos_of_pos two_pos _) hC.mq_pos
  moment_envelope n z hz := by
    have hq := hC.one_le_q
    have hi1 := hC.integrable_envelope_rpow n z hz
    have hi2 := hC.integrable_envelope_rpow n _ (hη₀T n)
    calc ∫ w, |F n z w + F n (η₀ n) w| ^ q ∂(P n)
        ≤ ∫ w, 2 ^ (q - 1) * (|F n z w| ^ q + |F n (η₀ n) w| ^ q) ∂(P n) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun w =>
            Real.rpow_nonneg (abs_nonneg _) _) ((hi1.add hi2).const_mul _)
            (Eventually.of_forall fun w => ?_)
          have h0 := hF0 n z w
          have h0' := hF0 n (η₀ n) w
          simp only
          rw [abs_of_nonneg (add_nonneg h0 h0'), abs_of_nonneg h0, abs_of_nonneg h0']
          exact add_rpow_le_two_rpow_sub_one_mul h0 h0' hq
      _ = 2 ^ (q - 1) * (∫ w, |F n z w| ^ q ∂(P n) + ∫ w, |F n (η₀ n) w| ^ q ∂(P n)) := by
          rw [integral_const_mul, integral_add hi1 hi2]
      _ ≤ 2 ^ (q - 1) * (mq + mq) := by
          have := hC.moment_envelope n z hz
          have := hC.moment_envelope n _ (hη₀T n)
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg zero_le_two _)
      _ = 2 ^ q * mq := by
          rw [show mq + mq = 2 * mq by ring, ← mul_assoc, ← Real.rpow_add_one two_ne_zero]
          ring_nf

end DifferenceClass

/-! ### Non-vacuity -/

/-- **Non-vacuity of `ScoreClassConditions.diffClass`**: for the score `w − θ` on `Θ = [−1, 1]`
with two-point data (`scoreClassConditions_signLawPi_sub`: envelope `|w| + 1`, VC-type `(6, 1)`,
`q = 4`, `m_q = 16`), `θ₀ = 0`, the trivial nuisance and the radii `τₙ = n^{-1/4}`
(`nonlinearExampleRadius`), the difference class `{w ↦ (w − θ) − w : |θ| ≤ τₙ}` satisfies
`ScoreClassConditions` with the derived envelope `2(|w| + 1)`, VC-type constants
`(1^{1/1} · 6, 1)`, `m_q = 2⁴ · 16` and `σ₂ₙ = τₙ`. Here the derived entropy bound is used with
the large envelope `2(|w| + 1)`, as in the paper, rather than the envelope `τₙ` of
`scoreClassConditions_signLawPi_sub_sub`. -/
theorem scoreClassConditions_diffClass_signLawPi :
    ScoreClassConditions (fun _ => signLawPi 1)
      (fun _ (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => (w - θ) - (w - 0))
      (fun n => Metric.closedBall 0 1 ∩ {θ | ‖θ - 0‖ ≤ nonlinearExampleRadius n})
      (fun _ => univ) (fun _ _ w => (|w 0| + 1) + (|w 0| + 1))
      (((1 : ℕ) : ℝ) ^ (1 / (1 : ℝ)) * 6) 1 4 (2 ^ (4 : ℝ) * 16)
      (fun _ => 2 * (eLpNorm (fun w : Fin 1 → ℝ => |w 0| + 1) 2 (signLawPi 1)).toReal)
      nonlinearExampleRadius :=
  ScoreClassConditions.diffClass (ψ := fun (θ : Fin 1 → ℝ) (_ : Unit) (w : Fin 1 → ℝ) => w - θ)
    scoreClassConditions_signLawPi_sub (by norm_num) one_pos
    (fun _ _ w => by positivity) (θ₀ := fun _ => 0) (η₀ := fun _ => ())
    (fun _ => mem_univ _) (fun _ => Metric.mem_closedBall_self zero_le_one)
    (fun n => scoreSeparable_of_continuousOn fun _ _ _ =>
      ((continuous_const.sub continuous_id).sub continuous_const).continuousOn)
    nonlinearExampleRadius_pos
    (fun n z _ θ hθ j => by
      have h0 := norm_le_pi_norm θ j
      rw [Real.norm_eq_abs] at h0
      have h1 : ‖θ - 0‖ ≤ nonlinearExampleRadius n := hθ.2
      rw [sub_zero] at h1
      have e : ∀ w : Fin 1 → ℝ, (w - θ) j - (w - 0) j = -θ j := fun w => by simp
      simp only [e, neg_sq, integral_const, smul_eq_mul, probReal_univ, one_mul]
      have ht := (nonlinearExampleRadius_pos n).le
      have habs : |θ j| ≤ nonlinearExampleRadius n := h0.trans h1
      nlinarith [abs_nonneg (θ j), sq_abs (θ j)])

end EmpiricalProcess.DoubleML
