/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Bernoulli conjecture (Bednorz–Latała): statement and the easy direction

Literature target L5 (record only). Source:

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203.

## Setting in the paper (pp. 1167–1169)

For a countable index set `I`, a Bernoulli sequence `(εᵢ)_{i ∈ I}` (i.i.d. symmetric `±1`) and
`t ∈ ℓ²(I)`, the Bernoulli process is `X_t = ∑ᵢ tᵢ εᵢ` and `b(T) = E sup_{t ∈ T} X_t` for
`T ⊆ ℓ²(I)` (p. 1168). The canonical Gaussian process is `G_t = ∑ᵢ tᵢ gᵢ` with `gᵢ` i.i.d.
`N(0, 1)` (pp. 1168–1169) and `g(T) = E sup_{t ∈ T} G_t` (p. 1167). To avoid measurability
problems the
paper (p. 1167) sets `E sup_{t ∈ T} X_t := sup_F E sup_{t ∈ F} X_t`, the supremum over finite
`F ⊆ T`. The two easy bounds are `b(T) ≤ sup_{t ∈ T} ‖t‖₁` (p. 1168) and, by Jensen's
inequality, `g(T) ≥ √(2/π) b(T)` (display (2), p. 1169); since `b(T) ≤ b(T₁) + b(T₂)` when
`T ⊆ T₁ + T₂`, one gets (p. 1169)
`b(T) ≤ inf { sup_{t ∈ T₁} ‖t‖₁ + √(π/2) g(T₂) : T ⊆ T₁ + T₂ }`.
**Theorem 1.1** (p. 1169) reverses this: for any `T ⊆ ℓ²(I)` with `b(T) < ∞` there is a
decomposition `T ⊆ T₁ + T₂` with `sup_{t ∈ T₁} ∑ᵢ |tᵢ| ≤ L b(T)` and `g(T₂) ≤ L b(T)`, where
`L` is a universal constant (p. 1168: "L, here and in the sequel, denotes a universal
constant"). The theorem uses `sup_{t ∈ T} X_t`, not `sup |X_t|`, and does not assume `0 ∈ T`.

## Encoding (the library's own)

* The index set is `I = Fin n`, so `ℓ²(I) = ℝⁿ` and `T : Set (Fin n → ℝ)` is an arbitrary
  (possibly infinite) set. The constant `L` must not depend on `n`
  (`BernoulliConjecture L` quantifies over all `n`). This is the special case of Theorem 1.1
  with the finite (hence countable) index set `I = Fin n`. The countable index set `I = ℕ` is
  treated in `EmpiricalProcess.Literature.BednorzLatalaCountable` (`BernoulliConjectureSeq`,
  `bernoulliConjectureSeq`), where a compactness argument shows that the two forms are
  equivalent with the same constant (`bernoulliConjectureSeq_iff`). An arbitrary index set
  (countable or not) is treated in `EmpiricalProcess.Literature.BednorzLatalaIndex`
  (`bernoulliConjecture_index`, `bernoulliConjectureIndex_iff`).
* Signs are `Bool` with `boolSign true = 1`, `boolSign false = -1`, under `rademacherMeasure n`
  (uniform on `{±1}ⁿ`), reused from `EmpiricalProcess.Symmetrization.Basic`. Gaussians are the
  coordinates under `stdGaussianPi n = Measure.pi (fun _ ↦ gaussianReal 0 1)`.
* `b(T)` and `g(T)` follow the paper's finite-subset convention (p. 1167), with values in
  `ℝ≥0∞`: `expSup μ X T = ⨆_{F ⊆ T finite} ofReal (E max_{t ∈ F} X_t)` (the empty `F`
  contributes `0`). Since `E max_{t ∈ F} X_t ≥ 0` for nonempty `F` (`finSupMean_rad_nonneg`,
  `finSupMean_gauss_nonneg`), the truncation `ofReal` loses nothing, and `b(T) < ∞` is the
  paper's `b(T) < ∞`. For finite `T = F`, `bernoulliB_coe_finset` gives
  `b(F) = E max_{t ∈ F} X_t`, so the convention agrees with the plain expectation there.
* The constant enters as `ENNReal.ofReal L`, so a negative `L` acts as `0`; the paper's `L` is
  a positive universal constant.
* Remark (not proved here): `b(T) = 0` forces `T` to have at most one point, since
  `E max(X_s, X_t) ≥ E|X_s − X_t| / 2`. The conclusion with `ofReal L * 0` is then still
  satisfiable (`T₁ = {0}`, `T₂ = T`), so the `Prop` has no degenerate failure mode.

## Main declarations

* `BernoulliConjecture L`: Theorem 1.1 of [BL14] as a `Prop` (not asserted here; proved with
  an explicit `L` as `bernoulliConjecture` in
  `EmpiricalProcess.Literature.BednorzLatalaProposition62`).
* `bernoulliB_le_lOneSup` (p. 1168): `b(T) ≤ sup_{t ∈ T} ‖t‖₁`.
* `bernoulliB_le_add` (p. 1169): `T ⊆ T₁ + T₂ → b(T) ≤ b(T₁) + b(T₂)`.
* `integral_abs_gaussianReal` : `E|g| = √(2/π)` for `g ~ N(0, 1)`.
* `bernoulliB_le_sqrt_mul_gaussianG` (display (2), p. 1169): `b(T) ≤ √(π/2) g(T)`.
* `bernoulliB_le_of_subset_add` (p. 1169): the easy direction
  `b(T) ≤ sup_{t ∈ T₁} ‖t‖₁ + √(π/2) g(T₂)` whenever `T ⊆ T₁ + T₂`.
* `decomposition_cost_le`: a decomposition as in the conclusion of Theorem 1.1 has cost
  `sup_{T₁} ‖t‖₁ + √(π/2) g(T₂) ≤ (1 + √(π/2)) L b(T)`; with the easy direction, Theorem 1.1
  makes `b(T)` comparable to the infimum of these costs.

`EmpiricalProcess.Literature.BednorzLatalaConstruction` derives `BernoulliConjecture` from
Proposition 6.2 of [BL14] stated as a `Prop` (`bernoulliConjecture_of_choppedPartitionExistence`),
through Theorem 3.1 (`EmpiricalProcess.Literature.BednorzLatalaPartition`), Lemmas 4.1 and 4.6
and Proposition 4.4 (`EmpiricalProcess.Literature.BednorzLatalaChopping`). Propositions
4.2(ii), 4.3 and 4.5 are proved in `EmpiricalProcess.Literature.BednorzLatalaSection4`,
Propositions 5.1, 5.2 and Corollary 5.3 in `EmpiricalProcess.Literature.BednorzLatalaSection5`,
and Proposition 6.2 in `EmpiricalProcess.Literature.BednorzLatalaProposition62`, which proves
`BernoulliConjecture` (`bernoulliConjecture`).
-/

namespace EmpiricalProcess.BednorzLatala

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal Pointwise

variable {n : ℕ}

/-! ### Definitions -/

/-- The Bernoulli process `X_t = ∑ᵢ tᵢ εᵢ` ([BL14], p. 1168), with `εᵢ = boolSign (e i)`. -/
def bernoulliProc (t : Fin n → ℝ) (e : Fin n → Bool) : ℝ := ∑ i, t i * boolSign (e i)

/-- The canonical Gaussian process `G_t = ∑ᵢ tᵢ gᵢ` ([BL14]: `g(T)` p. 1167, `G_t`
pp. 1168–1169), evaluated at the point `g ∈ ℝⁿ`. -/
def gaussProc (t : Fin n → ℝ) (g : Fin n → ℝ) : ℝ := ∑ i, t i * g i

/-- The law of a standard Gaussian vector `(g₁, …, gₙ)`, i.i.d. `N(0, 1)` ([BL14], p. 1168). -/
noncomputable def stdGaussianPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

instance : IsProbabilityMeasure (stdGaussianPi n) := by
  unfold stdGaussianPi; infer_instance

/-- `E max_{t ∈ F} X_t` for a finite index set `F`; `0` when `F` is empty (library convention). -/
noncomputable def finSupMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : (Fin n → ℝ) → Ω → ℝ) (F : Finset (Fin n → ℝ)) : ℝ :=
  if h : F.Nonempty then ∫ ω, F.sup' h (fun t ↦ X t ω) ∂μ else 0

/-- `E sup_{t ∈ T} X_t := sup_{F ⊆ T finite} E max_{t ∈ F} X_t`, the convention of [BL14],
p. 1167, with values in `ℝ≥0∞`. -/
noncomputable def expSup {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : (Fin n → ℝ) → Ω → ℝ) (T : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨆ (F : Finset (Fin n → ℝ)) (_ : (F : Set (Fin n → ℝ)) ⊆ T), ENNReal.ofReal (finSupMean μ X F)

/-- `b(T) = E sup_{t ∈ T} ∑ᵢ tᵢ εᵢ` ([BL14], p. 1168). -/
noncomputable def bernoulliB (T : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  expSup (rademacherMeasure n) bernoulliProc T

/-- `g(T) = E sup_{t ∈ T} ∑ᵢ tᵢ gᵢ` ([BL14]: `g(T)` p. 1167, `G_t` pp. 1168–1169). -/
noncomputable def gaussianG (T : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  expSup (stdGaussianPi n) gaussProc T

/-- `‖t‖₁ = ∑ᵢ |tᵢ|`. -/
def lOne (t : Fin n → ℝ) : ℝ := ∑ i, |t i|

/-- `sup_{t ∈ T} ‖t‖₁` in `ℝ≥0∞`. -/
noncomputable def lOneSup (T : Set (Fin n → ℝ)) : ℝ≥0∞ := ⨆ t ∈ T, ENNReal.ofReal (lOne t)

/-- **Theorem 1.1** of [BL14] (p. 1169; the Bernoulli conjecture), for the index set
`I = Fin n` with a constant `L` independent of `n`: for every `T ⊆ ℝⁿ` with `b(T) < ∞` there
are `T₁, T₂` with `T ⊆ T₁ + T₂`, `sup_{t ∈ T₁} ∑ᵢ |tᵢ| ≤ L b(T)` and `g(T₂) ≤ L b(T)`.
Recorded as a `Prop`; it is not asserted here. It is derived from Proposition 6.2 of [BL14]
in `bernoulliConjecture_of_choppedPartitionExistence`
(`EmpiricalProcess.Literature.BednorzLatalaConstruction`), and proved with an explicit `L` as
`bernoulliConjecture` (`EmpiricalProcess.Literature.BednorzLatalaProposition62`). The paper's
`L` is an unspecified universal constant. -/
def BernoulliConjecture (L : ℝ) : Prop :=
  ∀ (n : ℕ) (T : Set (Fin n → ℝ)), bernoulliB T < ∞ →
    ∃ T₁ T₂ : Set (Fin n → ℝ), T ⊆ T₁ + T₂ ∧
      (∀ t ∈ T₁, ENNReal.ofReal (lOne t) ≤ ENNReal.ofReal L * bernoulliB T) ∧
      gaussianG T₂ ≤ ENNReal.ofReal L * bernoulliB T

/-! ### Rademacher averages -/

theorem integrable_rad (f : (Fin n → Bool) → ℝ) : Integrable f (rademacherMeasure n) :=
  Integrable.of_finite

theorem integral_rad (f : (Fin n → Bool) → ℝ) :
    ∫ e, f e ∂(rademacherMeasure n) = ((2 : ℝ) ^ n)⁻¹ * ∑ e, f e := by
  rw [rademacherMeasure, integral_smul_measure, integral_count]
  simp [smul_eq_mul, ENNReal.toReal_inv]

/-- Flipping all signs. -/
def flipAll : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun e i := !e i
  invFun e i := !e i
  left_inv e := by funext i; simp
  right_inv e := by funext i; simp

theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by cases b <;> simp [boolSign]

theorem integral_bernoulliProc (t : Fin n → ℝ) :
    ∫ e, bernoulliProc t e ∂(rademacherMeasure n) = 0 := by
  rw [integral_rad]
  have hflip : ∀ e, bernoulliProc t (flipAll e) = -bernoulliProc t e := by
    intro e
    simp [bernoulliProc, flipAll, boolSign_not, Finset.sum_neg_distrib]
  have h : ∑ e, bernoulliProc t (flipAll e) = ∑ e, bernoulliProc t e :=
    Equiv.sum_comp flipAll (fun e ↦ bernoulliProc t e)
  simp_rw [hflip, Finset.sum_neg_distrib] at h
  have h0 : ∑ e, bernoulliProc t e = 0 := by linarith
  rw [h0, mul_zero]

/-- `E max_{t ∈ F} X_t ≥ 0` for the Bernoulli process, so `ofReal` in `bernoulliB` loses
nothing. -/
theorem finSupMean_rad_nonneg (F : Finset (Fin n → ℝ)) :
    0 ≤ finSupMean (rademacherMeasure n) bernoulliProc F := by
  unfold finSupMean
  split_ifs with h
  · obtain ⟨t, ht⟩ := h
    calc (0 : ℝ) = ∫ e, bernoulliProc t e ∂(rademacherMeasure n) :=
          (integral_bernoulliProc t).symm
      _ ≤ _ := integral_mono (integrable_rad _) (integrable_rad _)
          fun e ↦ Finset.le_sup' (fun t ↦ bernoulliProc t e) ht
  · exact le_rfl

theorem finSupMean_rad_mono {F G : Finset (Fin n → ℝ)} (hFG : F ⊆ G) :
    finSupMean (rademacherMeasure n) bernoulliProc F ≤
      finSupMean (rademacherMeasure n) bernoulliProc G := by
  by_cases hF : F.Nonempty
  · have hG : G.Nonempty := hF.mono hFG
    simp only [finSupMean, hF, hG, ↓reduceDIte]
    exact integral_mono (integrable_rad _) (integrable_rad _) fun e ↦ Finset.sup'_mono _ hFG hF
  · simp only [finSupMean, hF, ↓reduceDIte]; exact finSupMean_rad_nonneg G

/-- For finite `T = F`, the finite-subset convention gives `b(F) = E max_{t ∈ F} X_t`. -/
theorem bernoulliB_coe_finset (F : Finset (Fin n → ℝ)) :
    bernoulliB (F : Set (Fin n → ℝ)) =
      ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc F) := by
  apply le_antisymm
  · exact iSup₂_le fun G hG ↦
      ENNReal.ofReal_le_ofReal (finSupMean_rad_mono (Finset.coe_subset.mp hG))
  · exact le_iSup₂_of_le (f := fun (G : Finset (Fin n → ℝ))
      (_ : (G : Set (Fin n → ℝ)) ⊆ (F : Set (Fin n → ℝ))) ↦
      ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc G)) F subset_rfl le_rfl

/-! ### The `ℓ¹` bound and subadditivity ([BL14], pp. 1168–1169) -/

theorem bernoulliProc_le_lOne (t : Fin n → ℝ) (e : Fin n → Bool) :
    bernoulliProc t e ≤ lOne t := by
  unfold bernoulliProc lOne
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc t i * boolSign (e i) ≤ |t i * boolSign (e i)| := le_abs_self _
    _ = |t i| := by rw [abs_mul]; cases e i <;> simp [boolSign]

/-- [BL14], p. 1168: `|X_t| ≤ ‖t‖₁`, hence `b(T) ≤ sup_{t ∈ T} ‖t‖₁`. -/
theorem bernoulliB_le_lOneSup (T : Set (Fin n → ℝ)) : bernoulliB T ≤ lOneSup T := by
  refine iSup₂_le fun F hF ↦ ?_
  unfold finSupMean
  split_ifs with h
  · obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup' h lOne
    calc ENNReal.ofReal (∫ e, F.sup' h (fun t ↦ bernoulliProc t e) ∂(rademacherMeasure n))
        ≤ ENNReal.ofReal (lOne t) := by
          apply ENNReal.ofReal_le_ofReal
          calc _ ≤ ∫ _e, lOne t ∂(rademacherMeasure n) :=
                integral_mono (integrable_rad _) (integrable_const _) fun e ↦
                  (Finset.sup'_le _ _ fun s hs ↦
                    (bernoulliProc_le_lOne s e).trans (Finset.le_sup' lOne hs)).trans_eq hmax
            _ = lOne t := by simp
      _ ≤ lOneSup T := le_iSup₂_of_le (f := fun s (_ : s ∈ T) ↦ ENNReal.ofReal (lOne s))
          t (hF ht) le_rfl
  · simp

theorem bernoulliProc_add (s t : Fin n → ℝ) (e : Fin n → Bool) :
    bernoulliProc (s + t) e = bernoulliProc s e + bernoulliProc t e := by
  simp [bernoulliProc, add_mul, Finset.sum_add_distrib]

/-- [BL14], p. 1169: if `T ⊆ T₁ + T₂` then `b(T) ≤ b(T₁) + b(T₂)`. -/
theorem bernoulliB_le_add {T T₁ T₂ : Set (Fin n → ℝ)} (h : T ⊆ T₁ + T₂) :
    bernoulliB T ≤ bernoulliB T₁ + bernoulliB T₂ := by
  classical
  have hdec : ∀ t ∈ T, ∃ p : (Fin n → ℝ) × (Fin n → ℝ),
      p.1 ∈ T₁ ∧ p.2 ∈ T₂ ∧ p.1 + p.2 = t := by
    intro t ht
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (h ht)
    exact ⟨(a, b), ha, hb, hab⟩
  choose! p hp1 hp2 hp3 using hdec
  refine iSup₂_le fun F hF ↦ ?_
  unfold finSupMean
  split_ifs with hne
  · set F₁ := F.image (fun t ↦ (p t).1) with hF₁
    set F₂ := F.image (fun t ↦ (p t).2) with hF₂
    have h1 : (F₁ : Set (Fin n → ℝ)) ⊆ T₁ := by
      intro x hx
      rw [hF₁, Finset.coe_image] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact hp1 t (hF ht)
    have h2 : (F₂ : Set (Fin n → ℝ)) ⊆ T₂ := by
      intro x hx
      rw [hF₂, Finset.coe_image] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact hp2 t (hF ht)
    have hne1 : F₁.Nonempty := hne.image _
    have hne2 : F₂.Nonempty := hne.image _
    have hpt : ∀ e, F.sup' hne (fun t ↦ bernoulliProc t e) ≤
        F₁.sup' hne1 (fun t ↦ bernoulliProc t e) + F₂.sup' hne2 (fun t ↦ bernoulliProc t e) := by
      intro e
      refine Finset.sup'_le _ _ fun t ht ↦ ?_
      calc bernoulliProc t e = bernoulliProc ((p t).1 + (p t).2) e := by rw [hp3 t (hF ht)]
        _ = bernoulliProc (p t).1 e + bernoulliProc (p t).2 e := bernoulliProc_add _ _ _
        _ ≤ _ := add_le_add
            (Finset.le_sup' (fun t ↦ bernoulliProc t e)
              (Finset.mem_image_of_mem (fun t ↦ (p t).1) ht))
            (Finset.le_sup' (fun t ↦ bernoulliProc t e)
              (Finset.mem_image_of_mem (fun t ↦ (p t).2) ht))
    calc ENNReal.ofReal (∫ e, F.sup' hne (fun t ↦ bernoulliProc t e) ∂(rademacherMeasure n))
        ≤ ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc F₁ +
            finSupMean (rademacherMeasure n) bernoulliProc F₂) := by
          apply ENNReal.ofReal_le_ofReal
          simp only [finSupMean, hne1, hne2, ↓reduceDIte]
          rw [← integral_add (integrable_rad _) (integrable_rad _)]
          exact integral_mono (integrable_rad _) (integrable_rad _) hpt
      _ ≤ ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc F₁) +
            ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc F₂) :=
          ENNReal.ofReal_add_le
      _ ≤ bernoulliB T₁ + bernoulliB T₂ := add_le_add
          (le_iSup₂_of_le (f := fun (G : Finset (Fin n → ℝ)) (_ : (G : Set _) ⊆ T₁) ↦
            ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc G)) F₁ h1 le_rfl)
          (le_iSup₂_of_le (f := fun (G : Finset (Fin n → ℝ)) (_ : (G : Set _) ⊆ T₂) ↦
            ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc G)) F₂ h2 le_rfl)
  · simp

/-! ### Gaussian facts -/

/-- `E|g| = √(2/π)` for `g ~ N(0, 1)` (used in display (2), [BL14], p. 1169). -/
theorem integral_abs_gaussianReal : ∫ x, |x| ∂(gaussianReal 0 1) = √(2 / π) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have key := integral_comp_abs
    (f := fun y ↦ (√(2 * π))⁻¹ * (y ^ (1 : ℝ) * rexp (-(1 / 2) * y ^ (2 : ℝ))))
  have hf : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • |x|) =
      fun x ↦ (√(2 * π))⁻¹ * (|x| ^ (1 : ℝ) * rexp (-(1 / 2) * |x| ^ (2 : ℝ))) := by
    funext x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, Real.rpow_one,
      Real.rpow_two, sq_abs]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  rw [hf, key, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) (by norm_num)]
  have h2 : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
  have h3 : √(2 / π) = √2 / √π := Real.sqrt_div (by norm_num) π
  have h4 : (2 : ℝ) = √2 * √2 := (Real.mul_self_sqrt (by norm_num)).symm
  have hπ : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have h22 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  norm_num [Real.Gamma_one, Real.rpow_neg_one]
  calc 2 * ((√π)⁻¹ * (√2)⁻¹) = (√2 * √2) * ((√π)⁻¹ * (√2)⁻¹) := by rw [← h4]
    _ = √2 / √π := by field_simp

theorem integrable_coord (i : Fin n) :
    Integrable (fun g : Fin n → ℝ ↦ g i) (stdGaussianPi n) :=
  integrable_eval ((memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl)

theorem integral_coord (i : Fin n) : ∫ g, g i ∂(stdGaussianPi n) = 0 := by
  exact (integral_comp_eval (μ := fun _ : Fin n ↦ gaussianReal 0 1) (i := i)
    (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal

theorem integral_abs_coord (i : Fin n) : ∫ g, |g i| ∂(stdGaussianPi n) = √(2 / π) :=
  (integral_comp_eval (μ := fun _ : Fin n ↦ gaussianReal 0 1) (i := i) (f := fun x : ℝ ↦ |x|)
    continuous_abs.measurable.aestronglyMeasurable).trans integral_abs_gaussianReal

/-- `max_{t ∈ F} ∑ᵢ tᵢ xᵢ`. -/
noncomputable def supLin (F : Finset (Fin n → ℝ)) (hF : F.Nonempty) (x : Fin n → ℝ) : ℝ :=
  F.sup' hF fun t ↦ ∑ i, t i * x i

theorem integrable_supLin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Fin n → ℝ} (hY : ∀ i, Integrable (fun ω ↦ Y ω i) μ)
    {F : Finset (Fin n → ℝ)} (hF : F.Nonempty) :
    Integrable (fun ω ↦ supLin F hF (Y ω)) μ := by
  have : (fun ω ↦ supLin F hF (Y ω)) = F.sup' hF (fun t ω ↦ ∑ i, t i * Y ω i) := by
    funext ω; rw [Finset.sup'_apply]; rfl
  rw [this]
  exact Finset.sup'_induction (p := fun f ↦ Integrable f μ) hF _ (fun f hf g hg ↦ hf.sup hg)
    fun t _ ↦
      integrable_finsetSum _ fun i _ ↦ (hY i).const_mul (t i)

theorem measurable_supLin {F : Finset (Fin n → ℝ)} (hF : F.Nonempty) :
    Measurable (supLin F hF) := by
  have : supLin F hF = F.sup' hF (fun t (x : Fin n → ℝ) ↦ ∑ i, t i * x i) := by
    funext x; rw [Finset.sup'_apply]; rfl
  rw [this]
  exact Finset.measurable_sup' hF fun t _ ↦ by fun_prop

/-- `E max_{t ∈ F} G_t ≥ 0`, so `ofReal` in `gaussianG` loses nothing. -/
theorem finSupMean_gauss_nonneg (F : Finset (Fin n → ℝ)) :
    0 ≤ finSupMean (stdGaussianPi n) gaussProc F := by
  unfold finSupMean
  split_ifs with h
  · obtain ⟨t, ht⟩ := h
    have hlin : Integrable (fun g : Fin n → ℝ ↦ gaussProc t g) (stdGaussianPi n) :=
      integrable_finsetSum _ fun i _ ↦ (integrable_coord i).const_mul (t i)
    calc (0 : ℝ) = ∫ g, gaussProc t g ∂(stdGaussianPi n) := by
          simp only [gaussProc]
          rw [integral_finsetSum _ fun i _ ↦ (integrable_coord i).const_mul (t i)]
          simp [integral_const_mul, integral_coord]
      _ ≤ _ := integral_mono hlin (integrable_supLin integrable_coord ⟨t, ht⟩)
          fun g ↦ Finset.le_sup' (fun t ↦ gaussProc t g) ht
  · exact le_rfl

theorem measurePreserving_signMul (e : Fin n → Bool) :
    MeasurePreserving (fun (g : Fin n → ℝ) i ↦ boolSign (e i) * g i)
      (stdGaussianPi n) (stdGaussianPi n) := by
  refine measurePreserving_pi (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 1)
    (f := fun i x ↦ boolSign (e i) * x) fun i ↦ ⟨by fun_prop, ?_⟩
  cases e i
  · simp only [boolSign_false, neg_one_mul]; rw [gaussianReal_map_neg]; simp
  · simp only [boolSign_true, one_mul]; exact Measure.map_id'

/-- Sign flip by `sgn(gᵢ)`: `e ↦ e xor [g < 0]`. -/
def xorEquiv (b : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun e i := xor (e i) (b i)
  invFun e i := xor (e i) (b i)
  left_inv e := by funext i; simp
  right_inv e := by funext i; simp

theorem boolSign_xor_mul_abs (e : Bool) (x : ℝ) :
    boolSign (xor e (decide (x < 0))) * |x| = boolSign e * x := by
  by_cases hx : x < 0
  · cases e <;> simp [boolSign, hx, abs_of_neg hx]
  · cases e <;> simp [boolSign, hx, abs_of_nonneg (not_lt.mp hx)]

private theorem integral_linear_abs_coord (t u : Fin n → ℝ) :
    ∑ i, t i * (u i * √(2 / π)) =
      ∫ g, ∑ i, t i * (u i * |g i|) ∂stdGaussianPi n := by
  rw [integral_finsetSum Finset.univ fun i _ ↦
    ((integrable_coord i).abs.const_mul (u i)).const_mul (t i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_abs_coord]

private theorem supLin_jensen (F : Finset (Fin n → ℝ)) (hF : F.Nonempty)
    (s : (Fin n → Bool) → Fin n → ℝ)
    (hintabs : ∀ e, Integrable (fun g => supLin F hF (fun i ↦ s e i * |g i|)) (stdGaussianPi n)) :
    ∀ e, √(2 / π) * supLin F hF (s e) ≤
      ∫ g, supLin F hF (fun i ↦ s e i * |g i|) ∂stdGaussianPi n := by
  let γ := stdGaussianPi n
  let c := √(2 / π)
  intro e
  obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup' hF (fun t ↦ ∑ i, t i * s e i)
  have hlin : Integrable (fun g : Fin n → ℝ ↦ ∑ i, t i * (s e i * |g i|)) γ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((integrable_coord i).abs.const_mul (s e i)).const_mul (t i)
  calc c * supLin F hF (s e) = ∑ i, t i * (s e i * c) := by
        rw [supLin, hmax, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∫ g, ∑ i, t i * (s e i * |g i|) ∂γ := integral_linear_abs_coord t (s e)
    _ ≤ _ := by
      refine integral_mono hlin (hintabs e) ?_
      intro g
      unfold supLin
      exact Finset.le_sup' (s := F) (b := t) (fun t : Fin n → ℝ ↦ ∑ i, t i * (s e i * |g i|)) ht

/-- Display (2) of [BL14], p. 1169, for a finite index set:
`√(2/π) E max_{t ∈ F} X_t ≤ E max_{t ∈ F} G_t`. Proof as in the paper: `gᵢ` has the law of
`εᵢ |gᵢ|`, then Jensen's inequality in the `g`-variables (for a maximum of linear forms this is
`E max ≥ max E`). -/
theorem sqrt_mul_finSupMean_rad_le (F : Finset (Fin n → ℝ)) :
    √(2 / π) * finSupMean (rademacherMeasure n) bernoulliProc F ≤
      finSupMean (stdGaussianPi n) gaussProc F := by
  unfold finSupMean
  split_ifs with hF
  swap
  · simp
  set γ := stdGaussianPi n
  set c := √(2 / π)
  let s : (Fin n → Bool) → Fin n → ℝ := fun e i ↦ boolSign (e i)
  have hlhs : ∫ e, F.sup' hF (fun t ↦ bernoulliProc t e) ∂(rademacherMeasure n) =
      ((2 : ℝ) ^ n)⁻¹ * ∑ e, supLin F hF (s e) := integral_rad _
  have hrhs : ∫ g, F.sup' hF (fun t ↦ gaussProc t g) ∂γ = ∫ g, supLin F hF g ∂γ := rfl
  rw [hlhs, hrhs]
  -- Step 1: sign symmetry of the Gaussian vector.
  have step1 : ∀ e, ∫ g, supLin F hF g ∂γ = ∫ g, supLin F hF (fun i ↦ s e i * g i) ∂γ := by
    intro e
    have h := measurePreserving_signMul e
    have := integral_map (μ := γ) h.measurable.aemeasurable
      (measurable_supLin hF).aestronglyMeasurable
    rw [h.map_eq] at this
    exact this
  have hint : ∀ e, Integrable (fun g ↦ supLin F hF (fun i ↦ s e i * g i)) γ := fun e ↦
    integrable_supLin (fun i ↦ (integrable_coord i).const_mul _) hF
  have hintabs : ∀ e, Integrable (fun g ↦ supLin F hF (fun i ↦ s e i * |g i|)) γ := fun e ↦
    integrable_supLin (fun i ↦ (integrable_coord i).abs.const_mul _) hF
  have step2 : ∫ g, supLin F hF g ∂γ =
      ∫ g, ((2 : ℝ) ^ n)⁻¹ * ∑ e, supLin F hF (fun i ↦ s e i * g i) ∂γ := by
    rw [integral_const_mul, integral_finsetSum _ fun e _ ↦ hint e]
    simp_rw [← step1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp
  -- Step 2: `∑ₑ max(e g) = ∑ₑ max(e |g|)` by the bijection `e ↦ e xor [g < 0]`.
  have step3 : ∀ g : Fin n → ℝ, ∑ e, supLin F hF (fun i ↦ s e i * g i) =
      ∑ e, supLin F hF (fun i ↦ s e i * |g i|) := by
    intro g
    rw [← Equiv.sum_comp (xorEquiv fun i ↦ decide (g i < 0))
      (fun e ↦ supLin F hF (fun i ↦ s e i * |g i|))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    funext i
    exact (boolSign_xor_mul_abs (e i) (g i)).symm
  -- Step 3: `E max ≥ max E`.
  have step4 := supLin_jensen F hF s hintabs
  have hfun : (fun g : Fin n → ℝ ↦ ((2 : ℝ) ^ n)⁻¹ * ∑ e, supLin F hF (fun i ↦ s e i * g i)) =
      fun g ↦ ((2 : ℝ) ^ n)⁻¹ * ∑ e, supLin F hF (fun i ↦ s e i * |g i|) :=
    funext fun g ↦ by rw [step3 g]
  rw [step2, hfun]
  rw [integral_const_mul, integral_finsetSum _ fun e _ ↦ hintabs e, ← mul_assoc,
    mul_comm c, mul_assoc, Finset.mul_sum]
  gcongr with e
  exact step4 e

/-- Display (2) of [BL14], p. 1169: `b(T) ≤ √(π/2) g(T)`. -/
theorem bernoulliB_le_sqrt_mul_gaussianG (T : Set (Fin n → ℝ)) :
    bernoulliB T ≤ ENNReal.ofReal √(π / 2) * gaussianG T := by
  refine iSup₂_le fun F hF ↦ ?_
  have hc : √(π / 2) * √(2 / π) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show π / 2 * (2 / π) = 1 by field_simp]
    simp
  calc ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc F)
      = ENNReal.ofReal (√(π / 2) *
          (√(2 / π) * finSupMean (rademacherMeasure n) bernoulliProc F)) := by
        rw [← mul_assoc, hc, one_mul]
    _ ≤ ENNReal.ofReal (√(π / 2) * finSupMean (stdGaussianPi n) gaussProc F) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (sqrt_mul_finSupMean_rad_le F) (Real.sqrt_nonneg _))
    _ = ENNReal.ofReal √(π / 2) *
          ENNReal.ofReal (finSupMean (stdGaussianPi n) gaussProc F) :=
        ENNReal.ofReal_mul (Real.sqrt_nonneg _)
    _ ≤ ENNReal.ofReal √(π / 2) * gaussianG T := by
        gcongr
        exact le_iSup₂_of_le (f := fun (G : Finset (Fin n → ℝ)) (_ : (G : Set _) ⊆ T) ↦
          ENNReal.ofReal (finSupMean (stdGaussianPi n) gaussProc G)) F hF le_rfl

/-! ### The easy direction of the characterization ([BL14], p. 1169) -/

/-- [BL14], p. 1169: if `T ⊆ T₁ + T₂` then `b(T) ≤ sup_{t ∈ T₁} ‖t‖₁ + √(π/2) g(T₂)`. -/
theorem bernoulliB_le_of_subset_add {T T₁ T₂ : Set (Fin n → ℝ)} (h : T ⊆ T₁ + T₂) :
    bernoulliB T ≤ lOneSup T₁ + ENNReal.ofReal √(π / 2) * gaussianG T₂ :=
  (bernoulliB_le_add h).trans
    (add_le_add (bernoulliB_le_lOneSup T₁) (bernoulliB_le_sqrt_mul_gaussianG T₂))

/-- A decomposition as in the conclusion of Theorem 1.1 ([BL14], p. 1169) has cost
`sup_{T₁} ‖t‖₁ + √(π/2) g(T₂) ≤ (1 + √(π/2)) L b(T)`; together with
`bernoulliB_le_of_subset_add`, Theorem 1.1 thus says that `b(T)` is comparable, up to
universal constants, to `inf {sup_{T₁} ‖t‖₁ + √(π/2) g(T₂) : T ⊆ T₁ + T₂}`, for
`b(T) < ∞`; when `b(T) = ∞` the infimum is also `∞` by `bernoulliB_le_of_subset_add`. -/
theorem decomposition_cost_le {T T₁ T₂ : Set (Fin n → ℝ)} {L : ℝ}
    (h₁ : ∀ t ∈ T₁, ENNReal.ofReal (lOne t) ≤ ENNReal.ofReal L * bernoulliB T)
    (h₂ : gaussianG T₂ ≤ ENNReal.ofReal L * bernoulliB T) :
    lOneSup T₁ + ENNReal.ofReal √(π / 2) * gaussianG T₂ ≤
      ENNReal.ofReal (1 + √(π / 2)) * (ENNReal.ofReal L * bernoulliB T) := by
  rw [ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _), ENNReal.ofReal_one, add_mul, one_mul]
  exact add_le_add (iSup₂_le h₁) (by gcongr)

end EmpiricalProcess.BednorzLatala
