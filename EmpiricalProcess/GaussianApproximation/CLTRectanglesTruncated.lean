/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.RectExtended

/-!
# Proposition 2.1 of [CCK17] under (E.2) for every `q > 0`

Continuation of `EmpiricalProcess.GaussianApproximation.CLTRectangles`. Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: Theorem 2.1, (5)–(7), pp. 2312–2313;
(M.1), (M.2), (E.1), (E.2), (9) and Proposition 2.1, p. 2314 (stated for `b, q > 0` and
`Bₙ ≥ 1`); proof of Proposition 2.1, case (E.2), pp. 2333–2334, including the step
`E[|Z|³ 1{|Z| > t}] ≤ E[|Z|³ (|Z|/t)^{q-3} 1{|Z| > t}] ≤ t^{3-q} E|Z|^q`, p. 2334; Remark 4.1
(Gaussian comparison on rectangles), p. 2319; Lemma A.1 (Nazarov's inequality), p. 2323.

## The gap in [CCK17] and how it is closed

[CCK17] state Proposition 2.1 under (E.2) for every `q > 0`. Their proof bounds the tail term
`M_{n,X}(φₙ)` of Theorem 2.1 through `E[|Z|³ 1{|Z| > t}] ≤ t^{3-q} E|Z|^q`, which holds only for
`q ≥ 3` (for `q < 3` the left side need not even be controlled by `E|Z|^q`). The case `q ≥ 3`
is `HighDimCLT.abs_rect_sub_le_of_polyMoment`. For `q ≤ 2` with `Bₙ ≥ 1` the claim is trivial
(`D_{n,q}^{(2)} ≥ 1`). This file proves the claim for every `q ≥ 2`, and hence in the paper's
full range `q > 0` (with `Bₙ ≥ 1`), by a different argument that avoids `M_{n,X}` altogether:

1. **Truncation** (`abs_rect_sub_truncVec_le`): with `X̃ᵢ = Xᵢ 1{‖Xᵢ‖ ≤ τ} − E[Xᵢ 1{‖Xᵢ‖ ≤ τ}]`
   and `μ = n^{-1/2} ∑ᵢ E[Xᵢ 1{‖Xᵢ‖ ≤ τ}]`, `S^X = S^{X̃} + μ` off `⋃ᵢ {‖Xᵢ‖ > τ}`, so the
   rectangle probabilities differ by at most `∑ᵢ P(‖Xᵢ‖ > τ) ≤ nρ`, `ρ ≥ E(‖Xᵢ‖/τ)^q`.
2. **Theorem 2.1 for the bounded `X̃ᵢ`** (`abs_rect_sub_gaussPi_le_rate`): `‖X̃ᵢ‖ ≤ 2τ`, and `τ`
   is chosen below half the threshold `√n/(4φₙ log p)` of Theorem 2.1, so `M_{n,X̃}(φₙ) = 0`.
   The Gaussian vectors with the covariances of `X̃ᵢ` are built on an auxiliary product space
   (`copyMeasure`), so no extra Gaussian vectors are assumed.
3. **Gaussian comparison** ([CCK17], Remark 4.1; `HighDimBootstrap.abs_gaussian_twoSided_sub_le`)
   between `N(0, n⁻¹ ∑ E X̃ᵢX̃ᵢᵀ)` and `N(0, n⁻¹ ∑ E XᵢXᵢᵀ)`, whose entries differ by at most
   `τ²ρ + (τρ)²` (`abs_integral_mul_sub_truncVec_le`).
4. **The shift `μ`** (`abs_rect_shift_sub_le`), by Nazarov's inequality for `S^Y`:
   `|μⱼ| ≤ √n τ ρ`.

With `D₂ = (B² log³(pn)/n^{1-2/q})^{1/3}`, `τ = D₂ √n/(log p)^{3/2}` and `ρ = 2(B/τ)^q`, the
identity behind all four bounds is `n (B/τ)^q ≤ D₂^{q/2} ≤ D₂` (`mul_div_truncLevel_rpow_le`),
which needs `q ≥ 2`; Theorem 2.1 is applied with `L̄ₙ = 32(B + λ)`, `λ = D₂³ √n/(log p)^{7/2}`,
as in [CCK17]'s case `q ≥ 3`.

## Main results

* `abs_rect_sub_gaussPi_le_rate`: [CCK17], Theorem 2.1, for independent centered `Xᵢ` against
  `N(0, BBᵀ)` with any `B` with `BBᵀ = n⁻¹ ∑ E XᵢXᵢᵀ`, the Gaussian tail term bounded explicitly.
* `abs_rect_sub_le_of_trunc`: the four-term truncation bound above, for any `τ`, `ρ`.
* `abs_rect_sub_le_of_polyMoment_of_two_le`: **Proposition 2.1, case (E.2), for every `q ≥ 2`**,
  `|P(a ≤ S^X ≤ c) − P(a ≤ S^Y ≤ c)| ≤ C(b) (D_n^{(1)} + D_{n,q}^{(2)})`,
  `C = rectCLTTruncConst b` depending only on `b`.
* `abs_rect_sub_le_of_polyMoment_of_pos`: the same for every `q > 0` under [CCK17]'s `Bₙ ≥ 1`
  (the paper's statement).
* `abs_rect_sub_le_of_polyMoment_of_two_le_extRect`: endpoints in `[−∞, ∞]`.
* `radGaussCopy_abs_rect_sub_le_of_polyMoment_of_two_le`: non-vacuity with `q = 5/2` (Rademacher
  against Gaussian, `b = 1`, `B = 2`).

## Deviations and conventions (the library's own)

* **Setting.** Only independence within `(Xᵢ)` and within `(Yᵢ)` is assumed; no Gaussian copy
  `W` and no independence between `X` and `Y` (the copies needed by Theorem 2.1 are built).
  `Yᵢ` centered Gaussian with `E YᵢⱼYᵢₖ = E XᵢⱼXᵢₖ`; closed rectangles with finite endpoints
  (extended ones via `HighDimRectExtended.abs_measureReal_extRect_sub_le`); `log p ≥ 1`
  (that is, `p ≥ 3`, as in the other files for [CCK17]).
* **Hypotheses.** Only the `k = 1` part of (M.2) is used, with `E‖Xᵢ‖³ < ∞` explicit; `B > 0`
  in place of `Bₙ ≥ 1` for `q ≥ 2`; integrability in (E.2) explicit.
* **Constants** (`rectCLTTruncMainConst`, `rectCLTTruncConst`, built from `rectCLTKey`,
  `rectCLTSmall`, `compRate` and the smoothing constants `stepC₁`, `stepC₂`) are the library's own
  and depend only on `b`; [CCK17] assert constants depending on `b` and `q`.

## Not formalized

* (E.2) with `0 < q < 2` and `B < 1` (outside [CCK17]'s standing assumption `Bₙ ≥ 1`).
-/

namespace EmpiricalProcess
namespace HighDimCLT

open MeasureTheory ProbabilityTheory Real Set GaussianComparison GaussianComparisonMax HighDimCLT
  HighDimCLTRate HighDimCLTRateApplications HighDimBootstrap
open scoped ENNReal NNReal Matrix MatrixOrder

section SqrtMat

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The second-moment matrix `(E UⱼUₖ)ⱼₖ` of a random vector `U` in `ℝᵖ`. -/
noncomputable def secondMomentMat (P : Measure Ω) (U : Ω → Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k => ∫ ω, U ω j * U ω k ∂P

/-- A second-moment matrix of a square-integrable vector is positive semidefinite. -/
lemma posSemidef_secondMomentMat {U : Ω → Fin p → ℝ} (hU : ∀ j, MemLp (fun ω => U ω j) 2 P) :
    (secondMomentMat P U).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext j k
    simp only [secondMomentMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  · have hint : ∀ j k, Integrable (fun ω => x j * x k * (U ω j * U ω k)) P := fun j k =>
      ((hU j).integrable_mul (hU k)).const_mul _
    have e : star x ⬝ᵥ (secondMomentMat P U *ᵥ x) = ∫ ω, (∑ j, x j * U ω j) ^ 2 ∂P := by
      have e1 : (fun ω => (∑ j, x j * U ω j) ^ 2)
          = fun ω => ∑ j, ∑ k, x j * x k * (U ω j * U ω k) := by
        funext ω
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [e1, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
      simp only [dotProduct, Matrix.mulVec, secondMomentMat, Matrix.of_apply, star_trivial,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => hint j k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]; ring
    rw [e]
    exact integral_nonneg fun ω => sq_nonneg _

/-- The symmetric square root `A = √S` of a positive semidefinite real matrix satisfies
`A Aᵀ = S`. -/
lemma cfcSqrt_mul_transpose {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * (CFC.sqrt S).transpose = S := by
  have hsym : (CFC.sqrt S).transpose = CFC.sqrt S := by
    have h := (CFC.sqrt_nonneg S).isSelfAdjoint.star_eq
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  rw [hsym]
  exact CFC.sqrt_mul_sqrt_self S hS.nonneg

end SqrtMat

/-! ### Theorem 2.1 against a Gaussian law given by a matrix -/

section Canonical

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The law `N(0, S)`, realized as the image of a standard Gaussian vector under `√S`. -/
noncomputable def sqrtGaussLaw (S : Matrix (Fin p) (Fin p) ℝ) : Measure (Fin p → ℝ) :=
  (gaussPi (Fin p)).map fun x => CFC.sqrt S *ᵥ x

instance (S : Matrix (Fin p) (Fin p) ℝ) : IsProbabilityMeasure (sqrtGaussLaw S) := by
  unfold sqrtGaussLaw; infer_instance

/-- The laws on the auxiliary space of `abs_rect_sub_gaussPi_le_rate`: block `0` carries the
law of `Xᵢ`, blocks `1` and `2` the Gaussian law with the second moments of `Xᵢ`. -/
noncomputable def copyLaw (P : Measure Ω) (X : Fin n → Ω → Fin p → ℝ) (k : Fin 3 × Fin n) :
    Measure (Fin p → ℝ) :=
  if k.1 = 0 then P.map (X k.2) else sqrtGaussLaw (secondMomentMat P (X k.2))

/-- The auxiliary space: `3n` independent vectors with laws `copyLaw P X`. -/
noncomputable def copyMeasure (P : Measure Ω) (X : Fin n → Ω → Fin p → ℝ) :
    Measure (Fin 3 × Fin n → Fin p → ℝ) :=
  Measure.pi (copyLaw P X)

instance (X : Fin n → Ω → Fin p → ℝ) (k : Fin 3 × Fin n) :
    IsProbabilityMeasure (copyLaw P X k) := by
  unfold copyLaw; split_ifs <;> infer_instance

instance (X : Fin n → Ω → Fin p → ℝ) : IsProbabilityMeasure (copyMeasure P X) := by
  unfold copyMeasure; infer_instance

omit [IsProbabilityMeasure P] in
/-- `E[(√S ξ)ⱼ (√S ξ)ₖ] = Sⱼₖ` for positive semidefinite `S`. -/
lemma integral_mul_sqrtGaussLaw {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (j k : Fin p) :
    ∫ y, y j * y k ∂sqrtGaussLaw S = S j k := by
  rw [sqrtGaussLaw, integral_map (continuous_mulVec _).aemeasurable (by fun_prop),
    integral_mulVec_mul_mulVec, cfcSqrt_mul_transpose hS]

omit [IsProbabilityMeasure P] in
lemma setIntegral_tail_eq {U : Ω → Fin p → ℝ} (hU : Measurable U) (T : ℝ) :
    ∫ ω in {ω | T < ‖U ω‖}, ‖U ω‖ ^ 3 ∂P
      = ∫ ω, ({y : Fin p → ℝ | T < ‖y‖}.indicator fun y => ‖y‖ ^ 3) (U ω) ∂P := by
  rw [← integral_indicator (measurableSet_lt measurable_const hU.norm)]
  rfl

/-- **[CCK17], Theorem 2.1, p. 2313, against `N(0, BBᵀ)`, with the Gaussian copies built.**
Let `X₁, …, Xₙ` be independent centered random vectors in `ℝᵖ` with `E‖Xᵢ‖³ < ∞`, (M.1)
`n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b > 0`, `n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ L`, `log p ≥ 1`, and let `B` be any matrix with
`BBᵀ = n⁻¹ ∑ᵢ E XᵢXᵢᵀ` (so `Bη`, `η` standard Gaussian, has the law of [CCK17]'s `S_n^Y`). Then,
with `K' = rectCLTKey b = 8 keyConst((√2 + 2)/√b)`, `L' = (1 + 12√3) L`,
`φₙ = K'⁻¹ (L'² log⁴ p/n)^{-1/6}` and `T = √n/(4 φₙ log p)`, for every `β > 0` and every
`v ≥ maxᵢⱼ E Xᵢⱼ²`,
`|P(a ≤ S^X ≤ c) − P(a ≤ Bη ≤ c)|
  ≤ 5K'² ((L'² log⁷ p/n)^{1/6} + (M_{n,X}(φₙ) + 2 · 96 p e^{v/(2β²)} β³ e^{-T/(2β)})/L')`.
No Gaussian vectors are assumed: the copies `Yᵢ`, `Wᵢ` of the proof are built on the auxiliary
space `copyMeasure P X`, and the Gaussian tail term `M_{n,Y}` is bounded through the moment
generating function (`tailMoment_le_of_gaussCopy`). -/
theorem abs_rect_sub_gaussPi_le_rate [NeZero p] {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P) (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {L : ℝ} (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ L)
    (hp : 1 ≤ Real.log p) {κ : Type*} [Fintype κ] (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k = (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j * X i ω k ∂P)
    {β v : ℝ} (hβ : 0 < β) (hv : ∀ i j, ∫ ω, X i ω j ^ 2 ∂P ≤ v) (a c : Fin p → ℝ) :
    |P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
      - (gaussPi κ).real {x | ∀ j, a j ≤ (B *ᵥ x) j ∧ (B *ᵥ x) j ≤ c j}|
      ≤ 5 * rectCLTKey b ^ 2
      * ((((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
        + (tailMoment P X (√(n : ℝ) / (4 * (rectCLTKey b
            * (((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹ * Real.log p))
          + 2 * (48 * β ^ 3 * rexp (-(√(n : ℝ) / (4 * (rectCLTKey b
            * (((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹ * Real.log p)
              / (2 * β))) * (p * (2 * rexp (v / (2 * β ^ 2))))))
          / ((1 + 12 * √3) * L)) := by
  set Q := copyMeasure P X with hQ
  have mp : ∀ (a : Fin 3) (i : Fin n), MeasurePreserving (fun z : Fin 3 × Fin n → Fin p → ℝ =>
      z (a, i)) Q (copyLaw P X (a, i)) := fun a i =>
    measurePreserving_eval (copyLaw P X) (a, i)
  set Xc : Fin 3 → Fin n → (Fin 3 × Fin n → Fin p → ℝ) → Fin p → ℝ := fun a i z => z (a, i)
    with hXcdef
  obtain ⟨hn, hL0⟩ := pos_of_moment_bounds hX hX3 hb hM1 hL
  have hm : ∀ i j, MemLp (fun ω => X i ω j) 2 P := fun i j => by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    refine ((integrable_const 1).add (hX3 i)).mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
    have hj : |X i ω j| ≤ ‖X i ω‖ := by
      have := norm_le_pi_norm (X i ω) j; rwa [Real.norm_eq_abs] at this
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ |X i ω j| := abs_nonneg _
    have h2 : X i ω j ^ 2 = |X i ω j| ^ 2 := (sq_abs _).symm
    have h3 : |X i ω j| ^ 3 ≤ ‖X i ω‖ ^ 3 := pow_le_pow_left₀ h0 hj 3
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|X i ω j| - 1), mul_nonneg h0 (sq_nonneg (|X i ω j| - 1))]
  have hPSD : ∀ i, (secondMomentMat P (X i)).PosSemidef := fun i =>
    posSemidef_secondMomentMat (hm i)
  have law0 : ∀ i, copyLaw P X (0, i) = P.map (X i) := fun i => by simp [copyLaw]
  have law1 : ∀ i, copyLaw P X (1, i) = sqrtGaussLaw (secondMomentMat P (X i)) := fun i => by
    simp [copyLaw]
  have law2 : ∀ i, copyLaw P X (2, i) = sqrtGaussLaw (secondMomentMat P (X i)) := fun i => by
    simp [copyLaw]
  have hint : ∀ a i {g : (Fin p → ℝ) → ℝ}, Measurable g →
      ∫ z, g (Xc a i z) ∂Q = ∫ y, g y ∂(copyLaw P X (a, i)) := by
    intro a i g hg
    rw [← (mp a i).map_eq, integral_map (mp a i).measurable.aemeasurable
      hg.aestronglyMeasurable]
  have hint0 : ∀ i {g : (Fin p → ℝ) → ℝ}, Measurable g →
      ∫ z, g (Xc 0 i z) ∂Q = ∫ ω, g (X i ω) ∂P := fun i g hg => by
    rw [hint 0 i hg, law0, integral_map (hX i).aemeasurable hg.aestronglyMeasurable]
  have hXc : ∀ a i, Measurable (Xc a i) := fun a i => (mp a i).measurable
  have hindQ : iIndepFun (fun k : Fin 3 × Fin n => ![Xc 0, Xc 1, Xc 2] k.1 k.2) Q := by
    have e : (fun k : Fin 3 × Fin n => ![Xc 0, Xc 1, Xc 2] k.1 k.2)
        = fun k (z : Fin 3 × Fin n → Fin p → ℝ) => id (z k) := by
      funext k z
      obtain ⟨a, i⟩ := k
      fin_cases a <;> rfl
    rw [e]
    exact iIndepFun_pi (μ := copyLaw P X) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hG : ∀ i, HasGaussianLaw (Xc 1 i) Q := fun i =>
    ⟨(hXc 1 i).aemeasurable, by
      rw [(mp 1 i).map_eq, law1]; exact isGaussian_map_mulVec _⟩
  have hlawW : ∀ i, Q.map (Xc 2 i) = Q.map (Xc 1 i) := fun i => by
    rw [(mp 2 i).map_eq, (mp 1 i).map_eq, law1, law2]
  have hX3c : ∀ i, Integrable (fun z => ‖Xc 0 i z‖ ^ 3) Q := fun i => by
    have := (mp 0 i).integrable_comp_of_integrable (g := fun y : Fin p → ℝ => ‖y‖ ^ 3)
      (by
        rw [law0]
        exact (integrable_map_measure (by fun_prop) (hX i).aemeasurable).2 (hX3 i))
    exact this
  have hX1c : ∀ i j, ∫ z, Xc 0 i z j ∂Q = 0 := fun i j => by
    rw [hint0 i (g := fun y => y j) (by fun_prop)]; exact hX1 i j
  have hY1c : ∀ i j, ∫ z, Xc 1 i z j ∂Q = 0 := fun i j => by
    rw [hint 1 i (g := fun y => y j) (by fun_prop), law1]
    exact integral_map_mulVec_coord _ j
  have hYYc : ∀ i j k, ∫ z, Xc 1 i z j * Xc 1 i z k ∂Q = ∫ z, Xc 0 i z j * Xc 0 i z k ∂Q :=
    fun i j k => by
      rw [hint 1 i (g := fun y => y j * y k) (by fun_prop),
        hint0 i (g := fun y => y j * y k) (by fun_prop), law1,
        integral_mul_sqrtGaussLaw (hPSD i)]
      rfl
  have hM1c : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ z, Xc 0 i z j ^ 2 ∂Q := fun j => by
    simp only [fun i => hint0 i (g := fun y => y j ^ 2) (by fun_prop)]; exact hM1 j
  have hLc : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ z, |Xc 0 i z j| ^ 3 ∂Q ≤ L := fun j => by
    simp only [fun i => hint0 i (g := fun y => |y j| ^ 3) (by fun_prop)]; exact hL j
  have h := abs_rect_sub_le_rate_gaussCopy (hXc 0) (hXc 1) (hXc 2)
    hindQ hG hlawW hX3c hX1c hY1c hYYc hb hM1c hLc hp a c
  rw [show 8 * keyConst ((√2 + 2) / √b) = rectCLTKey b from rfl] at h
  -- the law of `S^X` is the same on both spaces
  have hindQ0 : iIndepFun (Xc 0) Q :=
    hindQ.precomp (g := fun i : Fin n => ((0 : Fin 3), i)) fun _ _ h => (Prod.ext_iff.1 h).2
  have hjoint : Q.map (fun z i => Xc 0 i z) = P.map (fun ω i => X i ω) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hXc 0 i).aemeasurable).1 hindQ0,
      (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).1 hind]
    congr 1
    funext i
    rw [(mp 0 i).map_eq, law0]
  set F : (Fin n → Fin p → ℝ) → Fin p → ℝ := fun u => (√(n : ℝ))⁻¹ • ∑ i, u i with hF
  have hFm : Measurable F := by fun_prop
  have hRm := hFm (measurableSet_rect a c)
  have hlawX : Q.real {z | ∀ j, a j ≤ normSum (Xc 0) z j ∧ normSum (Xc 0) z j ≤ c j}
      = P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j} := by
    have h1 := map_measureReal_apply (μ := Q) (Measurable.of_eval fun i => hXc 0 i) hRm
    have h2 := map_measureReal_apply (μ := P) (Measurable.of_eval fun i => hX i) hRm
    rw [hjoint, h2] at h1
    exact h1.symm
  -- the law of `S^Y` is `Bη`
  have hindY : iIndepFun (Xc 1) Q := iIndepFun_Y_of_vecXYW hindQ
  have hBY : ∀ j k, (B * B.transpose) j k
      = (n : ℝ)⁻¹ * ∑ i, ∫ z, Xc 1 i z j * Xc 1 i z k ∂Q := fun j k => by
    rw [hB]
    simp only [hYYc, fun i => hint0 i (g := fun y => y j * y k) (by fun_prop)]
  rw [hlawX, measureReal_normSum_rect_eq (hXc 1) hindY hG hY1c B hBY a c] at h
  -- the tail terms
  set T := √(n : ℝ) / (4 * (rectCLTKey b
    * (((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹ * Real.log p) with hT
  have htail : tailSum Q (Xc 0) (Xc 1) (Xc 1) (rectCLTKey b
      * (((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹
      = tailMoment Q (Xc 0) T + tailMoment Q (Xc 1) T + tailMoment Q (Xc 1) T := rfl
  rw [htail] at h
  have hgm : Measurable ({y : Fin p → ℝ | T < ‖y‖}.indicator fun y => ‖y‖ ^ 3) :=
    (by fun_prop : Measurable fun y : Fin p → ℝ => ‖y‖ ^ 3).indicator
      (measurableSet_lt measurable_const measurable_norm)
  have hX0 : tailMoment Q (Xc 0) T = tailMoment P X T := by
    unfold tailMoment
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_tail_eq (hXc 0 i), setIntegral_tail_eq (hX i), hint0 i hgm]
  have hvc : ∀ i j, ∫ z, Xc 0 i z j ^ 2 ∂Q ≤ v := fun i j => by
    rw [hint0 i (g := fun y => y j ^ 2) (by fun_prop)]; exact hv i j
  have hY0 := tailMoment_le_of_gaussCopy hn (hXc 1) hG hY1c hYYc hβ hvc T
  rw [hX0] at h
  refine h.trans ?_
  have hsum : tailMoment P X T + tailMoment Q (Xc 1) T + tailMoment Q (Xc 1) T
      ≤ tailMoment P X T + 2 * (48 * β ^ 3 * rexp (-(T / (2 * β)))
        * (p * (2 * rexp (v / (2 * β ^ 2))))) := by linarith
  gcongr

end Canonical

/-! ### Truncation of a random vector -/

section Truncation

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The truncation map `y ↦ y 1{‖y‖ ≤ τ}` (sup norm). -/
noncomputable def truncFun (τ : ℝ) : (Fin p → ℝ) → Fin p → ℝ := {y | ‖y‖ ≤ τ}.indicator id

lemma measurable_truncFun (τ : ℝ) : Measurable (truncFun (p := p) τ) :=
  measurable_id.indicator (measurableSet_le measurable_norm measurable_const)

lemma truncFun_apply (τ : ℝ) (y : Fin p → ℝ) :
    truncFun τ y = if ‖y‖ ≤ τ then y else 0 := by
  simp only [truncFun, Set.indicator_apply, Set.mem_ofPred_eq, id]

lemma norm_truncFun_le {τ : ℝ} (hτ : 0 ≤ τ) (y : Fin p → ℝ) : ‖truncFun τ y‖ ≤ τ := by
  rw [truncFun_apply]; split_ifs with h
  · exact h
  · simpa using hτ

lemma truncFun_coord (τ : ℝ) (y : Fin p → ℝ) (j : Fin p) :
    truncFun τ y j = y j - (if τ < ‖y‖ then y j else 0) := by
  rw [truncFun_apply]; split_ifs with h1 h2 h2 <;> simp_all
  linarith

lemma truncFun_coord_mul (τ : ℝ) (y : Fin p → ℝ) (j k : Fin p) :
    truncFun τ y j * truncFun τ y k = y j * y k - (if τ < ‖y‖ then y j * y k else 0) := by
  rw [truncFun_apply]; split_ifs with h1 h2 h2 <;> simp_all
  linarith

/-- The mean `E[U 1{‖U‖ ≤ τ}]` of the truncated vector. -/
noncomputable def truncMean (P : Measure Ω) (τ : ℝ) (U : Ω → Fin p → ℝ) : Fin p → ℝ :=
  fun j => ∫ ω, truncFun τ (U ω) j ∂P

/-- The centered truncation `U 1{‖U‖ ≤ τ} − E[U 1{‖U‖ ≤ τ}]`. -/
noncomputable def truncVec (P : Measure Ω) (τ : ℝ) (U : Ω → Fin p → ℝ) (ω : Ω) : Fin p → ℝ :=
  truncFun τ (U ω) - truncMean P τ U

lemma measurable_truncVec (τ : ℝ) {U : Ω → Fin p → ℝ} (hU : Measurable U) :
    Measurable (truncVec P τ U) :=
  ((measurable_truncFun τ).comp hU).sub_const _

lemma abs_coord_le_norm' (y : Fin p → ℝ) (j : Fin p) : |y j| ≤ ‖y‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm y j

variable [IsProbabilityMeasure P]

lemma measurable_truncFun_coord (τ : ℝ) {U : Ω → Fin p → ℝ} (hU : Measurable U) (j : Fin p) :
    Measurable fun ω => truncFun τ (U ω) j :=
  (measurable_pi_apply j).comp ((measurable_truncFun τ).comp hU)

lemma integrable_truncFun_coord {τ : ℝ} (hτ : 0 ≤ τ) {U : Ω → Fin p → ℝ} (hU : Measurable U)
    (j : Fin p) : Integrable (fun ω => truncFun τ (U ω) j) P := by
  refine (integrable_const τ).mono' (measurable_truncFun_coord τ hU j).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_coord_le_norm' _ j).trans (norm_truncFun_le hτ _)

lemma abs_truncMean_le {τ : ℝ} (hτ : 0 ≤ τ) (U : Ω → Fin p → ℝ) (j : Fin p) :
    |truncMean P τ U j| ≤ τ := by
  unfold truncMean
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |truncFun τ (U ω) j| ∂P ≤ ∫ _ω, τ ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const τ)
          (ae_of_all _ fun ω => (abs_coord_le_norm' _ j).trans (norm_truncFun_le hτ _))
    _ = τ := by simp

lemma norm_truncVec_le {τ : ℝ} (hτ : 0 ≤ τ) (U : Ω → Fin p → ℝ) (ω : Ω) :
    ‖truncVec P τ U ω‖ ≤ 2 * τ := by
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => ?_
  rw [Real.norm_eq_abs, truncVec, Pi.sub_apply]
  have h1 := (abs_coord_le_norm' (truncFun τ (U ω)) j).trans (norm_truncFun_le hτ _)
  have h2 := abs_truncMean_le (P := P) hτ U j
  have h3 := abs_sub (truncFun τ (U ω) j) (truncMean P τ U j)
  linarith

lemma integral_truncVec {τ : ℝ} (hτ : 0 ≤ τ) {U : Ω → Fin p → ℝ} (hU : Measurable U) (j : Fin p) :
    ∫ ω, truncVec P τ U ω j ∂P = 0 := by
  simp only [truncVec, Pi.sub_apply]
  rw [integral_sub (integrable_truncFun_coord hτ hU j) (integrable_const _)]
  simp [truncMean]

omit [IsProbabilityMeasure P] in
/-- Pointwise tail bounds: for `x > τ > 0` and `q ≥ 2`, `1`, `x/τ` and `(x/τ)²` are at most
`(x/τ)^q`. -/
lemma tail_pointwise {x τ q : ℝ} (hτ : 0 < τ) (hq : 2 ≤ q) (hx : τ < x) :
    1 ≤ (x / τ) ^ q ∧ x ≤ τ * (x / τ) ^ q ∧ x ^ 2 ≤ τ ^ 2 * (x / τ) ^ q := by
  have hy : 1 ≤ x / τ := by rw [le_div_iff₀ hτ]; linarith
  have h1 : (x / τ) ^ (1 : ℝ) ≤ (x / τ) ^ q := Real.rpow_le_rpow_of_exponent_le hy (by linarith)
  have h2 : (x / τ) ^ (2 : ℝ) ≤ (x / τ) ^ q := Real.rpow_le_rpow_of_exponent_le hy hq
  rw [Real.rpow_one] at h1
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
  refine ⟨by linarith, ?_, ?_⟩
  · have : x = τ * (x / τ) := by field_simp
    calc x = τ * (x / τ) := this
      _ ≤ τ * (x / τ) ^ q := mul_le_mul_of_nonneg_left h1 hτ.le
  · have : x ^ 2 = τ ^ 2 * (x / τ) ^ 2 := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

omit [IsProbabilityMeasure P] in
/-- A set integral over the tail `{‖U‖ > τ}` of a function dominated there by `c (‖U‖/τ)^q`. -/
lemma setIntegral_tail_le {U : Ω → Fin p → ℝ} (hU : Measurable U) {τ q c : ℝ} (hτ : 0 ≤ τ)
    (hc : 0 ≤ c)
    (hi : Integrable (fun ω => (‖U ω‖ / τ) ^ q) P) {f : Ω → ℝ} (hf : Integrable f P)
    (h : ∀ ω, τ < ‖U ω‖ → f ω ≤ c * (‖U ω‖ / τ) ^ q) :
    ∫ ω in {ω | τ < ‖U ω‖}, f ω ∂P ≤ c * ∫ ω, (‖U ω‖ / τ) ^ q ∂P := by
  have hs : MeasurableSet {ω | τ < ‖U ω‖} := measurableSet_lt measurable_const hU.norm
  calc ∫ ω in {ω | τ < ‖U ω‖}, f ω ∂P ≤ ∫ ω in {ω | τ < ‖U ω‖}, c * (‖U ω‖ / τ) ^ q ∂P :=
        setIntegral_mono_on hf.integrableOn (hi.const_mul c).integrableOn hs fun ω hω => h ω hω
    _ ≤ ∫ ω, c * (‖U ω‖ / τ) ^ q ∂P :=
        setIntegral_le_integral (hi.const_mul c) (ae_of_all _ fun ω =>
          mul_nonneg hc (Real.rpow_nonneg (by positivity) _))
    _ = _ := integral_const_mul _ _

lemma measureReal_tail_le {U : Ω → Fin p → ℝ} (hU : Measurable U) {τ q : ℝ} (hτ : 0 < τ)
    (hq : 2 ≤ q) (hi : Integrable (fun ω => (‖U ω‖ / τ) ^ q) P) :
    P.real {ω | τ < ‖U ω‖} ≤ ∫ ω, (‖U ω‖ / τ) ^ q ∂P := by
  have h := setIntegral_tail_le hU hτ.le zero_le_one hi (integrable_const (1 : ℝ))
    fun ω hω => by rw [one_mul]; exact (tail_pointwise hτ hq hω).1
  rwa [setIntegral_const, smul_eq_mul, mul_one, one_mul] at h

lemma integrable_of_le_one_add_cube {U : Ω → Fin p → ℝ}
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) {f : Ω → ℝ} (hf : Measurable f)
    (h : ∀ ω, |f ω| ≤ 1 + ‖U ω‖ ^ 3) : Integrable f P :=
  ((integrable_const 1).add hU3).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h ω)

omit [IsProbabilityMeasure P] in
lemma le_one_add_cube {x : ℝ} (hx : 0 ≤ x) : x ≤ 1 + x ^ 3 ∧ x ^ 2 ≤ 1 + x ^ 3 := by
  constructor <;> nlinarith [sq_nonneg (x - 1), mul_nonneg hx (sq_nonneg (x - 1))]

lemma integrable_coord_of_cube {U : Ω → Fin p → ℝ} (hU : Measurable U)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (j : Fin p) :
    Integrable (fun ω => U ω j) P :=
  integrable_of_le_one_add_cube hU3 (by fun_prop) fun ω =>
    (abs_coord_le_norm' _ j).trans (le_one_add_cube (norm_nonneg _)).1

lemma integrable_coord_mul_of_cube {U : Ω → Fin p → ℝ} (hU : Measurable U)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (j k : Fin p) :
    Integrable (fun ω => U ω j * U ω k) P :=
  integrable_of_le_one_add_cube hU3 (by fun_prop) fun ω => by
    rw [abs_mul]
    have hj := abs_coord_le_norm' (U ω) j
    have hk := abs_coord_le_norm' (U ω) k
    have := (le_one_add_cube (norm_nonneg (U ω))).2
    nlinarith [abs_nonneg (U ω j), abs_nonneg (U ω k)]

lemma integrable_abs_coord_cube_of_cube {U : Ω → Fin p → ℝ} (hU : Measurable U)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (j : Fin p) :
    Integrable (fun ω => |U ω j| ^ 3) P :=
  integrable_of_le_one_add_cube hU3 (by fun_prop) fun ω => by
    rw [abs_of_nonneg (by positivity)]
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm' (U ω) j) 3
    linarith

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma truncFun_coord_eq_indicator (τ : ℝ) (U : Ω → Fin p → ℝ) (j : Fin p) (ω : Ω) :
    truncFun τ (U ω) j = U ω j - {ω | τ < ‖U ω‖}.indicator (fun ω => U ω j) ω := by
  rw [truncFun_coord, Set.indicator_apply]; rfl

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma truncFun_mul_eq_indicator (τ : ℝ) (U : Ω → Fin p → ℝ) (j k : Fin p) (ω : Ω) :
    truncFun τ (U ω) j * truncFun τ (U ω) k
      = U ω j * U ω k - {ω | τ < ‖U ω‖}.indicator (fun ω => U ω j * U ω k) ω := by
  rw [truncFun_coord_mul, Set.indicator_apply]; rfl

/-- `E[U 1{‖U‖ ≤ τ}] = −E[U 1{‖U‖ > τ}]` for centered `U`. -/
lemma truncMean_eq_neg {U : Ω → Fin p → ℝ} (hU : Measurable U)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (h0 : ∀ j, ∫ ω, U ω j ∂P = 0) (τ : ℝ)
    (j : Fin p) : truncMean P τ U j = -∫ ω in {ω | τ < ‖U ω‖}, U ω j ∂P := by
  have hs : MeasurableSet {ω | τ < ‖U ω‖} := measurableSet_lt measurable_const hU.norm
  have hi := integrable_coord_of_cube hU hU3 j
  simp only [truncMean, truncFun_coord_eq_indicator]
  rw [integral_sub hi (hi.indicator hs), integral_indicator hs, h0 j, zero_sub]

/-- **The truncated mean is small**: `|E[Uⱼ 1{‖U‖ ≤ τ}]| ≤ τ E(‖U‖/τ)^q` for centered `U`,
`τ > 0`, `q ≥ 2`. -/
lemma abs_truncMean_le_tail {U : Ω → Fin p → ℝ} (hU : Measurable U)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (h0 : ∀ j, ∫ ω, U ω j ∂P = 0) {τ q : ℝ}
    (hτ : 0 < τ) (hq : 2 ≤ q) (hi : Integrable (fun ω => (‖U ω‖ / τ) ^ q) P) (j : Fin p) :
    |truncMean P τ U j| ≤ τ * ∫ ω, (‖U ω‖ / τ) ^ q ∂P := by
  rw [truncMean_eq_neg hU hU3 h0 τ j, abs_neg]
  refine (abs_integral_le_integral_abs).trans ?_
  exact setIntegral_tail_le hU hτ.le hτ.le hi (integrable_coord_of_cube hU hU3 j).abs fun ω hω =>
    (abs_coord_le_norm' _ j).trans (tail_pointwise hτ hq hω).2.1

lemma integral_truncFun_mul {U : Ω → Fin p → ℝ} (hU : Measurable U)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (τ : ℝ) (j k : Fin p) :
    ∫ ω, truncFun τ (U ω) j * truncFun τ (U ω) k ∂P
      = ∫ ω, U ω j * U ω k ∂P - ∫ ω in {ω | τ < ‖U ω‖}, U ω j * U ω k ∂P := by
  have hs : MeasurableSet {ω | τ < ‖U ω‖} := measurableSet_lt measurable_const hU.norm
  have hi := integrable_coord_mul_of_cube hU hU3 j k
  simp only [truncFun_mul_eq_indicator]
  rw [integral_sub hi (hi.indicator hs), integral_indicator hs]

lemma integral_truncVec_mul {U : Ω → Fin p → ℝ} (hU : Measurable U) {τ : ℝ} (hτ : 0 ≤ τ)
    (j k : Fin p) :
    ∫ ω, truncVec P τ U ω j * truncVec P τ U ω k ∂P
      = ∫ ω, truncFun τ (U ω) j * truncFun τ (U ω) k ∂P
        - truncMean P τ U j * truncMean P τ U k := by
  have ij := integrable_truncFun_coord (P := P) hτ hU j
  have ik := integrable_truncFun_coord (P := P) hτ hU k
  have ijk : Integrable (fun ω => truncFun τ (U ω) j * truncFun τ (U ω) k) P := by
    refine (integrable_const (τ * τ)).mono' (by
      exact ((measurable_truncFun_coord τ hU j).mul
        (measurable_truncFun_coord τ hU k)).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((abs_coord_le_norm' _ j).trans (norm_truncFun_le hτ _))
      ((abs_coord_le_norm' _ k).trans (norm_truncFun_le hτ _)) (abs_nonneg _) hτ
  have e : (fun ω => truncVec P τ U ω j * truncVec P τ U ω k)
      = fun ω => truncFun τ (U ω) j * truncFun τ (U ω) k
        - truncMean P τ U k * truncFun τ (U ω) j - truncMean P τ U j * truncFun τ (U ω) k
        + truncMean P τ U j * truncMean P τ U k := by
    funext ω; simp only [truncVec, Pi.sub_apply]; ring
  have h1 : Integrable (fun ω => truncFun τ (U ω) j * truncFun τ (U ω) k
      - truncMean P τ U k * truncFun τ (U ω) j) P := ijk.sub (ij.const_mul _)
  have h2 : Integrable (fun ω => truncFun τ (U ω) j * truncFun τ (U ω) k
      - truncMean P τ U k * truncFun τ (U ω) j - truncMean P τ U j * truncFun τ (U ω) k) P :=
    h1.sub (ik.const_mul _)
  rw [e, integral_add h2 (integrable_const _), integral_sub h1 (ik.const_mul _),
    integral_sub ijk (ij.const_mul _), integral_const_mul, integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  change _ - _ * truncMean P τ U j - _ * truncMean P τ U k + _ = _
  ring

/-- **Second moments after truncation.** For centered `U` with `E‖U‖³ < ∞`, `τ > 0`, `q ≥ 2`
and `ρ = E(‖U‖/τ)^q`, `|E UⱼUₖ − E ŨⱼŨₖ| ≤ τ² ρ + (τ ρ)²`, where `Ũ = truncVec P τ U`. -/
lemma abs_integral_mul_sub_truncVec_le {U : Ω → Fin p → ℝ} (hU : Measurable U)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (h0 : ∀ j, ∫ ω, U ω j ∂P = 0) {τ q : ℝ}
    (hτ : 0 < τ) (hq : 2 ≤ q) (hi : Integrable (fun ω => (‖U ω‖ / τ) ^ q) P) (j k : Fin p) :
    |∫ ω, U ω j * U ω k ∂P - ∫ ω, truncVec P τ U ω j * truncVec P τ U ω k ∂P|
      ≤ τ ^ 2 * ∫ ω, (‖U ω‖ / τ) ^ q ∂P + (τ * ∫ ω, (‖U ω‖ / τ) ^ q ∂P) ^ 2 := by
  rw [integral_truncVec_mul hU hτ.le, integral_truncFun_mul hU hU3]
  have hs : |∫ ω in {ω | τ < ‖U ω‖}, U ω j * U ω k ∂P| ≤ τ ^ 2 * ∫ ω, (‖U ω‖ / τ) ^ q ∂P := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine setIntegral_tail_le hU hτ.le (by positivity) hi
      (integrable_coord_mul_of_cube hU hU3 j k).abs fun ω hω => ?_
    rw [abs_mul]
    have hj := abs_coord_le_norm' (U ω) j
    have hk := abs_coord_le_norm' (U ω) k
    have h2 := (tail_pointwise hτ hq hω).2.2
    nlinarith [abs_nonneg (U ω j), abs_nonneg (U ω k)]
  have hmj := abs_truncMean_le_tail hU hU3 h0 hτ hq hi j
  have hmk := abs_truncMean_le_tail hU hU3 h0 hτ hq hi k
  have hρ : 0 ≤ ∫ ω, (‖U ω‖ / τ) ^ q ∂P :=
    integral_nonneg fun ω => Real.rpow_nonneg (by positivity) _
  have hm : |truncMean P τ U j * truncMean P τ U k| ≤ (τ * ∫ ω, (‖U ω‖ / τ) ^ q ∂P) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hmj hmk (abs_nonneg _) (by positivity)
  have e : ∫ ω, U ω j * U ω k ∂P - (∫ ω, U ω j * U ω k ∂P
      - ∫ ω in {ω | τ < ‖U ω‖}, U ω j * U ω k ∂P - truncMean P τ U j * truncMean P τ U k)
      = ∫ ω in {ω | τ < ‖U ω‖}, U ω j * U ω k ∂P + truncMean P τ U j * truncMean P τ U k := by
    ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hs hm)

/-- Truncation does not increase second moments: `E Ũⱼ² ≤ E Uⱼ²`. -/
lemma integral_truncVec_sq_le {U : Ω → Fin p → ℝ} (hU : Measurable U)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) {τ : ℝ} (hτ : 0 ≤ τ) (j : Fin p) :
    ∫ ω, truncVec P τ U ω j ^ 2 ∂P ≤ ∫ ω, U ω j ^ 2 ∂P := by
  simp only [sq]
  rw [integral_truncVec_mul hU hτ, integral_truncFun_mul hU hU3]
  have h1 : 0 ≤ ∫ ω in {ω | τ < ‖U ω‖}, U ω j * U ω j ∂P :=
    setIntegral_nonneg (measurableSet_lt measurable_const hU.norm) fun ω _ => mul_self_nonneg _
  nlinarith [mul_self_nonneg (truncMean P τ U j)]

/-- **Third moments after truncation**: `E|Ũⱼ|³ ≤ 4 E|Uⱼ|³ + 4 (τ ρ)³`, `ρ = E(‖U‖/τ)^q`. -/
lemma integral_abs_truncVec_cube_le {U : Ω → Fin p → ℝ} (hU : Measurable U)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (h0 : ∀ j, ∫ ω, U ω j ∂P = 0) {τ q : ℝ}
    (hτ : 0 < τ) (hq : 2 ≤ q) (hi : Integrable (fun ω => (‖U ω‖ / τ) ^ q) P) (j : Fin p) :
    ∫ ω, |truncVec P τ U ω j| ^ 3 ∂P
      ≤ 4 * ∫ ω, |U ω j| ^ 3 ∂P + 4 * (τ * ∫ ω, (‖U ω‖ / τ) ^ q ∂P) ^ 3 := by
  set m := τ * ∫ ω, (‖U ω‖ / τ) ^ q ∂P
  have hmj : |truncMean P τ U j| ≤ m := abs_truncMean_le_tail hU hU3 h0 hτ hq hi j
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hmj
  have hpt : ∀ ω, |truncVec P τ U ω j| ^ 3 ≤ 4 * |U ω j| ^ 3 + 4 * m ^ 3 := fun ω => by
    have ht : |truncFun τ (U ω) j| ≤ |U ω j| := by
      rw [truncFun_apply]; split_ifs <;> simp
    have h1 : |truncVec P τ U ω j| ≤ |U ω j| + m := by
      simp only [truncVec, Pi.sub_apply]
      have := abs_sub (truncFun τ (U ω) j) (truncMean P τ U j)
      linarith
    have ha := abs_nonneg (U ω j)
    have h2 : |truncVec P τ U ω j| ^ 3 ≤ (|U ω j| + m) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 3
    nlinarith [sq_nonneg (|U ω j| - m), mul_nonneg (add_nonneg ha hm0) (sq_nonneg (|U ω j| - m))]
  have hiU := integrable_abs_coord_cube_of_cube hU hU3 j
  have hiV : Integrable (fun ω => |truncVec P τ U ω j| ^ 3) P := by
    refine (integrable_const ((2 * τ) ^ 3)).mono' (by
      have := measurable_truncVec (P := P) τ hU
      fun_prop) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le_norm' _ j).trans
      (norm_truncVec_le hτ.le U ω)) 3
  calc ∫ ω, |truncVec P τ U ω j| ^ 3 ∂P ≤ ∫ ω, (4 * |U ω j| ^ 3 + 4 * m ^ 3) ∂P :=
        integral_mono hiV ((hiU.const_mul 4).add (integrable_const _)) hpt
    _ = _ := by
        rw [integral_add (hiU.const_mul 4) (integrable_const _), integral_const_mul,
          integral_const]
        simp

end Truncation

/-! ### Truncating the summands and shifting a rectangle -/

section Steps

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The deterministic shift `n^{-1/2} ∑ᵢ E[Xᵢ 1{‖Xᵢ‖ ≤ τ}]` produced by centring the truncated
summands. -/
noncomputable def truncShift (P : Measure Ω) (τ : ℝ) (X : Fin n → Ω → Fin p → ℝ) : Fin p → ℝ :=
  (√(n : ℝ))⁻¹ • ∑ i, truncMean P τ (X i)

omit [IsProbabilityMeasure P] in
lemma normSum_eq_truncVec_add {X : Fin n → Ω → Fin p → ℝ} {τ : ℝ} {ω : Ω}
    (h : ∀ i, ‖X i ω‖ ≤ τ) :
    normSum X ω = normSum (fun i => truncVec P τ (X i)) ω + truncShift P τ X := by
  have e : ∀ i, truncVec P τ (X i) ω = X i ω - truncMean P τ (X i) := fun i => by
    simp only [truncVec, truncFun_apply, h i, ite_true]
  simp only [normSum, truncShift, e, Finset.sum_sub_distrib, smul_sub]
  abel

/-- **Step 1: truncation.** For any `τ`, replacing `S^X` by the normalized sum of the centered
truncations `X̃ᵢ = truncVec P τ Xᵢ` and the rectangle `[a, c]` by `[a − μ, c − μ]`
(`μ = truncShift P τ X`) changes the probability by at most `∑ᵢ P(‖Xᵢ‖ > τ)`. -/
lemma abs_rect_sub_truncVec_le (X : Fin n → Ω → Fin p → ℝ) (τ : ℝ) (a c : Fin p → ℝ) :
    |P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
      - P.real {ω | ∀ j, a j - truncShift P τ X j
          ≤ normSum (fun i => truncVec P τ (X i)) ω j
          ∧ normSum (fun i => truncVec P τ (X i)) ω j ≤ c j - truncShift P τ X j}|
      ≤ ∑ i, P.real {ω | τ < ‖X i ω‖} := by
  set A := {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
  set B := {ω | ∀ j, a j - truncShift P τ X j ≤ normSum (fun i => truncVec P τ (X i)) ω j
    ∧ normSum (fun i => truncVec P τ (X i)) ω j ≤ c j - truncShift P τ X j}
  set G := ⋃ i, {ω | τ < ‖X i ω‖}
  have hAB : ∀ ω, ω ∉ G → (ω ∈ A ↔ ω ∈ B) := fun ω hω => by
    have h : ∀ i, ‖X i ω‖ ≤ τ := fun i => by
      by_contra h'
      exact hω (Set.mem_iUnion.2 ⟨i, lt_of_not_ge h'⟩)
    have e := normSum_eq_truncVec_add (P := P) h
    simp only [A, B, Set.mem_ofPred_eq, e, Pi.add_apply]
    refine forall_congr' fun j => ?_
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hA : A ⊆ B ∪ G := fun ω hω => by
    by_cases hG : ω ∈ G
    · exact Or.inr hG
    · exact Or.inl ((hAB ω hG).1 hω)
  have hB : B ⊆ A ∪ G := fun ω hω => by
    by_cases hG : ω ∈ G
    · exact Or.inr hG
    · exact Or.inl ((hAB ω hG).2 hω)
  have hGle : P.real G ≤ ∑ i, P.real {ω | τ < ‖X i ω‖} := measureReal_iUnion_fintype_le _
  have h1 : P.real A ≤ P.real B + P.real G :=
    (measureReal_mono hA).trans (measureReal_union_le _ _)
  have h2 : P.real B ≤ P.real A + P.real G :=
    (measureReal_mono hB).trans (measureReal_union_le _ _)
  rw [abs_le]
  constructor <;> linarith

omit [IsProbabilityMeasure P] in
/-- **Step 4: shifting a rectangle.** If `S` satisfies the rectangle anti-concentration bound
`P(a − t ≤ S ≤ c + t) − P(a ≤ S ≤ c) ≤ K t` for all `a, c` and `t ≥ 0`, and `|μⱼ| ≤ t` for
all `j`, then `|P(a − μ ≤ S ≤ c − μ) − P(a ≤ S ≤ c)| ≤ K t`. -/
lemma abs_rect_shift_sub_le {S : Ω → Fin p → ℝ} {K : ℝ}
    (hac : ∀ (a c : Fin p → ℝ) (t : ℝ), 0 ≤ t →
      P.real {ω | ∀ j, a j - t ≤ S ω j ∧ S ω j ≤ c j + t}
        - P.real {ω | ∀ j, a j ≤ S ω j ∧ S ω j ≤ c j} ≤ K * t)
    [IsFiniteMeasure P] {μ : Fin p → ℝ} {t : ℝ} (ht : 0 ≤ t) (hμ : ∀ j, |μ j| ≤ t)
    (a c : Fin p → ℝ) :
    |P.real {ω | ∀ j, a j - μ j ≤ S ω j ∧ S ω j ≤ c j - μ j}
      - P.real {ω | ∀ j, a j ≤ S ω j ∧ S ω j ≤ c j}| ≤ K * t := by
  have h1 := hac a c t ht
  have h2 := hac (a - μ) (c - μ) t ht
  have s1 : {ω | ∀ j, a j - μ j ≤ S ω j ∧ S ω j ≤ c j - μ j}
      ⊆ {ω | ∀ j, a j - t ≤ S ω j ∧ S ω j ≤ c j + t} := fun ω hω j => by
    have := hω j; have := abs_le.1 (hμ j); constructor <;> linarith
  have s2 : {ω | ∀ j, a j ≤ S ω j ∧ S ω j ≤ c j}
      ⊆ {ω | ∀ j, (a - μ) j - t ≤ S ω j ∧ S ω j ≤ (c - μ) j + t} := fun ω hω j => by
    have := hω j; have := abs_le.1 (hμ j)
    simp only [Pi.sub_apply]; constructor <;> linarith
  have m1 := measureReal_mono (μ := P) s1
  have m2 := measureReal_mono (μ := P) s2
  simp only [Pi.sub_apply] at h2 m2
  rw [abs_le]
  constructor <;> linarith

end Steps

/-! ### Averaged second-moment matrices and the exponent bookkeeping -/

section Algebra

/-- The square root of the averaged second-moment matrix `n⁻¹ ∑ᵢ E UᵢUᵢᵀ`. -/
noncomputable def avgCovSqrt {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Fin n → Ω → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  CFC.sqrt ((n : ℝ)⁻¹ • ∑ i, secondMomentMat P (U i))

lemma avgCovSqrt_mul_transpose {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Fin n → Ω → Fin p → ℝ} (hm : ∀ i j, MemLp (fun ω => U i ω j) 2 P) (j k : Fin p) :
    (avgCovSqrt P U * (avgCovSqrt P U).transpose) j k
      = (n : ℝ)⁻¹ * ∑ i, ∫ ω, U i ω j * U i ω k ∂P := by
  have hS : ((n : ℝ)⁻¹ • ∑ i, secondMomentMat P (U i)).PosSemidef :=
    (Matrix.posSemidef_sum Finset.univ fun i _ => posSemidef_secondMomentMat (hm i)).smul
      (inv_nonneg.2 (Nat.cast_nonneg n))
  rw [avgCovSqrt, cfcSqrt_mul_transpose hS]
  simp [Matrix.sum_apply, secondMomentMat]

lemma sum_sq_avgCovSqrt {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Fin n → Ω → Fin p → ℝ} (hm : ∀ i j, MemLp (fun ω => U i ω j) 2 P) (j : Fin p) :
    ∑ k, avgCovSqrt P U j k ^ 2 = (n : ℝ)⁻¹ * ∑ i, ∫ ω, U i ω j ^ 2 ∂P := by
  have h := avgCovSqrt_mul_transpose hm j j
  rw [Matrix.mul_apply] at h
  simp only [Matrix.transpose_apply, ← sq] at h
  rw [h]

/-- **The exponent identity behind the truncation level.** Let `δ³ = B² Λ³/n^{1-2/q}` and
`τ = δ √n/(ℓ √ℓ)` with `1 ≤ ℓ ≤ Λ`, `n, B, δ, q > 0`. Then `n (B/τ)^q ≤ δ^{q/2}`. -/
lemma mul_div_truncLevel_rpow_le {B δ ℓ Λ n q : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hℓ1 : 1 ≤ ℓ)
    (hℓΛ : ℓ ≤ Λ) (hn : 0 < n) (hq : 0 < q)
    (hδ3 : δ ^ 3 = B ^ 2 * Λ ^ 3 / n ^ (1 - 2 / q)) :
    n * (B / (δ * √n / (ℓ * √ℓ))) ^ q ≤ δ ^ (q / 2) := by
  have hℓ : 0 < ℓ := by linarith
  have hΛ : 0 < Λ := by linarith
  have hτ : 0 < δ * √n / (ℓ * √ℓ) := by positivity
  have hlhs : 0 < n * (B / (δ * √n / (ℓ * √ℓ))) ^ q := by positivity
  rw [← Real.log_le_log_iff hlhs (by positivity),
    Real.log_mul hn.ne' (Real.rpow_pos_of_pos (div_pos hB hτ) q).ne',
    Real.log_rpow (by positivity), Real.log_rpow hδ, Real.log_div hB.ne' hτ.ne',
    Real.log_div (by positivity) (by positivity), Real.log_mul hδ.ne' (by positivity),
    Real.log_mul hℓ.ne' (by positivity), Real.log_sqrt hn.le, Real.log_sqrt hℓ.le]
  have lδ : 3 * Real.log δ = 2 * Real.log B + 3 * Real.log Λ - (1 - 2 / q) * Real.log n := by
    have := congrArg Real.log hδ3
    rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hn] at this
    push_cast at this; linarith
  have hlℓΛ : Real.log ℓ ≤ Real.log Λ := Real.log_le_log hℓ hℓΛ
  have key : q * Real.log B
      = 3 * q / 2 * Real.log δ - 3 * q / 2 * Real.log Λ + (q / 2 - 1) * Real.log n := by
    have : q * (2 * Real.log B) = q * (3 * Real.log δ - 3 * Real.log Λ
        + (1 - 2 / q) * Real.log n) := by rw [lδ]; ring
    field_simp at this ⊢
    linarith
  have h3 : 3 * q / 2 * Real.log ℓ ≤ 3 * q / 2 * Real.log Λ :=
    mul_le_mul_of_nonneg_left hlℓΛ (by linarith)
  nlinarith

end Algebra

/-! ### Bookkeeping for the truncation level `τ = D₂ √n/(log p)^{3/2}` -/

section TruncAlgebra

lemma rpow_seven_halves {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : ℓ ^ (7 / 2 : ℝ) = ℓ ^ 3 * √ℓ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add' hℓ (by norm_num)]
  norm_num

/-- The covariance perturbation: if `τ² = δ² n/ℓ³`, `nρ ≤ 2δ`, `0 < δ ≤ 1`, `n ≥ 1`, `ℓ ≥ 1`
and `ρ ≥ 0`, then `τ² ρ + (τ ρ)² ≤ 6 δ³/ℓ³`. -/
lemma trunc_cov_le {τ ρ δ ℓ n : ℝ} (hτ2 : τ ^ 2 = δ ^ 2 * n / ℓ ^ 3) (hnρ : n * ρ ≤ 2 * δ)
    (hρ0 : 0 ≤ ρ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn1 : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    τ ^ 2 * ρ + (τ * ρ) ^ 2 ≤ 6 * δ ^ 3 / ℓ ^ 3 := by
  have hn : 0 < n := by linarith
  have hℓ3 : 0 < ℓ ^ 3 := by positivity
  have hnρ0 : 0 ≤ n * ρ := by positivity
  have e : τ ^ 2 * ρ + (τ * ρ) ^ 2 = (δ ^ 2 * (n * ρ) + δ ^ 2 * (n * ρ) ^ 2 / n) / ℓ ^ 3 := by
    rw [mul_pow, hτ2]; field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hℓ3.le
  have a1 : δ ^ 2 * (n * ρ) ≤ δ ^ 2 * (2 * δ) := mul_le_mul_of_nonneg_left hnρ (by positivity)
  have a2 : δ ^ 2 * (n * ρ) ^ 2 / n ≤ δ ^ 2 * (2 * δ) ^ 2 := by
    rw [div_le_iff₀ hn]
    have h1 : (n * ρ) ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ hnρ0 hnρ 2
    have h2 : δ ^ 2 * (n * ρ) ^ 2 ≤ δ ^ 2 * (2 * δ) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : δ ^ 2 * (2 * δ) ^ 2 ≤ δ ^ 2 * (2 * δ) ^ 2 * n :=
      le_mul_of_one_le_right (by positivity) hn1
    linarith
  have a3 : δ ^ 2 * (2 * δ) ^ 2 ≤ 4 * δ ^ 3 := by
    have : δ ^ 4 ≤ δ ^ 3 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num : 3 ≤ 4)
    nlinarith
  nlinarith

/-- The Gaussian comparison term: if `0 ≤ Δ ≤ 6δ³/ℓ³`, `δ > 0`, `ℓ ≥ 1` and
`1 ≤ ℓ₂ ≤ 2ℓ`, then `compRate b Δ ℓ₂ ≤ (c₂/2 + c₁ + 2)(288/b)^{1/3} δ`. -/
lemma compRate_le_of_trunc {b Δ δ ℓ ℓ₂ : ℝ} (hb : 0 < b) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ 6 * δ ^ 3 / ℓ ^ 3) (hδ0 : 0 < δ) (hℓ : 1 ≤ ℓ) (hℓ₂1 : 1 ≤ ℓ₂)
    (hℓ₂ : ℓ₂ ≤ 2 * ℓ) :
    compRate b Δ ℓ₂ ≤ (GaussianComparisonMax.stepC₂ / 2 + GaussianComparisonMax.stepC₁ + 2)
      * (288 / b) ^ (1 / 3 : ℝ) * δ := by
  unfold compRate
  have hC0 : 0 ≤ GaussianComparisonMax.stepC₂ / 2 + GaussianComparisonMax.stepC₁ + 2 := by
    have := GaussianComparisonMax.stepC₁_nonneg
    have := GaussianComparisonMax.stepC₂_nonneg
    positivity
  suffices h : (((√(2 * ℓ₂) + 2) / √b) ^ 2 * Δ * ℓ₂) ^ (1 / 3 : ℝ)
      ≤ (288 / b) ^ (1 / 3 : ℝ) * δ by
    rw [mul_assoc _ ((288 / b) ^ (1 / 3 : ℝ)) δ]
    exact mul_le_mul_of_nonneg_left h hC0
  have hs : 0 ≤ √(2 * ℓ₂) := Real.sqrt_nonneg _
  have hs2 : √(2 * ℓ₂) ^ 2 = 2 * ℓ₂ := Real.sq_sqrt (by linarith)
  have hsb : √b ^ 2 = b := Real.sq_sqrt hb.le
  have hsb0 : 0 < √b := Real.sqrt_pos.2 hb
  have hin : ((√(2 * ℓ₂) + 2) / √b) ^ 2 * Δ * ℓ₂ ≤ 288 / b * δ ^ 3 := by
    rw [div_pow, hsb]
    have h1 : (√(2 * ℓ₂) + 2) ^ 2 ≤ 12 * ℓ₂ := by nlinarith [sq_nonneg (√(2 * ℓ₂) - 2)]
    have hℓ3 : 1 ≤ ℓ ^ 3 := one_le_pow₀ hℓ
    have h2 : Δ * ℓ ^ 3 ≤ 6 * δ ^ 3 := by
      rw [le_div_iff₀ (by positivity)] at hΔ; linarith
    have h3 : (√(2 * ℓ₂) + 2) ^ 2 * Δ * ℓ₂ ≤ 12 * ℓ₂ * Δ * ℓ₂ := by
      have := mul_le_mul_of_nonneg_right h1 hΔ0
      nlinarith
    have h4 : 12 * ℓ₂ * Δ * ℓ₂ ≤ 48 * ℓ ^ 2 * Δ := by
      have : ℓ₂ ^ 2 ≤ (2 * ℓ) ^ 2 := pow_le_pow_left₀ (by linarith) hℓ₂ 2
      nlinarith
    have h5 : 48 * ℓ ^ 2 * Δ ≤ 288 * δ ^ 3 := by
      have : ℓ ^ 2 * Δ ≤ ℓ ^ 3 * Δ := by
        have : ℓ ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ hℓ (by norm_num)
        exact mul_le_mul_of_nonneg_right this hΔ0
      nlinarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hb, div_mul_eq_mul_div,
      div_mul_cancel₀ _ hb.ne']
    linarith
  calc (((√(2 * ℓ₂) + 2) / √b) ^ 2 * Δ * ℓ₂) ^ (1 / 3 : ℝ)
      ≤ (288 / b * δ ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hin (by norm_num)
    _ = (288 / b) ^ (1 / 3 : ℝ) * δ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hδ0.le]
        norm_num

/-- The shift term: with `τ = δ √n/(ℓ √ℓ)`, `nρ ≤ 2δ`, `0 < δ ≤ 1`, `ℓ ≥ 1`, `ℓ₂ ≤ 2ℓ`,
`(√2 + 2)/√b · √ℓ₂ · √n τ ρ ≤ 2√2 (√2 + 2)/√b · δ`. -/
lemma shift_le_of_trunc {b δ ℓ ℓ₂ n ρ : ℝ} (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hℓ : 1 ≤ ℓ) (hℓ₂ : ℓ₂ ≤ 2 * ℓ) (hn : 0 < n) (hρ0 : 0 ≤ ρ)
    (hnρ : n * ρ ≤ 2 * δ) :
    (√2 + 2) / √b * √ℓ₂ * (√n * (δ * √n / (ℓ * √ℓ) * ρ)) ≤ 2 * √2 * (√2 + 2) / √b * δ := by
  have hsℓ : 1 ≤ √ℓ := Real.one_le_sqrt.2 hℓ
  have hsn : √n * √n = n := Real.mul_self_sqrt hn.le
  have hℓ0 : 0 < ℓ := by linarith
  have e : √n * (δ * √n / (ℓ * √ℓ) * ρ) = δ * (n * ρ) / (ℓ * √ℓ) := by
    have : √n * (δ * √n / (ℓ * √ℓ) * ρ) = δ * ((√n * √n) * ρ) / (ℓ * √ℓ) := by ring
    rw [this, hsn]
  have h2 : √ℓ₂ ≤ √2 * √ℓ := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hℓ₂
  have hsℓ2 : √ℓ * √ℓ = ℓ := Real.mul_self_sqrt hℓ0.le
  have h3 : √ℓ₂ * (δ * (n * ρ) / (ℓ * √ℓ)) ≤ 2 * √2 * δ := by
    have hnum : δ * (n * ρ) ≤ δ * (2 * δ) := mul_le_mul_of_nonneg_left hnρ hδ0.le
    have h4 : δ * (2 * δ) ≤ 2 * δ := by nlinarith
    have hq0 : 0 ≤ δ * (n * ρ) / (ℓ * √ℓ) := by positivity
    calc √ℓ₂ * (δ * (n * ρ) / (ℓ * √ℓ)) ≤ √2 * √ℓ * (δ * (n * ρ) / (ℓ * √ℓ)) :=
          mul_le_mul_of_nonneg_right h2 hq0
      _ = √2 * (δ * (n * ρ)) / ℓ := by field_simp
      _ ≤ √2 * (δ * (n * ρ)) := div_le_self (by positivity) hℓ
      _ ≤ √2 * (2 * δ) := mul_le_mul_of_nonneg_left (hnum.trans h4) (by positivity)
      _ = 2 * √2 * δ := by ring
  rw [e]
  have hc : 0 ≤ (√2 + 2) / √b := by positivity
  calc (√2 + 2) / √b * √ℓ₂ * (δ * (n * ρ) / (ℓ * √ℓ))
      = (√2 + 2) / √b * (√ℓ₂ * (δ * (n * ρ) / (ℓ * √ℓ))) := by ring
    _ ≤ (√2 + 2) / √b * (2 * √2 * δ) := mul_le_mul_of_nonneg_left h3 hc
    _ = 2 * √2 * (√2 + 2) / √b * δ := by ring

/-- With `τ = δ √n/(ℓ √ℓ)`, `nρ ≤ 2δ`, `0 < δ ≤ 1`, `n, ℓ ≥ 1`:
`(τρ)³ ≤ 8 δ³ √n/ℓ^{7/2}`. -/
lemma trunc_cube_le {δ ℓ n ρ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hℓ : 1 ≤ ℓ) (hn1 : 1 ≤ n)
    (hρ0 : 0 ≤ ρ) (hnρ : n * ρ ≤ 2 * δ) :
    (δ * √n / (ℓ * √ℓ) * ρ) ^ 3 ≤ 8 * (δ ^ 3 * √n / ℓ ^ (7 / 2 : ℝ)) := by
  have hn : 0 < n := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hsℓ : 1 ≤ √ℓ := Real.one_le_sqrt.2 hℓ
  have hsn : √n * √n = n := Real.mul_self_sqrt hn.le
  have hsn1 : 1 ≤ √n := Real.one_le_sqrt.2 hn1
  rw [rpow_seven_halves hℓ0.le]
  have hsn0 : 0 < √n := by linarith
  have e : δ * √n / (ℓ * √ℓ) * ρ = δ * (n * ρ) / (√n * (ℓ * √ℓ)) := by
    rw [eq_div_iff (by positivity)]
    have : δ * √n / (ℓ * √ℓ) * ρ * (√n * (ℓ * √ℓ))
        = δ * ((√n * √n) * ρ) * ((ℓ * √ℓ) / (ℓ * √ℓ)) := by ring
    rw [this, hsn, div_self (by positivity), mul_one]
  rw [e, div_pow]
  have hnum : (δ * (n * ρ)) ^ 3 ≤ (δ * (2 * δ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hnρ hδ0.le) 3
  have h6 : (δ * (2 * δ)) ^ 3 ≤ 8 * δ ^ 3 := by
    have : δ ^ 6 ≤ δ ^ 3 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num : 3 ≤ 6)
    nlinarith
  have hden : ℓ ^ 3 * √ℓ ≤ (√n * (ℓ * √ℓ)) ^ 3 := by
    have h1 : ℓ ^ 3 * √ℓ ≤ ℓ ^ 3 * √ℓ ^ 3 := by
      have : √ℓ ≤ √ℓ ^ 3 := le_self_pow₀ hsℓ (by norm_num)
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : ℓ ^ 3 * √ℓ ^ 3 ≤ √n ^ 3 * (ℓ ^ 3 * √ℓ ^ 3) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hsn1)
    calc ℓ ^ 3 * √ℓ ≤ √n ^ 3 * (ℓ ^ 3 * √ℓ ^ 3) := h1.trans h2
      _ = (√n * (ℓ * √ℓ)) ^ 3 := by ring
  calc (δ * (n * ρ)) ^ 3 / (√n * (ℓ * √ℓ)) ^ 3 ≤ 8 * δ ^ 3 / (ℓ ^ 3 * √ℓ) :=
        div_le_div₀ (by positivity) (hnum.trans h6) (by positivity) hden
    _ ≤ 8 * (δ ^ 3 * √n / (ℓ ^ 3 * √ℓ)) := by
        rw [mul_div_assoc]
        gcongr
        exact le_mul_of_one_le_right (by positivity) hsn1

/-- The truncation level is below half the threshold: if `T ≥ 0`, `T³ = κ L n/ℓ` with
`κ ≥ 8`, `L ≥ δ³ √n/ℓ^{7/2}`, and `τ = δ √n/(ℓ √ℓ)`, then `2τ ≤ T`. -/
lemma two_mul_trunc_le {T κ L δ ℓ n : ℝ} (hT0 : 0 ≤ T) (hT3 : T ^ 3 = κ * L * n / ℓ)
    (hκ : 8 ≤ κ) (hL : δ ^ 3 * √n / ℓ ^ (7 / 2 : ℝ) ≤ L) (hδ0 : 0 < δ) (hℓ : 1 ≤ ℓ)
    (hn : 0 < n) : 2 * (δ * √n / (ℓ * √ℓ)) ≤ T := by
  have hℓ0 : 0 < ℓ := by linarith
  have hsn : √n * √n = n := Real.mul_self_sqrt hn.le
  have hsℓ : √ℓ * √ℓ = ℓ := Real.mul_self_sqrt hℓ0.le
  have hsℓ0 : 0 < √ℓ := Real.sqrt_pos.2 hℓ0
  rw [rpow_seven_halves hℓ0.le] at hL
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  refine (pow_le_pow_iff_left₀ (by positivity) hT0 (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
  rw [hT3]
  have e : (2 * (δ * √n / (ℓ * √ℓ))) ^ 3 = 8 * (δ ^ 3 * √n / (ℓ ^ 3 * √ℓ)) * n / ℓ := by
    field_simp
    rw [Real.sq_sqrt hn.le, Real.sq_sqrt hℓ0.le]
    ring
  rw [e]
  have : 8 * (δ ^ 3 * √n / (ℓ ^ 3 * √ℓ)) ≤ κ * L := mul_le_mul hκ hL (by positivity) (by linarith)
  have h2 : 8 * (δ ^ 3 * √n / (ℓ ^ 3 * √ℓ)) * n ≤ κ * L * n :=
    mul_le_mul_of_nonneg_right this hn.le
  exact div_le_div_of_nonneg_right h2 hℓ0.le

end TruncAlgebra

/-! ### The truncation argument -/

section TruncCore

/-- The threshold `√n/(4 φₙ log p)` of Theorem 2.1 with `φₙ = K'⁻¹ (L'² log⁴ p/n)^{-1/6}`,
`K' = rectCLTKey b`, `L' = (1 + 12√3) L` (as in `abs_rect_sub_gaussPi_le_rate`). -/
noncomputable def cltThreshold (b L : ℝ) (n p : ℕ) : ℝ :=
  √(n : ℝ) / (4 * (rectCLTKey b * (((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 4 / n)
    ^ (1 / 6 : ℝ))⁻¹ * Real.log p)

variable {p n : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X Y W : Fin n → Ω → Fin p → ℝ}

omit [NeZero p] in
/-- `S^Y` is Gaussian with coordinate variances `n⁻¹ ∑ᵢ E Xᵢⱼ²` when the `Yᵢ` are independent
centered Gaussian vectors with `E YᵢⱼYᵢₖ = E XᵢⱼXᵢₖ` (no independence between `X` and `Y`). -/
lemma hasGaussianLaw_normSum_and_variance_of_iIndepFun (hindY : iIndepFun Y P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P) :
    HasGaussianLaw (normSum Y) P ∧
    ∀ j, Var[fun ω => normSum Y ω j; P] = (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P := by
  have hm : ∀ i j, MemLp (fun ω => Y i ω j) 2 P := fun i j =>
    ((hG i).map_fun (ContinuousLinearMap.proj j)).memLp_two
  refine ⟨HighDimCLTGaussian.hasGaussianLaw_normalizedSum hindY hG, fun j => ?_⟩
  have := HighDimCLTGaussian.variance_normalizedSum_coord hindY hm j
  change Var[fun ω => ((√(n : ℝ))⁻¹ • ∑ i, Y i ω) j; P] = _
  rw [this]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    variance_coord_eq_of_moments (hm i) (hY1 i) (fun j => hYY i j j) j

/-- **The truncation argument for [CCK17], Proposition 2.1, with polynomial moments.** In the
setting of `abs_rect_sub_le_of_polyMoment_of_two_le` (independent `Xᵢ`, independent Gaussian `Yᵢ`
with the second moments of `Xᵢ`, (M.1), `E‖Xᵢ‖³ < ∞`, `log p ≥ 1`), let `τ > 0` and `ρ ≥ 0` with
`E(‖Xᵢ‖/τ)^q ≤ ρ` for all `i` (`q ≥ 2`), `Δ = τ² ρ + (τ ρ)² ≤ b/2`,
`n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ B'`, `L ≥ 4B' + 4(τ ρ)³`, `E Xᵢⱼ² ≤ v`, `β > 0`, and suppose that the
threshold `T` of Theorem 2.1 for `(b/2, L)` is at least `2τ`. Then for every rectangle,
`|P(a ≤ S^X ≤ c) − P(a ≤ S^Y ≤ c)|` is at most
`nρ + 5K'²((L'² log⁷ p/n)^{1/6} + 2 · 96 p e^{v/(2β²)} β³ e^{-T/(2β)}/L')
  + compRate b Δ (log 2p) + (√2 + 2)/√b · √(log 2p) · √n τ ρ`
(`K' = rectCLTKey (b/2)`, `L' = (1 + 12√3) L`). The four terms are: the probability that some
`‖Xᵢ‖ > τ` (`abs_rect_sub_truncVec_le`); Theorem 2.1 for the centered truncations
`X̃ᵢ = Xᵢ 1{‖Xᵢ‖ ≤ τ} − E[…]`, which are bounded by `2τ ≤ T` so that `M_{n,X̃}(φₙ) = 0`
(`abs_rect_sub_gaussPi_le_rate`); the Gaussian comparison between `N(0, n⁻¹ ∑ E X̃ᵢX̃ᵢᵀ)` and
`N(0, n⁻¹ ∑ E XᵢXᵢᵀ)` ([CCK17], Remark 4.1; `abs_gaussian_twoSided_sub_le`); and Nazarov's
inequality for the shift `n^{-1/2} ∑ᵢ E[Xᵢ 1{‖Xᵢ‖ ≤ τ}]` (`abs_rect_shift_sub_le`). -/
theorem abs_rect_sub_le_of_trunc (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    {q τ ρ : ℝ} (hq : 2 ≤ q) (hτ : 0 < τ) (hρ0 : 0 ≤ ρ)
    (hXq : ∀ i, Integrable (fun ω => (‖X i ω‖ / τ) ^ q) P)
    (hρi : ∀ i, ∫ ω, (‖X i ω‖ / τ) ^ q ∂P ≤ ρ) (hΔb : τ ^ 2 * ρ + (τ * ρ) ^ 2 ≤ b / 2)
    {B' L : ℝ} (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B')
    (hL : 4 * B' + 4 * (τ * ρ) ^ 3 ≤ L) {β v : ℝ} (hβ : 0 < β)
    (hv : ∀ i j, ∫ ω, X i ω j ^ 2 ∂P ≤ v) (hT : 2 * τ ≤ cltThreshold (b / 2) L n p)
    (hp : 1 ≤ Real.log p) (a c : Fin p → ℝ) :
    |P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
      - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ c j}|
      ≤ n * ρ + 5 * rectCLTKey (b / 2) ^ 2
          * ((((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
            + 2 * (48 * β ^ 3 * rexp (-(cltThreshold (b / 2) L n p / (2 * β)))
              * (p * (2 * rexp (v / (2 * β ^ 2))))) / ((1 + 12 * √3) * L))
        + compRate b (τ ^ 2 * ρ + (τ * ρ) ^ 2) (Real.log (2 * p))
        + (√2 + 2) / √b * √(Real.log (2 * p)) * (√(n : ℝ) * (τ * ρ)) := by
  obtain ⟨hn, -⟩ := pos_of_moment_bounds hX hX3 hb hM1 hM2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlog : 1 ≤ Real.log (2 * p) := one_le_log_two_mul hp
  -- the truncated summands
  set Xt : Fin n → Ω → Fin p → ℝ := fun i => truncVec P τ (X i) with hXtdef
  have hXt : ∀ i, Measurable (Xt i) := fun i => measurable_truncVec τ (hX i)
  have hindXt : iIndepFun Xt P :=
    hindX.comp (fun i y => truncFun τ y - truncMean P τ (X i))
      fun i => (measurable_truncFun τ).sub_const _
  have hXtb : ∀ i ω, ‖Xt i ω‖ ≤ 2 * τ := fun i ω => norm_truncVec_le hτ.le (X i) ω
  have hXt3 : ∀ i, Integrable (fun ω => ‖Xt i ω‖ ^ 3) P := fun i =>
    (integrable_const ((2 * τ) ^ 3)).mono' (by have := hXt i; fun_prop)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hXtb i ω) 3)
  have hXt1 : ∀ i j, ∫ ω, Xt i ω j ∂P = 0 := fun i j => integral_truncVec hτ.le (hX i) j
  have hmXt : ∀ i j, MemLp (fun ω => Xt i ω j) 2 P := fun i j =>
    MemLp.of_bound ((measurable_pi_apply j).comp (hXt i)).aestronglyMeasurable (2 * τ)
      (ae_of_all _ fun ω => (norm_le_pi_norm (Xt i ω) j).trans (hXtb i ω))
  have hmX : ∀ i j, MemLp (fun ω => X i ω j) 2 P := fun i j =>
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (by
      have := integrable_coord_mul_of_cube (hX i) (hX3 i) j j
      simpa only [sq] using this)
  -- second moments
  have hcov : ∀ i j k, |∫ ω, X i ω j * X i ω k ∂P - ∫ ω, Xt i ω j * Xt i ω k ∂P|
      ≤ τ ^ 2 * ρ + (τ * ρ) ^ 2 := fun i j k => by
    refine (abs_integral_mul_sub_truncVec_le (hX i) (hX3 i) (hX1 i) hτ hq (hXq i) j k).trans ?_
    have h1 := hρi i
    have h2 : 0 ≤ ∫ ω, (‖X i ω‖ / τ) ^ q ∂P :=
      integral_nonneg fun ω => Real.rpow_nonneg (by positivity) _
    have h3 : τ * ∫ ω, (‖X i ω‖ / τ) ^ q ∂P ≤ τ * ρ := mul_le_mul_of_nonneg_left h1 hτ.le
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg τ)
    linarith
  have hM1t : ∀ j, b / 2 ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, Xt i ω j ^ 2 ∂P := fun j => by
    have h1 : ∀ i, ∫ ω, X i ω j ^ 2 ∂P - (τ ^ 2 * ρ + (τ * ρ) ^ 2) ≤ ∫ ω, Xt i ω j ^ 2 ∂P :=
      fun i => by
        have := (abs_le.1 (hcov i j j)).2
        simp only [sq] at this ⊢
        linarith
    have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i)
      (inv_nonneg.2 hn'.le)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul] at h2
    have := hM1 j
    linarith
  have hLt : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |Xt i ω j| ^ 3 ∂P ≤ L := fun j => by
    have h1 : ∀ i, ∫ ω, |Xt i ω j| ^ 3 ∂P ≤ 4 * ∫ ω, |X i ω j| ^ 3 ∂P + 4 * (τ * ρ) ^ 3 :=
      fun i => by
        refine (integral_abs_truncVec_cube_le (hX i) (hX3 i) (hX1 i) hτ hq (hXq i) j).trans ?_
        have h2 : 0 ≤ ∫ ω, (‖X i ω‖ / τ) ^ q ∂P :=
          integral_nonneg fun ω => Real.rpow_nonneg (by positivity) _
        have h3 : τ * ∫ ω, (‖X i ω‖ / τ) ^ q ∂P ≤ τ * ρ :=
          mul_le_mul_of_nonneg_left (hρi i) hτ.le
        have h4 := pow_le_pow_left₀ (by positivity) h3 3
        linarith
    have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i)
      (inv_nonneg.2 hn'.le)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add, ← Finset.mul_sum, ← mul_assoc, ← mul_assoc, mul_comm _ (4 : ℝ),
      mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul] at h2
    have := hM2 j
    nlinarith
  have hvt : ∀ i j, ∫ ω, Xt i ω j ^ 2 ∂P ≤ v := fun i j =>
    (integral_truncVec_sq_le (hX i) (hX3 i) hτ.le j).trans (hv i j)
  unfold cltThreshold at hT ⊢
  set T := √(n : ℝ) / (4 * (rectCLTKey (b / 2) * (((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 4 / n)
    ^ (1 / 6 : ℝ))⁻¹ * Real.log p) with hTdef
  set a' : Fin p → ℝ := fun j => a j - truncShift P τ X j with ha'
  set c' : Fin p → ℝ := fun j => c j - truncShift P τ X j with hc'
  -- Step 1: truncation
  have hA := abs_rect_sub_truncVec_le (P := P) X τ a c
  have hAsum : ∑ i, P.real {ω | τ < ‖X i ω‖} ≤ n * ρ := by
    calc ∑ i, P.real {ω | τ < ‖X i ω‖} ≤ ∑ _i : Fin n, ρ :=
          Finset.sum_le_sum fun i _ => (measureReal_tail_le (hX i) hτ hq (hXq i)).trans (hρi i)
      _ = n * ρ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Step 2: Theorem 2.1 for the truncated summands
  have hB := abs_rect_sub_gaussPi_le_rate hXt hindXt hXt3 hXt1 (by linarith : 0 < b / 2) hM1t
    hLt hp (avgCovSqrt P Xt) (avgCovSqrt_mul_transpose hmXt) hβ hvt a' c'
  have htail0 : tailMoment P Xt T = 0 := by
    unfold tailMoment
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    have e : {ω | T < ‖Xt i ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (hXtb i ω).trans hT
    rw [e, Measure.restrict_empty, integral_zero_measure]
  rw [← hTdef, htail0, zero_add] at hB
  -- Step 3: Gaussian comparison
  have hvarY : ∀ j, b ≤ ∑ k, avgCovSqrt P X j k ^ 2 := fun j => by
    rw [sum_sq_avgCovSqrt hmX]; exact hM1 j
  have hΔ' : ∀ j k, |(avgCovSqrt P Xt * (avgCovSqrt P Xt).transpose) j k
      - (avgCovSqrt P X * (avgCovSqrt P X).transpose) j k| ≤ τ ^ 2 * ρ + (τ * ρ) ^ 2 :=
    fun j k => by
      rw [avgCovSqrt_mul_transpose hmXt, avgCovSqrt_mul_transpose hmX, ← mul_sub,
        ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.2 hn'.le)]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.2 hn'.le)).trans ?_
      refine inv_mul_sum_le_of_forall_le hn fun i => ?_
      rw [abs_sub_comm]; exact hcov i j k
  have hC := abs_gaussian_twoSided_sub_le (avgCovSqrt P Xt) (avgCovSqrt P X) hb hvarY hΔ' hlog
    a' c'
  -- the law of `S^Y`
  have hBY : ∀ j k, (avgCovSqrt P X * (avgCovSqrt P X).transpose) j k
      = (n : ℝ)⁻¹ * ∑ i, ∫ ω, Y i ω j * Y i ω k ∂P := fun j k => by
    rw [avgCovSqrt_mul_transpose hmX]; simp only [hYY]
  have hlawY := measureReal_normSum_rect_eq hY hindY hG hY1 (avgCovSqrt P X) hBY a' c'
  -- Step 4: the shift, by Nazarov's inequality
  obtain ⟨hSG, hSvar⟩ := hasGaussianLaw_normSum_and_variance_of_iIndepFun hindY hG hY1 hYY
  have hvar' : ∀ j, b ≤ Var[fun ω => normSum Y ω j; P] := fun j => by rw [hSvar]; exact hM1 j
  have hμ : ∀ j, |truncShift P τ X j| ≤ √(n : ℝ) * (τ * ρ) := fun j => by
    have e : truncShift P τ X j = (√(n : ℝ))⁻¹ * ∑ i, truncMean P τ (X i) j := by
      simp [truncShift, Finset.sum_apply]
    have h1 : ∑ i, |truncMean P τ (X i) j| ≤ n * (τ * ρ) := by
      calc ∑ i, |truncMean P τ (X i) j| ≤ ∑ _i : Fin n, τ * ρ :=
            Finset.sum_le_sum fun i _ => (abs_truncMean_le_tail (hX i) (hX3 i) (hX1 i) hτ hq
              (hXq i) j).trans (mul_le_mul_of_nonneg_left (hρi i) hτ.le)
        _ = n * (τ * ρ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : (√(n : ℝ))⁻¹ * n = √(n : ℝ) := by
      have hsn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
      field_simp
      exact (Real.sq_sqrt hn'.le).symm
    rw [e, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    calc (√(n : ℝ))⁻¹ * |∑ i, truncMean P τ (X i) j|
        ≤ (√(n : ℝ))⁻¹ * (n * (τ * ρ)) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans h1)
            (inv_nonneg.2 (Real.sqrt_nonneg _))
      _ = √(n : ℝ) * (τ * ρ) := by rw [← mul_assoc, hs]
  have hD := abs_rect_shift_sub_le (S := normSum Y) (P := P)
    (fun a c t ht => hacRect_of_hasGaussianLaw hSG hb hvar' hlog a c ht)
    (by positivity : 0 ≤ √(n : ℝ) * (τ * ρ)) hμ a c
  -- assembly
  set pX := P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
  set pXt := P.real {ω | ∀ j, a' j ≤ normSum Xt ω j ∧ normSum Xt ω j ≤ c' j}
  set gXt := (gaussPi (Fin p)).real
    {x | ∀ j, a' j ≤ (avgCovSqrt P Xt *ᵥ x) j ∧ (avgCovSqrt P Xt *ᵥ x) j ≤ c' j}
  set gX := (gaussPi (Fin p)).real
    {x | ∀ j, a' j ≤ (avgCovSqrt P X *ᵥ x) j ∧ (avgCovSqrt P X *ᵥ x) j ≤ c' j}
  set pY' := P.real {ω | ∀ j, a' j ≤ normSum Y ω j ∧ normSum Y ω j ≤ c' j}
  set pY := P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ c j}
  have e1 : |pX - pY| ≤ |pX - pXt| + |pXt - gXt| + |gXt - gX| + |pY' - pY| := by
    rw [← hlawY] at hC ⊢
    have := abs_sub_le pX pXt pY
    have := abs_sub_le pXt gXt pY
    have := abs_sub_le gXt pY' pY
    linarith
  have hA' : |pX - pXt| ≤ n * ρ := hA.trans hAsum
  calc |pX - pY| ≤ |pX - pXt| + |pXt - gXt| + |gXt - gX| + |pY' - pY| := e1
    _ ≤ _ := by
        gcongr

end TruncCore

/-! ### Proposition 2.1 of [CCK17] under (E.2) for every `q ≥ 2` -/

section PropE2

/-- The constant of the main case of `abs_rect_sub_le_of_polyMoment_of_two_le` (the library's own;
depends only on `b`), with `K' = rectCLTKey (b/2)`, `c₀ = 1 + 12√3`:
`2 + 5K'² (64 c₀ + 6e²/c₀) + (c₂/2 + c₁ + 2)(288/b)^{1/3} + 2√2 (√2 + 2)/√b`. -/
noncomputable def rectCLTTruncMainConst (b : ℝ) : ℝ :=
  2 + 5 * rectCLTKey (b / 2) ^ 2 * (64 * (1 + 12 * √3) + 6 * rexp 2 / (1 + 12 * √3))
    + (GaussianComparisonMax.stepC₂ / 2 + GaussianComparisonMax.stepC₁ + 2)
      * (288 / b) ^ (1 / 3 : ℝ)
    + 2 * √2 * (√2 + 2) / √b

/-- The constant of `abs_rect_sub_le_of_polyMoment_of_two_le` (the library's own; depends only on
`b`): `rectCLTTruncMainConst b + c(b/2)^{-1/6} + 1 + 12/b`, `c = rectCLTSmall`. -/
noncomputable def rectCLTTruncConst (b : ℝ) : ℝ :=
  rectCLTTruncMainConst b + (rectCLTSmall (b / 2) ^ (1 / 6 : ℝ))⁻¹ + 1 + 12 / b

/-- The Theorem 2.1 term in the main case: with `L = 32(B + λ)`, `λ = δ³ √n/ℓ^{7/2}`,
`T = cltThreshold (b/2) L n p`, `B² log⁷(pn)/n ≤ c(b/2)` and `B² log⁷(pn)/n ≤ D₁`,
`D₁ = (B² log⁷(pn)/n)^{1/6}`, the bound of `abs_rect_sub_le_of_trunc` with `β = B`,
`v = 4B²` is at most `5K'² (64 c₀ (D₁ + δ) + 6e²/c₀ · D₁)`. -/
lemma cltTerm_le_of_trunc {p n : ℕ} (hn : 0 < n) {b B δ : ℝ} (hB : 0 < B)
    (hδ0 : 0 < δ) (hp : 1 ≤ Real.log p) (hℓΛ : Real.log p ≤ Real.log (p * n))
    (hs1 : B ^ 2 * Real.log (p * n) ^ 7 / n ≤ rectCLTSmall (b / 2))
    {D₁ : ℝ} (hD₁ : (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) = D₁)
    (hD₀D₁ : B ^ 2 * Real.log (p * n) ^ 7 / n ≤ D₁) :
    5 * rectCLTKey (b / 2) ^ 2
        * ((((1 + 12 * √3) * (32 * (B + δ ^ 3 * √(n : ℝ) / Real.log p ^ (7 / 2 : ℝ)))) ^ 2
            * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
          + 2 * (48 * B ^ 3 * rexp (-(cltThreshold (b / 2)
              (32 * (B + δ ^ 3 * √(n : ℝ) / Real.log p ^ (7 / 2 : ℝ))) n p / (2 * B)))
            * (p * (2 * rexp (4 * B ^ 2 / (2 * B ^ 2)))))
            / ((1 + 12 * √3) * (32 * (B + δ ^ 3 * √(n : ℝ) / Real.log p ^ (7 / 2 : ℝ)))))
      ≤ 5 * rectCLTKey (b / 2) ^ 2 * (64 * (1 + 12 * √3) * (D₁ + δ)
          + 6 * rexp 2 / (1 + 12 * √3) * D₁) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hℓ0 : 0 < Real.log p := by linarith
  have hc₀ : 1 ≤ 1 + 12 * √3 := by have := Real.sqrt_nonneg 3; linarith
  have hK := eight_le_rectCLTKey (b / 2)
  set lam := δ ^ 3 * √(n : ℝ) / Real.log p ^ (7 / 2 : ℝ) with hlam
  have hlam0 : 0 < lam := by positivity
  have hBL : B ≤ B + lam := by linarith
  -- the main term
  have hmain := mainTerm_le_of_lam (c₀ := 32 * (1 + 12 * √3)) (Λ := Real.log (p * n)) (B := B)
    (lam := lam) (by linarith) hℓ0 hℓΛ hn' hδ0.le (lam_sq_mul_div hℓ0 hn')
  rw [hD₁] at hmain
  have e1 : (1 + 12 * √3) * (32 * (B + lam)) = 32 * (1 + 12 * √3) * (B + lam) := by ring
  rw [e1]
  -- the tail term
  obtain ⟨hT0, hT3⟩ := threshold_pow_three hn (K := rectCLTKey (b / 2))
    (L := (1 + 12 * √3) * (32 * (B + lam))) (ℓ := Real.log p) (by linarith) (by positivity) hℓ0
  have hT : cltThreshold (b / 2) (32 * (B + lam)) n p
      = √(n : ℝ) / (4 * (rectCLTKey (b / 2) * (((1 + 12 * √3) * (32 * (B + lam))) ^ 2
        * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹ * Real.log p) := rfl
  rw [← hT] at hT0 hT3
  have h8 : 8 * rectCLTSmall (b / 2) ≤ (rectCLTKey (b / 2) / 4) ^ 3 * (1 + 12 * √3) * 32 := by
    have := eight_mul_rectCLTSmall_le (b / 2)
    have : 0 ≤ (rectCLTKey (b / 2) / 4) ^ 3 * (1 + 12 * √3) := by positivity
    linarith
  have hsmall := mul_exp_neg_le_of_small hn hB hBL hp hℓΛ hT0.le
    (κ := (rectCLTKey (b / 2) / 4) ^ 3 * (1 + 12 * √3) * 32) (by rw [hT3]; ring) h8 hs1
  have e2 : rexp (4 * B ^ 2 / (2 * B ^ 2)) = rexp 2 := by
    congr 1; field_simp; norm_num
  rw [e2]
  set E := rexp (-(cltThreshold (b / 2) (32 * (B + lam)) n p / (2 * B)))
  set D₀ := B ^ 2 * Real.log (p * n) ^ 7 / n
  have htail : 2 * (48 * B ^ 3 * E * (p * (2 * rexp 2))) / (32 * (1 + 12 * √3) * (B + lam))
      ≤ 6 * rexp 2 / (1 + 12 * √3) * D₁ := by
    rw [div_le_iff₀ (by positivity)]
    have e : 2 * (48 * B ^ 3 * E * (p * (2 * rexp 2))) = 192 * rexp 2 * B * (p * B ^ 2 * E) := by
      ring
    have e' : 6 * rexp 2 / (1 + 12 * √3) * D₁ * (32 * (1 + 12 * √3) * (B + lam))
        = 192 * rexp 2 * (B + lam) * D₁ := by field_simp; ring
    rw [e, e']
    have h1 : p * B ^ 2 * E ≤ D₁ := hsmall.trans hD₀D₁
    have hE0 : 0 ≤ p * B ^ 2 * E := by positivity
    calc 192 * rexp 2 * B * (p * B ^ 2 * E) ≤ 192 * rexp 2 * (B + lam) * D₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBL (by positivity)) h1 hE0 (by positivity)
      _ = _ := rfl
  gcongr
  · exact hmain.trans (le_of_eq (by ring))

/-- Adding up the four error terms of the main case. -/
lemma truncTerms_combine {b D₁ δ x₁ x₂ x₃ x₄ : ℝ} (hb : 0 < b) (hD₁ : 0 ≤ D₁) (hδ : 0 ≤ δ)
    (h1 : x₁ ≤ 2 * δ)
    (h2 : x₂ ≤ 5 * rectCLTKey (b / 2) ^ 2 * (64 * (1 + 12 * √3) * (D₁ + δ)
      + 6 * rexp 2 / (1 + 12 * √3) * D₁))
    (h3 : x₃ ≤ (GaussianComparisonMax.stepC₂ / 2 + GaussianComparisonMax.stepC₁ + 2)
      * (288 / b) ^ (1 / 3 : ℝ) * δ)
    (h4 : x₄ ≤ 2 * √2 * (√2 + 2) / √b * δ) :
    x₁ + x₂ + x₃ + x₄ ≤ rectCLTTruncMainConst b * (D₁ + δ) := by
  have hstep : 0 ≤ GaussianComparisonMax.stepC₂ / 2 + GaussianComparisonMax.stepC₁ + 2 := by
    have := GaussianComparisonMax.stepC₁_nonneg
    have := GaussianComparisonMax.stepC₂_nonneg
    positivity
  have hC2 : 0 ≤ (GaussianComparisonMax.stepC₂ / 2 + GaussianComparisonMax.stepC₁ + 2)
      * (288 / b) ^ (1 / 3 : ℝ) := by positivity
  have hC3 : 0 ≤ 2 * √2 * (√2 + 2) / √b := by positivity
  have hK5 : 0 ≤ 5 * rectCLTKey (b / 2) ^ 2 := by positivity
  have he : 0 ≤ 6 * rexp 2 / (1 + 12 * √3) := by positivity
  have hDδ : δ ≤ D₁ + δ := by linarith
  have hD₁δ : D₁ ≤ D₁ + δ := by linarith
  have a2 : 5 * rectCLTKey (b / 2) ^ 2 * (64 * (1 + 12 * √3) * (D₁ + δ)
      + 6 * rexp 2 / (1 + 12 * √3) * D₁)
      ≤ 5 * rectCLTKey (b / 2) ^ 2 * (64 * (1 + 12 * √3) + 6 * rexp 2 / (1 + 12 * √3))
        * (D₁ + δ) := by
    have : 6 * rexp 2 / (1 + 12 * √3) * D₁ ≤ 6 * rexp 2 / (1 + 12 * √3) * (D₁ + δ) :=
      mul_le_mul_of_nonneg_left hD₁δ he
    calc _ ≤ 5 * rectCLTKey (b / 2) ^ 2 * (64 * (1 + 12 * √3) * (D₁ + δ)
          + 6 * rexp 2 / (1 + 12 * √3) * (D₁ + δ)) := by gcongr
      _ = _ := by ring
  have a3 := mul_le_mul_of_nonneg_left hDδ hC2
  have a4 := mul_le_mul_of_nonneg_left hDδ hC3
  have a1 : 2 * δ ≤ 2 * (D₁ + δ) := by linarith
  unfold rectCLTTruncMainConst
  have e : (2 + 5 * rectCLTKey (b / 2) ^ 2 * (64 * (1 + 12 * √3) + 6 * rexp 2 / (1 + 12 * √3))
      + (GaussianComparisonMax.stepC₂ / 2 + GaussianComparisonMax.stepC₁ + 2)
        * (288 / b) ^ (1 / 3 : ℝ) + 2 * √2 * (√2 + 2) / √b) * (D₁ + δ)
      = 2 * (D₁ + δ) + 5 * rectCLTKey (b / 2) ^ 2 * (64 * (1 + 12 * √3)
          + 6 * rexp 2 / (1 + 12 * √3)) * (D₁ + δ)
        + (GaussianComparisonMax.stepC₂ / 2 + GaussianComparisonMax.stepC₁ + 2)
          * (288 / b) ^ (1 / 3 : ℝ) * (D₁ + δ) + 2 * √2 * (√2 + 2) / √b * (D₁ + δ) := by ring
  rw [e]
  have := a3; have := a4
  nlinarith

variable {p n : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X Y W : Fin n → Ω → Fin p → ℝ}

/-- The main case of `abs_rect_sub_le_of_polyMoment_of_two_le`: `B² log⁷(pn)/n ≤ c(b/2)`,
`D₂ ≤ 1` and `12 D₂³ ≤ b`. -/
lemma abs_rect_sub_le_of_polyMoment_trunc_of_small (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {B : ℝ} (hB : 0 < B) (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 2 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    (hp : 1 ≤ Real.log p) (a c : Fin p → ℝ) (hn : 0 < n)
    (hs1 : B ^ 2 * Real.log (p * n) ^ 7 / n ≤ rectCLTSmall (b / 2))
    (hs2 : (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ) ≤ 1)
    (hs3 : 12 * ((B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) ^ 3
      ≤ b) :
    |P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
      - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ c j}|
      ≤ rectCLTTruncMainConst b * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hℓΛ : Real.log p ≤ Real.log (p * n) := by
    refine Real.log_le_log hp' ?_
    nlinarith
  have hℓ0 : 0 < Real.log p := by linarith
  have hΛ0 : 0 < Real.log (p * n) := by linarith
  have hD₀ : 0 ≤ B ^ 2 * Real.log (p * n) ^ 7 / n := by positivity
  generalize hD₁def : (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) = D₁
  generalize hδdef : (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ) = δ
    at hs2 hs3
  have hD₁0 : 0 ≤ D₁ := hD₁def ▸ Real.rpow_nonneg hD₀ _
  have hδarg : 0 < B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q) := by positivity
  have hδ0 : 0 < δ := hδdef ▸ Real.rpow_pos_of_pos hδarg _
  have hδ3 : δ ^ 3 = B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q) := by
    rw [← hδdef, ← Real.rpow_natCast, ← Real.rpow_mul hδarg.le]; norm_num
  have hD₀D₁ : B ^ 2 * Real.log (p * n) ^ 7 / n ≤ D₁ := by
    have := Real.rpow_le_rpow_of_exponent_ge' hD₀ (hs1.trans (rectCLTSmall_le_one _))
      (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num : (1 / 6 : ℝ) ≤ 1)
    rwa [Real.rpow_one, hD₁def] at this
  have hsℓsq : √(Real.log p) ^ 2 = Real.log p := Real.sq_sqrt hℓ0.le
  have hsn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = δ * √(n : ℝ) / (Real.log p * √(Real.log p)) := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτdef]; positivity
  have hτ2 : τ ^ 2 = δ ^ 2 * n / Real.log p ^ 3 := by
    rw [hτdef, div_pow, mul_pow, mul_pow, hsn, hsℓsq]; ring
  -- the tail moments at the truncation level `τ`
  have hXq : ∀ i, Integrable (fun ω => (‖X i ω‖ / τ) ^ q) P := fun i => by
    refine ((hE2i i).const_mul ((B / τ) ^ q)).congr (ae_of_all _ fun ω => ?_)
    simp only
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = 2 * (B / τ) ^ q := ⟨_, rfl⟩
  have hρi : ∀ i, ∫ ω, (‖X i ω‖ / τ) ^ q ∂P ≤ ρ := fun i => by
    have e : (fun ω => (‖X i ω‖ / τ) ^ q) = fun ω => (B / τ) ^ q * (‖X i ω‖ / B) ^ q := by
      funext ω
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp
    rw [e, integral_const_mul, hρdef, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hE2 i) (by positivity)
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; positivity
  have hnρ : n * ρ ≤ 2 * δ := by
    have h1 := mul_div_truncLevel_rpow_le hB hδ0 hp hℓΛ hn' (by linarith) hδ3
    rw [← hτdef] at h1
    have h2 : δ ^ (q / 2) ≤ δ := by
      have := Real.rpow_le_rpow_of_exponent_ge' hδ0.le hs2 zero_le_one
        (by linarith : (1 : ℝ) ≤ q / 2)
      rwa [Real.rpow_one] at this
    rw [hρdef]
    linarith
  -- the hypotheses of `abs_rect_sub_le_of_trunc`
  obtain ⟨lam, hlamdef⟩ : ∃ lam, lam = δ ^ 3 * √(n : ℝ) / Real.log p ^ (7 / 2 : ℝ) := ⟨_, rfl⟩
  have hcube := trunc_cube_le hδ0 hs2 hp hn1 hρ0 hnρ
  rw [← hτdef, ← hlamdef] at hcube
  have hL : 4 * B + 4 * (τ * ρ) ^ 3 ≤ 32 * (B + lam) := by linarith
  have hK := eight_le_rectCLTKey (b / 2)
  have hlam0 : 0 < lam := by rw [hlamdef]; positivity
  obtain ⟨hT0, hT3⟩ := threshold_pow_three hn (K := rectCLTKey (b / 2))
    (L := (1 + 12 * √3) * (32 * (B + lam))) (ℓ := Real.log p) (by linarith) (by positivity) hℓ0
  have hTe : cltThreshold (b / 2) (32 * (B + lam)) n p
      = √(n : ℝ) / (4 * (rectCLTKey (b / 2) * (((1 + 12 * √3) * (32 * (B + lam))) ^ 2
        * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹ * Real.log p) := rfl
  rw [← hTe] at hT0 hT3
  have hT : 2 * τ ≤ cltThreshold (b / 2) (32 * (B + lam)) n p := by
    have hκ : (8 : ℝ) ≤ (rectCLTKey (b / 2) / 4) ^ 3 * ((1 + 12 * √3) * 32) := by
      have h2 : (2 : ℝ) ≤ rectCLTKey (b / 2) / 4 := by linarith
      have h3 : (2 : ℝ) ^ 3 ≤ (rectCLTKey (b / 2) / 4) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
      have h4 : (1 : ℝ) ≤ (1 + 12 * √3) * 32 := by have := Real.sqrt_nonneg 3; linarith
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (rectCLTKey (b / 2) / 4) ^ 3 := h3
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h4
    have h := two_mul_trunc_le hT0.le (κ := (rectCLTKey (b / 2) / 4) ^ 3 * ((1 + 12 * √3) * 32))
      (L := B + lam) (by rw [hT3]; ring) hκ (by rw [hlamdef]; linarith) hδ0 hp hn'
    rwa [← hτdef] at h
  have hΔ := trunc_cov_le hτ2 hnρ hρ0 hδ0 hs2 hn1 hp
  have hΔb : τ ^ 2 * ρ + (τ * ρ) ^ 2 ≤ b / 2 := by
    have : 6 * δ ^ 3 / Real.log p ^ 3 ≤ 6 * δ ^ 3 :=
      div_le_self (by positivity) (one_le_pow₀ hp)
    linarith
  have hv : ∀ i j, ∫ ω, X i ω j ^ 2 ∂P ≤ 4 * B ^ 2 := fun i j => by
    have := integral_coord_sq_le_of_rpow hB hq (hE2i i) (hE2 i) j
    nlinarith [sq_nonneg B]
  have hcore := abs_rect_sub_le_of_trunc hX hY hindX hindY hG hX1 hY1 hYY hb hM1 hX3 hq hτ hρ0 hXq
    hρi hΔb hM2 hL hB hv hT hp a c
  have hclt := cltTerm_le_of_trunc hn hB hδ0 hp hℓΛ hs1 hD₁def hD₀D₁
  rw [← hlamdef] at hclt
  have hlog21 : 1 ≤ Real.log (2 * p) := one_le_log_two_mul hp
  have hlog2 : Real.log (2 * p) ≤ 2 * Real.log p := by
    rw [Real.log_mul (by norm_num) hp'.ne']; have := Real.log_two_lt_d9; linarith
  have hcomp := compRate_le_of_trunc hb (by positivity) hΔ hδ0 hp hlog21 hlog2
  have hshift := shift_le_of_trunc hb hδ0 hs2 hp hlog2 hn' hρ0 hnρ
  rw [← hτdef] at hshift
  refine hcore.trans ?_
  exact truncTerms_combine hb hD₁0 hδ0.le hnρ hclt hcomp hshift

lemma rectCLTTruncMainConst_nonneg {b : ℝ} (hb : 0 < b) : 0 ≤ rectCLTTruncMainConst b := by
  have := GaussianComparisonMax.stepC₁_nonneg
  have := GaussianComparisonMax.stepC₂_nonneg
  unfold rectCLTTruncMainConst
  positivity

/-- **[CCK17], Proposition 2.1, p. 2314, case (E.2), for every `q ≥ 2`** (closed rectangles
with finite endpoints). Let `X₁, …, Xₙ` be independent centered random vectors in `ℝᵖ`
(`log p ≥ 1`), and `Y₁, …, Yₙ` independent centered Gaussian vectors with
`E YᵢⱼYᵢₖ = E XᵢⱼXᵢₖ`, on the same probability space. Assume
* (M.1) `n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b > 0` for all `j`;
* (M.2), `k = 1` only: `E‖Xᵢ‖³ < ∞` and `n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ B` for all `j`, with `B > 0`;
* (E.2) `E (maxⱼ |Xᵢⱼ|/B)^q ≤ 2` for all `i` (with integrability), where `q ≥ 2`.
Then for all `a, c ∈ ℝᵖ`, with `D₁ = (B² log⁷(pn)/n)^{1/6}` and
`D₂ = (B² log³(pn)/n^{1-2/q})^{1/3}` ([CCK17], (9)),
`|P(a ≤ S^X ≤ c) − P(a ≤ S^Y ≤ c)| ≤ C(b) (D₁ + D₂)`, `C = rectCLTTruncConst b`, a constant
depending only on `b`.

This covers the range `2 ≤ q < 3`, where the proof of [CCK17], pp. 2333–2334, does not apply
(its step `E[|Z|³ 1{|Z| > t}] ≤ t^{3-q} E|Z|^q` needs `q ≥ 3`; see
`HighDimCLT.abs_rect_sub_le_of_polyMoment`). The proof is different: the summands are
truncated at `τ = D₂ √n/(log p)^{3/2}` and centered, Theorem 2.1 is applied to the bounded
truncations (whose tail term `M_{n,X}(φₙ)` vanishes), and the two Gaussian laws are compared by
the Gaussian comparison inequality and Nazarov's inequality (`abs_rect_sub_le_of_trunc`). The
key identity is `n (B/τ)^q ≤ D₂^{q/2} ≤ D₂` (`mul_div_truncLevel_rpow_le`), which needs `q ≥ 2`.

Deviations: `q ≥ 2` (for `0 < q < 2` the statement is not proved here; for `q ≤ 2`,
`B ≥ 1` and `log(pn) ≥ 1` it is trivial because then `D₂ ≥ 1`). Finiteness of the third
moments in (M.2) is explicit (`E‖Xᵢ‖³ < ∞`). Independence is required only within `(Xᵢ)` and
within `(Yᵢ)`; no Gaussian copy `W` and no independence between `X` and `Y` is needed. The
`k = 2` part of (M.2) and [CCK17]'s `Bₙ ≥ 1` are not used. For `q ≥ 3` the constant is
independent of `q` here, unlike `HighDimCLT.rectCLTConstPoly`. -/
theorem abs_rect_sub_le_of_polyMoment_of_two_le (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hindX : iIndepFun X P) (hindY : iIndepFun Y P)
    (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {B : ℝ} (hB : 0 < B) (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 2 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    (hp : 1 ≤ Real.log p) (a c : Fin p → ℝ) :
    |P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
      - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ c j}|
      ≤ rectCLTTruncConst b * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by
  obtain ⟨hn, -⟩ := pos_of_moment_bounds hX hX3 hb hM1 hM2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsm := rectCLTSmall_pos (b / 2)
  have hM := rectCLTTruncMainConst_nonneg hb
  have hD₀ : 0 ≤ B ^ 2 * Real.log (p * n) ^ 7 / n := by
    have : 0 ≤ Real.log (p * n) := by
      have hp' : (1 : ℝ) ≤ p * n := by
        have : (1 : ℝ) ≤ p := by
          have := Nat.pos_of_ne_zero (NeZero.ne p); exact_mod_cast this
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      exact Real.log_nonneg hp'
    positivity
  have hD₁0 : 0 ≤ (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hD₀ _
  have hδ0 : 0 ≤ (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (div_nonneg (by
      have : 0 ≤ Real.log (p * n) ^ 3 := by
        have := hD₀
        rcases le_or_gt 0 (Real.log (p * n)) with h | h
        · positivity
        · exfalso
          have h7 : Real.log (p * n) ^ 7 < 0 := Odd.pow_neg (by decide) h
          have : B ^ 2 * Real.log (p * n) ^ 7 / n < 0 :=
            div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h7) hn'
          linarith
      positivity) (Real.rpow_nonneg hn'.le _)) _
  unfold rectCLTTruncConst
  generalize hD₁def : (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) = D₁ at hD₁0
  generalize hδdef : (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ) = δ
    at hδ0
  have h6p : 0 < rectCLTSmall (b / 2) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hsm _
  have hinv := inv_nonneg.2 h6p.le
  have h12 : 0 ≤ 12 / b := by positivity
  have hC1 : 1 ≤ rectCLTTruncMainConst b + (rectCLTSmall (b / 2) ^ (1 / 6 : ℝ))⁻¹ + 1 + 12 / b := by
    linarith
  by_cases hs1 : B ^ 2 * Real.log (p * n) ^ 7 / n ≤ rectCLTSmall (b / 2)
  swap
  · push Not at hs1
    have h6 : rectCLTSmall (b / 2) ^ (1 / 6 : ℝ) ≤ D₁ :=
      hD₁def ▸ Real.rpow_le_rpow hsm.le hs1.le (by norm_num)
    calc _ ≤ 1 := abs_measureReal_sub_le_one _ _
      _ = (rectCLTSmall (b / 2) ^ (1 / 6 : ℝ))⁻¹ * rectCLTSmall (b / 2) ^ (1 / 6 : ℝ) := by
          field_simp
      _ ≤ (rectCLTSmall (b / 2) ^ (1 / 6 : ℝ))⁻¹ * (D₁ + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) hinv
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  by_cases hs2 : δ ≤ 1
  swap
  · push Not at hs2
    calc _ ≤ 1 := abs_measureReal_sub_le_one _ _
      _ ≤ 1 * (D₁ + δ) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hC1 (by positivity)
  by_cases hs3 : 12 * δ ^ 3 ≤ b
  swap
  · push Not at hs3
    have hδ3 : δ ^ 3 ≤ δ := by
      have := pow_le_pow_of_le_one hδ0 hs2 (by norm_num : 1 ≤ 3); simpa using this
    have h1 : 1 ≤ 12 / b * δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb]; linarith
    calc _ ≤ 1 := abs_measureReal_sub_le_one _ _
      _ ≤ 12 / b * (D₁ + δ) := h1.trans (mul_le_mul_of_nonneg_left (by linarith) h12)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h := abs_rect_sub_le_of_polyMoment_trunc_of_small hX hY hindX hindY hG hX1 hY1 hYY hb hM1 hB
    hX3 hM2 hq hE2i hE2 hp a c hn hs1 (hδdef ▸ hs2) (hδdef ▸ hs3)
  rw [hD₁def, hδdef] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- **[CCK17], Proposition 2.1, p. 2314, case (E.2), in the paper's range `q > 0`.** Under the
hypotheses of `abs_rect_sub_le_of_polyMoment_of_two_le` with `q > 0` in place of `q ≥ 2` and with
[CCK17]'s `Bₙ ≥ 1`, the same bound `C(b) (D_n^{(1)} + D_{n,q}^{(2)})` holds. For `q ≥ 2` this is
`abs_rect_sub_le_of_polyMoment_of_two_le`; for `0 < q < 2` it is trivial, since then
`n^{1-2/q} ≤ 1`, `Bₙ ≥ 1` and `log(pn) ≥ 1` give `D_{n,q}^{(2)} ≥ 1 ≥ |P(…) − P(…)|`. -/
theorem abs_rect_sub_le_of_polyMoment_of_pos (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hindX : iIndepFun X P) (hindY : iIndepFun Y P)
    (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 0 < q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    (hp : 1 ≤ Real.log p) (a c : Fin p → ℝ) :
    |P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
      - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ c j}|
      ≤ rectCLTTruncConst b * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by
  rcases le_or_gt 2 q with hq2 | hq2
  · exact abs_rect_sub_le_of_polyMoment_of_two_le hX hY hindX hindY hG hX1 hY1 hYY hb hM1
      (by linarith) hX3 hM2 hq2 hE2i hE2 hp a c
  obtain ⟨hn, -⟩ := pos_of_moment_bounds hX hX3 hb hM1 hM2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hΛ : 1 ≤ Real.log (p * n) :=
    hp.trans (Real.log_le_log hp' (by nlinarith))
  have hnq : (n : ℝ) ^ (1 - 2 / q) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos hn1 ?_
    have : 1 < 2 / q := by rw [lt_div_iff₀ hq]; linarith
    linarith
  have hnq0 : 0 < (n : ℝ) ^ (1 - 2 / q) := Real.rpow_pos_of_pos (by linarith) _
  have harg : 1 ≤ B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q) := by
    rw [le_div_iff₀ hnq0, one_mul]
    have : 1 ≤ B ^ 2 * Real.log (p * n) ^ 3 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hB) (one_le_pow₀ hΛ)
    linarith
  have hδ : 1 ≤ (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow harg (by norm_num)
  have hD₁ : 0 ≤ (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  have hC1 : 1 ≤ rectCLTTruncConst b := by
    have := rectCLTTruncMainConst_nonneg hb
    have := Real.rpow_pos_of_pos (rectCLTSmall_pos (b / 2)) (1 / 6 : ℝ)
    have : 0 ≤ 12 / b := by positivity
    unfold rectCLTTruncConst
    have := inv_nonneg.2 (Real.rpow_pos_of_pos (rectCLTSmall_pos (b / 2)) (1 / 6 : ℝ)).le
    linarith
  calc _ ≤ 1 := abs_measureReal_sub_le_one _ _
    _ ≤ 1 * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hC1 (by positivity)

/-- **`abs_rect_sub_le_of_polyMoment_of_two_le` on the full class `A^{re}`** (endpoints in
`[−∞, ∞]`, [CCK17], (4), p. 2312): under the same hypotheses, for all `a, c ∈ [−∞, ∞]ᵖ`,
`|P(S^X ∈ [a, c]) − P(S^Y ∈ [a, c])| ≤ C(b) (D_n^{(1)} + D_{n,q}^{(2)})`, by the transfer lemma
`HighDimRectExtended.abs_measureReal_extRect_sub_le`. -/
theorem abs_rect_sub_le_of_polyMoment_of_two_le_extRect (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hindX : iIndepFun X P) (hindY : iIndepFun Y P)
    (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {B : ℝ} (hB : 0 < B) (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 2 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    (hp : 1 ≤ Real.log p) (a c : Fin p → EReal) :
    |P.real (normSum X ⁻¹' HighDimRectExtended.extRect a c)
      - P.real (normSum Y ⁻¹' HighDimRectExtended.extRect a c)|
      ≤ rectCLTTruncConst b * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) :=
  HighDimRectExtended.abs_measureReal_extRect_sub_le (normSum X) (normSum Y)
    (abs_rect_sub_le_of_polyMoment_of_two_le hX hY hindX hindY hG hX1 hY1 hYY hb hM1 hB hX3 hM2 hq
      hE2i hE2 hp) a c

end PropE2

/-! ### Non-vacuity: Rademacher against Gaussian with `q = 5/2` -/

section Example

/-- **Non-vacuity of `abs_rect_sub_le_of_polyMoment_of_two_le`, with `q = 5/2`** (inside the range
`2 < q < 3` not covered by the proof of [CCK17]). Rademacher `Xᵢ` (i.i.d. `±1` coordinates)
against standard Gaussian `Yᵢ` satisfy (M.1) with `b = 1`, (M.2) (`k = 1`, `E‖Xᵢ‖³ < ∞`) and
(E.2) with `B = 2`, `q = 5/2` (`‖Xᵢ‖ ≤ 1` a.s., so `E (‖Xᵢ‖/2)^{5/2} ≤ 1 ≤ 2`). Hence for
`n ≥ 1`, `log p ≥ 1` and all `a, c`, the bound `C(1) (D_n^{(1)} + D_{n,5/2}^{(2)})` holds.
(Evidently, though not proved here, this bound tends to `0` as `n → ∞` with `p` fixed.)

This is a satisfiability check of the hypotheses, not an example that needs the range
`2 ≤ q < 3`: Rademacher vectors are bounded, so they also satisfy (E.2) with every `q ≥ 3`
and are covered by `HighDimCLT.abs_rect_sub_le_of_polyMoment`. -/
theorem radGaussCopy_abs_rect_sub_le_of_polyMoment_of_two_le (n p : ℕ) [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p) (a c : Fin p → ℝ) :
    |(radGaussCopyMeasure n p).real
        {ω | ∀ j, a j ≤ normSum (radGaussCopyVec n p 0) ω j
          ∧ normSum (radGaussCopyVec n p 0) ω j ≤ c j}
      - (radGaussCopyMeasure n p).real
        {ω | ∀ j, a j ≤ normSum (radGaussCopyVec n p 1) ω j
          ∧ normSum (radGaussCopyVec n p 1) ω j ≤ c j}|
      ≤ rectCLTTruncConst 1 * ((2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (2 ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / (5 / 2 : ℝ))) ^ (1 / 3 : ℝ)) := by
  obtain ⟨hX, hY, -, hind, hG, -, hX3, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  have hindX : iIndepFun (radGaussCopyVec n p 0) (radGaussCopyMeasure n p) :=
    hind.precomp (g := fun i : Fin n => ((0 : Fin 3), i)) fun _ _ h => (Prod.ext_iff.1 h).2
  have hindY := iIndepFun_Y_of_vecXYW hind
  have hb : ∀ i, ∀ᵐ ω ∂radGaussCopyMeasure n p, ‖radGaussCopyVec n p 0 i ω‖ ≤ 1 := fun i =>
    (measurePreserving_radGaussCopyVec n p 0 i).quasiMeasurePreserving.ae
      (p := fun x => ‖x‖ ≤ 1) (by rw [radGaussCopyLaw_zero]; exact ae_norm_le_one_rademacher_pi)
  have hbd : ∀ i, ∀ᵐ ω ∂radGaussCopyMeasure n p,
      ‖(‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (5 / 2 : ℝ)‖ ≤ 1 := fun i => by
    filter_upwards [hb i] with ω hω
    have h0 : 0 ≤ ‖radGaussCopyVec n p 0 i ω‖ / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_one h0 (by linarith) (by norm_num)
  have hE2i : ∀ i, Integrable (fun ω => (‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (5 / 2 : ℝ))
      (radGaussCopyMeasure n p) := fun i =>
    Integrable.of_bound (by have := hX i; fun_prop) _ (hbd i)
  have hE2 : ∀ i, ∫ ω, (‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (5 / 2 : ℝ) ∂radGaussCopyMeasure n p
      ≤ 2 := fun i => by
    have h := norm_integral_le_of_norm_le_const (hbd i)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (by norm_num))
  exact abs_rect_sub_le_of_polyMoment_of_two_le hX hY hindX hindY hG hX1 hY1 hYY one_pos hM1
    (by norm_num : (0 : ℝ) < 2) hX3 (fun j => (hL j).trans (by norm_num))
    (by norm_num : (2 : ℝ) ≤ 5 / 2) hE2i hE2 hp a c

end Example

end HighDimCLT
end EmpiricalProcess
