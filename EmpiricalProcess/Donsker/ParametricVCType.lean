/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.Moduli
import EmpiricalProcess.Bracketing.Euclidean

/-!
# Classes Lipschitz in a finite-dimensional parameter are VC-type

van der Vaart and Wellner (2023), §2.7.6, Theorem 2.7.17 (p. 246), and §2.6, Lemma 2.6.16
(p. 212) and Theorem 2.6.7 (p. 206).

A class `{f_θ : θ ∈ Θ}` with `Θ ⊆ ℝ^d` (sup norm) contained in a ball `‖θ − θ₀‖ ≤ R` and
`|f_θ − f_θ'| ≤ ‖θ − θ'‖ F` is VC-type in the packing form of
`EmpiricalProcess.SupremumCoupling.IsVCType`, with explicit constants `A = 6`, `v = d` that depend
neither on `R` nor on `F`: for every measurable `G` with `R |F| ≤ |G|` (for instance
`G = |f_{θ₀}| + R |F|`, an envelope of the class when `θ₀ ∈ Θ`), every finitely discrete
(empirical) `Q` and every `0 < ε ≤ 1`, `D(ε ‖G‖_{Q,2}, 𝓕, L₂(Q)) ≤ (6/ε)^d`. The proof is that of
Theorem 2.7.17 for the seminorm of `L₂(Q)` (a `δ`-net of `Θ` gives a `δ ‖F‖_{Q,2}`-net of the
class), with the grid nets of a box in `ℝ^d`; it gives the uniform entropy bound, which the
book states for brackets only.

## Main statements

* `lpPackingNumber_le_of_lipschitz_param`: for every measure `Q` and `δ > 0`,
  `D(2δ ‖F‖_{Q,2}, {f_θ : θ ∈ Θ}, L₂(Q)) ≤ (2R/δ + 2)^d`.
* `isVCType_of_lipschitz_param`: the class is VC-type with constants `(6, d)` for every
  measurable `G` with `R |F| ≤ |G|`.
* `isVCType_of_lipschitz_param_envelope`: the same with `G = |f_{θ₀}| + R |F|`, which is an
  envelope (`abs_le_envelope_of_lipschitz_param`) when `θ₀ ∈ Θ`.
* `isVCType_affine_param`: classes affine in the parameter,
  `{a + ∑ᵢ θᵢ bᵢ : ‖θ − θ₀‖ ≤ R}`, are VC-type with constants `(6, d)` and envelope
  `|a + ∑ᵢ θ₀ᵢ bᵢ| + R ∑ᵢ |bᵢ|`.
* `exists_isVCType_of_subset_finiteDimensional`: subsets of a finite-dimensional vector space
  of measurable functions (Lemma 2.6.16), with a measurable envelope, are VC-type with
  constants depending only on a bound on the dimension (through Theorem 2.6.7, not explicit).
* Non-vacuity: `isVCType_constants_example` (the infinite class of constants `{c : |c| ≤ 1}`
  with envelope `1`) and `isVCType_translates_example` (the translates `{x ↦ x − θ : |θ| ≤ 1}`
  on `ℝ` with the unbounded envelope `|x| + 1`).

## Deviations from the book

* Theorem 2.7.17 bounds bracketing numbers in a fixed norm. Here the same net argument bounds
  the packing numbers in `L₂(Q)` uniformly over `Q`, which is the form needed for VC-type
  classes; no integrability of `F` or of the class is needed (only `G` is measurable, so that its
  empirical `L₂` norms are finite).
* The Lipschitz condition is in the sup norm of `ℝ^d` and is assumed on `Θ` only. A Lipschitz
  condition in the Euclidean norm with envelope `F` gives this one with envelope `√d F`.
* The constants `(6, d)` are those of the library's packing form (a class with covering numbers
  `(A/ε)^v` in the sense of Chernozhukov, Chetverikov and Kato (2014), Definition 2.1, is
  VC-type here with `(2A, v)`).
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}

/-- `‖f_θ − f_θ'‖_{Q,p} ≤ ‖θ − θ'‖ ‖F‖_{Q,p}` when `|f_θ − f_θ'| ≤ ‖θ − θ'‖ F` pointwise. -/
theorem eLpNorm_sub_le_of_lipschitz_param {p : ℝ≥0∞} (Q : Measure 𝒳)
    {f : (Fin d → ℝ) → 𝒳 → ℝ} {F : 𝒳 → ℝ} {θ θ' : Fin d → ℝ} (hθ : Measurable (f θ))
    (hθ' : Measurable (f θ')) (h : ∀ x, |f θ x - f θ' x| ≤ ‖θ - θ'‖ * F x) :
    eLpNorm (f θ - f θ') p Q ≤ ENNReal.ofReal ‖θ - θ'‖ * eLpNorm F p Q := by
  calc eLpNorm (f θ - f θ') p Q ≤ eLpNorm (‖θ - θ'‖ • F) p Q :=
        eLpNorm_mono_real (hθ.sub hθ').aestronglyMeasurable fun x => by
          rw [Pi.sub_apply, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul]
          exact h x
    _ = ENNReal.ofReal ‖θ - θ'‖ * eLpNorm F p Q := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg _)]

/-- **Packing numbers of a class Lipschitz in a parameter** (the argument of Theorem 2.7.17,
p. 246, for the seminorm of `L₂(Q)`): if `‖θ − θ₀‖ ≤ R` on `Θ ⊆ ℝ^d` (sup norm) and
`|f_θ − f_θ'| ≤ ‖θ − θ'‖ F` for `θ, θ' ∈ Θ`, then for every measure `Q` and `δ > 0`,
`D(2δ ‖F‖_{Q,2}, {f_θ : θ ∈ Θ}, L₂(Q)) ≤ (2R/δ + 2)^d`. -/
theorem lpPackingNumber_le_of_lipschitz_param (Q : Measure 𝒳) {Θ : Set (Fin d → ℝ)}
    {θ₀ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R) (hΘ : ∀ θ ∈ Θ, ‖θ - θ₀‖ ≤ R)
    {f : (Fin d → ℝ) → 𝒳 → ℝ} (hfm : ∀ θ ∈ Θ, Measurable (f θ)) {F : 𝒳 → ℝ}
    (hlip : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ x, |f θ x - f θ' x| ≤ ‖θ - θ'‖ * F x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, (M : ℝ) ≤ (2 * R / δ + 2) ^ d ∧
      lpPackingNumber 2 Q (2 * (ENNReal.ofReal δ * eLpNorm F 2 Q)) (f '' Θ) ≤ M := by
  classical
  set A : Set (Fin d → ℝ) := {x | x + θ₀ ∈ Θ} with hAdef
  have hA : ∀ x ∈ A, ∀ i, |x i| ≤ R := fun x hx i => by
    have h := hΘ _ hx
    rw [add_sub_cancel_right] at h
    have hi := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at hi
    exact hi.trans h
  obtain ⟨S, hS, hnet⟩ := exists_net_of_subset_box hR hA hδ
  refine ⟨(S.image fun s : A => f ((s : Fin d → ℝ) + θ₀)).card,
    le_trans (Nat.cast_le.2 Finset.card_image_le) hS, ?_⟩
  refine lpPackingNumber_two_mul_le_card one_le_two ?_
  rintro _ ⟨θ, hθ, rfl⟩
  have hmem : θ - θ₀ ∈ A := by simp [hAdef, hθ]
  obtain ⟨s, hs, hds⟩ := hnet ⟨θ - θ₀, hmem⟩
  refine ⟨f ((s : Fin d → ℝ) + θ₀), Finset.mem_image_of_mem _ hs, ?_⟩
  have hdist : ‖θ - ((s : Fin d → ℝ) + θ₀)‖ ≤ δ := by
    rw [Subtype.dist_eq, dist_eq_norm] at hds
    have he : θ - ((s : Fin d → ℝ) + θ₀) = θ - θ₀ - (s : Fin d → ℝ) := by abel
    rw [he]
    exact hds
  refine (eLpNorm_sub_le_of_lipschitz_param Q (hfm θ hθ) (hfm _ s.2) (hlip θ hθ _ s.2)).trans ?_
  gcongr

/-- **Classes Lipschitz in a finite-dimensional parameter are VC-type** (Theorem 2.7.17,
p. 246, in the uniform-entropy form): if `‖θ − θ₀‖ ≤ R` on `Θ ⊆ ℝ^d` (sup norm) and
`|f_θ − f_θ'| ≤ ‖θ − θ'‖ F` for `θ, θ' ∈ Θ`, then `{f_θ : θ ∈ Θ}` is VC-type
(`SupremumCoupling.IsVCType`) with constants `A = 6`, `v = d` for every measurable `G` with
`R |F| ≤ |G|`. The constants depend neither on `R` nor on `F`.

The book bounds bracketing numbers in a fixed norm; the same net argument gives
`D(ε ‖G‖_{Q,2}) ≤ D(ε R ‖F‖_{Q,2}) ≤ (4/ε + 2)^d ≤ (6/ε)^d` for every empirical `Q`. If `R ≤ 0`
the class has at most one member. Non-vacuity: `isVCType_constants_example`,
`isVCType_translates_example`. -/
theorem isVCType_of_lipschitz_param {Θ : Set (Fin d → ℝ)} {θ₀ : Fin d → ℝ} {R : ℝ}
    (hΘ : ∀ θ ∈ Θ, ‖θ - θ₀‖ ≤ R) {f : (Fin d → ℝ) → 𝒳 → ℝ}
    (hfm : ∀ θ ∈ Θ, Measurable (f θ)) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hlip : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ x, |f θ x - f θ' x| ≤ ‖θ - θ'‖ * F x) {G : 𝒳 → ℝ}
    (hGm : Measurable G) (hG : ∀ x, R * |F x| ≤ |G x|) :
    SupremumCoupling.IsVCType (f '' Θ) G 6 d := by
  intro n y _ ε hε0 hε1
  set Q := empiricalMeasure y
  have hGtop : eLpNorm G 2 Q ≠ ⊤ := eLpNorm_empiricalMeasure_ne_top y hGm
  have h6 : (1 : ℝ) ≤ 6 / ε := by rw [le_div_iff₀ hε0]; linarith
  rw [Real.rpow_natCast]
  rcases le_or_gt R 0 with hR | hR
  · have hsub : f '' Θ ⊆ {f θ₀} := by
      rintro _ ⟨θ, hθ, rfl⟩
      have h0 : ‖θ - θ₀‖ ≤ 0 := (hΘ θ hθ).trans hR
      rw [norm_le_zero_iff, sub_eq_zero] at h0
      rw [h0]
      exact mem_singleton _
    have hpack : lpPackingNumber 2 Q ((ε * (eLpNorm G 2 Q).toReal).toNNReal : ℝ≥0∞) (f '' Θ) ≤
        1 :=
      iSup₂_le fun T hT => iSup_le fun _ =>
        (encard_le_encard (hT.trans hsub)).trans (by rw [encard_singleton])
    refine (ENat.toENNReal_le.2 hpack).trans ?_
    rw [ENat.toENNReal_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ h6)
  · obtain ⟨M, hM, hpack⟩ := lpPackingNumber_le_of_lipschitz_param Q hR.le hΘ hfm hlip
      (δ := ε * R / 2) (by positivity)
    have hRF : ENNReal.ofReal R * eLpNorm F 2 Q ≤ eLpNorm G 2 Q := by
      have h := eLpNorm_mono (p := 2) (μ := Q) (f := R • F) (g := G)
        (hFm.const_smul R).aestronglyMeasurable fun x => by
        rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_pos hR]
        exact hG x
      rwa [eLpNorm_const_smul, Real.eNorm_eq_ofReal hR.le] at h
    have hrad : 2 * (ENNReal.ofReal (ε * R / 2) * eLpNorm F 2 Q) ≤
        ((ε * (eLpNorm G 2 Q).toReal).toNNReal : ℝ≥0∞) := by
      change _ ≤ ENNReal.ofReal (ε * (eLpNorm G 2 Q).toReal)
      have he : 2 * (ENNReal.ofReal (ε * R / 2) * eLpNorm F 2 Q) =
          ENNReal.ofReal ε * (ENNReal.ofReal R * eLpNorm F 2 Q) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hε0.le]
        congr 2
        ring
      rw [he, ENNReal.ofReal_mul hε0.le, ENNReal.ofReal_toReal hGtop]
      gcongr
    refine (ENat.toENNReal_le.2 ((lpPackingNumber_anti hrad).trans hpack)).trans ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal (hM.trans (pow_le_pow_left₀ (by positivity) ?_ d))
    have he : 2 * R / (ε * R / 2) = 4 / ε := by field_simp; ring
    rw [he]
    have : 2 ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
    have h46 : 4 / ε + 2 / ε = 6 / ε := by ring
    linarith

omit [MeasurableSpace 𝒳] in
/-- The envelope of a class Lipschitz in a parameter: `|f_θ| ≤ |f_{θ₀}| + R |F|` on `Θ` when
`θ₀ ∈ Θ` and `‖θ − θ₀‖ ≤ R` on `Θ`. -/
theorem abs_le_envelope_of_lipschitz_param {Θ : Set (Fin d → ℝ)} {θ₀ : Fin d → ℝ}
    (hθ₀ : θ₀ ∈ Θ) {R : ℝ} (hΘ : ∀ θ ∈ Θ, ‖θ - θ₀‖ ≤ R) {f : (Fin d → ℝ) → 𝒳 → ℝ}
    {F : 𝒳 → ℝ} (hlip : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ x, |f θ x - f θ' x| ≤ ‖θ - θ'‖ * F x)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (x : 𝒳) : |f θ x| ≤ |f θ₀ x| + R * |F x| := by
  have h1 := hlip θ hθ θ₀ hθ₀ x
  have h2 : ‖θ - θ₀‖ * F x ≤ R * |F x| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hΘ θ hθ) (abs_nonneg _))
  have h3 := abs_sub_abs_le_abs_sub (f θ x) (f θ₀ x)
  linarith

/-- **Classes Lipschitz in a parameter, with their natural envelope**: under the hypotheses of
`isVCType_of_lipschitz_param`, with `f_{θ₀}` and `F` measurable, the class is VC-type with
constants `(6, d)` and envelope `|f_{θ₀}| + R |F|` (an envelope when `θ₀ ∈ Θ`,
`abs_le_envelope_of_lipschitz_param`). -/
theorem isVCType_of_lipschitz_param_envelope {Θ : Set (Fin d → ℝ)} {θ₀ : Fin d → ℝ} {R : ℝ}
    (hΘ : ∀ θ ∈ Θ, ‖θ - θ₀‖ ≤ R) {f : (Fin d → ℝ) → 𝒳 → ℝ}
    (hfm : ∀ θ ∈ Θ, Measurable (f θ)) (hf₀ : Measurable (f θ₀)) {F : 𝒳 → ℝ} (hF : Measurable F)
    (hlip : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ x, |f θ x - f θ' x| ≤ ‖θ - θ'‖ * F x) :
    SupremumCoupling.IsVCType (f '' Θ) (fun x => |f θ₀ x| + R * |F x|) 6 d := by
  refine isVCType_of_lipschitz_param hΘ hfm hF hlip
    ((continuous_abs.measurable.comp hf₀).add
      ((continuous_abs.measurable.comp hF).const_mul R)) fun x => ?_
  rcases le_or_gt 0 R with hR | hR
  · have h0 : 0 ≤ |f θ₀ x| + R * |F x| := by positivity
    rw [abs_of_nonneg h0]
    linarith [abs_nonneg (f θ₀ x)]
  · have : R * |F x| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hR.le (abs_nonneg _)
    exact this.trans (abs_nonneg _)

/-- **Classes affine in a finite-dimensional parameter are VC-type**: for measurable `a` and
`b₁, …, b_d`, the class `{a + ∑ᵢ θᵢ bᵢ : ‖θ − θ₀‖ ≤ R}` (sup norm) is VC-type with constants
`(6, d)` and envelope `|a + ∑ᵢ θ₀ᵢ bᵢ| + R ∑ᵢ |bᵢ|`. It is Lipschitz in `θ` with `F = ∑ᵢ |bᵢ|`
(`isVCType_of_lipschitz_param_envelope`). Lemma 2.6.16 (p. 212) gives VC-subgraph dimension at
most `d + 2` for this class (a subset of the span of `a, b₁, …, b_d`) without explicit
VC-type constants. -/
theorem isVCType_affine_param {a : 𝒳 → ℝ} {b : Fin d → 𝒳 → ℝ} (ha : Measurable a)
    (hb : ∀ i, Measurable (b i)) (θ₀ : Fin d → ℝ) (R : ℝ) :
    SupremumCoupling.IsVCType ((fun θ x => a x + ∑ i, θ i * b i x) '' Metric.closedBall θ₀ R)
      (fun x => |a x + ∑ i, θ₀ i * b i x| + R * ∑ i, |b i x|) 6 d := by
  have he : (fun x => |a x + ∑ i, θ₀ i * b i x| + R * ∑ i, |b i x|) =
      fun x => |a x + ∑ i, θ₀ i * b i x| + R * |∑ i, (|b i x|)| := funext fun x => by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (b i x))]
  rw [he]
  have hm : ∀ θ : Fin d → ℝ, Measurable fun x => a x + ∑ i, θ i * b i x := fun θ =>
    ha.add (Finset.measurable_sum _ fun i _ => measurable_const.mul (hb i))
  refine isVCType_of_lipschitz_param_envelope (fun θ hθ => mem_closedBall_iff_norm.1 hθ)
    (fun θ _ => hm θ) (hm θ₀)
    (Finset.measurable_sum _ fun i _ => continuous_abs.measurable.comp (hb i))
    (fun θ _ θ' _ x => ?_)
  have he : a x + ∑ i, θ i * b i x - (a x + ∑ i, θ' i * b i x) =
      ∑ i, (θ - θ') i * b i x := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply]
    ring
  rw [he, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have hi := norm_le_pi_norm (θ - θ') i
  rw [Real.norm_eq_abs] at hi
  exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)

/-- **Subsets of finite-dimensional vector spaces of functions are VC-type** (Lemma 2.6.16,
p. 212, with Theorem 2.6.7, p. 206): for every `r` there are constants `A, v > 0` such that
every class `𝓕` of measurable functions contained in a vector space of dimension at most `r`,
with a measurable envelope `F ≥ 0`, is VC-type with constants `(A, v)`. The subgraphs shatter no
set of `r + 2` points (`not_shatters_subgraph_of_finrank_add_two_le`), and
`SupremumCoupling.exists_isVCType_of_vcSubgraph` applies. The constants are not explicit; for
classes affine in a bounded parameter see `isVCType_affine_param`. -/
theorem exists_isVCType_of_subset_finiteDimensional (r : ℕ) :
    ∃ A v : ℝ, 0 < A ∧ 0 < v ∧ ∀ {α : Type*} [MeasurableSpace α] (V : Submodule ℝ (α → ℝ))
      [FiniteDimensional ℝ V], Module.finrank ℝ V ≤ r → ∀ (𝓕 : Set (α → ℝ)),
      𝓕 ⊆ (V : Set (α → ℝ)) → ∀ (F : α → ℝ), Measurable F → (∀ x, 0 ≤ F x) →
      (∀ f ∈ 𝓕, Measurable f) → (∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) →
        SupremumCoupling.IsVCType 𝓕 F A v := by
  obtain ⟨A, v, hA, hv, h⟩ := SupremumCoupling.exists_isVCType_of_vcSubgraph (r + 1)
  refine ⟨A, v, hA, hv, fun {α} _ V _ hVr 𝓕 h𝓕 F hF hF0 hm henv => ?_⟩
  refine h 𝓕 F hF hF0 hm henv fun s hs => ?_
  by_contra hlt
  push Not at hlt
  exact not_shatters_subgraph_of_finrank_add_two_le V (by omega)
    (hs.mono_left (image_mono h𝓕))

/-! ### Non-vacuity -/

/-- **Non-vacuity of `isVCType_of_lipschitz_param`** for an infinite class: the constants
`{c : |c| ≤ 1}` (as functions of `x`, parameter in `ℝ¹`) with envelope `1` are VC-type with
constants `(6, 1)`. -/
theorem isVCType_constants_example :
    SupremumCoupling.IsVCType ((fun (θ : Fin 1 → ℝ) (_ : 𝒳) => θ 0) '' Metric.closedBall 0 1)
      (fun _ => 1) 6 1 := by
  have h := isVCType_of_lipschitz_param (𝒳 := 𝒳) (Θ := Metric.closedBall (0 : Fin 1 → ℝ) 1)
    (θ₀ := 0) (R := 1) (fun θ hθ => mem_closedBall_iff_norm.1 hθ)
    (f := fun θ _ => θ 0) (fun _ _ => measurable_const) (F := fun _ => 1) measurable_const
    (fun θ _ θ' _ _ => by
      have hi := norm_le_pi_norm (θ - θ') 0
      rw [Real.norm_eq_abs, Pi.sub_apply] at hi
      simpa using hi) (G := fun _ => 1) measurable_const (fun _ => by simp)
  simpa using h

/-- **Non-vacuity of `isVCType_of_lipschitz_param_envelope`** with an unbounded envelope: the
translates `{x ↦ x − θ : |θ| ≤ 1}` on `ℝ` (parameter in `ℝ¹`) are VC-type with constants
`(6, 1)` and envelope `|x| + 1`. -/
theorem isVCType_translates_example :
    SupremumCoupling.IsVCType ((fun (θ : Fin 1 → ℝ) (x : ℝ) => x - θ 0) '' Metric.closedBall 0 1)
      (fun x => |x| + 1) 6 1 := by
  have h := isVCType_of_lipschitz_param_envelope (Θ := Metric.closedBall (0 : Fin 1 → ℝ) 1)
    (θ₀ := 0) (R := 1) (fun θ hθ => mem_closedBall_iff_norm.1 hθ)
    (f := fun θ (x : ℝ) => x - θ 0) (fun _ _ => measurable_id.sub measurable_const)
    (measurable_id.sub measurable_const) (F := fun _ => 1) measurable_const
    (fun θ _ θ' _ _ => by
      have hi := norm_le_pi_norm (θ - θ') 0
      rw [Real.norm_eq_abs, Pi.sub_apply] at hi
      have : |θ' 0 - θ 0| = |θ 0 - θ' 0| := abs_sub_comm _ _
      simpa [this] using hi)
  simpa using h

end EmpiricalProcess
