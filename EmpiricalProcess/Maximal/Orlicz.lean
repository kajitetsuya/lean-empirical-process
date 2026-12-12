/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.Young
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Orlicz norms

van der Vaart and Wellner (2023), §2.2.1, p. 144:
`‖X‖_ψ = inf {C > 0 : E ψ(|X| / C) ≤ 1}`, with `inf ∅ = ∞`.

The norm is defined for `[0, ∞]`-valued variables (`orliczNormENN`), so that suprema of
families of variables can be measured without junk values, and for real variables through
`‖X ω‖ₑ = |X ω|` (`orliczNorm`). Expectations are lower Lebesgue integrals; the results that
integrate assume `AEMeasurable`.

## Main results

* `orliczNormENN_le`, `IsYoung.lintegral_le_one_of_lt`: the defining property.
* `IsYoung.orliczNormENN_mono_ae`, `IsYoung.orliczNormENN_const_mul_le`.
* `IsYoung.orliczNormENN_add_le`, `IsYoung.orliczNormENN_sum_le`: the triangle inequality
  (the "norm" property asserted on p. 144).
* `IsYoung.meas_lt_le`: the Markov tail bound `P(|X| > x) ≤ 1 / ψ(x / ‖X‖_ψ)` of p. 145, with any
  `C > ‖X‖_ψ` in place of the norm.
* `IsYoung.orliczNormENN_iSup_le`: monotone convergence.
* `IsYoung.exists_lintegral_le`: `E Y ≤ κ_ψ ‖Y‖_ψ` for a constant depending only on `ψ`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ψ : ℝ → ℝ} {Y Z : Ω → ℝ≥0∞}

/-- The Orlicz norm of a `[0, ∞]`-valued random variable (p. 144). -/
noncomputable def orliczNormENN (ψ : ℝ → ℝ) (Y : Ω → ℝ≥0∞) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨅ (C : ℝ≥0) (_ : 0 < C) (_ : ∫⁻ ω, youngExt ψ (Y ω / C) ∂μ ≤ 1), (C : ℝ≥0∞)

/-- The Orlicz norm `‖X‖_ψ` of a real random variable (p. 144). -/
noncomputable def orliczNorm (ψ : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  orliczNormENN ψ (fun ω => ‖X ω‖ₑ) μ

theorem orliczNormENN_le {C : ℝ≥0} (hC : 0 < C)
    (h : ∫⁻ ω, youngExt ψ (Y ω / C) ∂μ ≤ 1) : orliczNormENN ψ Y μ ≤ C :=
  iInf_le_of_le C (iInf_le_of_le hC (iInf_le (fun _ => (C : ℝ≥0∞)) h))

/-- To bound a quantity in `[0, ∞]` it suffices to bound it by every real number above. -/
theorem ENNReal_le_of_forall_coe_gt {x y : ℝ≥0∞} (h : ∀ r : ℝ≥0, y < r → x ≤ r) : x ≤ y := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  exact lt_of_le_of_lt (h r hr1) hr2

namespace IsYoung

variable (hψ : IsYoung ψ)
include hψ

theorem measurable_youngExt : Measurable (youngExt ψ) := hψ.continuous_youngExt.measurable

/-- Every `C` above the norm is admissible. -/
theorem lintegral_le_one_of_lt {C : ℝ≥0} (hC : orliczNormENN ψ Y μ < C) :
    ∫⁻ ω, youngExt ψ (Y ω / C) ∂μ ≤ 1 := by
  simp only [orliczNormENN, iInf_lt_iff] at hC
  obtain ⟨C', hC'0, hC'1, hlt⟩ := hC
  refine le_trans (lintegral_mono fun ω => hψ.monotone_youngExt ?_) hC'1
  exact ENNReal.div_le_div_left (by exact_mod_cast hlt.le) _

theorem orliczNormENN_mono_ae (h : Y ≤ᵐ[μ] Z) : orliczNormENN ψ Y μ ≤ orliczNormENN ψ Z μ := by
  refine le_iInf fun C => le_iInf fun hC => le_iInf fun hZ => orliczNormENN_le hC ?_
  refine le_trans (lintegral_mono_ae ?_) hZ
  filter_upwards [h] with ω hω
  exact hψ.monotone_youngExt (ENNReal.div_le_div_right hω _)

theorem orliczNormENN_mono (h : ∀ ω, Y ω ≤ Z ω) :
    orliczNormENN ψ Y μ ≤ orliczNormENN ψ Z μ :=
  hψ.orliczNormENN_mono_ae (Eventually.of_forall h)

theorem orliczNormENN_zero : orliczNormENN ψ (fun _ => (0 : ℝ≥0∞)) μ = 0 := by
  refine le_antisymm (ENNReal_le_of_forall_coe_gt fun r hr => ?_) bot_le
  have hr0 : 0 < r := by exact_mod_cast hr
  exact orliczNormENN_le hr0 (by simp [hψ.youngExt_zero])

theorem orliczNormENN_const_mul_le (c : ℝ≥0) :
    orliczNormENN ψ (fun ω => c * Y ω) μ ≤ c * orliczNormENN ψ Y μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [hψ.orliczNormENN_zero]
  refine ENNReal_le_of_forall_coe_gt fun r hr => ?_
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc
  have hlt : orliczNormENN ψ Y μ < (r : ℝ≥0∞) / c := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hc') (Or.inl ENNReal.coe_ne_top), mul_comm]
  obtain ⟨C, hC1, hC2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  have hC0 : 0 < C := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hC1)
  have hadm := hψ.lintegral_le_one_of_lt hC1
  calc orliczNormENN ψ (fun ω => c * Y ω) μ ≤ (c * C : ℝ≥0) := by
        refine orliczNormENN_le (mul_pos (pos_iff_ne_zero.2 hc) hC0) ?_
        refine le_of_eq_of_le (lintegral_congr fun ω => ?_) hadm
        rw [ENNReal.coe_mul, ENNReal.mul_div_mul_left _ _ hc' ENNReal.coe_ne_top]
    _ ≤ r := by
        rw [ENNReal.coe_mul]
        calc (c : ℝ≥0∞) * C ≤ c * (r / c) := by gcongr
          _ = r := ENNReal.mul_div_cancel hc' ENNReal.coe_ne_top

/-- Two admissible constants add up to an admissible constant for the sum (convexity). -/
theorem lintegral_add_le_one (hY : AEMeasurable Y μ) {C₁ C₂ : ℝ≥0}
    (h₁ : 0 < C₁) (h₂ : 0 < C₂) (hY1 : ∫⁻ ω, youngExt ψ (Y ω / C₁) ∂μ ≤ 1)
    (hZ1 : ∫⁻ ω, youngExt ψ (Z ω / C₂) ∂μ ≤ 1) :
    ∫⁻ ω, youngExt ψ ((Y ω + Z ω) / (C₁ + C₂ : ℝ≥0)) ∂μ ≤ 1 := by
  set S : ℝ≥0∞ := ((C₁ + C₂ : ℝ≥0) : ℝ≥0∞)
  have hS0 : S ≠ 0 := ENNReal.coe_ne_zero.2 (add_pos h₁ h₂).ne'
  have hSt : S ≠ ⊤ := ENNReal.coe_ne_top
  have hC₁0 : (C₁ : ℝ≥0∞) ≠ 0 := by exact_mod_cast h₁.ne'
  have hC₂0 : (C₂ : ℝ≥0∞) ≠ 0 := by exact_mod_cast h₂.ne'
  set a : ℝ≥0∞ := C₁ / S
  set b : ℝ≥0∞ := C₂ / S
  have hab : a + b = 1 := by
    rw [← ENNReal.add_div, ← ENNReal.coe_add, ENNReal.div_self hS0 hSt]
  have hsplit : ∀ y : ℝ≥0∞, ∀ C : ℝ≥0, (C : ℝ≥0∞) ≠ 0 → (C / S) * (y / C) = y / S := by
    intro y C hC
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_comm y, ← mul_assoc,
      mul_assoc (C : ℝ≥0∞), mul_comm (S⁻¹), ← mul_assoc, ENNReal.mul_inv_cancel hC
        ENNReal.coe_ne_top, one_mul, mul_comm]
  have hpt : ∀ ω, youngExt ψ ((Y ω + Z ω) / S) ≤
      a * youngExt ψ (Y ω / C₁) + b * youngExt ψ (Z ω / C₂) := by
    intro ω
    rw [ENNReal.add_div, ← hsplit (Y ω) C₁ hC₁0, ← hsplit (Z ω) C₂ hC₂0]
    exact hψ.youngExt_add_le hab _ _
  have hmY : AEMeasurable (fun ω => youngExt ψ (Y ω / C₁)) μ :=
    hψ.measurable_youngExt.comp_aemeasurable (hY.div_const _)
  calc ∫⁻ ω, youngExt ψ ((Y ω + Z ω) / S) ∂μ
      ≤ ∫⁻ ω, a * youngExt ψ (Y ω / C₁) + b * youngExt ψ (Z ω / C₂) ∂μ := lintegral_mono hpt
    _ = a * ∫⁻ ω, youngExt ψ (Y ω / C₁) ∂μ + b * ∫⁻ ω, youngExt ψ (Z ω / C₂) ∂μ := by
        rw [lintegral_add_left' (hmY.const_mul a), lintegral_const_mul' _ _
          (ENNReal.div_ne_top ENNReal.coe_ne_top hS0), lintegral_const_mul' _ _
          (ENNReal.div_ne_top ENNReal.coe_ne_top hS0)]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by rw [mul_one, mul_one, hab]

/-- **Triangle inequality** for the Orlicz norm (p. 144). Only one summand needs to be
measurable. -/
theorem orliczNormENN_add_le (hY : AEMeasurable Y μ) :
    orliczNormENN ψ (fun ω => Y ω + Z ω) μ ≤ orliczNormENN ψ Y μ + orliczNormENN ψ Z μ := by
  refine ENNReal_le_of_forall_coe_gt fun r hr => ?_
  obtain ⟨C₁, C₂, h₁, h₂, hsum⟩ : ∃ C₁ C₂ : ℝ≥0, orliczNormENN ψ Y μ < C₁ ∧
      orliczNormENN ψ Z μ < C₂ ∧ ((C₁ + C₂ : ℝ≥0) : ℝ≥0∞) ≤ r := by
    have hyt : orliczNormENN ψ Y μ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (le_self_add.trans hr.le)
    have hzt : orliczNormENN ψ Z μ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans hr.le)
    set y := (orliczNormENN ψ Y μ).toNNReal with hy
    set z := (orliczNormENN ψ Z μ).toNNReal with hz
    have hyz : y + z < r := by
      have : ((y + z : ℝ≥0) : ℝ≥0∞) < r := by
        rw [ENNReal.coe_add, hy, hz, ENNReal.coe_toNNReal hyt, ENNReal.coe_toNNReal hzt]
        exact hr
      exact_mod_cast this
    set δ : ℝ≥0 := (r - (y + z)) / 2 with hδdef
    have hδ : 0 < δ := div_pos (tsub_pos_of_lt hyz) two_pos
    refine ⟨y + δ, z + δ, ?_, ?_, ?_⟩
    · rw [← ENNReal.coe_toNNReal hyt]
      exact_mod_cast lt_add_of_pos_right _ hδ
    · rw [← ENNReal.coe_toNNReal hzt]
      exact_mod_cast lt_add_of_pos_right _ hδ
    · have h2 : δ + δ = r - (y + z) := add_halves _
      have : y + δ + (z + δ) = r := by
        calc y + δ + (z + δ) = (y + z) + (δ + δ) := by ring
          _ = r := by rw [h2, add_tsub_cancel_of_le hyz.le]
      rw [this]
  have hC₁ : 0 < C₁ := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le h₁)
  have hC₂ : 0 < C₂ := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le h₂)
  exact (orliczNormENN_le (add_pos hC₁ hC₂) (hψ.lintegral_add_le_one hY hC₁ hC₂
    (hψ.lintegral_le_one_of_lt h₁) (hψ.lintegral_le_one_of_lt h₂))).trans hsum

theorem orliczNormENN_sum_le {ι : Type*} (s : Finset ι) {Y : ι → Ω → ℝ≥0∞}
    (hY : ∀ i ∈ s, AEMeasurable (Y i) μ) :
    orliczNormENN ψ (fun ω => ∑ i ∈ s, Y i ω) μ ≤ ∑ i ∈ s, orliczNormENN ψ (Y i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hψ.orliczNormENN_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    calc orliczNormENN ψ (fun ω => Y a ω + ∑ i ∈ s, Y i ω) μ
        ≤ orliczNormENN ψ (Y a) μ + orliczNormENN ψ (fun ω => ∑ i ∈ s, Y i ω) μ :=
          hψ.orliczNormENN_add_le (hY a (Finset.mem_insert_self a s))
      _ ≤ _ := add_le_add le_rfl (ih fun i hi => hY i (Finset.mem_insert_of_mem hi))

/-- **Markov's inequality for Orlicz norms** (p. 145): `P(Y > x) ≤ 1 / ψ(x / C)` for every
`C > ‖Y‖_ψ`. -/
theorem meas_lt_le (hY : AEMeasurable Y μ) {C : ℝ≥0} (hC : orliczNormENN ψ Y μ < C)
    (x : ℝ≥0∞) : μ {ω | x < Y ω} ≤ (youngExt ψ (x / C))⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  calc youngExt ψ (x / C) * μ {ω | x < Y ω}
      ≤ youngExt ψ (x / C) * μ {ω | youngExt ψ (x / C) ≤ youngExt ψ (Y ω / C)} := by
        refine mul_le_mul_of_nonneg_left (measure_mono fun ω hω => ?_) zero_le
        exact hψ.monotone_youngExt (ENNReal.div_le_div_right (le_of_lt hω) _)
    _ ≤ ∫⁻ ω, youngExt ψ (Y ω / C) ∂μ :=
        mul_meas_ge_le_lintegral₀ (hψ.measurable_youngExt.comp_aemeasurable (hY.div_const _)) _
    _ ≤ 1 := hψ.lintegral_le_one_of_lt hC

/-- **Monotone convergence** for Orlicz norms. -/
theorem orliczNormENN_iSup_le {Y : ℕ → Ω → ℝ≥0∞} (hY : ∀ n, AEMeasurable (Y n) μ)
    (hmono : ∀ ω, Monotone fun n => Y n ω) :
    orliczNormENN ψ (fun ω => ⨆ n, Y n ω) μ ≤ ⨆ n, orliczNormENN ψ (Y n) μ := by
  refine ENNReal_le_of_forall_coe_gt fun C hC => ?_
  have hC0 : 0 < C := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hC)
  refine orliczNormENN_le hC0 ?_
  have hn : ∀ n, ∫⁻ ω, youngExt ψ (Y n ω / C) ∂μ ≤ 1 := fun n =>
    hψ.lintegral_le_one_of_lt (lt_of_le_of_lt (le_iSup (fun n => orliczNormENN ψ (Y n) μ) n) hC)
  calc ∫⁻ ω, youngExt ψ ((⨆ n, Y n ω) / C) ∂μ = ∫⁻ ω, ⨆ n, youngExt ψ (Y n ω / C) ∂μ := by
        congr 1
        ext ω
        rw [ENNReal.iSup_div, hψ.youngExt_iSup]
    _ = ⨆ n, ∫⁻ ω, youngExt ψ (Y n ω / C) ∂μ := by
        refine lintegral_iSup'
          (fun n => hψ.measurable_youngExt.comp_aemeasurable ((hY n).div_const _)) ?_
        exact Eventually.of_forall fun ω n m hnm =>
          hψ.monotone_youngExt (ENNReal.div_le_div_right (hmono ω hnm) _)
    _ ≤ 1 := iSup_le hn

/-- Pointwise linear bound: `y ≤ x₀ + (x₀ / ψ x₀) ψ(y)` on `[0, ∞]`. -/
theorem le_add_mul_youngExt {x₀ : ℝ} (hx₀ : 0 < x₀) (hψx₀ : 0 < ψ x₀) (y : ℝ≥0∞) :
    y ≤ ENNReal.ofReal x₀ + ENNReal.ofReal (x₀ / ψ x₀) * youngExt ψ y := by
  by_cases hy : y = ⊤
  · subst hy
    rw [youngExt_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (div_pos hx₀ hψx₀)).ne']
    simp
  rw [youngExt_of_ne_top ψ hy, ← ENNReal.ofReal_mul (div_pos hx₀ hψx₀).le,
    ← ENNReal.ofReal_add hx₀.le
      (mul_nonneg (div_pos hx₀ hψx₀).le (hψ.nonneg ENNReal.toReal_nonneg))]
  conv_lhs => rw [← ENNReal.ofReal_toReal hy]
  exact ENNReal.ofReal_le_ofReal (hψ.le_add_mul hx₀ hψx₀ ENNReal.toReal_nonneg)

/-- The mean is bounded by a multiple of the Orlicz norm, with a constant depending only on `ψ`
(for `ψ(x) = x` this is the identity; in general a crude form of Jensen's inequality). -/
theorem exists_lintegral_le : ∃ κ : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ≥0∞), AEMeasurable Y μ →
      ∫⁻ ω, Y ω ∂μ ≤ κ * orliczNormENN ψ Y μ := by
  obtain ⟨x₀, hx₀, hψx₀⟩ := hψ.exists_pos
  set a : ℝ≥0∞ := ENNReal.ofReal x₀
  set b : ℝ≥0∞ := ENNReal.ofReal (x₀ / ψ x₀)
  refine ⟨(x₀ + x₀ / ψ x₀).toNNReal, fun {Ω} _ μ _ Y hY => ?_⟩
  have hκ : ((x₀ + x₀ / ψ x₀).toNNReal : ℝ≥0∞) = a + b :=
    ENNReal.ofReal_add hx₀.le (div_pos hx₀ hψx₀).le
  have hκ0 : ((x₀ + x₀ / ψ x₀).toNNReal : ℝ≥0∞) ≠ 0 := by
    rw [hκ]
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hx₀) le_self_add).ne'
  rw [mul_comm, ← ENNReal.div_le_iff hκ0 ENNReal.coe_ne_top]
  refine ENNReal_le_of_forall_coe_gt fun C hC => ?_
  have hC0 : 0 < C := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hC)
  have hC0' : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC0.ne'
  have hadm := hψ.lintegral_le_one_of_lt hC
  rw [ENNReal.div_le_iff hκ0 ENNReal.coe_ne_top, hκ]
  calc ∫⁻ ω, Y ω ∂μ = ∫⁻ ω, C * (Y ω / C) ∂μ := by
        congr 1
        ext ω
        rw [ENNReal.mul_div_cancel hC0' ENNReal.coe_ne_top]
    _ = C * ∫⁻ ω, Y ω / C ∂μ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ C * ∫⁻ ω, a + b * youngExt ψ (Y ω / C) ∂μ :=
        mul_le_mul_of_nonneg_left (lintegral_mono fun ω => hψ.le_add_mul_youngExt hx₀ hψx₀ _)
          zero_le
    _ = C * (a + b * ∫⁻ ω, youngExt ψ (Y ω / C) ∂μ) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ C * (a + b * 1) := by gcongr
    _ = C * (a + b) := by rw [mul_one]

end IsYoung

/-! ### Interfaces for the finite-maximum inequality (Lemma 2.2.2) -/

/-- The growth condition of Lemma 2.2.2 and Theorem 2.2.4,
`limsup_{x, y → ∞} ψ(x) ψ(y) / ψ(c x y) < ∞` for some constant `c` (p. 146), written without
quotients: for some `c > 0`, `M` and `x₀`, `ψ x ψ y ≤ M ψ (c x y)` for all `x, y ≥ x₀`. Since a
Young function tends to infinity (`IsYoung.tendsto_atTop`), the two forms agree, reading the
book's constant `c` as positive (`ψ(c x y)` is only meaningful for `c > 0`). -/
def GrowthCondition (ψ : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∃ M x₀ : ℝ, ∀ x y, x₀ ≤ x → x₀ ≤ y → ψ x * ψ y ≤ M * ψ (c * x * y)

/-- The conclusion of Lemma 2.2.2 with constant `K` under `μ`: for finitely many variables,
`‖max Yᵢ‖_ψ ≤ K ψ⁻¹(m) max ‖Yᵢ‖_ψ`. Stated for a finite set of `[0, ∞]`-valued variables;
`FiniteMaxBound.le_indexed` gives the indexed form. -/
def FiniteMaxBound (ψ : ℝ → ℝ) (K : ℝ≥0) (μ : Measure Ω) : Prop :=
  ∀ s : Finset (Ω → ℝ≥0∞), (∀ Y ∈ s, AEMeasurable Y μ) →
    orliczNormENN ψ (fun ω => s.sup fun Y => Y ω) μ ≤
      K * youngInv ψ s.card * s.sup fun Y => orliczNormENN ψ Y μ

/-- The indexed form of `FiniteMaxBound`: a family indexed by a finite set `I`. -/
theorem FiniteMaxBound.le_indexed {K : ℝ≥0} (h : FiniteMaxBound ψ K μ) {ι : Type*}
    (I : Finset ι) (Y : ι → Ω → ℝ≥0∞) (hY : ∀ i ∈ I, AEMeasurable (Y i) μ) :
    orliczNormENN ψ (fun ω => I.sup fun i => Y i ω) μ ≤
      K * youngInv ψ I.card * I.sup fun i => orliczNormENN ψ (Y i) μ := by
  classical
  have h1 := h (I.image Y) (by
    intro Z hZ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hZ
    exact hY i hi)
  simp only [Finset.sup_image] at h1
  refine h1.trans ?_
  gcongr
  · exact youngInv_mono ψ (by exact_mod_cast Finset.card_image_le)
  · exact le_rfl

end EmpiricalProcess
