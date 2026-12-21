/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ConditionalCriteriaEuclidean

/-!
# Theorem 1.13.1 (vi) with the book's integrability hypothesis

van der Vaart and Wellner (2023), Theorem 1.13.1 (vi) (p. 77; proof pp. 77–78).

Statement (vi): if `Xₙ ≥ 0` for every `n` and `E(e^{⟨t, Xₙ⟩} | 𝓑ₙ) → ∫ e^{⟨t, x⟩} dL(x) < ∞` in
probability for every `t ≤ 0`, then `d_BL(L(Xₙ | 𝓑ₙ), L) → 0` in probability.

`condWeakConvOuterProb_of_laplace` proves this under the additional hypothesis
`L([0, ∞)ᵏ) = 1`. For a nonzero outer measure and a nontrivial filter, the conditional Laplace
transforms at `t = −k eᵢ` lie in `[0, 1]`, so their limits `∫ e^{−k xᵢ} dL(x)` do too, and if `L`
charged `{xᵢ < −δ}` these integrals would be at least `e^{kδ} L{xᵢ < −δ} → ∞`.

## Main declarations

* `le_of_tendstoOuterProb_const_of_ae_le`: a limit in outer probability of variables bounded
  above by `b` almost surely is at most `b` (for `μ ≠ 0` and a nontrivial filter).
* `measure_compl_nonnegOrthant_eq_zero_of_tendstoOuterProb_laplace`: the hypotheses of (vi)
  force `L([0, ∞)ᵏ) = 1` when `μ ≠ 0` and the filter is nontrivial.
* `condWeakConvOuterProb_of_laplace_of_integrable`:
  **Theorem 1.13.1, (vi) ⇒ (i)** with the book's hypotheses.

## Deviations

* As in `Weak.ConditionalCriteriaEuclidean`, the conditional laws are arbitrary probability laws
  `κₙ : Ω → Measure ℝᵏ` on one sample space, `Xₙ ≥ 0` is `κₙ(ω)([0, ∞)ᵏ) = 1` almost surely, and
  the conditional Laplace transforms are Bochner integrals. The book's finiteness condition
  `∫ e^{⟨t, x⟩} dL(x) < ∞` is integrability (`hL`). It cannot be dropped in this form: a Bochner
  integral of a nonintegrable function is `0`, and for `κₙ = δₙ` on `ℝ` and any `L` with
  `∫ e^{tx} dL = ∞` for every `t < 0`, all other hypotheses hold while `δₙ` does not converge.
* Only `t = −k eᵢ` (`k ∈ ℕ`) and the vectors with nonpositive integer coordinates are used.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set

/-- A limit in outer probability of variables that are bounded above by `b` almost surely is at
most `b` along a nontrivial filter for a nonzero measure (VW 2023, p. 77). -/
theorem le_of_tendstoOuterProb_const_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {I : Type*} {l : Filter I} [l.NeBot] (hμ : μ ≠ 0) {Y : I → Ω → ℝ} {b c : ℝ} (hY : ∀ n, ∀ᵐ ω ∂μ, Y n ω ≤ b)
    (h : TendstoOuterProb μ Y l fun _ => c) : c ≤ b := by
  by_contra hcb
  push Not at hcb
  have hε : 0 < (c - b) / 2 := by linarith
  have hge : ∀ n, μ univ ≤ μ {ω | (c - b) / 2 < dist (Y n ω) c} := fun n => by
    refine measure_mono_ae ?_
    filter_upwards [hY n] with ω hω _
    show (c - b) / 2 < dist (Y n ω) c
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have h0 := ge_of_tendsto' (h _ hε) hge
  exact hμ (Measure.measure_univ_eq_zero.1 (le_antisymm h0 zero_le))

section Euclidean

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} [Fintype ι]

theorem inner_single_neg_natCast [DecidableEq ι] (i : ι) (k : ℕ) (x : EuclideanSpace ℝ ι) :
    inner ℝ (EuclideanSpace.single i (-(k : ℝ))) x = -((k : ℝ) * x i) := by
  rw [EuclideanSpace.inner_single_left]
  simp

omit [Fintype ι] in
theorem single_neg_natCast_apply_nonpos [DecidableEq ι] (i : ι) (k : ℕ) (j : ι) :
    (EuclideanSpace.single i (-(k : ℝ)) : EuclideanSpace ℝ ι) j ≤ 0 := by
  by_cases hj : j = i <;> simp [EuclideanSpace.single, hj]

omit [Fintype ι] in
/-- On a probability measure concentrated on `[0, ∞)ᵏ`, `∫ e^{−k xᵢ} ≤ 1`. -/
theorem integral_exp_neg_mul_le_one {ρ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ]
    (hρ : ρ nonnegOrthantᶜ = 0) (i : ι) (k : ℕ) :
    ∫ x, Real.exp (-((k : ℝ) * x i)) ∂ρ ≤ 1 := by
  have hb : ∀ᵐ x ∂ρ, ‖Real.exp (-((k : ℝ) * x i))‖ ≤ 1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρ] with x hx
    have hx'' : x ∈ nonnegOrthant := by simpa using hx
    have hx' : 0 ≤ x i := hx'' i
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ (k : ℝ) * x i := mul_nonneg (Nat.cast_nonneg k) hx'
    linarith
  have := norm_integral_le_of_norm_le_const hb
  rw [probReal_univ, mul_one] at this
  exact (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])

omit [Fintype ι] in
/-- If `∫ e^{−k xᵢ} dL(x) ≤ 1` for every `k ∈ ℕ` (the integrals existing), then `L{xᵢ < 0} = 0`. -/
theorem measure_coord_neg_eq_zero_of_integral_exp_le_one {L : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure L] (i : ι)
    (hint : ∀ k : ℕ, Integrable (fun x => Real.exp (-((k : ℝ) * x i))) L)
    (hle : ∀ k : ℕ, ∫ x, Real.exp (-((k : ℝ) * x i)) ∂L ≤ 1) :
    L {x | x i < 0} = 0 := by
  have hU : {x : EuclideanSpace ℝ ι | x i < 0} = ⋃ m : ℕ, {x | x i < -(1 / ((m : ℝ) + 1))} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (neg_pos.2 hx)
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  rw [hU, measure_iUnion_null_iff]
  intro m
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  set S : Set (EuclideanSpace ℝ ι) := {x : EuclideanSpace ℝ ι | x i < -δ}
  have hbound : ∀ k : ℕ, L.real S ≤ Real.exp (-((k : ℝ) * δ)) := fun k => by
    have hM := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun (x : EuclideanSpace ℝ ι) =>
        (Real.exp_pos (-((k : ℝ) * x i))).le) (hint k)
      (Real.exp ((k : ℝ) * δ))
    have hsub : S ⊆
        {x : EuclideanSpace ℝ ι | Real.exp ((k : ℝ) * δ) ≤ Real.exp (-((k : ℝ) * x i))} := by
      intro x hx
      simp only [mem_ofPred_eq, S] at hx ⊢
      rw [Real.exp_le_exp]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : Real.exp ((k : ℝ) * δ) * L.real S ≤ 1 :=
      ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans hM).trans
        (hle k)
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    linarith [mul_comm (Real.exp ((k : ℝ) * δ)) (L.real S)]
  have hlim : Tendsto (fun k : ℕ => Real.exp (-((k : ℝ) * δ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hδ0)
  have h0 : L.real S ≤ 0 := ge_of_tendsto' hlim hbound
  have : L.real S = 0 := le_antisymm h0 measureReal_nonneg
  rwa [measureReal_eq_zero_iff] at this

/-- **The hypotheses of Theorem 1.13.1 (vi) force `L([0, ∞)ᵏ) = 1`** (p. 77). If the random laws
`κₙ(ω)` are concentrated on `[0, ∞)ᵏ` almost surely, `e^{⟨t, ·⟩}` is `L`-integrable for `t ≤ 0`
and `∫ e^{⟨t, x⟩} dκₙ(x) → ∫ e^{⟨t, x⟩} dL(x)` in outer probability for every `t ≤ 0`, then
`L` is concentrated on `[0, ∞)ᵏ` (for `μ ≠ 0` and a nontrivial filter). -/
theorem measure_compl_nonnegOrthant_eq_zero_of_tendstoOuterProb_laplace
    {I : Type*} {l : Filter I} [l.NeBot] (hμ : μ ≠ 0)
    {κ : I → Ω → Measure (EuclideanSpace ℝ ι)} [∀ n ω, IsProbabilityMeasure (κ n ω)]
    {L : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure L]
    (hX : ∀ n, ∀ᵐ ω ∂μ, κ n ω nonnegOrthantᶜ = 0)
    (hL : ∀ t : EuclideanSpace ℝ ι, (∀ i, t i ≤ 0) →
      Integrable (fun x => Real.exp (inner ℝ t x)) L)
    (h : ∀ t : EuclideanSpace ℝ ι, (∀ i, t i ≤ 0) →
      TendstoOuterProb μ (fun n ω => ∫ x, Real.exp (inner ℝ t x) ∂κ n ω) l
        fun _ => ∫ x, Real.exp (inner ℝ t x) ∂L) :
    L nonnegOrthantᶜ = 0 := by
  classical
  have hcompl : (nonnegOrthant : Set (EuclideanSpace ℝ ι))ᶜ = ⋃ i, {x | x i < 0} := by
    ext x
    simp [nonnegOrthant]
  rw [hcompl, measure_iUnion_null_iff]
  intro i
  refine measure_coord_neg_eq_zero_of_integral_exp_le_one i (fun k => ?_) (fun k => ?_)
  · have := hL _ (single_neg_natCast_apply_nonpos i k)
    simpa only [inner_single_neg_natCast] using this
  · have ht := h _ (single_neg_natCast_apply_nonpos i k)
    simp only [inner_single_neg_natCast] at ht
    refine le_of_tendstoOuterProb_const_of_ae_le hμ (fun n => ?_) ht
    filter_upwards [hX n] with ω hω using integral_exp_neg_mul_le_one hω i k

/-- **Theorem 1.13.1, (vi) ⇒ (i)** (p. 77; proof pp. 77–78), with the book's hypotheses: if
`Xₙ ≥ 0` (the random laws `κₙ(ω)` are concentrated on `[0, ∞)ᵏ` almost surely),
`∫ e^{⟨t, x⟩} dL(x) < ∞` (integrability) and `E(e^{⟨t, Xₙ⟩} | 𝓑ₙ) → ∫ e^{⟨t, x⟩} dL(x)` in outer
probability for every `t ≤ 0`, then `d_BL(L(Xₙ | 𝓑ₙ), L) → 0` in outer probability. Unlike
`condWeakConvOuterProb_of_laplace`, `L([0, ∞)ᵏ) = 1` is not assumed; it
follows (`measure_compl_nonnegOrthant_eq_zero_of_tendstoOuterProb_laplace`). The
convergence conclusion holds trivially for the zero measure or the bottom filter. -/
theorem condWeakConvOuterProb_of_laplace_of_integrable {I : Type*} {l : Filter I}
    {κ : I → Ω → Measure (EuclideanSpace ℝ ι)}
    [∀ n ω, IsProbabilityMeasure (κ n ω)] {L : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure L] (hX : ∀ n, ∀ᵐ ω ∂μ, κ n ω nonnegOrthantᶜ = 0)
    (hL : ∀ t : EuclideanSpace ℝ ι, (∀ i, t i ≤ 0) →
      Integrable (fun x => Real.exp (inner ℝ t x)) L)
    (h : ∀ t : EuclideanSpace ℝ ι, (∀ i, t i ≤ 0) →
      TendstoOuterProb μ (fun n ω => ∫ x, Real.exp (inner ℝ t x) ∂κ n ω) l
        fun _ => ∫ x, Real.exp (inner ℝ t x) ∂L) :
    CondWeakConvOuterProb μ κ l L := by
  rcases eq_or_ne l ⊥ with rfl | hl
  · exact fun _ _ => tendsto_bot
  have : l.NeBot := ⟨hl⟩
  rcases eq_or_ne μ 0 with rfl | hμ
  · intro ε _
    simp
  exact condWeakConvOuterProb_of_laplace hX
    (measure_compl_nonnegOrthant_eq_zero_of_tendstoOuterProb_laplace hμ hX hL h) h

end Euclidean

/-! ### Non-vacuity -/

section Examples

open scoped RealInnerProductSpace

/-- The vector `(1, 1)` in `ℝ²`. -/
private noncomputable def onesTwo : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ => 1

/-- Non-vacuity of `condWeakConvOuterProb_of_laplace_of_integrable`, with
laws (constant in `ω`) that are not point masses: the two-point laws
`½ δ_0 + ½ δ_{(1 + 1/(n+1)) v}` on `[0, ∞)²`, `v = (1, 1)`, converge to
`½ δ_0 + ½ δ_v`. The concentration of the limit on `[0, ∞)²` is not supplied; only
integrability of `e^{⟨t, ·⟩}` is. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    CondWeakConvOuterProb μ
      (fun (n : ℕ) (_ : Ω) => ((2⁻¹ : ENNReal) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) +
        (2⁻¹ : ENNReal) • Measure.dirac ((1 + 1 / ((n : ℝ) + 1)) • onesTwo))) atTop
      ((2⁻¹ : ENNReal) • Measure.dirac 0 + (2⁻¹ : ENNReal) • Measure.dirac onesTwo) := by
  have hprob : ∀ a b : EuclideanSpace ℝ (Fin 2), IsProbabilityMeasure
      ((2⁻¹ : ENNReal) • Measure.dirac a + (2⁻¹ : ENNReal) • Measure.dirac b) := fun a b =>
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have hint : ∀ (a b : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ),
      Integrable g ((2⁻¹ : ENNReal) • Measure.dirac a + (2⁻¹ : ENNReal) • Measure.dirac b) :=
    fun a b g => by
      have hfin : ∀ c : EuclideanSpace ℝ (Fin 2), Integrable g ((2⁻¹ : ENNReal) •
          Measure.dirac c) := fun c =>
        (integrable_dirac (by simp)).smul_measure (by simp)
      exact (hfin a).add_measure (hfin b)
  have hI : ∀ (a b : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ),
      ∫ x, g x ∂((2⁻¹ : ENNReal) • Measure.dirac a + (2⁻¹ : ENNReal) • Measure.dirac b) =
        2⁻¹ * g a + 2⁻¹ * g b := fun a b g => by
    have hfin : ∀ c : EuclideanSpace ℝ (Fin 2), Integrable g ((2⁻¹ : ENNReal) •
        Measure.dirac c) := fun c =>
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [integral_add_measure (hfin a) (hfin b), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
  have hO : ∀ a b : EuclideanSpace ℝ (Fin 2), a ∈ nonnegOrthant → b ∈ nonnegOrthant →
      ((2⁻¹ : ENNReal) • Measure.dirac a + (2⁻¹ : ENNReal) • Measure.dirac b)
        nonnegOrthantᶜ = 0 := fun a b ha hb => by
    have hm := (isClosed_nonnegOrthant (ι := Fin 2)).isOpen_compl.measurableSet
    simp [Measure.dirac_apply' _ hm, ha, hb]
  refine condWeakConvOuterProb_of_laplace_of_integrable
    (fun n => Eventually.of_forall fun _ => hO _ _ (fun i => le_rfl)
      fun i => ?_) (fun t _ => hint _ _ _) fun t _ => tendstoOuterProb_of_tendsto_const ?_
  · simp only [onesTwo, PiLp.smul_apply, smul_eq_mul, mul_one]
    positivity
  · simp only [hI]
    have hc : Continuous fun a : EuclideanSpace ℝ (Fin 2) => Real.exp ⟪t, a⟫ := by fun_prop
    have hlim : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) • onesTwo) atTop
        (𝓝 ((1 + 0 : ℝ) • onesTwo)) :=
      (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).smul_const onesTwo
    rw [add_zero, one_smul] at hlim
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul ((hc.tendsto _).comp hlim))

end Examples

end EmpiricalProcess
