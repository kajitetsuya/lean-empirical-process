/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKUnboundedEnvelope
import EmpiricalProcess.Literature.CCKNonnegSums

/-!
# Deviation of the empirical process with the moment of the sample maximum of the envelope

Sources:

* [CCK14] V. Chernozhukov, D. Chetverikov and K. Kato (2014), Gaussian approximation of suprema
  of empirical processes, *Ann. Statist.* 42(4), 1564–1597: Theorem 5.1 (p. 1590).
* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: Lemma 6.1 (p. 3649).
* van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
  (2.15.9) (Bousquet's inequality, p. 368), in the library's form.

## Setting

`𝓕 = {f_t : t ∈ T}` is a countable nonempty class of measurable functions on `(S, μ)` with a
measurable envelope `|f_t| ≤ F ∈ L²(μ)` and `P f_t² ≤ σ²`; `X₁, …, Xₙ` are i.i.d. `μ`,
`E = E ‖𝔾ₙ‖_𝓕`, and `M' = max_i F(Xᵢ)` (`envelopeMax`) with `ν = ‖M'‖_q = (E M'^q)^{1/q}`.

## Main results

1. **Truncation with at most one exceedance** (`measureReal_empProcNorm_ge_le_of_two`): for
   levels `M > 0`, `R ≥ 0` and `t ≥ 0`, with `e = √n P(F 1{F > M})`,
   `Pⁿ(‖𝔾ₙ‖_𝓕 ≥ E + 3e + √(2t(σ² + 4M n^{-1/2}(E + 2e))) + 2Mt/(3√n) + R/√n)`
   `  ≤ e^{−t} + Pⁿ(F(Xᵢ) > M for two indices i) + Pⁿ(M' > R)`.
2. **In terms of `ν`** (`measureReal_empProcNorm_ge_le_of_maxMoment`): if `E M'^q/M^q ≤ 1/2`,
   then `e ≤ 2ν/√n` (Lyapunov's inequality `E M' ≤ ν`), and
   `Pⁿ(‖𝔾ₙ‖_𝓕 ≥ E + 6ν/√n + √(2t(σ² + 4M n^{-1/2}(E + 4ν/√n))) + 2Mt/(3√n) + R/√n)`
   `  ≤ e^{−t} + 4 (E M'^q/M^q)² + E M'^q/R^q`.
3. **[CCK16], Lemma 6.1 / [CCK14], Theorem 5.1, with `‖M'‖_q`**
   (`measureReal_empProcNorm_gt_le_of_maxMoment`): for `γ ∈ (0, 1/2]`, `α > 0`, `t ≥ 0`,
   `Pⁿ(‖𝔾ₙ‖_𝓕 > (1 + α) E + σ√(2t) + 4α ν/√n + ((2/α + 2/3) t + 7) γ^{-1/q} ν/√n)`
   `  ≤ e^{−t} + 3γ`.
4. **Non-vacuity** (`measureReal_empProcNorm_gt_le_of_maxMoment_example`): standard Gaussian
   data, the class `{x ↦ x}` with the unbounded envelope `|x|`, `q = 2`.

## Proof and relation to the sources

`EmpiricalProcess.Literature.CCKUnboundedEnvelope` truncates the class at `{F ≤ M}` and
controls the event `max_i F(Xᵢ) > M` by a union bound, which yields `n^{1/q} ‖F‖_{μ,q}` (an upper
bound for `‖M'‖_q`) in place of `‖M'‖_q`. Here the part above the level is split differently: if
at most one `F(Xᵢ)` exceeds `M`, the random part of the remainder is at most `M'`; two
exceedances have probability at most `4 Pⁿ(M' > M)²` by independence
(`CCKNonnegSums.measureReal_two_mem_le`); and the mean part `n P(F 1{F > M})` is at most
`2 E M' ≤ 2ν` when `Pⁿ(M' > M) ≤ 1/2` (`CCKNonnegSums.sum_lintegral_exceed_le`). With
`M = R = γ^{-1/q} ν` the probability is `e^{−t} + 4γ² + γ`. No literature result enters as a
hypothesis (in [CCK14] the polynomial part comes from Boucheron, Bousquet, Lugosi and Massart
(2005), Theorem 12).

## Deviations from [CCK14] and [CCK16]

* The probability is `e^{−t} + 3γ` with two free parameters (in [CCK14], `t^{−q/2}` with one),
  and the constants are explicit.
* `γ^{-1/q} ‖M'‖_q` appears in the terms of order `n^{-1/2}` other than `4α ν/√n`; [CCK14] have
  `K(q) n^{-1/2} (‖M'‖_q √t + α^{-1} ‖M'‖_2 t)`. The term `4α ν/√n` (from `α · 2e` in the
  variance proxy) grows with `α`, which [CCK14] do not have: with [CCK16]'s choice
  `α = γ^{-1/q}` it is of order `γ^{-1/q} ν/√n`, like the other terms, but for `α → ∞` the
  bound is not uniform. With `α = 1` and `t = log(1/γ)`, item 3 gives,
  with probability at least `1 − 4γ`, the level
  `2E + σ √(2 log(1/γ)) + 4ν/√n + ((8/3) log(1/γ) + 7) γ^{-1/q} ν/√n`; [CCK16] use Lemma 6.1 with
  `α = γ^{-1/q}`, `t = γ^{-2/q}` (Step 3 of the proof of Theorem 2.1, p. 3640) at the level
  `C(γ^{-1/q} E + γ^{-1/q} σ + γ^{-1/q} n^{-1/2} (‖M'‖_q + ‖M'‖_2))`, with probability
  `1 − γ`. The two levels agree up to the factor `log(1/γ)` on the `ν/√n` term and a better
  dependence on `γ` of the `E` and `σ` terms here.
* `T` is countable; `q ≥ 1`, with `F ∈ L²(μ)` assumed separately.
-/

namespace EmpiricalProcess
namespace CCKMaxEnvelope

open MeasureTheory ProbabilityTheory Real Set
open EmpiricalProcess.CCKUnboundedEnvelope EmpiricalProcess.CCKNonnegSums
open scoped ENNReal

/-! ### Truncation with at most one exceedance -/

section Truncation

variable {S T : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {n : ℕ}

omit [IsProbabilityMeasure μ] in
/-- If at most one `F(yᵢ)` exceeds `M` and all are at most `R ≥ 0`, the remainder bound is at
most `R/√n + √n P(F 1{F > M})`. -/
lemma remainderBound_le_of_two {F : S → ℝ} {M R : ℝ} (hR : 0 ≤ R) {y : Fin n → S}
    (hy2 : ¬ ∃ i k, i ≠ k ∧ M < F (y i) ∧ M < F (y k)) (hyR : ∀ i, F (y i) ≤ R) :
    remainderBound μ F M y ≤ R / √(n : ℝ) + √(n : ℝ) * envelopeTailMean μ F M := by
  unfold remainderBound
  rw [Finset.sum_add_distrib, mul_add, inv_sqrt_mul_sum_const, div_eq_inv_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sqrt_nonneg _))) le_rfl
  by_cases h : ∃ i, M < F (y i)
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · unfold envelopeTail
      rw [indicator_of_mem (show y i ∈ {x | M < F x} from hi)]
      exact hyR i
    · intro k _ hk
      unfold envelopeTail
      exact indicator_of_notMem (show y k ∉ {x | M < F x} from
        fun hk' => hy2 ⟨i, k, Ne.symm hk, hi, hk'⟩) _
    · simp
  · push Not at h
    rw [Finset.sum_eq_zero fun i _ => by
      unfold envelopeTail
      exact indicator_of_notMem (show y i ∉ {x | M < F x} from not_lt.2 (h i)) _]
    exact hR

/-- **Deviation inequality by truncation, with at most one exceedance.** Under the hypotheses of
`CCKUnboundedEnvelope.measure_empProcNorm_ge_le_of_truncation` and for `R ≥ 0`, with
`E = E ‖𝔾ₙ‖_𝓕`, `e = √n P(F 1{F > M})`, `w = σ² + 4M n^{-1/2} (E + 2e)`,
`Pⁿ(‖𝔾ₙ‖_𝓕 ≥ E + 3e + √(2tw) + 2Mt/(3√n) + R/√n)`
`  ≤ e^{−t} + Pⁿ(F(Xᵢ) > M for two indices i) + Pⁿ(max_i F(Xᵢ) > R)`. -/
theorem measureReal_empProcNorm_ge_le_of_two [Countable T] [Nonempty T] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 μ)
    (hfF : ∀ t x, |f t x| ≤ F x) {σ2 : ℝ} (hσ2 : 0 < σ2)
    (hσ : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ σ2) (hn : 0 < n) {M : ℝ} (hM : 0 < M) {R : ℝ}
    (hR : 0 ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real {y |
        (∫ y', empProcNorm μ f y' ∂(Measure.pi fun _ : Fin n => μ)) +
          3 * (√(n : ℝ) * envelopeTailMean μ F M) +
          (√(2 * t * (σ2 + 2 * (2 * M) * (√(n : ℝ))⁻¹ *
            ((∫ y', empProcNorm μ f y' ∂(Measure.pi fun _ : Fin n => μ)) +
              2 * (√(n : ℝ) * envelopeTailMean μ F M)))) +
            2 * M * t / (3 * √(n : ℝ))) + R / √(n : ℝ) ≤ empProcNorm μ f y} ≤
      Real.exp (-t) +
        (Measure.pi fun _ : Fin n => μ).real {y | ∃ i k, i ≠ k ∧ M < F (y i) ∧ M < F (y k)} +
        (Measure.pi fun _ : Fin n => μ).real {y | ∃ i, R < F (y i)} := by
  set Pn := Measure.pi fun _ : Fin n => μ with hPn
  have hFi : Integrable F μ := hF2.integrable one_le_two
  set E := ∫ y', empProcNorm μ f y' ∂Pn with hE
  set e := √(n : ℝ) * envelopeTailMean μ F M with he
  set fM : T → S → ℝ := fun t => envelopeTrunc F M (f t) with hfM
  have hfMm : ∀ t, Measurable (fM t) := fun t => measurable_envelopeTrunc hFm M (hfm t)
  have hfMF : ∀ t x, |fM t x| ≤ F x := fun t => abs_envelopeTrunc_le (hfF t) M
  set w := σ2 + 2 * (2 * M) * (√(n : ℝ))⁻¹ * (E + 2 * e) with hw
  have he0 : 0 ≤ e := mul_nonneg (Real.sqrt_nonneg _) (envelopeTailMean_nonneg μ F hM.le)
  have hE0 : 0 ≤ E := integral_nonneg fun y => empProcNorm_nonneg f y
  have hEM : ∫ y, empProcNorm μ fM y ∂Pn ≤ E + 2 * e := by
    have h := integral_mono (μ := Pn) (integrable_empProcNorm hFi hfMm hfMF)
      ((integrable_empProcNorm hFi hfm hfF).add (integrable_remainderBound hFm hFi M))
      (fun y => empProcNorm_trunc_le_add hFm hFi hfm hfF M y)
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_empProcNorm hFi hfm hfF) (integrable_remainderBound hFm hFi M),
      integral_remainderBound hFm hFi M] at h
    exact h
  have hw0 : 0 < w := by
    have : 0 ≤ 2 * (2 * M) * (√(n : ℝ))⁻¹ * (E + 2 * e) := by positivity
    linarith
  have hRng : ∀ y : Fin n → S,
      (⨆ g : range fM, |empProc μ (g : S → ℝ) y|) = empProcNorm μ fM y :=
    fun y => iSup_range' (fun g => |empProc μ g y|) fM
  have hB := TalagrandForms.measure_iSup_abs_empProc_ge_le_exp_neg (P := μ) (n := n)
    (range fM) (countable_range _) (by rintro _ ⟨t, rfl⟩; exact hfMm t) (b := 2 * M)
    (σ2 := σ2) (w := w) (by positivity)
    (by rintro _ ⟨t, rfl⟩ x; exact abs_envelopeTrunc_sub_integral_le (hfF t) hM.le x)
    (by
      rintro _ ⟨t, rfl⟩
      refine (variance_le_expectation_sq (hfMm t).aestronglyMeasurable).trans ?_
      exact (integral_sq_envelopeTrunc_le hF2 (hfm t) (hfF t) M).trans (hσ t))
    hn hw0 (by
      simp only [hRng]
      rw [hw]
      gcongr) ht
  simp only [hRng] at hB
  have hBr : Pn.real {y | (∫ y', empProcNorm μ fM y' ∂Pn) +
      (√(2 * t * w) + 2 * M * t / (3 * √(n : ℝ))) ≤ empProcNorm μ fM y} ≤ Real.exp (-t) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
  refine (measureReal_mono fun y hy => ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hBr le_rfl)) le_rfl))
  simp only [Set.mem_ofPred_eq] at hy
  by_cases hbad2 : ∃ i k, i ≠ k ∧ M < F (y i) ∧ M < F (y k)
  · exact Or.inl (Or.inr hbad2)
  by_cases hbadR : ∃ i, R < F (y i)
  · exact Or.inr hbadR
  left; left
  push Not at hbadR
  have h1 := empProcNorm_le_trunc_add hFm hFi hfm hfF M y
  have h2 := remainderBound_le_of_two (μ := μ) hR hbad2 hbadR
  show (∫ y', empProcNorm μ fM y' ∂Pn) + (√(2 * t * w) + 2 * M * t / (3 * √(n : ℝ))) ≤
    empProcNorm μ fM y
  linarith

end Truncation

/-! ### The maximum of the envelope over the sample -/

section MaxMoment

variable {S T : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {n : ℕ}

/-- The maximum `M' = max_i F(yᵢ)` of the envelope over the sample. -/
noncomputable def envelopeMax (F : S → ℝ) (y : Fin n → S) : ℝ := ⨆ i, F (y i)

omit [MeasurableSpace S] in
lemma envelopeMax_nonneg {F : S → ℝ} (hF0 : ∀ x, 0 ≤ F x) (y : Fin n → S) :
    0 ≤ envelopeMax F y :=
  Real.iSup_nonneg fun i => hF0 (y i)

omit [MeasurableSpace S] in
lemma le_envelopeMax (F : S → ℝ) (y : Fin n → S) (i : Fin n) : F (y i) ≤ envelopeMax F y :=
  le_ciSup (f := fun i => F (y i)) (Finite.bddAbove_range _) i

lemma measurable_envelopeMax {F : S → ℝ} (hFm : Measurable F) :
    Measurable (envelopeMax (n := n) F) :=
  Measurable.iSup fun i => hFm.comp (measurable_pi_apply i)

/-- Markov's inequality: `P(a ≤ M') ≤ E[M'^q]/a^q`. -/
lemma measureReal_le_envelopeMax_le {F : S → ℝ} (hF0 : ∀ x, 0 ≤ F x) {q : ℝ} (hq : 0 < q)
    (hMq : Integrable (fun y => envelopeMax F y ^ q) (Measure.pi fun _ : Fin n => μ))
    {a : ℝ} (ha : 0 < a) :
    (Measure.pi fun _ : Fin n => μ).real {y | a ≤ envelopeMax F y} ≤
      (∫ y, envelopeMax F y ^ q ∂(Measure.pi fun _ : Fin n => μ)) / a ^ q := by
  have haq : 0 < a ^ q := rpow_pos_of_pos ha q
  rw [le_div_iff₀ haq, mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun y => rpow_nonneg (envelopeMax_nonneg hF0 y) q) hMq (a ^ q))
  refine mul_le_mul_of_nonneg_left (measureReal_mono fun y hy => ?_) haq.le
  exact rpow_le_rpow ha.le hy hq.le

/-- `n P(F 1{F > M}) ≤ 2 E max_i F(Xᵢ)` when `Pⁿ(max_i F(Xᵢ) > M) ≤ 1/2`. -/
lemma card_mul_envelopeTailMean_le {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hFi : Integrable F μ) (hMi : Integrable (envelopeMax F) (Measure.pi fun _ : Fin n => μ))
    {M : ℝ} (hM : 0 ≤ M)
    (hq : (Measure.pi fun _ : Fin n => μ).real {y | ∃ i, M < F (y i)} ≤ 1 / 2) :
    n * envelopeTailMean μ F M ≤
      2 * ∫ y, envelopeMax F y ∂(Measure.pi fun _ : Fin n => μ) := by
  have h := sum_lintegral_exceed_le (E := fun _ : Fin n => S) (P := fun _ => μ)
    (fun _ => F) (fun _ => hFm) (fun _ => hF0) hq
  have hterm : ∫⁻ x, ENNReal.ofReal (if M < F x then F x else 0) ∂μ =
      ENNReal.ofReal (envelopeTailMean μ F M) := by
    rw [envelopeTailMean, ofReal_integral_eq_lintegral_ofReal (integrable_envelopeTail hFm hFi M)
      (Filter.Eventually.of_forall (envelopeTail_nonneg hM))]
    rfl
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hR : 2 * ∫⁻ y, ENNReal.ofReal (⨆ i, F (y i)) ∂(Measure.pi fun _ : Fin n => μ) =
      ENNReal.ofReal (2 * ∫ y, envelopeMax F y ∂(Measure.pi fun _ : Fin n => μ)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal hMi
      (Filter.Eventually.of_forall (envelopeMax_nonneg hF0))]
    norm_num
    rfl
  rw [hR, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg (envelopeMax_nonneg hF0)))).1 h

/-- **Deviation inequality with the moment of `max_i F(Xᵢ)`.** Under the hypotheses of
`measureReal_empProcNorm_ge_le_of_two`, let `m = E[(max_i F(Xᵢ))^q] < ∞`, `q ≥ 1`,
`ν = m^{1/q} = ‖max_i F(Xᵢ)‖_q`, and let `M, R > 0` with `m/M^q ≤ 1/2`. Then
`Pⁿ(‖𝔾ₙ‖_𝓕 ≥ E + 6ν/√n + √(2t(σ² + 4M n^{-1/2}(E + 4ν/√n))) + 2Mt/(3√n) + R/√n)`
`  ≤ e^{−t} + 4 (m/M^q)² + m/R^q`. -/
theorem measureReal_empProcNorm_ge_le_of_maxMoment [Countable T] [Nonempty T]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hF2 : MemLp F 2 μ) (hfF : ∀ t x, |f t x| ≤ F x) {σ2 : ℝ} (hσ2 : 0 < σ2)
    (hσ : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ σ2) (hn : 0 < n) {q : ℝ} (hq : 1 ≤ q)
    (hMq : Integrable (fun y => envelopeMax F y ^ q) (Measure.pi fun _ : Fin n => μ))
    {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hMm : (∫ y, envelopeMax F y ^ q ∂(Measure.pi fun _ : Fin n => μ)) / M ^ q ≤ 1 / 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real {y |
        (∫ y', empProcNorm μ f y' ∂(Measure.pi fun _ : Fin n => μ)) +
          6 * ((∫ y', envelopeMax F y' ^ q ∂(Measure.pi fun _ : Fin n => μ)) ^ (1 / q) /
            √(n : ℝ)) +
          √(2 * t * (σ2 + 2 * (2 * M) * (√(n : ℝ))⁻¹ *
            ((∫ y', empProcNorm μ f y' ∂(Measure.pi fun _ : Fin n => μ)) +
              4 * ((∫ y', envelopeMax F y' ^ q ∂(Measure.pi fun _ : Fin n => μ)) ^ (1 / q) /
                √(n : ℝ))))) +
          2 * M * t / (3 * √(n : ℝ)) + R / √(n : ℝ) ≤ empProcNorm μ f y} ≤
      Real.exp (-t) +
        4 * ((∫ y, envelopeMax F y ^ q ∂(Measure.pi fun _ : Fin n => μ)) / M ^ q) ^ 2 +
        (∫ y, envelopeMax F y ^ q ∂(Measure.pi fun _ : Fin n => μ)) / R ^ q := by
  set Pn := Measure.pi fun _ : Fin n => μ with hPn
  set m := ∫ y, envelopeMax F y ^ q ∂Pn with hm
  set ν := m ^ (1 / q) with hν
  set E := ∫ y', empProcNorm μ f y' ∂Pn with hE
  set e := √(n : ℝ) * envelopeTailMean μ F M with he
  have hq0 : 0 < q := by linarith
  obtain ⟨t0⟩ := (inferInstance : Nonempty T)
  have hF0 : ∀ x, 0 ≤ F x := fun x => (abs_nonneg _).trans (hfF t0 x)
  have hFi : Integrable F μ := hF2.integrable one_le_two
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := sqrt_pos.2 hnr
  have hMi : Integrable (envelopeMax F) Pn := by
    refine Integrable.mono' ((integrable_const 1).add hMq)
      (measurable_envelopeMax hFm).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (envelopeMax_nonneg hF0 y)]
    show envelopeMax F y ≤ 1 + envelopeMax F y ^ q
    rcases le_or_gt (envelopeMax F y) 1 with h | h
    · linarith [rpow_nonneg (envelopeMax_nonneg hF0 y) q]
    · linarith [self_le_rpow_of_one_le h.le hq]
  have hexc : ∀ a, {y : Fin n → S | ∃ i, a < F (y i)} ⊆ {y | a ≤ envelopeMax F y} :=
    fun a y ⟨i, hi⟩ => hi.le.trans (le_envelopeMax F y i)
  have hqM : Pn.real {y | ∃ i, M < F (y i)} ≤ m / M ^ q :=
    (measureReal_mono (hexc M)).trans (measureReal_le_envelopeMax_le hF0 hq0 hMq hM)
  -- the tail mean
  have hEM : ∫ y, envelopeMax F y ∂Pn ≤ ν :=
    integral_le_integral_rpow_rpow (envelopeMax_nonneg hF0) (measurable_envelopeMax hFm) hq hMq
  have htail := card_mul_envelopeTailMean_le hFm hF0 hFi hMi hM.le (hqM.trans hMm)
  have he_le : e ≤ 2 * (ν / √(n : ℝ)) := by
    have : e = n * envelopeTailMean μ F M / √(n : ℝ) := by
      rw [he]; field_simp; rw [sq_sqrt hnr.le, mul_comm]
    rw [this, div_le_iff₀ hs]
    have : 2 * (ν / √(n : ℝ)) * √(n : ℝ) = 2 * ν := by field_simp
    linarith
  have he0 : 0 ≤ e := mul_nonneg hs.le (envelopeTailMean_nonneg μ F hM.le)
  have hE0 : 0 ≤ E := integral_nonneg fun y => empProcNorm_nonneg f y
  -- the core inequality
  have hcore := measureReal_empProcNorm_ge_le_of_two hfm hFm hF2 hfF hσ2 hσ hn hM hR.le ht
  have hA := measureReal_two_mem_le (P := fun _ : Fin n => μ) (fun _ => {x | M < F x})
    (fun _ => measurableSet_lt measurable_const hFm)
  have hRq : Pn.real {y | ∃ i, R < F (y i)} ≤ m / R ^ q :=
    (measureReal_mono (hexc R)).trans (measureReal_le_envelopeMax_le hF0 hq0 hMq hR)
  have hq2 : 4 * Pn.real {y | ∃ i, M < F (y i)} ^ 2 ≤ 4 * (m / M ^ q) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg hqM 2) (by norm_num)
  refine le_trans (measureReal_mono fun y hy => ?_)
    (hcore.trans (add_le_add (add_le_add le_rfl (hA.trans hq2)) hRq))
  simp only [mem_ofPred_eq] at hy ⊢
  refine le_trans ?_ hy
  have hw : √(2 * t * (σ2 + 2 * (2 * M) * (√(n : ℝ))⁻¹ * (E + 2 * e))) ≤
      √(2 * t * (σ2 + 2 * (2 * M) * (√(n : ℝ))⁻¹ * (E + 4 * (ν / √(n : ℝ))))) := by
    refine sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity))
  linarith

end MaxMoment

/-! ### [CCK16], Lemma 6.1, with `‖max_i F(Xᵢ)‖_q` -/

section Lemma61

variable {S T : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {n : ℕ}

/-- **[CCK16], Lemma 6.1 / [CCK14], Theorem 5.1, with the moment of `M' = max_i F(Xᵢ)`.** Let
`𝓕 = {f_t : t ∈ T}` be a countable nonempty class of measurable functions with measurable
envelope `|f_t| ≤ F ∈ L²(μ)`, `P f_t² ≤ σ²` (`σ > 0`), `n ≥ 1`, and let
`ν = ‖M'‖_q = (E M'^q)^{1/q}` with `0 < E M'^q < ∞`, `q ≥ 1`. For every `γ ∈ (0, 1/2]`, `α > 0`
and `t ≥ 0`,
`Pⁿ(‖𝔾ₙ‖_𝓕 > (1 + α) E ‖𝔾ₙ‖_𝓕 + σ √(2t) + 4α ν/√n + ((2/α + 2/3) t + 7) γ^{-1/q} ν/√n)`
`  ≤ e^{−t} + 3γ`. -/
theorem measureReal_empProcNorm_gt_le_of_maxMoment [Countable T] [Nonempty T]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hF2 : MemLp F 2 μ) (hfF : ∀ t x, |f t x| ≤ F x) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ σ ^ 2) (hn : 0 < n) {q : ℝ} (hq : 1 ≤ q)
    (hMq : Integrable (fun y => envelopeMax F y ^ q) (Measure.pi fun _ : Fin n => μ))
    (hm0 : 0 < ∫ y, envelopeMax F y ^ q ∂(Measure.pi fun _ : Fin n => μ))
    {γ α t : ℝ} (hγ : 0 < γ) (hγ2 : γ ≤ 1 / 2) (hα : 0 < α) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real {y |
        (1 + α) * (∫ y', empProcNorm μ f y' ∂(Measure.pi fun _ : Fin n => μ)) +
          σ * √(2 * t) + 4 * α *
            ((∫ y', envelopeMax F y' ^ q ∂(Measure.pi fun _ : Fin n => μ)) ^ (1 / q) /
              √(n : ℝ)) + ((2 / α + 2 / 3) * t + 7) *
            ((∫ y', envelopeMax F y' ^ q ∂(Measure.pi fun _ : Fin n => μ)) ^ (1 / q) /
              γ ^ (1 / q) / √(n : ℝ)) < empProcNorm μ f y} ≤
      Real.exp (-t) + 3 * γ := by
  set Pn := Measure.pi fun _ : Fin n => μ with hPn
  set m := ∫ y, envelopeMax F y ^ q ∂Pn with hm
  set ν := m ^ (1 / q) with hν
  set E := ∫ y', empProcNorm μ f y' ∂Pn with hE
  have hq0 : 0 < q := by linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := sqrt_pos.2 hnr
  have hν0 : 0 < ν := rpow_pos_of_pos hm0 _
  have hγq : 0 < γ ^ (1 / q) := rpow_pos_of_pos hγ _
  have hγq1 : γ ^ (1 / q) ≤ 1 := rpow_le_one hγ.le (by linarith) (by positivity)
  set L := ν / γ ^ (1 / q) with hL
  have hL0 : 0 < L := div_pos hν0 hγq
  have hνL : ν ≤ L := by rw [hL, le_div_iff₀ hγq]; nlinarith
  have hLq : m / L ^ q = γ := by
    rw [hL, div_rpow hν0.le hγq.le, hν, ← rpow_mul hm0.le, ← rpow_mul hγ.le,
      one_div_mul_cancel hq0.ne', rpow_one, rpow_one]
    field_simp
  have hE0 : 0 ≤ E := integral_nonneg fun y => empProcNorm_nonneg f y
  have hmain := measureReal_empProcNorm_ge_le_of_maxMoment hfm hFm hF2 hfF (pow_pos hσ0 2) hσ
    hn hq hMq hL0 hL0 (by rw [← hm, hLq]; exact hγ2) ht
  rw [← hm, hLq] at hmain
  have hsqrt := CCKUnboundedEnvelope.sqrt_two_mul_varProxy_le (t := t) (σ := σ) (M := L)
    (X := E + 4 * (ν / √(n : ℝ))) ht hσ0.le hL0.le (by positivity) hα hs
  refine le_trans (measureReal_mono fun y hy => ?_) (hmain.trans (by nlinarith))
  simp only [mem_ofPred_eq] at hy ⊢
  refine le_trans ?_ hy.le
  have h1 : 2 * t * L / (α * √(n : ℝ)) = 2 / α * t * (L / √(n : ℝ)) := by field_simp
  have h2 : 2 * L * t / (3 * √(n : ℝ)) = 2 / 3 * t * (L / √(n : ℝ)) := by field_simp
  have h3 : ν / √(n : ℝ) ≤ L / √(n : ℝ) := div_le_div_of_nonneg_right hνL hs.le
  have h4 : 0 ≤ ν / √(n : ℝ) := by positivity
  rw [h1] at hsqrt
  rw [h2]
  have hLn : 0 ≤ L / √(n : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 hα.le]

end Lemma61

/-! ### Non-vacuity -/

section Example

lemma envelopeMax_abs_sq_le {n : ℕ} (y : Fin n → ℝ) :
    envelopeMax (fun x : ℝ => |x|) y ^ (2 : ℝ) ≤ ∑ i, y i ^ 2 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · simp [envelopeMax]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |y i|)
  have hi' : envelopeMax (fun x : ℝ => |x|) y = |y i| := hi.symm
  rw [hi', rpow_two, sq_abs]
  exact Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

lemma integrable_envelopeMax_abs_sq (n : ℕ) :
    Integrable (fun y => envelopeMax (fun x : ℝ => |x|) y ^ (2 : ℝ))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq
  refine Integrable.mono' (integrable_finsetSum (f := fun i (y : Fin n → ℝ) => y i ^ 2)
    Finset.univ fun i _ => integrable_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) hsq)
    ((measurable_envelopeMax continuous_abs.measurable).pow_const _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (envelopeMax_nonneg (fun x => abs_nonneg x) y)
    _)]
  exact envelopeMax_abs_sq_le y

lemma integral_envelopeMax_abs_sq_pos {n : ℕ} (hn : 0 < n) :
    0 < ∫ y, envelopeMax (fun x : ℝ => |x|) y ^ (2 : ℝ)
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq
  set i0 : Fin n := ⟨0, hn⟩
  have hle : ∀ y : Fin n → ℝ, y i0 ^ 2 ≤ envelopeMax (fun x : ℝ => |x|) y ^ (2 : ℝ) := by
    intro y
    rw [rpow_two, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_envelopeMax (fun x : ℝ => |x|) y i0) 2
  have h1 : ∫ y, y i0 ^ 2 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) = 1 := by
    rw [integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1)
      (f := fun x : ℝ => x ^ 2) hsq.aestronglyMeasurable]
    exact CCKUnboundedEnvelope.integral_sq_gaussianReal_zero_one
  have h2 := integral_mono (integrable_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1)
    (i := i0) hsq) (integrable_envelopeMax_abs_sq n) hle
  rw [h1] at h2
  linarith

/-- **Non-vacuity of `measureReal_empProcNorm_gt_le_of_maxMoment`**: standard Gaussian data, the
class `{x ↦ x}` with the unbounded envelope `|x|`, `σ = 1`, `q = 2`, so that
`ν = (E max_i Xᵢ²)^{1/2}`; every hypothesis is discharged for all `n ≥ 1`. -/
theorem measureReal_empProcNorm_gt_le_of_maxMoment_example {n : ℕ} (hn : 0 < n) {γ α t : ℝ}
    (hγ : 0 < γ) (hγ2 : γ ≤ 1 / 2) (hα : 0 < α) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real {y |
        (1 + α) * (∫ y', empProcNorm (gaussianReal 0 1) (fun (_ : Unit) (x : ℝ) => x) y'
            ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) +
          1 * √(2 * t) + 4 * α *
            ((∫ y', envelopeMax (fun x : ℝ => |x|) y' ^ (2 : ℝ)
              ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ^ (1 / (2 : ℝ)) / √(n : ℝ)) +
          ((2 / α + 2 / 3) * t + 7) *
            ((∫ y', envelopeMax (fun x : ℝ => |x|) y' ^ (2 : ℝ)
              ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ^ (1 / (2 : ℝ)) /
              γ ^ (1 / (2 : ℝ)) / √(n : ℝ)) <
          empProcNorm (gaussianReal 0 1) (fun (_ : Unit) (x : ℝ) => x) y} ≤
      Real.exp (-t) + 3 * γ :=
  measureReal_empProcNorm_gt_le_of_maxMoment (fun _ => measurable_id) continuous_abs.measurable
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).abs (fun _ _ => le_rfl) one_pos
    (fun _ => by
      rw [one_pow]; exact CCKUnboundedEnvelope.integral_sq_gaussianReal_zero_one.le) hn
    one_le_two (integrable_envelopeMax_abs_sq n) (integral_envelopeMax_abs_sq_pos hn) hγ hγ2 hα
    ht

end Example

end CCKMaxEnvelope
end EmpiricalProcess
