/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKConcentration

/-!
# Deviation inequalities for suprema of empirical processes with unbounded envelopes

Sources:

* [CCK14] V. Chernozhukov, D. Chetverikov and K. Kato (2014), Gaussian approximation of suprema
  of empirical processes, *Ann. Statist.* 42(4), 1564–1597.
* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651.
* van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
  (2.15.9) (Bousquet's inequality, p. 368), in the library's form.

Locators: [CCK14] Theorem 5.1 and its proof (pp. 1590–1591), Corollary 2.2 (p. 1573), Section 6
(pp. 1592–1593); [CCK16] Lemma 6.1 (p. 3649), Theorem 2.1 (p. 3636) and Steps 1–3 of its proof
(pp. 3639–3640).

`EmpiricalProcess.Literature.CCKConcentration` controls the empirical discretization modulus by
Bousquet's inequality, which needs a bounded envelope `|F| ≤ b`. This file removes that
restriction. A class with envelope `F` is truncated at a level `M`, `f ↦ f 1{F ≤ M}`; the
truncated class is bounded by `M`, so Bousquet's inequality applies to it, and on the event
`max_i F(Xᵢ) ≤ M` the empirical processes of the class and of its truncation differ only through
the means, by at most `√n P(F 1{F > M})`. For `F ∈ L^q` the level `M = (n m_q/γ)^{1/q}`
(`momentLevel`, `m_q ≥ P|F|^q`) makes `P(max_i F(Xᵢ) > M) ≤ γ` and
`√n P(F 1{F > M}) ≤ γ M/√n`.

## Main results

1. **Deviation inequality by truncation** (`measure_empProcNorm_ge_le_of_truncation`): for a
   countable class `{f_t}` with `|f_t| ≤ F ∈ L²`, `P f_t² ≤ σ²` and any level `M > 0`,
   `Pⁿ(‖𝔾ₙ‖_𝓕 ≥ E + 3e + √(2tw) + 2Mt/(3√n)) ≤ e^{−t} + Pⁿ(max_i F(Xᵢ) > M)`,
   `E = E ‖𝔾ₙ‖_𝓕`, `e = √n P(F 1{F > M})`, `w = σ² + 4M n^{-1/2} (E + 2e)`.
2. **[CCK14], Theorem 5.1 / [CCK16], Lemma 6.1, for `F ∈ L^q`**
   (`measureReal_empProcNorm_gt_le_of_moment`):
   `Pⁿ(‖𝔾ₙ‖_𝓕 > (1 + α) E + σ √(2t) + ((2/α + 2/3) t + (3 + 2α) γ) M/√n) ≤ e^{−t} + γ`,
   `M = (n m_q/γ)^{1/q}`.
3. **VC-type classes are stable under truncation** (`IsVCType.image_envelopeTrunc`), through
   the restriction of empirical measures (`exists_empiricalMeasure_restrict_eq`).
4. **Empirical modulus of a VC-type class with an unbounded envelope**
   (`measureReal_empNetModulus_gt_le_of_isVCType_of_truncation`,
   `measureReal_empNetModulus_gt_le_of_isVCType_of_moment`): with the level `M` above,
   `Pⁿ(sup_{h ∈ 𝓜} |𝔾ₙ h| > M · vcModulusDeviation A v δ (‖F_M‖_{μ,2}/M) n t + γ M/√n)`
   `  ≤ e^{−t} + γ`, with terms of order `(t + γ) γ^{-1/q} n^{-1/2+1/q} ‖F‖_{μ,q}`, which at
   `t = log(1/γ)` is the order of [CCK16], (12), up to a factor `log(1/γ)`.
5. **Couplings for VC-type classes with `F ∈ L^q`**
   (`measureReal_shiftedSup_mem_le_of_isVCType_of_moment`,
   `exists_shiftedSup_coupled_of_isVCType_of_moment`): the Strassen-form inequality and the
   coupling of `CCKConcentration` with `|F| ≤ b` replaced by `F ∈ L³ ∩ L^q`, and probability
   terms `(e^{−t} + γ) + exp(−2x²/(π²σ²))`; the coupling additionally assumes Strassen's
   theorem, as in `CCKConcentration`.
6. **Non-vacuity**: `measureReal_empProcNorm_gt_le_example` and
   `measureReal_empNetModulus_gt_le_of_moment_example` (standard Gaussian data, the unbounded
   envelope `|x|`, nontrivial left sides); `isVCType_of_encard_le` (finite classes are VC-type).

## Deviations from [CCK14] and [CCK16]

* **No literature hypothesis.** [CCK14] derive Theorem 5.1 from the moment inequality of
  Boucheron, Bousquet, Lugosi and Massart (2005), Theorem 12, and their Lemma 7, through
  Markov's inequality. Here the exponential part comes from Bousquet's inequality (proved in the
  library) on the truncated class and the polynomial part from a union bound and Markov's
  inequality for `F`; nothing enters as a hypothesis.
* **Form of the bound.** The probability is `e^{−t} + γ` with two free parameters (in [CCK14],
  `t^{−q/2}` with one), the constants are explicit, and `n^{1/q} ‖F‖_{μ,q}` replaces
  `‖max_i F(Xᵢ)‖_q` (which it bounds); [CCK16] use Lemma 6.1 only through this bound
  (Step 3 of Theorem 2.1 and the proof of Theorem 2.2). The sharper `‖max_i F(Xᵢ)‖_q` form
  is in `EmpiricalProcess.Literature.CCKMaxEnvelope` (by a two-exceedance argument in place of
  a Hoffmann-Jørgensen-type bound on `∑ᵢ F(Xᵢ) 1{F(Xᵢ) > M}`).
* **Moments.** The truncation step needs only `q ≥ 1`; `F ∈ L²` (for `σ²`) and, in the couplings,
  `F ∈ L³` (for the third moments of the comparison step) are separate hypotheses.
* **Modulus and nets.** The modulus statements are for the truncated net condition
  `‖(f_t − f_{τ (pr t)}) 1{F ≤ M}‖_{μ,2} ≤ δ ‖F 1{F ≤ M}‖_{μ,2}`, which follows from the
  untruncated one relative to `‖F 1{F ≤ M}‖_{μ,2}` (`eLpNorm_envelopeTrunc_sub_le`); the mean of
  the modulus is bounded through the library's Theorem 2.14.2 applied to the truncated class
  (as in `CCKModuli`), not by [CCK14], Theorem 5.2. As there, `T` is countable, the net is an
  input. The `Kₙ`-optimized rates of [CCK16], Theorem 2.1, are derived with the Stein
  comparison in `EmpiricalProcess.Literature.CCKStein`.
-/

namespace EmpiricalProcess
namespace CCKUnboundedEnvelope

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Truncation at the envelope -/

section Truncation

variable {S : Type*}

/-- The **truncation of `g` at level `M` of the envelope `F`**: `g · 1{F ≤ M}`. -/
noncomputable def envelopeTrunc (F : S → ℝ) (M : ℝ) (g : S → ℝ) : S → ℝ :=
  {x | F x ≤ M}.indicator g

/-- The tail of the envelope beyond `M`, `F · 1{F > M}`. -/
noncomputable def envelopeTail (F : S → ℝ) (M : ℝ) : S → ℝ :=
  {x | M < F x}.indicator F

/-- The mean `P(F · 1{F > M})` of the tail of the envelope. -/
noncomputable def envelopeTailMean [MeasurableSpace S] (μ : Measure S) (F : S → ℝ) (M : ℝ) : ℝ :=
  ∫ x, envelopeTail F M x ∂μ

/-- The random bound `n^{-1/2} ∑ᵢ (F(yᵢ) 1{F(yᵢ) > M} + P(F 1{F > M}))` on the empirical
process of the part of a function above the truncation level. -/
noncomputable def remainderBound [MeasurableSpace S] (μ : Measure S) (F : S → ℝ) (M : ℝ)
    {n : ℕ} (y : Fin n → S) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i, (envelopeTail F M (y i) + envelopeTailMean μ F M)

/-- The random bound `n^{-1/2} ∑ᵢ (F(yᵢ) + P F)` on the empirical process of a function bounded
by the envelope `F`. -/
noncomputable def envelopeBound [MeasurableSpace S] (μ : Measure S) (F : S → ℝ) {n : ℕ}
    (y : Fin n → S) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i, (F (y i) + ∫ x, F x ∂μ)

lemma measurableSet_le_level [MeasurableSpace S] {F : S → ℝ} (hF : Measurable F) (M : ℝ) :
    MeasurableSet {x | F x ≤ M} :=
  measurableSet_le hF measurable_const

lemma measurableSet_lt_level [MeasurableSpace S] {F : S → ℝ} (hF : Measurable F) (M : ℝ) :
    MeasurableSet {x | M < F x} :=
  measurableSet_lt measurable_const hF

lemma measurable_envelopeTrunc [MeasurableSpace S] {F : S → ℝ} (hF : Measurable F) (M : ℝ)
    {g : S → ℝ} (hg : Measurable g) : Measurable (envelopeTrunc F M g) :=
  hg.indicator (measurableSet_le_level hF M)

lemma measurable_envelopeTail [MeasurableSpace S] {F : S → ℝ} (hF : Measurable F) (M : ℝ) :
    Measurable (envelopeTail F M) :=
  hF.indicator (measurableSet_lt_level hF M)

lemma envelopeTail_nonneg {F : S → ℝ} {M : ℝ} (hM : 0 ≤ M) (x : S) :
    0 ≤ envelopeTail F M x := by
  unfold envelopeTail
  by_cases hx : M < F x
  · rw [indicator_of_mem (show x ∈ {x | M < F x} from hx)]; linarith
  · rw [indicator_of_notMem (show x ∉ {x | M < F x} from hx)]

lemma envelopeTail_le (F : S → ℝ) (M : ℝ) (x : S) :
    envelopeTail F M x ≤ |F x| := by
  unfold envelopeTail
  by_cases hx : M < F x
  · rw [indicator_of_mem (show x ∈ {x | M < F x} from hx)]; exact le_abs_self _
  · rw [indicator_of_notMem (show x ∉ {x | M < F x} from hx)]; exact abs_nonneg _

lemma integrable_envelopeTail [MeasurableSpace S] {μ : Measure S} {F : S → ℝ} (hF : Measurable F)
    (hFi : Integrable F μ) (M : ℝ) : Integrable (envelopeTail F M) μ :=
  hFi.indicator (measurableSet_lt_level hF M)

lemma envelopeTailMean_nonneg [MeasurableSpace S] (μ : Measure S) (F : S → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ envelopeTailMean μ F M :=
  integral_nonneg fun x => envelopeTail_nonneg hM x

/-- `|g · 1{F ≤ M}| ≤ F` when `|g| ≤ F`. -/
lemma abs_envelopeTrunc_le {F g : S → ℝ} (hgF : ∀ x, |g x| ≤ F x) (M : ℝ) (x : S) :
    |envelopeTrunc F M g x| ≤ F x := by
  unfold envelopeTrunc
  by_cases hx : F x ≤ M
  · rw [indicator_of_mem (show x ∈ {x | F x ≤ M} from hx)]; exact hgF x
  · rw [indicator_of_notMem (show x ∉ {x | F x ≤ M} from hx), abs_zero]
    exact (abs_nonneg _).trans (hgF x)

/-- `|g · 1{F ≤ M}| ≤ M` when `|g| ≤ F`. -/
lemma abs_envelopeTrunc_le_level {F g : S → ℝ} (hgF : ∀ x, |g x| ≤ F x) {M : ℝ} (hM : 0 ≤ M)
    (x : S) : |envelopeTrunc F M g x| ≤ M := by
  unfold envelopeTrunc
  by_cases hx : F x ≤ M
  · rw [indicator_of_mem (show x ∈ {x | F x ≤ M} from hx)]; exact (hgF x).trans hx
  · rw [indicator_of_notMem (show x ∉ {x | F x ≤ M} from hx), abs_zero]; exact hM

/-- `g − g · 1{F ≤ M} = g · 1{F > M}`, bounded by `F · 1{F > M}`. -/
lemma abs_sub_envelopeTrunc_le {F g : S → ℝ} (hgF : ∀ x, |g x| ≤ F x) (M : ℝ) (x : S) :
    |g x - envelopeTrunc F M g x| ≤ envelopeTail F M x := by
  unfold envelopeTrunc envelopeTail
  by_cases hx : F x ≤ M
  · rw [indicator_of_mem (show x ∈ {x | F x ≤ M} from hx),
      indicator_of_notMem (show x ∉ {x | M < F x} from not_lt.2 hx), sub_self, abs_zero]
  · rw [indicator_of_notMem (show x ∉ {x | F x ≤ M} from hx),
      indicator_of_mem (show x ∈ {x | M < F x} from lt_of_not_ge hx), sub_zero]
    exact hgF x

end Truncation

/-! ### Pointwise bounds for the empirical process -/

section Pointwise

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {n : ℕ}

lemma integrable_of_abs_le_envelope {F g : S → ℝ} (hFi : Integrable F μ)
    (hg : AEStronglyMeasurable g μ) (hgF : ∀ x, |g x| ≤ F x) : Integrable g μ :=
  hFi.mono' hg (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hgF x)

/-- `|𝔾ₙ g − 𝔾ₙ (g · 1{F ≤ M})| ≤ n^{-1/2} ∑ᵢ (F(yᵢ) 1{F(yᵢ) > M} + P(F 1{F > M}))` for
`|g| ≤ F`, `F` integrable. -/
lemma abs_empProc_sub_envelopeTrunc_le {F g : S → ℝ} (hFm : Measurable F)
    (hFi : Integrable F μ) (hgm : Measurable g) (hgF : ∀ x, |g x| ≤ F x) (M : ℝ)
    (y : Fin n → S) :
    |empProc μ g y - empProc μ (envelopeTrunc F M g) y| ≤ remainderBound μ F M y := by
  have hgi : Integrable g μ := integrable_of_abs_le_envelope hFi hgm.aestronglyMeasurable hgF
  have hgMi : Integrable (envelopeTrunc F M g) μ :=
    integrable_of_abs_le_envelope hFi (measurable_envelopeTrunc hFm M hgm).aestronglyMeasurable
      (abs_envelopeTrunc_le hgF M)
  have hint : |(∫ x, g x ∂μ) - ∫ x, envelopeTrunc F M g x ∂μ| ≤ envelopeTailMean μ F M := by
    rw [← integral_sub hgi hgMi]
    have := norm_integral_le_of_norm_le (integrable_envelopeTail hFm hFi M)
      (ae_of_all μ fun x => by
        rw [Real.norm_eq_abs]; exact abs_sub_envelopeTrunc_le hgF M x)
    simpa [Real.norm_eq_abs, envelopeTailMean] using this
  unfold empProc remainderBound
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 := abs_sub_envelopeTrunc_le hgF M (y i)
  have h2 := abs_sub (g (y i) - envelopeTrunc F M g (y i))
    ((∫ x, g x ∂μ) - ∫ x, envelopeTrunc F M g x ∂μ)
  calc |g (y i) - ∫ x, g x ∂μ - (envelopeTrunc F M g (y i) - ∫ x, envelopeTrunc F M g x ∂μ)|
      = |(g (y i) - envelopeTrunc F M g (y i)) -
          ((∫ x, g x ∂μ) - ∫ x, envelopeTrunc F M g x ∂μ)| := by ring_nf
    _ ≤ _ := h2
    _ ≤ _ := add_le_add h1 hint

/-- `|𝔾ₙ g| ≤ n^{-1/2} ∑ᵢ (F(yᵢ) + P F)` for `|g| ≤ F`, `F` integrable. -/
lemma abs_empProc_le_envelopeBound {F g : S → ℝ} (hFi : Integrable F μ)
    (hgm : Measurable g) (hgF : ∀ x, |g x| ≤ F x) (y : Fin n → S) :
    |empProc μ g y| ≤ envelopeBound μ F y := by
  have hgi : Integrable g μ := integrable_of_abs_le_envelope hFi hgm.aestronglyMeasurable hgF
  have hint : |∫ x, g x ∂μ| ≤ ∫ x, F x ∂μ := by
    have := norm_integral_le_of_norm_le hFi (ae_of_all μ fun x => by
      rw [Real.norm_eq_abs]; exact hgF x)
    simpa [Real.norm_eq_abs] using this
  unfold empProc envelopeBound
  rw [abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (abs_sub _ _).trans (add_le_add (hgF (y i)) hint)

/-- `√n · a = n^{-1/2} ∑ᵢ a` over `n` terms. -/
lemma inv_sqrt_mul_sum_const (a : ℝ) : (√(n : ℝ))⁻¹ * ∑ _i : Fin n, a = √(n : ℝ) * a := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]

/-- On the event `max_i F(yᵢ) ≤ M` the remainder bound is the constant `√n P(F 1{F > M})`. -/
lemma remainderBound_of_forall_le {F : S → ℝ} {M : ℝ} {y : Fin n → S}
    (hy : ∀ i, F (y i) ≤ M) : remainderBound μ F M y = √(n : ℝ) * envelopeTailMean μ F M := by
  unfold remainderBound
  have : ∀ i, envelopeTail F M (y i) = 0 := fun i => by
    unfold envelopeTail
    exact indicator_of_notMem (show y i ∉ {x | M < F x} from not_lt.2 (hy i)) _
  simp only [this, zero_add]
  exact inv_sqrt_mul_sum_const _

lemma remainderBound_nonneg (F : S → ℝ) {M : ℝ} (hM : 0 ≤ M) (y : Fin n → S) :
    0 ≤ remainderBound μ F M y := by
  unfold remainderBound
  exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Finset.sum_nonneg fun i _ =>
    add_nonneg (envelopeTail_nonneg hM (y i)) (envelopeTailMean_nonneg μ F hM))

lemma measurable_remainderBound {F : S → ℝ} (hFm : Measurable F) (M : ℝ) :
    Measurable (remainderBound (n := n) μ F M) := by
  unfold remainderBound
  refine measurable_const.mul (Finset.measurable_sum Finset.univ
    (f := fun i (y : Fin n → S) => envelopeTail F M (y i) + envelopeTailMean μ F M) fun i _ => ?_)
  exact ((measurable_envelopeTail hFm M).comp (measurable_pi_apply i)).add measurable_const

lemma measurable_envelopeBound {F : S → ℝ} (hFm : Measurable F) :
    Measurable (envelopeBound (n := n) μ F) := by
  unfold envelopeBound
  refine measurable_const.mul (Finset.measurable_sum Finset.univ
    (f := fun i (y : Fin n → S) => F (y i) + ∫ x, F x ∂μ) fun i _ => ?_)
  exact (hFm.comp (measurable_pi_apply i)).add measurable_const

variable [IsProbabilityMeasure μ]

lemma integrable_remainderBound {F : S → ℝ} (hFm : Measurable F) (hFi : Integrable F μ)
    (M : ℝ) : Integrable (remainderBound (n := n) μ F M) (Measure.pi fun _ : Fin n => μ) := by
  unfold remainderBound
  refine Integrable.const_mul (integrable_finsetSum Finset.univ
    (f := fun i (y : Fin n → S) => envelopeTail F M (y i) + envelopeTailMean μ F M) fun i _ => ?_) _
  refine Integrable.add ?_ (integrable_const _)
  exact (measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable
    (integrable_envelopeTail hFm hFi M)

end Pointwise

/-! ### Suprema over a countable class -/

section Supremum

variable {S T : Type*} [MeasurableSpace S] {μ : Measure S} {n : ℕ}

/-- The supremum `‖𝔾ₙ‖_𝓕 = sup_t |𝔾ₙ f_t|` of the empirical process over an indexed class
`𝓕 = {f_t : t ∈ T}`, at the sample `y`. -/
noncomputable def empProcNorm (μ : Measure S) (f : T → S → ℝ) (y : Fin n → S) : ℝ :=
  ⨆ t, |empProc μ (f t) y|

lemma empProcNorm_nonneg (f : T → S → ℝ) (y : Fin n → S) : 0 ≤ empProcNorm μ f y :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma bddAbove_abs_empProc {f : T → S → ℝ} {F : S → ℝ} (hFi : Integrable F μ)
    (hfm : ∀ t, Measurable (f t)) (hfF : ∀ t x, |f t x| ≤ F x) (y : Fin n → S) :
    BddAbove (range fun t => |empProc μ (f t) y|) :=
  ⟨envelopeBound μ F y, by
    rintro _ ⟨t, rfl⟩; exact abs_empProc_le_envelopeBound hFi (hfm t) (hfF t) y⟩

lemma abs_empProc_le_empProcNorm {f : T → S → ℝ} {F : S → ℝ} (hFi : Integrable F μ)
    (hfm : ∀ t, Measurable (f t)) (hfF : ∀ t x, |f t x| ≤ F x) (y : Fin n → S) (t : T) :
    |empProc μ (f t) y| ≤ empProcNorm μ f y :=
  le_ciSup (bddAbove_abs_empProc hFi hfm hfF y) t

lemma empProcNorm_le_envelopeBound [Nonempty T] {f : T → S → ℝ} {F : S → ℝ}
    (hFi : Integrable F μ) (hfm : ∀ t, Measurable (f t)) (hfF : ∀ t x, |f t x| ≤ F x)
    (y : Fin n → S) : empProcNorm μ f y ≤ envelopeBound μ F y :=
  ciSup_le fun t => abs_empProc_le_envelopeBound hFi (hfm t) (hfF t) y

lemma measurable_empProcNorm [Countable T] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) :
    Measurable (empProcNorm (n := n) μ f) :=
  Measurable.iSup fun t => continuous_abs.measurable.comp (measurable_empProc (P := μ) (hfm t) n)

/-- `‖𝔾ₙ‖_𝓕 ≤ ‖𝔾ₙ‖_{𝓕 1{F ≤ M}} + n^{-1/2} ∑ᵢ (F(yᵢ) 1{F(yᵢ) > M} + P(F 1{F > M}))`. -/
lemma empProcNorm_le_trunc_add [Nonempty T] {f : T → S → ℝ} {F : S → ℝ} (hFm : Measurable F)
    (hFi : Integrable F μ) (hfm : ∀ t, Measurable (f t)) (hfF : ∀ t x, |f t x| ≤ F x)
    (M : ℝ) (y : Fin n → S) :
    empProcNorm μ f y ≤
      empProcNorm μ (fun t => envelopeTrunc F M (f t)) y + remainderBound μ F M y := by
  refine ciSup_le fun t => ?_
  have h1 := abs_empProc_sub_envelopeTrunc_le hFm hFi (hfm t) (hfF t) M y
  have h2 := abs_empProc_le_empProcNorm (f := fun t => envelopeTrunc F M (f t)) hFi
    (fun t => measurable_envelopeTrunc hFm M (hfm t)) (fun t => abs_envelopeTrunc_le (hfF t) M)
    y t
  have h3 := abs_sub_abs_le_abs_sub (empProc μ (f t) y) (empProc μ (envelopeTrunc F M (f t)) y)
  linarith

/-- `‖𝔾ₙ‖_{𝓕 1{F ≤ M}} ≤ ‖𝔾ₙ‖_𝓕 + n^{-1/2} ∑ᵢ (F(yᵢ) 1{F(yᵢ) > M} + P(F 1{F > M}))`. -/
lemma empProcNorm_trunc_le_add [Nonempty T] {f : T → S → ℝ} {F : S → ℝ} (hFm : Measurable F)
    (hFi : Integrable F μ) (hfm : ∀ t, Measurable (f t)) (hfF : ∀ t x, |f t x| ≤ F x)
    (M : ℝ) (y : Fin n → S) :
    empProcNorm μ (fun t => envelopeTrunc F M (f t)) y ≤
      empProcNorm μ f y + remainderBound μ F M y := by
  refine ciSup_le fun t => ?_
  have h1 := abs_empProc_sub_envelopeTrunc_le hFm hFi (hfm t) (hfF t) M y
  have h2 := abs_empProc_le_empProcNorm hFi hfm hfF y t
  have h3 := abs_sub_abs_le_abs_sub (empProc μ (envelopeTrunc F M (f t)) y) (empProc μ (f t) y)
  rw [abs_sub_comm] at h3
  linarith

lemma integrable_envelopeBound [IsProbabilityMeasure μ] {F : S → ℝ} (hFi : Integrable F μ) :
    Integrable (envelopeBound (n := n) μ F) (Measure.pi fun _ : Fin n => μ) := by
  unfold envelopeBound
  refine Integrable.const_mul (integrable_finsetSum Finset.univ
    (f := fun i (y : Fin n → S) => F (y i) + ∫ x, F x ∂μ) fun i _ => ?_) _
  exact ((measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable
    hFi).add (integrable_const _)

lemma integrable_empProcNorm [IsProbabilityMeasure μ] [Countable T] [Nonempty T]
    {f : T → S → ℝ} {F : S → ℝ} (hFi : Integrable F μ)
    (hfm : ∀ t, Measurable (f t)) (hfF : ∀ t x, |f t x| ≤ F x) :
    Integrable (empProcNorm (n := n) μ f) (Measure.pi fun _ : Fin n => μ) :=
  (integrable_envelopeBound hFi).mono' (measurable_empProcNorm hfm).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (empProcNorm_nonneg f y)]
      exact empProcNorm_le_envelopeBound hFi hfm hfF y)

/-- `E [n^{-1/2} ∑ᵢ (F(Xᵢ) 1{F(Xᵢ) > M} + P(F 1{F > M}))] = 2 √n P(F 1{F > M})`. -/
lemma integral_remainderBound [IsProbabilityMeasure μ] {F : S → ℝ} (hFm : Measurable F)
    (hFi : Integrable F μ) (M : ℝ) :
    ∫ y, remainderBound μ F M y ∂(Measure.pi fun _ : Fin n => μ) =
      2 * (√(n : ℝ) * envelopeTailMean μ F M) := by
  unfold remainderBound
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable
      (fun y : Fin n → S => envelopeTail F M (y i) + envelopeTailMean μ F M)
      (Measure.pi fun _ : Fin n => μ) := fun i _ =>
    ((measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable
      (integrable_envelopeTail hFm hFi M)).add (integrable_const _)
  rw [integral_const_mul, integral_finsetSum _ hi]
  have h : ∀ i : Fin n, ∫ y, (envelopeTail F M (y i) + envelopeTailMean μ F M)
      ∂(Measure.pi fun _ : Fin n => μ) = 2 * envelopeTailMean μ F M := fun i => by
    have hi' : Integrable (fun y : Fin n → S => envelopeTail F M (y i))
        (Measure.pi fun _ : Fin n => μ) :=
      (measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable
        (integrable_envelopeTail hFm hFi M)
    rw [integral_add hi' (integrable_const _), integral_const, probReal_univ,
      one_smul, integral_comp_eval (measurable_envelopeTail hFm M).aestronglyMeasurable]
    unfold envelopeTailMean
    ring
  simp only [h]
  rw [inv_sqrt_mul_sum_const]
  ring

end Supremum

/-! ### The deviation inequality with truncation -/

section Deviation

variable {S T : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {n : ℕ}

omit [IsProbabilityMeasure μ] in
/-- `P(f · 1{F ≤ M})² ≤ P f²`. -/
lemma integral_sq_envelopeTrunc_le {F g : S → ℝ} (hF2 : MemLp F 2 μ)
    (hgm : Measurable g) (hgF : ∀ x, |g x| ≤ F x) (M : ℝ) :
    ∫ x, envelopeTrunc F M g x ^ 2 ∂μ ≤ ∫ x, g x ^ 2 ∂μ := by
  have hg2 : MemLp g 2 μ := hF2.of_le hgm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hgF x).trans (le_abs_self _))
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hg2.integrable_sq
    (ae_of_all _ fun x => ?_)
  simp only [envelopeTrunc]
  by_cases hx : F x ≤ M
  · rw [indicator_of_mem (show x ∈ {x | F x ≤ M} from hx)]
  · rw [indicator_of_notMem (show x ∉ {x | F x ≤ M} from hx)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _

/-- `|f · 1{F ≤ M} − P(f · 1{F ≤ M})| ≤ 2M` for `|f| ≤ F`. -/
lemma abs_envelopeTrunc_sub_integral_le {F g : S → ℝ} (hgF : ∀ x, |g x| ≤ F x) {M : ℝ}
    (hM : 0 ≤ M) (x : S) :
    |envelopeTrunc F M g x - ∫ z, envelopeTrunc F M g z ∂μ| ≤ 2 * M := by
  have hb := abs_envelopeTrunc_le_level hgF hM
  have hint : |∫ z, envelopeTrunc F M g z ∂μ| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := envelopeTrunc F M g) (C := M)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)
    simpa using this
  have := abs_sub (envelopeTrunc F M g x) (∫ z, envelopeTrunc F M g z ∂μ)
  linarith [hb x]

/-- **Deviation inequality for the supremum of an empirical process with an unbounded
envelope, by truncation** (the argument behind [CCK14], Theorem 5.1, p. 1590, and [CCK16],
Lemma 6.1, p. 3649, with the remainder above the truncation level handled by the event
`max_i F(Xᵢ) > M` in place of a moment inequality). Let `𝓕 = {f_t : t ∈ T}` be a countable
nonempty class of measurable functions on `(S, μ)` with measurable envelope `|f_t| ≤ F`,
`F ∈ L²(μ)`, `P f_t² ≤ σ²` for all `t`, `σ² > 0`, `n ≥ 1`, and a truncation level `M > 0`.
Write `E = E ‖𝔾ₙ‖_𝓕`, `e = √n P(F 1{F > M})` and `w = σ² + 4M n^{-1/2} (E + 2e)`. Then for
every `t ≥ 0`,
`Pⁿ(‖𝔾ₙ‖_𝓕 ≥ E + 3e + √(2tw) + 2Mt/(3√n)) ≤ e^{−t} + Pⁿ(max_i F(Xᵢ) > M)`.

Proof: Bousquet's inequality (van der Vaart and Wellner (2023), (2.15.9), p. 368) for the
truncated class `{f_t 1{F ≤ M}}`, which is bounded by `M`, has `P (f_t 1{F ≤ M})² ≤ σ²` and
mean `E ‖𝔾ₙ‖_{𝓕 1{F ≤ M}} ≤ E + 2e`; on the event `max_i F(Xᵢ) ≤ M` the two suprema differ
by at most `e`.

Non-vacuity: `measureReal_empProcNorm_gt_le_example` (through
`measureReal_empProcNorm_gt_le_of_moment`, which applies this theorem). -/
theorem measure_empProcNorm_ge_le_of_truncation [Countable T] [Nonempty T] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 μ)
    (hfF : ∀ t x, |f t x| ≤ F x) {σ2 : ℝ} (hσ2 : 0 < σ2)
    (hσ : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ σ2) (hn : 0 < n) {M : ℝ} (hM : 0 < M) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ) {y |
        (∫ y', empProcNorm μ f y' ∂(Measure.pi fun _ : Fin n => μ)) +
          3 * (√(n : ℝ) * envelopeTailMean μ F M) +
          (√(2 * t * (σ2 + 2 * (2 * M) * (√(n : ℝ))⁻¹ *
            ((∫ y', empProcNorm μ f y' ∂(Measure.pi fun _ : Fin n => μ)) +
              2 * (√(n : ℝ) * envelopeTailMean μ F M)))) +
            2 * M * t / (3 * √(n : ℝ))) ≤ empProcNorm μ f y} ≤
      ENNReal.ofReal (Real.exp (-t)) +
        (Measure.pi fun _ : Fin n => μ) {y | ∃ i, M < F (y i)} := by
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
  have hR : ∀ y : Fin n → S,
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
      simp only [hR]
      rw [hw]
      gcongr) ht
  simp only [hR] at hB
  refine (measure_mono fun y hy => ?_).trans ((measure_union_le _ _).trans (add_le_add hB le_rfl))
  simp only [Set.mem_ofPred_eq] at hy
  by_cases hbad : ∃ i, M < F (y i)
  · exact Or.inr hbad
  · left
    push Not at hbad
    have h1 := empProcNorm_le_trunc_add hFm hFi hfm hfF M y
    rw [remainderBound_of_forall_le hbad] at h1
    show (∫ y', empProcNorm μ fM y' ∂Pn) + (√(2 * t * w) + 2 * M * t / (3 * √(n : ℝ))) ≤
      empProcNorm μ fM y
    linarith

end Deviation

/-! ### Envelopes in `L^q` -/

section Moment

variable {S T : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {n : ℕ}

/-- Union bound: `Pⁿ(max_i F(Xᵢ) > M) ≤ n P(F > M)`. -/
lemma measureReal_exists_lt_le {F : S → ℝ} (hFm : Measurable F) (M : ℝ) :
    (Measure.pi fun _ : Fin n => μ).real {y | ∃ i, M < F (y i)} ≤ n * μ.real {x | M < F x} := by
  have hset : {y : Fin n → S | ∃ i, M < F (y i)} =
      ⋃ i, (fun y : Fin n → S => y i) ⁻¹' {x | M < F x} := by
    ext y; simp
  rw [hset]
  refine (measureReal_iUnion_fintype_le _).trans (le_of_eq ?_)
  have h : ∀ i : Fin n, (Measure.pi fun _ : Fin n => μ).real
      ((fun y : Fin n → S => y i) ⁻¹' {x | M < F x}) = μ.real {x | M < F x} := fun i =>
    (measurePreserving_eval (fun _ : Fin n => μ) i).measureReal_preimage
      (measurableSet_lt_level hFm M).nullMeasurableSet
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Markov's inequality for the `q`-th moment of the envelope:
`P(F > M) ≤ P|F|^q / M^q`, `q > 0`, `M > 0`. -/
lemma measureReal_lt_le_moment {F : S → ℝ} {q : ℝ} (hq : 0 < q)
    (hFq : Integrable (fun x => |F x| ^ q) μ) {M : ℝ} (hM : 0 < M) :
    μ.real {x | M < F x} ≤ (∫ x, |F x| ^ q ∂μ) / M ^ q := by
  have hMq : 0 < M ^ q := Real.rpow_pos_of_pos hM q
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg (F x)) q) hFq (M ^ q)
  rw [le_div_iff₀ hMq, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hMq.le) h
  refine measureReal_mono (fun x (hx : M < F x) => ?_) (measure_ne_top _ _)
  show M ^ q ≤ |F x| ^ q
  exact Real.rpow_le_rpow hM.le (hx.le.trans (le_abs_self _)) hq.le

omit [IsProbabilityMeasure μ] in
/-- `P(F 1{F > M}) ≤ P|F|^q / M^{q−1}` for `q ≥ 1`, `M > 0`. -/
lemma envelopeTailMean_le_moment {F : S → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hFq : Integrable (fun x => |F x| ^ q) μ) {M : ℝ} (hM : 0 < M) :
    envelopeTailMean μ F M ≤ (∫ x, |F x| ^ q ∂μ) / M ^ (q - 1) := by
  have hMq : 0 < M ^ (q - 1) := Real.rpow_pos_of_pos hM _
  rw [le_div_iff₀ hMq, envelopeTailMean, ← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hFq (ae_of_all _ fun x => ?_)
  · exact mul_nonneg (envelopeTail_nonneg hM.le x) hMq.le
  simp only [envelopeTail]
  by_cases hx : M < F x
  · rw [indicator_of_mem (show x ∈ {x | M < F x} from hx)]
    have hF0 : 0 < F x := hM.trans hx
    have h1 : M ^ (q - 1) ≤ F x ^ (q - 1) :=
      Real.rpow_le_rpow hM.le hx.le (by linarith)
    rw [abs_of_pos hF0]
    calc F x * M ^ (q - 1) ≤ F x * F x ^ (q - 1) := mul_le_mul_of_nonneg_left h1 hF0.le
      _ = F x ^ q := by
          rw [← Real.rpow_one_add' hF0.le (by linarith)]
          ring_nf
  · rw [indicator_of_notMem (show x ∉ {x | M < F x} from hx), zero_mul]
    exact Real.rpow_nonneg (abs_nonneg _) _

/-- The variance proxy of Bousquet's inequality for the truncated class, absorbed by
`2√(ab) ≤ αa + b/α`: `√(2t(σ² + 4M s⁻¹ X)) ≤ σ√(2t) + αX + 2tM/(αs)`. -/
lemma sqrt_two_mul_varProxy_le {t σ M X α s : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) (hM : 0 ≤ M)
    (hX : 0 ≤ X) (hα : 0 < α) (hs : 0 < s) :
    √(2 * t * (σ ^ 2 + 2 * (2 * M) * s⁻¹ * X)) ≤
      σ * √(2 * t) + α * X + 2 * t * M / (α * s) := by
  set r := √(2 * t) with hr
  set c := 2 * t * M / (α * s) with hc
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
  have hc0 : 0 ≤ c := by positivity
  have hkey : 2 * t * (2 * (2 * M) * s⁻¹ * X) = 4 * (α * X) * c := by
    rw [hc]; field_simp; ring
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : 0 ≤ σ * r * (α * X + c) := by positivity
  nlinarith [sq_nonneg (α * X - c), hkey, hr2, h1]

/-- The truncation level `M = (n m_q/γ)^{1/q}` at which `n P(F > M) ≤ γ` for `P|F|^q ≤ m_q`
(Markov); for `m_q = ‖F‖_{μ,q}^q` it is `n^{1/q} γ^{-1/q} ‖F‖_{μ,q}`. -/
noncomputable def momentLevel (n : ℕ) (mq γ q : ℝ) : ℝ := (n * mq / γ) ^ (1 / q)

/-- The truncation level `M = (n m_q/γ)^{1/q}` controls both remainder terms:
`Pⁿ(max_i F(Xᵢ) > M) ≤ γ` and `√n P(F 1{F > M}) ≤ γ M/√n`, for `P|F|^q ≤ m_q`, `q ≥ 1`. -/
lemma moment_truncation_bounds {F : S → ℝ} (hFm : Measurable F)
    {q : ℝ} (hq : 1 ≤ q) (hFq : Integrable (fun x => |F x| ^ q) μ) {mq : ℝ} (hmq0 : 0 < mq)
    (hmq : ∫ x, |F x| ^ q ∂μ ≤ mq) (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) :
    0 < momentLevel n mq γ q ∧
    (Measure.pi fun _ : Fin n => μ).real {y | ∃ i, momentLevel n mq γ q < F (y i)} ≤ γ ∧
    √(n : ℝ) * envelopeTailMean μ F (momentLevel n mq γ q) ≤
      γ * (momentLevel n mq γ q / √(n : ℝ)) := by
  set M := momentLevel n mq γ q with hMdef
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < q := by linarith
  have hbase : 0 < n * mq / γ := by positivity
  have hM : 0 < M := Real.rpow_pos_of_pos hbase (1 / q)
  have hMq : M ^ q = n * mq / γ := by
    rw [hMdef, momentLevel, ← Real.rpow_mul hbase.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  refine ⟨hM, ?_, ?_⟩
  · refine (measureReal_exists_lt_le hFm M).trans ?_
    have h := measureReal_lt_le_moment hq0 hFq hM
    rw [hMq] at h
    calc (n : ℝ) * μ.real {x | M < F x} ≤ n * ((∫ x, |F x| ^ q ∂μ) / (n * mq / γ)) :=
          mul_le_mul_of_nonneg_left h hnr.le
      _ ≤ n * (mq / (n * mq / γ)) := by gcongr
      _ = γ := by field_simp
  · have htmle : envelopeTailMean μ F M ≤ γ * M / n := by
      have h := envelopeTailMean_le_moment hq hFq hM
      have hMq1 : M ^ (q - 1) = M ^ q / M := by
        rw [Real.rpow_sub hM, Real.rpow_one]
      rw [hMq1, hMq] at h
      refine h.trans ?_
      rw [div_le_iff₀ (by positivity)]
      calc (∫ x, |F x| ^ q ∂μ) ≤ mq := hmq
        _ = γ * M / n * (n * mq / γ / M) := by field_simp
    calc √(n : ℝ) * envelopeTailMean μ F M ≤ √(n : ℝ) * (γ * M / n) :=
          mul_le_mul_of_nonneg_left htmle hs.le
      _ = γ * M * (√(n : ℝ) / n) := by ring
      _ = γ * (M / √(n : ℝ)) := by rw [Real.sqrt_div_self']; ring

/-- **Deviation inequality for the supremum of an empirical process with an envelope in
`L^q`** (the analogue of [CCK14], Theorem 5.1, pp. 1590–1591, and [CCK16], Lemma 6.1,
p. 3649). Let `𝓕 = {f_t : t ∈ T}` be a countable nonempty class of measurable functions on
`(S, μ)` with measurable envelope `|f_t| ≤ F`, `F ∈ L²(μ)` and `P|F|^q ≤ m_q` for some `q ≥ 1`,
`m_q > 0`, and `P f_t² ≤ σ²` for all `t`, `σ > 0`. Let `n ≥ 1`, `γ > 0`, `α > 0`, `t ≥ 0`, and
put `M = momentLevel n m_q γ q = (n m_q / γ)^{1/q}` (so `M = n^{1/q} γ^{-1/q} ‖F‖_{μ,q}` for
`m_q = ‖F‖_{μ,q}^q`). Then
`Pⁿ(‖𝔾ₙ‖_𝓕 > (1 + α) E ‖𝔾ₙ‖_𝓕 + σ √(2t) + ((2/α + 2/3) t + (3 + 2α) γ) n^{-1/2} M)`
`  ≤ e^{−t} + γ`.

Comparison with [CCK14], Theorem 5.1: there, with probability `> 1 − t^{−q/2}` (`t ≥ 1`),
`‖𝔾ₙ‖_𝓕 ≤ (1 + α) E ‖𝔾ₙ‖_𝓕 + K(q) ((σ + n^{-1/2} ‖M'‖_q) √t + α^{-1} n^{-1/2} ‖M'‖_2 t)`,
`M' = max_i F(Xᵢ)`. Here the probability is split into an exponential part `e^{−t}` (from
Bousquet's inequality) and a polynomial part `γ` (from the truncation level), the constants are
explicit, `q ≥ 1` suffices for the truncation step (`F ∈ L²` is assumed separately), and
`n^{1/q} ‖F‖_{μ,q}`, an upper bound for `‖M'‖_q`, appears in place of `‖M'‖_q` and `‖M'‖_2`.
Taking `t = log(1/γ)`, the bound holds with probability at least `1 − 2γ` at the level
`(1 + α) E ‖𝔾ₙ‖_𝓕 + σ √(2 log(1/γ)) + C_α log(1/γ) γ^{-1/q} n^{-1/2+1/q} ‖F‖_{μ,q}`
(`γ ≤ 1/e`). Up to factors depending only on `q` and `α`, this is at most the level of
[CCK14]'s bound at `t = γ^{-2/q}` (probability `1 − γ`) with `‖M'‖_q` and `‖M'‖_2` replaced by
their upper bound `n^{1/q} ‖F‖_{μ,q}`, which is how [CCK16] use Lemma 6.1 (Step 3 of the proof
of Theorem 2.1, the proof of Theorem 2.2); with [CCK16]'s choice `α = γ^{-1/q}`, the bound here
is larger by a factor `log(1/γ)`.

A minor gap in the proof of [CCK14], Theorem 5.1 (not an error): Theorem 12 and Lemma 7 of
Boucheron, Bousquet, Lugosi and Massart (2005) are applied to the centred class `{f − Pf}`,
whose envelope is `F + PF`, not `F`. Since `PF ≤ ‖M'‖_q`, this costs a factor `2`, which `K(q)`
absorbs.

No literature result enters as a hypothesis: the deviation step is Bousquet's inequality, proved
in the library, and the part of the class above the truncation level is controlled by a union
bound and Markov's inequality (in place of the moment inequality of Boucheron, Bousquet, Lugosi
and Massart (2005), Theorem 12, used by [CCK14]). `‖M'‖_q` itself is not reached by this
argument.

Non-vacuity: `measureReal_empProcNorm_gt_le_example`. -/
theorem measureReal_empProcNorm_gt_le_of_moment [Countable T] [Nonempty T] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 μ)
    (hfF : ∀ t x, |f t x| ≤ F x) {σ : ℝ} (hσ0 : 0 < σ) (hσ : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ σ ^ 2)
    {q : ℝ} (hq : 1 ≤ q) (hFq : Integrable (fun x => |F x| ^ q) μ) {mq : ℝ} (hmq0 : 0 < mq)
    (hmq : ∫ x, |F x| ^ q ∂μ ≤ mq) (hn : 0 < n) {γ α t : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real {y |
        (1 + α) * (∫ y', empProcNorm μ f y' ∂(Measure.pi fun _ : Fin n => μ)) +
          σ * √(2 * t) + ((2 / α + 2 / 3) * t + (3 + 2 * α) * γ) *
            (momentLevel n mq γ q / √(n : ℝ)) < empProcNorm μ f y} ≤
      Real.exp (-t) + γ := by
  set Pn := Measure.pi fun _ : Fin n => μ with hPn
  set E := ∫ y', empProcNorm μ f y' ∂Pn with hE
  set M := momentLevel n mq γ q with hMdef
  obtain ⟨hM, hbad, he⟩ := moment_truncation_bounds (μ := μ) hFm hq hFq hmq0 hmq hn hγ
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  have hE0 : 0 ≤ E := integral_nonneg fun y => empProcNorm_nonneg f y
  set tm := envelopeTailMean μ F M with htm
  have he0 : 0 ≤ √(n : ℝ) * tm := mul_nonneg hs.le (envelopeTailMean_nonneg μ F hM.le)
  have hcore := measure_empProcNorm_ge_le_of_truncation hfm hFm hF2 hfF (pow_pos hσ0 2)
    hσ hn hM ht
  have hsqrt := sqrt_two_mul_varProxy_le (t := t) (σ := σ) (M := M)
    (X := E + 2 * (√(n : ℝ) * tm)) ht hσ0.le hM.le (by positivity) hα hs
  have hcoreR : Pn.real {y | E + 3 * (√(n : ℝ) * tm) +
      (√(2 * t * (σ ^ 2 + 2 * (2 * M) * (√(n : ℝ))⁻¹ * (E + 2 * (√(n : ℝ) * tm)))) +
        2 * M * t / (3 * √(n : ℝ))) ≤ empProcNorm μ f y} ≤
      Real.exp (-t) + Pn.real {y | ∃ i, M < F (y i)} := by
    have h := ENNReal.toReal_mono (by finiteness) hcore
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
  refine le_trans (measureReal_mono fun y hy => ?_) (hcoreR.trans (by linarith))
  simp only [Set.mem_ofPred_eq] at hy ⊢
  refine le_trans ?_ hy.le
  have hMn : 2 * t * M / (α * √(n : ℝ)) = 2 / α * t * (M / √(n : ℝ)) := by
    field_simp
  have hMn' : 2 * M * t / (3 * √(n : ℝ)) = 2 / 3 * t * (M / √(n : ℝ)) := by
    field_simp
  rw [hMn] at hsqrt
  rw [hMn']
  have hMs : 0 ≤ M / √(n : ℝ) := by positivity
  nlinarith [hsqrt, he, hα.le, mul_nonneg hα.le he0]

end Moment

/-! ### VC-type classes are stable under truncation at the envelope -/

section VCTrunc

variable {S : Type*} [MeasurableSpace S]

/-- The restriction of an empirical measure to a measurable set is a multiple of the empirical
measure of the subsample in the set: `ℙₙ|_A = (m/n) ℙ'_m`, with `m` the number of sample
points in `A`. -/
lemma exists_empiricalMeasure_restrict_eq {n : ℕ} (y : Fin n → S) {A : Set S}
    (hA : MeasurableSet A) :
    ∃ (m : ℕ) (y' : Fin m → S),
      (empiricalMeasure y).restrict A = ((m : ℝ≥0∞) / n) • empiricalMeasure y' := by
  classical
  set s := Finset.univ.filter (fun i => y i ∈ A) with hs
  set e : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, fun j => y (e j), ?_⟩
  ext B hB
  rw [Measure.restrict_apply hB, Measure.smul_apply, smul_eq_mul]
  simp only [empiricalMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul, Measure.dirac_apply' _ (hB.inter hA), Measure.dirac_apply' _ hB]
  have hsum : ∑ i, (B ∩ A).indicator (1 : S → ℝ≥0∞) (y i) =
      ∑ j : Fin s.card, B.indicator (1 : S → ℝ≥0∞) (y (e j)) := by
    rw [Equiv.sum_comp e (fun i : s => B.indicator (1 : S → ℝ≥0∞) (y i)),
      Finset.sum_coe_sort s (fun i => B.indicator (1 : S → ℝ≥0∞) (y i)), hs,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : y i ∈ A <;> by_cases hb : y i ∈ B <;> simp [Set.indicator, hi, hb]
  rw [hsum]
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · simp [h0]
  · rw [ENNReal.div_eq_inv_mul, mul_assoc, ← mul_assoc ((s.card : ℝ≥0∞))]
    rw [ENNReal.mul_inv_cancel (by exact_mod_cast h0.ne') (ENNReal.natCast_ne_top _), one_mul]

end VCTrunc

section VCTrunc2

variable {S : Type*} [MeasurableSpace S]

open CCKModuli in
/-- **VC-type classes are stable under truncation at the envelope**: if `𝓕` is VC-type with
envelope `F` and constants `(A, v)` (the library's `CCKModuli.IsVCType`, the packing form of
[CCK14], Definition 2.1, p. 1572), then for every level `M` the truncated class
`{f 1{F ≤ M} : f ∈ 𝓕}` is VC-type with envelope `F 1{F ≤ M}` and the same constants. The
restriction of an empirical measure to `{F ≤ M}` is a multiple of the empirical measure of a
subsample, and the standardized packing numbers do not see the multiple.

Non-vacuity: `CCKModuli.exists_isVCType_singleton` and `isVCType_of_encard_le` provide
VC-type classes to truncate; `measureReal_empNetModulus_gt_le_of_moment_example` uses this
theorem. -/
theorem _root_.EmpiricalProcess.CCKModuli.IsVCType.image_envelopeTrunc {𝓕 : Set (S → ℝ)}
    {F : S → ℝ} {A v : ℝ} (h : IsVCType 𝓕 F A v) (hFm : Measurable F) (M : ℝ) :
    IsVCType (envelopeTrunc F M '' 𝓕) (envelopeTrunc F M F) A v := by
  intro n y hy ε hε0 hε1
  have hB : MeasurableSet {x | F x ≤ M} := measurableSet_le_level hFm M
  obtain ⟨m, y', hQ⟩ := exists_empiricalMeasure_restrict_eq y hB
  set c : ℝ≥0∞ := (m : ℝ≥0∞) / n with hc
  set d : ℝ≥0∞ := c ^ (1 / (2 : ℝ≥0∞)).toReal with hd
  have hnorm : ∀ g : S → ℝ, eLpNorm (envelopeTrunc F M g) 2 (empiricalMeasure y) =
      d * eLpNorm g 2 (empiricalMeasure y') := by
    intro g
    rw [envelopeTrunc, eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet, hQ]
    by_cases hc0 : c = 0
    · have hd0 : d = 0 := by
        rw [hd, hc0]; exact ENNReal.zero_rpow_of_pos (by norm_num)
      rw [hc0, zero_smul, eLpNorm_measure_zero, hd0, zero_mul]
    · rw [eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul]
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hy (by rw [empiricalMeasure_zero, eLpNorm_measure_zero])
  have hd0 : d ≠ 0 := by
    intro hd0
    exact hy (by rw [hnorm, hd0, zero_mul])
  have hdt : d ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ?_
    exact ENNReal.div_ne_top (ENNReal.natCast_ne_top m) (by exact_mod_cast hn0)
  have hy' : eLpNorm F 2 (empiricalMeasure y') ≠ 0 := by
    intro h0
    exact hy (by rw [hnorm, h0, mul_zero])
  have hthr : (((ε * (eLpNorm (envelopeTrunc F M F) 2 (empiricalMeasure y)).toReal).toNNReal :
      ℝ≥0∞)) = d * ((ε * (eLpNorm F 2 (empiricalMeasure y')).toReal).toNNReal : ℝ≥0∞) := by
    change ENNReal.ofReal _ = d * ENNReal.ofReal _
    rw [hnorm, ENNReal.toReal_mul, ← ENNReal.ofReal_toReal hdt,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1
    ring
  refine le_trans (ENat.toENNReal_le.2 ?_) (h m y' hy' ε hε0 hε1)
  rw [hthr]
  unfold lpPackingNumber
  refine iSup₂_le fun T hT => iSup_le fun hsep => ?_
  obtain ⟨T', hT'𝓕, hbij⟩ := (show SurjOn (envelopeTrunc F M) 𝓕 T from hT).exists_bijOn_subset
  have hsep' : T'.Pairwise fun f g =>
      ((ε * (eLpNorm F 2 (empiricalMeasure y')).toReal).toNNReal : ℝ≥0∞) <
        eLpNorm (f - g) 2 (empiricalMeasure y') := by
    intro f hf g hg hfg
    have hne : envelopeTrunc F M f ≠ envelopeTrunc F M g := fun he => hfg (hbij.injOn hf hg he)
    have h1 := hsep (hbij.mapsTo hf) (hbij.mapsTo hg) hne
    have hsub : envelopeTrunc F M f - envelopeTrunc F M g = envelopeTrunc F M (f - g) := by
      unfold envelopeTrunc
      exact (indicator_sub' _ _ _).symm
    simp only at h1
    rw [hsub, hnorm] at h1
    exact (ENNReal.mul_lt_mul_iff_right hd0 hdt).1 h1
  calc T.encard = T'.encard := by rw [← hbij.image_eq, hbij.injOn.encard_image]
    _ ≤ _ := le_iSup₂_of_le T' hT'𝓕 (le_iSup (fun _ : T'.Pairwise (fun f g =>
          ((ε * (eLpNorm F 2 (empiricalMeasure y')).toReal).toNNReal : ℝ≥0∞) <
            eLpNorm (f - g) 2 (empiricalMeasure y')) => T'.encard) hsep')

end VCTrunc2

/-! ### The empirical modulus of a VC-type class with an unbounded envelope -/

section Modulus

open CCKModuli CCKConcentration

variable {S T : Type*} [MeasurableSpace S] {μ : Measure S} {n p : ℕ}

omit [MeasurableSpace S] in
/-- Truncation commutes with half-differences. -/
lemma envelopeTrunc_half_sub (F : S → ℝ) (M : ℝ) (g h : S → ℝ) :
    envelopeTrunc F M (fun x => (g x - h x) / 2) =
      fun x => (envelopeTrunc F M g x - envelopeTrunc F M h x) / 2 := by
  funext x
  unfold envelopeTrunc
  by_cases hx : F x ≤ M
  · simp only [indicator_of_mem (show x ∈ {x | F x ≤ M} from hx)]
  · simp only [indicator_of_notMem (show x ∉ {x | F x ≤ M} from hx)]
    ring

omit [MeasurableSpace S] in
/-- The truncated class is dominated by the truncated envelope. -/
lemma abs_envelopeTrunc_le_envelopeTrunc {F g : S → ℝ} (hgF : ∀ x, |g x| ≤ F x) (M : ℝ)
    (x : S) : |envelopeTrunc F M g x| ≤ envelopeTrunc F M F x := by
  unfold envelopeTrunc
  by_cases hx : F x ≤ M
  · simp only [indicator_of_mem (show x ∈ {x | F x ≤ M} from hx)]; exact hgF x
  · simp only [indicator_of_notMem (show x ∉ {x | F x ≤ M} from hx), abs_zero, le_refl]

omit [MeasurableSpace S] in
/-- `|F 1{F ≤ M}| ≤ M` for a nonnegative envelope. -/
lemma abs_envelopeTrunc_self_le {F : S → ℝ} (hF0 : ∀ x, 0 ≤ F x) {M : ℝ} (hM : 0 ≤ M)
    (x : S) : |envelopeTrunc F M F x| ≤ M :=
  abs_envelopeTrunc_le_level (fun x => (abs_of_nonneg (hF0 x)).le) hM x

/-- The `L²(μ)` net condition passes to the truncated class:
`‖(f − g) 1{F ≤ M}‖_{μ,2} ≤ ‖f − g‖_{μ,2}`. -/
lemma eLpNorm_envelopeTrunc_sub_le {F : S → ℝ} (hFm : Measurable F) (M : ℝ) (g h : S → ℝ) :
    eLpNorm (envelopeTrunc F M g - envelopeTrunc F M h) 2 μ ≤ eLpNorm (g - h) 2 μ := by
  have : envelopeTrunc F M g - envelopeTrunc F M h = {x | F x ≤ M}.indicator (g - h) := by
    unfold envelopeTrunc; exact (indicator_sub' _ _ _).symm
  rw [this]
  exact eLpNorm_indicator_le (g - h) (measurableSet_le_level hFm M).nullMeasurableSet

/-- **Pointwise comparison of the empirical moduli of a class and of its truncation**: on the
event `max_i F(yᵢ) ≤ M`,
`sup_{h ∈ 𝓜} |𝔾ₙ h| ≤ sup_{h ∈ 𝓜_M} |𝔾ₙ h| + √n P(F 1{F > M})`, where `𝓜` and `𝓜_M` are
the modulus classes of `{f_t}` and of `{f_t 1{F ≤ M}}` along a net. -/
lemma empNetModulus_le_trunc_add [IsProbabilityMeasure μ] [Nonempty T] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hFi : Integrable F μ)
    (hfF : ∀ t x, |f t x| ≤ F x) (τ : Fin p → T) (pr : T → Fin p) (M : ℝ) {y : Fin n → S}
    (hy : ∀ i, F (y i) ≤ M) :
    empNetModulus μ f τ pr y ≤
      empNetModulus μ (fun t => envelopeTrunc F M (f t)) τ pr y +
        √(n : ℝ) * envelopeTailMean μ F M := by
  set h : T → S → ℝ := fun t x => (f t x - f (τ (pr t)) x) / 2 with hh
  have hhm : ∀ t, Measurable (h t) := fun t => ((hfm t).sub (hfm _)).div_const 2
  have hhF : ∀ t x, |h t x| ≤ F x := fun t x => abs_half_sub_le hfF t _ x
  have h1 := empProcNorm_le_trunc_add hFm hFi hhm hhF M y
  rw [remainderBound_of_forall_le hy] at h1
  have h2 : empNetModulus μ f τ pr y = empProcNorm μ h y := empNetModulus_eq_iSup μ f τ pr y
  have h3 : empNetModulus μ (fun t => envelopeTrunc F M (f t)) τ pr y =
      empProcNorm μ (fun t => envelopeTrunc F M (h t)) y := by
    rw [empNetModulus_eq_iSup]
    unfold empProcNorm
    congr 1
    funext t
    simp only [hh]
    rw [envelopeTrunc_half_sub]
  rw [h2, h3]
  exact h1

/-- **Deviation inequality for the empirical modulus of a VC-type class with an unbounded
envelope, at a truncation level** (in place of [CCK16], Lemma 6.1, p. 3649, as used in Step 3
of the proof of Theorem 2.1, p. 3640, and [CCK14], Theorem 5.1, p. 1590, for the modulus class).
Let `{f_t : t ∈ T}` be a countable nonempty family of measurable functions with measurable
integrable envelope `|f_t| ≤ F`, VC-type with constants `(A, v)` (`CCKModuli.IsVCType`), and
`τ : Fin p → T` with projection `pr`. Fix a level `M > 0` with `F_M = F 1{F ≤ M}` not `0` in
`L²(μ)`, and `0 < δ ≤ 1` with the net condition for the truncated class,
`‖(f_t − f_{τ (pr t)}) 1{F ≤ M}‖_{μ,2} ≤ δ ‖F_M‖_{μ,2}` (implied by
`‖f_t − f_{τ (pr t)}‖_{μ,2} ≤ δ ‖F_M‖_{μ,2}`, `eLpNorm_envelopeTrunc_sub_le`). Then for `n ≥ 1`
and `t ≥ 0`,
`Pⁿ(sup_{h ∈ 𝓜} |𝔾ₙ h| > M · vcModulusDeviation A v δ (‖F_M‖_{μ,2}/M) n t`
`  + √n P(F 1{F > M})) ≤ e^{−t} + Pⁿ(max_i F(Xᵢ) > M)`,
where `𝓜 = {(f_t − f_{τ (pr t)})/2}`. The truncated class is VC-type with the same constants
(`IsVCType.image_envelopeTrunc`) and bounded by `M`, so the bounded-envelope inequality
`CCKConcentration.measureReal_empNetModulus_gt_le_of_isVCType_of_abs_le` (Bousquet's
inequality) applies to it; on `max_i F(Xᵢ) ≤ M` the two moduli differ by at most
`√n P(F 1{F > M})` (`empNetModulus_le_trunc_add`).

Non-vacuity: `measureReal_empNetModulus_gt_le_of_moment_example`. -/
theorem measureReal_empNetModulus_gt_le_of_isVCType_of_truncation [IsProbabilityMeasure μ]
    [Countable T] [Nonempty T] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ}
    (hFm : Measurable F) (hFi : Integrable F μ) (hfF : ∀ t x, |f t x| ≤ F x) {M : ℝ}
    (hM : 0 < M) (hF0 : eLpNorm (envelopeTrunc F M F) 2 μ ≠ 0) {A v : ℝ} (hA : 0 ≤ A)
    (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v) {τ : Fin p → T} {pr : T → Fin p} {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (envelopeTrunc F M (f t) - envelopeTrunc F M (f (τ (pr t)))) 2 μ ≤
      ENNReal.ofReal δ * eLpNorm (envelopeTrunc F M F) 2 μ)
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real {y |
        M * vcModulusDeviation A v δ ((eLpNorm (envelopeTrunc F M F) 2 μ).toReal / M) n t +
          √(n : ℝ) * envelopeTailMean μ F M < empNetModulus μ f τ pr y} ≤
      Real.exp (-t) + (Measure.pi fun _ : Fin n => μ).real {y | ∃ i, M < F (y i)} := by
  have hF0' : ∀ x, 0 ≤ F x := fun x => (abs_nonneg _).trans (hfF (Classical.arbitrary T) x)
  set fM : T → S → ℝ := fun t => envelopeTrunc F M (f t) with hfM
  have hrange : range fM = envelopeTrunc F M '' range f := range_comp _ f
  have hVC' : IsVCType (range fM) (envelopeTrunc F M F) A v := by
    rw [hrange]; exact hVC.image_envelopeTrunc hFm M
  have hB := measureReal_empNetModulus_gt_le_of_isVCType_of_abs_le (μ := μ) (f := fM)
    (F := envelopeTrunc F M F) (τ := τ) (pr := pr)
    (fun t => measurable_envelopeTrunc hFm M (hfm t)) (measurable_envelopeTrunc hFm M hFm)
    (fun t x => abs_envelopeTrunc_le_envelopeTrunc (hfF t) M x) hM
    (abs_envelopeTrunc_self_le hF0' hM.le) hF0 hA hv hVC' hδ hδ1 hnet hn ht
  refine le_trans (measureReal_mono fun y hy => ?_)
    ((measureReal_union_le _ _).trans (add_le_add hB le_rfl))
  simp only [Set.mem_ofPred_eq] at hy
  by_cases hbad : ∃ i, M < F (y i)
  · exact Or.inr hbad
  · left
    push Not at hbad
    have h1 := empNetModulus_le_trunc_add hfm hFm hFi hfF τ pr M hbad
    show M * vcModulusDeviation A v δ ((eLpNorm (envelopeTrunc F M F) 2 μ).toReal / M) n t <
      empNetModulus μ fM τ pr y
    linarith

/-- **Deviation inequality for the empirical modulus of a VC-type class with an envelope in
`L^q`** (the analogue of [CCK16], Lemma 6.1, p. 3649, applied in Step 3 of the proof of
Theorem 2.1, p. 3640, to the modulus class): under the hypotheses of
`measureReal_empNetModulus_gt_le_of_isVCType_of_truncation` at the level
`M = (n m_q/γ)^{1/q}`, where `P|F|^q ≤ m_q`, `q ≥ 1`, `m_q, γ > 0`,
`Pⁿ(sup_{h ∈ 𝓜} |𝔾ₙ h| > M · vcModulusDeviation A v δ (‖F_M‖_{μ,2}/M) n t + γ M/√n)`
`  ≤ e^{−t} + γ`.
With `m_q = ‖F‖_{μ,q}^q`, `M = n^{1/q} γ^{-1/q} ‖F‖_{μ,q}`. Expanding `vcModulusDeviation`, the
level is `4Φ ‖F_M‖ + 32Φ² M/(δ²√n) + √(2t w) + 2Mt/(3√n) + γM/√n` (with
`Φ = vcModulusPhi A v δ`, `w` the variance proxy), so the price of the unbounded envelope is
terms of order `(t + γ) γ^{-1/q} n^{-1/2+1/q} ‖F‖_{μ,q}`, which at `t = log(1/γ)` is the order
of [CCK16], Step 3, (12), up to a factor `log(1/γ)`. -/
theorem measureReal_empNetModulus_gt_le_of_isVCType_of_moment [IsProbabilityMeasure μ]
    [Countable T] [Nonempty T] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ}
    (hFm : Measurable F) (hFi : Integrable F μ) (hfF : ∀ t x, |f t x| ≤ F x) {q : ℝ}
    (hq : 1 ≤ q) (hFq : Integrable (fun x => |F x| ^ q) μ) {mq : ℝ} (hmq0 : 0 < mq)
    (hmq : ∫ x, |F x| ^ q ∂μ ≤ mq) (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ)
    (hF0 : eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ ≠ 0) {A v : ℝ} (hA : 0 ≤ A)
    (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v) {τ : Fin p → T} {pr : T → Fin p} {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (envelopeTrunc F (momentLevel n mq γ q) (f t) -
        envelopeTrunc F (momentLevel n mq γ q) (f (τ (pr t)))) 2 μ ≤
      ENNReal.ofReal δ * eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real {y |
        momentLevel n mq γ q * vcModulusDeviation A v δ
            ((eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ).toReal /
              momentLevel n mq γ q) n t +
          γ * (momentLevel n mq γ q / √(n : ℝ)) < empNetModulus μ f τ pr y} ≤
      Real.exp (-t) + γ := by
  obtain ⟨hM, hbad, htail⟩ := moment_truncation_bounds (μ := μ) hFm hq hFq hmq0 hmq hn hγ
  have h := measureReal_empNetModulus_gt_le_of_isVCType_of_truncation hfm hFm hFi hfF hM hF0
    hA hv hVC hδ hδ1 hnet hn ht
  refine le_trans (measureReal_mono fun y hy => ?_) (h.trans (by linarith))
  simp only [Set.mem_ofPred_eq] at hy ⊢
  linarith

end Modulus

/-! ### Couplings for VC-type classes with an envelope in `L^q` -/

section Coupling

open CCKModuli CCKConcentration CCKCoupling StrassenCoupling SupremumGaussianApprox
  GaussianComparison GaussianApprox HighDimCLT HighDimCLTRate Metric

universe u v w

variable {S : Type w} [MeasurableSpace S] {μ : Measure S} {n p : ℕ}

/-- On the canonical sample space, the centred empirical process at `f_t` is `𝔾ₙ f_t`. -/
lemma centredEmpProc_eq_empProc [IsProbabilityMeasure μ] {T : Type*} {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) (t : T) (y : Fin n → S) :
    centredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f t y =
      empProc μ (f t) y := by
  unfold centredEmpProc empProc
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_comp_eval (hfm t).aestronglyMeasurable]

/-- **The increments of `𝔾ₙ` along a net are dominated by the empirical modulus**, for an
integrable envelope: `|𝔾ₙ f_t − 𝔾ₙ f_{τ (pr t)}| ≤ 2 sup_{h ∈ 𝓜} |𝔾ₙ h|` (the
bounded-envelope form is `CCKConcentration.abs_centredEmpProc_sub_le_two_mul_empNetModulus`). -/
lemma abs_centredEmpProc_sub_le_two_mul_empNetModulus_of_integrable [IsProbabilityMeasure μ]
    {T : Type*} {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ}
    (hFi : Integrable F μ) (hfF : ∀ t x, |f t x| ≤ F x) {τ : Fin p → T} {pr : T → Fin p}
    (y : Fin n → S) (t : T) :
    |centredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f t y -
        centredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f (τ (pr t)) y| ≤
      2 * empNetModulus μ f τ pr y := by
  set h : T → S → ℝ := fun t x => (f t x - f (τ (pr t)) x) / 2 with hh
  have hhm : ∀ t, Measurable (h t) := fun t => ((hfm t).sub (hfm _)).div_const 2
  have hhF : ∀ t x, |h t x| ≤ F x := fun t x => abs_half_sub_le hfF t _ x
  have hint : ∀ t', Integrable (f t') μ := fun t' =>
    integrable_of_abs_le_envelope hFi (hfm t').aestronglyMeasurable (hfF t')
  have hid : empProc μ (f t) y - empProc μ (f (τ (pr t))) y = 2 * empProc μ (h t) y := by
    have hI : ∫ x, (f t x - f (τ (pr t)) x) / 2 ∂μ =
        ((∫ x, f t x ∂μ) - ∫ x, f (τ (pr t)) x ∂μ) / 2 := by
      rw [integral_div, integral_sub (hint t) (hint _)]
    unfold empProc
    simp only [hh]
    rw [hI, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [centredEmpProc_eq_empProc hfm, centredEmpProc_eq_empProc hfm, hid, abs_mul, abs_two,
    empNetModulus_eq_iSup]
  gcongr
  exact abs_empProc_le_empProcNorm hFi hhm hhF y t

/-- The centred net evaluations are bounded by the envelope:
`‖(f_{τ j}(yᵢ) − P f_{τ j})_j‖ ≤ F(yᵢ) + P F`. -/
lemma norm_netEvalVec_le_envelope [IsProbabilityMeasure μ] {T : Type*} [Nonempty T]
    {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFi : Integrable F μ)
    (hfF : ∀ t x, |f t x| ≤ F x) (τ : Fin p → T) (i : Fin n) (y : Fin n → S) :
    ‖netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y‖ ≤
      F (y i) + ∫ x, F x ∂μ := by
  have hF0' : ∀ x, 0 ≤ F x := fun x => (abs_nonneg _).trans (hfF (Classical.arbitrary T) x)
  have hF0 : 0 ≤ F (y i) + ∫ x, F x ∂μ := add_nonneg (hF0' _) (integral_nonneg hF0')
  refine (pi_norm_le_iff_of_nonneg hF0).2 fun j => ?_
  unfold netEvalVec
  rw [integral_comp_eval (hfm (τ j)).aestronglyMeasurable, Real.norm_eq_abs]
  have hint : |∫ x, f (τ j) x ∂μ| ≤ ∫ x, F x ∂μ := by
    have := norm_integral_le_of_norm_le hFi (ae_of_all μ fun x => by
      rw [Real.norm_eq_abs]; exact hfF (τ j) x)
    simpa [Real.norm_eq_abs] using this
  exact (abs_sub _ _).trans (add_le_add (hfF _ _) hint)

end Coupling

section Coupling2

open CCKModuli CCKConcentration CCKCoupling StrassenCoupling SupremumGaussianApprox
  GaussianComparison GaussianApprox HighDimCLT HighDimCLTRate Metric

universe u v w

variable {S : Type w} [MeasurableSpace S] {μ : Measure S} {n p : ℕ}

/-- Third moments of the centred net evaluations are finite for an envelope in `L³`. -/
lemma integrable_norm_netEvalVec_pow_three [IsProbabilityMeasure μ] {T : Type*} [Nonempty T]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hF3 : MemLp F 3 μ)
    (hfF : ∀ t x, |f t x| ≤ F x) (τ : Fin p → T) (i : Fin n) :
    Integrable (fun y => ‖netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y‖
      ^ 3) (Measure.pi fun _ : Fin n => μ) := by
  have hFi : Integrable F μ := hF3.integrable (by norm_num)
  set c := ∫ x, F x ∂μ
  have hL3 : MemLp (fun y : Fin n → S => F (y i) + c) (3 : ℕ)
      (Measure.pi fun _ : Fin n => μ) :=
    (hF3.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i)).add
      (memLp_const c)
  have hX : Measurable (netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i) :=
    measurable_netEvalVec (fun i => measurable_pi_apply i) (fun j => hfm _) i
  refine (hL3.integrable_norm_pow' (p := 3)).mono' ((hX.norm.pow_const 3).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_netEvalVec_le_envelope hfm hFi hfF τ i y).trans (le_abs_self _)) 3

/-- **Gaussian approximation of the supremum of an empirical process indexed by a VC-type
class with an envelope in `L^q`, Strassen form, with concentration of both discretization
moduli** (the analogue of [CCK16], Theorem 2.1, p. 3636, in the inequality form (10),
p. 3639, with the probability terms of Steps 2–3, pp. 3639–3640, and of [CCK14],
Corollary 2.2, p. 1573, for an unbounded envelope; it replaces `|F| ≤ b` in
`CCKConcentration.measureReal_shiftedSup_mem_le_of_isVCType_of_isGaussianProcess`).

Setting as there, except for the envelope: `F` measurable with `F ∈ L³(μ)` (for the third
moments of the comparison step) and `P|F|^q ≤ m_q`, `q ≥ 1`, `m_q > 0`; for `γ > 0` the class is
truncated at `M = momentLevel n m_q γ q = (n m_q/γ)^{1/q}`, `F_M = F 1{F ≤ M}` is not `0` in
`L²(μ)`, and the net condition is for the truncated class with respect to `‖F_M‖_{μ,2}`
(implied by `‖f_t − f_{τ (pr t)}‖_{μ,2} ≤ δ ‖F_M‖_{μ,2}`). Then for every `B ⊆ ℝ`, `β, r > 0`,
`t, x ≥ 0`,
`P(Z ∈ B) ≤ Q(Z̃ ∈ B^{2ε + r₁ + r₂ + 2r + 2β⁻¹ log p}) + K(β, r)/6 · n^{-3/2} M₃`
`  + (e^{−t} + γ) + exp(−2x²/(π²σ²))`,
with `r₁ = 2 (M · vcModulusDeviation A v δ (‖F_M‖_{μ,2}/M) n t + γ M/√n)` and
`r₂ = K₂ I + x` as in the bounded case. The price of the unbounded envelope is the extra
probability `γ` and terms of order `(t + γ) γ^{-1/q} n^{-1/2+1/q} ‖F‖_{μ,q}` in `r₁`, which at
`t = log(1/γ)` is the order of [CCK16], Step 3, (12), up to a factor `log(1/γ)`; the empirical
deviation is Bousquet's inequality on the truncated class
(`measureReal_empNetModulus_gt_le_of_isVCType_of_moment`), not [CCK16], Lemma 6.1.

Non-vacuity: no full example is formalized; the empirical side is illustrated by
`measureReal_empNetModulus_gt_le_of_moment_example`, the Gaussian side by
`CCKConcentration.eucGaussProc_netModulus_gt_le`. -/
theorem measureReal_shiftedSup_mem_le_of_isVCType_of_moment {T : Type v}
    [PseudoEMetricSpace T] [Countable T] {Ω' : Type u} [MeasurableSpace Ω']
    [IsProbabilityMeasure μ] {Q : Measure Ω'} [NeZero p] (hn : 0 < n)
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hF3 : MemLp F 3 μ) (hfF : ∀ t x, |f t x| ≤ F x) {q : ℝ} (hq : 1 ≤ q)
    (hFq : Integrable (fun x => |F x| ^ q) μ) {mq : ℝ} (hmq0 : 0 < mq)
    (hmq : ∫ x, |F x| ^ q ∂μ ≤ mq) {γ : ℝ} (hγ : 0 < γ)
    (hF0 : eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ ≠ 0)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (envelopeTrunc F (momentLevel n mq γ q) (f t) -
        envelopeTrunc F (momentLevel n mq γ q) (f (τ (pr t)))) 2 μ ≤
      ENNReal.ofReal δ * eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ)
    {Y : Fin n → (Fin n → S) → Fin p → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i y => (netEvalVec (Measure.pi fun _ : Fin n => μ)
      (fun i y => y i) f τ i y, Y i y)) (Measure.pi fun _ : Fin n => μ))
    (hY3 : ∀ i, Integrable (fun y => ‖Y i y‖ ^ 3) (Measure.pi fun _ : Fin n => μ))
    (h1 : ∀ i j, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j
        ∂(Measure.pi fun _ : Fin n => μ) = ∫ y, Y i y j ∂(Measure.pi fun _ : Fin n => μ))
    (h2 : ∀ i j k, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j *
        netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y k
          ∂(Measure.pi fun _ : Fin n => μ) =
        ∫ y, Y i y j * Y i y k ∂(Measure.pi fun _ : Fin n => μ))
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (Measure.pi fun _ : Fin n => μ).map (normSum Y))
    (hsg : IsSubGaussianProcess (fun t ω' => G ω' t) Q)
    {σ : ℝ} (hσ : ∀ t, Var[fun ω' => G ω' t - G ω' (τ (pr t)); Q] ≤ σ ^ 2)
    (hbdd : ∀ ω', BddAbove (range fun t => |G ω' t - G ω' (τ (pr t))|))
    {η : ℝ≥0} (hη : 0 < η) (hnet' : ∀ t, edist t (τ (pr t)) ≤ η) {K' c' κ : ℝ}
    (hK' : 0 ≤ K') (hc' : 0 ≤ c') (hηκ : (η : ℝ) ≤ κ)
    (hpack : ∀ u : ℝ, 0 < u → u ≤ κ →
      (packingNumber u.toNNReal (univ : Set T) : ℝ≥0∞) ≤ ENNReal.ofReal (K' * (κ / u) ^ c'))
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (B : Set ℝ) :
    (Measure.pi fun _ : Fin n => μ).real {y | shiftedSup c (fun s =>
        centredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f s y) ∈ B} ≤
      Q.real {ω' | shiftedSup c (G ω')
          ∈ cthickening (2 * ε + 2 * (momentLevel n mq γ q * vcModulusDeviation A v δ
              ((eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ).toReal /
                momentLevel n mq γ q) n t + γ * (momentLevel n mq γ q / √(n : ℝ)))
            + (subGaussianConst.{u, v} * polyPackingIntegralBound K' c' κ η + x)
            + (2 * r + 2 * (Real.log p / β))) B}
        + smoothCost β r / 6 * ((√(n : ℝ))⁻¹ ^ 3
          * ∑ i, (∫ y, ‖netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y‖ ^ 3
              ∂(Measure.pi fun _ : Fin n => μ)
            + ∫ y, ‖Y i y‖ ^ 3 ∂(Measure.pi fun _ : Fin n => μ)))
        + (Real.exp (-t) + γ) + Real.exp (-(2 * x ^ 2 / (π ^ 2 * σ ^ 2))) := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have : Nonempty T := ⟨τ 0⟩
  have := hG.isProbabilityMeasure
  have hFi : Integrable F μ := hF3.integrable (by norm_num)
  set M := momentLevel n mq γ q with hMdef
  obtain ⟨hM, -, -⟩ := moment_truncation_bounds (μ := μ) hFm hq hFq hmq0 hmq hn hγ
  have hX : ∀ i, Measurable (netEvalVec Pn (fun i y => y i) f τ i) :=
    measurable_netEvalVec (fun i => measurable_pi_apply i) (fun j => hfm _)
  have hX3 : ∀ i, Integrable (fun y => ‖netEvalVec Pn (fun i y => y i) f τ i y‖ ^ 3) Pn :=
    fun i => integrable_norm_netEvalVec_pow_three hfm hF3 hfF τ i
  have hGm : ∀ t, AEMeasurable (fun ω' => G ω' t) Q := fun t => hG.aemeasurable t
  have hGm' : AEMeasurable (fun ω' j => G ω' (τ j)) Q :=
    AEMeasurable.of_eval fun j => hGm (τ j)
  have hD : ∀ y s, |centredEmpProc Pn (fun i y => y i) f s y -
      centredEmpProc Pn (fun i y => y i) f (τ (pr s)) y| ≤ 2 * empNetModulus μ f τ pr y :=
    fun y s => abs_centredEmpProc_sub_le_two_mul_empNetModulus_of_integrable hfm hFi hfF y s
  have hD' : ∀ ω' s, |G ω' s - G ω' (τ (pr s))| ≤ ⨆ s, |G ω' s - G ω' (τ (pr s))| :=
    fun ω' s => le_ciSup (hbdd ω') s
  have hρ₁ : Pn.real {y | 2 * (M * vcModulusDeviation A v δ
      ((eLpNorm (envelopeTrunc F M F) 2 μ).toReal / M) n t + γ * (M / √(n : ℝ))) <
      2 * empNetModulus μ f τ pr y} ≤ Real.exp (-t) + γ := by
    refine le_trans (measureReal_mono fun y hy => ?_)
      (measureReal_empNetModulus_gt_le_of_isVCType_of_moment hfm hFm hFi hfF hq hFq hmq0 hmq
        hn hγ hF0 hA hv hVC hδ hδ1 hnet ht)
    simp only [Set.mem_ofPred_eq] at hy ⊢
    linarith
  have hI0 : 0 ≤ polyPackingIntegralBound K' c' κ η :=
    polyPackingIntegralBound_nonneg K' c' κ η.coe_nonneg
  have hρ₂ := measureReal_netModulus_gt_le_of_isGaussianProcess hG hsg hη hnet' hσ
    (ae_of_all _ hbdd) hI0 (coveringIntegral_le_of_packingNumber_le hK' hc' hη hηκ hpack) hx
  have hr₁ : 0 ≤ 2 * (M * vcModulusDeviation A v δ
      ((eLpNorm (envelopeTrunc F M F) 2 μ).toReal / M) n t + γ * (M / √(n : ℝ))) := by
    have := vcModulusDeviation_nonneg A v hδ.le
      (div_nonneg (ENNReal.toReal_nonneg (a := eLpNorm (envelopeTrunc F M F) 2 μ)) hM.le) n ht
    positivity
  have hr₂ : 0 ≤ subGaussianConst.{u, v} * polyPackingIntegralBound K' c' κ η + x := by
    positivity
  exact measureReal_shiftedSup_mem_le hc hX hY hind hX3 hY3 h1 h2 hGm' hGlaw hD hD' hr₁ hr₂
    hρ₁ hρ₂ hβ hr B

/-- **Gaussian coupling of the supremum for VC-type classes with an envelope in `L^q`** (the
coupling form of `measureReal_shiftedSup_mem_le_of_isVCType_of_moment`; cf. [CCK14],
Corollary 2.2, and [CCK16], Theorem 2.1). Assume, in addition to its hypotheses, Strassen's
theorem on `ℝ` (`hS`, true by Strassen (1965), Theorem 11; see
`StrassenCoupling.StrassenTheorem`), a.e. measurability of `Z̃ = sup_s (c s + G s)`, and a
uniform random variable `U` on `(Sⁿ, μⁿ)` independent of `Z = sup_s (c s + 𝔾ₙ s)` (the
richness assumption of [CCK14], Lemma 4.1). Then there is a measurable `W` with the law of `Z̃`
and `P(|Z − W| > 2ε + r₁ + r₂ + 2r + 2β⁻¹ log p) ≤ K(β, r)/6 · n^{-3/2} M₃ + (e^{−t} + γ)`
`+ exp(−2x²/(π²σ²))`, with `r₁, r₂` as there. No full example is formalized. -/
theorem exists_shiftedSup_coupled_of_isVCType_of_moment (hS : StrassenTheorem ℝ)
    {T : Type v} [PseudoEMetricSpace T] [Countable T] {Ω' : Type u} [MeasurableSpace Ω']
    [IsProbabilityMeasure μ] {Q : Measure Ω'} [NeZero p] (hn : 0 < n)
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hF3 : MemLp F 3 μ) (hfF : ∀ t x, |f t x| ≤ F x) {q : ℝ} (hq : 1 ≤ q)
    (hFq : Integrable (fun x => |F x| ^ q) μ) {mq : ℝ} (hmq0 : 0 < mq)
    (hmq : ∫ x, |F x| ^ q ∂μ ≤ mq) {γ : ℝ} (hγ : 0 < γ)
    (hF0 : eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ ≠ 0)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (envelopeTrunc F (momentLevel n mq γ q) (f t) -
        envelopeTrunc F (momentLevel n mq γ q) (f (τ (pr t)))) 2 μ ≤
      ENNReal.ofReal δ * eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ)
    {Y : Fin n → (Fin n → S) → Fin p → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i y => (netEvalVec (Measure.pi fun _ : Fin n => μ)
      (fun i y => y i) f τ i y, Y i y)) (Measure.pi fun _ : Fin n => μ))
    (hY3 : ∀ i, Integrable (fun y => ‖Y i y‖ ^ 3) (Measure.pi fun _ : Fin n => μ))
    (h1 : ∀ i j, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j
        ∂(Measure.pi fun _ : Fin n => μ) = ∫ y, Y i y j ∂(Measure.pi fun _ : Fin n => μ))
    (h2 : ∀ i j k, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j *
        netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y k
          ∂(Measure.pi fun _ : Fin n => μ) =
        ∫ y, Y i y j * Y i y k ∂(Measure.pi fun _ : Fin n => μ))
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (Measure.pi fun _ : Fin n => μ).map (normSum Y))
    (hsg : IsSubGaussianProcess (fun t ω' => G ω' t) Q)
    {σ : ℝ} (hσ : ∀ t, Var[fun ω' => G ω' t - G ω' (τ (pr t)); Q] ≤ σ ^ 2)
    (hbdd : ∀ ω', BddAbove (range fun t => |G ω' t - G ω' (τ (pr t))|))
    {η : ℝ≥0} (hη : 0 < η) (hnet' : ∀ t, edist t (τ (pr t)) ≤ η) {K' c' κ : ℝ}
    (hK' : 0 ≤ K') (hc' : 0 ≤ c') (hηκ : (η : ℝ) ≤ κ)
    (hpack : ∀ u : ℝ, 0 < u → u ≤ κ →
      (packingNumber u.toNNReal (univ : Set T) : ℝ≥0∞) ≤ ENNReal.ofReal (K' * (κ / u) ^ c'))
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hZ' : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {U : (Fin n → S) → unitInterval} (hU : Measurable U)
    (hUlaw : (Measure.pi fun _ : Fin n => μ).map U = volume)
    (hZU : IndepFun (fun y => shiftedSup c (fun s =>
      centredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f s y)) U
        (Measure.pi fun _ : Fin n => μ)) :
    ∃ W : (Fin n → S) → ℝ, Measurable W ∧
      (Measure.pi fun _ : Fin n => μ).map W = Q.map (fun ω' => shiftedSup c (G ω')) ∧
      (Measure.pi fun _ : Fin n => μ).real {y |
          2 * ε + 2 * (momentLevel n mq γ q * vcModulusDeviation A v δ
              ((eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ).toReal /
                momentLevel n mq γ q) n t + γ * (momentLevel n mq γ q / √(n : ℝ)))
            + (subGaussianConst.{u, v} * polyPackingIntegralBound K' c' κ η + x)
            + (2 * r + 2 * (Real.log p / β))
          < |shiftedSup c (fun s => centredEmpProc (Measure.pi fun _ : Fin n => μ)
              (fun i y => y i) f s y) - W y|}
        ≤ smoothCost β r / 6 * ((√(n : ℝ))⁻¹ ^ 3
          * ∑ i, (∫ y, ‖netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y‖ ^ 3
              ∂(Measure.pi fun _ : Fin n => μ)
            + ∫ y, ‖Y i y‖ ^ 3 ∂(Measure.pi fun _ : Fin n => μ)))
        + (Real.exp (-t) + γ) + Real.exp (-(2 * x ^ 2 / (π ^ 2 * σ ^ 2))) := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have : Nonempty T := ⟨τ 0⟩
  have := hG.isProbabilityMeasure
  have hFi : Integrable F μ := hF3.integrable (by norm_num)
  set M := momentLevel n mq γ q with hMdef
  obtain ⟨hM, -, -⟩ := moment_truncation_bounds (μ := μ) hFm hq hFq hmq0 hmq hn hγ
  have hX : ∀ i, Measurable (netEvalVec Pn (fun i y => y i) f τ i) :=
    measurable_netEvalVec (fun i => measurable_pi_apply i) (fun j => hfm _)
  have hX3 : ∀ i, Integrable (fun y => ‖netEvalVec Pn (fun i y => y i) f τ i y‖ ^ 3) Pn :=
    fun i => integrable_norm_netEvalVec_pow_three hfm hF3 hfF τ i
  have hGm : ∀ t, AEMeasurable (fun ω' => G ω' t) Q := fun t => hG.aemeasurable t
  have hGm' : AEMeasurable (fun ω' j => G ω' (τ j)) Q :=
    AEMeasurable.of_eval fun j => hGm (τ j)
  have hD : ∀ y s, |centredEmpProc Pn (fun i y => y i) f s y -
      centredEmpProc Pn (fun i y => y i) f (τ (pr s)) y| ≤ 2 * empNetModulus μ f τ pr y :=
    fun y s => abs_centredEmpProc_sub_le_two_mul_empNetModulus_of_integrable hfm hFi hfF y s
  have hD' : ∀ ω' s, |G ω' s - G ω' (τ (pr s))| ≤ ⨆ s, |G ω' s - G ω' (τ (pr s))| :=
    fun ω' s => le_ciSup (hbdd ω') s
  have hρ₁ : Pn.real {y | 2 * (M * vcModulusDeviation A v δ
      ((eLpNorm (envelopeTrunc F M F) 2 μ).toReal / M) n t + γ * (M / √(n : ℝ))) <
      2 * empNetModulus μ f τ pr y} ≤ Real.exp (-t) + γ := by
    refine le_trans (measureReal_mono fun y hy => ?_)
      (measureReal_empNetModulus_gt_le_of_isVCType_of_moment hfm hFm hFi hfF hq hFq hmq0 hmq
        hn hγ hF0 hA hv hVC hδ hδ1 hnet ht)
    simp only [Set.mem_ofPred_eq] at hy ⊢
    linarith
  have hI0 : 0 ≤ polyPackingIntegralBound K' c' κ η :=
    polyPackingIntegralBound_nonneg K' c' κ η.coe_nonneg
  have hρ₂ := measureReal_netModulus_gt_le_of_isGaussianProcess hG hsg hη hnet' hσ
    (ae_of_all _ hbdd) hI0 (coveringIntegral_le_of_packingNumber_le hK' hc' hη hηκ hpack) hx
  have hr₁ : 0 ≤ 2 * (M * vcModulusDeviation A v δ
      ((eLpNorm (envelopeTrunc F M F) 2 μ).toReal / M) n t + γ * (M / √(n : ℝ))) := by
    have := vcModulusDeviation_nonneg A v hδ.le
      (div_nonneg (ENNReal.toReal_nonneg (a := eLpNorm (envelopeTrunc F M F) 2 μ)) hM.le) n ht
    positivity
  have hr₂ : 0 ≤ subGaussianConst.{u, v} * polyPackingIntegralBound K' c' κ η + x := by
    positivity
  have hZ : Measurable (fun y => shiftedSup c (fun s =>
      centredEmpProc Pn (fun i y => y i) f s y)) := by
    unfold shiftedSup centredEmpProc
    refine Measurable.iSup fun s => measurable_const.add (measurable_const.mul ?_)
    exact Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
      ((hfm s).comp (measurable_pi_apply i)).sub (measurable_const (a := ∫ y, f s (y i) ∂Pn))
  exact exists_shiftedSup_coupled_of_uniform hS hc hX hY hind hX3 hY3 h1 h2 hGm' hGlaw hD hD'
    hr₁ hr₂ hρ₁ hρ₂ hβ hr hZ hZ' hU hUlaw hZU

end Coupling2

/-! ### Non-vacuity -/

section Examples

open CCKModuli CCKConcentration

/-- A class with at most `k` elements is VC-type with constants `(k, 1)`, for any envelope:
its packing numbers are at most `k ≤ k/ε`. -/
lemma isVCType_of_encard_le {S : Type*} [MeasurableSpace S] {𝓕 : Set (S → ℝ)} {k : ℕ}
    (h : 𝓕.encard ≤ k) (F : S → ℝ) : IsVCType 𝓕 F k 1 := by
  intro n y _ ε hε0 hε1
  have hpack : lpPackingNumber 2 (empiricalMeasure y)
      ((ε * (eLpNorm F 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) 𝓕 ≤ k :=
    (iSup₂_le fun T hT => iSup_le fun _ => Set.encard_le_encard hT).trans h
  refine (ENat.toENNReal_le.2 hpack).trans ?_
  rw [Real.rpow_one, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hε0]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hε1

/-- `∫ x² dN(0, 1) = 1`. -/
lemma integral_sq_gaussianReal_zero_one : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_eq_sub (μ := gaussianReal 0 1) (X := fun x => x)
    (memLp_id_gaussianReal' 2 (by norm_num))
  rw [variance_fun_id_gaussianReal] at h
  simp only [Pi.pow_apply, integral_id_gaussianReal] at h
  simp only [NNReal.coe_one] at h
  linarith

/-- `∫ |x|^2 dN(0, 1) = 1` (real power; the envelope `|x|` in the moment hypotheses). -/
lemma integral_abs_rpow_two_gaussianReal : ∫ x, |(|x|)| ^ (2 : ℝ) ∂gaussianReal 0 1 = 1 := by
  simp only [abs_abs, Real.rpow_two, sq_abs]
  exact integral_sq_gaussianReal_zero_one

lemma integrable_abs_rpow_two_gaussianReal :
    Integrable (fun x : ℝ => |(|x|)| ^ (2 : ℝ)) (gaussianReal 0 1) := by
  simp only [abs_abs, Real.rpow_two, sq_abs]
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq

/-- **Non-vacuity of `measureReal_empProcNorm_gt_le_of_moment`**, with an unbounded envelope:
for the standard Gaussian law on `ℝ`, the class `{x ↦ x}` with envelope `|x|`, `σ = 1`, `q = 2`
and `m_q = 1` satisfies every hypothesis, giving for `n ≥ 1`, `γ, α > 0`, `t ≥ 0`
`Pⁿ(|𝔾ₙ id| > (1 + α) E |𝔾ₙ id| + √(2t) + ((2/α + 2/3) t + (3 + 2α) γ) (n/γ)^{1/2}/√n)`
`  ≤ e^{−t} + γ`, where `𝔾ₙ id = n^{-1/2} ∑ Xᵢ` is standard Gaussian. -/
theorem measureReal_empProcNorm_gt_le_example {n : ℕ} (hn : 0 < n) {γ α t : ℝ} (hγ : 0 < γ)
    (hα : 0 < α) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real {y |
        (1 + α) * (∫ y', empProcNorm (gaussianReal 0 1) (fun (_ : Unit) (x : ℝ) => x) y'
            ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) +
          1 * √(2 * t) + ((2 / α + 2 / 3) * t + (3 + 2 * α) * γ) *
            (momentLevel n 1 γ 2 / √(n : ℝ)) <
          empProcNorm (gaussianReal 0 1) (fun (_ : Unit) (x : ℝ) => x) y} ≤
      Real.exp (-t) + γ :=
  measureReal_empProcNorm_gt_le_of_moment (f := fun (_ : Unit) (x : ℝ) => x)
    (F := fun x : ℝ => |x|) (fun _ => measurable_id') continuous_abs.measurable
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).abs (fun _ _ => le_rfl)
    one_pos (fun _ => by rw [one_pow, integral_sq_gaussianReal_zero_one]) one_le_two
    integrable_abs_rpow_two_gaussianReal one_pos integral_abs_rpow_two_gaussianReal.le hn hγ
    hα ht

/-- The truncated envelope `|x| 1{|x| ≤ M}` is not `0` in `L²(N(0, 1))` for `M > 0`. -/
lemma eLpNorm_envelopeTrunc_abs_ne_zero {M : ℝ} (hM : 0 < M) :
    eLpNorm (envelopeTrunc (fun x : ℝ => |x|) M fun x => |x|) 2 (gaussianReal 0 1) ≠ 0 := by
  intro h0
  have hm : Measurable (envelopeTrunc (fun x : ℝ => |x|) M fun x => |x|) :=
    measurable_envelopeTrunc continuous_abs.measurable M continuous_abs.measurable
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h0
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ),
      envelopeTrunc (fun x : ℝ => |x|) M (fun x => |x|) x = 0 :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le h0
  rw [ae_iff] at h1
  have hsub : Ioo (0 : ℝ) M ⊆
      {x | ¬ envelopeTrunc (fun x : ℝ => |x|) M (fun x => |x|) x = 0} := by
    intro x hx
    have hxM : |x| ≤ M := by rw [abs_of_pos hx.1]; exact hx.2.le
    simp only [Set.mem_ofPred_eq, envelopeTrunc,
      indicator_of_mem (show x ∈ {x : ℝ | |x| ≤ M} from hxM)]
    exact (abs_pos.2 hx.1.ne').ne'
  have := measure_mono_null hsub h1
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at this
  linarith

/-- **Non-vacuity of `measureReal_empNetModulus_gt_le_of_isVCType_of_moment`**, with an
unbounded envelope and a nontrivial left side: for the standard Gaussian law on `ℝ`, the class
`{0, |x|}` indexed by `Bool` with envelope `|x|`, the one-point net `{0}`, `q = 2`, `m_q = 1`,
`δ = 1` and VC constants `(2, 1)` (`isVCType_of_encard_le`) satisfies every hypothesis. The
modulus is `|𝔾ₙ (|x|/2)|`, so the conclusion is the nontrivial tail bound
`Pⁿ(|𝔾ₙ (|x|/2)| > M · vcModulusDeviation 2 1 1 (‖F_M‖/M) n t + γ M/√n) ≤ e^{−t} + γ`,
`M = (n/γ)^{1/2}`. -/
theorem measureReal_empNetModulus_gt_le_of_moment_example {n : ℕ} (hn : 0 < n) {γ t : ℝ}
    (hγ : 0 < γ) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real {y |
        momentLevel n 1 γ 2 * vcModulusDeviation 2 1 1
            ((eLpNorm (envelopeTrunc (fun x : ℝ => |x|) (momentLevel n 1 γ 2) fun x => |x|) 2
              (gaussianReal 0 1)).toReal / momentLevel n 1 γ 2) n t +
          γ * (momentLevel n 1 γ 2 / √(n : ℝ)) <
        empNetModulus (gaussianReal 0 1) (fun (b : Bool) (x : ℝ) => if b then |x| else 0)
          (fun _ : Fin 1 => false) (fun _ => 0) y} ≤
      Real.exp (-t) + γ := by
  have hM := (moment_truncation_bounds (μ := gaussianReal 0 1) continuous_abs.measurable
    one_le_two integrable_abs_rpow_two_gaussianReal one_pos
    integral_abs_rpow_two_gaussianReal.le hn hγ).1
  have hfm : ∀ b : Bool, Measurable fun x : ℝ => if b then |x| else 0 := fun b => by
    cases b <;> simp [continuous_abs.measurable]
  have hfF : ∀ (b : Bool) (x : ℝ), |(fun (b : Bool) (x : ℝ) => if b then |x| else 0) b x| ≤
      |x| := fun b x => by cases b <;> simp
  have hVC : IsVCType (range fun (b : Bool) (x : ℝ) => if b then |x| else 0)
      (fun x : ℝ => |x|) ((2 : ℕ) : ℝ) 1 := by
    refine isVCType_of_encard_le ?_ _
    calc (range fun (b : Bool) (x : ℝ) => if b then |x| else 0).encard
        ≤ (Set.univ : Set Bool).encard := by
          rw [← Set.image_univ]; exact Set.encard_image_le _ _
      _ = 2 := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]; rfl
  have hnet : ∀ b : Bool, eLpNorm
      (envelopeTrunc (fun x : ℝ => |x|) (momentLevel n 1 γ 2)
          ((fun (b : Bool) (x : ℝ) => if b then |x| else 0) b) -
        envelopeTrunc (fun x : ℝ => |x|) (momentLevel n 1 γ 2)
          ((fun (b : Bool) (x : ℝ) => if b then |x| else 0) ((fun _ : Fin 1 => false)
            ((fun _ => (0 : Fin 1)) b)))) 2 (gaussianReal 0 1) ≤
      ENNReal.ofReal 1 * eLpNorm (envelopeTrunc (fun x : ℝ => |x|) (momentLevel n 1 γ 2)
        fun x => |x|) 2 (gaussianReal 0 1) := by
    have h0 : envelopeTrunc (fun x : ℝ => |x|) (momentLevel n 1 γ 2) (fun _ : ℝ => (0 : ℝ)) =
        0 := by
      funext x; simp [envelopeTrunc]
    intro b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, h0, sub_self, eLpNorm_zero]
      exact bot_le
    · simp only [↓reduceIte, Bool.false_eq_true, h0, sub_zero, ENNReal.ofReal_one, one_mul]
      exact le_rfl
  have h := measureReal_empNetModulus_gt_le_of_isVCType_of_moment (μ := gaussianReal 0 1)
    (f := fun (b : Bool) (x : ℝ) => if b then |x| else 0) (F := fun x : ℝ => |x|)
    (τ := fun _ : Fin 1 => false) (pr := fun _ => 0) hfm continuous_abs.measurable
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).abs.integrable one_le_two)
    hfF one_le_two integrable_abs_rpow_two_gaussianReal one_pos
    integral_abs_rpow_two_gaussianReal.le hn hγ (eLpNorm_envelopeTrunc_abs_ne_zero hM)
    (Nat.cast_nonneg _) zero_le_one hVC one_pos le_rfl hnet ht
  simpa using h

end Examples

end CCKUnboundedEnvelope
end EmpiricalProcess
