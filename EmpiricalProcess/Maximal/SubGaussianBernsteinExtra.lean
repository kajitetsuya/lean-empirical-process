/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.SubGaussian
import EmpiricalProcess.Maximal.Bernstein
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Variance

/-!
# Corollary 2.2.9 with `√(log D)`, and the remarks around Bernstein's inequality

van der Vaart and Wellner (2023), §2.2.3–2.2.4, pp. 152–153. This file completes
`EmpiricalProcess.Maximal.SubGaussian` (Corollary 2.2.9) and `EmpiricalProcess.Maximal.Bernstein`
(the text around Lemma 2.2.10).

## Main results

* `exists_lintegral_iSup_le_sqrtLog`: **Corollary 2.2.9**, first display, with `√(log D(ε, d))`,
  derived from the `log(1 + D)` form `exists_lintegral_iSup_le_of_isSubGaussianProcess`.
* `exists_subGaussian_modulus_and_sup_le`: both displays of Corollary 2.2.9 with one constant, the
  second being `E sup_t |X_t| ≤ E|X_{t₀}| + K ∫₀^∞ √(log D(ε, d)) dε`.
* `moment_condition_of_lintegral_exp`, `lintegral_exp_le_of_moment_condition`: the remark after
  Lemma 2.2.10 (pp. 152–153), the exponential-moment form of the moment condition and its
  converse with `M ↦ 2M`, `v ↦ 2v`.
* `moment_condition_of_ae_abs_le`, `moment_condition_of_identDistrib_memLp_top`: Example 2.2.11.
* `moment_condition_of_orliczNorm_psiExp_one_le`, `moment_condition_of_identDistrib_orliczNorm`:
  Example 2.2.12, with `two_mul_pow_div_factorial_le_exp_sub_one` (`e^x - 1 ≥ 2 x^m / m!`).
* `bernsteinExponent_le_sq_div`, `sq_div_le_two_mul_bernsteinExponent`,
  `measure_lt_abs_le_two_mul_max`: the sandwich `h(x) ≤ x²/(a + b x) ≤ 2 h(x)` of p. 153 and the
  split tail bound `2 (e^{-x²/(2a)} ∨ e^{-x/(2b)})`.
* `measure_lt_abs_le_of_bernsteinTail`: the inversion `P(|X| > √(2ay) + 2by) ≤ 2e^{-y}`;
  `measure_lt_abs_le_of_inverted`: its converse, with `a, b` replaced by `4√2 a, 4b`.

## Conventions and deviations

* Moments, expectations of suprema and the integrals over `ε` are lower Lebesgue integrals in
  `[0, ∞]`; `n` is the cardinality of a finite index type, and moment conditions are stated in the
  averaged form `n⁻¹ ∑ᵢ` used by `measure_lt_abs_sum_sub_integral_le`.
* `sqrtLogENN m = √(log m)` for finite `m` and `∞` at `m = ∞` (the library's encoding).
* In Examples 2.2.11 and 2.2.12 only the identical distribution of the `Yᵢ` (and mean zero in
  2.2.11, so that `E Y₁² = var Y₁`) is used; independence plays no role in the moment condition.
  The general forms take an a.s. bound `c` (any `c ≥ ‖Yᵢ‖_∞`) or a common bound `M` on the
  `ψ₁`-norms.
* For the inversion `a > 0, b ≥ 0`; for the sandwich `a, b > 0` (implicit in the book's paragraph;
  stated in Lemma 2.2.13).
* The proof of `e^x - 1 ≥ 2 x^m / m!` (the book's Problem 2.2.24) is the library's.
* Not formalized: the discussion on p. 152 of §2.2.4 before Lemma 2.2.10, the monotonicity and
  continuity of `h` and the formula for `h⁻¹` (the inversion is proved directly, by checking
  `y (a + b x) ≤ x²` at `x = √(2ay) + 2by`, rather than through `h⁻¹`), and the closing
  discussion before Lemma 2.2.13. The separate tail bounds on `x ≤ a/b` and `x > a/b` are not
  stated as lemmas; they follow at once from `bernsteinExponent_le_sq_div`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Nat

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section BernsteinRemarks

/-- `x^m / m! ≤ e^x - 1 - x` for `x ≥ 0` and `m ≥ 2`. -/
theorem pow_div_factorial_le_exp_sub_one_sub {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 2 ≤ m) :
    x ^ m / (m ! : ℝ) ≤ exp x - 1 - x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  exact le_hasSum (hasSum_exp_sub_one_sub x) k fun j _ => by positivity

/-- An average of terms each bounded by `a` is bounded by `a`. -/
theorem inv_card_mul_sum_le [Fintype ι] {f : ι → ℝ≥0∞} {a : ℝ≥0∞} (h : ∀ i, f i ≤ a) :
    (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, f i ≤ a := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  rw [ENNReal.inv_mul_le_iff (by simp) (by simp)]
  calc ∑ i, f i ≤ ∑ _i : ι, a := Finset.sum_le_sum fun i _ => h i
    _ = Fintype.card ι * a := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The exponential-moment form of the moment condition of Lemma 2.2.10 (p. 152): for `M > 0`,
`n⁻¹ ∑ᵢ E(e^{|Yᵢ|/M} - 1 - |Yᵢ|/M) ≤ v / (2 M²)` implies
`n⁻¹ ∑ᵢ E|Yᵢ|^m ≤ m! M^{m-2} v / 2` for every `m ≥ 2`, because `e^x - 1 - x ≥ x^m / m!`. -/
theorem moment_condition_of_lintegral_exp [Fintype ι] {Y : ι → Ω → ℝ} {M v : ℝ} (hM : 0 < M)
    (h : (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ENNReal.ofReal
        (exp (|Y i ω| / M) - 1 - |Y i ω| / M) ∂μ ≤ ENNReal.ofReal (v / (2 * M ^ 2)))
    (m : ℕ) (hm : 2 ≤ m) :
    (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ ≤
      ENNReal.ofReal (m ! * M ^ (m - 2) * v / 2) := by
  set c : ℝ := m ! * M ^ m with hcdef
  have hc : 0 ≤ c := by positivity
  have hpt : ∀ i ω, ‖Y i ω‖ₑ ^ m ≤ ENNReal.ofReal c *
      ENNReal.ofReal (exp (|Y i ω| / M) - 1 - |Y i ω| / M) := by
    intro i ω
    have h1 := pow_div_factorial_le_exp_sub_one_sub (div_nonneg (abs_nonneg (Y i ω)) hM.le) hm
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
    calc |Y i ω| ^ m ≤ (exp (|Y i ω| / M) - 1 - |Y i ω| / M) * (M ^ m * m !) := h1
      _ = _ := by rw [hcdef]; ring
  calc (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ
      ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal
          (exp (|Y i ω| / M) - 1 - |Y i ω| / M) ∂μ := by
        gcongr with i
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono (hpt i)
    _ = ENNReal.ofReal c * ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ENNReal.ofReal
          (exp (|Y i ω| / M) - 1 - |Y i ω| / M) ∂μ) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (v / (2 * M ^ 2)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hc]
        congr 1
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        rw [hcdef, Nat.add_sub_cancel]
        field_simp
        ring

/-- The converse in the remark after Lemma 2.2.10 (p. 153): the moment condition of the lemma
with constants `M > 0` and `v ≥ 0` implies its exponential-moment form with `M` replaced by
`2 M` and `v` by `2 v`:
`n⁻¹ ∑ᵢ E(e^{|Yᵢ|/(2M)} - 1 - |Yᵢ|/(2M)) ≤ 2 v / (2 (2 M)²)`. -/
theorem lintegral_exp_le_of_moment_condition [Fintype ι] {Y : ι → Ω → ℝ}
    (hY : ∀ i, AEMeasurable (Y i) μ) {M v : ℝ} (hM : 0 < M) (hv : 0 ≤ v)
    (hmom : ∀ m : ℕ, 2 ≤ m → (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ ≤
      ENNReal.ofReal (m ! * M ^ (m - 2) * v / 2)) :
    (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ENNReal.ofReal
        (exp (|Y i ω| / (2 * M)) - 1 - |Y i ω| / (2 * M)) ∂μ ≤
      ENNReal.ofReal (2 * v / (2 * (2 * M) ^ 2)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hn0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hmom' : ∀ m : ℕ, 2 ≤ m → ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ ≤
      ENNReal.ofReal (Fintype.card ι * (m ! * M ^ (m - 2) * v / 2)) := by
    intro m hm
    have h := hmom m hm
    rw [ENNReal.inv_mul_le_iff (by simp) (by simp)] at h
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hn0.le, ENNReal.ofReal_natCast]
  have hA := sum_lintegral_exp_sub_one_sub_le hY hM.le hv (l := 1 / (2 * M)) (by positivity)
    (by field_simp; norm_num) hmom'
  have heq : ∀ i ω, |Y i ω| / (2 * M) = 1 / (2 * M) * |Y i ω| := fun i ω => by ring
  simp_rw [heq]
  rw [ENNReal.inv_mul_le_iff (by simp) (by simp)]
  refine hA.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- `2 · 3^{m-2} ≤ m!` for `m ≥ 2` (Example 2.2.11, p. 153). -/
theorem two_mul_three_pow_le_factorial (m : ℕ) (hm : 2 ≤ m) : 2 * 3 ^ (m - 2) ≤ m ! := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Nat.factorial_succ, pow_succ]
    have := ih (by omega)
    nlinarith

/-- **Example 2.2.11** (p. 153), general form: if `|Yᵢ| ≤ c` almost surely for every `i` and
`n⁻¹ ∑ᵢ E Yᵢ² ≤ v`, then the moment condition of Lemma 2.2.10 holds with `M = c / 3`, by
`E|Yᵢ|^m ≤ c^{m-2} E Yᵢ²` and `m!/2 ≥ 3^{m-2}`. -/
theorem moment_condition_of_ae_abs_le [Fintype ι] {Y : ι → Ω → ℝ} {c v : ℝ} (hc : 0 ≤ c)
    (hv : 0 ≤ v) (hb : ∀ i, ∀ᵐ ω ∂μ, |Y i ω| ≤ c)
    (h2 : (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal v)
    (m : ℕ) (hm : 2 ≤ m) :
    (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ ≤
      ENNReal.ofReal (m ! * (c / 3) ^ (m - 2) * v / 2) := by
  have hpt : ∀ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ ≤
      ENNReal.ofReal (c ^ (m - 2)) * ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂μ := by
    intro i
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hb i] with ω hω
    have hle : ‖Y i ω‖ₑ ≤ ENNReal.ofReal c := by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hω
    calc ‖Y i ω‖ₑ ^ m = ‖Y i ω‖ₑ ^ (m - 2) * ‖Y i ω‖ₑ ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hm]
      _ ≤ ENNReal.ofReal c ^ (m - 2) * ‖Y i ω‖ₑ ^ 2 := by gcongr
      _ = _ := by rw [ENNReal.ofReal_pow hc]
  have h3 : (2 * 3 ^ (m - 2) : ℝ) ≤ m ! := by
    exact_mod_cast two_mul_three_pow_le_factorial m hm
  have h3' : 1 ≤ (m ! : ℝ) / (2 * 3 ^ (m - 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc _ ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ *
        ∑ i, ENNReal.ofReal (c ^ (m - 2)) * ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂μ := by
        gcongr with i; exact hpt i
    _ = ENNReal.ofReal (c ^ (m - 2)) *
        ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂μ) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ ENNReal.ofReal (c ^ (m - 2)) * ENNReal.ofReal v := by gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc c ^ (m - 2) * v = c ^ (m - 2) * v * 1 := (mul_one _).symm
          _ ≤ c ^ (m - 2) * v * ((m ! : ℝ) / (2 * 3 ^ (m - 2))) := by gcongr
          _ = _ := by rw [div_pow]; field_simp


/-- **Example 2.2.11** (p. 153). If `Y₁, …, Yₙ` are identically distributed with mean zero and
bounded range, the moment condition of Lemma 2.2.10 holds with `v = var Y₁` and
`M = ‖Y₁‖_∞ / 3`. Independence is not used. -/
theorem moment_condition_of_identDistrib_memLp_top [IsProbabilityMeasure μ] [Fintype ι]
    {Y : ι → Ω → ℝ} (i₀ : ι) (hid : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (hY : MemLp (Y i₀) ⊤ μ) (h0 : μ[Y i₀] = 0) (m : ℕ) (hm : 2 ≤ m) :
    (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ ≤
      ENNReal.ofReal (m ! * ((eLpNorm (Y i₀) ⊤ μ).toReal / 3) ^ (m - 2) *
        variance (Y i₀) μ / 2) := by
  set c := (eLpNorm (Y i₀) ⊤ μ).toReal with hcdef
  have hb₀ : ∀ᵐ ω ∂μ, |Y i₀ ω| ≤ c := by
    filter_upwards [ae_le_eLpNormEssSup (f := Y i₀) (μ := μ)] with ω hω
    have h1 := hω.trans eLpNormEssSup_le_eLpNorm_top
    rw [Real.eNorm_eq_ofReal_abs] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal hY.eLpNorm_ne_top).1 h1
  have hb : ∀ i, ∀ᵐ ω ∂μ, |Y i ω| ≤ c := fun i =>
    (hid i).symm.ae_snd (p := fun y => |y| ≤ c)
      (measurableSet_le continuous_abs.measurable measurable_const) hb₀
  have hE : ∀ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂μ = ENNReal.ofReal (variance (Y i₀) μ) := by
    intro i
    have h1 := ((hid i).comp (u := fun y : ℝ => ‖y‖ₑ ^ 2) (by fun_prop)).lintegral_eq
    simp only [Function.comp_def] at h1
    rw [h1, ofReal_variance (hY.mono_exponent le_top), evariance]
    simp [h0]
  exact moment_condition_of_ae_abs_le ENNReal.toReal_nonneg (variance_nonneg _ _) hb
    (inv_card_mul_sum_le fun i => (hE i).le) m hm

/-- `2 x^m / m! ≤ e^x - 1` for `x ≥ 0` and `m ≥ 2`, the inequality used in Example 2.2.12
(p. 153; the book refers to Problem 2.2.24). The proof here (the library's):
`e^x - 1 ≥ x^{m-1}/(m-1)! + x^m/m! + x^{m+1}/(m+1)!`, and the outer two terms add up to at least
the middle one. -/
theorem two_mul_pow_div_factorial_le_exp_sub_one {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 2 ≤ m) :
    2 * x ^ m / (m ! : ℝ) ≤ exp x - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h : HasSum (fun n : ℕ => x ^ n / (n ! : ℝ)) (exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have hs := sum_le_hasSum ({0, k + 1, k + 2, k + 3} : Finset ℕ) (fun n _ => by positivity) h
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by omega)] at hs
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hs
  set t := x ^ (k + 1) / ((k + 1)! : ℝ) with ht
  have hk1 : (0 : ℝ) < ((k + 1)! : ℝ) := by positivity
  have hb : x ^ (k + 2) / ((k + 2)! : ℝ) = t * (x / (k + 2)) := by
    rw [ht, show k + 2 = (k + 1) + 1 by ring, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring
  have hc : x ^ (k + 3) / ((k + 3)! : ℝ) = t * (x ^ 2 / ((k + 2) * (k + 3))) := by
    rw [ht, show k + 3 = (k + 1) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      pow_succ, pow_succ]
    push_cast
    field_simp
    ring
  have ht0 : 0 ≤ t := by positivity
  have hq : x / (k + 2) ≤ 1 + x ^ 2 / ((k + 2) * (k + 3)) := by
    have hk : (0 : ℝ) < (k + 2) * (k + 3) := by positivity
    rw [show x / (k + 2) = x * (k + 3) / ((k + 2) * (k + 3)) by field_simp,
      show 1 + x ^ 2 / ((k + 2) * (k + 3)) = ((k + 2) * (k + 3) + x ^ 2) / ((k + 2) * (k + 3))
        by field_simp]
    refine div_le_div_of_nonneg_right ?_ hk.le
    nlinarith [sq_nonneg (x - (k + 3) / 2)]
  rw [hb, hc] at hs
  rw [mul_div_assoc, hb]
  have := mul_le_mul_of_nonneg_left hq ht0
  nlinarith

/-- Moments under a finite `ψ₁`-norm (Example 2.2.12, p. 153): `E|Y|^m ≤ (m!/2) ‖Y‖_{ψ₁}^m` for
`m ≥ 2`, from `E ψ₁(|Y|/C) ≤ 1` for every `C > ‖Y‖_{ψ₁}` and `ψ₁(x) ≥ 2 x^m / m!`. -/
theorem lintegral_enorm_pow_le_orliczNorm_psiExp_one {Y : Ω → ℝ} {m : ℕ} (hm : 2 ≤ m) :
    ∫⁻ ω, ‖Y ω‖ₑ ^ m ∂μ ≤ ENNReal.ofReal (m ! / 2) * orliczNorm (psiExp 1) Y μ ^ m := by
  have hψ := isYoung_psiExp (le_refl (1 : ℝ))
  have hC : ∀ C : ℝ≥0, orliczNorm (psiExp 1) Y μ < C →
      ∫⁻ ω, ‖Y ω‖ₑ ^ m ∂μ ≤ ENNReal.ofReal (m ! / 2) * (C : ℝ≥0∞) ^ m := by
    intro C hC
    have hC0 : 0 < C := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hC)
    have hC0' : (0 : ℝ) < C := hC0
    have hadm := hψ.lintegral_le_one_of_lt (Y := fun ω => ‖Y ω‖ₑ) hC
    have hpt : ∀ ω, ‖Y ω‖ₑ ^ m ≤ ENNReal.ofReal (m ! / 2) * (C : ℝ≥0∞) ^ m *
        youngExt (psiExp 1) (‖Y ω‖ₑ / C) := by
      intro ω
      have hdiv : ‖Y ω‖ₑ / (C : ℝ≥0∞) = ENNReal.ofReal (|Y ω| / C) := by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_div_of_pos hC0', ENNReal.ofReal_coe_nnreal]
      rw [hdiv, youngExt_of_ne_top _ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
        psiExp, Real.rpow_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow hC0'.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := two_mul_pow_div_factorial_le_exp_sub_one
        (div_nonneg (abs_nonneg (Y ω)) hC0'.le) hm
      calc |Y ω| ^ m = m ! / 2 * (C : ℝ) ^ m * (2 * (|Y ω| / C) ^ m / m !) := by
            rw [div_pow]; field_simp
        _ ≤ m ! / 2 * (C : ℝ) ^ m * (exp (|Y ω| / C) - 1) := by gcongr
    calc ∫⁻ ω, ‖Y ω‖ₑ ^ m ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (m ! / 2) * (C : ℝ≥0∞) ^ m *
          youngExt (psiExp 1) (‖Y ω‖ₑ / C) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (m ! / 2) * (C : ℝ≥0∞) ^ m *
          ∫⁻ ω, youngExt (psiExp 1) (‖Y ω‖ₑ / C) ∂μ :=
          lintegral_const_mul' _ _
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))
      _ ≤ ENNReal.ofReal (m ! / 2) * (C : ℝ≥0∞) ^ m * 1 := by gcongr
      _ = _ := mul_one _
  have hm0 : ENNReal.ofReal (m ! / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rcases eq_or_ne (orliczNorm (psiExp 1) Y μ) ⊤ with hN | hN
  · rw [hN, ENNReal.top_pow (by omega), ENNReal.mul_top hm0]
    exact le_top
  obtain ⟨n, hn⟩ : ∃ n : ℝ≥0, (n : ℝ≥0∞) = orliczNorm (psiExp 1) Y μ :=
    ⟨_, ENNReal.coe_toNNReal hN⟩
  have ht : Filter.Tendsto (fun C : ℝ≥0 => ENNReal.ofReal (m ! / 2) * (C : ℝ≥0∞) ^ m)
      (nhdsWithin n (Ioi n)) (nhds (ENNReal.ofReal (m ! / 2) * (n : ℝ≥0∞) ^ m)) :=
    (((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      ((ENNReal.continuous_pow m).comp ENNReal.continuous_coe)).tendsto n).mono_left
      nhdsWithin_le_nhds
  rw [← hn]
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun C hC' =>
    hC C (by rw [← hn]; exact_mod_cast hC'))

/-- **Example 2.2.12** (p. 153), general form: if `‖Yᵢ‖_{ψ₁} ≤ M` for every `i`, the moment
condition of Lemma 2.2.10 holds with this `M` and `v = M²`. -/
theorem moment_condition_of_orliczNorm_psiExp_one_le [Fintype ι] {Y : ι → Ω → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hY : ∀ i, orliczNorm (psiExp 1) (Y i) μ ≤ ENNReal.ofReal M) (m : ℕ)
    (hm : 2 ≤ m) :
    (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ ≤
      ENNReal.ofReal (m ! * M ^ (m - 2) * M ^ 2 / 2) := by
  refine inv_card_mul_sum_le fun i => (lintegral_enorm_pow_le_orliczNorm_psiExp_one hm).trans ?_
  calc ENNReal.ofReal (m ! / 2) * orliczNorm (psiExp 1) (Y i) μ ^ m
      ≤ ENNReal.ofReal (m ! / 2) * ENNReal.ofReal M ^ m := by gcongr; exact hY i
    _ = _ := by
        rw [← ENNReal.ofReal_pow hM, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_assoc (m ! : ℝ), ← pow_add, Nat.sub_add_cancel hm]
        ring

/-- The Orlicz norm depends only on the distribution. -/
theorem orliczNorm_eq_of_identDistrib {ψ : ℝ → ℝ} (hψ : IsYoung ψ) {X Z : Ω → ℝ}
    (h : IdentDistrib X Z μ μ) : orliczNorm ψ X μ = orliczNorm ψ Z μ := by
  have key : ∀ C : ℝ≥0, ∫⁻ ω, youngExt ψ (‖X ω‖ₑ / C) ∂μ =
      ∫⁻ ω, youngExt ψ (‖Z ω‖ₑ / C) ∂μ := fun C =>
    (h.comp (u := fun y : ℝ => youngExt ψ (‖y‖ₑ / C))
      (hψ.measurable_youngExt.comp (measurable_eNorm.div_const _))).lintegral_eq
  simp only [orliczNorm, orliczNormENN, key]

/-- **Example 2.2.12** (p. 153). If `Y₁, …, Yₙ` are identically distributed with finite
`ψ₁`-norm, the moment condition of Lemma 2.2.10 holds with `v = ‖Y₁‖²_{ψ₁}` and
`M = ‖Y₁‖_{ψ₁}`. Independence and mean zero are not used. -/
theorem moment_condition_of_identDistrib_orliczNorm [Fintype ι] {Y : ι → Ω → ℝ} (i₀ : ι)
    (hid : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ) (hfin : orliczNorm (psiExp 1) (Y i₀) μ ≠ ⊤)
    (m : ℕ) (hm : 2 ≤ m) :
    (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ ≤
      ENNReal.ofReal (m ! * (orliczNorm (psiExp 1) (Y i₀) μ).toReal ^ (m - 2) *
        (orliczNorm (psiExp 1) (Y i₀) μ).toReal ^ 2 / 2) :=
  moment_condition_of_orliczNorm_psiExp_one_le ENNReal.toReal_nonneg (fun i => by
    rw [orliczNorm_eq_of_identDistrib (isYoung_psiExp le_rfl) (hid i),
      ENNReal.ofReal_toReal hfin]) m hm

end BernsteinRemarks

section MixedTail

/-- The function `h(x) = (x²/(2a)) 1{x ≤ a/b} + (x/(2b)) 1{x > a/b}` of p. 153. -/
noncomputable def bernsteinExponent (a b x : ℝ) : ℝ :=
  if x ≤ a / b then x ^ 2 / (2 * a) else x / (2 * b)

/-- `h(x) ≤ x² / (a + b x)` (p. 153). -/
theorem bernsteinExponent_le_sq_div {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    bernsteinExponent a b x ≤ x ^ 2 / (a + b * x) := by
  unfold bernsteinExponent
  split_ifs with h
  · have hbx : b * x ≤ a := by rw [le_div_iff₀ hb] at h; linarith
    exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
  · rw [not_le] at h
    have hbx : a < b * x := by rw [div_lt_iff₀ hb] at h; linarith
    have hx0 : 0 < x := lt_of_le_of_lt (by positivity) h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hbx hx0]

/-- `x² / (a + b x) ≤ 2 h(x)` (p. 153). -/
theorem sq_div_le_two_mul_bernsteinExponent {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) : x ^ 2 / (a + b * x) ≤ 2 * bernsteinExponent a b x := by
  unfold bernsteinExponent
  split_ifs with h
  · calc x ^ 2 / (a + b * x) ≤ x ^ 2 / a :=
          div_le_div_of_nonneg_left (sq_nonneg x) ha (by nlinarith)
      _ = 2 * (x ^ 2 / (2 * a)) := by field_simp
  · rw [not_le] at h
    have hx0 : 0 < x := lt_of_le_of_lt (by positivity) h
    calc x ^ 2 / (a + b * x) ≤ x ^ 2 / (b * x) :=
          div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
      _ = 2 * (x / (2 * b)) := by field_simp

/-- The split form of the Bernstein-type tail (p. 153): if
`P(|X| > x) ≤ 2 exp(-x² / (a + b x))`, then
`P(|X| > x) ≤ 2 (exp(-x²/(2a)) ∨ exp(-x/(2b)))`. -/
theorem measure_lt_abs_le_two_mul_max {X : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : ℝ} (hx : 0 ≤ x)
    (htail : μ {ω | x < |X ω|} ≤ ENNReal.ofReal (2 * exp (-(x ^ 2 / (a + b * x))))) :
    μ {ω | x < |X ω|} ≤
      ENNReal.ofReal (2 * max (exp (-(x ^ 2 / (2 * a)))) (exp (-(x / (2 * b))))) := by
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := bernsteinExponent_le_sq_div ha hb hx
  have h2 : exp (-bernsteinExponent a b x) ≤
      max (exp (-(x ^ 2 / (2 * a)))) (exp (-(x / (2 * b)))) := by
    unfold bernsteinExponent
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h3 : exp (-(x ^ 2 / (a + b * x))) ≤ exp (-bernsteinExponent a b x) :=
    exp_le_exp.2 (by linarith)
  linarith

/-- The inversion of the Bernstein-type tail (p. 153): if `P(|X| > x) ≤ 2 exp(-x² / (a + b x))`
for every `x > 0`, then `P(|X| > √(2 a y) + 2 b y) ≤ 2 e^{-y}` for every `y > 0`. -/
theorem measure_lt_abs_le_of_bernsteinTail {X : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (htail : ∀ x : ℝ, 0 < x →
      μ {ω | x < |X ω|} ≤ ENNReal.ofReal (2 * exp (-(x ^ 2 / (a + b * x)))))
    {y : ℝ} (hy : 0 < y) :
    μ {ω | √(2 * a * y) + 2 * b * y < |X ω|} ≤ ENNReal.ofReal (2 * exp (-y)) := by
  set s := √(2 * a * y) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 2 * a * y := Real.sq_sqrt (by positivity)
  set x := s + 2 * b * y with hxdef
  have hx : 0 < x := by positivity
  have hyx : y ≤ x ^ 2 / (a + b * x) := by
    rw [le_div_iff₀ (by positivity), hxdef]
    nlinarith [mul_nonneg (mul_nonneg hb hy.le) hs0.le, mul_nonneg hb hy.le]
  refine (htail x hx).trans (ENNReal.ofReal_le_ofReal ?_)
  have := exp_le_exp.2 (neg_le_neg hyx)
  linarith

/-- The converse of the inversion (p. 153): if `P(|X| > √(2 a y) + 2 b y) ≤ 2 e^{-y}` for every
`y > 0`, then `P(|X| > x) ≤ 2 exp(-x² / (4√2 a + 4 b x))` for every `x > 0`, the original bound
with `a` and `b` replaced by `4√2 a` and `4 b`. -/
theorem measure_lt_abs_le_of_inverted {X : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ y : ℝ, 0 < y →
      μ {ω | √(2 * a * y) + 2 * b * y < |X ω|} ≤ ENNReal.ofReal (2 * exp (-y)))
    {x : ℝ} (hx : 0 < x) :
    μ {ω | x < |X ω|} ≤ ENNReal.ofReal (2 * exp (-(x ^ 2 / (4 * √2 * a + 4 * b * x)))) := by
  have hr0 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hr2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set D := 4 * √2 * a + 4 * b * x with hD
  have hD0 : 0 < D := by positivity
  set y := x ^ 2 / D with hydef
  have hy : 0 < y := by positivity
  have hyD : y * D = x ^ 2 := by rw [hydef]; field_simp
  set u := x - 2 * b * y with hudef
  have huD : u * D = x * (4 * √2 * a + 2 * b * x) := by
    have : u * D = x * D - 2 * b * (y * D) := by rw [hudef]; ring
    rw [this, hyD, hD]; ring
  have hu0 : 0 ≤ u := by
    have : 0 ≤ u * D := by rw [huD]; positivity
    exact nonneg_of_mul_nonneg_left this hD0
  have hkey : 2 * a * D ≤ (4 * √2 * a + 2 * b * x) ^ 2 := by
    rw [hD]
    nlinarith [mul_nonneg ha.le (mul_nonneg hb hx.le), mul_nonneg hb hx.le, sq_nonneg (b * x),
      mul_nonneg (mul_nonneg ha.le ha.le) (sub_nonneg.2 hr2),
      mul_nonneg (mul_nonneg ha.le (mul_nonneg hb hx.le)) (sub_nonneg.2 hr0),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hu2 : 2 * a * y ≤ u ^ 2 := by
    have hD2 : 0 < D ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hD2
    calc 2 * a * y * D ^ 2 = x ^ 2 * (2 * a * D) := by rw [← hyD]; ring
      _ ≤ x ^ 2 * (4 * √2 * a + 2 * b * x) ^ 2 := by gcongr
      _ = u ^ 2 * D ^ 2 := by rw [← mul_pow, ← mul_pow, huD]
  have hle : √(2 * a * y) + 2 * b * y ≤ x := by
    have := (Real.sqrt_le_left hu0).2 hu2
    linarith
  refine (measure_mono fun ω hω => ?_).trans (h y hy)
  exact lt_of_le_of_lt hle hω

end MixedTail

section SubGaussianCorollary

open Metric

variable {T : Type*} [PseudoEMetricSpace T]

/-- `√(log m)` on `[0, ∞]`, with `√(log ∞) = ∞` (the library's encoding of the integrand of
Corollary 2.2.9; only its values at `m ≥ 1` matter there, `m = 0` occurring only for empty
`T`). -/
noncomputable def sqrtLogENN (m : ℝ≥0∞) : ℝ≥0∞ :=
  if m = ⊤ then ⊤ else ENNReal.ofReal (√(Real.log m.toReal))

/-- `ψ₂⁻¹(m) = √(log(1 + m)) ≤ √2 √(log m)` for `m ≥ 2` (proof of Corollary 2.2.9, p. 152). -/
theorem youngInv_psiExp_two_le_sqrtLogENN {m : ℝ≥0∞} (hm : 2 ≤ m) :
    youngInv (psiExp 2) m ≤ (NNReal.sqrt 2 : ℝ≥0∞) * sqrtLogENN m := by
  by_cases htop : m = ⊤
  · simp only [htop, sqrtLogENN, ↓reduceIte]
    rw [ENNReal.mul_top (by simp)]
    exact le_top
  simp only [sqrtLogENN, htop, ↓reduceIte]
  rw [youngInv_psiExp one_le_two htop, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (2 : ℝ) ≤ m.toReal := by
    have := ENNReal.toReal_mono htop hm
    simpa using this
  rw [← Real.sqrt_eq_rpow, Real.coe_sqrt, NNReal.coe_ofNat, ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  have h1 : Real.log (1 + m.toReal) ≤ Real.log (m.toReal ^ 2) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

theorem two_le_of_not_le_one {n : ℕ∞} (h : ¬ n ≤ 1) : 2 ≤ n := by
  induction n using ENat.recTopCoe with
  | top => exact le_top
  | coe k =>
    have : ¬ k ≤ 1 := fun hk => h (by exact_mod_cast hk)
    exact_mod_cast (by omega : 2 ≤ k)

/-- Two points at distance `> ε` form an `ε`-separated pair, so `D(ε, d) ≥ 2`. -/
theorem two_le_packingNumber_of_lt_edist {ε : ℝ≥0} {s t : T} (h : (ε : ℝ≥0∞) < edist s t) :
    2 ≤ packingNumber ε (univ : Set T) := by
  have hst : s ≠ t := by
    rintro rfl
    simp at h
  have hsep : IsSeparated (ε : ℝ≥0∞) ({s, t} : Set T) := by
    refine IsSeparated.singleton.insert fun y hy _ => ?_
    rw [mem_singleton_iff] at hy
    rw [hy]
    exact h
  calc (2 : ℕ∞) = ({s, t} : Set T).encard := (Set.encard_pair hst).symm
    _ ≤ _ := hsep.encard_le_packingNumber (subset_univ _)

theorem edist_le_of_packingNumber_le_one {ε : ℝ≥0} (h : packingNumber ε (univ : Set T) ≤ 1)
    (s t : T) : edist s t ≤ ε := by
  by_contra hlt
  have := (two_le_packingNumber_of_lt_edist (not_le.1 hlt)).trans h
  exact absurd this (by decide)

theorem ofReal_sqrt_log_two_le_sqrtLogENN {m : ℝ≥0∞} (hm : 2 ≤ m) :
    ENNReal.ofReal (√(Real.log 2)) ≤ sqrtLogENN m := by
  by_cases htop : m = ⊤
  · simp [htop, sqrtLogENN]
  simp only [sqrtLogENN, htop, ↓reduceIte]
  have h2 : (2 : ℝ) ≤ m.toReal := by
    have := ENNReal.toReal_mono htop hm
    simpa using this
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) h2))

/-- **Corollary 2.2.9**, first display (p. 152), in the book's final form: there is a universal
constant `K` such that for every separable sub-Gaussian process and every `δ > 0`,
`E sup_{d(s,t) ≤ δ} |X_s − X_t| ≤ K ∫₀^δ √(log D(ε, d)) dε`.

Derived from `exists_lintegral_iSup_le_of_isSubGaussianProcess` (the `log(1 + D)` form) as in the
book: `log(1 + m) ≤ 2 log m` for `m ≥ 2`, and `D(ε, d) ≥ 2` below `δ₀ = inf {ε : D(ε, d) ≤ 1}`.
Above `δ₀` all distances are at most `δ₀`, so the supremum does not change when `δ` is replaced by
`δ' = min(δ₀ + η, δ)`; the part of the covering integral over `[δ₀, δ']` is at most a constant times
`η`, and `η ↓ 0`. Here `δ₀` is the diameter of `T`. The book removes the `1` using
`D(ε, d) ≥ 2` for `ε` strictly below the diameter; for `δ` above the diameter the integrand
`√log(1 + D) = √log 2` has no `√log D` counterpart, so one first reduces `δ` to the diameter,
with a limit when the diameter is `0`. The book leaves this step implicit.
The left side is a lower integral; separability is assumed in the form used by Theorem 2.2.4. -/
theorem exists_lintegral_iSup_le_sqrtLog :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      IsSubGaussianProcess X μ → ∀ D : Set T, D.Countable →
      (∀ δ : ℝ≥0∞, (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) →
      ∀ δ : ℝ≥0, 0 < δ →
      ∫⁻ ω, ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ δ), ‖X s ω - X t ω‖ₑ ∂μ ≤
        K * ∫⁻ ε in Ioc (0 : ℝ) δ, sqrtLogENN (packingNumber ε.toNNReal (univ : Set T)) := by
  obtain ⟨K₁, hK₁⟩ := exists_lintegral_iSup_le_of_isSubGaussianProcess
  refine ⟨K₁ * NNReal.sqrt 2, fun {Ω} _ μ _ {T} _ X hX hsg D hD hsep δ hδ => ?_⟩
  set P : ℝ → ℕ∞ := fun ε => packingNumber ε.toNNReal (univ : Set T) with hP
  set J : ℝ≥0 → ℝ≥0∞ := fun η => ∫⁻ ε in Ioc (0 : ℝ) η, sqrtLogENN (P ε) with hJ
  set F : ℝ≥0 → ℝ≥0∞ := fun η =>
    ∫⁻ ω, ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ η), ‖X s ω - X t ω‖ₑ ∂μ with hF
  have hFK : ∀ η : ℝ≥0, 0 < η → F η ≤ K₁ * coveringIntegral (psiExp 2) (univ : Set T) η :=
    fun η hη => hK₁ μ X hX hsg D hD hsep η hη
  have hpt : ∀ ε : ℝ, 2 ≤ P ε →
      youngInv (psiExp 2) (P ε) ≤ (NNReal.sqrt 2 : ℝ≥0∞) * sqrtLogENN (P ε) :=
    fun ε h => youngInv_psiExp_two_le_sqrtLogENN (by exact_mod_cast h)
  change F δ ≤ ((K₁ * NNReal.sqrt 2 : ℝ≥0) : ℝ≥0∞) * J δ
  by_cases hB : ∃ ε₁ : ℝ≥0, ε₁ < δ ∧ packingNumber ε₁ (univ : Set T) ≤ 1
  swap
  · -- `D(ε, d) ≥ 2` for every `ε < δ`
    have hB' : ∀ ε₁ : ℝ≥0, ε₁ < δ → ¬ packingNumber ε₁ (univ : Set T) ≤ 1 :=
      fun ε₁ h1 h2 => hB ⟨ε₁, h1, h2⟩
    have hcov : coveringIntegral (psiExp 2) (univ : Set T) δ ≤
        (NNReal.sqrt 2 : ℝ≥0∞) * J δ := by
      simp only [coveringIntegral, hJ]
      rw [← setLIntegral_congr Ioo_ae_eq_Ioc, ← setLIntegral_congr Ioo_ae_eq_Ioc,
        ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun ε hε => hpt ε ?_
      exact two_le_of_not_le_one (hB' _ ((Real.toNNReal_lt_iff_lt_coe hε.1.le).2 hε.2))
    calc F δ ≤ K₁ * coveringIntegral (psiExp 2) (univ : Set T) δ := hFK δ hδ
      _ ≤ K₁ * ((NNReal.sqrt 2 : ℝ≥0∞) * J δ) := by gcongr
      _ = _ := by push_cast; ring
  obtain ⟨ε₁, hε₁δ, hε₁⟩ := hB
  set S : Set ℝ≥0 := {ε | packingNumber ε (univ : Set T) ≤ 1} with hS
  have hSne : S.Nonempty := ⟨ε₁, hε₁⟩
  set δ₀ : ℝ≥0 := sInf S with hδ₀def
  have hδ₀δ : δ₀ ≤ δ := (csInf_le (OrderBot.bddBelow S) hε₁).trans hε₁δ.le
  have hall : ∀ s t : T, edist s t ≤ δ₀ := by
    intro s t
    refine ENNReal_le_of_forall_coe_gt fun r hr => ?_
    have hr' : δ₀ < r := by exact_mod_cast hr
    obtain ⟨ε, hεS, hεr⟩ := exists_lt_of_csInf_lt hSne hr'
    exact (edist_le_of_packingNumber_le_one hεS s t).trans (by exact_mod_cast hεr.le)
  have hbelow : ∀ ε : ℝ≥0, ε < δ₀ → 2 ≤ packingNumber ε (univ : Set T) := fun ε hε =>
    two_le_of_not_le_one (show ε ∉ S from notMem_of_lt_csInf hε (OrderBot.bddBelow S))
  have habove : ∀ ε : ℝ≥0, δ₀ ≤ ε → packingNumber ε (univ : Set T) ≤ 1 := fun ε hε =>
    packingNumber_le_one_of_ediam_le
      (ediam_le fun s _ t _ => (hall s t).trans (by exact_mod_cast hε))
  set c : ℝ≥0∞ := youngInv (psiExp 2) 1 with hc
  have hcne : c ≠ ⊤ := ((isYoung_psiExp one_le_two).youngInv_lt_top ENNReal.one_ne_top).ne
  have key : ∀ η : ℝ≥0, 0 < η →
      F δ ≤ K₁ * ((NNReal.sqrt 2 : ℝ≥0∞) * J δ) + K₁ * c * η := by
    intro η hη
    set δ' : ℝ≥0 := min (δ₀ + η) δ with hδ'
    have hδ'pos : 0 < δ' := lt_min (add_pos_of_nonneg_of_pos zero_le hη) hδ
    have hδ₀δ' : δ₀ ≤ δ' := le_min le_self_add hδ₀δ
    have hFeq : F δ = F δ' := by
      simp only [hF]
      refine lintegral_congr fun ω => iSup_congr fun s => iSup_congr fun t => ?_
      have h1 : edist s t ≤ δ := (hall s t).trans (by exact_mod_cast hδ₀δ)
      have h2 : edist s t ≤ δ' := (hall s t).trans (by exact_mod_cast hδ₀δ')
      rw [iSup_pos h1, iSup_pos h2]
    have hcov : coveringIntegral (psiExp 2) (univ : Set T) δ' ≤
        (NNReal.sqrt 2 : ℝ≥0∞) * J δ + c * η := by
      simp only [coveringIntegral]
      calc ∫⁻ ε in Ioc (0 : ℝ) δ', youngInv (psiExp 2) (packingNumber ε.toNNReal univ)
          ≤ ∫⁻ ε in Ioc (0 : ℝ) δ', ((NNReal.sqrt 2 : ℝ≥0∞) * sqrtLogENN (P ε) +
              (Icc (δ₀ : ℝ) (δ₀ + η)).indicator (fun _ => c) ε) := by
            refine setLIntegral_mono' measurableSet_Ioc fun ε hε => ?_
            rcases lt_or_ge ε δ₀ with hlt | hge
            · exact (hpt ε (hbelow _ ((Real.toNNReal_lt_iff_lt_coe hε.1.le).2 hlt))).trans
                le_self_add
            · have hmem : ε ∈ Icc (δ₀ : ℝ) (δ₀ + η) :=
                ⟨hge, hε.2.trans (by exact_mod_cast min_le_left _ _)⟩
              rw [indicator_of_mem hmem]
              refine le_add_left (youngInv_mono _ ?_)
              have := habove _ ((Real.le_toNNReal_iff_coe_le hε.1.le).2 hge)
              exact_mod_cast this
        _ = (NNReal.sqrt 2 : ℝ≥0∞) * (∫⁻ ε in Ioc (0 : ℝ) δ', sqrtLogENN (P ε)) +
              ∫⁻ ε in Ioc (0 : ℝ) δ', (Icc (δ₀ : ℝ) (δ₀ + η)).indicator (fun _ => c) ε := by
            rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Icc),
              lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        _ ≤ (NNReal.sqrt 2 : ℝ≥0∞) * J δ + c * η := by
            gcongr
            · exact lintegral_mono_set (Ioc_subset_Ioc_right (by exact_mod_cast min_le_right _ _))
            · calc _ ≤ ∫⁻ ε, (Icc (δ₀ : ℝ) (δ₀ + η)).indicator (fun _ => c) ε :=
                    setLIntegral_le_lintegral _ _
                _ = c * volume (Icc (δ₀ : ℝ) (δ₀ + η)) :=
                    lintegral_indicator_const measurableSet_Icc c
                _ = c * η := by
                    rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_coe_nnreal]
    calc F δ = F δ' := hFeq
      _ ≤ K₁ * coveringIntegral (psiExp 2) (univ : Set T) δ' := hFK δ' hδ'pos
      _ ≤ K₁ * ((NNReal.sqrt 2 : ℝ≥0∞) * J δ + c * η) := by gcongr
      _ = _ := by ring
  -- let `η ↓ 0`
  have hKc : (K₁ : ℝ≥0∞) * c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hcne
  set C : ℝ≥0 := ((K₁ : ℝ≥0∞) * c).toNNReal with hCdef
  have hC : (K₁ : ℝ≥0∞) * c = C := (ENNReal.coe_toNNReal hKc).symm
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hη : 0 < ε / (C + 1) := div_pos hε (by positivity)
  have hCη : (C : ℝ≥0∞) * ((ε / (C + 1) : ℝ≥0) : ℝ≥0∞) ≤ ε := by
    rw [← ENNReal.coe_mul]
    refine ENNReal.coe_le_coe.2 ?_
    calc C * (ε / (C + 1)) ≤ (C + 1) * (ε / (C + 1)) := by gcongr; exact le_self_add
      _ = ε := by field_simp
  refine (key _ hη).trans ?_
  rw [hC]
  calc (K₁ : ℝ≥0∞) * ((NNReal.sqrt 2 : ℝ≥0∞) * J δ) + (C : ℝ≥0∞) * ((ε / (C + 1) : ℝ≥0) : ℝ≥0∞)
      ≤ (K₁ : ℝ≥0∞) * ((NNReal.sqrt 2 : ℝ≥0∞) * J δ) + ε := by gcongr
    _ = _ := by push_cast; ring

/-- **Corollary 2.2.9** (p. 152), both displays with one universal constant `K`: for every
separable sub-Gaussian process,
`E sup_{d(s,t) ≤ δ} |X_s − X_t| ≤ K ∫₀^δ √(log D(ε, d)) dε` for every `δ > 0`, and
`E sup_t |X_t| ≤ E|X_{t₀}| + K ∫₀^∞ √(log D(ε, d)) dε` for every `t₀`.

The second display follows from the first with `δ` above the diameter, through
`|X_t| ≤ |X_{t₀}| + |X_t − X_{t₀}|`; when the diameter is infinite, `D(ε, d) ≥ 2` for every `ε`
and the right side is infinite. Both expectations are lower integrals. -/
theorem exists_subGaussian_modulus_and_sup_le :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      IsSubGaussianProcess X μ → ∀ D : Set T, D.Countable →
      (∀ δ : ℝ≥0∞, (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) →
      (∀ δ : ℝ≥0, 0 < δ →
        ∫⁻ ω, ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ δ), ‖X s ω - X t ω‖ₑ ∂μ ≤
          K * ∫⁻ ε in Ioc (0 : ℝ) δ, sqrtLogENN (packingNumber ε.toNNReal (univ : Set T))) ∧
      ∀ t₀ : T, ∫⁻ ω, ⨆ t, ‖X t ω‖ₑ ∂μ ≤ ∫⁻ ω, ‖X t₀ ω‖ₑ ∂μ +
        K * ∫⁻ ε in Ioi (0 : ℝ), sqrtLogENN (packingNumber ε.toNNReal (univ : Set T)) := by
  obtain ⟨K₁, hK₁⟩ := exists_lintegral_iSup_le_sqrtLog
  have hK : (K₁ : ℝ≥0∞) ≤ ((K₁ + 1 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast le_self_add
  refine ⟨K₁ + 1, fun {Ω} _ μ _ {T} _ X hX hsg D hD hsep => ⟨fun δ hδ => ?_, fun t₀ => ?_⟩⟩
  · exact (hK₁ μ X hX hsg D hD hsep δ hδ).trans (by gcongr)
  set I := ∫⁻ ε in Ioi (0 : ℝ), sqrtLogENN (packingNumber ε.toNNReal (univ : Set T)) with hI
  by_cases hbd : ∃ B : ℝ≥0, ∀ s t : T, edist s t ≤ B
  · obtain ⟨B, hB⟩ := hbd
    have hpt : ∀ ω, ⨆ t, ‖X t ω‖ₑ ≤ ‖X t₀ ω‖ₑ +
        ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ ((B + 1 : ℝ≥0) : ℝ≥0∞)), ‖X s ω - X t ω‖ₑ := by
      intro ω
      refine iSup_le fun t => ?_
      have h1 : ‖X t ω‖ₑ ≤ ‖X t₀ ω‖ₑ + ‖X t ω - X t₀ ω‖ₑ := by
        calc ‖X t ω‖ₑ = ‖X t₀ ω + (X t ω - X t₀ ω)‖ₑ := by congr 1; ring
          _ ≤ _ := eNorm_add_le _ _
      have h2 : edist t t₀ ≤ ((B + 1 : ℝ≥0) : ℝ≥0∞) :=
        (hB t t₀).trans (by exact_mod_cast le_self_add)
      exact h1.trans (add_le_add le_rfl
        (le_iSup_of_le t (le_iSup_of_le t₀ (le_iSup_of_le h2 le_rfl))))
    calc ∫⁻ ω, ⨆ t, ‖X t ω‖ₑ ∂μ ≤ ∫⁻ ω, (‖X t₀ ω‖ₑ +
          ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ ((B + 1 : ℝ≥0) : ℝ≥0∞)), ‖X s ω - X t ω‖ₑ) ∂μ :=
          lintegral_mono hpt
      _ = ∫⁻ ω, ‖X t₀ ω‖ₑ ∂μ + ∫⁻ ω,
          ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ ((B + 1 : ℝ≥0) : ℝ≥0∞)), ‖X s ω - X t ω‖ₑ ∂μ :=
          lintegral_add_left' (hX t₀).eNorm _
      _ ≤ ∫⁻ ω, ‖X t₀ ω‖ₑ ∂μ + K₁ * ∫⁻ ε in Ioc (0 : ℝ) (B + 1 : ℝ≥0),
          sqrtLogENN (packingNumber ε.toNNReal (univ : Set T)) := by
          gcongr
          exact hK₁ μ X hX hsg D hD hsep _ (by positivity)
      _ ≤ ∫⁻ ω, ‖X t₀ ω‖ₑ ∂μ + ((K₁ + 1 : ℝ≥0) : ℝ≥0∞) * I := by
          gcongr
          exact lintegral_mono_set Ioc_subset_Ioi_self
  · have hI : I = ⊤ := by
      refine eq_top_iff.2 ?_
      have h2 : ∀ ε ∈ Ioi (0 : ℝ), ENNReal.ofReal (√(Real.log 2)) ≤
          sqrtLogENN (packingNumber ε.toNNReal (univ : Set T)) := by
        intro ε _
        obtain ⟨s, t, hst⟩ : ∃ s t : T, (ε.toNNReal : ℝ≥0∞) < edist s t := by
          by_contra hne
          exact hbd ⟨ε.toNNReal, fun s t => not_lt.1 fun h => hne ⟨s, t, h⟩⟩
        exact ofReal_sqrt_log_two_le_sqrtLogENN
          (by exact_mod_cast two_le_packingNumber_of_lt_edist hst)
      have hpos : ENNReal.ofReal (√(Real.log 2)) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (Real.log_pos one_lt_two))).ne'
      calc (⊤ : ℝ≥0∞) = ∫⁻ ε in Ioi (0 : ℝ), ENNReal.ofReal (√(Real.log 2)) := by
            rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top hpos]
        _ ≤ I := setLIntegral_mono' measurableSet_Ioi h2
    rw [hI, ENNReal.mul_top (by simp), add_top]
    exact le_top


end SubGaussianCorollary

end EmpiricalProcess
