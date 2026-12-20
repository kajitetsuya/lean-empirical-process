/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.Exponential
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bernstein's inequality and mixed sub-Gaussian-exponential maxima

van der Vaart and Wellner (2023), §2.2.4, pp. 152–154.

* Lemma 2.2.10 (Bernstein's inequality, p. 152). If `Y₁, …, Yₙ` are independent and
  `n⁻¹ ∑ᵢ E|Yᵢ|^m ≤ m! M^{m-2} v / 2` for every `m ≥ 2`, then for every `x > 0`,
  `P(|Y₁ - EY₁ + ⋯ + Yₙ - EYₙ| > x) ≤ 2 exp (-(1/2) x² / (n v + M x))`.
* Lemma 2.2.13 (pp. 153–154). If `P(|Xᵢ| > x) ≤ 2 exp (-x² / (a + b x))` for all `x > 0` and
  `i = 1, …, m`, then for a universal constant `K`,
  `‖maxᵢ |Xᵢ|‖_{ψ₁} ≤ K (√a √(log (1 + m)) + b log (1 + m))`, and
  `P(maxᵢ |Xᵢ| > K √(y a) √(log (1 + m)) + K y b log (1 + m)) ≤ 2 e^{-y}` for `y > 0`.

The book gives no proof of Lemma 2.2.10; it cites Bennett (1962, pp. 37–38), Shorack and Wellner
(1986, p. 855), and, in a slightly more general one-sided form, Boucheron, Lugosi and Massart
(2013, Corollary 2.11). The proof here is the
classical Chernoff argument: `log E e^{λ(Y - EY)} ≤ E(e^{λ|Y|} - 1 - λ|Y|)`, the moment
condition sums the series to `n v λ² / (2 (1 - λ M))`, and `λ = x / (n v + M x)`.

For Lemma 2.2.13 the proof here differs from the book's (which truncates at `a / b` and applies
Lemma 2.2.2): the tail bound for the maximum follows from the union bound with `K = 8`, and the
`ψ₁` bound follows from it by Lemma 2.2.1, with `K = 56`. Both constants are the library's.

The exponential-moment form of the moment condition and its converse (remark after
Lemma 2.2.10, pp. 152–153), Examples 2.2.11–2.2.12 (p. 153), and the inversion
`P(|X| > √(2ay) + 2by) ≤ 2e^{−y}` with its converse (p. 153) are in
`EmpiricalProcess.Maximal.SubGaussianBernsteinExtra`.

## Conventions

* The moments are lower Lebesgue integrals `∫⁻ ‖Yᵢ‖ₑ ^ m`, so the moment condition needs no
  integrability side condition; the means `μ[Yᵢ]` are Bochner integrals (the moment condition
  for `m = 2` makes each `Yᵢ` integrable).
* `n` is the cardinality of the finite index type; `M` and `v` are arbitrary real constants, as
  in the book. Because `ENNReal.ofReal` sends a negative right side to `0`, when `M ≤ 0` or
  `v ≤ 0` the condition (at `m = 2` or `m = 3`) forces `Yᵢ = 0` a.s.; in the book's real-valued
  form such a condition is unsatisfiable or forces the same, so the Lean statement is at least
  as strong. The right side's value when `n v + M x ≤ 0` is then irrelevant.
* The maximum of Lemma 2.2.13 is `⨆ i, |X i ω|` over a nonempty finite index type of
  cardinality `m`.

## Main results

* `measure_lt_abs_sum_sub_integral_le`: Lemma 2.2.10.
* `measureReal_le_sum_sub_integral_le_of_pos`: its one-sided form (for `M, v > 0`, `n ≥ 1`).
* `measure_lt_iSup_abs_le`: the tail bound of Lemma 2.2.13, for every `K ≥ 8`.
* `orliczNorm_psiExp_one_iSup_abs_le`: the `ψ₁` bound of Lemma 2.2.13 with `K = 56`.
* `exists_mixedTail_maximal`: Lemma 2.2.13 with one universal constant.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Real Finset
open scoped ENNReal NNReal Nat

section Pointwise

/-- `e^t - 1 - t ≤ e^{|t|} - 1 - |t|`. -/
theorem exp_sub_one_sub_le_abs (t : ℝ) : exp t - 1 - t ≤ exp |t| - 1 - |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht]
    have h := Real.sinh_le_self_iff.2 ht
    rw [Real.sinh_eq] at h
    linarith

theorem exp_sub_one_sub_nonneg (t : ℝ) : 0 ≤ exp t - 1 - t := by
  linarith [Real.add_one_le_exp t]

/-- The series `e^t - 1 - t = ∑_{k ≥ 0} t^{k+2} / (k+2)!`. -/
theorem hasSum_exp_sub_one_sub (t : ℝ) :
    HasSum (fun k : ℕ => t ^ (k + 2) / ((k + 2)! : ℝ)) (exp t - 1 - t) := by
  have h : HasSum (fun n : ℕ => t ^ n / (n ! : ℝ)) (exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have h2 := (hasSum_nat_add_iff' 2).2 h
  convert h2 using 1
  simp [Finset.sum_range_succ]
  ring

theorem ofReal_exp_sub_one_sub_eq_tsum {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (exp t - 1 - t) = ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 2) / ((k + 2)! : ℝ)) := by
  have h := hasSum_exp_sub_one_sub t
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h.summable]

end Pointwise

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section Bernstein

/-- `E(e^{λ|Y|} - 1 - λ|Y|) = ∑_{k ≥ 0} λ^{k+2} E|Y|^{k+2} / (k+2)!`, for `λ ≥ 0`. -/
theorem lintegral_exp_sub_one_sub_eq {Y : Ω → ℝ} (hY : AEMeasurable Y μ) {l : ℝ} (hl : 0 ≤ l) :
    ∫⁻ ω, ENNReal.ofReal (exp (l * |Y ω|) - 1 - l * |Y ω|) ∂μ =
      ∑' k : ℕ, ENNReal.ofReal (l ^ (k + 2) / ((k + 2)! : ℝ)) * ∫⁻ ω, ‖Y ω‖ₑ ^ (k + 2) ∂μ := by
  have hpt : ∀ ω, ENNReal.ofReal (exp (l * |Y ω|) - 1 - l * |Y ω|) =
      ∑' k : ℕ, ENNReal.ofReal (l ^ (k + 2) / ((k + 2)! : ℝ)) * ‖Y ω‖ₑ ^ (k + 2) := by
    intro ω
    rw [ofReal_exp_sub_one_sub_eq_tsum (mul_nonneg hl (abs_nonneg _))]
    congr 1
    ext k
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), mul_pow]
    ring_nf
  rw [lintegral_congr hpt, lintegral_tsum fun k => (hY.enorm.pow_const _).const_mul _]
  congr 1
  ext k
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Summing the moment condition of Lemma 2.2.10 (p. 152):
`∑ᵢ E(e^{λ|Yᵢ|} - 1 - λ|Yᵢ|) ≤ n v λ² / (2 (1 - λ M))` for `0 ≤ λ` and `λ M < 1`. -/
theorem sum_lintegral_exp_sub_one_sub_le [Fintype ι] {Y : ι → Ω → ℝ}
    (hY : ∀ i, AEMeasurable (Y i) μ) {M v l : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hlM : l * M < 1)
    (hmom : ∀ m : ℕ, 2 ≤ m → ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ ≤
      ENNReal.ofReal (Fintype.card ι * (m ! * M ^ (m - 2) * v / 2))) :
    ∑ i, ∫⁻ ω, ENNReal.ofReal (exp (l * |Y i ω|) - 1 - l * |Y i ω|) ∂μ ≤
      ENNReal.ofReal (Fintype.card ι * v * l ^ 2 / (2 * (1 - l * M))) := by
  have h1 : 0 < 1 - l * M := by linarith
  simp_rw [lintegral_exp_sub_one_sub_eq (hY _) hl]
  rw [← Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
  have hgeom : HasSum (fun k : ℕ => (Fintype.card ι : ℝ) * v * l ^ 2 / 2 * (l * M) ^ k)
      ((Fintype.card ι : ℝ) * v * l ^ 2 / (2 * (1 - l * M))) := by
    have := (hasSum_geometric_of_lt_one (mul_nonneg hl hM) hlM).mul_left
      ((Fintype.card ι : ℝ) * v * l ^ 2 / 2)
    convert this using 1
    field_simp
  rw [← hgeom.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom.summable]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← Finset.mul_sum]
  calc _ ≤ ENNReal.ofReal (l ^ (k + 2) / ((k + 2)! : ℝ)) *
        ENNReal.ofReal (Fintype.card ι * ((k + 2)! * M ^ (k + 2 - 2) * v / 2)) := by
        gcongr
        exact hmom _ (by omega)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), Nat.add_sub_cancel]
      congr 1
      field_simp
      ring

/-- A variable with a finite second moment is integrable. -/
theorem integrable_of_lintegral_enorm_sq_ne_top [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : AEMeasurable Y μ) (h : ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂μ ≠ ⊤) : Integrable Y μ := by
  refine ⟨hY.aestronglyMeasurable, ?_⟩
  have hle : ∫⁻ ω, ‖Y ω‖ₑ ∂μ ≤ ∫⁻ ω, (1 + ‖Y ω‖ₑ ^ 2) ∂μ := by
    refine lintegral_mono fun ω => ?_
    rcases le_total ‖Y ω‖ₑ 1 with h1 | h1
    · exact h1.trans le_self_add
    · exact (le_self_pow₀ h1 two_ne_zero).trans le_add_self
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one] at hle
  exact hle.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, h.lt_top⟩)

/-- The one-variable step of Lemma 2.2.10: for `λ ≥ 0`,
`E e^{λ(Y - EY)} ≤ exp E(e^{λ|Y|} - 1 - λ|Y|)`, together with the integrability of
`e^{λ(Y - EY)}`, provided the right side is finite. -/
theorem mgf_sub_integral_le [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    (hY1 : Integrable Y μ) {l : ℝ} (hl : 0 ≤ l)
    (hE : ∫⁻ ω, ENNReal.ofReal (exp (l * |Y ω|) - 1 - l * |Y ω|) ∂μ ≠ ⊤) :
    Integrable (fun ω => exp (l * (Y ω - μ[Y]))) μ ∧
    mgf (fun ω => Y ω - μ[Y]) μ l ≤
      exp (∫⁻ ω, ENNReal.ofReal (exp (l * |Y ω|) - 1 - l * |Y ω|) ∂μ).toReal := by
  set g : Ω → ℝ := fun ω => exp (l * |Y ω|) - 1 - l * |Y ω| with hg
  set c : ℝ := μ[Y] with hc
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => exp_sub_one_sub_nonneg _
  have hgm : AEStronglyMeasurable g μ := by
    have := hY
    exact (by fun_prop : AEMeasurable g μ).aestronglyMeasurable
  have hgi : Integrable g μ := by
    refine ⟨hgm, ?_⟩
    have : ∫⁻ ω, ‖g ω‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ :=
      lintegral_congr fun ω => Real.eNorm_of_nonneg (hg0 ω)
    rw [HasFiniteIntegral, this]
    exact hE.lt_top
  have hint_g : ∫ ω, g ω ∂μ = (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hgm
  have hpt : ∀ ω, exp (l * Y ω) ≤ g ω + 1 + l * Y ω := by
    intro ω
    have := exp_sub_one_sub_le_abs (l * Y ω)
    rw [abs_mul, abs_of_nonneg hl] at this
    simp only [hg]
    linarith
  have hbd : Integrable (fun ω => g ω + 1 + l * Y ω) μ :=
    (hgi.add (integrable_const 1)).add (hY1.const_mul l)
  have hexpY : Integrable (fun ω => exp (l * Y ω)) μ := by
    have := hY
    refine Integrable.mono' ((hgi.add (integrable_const 1)).add (hY1.abs.const_mul l))
      (by fun_prop : AEMeasurable (fun ω => exp (l * Y ω)) μ).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have h1 := hpt ω
    have h2 : l * Y ω ≤ l * |Y ω| := mul_le_mul_of_nonneg_left (le_abs_self _) hl
    simp only [Pi.add_apply]
    linarith
  have hle : ∫ ω, exp (l * Y ω) ∂μ ≤ ∫ ω, g ω ∂μ + 1 + l * c := by
    calc ∫ ω, exp (l * Y ω) ∂μ ≤ ∫ ω, (g ω + 1 + l * Y ω) ∂μ :=
          integral_mono hexpY hbd hpt
      _ = ∫ ω, g ω ∂μ + 1 + l * c := by
          have e1 : ∫ ω, (g ω + 1 + l * Y ω) ∂μ = ∫ ω, (g ω + 1) ∂μ + ∫ ω, l * Y ω ∂μ :=
            integral_add (hgi.add (integrable_const 1)) (hY1.const_mul l)
          have e2 : ∫ ω, (g ω + 1) ∂μ = ∫ ω, g ω ∂μ + ∫ _ω, (1 : ℝ) ∂μ :=
            integral_add hgi (integrable_const 1)
          rw [e1, e2, integral_const, integral_const_mul]
          simp [hc]
  have hfun : (fun ω => exp (l * (Y ω - c))) = fun ω => exp (-(l * c)) * exp (l * Y ω) := by
    funext ω
    rw [← Real.exp_add]
    ring_nf
  refine ⟨by rw [hfun]; exact hexpY.const_mul _, ?_⟩
  unfold mgf
  rw [hfun, integral_const_mul, ← hint_g]
  calc exp (-(l * c)) * ∫ ω, exp (l * Y ω) ∂μ
      ≤ exp (-(l * c)) * (∫ ω, g ω ∂μ + 1 + l * c) :=
        mul_le_mul_of_nonneg_left hle (exp_pos _).le
    _ ≤ exp (-(l * c)) * exp (∫ ω, g ω ∂μ + l * c) := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        linarith [Real.add_one_le_exp (∫ ω, g ω ∂μ + l * c)]
    _ = exp (∫ ω, g ω ∂μ) := by
        rw [← Real.exp_add]
        ring_nf

/-- A one-sided form of Bernstein's inequality (not stated in the book; cf. its reference to
Boucheron, Lugosi and Massart (2013), Cor. 2.11, under Lemma 2.2.10, p. 152), with the moment
condition multiplied through by `n` and `M, v > 0`, `n ≥ 1`:
`P(∑ᵢ (Yᵢ - EYᵢ) ≥ x) ≤ exp (-(1/2) x² / (n v + M x))`. -/
theorem measureReal_le_sum_sub_integral_le_of_pos [Fintype ι] [Nonempty ι] {Y : ι → Ω → ℝ}
    (hind : iIndepFun Y μ) (hY : ∀ i, AEMeasurable (Y i) μ) {M v : ℝ} (hM : 0 < M)
    (hv : 0 < v)
    (hmom : ∀ m : ℕ, 2 ≤ m → ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ ≤
      ENNReal.ofReal (Fintype.card ι * (m ! * M ^ (m - 2) * v / 2)))
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x ≤ ∑ i, (Y i ω - μ[Y i])} ≤
      exp (-(1 / 2) * (x ^ 2 / (Fintype.card ι * v + M * x))) := by
  have := hind.isProbabilityMeasure
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set D : ℝ := n * v + M * x with hD
  have hD0 : 0 < D := by positivity
  set l : ℝ := x / D with hldef
  have hl : 0 ≤ l := by positivity
  have hlM : l * M < 1 := by
    rw [hldef, div_mul_eq_mul_div, div_lt_one hD0]
    nlinarith [mul_pos hn0 hv]
  have hA := sum_lintegral_exp_sub_one_sub_le hY hM.le hv.le hl hlM hmom
  set E : ι → ℝ≥0∞ := fun i =>
    ∫⁻ ω, ENNReal.ofReal (exp (l * |Y i ω|) - 1 - l * |Y i ω|) ∂μ with hEdef
  have hEi : ∀ i, E i ≠ ⊤ := fun i =>
    ((Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_univ i)).trans hA).trans_lt
      ENNReal.ofReal_lt_top |>.ne
  have hY1 : ∀ i, Integrable (Y i) μ := fun i =>
    integrable_of_lintegral_enorm_sq_ne_top (hY i)
      (((Finset.single_le_sum (f := fun j => ∫⁻ ω, ‖Y j ω‖ₑ ^ 2 ∂μ)
        (fun j _ => zero_le) (Finset.mem_univ i)).trans (hmom 2 le_rfl)).trans_lt
        ENNReal.ofReal_lt_top |>.ne)
  have hZ := fun i => mgf_sub_integral_le (hY i) (hY1 i) hl (hEi i)
  set Z : ι → Ω → ℝ := fun i ω => Y i ω - μ[Y i] with hZdef
  have hindZ : iIndepFun Z μ :=
    hind.comp (fun i (y : ℝ) => y - ∫ ω, Y i ω ∂μ) (fun i => measurable_id.sub_const _)
  have hmgf : mgf (∑ i, Z i) μ l = ∏ i, mgf (Z i) μ l :=
    hindZ.mgf_sum₀ (fun i => (hY i).sub_const _) Finset.univ
  have hprod_pos : 0 < ∏ i, mgf (Z i) μ l :=
    Finset.prod_pos fun i _ => mgf_pos (hZ i).1
  have hint : Integrable (fun ω => exp (l * (∑ i, Z i) ω)) μ := by
    by_contra h
    rw [← hmgf, mgf_undef h] at hprod_pos
    exact lt_irrefl _ hprod_pos
  have hB : ∏ i, mgf (Z i) μ l ≤ exp (n * v * l ^ 2 / (2 * (1 - l * M))) := by
    calc ∏ i, mgf (Z i) μ l ≤ ∏ i, exp (E i).toReal :=
          Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => (hZ i).2
      _ = exp (∑ i, (E i).toReal) := (Real.exp_sum _ _).symm
      _ ≤ exp (n * v * l ^ 2 / (2 * (1 - l * M))) := by
          refine Real.exp_le_exp.2 ?_
          rw [← ENNReal.toReal_sum fun i _ => hEi i]
          exact ENNReal.toReal_le_of_le_ofReal (by
            have : 0 < 1 - l * M := by linarith
            positivity) hA
  have hch := measure_ge_le_exp_mul_mgf x hl hint
  have hset : {ω | x ≤ (∑ i, Z i) ω} = {ω | x ≤ ∑ i, (Y i ω - μ[Y i])} := by
    ext ω
    simp [hZdef, Finset.sum_apply]
  rw [hset] at hch
  refine hch.trans ?_
  rw [hmgf]
  calc exp (-l * x) * ∏ i, mgf (Z i) μ l
      ≤ exp (-l * x) * exp (n * v * l ^ 2 / (2 * (1 - l * M))) :=
        mul_le_mul_of_nonneg_left hB (exp_pos _).le
    _ = exp (-(1 / 2) * (x ^ 2 / D)) := by
        rw [← Real.exp_add]
        congr 1
        have h1 : 1 - l * M = n * v / D := by
          rw [hldef, hD]
          field_simp
          ring
        rw [h1, hldef]
        field_simp
        ring

/-- If the variables vanish almost surely, the centered sum exceeds no `x ≥ 0`. -/
theorem measure_lt_abs_sum_sub_integral_eq_zero [Fintype ι] {Y : ι → Ω → ℝ}
    (hY : ∀ i, AEMeasurable (Y i) μ) {m : ℕ} (hm : m ≠ 0)
    (h0 : ∀ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ = 0) {x : ℝ} (hx : 0 ≤ x) :
    μ {ω | x < |∑ i, (Y i ω - μ[Y i])|} = 0 := by
  have hae : ∀ i, Y i =ᵐ[μ] 0 := by
    intro i
    have := (lintegral_eq_zero_iff' ((hY i).enorm.pow_const m)).1 (h0 i)
    filter_upwards [this] with ω hω
    simpa [hm] using hω
  have hint : ∀ i, μ[Y i] = 0 := fun i => by rw [integral_congr_ae (hae i)]; simp
  have hall : ∀ᵐ ω ∂μ, ∀ i, Y i ω = 0 := ae_all_iff.2 hae
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hall)
  intro hall'
  simp only [mem_ofPred_eq, hint, hall', sub_zero, Finset.sum_const_zero, abs_zero] at hω
  linarith

/-- **Bernstein's inequality** (Lemma 2.2.10, p. 152). If `Y₁, …, Yₙ` are independent random
variables such that `n⁻¹ ∑ᵢ E|Yᵢ|^m ≤ m! M^{m-2} v / 2` for every `m ≥ 2`, for some constants
`M` and `v`, then for every `x > 0`,
`P(|Y₁ - EY₁ + ⋯ + Yₙ - EYₙ| > x) ≤ 2 exp (-(1/2) x² / (n v + M x))`.

Here `n` is the cardinality of the index type and the moments are lower Lebesgue integrals. -/
theorem measure_lt_abs_sum_sub_integral_le [Fintype ι] {Y : ι → Ω → ℝ} (hind : iIndepFun Y μ)
    (hY : ∀ i, AEMeasurable (Y i) μ) {M v : ℝ}
    (hmom : ∀ m : ℕ, 2 ≤ m → (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ ≤
      ENNReal.ofReal (m ! * M ^ (m - 2) * v / 2))
    {x : ℝ} (hx : 0 < x) :
    μ {ω | x < |∑ i, (Y i ω - μ[Y i])|} ≤
      ENNReal.ofReal (2 * exp (-(1 / 2) * (x ^ 2 / (Fintype.card ι * v + M * x)))) := by
  have := hind.isProbabilityMeasure
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : {ω | x < |∑ i, (Y i ω - μ[Y i])|} = ∅ := by
      ext ω
      simp [Finset.univ_eq_empty, hx.le.not_gt]
    rw [this, measure_empty]
    exact zero_le
  have hn0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hmom' : ∀ m : ℕ, 2 ≤ m → ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ ≤
      ENNReal.ofReal (Fintype.card ι * (m ! * M ^ (m - 2) * v / 2)) := by
    intro m hm
    have h := hmom m hm
    rw [ENNReal.inv_mul_le_iff (by simp) (by simp)] at h
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hn0.le, ENNReal.ofReal_natCast]
  by_cases hMv : 0 < M ∧ 0 < v
  · obtain ⟨hM, hv⟩ := hMv
    set S : Ω → ℝ := fun ω => ∑ i, (Y i ω - μ[Y i]) with hS
    have h1 := measureReal_le_sum_sub_integral_le_of_pos hind hY hM hv hmom' hx
    have hindn : iIndepFun (fun i ω => -Y i ω) μ :=
      hind.comp (fun _ y => -y) (fun _ => measurable_neg)
    have h2 := measureReal_le_sum_sub_integral_le_of_pos hindn (fun i => (hY i).neg) hM hv
      (by simpa only [enorm_neg] using hmom') hx
    have hneg : ∀ ω, ∑ i, (-Y i ω - μ[fun ω => -Y i ω]) = -S ω := by
      intro ω
      rw [hS, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_neg]
      ring
    simp_rw [hneg] at h2
    have hsub : {ω | x < |S ω|} ⊆ {ω | x ≤ S ω} ∪ {ω | x ≤ -S ω} := by
      intro ω hω
      rcases lt_abs.1 (show x < |S ω| from hω) with h | h
      · exact Or.inl (le_of_lt h)
      · exact Or.inr (le_of_lt h)
    have hreal : ∀ s : Set Ω, μ s = ENNReal.ofReal (μ.real s) := fun s =>
      (ENNReal.ofReal_toReal (measure_ne_top μ s)).symm
    calc μ {ω | x < |S ω|} ≤ μ ({ω | x ≤ S ω} ∪ {ω | x ≤ -S ω}) := measure_mono hsub
      _ ≤ μ {ω | x ≤ S ω} + μ {ω | x ≤ -S ω} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (exp (-(1 / 2) * (x ^ 2 / (Fintype.card ι * v + M * x)))) +
          ENNReal.ofReal (exp (-(1 / 2) * (x ^ 2 / (Fintype.card ι * v + M * x)))) := by
          rw [hreal, hreal]
          exact add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
      _ = _ := by
          rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, two_mul]
  · -- degenerate constants: the moment condition forces `Yᵢ = 0` almost surely
    have hzero : ∃ m : ℕ, 2 ≤ m ∧ ENNReal.ofReal (Fintype.card ι *
        (m ! * M ^ (m - 2) * v / 2)) = 0 := by
      rcases le_or_gt v 0 with hv | hv
      · refine ⟨2, le_rfl, ENNReal.ofReal_eq_zero.2 ?_⟩
        have : (2 ! : ℝ) * M ^ (2 - 2) * v / 2 = v := by simp
        rw [this]
        exact mul_nonpos_of_nonneg_of_nonpos hn0.le hv
      · have hM : M ≤ 0 := by
          by_contra hM
          exact hMv ⟨lt_of_not_ge hM, hv⟩
        refine ⟨3, by norm_num, ENNReal.ofReal_eq_zero.2 ?_⟩
        have : (3 ! : ℝ) * M ^ (3 - 2) * v / 2 = 3 * (M * v) := by
          simp [Nat.factorial]
          ring
        rw [this]
        refine mul_nonpos_of_nonneg_of_nonpos hn0.le ?_
        nlinarith
    obtain ⟨m, hm, hm0⟩ := hzero
    have h := hmom' m hm
    rw [hm0, nonpos_iff_eq_zero, Finset.sum_eq_zero_iff] at h
    rw [measure_lt_abs_sum_sub_integral_eq_zero hY (by omega)
      (fun i => h i (Finset.mem_univ i)) hx.le]
    exact zero_le

end Bernstein

section MixedTail

/-- An elementary estimate (the library's) used for the tail bound of Lemma 2.2.13: for
`u = K √(y a) √L + K y b L` with `K ≥ 1`, `u² / (a + b u) ≥ K y L / 2`. -/
theorem mul_div_two_le_sq_div {a b K y L : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 1 ≤ K)
    (hy : 0 ≤ y) (hL : 0 ≤ L) :
    K * y * L / 2 ≤ (K * √(y * a) * √L + K * y * b * L) ^ 2 /
      (a + b * (K * √(y * a) * √L + K * y * b * L)) := by
  set s : ℝ := K * √(y * a) * √L with hsdef
  set w : ℝ := K * y * b * L with hwdef
  have hK0 : 0 ≤ K := by linarith
  have hs : 0 ≤ s := by positivity
  have hw : 0 ≤ w := by positivity
  have hs2 : s ^ 2 = K * (K * y * L * a) := by
    rw [hsdef, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hL]
    ring
  have hyLa : 0 ≤ K * y * L * a := by positivity
  have hsq : K * y * L * a ≤ s ^ 2 := by
    rw [hs2]
    nlinarith
  have hden : 0 < a + b * (s + w) := by positivity
  rw [le_div_iff₀ hden]
  have : K * y * L / 2 * (a + b * (s + w)) = K * y * L * a / 2 + w * (s + w) / 2 := by
    rw [hwdef]
    ring
  rw [this]
  nlinarith [mul_nonneg hs hw]

/-- The tail bound of Lemma 2.2.13 (p. 154), for every `K ≥ 8`: if
`P(|Xᵢ| > x) ≤ 2 exp (-x² / (a + b x))` for all `x > 0` and `i = 1, …, m`, then for `y > 0`,
`P(maxᵢ |Xᵢ| > K √(y a) √(log (1 + m)) + K y b log (1 + m)) ≤ 2 e^{-y}`.
The variables are arbitrary (no independence, no measurability). -/
theorem measure_lt_iSup_abs_le [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (htail : ∀ i, ∀ x : ℝ, 0 < x →
      μ {ω | x < |X i ω|} ≤ ENNReal.ofReal (2 * exp (-(x ^ 2 / (a + b * x)))))
    {K : ℝ} (hK : 8 ≤ K) {y : ℝ} (hy : 0 < y) :
    μ {ω | K * √(y * a) * √(log (1 + Fintype.card ι)) +
        K * y * b * log (1 + Fintype.card ι) < ⨆ i, |X i ω|} ≤
      ENNReal.ofReal (2 * exp (-y)) := by
  set m : ℝ := (Fintype.card ι : ℝ) with hmdef
  have hm1 : 1 ≤ m := by rw [hmdef]; exact_mod_cast Fintype.card_pos
  set L : ℝ := log (1 + m) with hLdef
  have hlog2 := Real.log_two_gt_d9
  have hL2 : log 2 ≤ L := Real.log_le_log two_pos (by linarith)
  have hL : 1 / 2 < L := by linarith
  rcases le_or_gt y (log 2) with hy2 | hy2
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have : exp (-log 2) ≤ exp (-y) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg, Real.exp_log two_pos] at this
    linarith
  set u : ℝ := K * √(y * a) * √L + K * y * b * L with hudef
  have hu : 0 < u := by
    have : 0 < K * y * b * L := by
      have : 0 < K := by linarith
      positivity
    have : 0 ≤ K * √(y * a) * √L := by
      have : 0 ≤ K := by linarith
      positivity
    linarith
  have hsub : {ω | u < ⨆ i, |X i ω|} ⊆ ⋃ i, {ω | u < |X i ω|} := by
    intro ω hω
    obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (show u < ⨆ i, |X i ω| from hω)
    exact mem_iUnion.2 ⟨i, hi⟩
  have hq : y + log m ≤ u ^ 2 / (a + b * u) := by
    have h1 := mul_div_two_le_sq_div ha hb (by linarith : (1 : ℝ) ≤ K) hy.le
      (by linarith : (0 : ℝ) ≤ L)
    have h2 : log m ≤ L := Real.log_le_log (by linarith) (by linarith)
    have hyL : 0 ≤ y * L := by positivity
    have h3 : y + L ≤ K * y * L / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hK hyL,
        mul_pos (by linarith : (0 : ℝ) < y - 1 / 2) (by linarith : (0 : ℝ) < L - 1 / 2)]
    linarith
  calc μ {ω | u < ⨆ i, |X i ω|} ≤ μ (⋃ i, {ω | u < |X i ω|}) := measure_mono hsub
    _ ≤ ∑ i, μ {ω | u < |X i ω|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, ENNReal.ofReal (2 * exp (-(u ^ 2 / (a + b * u)))) :=
        Finset.sum_le_sum fun i _ => htail i u hu
    _ = ENNReal.ofReal (m * (2 * exp (-(u ^ 2 / (a + b * u))))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (2 * exp (-y)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hm0 : 0 < m := by linarith
        have : exp (-(u ^ 2 / (a + b * u))) ≤ exp (-(y + log m)) :=
          Real.exp_le_exp.2 (by linarith)
        have hexp : m * exp (-(y + log m)) = exp (-y) := by
          rw [neg_add, Real.exp_add, Real.exp_neg (log m), Real.exp_log hm0]
          field_simp
        nlinarith [exp_pos (-(u ^ 2 / (a + b * u)))]

/-- The `ψ₁` bound of Lemma 2.2.13 (p. 154), with the library's constant `K = 56`: if
`P(|Xᵢ| > x) ≤ 2 exp (-x² / (a + b x))` for all `x > 0` and `i = 1, …, m`, then
`‖maxᵢ |Xᵢ|‖_{ψ₁} ≤ 56 (√a √(log (1 + m)) + b log (1 + m))`. -/
theorem orliczNorm_psiExp_one_iSup_abs_le [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (htail : ∀ i, ∀ x : ℝ, 0 < x →
      μ {ω | x < |X i ω|} ≤ ENNReal.ofReal (2 * exp (-(x ^ 2 / (a + b * x))))) :
    orliczNorm (psiExp 1) (fun ω => ⨆ i, |X i ω|) μ ≤
      ENNReal.ofReal (56 * (√a * √(log (1 + Fintype.card ι)) +
        b * log (1 + Fintype.card ι))) := by
  set m : ℝ := (Fintype.card ι : ℝ) with hmdef
  have hm1 : 1 ≤ m := by rw [hmdef]; exact_mod_cast Fintype.card_pos
  set L : ℝ := log (1 + m) with hLdef
  have hL0 : 0 < L := Real.log_pos (by linarith)
  set C₀ : ℝ := √a * √L + b * L with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  set S : Ω → ℝ := fun ω => ⨆ i, |X i ω| with hSdef
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω =>
    (abs_nonneg (X (Classical.arbitrary ι) ω)).trans
      (le_ciSup (f := fun i => |X i ω|) (Finite.bddAbove_range _) (Classical.arbitrary ι))
  have hSm : AEMeasurable S μ :=
    AEMeasurable.iSup fun i => continuous_abs.measurable.comp_aemeasurable (hX i)
  have htail' : ∀ x : ℝ, 0 < x → μ {ω | x < |S ω|} ≤
      ENNReal.ofReal (6 * exp (-(1 / (8 * C₀)) * x ^ (1 : ℝ))) := by
    intro x hx
    simp_rw [abs_of_nonneg (hS0 _), Real.rpow_one]
    set t : ℝ := x / (8 * C₀) with htdef
    have ht : -(1 / (8 * C₀)) * x = -t := by rw [htdef]; ring
    rw [ht]
    rcases lt_or_ge t 1 with ht1 | ht1
    · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
      have h1 : exp (-1) ≤ exp (-t) := Real.exp_le_exp.2 (by linarith)
      have h2 : exp (-1) * exp 1 = 1 := by rw [← Real.exp_add]; simp
      have h3 := Real.exp_one_lt_d9
      nlinarith [exp_pos (-1)]
    · have hsub : {ω | x < S ω} ⊆ {ω | 8 * √(t * a) * √(log (1 + Fintype.card ι)) +
          8 * t * b * log (1 + Fintype.card ι) < ⨆ i, |X i ω|} := by
        intro ω hω
        refine lt_of_le_of_lt ?_ (show x < S ω from hω)
        have hsqt : √t ≤ t := by
          have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht1
          have h2 : √t * √t = t := Real.mul_self_sqrt (by linarith)
          nlinarith
        have hx8 : x = 8 * t * C₀ := by rw [htdef]; field_simp
        change 8 * √(t * a) * √L + 8 * t * b * L ≤ x
        rw [hx8, hC₀, Real.sqrt_mul (by linarith)]
        have : √t * √a * √L ≤ t * √a * √L := by gcongr
        linarith only [this]
      refine (measure_mono hsub).trans ((measure_lt_iSup_abs_le ha hb htail le_rfl
        (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_))
      nlinarith [exp_pos (-t)]
  refine (orliczNorm_psiExp_le_of_tail le_rfl (by norm_num) (by positivity) hSm htail').trans
    (le_of_eq (congrArg ENNReal.ofReal ?_))
  rw [div_one, Real.rpow_one]
  field_simp
  ring

/-- **Lemma 2.2.13** (pp. 153–154). There is a universal constant `K` such that, for arbitrary
random variables `X₁, …, Xₘ` with `P(|Xᵢ| > x) ≤ 2 exp (-x² / (a + b x))` for fixed `a, b > 0`
and all `x > 0`,
`‖max_{1 ≤ i ≤ m} |Xᵢ|‖_{ψ₁} ≤ K (√a √(log (1 + m)) + b log (1 + m))`, and, for `y > 0`,
`P(max_{1 ≤ i ≤ m} |Xᵢ| > K √(y a) √(log (1 + m)) + K y b log (1 + m)) ≤ 2 e^{-y}`.
The library's constant is `K = 56`. -/
theorem exists_mixedTail_maximal :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      [Fintype ι] [Nonempty ι] (X : ι → Ω → ℝ), (∀ i, AEMeasurable (X i) μ) →
      ∀ a b : ℝ, 0 < a → 0 < b →
      (∀ i, ∀ x : ℝ, 0 < x →
        μ {ω | x < |X i ω|} ≤ ENNReal.ofReal (2 * exp (-(x ^ 2 / (a + b * x))))) →
      orliczNorm (psiExp 1) (fun ω => ⨆ i, |X i ω|) μ ≤
        ENNReal.ofReal (K * (√a * √(log (1 + Fintype.card ι)) +
          b * log (1 + Fintype.card ι))) ∧
      ∀ y : ℝ, 0 < y →
        μ {ω | K * √(y * a) * √(log (1 + Fintype.card ι)) +
            K * y * b * log (1 + Fintype.card ι) < ⨆ i, |X i ω|} ≤
          ENNReal.ofReal (2 * exp (-y)) :=
  ⟨56, by norm_num, fun μ _ _ _ X hX a b ha hb htail =>
    ⟨orliczNorm_psiExp_one_iSup_abs_le hX ha hb htail, fun _ hy =>
      measure_lt_iSup_abs_le ha hb htail (by norm_num) hy⟩⟩

end MixedTail

end EmpiricalProcess
