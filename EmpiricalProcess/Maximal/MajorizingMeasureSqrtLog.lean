/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.MajorizingMeasureGamma
import EmpiricalProcess.Maximal.MajorizingMeasureEquivalence

/-!
# Majorizing measures with the integrand `√(log(1/μ(B(t, ε))))`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.2.6,
pp. 165–166. The majorizing measure integral of Theorem 2.2.20 (p. 163) has the integrand
`ψ⁻¹(1/μ(B(t, ε)))`; for `ψ = ψ₂` this is `√(log(1 + 1/μ(B(t, ε))))`. The displays on p. 165 and
the continuity condition (2.2.22) of Proposition 2.2.21 use the integrand
`√(log(1/μ(B(t, ε))))` instead. This file shows that the two integrands give equivalent
functionals, so every statement about one transfers to the other.

For a measure `μ` on a pseudo-emetric space `(T, d)` with `μ(T) ≤ 1` write
`I_μ(t) = ∫₀^{D(t,T)} ψ₂⁻¹(1/μ(B(t, ε))) dε` (`majorizingIntegral (psiExp 2) μ t`) and
`J_μ(t) = ∫₀^{D(t,T)} √(log(1/μ(B(t, ε)))) dε` (`sqrtLogMajorizingIntegral μ t`), with
`D(t, T) = sup_s d(t, s)` and closed balls `B(t, ε)`.

## Main declarations

* `sqrtLogInv m = √(log(1/m))` on `[0, ∞]` (`∞` at `m = 0`, `0` for `m ≥ 1`), and
  `sqrtLogMajorizingIntegral μ t = J_μ(t)`.
* `sqrtLogInv_le_youngInv`, `youngInv_le_sqrtLogInv_add`: `√(log(1/m)) ≤ ψ₂⁻¹(1/m) ≤ √(log 2) +
  √(log(1/m))`.
* `ofReal_mul_edist_le_iSup_sqrtLogMajorizingIntegral`: the **two-ball bound**
  `(√(log 2)/2) d(s, t) ≤ sup_u J_μ(u)` for `μ(T) ≤ 1` (one of two disjoint balls around `s`
  and `t` has mass at most `1/2`).
* `iSup_majorizingIntegral_psiExp_two_le`: `sup_t I_μ(t) ≤ 3 sup_t J_μ(t)`, and
  `sqrtLogMajorizingIntegral_le_majorizingIntegral`: `J_μ ≤ I_μ`.
* `exists_gammaFunctional_two_le_iInf_sqrtLog`: **the converse of p. 165 for the `√log`
  integrand**, `γ₂(T, d) ≤ K inf_μ sup_t J_μ(t)`; with
  `iInf_sqrtLog_le_four_mul_gammaFunctional` (`inf_μ sup_t J_μ(t) ≤ 4 γ₂(T, d)`) the infimum of
  the `√log` majorizing integrals is equivalent to `γ₂(T, d)`.
* `tendsto_sqrtLog_iff_tendsto_youngInv`: the condition (2.2.22) of Proposition 2.2.21 holds for
  the `√log` integrand if and only if it holds for the `ψ₂⁻¹` integrand.
* `GaussianContinuityMajorizingCriterion.ae_continuous_iff_sqrtLog`: Proposition 2.2.21 with the
  book's integrand `√(log(1/μ(B(t, ε))))`, from the library's form
  `GaussianContinuityMajorizingCriterion` (an explicit hypothesis, cited by the book).
* `iSup_sqrtLogMajorizingIntegral_unitInterval_pos`,
  `iSup_sqrtLogMajorizingIntegral_unitInterval_lt_top`: non-vacuity on `[0, 1]` with Lebesgue
  measure, `0 < sup_t J(t) < ∞`.

## Remarks

* The bound `ψ₂⁻¹(1/m) ≤ √(log 2) + √(log(1/m))` alone gives
  `I_μ(t) ≤ J_μ(t) + √(log 2) D(t, T)`, and the extra term is controlled by the two-ball bound,
  which gives `√(log 2) D(t, T) ≤ 2 sup_u J_μ(u)`. Only `μ(T) ≤ 1` and measurability of closed
  balls are used; `T` is any pseudo-emetric space with an opens-measurable σ-algebra.
* With the `√log` integrand the bound is stated through `sup_u J_μ(u)`, not pointwise: for the
  Dirac measure at `t₀`, `J(t₀) = 0` while `I(t₀) = √(log 2) D(t₀, T)`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal NNReal

/-! ### The function `√(log(1/m))` -/

/-- `√(log(1/m))` on `[0, ∞]`: `∞` at `m = 0`, and `0` for `m ≥ 1` (where `log(1/m) ≤ 0`). -/
noncomputable def sqrtLogInv (m : ℝ≥0∞) : ℝ≥0∞ :=
  if m = 0 then ⊤ else ENNReal.ofReal √(Real.log m⁻¹.toReal)

@[simp] theorem sqrtLogInv_zero : sqrtLogInv 0 = ⊤ := by simp [sqrtLogInv]

theorem sqrtLogInv_of_ne_zero {m : ℝ≥0∞} (hm : m ≠ 0) :
    sqrtLogInv m = ENNReal.ofReal √(Real.log m⁻¹.toReal) := by simp [sqrtLogInv, hm]

theorem sqrtLogInv_inv_two : sqrtLogInv 2⁻¹ = ENNReal.ofReal √(Real.log 2) := by
  rw [sqrtLogInv_of_ne_zero (by simp), inv_inv]
  simp

/-- `√(log x') ≤ √(log x)` for `0 ≤ x' ≤ x` (with `log 0 = 0`). -/
private theorem sqrt_log_le_sqrt_log {x x' : ℝ} (hx' : 0 ≤ x') (h : x' ≤ x) :
    √(Real.log x') ≤ √(Real.log x) := by
  rcases eq_or_lt_of_le hx' with h0 | hpos
  · rw [← h0, Real.log_zero, Real.sqrt_zero]
    exact Real.sqrt_nonneg _
  · exact Real.sqrt_le_sqrt (Real.log_le_log hpos h)

theorem sqrtLogInv_antitone : Antitone sqrtLogInv := by
  intro m m' h
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hm' : m' ≠ 0 := fun h0 => hm (le_antisymm (h0 ▸ h) bot_le)
  rw [sqrtLogInv_of_ne_zero hm, sqrtLogInv_of_ne_zero hm']
  refine ENNReal.ofReal_le_ofReal (sqrt_log_le_sqrt_log ENNReal.toReal_nonneg ?_)
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.2 hm) (ENNReal.inv_le_inv.2 h)

/-- `√(log(1/m)) ≤ ψ₂⁻¹(1/m) = √(log(1 + 1/m))`. -/
theorem sqrtLogInv_le_youngInv (m : ℝ≥0∞) : sqrtLogInv m ≤ youngInv (psiExp 2) m⁻¹ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [sqrtLogInv_of_ne_zero hm, youngInv_psiExp one_le_two (ENNReal.inv_ne_top.2 hm),
    ← Real.sqrt_eq_rpow]
  refine ENNReal.ofReal_le_ofReal (sqrt_log_le_sqrt_log ENNReal.toReal_nonneg ?_)
  linarith

/-- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
private theorem sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 : 0 ≤ √a * √b := by positivity
  nlinarith

/-- `ψ₂⁻¹(1/m) = √(log(1 + 1/m)) ≤ √(log 2) + √(log(1/m))`, for every `m ∈ [0, ∞]`. -/
theorem youngInv_le_sqrtLogInv_add (m : ℝ≥0∞) :
    youngInv (psiExp 2) m⁻¹ ≤ ENNReal.ofReal √(Real.log 2) + sqrtLogInv m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [sqrtLogInv_of_ne_zero hm, youngInv_psiExp one_le_two (ENNReal.inv_ne_top.2 hm),
    ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set x := m⁻¹.toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  rcases le_or_gt x 1 with hx1 | hx1
  · have : √(Real.log (1 + x)) ≤ √(Real.log 2) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by linarith))
    linarith [Real.sqrt_nonneg (Real.log x)]
  · have hl : Real.log (1 + x) ≤ Real.log 2 + Real.log x := by
      rw [← Real.log_mul two_ne_zero (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    calc √(Real.log (1 + x)) ≤ √(Real.log 2 + Real.log x) := Real.sqrt_le_sqrt hl
      _ ≤ √(Real.log 2) + √(Real.log x) :=
        sqrt_add_le_add_sqrt (Real.log_nonneg one_le_two) (Real.log_nonneg hx1.le)

/-! ### The `√log` majorizing integral -/

section Integral

variable {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T]

/-- The majorizing measure integral with the integrand of p. 165,
`∫₀^{D(t,T)} √(log(1/μ(B(t, ε)))) dε`, with closed balls `B(t, ε)`. -/
noncomputable def sqrtLogMajorizingIntegral (μ : Measure T) (t : T) : ℝ≥0∞ :=
  ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist t},
    sqrtLogInv (μ (closedEBall t (ENNReal.ofReal ε)))

/-- `J_μ ≤ I_μ`: the `√log` integral is at most the integral of Theorem 2.2.20 for `ψ₂`. -/
theorem sqrtLogMajorizingIntegral_le_majorizingIntegral (μ : Measure T) (t : T) :
    sqrtLogMajorizingIntegral μ t ≤ majorizingIntegral (psiExp 2) μ t :=
  setLIntegral_mono' (measurableSet_setOf_pos_ofReal_lt _) fun _ _ => sqrtLogInv_le_youngInv _

theorem measurable_sqrtLogInv_ball (μ : Measure T) (t : T) :
    Measurable fun ε : ℝ => sqrtLogInv (μ (closedEBall t (ENNReal.ofReal ε))) := by
  refine Antitone.measurable fun ε ε' h => sqrtLogInv_antitone (measure_mono ?_)
  exact closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal h)

/-- `I_μ(t) ≤ J_μ(t) + √(log 2) D(t, T)`. -/
theorem majorizingIntegral_psiExp_two_le_add (μ : Measure T) (t : T) :
    majorizingIntegral (psiExp 2) μ t ≤
      sqrtLogMajorizingIntegral μ t + ENNReal.ofReal √(Real.log 2) * eccDist t := by
  unfold majorizingIntegral sqrtLogMajorizingIntegral
  calc ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist t},
        youngInv (psiExp 2) (μ (closedEBall t (ENNReal.ofReal ε)))⁻¹
      ≤ ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist t},
        (ENNReal.ofReal √(Real.log 2) + sqrtLogInv (μ (closedEBall t (ENNReal.ofReal ε)))) :=
        setLIntegral_mono' (measurableSet_setOf_pos_ofReal_lt _) fun _ _ =>
          youngInv_le_sqrtLogInv_add _
    _ = _ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          volume_setOf_pos_ofReal_lt, add_comm]

/-- One half of the two-ball bound: if `B(u, r)` has mass at most `1/2` and `d(u, v) > 2r`, then
`√(log 2) r ≤ J_μ(u)`. -/
theorem ofReal_mul_le_sqrtLogMajorizingIntegral (μ : Measure T) {u v : T} {r : ℝ} (hr : 0 < r)
    (huv : ENNReal.ofReal (2 * r) < edist u v)
    (hball : μ (closedEBall u (ENNReal.ofReal r)) ≤ 2⁻¹) :
    ENNReal.ofReal (√(Real.log 2) * r) ≤ sqrtLogMajorizingIntegral μ u := by
  have hsub : Ioc 0 r ⊆ {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist u} := by
    rintro ε ⟨hε0, hεr⟩
    have hle : ENNReal.ofReal ε ≤ ENNReal.ofReal (2 * r) := ENNReal.ofReal_le_ofReal (by linarith)
    exact ⟨hε0, hle.trans_lt (huv.trans_le (edist_le_eccDist u v))⟩
  calc ENNReal.ofReal (√(Real.log 2) * r)
      = ∫⁻ _ in Ioc 0 r, ENNReal.ofReal √(Real.log 2) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
          ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ ≤ ∫⁻ ε in Ioc 0 r, sqrtLogInv (μ (closedEBall u (ENNReal.ofReal ε))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun ε hε => ?_
        rw [← sqrtLogInv_inv_two]
        refine sqrtLogInv_antitone ((measure_mono ?_).trans hball)
        exact closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal hε.2)
    _ ≤ sqrtLogMajorizingIntegral μ u := lintegral_mono_set hsub

variable [OpensMeasurableSpace T]

/-- The two-ball bound in the form used: for `μ(T) ≤ 1`, `0 < r` and `d(s, t) > 2r`,
`√(log 2) r ≤ sup_u J_μ(u)`. -/
theorem ofReal_mul_le_iSup_sqrtLogMajorizingIntegral {μ : Measure T} (hμ : μ univ ≤ 1)
    {s t : T} {r : ℝ} (hr : 0 < r) (hst : ENNReal.ofReal (2 * r) < edist s t) :
    ENNReal.ofReal (√(Real.log 2) * r) ≤ ⨆ u, sqrtLogMajorizingIntegral μ u := by
  have hdisj : Disjoint (closedEBall s (ENNReal.ofReal r)) (closedEBall t (ENNReal.ofReal r)) := by
    refine Set.disjoint_left.2 fun x hxs hxt => ?_
    have h1 : edist s t ≤ ENNReal.ofReal (2 * r) := by
      calc edist s t ≤ edist s x + edist x t := edist_triangle _ _ _
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
            gcongr
            · rw [edist_comm]; exact mem_closedEBall.1 hxs
            · exact mem_closedEBall.1 hxt
        _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr.le hr.le, two_mul]
    exact absurd hst (not_lt.2 h1)
  have hsum : μ (closedEBall s (ENNReal.ofReal r)) + μ (closedEBall t (ENNReal.ofReal r)) ≤ 1 := by
    rw [← measure_union hdisj isClosed_closedEBall.measurableSet]
    exact (measure_mono (subset_univ _)).trans hμ
  by_cases hs : μ (closedEBall s (ENNReal.ofReal r)) ≤ 2⁻¹
  · exact (ofReal_mul_le_sqrtLogMajorizingIntegral μ hr hst hs).trans (le_iSup _ s)
  · have ht : μ (closedEBall t (ENNReal.ofReal r)) ≤ 2⁻¹ := by
      by_contra ht
      have := ENNReal.add_lt_add (not_le.1 hs) (not_le.1 ht)
      rw [ENNReal.inv_two_add_inv_two] at this
      exact absurd (this.trans_le hsum) (lt_irrefl _)
    rw [edist_comm] at hst
    exact (ofReal_mul_le_sqrtLogMajorizingIntegral μ hr hst ht).trans (le_iSup _ t)

/-- **Two-ball bound**: for `μ(T) ≤ 1`, `(√(log 2)/2) d(s, t) ≤ sup_u J_μ(u)`. -/
theorem ofReal_mul_edist_le_iSup_sqrtLogMajorizingIntegral {μ : Measure T} (hμ : μ univ ≤ 1)
    (s t : T) :
    ENNReal.ofReal (√(Real.log 2) / 2) * edist s t ≤ ⨆ u, sqrtLogMajorizingIntegral μ u := by
  set M := ⨆ u, sqrtLogMajorizingIntegral μ u
  have hl : 0 < √(Real.log 2) := Real.sqrt_pos.2 (Real.log_pos one_lt_two)
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨y, hy0, hMy, hyc⟩ := ENNReal.lt_iff_exists_real_btwn.1 hcon
  have hypos : 0 < y := ENNReal.ofReal_pos.1 (lt_of_le_of_lt bot_le hMy)
  set r := y / √(Real.log 2) with hrdef
  have hr : 0 < r := div_pos hypos hl
  have hc0 : ENNReal.ofReal (√(Real.log 2) / 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have h2r : ENNReal.ofReal (2 * r) < edist s t := by
    have h2 : 2 * r = y / (√(Real.log 2) / 2) := by rw [hrdef]; field_simp
    rw [h2, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.div_lt_iff (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hyc
  have hkey := ofReal_mul_le_iSup_sqrtLogMajorizingIntegral hμ hr h2r
  have hyr : √(Real.log 2) * r = y := by rw [hrdef]; field_simp
  rw [hyr] at hkey
  exact absurd (hMy.trans_le hkey) (lt_irrefl _)

/-- `(√(log 2)/2) D(t, T) ≤ sup_u J_μ(u)` for `μ(T) ≤ 1`. -/
theorem ofReal_mul_eccDist_le_iSup_sqrtLogMajorizingIntegral {μ : Measure T} (hμ : μ univ ≤ 1)
    (t : T) :
    ENNReal.ofReal (√(Real.log 2) / 2) * eccDist t ≤ ⨆ u, sqrtLogMajorizingIntegral μ u := by
  rw [eccDist, ENNReal.mul_iSup]
  exact iSup_le fun s => ofReal_mul_edist_le_iSup_sqrtLogMajorizingIntegral hμ t s

/-- `I_μ(t) ≤ 3 sup_u J_μ(u)` for `μ(T) ≤ 1`. -/
theorem majorizingIntegral_psiExp_two_le_three_mul {μ : Measure T} (hμ : μ univ ≤ 1) (t : T) :
    majorizingIntegral (psiExp 2) μ t ≤ 3 * ⨆ u, sqrtLogMajorizingIntegral μ u := by
  set M := ⨆ u, sqrtLogMajorizingIntegral μ u
  have h2 : ENNReal.ofReal √(Real.log 2) = 2 * ENNReal.ofReal (√(Real.log 2) / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  calc majorizingIntegral (psiExp 2) μ t
      ≤ sqrtLogMajorizingIntegral μ t + ENNReal.ofReal √(Real.log 2) * eccDist t :=
        majorizingIntegral_psiExp_two_le_add μ t
    _ ≤ M + 2 * M := by
        rw [h2, mul_assoc]
        gcongr
        · exact le_iSup (fun u => sqrtLogMajorizingIntegral μ u) t
        · exact ofReal_mul_eccDist_le_iSup_sqrtLogMajorizingIntegral hμ t
    _ = 3 * M := by ring

/-- `sup_t I_μ(t) ≤ 3 sup_t J_μ(t)` for `μ(T) ≤ 1`: the supremum of the majorizing integrals of
Theorem 2.2.20 for `ψ₂` and the supremum of the `√log` integrals of p. 165 are equivalent
(the reverse inequality, pointwise, is `sqrtLogMajorizingIntegral_le_majorizingIntegral`). -/
theorem iSup_majorizingIntegral_psiExp_two_le {μ : Measure T} (hμ : μ univ ≤ 1) :
    ⨆ t, majorizingIntegral (psiExp 2) μ t ≤ 3 * ⨆ t, sqrtLogMajorizingIntegral μ t :=
  iSup_le fun t => majorizingIntegral_psiExp_two_le_three_mul hμ t

end Integral

/-! ### Equivalence with `γ₂` -/

/-- `inf_μ sup_t J_μ(t) ≤ 4 γ₂(T, d)` (p. 165, the direction from partitions to measures), for a
nonempty pseudo-emetric space with any σ-algebra. -/
theorem iInf_sqrtLog_le_four_mul_gammaFunctional {T : Type*} [PseudoEMetricSpace T]
    [MeasurableSpace T] [Nonempty T] :
    ⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ), ⨆ t, sqrtLogMajorizingIntegral μ t ≤
      4 * gammaFunctional T 2 :=
  le_trans (iInf₂_mono fun μ _ => iSup_mono fun t =>
    sqrtLogMajorizingIntegral_le_majorizingIntegral μ t)
    (iInf_iSup_majorizingIntegral_le_gammaFunctional one_le_two)

/-- **The converse of p. 165 for the `√log` integrand**: there is a universal constant `K` with
`γ₂(T, d) ≤ K inf_μ sup_t ∫₀^{D(t,T)} √(log(1/μ(B(t, ε)))) dε` for every nonempty pseudo-emetric
space with an opens-measurable σ-algebra, the infimum over probability measures. With
`iInf_sqrtLog_le_four_mul_gammaFunctional` the infimum of the `√log` majorizing integrals is
equivalent to `γ₂(T, d)` up to universal constants, which is the sentence of p. 165 for
`ψ₂(x) = exp(x²) − 1` read with the integrand of the displays on that page. The proof combines
`iSup_majorizingIntegral_psiExp_two_le` with Theorem 2.2.20 and Lemma 2.2.17
(`exists_gammaFunctional_le_iInf_majorizingIntegral`). -/
theorem exists_gammaFunctional_two_le_iInf_sqrtLog :
    ∃ K : ℝ≥0, ∀ {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T]
      [OpensMeasurableSpace T] [Nonempty T],
      gammaFunctional T 2 ≤
        K * ⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ), ⨆ t, sqrtLogMajorizingIntegral μ t := by
  obtain ⟨K, hK⟩ := exists_gammaFunctional_le_iInf_majorizingIntegral one_le_two
  refine ⟨3 * K, fun {T} _ _ _ _ => (hK (T := T)).trans ?_⟩
  have h : ⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ), ⨆ t, majorizingIntegral (psiExp 2) μ t
      ≤ 3 * ⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ), ⨆ t, sqrtLogMajorizingIntegral μ t := by
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
    refine le_iInf fun μ => ?_
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
    refine le_iInf fun hμ => (iInf₂_le μ hμ).trans ?_
    exact iSup_majorizingIntegral_psiExp_two_le (μ := μ) prob_le_one
  calc (K : ℝ≥0∞) * ⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ),
        ⨆ t, majorizingIntegral (psiExp 2) μ t
      ≤ K * (3 * ⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ),
        ⨆ t, sqrtLogMajorizingIntegral μ t) := by gcongr
    _ = ((3 * K : ℝ≥0) : ℝ≥0∞) * ⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ),
        ⨆ t, sqrtLogMajorizingIntegral μ t := by
        push_cast
        ring

/-! ### The continuity condition (2.2.22) -/

section Local

variable {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T]

/-- `∫₀^δ ψ₂⁻¹(1/μ(B(t, ε))) dε ≤ ∫₀^δ √(log(1/μ(B(t, ε)))) dε + √(log 2) δ`. -/
theorem setLIntegral_Ioo_youngInv_le_add (μ : Measure T) (t : T) (δ : ℝ) :
    ∫⁻ ε in Ioo 0 δ, youngInv (psiExp 2) (μ (closedEBall t (ENNReal.ofReal ε)))⁻¹ ≤
      (∫⁻ ε in Ioo 0 δ, sqrtLogInv (μ (closedEBall t (ENNReal.ofReal ε)))) +
        ENNReal.ofReal (√(Real.log 2) * δ) := by
  calc ∫⁻ ε in Ioo 0 δ, youngInv (psiExp 2) (μ (closedEBall t (ENNReal.ofReal ε)))⁻¹
      ≤ ∫⁻ ε in Ioo 0 δ,
        (ENNReal.ofReal √(Real.log 2) + sqrtLogInv (μ (closedEBall t (ENNReal.ofReal ε)))) :=
        setLIntegral_mono' measurableSet_Ioo fun _ _ => youngInv_le_sqrtLogInv_add _
    _ = _ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), add_comm]

/-- **The two forms of (2.2.22) agree**: `lim_{δ ↓ 0} sup_t ∫₀^δ √(log(1/μ(B(t, ε)))) dε = 0`
(the book's integrand in Proposition 2.2.21, p. 165) if and only if
`lim_{δ ↓ 0} sup_t ∫₀^δ ψ₂⁻¹(1/μ(B(t, ε))) dε = 0` (the form used in the library). Any measure
`μ` is allowed. -/
theorem tendsto_sqrtLog_iff_tendsto_youngInv (μ : Measure T) :
    Tendsto (fun δ : ℝ => ⨆ t, ∫⁻ ε in Ioo 0 δ,
        sqrtLogInv (μ (closedEBall t (ENNReal.ofReal ε)))) (𝓝[>] 0) (𝓝 0) ↔
      Tendsto (fun δ : ℝ => ⨆ t, ∫⁻ ε in Ioo 0 δ,
        youngInv (psiExp 2) (μ (closedEBall t (ENNReal.ofReal ε)))⁻¹) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro h
    have hlin : Tendsto (fun δ : ℝ => ENNReal.ofReal (√(Real.log 2) * δ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun δ : ℝ => √(Real.log 2) * δ) (𝓝[>] 0) (𝓝 (√(Real.log 2) * 0)) :=
        ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [mul_zero] at h0
      simpa using ENNReal.tendsto_ofReal h0
    have hsum := h.add hlin
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards with δ
    refine iSup_le fun t => (setLIntegral_Ioo_youngInv_le_add μ t δ).trans ?_
    gcongr
    exact le_iSup (fun t => ∫⁻ ε in Ioo 0 δ,
      sqrtLogInv (μ (closedEBall t (ENNReal.ofReal ε)))) t
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) fun δ => ?_
    exact iSup_mono fun t => lintegral_mono fun ε => sqrtLogInv_le_youngInv _

end Local

/-- **Proposition 2.2.21 with the book's integrand** (p. 165): given the library's form of the
proposition (`GaussianContinuityMajorizingCriterion`, an explicit hypothesis cited by the book
from Ledoux and Talagrand (1991), pp. 320–321, and Talagrand (2001), with the integrand
`ψ₂⁻¹(1/μ(B(t, ε)))`), a separable zero-mean Gaussian process with standard deviation semimetric
`σ_X` has almost all sample paths uniformly `σ_X`-continuous and bounded if and only if some
Borel probability measure `μ` satisfies (2.2.22) as printed,
`lim_{δ ↓ 0} sup_t ∫₀^δ √(log(1/μ(B(t, ε)))) dε = 0`. The conventions (Doob separability, closed
balls, probability space in `Type`, nonempty `T`) are those of
`GaussianContinuityMajorizingCriterion`. -/
theorem GaussianContinuityMajorizingCriterion.ae_continuous_iff_sqrtLog
    (hcrit : GaussianContinuityMajorizingCriterion) (T : Type) [PseudoMetricSpace T]
    [MeasurableSpace T] [BorelSpace T] [Nonempty T] (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : T → Ω → ℝ) (hX : IsGaussianProcess X P)
    (hmean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hdist : ∀ s t, dist s t = √(variance (fun ω => X s ω - X t ω) P))
    (hsep : ∃ D : Set T, D.Countable ∧ ∀ᵐ ω ∂P, ∀ t, ∃ u : ℕ → T, (∀ n, u n ∈ D) ∧
      Tendsto u atTop (𝓝 t) ∧ Tendsto (fun n => X (u n) ω) atTop (𝓝 (X t ω))) :
    (∀ᵐ ω ∂P, UniformContinuous (fun t => X t ω) ∧ BddAbove (range fun t => |X t ω|)) ↔
      ∃ μ : ProbabilityMeasure T, Tendsto (fun δ : ℝ => ⨆ t, ∫⁻ ε in Ioo 0 δ,
        sqrtLogInv ((μ : Measure T) (closedEBall t (ENNReal.ofReal ε)))) (𝓝[>] 0) (𝓝 0) :=
  (hcrit T Ω P X hX hmean hdist hsep).trans
    (exists_congr fun μ => (tendsto_sqrtLog_iff_tendsto_youngInv (μ : Measure T)).symm)

/-! ### Non-vacuity -/

/-- Non-vacuity: on `[0, 1]` with Lebesgue measure the `√log` majorizing integrals are bounded. -/
theorem iSup_sqrtLogMajorizingIntegral_unitInterval_lt_top :
    ⨆ t : unitInterval, sqrtLogMajorizingIntegral volume t < ⊤ :=
  lt_of_le_of_lt (iSup_mono fun t => sqrtLogMajorizingIntegral_le_majorizingIntegral volume t)
    (iSup_majorizingIntegral_unitInterval_lt_top one_le_two)

/-- Non-vacuity of the two-ball bound: on `[0, 1]` with Lebesgue measure,
`sup_t J(t) ≥ √(log 2)/2 > 0`. -/
theorem iSup_sqrtLogMajorizingIntegral_unitInterval_pos :
    0 < ⨆ t : unitInterval, sqrtLogMajorizingIntegral volume t := by
  have h := ofReal_mul_edist_le_iSup_sqrtLogMajorizingIntegral
    (μ := (volume : Measure unitInterval)) prob_le_one 0 1
  have h01 : edist (0 : unitInterval) 1 = 1 := by
    rw [Subtype.edist_eq, edist_dist, Real.dist_eq]
    simp
  rw [h01, mul_one] at h
  refine lt_of_lt_of_le ?_ h
  rw [ENNReal.ofReal_pos]
  have : 0 < √(Real.log 2) := Real.sqrt_pos.2 (Real.log_pos one_lt_two)
  positivity

end EmpiricalProcess
