/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SubWeibull.LassoGeneral

/-!
# The Lasso with polynomial-moment errors

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Theorem 4.6 (p. 1420) bounds the Lasso error when the covariates are marginally sub-Weibull of
order `α ≤ 2` and the errors have only `r ≥ 2` moments, `max_i ‖εᵢ‖_r ≤ K_ε`. Its proof
(Appendix E.4, pp. 1448–1450) truncates the errors as in the proof of Theorem 3.2, bounds the
truncated part by Theorem 3.4 (display (E.5)) and the remainder in expectation (display (E.6)),
which gives (E.7), and concludes by Lemma E.1.

## Main results

* `meas_exists_abs_avg_mul_ge_le_of_moment`: display (E.7) in the form the proof supports, for
  every `α > 0` and `r > 1`: with probability at least `1 - e · e^{-t} - 1 / L`,
  `‖n⁻¹ ∑ᵢ Xᵢ εᵢ‖_∞ < V₁ + L V₂` (`lassoTruncGradientBound`, `lassoTailRemainderBound`).
* `meas_exists_lasso_error_gt_le_of_moment`: **Theorem 4.6**, general form, with this library's
  constants.
* `LassoMomentGradientDeviationBound`, `not_lassoMomentGradientDeviationBound`: the printed (E.7),
  with arbitrary constants, does not follow from the hypotheses used to derive it (the sub-Weibull
  and moment bounds and (4.28)) for any `α > 1`; it is false without (4.30).
* Supporting bounds: `lintegral_abs_mul_le_of_moment` (Hölder with a sub-Weibull factor),
  `lintegral_trunc_rpow_le`, `meas_lt_abs_le_of_moment`, `lpNorm_iSup_abs_le` (moments of a
  finite maximum).

## Implementation notes

* The remainder is handled without the Hoffmann-Jørgensen inequality: the truncation level is
  the deterministic `C = 8 n ^ (1 / r) K_ε`, and `E max_j |n⁻¹ ∑ᵢ Sᵢ⁽²⁾(j)|` is bounded through
  Hölder's inequality with exponents `ℓ / (ℓ - 1)` and `ℓ = r / (r - 1) + log (np)`, which gives
  the same order `K K_ε n ^ (1 / r) (log (np)) ^ (1 / α) / n` as the paper's (E.6).
* For `α > 1` the proof of (E.5) uses Theorem 3.4 with exponent `1 / α` on `log (np)`, where
  Theorem 3.4 gives `1`. The counterexample of
  `EmpiricalProcess.SubWeibull.LassoGeneral` (with `r = 2α / (α - 1)`, `L = 2`) shows
  that the printed (E.7) does not follow from the hypotheses used to derive it: it is false
  without (4.30). Only (E.7) is refuted formally; in the example `|εᵢ| = 1 < C_{n,ε} = 8`, so the
  remainder `Sᵢ⁽²⁾` vanishes and (E.5) reduces to (E.7). The example violates (4.30), so neither
  (E.7) under the full hypotheses of Theorem 4.6 nor its final display for `α > 1` is settled
  here.
* In the proof of (E.5) the step `‖εᵢ‖₂ ≤ C_{n,ε} = 8 E max_i |εᵢ|` is not justified (for
  `εᵢ = M` with probability `δ` and `0` otherwise, `E max_i |εᵢ| ≤ n M δ < M √δ / 8` when
  `√δ < 1 / (8n)`); the final bound `32 n ^ (1 / r) B_α K K_ε` survives since
  `‖εᵢ‖₂ ≤ K_ε`. Here `|E Xᵢ(j) εᵢ|` is bounded directly (`lassoCrossMomentBound`).
* The paper's constants (`7√2`, `14√2`, `84√2`) for Theorem 4.6 are in
  `EmpiricalProcess.SubWeibull.LassoMomentConstants`. The paper-constant forms of (E.3) and
  Theorem 4.5 for `γ ≤ 1` are in `EmpiricalProcess.SubWeibull.VarianceSqrtSix`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory Matrix
open scoped ENNReal NNReal

section Bounds

/-- The truncation level `C = 8 n ^ (1 / r) K_ε` of the proof of Theorem 4.6. -/
noncomputable def lassoTruncLevel (r Kε : ℝ) (n : ℕ) : ℝ := 8 * (n : ℝ) ^ (1 / r) * Kε

/-- The bound `2 (r' / (α e)) ^ (1 / α) K K_ε` on `|E Xᵢ(j) εᵢ|`, `r' = r / (r - 1)`
(`lintegral_abs_mul_le_of_moment`). -/
noncomputable def lassoCrossMomentBound (α r K Kε : ℝ) : ℝ :=
  2 * (r.conjExponent / α / Real.exp 1) ^ (1 / α) * K * Kε

/-- The Theorem 3.4 bound for the truncated, centered products in the proof of Theorem 4.6:
`e c₁ √(σ² s / n) + e C(α) D_α (C K + B) (log (n + 1)) ^ (1 / α) s ^ (1 / α*) / n`, with the
truncation level `C = lassoTruncLevel r K_ε n`, `B = lassoCrossMomentBound α r K K_ε`,
`α* = min {α, 1}` and this library's constants (`c₁ = subWeibullVarSigmaConst`,
`C(α) = subWeibullVarConst α`, `D_α = psiExpDomConst α`). -/
noncomputable def lassoTruncGradientBound (α r σ2 K Kε : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  Real.exp 1 * subWeibullVarSigmaConst * √(σ2 * s / n) +
    Real.exp 1 * subWeibullVarConst α * psiExpDomConst α *
      (lassoTruncLevel r Kε n * K + lassoCrossMomentBound α r K Kε) *
      Real.log (n + 1) ^ (1 / α) * s ^ (1 / min α 1) / n

/-- The bound `2 (8e + 1) · 2 ((r' + log (np)) / (α e)) ^ (1 / α) K · K_ε n ^ (1 / r) / n` on the
expected maximal remainder in the proof of Theorem 4.6 (`r' = r / (r - 1)`). -/
noncomputable def lassoTailRemainderBound (α r K Kε : ℝ) (n p : ℕ) : ℝ :=
  2 * (8 * Real.exp 1 + 1) *
    (2 * ((r.conjExponent + Real.log (n * p)) / α / Real.exp 1) ^ (1 / α) * K) * Kε *
      (n : ℝ) ^ (1 / r) / n

end Bounds

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}

/-- **Hölder's inequality with a sub-Weibull factor**: `E |U V| ≤ 2 (r' / (α e)) ^ (1 / α) K K_ε`
when `‖U‖_r ≤ K_ε`, `‖V‖_{ψ_α} ≤ K` and `r' = r / (r - 1)`, `r > 1`. -/
theorem lintegral_abs_mul_le_of_moment (hα : 0 < α) {r : ℝ} (hr : 1 < r) {U V : Ω → ℝ}
    (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) {K Kε : ℝ} (hKε0 : 0 ≤ Kε)
    (hKV : orliczNorm (psiExp α) V μ ≤ ENNReal.ofReal K)
    (hKU : ∫⁻ ω, ENNReal.ofReal (|U ω| ^ r) ∂μ ≤ ENNReal.ofReal (Kε ^ r)) :
    ∫⁻ ω, ENNReal.ofReal (|U ω| * |V ω|) ∂μ ≤ ENNReal.ofReal (lassoCrossMomentBound α r K Kε) := by
  have hrs := Real.HolderConjugate.conjExponent hr
  set s := r.conjExponent with hs
  have hr0 : 0 < r := by linarith
  have hs1 : 1 < s := hrs.symm.lt
  have hf : AEMeasurable (fun ω => ENNReal.ofReal |U ω|) μ := by fun_prop
  have hg : AEMeasurable (fun ω => ENNReal.ofReal |V ω|) μ := by fun_prop
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrs hf hg
  have h1 : (∫⁻ ω, ENNReal.ofReal |U ω| ^ r ∂μ) ^ (1 / r) ≤ ENNReal.ofReal Kε := by
    have e : ∀ ω, ENNReal.ofReal |U ω| ^ r = ENNReal.ofReal (|U ω| ^ r) := fun ω =>
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le
    simp only [e]
    calc (∫⁻ ω, ENNReal.ofReal (|U ω| ^ r) ∂μ) ^ (1 / r) ≤ ENNReal.ofReal (Kε ^ r) ^ (1 / r) :=
          ENNReal.rpow_le_rpow hKU (by positivity)
      _ = ENNReal.ofReal Kε := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← Real.rpow_mul hKε0, mul_one_div_cancel hr0.ne', Real.rpow_one]
  have h2 : (∫⁻ ω, ENNReal.ofReal |V ω| ^ s ∂μ) ^ (1 / s) ≤
      ENNReal.ofReal (2 * (s / α / Real.exp 1) ^ (1 / α) * K) := by
    have e : ∀ ω, ENNReal.ofReal |V ω| ^ s = ENNReal.ofReal (|V ω| ^ s) := fun ω =>
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)
    simp only [e]
    exact lpNorm_le_of_orliczNorm_psiExp_le hα hKV hs1.le
  calc ∫⁻ ω, ENNReal.ofReal (|U ω| * |V ω|) ∂μ
      = ∫⁻ ω, ((fun ω => ENNReal.ofReal |U ω|) * fun ω => ENNReal.ofReal |V ω|) ω ∂μ := by
        refine lintegral_congr fun ω => ?_
        simp only [Pi.mul_apply]
        rw [ENNReal.ofReal_mul (abs_nonneg _)]
    _ ≤ _ := hH
    _ ≤ ENNReal.ofReal Kε * ENNReal.ofReal (2 * (s / α / Real.exp 1) ^ (1 / α) * K) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hKε0, lassoCrossMomentBound]
        congr 1
        ring

omit [IsProbabilityMeasure μ] in
/-- `E (|U| 1{|U| > C}) ^ a ≤ C ^ (a - r) E |U| ^ r` for `0 < a ≤ r`, `C > 0`. -/
theorem lintegral_trunc_rpow_le {U : Ω → ℝ} {C a r Kε : ℝ} (hC : 0 < C) (ha : 0 < a)
    (har : a ≤ r) (hKU : ∫⁻ ω, ENNReal.ofReal (|U ω| ^ r) ∂μ ≤ ENNReal.ofReal (Kε ^ r)) :
    ∫⁻ ω, ENNReal.ofReal (if C < |U ω| then |U ω| else 0) ^ a ∂μ ≤
      ENNReal.ofReal (C ^ (a - r) * Kε ^ r) := by
  have hpt : ∀ ω, ENNReal.ofReal (if C < |U ω| then |U ω| else 0) ^ a ≤
      ENNReal.ofReal (C ^ (a - r)) * ENNReal.ofReal (|U ω| ^ r) := by
    intro ω
    split_ifs with h
    · rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ha.le, ← ENNReal.ofReal_mul
        (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hU0 : 0 < |U ω| := hC.trans h
      have e : |U ω| ^ a = |U ω| ^ r * |U ω| ^ (a - r) := by
        rw [← Real.rpow_add hU0]
        ring_nf
      rw [e, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos hC h.le (by linarith)
    · rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos ha]
      exact zero_le
  calc ∫⁻ ω, ENNReal.ofReal (if C < |U ω| then |U ω| else 0) ^ a ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (C ^ (a - r)) * ENNReal.ofReal (|U ω| ^ r) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (C ^ (a - r)) * ∫⁻ ω, ENNReal.ofReal (|U ω| ^ r) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C ^ (a - r)) * ENNReal.ofReal (Kε ^ r) := by gcongr
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

omit [IsProbabilityMeasure μ] in
/-- **Markov's inequality** for the `r`-th moment: `P(|U| > C) ≤ K_ε ^ r / C ^ r`. -/
theorem meas_lt_abs_le_of_moment {U : Ω → ℝ} (hU : AEMeasurable U μ) {C r Kε : ℝ} (hC : 0 < C)
    (hr : 0 < r) (hKU : ∫⁻ ω, ENNReal.ofReal (|U ω| ^ r) ∂μ ≤ ENNReal.ofReal (Kε ^ r)) :
    μ {ω | C < |U ω|} ≤ ENNReal.ofReal (Kε ^ r / C ^ r) := by
  have hCr : 0 < C ^ r := Real.rpow_pos_of_pos hC r
  have hsub : {ω | C < |U ω|} ⊆ {ω | ENNReal.ofReal (C ^ r) ≤ ENNReal.ofReal (|U ω| ^ r)} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hC.le (le_of_lt hω) hr.le)
  have hm : AEMeasurable (fun ω => ENNReal.ofReal (|U ω| ^ r)) μ := by fun_prop
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hm (ENNReal.ofReal_pos.2 hCr).ne'
    ENNReal.ofReal_ne_top).trans ?_)
  calc (∫⁻ ω, ENNReal.ofReal (|U ω| ^ r) ∂μ) / ENNReal.ofReal (C ^ r)
      ≤ ENNReal.ofReal (Kε ^ r) / ENNReal.ofReal (C ^ r) := by gcongr
    _ = _ := (ENNReal.ofReal_div_of_pos hCr).symm

/-- **Moments of a finite maximum**: if `‖Yⱼ‖_{ψ_α} ≤ K` for `j < p`, then for `ℓ ≥ 1`,
`‖max_j |Yⱼ|‖_ℓ ≤ p ^ (1 / ℓ) · 2 (ℓ / (α e)) ^ (1 / α) K`. -/
theorem lpNorm_iSup_abs_le {p : ℕ} (hp : 0 < p) (hα : 0 < α) {Y : Fin p → Ω → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hKY : ∀ j, orliczNorm (psiExp α) (Y j) μ ≤ ENNReal.ofReal K)
    (hYm : ∀ j, Measurable (Y j)) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    (∫⁻ ω, ENNReal.ofReal (⨆ j, |Y j ω|) ^ ℓ ∂μ) ^ (1 / ℓ) ≤
      ENNReal.ofReal ((p : ℝ) ^ (1 / ℓ) * (2 * (ℓ / α / Real.exp 1) ^ (1 / α) * K)) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hℓ0 : 0 < ℓ := by linarith
  set G := 2 * (ℓ / α / Real.exp 1) ^ (1 / α) * K with hG
  have hG0 : 0 ≤ G := by positivity
  have hpt : ∀ ω, ENNReal.ofReal (⨆ j, |Y j ω|) ^ ℓ ≤ ∑ j, ENNReal.ofReal (|Y j ω| ^ ℓ) := by
    intro ω
    obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite (f := fun j => |Y j ω|)
    rw [← hj₀, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hℓ0.le]
    exact Finset.single_le_sum (f := fun j => ENNReal.ofReal (|Y j ω| ^ ℓ))
      (fun _ _ => zero_le) (Finset.mem_univ j₀)
  have hj : ∀ j, ∫⁻ ω, ENNReal.ofReal (|Y j ω| ^ ℓ) ∂μ ≤ ENNReal.ofReal (G ^ ℓ) := by
    intro j
    have h := lpNorm_le_of_orliczNorm_psiExp_le hα (hKY j) hℓ
    have h' := ENNReal.rpow_le_rpow h hℓ0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hℓ0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hG0 hℓ0.le] at h'
  calc (∫⁻ ω, ENNReal.ofReal (⨆ j, |Y j ω|) ^ ℓ ∂μ) ^ (1 / ℓ)
      ≤ (∫⁻ ω, ∑ j, ENNReal.ofReal (|Y j ω| ^ ℓ) ∂μ) ^ (1 / ℓ) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ = (∑ j, ∫⁻ ω, ENNReal.ofReal (|Y j ω| ^ ℓ) ∂μ) ^ (1 / ℓ) := by
        rw [lintegral_finsetSum _ fun j _ => by fun_prop]
    _ ≤ (∑ _j : Fin p, ENNReal.ofReal (G ^ ℓ)) ^ (1 / ℓ) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ => hj j) (by positivity)
    _ = ENNReal.ofReal ((p : ℝ) ^ (1 / ℓ) * G) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_mul hG0,
          mul_one_div_cancel hℓ0.ne', Real.rpow_one]

end Moments

section Arithmetic

/-- The arithmetic of the remainder bound in the proof of Theorem 4.6: with
`ℓ = r' + log (np)`, `a = ℓ / (ℓ - 1)`, `C = 8 n ^ (1 / r) K_ε` and
`G = 2 (ℓ / (α e)) ^ (1 / α) K`,
`n ((C ^ (a - r) K_ε ^ r) ^ (1 / a) p ^ (1 / ℓ) G + B K_ε ^ r / C ^ r) ≤ (8e + 1) G K_ε n ^ (1 / r)`
with `B = lassoCrossMomentBound α r K K_ε`. -/
theorem lassoTail_arith {α r K Kε ℓ a : ℝ} {n p : ℕ} (hα : 0 < α) (hr : 1 < r) (hn : 0 < n)
    (hp : 0 < p) (hK : 0 < K) (hKε : 0 < Kε) (hℓ : ℓ = r.conjExponent + Real.log (n * p))
    (ha : a = ℓ.conjExponent) :
    n * ((lassoTruncLevel r Kε n ^ (a - r) * Kε ^ r) ^ (1 / a) *
        ((p : ℝ) ^ (1 / ℓ) * (2 * (ℓ / α / Real.exp 1) ^ (1 / α) * K)) +
      lassoCrossMomentBound α r K Kε * (Kε ^ r / lassoTruncLevel r Kε n ^ r)) ≤
      (8 * Real.exp 1 + 1) * (2 * (ℓ / α / Real.exp 1) ^ (1 / α) * K) * Kε *
        (n : ℝ) ^ (1 / r) := by
  have hrs := Real.HolderConjugate.conjExponent hr
  set s := r.conjExponent with hs
  have hs1 : 1 < s := hrs.symm.lt
  have hr0 : 0 < r := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hnp : (1 : ℝ) ≤ n * p := one_le_mul_of_one_le_of_one_le hn1 hp1
  have hlog : 0 ≤ Real.log (n * p) := Real.log_nonneg hnp
  have hsℓ : s ≤ ℓ := by rw [hℓ]; linarith
  have hℓ1 : 1 < ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hℓa := Real.HolderConjugate.conjExponent hℓ1
  rw [← ha] at hℓa
  have ha1 : 1 < a := hℓa.symm.lt
  have ha0 : 0 < a := by linarith
  have hinv : ℓ⁻¹ + a⁻¹ = 1 := hℓa.inv_add_inv_eq_one
  have hinvr : r⁻¹ + s⁻¹ = 1 := hrs.inv_add_inv_eq_one
  have har : a ≤ r := by
    have h1 : s⁻¹ ≥ ℓ⁻¹ := inv_anti₀ (by linarith) hsℓ
    have h2 : r⁻¹ ≤ a⁻¹ := by linarith
    exact (inv_le_inv₀ hr0 ha0).1 h2
  set u := (n : ℝ) ^ (1 / r) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hn1 (by positivity)
  have hu0 : 0 < u := by linarith
  have hur : u ^ r = n := by
    rw [hu, ← Real.rpow_mul hn0.le, one_div_mul_cancel hr0.ne', Real.rpow_one]
  set C := lassoTruncLevel r Kε n with hC
  have hCe : C = 8 * u * Kε := rfl
  have hC0 : 0 < C := by rw [hCe]; positivity
  set G := 2 * (ℓ / α / Real.exp 1) ^ (1 / α) * K with hG
  have hG0 : 0 < G := by positivity
  -- (i) the truncated moment
  have hA : (C ^ (a - r) * Kε ^ r) ^ (1 / a) ≤ C * (n : ℝ) ^ (-(1 / a)) := by
    have e1 : C ^ (a - r) * Kε ^ r = C ^ a * (Kε / C) ^ r := by
      rw [Real.rpow_sub hC0, Real.div_rpow hKε.le hC0.le]
      ring
    have e2 : (C ^ a * (Kε / C) ^ r) ^ (1 / a) = C * (Kε / C) ^ (r / a) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC0.le,
        mul_one_div_cancel ha0.ne', Real.rpow_one, ← Real.rpow_mul (by positivity)]
      ring_nf
    have e3 : (Kε / C) ^ (r / a) ≤ (1 / u) ^ (r / a) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [hCe, div_le_div_iff₀ (by positivity) hu0]
      nlinarith
    have e4 : (1 / u) ^ (r / a) = (n : ℝ) ^ (-(1 / a)) := by
      rw [hu, one_div, ← Real.rpow_neg hn0.le, ← Real.rpow_mul hn0.le]
      congr 1
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (e3.trans e4.le) hC0.le
  -- (ii) `n · n^{-1/a} · p^{1/ℓ} ≤ e`
  have hB : (n : ℝ) * (n : ℝ) ^ (-(1 / a)) * (p : ℝ) ^ (1 / ℓ) ≤ Real.exp 1 := by
    have e1 : (n : ℝ) * (n : ℝ) ^ (-(1 / a)) = (n : ℝ) ^ (1 / ℓ) := by
      rw [show (n : ℝ) * (n : ℝ) ^ (-(1 / a)) = (n : ℝ) ^ ((1 : ℝ) + -(1 / a)) by
        rw [Real.rpow_add hn0, Real.rpow_one]]
      congr 1
      rw [one_div, one_div]
      linarith
    rw [e1, ← Real.mul_rpow hn0.le (by positivity), Real.rpow_def_of_pos (by positivity)]
    refine Real.exp_le_exp.2 ?_
    rw [mul_one_div, div_le_one hℓ0, hℓ]
    linarith
  -- (iii) the constant part
  have hBm : lassoCrossMomentBound α r K Kε ≤ G * Kε := by
    rw [lassoCrossMomentBound, hG]
    have : (s / α / Real.exp 1) ^ (1 / α) ≤ (ℓ / α / Real.exp 1) ^ (1 / α) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      gcongr
    have hK' : 0 ≤ 2 * K * Kε := by positivity
    nlinarith
  have hCr : C ^ r = 8 ^ r * n * Kε ^ r := by
    rw [hCe, Real.mul_rpow (by positivity) hKε.le, Real.mul_rpow (by positivity) hu0.le, hur]
  have h8 : (1 : ℝ) ≤ 8 ^ r := Real.one_le_rpow (by norm_num) hr0.le
  have hKr : 0 < Kε ^ r := Real.rpow_pos_of_pos hKε r
  have hD : (n : ℝ) * (lassoCrossMomentBound α r K Kε * (Kε ^ r / C ^ r)) ≤ G * Kε * u := by
    have hBm0 : 0 ≤ lassoCrossMomentBound α r K Kε := by
      rw [lassoCrossMomentBound]
      positivity
    have e : (n : ℝ) * (lassoCrossMomentBound α r K Kε * (Kε ^ r / C ^ r)) =
        lassoCrossMomentBound α r K Kε / 8 ^ r := by
      rw [hCr]
      field_simp
    rw [e]
    calc lassoCrossMomentBound α r K Kε / 8 ^ r ≤ lassoCrossMomentBound α r K Kε :=
          div_le_self hBm0 h8
      _ ≤ G * Kε := hBm
      _ ≤ G * Kε * u := le_mul_of_one_le_right (by positivity) hu1
  have hpG : 0 ≤ (p : ℝ) ^ (1 / ℓ) * G := by positivity
  calc (n : ℝ) * ((C ^ (a - r) * Kε ^ r) ^ (1 / a) * ((p : ℝ) ^ (1 / ℓ) * G) +
        lassoCrossMomentBound α r K Kε * (Kε ^ r / C ^ r))
      = (n : ℝ) * ((C ^ (a - r) * Kε ^ r) ^ (1 / a) * ((p : ℝ) ^ (1 / ℓ) * G)) +
        (n : ℝ) * (lassoCrossMomentBound α r K Kε * (Kε ^ r / C ^ r)) := by ring
    _ ≤ (n : ℝ) * (C * (n : ℝ) ^ (-(1 / a)) * ((p : ℝ) ^ (1 / ℓ) * G)) + G * Kε * u := by
        gcongr
    _ = C * G * ((n : ℝ) * (n : ℝ) ^ (-(1 / a)) * (p : ℝ) ^ (1 / ℓ)) + G * Kε * u := by ring
    _ ≤ C * G * Real.exp 1 + G * Kε * u := by gcongr
    _ = (8 * Real.exp 1 + 1) * G * Kε * u := by rw [hCe]; ring

end Arithmetic

section Theorem46

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Display (E.7)** (proof of Theorem 4.6, pp. 1448–1450) in the form the proof supports, for
every `α > 0` and every moment order `r > 1`. Let `(X₁, ε₁), …, (Xₙ, εₙ)` be independent pairs in
`ℝ^p × ℝ` (`n, p ≥ 1`) with `‖Xᵢ(j)‖_{ψ_α} ≤ K`, `‖εᵢ‖_r ≤ K_ε` (`K, K_ε > 0`),
`E (Xᵢ(j) εᵢ)² < ∞`, `∑ᵢ E Xᵢ(j) εᵢ = 0` for all `j` (the second condition of (4.28)) and
`σ² ≥ n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ)` for all `j`. Then for every real `t` and `L > 0`, with probability at
least `1 - e · e^{-t} - 1 / L`,
`‖n⁻¹ ∑ᵢ Xᵢ εᵢ‖_∞ < V₁ + L V₂`, where `V₁ = lassoTruncGradientBound α r σ² K K_ε n (t + log p)`
(of order `σ √((t + log p) / n) + K K_ε n ^ (1 / r) (log (n + 1)) ^ (1 / α) (t + log p) ^ (1 / α*)
/ n`, `α* = min {α, 1}`) and `V₂ = lassoTailRemainderBound α r K K_ε n p` (of order
`K K_ε n ^ (1 / r) (r / (r - 1) + log (np)) ^ (1 / α) / n`).

The proof follows the paper: `Sᵢ = Xᵢ εᵢ - E Xᵢ εᵢ` is split at `|εᵢ| ≤ C`; the truncated part is
handled by Theorem 3.4 (`meas_exists_abs_avg_ge_le_subWeibullVarConst`) and the rest by Markov's
inequality for its expected maximum. Deviations from the paper:
* the truncation level is the deterministic `C = 8 n ^ (1 / r) K_ε` (the paper's
  `C_{n,ε} = 8 E max_i |εᵢ|` is at most this), and the expected maximum of the remainder is
  bounded by Hölder's inequality with exponents `ℓ / (ℓ - 1)` and `ℓ = r / (r - 1) + log (np)`
  and Markov's inequality for `|εᵢ| ^ r`, in place of the Hoffmann-Jørgensen inequality;
* `r > 1` in place of `r ≥ 2`; `E (Xᵢ(j) εᵢ)² < ∞` is explicit (the paper's `σ_{n,p}` is
  implicitly finite);
* the exponent of `t + log p` is `1 / min {α, 1}`, as Theorem 3.4 gives; the printed (E.5) and
  (E.7) have `1 / α` (with `t = log (np)`); for `α > 1` the printed (E.7) does not follow from
  the hypotheses used to derive it (the sub-Weibull and moment bounds and (4.28)) and is false
  without (4.30) (`not_lassoMomentGradientDeviationBound`);
* in the proof of (E.5) the bound `‖εᵢ‖₂ ≤ C_{n,ε}` is used without justification (it can fail:
  `E max_i |εᵢ|` can be much smaller than `‖εᵢ‖₂`); the bound `|E Xᵢ(j) εᵢ| ≤ B` is used here
  instead, with `B = lassoCrossMomentBound α r K K_ε`. -/
theorem meas_exists_abs_avg_mul_ge_le_of_moment {α r : ℝ} (hα : 0 < α) (hr : 1 < r)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {X : Fin n → Ω → Fin p → ℝ} {ε : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hεm : ∀ i, Measurable (ε i)) (hind : iIndepFun (fun i ω => (X i ω, ε i ω)) μ)
    {K Kε : ℝ} (hK : 0 < K) (hKε0 : 0 < Kε)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    (hKε : ∀ i, ∫⁻ ω, ENNReal.ofReal (|ε i ω| ^ r) ∂μ ≤ ENNReal.ofReal (Kε ^ r))
    (hsq : ∀ i j, Integrable (fun ω => (X i ω j * ε i ω) ^ 2) μ)
    (hcorr : ∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) {σ2 : ℝ}
    (hσ : ∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2)
    (t : ℝ) {L : ℝ} (hL : 0 < L) :
    μ {ω | ∃ j, lassoTruncGradientBound α r σ2 K Kε n (t + Real.log p) +
        L * lassoTailRemainderBound α r K Kε n p ≤ |(∑ i, X i ω j * ε i ω) / n|} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) + ENNReal.ofReal (1 / L) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 < r := by linarith
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  set C := lassoTruncLevel r Kε n with hC
  have hC0 : 0 < C := by rw [hC, lassoTruncLevel]; positivity
  have hs0' : 0 < r.conjExponent := (Real.HolderConjugate.conjExponent hr).symm.pos
  set Bm := lassoCrossMomentBound α r K Kε with hBm
  have hBm0 : 0 ≤ Bm := by rw [hBm, lassoCrossMomentBound]; positivity
  have hcoord : ∀ i j, Measurable fun ω => X i ω j := fun i j =>
    (measurable_pi_apply j).comp (hXm i)
  have hεa : ∀ i, Measurable fun ω => |ε i ω| := fun i => continuous_abs.measurable.comp (hεm i)
  have hprodm : ∀ i j, Measurable fun ω => X i ω j * ε i ω := fun i j =>
    (hcoord i j).mul (hεm i)
  have hprodL2 : ∀ i j, MemLp (fun ω => X i ω j * ε i ω) 2 μ := fun i j =>
    (memLp_two_iff_integrable_sq (hprodm i j).aestronglyMeasurable).2 (hsq i j)
  have hprodint : ∀ i j, Integrable (fun ω => X i ω j * ε i ω) μ := fun i j =>
    (hprodL2 i j).integrable one_le_two
  set m : Fin n → Fin p → ℝ := fun i j => ∫ ω, X i ω j * ε i ω ∂μ with hm
  have hmB : ∀ i j, |m i j| ≤ Bm := by
    intro i j
    have h := lintegral_abs_mul_le_of_moment hα hr (hεm i).aemeasurable
      (hcoord i j).aemeasurable hKε0.le (hKX i j) (hKε i)
    have h1 : ENNReal.ofReal |m i j| ≤ ENNReal.ofReal Bm := by
      calc ENNReal.ofReal |m i j| = ‖m i j‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
        _ ≤ ∫⁻ ω, ‖X i ω j * ε i ω‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ ω, ENNReal.ofReal (|ε i ω| * |X i ω j|) ∂μ := by
            refine lintegral_congr fun ω => ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_mul, mul_comm]
        _ ≤ _ := h
    exact (ENNReal.ofReal_le_ofReal_iff hBm0).1 h1
  -- the split at `|εᵢ| ≤ C`
  set T1 : Fin n → Ω → Fin p → ℝ := fun i ω j =>
    if |ε i ω| ≤ C then X i ω j * ε i ω - m i j else 0 with hT1
  set T2 : Fin n → Ω → Fin p → ℝ := fun i ω j =>
    if |ε i ω| ≤ C then 0 else X i ω j * ε i ω - m i j with hT2
  have hsetm : ∀ i, MeasurableSet {ω | |ε i ω| ≤ C} := fun i =>
    measurableSet_le (by fun_prop) measurable_const
  have hT1m : ∀ i j, Measurable fun ω => T1 i ω j := fun i j =>
    Measurable.ite (hsetm i) ((hprodm i j).sub_const _) measurable_const
  have hT2m : ∀ i j, Measurable fun ω => T2 i ω j := fun i j =>
    Measurable.ite (hsetm i) measurable_const ((hprodm i j).sub_const _)
  have hT1dom : ∀ i j ω, |T1 i ω j| ≤ C * |X i ω j| + Bm := by
    intro i j ω
    simp only [hT1]
    split_ifs with h
    · calc |X i ω j * ε i ω - m i j| ≤ |X i ω j * ε i ω| + |m i j| := abs_sub _ _
        _ ≤ C * |X i ω j| + Bm := by
            rw [abs_mul, mul_comm]
            exact add_le_add (mul_le_mul_of_nonneg_right h (abs_nonneg _)) (hmB i j)
    · rw [abs_zero]
      positivity
  have hSL2 : ∀ i j, MemLp (fun ω => X i ω j * ε i ω - m i j) 2 μ := fun i j =>
    (hprodL2 i j).sub (memLp_const _)
  have hSint : ∀ i j, Integrable (fun ω => X i ω j * ε i ω - m i j) μ := fun i j =>
    (hSL2 i j).integrable one_le_two
  have hXint : ∀ i j, Integrable (fun ω => X i ω j) μ := fun i j =>
    integrable_of_orliczNorm_psiExp_lt hα (hcoord i j).aemeasurable
      ((hKX i j).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (lt_add_one K)))
  have hT1int : ∀ i j, Integrable (fun ω => T1 i ω j) μ := fun i j =>
    Integrable.mono' (((hXint i j).abs.const_mul C).add (integrable_const Bm))
      (hT1m i j).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact hT1dom i j ω)
  have hT2le : ∀ i j ω, |T2 i ω j| ≤ |X i ω j * ε i ω - m i j| := by
    intro i j ω
    simp only [hT2]
    split_ifs
    · rw [abs_zero]; exact abs_nonneg _
    · exact le_rfl
  have hT2int : ∀ i j, Integrable (fun ω => T2 i ω j) μ := fun i j =>
    Integrable.mono' (hSint i j).abs (hT2m i j).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hT2le i j ω)
  have hT12 : ∀ i ω j, T1 i ω j + T2 i ω j = X i ω j * ε i ω - m i j := by
    intro i ω j
    simp only [hT1, hT2]
    split_ifs <;> ring
  have hint12 : ∀ i j, ∫ ω, T1 i ω j ∂μ + ∫ ω, T2 i ω j ∂μ = 0 := by
    intro i j
    rw [← integral_add (hT1int i j) (hT2int i j)]
    simp only [hT12]
    rw [integral_sub (hprodint i j) (integrable_const _)]
    simp [hm]
  set S1 : Fin n → Ω → Fin p → ℝ := fun i ω j => T1 i ω j - ∫ ω', T1 i ω' j ∂μ with hS1
  set S2 : Fin n → Ω → Fin p → ℝ := fun i ω j => T2 i ω j - ∫ ω', T2 i ω' j ∂μ with hS2
  have havg : ∀ ω j, (∑ i, X i ω j * ε i ω) / n =
      (∑ i, S1 i ω j) / n + (∑ i, S2 i ω j) / n := by
    intro ω j
    rw [← add_div]
    congr 1
    rw [← Finset.sum_add_distrib]
    have e : ∀ i, S1 i ω j + S2 i ω j = X i ω j * ε i ω - m i j := by
      intro i
      simp only [hS1, hS2]
      have := hint12 i j
      have := hT12 i ω j
      linarith
    simp only [e, Finset.sum_sub_distrib]
    have : ∑ i, m i j = 0 := hcorr j
    rw [this, sub_zero]
  -- the truncated part: Theorem 3.4
  have hS1m : ∀ i, Measurable (S1 i) := fun i =>
    measurable_pi_iff.2 fun j => (hT1m i j).sub_const _
  have hindS1 : iIndepFun S1 μ := by
    refine hind.comp (fun i (z : (Fin p → ℝ) × ℝ) (j : Fin p) =>
      (if |z.2| ≤ C then z.1 j * z.2 - m i j else 0) - ∫ ω', T1 i ω' j ∂μ) fun i => ?_
    refine measurable_pi_iff.2 fun j => Measurable.sub_const ?_ _
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      ((((measurable_pi_apply j).comp measurable_fst).mul measurable_snd).sub_const _)
      measurable_const
  have hmeanS1 : ∀ i j, ∫ ω, S1 i ω j ∂μ = 0 := by
    intro i j
    simp only [hS1]
    rw [integral_sub (hT1int i j) (integrable_const _)]
    simp
  set K1 := psiExpDomConst α * (C * K + Bm) with hK1
  have hK10 : 0 < K1 := by
    have := psiExpDomConst_pos hα
    positivity
  have hKS1 : ∀ i j, orliczNorm (psiExp α) (fun ω => S1 i ω j) μ ≤ ENNReal.ofReal K1 :=
    fun i j => orliczNorm_psiExp_sub_integral_le_of_abs_le hα (hT1m i j).aemeasurable
      (hcoord i j).aemeasurable hK hC0 hBm0 (hKX i j) (hT1dom i j)
  have hvar : ∀ j, (∑ i, ∫ ω, S1 i ω j ^ 2 ∂μ) / n ≤ σ2 := by
    intro j
    refine le_trans ?_ (hσ j)
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) hn0.le
    have hv1 : ∫ ω, S1 i ω j ^ 2 ∂μ = Var[fun ω => T1 i ω j; μ] :=
      (variance_eq_integral (hT1m i j).aemeasurable).symm
    have hv2 := variance_le_expectation_sq (μ := μ) (hT1m i j).aestronglyMeasurable
    have hSsq : Integrable (fun ω => (X i ω j * ε i ω - m i j) ^ 2) μ := (hSL2 i j).integrable_sq
    have hT1sq : Integrable (fun ω => T1 i ω j ^ 2) μ :=
      Integrable.mono' hSsq ((hT1m i j).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          simp only [hT1]
          split_ifs
          · exact le_rfl
          · rw [sq, zero_mul]; exact sq_nonneg _)
    have hv2' : Var[fun ω => T1 i ω j; μ] ≤ ∫ ω, T1 i ω j ^ 2 ∂μ :=
      le_of_le_of_eq hv2 (by simp only [Pi.pow_apply])
    have hv3 : ∫ ω, T1 i ω j ^ 2 ∂μ ≤ ∫ ω, (X i ω j * ε i ω - m i j) ^ 2 ∂μ := by
      refine integral_mono hT1sq hSsq fun ω => ?_
      simp only [hT1]
      split_ifs
      · exact le_rfl
      · rw [sq, zero_mul]; exact sq_nonneg _
    rw [hv1]
    exact hv2'.trans hv3
  have h34 := meas_exists_abs_avg_ge_le_subWeibullVarConst hα hn hp hS1m hindS1 hmeanS1 hK10
    hKS1 hvar t
  -- the remainder: an integrable envelope
  set M : Fin n → Ω → ℝ := fun i ω => ⨆ j, |X i ω j| with hM
  have hMm : ∀ i, Measurable (M i) := fun i => Measurable.iSup fun j => by
    have := hcoord i j
    fun_prop
  have hMle : ∀ i ω j, |X i ω j| ≤ M i ω := fun i ω j =>
    le_ciSup (f := fun j => |X i ω j|) (Set.finite_range _).bddAbove j
  have hM0 : ∀ i ω, 0 ≤ M i ω := fun i ω => (abs_nonneg _).trans (hMle i ω ⟨0, hp⟩)
  set R : Fin n → Ω → ℝ := fun i ω =>
    (if C < |ε i ω| then |ε i ω| else 0) * M i ω + (if C < |ε i ω| then Bm else 0) with hR
  have hR0 : ∀ i ω, 0 ≤ R i ω := by
    intro i ω
    simp only [hR]
    split_ifs
    · have := hM0 i ω; positivity
    · simp
  have hRm : ∀ i, Measurable (R i) := by
    intro i
    have hs : MeasurableSet {ω | C < |ε i ω|} := measurableSet_lt measurable_const (hεa i)
    exact ((Measurable.ite hs (hεa i) measurable_const).mul (hMm i)).add
      (Measurable.ite hs measurable_const measurable_const)
  have hT2R : ∀ i ω j, |T2 i ω j| ≤ R i ω := by
    intro i ω j
    by_cases h : |ε i ω| ≤ C
    · simp only [hT2, h, ↓reduceIte, abs_zero]
      exact hR0 i ω
    · have h' : C < |ε i ω| := lt_of_not_ge h
      simp only [hT2, hR, h, h', ↓reduceIte]
      calc |X i ω j * ε i ω - m i j| ≤ |X i ω j * ε i ω| + |m i j| := abs_sub _ _
        _ ≤ |ε i ω| * M i ω + Bm := by
            rw [abs_mul, mul_comm]
            exact add_le_add (mul_le_mul_of_nonneg_left (hMle i ω j) (abs_nonneg _)) (hmB i j)
  -- the expected envelope
  set s := r.conjExponent with hs
  set ℓ := s + Real.log (n * p) with hℓ
  set a := ℓ.conjExponent with ha
  have hrs := Real.HolderConjugate.conjExponent hr
  have hs1 : 1 < s := hrs.symm.lt
  have hnp : (1 : ℝ) ≤ n * p := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn)
    (by exact_mod_cast hp)
  have hℓ1 : 1 < ℓ := by
    have := Real.log_nonneg hnp
    rw [hℓ]
    linarith
  have hℓa := Real.HolderConjugate.conjExponent hℓ1
  rw [← ha] at hℓa
  have ha0 : 0 < a := hℓa.symm.pos
  have har : a ≤ r := by
    have h1 : s⁻¹ ≥ ℓ⁻¹ := inv_anti₀ (by linarith) (by
      have := Real.log_nonneg hnp
      rw [hℓ]
      linarith)
    have h2 : r⁻¹ ≤ a⁻¹ := by
      have := hℓa.inv_add_inv_eq_one
      have := hrs.inv_add_inv_eq_one
      linarith
    exact (inv_le_inv₀ hr0 ha0).1 h2
  set G := 2 * (ℓ / α / Real.exp 1) ^ (1 / α) * K with hG
  set J := (C ^ (a - r) * Kε ^ r) ^ (1 / a) * ((p : ℝ) ^ (1 / ℓ) * G) +
    Bm * (Kε ^ r / C ^ r) with hJ
  have hRint : ∀ i, ∫⁻ ω, ENNReal.ofReal (R i ω) ∂μ ≤ ENNReal.ofReal J := by
    intro i
    have hf : AEMeasurable (fun ω => ENNReal.ofReal (if C < |ε i ω| then |ε i ω| else 0)) μ :=
      (Measurable.ite (measurableSet_lt measurable_const (hεa i)) (hεa i)
        measurable_const).ennreal_ofReal.aemeasurable
    have hg : AEMeasurable (fun ω => ENNReal.ofReal (M i ω)) μ :=
      (hMm i).ennreal_ofReal.aemeasurable
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hℓa.symm hf hg
    have h1 := ENNReal.rpow_le_rpow (lintegral_trunc_rpow_le (μ := μ) (U := ε i) hC0 ha0 har
      (hKε i)) (by positivity : (0 : ℝ) ≤ 1 / a)
    have h2 : (∫⁻ ω, ENNReal.ofReal (M i ω) ^ ℓ ∂μ) ^ (1 / ℓ) ≤
        ENNReal.ofReal ((p : ℝ) ^ (1 / ℓ) * G) :=
      lpNorm_iSup_abs_le hp hα hK.le (fun j => hKX i j) (fun j => hcoord i j) hℓ1.le
    have hP : ∫⁻ ω, ENNReal.ofReal ((if C < |ε i ω| then |ε i ω| else 0) * M i ω) ∂μ ≤
        ENNReal.ofReal ((C ^ (a - r) * Kε ^ r) ^ (1 / a) * ((p : ℝ) ^ (1 / ℓ) * G)) := by
      calc ∫⁻ ω, ENNReal.ofReal ((if C < |ε i ω| then |ε i ω| else 0) * M i ω) ∂μ
          = ∫⁻ ω, ((fun ω => ENNReal.ofReal (if C < |ε i ω| then |ε i ω| else 0)) *
              fun ω => ENNReal.ofReal (M i ω)) ω ∂μ := by
            refine lintegral_congr fun ω => ?_
            simp only [Pi.mul_apply]
            rw [ENNReal.ofReal_mul (by split_ifs <;> simp)]
        _ ≤ _ := hH
        _ ≤ ENNReal.ofReal (C ^ (a - r) * Kε ^ r) ^ (1 / a) *
              ENNReal.ofReal ((p : ℝ) ^ (1 / ℓ) * G) := by gcongr
        _ = _ := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
    have hQ : ∫⁻ ω, ENNReal.ofReal (if C < |ε i ω| then Bm else 0) ∂μ ≤
        ENNReal.ofReal (Bm * (Kε ^ r / C ^ r)) := by
      have hsm : MeasurableSet {ω | C < |ε i ω|} := measurableSet_lt measurable_const (hεa i)
      calc ∫⁻ ω, ENNReal.ofReal (if C < |ε i ω| then Bm else 0) ∂μ
          = ∫⁻ ω, {ω | C < |ε i ω|}.indicator (fun _ => ENNReal.ofReal Bm) ω ∂μ := by
            refine lintegral_congr fun ω => ?_
            by_cases h : C < |ε i ω|
            · simp [h]
            · simp [h]
        _ = ENNReal.ofReal Bm * μ {ω | C < |ε i ω|} := lintegral_indicator_const hsm _
        _ ≤ ENNReal.ofReal Bm * ENNReal.ofReal (Kε ^ r / C ^ r) := by
            gcongr
            exact meas_lt_abs_le_of_moment (hεm i).aemeasurable hC0 hr0 (hKε i)
        _ = _ := (ENNReal.ofReal_mul hBm0).symm
    calc ∫⁻ ω, ENNReal.ofReal (R i ω) ∂μ
        = ∫⁻ ω, ENNReal.ofReal ((if C < |ε i ω| then |ε i ω| else 0) * M i ω) +
            ENNReal.ofReal (if C < |ε i ω| then Bm else 0) ∂μ := by
          refine lintegral_congr fun ω => ?_
          simp only [hR]
          rw [ENNReal.ofReal_add (by have := hM0 i ω; split_ifs <;> positivity)
            (by split_ifs <;> simp [hBm0])]
      _ = ∫⁻ ω, ENNReal.ofReal ((if C < |ε i ω| then |ε i ω| else 0) * M i ω) ∂μ +
            ∫⁻ ω, ENNReal.ofReal (if C < |ε i ω| then Bm else 0) ∂μ :=
          lintegral_add_left' ((Measurable.ite (measurableSet_lt measurable_const
            (hεa i)) (by fun_prop : Measurable fun ω =>
              |ε i ω|) measurable_const).mul (hMm i)).ennreal_ofReal.aemeasurable _
      _ ≤ _ := add_le_add hP hQ
      _ = ENNReal.ofReal J := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hnJ : (n : ℝ) * J ≤ (8 * Real.exp 1 + 1) * G * Kε * (n : ℝ) ^ (1 / r) :=
    lassoTail_arith hα hr hn hp hK hKε0 hℓ ha
  -- the envelope variable and Markov's inequality
  set Z : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (1 / n) *
    ∑ i, (ENNReal.ofReal (R i ω) + ∫⁻ ω', ENNReal.ofReal (R i ω') ∂μ) with hZ
  have hZm : AEMeasurable Z μ := by
    refine (Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
      ((hRm i).ennreal_ofReal.add_const _)) _).aemeasurable
  have hZbound : ∀ ω j, ENNReal.ofReal |(∑ i, S2 i ω j) / n| ≤ Z ω := by
    intro ω j
    have h1 : |(∑ i, S2 i ω j) / n| ≤ 1 / n * ∑ i, (R i ω + |∫ ω', T2 i ω' j ∂μ|) := by
      rw [abs_div, abs_of_pos hn0, div_eq_mul_inv, mul_comm, one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      simp only [hS2]
      exact (abs_sub _ _).trans (add_le_add_left (hT2R i ω j) _)
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun i _ => by
      have := hR0 i ω; positivity]
    refine mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _
    rw [ENNReal.ofReal_add (hR0 i ω) (abs_nonneg _)]
    refine add_le_add le_rfl ?_
    calc ENNReal.ofReal |∫ ω', T2 i ω' j ∂μ| = ‖∫ ω', T2 i ω' j ∂μ‖ₑ :=
          (Real.eNorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ ω', ‖T2 i ω' j‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ _ := lintegral_mono fun ω' => by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hT2R i ω' j)
  set V2 := lassoTailRemainderBound α r K Kε n p with hV2
  have hV2e : V2 = 2 * ((8 * Real.exp 1 + 1) * G * Kε * (n : ℝ) ^ (1 / r)) / n := by
    rw [hV2, lassoTailRemainderBound, hG, hℓ, hs]
    ring
  have hV20 : 0 < V2 := by rw [hV2e]; positivity
  have hEZ : ∫⁻ ω, Z ω ∂μ ≤ ENNReal.ofReal V2 := by
    have hJ0 : 0 ≤ J := by rw [hJ]; positivity
    calc ∫⁻ ω, Z ω ∂μ = ENNReal.ofReal (1 / n) *
          ∑ i, (∫⁻ ω, ENNReal.ofReal (R i ω) ∂μ + ∫⁻ ω', ENNReal.ofReal (R i ω') ∂μ) := by
          rw [hZ, lintegral_const_mul _ (Finset.measurable_sum _ fun i _ =>
            ((hRm i).ennreal_ofReal.add_const _)), lintegral_finsetSum _ fun i _ =>
            ((hRm i).ennreal_ofReal.add_const _)]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (1 / n) * ∑ _i : Fin n, (ENNReal.ofReal J + ENNReal.ofReal J) := by
          gcongr with i
          · exact hRint i
          · exact hRint i
      _ = ENNReal.ofReal (2 * (n * J) / n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_add hJ0 hJ0, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
      _ ≤ ENNReal.ofReal V2 := by
          rw [hV2e]
          refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hn0.le)
          linarith
  have hMarkov : μ {ω | ENNReal.ofReal (L * V2) ≤ Z ω} ≤ ENNReal.ofReal (1 / L) := by
    refine (meas_ge_le_lintegral_div hZm (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top).trans ?_
    calc (∫⁻ ω, Z ω ∂μ) / ENNReal.ofReal (L * V2) ≤ ENNReal.ofReal V2 / ENNReal.ofReal (L * V2) :=
          by gcongr
      _ = ENNReal.ofReal (V2 / (L * V2)) := (ENNReal.ofReal_div_of_pos (by positivity)).symm
      _ = ENNReal.ofReal (1 / L) := by
          congr 1
          field_simp
  -- combination
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add h34
    hMarkov))
  obtain ⟨j, hj⟩ := hω
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hcA, hcB⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_le] at hcA hcB
  have hA := hcA j
  have hB : |(∑ i, S2 i ω j) / n| < L * V2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 ((hZbound ω j).trans_lt hcB)
  have hV1 : lassoTruncGradientBound α r σ2 K Kε n (t + Real.log p) =
      Real.exp 1 * subWeibullVarSigmaConst * √(σ2 * (t + Real.log p) / n) +
        Real.exp 1 * subWeibullVarConst α * K1 * Real.log (n + 1) ^ (1 / α) *
          (t + Real.log p) ^ (1 / min α 1) / n := by
    rw [lassoTruncGradientBound, hK1]
    ring
  rw [havg ω j] at hj
  have := abs_add_le ((∑ i, S1 i ω j) / n) ((∑ i, S2 i ω j) / n)
  rw [hV1] at hj
  linarith

end Theorem46

section Theorem46Lasso

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 4.6** (p. 1420, Lasso with marginally sub-Weibull covariates and polynomial-moment
errors), general form, with this library's constants. Let `(X₁, ε₁), …, (Xₙ, εₙ)` be independent
pairs in `ℝ^p × ℝ` (`n, p, s ≥ 1`), `Yᵢ = Xᵢᵀ β₀ + εᵢ` with `β₀` vanishing outside `S`, under the
hypotheses of `meas_exists_abs_avg_mul_ge_le_of_moment` (`0 < α ≤ 2`, `r > 1`), with `Υ` and `κ`
as in `meas_exists_lasso_error_gt_le` and the sample-size condition `4U + 64 |S| U / s ≤ κ / 2`
(the analogue of (4.30)). Put
`V = lassoTruncGradientBound α r σ² K K_ε n (t + log p) +
L · lassoTailRemainderBound α r K K_ε n p`.
Then for `t, t₂ ≥ 0` and `L > 0`, with probability at least
`1 - e · e^{-t} - 1 / L - e · e^{-t₂}`, every `β̂` whose Lasso objective (4.29) with `λ = 2V` is at
most that of `β₀` satisfies `‖β̂ - β₀‖₂ ≤ 12 √|S| V / κ`.

Comparison with the paper: with `t = log (np)` the error bound is of order
`σ √(|S| log (np) / n) + K K_ε √|S| n ^ (1 / r) ((log (n + 1)) ^ (1 / α) (log (np)) ^ (1 / α*) +
L (r / (r - 1) + log (np)) ^ (1 / α)) / n`, `α* = min {α, 1}`. For `α ≤ 1` and `r ≥ 2` this is
the paper's rate `K K_ε √k (log (np)) ^ (1 / α) ((log (2n)) ^ (1 / α) + L) / n ^ (1 - 1 / r)`. For
`1 < α ≤ 2` the paper's `λₙ` rests on (E.7), which in that range does not follow from the
hypotheses used to derive it and is false without (4.30) (`not_lassoMomentGradientDeviationBound`);
here the exponent of `log (np)` in the first part is `1`.
Restricted strong convexity is as in `meas_exists_lasso_error_gt_le` (`RIPₙ(2s)`, constants
`4U`, `4U / s`). -/
theorem meas_exists_lasso_error_gt_le_of_moment {α r : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    (hr : 1 < r) {n p s : ℕ} (hn : 0 < n) (hp : 0 < p) (hs : 0 < s)
    {X : Fin n → Ω → Fin p → ℝ} {ε : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hεm : ∀ i, Measurable (ε i)) (hind : iIndepFun (fun i ω => (X i ω, ε i ω)) μ)
    {K Kε : ℝ} (hK : 0 < K) (hKε0 : 0 < Kε)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    (hKε : ∀ i, ∫⁻ ω, ENNReal.ofReal (|ε i ω| ^ r) ∂μ ≤ ENNReal.ofReal (Kε ^ r))
    (hsq : ∀ i j, Integrable (fun ω => (X i ω j * ε i ω) ^ 2) μ)
    (hcorr : ∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) {σ2 : ℝ}
    (hσ : ∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ,
      (Finset.univ.filter fun j => θ j ≠ 0).card ≤ min (2 * s) p → θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ)
    {β₀ : Fin p → ℝ} (S : Finset (Fin p)) (hβ₀ : ∀ j ∉ S, β₀ j = 0) {t t₂ L : ℝ}
    (ht : 0 ≤ t) (ht₂ : 0 ≤ t₂) (hL : 0 < L)
    (hcond : 4 * sparseGramBound α n Υ (psiExpSumConst α * √((min (2 * s) p : ℕ) : ℝ) * K)
        (t₂ + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ))) +
      64 * S.card * sparseGramBound α n Υ (psiExpSumConst α * √((min (2 * s) p : ℕ) : ℝ) * K)
        (t₂ + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ))) / s ≤
        κ / 2) :
    μ {ω | ∃ β : Fin p → ℝ,
        lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * (lassoTruncGradientBound α r σ2 K Kε n (t + Real.log p) +
              L * lassoTailRemainderBound α r K Kε n p)) β ≤
          lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * (lassoTruncGradientBound α r σ2 K Kε n (t + Real.log p) +
              L * lassoTailRemainderBound α r K Kε n p)) β₀ ∧
        12 * √S.card * (lassoTruncGradientBound α r σ2 K Kε n (t + Real.log p) +
              L * lassoTailRemainderBound α r K Kε n p) / κ <
          √((β - β₀) ⬝ᵥ (β - β₀))} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) + ENNReal.ofReal (1 / L) +
        ENNReal.ofReal (Real.exp 1 * Real.exp (-t₂)) := by
  have hindX : iIndepFun X μ :=
    hind.comp (fun _ (z : (Fin p → ℝ) × ℝ) => z.1) fun _ => measurable_fst
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0' : 0 < r.conjExponent := (Real.HolderConjugate.conjExponent hr).symm.pos
  have hV1 : 0 ≤ lassoTruncGradientBound α r σ2 K Kε n (t + Real.log p) := by
    have h1 := subWeibullVarSigmaConst_pos
    have h2 := subWeibullVarConst_pos hα
    have h3 := psiExpDomConst_pos hα
    have h4 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
    have h5 : 0 ≤ t + Real.log p := by
      have := Real.log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ p)
      linarith
    rw [lassoTruncGradientBound, lassoTruncLevel, lassoCrossMomentBound]
    positivity
  have hV2 : 0 < lassoTailRemainderBound α r K Kε n p := by
    have hnp : 0 ≤ Real.log (n * p) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hn) (by exact_mod_cast hp))
    rw [lassoTailRemainderBound]
    positivity
  have hV0 : 0 < lassoTruncGradientBound α r σ2 K Kε n (t + Real.log p) +
      L * lassoTailRemainderBound α r K Kε n p := by positivity
  exact meas_exists_lasso_error_gt_le_of_gradient hα hα2 hn hp hs ε hXm hindX hK hKX hΥ hκ0 hκ S
    hβ₀ ht₂ hcond hV0 (meas_exists_abs_avg_mul_ge_le_of_moment hα hr hn hp hXm hεm hind hK hKε0
      hKX hKε hsq hcorr hσ t hL)

end Theorem46Lasso

/-! ### Non-vacuity -/

section Example

private theorem lintegral_boolSign_rpow_le {n : ℕ} (i : Fin n) (k : Fin 3) :
    ∫⁻ ω, ENNReal.ofReal (|boolSign (ω i k)| ^ (2 : ℝ))
      ∂(Measure.pi fun _ : Fin n => rademacherMeasure 3) ≤ ENNReal.ofReal ((1 : ℝ) ^ (2 : ℝ)) := by
  simp [boolSign_abs_eq_one]

/-- **Display (E.7) in corrected form** (`meas_exists_abs_avg_mul_ge_le_of_moment`) for `n`
independent observations with Rademacher covariates `Xᵢ = (εᵢ₁, εᵢ₂)` and an independent
Rademacher error `εᵢ = εᵢ₃` (`α = 2`, `r = 2`, `K = (log 2) ^ (-1/2)`, `K_ε = 1`, `σ² = 4`). The
average `n⁻¹ ∑ᵢ Xᵢ εᵢ` is random, so the event bounded is not degenerate. -/
example {n : ℕ} (hn : 0 < n) (t : ℝ) {L : ℝ} (hL : 0 < L) :=
  meas_exists_abs_avg_mul_ge_le_of_moment (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3)
    (α := 2) (r := 2) two_pos one_lt_two (p := 2) hn two_pos
    (X := fun i ω j => boolSign (ω i (Fin.castSucc j)))
    (ε := fun i ω => boolSign (ω i (Fin.last 2))) (fun _ => measurable_of_countable _)
    (fun _ => measurable_of_countable _)
    (iIndepFun_pi (μ := fun _ : Fin n => rademacherMeasure 3)
      (X := fun _ (v : Fin 3 → Bool) =>
        ((fun j => boolSign (v (Fin.castSucc j)) : Fin 2 → ℝ), boolSign (v (Fin.last 2))))
      fun _ => (measurable_of_countable _).aemeasurable)
    (K := 1 / Real.log 2 ^ (1 / (2 : ℝ))) (Kε := 1) (by positivity) one_pos
    (fun i j => orliczNorm_psiExp_le_of_abs_le two_pos one_pos fun ω => (boolSign_abs_eq_one _).le)
    (fun i => lintegral_boolSign_rpow_le i (Fin.last 2))
    (fun _ _ => Integrable.of_finite)
    (fun j => Finset.sum_eq_zero fun i _ => by
      rw [integral_pi_rademacherMeasure_comp i
        (fun v => boolSign (v (Fin.castSucc j)) * boolSign (v (Fin.last 2))),
        integral_boolSign_mul_boolSign,
        ite_eq_right_of_eq_false _ _ (eq_false (Fin.castSucc_lt_last j).ne)])
    (σ2 := 4)
    (fun j => by
      refine avg_le_of_forall_le hn fun i => ?_
      have h := integral_sub_integral_sq_le_of_abs_le
        (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3) (c := 1)
        (Z := fun ω => boolSign (ω i (Fin.castSucc j)) * boolSign (ω i (Fin.last 2)))
        fun ω => abs_boolSign_mul_boolSign_le_one _ _
      exact h.trans (by norm_num))
    t hL

/-- **Theorem 4.6** (`meas_exists_lasso_error_gt_le_of_moment`) for the Rademacher design of
the previous example (`α = 2`, `r = 2`, `p = 2`, `s = 1`, `Υ = 16`, `κ = 1` since `Σₙ = I`,
`β₀ = 0`, `S = ∅`), under the sample-size condition, which holds for some `n` by
`exists_rademacherLassoGramBound_le`. With `t₂ = 0` the probability bound exceeds `1`, so this
example only checks that the hypotheses can be discharged; versions with `t₂ = 3`, whose probability
bound is below `1` for every `n ≥ 2` satisfying the sample-size condition, are in
`EmpiricalProcess.SubWeibull.VarianceSqrtSix`. -/
example {n : ℕ} (hn : 0 < n) {t L : ℝ} (ht : 0 ≤ t) (hL : 0 < L)
    (hcond : 4 * rademacherLassoGramBound n + 64 * ((∅ : Finset (Fin 2)).card : ℝ) *
      rademacherLassoGramBound n / ((1 : ℕ) : ℝ) ≤ 1 / 2) :=
  meas_exists_lasso_error_gt_le_of_moment (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3)
    (α := 2) (r := 2) two_pos le_rfl one_lt_two (p := 2) (s := 1) hn two_pos one_pos
    (X := fun i ω j => boolSign (ω i (Fin.castSucc j)))
    (ε := fun i ω => boolSign (ω i (Fin.last 2))) (fun _ => measurable_of_countable _)
    (fun _ => measurable_of_countable _)
    (iIndepFun_pi (μ := fun _ : Fin n => rademacherMeasure 3)
      (X := fun _ (v : Fin 3 → Bool) =>
        ((fun j => boolSign (v (Fin.castSucc j)) : Fin 2 → ℝ), boolSign (v (Fin.last 2))))
      fun _ => (measurable_of_countable _).aemeasurable)
    (K := 1 / Real.log 2 ^ (1 / (2 : ℝ))) (Kε := 1) (by positivity) one_pos
    (fun i j => orliczNorm_psiExp_le_of_abs_le two_pos one_pos fun ω => (boolSign_abs_eq_one _).le)
    (fun i => lintegral_boolSign_rpow_le i (Fin.last 2))
    (fun _ _ => Integrable.of_finite)
    (fun j => Finset.sum_eq_zero fun i _ => by
      rw [integral_pi_rademacherMeasure_comp i
        (fun v => boolSign (v (Fin.castSucc j)) * boolSign (v (Fin.last 2))),
        integral_boolSign_mul_boolSign,
        ite_eq_right_of_eq_false _ _ (eq_false (Fin.castSucc_lt_last j).ne)])
    (σ2 := 4)
    (fun j => by
      refine avg_le_of_forall_le hn fun i => ?_
      have h := integral_sub_integral_sq_le_of_abs_le
        (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3) (c := 1)
        (Z := fun ω => boolSign (ω i (Fin.castSucc j)) * boolSign (ω i (Fin.last 2)))
        fun ω => abs_boolSign_mul_boolSign_le_one _ _
      exact h.trans (by norm_num))
    (Υ := 16)
    (fun θ _ hθ => by
      refine avg_le_of_forall_le hn fun i => ?_
      have h := integral_sub_integral_sq_le_of_abs_le
        (μ := Measure.pi fun _ : Fin n => rademacherMeasure 3) (c := 2)
        (Z := fun ω => ((fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ) ^ 2) fun ω => by
          have h1 := abs_sum_boolSign_mul_le (fun j => ω i (Fin.castSucc j)) hθ
          have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          rw [abs_pow]
          calc |(fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ| ^ 2 ≤ √2 ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = 2 := h2
      exact h.trans (by norm_num))
    one_pos
    (fun θ => by
      rw [dotProduct_averageGramMatrix_mulVec (fun _ _ _ => Integrable.of_finite)]
      have hi : ∀ i, ∫ ω, ((fun j => boolSign (ω i (Fin.castSucc j))) ⬝ᵥ θ) ^ 2
          ∂(Measure.pi fun _ : Fin n => rademacherMeasure 3) = θ ⬝ᵥ θ := by
        intro i
        rw [integral_pi_rademacherMeasure_comp i
          (fun v => ((fun j => boolSign (v (Fin.castSucc j))) ⬝ᵥ θ) ^ 2)]
        simp only [dotProduct, Fin.sum_univ_two]
        rw [integral_sq_boolSign_add_boolSign (by decide :
          (Fin.castSucc (0 : Fin 2) : Fin 3) ≠ Fin.castSucc 1)]
        ring
      simp only [hi]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hn0, one_mul])
    (β₀ := 0) ∅ (fun j _ => rfl) ht le_rfl hL hcond

end Example

/-! ### The printed display (E.7) does not follow from its hypotheses for `α > 1` -/

/-- **Display (E.7)** of the proof of Theorem 4.6 (p. 1450) with arbitrary constants `c₁` (the
paper's `7√2`) and `C` (the paper's `C_α`): for all `r ≥ 2`, `n ≥ 2`, `p ≥ 1` and independent
pairs `(Xᵢ, εᵢ)` in `ℝ^p × ℝ` with `‖Xᵢ(j)‖_{ψ_α} ≤ K`, `‖εᵢ‖_r ≤ K_ε`, `∑ᵢ E Xᵢ(j) εᵢ = 0` and
`σ² ≥ max_j n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ)`, and every `L ≥ 1`, with probability at least
`1 - 3 (np)⁻¹ - L⁻¹`,
`‖n⁻¹ ∑ᵢ εᵢ Xᵢ‖_∞ ≤ c₁ σ √(log (np) / n) +
C K K_ε (log (np)) ^ (1 / α) ((log (2n)) ^ (1 / α) + L) / n ^ (1 - 1 / r)`.
As for `LassoGradientDeviationBound`, for `c₁ ≥ 0` the paper's version (with `σ²` the maximum)
implies this one. -/
def LassoMomentGradientDeviationBound (α c₁ C : ℝ) : Prop :=
  ∀ r : ℝ, 2 ≤ r → ∀ n p : ℕ, 2 ≤ n → 0 < p →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Fin p → ℝ) (ε : Fin n → Ω → ℝ),
    (∀ i, Measurable (X i)) → (∀ i, Measurable (ε i)) →
    iIndepFun (fun i ω => (X i ω, ε i ω)) μ →
    ∀ K Kε : ℝ, 0 < K → 0 < Kε →
    (∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K) →
    (∀ i, ∫⁻ ω, ENNReal.ofReal (|ε i ω| ^ r) ∂μ ≤ ENNReal.ofReal (Kε ^ r)) →
    (∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) →
    ∀ σ2 : ℝ,
    (∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2) →
    ∀ L : ℝ, 1 ≤ L →
    μ {ω | ∃ j, c₁ * √σ2 * √(Real.log (n * p) / n) +
        C * K * Kε * Real.log (n * p) ^ (1 / α) * (Real.log (2 * n) ^ (1 / α) + L) /
          (n : ℝ) ^ (1 - 1 / r) <
      |(∑ i, ε i ω * X i ω j) / n|} ≤ ENNReal.ofReal (3 / (n * p)) + ENNReal.ofReal (1 / L)

open LassoCounterexample in
/-- **The printed display (E.7) does not follow from the hypotheses used to derive it**, for
every `α > 1` (in particular `1 < α ≤ 2`) and whatever the constants. The counterexample is the
one of `not_lassoGradientDeviationBound` (`K = 2`, `K_ε = 1`, `σ² = 2 / n`,
`p = nⁿ`, `εᵢ = 1`) with `r = 2α / (α - 1) ≥ 4` and `L = 2`: the printed bound is of order
`(n log n) ^ (1 / α) (log n) ^ (1 / α) n ^ (1 / r) / n → 0`, while the coordinate `u = ω` has
average `1 - 1 / n` on every outcome. Only (E.7) is refuted formally; since `|εᵢ| = 1 <
C_{n,ε} = 8` in the example, the remainder `Sᵢ⁽²⁾` vanishes and (E.5) reduces to (E.7). The proof
of (E.5) applies Theorem 3.4 with the exponent `1 / α` on `log (np)`; Theorem 3.4 gives
`1 / min {α, 1} = 1` for `α > 1` (`meas_exists_abs_avg_mul_ge_le_of_moment`). The example
violates the restricted eigenvalue condition (4.30) (its `Σₙ` is singular), so it does not refute
(E.7) under the full hypotheses of Theorem 4.6, nor the final display of Theorem 4.6. -/
theorem not_lassoMomentGradientDeviationBound {α : ℝ} (hα1 : 1 < α) (c₁ C : ℝ) :
    ¬ LassoMomentGradientDeviationBound α c₁ C := by
  intro h
  set a := 1 / α with ha_def
  have ha : 0 < a := by positivity
  have ha1 : a < 1 := by rw [ha_def, div_lt_one (by linarith)]; exact hα1
  set r := 2 / (1 - a) with hr_def
  have hr2 : 2 ≤ r := by
    rw [hr_def, le_div_iff₀ (by linarith)]
    linarith
  have hb : 0 ≤ 1 / r := by positivity
  have hab : a + 1 / r < 1 := by
    rw [hr_def, one_div_div]
    linarith
  obtain ⟨n, hn2, hlt⟩ := exists_nat_threshold_lt ha hb hab (abs_nonneg c₁)
    (by positivity : (0 : ℝ) ≤ 6 * |C|)
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnr0 : (0 : ℝ) < n := by linarith
  have hr0 : 0 < r := by linarith
  have hP := h r hr2 n (n ^ n) hn2 (by positivity) (Fin n → Fin n)
    (matchMeasure n) (matchCovariate n) (fun _ _ => (1 : ℝ)) (fun _ => measurable_of_finite _)
    (fun _ => measurable_const) (iIndepFun_matchCovariate n) 2 1 two_pos one_pos
    (fun i j => orliczNorm_psiExp_le_two_of_abs_le_one hα1.le fun ω =>
      abs_matchCovariate_le n i ω j)
    (fun i => by simp)
    (fun j => Finset.sum_eq_zero fun i _ => by
      simp only [mul_one]
      exact integral_matchCovariate n i j)
    (2 / n) (fun j => by
      simp only [mul_one, integral_matchCovariate, sub_zero]
      rw [div_le_div_iff_of_pos_right hnr0]
      calc ∑ i, ∫ ω, matchCovariate n i ω j ^ 2 ∂matchMeasure n ≤ ∑ _i : Fin n, 2 / (n : ℝ) :=
            Finset.sum_le_sum fun i _ => integral_matchCovariate_sq_le n i j
        _ = 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp)
    2 one_le_two
  have hthr : ∀ ω : Fin n → Fin n, c₁ * √(2 / (n : ℝ)) *
      √(Real.log (n * ((n ^ n : ℕ) : ℝ)) / n) + C * 2 * 1 *
        Real.log (n * ((n ^ n : ℕ) : ℝ)) ^ (1 / α) * (Real.log (2 * n) ^ (1 / α) + 2) /
          (n : ℝ) ^ (1 - 1 / r) <
      |(∑ i, 1 * matchCovariate n i ω (matchEquiv n ω)) / n| := by
    intro ω
    simp only [one_mul]
    have havg := avg_matchCovariate_self n ω
    simp only [mul_one] at havg
    rw [havg]
    have hL : Real.log (n * ((n ^ n : ℕ) : ℝ)) = ((n : ℝ) + 1) * Real.log n := by
      push_cast
      rw [Real.log_mul hnr0.ne' (by positivity), Real.log_pow]
      ring
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have hlog2n : 1 ≤ Real.log (2 * n) := by
      have h4 : Real.log 4 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
      have : (1 : ℝ) < Real.log 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        have := Real.log_two_gt_d9
        push_cast
        linarith
      linarith
    have hpow1 : 1 ≤ Real.log (2 * n) ^ a := Real.one_le_rpow hlog2n ha.le
    have h1 : c₁ * √(2 / (n : ℝ)) * √(Real.log (n * ((n ^ n : ℕ) : ℝ)) / n) ≤
        |c₁| * √(2 * ((n : ℝ) + 1) * Real.log n) / n := by
      rw [mul_assoc, sqrt_two_div_mul_sqrt_log_eq hn0, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self c₁) (by positivity)
    have hden : 1 / (n : ℝ) ^ (1 - 1 / r) = (n : ℝ) ^ (1 / r) / n := by
      rw [Real.rpow_sub hnr0, Real.rpow_one]
      field_simp
    have h2 : C * 2 * 1 * Real.log (n * ((n ^ n : ℕ) : ℝ)) ^ a * (Real.log (2 * n) ^ a + 2) /
        (n : ℝ) ^ (1 - 1 / r) ≤
        6 * |C| * Real.log (2 * n) ^ a * (((n : ℝ) + 1) * Real.log n) ^ a *
          (n : ℝ) ^ (1 / r) / n := by
      rw [hL]
      have hA : 0 ≤ (((n : ℝ) + 1) * Real.log n) ^ a := by positivity
      have hB : Real.log (2 * n) ^ a + 2 ≤ 3 * Real.log (2 * n) ^ a := by linarith
      have hN : 0 ≤ (n : ℝ) ^ (1 / r) / n := by positivity
      calc C * 2 * 1 * (((n : ℝ) + 1) * Real.log n) ^ a * (Real.log (2 * n) ^ a + 2) /
            (n : ℝ) ^ (1 - 1 / r)
          = C * (2 * (((n : ℝ) + 1) * Real.log n) ^ a * (Real.log (2 * n) ^ a + 2) *
              (1 / (n : ℝ) ^ (1 - 1 / r))) := by ring
        _ ≤ |C| * (2 * (((n : ℝ) + 1) * Real.log n) ^ a * (Real.log (2 * n) ^ a + 2) *
              (1 / (n : ℝ) ^ (1 - 1 / r))) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * (2 * (((n : ℝ) + 1) * Real.log n) ^ a * (3 * Real.log (2 * n) ^ a) *
              (1 / (n : ℝ) ^ (1 - 1 / r))) := by gcongr
        _ = _ := by rw [hden]; ring
    have h3 : (1 : ℝ) / 2 ≤ |1 - 1 / (n : ℝ)| := by
      rw [abs_of_nonneg (by rw [sub_nonneg, div_le_one hnr0]; linarith)]
      have : 1 / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hnr0 two_pos]
        linarith
      linarith
    linarith
  have huniv : {ω | ∃ j, c₁ * √(2 / (n : ℝ)) * √(Real.log (n * ((n ^ n : ℕ) : ℝ)) / n) +
      C * 2 * 1 * Real.log (n * ((n ^ n : ℕ) : ℝ)) ^ (1 / α) * (Real.log (2 * n) ^ (1 / α) + 2) /
        (n : ℝ) ^ (1 - 1 / r) < |(∑ i, 1 * matchCovariate n i ω j) / n|} = Set.univ :=
    Set.eq_univ_of_forall fun ω => ⟨matchEquiv n ω, hthr ω⟩
  rw [huniv, measure_univ] at hP
  have hbig : (8 : ℝ) ≤ n * ((n ^ n : ℕ) : ℝ) := by
    push_cast
    have : (4 : ℝ) ≤ (n : ℝ) ^ n := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (n : ℝ) ^ 2 := by gcongr
        _ ≤ (n : ℝ) ^ n := pow_le_pow_right₀ (by linarith) hn2
    nlinarith
  have h3 : 3 / (n * ((n ^ n : ℕ) : ℝ)) + 1 / 2 < 1 := by
    have : 3 / (n * ((n ^ n : ℕ) : ℝ)) ≤ 3 / 8 := div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) hbig
    linarith
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hP
  exact absurd hP (not_le.2 ((ENNReal.ofReal_lt_one).2 h3))

end EmpiricalProcess
