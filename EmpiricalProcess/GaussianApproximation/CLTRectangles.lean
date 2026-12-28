/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.CLTRateApplications

/-!
# Proposition 2.1 and Lemma C.1 of [CCK17]

Continuation of `EmpiricalProcess.GaussianApproximation.CLTRateApplications`. Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: Theorem 2.1, (6)–(7), p. 2313; (M.1), (M.2),
(E.1), (E.2), `D_n^{(1)}`, `D_{n,q}^{(2)}` (9) and Proposition 2.1, p. 2314; Lemma C.1 and its
proof, p. 2332; proof of Proposition 2.1 with (32), p. 2332, case (E.1), p. 2333, case (E.2) with
(33) and `L̄ₙ = Bₙ + Bₙ²/(n^{1/2-2/q} log^{1/2} p)`, pp. 2333–2334, including the bound
`E[|Z|³ 1{|Z| > t}] ≤ t^{3-q} E|Z|^q`, p. 2334.

## Main results

1. **Lemma C.1** (`setIntegral_pow_three_le_of_exp_tail`): if `ξ ≥ 0` and
   `P(ξ > x) ≤ A e^{-x/B}` for all `x ≥ 0` (`A ≥ 0`, `B > 0`), then `ξ³` is integrable on
   `{ξ > t}` and `E[ξ³ 1{ξ > t}] ≤ 6A (t + B)³ e^{-t/B}` for `t ≥ 0` (layer-cake formula and an
   explicit antiderivative). Its polynomial analogue (`setIntegral_pow_three_le_of_rpow`):
   `E[ξ³ 1{ξ > t}] ≤ t^{3-q} E ξ^q` for `t > 0`, `q ≥ 3`.
2. **Tail functionals in terms of moments** (stated for `tailMoment`, i.e. `M_{n,X}`, at any
   threshold `T`): `tailMoment_le_of_exp` (`E e^{|Xᵢⱼ|/B} ≤ a` gives
   `M ≤ 48 p a B³ e^{-T/(2B)}`), `tailMoment_le_of_gaussCopy` (centered Gaussian `Yᵢ` with
   `E Yᵢⱼ² = E Xᵢⱼ² ≤ v` gives `M ≤ 96 p e^{v/(2B²)} B³ e^{-T/(2B)}`), `tailMoment_le_of_rpow`
   (`E (maxⱼ|Xᵢⱼ|/B)^q ≤ a` gives `M ≤ a B³ (T/B)^{3-q}`). No independence across coordinates
   is used.
3. **The threshold** (`threshold_pow_three`): `T = √n/(4 φₙ log p)` with [CCK17]'s
   `φₙ = K⁻¹ (L̄ₙ² log⁴ p/n)^{-1/6}` satisfies `T³ = (K/4)³ L̄ₙ n/log p`; the reduction (32)
   (`mul_exp_neg_le_of_small`): if `B² log⁷(pn)/n` is small then `T ≥ 2B log(pn)`, so
   `p B² e^{-T/(2B)} ≤ B² log⁷(pn)/n`.
4. **Proposition 2.1, case (E.1)** (`abs_rect_sub_le_of_expMoment`): under (M.1), the `k = 1` part
   of (M.2) and (E.1), for every rectangle,
   `|P(a ≤ S^X ≤ c) − P(a ≤ S^Y ≤ c)| ≤ C₁(b) (B² log⁷(pn)/n)^{1/6}`, `C₁ = rectCLTConstExp`.
5. **Proposition 2.1, case (E.2)** (`abs_rect_sub_le_of_polyMoment`): under (M.1), the `k = 1` part
   of (M.2) and (E.2) with `q ≥ 3`, the bound `C₂(b, q) (D_n^{(1)} + D_{n,q}^{(2)})`,
   `C₂ = rectCLTConstPoly`.
6. **Non-vacuity** (`radGaussCopy_abs_rect_sub_le_of_expMoment`,
   `radGaussCopy_abs_rect_sub_le_of_polyMoment`): Rademacher `Xᵢ` against standard Gaussian `Yᵢ`,
   `Wᵢ` satisfy all hypotheses of item 4 with `b = 1`, `B = 2`, and of item 5 with `b = 1`, `B = 2`,
   `q = 3` (`‖Xᵢ‖ ≤ 1` a.s.).

## Deviations and conventions (the library's own)

* **Setting.** As in `abs_rect_sub_le_rate_gaussCopy`: `X₁, …, Xₙ, Y₁, …, Yₙ, W₁, …, Wₙ`
  independent, `Yᵢ` centered Gaussian with the covariance of `Xᵢ`, `Wᵢ =ᵈ Yᵢ` on the same space
  ([CCK17], proof of Lemma 5.1); closed rectangles with finite endpoints; `log p ≥ 1`. The
  statements are per rectangle, which is equivalent to the supremum `ρₙ(A^{re})`. For endpoints
  in `[−∞, ∞]` see `EmpiricalProcess.GaussianApproximation.RectExtended`
  (`abs_rect_sub_le_extRect_of_expMoment`, `abs_rect_sub_le_extRect_of_polyMoment`).
* **Hypotheses dropped or weakened.** Only the `k = 1` part of (M.2) is used (`k = 2` is not
  needed for Proposition 2.1); [CCK17]'s `Bₙ ≥ 1` is replaced by `B > 0`; Lemma C.1 allows
  `A ≥ 0`. Integrability in (E.1), (E.2) is explicit (Lean's integral of a non-integrable
  function is `0`).
* **Range of `q`.** (E.2) is assumed with `q ≥ 3`. [CCK17] state Proposition 2.1 for `q > 0`,
  but their proof covers only `q ≥ 3`: the step `E[|Z|³ 1{|Z| > t}] ≤ t^{3-q} E|Z|^q`,
  p. 2334, is false for `q < 3`. For `q ≤ 2` the claim is trivial when `Bₙ ≥ 1` and
  `log(pn) ≥ 1` (then `D_{n,q}^{(2)} ≥ 1`). The range `2 ≤ q < 3` is proved by a truncation
  argument in `EmpiricalProcess.GaussianApproximation.CLTRectanglesTruncated`
  (`abs_rect_sub_le_of_polyMoment_of_two_le`; all `q > 0` with `Bₙ ≥ 1`:
  `abs_rect_sub_le_of_polyMoment_of_pos`).
* **Route in case (E.1).** [CCK17] combine the `ψ₁` maximal inequality (van der Vaart and
  Wellner, Lemma 2.2.2) with Lemma C.1 to get `M_{n,X}(φₙ) ≲ (√n/(φₙ log p) + Bₙ log p)³
  exp(−√n/(4C₂ φₙ Bₙ log² p))`. Here the pointwise bound
  `x³ 1{x > T} ≤ 48 B³ e^{-T/(2B)} ∑ⱼ e^{|xⱼ|/B}` (`pow_three_le_mul_exp_div`,
  `exp_norm_div_le_sum`) gives a union-bound version with a factor `p` and rate `e^{-T/(2B)}`,
  which (32) absorbs as in [CCK17] (`T ≥ 2B log(pn)`). Lemma C.1 is proved but not needed. The
  Gaussian term uses the moment generating function (`integral_exp_abs_div_le_of_hasGaussianLaw`)
  with `E Xᵢⱼ² ≤ 4B²`, which follows from (E.1) or (E.2).
* **Route in case (E.2).** `L̄ₙ = B + λ` with `λ = D₂³ √n/(log p)^{7/2}`,
  `D₂ = D_{n,q}^{(2)}`; this is [CCK17]'s choice multiplied by `(log(pn)/log p)³ ≥ 1`, which
  makes the leading term exactly `D₂` (`lam_sq_mul_div`, `mainTerm_le_of_lam`). The exponent
  identity behind `M_{n,X}(φₙ)/L̄ₙ ≲ D₂^{q/2}/log p` is checked in logarithms
  (`polyTail_exponent_le`). Reductions (32)–(33) become the case split "`B² log⁷(pn)/n ≤ c(b)` and
  `D₂ ≤ 1`, or the bound exceeds `1`".
* **Constants.** `rectCLTKey b = 8 keyConst((√2 + 2)/√b)`, `c₀ = 1 + 12√3`,
  `rectCLTSmall b = min(1, (K'/4)³ c₀/8)`, `rectCLTConstExp`, `rectCLTConstPoly`, `48`, `96`, `e²`
  are the library's own; [CCK17] assert constants depending only on `b` (and `q`). They are explicit
  functions of `b` (and `q`).

## Not formalized

* Here: (E.2) with `q < 3`. It is proved in
  `EmpiricalProcess.GaussianApproximation.CLTRectanglesTruncated` for `q ≥ 2`, and for all `q > 0`
  when `B ≥ 1`; only `0 < q < 2` with `B < 1` remains.
* The `ψ₁` maximal inequality route of [CCK17] (Lemma 2.2.2 of van der Vaart and Wellner); the
  union-bound route replaces it.

Rectangles with infinite endpoints are covered in
`EmpiricalProcess.GaussianApproximation.RectExtended` (`abs_rect_sub_le_extRect_of_expMoment`,
`abs_rect_sub_le_extRect_of_polyMoment`).

## Continued in

* `EmpiricalProcess.GaussianApproximation.CLTConvex` (§3: Proposition 3.1; Proposition 3.2, Step 1).
-/

namespace EmpiricalProcess
namespace HighDimCLT

open MeasureTheory ProbabilityTheory Real Set HighDimCLT HighDimCLTRate HighDimCLTGaussian
  HighDimCLTRateApplications
open scoped ENNReal NNReal

/-! ### Pointwise bounds -/

section Pointwise

/-- Pointwise: for `0 ≤ x`, `T ≤ x` and `B > 0`, `x³ ≤ 48 B³ e^{-T/(2B)} e^{x/B}`. -/
lemma pow_three_le_mul_exp_div {x T B : ℝ} (hx : 0 ≤ x) (hTx : T ≤ x) (hB : 0 < B) :
    x ^ 3 ≤ 48 * B ^ 3 * rexp (-(T / (2 * B))) * rexp (x / B) := by
  have h1 : (x / (2 * B)) ^ 3 / 6 ≤ rexp (x / (2 * B)) := by
    have := Real.pow_div_factorial_le_exp (x := x / (2 * B)) (by positivity) 3
    simpa [Nat.factorial] using this
  have h2 : rexp (x / (2 * B)) ≤ rexp (-(T / (2 * B))) * rexp (x / B) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : T / (2 * B) ≤ x / (2 * B) := div_le_div_of_nonneg_right hTx (by positivity)
    have e : x / B = 2 * (x / (2 * B)) := by field_simp
    linarith
  have e : x ^ 3 = 48 * B ^ 3 * ((x / (2 * B)) ^ 3 / 6) := by field_simp; ring
  rw [e, mul_assoc (48 * B ^ 3) (rexp _)]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

/-- In the sup norm, `e^{‖x‖/B} ≤ ∑ⱼ e^{|xⱼ|/B}` (`p ≥ 1`, `B > 0`). -/
lemma exp_norm_div_le_sum {p : ℕ} [NeZero p] {B : ℝ} (hB : 0 < B) (x : Fin p → ℝ) :
    rexp (‖x‖ / B) ≤ ∑ j, rexp (|x j| / B) := by
  obtain ⟨j, hj⟩ := exists_norm_le_abs x
  calc rexp (‖x‖ / B) ≤ rexp (|x j| / B) :=
        Real.exp_le_exp.2 (div_le_div_of_nonneg_right hj hB.le)
    _ ≤ _ := Finset.single_le_sum (f := fun j => rexp (|x j| / B)) (fun j _ => by positivity)
        (Finset.mem_univ j)

/-- Averages: `n⁻¹ ∑ᵢ fᵢ ≤ R` if every `fᵢ ≤ R` and `n > 0`. -/
lemma inv_mul_sum_le_of_forall_le {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ} {R : ℝ} (h : ∀ i, f i ≤ R) :
    (n : ℝ)⁻¹ * ∑ i, f i ≤ R := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [inv_mul_le_iff₀ hn']
  calc ∑ i, f i ≤ ∑ _i : Fin n, R := Finset.sum_le_sum fun i _ => h i
    _ = n * R := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Pointwise

/-! ### Lemma C.1 of [CCK17] -/

section LemmaC1

open Filter Topology

/-- `s^k e^{-s/B} → 0` as `s → ∞` (`B > 0`). -/
lemma tendsto_pow_mul_exp_neg_div {B : ℝ} (hB : 0 < B) (k : ℕ) :
    Tendsto (fun s : ℝ => s ^ k * rexp (-(s / B))) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.atTop_div_const hB)
  have h2 := h.const_mul (B ^ k)
  rw [mul_zero] at h2
  refine h2.congr fun s => ?_
  simp only [Function.comp_apply, id]
  rw [div_pow]; field_simp

/-- The antiderivative used in Lemma C.1: `g(s) = -3AB e^{-s/B}(s² + 2Bs + 2B²)` has derivative
`3A s² e^{-s/B}`. -/
lemma hasDerivAt_layerC1 {A B : ℝ} (hB : 0 < B) (s : ℝ) :
    HasDerivAt (fun s => -(3 * A * B) * rexp (-(s / B)) * (s ^ 2 + 2 * B * s + 2 * B ^ 2))
      (3 * A * s ^ 2 * rexp (-(s / B))) s := by
  have he : HasDerivAt (fun s => rexp (-(s / B))) (rexp (-(s / B)) * (-(1 / B))) s := by
    have := ((hasDerivAt_id s).div_const B).neg.exp
    simpa using this
  have hq : HasDerivAt (fun s => s ^ 2 + 2 * B * s + 2 * B ^ 2) (2 * s + 2 * B) s := by
    have := ((hasDerivAt_pow 2 s).add ((hasDerivAt_id' s).const_mul (2 * B))).add_const
      (2 * B ^ 2)
    convert this using 1; norm_num
  convert (he.const_mul (-(3 * A * B))).mul hq using 1
  field_simp
  ring

/-- `∫_{(t,∞)} 3A s² e^{-s/B} ds = 3AB e^{-t/B}(t² + 2Bt + 2B²)`, and the integrand is
integrable on `(t, ∞)`. -/
lemma integral_Ioi_layerC1 {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (t : ℝ) :
    IntegrableOn (fun s => 3 * A * s ^ 2 * rexp (-(s / B))) (Ioi t) ∧
    ∫ s in Ioi t, 3 * A * s ^ 2 * rexp (-(s / B))
      = 3 * A * B * rexp (-(t / B)) * (t ^ 2 + 2 * B * t + 2 * B ^ 2) := by
  have hlim : Tendsto (fun s => -(3 * A * B) * rexp (-(s / B)) * (s ^ 2 + 2 * B * s + 2 * B ^ 2))
      atTop (𝓝 0) := by
    have h2 := tendsto_pow_mul_exp_neg_div hB 2
    have h1 := tendsto_pow_mul_exp_neg_div hB 1
    have h0 := tendsto_pow_mul_exp_neg_div hB 0
    have := ((h2.add (h1.const_mul (2 * B))).add (h0.const_mul (2 * B ^ 2))).const_mul
      (-(3 * A * B))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun s => ?_
    ring
  have hd : ∀ x ∈ Ici t, HasDerivAt
      (fun s => -(3 * A * B) * rexp (-(s / B)) * (s ^ 2 + 2 * B * s + 2 * B ^ 2))
      (3 * A * x ^ 2 * rexp (-(x / B))) x := fun x _ => hasDerivAt_layerC1 hB x
  have hpos : ∀ x ∈ Ioi t, 0 ≤ 3 * A * x ^ 2 * rexp (-(x / B)) := fun x _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **[CCK17], Lemma C.1, p. 2332.** Let `ξ ≥ 0` be a random variable with
`P(ξ > x) ≤ A e^{-x/B}` for all `x ≥ 0`, where `A ≥ 0`, `B > 0`. Then for every `t ≥ 0`,
`E[ξ³ 1{ξ > t}] ≤ 6A (t + B)³ e^{-t/B}`.

The proof is [CCK17]'s: the layer-cake formula
`E[ξ³ 1{ξ > t}] = ∫₀^∞ 3s² P(ξ 1{ξ > t} > s) ds` (Mathlib's
`lintegral_comp_eq_lintegral_meas_lt_mul`), the bound `P(ξ > max(s, t)) ≤ A e^{-max(s,t)/B}`,
and `∫_t^∞ 3s² e^{-s/B} ds = 3B e^{-t/B}(t² + 2Bt + 2B²)` (by the fundamental theorem of
calculus, `integral_Ioi_layerC1`), giving
`A e^{-t/B}(t³ + 3Bt² + 6B²t + 6B³) ≤ 6A(t + B)³ e^{-t/B}`. ([CCK17] assume `A > 0`.) The
same bound on the lower Lebesgue integral also gives the integrability of `ξ³` on `{ξ > t}`,
which is returned as the first component. -/
theorem setIntegral_pow_three_le_of_exp_tail {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hξ0 : ∀ ω, 0 ≤ ξ ω) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (htail : ∀ x, 0 ≤ x → P.real {ω | x < ξ ω} ≤ A * rexp (-(x / B))) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun ω => ξ ω ^ 3) {ω | t < ξ ω} P ∧
    ∫ ω in {ω | t < ξ ω}, ξ ω ^ 3 ∂P ≤ 6 * A * (t + B) ^ 3 * rexp (-(t / B)) := by
  set S := {ω | t < ξ ω} with hS_def
  have hS : MeasurableSet S := measurableSet_lt measurable_const hξ
  set f : Ω → ℝ := S.indicator ξ with hf_def
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => Set.indicator_nonneg (fun ω _ => hξ0 ω) ω
  have hfm : Measurable f := hξ.indicator hS
  have hcube : ∀ ω, f ω ^ 3 = S.indicator (fun ω => ξ ω ^ 3) ω := fun ω => by
    by_cases h : ω ∈ S <;> simp [hf_def, h]
  have hlhs : ∫ ω in S, ξ ω ^ 3 ∂P = ∫ ω, f ω ^ 3 ∂P := by
    rw [← integral_indicator hS]; simp_rw [hcube]
  set R := 6 * A * (t + B) ^ 3 * rexp (-(t / B))
  have hR : 0 ≤ R := by positivity
  have hlint : ∫⁻ ω, ENNReal.ofReal (f ω ^ 3) ∂P ≤ ENNReal.ofReal R := by
    -- the layer-cake formula
    have hint : ∀ ω, ∫ s in (0 : ℝ)..f ω, 3 * s ^ 2 = f ω ^ 3 := fun ω => by
      rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    have hlc := lintegral_comp_eq_lintegral_meas_lt_mul P (ae_of_all _ hf0) hfm.aemeasurable
      (g := fun s => 3 * s ^ 2) (fun _ _ => (by fun_prop : Continuous fun s : ℝ => 3 * s ^ 2)
        |>.intervalIntegrable _ _) (ae_of_all _ fun s => by positivity)
    simp only [hint] at hlc
    rw [hlc]
    set G : ℝ → ℝ := fun s => 3 * A * s ^ 2 * rexp (-(max s t / B)) with hG
    have hGm : Measurable G := by
      have : Continuous G := by fun_prop
      exact this.measurable
    -- the tail bound under the layer-cake integral
    have hle : ∀ s ∈ Ioi (0 : ℝ),
        P {a | s < f a} * ENNReal.ofReal (3 * s ^ 2) ≤ ENNReal.ofReal (G s) := by
      intro s hs
      have hs0 : (0 : ℝ) < s := hs
      have hset : {a | s < f a} = {a | max s t < ξ a} := by
        ext a
        simp only [Set.mem_ofPred_eq, hf_def, hS_def, max_lt_iff]
        by_cases h : t < ξ a
        · rw [Set.indicator_of_mem (by exact h)]; tauto
        · rw [Set.indicator_of_notMem (by exact h)]
          constructor
          · intro h'; exact absurd h' (not_lt.2 hs0.le)
          · intro h'; exact absurd h'.2 h
      rw [hset, ← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have := htail (max s t) (le_max_of_le_right ht)
      calc P.real {a | max s t < ξ a} * (3 * s ^ 2)
          ≤ A * rexp (-(max s t / B)) * (3 * s ^ 2) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = G s := by rw [hG]; ring
    refine (setLIntegral_mono hGm.ennreal_ofReal hle).trans ?_
    rw [← Set.Ioc_union_Ioi_eq_Ioi ht, lintegral_union measurableSet_Ioi
      (Set.Ioc_disjoint_Ioi_same)]
    -- the part `(0, t]`
    have h1 : ∫⁻ s in Ioc 0 t, ENNReal.ofReal (G s)
        = ENNReal.ofReal (A * t ^ 3 * rexp (-(t / B))) := by
      have hcongr : ∀ s ∈ Ioc 0 t, G s = 3 * A * rexp (-(t / B)) * s ^ 2 := fun s hs => by
        rw [hG]; simp only; rw [max_eq_right hs.2]; ring
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun s hs => by rw [hcongr s hs]),
        ← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul,
          integral_pow]
        ring
      · exact ((by fun_prop : Continuous fun s : ℝ => 3 * A * rexp (-(t / B)) * s ^ 2)
          |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s _ => by positivity)
    -- the part `(t, ∞)`
    obtain ⟨hI, hval⟩ := integral_Ioi_layerC1 hA hB t
    have h2 : ∫⁻ s in Ioi t, ENNReal.ofReal (G s)
        = ENNReal.ofReal (3 * A * B * rexp (-(t / B)) * (t ^ 2 + 2 * B * t + 2 * B ^ 2)) := by
      have hcongr : ∀ s ∈ Ioi t, G s = 3 * A * s ^ 2 * rexp (-(s / B)) := fun s hs => by
        rw [hG]; simp only; rw [max_eq_left (le_of_lt hs)]
      rw [setLIntegral_congr_fun measurableSet_Ioi (fun s hs => by rw [hcongr s hs]),
        ← ofReal_integral_eq_lintegral_ofReal hI
          ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s _ => by positivity)), hval]
    rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hE : 0 ≤ A * rexp (-(t / B)) := by positivity
    have : A * t ^ 3 * rexp (-(t / B)) + 3 * A * B * rexp (-(t / B))
        * (t ^ 2 + 2 * B * t + 2 * B ^ 2)
        = A * rexp (-(t / B)) * (t ^ 3 + 3 * B * t ^ 2 + 6 * B ^ 2 * t + 6 * B ^ 3) := by ring
    rw [this]
    have e : R = A * rexp (-(t / B)) * (6 * (t + B) ^ 3) := by rw [show R = _ from rfl]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hE
    nlinarith [mul_nonneg ht hB.le, mul_nonneg (mul_nonneg ht ht) hB.le,
      mul_nonneg (mul_nonneg ht hB.le) hB.le, pow_nonneg ht 3]
  have hf3 : 0 ≤ᵐ[P] fun ω => f ω ^ 3 := ae_of_all _ fun ω => by have := hf0 ω; positivity
  have hfi : Integrable (fun ω => f ω ^ 3) P :=
    ⟨(hfm.pow_const 3).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hf3).2 (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff hS]
    exact hfi.congr (ae_of_all _ fun ω => hcube ω)
  · rw [hlhs, integral_eq_lintegral_of_nonneg_ae hf3 (hfm.pow_const 3).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hR hlint

end LemmaC1

/-! ### Tail functionals from exponential moments -/

section ExpTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ} [NeZero p]

/-- **Truncated third moment of the maximum from exponential moments of the coordinates.** If
`E e^{|Zⱼ|/B} ≤ a` for every coordinate `j` of a random vector `Z` in `ℝᵖ` (`p ≥ 1`, `B > 0`), then
`E[maxⱼ|Zⱼ|³; maxⱼ|Zⱼ| > T] ≤ 48 p a B³ e^{-T/(2B)}` for every `T ∈ ℝ`, and `maxⱼ|Zⱼ|³` is
integrable. No independence among the coordinates is assumed. -/
lemma setIntegral_norm_pow_three_le_of_exp {Z : Ω → Fin p → ℝ} (hZ : Measurable Z) {B a : ℝ}
    (hB : 0 < B) (hi : ∀ j, Integrable (fun ω => rexp (|Z ω j| / B)) P)
    (ha : ∀ j, ∫ ω, rexp (|Z ω j| / B) ∂P ≤ a) (T : ℝ) :
    Integrable (fun ω => ‖Z ω‖ ^ 3) P ∧
    ∫ ω in {ω | T < ‖Z ω‖}, ‖Z ω‖ ^ 3 ∂P ≤ 48 * B ^ 3 * rexp (-(T / (2 * B))) * (p * a) := by
  have hsum : Integrable (fun ω => ∑ j, rexp (|Z ω j| / B)) P :=
    integrable_finsetSum _ fun j _ => hi j
  have hm : AEStronglyMeasurable (fun ω => ‖Z ω‖ ^ 3) P :=
    (hZ.norm.pow_const 3).aestronglyMeasurable
  have hpt : ∀ T' ω, T' ≤ ‖Z ω‖ →
      ‖Z ω‖ ^ 3 ≤ 48 * B ^ 3 * rexp (-(T' / (2 * B))) * ∑ j, rexp (|Z ω j| / B) := by
    intro T' ω h
    refine (pow_three_le_mul_exp_div (norm_nonneg _) h hB).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_norm_div_le_sum hB _) (by positivity)
  have hint : Integrable (fun ω => ‖Z ω‖ ^ 3) P := by
    refine (hsum.const_mul (48 * B ^ 3 * rexp (-(0 / (2 * B))))).mono' hm
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt 0 ω (norm_nonneg _)
  refine ⟨hint, ?_⟩
  set c := 48 * B ^ 3 * rexp (-(T / (2 * B)))
  have hS : MeasurableSet {ω | T < ‖Z ω‖} := measurableSet_lt measurable_const hZ.norm
  have h1 : ∫ ω in {ω | T < ‖Z ω‖}, ‖Z ω‖ ^ 3 ∂P
      ≤ ∫ ω in {ω | T < ‖Z ω‖}, c * ∑ j, rexp (|Z ω j| / B) ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity)
      (hsum.const_mul c).integrableOn ?_
    exact (ae_restrict_iff' hS).2 (ae_of_all _ fun ω hω => hpt T ω (le_of_lt hω))
  have h2 : ∫ ω in {ω | T < ‖Z ω‖}, c * ∑ j, rexp (|Z ω j| / B) ∂P
      ≤ ∫ ω, c * ∑ j, rexp (|Z ω j| / B) ∂P :=
    setIntegral_le_integral (hsum.const_mul c) (ae_of_all _ fun ω => by positivity)
  have h3 : ∫ ω, c * ∑ j, rexp (|Z ω j| / B) ∂P ≤ c * (p * a) := by
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hi j]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ j, ∫ ω, rexp (|Z ω j| / B) ∂P ≤ ∑ _j : Fin p, a := Finset.sum_le_sum fun j _ => ha j
      _ = p * a := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact h1.trans (h2.trans h3)

/-- **[CCK17]'s `M_{n,X}` under exponential moments**: if `E e^{|Xᵢⱼ|/B} ≤ a` for all `i, j`
(condition (E.1) of [CCK17], p. 2314, is `a = 2`), then
`tailMoment P X T ≤ 48 p a B³ e^{-T/(2B)}` for every `T`. -/
lemma tailMoment_le_of_exp {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) {B a : ℝ} (hB : 0 < B)
    (hi : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / B)) P)
    (ha : ∀ i j, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ a) (T : ℝ) :
    tailMoment P X T ≤ 48 * B ^ 3 * rexp (-(T / (2 * B))) * (p * a) :=
  inv_mul_sum_le_of_forall_le hn fun i =>
    (setIntegral_norm_pow_three_le_of_exp (hX i) hB (hi i) (ha i) T).2

/-- Under exponential moments, `maxⱼ |Xᵢⱼ|³` is integrable. -/
lemma integrable_norm_pow_three_of_exp {Z : Ω → Fin p → ℝ} (hZ : Measurable Z) {B : ℝ}
    (hB : 0 < B) (hi : ∀ j, Integrable (fun ω => rexp (|Z ω j| / B)) P) :
    Integrable (fun ω => ‖Z ω‖ ^ 3) P :=
  (setIntegral_norm_pow_three_le_of_exp hZ hB hi (a := ∑ j, ∫ ω, rexp (|Z ω j| / B) ∂P)
    (fun j => Finset.single_le_sum (f := fun j => ∫ ω, rexp (|Z ω j| / B) ∂P)
      (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le) (Finset.mem_univ j)) 0).1

/-- `E X² ≤ 2 B² E e^{|X|/B}`: exponential moments control second moments. -/
lemma integral_sq_le_of_exp {V : Ω → ℝ} {B : ℝ} (hB : 0 < B)
    (hi : Integrable (fun ω => rexp (|V ω| / B)) P) :
    ∫ ω, V ω ^ 2 ∂P ≤ 2 * B ^ 2 * ∫ ω, rexp (|V ω| / B) ∂P := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity) (hi.const_mul _)
    (ae_of_all _ fun ω => ?_)
  have h := Real.quadratic_le_exp_of_nonneg (x := |V ω| / B) (by positivity)
  have e : V ω ^ 2 = 2 * B ^ 2 * ((|V ω| / B) ^ 2 / 2) := by
    rw [div_pow, sq_abs]; field_simp
  change V ω ^ 2 ≤ 2 * B ^ 2 * rexp (|V ω| / B)
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : 0 ≤ |V ω| / B := by positivity
  linarith

/-- **Exponential moments of a centered Gaussian**: if `V` is a centered real Gaussian with
`Var V ≤ v`, then `e^{|V|/B}` is integrable and `E e^{|V|/B} ≤ 2 e^{v/(2B²)}`. -/
lemma integral_exp_abs_div_le_of_hasGaussianLaw [IsProbabilityMeasure P] {V : Ω → ℝ}
    (hG : HasGaussianLaw V P) (h0 : ∫ ω, V ω ∂P = 0) {B v : ℝ} (hv : Var[V; P] ≤ v) :
    Integrable (fun ω => rexp (|V ω| / B)) P ∧
    ∫ ω, rexp (|V ω| / B) ∂P ≤ 2 * rexp (v / (2 * B ^ 2)) := by
  have hsub := hasSubgaussianMGF_of_hasGaussianLaw hG h0
  have hc : ((Var[V; P]).toNNReal : ℝ) = Var[V; P] := Real.coe_toNNReal _ (variance_nonneg _ _)
  have i1 := hsub.integrable_exp_mul B⁻¹
  have i2 := hsub.integrable_exp_mul (-B⁻¹)
  have hpt : ∀ ω, rexp (|V ω| / B) ≤ rexp (B⁻¹ * V ω) + rexp (-B⁻¹ * V ω) := fun ω => by
    rw [div_eq_inv_mul]; exact exp_mul_abs_le _ _
  have hm : AEStronglyMeasurable (fun ω => rexp (|V ω| / B)) P := by
    have := hG.aemeasurable
    fun_prop
  have hint : Integrable (fun ω => rexp (|V ω| / B)) P :=
    (i1.add i2).mono' hm (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt ω)
  refine ⟨hint, ?_⟩
  have h1 := hsub.mgf_le B⁻¹
  have h2 := hsub.mgf_le (-B⁻¹)
  simp only [mgf, hc] at h1 h2
  have hle : rexp (Var[V; P] * B⁻¹ ^ 2 / 2) ≤ rexp (v / (2 * B ^ 2)) := by
    apply Real.exp_le_exp.2
    have e : Var[V; P] * B⁻¹ ^ 2 / 2 = Var[V; P] / (2 * B ^ 2) := by
      rw [inv_pow]; ring
    rw [e]
    rcases eq_or_ne B 0 with hB | hB
    · simp [hB]
    · exact div_le_div_of_nonneg_right hv (by positivity)
  rw [neg_sq] at h2
  calc ∫ ω, rexp (|V ω| / B) ∂P ≤ ∫ ω, (rexp (B⁻¹ * V ω) + rexp (-B⁻¹ * V ω)) ∂P :=
        integral_mono hint (i1.add i2) hpt
    _ = _ := integral_add i1 i2
    _ ≤ _ := by linarith

/-- **[CCK17]'s `M_{n,Y}` for Gaussian `Y`**: if `Yᵢ` is a centered Gaussian vector with
`E Yᵢⱼ² = E Xᵢⱼ² ≤ v`, then `tailMoment P Y T ≤ 48 p (2 e^{v/(2B²)}) B³ e^{-T/(2B)}`. -/
lemma tailMoment_le_of_gaussCopy [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X Y : Fin n → Ω → Fin p → ℝ} (hY : ∀ i, Measurable (Y i))
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P) {B v : ℝ}
    (hB : 0 < B) (hv : ∀ i j, ∫ ω, X i ω j ^ 2 ∂P ≤ v) (T : ℝ) :
    tailMoment P Y T ≤ 48 * B ^ 3 * rexp (-(T / (2 * B))) * (p * (2 * rexp (v / (2 * B ^ 2)))) := by
  have hm : ∀ i j, MemLp (fun ω => Y i ω j) 2 P := fun i j =>
    ((hG i).map_fun (ContinuousLinearMap.proj j)).memLp_two
  have h : ∀ i j, Integrable (fun ω => rexp (|Y i ω j| / B)) P ∧
      ∫ ω, rexp (|Y i ω j| / B) ∂P ≤ 2 * rexp (v / (2 * B ^ 2)) := fun i j =>
    integral_exp_abs_div_le_of_hasGaussianLaw ((hG i).map_fun (ContinuousLinearMap.proj j))
      (hY1 i j) (by
        change Var[fun ω => Y i ω j; P] ≤ v
        rw [variance_coord_eq_of_moments (hm i) (hY1 i) (fun j => hYY i j j) j]
        exact hv i j)
  exact tailMoment_le_of_exp hn hY hB (fun i j => (h i j).1) (fun i j => (h i j).2) T

end ExpTail

/-! ### The threshold `√n/(4 φₙ log p)` -/

section Threshold

/-- With `φ = (K s)⁻¹`, `s = (L² ℓ⁴/n)^{1/6}` ([CCK17], (7)), the threshold `T = √n/(4 φ ℓ)` of
`tailSum` is positive and satisfies `T³ = (K/4)³ L n/ℓ`. -/
lemma threshold_pow_three {n : ℕ} (hn : 0 < n) {K L ℓ : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hℓ : 0 < ℓ) :
    0 < √(n : ℝ) / (4 * (K * (L ^ 2 * ℓ ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹ * ℓ) ∧
    (√(n : ℝ) / (4 * (K * (L ^ 2 * ℓ ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹ * ℓ)) ^ 3
      = (K / 4) ^ 3 * L * n / ℓ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set x := L ^ 2 * ℓ ^ 4 / n with hx
  have hx0 : 0 < x := by positivity
  set s := x ^ (1 / 6 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hx0 _
  have hs6 : s ^ 6 = x := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have e : √(n : ℝ) / (4 * (K * s)⁻¹ * ℓ) = √(n : ℝ) * K * s / (4 * ℓ) := by
    field_simp
  rw [e]
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  refine ⟨by positivity, ?_⟩
  refine (pow_left_inj₀ (by positivity) (by positivity) (two_ne_zero)).1 ?_
  have e2 : ((√(n : ℝ) * K * s / (4 * ℓ)) ^ 3) ^ 2
      = (√(n : ℝ) ^ 2) ^ 3 * K ^ 6 * s ^ 6 / (4 ^ 6 * ℓ ^ 6) := by ring
  rw [e2, hsq, hs6, hx]
  field_simp

/-- **The Gaussian (or exponential-moment) tail is negligible when `B² log⁷(pn)/n` is small.**
If `0 < B ≤ L`, `1 ≤ ℓ ≤ log(pn)`, `T ≥ 0` with `T³ = κ L n/ℓ`, `8c ≤ κ` and
`B² log⁷(pn)/n ≤ c`, then `T ≥ 2 B log(pn)` and hence
`p B² e^{-T/(2B)} ≤ B² log⁷(pn)/n`. -/
lemma mul_exp_neg_le_of_small {n p : ℕ} (hn : 0 < n) {B L T ℓ κ c : ℝ} (hB : 0 < B)
    (hBL : B ≤ L) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ Real.log (p * n)) (hT0 : 0 ≤ T)
    (hT : T ^ 3 = κ * L * n / ℓ) (hκ : 8 * c ≤ κ)
    (hsmall : B ^ 2 * Real.log (p * n) ^ 7 / n ≤ c) :
    p * B ^ 2 * rexp (-(T / (2 * B))) ≤ B ^ 2 * Real.log (p * n) ^ 7 / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set Λ := Real.log (p * n) with hΛ
  have hΛ1 : 1 ≤ Λ := hℓ1.trans hℓ
  have hc0 : 0 ≤ c := le_trans (by positivity) hsmall
  have hcn : B ^ 2 * Λ ^ 7 ≤ c * n := by rwa [div_le_iff₀ hn'] at hsmall
  have hκL : 8 * c * B * n ≤ κ * L * n := by
    have := mul_le_mul hκ hBL hB.le (by linarith)
    exact mul_le_mul_of_nonneg_right this hn'.le
  have h1 : 8 * B ^ 3 * Λ ^ 7 ≤ κ * L * n := by nlinarith
  have hΛ6 : Λ ^ 3 ≤ Λ ^ 7 / ℓ := by
    rw [le_div_iff₀ (by linarith)]
    have : Λ ^ 3 * ℓ ≤ Λ ^ 3 * Λ := mul_le_mul_of_nonneg_left hℓ (by positivity)
    have : Λ ^ 4 ≤ Λ ^ 7 := pow_le_pow_right₀ hΛ1 (by norm_num)
    nlinarith
  have h2 : (2 * B * Λ) ^ 3 ≤ T ^ 3 := by
    rw [hT]
    have : 8 * B ^ 3 * Λ ^ 3 ≤ 8 * B ^ 3 * (Λ ^ 7 / ℓ) :=
      mul_le_mul_of_nonneg_left hΛ6 (by positivity)
    have : 8 * B ^ 3 * (Λ ^ 7 / ℓ) ≤ κ * L * n / ℓ := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 (by linarith)
    nlinarith
  have h3 : 2 * B * Λ ≤ T := (pow_le_pow_iff_left₀ (by positivity) hT0 (by norm_num)).1 h2
  have hpn : (0 : ℝ) < p * n := by
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with h | h
      · have := (Real.log_pos_iff (by positivity : (0 : ℝ) ≤ p * n)).1
          (by linarith : 0 < Λ)
        simp [h] at this
        linarith
      · exact h
    have : (0 : ℝ) < p := Nat.cast_pos.2 hp
    positivity
  have h4 : rexp (-(T / (2 * B))) ≤ ((p : ℝ) * n)⁻¹ := by
    rw [← Real.exp_log hpn, ← Real.exp_neg]
    apply Real.exp_le_exp.2
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
    linarith
  calc (p : ℝ) * B ^ 2 * rexp (-(T / (2 * B))) ≤ p * B ^ 2 * ((p : ℝ) * n)⁻¹ :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = B ^ 2 * 1 / n := by
        have : (p : ℝ) ≠ 0 := by
          intro h; rw [h, zero_mul] at hpn; exact lt_irrefl _ hpn
        field_simp
    _ ≤ B ^ 2 * Λ ^ 7 / n := by
        gcongr
        exact one_le_pow₀ hΛ1

/-- `(c₀² x)^{1/6} ≤ c₀ y^{1/6}` for `c₀ ≥ 1` and `0 ≤ x ≤ y`. -/
lemma rpow_sixth_mul_le {c₀ x y : ℝ} (hc : 1 ≤ c₀) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (c₀ ^ 2 * x) ^ (1 / 6 : ℝ) ≤ c₀ * y ^ (1 / 6 : ℝ) := by
  have hc0 : 0 ≤ c₀ := by linarith
  have h1 : c₀ ^ 2 * x ≤ c₀ ^ 6 * y := by
    have : c₀ ^ 2 ≤ c₀ ^ 6 := pow_le_pow_right₀ hc (by norm_num)
    exact mul_le_mul this hxy hx (by positivity)
  calc (c₀ ^ 2 * x) ^ (1 / 6 : ℝ) ≤ (c₀ ^ 6 * y) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = c₀ * y ^ (1 / 6 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (hx.trans hxy)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0]; norm_num

end Threshold

/-! ### Constants -/

section Constants

/-- The constant `K' = 8 keyConst((√2 + 2)/√b)` of `abs_rect_sub_le_rate_gaussCopy` (the
library's own; [CCK17]'s `K₁`, `K₂` of Theorem 2.1 depend only on `b`). -/
noncomputable def rectCLTKey (b : ℝ) : ℝ := 8 * keyConst ((√2 + 2) / √b)

lemma eight_le_rectCLTKey (b : ℝ) : 8 ≤ rectCLTKey b := by
  have := one_le_keyConst (A := (√2 + 2) / √b) (by positivity)
  unfold rectCLTKey; linarith

/-- The smallness level `c(b) = min(1, (K'/4)³ (1 + 12√3)/8)` below which `B² log⁷(pn)/n` must
lie for the reduction (32) of [CCK17] (the library's own constant). -/
noncomputable def rectCLTSmall (b : ℝ) : ℝ := min 1 ((rectCLTKey b / 4) ^ 3 * (1 + 12 * √3) / 8)

lemma rectCLTSmall_pos (b : ℝ) : 0 < rectCLTSmall b := by
  have := eight_le_rectCLTKey b
  unfold rectCLTSmall
  exact lt_min one_pos (by positivity)

lemma rectCLTSmall_le_one (b : ℝ) : rectCLTSmall b ≤ 1 := min_le_left _ _

lemma eight_mul_rectCLTSmall_le (b : ℝ) :
    8 * rectCLTSmall b ≤ (rectCLTKey b / 4) ^ 3 * (1 + 12 * √3) := by
  have := min_le_right 1 ((rectCLTKey b / 4) ^ 3 * (1 + 12 * √3) / 8)
  unfold rectCLTSmall; linarith

/-- The constant of Proposition 2.1 under (E.1) (the library's own; depends only on `b`):
`C₁(b) = 5 K'² (c₀ + 48 (2 + 4e²)/c₀) + c(b)^{-1/6}`, `c₀ = 1 + 12√3`. -/
noncomputable def rectCLTConstExp (b : ℝ) : ℝ :=
  5 * rectCLTKey b ^ 2 * ((1 + 12 * √3) + 48 * (2 + 4 * rexp 2) / (1 + 12 * √3))
    + (rectCLTSmall b ^ (1 / 6 : ℝ))⁻¹

end Constants

/-! ### Proposition 2.1 of [CCK17] under (E.1) -/

section PropE1

variable {p n : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X Y W : Fin n → Ω → Fin p → ℝ}

/-- **[CCK17], Proposition 2.1, p. 2314, case (E.1)** (closed rectangles with finite endpoints;
for endpoints in `[−∞, ∞]` see `HighDimRectExtended.abs_rect_sub_le_extRect_of_expMoment`).
Let `X₁, …, Xₙ, Y₁, …, Yₙ, W₁, …, Wₙ` be independent random vectors in `ℝᵖ` (`log p ≥ 1`), `Xᵢ`
centered, `Yᵢ` centered Gaussian with `E Yᵢⱼ Yᵢₖ = E Xᵢⱼ Xᵢₖ` and `Wᵢ =ᵈ Yᵢ` (the copy used in the
proof of Theorem 2.1). Assume
* (M.1) `n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b > 0` for all `j`;
* (M.2), `k = 1` only: `n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ B` for all `j`, with `B > 0`;
* (E.1) `E e^{|Xᵢⱼ|/B} ≤ 2` for all `i, j` (with integrability).
Then for all `a, c ∈ ℝᵖ`,
`|P(a ≤ S^X ≤ c) − P(a ≤ S^Y ≤ c)| ≤ C₁(b) (B² log⁷(pn)/n)^{1/6}` with
`C₁(b) = rectCLTConstExp b` depending only on `b`.

Deviations: the `k = 2` part of (M.2) and [CCK17]'s `Bₙ ≥ 1` are not needed; integrability of
`e^{|Xᵢⱼ|/B}` is explicit; `log p ≥ 1` is assumed (as in `abs_rect_sub_le_rate_gaussCopy`).
The proof replaces Lemma C.1 and the `ψ₁` maximal inequality by the pointwise bound
`x³ 1{x > T} ≤ 48 B³ e^{-T/(2B)} ∑ⱼ e^{|xⱼ|/B}` (`setIntegral_norm_pow_three_le_of_exp`), which
gives `M_{n,X}(φₙ) ≤ 96 p B³ e^{-T/(2B)}`; the factor `p` is absorbed as in (32) through
`T ≥ 2B log(pn)` (`mul_exp_neg_le_of_small`). Compared with the `ψ₁` route, the union bound loses
only this factor `p`, and `T ≥ 2B log(pn)` absorbs it, so the result has the same rate
`(B² log⁷(pn)/n)^{1/6}` as [CCK17] and is no weaker. -/
theorem abs_rect_sub_le_of_expMoment (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {B : ℝ} (hB : 0 < B) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / B)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ 2)
    (hp : 1 ≤ Real.log p) (a c : Fin p → ℝ) :
    |P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
      - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ c j}|
      ≤ rectCLTConstExp b * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  have hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P := fun i =>
    integrable_norm_pow_three_of_exp (hX i) hB (hE1i i)
  obtain ⟨hn, -⟩ := pos_of_moment_bounds hX hX3 hb hM1 hM2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hvar : ∀ i j, ∫ ω, X i ω j ^ 2 ∂P ≤ 4 * B ^ 2 := fun i j => by
    have h1 := integral_sq_le_of_exp hB (hE1i i j)
    have h2 := hE1 i j
    have : 0 ≤ 2 * B ^ 2 := by positivity
    nlinarith
  have hℓΛ : Real.log p ≤ Real.log (p * n) := by
    refine Real.log_le_log hp' ?_
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hΛ1 : 1 ≤ Real.log (p * n) := hp.trans hℓΛ
  have hD₀ : 0 ≤ B ^ 2 * Real.log (p * n) ^ 7 / n := by positivity
  have hc₀ : 1 ≤ 1 + 12 * √3 := by have := Real.sqrt_nonneg 3; linarith
  have hK := eight_le_rectCLTKey b
  have hsm := rectCLTSmall_pos b
  have hC2 : 0 ≤ 5 * rectCLTKey b ^ 2
      * ((1 + 12 * √3) + 48 * (2 + 4 * rexp 2) / (1 + 12 * √3)) := by
    positivity
  have h := abs_rect_sub_le_rate_gaussCopy hX hY hW hind hG hlawW hX3 hX1 hY1 hYY hb hM1 hM2 hp
    a c
  rw [show 8 * keyConst ((√2 + 2) / √b) = rectCLTKey b from rfl] at h
  by_cases hs : B ^ 2 * Real.log (p * n) ^ 7 / n ≤ rectCLTSmall b
  · obtain ⟨hT0, hT3⟩ := threshold_pow_three hn (K := rectCLTKey b) (L := (1 + 12 * √3) * B)
      (ℓ := Real.log p) (by linarith) (by positivity) (by linarith)
    set T := √(n : ℝ) / (4 * (rectCLTKey b * (((1 + 12 * √3) * B) ^ 2 * Real.log p ^ 4 / n)
      ^ (1 / 6 : ℝ))⁻¹ * Real.log p) with hT
    have htail : tailSum P X Y Y (rectCLTKey b * (((1 + 12 * √3) * B) ^ 2 * Real.log p ^ 4 / n)
        ^ (1 / 6 : ℝ))⁻¹ = tailMoment P X T + tailMoment P Y T + tailMoment P Y T := rfl
    rw [htail] at h
    have tX := tailMoment_le_of_exp hn hX hB hE1i hE1 T
    have tY := tailMoment_le_of_gaussCopy hn hY hG hY1 hYY hB hvar T
    have e2 : rexp (4 * B ^ 2 / (2 * B ^ 2)) = rexp 2 := by
      congr 1; field_simp; norm_num
    rw [e2] at tY
    have hsmall := mul_exp_neg_le_of_small hn hB le_rfl hp hℓΛ hT0.le
      (κ := (rectCLTKey b / 4) ^ 3 * (1 + 12 * √3)) (by rw [hT3]; ring)
      (eight_mul_rectCLTSmall_le b) hs
    set E := rexp (-(T / (2 * B)))
    set D₀ := B ^ 2 * Real.log (p * n) ^ 7 / n
    have htailb : (tailMoment P X T + tailMoment P Y T + tailMoment P Y T)
        / ((1 + 12 * √3) * B) ≤ 48 * (2 + 4 * rexp 2) / (1 + 12 * √3) * D₀ := by
      rw [div_le_iff₀ (by positivity)]
      have eq : 48 * B ^ 3 * E * (p * 2) + 2 * (48 * B ^ 3 * E * (p * (2 * rexp 2)))
          = 48 * (2 + 4 * rexp 2) * B * (p * B ^ 2 * E) := by ring
      have : 48 * (2 + 4 * rexp 2) * B * (p * B ^ 2 * E) ≤ 48 * (2 + 4 * rexp 2) * B * D₀ :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      have eq2 : 48 * (2 + 4 * rexp 2) / (1 + 12 * √3) * D₀ * ((1 + 12 * √3) * B)
          = 48 * (2 + 4 * rexp 2) * B * D₀ := by field_simp
      rw [eq2]
      linarith
    have hmain : (((1 + 12 * √3) * B) ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
        ≤ (1 + 12 * √3) * D₀ ^ (1 / 6 : ℝ) := by
      have e : ((1 + 12 * √3) * B) ^ 2 * Real.log p ^ 7 / n
          = (1 + 12 * √3) ^ 2 * (B ^ 2 * Real.log p ^ 7 / n) := by ring
      rw [e]
      refine rpow_sixth_mul_le hc₀ (by positivity) ?_
      have : Real.log p ^ 7 ≤ Real.log (p * n) ^ 7 :=
        pow_le_pow_left₀ (by linarith) hℓΛ 7
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hn'.le
    have hD₁ : D₀ ≤ D₀ ^ (1 / 6 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge' hD₀ (hs.trans (rectCLTSmall_le_one b))
        (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num : (1 / 6 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have hK2 : 0 ≤ 5 * rectCLTKey b ^ 2 := by positivity
    calc _ ≤ _ := h
      _ ≤ 5 * rectCLTKey b ^ 2 * ((1 + 12 * √3) * D₀ ^ (1 / 6 : ℝ)
          + 48 * (2 + 4 * rexp 2) / (1 + 12 * √3) * D₀ ^ (1 / 6 : ℝ)) := by
          gcongr
          exact htailb.trans (mul_le_mul_of_nonneg_left hD₁ (by positivity))
      _ = 5 * rectCLTKey b ^ 2 * ((1 + 12 * √3) + 48 * (2 + 4 * rexp 2) / (1 + 12 * √3))
          * D₀ ^ (1 / 6 : ℝ) := by ring
      _ ≤ rectCLTConstExp b * D₀ ^ (1 / 6 : ℝ) := by
          unfold rectCLTConstExp
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · push Not at hs
    have h6 : rectCLTSmall b ^ (1 / 6 : ℝ)
        ≤ (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow hsm.le hs.le (by norm_num)
    have h6p : 0 < rectCLTSmall b ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hsm _
    calc _ ≤ 1 := abs_measureReal_sub_le_one _ _
      _ = (rectCLTSmall b ^ (1 / 6 : ℝ))⁻¹ * rectCLTSmall b ^ (1 / 6 : ℝ) := by field_simp
      _ ≤ (rectCLTSmall b ^ (1 / 6 : ℝ))⁻¹ * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ rectCLTConstExp b * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
          unfold rectCLTConstExp
          gcongr
          exact le_add_of_nonneg_left hC2

end PropE1

/-! ### Polynomial tails: the (E.2) analogue of Lemma C.1 -/

section PolyTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `y^k ≤ 1 + y^q` for `y ≥ 0` and a natural `k ≤ q`. -/
lemma pow_le_one_add_rpow {y q : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk : (k : ℝ) ≤ q) :
    y ^ k ≤ 1 + y ^ q := by
  have h0 := Real.rpow_nonneg hy q
  rcases le_total y 1 with h | h
  · have := pow_le_one₀ (n := k) hy h
    linarith
  · have : y ^ k ≤ y ^ q := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h hk
    linarith

/-- **Polynomial-tail analogue of [CCK17], Lemma C.1** (used in the proof of Proposition 2.1,
case (E.2), p. 2334): for `ξ ≥ 0`, `t > 0` and `q ≥ 3`, `E[ξ³ 1{ξ > t}] ≤ t^{3-q} E ξ^q`.
([CCK17] state it for `|Z|` with `Z` real and do not restrict `q`; it holds only for `q ≥ 3`,
and the failure for `q < 3` is why `abs_rect_sub_le_of_polyMoment` assumes `q ≥ 3`.) -/
lemma setIntegral_pow_three_le_of_rpow {ξ : Ω → ℝ} (hξ : Measurable ξ) (hξ0 : ∀ ω, 0 ≤ ξ ω)
    {q t : ℝ} (hq : 3 ≤ q) (ht : 0 < t) (hi : Integrable (fun ω => ξ ω ^ q) P) :
    ∫ ω in {ω | t < ξ ω}, ξ ω ^ 3 ∂P ≤ t ^ (3 - q) * ∫ ω, ξ ω ^ q ∂P := by
  have hS : MeasurableSet {ω | t < ξ ω} := measurableSet_lt measurable_const hξ
  have hpt : ∀ x : ℝ, t < x → x ^ 3 ≤ t ^ (3 - q) * x ^ q := by
    intro x hx
    have hx0 : 0 < x := ht.trans hx
    have e : x ^ 3 = x ^ (3 - q) * x ^ q := by
      rw [← Real.rpow_add hx0, sub_add_cancel, ← Real.rpow_natCast]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ht hx.le (by linarith)) (Real.rpow_nonneg hx0.le q)
  have h1 : ∫ ω in {ω | t < ξ ω}, ξ ω ^ 3 ∂P ≤ ∫ ω in {ω | t < ξ ω}, t ^ (3 - q) * ξ ω ^ q ∂P :=
    integral_mono_of_nonneg (ae_of_all _ fun ω => pow_nonneg (hξ0 ω) 3)
      (hi.const_mul _).integrableOn
      ((ae_restrict_iff' hS).2 (ae_of_all _ fun ω hω => hpt _ hω))
  have h2 : ∫ ω in {ω | t < ξ ω}, t ^ (3 - q) * ξ ω ^ q ∂P ≤ ∫ ω, t ^ (3 - q) * ξ ω ^ q ∂P :=
    setIntegral_le_integral (hi.const_mul _)
      (ae_of_all _ fun ω => mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (hξ0 ω) q))
  exact h1.trans (h2.trans (integral_const_mul _ _).le)

variable {p : ℕ}

/-- **[CCK17]'s `M_{n,X}` under (E.2)**: if `E (maxⱼ|Xᵢⱼ|/B)^q ≤ a` for all `i` (`q ≥ 3`,
`B > 0`), then `tailMoment P X T ≤ B³ (T/B)^{3-q} a` for every `T > 0`
([CCK17], p. 2334: `M_{n,X}(φₙ) ≲ B^q (√n/(φₙ log p))^{3-q}`). -/
lemma tailMoment_le_of_rpow {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) {B q a : ℝ} (hB : 0 < B) (hq : 3 ≤ q)
    (hi : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (ha : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ a) {T : ℝ} (hT : 0 < T) :
    tailMoment P X T ≤ B ^ 3 * ((T / B) ^ (3 - q) * a) := by
  refine inv_mul_sum_le_of_forall_le hn fun i => ?_
  have hS : {ω | T < ‖X i ω‖} = {ω | T / B < ‖X i ω‖ / B} := by
    ext ω; exact (div_lt_div_iff_of_pos_right hB).symm
  have e : ∀ ω, ‖X i ω‖ ^ 3 = B ^ 3 * (‖X i ω‖ / B) ^ 3 := fun ω => by
    field_simp
  simp_rw [hS, e]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (setIntegral_pow_three_le_of_rpow (ξ := fun ω => ‖X i ω‖ / B)
    ((hX i).norm.div_const B) (fun ω => by positivity) hq (by positivity) (hi i)).trans ?_
  exact mul_le_mul_of_nonneg_left (ha i) (Real.rpow_nonneg (by positivity) _)

/-- Under (E.2) (`q ≥ 3`), `maxⱼ |Xᵢⱼ|³` is integrable. -/
lemma integrable_norm_pow_three_of_rpow {Z : Ω → Fin p → ℝ} (hZ : Measurable Z) {B q : ℝ}
    (hB : 0 < B) (hq : 3 ≤ q) [IsFiniteMeasure P]
    (hi : Integrable (fun ω => (‖Z ω‖ / B) ^ q) P) :
    Integrable (fun ω => ‖Z ω‖ ^ 3) P := by
  refine ((integrable_const 1).add hi).const_mul (B ^ 3) |>.mono'
    (hZ.norm.pow_const 3).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have e : ‖Z ω‖ ^ 3 = B ^ 3 * (‖Z ω‖ / B) ^ 3 := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left
    (pow_le_one_add_rpow (by positivity) (by norm_num; linarith)) (by positivity)

/-- Under (E.2) (`q ≥ 2`), `E Xᵢⱼ² ≤ B² (1 + a)` where `E (maxⱼ|Xᵢⱼ|/B)^q ≤ a`. -/
lemma integral_coord_sq_le_of_rpow [IsProbabilityMeasure P] {Z : Ω → Fin p → ℝ}
    {B q a : ℝ} (hB : 0 < B) (hq : 2 ≤ q)
    (hi : Integrable (fun ω => (‖Z ω‖ / B) ^ q) P) (ha : ∫ ω, (‖Z ω‖ / B) ^ q ∂P ≤ a)
    (j : Fin p) : ∫ ω, Z ω j ^ 2 ∂P ≤ B ^ 2 * (1 + a) := by
  have hg : Integrable (fun ω => B ^ 2 * (1 + (‖Z ω‖ / B) ^ q)) P :=
    ((integrable_const 1).add hi).const_mul _
  have h1 : ∫ ω, Z ω j ^ 2 ∂P ≤ ∫ ω, B ^ 2 * (1 + (‖Z ω‖ / B) ^ q) ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity) hg
      (ae_of_all _ fun ω => ?_)
    have hj : |Z ω j| ≤ ‖Z ω‖ := by
      have := norm_le_pi_norm (Z ω) j; rwa [Real.norm_eq_abs] at this
    have e : ‖Z ω‖ ^ 2 = B ^ 2 * (‖Z ω‖ / B) ^ 2 := by field_simp
    calc Z ω j ^ 2 = |Z ω j| ^ 2 := (sq_abs _).symm
      _ ≤ ‖Z ω‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hj 2
      _ = B ^ 2 * (‖Z ω‖ / B) ^ 2 := e
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_one_add_rpow (by positivity) (by norm_num; linarith)) (by positivity)
  rw [integral_const_mul, integral_add (integrable_const 1) hi] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  have : B ^ 2 * (1 + ∫ ω, (‖Z ω‖ / B) ^ q ∂P) ≤ B ^ 2 * (1 + a) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end PolyTail

/-! ### Exponent bookkeeping for case (E.2) -/

section LogAlgebra

/-- **The (E.2) exponent identity of [CCK17], p. 2334, in logarithmic form.** Let
`T³ = κ L n/ℓ`, `δ³ = B² Λ³/n^{1-2/q}` and `λ = δ³ √n/ℓ^{7/2}` with `λ ≤ L`, `1 ≤ ℓ ≤ Λ`,
`q ≥ 3` (all quantities positive). Then `B³ (T/B)^{3-q}/L ≤ κ^{1-q/3} δ^{q/2}`. This is the
step `M_{n,X}(φₙ)/L̄ₙ ≲ D_{n,q}^{(2)}` with `L̄ₙ = Bₙ + λ`. -/
lemma polyTail_exponent_le {B T L ℓ Λ n κ q δ lam : ℝ} (hB : 0 < B) (hT : 0 < T) (hL : 0 < L)
    (hℓ1 : 1 ≤ ℓ) (hℓΛ : ℓ ≤ Λ) (hn : 0 < n) (hκ : 0 < κ) (hδ : 0 < δ) (hq : 3 ≤ q)
    (hT3 : T ^ 3 = κ * L * n / ℓ) (hδ3 : δ ^ 3 = B ^ 2 * Λ ^ 3 / n ^ (1 - 2 / q))
    (hlam : lam = δ ^ 3 * √n / ℓ ^ (7 / 2 : ℝ)) (hlamL : lam ≤ L) :
    B ^ 3 * (T / B) ^ (3 - q) / L ≤ κ ^ (1 - q / 3) * δ ^ (q / 2) := by
  have hℓ : 0 < ℓ := by linarith
  have hΛ : 0 < Λ := by linarith
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlhs : 0 < B ^ 3 * (T / B) ^ (3 - q) / L := by positivity
  have hrhs : 0 < κ ^ (1 - q / 3) * δ ^ (q / 2) := by positivity
  rw [← Real.log_le_log_iff hlhs hrhs]
  have lT : 3 * Real.log T = Real.log κ + Real.log L + Real.log n - Real.log ℓ := by
    have := congrArg Real.log hT3
    rw [Real.log_pow, Real.log_div (by positivity) hℓ.ne', Real.log_mul (by positivity) hn.ne',
      Real.log_mul hκ.ne' hL.ne'] at this
    push_cast at this; linarith
  have lδ : 3 * Real.log δ = 2 * Real.log B + 3 * Real.log Λ - (1 - 2 / q) * Real.log n := by
    have := congrArg Real.log hδ3
    rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hn] at this
    push_cast at this; linarith
  have llam : Real.log lam = 3 * Real.log δ + Real.log n / 2 - 7 / 2 * Real.log ℓ := by
    rw [hlam, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt hn.le,
      Real.log_rpow hℓ]
    push_cast; ring
  have hlL : Real.log lam ≤ Real.log L := Real.log_le_log hlam0 hlamL
  have hlℓ : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ1
  have hlℓΛ : Real.log ℓ ≤ Real.log Λ := Real.log_le_log hℓ hℓΛ
  rw [Real.log_div (by positivity) hL.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_rpow (by positivity), Real.log_div hT.ne' hB.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hκ, Real.log_rpow hδ]
  push_cast
  have hq0 : q ≠ 0 := by linarith
  have key : q * Real.log B
      = 3 * q / 2 * Real.log δ - 3 * q / 2 * Real.log Λ + (q / 2 - 1) * Real.log n := by
    have : q * (2 * Real.log B) = q * (3 * Real.log δ - 3 * Real.log Λ
        + (1 - 2 / q) * Real.log n) := by rw [lδ]; ring
    field_simp at this ⊢
    linarith
  have h1 : (3 - q) * (3 * Real.log T) = (3 - q) * (Real.log κ + Real.log L + Real.log n
      - Real.log ℓ) := by rw [lT]
  have h2 : q / 3 * Real.log lam ≤ q / 3 * Real.log L :=
    mul_le_mul_of_nonneg_left hlL (by linarith)
  have h3 : 3 * q / 2 * Real.log ℓ ≤ 3 * q / 2 * Real.log Λ :=
    mul_le_mul_of_nonneg_left hlℓΛ (by linarith)
  rw [llam] at h2
  nlinarith

end LogAlgebra

/-! ### Proposition 2.1 of [CCK17] under (E.2) -/

section PropE2

/-- `(x⁶)^{1/6} = x` for `x ≥ 0`. -/
lemma pow_six_rpow_sixth {x : ℝ} (hx : 0 ≤ x) : (x ^ 6) ^ (1 / 6 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- `λ² ℓ⁷/n = δ⁶` for `λ = δ³ √n/ℓ^{7/2}`. -/
lemma lam_sq_mul_div {δ ℓ n : ℝ} (hℓ : 0 < ℓ) (hn : 0 < n) :
    (δ ^ 3 * √n / ℓ ^ (7 / 2 : ℝ)) ^ 2 * ℓ ^ 7 / n = δ ^ 6 := by
  have h72 : (ℓ ^ (7 / 2 : ℝ)) ^ 2 = ℓ ^ 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]; norm_num
  have hsq : √n ^ 2 = n := Real.sq_sqrt hn.le
  rw [div_pow, mul_pow, h72, hsq]
  field_simp

/-- **The leading term of Theorem 2.1 with `L̄ₙ = B + λ`** ([CCK17], p. 2333: "as the map
`x ↦ x^{1/3}` is sub-linear"): if `λ² ℓ⁷/n = δ⁶`, `c₀ ≥ 1` and `0 < ℓ ≤ Λ`, then
`((c₀ (B + λ))² ℓ⁷/n)^{1/6} ≤ 2 c₀ ((B² Λ⁷/n)^{1/6} + δ)`. -/
lemma mainTerm_le_of_lam {c₀ B lam ℓ Λ n δ : ℝ} (hc₀ : 1 ≤ c₀) (hℓ : 0 < ℓ) (hℓΛ : ℓ ≤ Λ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hlam2 : lam ^ 2 * ℓ ^ 7 / n = δ ^ 6) :
    ((c₀ * (B + lam)) ^ 2 * ℓ ^ 7 / n) ^ (1 / 6 : ℝ)
      ≤ 2 * c₀ * ((B ^ 2 * Λ ^ 7 / n) ^ (1 / 6 : ℝ) + δ) := by
  set x := B ^ 2 * ℓ ^ 7 / n with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : (c₀ * (B + lam)) ^ 2 * ℓ ^ 7 / n ≤ (2 * c₀) ^ 6 * (x + δ ^ 6) := by
    have e : (c₀ * (B + lam)) ^ 2 * ℓ ^ 7 / n = c₀ ^ 2 * ((B + lam) ^ 2 * (ℓ ^ 7 / n)) := by
      ring
    have e2 : x + δ ^ 6 = (B ^ 2 + lam ^ 2) * (ℓ ^ 7 / n) := by
      rw [hx, ← hlam2]; ring
    rw [e, e2]
    have hBl : (B + lam) ^ 2 ≤ 2 * (B ^ 2 + lam ^ 2) := by nlinarith [sq_nonneg (B - lam)]
    have hc6 : 2 * c₀ ^ 2 ≤ (2 * c₀) ^ 6 := by
      have : c₀ ^ 2 ≤ c₀ ^ 6 := pow_le_pow_right₀ hc₀ (by norm_num)
      nlinarith
    have hpos : 0 ≤ (B ^ 2 + lam ^ 2) * (ℓ ^ 7 / n) := by positivity
    calc c₀ ^ 2 * ((B + lam) ^ 2 * (ℓ ^ 7 / n))
        ≤ c₀ ^ 2 * (2 * (B ^ 2 + lam ^ 2) * (ℓ ^ 7 / n)) := by gcongr
      _ = 2 * c₀ ^ 2 * ((B ^ 2 + lam ^ 2) * (ℓ ^ 7 / n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc6 hpos
  have hxD : x ^ (1 / 6 : ℝ) ≤ (B ^ 2 * Λ ^ 7 / n) ^ (1 / 6 : ℝ) := by
    refine Real.rpow_le_rpow hx0 ?_ (by norm_num)
    have : ℓ ^ 7 ≤ Λ ^ 7 := pow_le_pow_left₀ hℓ.le hℓΛ 7
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hn.le
  have hc0 : 0 ≤ c₀ := by linarith
  calc _ ≤ ((2 * c₀) ^ 6 * (x + δ ^ 6)) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = 2 * c₀ * (x + δ ^ 6) ^ (1 / 6 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          pow_six_rpow_sixth (by positivity)]
    _ ≤ 2 * c₀ * (x ^ (1 / 6 : ℝ) + (δ ^ 6) ^ (1 / 6 : ℝ)) := by
        gcongr
        exact Real.rpow_add_le_add_rpow hx0 (by positivity) (by norm_num) (by norm_num)
    _ ≤ _ := by
        rw [pow_six_rpow_sixth hδ]; gcongr

/-- Bookkeeping for the tail terms in case (E.2): if `M_X ≤ 2 κ' δ L`,
`M_Y ≤ 96 e² B (p B² E)` with `p B² E ≤ D₁`, and `0 < B ≤ L`, `c₀ ≥ 1`, then
`(M_X + 2 M_Y)/(c₀ L) ≤ (2κ'/c₀ + 192 e²/c₀)(D₁ + δ)`. -/
lemma tailTerms_le {tX tY B L E pr κ' δ D₁ c₀ : ℝ} (hc₀ : 1 ≤ c₀) (hB : 0 < B) (hBL : B ≤ L)
    (hκ' : 0 ≤ κ') (hδ : 0 ≤ δ) (hD₁ : 0 ≤ D₁) (hX : tX ≤ 2 * κ' * δ * L)
    (hY : tY ≤ 96 * rexp 2 * B * (pr * B ^ 2 * E)) (h0 : 0 ≤ pr * B ^ 2 * E)
    (hs : pr * B ^ 2 * E ≤ D₁) :
    (tX + tY + tY) / (c₀ * L)
      ≤ (2 * κ' / c₀ + 192 * rexp 2 / c₀) * (D₁ + δ) := by
  have hL : 0 < L := hB.trans_le hBL
  have hc : 0 < c₀ := by linarith
  rw [div_le_iff₀ (by positivity)]
  have e : (2 * κ' / c₀ + 192 * rexp 2 / c₀) * (D₁ + δ) * (c₀ * L)
      = 2 * κ' * (D₁ + δ) * L + 192 * rexp 2 * (D₁ + δ) * L := by field_simp
  rw [e]
  have a1 : 2 * κ' * δ * L ≤ 2 * κ' * (D₁ + δ) * L := by
    have : 2 * κ' * δ ≤ 2 * κ' * (D₁ + δ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right this hL.le
  have a2 : 96 * rexp 2 * B * (pr * B ^ 2 * E) ≤ 96 * rexp 2 * L * (D₁ + δ) := by
    have : 96 * rexp 2 * B ≤ 96 * rexp 2 * L := mul_le_mul_of_nonneg_left hBL (by positivity)
    exact mul_le_mul this (by linarith) h0 (by positivity)
  have e2 : 192 * rexp 2 * (D₁ + δ) * L = 2 * (96 * rexp 2 * L * (D₁ + δ)) := by ring
  rw [e2]
  linarith

/-- The constant of Proposition 2.1 under (E.2) (the library's own; depends only on `b` and `q`):
`C₂(b, q) = 5 K'² (2c₀ + 2 ((K'/4)³ c₀)^{1-q/3}/c₀ + 192 e²/c₀) + c(b)^{-1/6} + 1`,
`c₀ = 1 + 12√3`. -/
noncomputable def rectCLTConstPoly (b q : ℝ) : ℝ :=
  5 * rectCLTKey b ^ 2 * (2 * (1 + 12 * √3)
      + (2 * ((rectCLTKey b / 4) ^ 3 * (1 + 12 * √3)) ^ (1 - q / 3) / (1 + 12 * √3)
      + 192 * rexp 2 / (1 + 12 * √3)))
    + (rectCLTSmall b ^ (1 / 6 : ℝ))⁻¹ + 1

variable {p n : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X Y W : Fin n → Ω → Fin p → ℝ}

/-- The main case of `abs_rect_sub_le_of_polyMoment`: `B² log⁷(pn)/n ≤ c(b)` and `D₂ ≤ 1`. -/
lemma abs_rect_sub_le_of_polyMoment_of_small (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {B : ℝ} (hB : 0 < B) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 3 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    (hp : 1 ≤ Real.log p) (a c : Fin p → ℝ) (hn : 0 < n)
    (hs1 : B ^ 2 * Real.log (p * n) ^ 7 / n ≤ rectCLTSmall b)
    (hs2 : (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ) ≤ 1) :
    |P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
      - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ c j}|
      ≤ 5 * rectCLTKey b ^ 2 * (2 * (1 + 12 * √3)
          + (2 * ((rectCLTKey b / 4) ^ 3 * (1 + 12 * √3)) ^ (1 - q / 3) / (1 + 12 * √3)
          + 192 * rexp 2 / (1 + 12 * √3)))
        * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by
  have hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P := fun i =>
    integrable_norm_pow_three_of_rpow (hX i) hB hq (hE2i i)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hvar : ∀ i j, ∫ ω, X i ω j ^ 2 ∂P ≤ 4 * B ^ 2 := fun i j => by
    have := integral_coord_sq_le_of_rpow hB (by linarith) (hE2i i) (hE2 i) j
    nlinarith [sq_nonneg B]
  have hℓΛ : Real.log p ≤ Real.log (p * n) := by
    refine Real.log_le_log hp' ?_
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hΛ0 : 0 < Real.log (p * n) := by linarith
  have hD₀ : 0 ≤ B ^ 2 * Real.log (p * n) ^ 7 / n :=
    div_nonneg (mul_nonneg (sq_nonneg B) (pow_nonneg hΛ0.le 7)) hn'.le
  have hc₀ : 1 ≤ 1 + 12 * √3 := by have := Real.sqrt_nonneg 3; linarith
  have hK := eight_le_rectCLTKey b
  generalize hD₁def : (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) = D₁
  generalize hδdef : (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ) = δ
    at hs2
  have hD₁0 : 0 ≤ D₁ := hD₁def ▸ Real.rpow_nonneg hD₀ _
  have hδarg : 0 < B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q) :=
    div_pos (mul_pos (pow_pos hB 2) (pow_pos hΛ0 3)) (Real.rpow_pos_of_pos hn' _)
  have hδ0 : 0 < δ := hδdef ▸ Real.rpow_pos_of_pos hδarg _
  have hδ3 : δ ^ 3 = B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q) := by
    rw [← hδdef, ← Real.rpow_natCast, ← Real.rpow_mul hδarg.le]; norm_num
  have hD₀D₁ : B ^ 2 * Real.log (p * n) ^ 7 / n ≤ D₁ := by
    have := Real.rpow_le_rpow_of_exponent_ge' hD₀ (hs1.trans (rectCLTSmall_le_one b))
      (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num : (1 / 6 : ℝ) ≤ 1)
    rwa [Real.rpow_one, hD₁def] at this
  generalize hκ' : ((rectCLTKey b / 4) ^ 3 * (1 + 12 * √3)) ^ (1 - q / 3) = κ'
  have hκ'0 : 0 ≤ κ' := hκ' ▸ Real.rpow_nonneg (by positivity) _
  have hℓ0 : 0 < Real.log p := by linarith
  generalize hlam : δ ^ 3 * √(n : ℝ) / Real.log p ^ (7 / 2 : ℝ) = lam
  have hlam0 : 0 < lam := by rw [← hlam]; positivity
  have hBL : B ≤ B + lam := by linarith
  have hM2' : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B + lam := fun j =>
    (hM2 j).trans hBL
  have h := abs_rect_sub_le_rate_gaussCopy hX hY hW hind hG hlawW hX3 hX1 hY1 hYY hb hM1 hM2'
    hp a c
  rw [show 8 * keyConst ((√2 + 2) / √b) = rectCLTKey b from rfl] at h
  obtain ⟨hT0, hT3⟩ := threshold_pow_three hn (K := rectCLTKey b)
    (L := (1 + 12 * √3) * (B + lam)) (ℓ := Real.log p) (by linarith) (by positivity) hℓ0
  generalize hT : √(n : ℝ) / (4 * (rectCLTKey b * (((1 + 12 * √3) * (B + lam)) ^ 2
    * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹ * Real.log p) = T at hT0 hT3
  have htail : tailSum P X Y Y (rectCLTKey b * (((1 + 12 * √3) * (B + lam)) ^ 2
      * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹
      = tailMoment P X T + tailMoment P Y T + tailMoment P Y T := by rw [← hT]; rfl
  rw [htail] at h
  -- `M_{n,X}`
  have hxT := polyTail_exponent_le (κ := (rectCLTKey b / 4) ^ 3 * (1 + 12 * √3)) (lam := lam)
    (L := B + lam) (n := (n : ℝ)) hB hT0
    (by positivity) hp hℓΛ hn' (by positivity) hδ0 hq (by rw [hT3]; ring) hδ3 hlam.symm
    (by linarith)
  rw [hκ'] at hxT
  have hδq : δ ^ (q / 2) ≤ δ := by
    have := Real.rpow_le_rpow_of_exponent_ge' hδ0.le hs2 zero_le_one
      (by linarith : (1 : ℝ) ≤ q / 2)
    rwa [Real.rpow_one] at this
  have tX := tailMoment_le_of_rpow hn hX hB hq hE2i hE2 hT0
  have htX : tailMoment P X T ≤ 2 * κ' * δ * (B + lam) := by
    rw [div_le_iff₀ (by positivity)] at hxT
    have h1 := hxT.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδq hκ'0)
      (by positivity : (0 : ℝ) ≤ B + lam))
    calc tailMoment P X T ≤ B ^ 3 * ((T / B) ^ (3 - q) * 2) := tX
      _ = 2 * (B ^ 3 * (T / B) ^ (3 - q)) := by ring
      _ ≤ 2 * (κ' * δ * (B + lam)) := by linarith
      _ = 2 * κ' * δ * (B + lam) := by ring
  -- `M_{n,Y}`
  have tY := tailMoment_le_of_gaussCopy hn hY hG hY1 hYY hB hvar T
  have e2 : rexp (4 * B ^ 2 / (2 * B ^ 2)) = rexp 2 := by
    congr 1; field_simp; norm_num
  rw [e2] at tY
  have htY : tailMoment P Y T ≤ 96 * rexp 2 * B * (p * B ^ 2 * rexp (-(T / (2 * B)))) := by
    have e : 48 * B ^ 3 * rexp (-(T / (2 * B))) * (p * (2 * rexp 2))
        = 96 * rexp 2 * B * (p * B ^ 2 * rexp (-(T / (2 * B)))) := by ring
    rw [← e]; exact tY
  have hsmall := mul_exp_neg_le_of_small hn hB hBL hp hℓΛ hT0.le
    (κ := (rectCLTKey b / 4) ^ 3 * (1 + 12 * √3)) (by rw [hT3]; ring)
    (eight_mul_rectCLTSmall_le b) hs1
  have htot := tailTerms_le (c₀ := 1 + 12 * √3) hc₀ hB hBL hκ'0 hδ0.le hD₁0 htX htY
    (by positivity) (hsmall.trans hD₀D₁)
  -- the main term
  have hmain := mainTerm_le_of_lam (c₀ := 1 + 12 * √3) (Λ := Real.log (p * n)) (B := B)
    (lam := lam) hc₀ hℓ0 hℓΛ hn' hδ0.le (by rw [← hlam]; exact lam_sq_mul_div hℓ0 hn')
  rw [hD₁def] at hmain
  calc _ ≤ _ := h
    _ ≤ 5 * rectCLTKey b ^ 2 * (2 * (1 + 12 * √3) * (D₁ + δ)
        + (2 * κ' / (1 + 12 * √3) + 192 * rexp 2 / (1 + 12 * √3)) * (D₁ + δ)) := by
        gcongr
    _ = _ := by ring

/-- **[CCK17], Proposition 2.1, p. 2314, case (E.2)** (closed rectangles with finite endpoints;
for endpoints in `[−∞, ∞]` see `HighDimRectExtended.abs_rect_sub_le_extRect_of_polyMoment`).
In the setting of `abs_rect_sub_le_of_expMoment`, assume (M.1), the `k = 1` part of (M.2)
(`n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ B`, `B > 0`) and
* (E.2) `E (maxⱼ |Xᵢⱼ|/B)^q ≤ 2` for all `i` (with integrability), where `q ≥ 3`.
Then for all `a, c ∈ ℝᵖ`, with `D₁ = (B² log⁷(pn)/n)^{1/6}` and
`D₂ = (B² log³(pn)/n^{1-2/q})^{1/3}` ([CCK17], (9)),
`|P(a ≤ S^X ≤ c) − P(a ≤ S^Y ≤ c)| ≤ C₂(b, q) (D₁ + D₂)`, `C₂ = rectCLTConstPoly b q`.

The proof follows [CCK17], pp. 2332–2334: Theorem 2.1 (`abs_rect_sub_le_rate_gaussCopy`) with
`L̄ₙ = B + λ`, `λ = D₂³ √n/(log p)^{7/2}` (that is, [CCK17]'s `B²/(n^{1/2-2/q} log^{1/2} p)`
times `(log(pn)/log p)³ ≥ 1`), the polynomial tail bound (`tailMoment_le_of_rpow`) and the
exponent bookkeeping `polyTail_exponent_le` for `M_{n,X}`, and the exponential-moment bound
(`tailMoment_le_of_gaussCopy`, `mul_exp_neg_le_of_small`) for the Gaussian `M_{n,Y}`.

Deviations: `q ≥ 3` is assumed. [CCK17] state `q > 0`, but their proof covers only `q ≥ 3`
(the bound `E[|Z|³ 1{|Z| > t}] ≤ t^{3-q} E|Z|^q` fails for `q < 3`); for `q ≤ 2` the claim is
trivial when `Bₙ ≥ 1` and `log(pn) ≥ 1`; `2 ≤ q < 3` is
`HighDimCLT.abs_rect_sub_le_of_polyMoment_of_two_le` (a different proof). The
`k = 2` part of (M.2) and `Bₙ ≥ 1` are not needed; `log p ≥ 1`. -/
theorem abs_rect_sub_le_of_polyMoment (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {B : ℝ} (hB : 0 < B) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 3 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    (hp : 1 ≤ Real.log p) (a c : Fin p → ℝ) :
    |P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
      - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ c j}|
      ≤ rectCLTConstPoly b q * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) := by
  have hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P := fun i =>
    integrable_norm_pow_three_of_rpow (hX i) hB hq (hE2i i)
  obtain ⟨hn, -⟩ := pos_of_moment_bounds hX hX3 hb hM1 hM2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hΛ0 : 0 < Real.log (p * n) := by
    have : Real.log p ≤ Real.log (p * n) := by
      refine Real.log_le_log hp' ?_
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    linarith
  have hsm := rectCLTSmall_pos b
  have hK := eight_le_rectCLTKey b
  have hc₀ : 1 ≤ 1 + 12 * √3 := by have := Real.sqrt_nonneg 3; linarith
  have hD₀ : 0 ≤ B ^ 2 * Real.log (p * n) ^ 7 / n :=
    div_nonneg (mul_nonneg (sq_nonneg B) (pow_nonneg hΛ0.le 7)) hn'.le
  have hD₁0 : 0 ≤ (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hD₀ _
  have hδ0 : 0 ≤ (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg (sq_nonneg B) (pow_nonneg hΛ0.le 3))
      (Real.rpow_nonneg hn'.le _)) _
  have h6p : 0 < rectCLTSmall b ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hsm _
  have hC₀0 : 0 ≤ 5 * rectCLTKey b ^ 2 * (2 * (1 + 12 * √3)
      + (2 * ((rectCLTKey b / 4) ^ 3 * (1 + 12 * √3)) ^ (1 - q / 3) / (1 + 12 * √3)
      + 192 * rexp 2 / (1 + 12 * √3))) := by positivity
  unfold rectCLTConstPoly
  generalize hD₁def : (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) = D₁ at hD₁0
  generalize hδdef : (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ) = δ
    at hδ0
  generalize hC₀ : 5 * rectCLTKey b ^ 2 * (2 * (1 + 12 * √3)
      + (2 * ((rectCLTKey b / 4) ^ 3 * (1 + 12 * √3)) ^ (1 - q / 3) / (1 + 12 * √3)
      + 192 * rexp 2 / (1 + 12 * √3))) = C₀ at hC₀0
  have hinv := inv_nonneg.2 h6p.le
  by_cases hs1 : B ^ 2 * Real.log (p * n) ^ 7 / n ≤ rectCLTSmall b
  swap
  · push Not at hs1
    have h6 : rectCLTSmall b ^ (1 / 6 : ℝ) ≤ D₁ :=
      hD₁def ▸ Real.rpow_le_rpow hsm.le hs1.le (by norm_num)
    calc _ ≤ 1 := abs_measureReal_sub_le_one _ _
      _ = (rectCLTSmall b ^ (1 / 6 : ℝ))⁻¹ * rectCLTSmall b ^ (1 / 6 : ℝ) := by field_simp
      _ ≤ (rectCLTSmall b ^ (1 / 6 : ℝ))⁻¹ * (D₁ + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) hinv
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  by_cases hs2 : δ ≤ 1
  swap
  · push Not at hs2
    calc _ ≤ 1 := abs_measureReal_sub_le_one _ _
      _ ≤ 1 * (D₁ + δ) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h := abs_rect_sub_le_of_polyMoment_of_small hX hY hW hind hG hlawW hX1 hY1 hYY hb hM1 hB
    hM2 hq hE2i hE2 hp a c hn hs1 (hδdef ▸ hs2)
  rw [hD₁def, hδdef, hC₀] at h
  calc _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end PropE2

/-! ### Non-vacuity: Rademacher against Gaussian -/

section Example

lemma exp_half_le_two : rexp (1 / 2) ≤ 2 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : rexp (1 / 2) ^ 2 = rexp 1 := by
    rw [← Real.exp_natCast_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

/-- **Non-vacuity of `abs_rect_sub_le_of_expMoment`.** Rademacher `Xᵢ` (i.i.d. `±1` coordinates)
against standard Gaussian `Yᵢ`, `Wᵢ`, all `3n` vectors independent, satisfy (M.1) with `b = 1`,
(M.2) (`k = 1`) and (E.1) with `B = 2` (`E e^{|Xᵢⱼ|/2} = e^{1/2} ≤ 2`; `B = 1` fails since
`e > 2`). Hence for `n ≥ 1`, `log p ≥ 1` and all `a, c`,
`|P(a ≤ S^X ≤ c) − P(a ≤ S^Y ≤ c)| ≤ C₁(1) (4 log⁷(pn)/n)^{1/6}`. -/
theorem radGaussCopy_abs_rect_sub_le_of_expMoment (n p : ℕ) [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p)
    (a c : Fin p → ℝ) :
    |(radGaussCopyMeasure n p).real
        {ω | ∀ j, a j ≤ normSum (radGaussCopyVec n p 0) ω j
          ∧ normSum (radGaussCopyVec n p 0) ω j ≤ c j}
      - (radGaussCopyMeasure n p).real
        {ω | ∀ j, a j ≤ normSum (radGaussCopyVec n p 1) ω j
          ∧ normSum (radGaussCopyVec n p 1) ω j ≤ c j}|
      ≤ rectCLTConstExp 1 * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  have hb : ∀ i, ∀ᵐ ω ∂radGaussCopyMeasure n p, ‖radGaussCopyVec n p 0 i ω‖ ≤ 1 := fun i =>
    (measurePreserving_radGaussCopyVec n p 0 i).quasiMeasurePreserving.ae
      (p := fun x => ‖x‖ ≤ 1) (by rw [radGaussCopyLaw_zero]; exact ae_norm_le_one_rademacher_pi)
  have hbd : ∀ i j, ∀ᵐ ω ∂radGaussCopyMeasure n p,
      ‖rexp (|radGaussCopyVec n p 0 i ω j| / 2)‖ ≤ rexp (1 / 2) := fun i j => by
    filter_upwards [hb i] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have := norm_le_pi_norm (radGaussCopyVec n p 0 i ω) j
    rw [Real.norm_eq_abs] at this
    linarith
  have hE1i : ∀ i j, Integrable (fun ω => rexp (|radGaussCopyVec n p 0 i ω j| / 2))
      (radGaussCopyMeasure n p) := fun i j =>
    Integrable.of_bound (by have := hX i; fun_prop) _ (hbd i j)
  have hE1 : ∀ i j, ∫ ω, rexp (|radGaussCopyVec n p 0 i ω j| / 2) ∂radGaussCopyMeasure n p
      ≤ 2 := fun i j => by
    have h := norm_integral_le_of_norm_le_const (hbd i j)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans exp_half_le_two)
  exact abs_rect_sub_le_of_expMoment hX hY hW hind hG hlawW hX1 hY1 hYY one_pos hM1
    (by norm_num : (0 : ℝ) < 2) (fun j => (hL j).trans (by norm_num)) hE1i hE1 hp a c

/-- **Non-vacuity of `abs_rect_sub_le_of_polyMoment`.** Rademacher `Xᵢ` against standard Gaussian
`Yᵢ`, `Wᵢ`, all `3n` vectors independent, satisfy (M.1) with `b = 1`, (M.2) (`k = 1`) and (E.2)
with `B = 2`, `q = 3` (`‖Xᵢ‖ ≤ 1` a.s., so `E (‖Xᵢ‖/2)³ ≤ 1/8 ≤ 2`). Hence for `n ≥ 1`,
`log p ≥ 1` and all `a, c`, the bound `C₂(1, 3) (D_n^{(1)} + D_{n,3}^{(2)})` holds. -/
theorem radGaussCopy_abs_rect_sub_le_of_polyMoment (n p : ℕ) [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p)
    (a c : Fin p → ℝ) :
    |(radGaussCopyMeasure n p).real
        {ω | ∀ j, a j ≤ normSum (radGaussCopyVec n p 0) ω j
          ∧ normSum (radGaussCopyVec n p 0) ω j ≤ c j}
      - (radGaussCopyMeasure n p).real
        {ω | ∀ j, a j ≤ normSum (radGaussCopyVec n p 1) ω j
          ∧ normSum (radGaussCopyVec n p 1) ω j ≤ c j}|
      ≤ rectCLTConstPoly 1 3 * ((2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (2 ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / (3 : ℝ))) ^ (1 / 3 : ℝ)) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  have hb : ∀ i, ∀ᵐ ω ∂radGaussCopyMeasure n p, ‖radGaussCopyVec n p 0 i ω‖ ≤ 1 := fun i =>
    (measurePreserving_radGaussCopyVec n p 0 i).quasiMeasurePreserving.ae
      (p := fun x => ‖x‖ ≤ 1) (by rw [radGaussCopyLaw_zero]; exact ae_norm_le_one_rademacher_pi)
  have hbd : ∀ i, ∀ᵐ ω ∂radGaussCopyMeasure n p,
      ‖(‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (3 : ℝ)‖ ≤ 1 := fun i => by
    filter_upwards [hb i] with ω hω
    have h0 : 0 ≤ ‖radGaussCopyVec n p 0 i ω‖ / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_one h0 (by linarith) (by norm_num)
  have hE2i : ∀ i, Integrable (fun ω => (‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (3 : ℝ))
      (radGaussCopyMeasure n p) := fun i =>
    Integrable.of_bound (by have := hX i; fun_prop) _ (hbd i)
  have hE2 : ∀ i, ∫ ω, (‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (3 : ℝ) ∂radGaussCopyMeasure n p
      ≤ 2 := fun i => by
    have h := norm_integral_le_of_norm_le_const (hbd i)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (by norm_num))
  exact abs_rect_sub_le_of_polyMoment hX hY hW hind hG hlawW hX1 hY1 hYY one_pos hM1
    (by norm_num : (0 : ℝ) < 2) (fun j => (hL j).trans (by norm_num)) (le_refl (3 : ℝ))
    hE2i hE2 hp a c

end Example

end HighDimCLT
end EmpiricalProcess
