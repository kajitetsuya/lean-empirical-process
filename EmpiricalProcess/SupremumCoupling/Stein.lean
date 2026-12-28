/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.UnboundedEnvelope
import EmpiricalProcess.GaussianApproximation.CLTRectangles

/-!
# Stein comparison of smooth maxima and Gaussian couplings with the `n^{-1/6}` rate

Sources:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651.
* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.
* V. Strassen (1965), The existence of probability measures with given marginals, *Ann. Math.
  Statist.* 36, 423–439, Theorem 11 (through `StrassenCoupling.StrassenTheorem`).

Locators: [CCK16] Theorem 2.1 and (7), p. 3636; Theorem 3.1, p. 3638; Lemma 4.1 and (10),
p. 3639; proof of Theorem 2.1, Steps 1–3, pp. 3639–3640, Step 4 with (13)–(14), pp. 3640–3641,
Step 5, p. 3641; Lemma 5.1, p. 3647; proof of Theorem 3.1, p. 3648. [CCK17] proof of
Lemma 5.1, Step 1, (22)–(24) and (26)–(31), pp. 2326–2330.

## Main results

Notation: `S^X = n^{-1/2} ∑ᵢ Xᵢ` (`normSum`), `F_β` the smooth maximum (`softMax`),
`K(β, r) = c₃/r³ + 6c₂β/r² + 6c₁β²/r` (`smoothCost`), `ℓ = max(1, log p)`, and
`M_X(T) = n⁻¹ ∑ᵢ E[‖Xᵢ‖³; ‖Xᵢ‖ > T]` (sup norm; `tailMoment`).

1. **Stein comparison of smoothed indicators** (`abs_integral_setSmooth_sum_sub_le`): for
   independent pairs `(aᵢ, bᵢ)` with matching first and second moments, `E[aᵢⱼ bᵢₖ] = 0`,
   coordinatewise third moments `∑ᵢ (E|aᵢⱼ|³ + E|bᵢⱼ|³) ≤ Lc` and any truncation level
   `0 ≤ ρ ≤ β⁻¹`, `|E g(F_β(∑aᵢ − y)) − E g(F_β(∑bᵢ − y))|` is at most
   `(π/2) K(β, r) (2e¹² Lc + (e⁶ + ½) ∑ᵢ E[sᵢ³; sᵢ > ρ])`, `sᵢ = ‖aᵢ‖ + ‖bᵢ‖`, for the smoothed
   indicator `g = setSmooth A r 0` of an arbitrary set `A`. This is the Slepian smart path with
   leave-one-out Taylor expansion and truncation (`HighDimCLTRate.abs_integral_sum_sub_le_loc`)
   with the localization set taken to be everything, as in [CCK16], proof of Theorem 3.1.
2. **[CCK16], Theorem 3.1** (`measureReal_vmax_sum_add_mem_le_stein`,
   `measureReal_vmax_normSum_add_mem_le_stein`, `measureReal_vmax_normSum_add_mem_le_stein_rate`):
   for every `δ > 0`, shift `c` and every set `A ⊆ ℝ`,
   `P(maxⱼ (S^X + c)ⱼ ∈ A) ≤ P(maxⱼ (S^Y + c)ⱼ ∈ A^{4δ})`
   `  + C ℓ²/(δ³√n) (L + M_X(T) + M_Y(T))`, `T = δ√n/(3ℓ)`, `C = steinConst`,
   where `L ≥ n⁻¹ ∑ᵢ (E|Xᵢⱼ|³ + E|Yᵢⱼ|³)` for all `j`. Gaussian form with `L` from `X` alone:
   `measureReal_vmax_normSum_add_mem_le_gaussian`.
3. **Reduction of suprema to nets and coupling** (`measureReal_shiftedSup_mem_le_of_netComparison`,
   `exists_shiftedSup_coupled_of_netComparison`): any comparison inequality for the net maxima
   gives the Strassen-form inequality and, with Strassen's theorem and an independent uniform
   variable, a coupling for `Z = sup_t (c t + 𝔾ₙ t)` and `Z̃ = sup_t (c t + G t)`. With item 2:
   `measureReal_shiftedSup_mem_le_stein`, `exists_shiftedSup_coupled_stein`.
4. **[CCK16], Theorem 2.1, with the `Kₙ`-optimized rate**
   (`exists_shiftedSup_coupled_of_isVCType_stein`): for a countable VC-type class with envelope
   `F ∈ L^q`, `q ≥ 3`, `P|f|³ ≤ m₃`, Gaussian comparison vectors with `E‖Yᵢ‖^q ≤ m_Y`, and the
   smoothing scale `δₙ = steinDelta ℓ L m γ q n` (`L = 8(1 + 12√3) m₃`, `m = 2^{q+1} m_q + m_Y`),
   `P(|Z − W| > 2ε + r₁ + r₂ + 4δₙ) ≤ 2Cγ + (e^{−t} + γ) + exp(−2x²/(π²σ²))`, where
   `δₙ ≍ (m₃ ℓ²/γ)^{1/3} n^{-1/6} + (ℓ^{q−1} (m_q + m_Y)/γ)^{1/q} n^{-1/2+1/q}`: the two terms
   of [CCK16], (7). The moment bounds behind it: `integral_abs_netEvalVec_pow_three_le`
   (`Lₙ ≤ 8 sup_f P|f|³`), `integral_norm_netEvalVec_rpow_le` (`E‖Xᵢ‖^q ≤ 2^{q+1} P|F|^q`),
   and the balance `stein_rate_le`, `steinDelta_spec` (Step 5).
5. **Non-vacuity**: `radGaussCopy_vmax_mem_le_gaussian` (item 2: Rademacher against independent
   standard Gaussian vectors) and `radGaussCopy_shiftedSup_mem_le_stein` (item 3 with item 2,
   coordinate projections).

## Relation to the third-order Lindeberg couplings

`SupremumCoupling`, `SupremumCoupling` and `SupremumCoupling` compare the net maxima by the
third-order Lindeberg bound, whose error `K(β, r) n^{-3/2} ∑ᵢ E‖Xᵢ‖³` involves the third moment
of the sup norm, of the order of `E (F + PF)³`. Here the leading term involves only the
coordinatewise third moments (`Lₙ ≤ 8 sup_f P|f|³`); the sup norm enters through the truncated
tails `M_X`, `M_Y`, which the `q`-th moments make of order `n^{-1/2+1/q}` in `δₙ`. This is the
improvement that [CCK16], Theorem 2.1 obtains from its Theorem 3.1.

## Deviations from [CCK16] in the interfaces of this module

* **Comparison vectors.** Items 1–3 need only matching first two moments and
  `E[Xᵢⱼ Yᵢₖ] = 0`; the `Yᵢ` need not be Gaussian. Gaussianity is used only to bound the
  third moments of `Y` by those of `X` and for the Gaussian moduli.
* **Constants and thresholds.** `C₇ = 4`, `C₈ = steinConst` are explicit (with the uncomputed
  smoothing constants `cₖ = bumpC k`); the truncation level is `δ√n/(3ℓ)` (in [CCK16],
  `δ√n/log p`); `ℓ = max(1, log p)` allows every `p ≥ 1`; every set `A`, not only Borel sets.
* **Probability terms in item 4.** The error is `2Cγ + γ + e^{−t} + exp(−2x²/(π²σ²))` with
  free `t, x ≥ 0` (in [CCK16], `C₂(γ + n^{-1})`); the condition `Kₙ³ ≤ n` of [CCK16] is not
  used: it serves there to bound `M_{n,Y}` by the `ψ₁` maximal inequality, which is replaced
  here by the hypothesis `E‖Yᵢ‖^q ≤ m_Y`.
* **Discretization.** The empirical modulus `r₁` is that of `SupremumCoupling` (Bousquet's
  inequality on the truncated class; of order `(t + γ) γ^{-1/q} n^{-1/2+1/q} ‖F‖_{μ,q}`, one
  factor `log(1/γ)` above [CCK16], (12), at `t = log(1/γ)`), the Gaussian modulus `r₂` that of
  `SupremumCoupling` (Dudley and Borell–TIS); the net is an input and `T` is countable.

`SupremumCoupling` gives the original-data, full-index ordinary probability comparison
and fresh-seed coupling with native source covering/q≥4 inputs, `ordinaryCouplingRate`, and
`Kₙ³ ≤ n`. Joint pointwise/shift approximation and common whole-path uniform L2 continuity are
retained. The loss notes above describe the given-net interfaces of this module.

## Not formalized in this module

* The bound on `E‖Yᵢ‖^q` for Gaussian `Yᵢ` enters item 4 as the moment hypothesis `m_Y`; it is
  discharged in `SupremumCoupling.exists_shiftedSup_coupled_of_isVCType_gaussian`
  (`E‖Yᵢ‖^q ≤ 2 (q + 2)^{q/2} (σ √(log p) + σ)^q`), at the cost noted there.
* Strassen's theorem (an explicit hypothesis here, proved as
  `StrassenProof.strassenTheorem_real`); the construction of the net;
  [CCK16], Lemma 6.1 in the `‖max_i F(Xᵢ)‖_q` form; a full example of item 4.
* The empirical-bootstrap coupling of Theorem 2.3 (the multiplier-bootstrap coupling of
  Theorem 2.2, for bounded classes, is in `SupremumCoupling`, through the conditional
  Strassen theorem of `SupremumCoupling`); Theorem 3.2 and
  Theorem 2.2 in the form (15) given the data are in `SupremumCoupling`, Lemma 2.2 and the
  multiplier modulus given the data in `SupremumCoupling`, and Theorem 2.3 given the data
  in `SupremumCoupling`.
-/

namespace EmpiricalProcess
namespace SupremumCoupling

open MeasureTheory ProbabilityTheory Real Set Metric GaussianComparison GaussianApprox
  HighDimCLT HighDimCLTRate HighDimCLTKeyLemma SupremumGaussianApprox StrassenCoupling
  SupremumCoupling
open scoped ENNReal

/-! ### A stable majorant for smoothed indicators of arbitrary sets -/

section Majorant

variable {p : ℕ} [NeZero p]

/-- The majorant `e⁶ Uⱼₖₗ(π(w − y))` of the third partials of `z ↦ g(F_β(z − y))` for the
smoothed indicator `g = setSmooth A r 0` (`|g^{(k)}| ≤ cₖ/rᵏ`), with `U = thirdMaj` the
explicit majorant of [CCK17], (22)–(24) (the library's own choice). -/
noncomputable def setSmoothMaj (β r : ℝ) (y w : Fin p → ℝ) (i j k : Fin p) : ℝ :=
  rexp 6 * thirdMaj (bumpC 1 / r ^ 1) (bumpC 2 / r ^ 2) (bumpC 3 / r ^ 3) β
    (softMaxWeight β (w - y)) i j k

lemma measurable_setSmoothMaj {β : ℝ} (hβ : 0 < β) (r : ℝ) (y : Fin p → ℝ) (i j k : Fin p) :
    Measurable fun w => setSmoothMaj β r y w i j k :=
  (((continuous_thirdMaj _ _ _ _ i j k).comp ((continuous_softMaxWeight hβ.ne').comp
    (continuous_id.sub continuous_const))).measurable).const_mul _

omit [NeZero p] in
lemma setSmoothMaj_nonneg {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (y w : Fin p → ℝ)
    (i j k : Fin p) : 0 ≤ setSmoothMaj β r y w i j k := by
  have := bumpC_nonneg 1; have := bumpC_nonneg 2; have := bumpC_nonneg 3
  exact mul_nonneg (Real.exp_pos _).le (thirdMaj_nonneg (softMaxWeight_nonneg β _)
    (by positivity) (by positivity) (by positivity) hβ.le i j k)

/-- [CCK17], (23), for `setSmoothMaj`: the sum of the majorant is `e⁶ K(β, r)`. -/
lemma sum_setSmoothMaj (β r : ℝ) (y w : Fin p → ℝ) :
    ∑ i, ∑ j, ∑ k, setSmoothMaj β r y w i j k = rexp 6 * smoothCost β r := by
  simp only [setSmoothMaj, ← Finset.mul_sum]
  rw [sum_thirdMaj (sum_softMaxWeight β (w - y))]
  unfold smoothCost
  ring

/-- [CCK17], (22) and (24), for the smoothed indicator of an arbitrary set: for
`‖u‖ ≤ β⁻¹` and `τ ∈ [0, 1]`, the third partials of `z ↦ g(F_β(z − y))` at `w + τu` are
bounded by `setSmoothMaj β r y w`. -/
theorem abs_setSoftMaxThird_D3_le (A : Set ℝ) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (y w u : Fin p → ℝ) (hu : ‖u‖ ≤ β⁻¹) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (i j k : Fin p) :
    |(setSoftMaxThird A hβ hr y).D3 i j k (w + τ • u)| ≤ setSmoothMaj β r y w i j k := by
  have h1 := abs_comp_thirdPartial_le_thirdMaj hβ (hasDerivAt_setSmooth A hr 0)
    (hasDerivAt_setSmooth A hr 1) (hasDerivAt_setSmooth A hr 2) (abs_setSmooth_le A hr 1)
    (abs_setSmooth_le A hr 2) (abs_setSmooth_le A hr 3) (w + τ • u - y) i j k
  have hc1 := bumpC_nonneg 1; have hc2 := bumpC_nonneg 2; have hc3 := bumpC_nonneg 3
  have h2 := thirdMaj_add_le hβ (M₁ := bumpC 1 / r ^ 1) (M₂ := bumpC 2 / r ^ 2)
    (M₃ := bumpC 3 / r ^ 3) (by positivity) (by positivity) (by positivity) (w - y) (τ • u)
    (fun l => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hτ.1]
      calc τ * |u l| ≤ 1 * ‖u‖ :=
            mul_le_mul hτ.2 (abs_coord_le_norm u l) (abs_nonneg _) zero_le_one
        _ ≤ β⁻¹ := by rw [one_mul]; exact hu) i j k
  have e1 : w + τ • u - y = w - y + τ • u := by abel
  calc |(setSoftMaxThird A hβ hr y).D3 i j k (w + τ • u)|
      ≤ thirdMaj (bumpC 1 / r ^ 1) (bumpC 2 / r ^ 2) (bumpC 3 / r ^ 3) β
          (softMaxWeight β (w + τ • u - y)) i j k := h1
    _ = thirdMaj (bumpC 1 / r ^ 1) (bumpC 2 / r ^ 2) (bumpC 3 / r ^ 3) β
          (softMaxWeight β (w - y + τ • u)) i j k := by rw [e1]
    _ ≤ _ := h2

/-- Stability of the majorant ([CCK17], (24)): `setSmoothMaj w ≤ e⁶ setSmoothMaj (w + u)` for
`‖u‖ ≤ β⁻¹`. -/
lemma setSmoothMaj_le_add {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (y w u : Fin p → ℝ)
    (hu : ‖u‖ ≤ β⁻¹) (i j k : Fin p) :
    setSmoothMaj β r y w i j k ≤ rexp 6 * setSmoothMaj β r y (w + u) i j k := by
  have := bumpC_nonneg 1; have := bumpC_nonneg 2; have := bumpC_nonneg 3
  have h := thirdMaj_le_add hβ (M₁ := bumpC 1 / r ^ 1) (M₂ := bumpC 2 / r ^ 2)
    (M₃ := bumpC 3 / r ^ 3) (by positivity) (by positivity) (by positivity) (w - y) u
    (fun l => (abs_coord_le_norm u l).trans hu) i j k
  have e1 : w - y + u = w + u - y := by abel
  rw [e1] at h
  simp only [setSmoothMaj]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

end Majorant

/-! ### The Stein comparison of smoothed indicators of maxima -/

section Comparison

variable {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ}

/-- **Stein (Slepian smart-path) comparison of a smoothed indicator of the smooth maximum**
(the abstract form of [CCK16], proof of Theorem 3.1, p. 3648, with the smoothing of its
Lemma 5.1, p. 3647; it runs [CCK17], proof of Lemma 5.1, Step 1, with the localization factor
bounded by `1`). Let `(aᵢ, bᵢ)`,
`i = 1, …, n`, be independent pairs of random vectors in `ℝᵖ` with finite third moments of the
sup norm, `E aᵢ = E bᵢ = 0`, `E[aᵢⱼ bᵢₖ] = 0` and `E[aᵢⱼ aᵢₖ] = E[bᵢⱼ bᵢₖ]`, and let
`∑ᵢ (E|aᵢⱼ|³ + E|bᵢⱼ|³) ≤ Lc` for every `j`. For every set `A ⊆ ℝ`, `β, r > 0`, `y ∈ ℝᵖ` and
truncation level `0 ≤ ρ ≤ β⁻¹`, with `g = setSmooth A r 0` and `K = K(β, r)` (`smoothCost`),
`|E g(F_β(∑ aᵢ − y)) − E g(F_β(∑ bᵢ − y))|`
`  ≤ (π/2) K (2 e¹² Lc + (e⁶ + ½) ∑ᵢ E[sᵢ³; sᵢ > ρ])`, `sᵢ = ‖aᵢ‖ + ‖bᵢ‖`.
Unlike the third-order Lindeberg bound, the moment term `Lc` is coordinatewise; the sup norm
enters only through the truncated term. The `bᵢ` need not be Gaussian. The constants `e⁶`,
`e¹²`, `π/2` are the library's own ([CCK16]: universal constants). -/
theorem abs_integral_setSmooth_sum_sub_le (A : Set ℝ) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (y : Fin p → ℝ) {a b : Fin n → Ω → Fin p → ℝ}
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hind : iIndepFun (fun i ω => (a i ω, b i ω)) P)
    (ha3 : ∀ i, Integrable (fun ω => ‖a i ω‖ ^ 3) P)
    (hb3 : ∀ i, Integrable (fun ω => ‖b i ω‖ ^ 3) P)
    (ha1 : ∀ i j, ∫ ω, a i ω j ∂P = 0) (hb1 : ∀ i j, ∫ ω, b i ω j ∂P = 0)
    (hab : ∀ i j k, ∫ ω, a i ω j * b i ω k ∂P = 0)
    (h2 : ∀ i j k, ∫ ω, a i ω j * a i ω k ∂P = ∫ ω, b i ω j * b i ω k ∂P)
    {Lc : ℝ} (hLc : 0 ≤ Lc)
    (hL : ∀ j, ∑ i, (∫ ω, |a i ω j| ^ 3 ∂P + ∫ ω, |b i ω j| ^ 3 ∂P) ≤ Lc)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρβ : ρ ≤ β⁻¹) :
    |∫ ω, setSmooth A r 0 (softMax β (∑ i, a i ω - y)) ∂P
        - ∫ ω, setSmooth A r 0 (softMax β (∑ i, b i ω - y)) ∂P|
      ≤ π / 2 * smoothCost β r * (2 * rexp 12 * Lc + (rexp 6 + 1 / 2) * ∑ i,
          ∫ ω in {ω | ρ < ‖a i ω‖ + ‖b i ω‖}, (‖a i ω‖ + ‖b i ω‖) ^ 3 ∂P) := by
  have h := abs_integral_sum_sub_le_loc (setSoftMaxThird A hβ hr y) ha hb hind ha3 hb3 ha1
    hb1 hab h2 hLc hL hρ (G := setSmoothMaj β r y) (measurable_setSmoothMaj hβ r y)
    (setSmoothMaj_nonneg hβ hr y) (CG := rexp 6 * smoothCost β r)
    (fun w => (sum_setSmoothMaj β r y w).le) MeasurableSet.univ MeasurableSet.univ
    (Real.exp_pos 6).le
    (fun w u hu τ hτ i j k => by
      simp only [Set.indicator_univ]
      exact abs_setSoftMaxThird_D3_le A hβ hr y w u (hu.trans hρβ) hτ i j k)
    (fun w u hu i j k => by
      simp only [Set.indicator_univ]
      exact setSmoothMaj_le_add hβ hr y w u (hu.trans hρβ) i j k)
    (ε := 1) (fun θ _ => measureReal_le_one)
  have hC3 : (setSoftMaxThird A hβ hr y).C3 = smoothCost β r := rfl
  rw [hC3] at h
  have e12 : rexp 12 = rexp 6 * rexp 6 := by rw [← Real.exp_add]; norm_num
  refine h.trans (le_of_eq ?_)
  rw [e12]
  ring

/-- **Strassen-form comparison of maxima by the Stein bound** (the library's analogue of the
display opening the proof of [CCK16], Theorem 3.1, p. 3648, for sums of independent pairs).
Under the hypotheses of `abs_integral_setSmooth_sum_sub_le`, for every shift `c ∈ ℝᵖ`,
`β, r > 0`, `0 ≤ ρ ≤ β⁻¹` and **every** set `A ⊆ ℝ`,
`P(maxⱼ (∑aᵢ + c)ⱼ ∈ A) ≤ P(maxⱼ (∑bᵢ + c)ⱼ ∈ A^{2r + 2β⁻¹ log p})`
`  + (π/2) K(β, r) (2 e¹² Lc + (e⁶ + ½) ∑ᵢ E[sᵢ³; sᵢ > ρ])`. -/
theorem measureReal_vmax_sum_add_mem_le_stein {a b : Fin n → Ω → Fin p → ℝ}
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hind : iIndepFun (fun i ω => (a i ω, b i ω)) P)
    (ha3 : ∀ i, Integrable (fun ω => ‖a i ω‖ ^ 3) P)
    (hb3 : ∀ i, Integrable (fun ω => ‖b i ω‖ ^ 3) P)
    (ha1 : ∀ i j, ∫ ω, a i ω j ∂P = 0) (hb1 : ∀ i j, ∫ ω, b i ω j ∂P = 0)
    (hab : ∀ i j k, ∫ ω, a i ω j * b i ω k ∂P = 0)
    (h2 : ∀ i j k, ∫ ω, a i ω j * a i ω k ∂P = ∫ ω, b i ω j * b i ω k ∂P)
    {Lc : ℝ} (hLc : 0 ≤ Lc)
    (hL : ∀ j, ∑ i, (∫ ω, |a i ω j| ^ 3 ∂P + ∫ ω, |b i ω j| ^ 3 ∂P) ≤ Lc)
    {β r ρ : ℝ} (hβ : 0 < β) (hr : 0 < r) (hρ : 0 ≤ ρ) (hρβ : ρ ≤ β⁻¹) (c : Fin p → ℝ)
    (A : Set ℝ) :
    P.real {ω | vmax (∑ i, a i ω + c) ∈ A}
      ≤ P.real {ω | vmax (∑ i, b i ω + c) ∈ cthickening (2 * r + 2 * (Real.log p / β)) A}
        + π / 2 * smoothCost β r * (2 * rexp 12 * Lc + (rexp 6 + 1 / 2) * ∑ i,
          ∫ ω in {ω | ρ < ‖a i ω‖ + ‖b i ω‖}, (‖a i ω‖ + ‖b i ω‖) ^ 3 ∂P) := by
  set e := Real.log p / β with he_def
  have he : 0 ≤ e := log_card_div_nonneg hβ
  set B := cthickening e A with hB_def
  have hlind := abs_integral_setSmooth_sum_sub_le B hβ hr (-c) ha hb hind ha3 hb3 ha1 hb1 hab
    h2 hLc hL hρ hρβ
  have hcont : Continuous fun z : Fin p → ℝ => setSmooth B r 0 (softMax β (z - -c)) :=
    (setSoftMaxThird B hβ hr (-c)).continuous
  set h : (Fin p → ℝ) → ℝ := fun z => setSmooth B r 0 (softMax β (z - -c)) with hh
  have hSa : Measurable fun ω => ∑ i, a i ω := Finset.measurable_fun_sum _ fun i _ => ha i
  have hSb : Measurable fun ω => ∑ i, b i ω := Finset.measurable_fun_sum _ fun i _ => hb i
  have hint : ∀ {S : Ω → Fin p → ℝ}, Measurable S → Integrable (fun ω => h (S ω)) P :=
    fun hS => Integrable.of_bound (hcont.measurable.comp hS).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_setSmooth_zero_le _ _ _)
  have step1 : P.real {ω | vmax (∑ i, a i ω + c) ∈ A} ≤ ∫ ω, h (∑ i, a i ω) ∂P := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => setSmooth_zero_nonneg B r _) (hint hSa) 1
    rw [one_mul] at hm
    refine le_trans (measureReal_mono ?_) hm
    intro ω hω
    change vmax (∑ i, a i ω + c) ∈ A at hω
    show 1 ≤ h (∑ i, a i ω)
    have hB : softMax β (∑ i, a i ω + c) ∈ B :=
      mem_cthickening_of_dist_le _ _ e A hω (by rw [dist_comm]; exact dist_vmax_softMax_le hβ _)
    simp only [h, sub_neg_eq_add, setSmooth_zero_eq_one B hr hB, le_refl]
  set C := cthickening (2 * r + 2 * e) A with hC_def
  have hCm : MeasurableSet {ω | vmax (∑ i, b i ω + c) ∈ C} :=
    (continuous_vmax.measurable.comp (hSb.add_const c)) isClosed_cthickening.measurableSet
  have step3 : ∫ ω, h (∑ i, b i ω) ∂P ≤ P.real {ω | vmax (∑ i, b i ω + c) ∈ C} := by
    rw [← integral_indicator_one hCm]
    refine integral_mono (hint hSb) ((integrable_const (1 : ℝ)).indicator hCm) fun ω => ?_
    by_cases hω : ω ∈ {ω | vmax (∑ i, b i ω + c) ∈ C}
    · rw [indicator_of_mem hω, Pi.one_apply]; exact setSmooth_zero_le_one _ _ _
    · rw [indicator_of_notMem hω]
      by_contra hpos
      apply hω
      have hne : setSmooth B r 0 (softMax β (∑ i, b i ω + c)) ≠ 0 := by
        intro h0; apply hpos; simp only [h, sub_neg_eq_add, h0, le_refl]
      have h2r := mem_cthickening_of_setSmooth_ne_zero B hr hne
      have h3 := cthickening_cthickening_subset (by positivity : 0 ≤ 2 * r) he A h2r
      have h4 := mem_cthickening_of_dist_le _ _ e _ h3 (dist_vmax_softMax_le hβ _)
      have h5 := cthickening_cthickening_subset he (by positivity) A h4
      show vmax _ ∈ C
      rw [hC_def, show 2 * r + 2 * e = e + (2 * r + e) by ring]
      exact h5
  have := (le_abs_self _).trans hlind
  linarith

omit [NeZero p] [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma interpA_one_eq (X Y : Fin n → Ω → Fin p → ℝ) :
    interpA X Y 1 = fun i ω => (√(n : ℝ))⁻¹ • X i ω := by
  funext i ω j
  rw [interpA_apply]
  simp

omit [NeZero p] [IsProbabilityMeasure P] in
lemma integral_smul_coord (s : ℝ) (U : Ω → Fin p → ℝ) (j : Fin p) :
    ∫ ω, (s • U ω) j ∂P = s * ∫ ω, U ω j ∂P := by
  simp only [Pi.smul_apply, smul_eq_mul]; rw [integral_const_mul]

omit [NeZero p] [IsProbabilityMeasure P] in
lemma integral_smul_coord_mul (s : ℝ) (U V : Ω → Fin p → ℝ) (j k : Fin p) :
    ∫ ω, (s • U ω) j * (s • V ω) k ∂P = s ^ 2 * ∫ ω, U ω j * V ω k ∂P := by
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; funext ω; ring

/-- **[CCK16], Theorem 3.1, with free smoothing parameters** (the library's own form). Let
`(X₁, Y₁), …, (Xₙ, Yₙ)` be independent pairs of random vectors in `ℝᵖ`, `n ≥ 1`, with finite
third moments of the sup norm, `E Xᵢ = E Yᵢ = 0`, `E[Xᵢⱼ Yᵢₖ] = 0` (for instance `Xᵢ`
independent of `Yᵢ`) and `E[Xᵢⱼ Xᵢₖ] = E[Yᵢⱼ Yᵢₖ]`, and let
`n⁻¹ ∑ᵢ (E|Xᵢⱼ|³ + E|Yᵢⱼ|³) ≤ L` for every `j`. Then for every `c ∈ ℝᵖ`, `β, r > 0`,
`0 ≤ ρ ≤ β⁻¹` and every set `A ⊆ ℝ`, with `S^X = n^{-1/2} ∑ Xᵢ` (`normSum`),
`P(maxⱼ (S^X + c)ⱼ ∈ A) ≤ P(maxⱼ (S^Y + c)ⱼ ∈ A^{2r + 2β⁻¹ log p})`
`  + (π/2) K(β, r) n^{-1/2} (16 e¹² L + 27 (e⁶ + ½) (M_X + 2 M_Y))`,
where `M_X = n⁻¹ ∑ᵢ E[‖Xᵢ‖³; ‖Xᵢ‖ > ρ √n/3]` (`tailMoment`) and likewise `M_Y`. The `Yᵢ` need
not be Gaussian. -/
theorem measureReal_vmax_normSum_add_mem_le_stein (hn : 0 < n) {X Y : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hXY : ∀ i j k, ∫ ω, X i ω j * Y i ω k ∂P = 0)
    (h2 : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = ∫ ω, Y i ω j * Y i ω k ∂P) {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P) ≤ L)
    {β r ρ : ℝ} (hβ : 0 < β) (hr : 0 < r) (hρ : 0 ≤ ρ) (hρβ : ρ ≤ β⁻¹) (c : Fin p → ℝ)
    (A : Set ℝ) :
    P.real {ω | vmax (normSum X ω + c) ∈ A}
      ≤ P.real {ω | vmax (normSum Y ω + c) ∈ cthickening (2 * r + 2 * (Real.log p / β)) A}
        + π / 2 * smoothCost β r * (√(n : ℝ))⁻¹ * (16 * rexp 12 * L + 27 * (rexp 6 + 1 / 2)
          * (tailMoment P X (ρ * √(n : ℝ) / 3) + 2 * tailMoment P Y (ρ * √(n : ℝ) / 3))) := by
  set s : ℝ := (√(n : ℝ))⁻¹ with hs_def
  have hs : 0 ≤ s := inv_nonneg.2 (Real.sqrt_nonneg _)
  set a : Fin n → Ω → Fin p → ℝ := fun i ω => s • X i ω with ha_def
  set b : Fin n → Ω → Fin p → ℝ := fun i ω => s • Y i ω with hb_def
  have hA : interpA X Y 1 = a := interpA_one_eq X Y
  have hB : interpB Y = b := rfl
  have hnorm : ∀ v : Fin p → ℝ, ‖s • v‖ ^ 3 = s ^ 3 * ‖v‖ ^ 3 := by
    intro v; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, mul_pow]
  have ha : ∀ i, Measurable (a i) := fun i => (hX i).const_smul s
  have hb : ∀ i, Measurable (b i) := fun i => (hY i).const_smul s
  have hind' : iIndepFun (fun i ω => (a i ω, b i ω)) P :=
    hind.comp (fun _ q => (s • q.1, s • q.2)) (fun _ => by fun_prop)
  have ha3 : ∀ i, Integrable (fun ω => ‖a i ω‖ ^ 3) P := fun i => by
    simp only [a, hnorm]; exact (hX3 i).const_mul _
  have hb3 : ∀ i, Integrable (fun ω => ‖b i ω‖ ^ 3) P := fun i => by
    simp only [b, hnorm]; exact (hY3 i).const_mul _
  have ha1 : ∀ i j, ∫ ω, a i ω j ∂P = 0 := fun i j => by
    simp only [a]; rw [integral_smul_coord, hX1, mul_zero]
  have hb1 : ∀ i j, ∫ ω, b i ω j ∂P = 0 := fun i j => by
    simp only [b]; rw [integral_smul_coord, hY1, mul_zero]
  have hab : ∀ i j k, ∫ ω, a i ω j * b i ω k ∂P = 0 := fun i j k => by
    simp only [a, b]; rw [integral_smul_coord_mul, hXY, mul_zero]
  have h2' : ∀ i j k, ∫ ω, a i ω j * a i ω k ∂P = ∫ ω, b i ω j * b i ω k ∂P := fun i j k => by
    simp only [a, b]; rw [integral_smul_coord_mul, integral_smul_coord_mul, h2]
  have hcube : ∀ (Z : Fin n → Ω → Fin p → ℝ) (i : Fin n) (j : Fin p),
      0 ≤ ∫ ω, |Z i ω j| ^ 3 ∂P :=
    fun _ _ _ => integral_nonneg fun ω => by positivity
  have hL2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
      + ∫ ω, |Y i ω j| ^ 3 ∂P) ≤ 2 * L := fun j => by
    have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have hle : ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
        + ∫ ω, |Y i ω j| ^ 3 ∂P)
        ≤ 2 * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := hcube X i j
      linarith
    have h1 := mul_le_mul_of_nonneg_left hle hn0
    have h3 := hL j
    nlinarith
  have hL0 : 0 ≤ L := by
    have h0 := hL 0
    have : 0 ≤ (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω 0| ^ 3 ∂P + ∫ ω, |Y i ω 0| ^ 3 ∂P) :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ =>
        add_nonneg (hcube X i 0) (hcube Y i 0))
    linarith
  have hLc : ∀ j, ∑ i, (∫ ω, |a i ω j| ^ 3 ∂P + ∫ ω, |b i ω j| ^ 3 ∂P) ≤ 4 * s * (2 * L) :=
    fun j => by
      have := sum_integral_abs_interp_pow_three_le hn hX hY hY hX3 hY3 hY3
        (v := 1) ⟨zero_le_one, le_rfl⟩ hL2 j
      rwa [hA, hB] at this
  have htail := sum_setIntegral_interp_le hn hX hY hY hX3 hY3 hY3 (v := 1)
    ⟨zero_le_one, le_rfl⟩ ρ
  rw [hA, hB] at htail
  have main := measureReal_vmax_sum_add_mem_le_stein ha hb hind' ha3 hb3 ha1 hb1 hab h2'
    (by positivity) hLc hβ hr hρ hρβ c A
  have hSX : ∀ ω, normSum X ω = ∑ i, a i ω := fun ω => Finset.smul_sum ..
  have hSY : ∀ ω, normSum Y ω = ∑ i, b i ω := fun ω => Finset.smul_sum ..
  simp only [← hSX, ← hSY] at main
  have hK : 0 ≤ smoothCost β r := by
    have := bumpC_nonneg 1; have := bumpC_nonneg 2; have := bumpC_nonneg 3
    unfold smoothCost; positivity
  have hpi : 0 ≤ π / 2 * smoothCost β r := by positivity
  refine main.trans (add_le_add_right (le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left htail (by positivity)) _) hpi) ?_) _)
  ring

/-- The constant of `measureReal_vmax_normSum_add_mem_le_stein_rate`:
`(π/2) (c₃ + 6c₂ + 6c₁) (16 e¹² + 54 (e⁶ + 1))` (the library's own; [CCK16]: `C₈`). -/
noncomputable def steinConst : ℝ :=
  π / 2 * (bumpC 3 + 6 * bumpC 2 + 6 * bumpC 1) * (16 * rexp 12 + 54 * (rexp 6 + 1))

lemma steinConst_nonneg : 0 ≤ steinConst := by
  have := bumpC_nonneg 1; have := bumpC_nonneg 2; have := bumpC_nonneg 3
  unfold steinConst; positivity

lemma smoothCost_div_le {ℓ δ : ℝ} (hℓ : 1 ≤ ℓ) (hδ : 0 < δ) :
    smoothCost (ℓ / δ) δ ≤ (bumpC 3 + 6 * bumpC 2 + 6 * bumpC 1) * ℓ ^ 2 / δ ^ 3 := by
  have hc1 := bumpC_nonneg 1; have hc2 := bumpC_nonneg 2; have hc3 := bumpC_nonneg 3
  have hcost : smoothCost (ℓ / δ) δ
      = (bumpC 3 + 6 * bumpC 2 * ℓ + 6 * bumpC 1 * ℓ ^ 2) / δ ^ 3 := by
    unfold smoothCost; field_simp
  rw [hcost]
  have hK : bumpC 3 + 6 * bumpC 2 * ℓ + 6 * bumpC 1 * ℓ ^ 2
      ≤ (bumpC 3 + 6 * bumpC 2 + 6 * bumpC 1) * ℓ ^ 2 := by
    have hl2 : 1 ≤ ℓ ^ 2 := by nlinarith
    have hl3 : ℓ ≤ ℓ ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hl2 hc3, mul_le_mul_of_nonneg_left hl3 hc2]
  exact div_le_div_of_nonneg_right hK (by positivity)

/-- **[CCK16], Theorem 3.1** (p. 3638), in the library's form: under the hypotheses of
`measureReal_vmax_normSum_add_mem_le_stein`, for every `δ > 0`, every `c ∈ ℝᵖ` and every set
`A ⊆ ℝ`, with `ℓ = max(1, log p)`,
`P(maxⱼ (S^X + c)ⱼ ∈ A) ≤ P(maxⱼ (S^Y + c)ⱼ ∈ A^{4δ}) + C ℓ²/(δ³ √n) (L + M_X + M_Y)`,
`M_X = n⁻¹ ∑ᵢ E[‖Xᵢ‖³; ‖Xᵢ‖ > δ√n/(3ℓ)]`, `M_Y` likewise, `C = steinConst`.
Deviations from [CCK16]: the `Yᵢ` need only match the first two moments of the `Xᵢ` and be
uncorrelated with them (not Gaussian); `L` bounds the third moments of `X` and `Y` together
(for Gaussian `Yᵢ` this follows from those of `X`, see
`measureReal_vmax_normSum_add_mem_le_gaussian`); the truncation level is `δ√n/(3ℓ)` instead of
`δ√n/log p`; `C₇ = 4` and `C₈ = steinConst` are explicit; any `p ≥ 1` (with `ℓ ≥ 1` in place
of `log p`); every set `A`, not only Borel sets. [CCK16] states the result for uncentred
`Xᵢ`, `Yᵢ` with common means `μᵢ` and `Yᵢ − μᵢ ∼ N(0, Cov Xᵢ)`; this is the case
`c = n^{-1/2} ∑ᵢ μᵢ` of the centered form here. -/
theorem measureReal_vmax_normSum_add_mem_le_stein_rate (hn : 0 < n)
    {X Y : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hXY : ∀ i j k, ∫ ω, X i ω j * Y i ω k ∂P = 0)
    (h2 : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = ∫ ω, Y i ω j * Y i ω k ∂P) {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P) ≤ L)
    {δ : ℝ} (hδ : 0 < δ) (c : Fin p → ℝ) (A : Set ℝ) :
    P.real {ω | vmax (normSum X ω + c) ∈ A}
      ≤ P.real {ω | vmax (normSum Y ω + c) ∈ cthickening (4 * δ) A}
        + steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
          * (L + tailMoment P X (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))
            + tailMoment P Y (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))) := by
  set ℓ := max 1 (Real.log p) with hℓ_def
  have hℓ : 1 ≤ ℓ := le_max_left _ _
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  have hlog : Real.log p ≤ ℓ := le_max_right _ _
  have hβ : 0 < ℓ / δ := div_pos hℓ0 hδ
  have hρ : 0 ≤ δ / ℓ := (div_pos hδ hℓ0).le
  have hρβ : δ / ℓ ≤ (ℓ / δ)⁻¹ := by rw [inv_div]
  have h := measureReal_vmax_normSum_add_mem_le_stein hn hX hY hind hX3 hY3 hX1 hY1 hXY h2 hL
    hβ hδ hρ hρβ c A
  have hT : δ / ℓ * √(n : ℝ) / 3 = δ * √(n : ℝ) / (3 * ℓ) := by field_simp
  rw [hT] at h
  set T := δ * √(n : ℝ) / (3 * ℓ)
  have hsub : cthickening (2 * δ + 2 * (Real.log p / (ℓ / δ))) A ⊆ cthickening (4 * δ) A := by
    refine cthickening_mono ?_ A
    have : Real.log p / (ℓ / δ) ≤ δ := by
      rw [div_div_eq_mul_div, div_le_iff₀ hℓ0]; nlinarith
    linarith
  have hm := measureReal_mono (μ := P)
    (ofPred_subset_ofPred.2 fun ω (h : vmax (normSum Y ω + c)
      ∈ cthickening (2 * δ + 2 * (Real.log p / (ℓ / δ))) A) => hsub h)
  have hL0 : 0 ≤ L := by
    have h0 := hL 0
    have : 0 ≤ (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω 0| ^ 3 ∂P + ∫ ω, |Y i ω 0| ^ 3 ∂P) :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ =>
        add_nonneg (integral_nonneg fun ω => by positivity)
          (integral_nonneg fun ω => by positivity))
    linarith
  have htX := tailMoment_nonneg (P := P) X T
  have htY := tailMoment_nonneg (P := P) Y T
  have hK := smoothCost_div_le hℓ hδ
  have hK0 : 0 ≤ smoothCost (ℓ / δ) δ := by
    have := bumpC_nonneg 1; have := bumpC_nonneg 2; have := bumpC_nonneg 3
    unfold smoothCost; positivity
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hE : 16 * rexp 12 * L + 27 * (rexp 6 + 1 / 2) * (tailMoment P X T + 2 * tailMoment P Y T)
      ≤ (16 * rexp 12 + 54 * (rexp 6 + 1)) * (L + tailMoment P X T + tailMoment P Y T) := by
    have := Real.exp_pos 12; have := Real.exp_pos 6
    nlinarith
  have hfin : π / 2 * smoothCost (ℓ / δ) δ * (√(n : ℝ))⁻¹ * (16 * rexp 12 * L
      + 27 * (rexp 6 + 1 / 2) * (tailMoment P X T + 2 * tailMoment P Y T))
      ≤ steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ)) * (L + tailMoment P X T + tailMoment P Y T) := by
    have := bumpC_nonneg 1; have := bumpC_nonneg 2; have := bumpC_nonneg 3
    calc π / 2 * smoothCost (ℓ / δ) δ * (√(n : ℝ))⁻¹ * (16 * rexp 12 * L
          + 27 * (rexp 6 + 1 / 2) * (tailMoment P X T + 2 * tailMoment P Y T))
        ≤ π / 2 * ((bumpC 3 + 6 * bumpC 2 + 6 * bumpC 1) * ℓ ^ 2 / δ ^ 3) * (√(n : ℝ))⁻¹
          * ((16 * rexp 12 + 54 * (rexp 6 + 1)) * (L + tailMoment P X T
            + tailMoment P Y T)) := by gcongr
      _ = _ := by unfold steinConst; field_simp
  linarith

/-- **[CCK16], Theorem 3.1, Gaussian form** (p. 3638): the moment term involves the `Xᵢ`
only. Let `(Xᵢ, Yᵢ)` be independent pairs, `Xᵢ` centered with `E‖Xᵢ‖³ < ∞`, `Yᵢ` centered
Gaussian with the covariance of `Xᵢ` and `E[Xᵢⱼ Yᵢₖ] = 0` (for instance `Yᵢ` independent of
`Xᵢ`), and `n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ L` for every `j` (`L ≥ Lₙ` of [CCK16]). Then for every `δ > 0`,
`c ∈ ℝᵖ` and every set `A ⊆ ℝ`, with `ℓ = max(1, log p)` and `T = δ√n/(3ℓ)`,
`P(maxⱼ (S^X + c)ⱼ ∈ A) ≤ P(maxⱼ (S^Y + c)ⱼ ∈ A^{4δ})`
`  + C ℓ²/(δ³ √n) ((1 + 12√3) L + M_X + M_Y)`, `C = steinConst`,
`M_X = n⁻¹ ∑ᵢ E[‖Xᵢ‖³; ‖Xᵢ‖ > T]`, `M_Y` likewise. The other deviations are those of
`measureReal_vmax_normSum_add_mem_le_stein_rate`. -/
theorem measureReal_vmax_normSum_add_mem_le_gaussian (hn : 0 < n)
    {X Y : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hXY : ∀ i j k, ∫ ω, X i ω j * Y i ω k ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P) {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ L)
    {δ : ℝ} (hδ : 0 < δ) (c : Fin p → ℝ) (A : Set ℝ) :
    P.real {ω | vmax (normSum X ω + c) ∈ A}
      ≤ P.real {ω | vmax (normSum Y ω + c) ∈ cthickening (4 * δ) A}
        + steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
          * ((1 + 12 * √3) * L + tailMoment P X (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))
            + tailMoment P Y (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))) := by
  have hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P := fun i =>
    ((hG i).memLp (p := ((3 : ℕ) : ℝ≥0∞)) (by simp)).integrable_norm_pow (by norm_num)
  have hL' : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P)
      ≤ (1 + 12 * √3) * L := fun j => by
    have h3 := HighDimCLTRateApplications.thirdMoment_le_of_gaussCopy hX hY hY hG
      (fun i => rfl) hX3 hY1 hYY hL j
    refine le_trans ?_ h3
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
      (inv_nonneg.2 (Nat.cast_nonneg _))
    have : 0 ≤ ∫ ω, |Y i ω j| ^ 3 ∂P := integral_nonneg fun ω => by positivity
    linarith
  exact measureReal_vmax_normSum_add_mem_le_stein_rate hn hX hY hind hX3 hY3 hX1 hY1 hXY
    (fun i j k => (hYY i j k).symm) hL' hδ c A

end Comparison

/-! ### Non-vacuity of the comparison -/

section ComparisonExample

open HighDimCLTRateApplications

/-- **Non-vacuity of `measureReal_vmax_normSum_add_mem_le_gaussian`** (hence of
`measureReal_vmax_normSum_add_mem_le_stein_rate`). Under `radGaussCopyMeasure n p`, vectors
`Xᵢ` with i.i.d. Rademacher coordinates and independent standard Gaussian vectors `Yᵢ`
satisfy every hypothesis with `L = 1`, for every `n ≥ 1`, `δ > 0` and `A ⊆ ℝ`. Since
`‖Xᵢ‖ ≤ 1`, `M_X = 0` as soon as `δ√n ≥ 3ℓ`, so the error is
`C ℓ²/(δ³√n) (1 + 12√3 + M_Y)`, which tends to `0` as `n → ∞` for fixed `p`, `δ` (the
limit is not formalized). -/
theorem radGaussCopy_vmax_mem_le_gaussian (n p : ℕ) [NeZero p] (hn : 0 < n) {δ : ℝ}
    (hδ : 0 < δ) (A : Set ℝ) :
    (radGaussCopyMeasure n p).real {ω | vmax (normSum (radGaussCopyVec n p 0) ω + 0) ∈ A}
      ≤ (radGaussCopyMeasure n p).real {ω | vmax (normSum (radGaussCopyVec n p 1) ω + 0)
          ∈ cthickening (4 * δ) A}
        + steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
          * ((1 + 12 * √3) * 1 + tailMoment (radGaussCopyMeasure n p) (radGaussCopyVec n p 0)
              (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))
            + tailMoment (radGaussCopyMeasure n p) (radGaussCopyVec n p 1)
              (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, hX3, hX1, hY1, hYY, -, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨hind3, -, -, -, hXY, -⟩ :=
    gaussCopy_hypotheses hX hY hW hind hG hlawW hX1 hY1 hYY
  exact measureReal_vmax_normSum_add_mem_le_gaussian hn hX hY
    (hind3.comp (fun _ q => (q.1, q.2.1)) (fun _ => by fun_prop)) hG hX3 hX1 hY1 hXY hYY hL hδ
    0 A

end ComparisonExample

/-! ### Suprema of empirical processes -/

section Suprema

variable {Ω Ω' S T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {n p : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]

/-- **Reduction of the supremum to a comparison on a net** (the discretization step of [CCK16],
proof of Theorem 2.1, Steps 1 and 4, pp. 3639–3640, in abstract form). Data as in
`SupremumCoupling.measureReal_shiftedSup_mem_le`: the empirical process
`𝔾ₙ = centeredEmpProc P ξ f`, a shift `c`, a net `τ : Fin p → T` with projection `pr`,
`|c t − c (τ (pr t))| ≤ ε`, a process `G` on `(Ω', Q)` whose net marginal has the law of `S^Y`,
moduli `D`, `D'` with `P(D > r₁) ≤ ρ₁`, `Q(D' > r₂) ≤ ρ₂`. If the net maxima satisfy, for every
`B ⊆ ℝ`, `P(maxⱼ (S^X + c∘τ)ⱼ ∈ B) ≤ P(maxⱼ (S^Y + c∘τ)ⱼ ∈ B^Δ) + E` with `Xᵢ` the centered net
evaluations, then for every `A ⊆ ℝ`, with `Z = sup_t (c t + 𝔾ₙ t)` and
`Z̃ = sup_t (c t + G t)`,
`P(Z ∈ A) ≤ Q(Z̃ ∈ A^{2ε + r₁ + r₂ + Δ}) + E + ρ₁ + ρ₂`. -/
theorem measureReal_shiftedSup_mem_le_of_netComparison [NeZero p] {ξ : Fin n → Ω → S}
    {f : T → S → ℝ} {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {Y : Fin n → Ω → Fin p → ℝ}
    (hY : ∀ i, Measurable (Y i)) {Δ E : ℝ} (hΔ : 0 ≤ Δ)
    (hcomp : ∀ B : Set ℝ,
      P.real {ω | vmax (normSum (netEvalVec P ξ f τ) ω + fun j => c (τ j)) ∈ B}
        ≤ P.real {ω | vmax (normSum Y ω + fun j => c (τ j)) ∈ cthickening Δ B} + E)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = P.map (normSum Y))
    {D : Ω → ℝ}
    (hD : ∀ ω t, |centeredEmpProc P ξ f t ω - centeredEmpProc P ξ f (τ (pr t)) ω| ≤ D ω)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hρ₁ : P.real {ω | r₁ < D ω} ≤ ρ₁) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂) (A : Set ℝ) :
    P.real {ω | shiftedSup c (fun t => centeredEmpProc P ξ f t ω) ∈ A}
      ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + r₁ + r₂ + Δ) A}
        + E + ρ₁ + ρ₂ := by
  set 𝔾 : Ω → T → ℝ := fun ω t => centeredEmpProc P ξ f t ω with h𝔾
  set X := netEvalVec P ξ f τ with hXdef
  set a : Fin p → ℝ := fun j => c (τ j) with ha
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  have hZp : ∀ ω, shiftedNetMax c (𝔾 ω) τ = vmax (normSum X ω + a) := fun ω => by
    rw [shiftedNetMax_eq_vmax]
    congr 2
    funext j
    exact (normSum_netEvalVec P ξ f τ ω j).symm
  set B := cthickening (ε + r₁) A with hB
  set C := cthickening Δ B with hC
  have step1 : P.real {ω | shiftedSup c (𝔾 ω) ∈ A}
      ≤ P.real {ω | vmax (normSum X ω + a) ∈ B} + ρ₁ := by
    have hsub : {ω | shiftedSup c (𝔾 ω) ∈ A}
        ⊆ {ω | vmax (normSum X ω + a) ∈ B} ∪ {ω | r₁ < D ω} := by
      intro ω (hω : shiftedSup c (𝔾 ω) ∈ A)
      by_cases hd : D ω ≤ r₁
      · left
        show vmax (normSum X ω + a) ∈ B
        rw [← hZp]
        exact mem_cthickening_of_dist_le _ _ _ A hω
          ((dist_shiftedNetMax_shiftedSup_le hc (hD ω)).trans (by linarith))
      · exact Or.inr (not_le.1 hd)
    calc _ ≤ _ := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := by linarith
  have step2 := hcomp B
  set Sset : Set (Fin p → ℝ) := {x | vmax (x + a) ∈ C} with hSset
  have hSm : MeasurableSet Sset :=
    (continuous_vmax.measurable.comp (measurable_id.add_const a))
      isClosed_cthickening.measurableSet
  have step3 : P.real {ω | vmax (normSum Y ω + a) ∈ C}
      = Q.real {ω' | shiftedNetMax c (G ω') τ ∈ C} := by
    have e1 : P.real {ω | vmax (normSum Y ω + a) ∈ C} = (P.map (normSum Y)).real Sset :=
      (map_measureReal_apply (measurable_normSum hY) hSm).symm
    have e2 : Q.real {ω' | shiftedNetMax c (G ω') τ ∈ C}
        = (Q.map fun ω' j => G ω' (τ j)).real Sset := by
      rw [map_measureReal_apply_of_aemeasurable hGm hSm]
      congr 1
      ext ω'
      simp only [mem_ofPred_eq, mem_preimage, hSset, shiftedNetMax_eq_vmax]
      exact Iff.rfl
    rw [e1, e2, hGlaw]
  have step4 : Q.real {ω' | shiftedNetMax c (G ω') τ ∈ C}
      ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (ε + r₂) C} + ρ₂ := by
    have hsub : {ω' | shiftedNetMax c (G ω') τ ∈ C}
        ⊆ {ω' | shiftedSup c (G ω') ∈ cthickening (ε + r₂) C} ∪ {ω' | r₂ < D' ω'} := by
      intro ω' (hω : shiftedNetMax c (G ω') τ ∈ C)
      by_cases hd : D' ω' ≤ r₂
      · left
        refine mem_cthickening_of_dist_le _ _ _ C hω ?_
        rw [dist_comm]
        exact (dist_shiftedNetMax_shiftedSup_le hc (hD' ω')).trans (by linarith)
      · exact Or.inr (not_le.1 hd)
    calc _ ≤ _ := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := by linarith
  have hfin : cthickening (ε + r₂) C ⊆ cthickening (2 * ε + r₁ + r₂ + Δ) A := by
    have i1 : C ⊆ cthickening (Δ + (ε + r₁)) A :=
      cthickening_cthickening_subset hΔ (by linarith) A
    refine (cthickening_subset_of_subset _ i1).trans ?_
    refine (cthickening_cthickening_subset (by linarith) (by linarith) A).trans ?_
    exact cthickening_mono (le_of_eq (by ring)) A
  have step5 := measureReal_mono (μ := Q)
    (ofPred_subset_ofPred.2 fun ω' (h : shiftedSup c (G ω') ∈ cthickening (ε + r₂) C) => hfin h)
  linarith

/-- **Coupling from a comparison on a net** (the coupling step of [CCK16], proof of Theorem
2.1, via Strassen's theorem, Lemma 4.1, p. 3639). Under the hypotheses of
`measureReal_shiftedSup_mem_le_of_netComparison`, Strassen's theorem on `ℝ` (`hS`: Strassen
(1965), Theorem 11; proved as `StrassenProof.strassenTheorem_real`), measurability
of `Z`, a.e. measurability of `Z̃` and a uniform `U` on `(Ω, P)` independent of `Z` (the
standing assumption of [CCK16], p. 3634), there is a measurable `W` on `(Ω, P)` with the law of
`Z̃` and `P(|Z − W| > 2ε + r₁ + r₂ + Δ) ≤ E + ρ₁ + ρ₂`. -/
theorem exists_shiftedSup_coupled_of_netComparison (hS : StrassenTheorem ℝ) [NeZero p]
    {ξ : Fin n → Ω → S} {f : T → S → ℝ} {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p}
    {ε : ℝ} (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {Y : Fin n → Ω → Fin p → ℝ}
    (hY : ∀ i, Measurable (Y i)) {Δ E : ℝ} (hΔ : 0 ≤ Δ)
    (hcomp : ∀ B : Set ℝ,
      P.real {ω | vmax (normSum (netEvalVec P ξ f τ) ω + fun j => c (τ j)) ∈ B}
        ≤ P.real {ω | vmax (normSum Y ω + fun j => c (τ j)) ∈ cthickening Δ B} + E)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = P.map (normSum Y))
    {D : Ω → ℝ}
    (hD : ∀ ω t, |centeredEmpProc P ξ f t ω - centeredEmpProc P ξ f (τ (pr t)) ω| ≤ D ω)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hρ₁ : P.real {ω | r₁ < D ω} ≤ ρ₁) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    (hZ : Measurable (fun ω => shiftedSup c (fun t => centeredEmpProc P ξ f t ω)))
    (hZ' : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {U : Ω → unitInterval} (hU : Measurable U) (hUlaw : P.map U = volume)
    (hZU : IndepFun (fun ω => shiftedSup c (fun t => centeredEmpProc P ξ f t ω)) U P) :
    ∃ W : Ω → ℝ, Measurable W ∧ P.map W = Q.map (fun ω' => shiftedSup c (G ω')) ∧
      P.real {ω | 2 * ε + r₁ + r₂ + Δ
          < |shiftedSup c (fun t => centeredEmpProc P ξ f t ω) - W ω|} ≤ E + ρ₁ + ρ₂ := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  have hΔ' : 0 ≤ 2 * ε + r₁ + r₂ + Δ := by positivity
  have hcond : StrassenCondition (P.map fun ω => shiftedSup c (fun t => centeredEmpProc P ξ f t ω))
      (Q.map fun ω' => shiftedSup c (G ω')) (2 * ε + r₁ + r₂ + Δ) (E + ρ₁ + ρ₂) := by
    intro A hA
    rw [map_measureReal_apply_of_aemeasurable hZ.aemeasurable hA,
      map_measureReal_apply_of_aemeasurable hZ' isClosed_cthickening.measurableSet]
    have := measureReal_shiftedSup_mem_le_of_netComparison hc hY hΔ hcomp hGm hGlaw hD hD' hr₁
      hr₂ hρ₁ hρ₂ A
    change P.real {ω | shiftedSup c (fun t => centeredEmpProc P ξ f t ω) ∈ A}
      ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + r₁ + r₂ + Δ) A} + _
    linarith
  obtain ⟨W, hW, hlaw, hle⟩ := exists_coupled_of_strassenCondition hS hZ hU hUlaw hZU hΔ' hcond
  exact ⟨W, hW, hlaw, by simpa only [Real.dist_eq] using hle⟩

/-- **Gaussian approximation of the supremum by the Stein comparison, Strassen form** (the
library's analogue of [CCK16], (10) with Step 4, (14), pp. 3639–3641). Data and moduli as in
`measureReal_shiftedSup_mem_le_of_netComparison`; the centered net evaluations
`Xᵢ = netEvalVec P ξ f τ i` and comparison vectors `Yᵢ` on `(Ω, P)` satisfy the hypotheses of
`measureReal_vmax_normSum_add_mem_le_stein_rate` (independent pairs, centered, uncorrelated,
equal second moments, `n⁻¹ ∑ᵢ (E|Xᵢⱼ|³ + E|Yᵢⱼ|³) ≤ L`). Then for every `δ > 0` and every
`A ⊆ ℝ`, with `ℓ = max(1, log p)` and `T = δ√n/(3ℓ)`,
`P(Z ∈ A) ≤ Q(Z̃ ∈ A^{2ε + r₁ + r₂ + 4δ}) + C ℓ²/(δ³√n) (L + M_X(T) + M_Y(T)) + ρ₁ + ρ₂`,
`C = steinConst`. Compared with `SupremumCoupling.measureReal_shiftedSup_mem_le` (third-order
Lindeberg), the untruncated `n^{-3/2} ∑ᵢ E‖Xᵢ‖³` (sup norm) is replaced by the coordinatewise
`n^{-1/2} L` plus truncated sup-norm tails. -/
theorem measureReal_shiftedSup_mem_le_stein [NeZero p] (hn : 0 < n) {ξ : Fin n → Ω → S}
    {f : T → S → ℝ} {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε)
    (hX : ∀ i, Measurable (netEvalVec P ξ f τ i)) {Y : Fin n → Ω → Fin p → ℝ}
    (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (netEvalVec P ξ f τ i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖netEvalVec P ξ f τ i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, netEvalVec P ξ f τ i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hXY : ∀ i j k, ∫ ω, netEvalVec P ξ f τ i ω j * Y i ω k ∂P = 0)
    (h2 : ∀ i j k, ∫ ω, netEvalVec P ξ f τ i ω j * netEvalVec P ξ f τ i ω k ∂P
      = ∫ ω, Y i ω j * Y i ω k ∂P) {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |netEvalVec P ξ f τ i ω j| ^ 3 ∂P
      + ∫ ω, |Y i ω j| ^ 3 ∂P) ≤ L)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = P.map (normSum Y))
    {D : Ω → ℝ}
    (hD : ∀ ω t, |centeredEmpProc P ξ f t ω - centeredEmpProc P ξ f (τ (pr t)) ω| ≤ D ω)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hρ₁ : P.real {ω | r₁ < D ω} ≤ ρ₁) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {δ : ℝ} (hδ : 0 < δ) (A : Set ℝ) :
    P.real {ω | shiftedSup c (fun t => centeredEmpProc P ξ f t ω) ∈ A}
      ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + r₁ + r₂ + 4 * δ) A}
        + steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
          * (L + tailMoment P (netEvalVec P ξ f τ) (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))
            + tailMoment P Y (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))) + ρ₁ + ρ₂ :=
  measureReal_shiftedSup_mem_le_of_netComparison hc hY (by positivity)
    (fun B => measureReal_vmax_normSum_add_mem_le_stein_rate hn hX hY hind hX3 hY3 hX1 hY1 hXY
      h2 hL hδ _ B) hGm hGlaw hD hD' hr₁ hr₂ hρ₁ hρ₂ A

/-- **Gaussian coupling of the supremum by the Stein comparison** (the library's analogue of
[CCK16], Theorem 2.1, p. 3636, with the discretization moduli as hypotheses). Under the
hypotheses of `measureReal_shiftedSup_mem_le_stein`, Strassen's theorem on `ℝ` (`hS`, true by
Strassen (1965), Theorem 11), measurability of `Z`, a.e. measurability of `Z̃` and a uniform
`U` on `(Ω, P)` independent of `Z`, there is a measurable `W` with the law of `Z̃` and
`P(|Z − W| > 2ε + r₁ + r₂ + 4δ) ≤ C ℓ²/(δ³√n) (L + M_X(T) + M_Y(T)) + ρ₁ + ρ₂`. -/
theorem exists_shiftedSup_coupled_stein (hS : StrassenTheorem ℝ) [NeZero p] (hn : 0 < n)
    {ξ : Fin n → Ω → S}
    {f : T → S → ℝ} {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε)
    (hX : ∀ i, Measurable (netEvalVec P ξ f τ i)) {Y : Fin n → Ω → Fin p → ℝ}
    (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (netEvalVec P ξ f τ i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖netEvalVec P ξ f τ i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, netEvalVec P ξ f τ i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hXY : ∀ i j k, ∫ ω, netEvalVec P ξ f τ i ω j * Y i ω k ∂P = 0)
    (h2 : ∀ i j k, ∫ ω, netEvalVec P ξ f τ i ω j * netEvalVec P ξ f τ i ω k ∂P
      = ∫ ω, Y i ω j * Y i ω k ∂P) {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |netEvalVec P ξ f τ i ω j| ^ 3 ∂P
      + ∫ ω, |Y i ω j| ^ 3 ∂P) ≤ L)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = P.map (normSum Y))
    {D : Ω → ℝ}
    (hD : ∀ ω t, |centeredEmpProc P ξ f t ω - centeredEmpProc P ξ f (τ (pr t)) ω| ≤ D ω)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hρ₁ : P.real {ω | r₁ < D ω} ≤ ρ₁) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {δ : ℝ} (hδ : 0 < δ)
    (hZ : Measurable (fun ω => shiftedSup c (fun t => centeredEmpProc P ξ f t ω)))
    (hZ' : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {U : Ω → unitInterval} (hU : Measurable U) (hUlaw : P.map U = volume)
    (hZU : IndepFun (fun ω => shiftedSup c (fun t => centeredEmpProc P ξ f t ω)) U P) :
    ∃ W : Ω → ℝ, Measurable W ∧ P.map W = Q.map (fun ω' => shiftedSup c (G ω')) ∧
      P.real {ω | 2 * ε + r₁ + r₂ + 4 * δ
          < |shiftedSup c (fun t => centeredEmpProc P ξ f t ω) - W ω|}
        ≤ steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
          * (L + tailMoment P (netEvalVec P ξ f τ) (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))
            + tailMoment P Y (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))) + ρ₁ + ρ₂ :=
  exists_shiftedSup_coupled_of_netComparison hS hc hY (by positivity)
    (fun B => measureReal_vmax_normSum_add_mem_le_stein_rate hn hX hY hind hX3 hY3 hX1 hY1 hXY
      h2 hL hδ _ B) hGm hGlaw hD hD' hr₁ hr₂ hρ₁ hρ₂ hZ hZ' hU hUlaw hZU

end Suprema

/-! ### Non-vacuity of the reduction with the Stein comparison -/

section SupremaExample

open HighDimCLTRateApplications

/-- **Non-vacuity of `measureReal_shiftedSup_mem_le_of_netComparison` with the Stein
comparison** (the composition that defines `measureReal_shiftedSup_mem_le_stein`, here with the
Gaussian form `measureReal_vmax_normSum_add_mem_le_gaussian`). Rademacher data `ξᵢ ∈ {±1}ᵖ`
under `radGaussCopyMeasure n p`, the class of coordinate projections `f_t(x) = x_t`,
`t ∈ Fin p`, no shift, the net equal to the class (`ε = 0`, `D = D' = 0`,
`r₁ = r₂ = ρ₁ = ρ₂ = 0`), independent standard Gaussian comparison vectors `Yᵢ` and `G = S^Y`.
Every hypothesis holds and, for every `n ≥ 1`, `δ > 0` and `A ⊆ ℝ`,
`P(maxⱼ S^X_j ∈ A) ≤ P(maxⱼ S^Y_j ∈ A^{4δ}) + C ℓ²/(δ³√n) (1 + 12√3 + M_X + M_Y)`. -/
theorem radGaussCopy_shiftedSup_mem_le_stein (n p : ℕ) [NeZero p] (hn : 0 < n) {δ : ℝ}
    (hδ : 0 < δ) (A : Set ℝ) :
    (radGaussCopyMeasure n p).real {ω | shiftedSup (0 : Fin p → ℝ)
        (fun t => centeredEmpProc (radGaussCopyMeasure n p) (radGaussCopyVec n p 0)
          (fun (t : Fin p) (x : Fin p → ℝ) => x t) t ω) ∈ A}
      ≤ (radGaussCopyMeasure n p).real {ω | shiftedSup (0 : Fin p → ℝ)
          (fun t => normSum (radGaussCopyVec n p 1) ω t)
          ∈ cthickening (2 * 0 + 0 + 0 + 4 * δ) A}
        + steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
          * ((1 + 12 * √3) * 1 + tailMoment (radGaussCopyMeasure n p) (radGaussCopyVec n p 0)
              (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))
            + tailMoment (radGaussCopyMeasure n p) (radGaussCopyVec n p 1)
              (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))) + 0 + 0 := by
  set P := radGaussCopyMeasure n p
  obtain ⟨hX, hY, hW, hind, hG, hlawW, hX3, hX1, hY1, hYY, -, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨hind3, -, -, -, hXY, -⟩ :=
    gaussCopy_hypotheses hX hY hW hind hG hlawW hX1 hY1 hYY
  have hpair : iIndepFun (fun i ω => (radGaussCopyVec n p 0 i ω, radGaussCopyVec n p 1 i ω)) P :=
    hind3.comp (fun _ q => (q.1, q.2.1)) (fun _ => by fun_prop)
  have hXeq : netEvalVec P (radGaussCopyVec n p 0) (fun (t : Fin p) (x : Fin p → ℝ) => x t) id
      = radGaussCopyVec n p 0 := by
    funext i ω j
    simp only [netEvalVec, id]
    rw [hX1 i j, sub_zero]
  exact measureReal_shiftedSup_mem_le_of_netComparison (P := P) (Q := P)
    (ξ := radGaussCopyVec n p 0) (f := fun (t : Fin p) (x : Fin p → ℝ) => x t) (c := 0)
    (τ := id) (pr := id) (ε := 0) (fun t => by simp) hY (by positivity)
    (fun B => by
      rw [hXeq]
      exact measureReal_vmax_normSum_add_mem_le_gaussian hn hX hY hpair hG hX3 hX1 hY1 hXY hYY
        hL hδ _ B)
    (G := fun ω t => normSum (radGaussCopyVec n p 1) ω t)
    (measurable_normSum hY).aemeasurable rfl (D := 0) (fun ω t => by simp) (D' := 0)
    (fun ω t => by simp) le_rfl le_rfl (by simp) (by simp) A

end SupremaExample

/-! ### The choice of the smoothing scale -/

section Rate

/-- The tail term at the threshold `T = δ√n/(3ℓ)`:
`ℓ²/(δ³√n) · T^{3−q} m = 3^{q−3} ℓ^{q−1} m/(δ^q n^{q/2−1})`. -/
lemma stein_tail_term_eq {ℓ δ m q : ℝ} {n : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) (hδ : 0 < δ) :
    ℓ ^ 2 / (δ ^ 3 * √(n : ℝ)) * ((δ * √(n : ℝ) / (3 * ℓ)) ^ (3 - q) * m)
      = 3 ^ (q - 3) * ℓ ^ (q - 1) * m / (δ ^ q * (n : ℝ) ^ (q / 2 - 1)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hsq : √(n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hδ.le hs.le,
    Real.mul_rpow (by norm_num) hℓ.le, hsq, ← Real.rpow_mul hn'.le]
  have e1 : (3 : ℝ) ^ (q - 3) = (3 ^ (3 - q))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num)]; ring_nf
  have e2 : ℓ ^ (q - 1) = ℓ ^ 2 * (ℓ ^ (3 - q))⁻¹ := by
    rw [← Real.rpow_neg hℓ.le, ← Real.rpow_natCast, ← Real.rpow_add hℓ]; ring_nf
  have e3 : δ ^ q = δ ^ 3 * (δ ^ (3 - q))⁻¹ := by
    rw [← Real.rpow_neg hδ.le, ← Real.rpow_natCast, ← Real.rpow_add hδ]; ring_nf
  have e4 : (n : ℝ) ^ (q / 2 - 1)
      = (n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / 2 * (3 - q)))⁻¹ := by
    rw [← Real.rpow_neg hn'.le, ← Real.rpow_add hn']; ring_nf
  rw [e1, e2, e3, e4]
  have : 0 < (3 : ℝ) ^ (3 - q) := by positivity
  have : 0 < ℓ ^ (3 - q) := by positivity
  have : 0 < δ ^ (3 - q) := by positivity
  have : 0 < (n : ℝ) ^ (1 / 2 * (3 - q)) := by positivity
  have : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
  field_simp

/-- **The balance of [CCK16], proof of Theorem 2.1, Step 5** (p. 3641), deterministic form: if
`δ³ ≥ ℓ² L/(γ√n)` and `δ^q ≥ 3^{q−3} ℓ^{q−1} m/(γ n^{q/2−1})`, then
`ℓ²/(δ³√n) (L + T^{3−q} m) ≤ 2γ` with `T = δ√n/(3ℓ)`. -/
lemma stein_rate_le {ℓ L m γ q δ : ℝ} {n : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) (hγ : 0 < γ)
    (hδ : 0 < δ) (h1 : ℓ ^ 2 * L / (γ * √(n : ℝ)) ≤ δ ^ 3)
    (h2 : 3 ^ (q - 3) * ℓ ^ (q - 1) * m / (γ * (n : ℝ) ^ (q / 2 - 1)) ≤ δ ^ q) :
    ℓ ^ 2 / (δ ^ 3 * √(n : ℝ)) * (L + (δ * √(n : ℝ) / (3 * ℓ)) ^ (3 - q) * m) ≤ 2 * γ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  rw [mul_add, stein_tail_term_eq hn hℓ hδ]
  have hq : 0 < (n : ℝ) ^ (q / 2 - 1) := by positivity
  have hδq : 0 < δ ^ q := by positivity
  have t1 : ℓ ^ 2 / (δ ^ 3 * √(n : ℝ)) * L ≤ γ := by
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have t2 : 3 ^ (q - 3) * ℓ ^ (q - 1) * m / (δ ^ q * (n : ℝ) ^ (q / 2 - 1)) ≤ γ := by
    rw [div_le_iff₀ (by positivity)] at h2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The smoothing scale of [CCK16], Theorem 2.1, Step 5 (p. 3641), in the library's form:
`δₙ = (ℓ² L/(γ√n))^{1/3} + (3^{q−3} ℓ^{q−1} m/(γ n^{q/2−1}))^{1/q}`. With `L ≍ b σ²`
(third moments), `m ≍ bᵠ` (`q`-th moments of the envelope) and `ℓ ≍ Kₙ`, this is
`(b σ² Kₙ²/γ)^{1/3} n^{-1/6} + b Kₙ^{1 − 1/q} γ^{-1/q} n^{-1/2+1/q}`, the rate `Δₙ` of
[CCK16], (7), p. 3636 (there with `Kₙ` in place of `Kₙ^{1−1/q}`). -/
noncomputable def steinDelta (ℓ L m γ q : ℝ) (n : ℕ) : ℝ :=
  (ℓ ^ 2 * L / (γ * √(n : ℝ))) ^ (1 / 3 : ℝ)
    + (3 ^ (q - 3) * ℓ ^ (q - 1) * m / (γ * (n : ℝ) ^ (q / 2 - 1))) ^ (1 / q)

/-- `steinDelta` satisfies the hypotheses of `stein_rate_le` and is positive when `L > 0`. -/
lemma steinDelta_spec {ℓ L m γ q : ℝ} {n : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) (hL : 0 < L)
    (hm : 0 ≤ m) (hγ : 0 < γ) (hq : 0 < q) :
    0 < steinDelta ℓ L m γ q n ∧
      ℓ ^ 2 * L / (γ * √(n : ℝ)) ≤ steinDelta ℓ L m γ q n ^ 3 ∧
      3 ^ (q - 3) * ℓ ^ (q - 1) * m / (γ * (n : ℝ) ^ (q / 2 - 1))
        ≤ steinDelta ℓ L m γ q n ^ q := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  set x := ℓ ^ 2 * L / (γ * √(n : ℝ)) with hx_def
  set y := 3 ^ (q - 3) * ℓ ^ (q - 1) * m / (γ * (n : ℝ) ^ (q / 2 - 1)) with hy_def
  have hx : 0 < x := by positivity
  have hy : 0 ≤ y := by positivity
  have hx3 : 0 < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx _
  have hyq : 0 ≤ y ^ (1 / q) := Real.rpow_nonneg hy _
  have hδ : 0 < steinDelta ℓ L m γ q n := by
    show 0 < x ^ (1 / 3 : ℝ) + y ^ (1 / q); positivity
  refine ⟨hδ, ?_, ?_⟩
  · have e : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
    calc x = (x ^ (1 / 3 : ℝ)) ^ 3 := e.symm
      _ ≤ steinDelta ℓ L m γ q n ^ 3 := by
        refine pow_le_pow_left₀ hx3.le ?_ 3
        show x ^ (1 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) + y ^ (1 / q); linarith
  · have e : (y ^ (1 / q)) ^ q = y := by
      rw [← Real.rpow_mul hy, one_div, inv_mul_cancel₀ hq.ne', Real.rpow_one]
    calc y = (y ^ (1 / q)) ^ q := e.symm
      _ ≤ steinDelta ℓ L m γ q n ^ q := by
        refine Real.rpow_le_rpow hyq ?_ hq.le
        show y ^ (1 / q) ≤ x ^ (1 / 3 : ℝ) + y ^ (1 / q); linarith

end Rate

/-! ### VC-type classes with an envelope in `L^q`: the coupling with the `Kₙ`-optimized rate -/

section VCRate

open SupremumCoupling HighDimCLT
open scoped NNReal

universe u v w

variable {S : Type w} [MeasurableSpace S] {μ : Measure S} {n p : ℕ}

omit [MeasurableSpace S] in
private lemma add_rpow_le_two_rpow_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have hm : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmax : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha q]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb q]
  calc (a + b) ^ q ≤ (2 * max a b) ^ q :=
        Real.rpow_le_rpow (by positivity) hm hq
    _ = 2 ^ q * (max a b) ^ q := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ 2 ^ q * (a ^ q + b ^ q) := mul_le_mul_of_nonneg_left hmax (by positivity)

private lemma abs_integral_pow_three_le [IsProbabilityMeasure μ] {g : S → ℝ} (hg1 : Integrable g μ)
    (hg3 : Integrable (fun x => |g x| ^ 3) μ) :
    |∫ x, g x ∂μ| ^ 3 ≤ ∫ x, |g x| ^ 3 ∂μ := by
  have h1 : |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ := by
    have := norm_integral_le_integral_norm (μ := μ) g
    simpa [Real.norm_eq_abs] using this
  have h2 : (∫ x, |g x| ∂μ) ^ 3 ≤ ∫ x, |g x| ^ 3 ∂μ :=
    (convexOn_pow 3).map_integral_le (continuous_pow 3).continuousOn isClosed_Ici
      (ae_of_all _ fun x => abs_nonneg (g x)) hg1.abs hg3
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 3).trans h2

private lemma centered_third_moment_le [IsProbabilityMeasure μ] {g : S → ℝ}
    {a m₃ : ℝ} (hg : Integrable (fun x => |g x| ^ 3) μ)
    (ha : |a| ^ 3 ≤ m₃) (h3 : (∫ x, |g x| ^ 3 ∂μ) ≤ m₃) :
    (∫ y, |g y - a| ^ 3 ∂μ) ≤ 8 * m₃ := by
  have hpt : ∀ y : S, |g y - a| ^ 3 ≤ 4 * (|g y| ^ 3 + |a| ^ 3) := fun y =>
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 3).trans
      (add_pow_three_le (abs_nonneg _) (abs_nonneg _))
  calc ∫ y, |g y - a| ^ 3 ∂μ
    ≤ ∫ y, 4 * (|g y| ^ 3 + |a| ^ 3) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
          ((hg.add (integrable_const (|a| ^ 3))).const_mul 4) (ae_of_all _ hpt)
    _ = 4 * (∫ x, |g x| ^ 3 ∂μ + |a| ^ 3) := by
        rw [integral_const_mul, integral_add hg (integrable_const (|a| ^ 3)), integral_const,
          probReal_univ, one_smul]
    _ ≤ 4 * (m₃ + m₃) := by
        exact mul_le_mul_of_nonneg_left (add_le_add h3 ha) (by norm_num)
    _ = 8 * m₃ := by ring

private lemma centered_third_moment_eval [IsProbabilityMeasure μ] {g : S → ℝ}
    (i : Fin n) {a m₃ : ℝ} (hg3 : Integrable (fun x => |g x| ^ 3) μ)
    (hJ : |a| ^ 3 ≤ ∫ x, |g x| ^ 3 ∂μ) (h3 : (∫ x, |g x| ^ 3 ∂μ) ≤ m₃) :
    (∫ y : Fin n → S, |g (y i) - a| ^ 3 ∂(Measure.pi fun _ => μ)) ≤ 8 * m₃ := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have hgi : Integrable (fun y : Fin n → S => |g (y i)| ^ 3) Pn :=
    integrable_comp_eval (μ := fun _ : Fin n => μ) (f := fun x => |g x| ^ 3) hg3
  have hgm : ∫ y, |g (y i)| ^ 3 ∂Pn = ∫ x, |g x| ^ 3 ∂μ :=
    integral_comp_eval (μ := fun _ : Fin n => μ) (f := fun x => |g x| ^ 3) (i := i)
      hg3.aestronglyMeasurable
  exact centered_third_moment_le (μ := Pn) (g := fun y => g (y i)) hgi
    (hJ.trans h3) (hgm.le.trans h3)

/-- **Coordinatewise third moments of the centered net evaluations** (the bound
`Lₙ ≤ 8 sup_f P|f|³` of [CCK16], proof of Theorem 2.1, Step 4, p. 3640): if
`P|f_t|³ ≤ m₃` for all `t` and `|f_t| ≤ F ∈ L³`, then `E|f_{τ j}(Xᵢ) − P f_{τ j}|³ ≤ 8 m₃`. -/
lemma integral_abs_netEvalVec_pow_three_le [IsProbabilityMeasure μ] {T : Type*}
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hF3 : MemLp F 3 μ)
    (hfF : ∀ t x, |f t x| ≤ F x) {m₃ : ℝ} (hm₃ : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ m₃)
    (τ : Fin p → T) (i : Fin n) (j : Fin p) :
    ∫ y, |netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j| ^ 3
      ∂(Measure.pi fun _ : Fin n => μ) ≤ 8 * m₃ := by
  set Pn := Measure.pi fun _ : Fin n => μ
  set g := f (τ j) with hg_def
  have hFi : Integrable F μ := hF3.integrable (by norm_num)
  have hF3' : MemLp F (3 : ℕ) μ := hF3
  have hg1 : Integrable g μ :=
    integrable_of_abs_le_envelope hFi (hfm _).aestronglyMeasurable (hfF _)
  have hg3 : Integrable (fun x => |g x| ^ 3) μ :=
    (hF3'.integrable_norm_pow' (p := 3)).mono'
      ((continuous_abs.measurable.comp (hfm _)).pow_const 3).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hfF _ x).trans (le_abs_self _)) 3)
  set a := ∫ x, g x ∂μ with ha_def
  have hmean : ∫ y, g (y i) ∂Pn = a :=
    integral_comp_eval (μ := fun _ : Fin n => μ) (f := g) (i := i) (hfm _).aestronglyMeasurable
  have hX : ∀ y, netEvalVec Pn (fun i y => y i) f τ i y j = g (y i) - a := fun y => by
    simp only [netEvalVec, hmean, g]
  have hJ : |a| ^ 3 ≤ ∫ x, |g x| ^ 3 ∂μ := abs_integral_pow_three_le hg1 hg3
  simp_rw [hX]
  exact centered_third_moment_eval i hg3 hJ (hm₃ (τ j))

/-- **`q`-th moments of the sup norm of the centered net evaluations**: for `q ≥ 1`, `F ≥ |f_t|`
with `P|F|^q ≤ m_q`, `E‖Xᵢ‖^q ≤ 2^{q+1} m_q` (from `‖Xᵢ‖ ≤ F(ξᵢ) + P F` and Jensen). -/
lemma integral_norm_netEvalVec_rpow_le [IsProbabilityMeasure μ] {T : Type*} [Nonempty T]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ}
    (hFi : Integrable F μ) (hfF : ∀ t x, |f t x| ≤ F x) {q : ℝ} (hq : 1 ≤ q)
    (hFq : Integrable (fun x => |F x| ^ q) μ) {mq : ℝ} (hmq : ∫ x, |F x| ^ q ∂μ ≤ mq)
    (τ : Fin p → T) (i : Fin n) :
    Integrable (fun y => ‖netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y‖
        ^ q) (Measure.pi fun _ : Fin n => μ) ∧
      ∫ y, ‖netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y‖ ^ q
        ∂(Measure.pi fun _ : Fin n => μ) ≤ 2 ^ (q + 1) * mq := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have hF0 : ∀ x, 0 ≤ F x := fun x => (abs_nonneg _).trans (hfF (Classical.arbitrary T) x)
  set c := ∫ x, F x ∂μ with hc_def
  have hc0 : 0 ≤ c := integral_nonneg hF0
  have hq0 : 0 ≤ q := by linarith
  have habsF : ∀ x, |F x| = F x := fun x => abs_of_nonneg (hF0 x)
  have hJ : c ^ q ≤ ∫ x, |F x| ^ q ∂μ := by
    have h := (convexOn_rpow hq).map_integral_le (continuousOn_id.rpow_const
      (fun x _ => Or.inr hq0)) isClosed_Ici (ae_of_all _ fun x => hF0 x) hFi
      (by simpa only [Function.comp_def, habsF] using hFq)
    simpa only [habsF] using h
  have hX : Measurable (netEvalVec Pn (fun i y => y i) f τ i) :=
    measurable_netEvalVec (fun i => measurable_pi_apply i) (fun j => hfm _) i
  have hFiq : Integrable (fun y : Fin n → S => |F (y i)| ^ q) Pn :=
    integrable_comp_eval (μ := fun _ : Fin n => μ) (f := fun x => |F x| ^ q) hFq
  have hdom : Integrable (fun y : Fin n → S => 2 ^ q * (|F (y i)| ^ q + c ^ q)) Pn :=
    (hFiq.add (integrable_const _)).const_mul _
  have hpt : ∀ y, ‖netEvalVec Pn (fun i y => y i) f τ i y‖ ^ q
      ≤ 2 ^ q * (|F (y i)| ^ q + c ^ q) := fun y => by
    have h1 := norm_netEvalVec_le_envelope hfm hFi hfF τ i y
    rw [habsF]
    exact (Real.rpow_le_rpow (norm_nonneg _) h1 hq0).trans
      (add_rpow_le_two_rpow_mul (hF0 _) hc0 hq0)
  have hint : Integrable (fun y => ‖netEvalVec Pn (fun i y => y i) f τ i y‖ ^ q) Pn :=
    hdom.mono' (hX.norm.pow_const q).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]; exact hpt y)
  refine ⟨hint, ?_⟩
  have hgm : ∫ y, |F (y i)| ^ q ∂Pn = ∫ x, |F x| ^ q ∂μ :=
    integral_comp_eval (μ := fun _ : Fin n => μ) (f := fun x => |F x| ^ q) (i := i)
      hFq.aestronglyMeasurable
  calc ∫ y, ‖netEvalVec Pn (fun i y => y i) f τ i y‖ ^ q ∂Pn
      ≤ ∫ y, 2 ^ q * (|F (y i)| ^ q + c ^ q) ∂Pn := integral_mono hint hdom hpt
    _ = 2 ^ q * (∫ x, |F x| ^ q ∂μ + c ^ q) := by
        rw [integral_const_mul, integral_add hFiq (integrable_const _), hgm, integral_const,
          probReal_univ, one_smul]
    _ ≤ 2 ^ q * (mq + mq) := by gcongr; exact hJ.trans hmq
    _ = 2 ^ (q + 1) * mq := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring

/-- **Gaussian coupling of the supremum for VC-type classes with the `Kₙ`-optimized rate** (the
library's analogue of [CCK16], Theorem 2.1, p. 3636, built on the Stein comparison of
[CCK16], Theorem 3.1, here `measureReal_vmax_normSum_add_mem_le_stein_rate`).

Setting of `SupremumCoupling.exists_shiftedSup_coupled_of_isVCType_of_moment` (i.i.d. data
`yᵢ ∼ μ` on the canonical product space, a countable class `{f_t}` of VC type with envelope
`F`, the truncation level `M = (n m_q/γ)^{1/q}`, a net `τ` with projection `pr` and the net
conditions, a centered Gaussian process `G` on `(Ω', Q)` with the moduli hypotheses, Strassen's
theorem on `ℝ` as the hypothesis `hS` (Strassen (1965), Theorem 11; proved as
`StrassenProof.strassenTheorem_real`), and a uniform `U`
independent of `Z`), with Gaussian comparison vectors: `Yᵢ` centered Gaussian with
the covariance of the net evaluations `Xᵢ`, `E[Xᵢⱼ Yᵢₖ] = 0`, and the pairs `(Xᵢ, Yᵢ)`
independent. Moments: `q ≥ 3`, `P|f_t|³ ≤ m₃` with `m₃ > 0`, `P|F|^q ≤ m_q`, and
`E‖Yᵢ‖^q ≤ m_Y`. Let `ℓ = max(1, log p)`, `L = 8 (1 + 12√3) m₃`, `m = 2^{q+1} m_q + m_Y` and
`δₙ = steinDelta ℓ L m γ q n`. Then there is a measurable `W` with the law of
`Z̃ = sup_s (c s + G s)` and
`P(|Z − W| > 2ε + r₁ + r₂ + 4δₙ) ≤ 2 C γ + (e^{−t} + γ) + exp(−2x²/(π²σ²))`,
`C = steinConst`, with `r₁ = 2 (M · vcModulusDeviation A v δ (‖F_M‖_{μ,2}/M) n t + γ M/√n)`
(the empirical discretization modulus, Bousquet's inequality on the truncated class) and
`r₂ = K₂ I + x` (the Gaussian modulus, Dudley and Borell–TIS), as in the unbounded-envelope
coupling.

Rate. `4δₙ ≍ (m₃ ℓ²/γ)^{1/3} n^{-1/6} + (ℓ^{q−1} (m_q + m_Y)/γ)^{1/q} n^{-1/2+1/q}`; with
[CCK16]'s (C) (`P|f|³ ≤ σ² b`, `‖F‖_{P,q} ≤ b`) and `log p ≲ Kₙ`, this is [CCK16]'s
`Δₙ⁽¹⁾ = b Kₙ/(γ^{1/q} n^{1/2−1/q}) + (b σ² Kₙ²)^{1/3}/(γ^{1/3} n^{1/6})`, (7), provided
`m_Y ≲ bᵠ`. For Gaussian `Yᵢ`, `E‖Yᵢ‖^q ≍ (σ √(log p))^q`, so `m_Y ≲ bᵠ` needs `b ≳ σ √ℓ`;
otherwise the second term carries an extra factor of about `√ℓ`. [CCK16] avoid this through
the `ψ₁` maximal inequality for `M_{n,Y}` under `Kₙ³ ≤ n`.
It improves on the third-order Lindeberg coupling of `SupremumCoupling`, whose
error `K(β, r) n^{-3/2} ∑ᵢ E‖Xᵢ‖³` involves the sup-norm third moment `E (F + PF)³` in place of
`m₃`.

Deviations from [CCK16]: the error is `2Cγ + γ + e^{−t} + exp(…)` with free `t, x` (in
[CCK16], `C₂(γ + n^{-1})` after the choice `t = log(1/γ)`, `x ≍ √(log n)`); the empirical
modulus `r₁` is of order `(t + γ) γ^{-1/q} n^{-1/2+1/q} ‖F‖_{μ,q}` (one factor `log(1/γ)` above
[CCK16], (12), at `t = log(1/γ)`); the Gaussian sup-norm moment `m_Y` enters as a hypothesis
where [CCK16] bounds `M_{n,Y}` by the `ψ₁` maximal inequality (it is finite for Gaussian `Yᵢ`;
the order `(σ √(log p))^q` is derived in `SupremumCoupling`); the net and countable `T`
as stated;
constants explicit. Two hypotheses are weaker than [CCK16]'s: (C) there requires `q ≥ 4` and
`P|f|ᵏ ≤ σ² b^{k−2}` for `k = 2, 3, 4`, whereas here `q ≥ 3` and the third-moment bound `m₃`
suffice; and the condition `Kₙ³ ≤ n` of Theorem 2.1 is dropped.
No full example is formalized (see `radGaussCopy_vmax_mem_le_gaussian` for
the comparison step). -/
theorem exists_shiftedSup_coupled_of_isVCType_stein (hS : StrassenTheorem ℝ)
    {T : Type v} [PseudoEMetricSpace T] [Countable T] {Ω' : Type u} [MeasurableSpace Ω']
    [IsProbabilityMeasure μ] {Q : Measure Ω'} [NeZero p] (hn : 0 < n)
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hF3 : MemLp F 3 μ) (hfF : ∀ t x, |f t x| ≤ F x) {m₃ : ℝ} (hm₃0 : 0 < m₃)
    (hm₃ : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ m₃) {q : ℝ} (hq : 3 ≤ q)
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
    (hGY : ∀ i, HasGaussianLaw (Y i) (Measure.pi fun _ : Fin n => μ))
    (hY1 : ∀ i j, ∫ y, Y i y j ∂(Measure.pi fun _ : Fin n => μ) = 0)
    (hXY : ∀ i j k, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j
        * Y i y k ∂(Measure.pi fun _ : Fin n => μ) = 0)
    (hYY : ∀ i j k, ∫ y, Y i y j * Y i y k ∂(Measure.pi fun _ : Fin n => μ) =
        ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j *
          netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y k
            ∂(Measure.pi fun _ : Fin n => μ))
    (hYq : ∀ i, Integrable (fun y => ‖Y i y‖ ^ q) (Measure.pi fun _ : Fin n => μ)) {mY : ℝ}
    (hmY0 : 0 ≤ mY) (hmY : ∀ i, ∫ y, ‖Y i y‖ ^ q ∂(Measure.pi fun _ : Fin n => μ) ≤ mY)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (Measure.pi fun _ : Fin n => μ).map (normSum Y))
    (hsg : IsSubGaussianProcess (fun t ω' => G ω' t) Q)
    {σ : ℝ} (hσ : ∀ t, Var[fun ω' => G ω' t - G ω' (τ (pr t)); Q] ≤ σ ^ 2)
    (hbdd : ∀ ω', BddAbove (range fun t => |G ω' t - G ω' (τ (pr t))|))
    {η : ℝ≥0} (hη : 0 < η) (hnet' : ∀ t, edist t (τ (pr t)) ≤ η) {K' c' κ : ℝ}
    (hK' : 0 ≤ K') (hc' : 0 ≤ c') (hηκ : (η : ℝ) ≤ κ)
    (hpack : ∀ u : ℝ, 0 < u → u ≤ κ →
      (packingNumber u.toNNReal (univ : Set T) : ℝ≥0∞) ≤ ENNReal.ofReal (K' * (κ / u) ^ c'))
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hZ' : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {U : (Fin n → S) → unitInterval} (hU : Measurable U)
    (hUlaw : (Measure.pi fun _ : Fin n => μ).map U = volume)
    (hZU : IndepFun (fun y => shiftedSup c (fun s =>
      centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f s y)) U
        (Measure.pi fun _ : Fin n => μ)) :
    ∃ W : (Fin n → S) → ℝ, Measurable W ∧
      (Measure.pi fun _ : Fin n => μ).map W = Q.map (fun ω' => shiftedSup c (G ω')) ∧
      (Measure.pi fun _ : Fin n => μ).real {y |
          2 * ε + 2 * (momentLevel n mq γ q * vcModulusDeviation A v δ
              ((eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ).toReal /
                momentLevel n mq γ q) n t + γ * (momentLevel n mq γ q / √(n : ℝ)))
            + (subGaussianConst.{u, v} * polyPackingIntegralBound K' c' κ η + x)
            + 4 * steinDelta (max 1 (Real.log p)) (8 * (1 + 12 * √3) * m₃)
                (2 ^ (q + 1) * mq + mY) γ q n
          < |shiftedSup c (fun s => centeredEmpProc (Measure.pi fun _ : Fin n => μ)
              (fun i y => y i) f s y) - W y|}
        ≤ 2 * steinConst * γ + (Real.exp (-t) + γ)
          + Real.exp (-(2 * x ^ 2 / (π ^ 2 * σ ^ 2))) := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have : Nonempty T := ⟨τ 0⟩
  have := hG.isProbabilityMeasure
  have hq1 : 1 ≤ q := by linarith
  have hFi : Integrable F μ := hF3.integrable (by norm_num)
  set M := momentLevel n mq γ q with hMdef
  obtain ⟨hM, -, -⟩ := moment_truncation_bounds (μ := μ) hFm hq1 hFq hmq0 hmq hn hγ
  have hX : ∀ i, Measurable (netEvalVec Pn (fun i y => y i) f τ i) :=
    measurable_netEvalVec (fun i => measurable_pi_apply i) (fun j => hfm _)
  have hX3 : ∀ i, Integrable (fun y => ‖netEvalVec Pn (fun i y => y i) f τ i y‖ ^ 3) Pn :=
    fun i => integrable_norm_netEvalVec_pow_three hfm hF3 hfF τ i
  have hY3 : ∀ i, Integrable (fun y => ‖Y i y‖ ^ 3) Pn := fun i =>
    ((hGY i).memLp (p := ((3 : ℕ) : ℝ≥0∞)) (by simp)).integrable_norm_pow (by norm_num)
  have hX1 : ∀ i j, ∫ y, netEvalVec Pn (fun i y => y i) f τ i y j ∂Pn = 0 :=
    integral_netEvalVec (fun i j => integrable_comp_eval (μ := fun _ : Fin n => μ)
      (f := f (τ j)) (integrable_of_abs_le_envelope hFi (hfm _).aestronglyMeasurable (hfF _)))
  have hGm : ∀ t, AEMeasurable (fun ω' => G ω' t) Q := fun t => hG.aemeasurable t
  have hGm' : AEMeasurable (fun ω' j => G ω' (τ j)) Q :=
    AEMeasurable.of_eval fun j => hGm (τ j)
  have hD : ∀ y s, |centeredEmpProc Pn (fun i y => y i) f s y -
      centeredEmpProc Pn (fun i y => y i) f (τ (pr s)) y| ≤ 2 * empNetModulus μ f τ pr y :=
    fun y s => abs_centeredEmpProc_sub_le_two_mul_empNetModulus_of_integrable hfm hFi hfF y s
  have hD' : ∀ ω' s, |G ω' s - G ω' (τ (pr s))| ≤ ⨆ s, |G ω' s - G ω' (τ (pr s))| :=
    fun ω' s => le_ciSup (hbdd ω') s
  have hρ₁ : Pn.real {y | 2 * (M * vcModulusDeviation A v δ
      ((eLpNorm (envelopeTrunc F M F) 2 μ).toReal / M) n t + γ * (M / √(n : ℝ))) <
      2 * empNetModulus μ f τ pr y} ≤ Real.exp (-t) + γ := by
    refine le_trans (measureReal_mono fun y hy => ?_)
      (measureReal_empNetModulus_gt_le_of_isVCType_of_moment hfm hFm hFi hfF hq1 hFq hmq0 hmq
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
      centeredEmpProc Pn (fun i y => y i) f s y)) := by
    unfold shiftedSup centeredEmpProc
    refine Measurable.iSup fun s => measurable_const.add (measurable_const.mul ?_)
    exact Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
      ((hfm s).comp (measurable_pi_apply i)).sub (measurable_const (a := ∫ y, f s (y i) ∂Pn))
  -- the moment term `L`
  have hLX : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ y, |netEvalVec Pn (fun i y => y i) f τ i y j| ^ 3 ∂Pn
      ≤ 8 * m₃ := fun j => by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    calc (n : ℝ)⁻¹ * ∑ i, ∫ y, |netEvalVec Pn (fun i y => y i) f τ i y j| ^ 3 ∂Pn
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, 8 * m₃ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            integral_abs_netEvalVec_pow_three_le hfm hF3 hfF hm₃ τ i j) (by positivity)
      _ = 8 * m₃ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ y, |netEvalVec Pn (fun i y => y i) f τ i y j| ^ 3 ∂Pn
      + ∫ y, |Y i y j| ^ 3 ∂Pn) ≤ 8 * (1 + 12 * √3) * m₃ := fun j => by
    have h3 := HighDimCLTRateApplications.thirdMoment_le_of_gaussCopy hX hY hY hGY
      (fun i => rfl) hX3 hY1 hYY hLX j
    refine le_trans ?_ (h3.trans (le_of_eq (by ring)))
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
      (inv_nonneg.2 (Nat.cast_nonneg _))
    have : 0 ≤ ∫ y, |Y i y j| ^ 3 ∂Pn := integral_nonneg fun y => by positivity
    linarith
  -- the smoothing scale
  set ℓ := max 1 (Real.log p) with hℓ_def
  have hℓ0 : 0 < ℓ := one_pos.trans_le (le_max_left _ _)
  set Lc := 8 * (1 + 12 * √3) * m₃ with hLc_def
  set m := 2 ^ (q + 1) * mq + mY with hm_def
  have hLc0 : 0 < Lc := by positivity
  have hm0 : 0 ≤ m := by positivity
  obtain ⟨hδS, h1S, h2S⟩ := steinDelta_spec hn hℓ0 hLc0 hm0 hγ (by linarith : 0 < q)
  set δS := steinDelta ℓ Lc m γ q n with hδS_def
  set Tn := δS * √(n : ℝ) / (3 * ℓ) with hTn_def
  have hTn : 0 < Tn := by
    have : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn); positivity
  -- tails
  have htX : tailMoment Pn (netEvalVec Pn (fun i y => y i) f τ) Tn
      ≤ Tn ^ (3 - q) * (2 ^ (q + 1) * mq) := by
    have h := tailMoment_le_of_rpow hn hX (B := 1) one_pos hq
      (fun i => by
        simpa only [div_one] using
          (integral_norm_netEvalVec_rpow_le hfm hFi hfF hq1 hFq hmq τ i).1)
      (fun i => by
        simpa only [div_one] using
          (integral_norm_netEvalVec_rpow_le hfm hFi hfF hq1 hFq hmq τ i).2) hTn
    simpa only [one_pow, div_one, one_mul] using h
  have htY : tailMoment Pn Y Tn ≤ Tn ^ (3 - q) * mY := by
    have h := tailMoment_le_of_rpow hn hY (B := 1) one_pos hq
      (fun i => by simpa only [div_one] using hYq i)
      (fun i => by simpa only [div_one] using hmY i) hTn
    simpa only [one_pow, div_one, one_mul] using h
  have hrate := stein_rate_le hn hℓ0 hγ hδS h1S h2S
  have hE : steinConst * ℓ ^ 2 / (δS ^ 3 * √(n : ℝ))
      * (Lc + tailMoment Pn (netEvalVec Pn (fun i y => y i) f τ) Tn + tailMoment Pn Y Tn)
      ≤ 2 * steinConst * γ := by
    have hsum : Lc + tailMoment Pn (netEvalVec Pn (fun i y => y i) f τ) Tn
        + tailMoment Pn Y Tn ≤ Lc + Tn ^ (3 - q) * m := by
      rw [hm_def, mul_add]; linarith
    have hpos : 0 ≤ ℓ ^ 2 / (δS ^ 3 * √(n : ℝ)) := by positivity
    have := steinConst_nonneg
    calc steinConst * ℓ ^ 2 / (δS ^ 3 * √(n : ℝ))
          * (Lc + tailMoment Pn (netEvalVec Pn (fun i y => y i) f τ) Tn + tailMoment Pn Y Tn)
        = steinConst * (ℓ ^ 2 / (δS ^ 3 * √(n : ℝ))
          * (Lc + tailMoment Pn (netEvalVec Pn (fun i y => y i) f τ) Tn
            + tailMoment Pn Y Tn)) := by ring
      _ ≤ steinConst * (ℓ ^ 2 / (δS ^ 3 * √(n : ℝ)) * (Lc + Tn ^ (3 - q) * m)) := by gcongr
      _ ≤ steinConst * (2 * γ) := by gcongr
      _ = 2 * steinConst * γ := by ring
  obtain ⟨W, hW, hlaw, hle⟩ := exists_shiftedSup_coupled_of_netComparison hS hc hY
    (by positivity : (0 : ℝ) ≤ 4 * δS)
    (fun B => measureReal_vmax_normSum_add_mem_le_stein_rate hn hX hY hind hX3 hY3 hX1 hY1 hXY
      (fun i j k => (hYY i j k).symm) hL hδS _ B) hGm' hGlaw hD hD' hr₁ hr₂ hρ₁ hρ₂ hZ hZ'
    hU hUlaw hZU
  refine ⟨W, hW, hlaw, hle.trans ?_⟩
  linarith

end VCRate

end SupremumCoupling
end EmpiricalProcess
