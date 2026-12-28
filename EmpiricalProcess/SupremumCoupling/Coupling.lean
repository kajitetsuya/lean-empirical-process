/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.KolmogorovDistance
import EmpiricalProcess.Coupling.Strassen
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Gaussian couplings of maxima and of suprema of empirical processes

Sources:

* [CCK14] V. Chernozhukov, D. Chetverikov and K. Kato (2014), Gaussian approximation of suprema
  of empirical processes, *Ann. Statist.* 42(4), 1564–1597.
* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651.

Locators: [CCK14] Theorem 2.1 (pp. 1569–1570), Theorem 4.1 (p. 1582), Remark 4.1 and Lemma 4.1
(p. 1584), proof of Theorem 4.1 Steps 1–2 and Lemma 4.2 (pp. 1584–1585), Lemma 4.3 (19)
(p. 1586); [CCK16] Lemma 4.1 and (10) (p. 3639).

Notation: `A^δ = {x : d(x, A) ≤ δ}` is the closed `δ`-enlargement (`Metric.cthickening`), as
in [CCK14], p. 1567.

## Main results

1. **Smoothed indicators of arbitrary sets** (`setSmooth`, the library's own variant of [CCK14],
   Lemma 4.2): for any `A ⊆ ℝ` and `r > 0` a `C^∞` function `g` with `0 ≤ g ≤ 1`, `g = 1` on
   `A`, `g = 0` off `A^{2r}`, and `|g^{(k)}| ≤ cₖ / r^k` (`cₖ = bumpC k`, universal constants).
   It is the convolution of the indicator of `A^r` with a fixed smooth bump (rescaled), so,
   unlike [CCK14], Lemma 4.2 (Gaussian smoothing), there is no loss factor `1 − ε`.
2. **Coupling inequality for maxima, Strassen form** (`measureReal_vmax_add_mem_le`; cf.
   [CCK14], Theorem 4.1 and the display at the start of its proof): for independent pairs
   `(Xᵢ, Yᵢ)` of random vectors in `ℝᵖ` with matching first and second moments and finite third
   moments, every `a ∈ ℝᵖ`, `β, r > 0` and every set `A ⊆ ℝ`,
   `P(maxⱼ (∑Xᵢ + a)ⱼ ∈ A) ≤ P(maxⱼ (∑Yᵢ + a)ⱼ ∈ A^{2r + 2β⁻¹ log p}) + K(β, r) M / 6`,
   `K(β, r) = c₃/r³ + 6 c₂ β/r² + 6 c₁ β²/r`, `M = ∑ᵢ (E‖Xᵢ‖³ + E‖Yᵢ‖³)` (sup norm).
3. **Coupling of maxima** (`exists_vmax_coupled_of_uniform`; the analogue of [CCK14],
   Theorem 4.1): with Strassen's theorem on `ℝ` (the hypothesis `StrassenTheorem ℝ`, proved as
   `StrassenProof.strassenTheorem_real`) and a uniform variable independent of
   `Z = maxⱼ (∑Xᵢ + a)ⱼ`, there is `Z̃` on the same space with the law of
   `maxⱼ (∑Yᵢ + a)ⱼ` and `P(|Z − Z̃| > 2r + 2β⁻¹ log p) ≤ K(β, r) M / 6`. The optimized form
   (`exists_vmax_coupled_of_uniform_rate`, `β = max(1, log p)/r`) is
   `P(|Z − Z̃| > 4r) ≤ (c₃ + 6c₂ + 6c₁)/6 · max(1, log p)² M / r³`.
4. **Suprema of empirical processes, Strassen form** (`measureReal_shiftedSup_mem_le`; cf.
   [CCK16], (10), and the reduction in the proof of [CCK14], Theorem 2.1): for the shifted
   supremum `Z = sup_t (c t + 𝔾ₙ t)` and `Z̃ = sup_t (c t + G t)`, with a net, moduli `D`, `D'`
   and `P(D > r₁) ≤ ρ₁`, `Q(D' > r₂) ≤ ρ₂`: for every `A ⊆ ℝ`,
   `P(Z ∈ A) ≤ Q(Z̃ ∈ A^{2ε + r₁ + r₂ + 2r + 2β⁻¹ log p}) + K(β, r) M'/6 + ρ₁ + ρ₂`,
   `M' = n^{-3/2} ∑ᵢ (E‖Xᵢ‖³ + E‖Yᵢ‖³)` for the centered net evaluations `Xᵢ`.
5. **Coupling of suprema** (`strassenCondition_shiftedSup`, `exists_shiftedSup_coupled_of_uniform`;
   the analogue of [CCK14], Theorem 2.1, and [CCK16], Theorem 2.1): item 4 is Strassen's
   condition for the laws of `Z` and `Z̃`; with Strassen's theorem and an independent uniform
   variable on the sample space there is a random variable `Z̃' =ᵈ Z̃` on the sample space with
   `P(|Z − Z̃'| > 2ε + r₁ + r₂ + 2r + 2β⁻¹ log p) ≤ K(β, r) M'/6 + ρ₁ + ρ₂`.
6. **Non-vacuity** (`radGauss_vmax_mem_le`, `radGauss_shiftedSup_mem_le`): Rademacher data against
   standard Gaussian vectors satisfy every hypothesis of items 2 and 4 (with the class of
   coordinate projections, the net equal to the class).

## Relation to [CCK14] and [CCK16] (deviations)

* **Lindeberg, not Stein.** The comparison of smooth functionals is the third-order Lindeberg
  bound `HighDimCLT.ThirdDerivBdd.abs_integral_sum_sub_le`, so the error term is the
  untruncated third moment `M` of the sup norm. [CCK14], Theorem 4.1, uses Stein's method with
  the terms `B₁` (covariance fluctuation), `B₂`, `B₃` (truncated third moments), and its `Yᵢ`
  are Gaussian. The bounds are not comparable term by term: there is no `B₁` term here, but the
  untruncated `M ≥ B₂` replaces `B₂ + B₃`, and the constants `cₖ` are not computed. Here `Yᵢ`
  are arbitrary with matching first two moments (Gaussian `Yᵢ` give the Gaussian coupling), and
  the `Xᵢ` need not be centered.
* **Enlargement.** Here `2r + 2β⁻¹ log p` and no `(1 − ε)⁻¹` factor; [CCK14], Theorem 4.1, has
  `2β⁻¹ log p + 3δ` with `βδ > 1`.
* **Discretization terms are hypotheses.** The moduli enter through `P(D > r₁) ≤ ρ₁` and
  `Q(D' > r₂) ≤ ρ₂`; with `φₙ(δ)` as defined in [CCK14], (3), p. 1569, Markov's inequality
  gives `ρ = φₙ(δ)/r` (where [CCK14], Theorem 2.1, uses the deviation inequality of its
  Theorem 5.1). Entropy bounds on the moduli and the VC-type corollaries (in Markov form, for
  envelopes bounded by `1`, without the concentration inequalities of [CCK16], Steps 2–3) are
  in `EmpiricalProcess.SupremumCoupling.Moduli`, and with Borell's and Bousquet's inequalities
  (envelopes bounded by any `b`) in `EmpiricalProcess.SupremumCoupling.Concentration`; an
  unbounded-envelope analogue of [CCK14], Theorem 5.1 is in
  `EmpiricalProcess.SupremumCoupling.UnboundedEnvelope`, and the `Kₙ`-optimized rates of [CCK16],
  Theorem 2.1 (by the Stein comparison of its Theorem 3.1) in
  `EmpiricalProcess.SupremumCoupling.Stein`; [CCK14], Theorem 5.2 is not used here (it is proved
  in `EmpiricalProcess.SupremumCoupling.LocalMaximal`). The moment term
  `M'` is that of the net evaluations (bounded
  by `8n` for classes bounded by `1`, `SupremumCoupling.integral_norm_netEvalVec_pow_three_le`).
* **Strassen's theorem is a hypothesis here.** `StrassenCoupling.StrassenTheorem ℝ` (Strassen
  1965, Theorem 11) is proved in `EmpiricalProcess.Coupling.StrassenProof`
  (`StrassenProof.strassenTheorem_real`); `EmpiricalProcess.Coupling.StrassenCorollaries`
  restates the coupling results without it. Items 2 and 4 do not use it.
* **Generality.** Independent, not necessarily identically distributed `ξᵢ`; any index set `T`;
  the shift `c` of [CCK16]; the process `G` is constrained only through the law of its net
  marginal and the modulus `D'` (no tightness, no pre-Gaussianity (A3)); items 2 and 4 need no
  measurability of `Z`, `Z̃`, `D`, `D'` and hold for every set `A`, not only Borel sets; the
  coupling items assume measurability of `Z` (as [CCK14]'s (A1) ensures) and a.e.-measurability
  of `Z̃`.
-/

namespace EmpiricalProcess
namespace SupremumCoupling

open MeasureTheory ProbabilityTheory Real Set Metric GaussianComparison GaussianApprox
  HighDimCLT HighDimCLTRate SupremumGaussianApprox StrassenCoupling unitInterval

/-! ### Smoothed indicators of arbitrary sets -/

section Smoothing

/-- The fixed bump used for smoothing: equal to one on `[-1/2, 1/2]`, supported in `(-1, 1)`. -/
noncomputable def unitBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- `bumpK 0 = ψ`, the normalized bump (`∫ ψ = 1`, `ψ ≥ 0`, support `(-1, 1)`), and
`bumpK (k + 1) = (bumpK k)'`. -/
noncomputable def bumpK : ℕ → ℝ → ℝ
  | 0 => unitBump.normed volume
  | k + 1 => deriv (bumpK k)

open scoped ContDiff in
lemma contDiff_bumpK (k : ℕ) : ContDiff ℝ ∞ (bumpK k) := by
  induction k with
  | zero => exact unitBump.contDiff_normed
  | succ k ih => exact (contDiff_infty_iff_deriv.1 ih).2

lemma hasCompactSupport_bumpK (k : ℕ) : HasCompactSupport (bumpK k) := by
  induction k with
  | zero => exact unitBump.hasCompactSupport_normed
  | succ k ih => exact ih.deriv

lemma integrable_bumpK (k : ℕ) : Integrable (bumpK k) :=
  (contDiff_bumpK k).continuous.integrable_of_hasCompactSupport (hasCompactSupport_bumpK k)

lemma bumpK_zero_nonneg (u : ℝ) : 0 ≤ bumpK 0 u := unitBump.nonneg_normed u

lemma integral_bumpK_zero : ∫ u, bumpK 0 u = 1 := unitBump.integral_normed

lemma bumpK_zero_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : bumpK 0 u = 0 := by
  by_contra h
  have hm : u ∈ Function.support (bumpK 0) := h
  rw [show bumpK 0 = unitBump.normed volume from rfl, unitBump.support_normed_eq,
    mem_ball, dist_zero_right, Real.norm_eq_abs] at hm
  exact absurd hu (not_le.2 (by simpa [unitBump] using hm))

/-- `cₖ = ∫ |ψ^{(k)}|`, the universal constants of the smoothing (not computed here). -/
noncomputable def bumpC (k : ℕ) : ℝ := ∫ u, |bumpK k u|

lemma bumpC_nonneg (k : ℕ) : 0 ≤ bumpC k := integral_nonneg fun _ => abs_nonneg _

/-- The convolution `1_E * ψ^{(k)}`. -/
noncomputable def setConv (E : Set ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  convolution (E.indicator fun _ => (1 : ℝ)) (bumpK k) (ContinuousLinearMap.lsmul ℝ ℝ) volume x

lemma setConv_eq (E : Set ℝ) (k : ℕ) (x : ℝ) :
    setConv E k x = ∫ t, E.indicator (fun _ => (1 : ℝ)) t * bumpK k (x - t) := by
  simp only [setConv, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

lemma hasDerivAt_setConv {E : Set ℝ} (hE : MeasurableSet E) (k : ℕ) (x : ℝ) :
    HasDerivAt (setConv E k) (setConv E (k + 1) x) x :=
  HasCompactSupport.hasDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    ((locallyIntegrable_const (1 : ℝ)).indicator hE) (hasCompactSupport_bumpK k)
    (by simpa using contDiff_infty.1 (contDiff_bumpK k) 1) x

lemma abs_indicator_one_mul_le (E : Set ℝ) (t b : ℝ) :
    |E.indicator (fun _ => (1 : ℝ)) t * b| ≤ |b| := by
  by_cases h : t ∈ E <;> simp [h]

lemma abs_setConv_le (E : Set ℝ) (k : ℕ) (x : ℝ) : |setConv E k x| ≤ bumpC k := by
  rw [setConv_eq]
  calc |∫ t, E.indicator (fun _ => (1 : ℝ)) t * bumpK k (x - t)|
      ≤ ∫ t, |E.indicator (fun _ => (1 : ℝ)) t * bumpK k (x - t)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t, |bumpK k (x - t)| :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          ((integrable_bumpK k).comp_sub_left x).abs
          (ae_of_all _ fun t => abs_indicator_one_mul_le E t _)
    _ = bumpC k := integral_sub_left_eq_self (fun t => |bumpK k t|) volume x

lemma indicator_one_mul_nonneg (E : Set ℝ) (t u : ℝ) :
    0 ≤ E.indicator (fun _ => (1 : ℝ)) t * bumpK 0 u :=
  mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) t) (bumpK_zero_nonneg u)

lemma setConv_zero_nonneg (E : Set ℝ) (x : ℝ) : 0 ≤ setConv E 0 x := by
  rw [setConv_eq]; exact integral_nonneg fun t => indicator_one_mul_nonneg E t _

lemma setConv_zero_le_one (E : Set ℝ) (x : ℝ) : setConv E 0 x ≤ 1 := by
  rw [setConv_eq]
  calc ∫ t, E.indicator (fun _ => (1 : ℝ)) t * bumpK 0 (x - t)
      ≤ ∫ t, bumpK 0 (x - t) :=
        integral_mono_of_nonneg (ae_of_all _ fun t => indicator_one_mul_nonneg E t _)
          ((integrable_bumpK 0).comp_sub_left x) (ae_of_all _ fun t => by
            by_cases h : t ∈ E <;> simp [h, bumpK_zero_nonneg])
    _ = 1 := by rw [integral_sub_left_eq_self (bumpK 0) volume x, integral_bumpK_zero]

lemma setConv_zero_eq_one {E : Set ℝ} {x : ℝ} (h : ∀ t, |t - x| < 1 → t ∈ E) :
    setConv E 0 x = 1 := by
  rw [setConv_eq]
  have : (fun t => E.indicator (fun _ => (1 : ℝ)) t * bumpK 0 (x - t))
      = fun t => bumpK 0 (x - t) := by
    funext t
    by_cases ht : t ∈ E
    · simp [ht]
    · have : 1 ≤ |x - t| := by
        rw [abs_sub_comm]; exact not_lt.1 fun h' => ht (h t h')
      simp [ht, bumpK_zero_eq_zero this]
  rw [this, integral_sub_left_eq_self (bumpK 0) volume x, integral_bumpK_zero]

lemma setConv_zero_eq_zero {E : Set ℝ} {x : ℝ} (h : ∀ t ∈ E, 1 ≤ |t - x|) :
    setConv E 0 x = 0 := by
  rw [setConv_eq]
  have : (fun t => E.indicator (fun _ => (1 : ℝ)) t * bumpK 0 (x - t)) = fun _ => 0 := by
    funext t
    by_cases ht : t ∈ E
    · rw [bumpK_zero_eq_zero (by rw [abs_sub_comm]; exact h t ht), mul_zero]
    · simp [ht]
  rw [this, integral_zero]

/-- The region `{u : r u ∈ A^r}` whose indicator is smoothed. -/
def smoothRegion (A : Set ℝ) (r : ℝ) : Set ℝ := (fun u => r * u) ⁻¹' cthickening r A

lemma measurableSet_smoothRegion (A : Set ℝ) (r : ℝ) : MeasurableSet (smoothRegion A r) :=
  (isClosed_cthickening.preimage (continuous_const.mul continuous_id)).measurableSet

/-- **Smoothed indicator of an arbitrary set** (the library's own variant of [CCK14], Lemma 4.2,
p. 1585): `setSmooth A r k t = (1_{E} * ψ^{(k)})(t / r) / r^k` with `E = {u : r u ∈ A^r}`;
`setSmooth A r 0` is `C^∞`, equal to `1` on `A` and to `0` off `A^{2r}`, and
`setSmooth A r k` is its `k`-th derivative (`hasDerivAt_setSmooth`). -/
noncomputable def setSmooth (A : Set ℝ) (r : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  setConv (smoothRegion A r) k (t / r) / r ^ k

lemma hasDerivAt_setSmooth (A : Set ℝ) {r : ℝ} (hr : 0 < r) (k : ℕ) (t : ℝ) :
    HasDerivAt (setSmooth A r k) (setSmooth A r (k + 1) t) t := by
  have h : HasDerivAt (setSmooth A r k)
      (setConv (smoothRegion A r) (k + 1) (t / r) * (1 / r) / r ^ k) t :=
    ((hasDerivAt_setConv (measurableSet_smoothRegion A r) k (t / r)).comp t
      ((hasDerivAt_id t).div_const r)).div_const (r ^ k)
  convert h using 1
  rw [setSmooth, pow_succ]
  field_simp

lemma abs_setSmooth_le (A : Set ℝ) {r : ℝ} (hr : 0 < r) (k : ℕ) (t : ℝ) :
    |setSmooth A r k t| ≤ bumpC k / r ^ k := by
  rw [setSmooth, abs_div, abs_of_pos (pow_pos hr k)]
  exact div_le_div_of_nonneg_right (abs_setConv_le _ k _) (pow_pos hr k).le

lemma setSmooth_zero_nonneg (A : Set ℝ) (r t : ℝ) : 0 ≤ setSmooth A r 0 t := by
  rw [setSmooth, pow_zero, div_one]; exact setConv_zero_nonneg _ _

lemma setSmooth_zero_le_one (A : Set ℝ) (r t : ℝ) : setSmooth A r 0 t ≤ 1 := by
  rw [setSmooth, pow_zero, div_one]; exact setConv_zero_le_one _ _

lemma abs_setSmooth_zero_le (A : Set ℝ) (r t : ℝ) : |setSmooth A r 0 t| ≤ 1 := by
  rw [abs_of_nonneg (setSmooth_zero_nonneg A r t)]; exact setSmooth_zero_le_one A r t

private lemma abs_mul_sub_div {r : ℝ} (hr : 0 < r) (u t : ℝ) : |r * u - t| = r * |u - t / r| := by
  rw [show r * u - t = r * (u - t / r) by field_simp, abs_mul, abs_of_pos hr]

lemma setSmooth_zero_eq_one (A : Set ℝ) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ A) :
    setSmooth A r 0 t = 1 := by
  rw [setSmooth, pow_zero, div_one]
  refine setConv_zero_eq_one fun u hu => ?_
  show r * u ∈ cthickening r A
  refine mem_cthickening_of_dist_le _ t r A ht ?_
  rw [Real.dist_eq, abs_mul_sub_div hr]
  nlinarith

lemma mem_cthickening_of_setSmooth_ne_zero (A : Set ℝ) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : setSmooth A r 0 t ≠ 0) : t ∈ cthickening (2 * r) A := by
  by_contra hA
  refine ht ?_
  rw [setSmooth, pow_zero, div_one]
  refine setConv_zero_eq_zero fun u hu => not_lt.1 fun hlt => hA ?_
  have hu' : r * u ∈ cthickening r A := hu
  have h2 : t ∈ cthickening r (cthickening r A) := by
    refine mem_cthickening_of_dist_le t (r * u) r _ hu' ?_
    rw [Real.dist_eq, abs_sub_comm, abs_mul_sub_div hr]
    nlinarith
  have := cthickening_cthickening_subset hr.le hr.le A h2
  rwa [show r + r = 2 * r by ring] at this

variable {p : ℕ} [NeZero p]

/-- The smoothed indicator `z ↦ g(F_β(z − y))`, `g = setSmooth A r 0`, as a `ThirdDerivBdd`
with `C3 = c₃/r³ + 6 (c₂/r²) β + 6 (c₁/r) β²` ([CCK14], Lemma 4.3, (19), p. 1586). -/
noncomputable def setSoftMaxThird (A : Set ℝ) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (y : Fin p → ℝ) :
    ThirdDerivBdd (fun z : Fin p → ℝ => setSmooth A r 0 (softMax β (z - y))) :=
  (compSoftMaxThird hβ (hasDerivAt_setSmooth A hr 0) (hasDerivAt_setSmooth A hr 1)
    (hasDerivAt_setSmooth A hr 2) (abs_setSmooth_zero_le A r) (abs_setSmooth_le A hr 1)
    (abs_setSmooth_le A hr 2) (abs_setSmooth_le A hr 3)).compSub y

lemma setSoftMaxThird_C3 (A : Set ℝ) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (y : Fin p → ℝ) :
    (setSoftMaxThird A hβ hr y).C3
      = bumpC 3 / r ^ 3 + 6 * (bumpC 2 / r ^ 2) * β + 6 * (bumpC 1 / r ^ 1) * β ^ 2 := rfl

end Smoothing
/-! ### Coupling inequality for maxima -/

section Maxima

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
  [NeZero p]

/-- The smoothing cost `K(β, r) = c₃/r³ + 6 (c₂/r²) β + 6 (c₁/r) β²` (`cₖ = bumpC k`). -/
noncomputable def smoothCost (β r : ℝ) : ℝ :=
  bumpC 3 / r ^ 3 + 6 * (bumpC 2 / r ^ 2) * β + 6 * (bumpC 1 / r ^ 1) * β ^ 2

omit [NeZero p] in
lemma log_card_div_nonneg {β : ℝ} (hβ : 0 < β) : 0 ≤ Real.log p / β :=
  div_nonneg (Real.log_natCast_nonneg p) hβ.le

lemma dist_vmax_softMax_le {β : ℝ} (hβ : 0 < β) (x : Fin p → ℝ) :
    dist (vmax x) (softMax β x) ≤ Real.log p / β := by
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (vmax_le_softMax hβ x))]
  linarith [softMax_le_vmax_add hβ x]

/-- **Coupling inequality for maxima of sums, Strassen form** (the library's own analogue of the
display opening the proof of [CCK14], Theorem 4.1, p. 1584, with the Lindeberg comparison in
place of Stein's method). Let `(X₁, Y₁), …, (Xₙ, Yₙ)` be independent pairs of random vectors in
`ℝᵖ` (each `Xᵢ` may depend on its own `Yᵢ`) with finite third moments of the sup norm and with
`E Xᵢ = E Yᵢ`, `E XᵢXᵢᵀ = E YᵢYᵢᵀ`. For every shift `a ∈ ℝᵖ`, `β, r > 0` and **every** set
`A ⊆ ℝ` (not necessarily measurable; `measureReal` is the outer measure),
`P(maxⱼ (∑Xᵢ + a)ⱼ ∈ A) ≤ P(maxⱼ (∑Yᵢ + a)ⱼ ∈ A^{2r + 2β⁻¹ log p}) + K(β, r)/6 · M`,
`M = ∑ᵢ (E‖Xᵢ‖³ + E‖Yᵢ‖³)`. [CCK14] has Gaussian `Yᵢ`, centered `Xᵢ`, the enlargement
`2β⁻¹ log p + 3δ` and an error built from `B₁`, `B₂`, `B₃` (Theorem 4.1, p. 1582). -/
theorem measureReal_vmax_add_mem_le {n : ℕ} {X Y : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (h1 : ∀ i j, ∫ ω, X i ω j ∂P = ∫ ω, Y i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = ∫ ω, Y i ω j * Y i ω k ∂P)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (a : Fin p → ℝ) (A : Set ℝ) :
    P.real {ω | vmax (∑ i, X i ω + a) ∈ A}
      ≤ P.real {ω | vmax (∑ i, Y i ω + a) ∈ cthickening (2 * r + 2 * (Real.log p / β)) A}
        + smoothCost β r / 6 * ∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P) := by
  set e := Real.log p / β with he_def
  have he : 0 ≤ e := log_card_div_nonneg hβ
  set B := cthickening e A with hB_def
  have hlind := (setSoftMaxThird B hβ hr (-a)).abs_integral_sum_sub_le hX hY hind hX3 hY3 h1 h2
  rw [setSoftMaxThird_C3] at hlind
  have hcont : Continuous fun z : Fin p → ℝ => setSmooth B r 0 (softMax β (z - -a)) :=
    (setSoftMaxThird B hβ hr (-a)).continuous
  set h : (Fin p → ℝ) → ℝ := fun z => setSmooth B r 0 (softMax β (z - -a)) with hh
  have hSX : Measurable fun ω => ∑ i, X i ω := Finset.measurable_fun_sum _ fun i _ => hX i
  have hSY : Measurable fun ω => ∑ i, Y i ω := Finset.measurable_fun_sum _ fun i _ => hY i
  have hint : ∀ {S : Ω → Fin p → ℝ}, Measurable S → Integrable (fun ω => h (S ω)) P :=
    fun hS => Integrable.of_bound (hcont.measurable.comp hS).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_setSmooth_zero_le _ _ _)
  have step1 : P.real {ω | vmax (∑ i, X i ω + a) ∈ A} ≤ ∫ ω, h (∑ i, X i ω) ∂P := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => setSmooth_zero_nonneg B r _) (hint hSX) 1
    rw [one_mul] at hm
    refine le_trans (measureReal_mono ?_) hm
    intro ω hω
    change vmax (∑ i, X i ω + a) ∈ A at hω
    show 1 ≤ h (∑ i, X i ω)
    have hB : softMax β (∑ i, X i ω + a) ∈ B :=
      mem_cthickening_of_dist_le _ _ e A hω (by rw [dist_comm]; exact dist_vmax_softMax_le hβ _)
    simp only [h, sub_neg_eq_add, setSmooth_zero_eq_one B hr hB, le_refl]
  set C := cthickening (2 * r + 2 * e) A with hC_def
  have hCm : MeasurableSet {ω | vmax (∑ i, Y i ω + a) ∈ C} :=
    (continuous_vmax.measurable.comp (hSY.add_const a)) isClosed_cthickening.measurableSet
  have step3 : ∫ ω, h (∑ i, Y i ω) ∂P ≤ P.real {ω | vmax (∑ i, Y i ω + a) ∈ C} := by
    rw [← integral_indicator_one hCm]
    refine integral_mono (hint hSY) ((integrable_const (1 : ℝ)).indicator hCm) fun ω => ?_
    by_cases hω : ω ∈ {ω | vmax (∑ i, Y i ω + a) ∈ C}
    · rw [indicator_of_mem hω, Pi.one_apply]; exact setSmooth_zero_le_one _ _ _
    · rw [indicator_of_notMem hω]
      by_contra hpos
      apply hω
      have hne : setSmooth B r 0 (softMax β (∑ i, Y i ω + a)) ≠ 0 := by
        intro h0; apply hpos; simp only [h, sub_neg_eq_add, h0, le_refl]
      have h2r := mem_cthickening_of_setSmooth_ne_zero B hr hne
      have h3 := cthickening_cthickening_subset (by positivity : 0 ≤ 2 * r) he A h2r
      have h4 := mem_cthickening_of_dist_le _ _ e _ h3 (dist_vmax_softMax_le hβ _)
      have h5 := cthickening_cthickening_subset he (by positivity) A h4
      show vmax _ ∈ C
      rw [hC_def, show 2 * r + 2 * e = e + (2 * r + e) by ring]
      exact h5
  have := (le_abs_self _).trans hlind
  unfold smoothCost
  linarith

/-- **Normalized form of `measureReal_vmax_add_mem_le`**: with `S^X = n^{-1/2} ∑ Xᵢ` and
`S^Y = n^{-1/2} ∑ Yᵢ` (`normSum`), for every `A ⊆ ℝ`,
`P(maxⱼ (S^X + a)ⱼ ∈ A) ≤ P(maxⱼ (S^Y + a)ⱼ ∈ A^{2r + 2β⁻¹ log p}) + K(β, r)/6 · n^{-3/2} M`. -/
theorem measureReal_vmax_normSum_add_mem_le {n : ℕ} {X Y : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (h1 : ∀ i j, ∫ ω, X i ω j ∂P = ∫ ω, Y i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = ∫ ω, Y i ω j * Y i ω k ∂P)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (a : Fin p → ℝ) (A : Set ℝ) :
    P.real {ω | vmax (normSum X ω + a) ∈ A}
      ≤ P.real {ω | vmax (normSum Y ω + a) ∈ cthickening (2 * r + 2 * (Real.log p / β)) A}
        + smoothCost β r / 6
          * ((√(n : ℝ))⁻¹ ^ 3 * ∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P)) := by
  set c : ℝ := (√(n : ℝ))⁻¹ with hc_def
  have hc : 0 ≤ c := inv_nonneg.2 (Real.sqrt_nonneg _)
  set X' : Fin n → Ω → Fin p → ℝ := fun i ω => c • X i ω
  set Y' : Fin n → Ω → Fin p → ℝ := fun i ω => c • Y i ω
  have hSX : ∀ ω, normSum X ω = ∑ i, X' i ω := fun ω => Finset.smul_sum ..
  have hSY : ∀ ω, normSum Y ω = ∑ i, Y' i ω := fun ω => Finset.smul_sum ..
  have hnorm : ∀ v : Fin p → ℝ, ‖c • v‖ ^ 3 = c ^ 3 * ‖v‖ ^ 3 := by
    intro v; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow]
  have hX' : ∀ i, Measurable (X' i) := fun i => (hX i).const_smul c
  have hY' : ∀ i, Measurable (Y' i) := fun i => (hY i).const_smul c
  have hind' : iIndepFun (fun i ω => (X' i ω, Y' i ω)) P :=
    hind.comp (fun _ q => (c • q.1, c • q.2)) (fun _ => by fun_prop)
  have hX3' : ∀ i, Integrable (fun ω => ‖X' i ω‖ ^ 3) P := fun i => by
    simp only [X', hnorm]; exact (hX3 i).const_mul _
  have hY3' : ∀ i, Integrable (fun ω => ‖Y' i ω‖ ^ 3) P := fun i => by
    simp only [Y', hnorm]; exact (hY3 i).const_mul _
  have h1' : ∀ i j, ∫ ω, X' i ω j ∂P = ∫ ω, Y' i ω j ∂P := fun i j => by
    simp only [X', Y', Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul, h1]
  have hsq : ∀ u v : ℝ, c * u * (c * v) = c ^ 2 * (u * v) := fun u v => by ring
  have h2' : ∀ i j k, ∫ ω, X' i ω j * X' i ω k ∂P = ∫ ω, Y' i ω j * Y' i ω k ∂P :=
    fun i j k => by
      simp only [X', Y', Pi.smul_apply, smul_eq_mul, hsq]
      rw [integral_const_mul, integral_const_mul, h2]
  have main := measureReal_vmax_add_mem_le hX' hY' hind' hX3' hY3' h1' h2' hβ hr a A
  simp only [← hSX, ← hSY] at main
  have hM : ∑ i, (∫ ω, ‖X' i ω‖ ^ 3 ∂P + ∫ ω, ‖Y' i ω‖ ^ 3 ∂P)
      = c ^ 3 * ∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P) := by
    simp only [X', Y', hnorm, integral_const_mul, Finset.mul_sum, mul_add]
  rw [hM] at main
  exact main

end Maxima

/-! ### Suprema of empirical processes -/

section Suprema

variable {Ω Ω' S T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {n p : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] in
lemma shiftedNetMax_eq_vmax [NeZero p] (c g : T → ℝ) (τ : Fin p → T) :
    shiftedNetMax c g τ = vmax ((fun j => g (τ j)) + fun j => c (τ j)) := by
  unfold shiftedNetMax vmax
  exact Finset.sup'_congr _ rfl fun j _ => add_comm _ _

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] in
lemma dist_shiftedNetMax_shiftedSup_le [NeZero p] {c g : T → ℝ} {τ : Fin p → T}
    {pr : T → Fin p} {ε d : ℝ} (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε)
    (hg : ∀ t, |g t - g (τ (pr t))| ≤ d) :
    dist (shiftedNetMax c g τ) (shiftedSup c g) ≤ ε + d := by
  have l := shiftedNetMax_le_shiftedSup hc hg
  have u := shiftedSup_le_shiftedNetMax hc hg
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- **Gaussian approximation of the supremum of an empirical process, Strassen form** (the
library's own analogue of [CCK16], (10), p. 3639, and of the reduction to [CCK14], Theorem 4.1,
in the proof of [CCK14], Theorem 2.1, via Remark 4.1, p. 1584).

Data as in `SupremumGaussianApprox.abs_shiftedSup_sub_le_of_orthant`: the empirical process
`𝔾ₙ = centeredEmpProc P ξ f` of independent `ξ₁, …, ξₙ`, a shift `c`, a net `τ : Fin p → T`
with projection `pr`, `|c t − c (τ (pr t))| ≤ ε`; the centered net evaluations
`Xᵢ = netEvalVec P ξ f τ i` paired with comparison vectors `Yᵢ` on `(Ω, P)` satisfying the
Lindeberg hypotheses of `measureReal_vmax_add_mem_le`; a process `G` on `(Ω', Q)` whose net
marginal has the law of `S^Y = n^{-1/2} ∑ Yᵢ`; moduli `D ≥ sup_t |𝔾ₙ t − 𝔾ₙ (τ (pr t))|` and
`D' ≥ sup_t |G t − G (τ (pr t))|` with `P(D > r₁) ≤ ρ₁`, `Q(D' > r₂) ≤ ρ₂`. Then for every set
`A ⊆ ℝ`, with `Z = sup_t (c t + 𝔾ₙ t)` and `Z̃ = sup_t (c t + G t)`,
`P(Z ∈ A) ≤ Q(Z̃ ∈ A^{2ε + r₁ + r₂ + 2r + 2β⁻¹ log p}) + K(β, r)/6 · n^{-3/2} M + ρ₁ + ρ₂`.
No measurability of `Z`, `Z̃`, `D`, `D'` is needed. For Gaussian `Yᵢ` with the covariances of
the `Xᵢ`, `G` may be any process with that Gaussian net marginal (e.g. a version of the
Gaussian process `G_P` of [CCK14], (A3)). -/
theorem measureReal_shiftedSup_mem_le [NeZero p] {ξ : Fin n → Ω → S} {f : T → S → ℝ}
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε)
    (hX : ∀ i, Measurable (netEvalVec P ξ f τ i)) {Y : Fin n → Ω → Fin p → ℝ}
    (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (netEvalVec P ξ f τ i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖netEvalVec P ξ f τ i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (h1 : ∀ i j, ∫ ω, netEvalVec P ξ f τ i ω j ∂P = ∫ ω, Y i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, netEvalVec P ξ f τ i ω j * netEvalVec P ξ f τ i ω k ∂P
      = ∫ ω, Y i ω j * Y i ω k ∂P)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = P.map (normSum Y))
    {D : Ω → ℝ}
    (hD : ∀ ω t, |centeredEmpProc P ξ f t ω - centeredEmpProc P ξ f (τ (pr t)) ω| ≤ D ω)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hρ₁ : P.real {ω | r₁ < D ω} ≤ ρ₁) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (A : Set ℝ) :
    P.real {ω | shiftedSup c (fun t => centeredEmpProc P ξ f t ω) ∈ A}
      ≤ Q.real {ω' | shiftedSup c (G ω')
          ∈ cthickening (2 * ε + r₁ + r₂ + (2 * r + 2 * (Real.log p / β))) A}
        + smoothCost β r / 6 * ((√(n : ℝ))⁻¹ ^ 3
          * ∑ i, (∫ ω, ‖netEvalVec P ξ f τ i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P)) + ρ₁ + ρ₂ := by
  set 𝔾 : Ω → T → ℝ := fun ω t => centeredEmpProc P ξ f t ω with h𝔾
  set X := netEvalVec P ξ f τ with hXdef
  set a : Fin p → ℝ := fun j => c (τ j) with ha
  set ρ := 2 * r + 2 * (Real.log p / β) with hρ
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  have hρ0 : 0 ≤ ρ := by have := log_card_div_nonneg (p := p) hβ; positivity
  have hZp : ∀ ω, shiftedNetMax c (𝔾 ω) τ = vmax (normSum X ω + a) := fun ω => by
    rw [shiftedNetMax_eq_vmax]
    congr 2
    funext j
    exact (normSum_netEvalVec P ξ f τ ω j).symm
  set B := cthickening (ε + r₁) A with hB
  set C := cthickening ρ B with hC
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
  have step2 := measureReal_vmax_normSum_add_mem_le hX hY hind hX3 hY3 h1 h2 hβ hr a B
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
  have hfin : cthickening (ε + r₂) C
      ⊆ cthickening (2 * ε + r₁ + r₂ + (2 * r + 2 * (Real.log p / β))) A := by
    have i1 : C ⊆ cthickening (ρ + (ε + r₁)) A :=
      cthickening_cthickening_subset hρ0 (by linarith) A
    refine (cthickening_subset_of_subset _ i1).trans ?_
    refine (cthickening_cthickening_subset (by linarith) (by linarith) A).trans ?_
    exact cthickening_mono (le_of_eq (by rw [hρ]; ring)) A
  have step5 := measureReal_mono (μ := Q)
    (ofPred_subset_ofPred.2 fun ω' (h : shiftedSup c (G ω') ∈ cthickening (ε + r₂) C) => hfin h)
  linarith

/-- **The Strassen condition for the laws of `Z` and `Z̃`.** Under the hypotheses of
`measureReal_shiftedSup_mem_le`, if `Z` and `Z̃` are a.e. measurable, their laws satisfy
`StrassenCondition` with enlargement `2ε + r₁ + r₂ + 2r + 2β⁻¹ log p` and error
`K(β, r)/6 · n^{-3/2} M + ρ₁ + ρ₂`. -/
theorem strassenCondition_shiftedSup [NeZero p] {ξ : Fin n → Ω → S} {f : T → S → ℝ}
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε)
    (hX : ∀ i, Measurable (netEvalVec P ξ f τ i)) {Y : Fin n → Ω → Fin p → ℝ}
    (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (netEvalVec P ξ f τ i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖netEvalVec P ξ f τ i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (h1 : ∀ i j, ∫ ω, netEvalVec P ξ f τ i ω j ∂P = ∫ ω, Y i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, netEvalVec P ξ f τ i ω j * netEvalVec P ξ f τ i ω k ∂P
      = ∫ ω, Y i ω j * Y i ω k ∂P)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = P.map (normSum Y))
    {D : Ω → ℝ}
    (hD : ∀ ω t, |centeredEmpProc P ξ f t ω - centeredEmpProc P ξ f (τ (pr t)) ω| ≤ D ω)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hρ₁ : P.real {ω | r₁ < D ω} ≤ ρ₁) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hZ : AEMeasurable (fun ω => shiftedSup c (fun t => centeredEmpProc P ξ f t ω)) P)
    (hZ' : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q) :
    StrassenCondition (P.map fun ω => shiftedSup c (fun t => centeredEmpProc P ξ f t ω))
      (Q.map fun ω' => shiftedSup c (G ω')) (2 * ε + r₁ + r₂ + (2 * r + 2 * (Real.log p / β)))
      (smoothCost β r / 6 * ((√(n : ℝ))⁻¹ ^ 3
        * ∑ i, (∫ ω, ‖netEvalVec P ξ f τ i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P)) + ρ₁ + ρ₂) := by
  intro A hA
  rw [map_measureReal_apply_of_aemeasurable hZ hA,
    map_measureReal_apply_of_aemeasurable hZ' isClosed_cthickening.measurableSet]
  have := measureReal_shiftedSup_mem_le hc hX hY hind hX3 hY3 h1 h2 hGm hGlaw hD hD' hr₁ hr₂
    hρ₁ hρ₂ hβ hr A
  change P.real {ω | shiftedSup c (fun t => centeredEmpProc P ξ f t ω) ∈ A}
    ≤ Q.real {ω' | shiftedSup c (G ω')
      ∈ cthickening (2 * ε + r₁ + r₂ + (2 * r + 2 * (Real.log p / β))) A} + _
  linarith

/-- **Gaussian coupling of suprema, on the sample space** (the library's analogue of [CCK14],
Theorem 2.1, pp. 1569–1570, and [CCK16], Theorem 2.1, p. 3636). Assume Strassen's theorem on
`ℝ` (`hS`, true by Strassen 1965, Theorem 11; see `StrassenCoupling.StrassenTheorem`), the
hypotheses of `measureReal_shiftedSup_mem_le`, measurability of `Z = sup_t (c t + 𝔾ₙ t)` (as
[CCK14]'s pointwise measurability (A1) ensures), a.e. measurability of `Z̃ = sup_t (c t + G t)`,
and a uniform random variable `U` on `(Ω, P)` independent of `Z` (the richness assumption of
[CCK14], Lemma 4.1). Then there is a measurable `W : Ω → ℝ` with the law of `Z̃` and
`P(|Z − W| > 2ε + r₁ + r₂ + 2r + 2β⁻¹ log p) ≤ K(β, r)/6 · n^{-3/2} M + ρ₁ + ρ₂`.
The error terms differ from [CCK14]'s (see the module docstring); the discretization terms
are the hypotheses `hρ₁`, `hρ₂`.
The hypothesis `hS` is proved (`StrassenProof.strassenTheorem_real`). No full example is given:
every other hypothesis would be discharged by the Rademacher example
(`radGauss_shiftedSup_mem_le`) taken on a product with `([0, 1], Leb)`, which supplies the
independent uniform variable, but this is not formalized. -/
theorem exists_shiftedSup_coupled_of_uniform (hS : StrassenTheorem ℝ) [NeZero p]
    {ξ : Fin n → Ω → S} {f : T → S → ℝ}
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε)
    (hX : ∀ i, Measurable (netEvalVec P ξ f τ i)) {Y : Fin n → Ω → Fin p → ℝ}
    (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (netEvalVec P ξ f τ i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖netEvalVec P ξ f τ i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (h1 : ∀ i j, ∫ ω, netEvalVec P ξ f τ i ω j ∂P = ∫ ω, Y i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, netEvalVec P ξ f τ i ω j * netEvalVec P ξ f τ i ω k ∂P
      = ∫ ω, Y i ω j * Y i ω k ∂P)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = P.map (normSum Y))
    {D : Ω → ℝ}
    (hD : ∀ ω t, |centeredEmpProc P ξ f t ω - centeredEmpProc P ξ f (τ (pr t)) ω| ≤ D ω)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hρ₁ : P.real {ω | r₁ < D ω} ≤ ρ₁) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hZ : Measurable (fun ω => shiftedSup c (fun t => centeredEmpProc P ξ f t ω)))
    (hZ' : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {U : Ω → I} (hU : Measurable U) (hUlaw : P.map U = volume)
    (hZU : IndepFun (fun ω => shiftedSup c (fun t => centeredEmpProc P ξ f t ω)) U P) :
    ∃ W : Ω → ℝ, Measurable W ∧ P.map W = Q.map (fun ω' => shiftedSup c (G ω')) ∧
      P.real {ω | 2 * ε + r₁ + r₂ + (2 * r + 2 * (Real.log p / β))
          < |shiftedSup c (fun t => centeredEmpProc P ξ f t ω) - W ω|}
        ≤ smoothCost β r / 6 * ((√(n : ℝ))⁻¹ ^ 3
          * ∑ i, (∫ ω, ‖netEvalVec P ξ f τ i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P)) + ρ₁ + ρ₂ := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  have hΔ : 0 ≤ 2 * ε + r₁ + r₂ + (2 * r + 2 * (Real.log p / β)) := by
    have := log_card_div_nonneg (p := p) hβ; positivity
  have hcond := strassenCondition_shiftedSup hc hX hY hind hX3 hY3 h1 h2 hGm hGlaw hD hD' hr₁
    hr₂ hρ₁ hρ₂ hβ hr hZ.aemeasurable hZ'
  obtain ⟨W, hW, hlaw, hle⟩ := exists_coupled_of_strassenCondition hS hZ hU hUlaw hZU hΔ hcond
  exact ⟨W, hW, hlaw, by simpa only [Real.dist_eq] using hle⟩

end Suprema

/-! ### Couplings of maxima -/

section MaximaCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
  [NeZero p]

/-- **Coupling of maxima** (the library's analogue of [CCK14], Theorem 4.1, p. 1582, with the
Lindeberg error term; see `measureReal_vmax_add_mem_le` for the hypotheses). Assume Strassen's
theorem on `ℝ` (`hS`, a true hypothesis) and a uniform `U` on `(Ω, P)` independent of
`Z = maxⱼ (∑Xᵢ + a)ⱼ`. Then there is a measurable `Z̃` on `(Ω, P)` with the law of
`maxⱼ (∑Yᵢ + a)ⱼ` and `P(|Z − Z̃| > 2r + 2β⁻¹ log p) ≤ K(β, r)/6 · M`.
The hypothesis `hS` is proved (`StrassenProof.strassenTheorem_real`), and the theorem without it
is `StrassenProof.exists_vmax_coupled_of_uniform_unconditional`. No full example is given:
every other hypothesis would be discharged by the Rademacher example (`radGauss_vmax_mem_le`)
taken on a product with `([0, 1], Leb)`, which supplies the independent uniform variable, but
this is not formalized. -/
theorem exists_vmax_coupled_of_uniform (hS : StrassenTheorem ℝ) {n : ℕ}
    {X Y : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (h1 : ∀ i j, ∫ ω, X i ω j ∂P = ∫ ω, Y i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = ∫ ω, Y i ω j * Y i ω k ∂P)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (a : Fin p → ℝ)
    {U : Ω → I} (hU : Measurable U) (hUlaw : P.map U = volume)
    (hZU : IndepFun (fun ω => vmax (∑ i, X i ω + a)) U P) :
    ∃ W : Ω → ℝ, Measurable W ∧ P.map W = P.map (fun ω => vmax (∑ i, Y i ω + a)) ∧
      P.real {ω | 2 * r + 2 * (Real.log p / β) < |vmax (∑ i, X i ω + a) - W ω|}
        ≤ smoothCost β r / 6 * ∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P) := by
  have hSX : Measurable fun ω => ∑ i, X i ω := Finset.measurable_fun_sum _ fun i _ => hX i
  have hSY : Measurable fun ω => ∑ i, Y i ω := Finset.measurable_fun_sum _ fun i _ => hY i
  have hZ : Measurable fun ω => vmax (∑ i, X i ω + a) :=
    continuous_vmax.measurable.comp (hSX.add_const a)
  have hZ' : Measurable fun ω => vmax (∑ i, Y i ω + a) :=
    continuous_vmax.measurable.comp (hSY.add_const a)
  have hΔ : 0 ≤ 2 * r + 2 * (Real.log p / β) := by
    have := log_card_div_nonneg (p := p) hβ; positivity
  have hcond : StrassenCondition (P.map fun ω => vmax (∑ i, X i ω + a))
      (P.map fun ω => vmax (∑ i, Y i ω + a)) (2 * r + 2 * (Real.log p / β))
      (smoothCost β r / 6 * ∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P)) := by
    intro A hA
    rw [map_measureReal_apply hZ hA, map_measureReal_apply hZ' isClosed_cthickening.measurableSet]
    exact measureReal_vmax_add_mem_le hX hY hind hX3 hY3 h1 h2 hβ hr a A
  obtain ⟨W, hW, hlaw, hle⟩ := exists_coupled_of_strassenCondition hS hZ hU hUlaw hZU hΔ hcond
  exact ⟨W, hW, hlaw, by simpa only [Real.dist_eq] using hle⟩

/-- **Coupling of maxima, optimized rate.** With `β = ℓ/r`, `ℓ = max(1, log p)`, the coupling of
`exists_vmax_coupled_of_uniform` satisfies
`P(|Z − Z̃| > 4r) ≤ (c₃ + 6c₂ + 6c₁)/6 · ℓ² M / r³` for every `r > 0`, the analogue of the
`δ⁻³ log² p` form of [CCK14], Theorem 4.1, with `β = δ⁻¹ log p`. -/
theorem exists_vmax_coupled_of_uniform_rate (hS : StrassenTheorem ℝ) {n : ℕ}
    {X Y : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (h1 : ∀ i j, ∫ ω, X i ω j ∂P = ∫ ω, Y i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = ∫ ω, Y i ω j * Y i ω k ∂P)
    {r : ℝ} (hr : 0 < r) (a : Fin p → ℝ)
    {U : Ω → I} (hU : Measurable U) (hUlaw : P.map U = volume)
    (hZU : IndepFun (fun ω => vmax (∑ i, X i ω + a)) U P) :
    ∃ W : Ω → ℝ, Measurable W ∧ P.map W = P.map (fun ω => vmax (∑ i, Y i ω + a)) ∧
      P.real {ω | 4 * r < |vmax (∑ i, X i ω + a) - W ω|}
        ≤ (bumpC 3 + 6 * bumpC 2 + 6 * bumpC 1) / 6 * max 1 (Real.log p) ^ 2
          * (∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P)) / r ^ 3 := by
  set ℓ := max 1 (Real.log p) with hℓ
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hℓ0 : 0 < ℓ := by linarith
  have hβ : 0 < ℓ / r := div_pos hℓ0 hr
  obtain ⟨W, hW, hlaw, hle⟩ := exists_vmax_coupled_of_uniform hS hX hY hind hX3 hY3 h1 h2 hβ hr
    a hU hUlaw hZU
  refine ⟨W, hW, hlaw, ?_⟩
  set M := ∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ =>
    add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
  have hlog : Real.log p / (ℓ / r) ≤ r := by
    rw [div_div_eq_mul_div, div_le_iff₀ hℓ0]
    have : Real.log p ≤ ℓ := le_max_right _ _
    nlinarith
  have hsub : {ω | 4 * r < |vmax (∑ i, X i ω + a) - W ω|}
      ⊆ {ω | 2 * r + 2 * (Real.log p / (ℓ / r)) < |vmax (∑ i, X i ω + a) - W ω|} :=
    fun ω hω => by simp only [mem_ofPred_eq] at hω ⊢; linarith
  refine (measureReal_mono hsub).trans (hle.trans ?_)
  have hc1 := bumpC_nonneg 1
  have hc2 := bumpC_nonneg 2
  have hc3 := bumpC_nonneg 3
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have hcost : smoothCost (ℓ / r) r
      = (bumpC 3 + 6 * bumpC 2 * ℓ + 6 * bumpC 1 * ℓ ^ 2) / r ^ 3 := by
    unfold smoothCost; field_simp
  rw [hcost]
  have hK : bumpC 3 + 6 * bumpC 2 * ℓ + 6 * bumpC 1 * ℓ ^ 2
      ≤ (bumpC 3 + 6 * bumpC 2 + 6 * bumpC 1) * ℓ ^ 2 := by
    have hl2 : 1 ≤ ℓ ^ 2 := by nlinarith
    have hl3 : ℓ ≤ ℓ ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hl2 hc3, mul_le_mul_of_nonneg_left hl3 hc2]
  have e : (bumpC 3 + 6 * bumpC 2 + 6 * bumpC 1) / 6 * ℓ ^ 2 * M / r ^ 3
      = (bumpC 3 + 6 * bumpC 2 + 6 * bumpC 1) * ℓ ^ 2 / r ^ 3 / 6 * M := by ring
  rw [e]
  gcongr

end MaximaCoupling

/-! ### Non-vacuity -/

section Example

/-- **Non-vacuity of `measureReal_vmax_add_mem_le`** (hence of the hypotheses of
`exists_vmax_coupled_of_uniform` other than `StrassenTheorem ℝ` and the uniform variable):
`n` independent pairs (vector with i.i.d. Rademacher coordinates, standard Gaussian vector in
`ℝᵖ`), `HighDimCLT.radGaussMeasure`. For every `A ⊆ ℝ`,
`P(maxⱼ (∑Xᵢ)ⱼ ∈ A) ≤ P(maxⱼ (∑Yᵢ)ⱼ ∈ A^{2r + 2β⁻¹ log p}) + K(β, r)/6 · M`. -/
theorem radGauss_vmax_mem_le (n p : ℕ) [NeZero p] {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (A : Set ℝ) :
    (radGaussMeasure n p).real {ω | vmax (∑ i, radGaussX n p i ω + 0) ∈ A}
      ≤ (radGaussMeasure n p).real {ω | vmax (∑ i, radGaussY n p i ω + 0)
          ∈ cthickening (2 * r + 2 * (Real.log p / β)) A}
        + smoothCost β r / 6 * ∑ i, (∫ ω, ‖radGaussX n p i ω‖ ^ 3 ∂radGaussMeasure n p
          + ∫ ω, ‖radGaussY n p i ω‖ ^ 3 ∂radGaussMeasure n p) := by
  obtain ⟨hX, hY, hind, hX3, hY3, h1, h2⟩ := radGauss_hypotheses n p
  exact measureReal_vmax_add_mem_le hX hY hind hX3 hY3 h1 h2 hβ hr 0 A

lemma radGaussX_mean (n p : ℕ) (i : Fin n) (j : Fin p) :
    ∫ ω, radGaussX n p i ω j ∂radGaussMeasure n p = 0 := by
  have hZ := measurePreserving_radGaussX n p i
  have : ∫ ω, radGaussX n p i ω j ∂radGaussMeasure n p
      = ∫ x, x j ∂(Measure.pi fun _ : Fin p => rademacherReal) := by
    rw [← hZ.map_eq, integral_map hZ.measurable.aemeasurable
      (continuous_apply j).aestronglyMeasurable]
  rw [this, integral_coord_pi _ (by rw [integral_rademacherReal]; ring)]

/-- **Non-vacuity of `measureReal_shiftedSup_mem_le`.** Rademacher data `ξᵢ ∈ {±1}ᵖ`, the class
of coordinate projections `f_t(x) = x_t`, `t ∈ T = Fin p`, no shift, the net equal to the
class (`ε = 0`, `D = D' = 0`, `r₁ = r₂ = ρ₁ = ρ₂ = 0`), comparison vectors standard Gaussian,
and `G = S^Y`. Every hypothesis holds and, for every `A ⊆ ℝ`,
`P(maxⱼ S^X_j ∈ A) ≤ P(maxⱼ S^Y_j ∈ A^{2r + 2β⁻¹ log p}) + K(β, r)/6 · n^{-3/2} M`, where
`M = ∑ᵢ (E‖Xᵢ‖³ + E‖Yᵢ‖³)`; the summands are identically distributed, so `n^{-3/2} M` is
`n^{-1/2}` times a quantity depending only on `p` and the error tends to `0` as `n → ∞` for
fixed `p`, `β`, `r` (this limit is not formalized). The discretization terms vanish here; for
an infinite class they enter through `hD`, `hD'`, `hρ₁`, `hρ₂`. -/
theorem radGauss_shiftedSup_mem_le (n p : ℕ) [NeZero p] {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (A : Set ℝ) :
    (radGaussMeasure n p).real {ω | shiftedSup (0 : Fin p → ℝ)
        (fun t => centeredEmpProc (radGaussMeasure n p) (radGaussX n p)
          (fun (t : Fin p) (x : Fin p → ℝ) => x t) t ω) ∈ A}
      ≤ (radGaussMeasure n p).real {ω | shiftedSup (0 : Fin p → ℝ)
          (fun t => normSum (radGaussY n p) ω t)
          ∈ cthickening (2 * 0 + 0 + 0 + (2 * r + 2 * (Real.log p / β))) A}
        + smoothCost β r / 6 * ((√(n : ℝ))⁻¹ ^ 3
          * ∑ i, (∫ ω, ‖radGaussX n p i ω‖ ^ 3 ∂radGaussMeasure n p
            + ∫ ω, ‖radGaussY n p i ω‖ ^ 3 ∂radGaussMeasure n p)) + 0 + 0 := by
  set P := radGaussMeasure n p
  obtain ⟨hX, hY, hind, hX3, hY3, h1, h2⟩ := radGauss_hypotheses n p
  have hXeq : netEvalVec P (radGaussX n p) (fun (t : Fin p) (x : Fin p → ℝ) => x t) id
      = radGaussX n p := by
    funext i ω j
    simp only [netEvalVec, id]
    rw [radGaussX_mean n p i j, sub_zero]
  have h := measureReal_shiftedSup_mem_le (P := P) (Q := P) (ξ := radGaussX n p)
    (f := fun (t : Fin p) (x : Fin p → ℝ) => x t) (c := 0) (τ := id) (pr := id) (ε := 0)
    (fun t => by simp) (by rw [hXeq]; exact hX) hY (by rw [hXeq]; exact hind)
    (by rw [hXeq]; exact hX3) hY3 (by rw [hXeq]; exact h1) (by rw [hXeq]; exact h2)
    (G := fun ω t => normSum (radGaussY n p) ω t) (measurable_normSum hY).aemeasurable rfl
    (D := 0) (fun ω t => by simp) (D' := 0) (fun ω t => by simp) (r₁ := 0) (r₂ := 0)
    (ρ₁ := 0) (ρ₂ := 0) le_rfl le_rfl (by simp) (by simp) hβ hr A
  rw [hXeq] at h
  exact h

end Example

end SupremumCoupling
end EmpiricalProcess
