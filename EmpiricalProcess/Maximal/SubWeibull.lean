/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.Exponential

/-!
# Sub-Weibull variables and the `ψ_α` quasi-norm

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Definition 2.1 (p. 1394) defines the `g`-Orlicz "norm"
`‖X‖_g = inf {η > 0 : E g(|X| / η) ≤ 1}` for every non-decreasing `g : [0, ∞) → [0, ∞)` with
`g(0) = 0`, without convexity. This is `orliczNorm g X μ` of `EmpiricalProcess.Maximal.Orlicz`,
whose definition does not use convexity either. Definition 2.2 (p. 1394) calls `X`
*sub-Weibull of order `α > 0`* if `‖X‖_{ψ_α} < ∞`, where `ψ_α(x) = exp (x ^ α) - 1`
(`psiExp α`). For `α ≥ 1` this is the exponential Orlicz norm of
`EmpiricalProcess.Maximal.Exponential`; for `α < 1` the function `ψ_α` is not convex and
`‖·‖_{ψ_α}` is only a quasi-norm.

## Main results

* `IsSubWeibull`: Definition 2.2.
* `meas_le_abs_le_of_lt`, `meas_le_abs_le`: the tail bound (2.3) (p. 1394),
  `P(|X| ≥ t) ≤ 2 exp (-(t / ‖X‖_{ψ_α}) ^ α)`.
* `orliczNorm_psiExp_le_of_tail_of_pos`, `orliczNorm_psiExp_le_of_tail_le`,
  `orliczNorm_psiExp_le_of_tail_two`: the converse of (2.3) asserted on p. 1395, with the
  explicit constants `‖X‖_{ψ_p} ≤ ((1 + K) / C) ^ (1 / p)` for a tail `K e^{-C x^p}`,
  `‖X‖_{ψ_α} ≤ (1 + A) ^ (1 / α) K` for a tail `A exp (-(t / K) ^ α)`, and
  `‖X‖_{ψ_α} ≤ 3 ^ (1 / α) K` when `A = 2` (constants from the proofs here; the paper states
  none).
* `lintegral_rpow_le`, `lpNorm_le_of_lt`, `lpNorm_le`: the moment growth asserted on p. 1395,
  `‖X‖_p ≤ 2 (p / (α e)) ^ (1 / α) ‖X‖_{ψ_α}` for `p ≥ 1` (constants from the proofs here; the
  paper states none).
* `orliczNorm_psiExp_le_of_moment`: its converse, `‖X‖_p ≤ K p ^ (1 / α)` for all `p ≥ 1`
  implies `‖X‖_{ψ_α} ≤ (1 + e) ^ (1 / α) e K`.
* `isSubWeibull_iff_tail`, `isSubWeibull_iff_moment`: the equivalences of p. 1395.
* `orliczNorm_psiExp_abs_rpow`: `‖ |X| ^ r ‖_{ψ_β} = ‖X‖_{ψ_{r β}} ^ r`, the identity behind the
  remark on p. 1395 that `X` is sub-exponential iff `|X| ^ (1 / α)` is sub-Weibull of order `α`
  (`isSubWeibull_abs_rpow_iff`).
* `orliczNorm_psiExp_add_rpow_le`, `orliczNorm_psiExp_sum_rpow_le`, `orliczNorm_psiExp_add_le`:
  the quasi-norm property for `0 < α ≤ 1`, in the form `‖X + Y‖^α ≤ ‖X‖^α + ‖Y‖^α` and
  `‖X + Y‖ ≤ 2 ^ (1 / α - 1) (‖X‖ + ‖Y‖)`.
* `orliczNorm_psiExp_mul_le`: the Hölder-type inequality (3.5) (p. 1401),
  `‖W₁ W₂‖_{ψ_β} ≤ ‖W₁‖_{ψ_{α₁}} ‖W₂‖_{ψ_{α₂}}` for `1 / β = 1 / α₁ + 1 / α₂`, for possibly
  dependent `W₁, W₂`. It is proved in the paper as Proposition D.2 (Appendix D, p. 1444) by
  Young's and Hölder's inequalities. The proof here, for two factors, replaces the Hölder step
  by the convexity of `exp`, applied pointwise (`psiExp_mul_le`).

## Implementation notes

* Proposition A.5 (p. 1427) states the quasi-norm property, with the constant
  `Q_α = 2e (4 / α) ^ (1 / α)` for `α < 1`, for the generalized Bernstein–Orlicz norm
  `‖·‖_{Ψ_{α,L}}` of Definition 2.3, not for `‖·‖_{ψ_α}`. For `‖·‖_{ψ_α}` the paper invokes the
  quasi-norm property without a constant (proof of (3.4), Appendix D, p. 1444, citing van der
  Vaart and Wellner, §2.2). Here it is proved directly, through the identity
  `‖X‖_{ψ_α} ^ α = ‖ |X| ^ α ‖_{ψ_1}`, the triangle inequality for the norm `‖·‖_{ψ_1}` and
  `|x + y| ^ α ≤ |x| ^ α + |y| ^ α`; this gives `2 ^ (1 / α - 1)`; it is numerically below
  `Q_α`, but `Q_α` concerns a different norm.
* The paper states the moment and tail equivalences of p. 1395 without constants; the constants
  above are those of the proofs given here. The moments are those of `|X|`, written
  `(∫⁻ |X| ^ p) ^ (1 / p)`; no measurability is needed for the upper bounds.
* The tail bounds are stated both for every admissible constant `C > ‖X‖_{ψ_α}` and, by a limit,
  for `‖X‖_{ψ_α}` itself when it is positive and finite.
* The paper states (3.5) for `k` factors; only the two-factor case is formalized, and the
  `k`-factor recursion is not formalized here. Finiteness of both norms is assumed, as in the
  paper.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Definition 2.2** (p. 1394): `X` is *sub-Weibull of order `α`* if `‖X‖_{ψ_α} < ∞`.
Definition 2.2 requires `α > 0`; every result below assumes it. -/
def IsSubWeibull (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  orliczNorm (psiExp α) X μ < ⊤

/-! ### Elementary facts about `ψ_α` for `α > 0` -/

theorem youngExt_enorm_div (ψ : ℝ → ℝ) (x : ℝ) {C : ℝ≥0} (hC : 0 < C) :
    youngExt ψ (‖x‖ₑ / C) = ENNReal.ofReal (ψ (|x| / C)) := by
  have h1 : ‖x‖ₑ / (C : ℝ≥0∞) = ENNReal.ofReal (|x| / C) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_div_of_pos (by exact_mod_cast hC),
      ENNReal.ofReal_coe_nnreal]
  rw [h1, youngExt_of_ne_top _ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) C.coe_nonneg)]

theorem psiExp_le_psiExp {α x y : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hxy : x ≤ y) :
    psiExp α x ≤ psiExp α y := by
  have h := Real.exp_le_exp.2 (Real.rpow_le_rpow hx hxy hα.le)
  unfold psiExp
  linarith

theorem psiExp_zero {α : ℝ} (hα : 0 < α) : psiExp α 0 = 0 := by
  simp [psiExp, Real.zero_rpow hα.ne']

theorem measurable_psiExp (α : ℝ) : Measurable (psiExp α) := by
  unfold psiExp
  fun_prop

theorem monotone_youngExt_psiExp {α : ℝ} (hα : 0 < α) : Monotone (youngExt (psiExp α)) := by
  intro y z hyz
  by_cases hz : z = ⊤
  · simp [hz]
  have hy : y ≠ ⊤ := ne_top_of_le_ne_top hz hyz
  rw [youngExt_of_ne_top _ hy, youngExt_of_ne_top _ hz]
  exact ENNReal.ofReal_le_ofReal
    (psiExp_le_psiExp hα ENNReal.toReal_nonneg (ENNReal.toReal_mono hz hyz))

/-- An admissible constant bounds the norm (Definition 2.1). -/
theorem orliczNorm_le_of_lintegral {ψ : ℝ → ℝ} {X : Ω → ℝ} {C : ℝ≥0} (hC : 0 < C)
    (h : ∫⁻ ω, ENNReal.ofReal (ψ (|X ω| / C)) ∂μ ≤ 1) : orliczNorm ψ X μ ≤ C :=
  orliczNormENN_le hC (le_of_eq_of_le (lintegral_congr fun _ => youngExt_enorm_div ψ _ hC) h)

/-- Every constant above `‖X‖_{ψ_α}` is admissible. -/
theorem lintegral_psiExp_le_one {α : ℝ} (hα : 0 < α) {X : Ω → ℝ} {C : ℝ≥0}
    (hC : orliczNorm (psiExp α) X μ < C) :
    ∫⁻ ω, ENNReal.ofReal (psiExp α (|X ω| / C)) ∂μ ≤ 1 := by
  have hC0 : 0 < C := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hC)
  simp only [orliczNorm, orliczNormENN, iInf_lt_iff] at hC
  obtain ⟨C', hC'0, hC'1, hlt⟩ := hC
  refine le_trans (lintegral_mono fun ω => ?_) hC'1
  rw [← youngExt_enorm_div _ _ hC0]
  exact monotone_youngExt_psiExp hα (ENNReal.div_le_div_left (by exact_mod_cast hlt.le) _)

theorem orliczNorm_psiExp_zero {α : ℝ} (hα : 0 < α) :
    orliczNorm (psiExp α) (fun _ => (0 : ℝ)) μ = 0 := by
  refine le_antisymm (ENNReal_le_of_forall_coe_gt fun r hr => ?_) bot_le
  have hr0 : 0 < r := by exact_mod_cast hr
  exact orliczNorm_le_of_lintegral hr0 (by simp [psiExp_zero hα])

/-- Passing from admissible constants `C > δ` to `δ`: if `x ≤ g ε` for every `ε > 0` and `g` is
continuous at `0`, then `x ≤ g 0`. -/
theorem le_ofReal_of_forall_pos {x : ℝ≥0∞} {g : ℝ → ℝ} (hg : ContinuousAt g 0)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ENNReal.ofReal (g ε)) : x ≤ ENNReal.ofReal (g 0) := by
  have ht : Tendsto (fun ε => ENNReal.ofReal (g ε)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (g 0))) :=
    (ENNReal.continuous_ofReal.continuousAt.comp hg).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => h ε hε)

/-- A finite norm plus a positive `ε` is an admissible constant. -/
theorem lt_ofReal_toReal_add {a : ℝ≥0∞} (ha : a < ⊤) {ε : ℝ} (hε : 0 < ε) :
    a < ENNReal.ofReal (a.toReal + ε) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal ha.ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

/-! ### The power identity -/

theorem psiExp_abs_rpow_div {β r : ℝ} (x : ℝ) {C : ℝ} (hC : 0 < C) :
    psiExp β (|x| ^ r / C ^ r) = psiExp (r * β) (|x| / C) := by
  unfold psiExp
  rw [← Real.div_rpow (abs_nonneg x) hC.le, ← Real.rpow_mul (div_nonneg (abs_nonneg x) hC.le)]

/-- `‖ |X| ^ r ‖_{ψ_β} = ‖X‖_{ψ_{r β}} ^ r` for `r, β > 0`. -/
theorem orliczNorm_psiExp_abs_rpow {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (X : Ω → ℝ) :
    orliczNorm (psiExp β) (fun ω => |X ω| ^ r) μ = orliczNorm (psiExp (r * β)) X μ ^ r := by
  have hrβ : 0 < r * β := mul_pos hr hβ
  have hint : ∀ C : ℝ≥0, 0 < C → ∀ ω,
      psiExp β (|(|X ω| ^ r)| / ((C ^ r : ℝ≥0) : ℝ)) = psiExp (r * β) (|X ω| / C) := by
    intro C hC ω
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), NNReal.coe_rpow,
      psiExp_abs_rpow_div _ (by exact_mod_cast hC)]
  apply le_antisymm
  · refine ENNReal_le_of_forall_coe_gt fun s hs => ?_
    have hs0 : 0 < s := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hs)
    have hlt : orliczNorm (psiExp (r * β)) X μ < ((s ^ r⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      have := ENNReal.rpow_lt_rpow hs (inv_pos.2 hr)
      rwa [ENNReal.rpow_rpow_inv hr.ne', ← ENNReal.coe_rpow_of_ne_zero hs0.ne'] at this
    have hC0 : 0 < s ^ r⁻¹ := NNReal.rpow_pos hs0
    have hadm := lintegral_psiExp_le_one hrβ hlt
    calc orliczNorm (psiExp β) (fun ω => |X ω| ^ r) μ ≤ (((s ^ r⁻¹) ^ r : ℝ≥0) : ℝ≥0∞) := by
          refine orliczNorm_le_of_lintegral (NNReal.rpow_pos hC0) ?_
          simp_rw [hint _ hC0]
          exact hadm
      _ = s := by rw [NNReal.rpow_inv_rpow hr.ne']
  · set N := orliczNorm (psiExp β) (fun ω => |X ω| ^ r) μ
    have key : orliczNorm (psiExp (r * β)) X μ ≤ N ^ r⁻¹ := by
      refine ENNReal_le_of_forall_coe_gt fun s hs => ?_
      have hs0 : 0 < s := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hs)
      have hlt : N < ((s ^ r : ℝ≥0) : ℝ≥0∞) := by
        have := ENNReal.rpow_lt_rpow hs hr
        rwa [ENNReal.rpow_inv_rpow hr.ne', ← ENNReal.coe_rpow_of_ne_zero hs0.ne'] at this
      have hadm := lintegral_psiExp_le_one hβ hlt
      refine orliczNorm_le_of_lintegral hs0 ?_
      simp_rw [hint s hs0] at hadm
      exact hadm
    calc orliczNorm (psiExp (r * β)) X μ ^ r ≤ (N ^ r⁻¹) ^ r := ENNReal.rpow_le_rpow key hr.le
      _ = N := ENNReal.rpow_inv_rpow hr.ne' _

/-- The remark on p. 1395: `X` is sub-exponential iff `|X| ^ (1 / α)` is sub-Weibull of order
`α`. -/
theorem isSubWeibull_abs_rpow_iff {α : ℝ} (hα : 0 < α) (X : Ω → ℝ) :
    IsSubWeibull α (fun ω => |X ω| ^ (1 / α)) μ ↔ IsSubWeibull 1 X μ := by
  unfold IsSubWeibull
  rw [orliczNorm_psiExp_abs_rpow hα (one_div_pos.2 hα), one_div_mul_cancel hα.ne']
  exact ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hα)

/-! ### The quasi-norm property for `α ≤ 1` -/

theorem enorm_abs_rpow (x r : ℝ) : ‖|x| ^ r‖ₑ = ENNReal.ofReal (|x| ^ r) := by
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

/-- **Quasi-norm property** for `0 < α ≤ 1`: `‖X + Y‖_{ψ_α} ^ α ≤ ‖X‖_{ψ_α} ^ α + ‖Y‖_{ψ_α} ^ α`.
Only one summand needs to be measurable. -/
theorem orliczNorm_psiExp_add_rpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {X Y : Ω → ℝ}
    (hX : AEMeasurable X μ) :
    orliczNorm (psiExp α) (fun ω => X ω + Y ω) μ ^ α ≤
      orliczNorm (psiExp α) X μ ^ α + orliczNorm (psiExp α) Y μ ^ α := by
  have hpow : ∀ Z : Ω → ℝ,
      orliczNorm (psiExp α) Z μ ^ α = orliczNorm (psiExp 1) (fun ω => |Z ω| ^ α) μ := by
    intro Z
    rw [orliczNorm_psiExp_abs_rpow one_pos hα0, mul_one]
  rw [hpow, hpow, hpow]
  have hψ := isYoung_psiExp (le_refl (1 : ℝ))
  unfold orliczNorm
  calc orliczNormENN (psiExp 1) (fun ω => ‖|X ω + Y ω| ^ α‖ₑ) μ
      ≤ orliczNormENN (psiExp 1) (fun ω => ‖|X ω| ^ α‖ₑ + ‖|Y ω| ^ α‖ₑ) μ := by
        refine hψ.orliczNormENN_mono fun ω => ?_
        rw [enorm_abs_rpow, enorm_abs_rpow, enorm_abs_rpow,
          ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg (abs_nonneg _) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |X ω + Y ω| ^ α ≤ (|X ω| + |Y ω|) ^ α :=
              Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hα0.le
          _ ≤ _ := Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hα0.le hα1
    _ ≤ _ := hψ.orliczNormENN_add_le (by fun_prop)

/-- The quasi-norm property for finite sums, `‖∑ Xᵢ‖_{ψ_α} ^ α ≤ ∑ ‖Xᵢ‖_{ψ_α} ^ α`
(`0 < α ≤ 1`, possibly dependent summands). -/
theorem orliczNorm_psiExp_sum_rpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {ι : Type*}
    (s : Finset ι) {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ) :
    orliczNorm (psiExp α) (fun ω => ∑ i ∈ s, X i ω) μ ^ α ≤
      ∑ i ∈ s, orliczNorm (psiExp α) (X i) μ ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [orliczNorm_psiExp_zero hα0, ENNReal.zero_rpow_of_pos hα0]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (orliczNorm_psiExp_add_rpow_le hα0 hα1 (hX a (Finset.mem_insert_self a s))).trans
      (add_le_add le_rfl (ih fun i hi => hX i (Finset.mem_insert_of_mem hi)))

/-- **Quasi-triangle inequality** for `0 < α ≤ 1`:
`‖X + Y‖_{ψ_α} ≤ 2 ^ (1 / α - 1) (‖X‖_{ψ_α} + ‖Y‖_{ψ_α})`. -/
theorem orliczNorm_psiExp_add_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {X Y : Ω → ℝ}
    (hX : AEMeasurable X μ) :
    orliczNorm (psiExp α) (fun ω => X ω + Y ω) μ ≤
      2 ^ (1 / α - 1) * (orliczNorm (psiExp α) X μ + orliczNorm (psiExp α) Y μ) := by
  have h := orliczNorm_psiExp_add_rpow_le hα0 hα1 (Y := Y) hX
  rw [one_div]
  calc orliczNorm (psiExp α) (fun ω => X ω + Y ω) μ
      = (orliczNorm (psiExp α) (fun ω => X ω + Y ω) μ ^ α) ^ α⁻¹ :=
        (ENNReal.rpow_rpow_inv hα0.ne' _).symm
    _ ≤ (orliczNorm (psiExp α) X μ ^ α + orliczNorm (psiExp α) Y μ ^ α) ^ α⁻¹ :=
        ENNReal.rpow_le_rpow h (inv_nonneg.2 hα0.le)
    _ ≤ 2 ^ (α⁻¹ - 1) * ((orliczNorm (psiExp α) X μ ^ α) ^ α⁻¹ +
          (orliczNorm (psiExp α) Y μ ^ α) ^ α⁻¹) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ ((one_le_inv₀ hα0).2 hα1)
    _ = _ := by rw [ENNReal.rpow_rpow_inv hα0.ne', ENNReal.rpow_rpow_inv hα0.ne']

/-! ### Tail bounds -/

theorem inv_sub_one_le_two_mul_inv {u : ℝ} (hu : 2 ≤ u) : (u - 1)⁻¹ ≤ 2 * u⁻¹ := by
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 := by linarith
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hu1 hu0]
  linarith

/-- **Tail bound (2.3)** (p. 1394), with an admissible constant `C > ‖X‖_{ψ_α}`:
`P(|X| ≥ t) ≤ 2 exp (-(t / C) ^ α)`. -/
theorem meas_le_abs_le_of_lt [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    (hX : AEMeasurable X μ) {C : ℝ} (hC : orliczNorm (psiExp α) X μ < ENNReal.ofReal C)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-((t / C) ^ α))) := by
  have hC0 : 0 < C := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hC)
  set s := (t / C) ^ α with hs
  by_cases h2 : Real.exp s ≤ 2
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos s)]
    linarith
  rw [not_le] at h2
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (psiExp α (|X ω| / C))
  have hf : AEMeasurable f μ :=
    (ENNReal.measurable_ofReal.comp (measurable_psiExp α)).comp_aemeasurable
      (by fun_prop)
  have hadm := lintegral_psiExp_le_one hα (C := C.toNNReal) hC
  simp only [Real.coe_toNNReal _ hC0.le] at hadm
  set ε := ENNReal.ofReal (Real.exp s - 1)
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | ε ≤ f ω} := fun ω hω =>
    ENNReal.ofReal_le_ofReal
      (psiExp_le_psiExp hα (div_nonneg ht hC0.le) (div_le_div_of_nonneg_right hω hC0.le))
  have hε0 : 0 < Real.exp s - 1 := by linarith
  calc μ {ω | t ≤ |X ω|} ≤ μ {ω | ε ≤ f ω} := measure_mono hsub
    _ ≤ ε⁻¹ := ENNReal.le_inv_iff_mul_le.2 (by
        rw [mul_comm]
        exact (mul_meas_ge_le_lintegral₀ hf ε).trans hadm)
    _ = ENNReal.ofReal ((Real.exp s - 1)⁻¹) := (ENNReal.ofReal_inv_of_pos hε0).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [Real.exp_neg]
        exact inv_sub_one_le_two_mul_inv h2.le)

/-- **Tail bound (2.3)** (p. 1394): `P(|X| ≥ t) ≤ 2 exp (-(t / ‖X‖_{ψ_α}) ^ α)` when
`0 < ‖X‖_{ψ_α} < ∞` (if the norm is `0`, `X = 0` a.s. and the bound is immediate). -/
theorem meas_le_abs_le [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (h0 : 0 < orliczNorm (psiExp α) X μ)
    (htop : orliczNorm (psiExp α) X μ < ⊤) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t ≤ |X ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-((t / (orliczNorm (psiExp α) X μ).toReal) ^ α))) := by
  set δ := (orliczNorm (psiExp α) X μ).toReal
  have hδ : 0 < δ := ENNReal.toReal_pos h0.ne' htop.ne
  have hg : ContinuousAt (fun ε => 2 * Real.exp (-((t / (δ + ε)) ^ α))) 0 := by
    have h1 : ContinuousAt (fun ε : ℝ => t / (δ + ε)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by
        change δ + 0 ≠ 0
        rw [add_zero]; exact hδ.ne')
    exact continuousAt_const.mul ((h1.rpow_const (Or.inr hα.le)).neg.rexp)
  have := le_ofReal_of_forall_pos hg fun ε hε =>
    meas_le_abs_le_of_lt hα hX (lt_ofReal_toReal_add htop hε) ht
  simpa using this

/-- Lemma 2.2.1 of van der Vaart and Wellner (2023), p. 145, for every exponent `p > 0`: if
`P(|X| > x) ≤ K e^{-C x^p}` for every `x > 0`, then `‖X‖_{ψ_p} ≤ ((1 + K) / C) ^ (1 / p)`.
The book states the lemma for `p ≥ 1`; this extends it to `p > 0`, the book's proof using
only `p > 0`. -/
theorem orliczNorm_psiExp_le_of_tail_of_pos [IsProbabilityMeasure μ] {p K C : ℝ} (hp0 : 0 < p)
    (hK : 0 ≤ K) (hC : 0 < C) {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (htail : ∀ x : ℝ, 0 < x → μ {ω | x < |X ω|} ≤ ENNReal.ofReal (K * Real.exp (-C * x ^ p))) :
    orliczNorm (psiExp p) X μ ≤ ENNReal.ofReal (((1 + K) / C) ^ (1 / p)) := by
  have hK1 : 0 < 1 + K := by linarith
  set D : ℝ := C / (1 + K) with hDdef
  have hD : 0 < D := div_pos hC hK1
  set r : ℝ := ((1 + K) / C) ^ (1 / p) with hrdef
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hK1 hC) _
  have hkey : ∀ y : ℝ, 0 ≤ y → (y / r) ^ p = D * y ^ p := by
    intro y hy
    rw [Real.div_rpow hy hr.le, hrdef, ← Real.rpow_mul (div_pos hK1 hC).le,
      one_div_mul_cancel hp0.ne', Real.rpow_one, hDdef]
    field_simp
  have hpt : ∀ ω, youngExt (psiExp p) (‖X ω‖ₑ / (r.toNNReal : ℝ≥0∞)) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..|X ω| ^ p, D * Real.exp (D * s)) := by
    intro ω
    have h1 : ‖X ω‖ₑ / (r.toNNReal : ℝ≥0∞) = ENNReal.ofReal (|X ω| / r) := by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_div_of_pos hr]
      rfl
    rw [h1, youngExt_of_ne_top _ ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hr.le), integral_mul_exp_mul, psiExp,
      hkey _ (abs_nonneg _)]
  unfold orliczNorm
  refine orliczNormENN_le (Real.toNNReal_pos.2 hr) ?_
  simp_rw [hpt]
  rw [lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg (X ω)) p)
    (by fun_prop)
    (fun t _ => (by fun_prop : Continuous fun s => D * Real.exp (D * s)).intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun t => by positivity)]
  have hmeas : ∀ t ∈ Ioi (0 : ℝ), μ {a | t < |X a| ^ p} ≤
      ENNReal.ofReal (K * Real.exp (-C * t)) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hset : {a | t < |X a| ^ p} = {a | t ^ p⁻¹ < |X a|} := by
      ext a
      simp only [mem_ofPred_eq]
      rw [Real.rpow_inv_lt_iff_of_pos ht0.le (abs_nonneg _) hp0]
    rw [hset]
    refine (htail _ (Real.rpow_pos_of_pos ht0 _)).trans_eq ?_
    rw [Real.rpow_inv_rpow ht0.le hp0.ne']
  calc ∫⁻ t in Ioi 0, μ {a | t < |X a| ^ p} * ENNReal.ofReal (D * Real.exp (D * t))
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (K * Real.exp (-C * t)) *
          ENNReal.ofReal (D * Real.exp (D * t)) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht => mul_le_mul_left (hmeas t ht) _
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal (K * D * Real.exp ((D - C) * t)) := by
        refine lintegral_congr fun t => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show (D - C) * t = -C * t + D * t by ring, Real.exp_add]
        ring
    _ ≤ 1 := by
        rcases hK.eq_or_lt with hK0 | hKpos
        · simp [← hK0]
        have hDC : D - C < 0 := by
          rw [hDdef, sub_neg, div_lt_iff₀ hK1]
          nlinarith
        rw [← ofReal_integral_eq_lintegral_ofReal
          (((integrableOn_exp_mul_Ioi hDC 0).const_mul (K * D)))
          (Filter.Eventually.of_forall fun t => by positivity),
          integral_const_mul, integral_exp_mul_Ioi hDC 0]
        refine ENNReal.ofReal_le_one.2 (le_of_eq ?_)
        have hden : D - C = -(C * K) / (1 + K) := by
          rw [hDdef]
          field_simp
          ring
        rw [mul_zero, Real.exp_zero, hden, hDdef]
        field_simp

/-- A Weibull-type tail bound `P(|X| ≥ t) ≤ A exp (-(t / K) ^ α)` for all `t > 0` gives
`‖X‖_{ψ_α} ≤ (1 + A) ^ (1 / α) K`. -/
theorem orliczNorm_psiExp_le_of_tail_le [IsProbabilityMeasure μ] {α A K : ℝ} (hα : 0 < α)
    (hA : 0 ≤ A) (hK : 0 < K) {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (htail : ∀ t : ℝ, 0 < t →
      μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (A * Real.exp (-((t / K) ^ α)))) :
    orliczNorm (psiExp α) X μ ≤ ENNReal.ofReal ((1 + A) ^ (1 / α) * K) := by
  have hKα : 0 < K ^ (-α) := Real.rpow_pos_of_pos hK _
  have h := orliczNorm_psiExp_le_of_tail_of_pos hα hA hKα hX fun x hx => by
    have hsub : {ω | x < |X ω|} ⊆ {ω | x ≤ |X ω|} := fun _ hω => le_of_lt (show x < _ from hω)
    refine (measure_mono hsub).trans ((htail x hx).trans_eq ?_)
    congr 1
    rw [Real.div_rpow hx.le hK.le, Real.rpow_neg hK.le]
    ring_nf
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [Real.rpow_neg hK.le, div_inv_eq_mul,
    Real.mul_rpow (by linarith) (Real.rpow_nonneg hK.le _), one_div,
    Real.rpow_rpow_inv hK.le hα.ne']

/-- **Converse of (2.3)**, asserted without a constant on p. 1395: if
`P(|X| ≥ t) ≤ 2 exp (-(t / K) ^ α)` for all `t > 0`, then `‖X‖_{ψ_α} ≤ 3 ^ (1 / α) K`.
The constant `3 ^ (1 / α)` is this library's. -/
theorem orliczNorm_psiExp_le_of_tail_two [IsProbabilityMeasure μ] {α K : ℝ} (hα : 0 < α)
    (hK : 0 < K) {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (htail : ∀ t : ℝ, 0 < t →
      μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-((t / K) ^ α)))) :
    orliczNorm (psiExp α) X μ ≤ ENNReal.ofReal (3 ^ (1 / α) * K) :=
  (orliczNorm_psiExp_le_of_tail_le hα zero_le_two hK hX htail).trans_eq (by norm_num)

/-- The tail characterization of p. 1395. -/
theorem isSubWeibull_iff_tail [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    (hX : AEMeasurable X μ) :
    IsSubWeibull α X μ ↔ ∃ K > 0, ∀ t : ℝ, 0 < t →
      μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-((t / K) ^ α))) := by
  constructor
  · intro h
    refine ⟨(orliczNorm (psiExp α) X μ).toReal + 1, by positivity, fun t ht => ?_⟩
    exact meas_le_abs_le_of_lt hα hX (lt_ofReal_toReal_add h one_pos) ht.le
  · rintro ⟨K, hK, htail⟩
    exact lt_of_le_of_lt (orliczNorm_psiExp_le_of_tail_two hα hK hX htail) ENNReal.ofReal_lt_top

/-! ### Moment growth -/

/-- `u ^ s ≤ (s / e) ^ s e ^ u` for `u ≥ 0` and `s > 0`. -/
theorem rpow_le_mul_exp {u s : ℝ} (hu : 0 ≤ u) (hs : 0 < s) :
    u ^ s ≤ (s / Real.exp 1) ^ s * Real.exp u := by
  rcases hu.eq_or_lt with rfl | hu0
  · rw [Real.zero_rpow hs.ne']
    positivity
  have h1 : u / s ≤ Real.exp (u / s - 1) := by linarith [Real.add_one_le_exp (u / s - 1)]
  have hss : 0 < s ^ s := Real.rpow_pos_of_pos hs s
  have h2 : (u / s) ^ s ≤ Real.exp (u - s) := by
    calc (u / s) ^ s ≤ Real.exp (u / s - 1) ^ s := Real.rpow_le_rpow (by positivity) h1 hs.le
      _ = Real.exp (u - s) := by
          rw [← Real.exp_mul]
          congr 1
          field_simp
  calc u ^ s = s ^ s * (u / s) ^ s := by
        rw [Real.div_rpow hu hs.le]
        field_simp
    _ ≤ s ^ s * Real.exp (u - s) := by gcongr
    _ = (s / Real.exp 1) ^ s * Real.exp u := by
        rw [Real.div_rpow hs.le (Real.exp_pos 1).le, Real.exp_one_rpow, Real.exp_sub]
        field_simp

/-- Moment bound with an admissible constant `C > ‖X‖_{ψ_α}`:
`E |X| ^ p ≤ 2 (p / (α e)) ^ (p / α) C ^ p` for `p > 0`. -/
theorem lintegral_rpow_le [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {X : Ω → ℝ} {C : ℝ}
    (hC : orliczNorm (psiExp α) X μ < ENNReal.ofReal C) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ ≤
      ENNReal.ofReal (2 * (p / α / Real.exp 1) ^ (p / α) * C ^ p) := by
  have hC0 : 0 < C := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hC)
  have hadm := lintegral_psiExp_le_one hα (C := C.toNNReal) hC
  simp only [Real.coe_toNNReal _ hC0.le] at hadm
  have hpα : 0 < p / α := div_pos hp hα
  set k := (p / α / Real.exp 1) ^ (p / α) with hk
  have hk0 : 0 ≤ k := by positivity
  have hαp : α * (p / α) = p := by field_simp
  have hpt : ∀ ω, ENNReal.ofReal (|X ω| ^ p) ≤
      ENNReal.ofReal (k * C ^ p) * (ENNReal.ofReal (psiExp α (|X ω| / C)) + 1) := by
    intro ω
    have hv : 0 ≤ |X ω| / C := div_nonneg (abs_nonneg _) hC0.le
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (psiExp_nonneg hv) zero_le_one,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hkey := rpow_le_mul_exp (Real.rpow_nonneg hv α) hpα
    rw [← Real.rpow_mul hv, hαp] at hkey
    have hX' : |X ω| ^ p = C ^ p * (|X ω| / C) ^ p := by
      rw [Real.div_rpow (abs_nonneg _) hC0.le]
      field_simp
    rw [hX', psiExp, sub_add_cancel]
    calc C ^ p * (|X ω| / C) ^ p ≤ C ^ p * (k * Real.exp ((|X ω| / C) ^ α)) := by gcongr
      _ = _ := by ring
  calc ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (k * C ^ p) * (ENNReal.ofReal (psiExp α (|X ω| / C)) + 1) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (k * C ^ p) * (∫⁻ ω, ENNReal.ofReal (psiExp α (|X ω| / C)) ∂μ + 1) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (k * C ^ p) * (1 + 1) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- **Moment growth**, the forward half of the moment characterization on p. 1395 (stated there
without constants), with an admissible constant `C > ‖X‖_{ψ_α}`:
`‖X‖_p ≤ 2 (p / (α e)) ^ (1 / α) C` for `p ≥ 1`. The constant is this library's. -/
theorem lpNorm_le_of_lt [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {X : Ω → ℝ} {C : ℝ}
    (hC : orliczNorm (psiExp α) X μ < ENNReal.ofReal C) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (2 * (p / α / Real.exp 1) ^ (1 / α) * C) := by
  have hp0 : 0 < p := by linarith
  have hC0 : 0 < C := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hC)
  have hb := lintegral_rpow_le hα hC hp0
  have e1 : p / α * (1 / p) = 1 / α := by field_simp
  have e2 : p * (1 / p) = 1 := by field_simp
  have h2 : (2 : ℝ) ^ (1 / p) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 2) one_le_two ((div_le_one hp0).2 hp)
    rwa [Real.rpow_one] at this
  calc (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal (2 * (p / α / Real.exp 1) ^ (p / α) * C ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hb (by positivity)
    _ = ENNReal.ofReal (2 ^ (1 / p) * (p / α / Real.exp 1) ^ (1 / α) * C) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        congr 1
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul hC0.le, e1, e2, Real.rpow_one]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

/-- **Moment growth**, the forward half of the moment characterization on p. 1395 (stated there
without constants): `‖X‖_p ≤ 2 (p / (α e)) ^ (1 / α) ‖X‖_{ψ_α}` for `p ≥ 1`, when
`‖X‖_{ψ_α} < ∞`. The constant is this library's. -/
theorem lpNorm_le [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    (htop : orliczNorm (psiExp α) X μ < ⊤) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (2 * (p / α / Real.exp 1) ^ (1 / α)) * orliczNorm (psiExp α) X μ := by
  set δ := (orliczNorm (psiExp α) X μ).toReal
  have hg : ContinuousAt (fun ε => 2 * (p / α / Real.exp 1) ^ (1 / α) * (δ + ε)) 0 := by
    fun_prop
  have := le_ofReal_of_forall_pos hg fun ε hε =>
    lpNorm_le_of_lt hα (lt_ofReal_toReal_add htop hε) hp
  refine this.trans_eq ?_
  rw [add_zero, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal htop.ne]

/-- **Converse of the moment growth** on p. 1395 (no constant in the paper):
`‖X‖_p ≤ K p ^ (1 / α)` for all `p ≥ 1` gives `‖X‖_{ψ_α} ≤ (1 + e) ^ (1 / α) e K`.
The constant is this library's. -/
theorem orliczNorm_psiExp_le_of_moment [IsProbabilityMeasure μ] {α K : ℝ} (hα : 0 < α)
    (hK : 0 < K) {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (hmom : ∀ p : ℝ, 1 ≤ p →
      (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) ≤ ENNReal.ofReal (K * p ^ (1 / α))) :
    orliczNorm (psiExp α) X μ ≤
      ENNReal.ofReal ((1 + Real.exp 1) ^ (1 / α) * (Real.exp 1 * K)) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  refine orliczNorm_psiExp_le_of_tail_le hα he.le (mul_pos he hK) hX fun t ht => ?_
  set s := (t / (Real.exp 1 * K)) ^ α with hs
  have hs0 : 0 ≤ s := by positivity
  by_cases h1 : s < 1
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have : Real.exp (-1) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
    calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; simp
      _ ≤ _ := by gcongr
  rw [not_lt] at h1
  have hp0 : 0 < s := by linarith
  have hint : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ s) ∂μ ≤
      ENNReal.ofReal ((K * s ^ (1 / α)) ^ s) := by
    have := ENNReal.rpow_le_rpow (hmom s h1) hp0.le
    rwa [one_div, ENNReal.rpow_inv_rpow hp0.ne',
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le] at this
  have hKs : K * s ^ (1 / α) = t / Real.exp 1 := by
    rw [hs, ← Real.rpow_mul (by positivity), mul_one_div_cancel hα.ne', Real.rpow_one]
    field_simp
  rw [hKs, Real.div_rpow ht.le he.le, Real.exp_one_rpow] at hint
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (|X ω| ^ s)) μ := by fun_prop
  have hm := mul_meas_ge_le_lintegral₀ hf (ENNReal.ofReal (t ^ s))
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | ENNReal.ofReal (t ^ s) ≤ ENNReal.ofReal (|X ω| ^ s)} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.le hω hp0.le)
  have hts : 0 < t ^ s := Real.rpow_pos_of_pos ht s
  have key : ENNReal.ofReal (t ^ s) * μ {ω | t ≤ |X ω|} ≤
      ENNReal.ofReal (t ^ s) * ENNReal.ofReal (Real.exp (-s)) := by
    calc ENNReal.ofReal (t ^ s) * μ {ω | t ≤ |X ω|}
        ≤ ENNReal.ofReal (t ^ s) *
          μ {ω | ENNReal.ofReal (t ^ s) ≤ ENNReal.ofReal (|X ω| ^ s)} := by
          gcongr
      _ ≤ _ := hm.trans hint
      _ = _ := by
          rw [← ENNReal.ofReal_mul hts.le, Real.exp_neg]
          congr 1
  have := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hts).ne'
    ENNReal.ofReal_ne_top).1 key
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  have h0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

/-- The moment characterization of p. 1395: `X` is sub-Weibull of order `α` iff
`sup_{p ≥ 1} p ^ (-1 / α) ‖X‖_p < ∞`. -/
theorem isSubWeibull_iff_moment [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    (hX : AEMeasurable X μ) :
    IsSubWeibull α X μ ↔ ∃ K > 0, ∀ p : ℝ, 1 ≤ p →
      (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) ≤ ENNReal.ofReal (K * p ^ (1 / α)) := by
  constructor
  · intro h
    have hC : 0 < (orliczNorm (psiExp α) X μ).toReal + 1 := by positivity
    refine ⟨2 * (1 / α / Real.exp 1) ^ (1 / α) * ((orliczNorm (psiExp α) X μ).toReal + 1),
      by positivity, fun p hp => ?_⟩
    refine (lpNorm_le_of_lt hα (lt_ofReal_toReal_add h one_pos) hp).trans_eq ?_
    congr 1
    rw [show p / α / Real.exp 1 = p * (1 / α / Real.exp 1) by ring,
      Real.mul_rpow (by linarith) (by positivity)]
    ring
  · rintro ⟨K, hK, hmom⟩
    exact lt_of_le_of_lt (orliczNorm_psiExp_le_of_moment hα hK hX hmom) ENNReal.ofReal_lt_top

/-! ### Products: the Hölder-type inequality (3.5) -/

/-- The pointwise inequality behind (3.5): for weights `β / α₁ + β / α₂ = 1`,
`ψ_β(u v) ≤ (β / α₁) ψ_{α₁}(u) + (β / α₂) ψ_{α₂}(v)` (Young's inequality and the convexity of
`exp`). -/
theorem psiExp_mul_le {α₁ α₂ β : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hβ : 0 < β)
    (hw : β / α₁ + β / α₂ = 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    psiExp β (u * v) ≤ β / α₁ * psiExp α₁ u + β / α₂ * psiExp α₂ v := by
  have hw1 : 0 ≤ β / α₁ := by positivity
  have hw2 : 0 ≤ β / α₂ := by positivity
  have e1 : α₁ * (β / α₁) = β := by field_simp
  have e2 : α₂ * (β / α₂) = β := by field_simp
  have hyoung : (u * v) ^ β ≤ β / α₁ * u ^ α₁ + β / α₂ * v ^ α₂ := by
    have := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (Real.rpow_nonneg hu α₁)
      (Real.rpow_nonneg hv α₂) hw
    rwa [← Real.rpow_mul hu, ← Real.rpow_mul hv, e1, e2, ← Real.mul_rpow hu hv] at this
  have hconv := convexOn_exp.2 (mem_univ (u ^ α₁)) (mem_univ (v ^ α₂)) hw1 hw2 hw
  simp only [smul_eq_mul] at hconv
  unfold psiExp
  calc Real.exp ((u * v) ^ β) - 1 ≤ Real.exp (β / α₁ * u ^ α₁ + β / α₂ * v ^ α₂) - 1 := by
        gcongr
    _ ≤ β / α₁ * Real.exp (u ^ α₁) + β / α₂ * Real.exp (v ^ α₂) - 1 := by linarith
    _ = _ := by linear_combination hw

-- In step (1) of the proof of Proposition D.2 (supplement), |W_1/α_1|^{α_1} should read
-- |W_1/η_1|^{α_1}, and the W_2 term should have exponent α_2 rather than α_1.
/-- **Hölder-type inequality (3.5)** (p. 1401), proved in the paper as Proposition D.2
(Appendix D, p. 1444) by Young's and Hölder's inequalities. The proof here, for two factors,
replaces the Hölder step by the convexity of `exp`, applied pointwise (`psiExp_mul_le`). If
`1 / β = 1 / α₁ + 1 / α₂` and `‖W₁‖_{ψ_{α₁}}, ‖W₂‖_{ψ_{α₂}} < ∞`, then
`‖W₁ W₂‖_{ψ_β} ≤ ‖W₁‖_{ψ_{α₁}} ‖W₂‖_{ψ_{α₂}}`. `W₁` and `W₂` may be dependent. -/
theorem orliczNorm_psiExp_mul_le {α₁ α₂ β : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hβ : β⁻¹ = α₁⁻¹ + α₂⁻¹) {W₁ W₂ : Ω → ℝ} (hW₁ : AEMeasurable W₁ μ)
    (hf₁ : orliczNorm (psiExp α₁) W₁ μ < ⊤) (hf₂ : orliczNorm (psiExp α₂) W₂ μ < ⊤) :
    orliczNorm (psiExp β) (fun ω => W₁ ω * W₂ ω) μ ≤
      orliczNorm (psiExp α₁) W₁ μ * orliczNorm (psiExp α₂) W₂ μ := by
  have hβ0 : 0 < β := by
    have : 0 < β⁻¹ := by rw [hβ]; positivity
    exact inv_pos.1 this
  have hw : β / α₁ + β / α₂ = 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, ← hβ, mul_inv_cancel₀ hβ0.ne']
  set a := (orliczNorm (psiExp α₁) W₁ μ).toReal
  set b := (orliczNorm (psiExp α₂) W₂ μ).toReal
  have hab : orliczNorm (psiExp α₁) W₁ μ * orliczNorm (psiExp α₂) W₂ μ =
      ENNReal.ofReal ((a + 0) * (b + 0)) := by
    rw [add_zero, add_zero, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hf₁.ne, ENNReal.ofReal_toReal hf₂.ne]
  rw [hab]
  refine le_ofReal_of_forall_pos (g := fun ε => (a + ε) * (b + ε)) (by fun_prop) fun ε hε => ?_
  have ha1 : 0 < a + ε := by positivity
  have hb1 : 0 < b + ε := by positivity
  have hadm₁ := lintegral_psiExp_le_one h₁ (C := (a + ε).toNNReal)
    (lt_ofReal_toReal_add hf₁ hε)
  have hadm₂ := lintegral_psiExp_le_one h₂ (C := (b + ε).toNNReal)
    (lt_ofReal_toReal_add hf₂ hε)
  simp only [Real.coe_toNNReal _ ha1.le] at hadm₁
  simp only [Real.coe_toNNReal _ hb1.le] at hadm₂
  have hprod : 0 < (a + ε) * (b + ε) := mul_pos ha1 hb1
  refine orliczNorm_le_of_lintegral (C := ((a + ε) * (b + ε)).toNNReal)
    (Real.toNNReal_pos.2 hprod) ?_
  simp only [Real.coe_toNNReal _ hprod.le]
  have hw1 : 0 ≤ β / α₁ := by positivity
  have hw2 : 0 ≤ β / α₂ := by positivity
  have hpt : ∀ ω, ENNReal.ofReal (psiExp β (|W₁ ω * W₂ ω| / ((a + ε) * (b + ε)))) ≤
      ENNReal.ofReal (β / α₁) * ENNReal.ofReal (psiExp α₁ (|W₁ ω| / (a + ε))) +
        ENNReal.ofReal (β / α₂) * ENNReal.ofReal (psiExp α₂ (|W₂ ω| / (b + ε))) := by
    intro ω
    have hu : 0 ≤ |W₁ ω| / (a + ε) := by positivity
    have hv : 0 ≤ |W₂ ω| / (b + ε) := by positivity
    rw [← ENNReal.ofReal_mul hw1, ← ENNReal.ofReal_mul hw2,
      ← ENNReal.ofReal_add (mul_nonneg hw1 (psiExp_nonneg hu))
        (mul_nonneg hw2 (psiExp_nonneg hv))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, mul_div_mul_comm]
    exact psiExp_mul_le h₁ h₂ hβ0 hw hu hv
  have hm₁ : AEMeasurable (fun ω => ENNReal.ofReal (β / α₁) *
      ENNReal.ofReal (psiExp α₁ (|W₁ ω| / (a + ε)))) μ :=
    ((ENNReal.measurable_ofReal.comp (measurable_psiExp α₁)).comp_aemeasurable
      (by fun_prop)).const_mul _
  calc ∫⁻ ω, ENNReal.ofReal (psiExp β (|W₁ ω * W₂ ω| / ((a + ε) * (b + ε)))) ∂μ
      ≤ ∫⁻ ω, (ENNReal.ofReal (β / α₁) * ENNReal.ofReal (psiExp α₁ (|W₁ ω| / (a + ε))) +
        ENNReal.ofReal (β / α₂) * ENNReal.ofReal (psiExp α₂ (|W₂ ω| / (b + ε)))) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (β / α₁) * ∫⁻ ω, ENNReal.ofReal (psiExp α₁ (|W₁ ω| / (a + ε))) ∂μ +
        ENNReal.ofReal (β / α₂) * ∫⁻ ω, ENNReal.ofReal (psiExp α₂ (|W₂ ω| / (b + ε))) ∂μ := by
        rw [lintegral_add_left' hm₁, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (β / α₁) * 1 + ENNReal.ofReal (β / α₂) * 1 := by gcongr
    _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add hw1 hw2, hw, ENNReal.ofReal_one]

end EmpiricalProcess
