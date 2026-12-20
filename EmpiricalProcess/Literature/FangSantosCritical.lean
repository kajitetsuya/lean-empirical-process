/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosOpen

/-!
# Fang and Santos (2019): critical values without convexity (p. 397)

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Section 3.4.2 (pp. 394–396, the discussion after Corollary 3.2) and
Example 2.2 (cont.) of Section 3.4.3 (p. 397, the critical value `c⋆` for the test of (37));
Supplementary Appendix, §S.4.2, pp. 30–31, displays (S.144)–(S.147).

## Setting

For a scalar `φ`, the paper tests `H₀ : φ(θ(P)) ≥ c₀` (display (37); (S.144) with `c₀ = 0`) by
rejecting when `r_n(φ(θ̂_n) − c₀) < c`. Under local laws with
`r_n(θ̂_n − θ_n) ⇝ G₀` and `r_n(θ_n − θ₀) → θ'` (Assumption 5), Lemma 3.1 gives
`r_n(φ(θ̂_n) − φ(θ_n)) ⇝ φ'(G₀ + θ') − φ'(θ')`, and under the null `φ(θ_n) ≥ c₀`, so the
rejection probability is asymptotically at most the probability that this limit is `≤ c`.
Without convexity of `φ'` one bounds the limit below by a functional `W` of `G₀` and takes `c`
with `P(W(G₀) ≤ c) ≤ α`. For the interval outcome regression (Example 2.2) the paper's `W` is
the left side of (S.146),
`W_A(h) = h_ψ(b₀) + E[h_b'Z(Y_l + (Y_u − Y_l)(1{b₀'Z > 0} + 1{Z ∈ A}))]`,
with `A = {z : b₀'z = 0, Δ'z > 0}` and `Δ` the `b`-component of `θ'`, and requires the bound for
every `A ⊆ {z : z'b₀ = 0}` since `Δ` is unknown.

## Main results

* `HadamardDirDiff.limsup_lowerRejection_local_le` — the general principle: for any `W` with
  `W(h) ≤ φ'(h + θ') − φ'(θ')` for `L`-a.e. `h`,
  `limsup P_n(r_n(φ(θ̂_n) − c₀) < c) ≤ L{W ≤ c}`. No convexity, Gaussianity, continuity of the
  limit law at `c`, or i.i.d. structure is used.
* `intervalRegLowerDeriv_le_sub` — display (S.146), pointwise in `h` and `θ'`, with
  `A_v = {z : b₀'z = 0, v'z > 0}`, `v = θ'_b` (`intervalRegLowerDeriv`), when `Y_l ≤ Y_u` a.s.
* `intervalRegression_limsup_lowerRejection_local_le` — **the critical value `c⋆` of p. 397**:
  if `L{W_v ≤ c} ≤ α` for every `v ∈ F`, the test has asymptotic local size at most `α`.
* `intervalRegression_limsup_lowerRejection_local_le_of_min` — the conservative critical value
  of (S.147) (`intervalRegMinDeriv`, with `min{h_b'Z, 0}` on `{b₀'Z = 0}`).
* Non-vacuity: `intervalRegression_limsup_lowerRejection_example` (one-point design with a kink,
  `G₀` the law of `(max{−1, min{x, 1}}, 0)`, `x ∼ N(0, 1)`; every hypothesis discharged with
  `α = Φ(c/2)`), which also witnesses `HadamardDirDiff.limsup_lowerRejection_local_le`, and
  `intervalRegression_limsup_lowerRejection_of_min_example` (the same design for (S.147)).

## Comparison with the paper

* **Fewer sets `A`.** Only the half-space sets `A_v` enter the hypothesis, so the condition is
  weaker than the paper's "for all `A ⊆ {z : z'b₀ = 0}`" and every `c⋆` of the paper qualifies
  (up to the next point).
* **`≤ c` versus `< c⋆`.** The paper's condition is `P(W_A(G₀) < c⋆) ≤ α`, and its argument
  (S.145) uses the equality `lim P_n(r_nφ(θ̂_n) < c⋆) = P(φ'(G₀ + θ') < c⋆)`, which weak
  convergence guarantees only when `c⋆` is a continuity point of the law of `φ'(G₀ + θ')`.
  Here the portmanteau theorem for the closed set `(−∞, c]` needs no continuity, at the price
  of `≤ c` in the condition. If each `W_{A_v}(G₀)` has a law that is continuous at `c` (e.g. a
  non-degenerate Gaussian), then `P(W ≤ c) = P(W < c)` and the paper's `< c` form of the
  condition suffices.
* **Contiguity.** As in `HadamardDirDiff.weakConv_local`, the hypothesis `hcpt` (the law of
  `G₀ + θ'` is concentrated on compacts in the tangent set) replaces the paper's appeal to
  contiguity; `Literature/FangSantosQMD.lean` derives the local hypotheses from the path (29).
* The paper's remark that "a consistent estimator for `c⋆` may be obtained by appropriately
  modifying `φ̂'_n`" (p. 31 of the supplement) is formalized, for finitely many sets `A`, in
  `Literature/FangSantosCriticalEstimate.lean`; `c` here is deterministic.

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open ZEstimator (linfEval evalContSubmodule linfEval_apply_of_mem norm_linfEval_le)
open scoped ENNReal

section LowerTest

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {φ : D → ℝ} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → ℝ}

/-- **Local size of a lower-tailed test without convexity** (Fang and Santos (2019), Section
3.4.2, p. 396, where the upper-tailed test rejecting when `r_nφ(θ̂_n) > c` needs
`P(φ'(G₀ + θ'(λ)) > c) ≤ α`; this is the lower-tailed analogue, following the argument of
(S.145)–(S.146), Supplementary Appendix pp. 30–31). Under local data laws `μ_n` with
`r_n(θ̂_n − θ_n) ⇝ G₀ ∼ L` and `r_n(θ_n − θ₀) → θ' ∈ D₀` (the hypotheses of Lemma 3.1,
`HadamardDirDiff.weakConv_local`), and the null `φ(θ_n) ≥ c₀` (eventually), the test of
`H₀ : φ(θ) ≥ c₀` rejecting when `r_n(φ(θ̂_n) − c₀) < c` satisfies
`limsup P_n(r_n(φ(θ̂_n) − c₀) < c) ≤ L{W ≤ c}` for every `W` with
`W(h) ≤ φ'(h + θ') − φ'(θ')` for `L`-a.e. `h`. With `W = φ'(· + θ') − φ'(θ')` this is the
portmanteau bound behind (S.145); the inequality `φ(θ_n) ≥ c₀` replaces the paper's use of
`φ'(θ') ≥ 0`, and no continuity of the limit law at `c` is assumed. -/
theorem HadamardDirDiff.limsup_lowerRejection_local_le (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D}
    (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {c₀ : ℝ} (hnull : ∀ᶠ n in atTop, c₀ ≤ φ (θs n)) {W : D → ℝ}
    (hW : ∀ᵐ h ∂L, W h ≤ φ' (h + θ') - φ' θ') (c : ℝ) :
    limsup (fun n => μ n {ω | r n * (φ (θh n ω) - c₀) < c}) atTop ≤ L {h | W h ≤ c} := by
  have := WeakConv.isProbabilityMeasure hconv
  have hT := hφ.weakConv_local hφ' hr hθs hθ' hlim hθh hconv hcpt
  have hm : Measurable fun h => φ' (h + θ') - φ' θ' :=
    (hφ'.measurable.comp (measurable_add_const θ')).sub_const _
  calc limsup (fun n => μ n {ω | r n * (φ (θh n ω) - c₀) < c}) atTop
      ≤ limsup (fun n => μ n {ω | r n • (φ (θh n ω) - φ (θs n)) ∈ Iic c}) atTop := by
        refine limsup_le_limsup ?_
        filter_upwards [hnull, hr.eventually_ge_atTop 0] with n hn hrn
        refine measure_mono ?_
        intro ω hω
        change r n * (φ (θh n ω) - c₀) < c at hω
        show r n * (φ (θh n ω) - φ (θs n)) ≤ c
        have : r n * (φ (θh n ω) - φ (θs n)) ≤ r n * (φ (θh n ω) - c₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hrn
        linarith
    _ ≤ (L.map fun h => φ' (h + θ') - φ' θ') (Iic c) :=
        hT.limsup_measure_le_of_isClosed isClosed_Iic
    _ = L {h | φ' (h + θ') - φ' θ' ≤ c} := Measure.map_apply hm measurableSet_Iic
    _ ≤ L {h | W h ≤ c} := measure_mono_ae (hW.mono fun h hh (hg : _ ≤ c) => hh.trans hg)

end LowerTest

section IntervalRegressionCritical

variable {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {P : Measure Ω} {Z : Ω → F} {Yl Yu : Ω → ℝ}

/-- The indicator `1{0 < t}` as a real function. -/
theorem measurable_ite_pos_real : Measurable fun t : ℝ => if 0 < t then (1 : ℝ) else 0 :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- The indicator `1{t = 0}` as a real function. -/
theorem measurable_ite_eq_zero_real : Measurable fun t : ℝ => if t = 0 then (1 : ℝ) else 0 :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

/-- The pointwise inequality behind display (S.146) of Fang and Santos (2019, Supplementary
Appendix p. 31): for the derivative (12) of `max{·, 0}` at `c`,
`maxZeroDeriv c (x + y) − maxZeroDeriv c y ≥ x (1{c > 0} + 1{c = 0} 1{y > 0})`. -/
theorem mul_ite_le_maxZeroDeriv_add_sub (c x y : ℝ) :
    x * ((if 0 < c then 1 else 0) + (if c = 0 then 1 else 0) * (if 0 < y then 1 else 0)) ≤
      maxZeroDeriv c (x + y) - maxZeroDeriv c y := by
  unfold maxZeroDeriv
  rcases lt_trichotomy c 0 with hc | hc | hc
  · simp [hc.ne, not_lt.2 hc.le]
  · subst hc
    by_cases hy : 0 < y
    · simp only [lt_irrefl, ite_false, ite_true, hy, zero_add, mul_one,
        max_eq_left hy.le]
      linarith [le_max_left (x + y) 0]
    · simp only [lt_irrefl, ite_false, ite_true, hy, zero_add, mul_zero,
        max_eq_right (not_lt.1 hy), sub_zero]
      exact le_max_right _ _
  · simp [hc, hc.ne']

/-- The conservative bound behind display (S.147) of Fang and Santos (2019, Supplementary
Appendix p. 31): `x 1{c = 0} 1{y > 0} ≥ min{x, 0} 1{c = 0}`. -/
theorem min_mul_ite_le_mul_ite (c x y : ℝ) :
    min x 0 * (if c = 0 then 1 else 0) ≤
      x * ((if c = 0 then 1 else 0) * (if 0 < y then 1 else 0)) := by
  split_ifs <;> simp

/-- The lower-bound functional of display (S.146) of Fang and Santos (2019, Supplementary
Appendix p. 31) for the interval outcome regression (Example 2.2), with the set
`A_v = {z : b₀'z = 0, v'z > 0}`:
`W_v(h) = h_ψ(b₀) + E[h_b'Z(Y_l + (Y_u − Y_l)(1{b₀'Z > 0} + 1{Z ∈ A_v}))]`.
This is the functional inside the probability defining `c⋆` on p. 397, with `A = A_v`. -/
noncomputable def intervalRegLowerDeriv (P : Measure Ω) (Z : Ω → F) (Yl Yu : Ω → ℝ)
    (B : Set F) (b₀ v : F) (h : F × LInf B) : ℝ :=
  linfEval ℝ B b₀ h.2 + ∫ ω, inner ℝ h.1 (Z ω) * (Yl ω + (Yu ω - Yl ω) *
    ((if 0 < inner ℝ b₀ (Z ω) then 1 else 0) +
      (if inner ℝ b₀ (Z ω) = 0 then 1 else 0) * (if 0 < inner ℝ v (Z ω) then 1 else 0))) ∂P

/-- The conservative lower-bound functional of display (S.147) of Fang and Santos (2019,
Supplementary Appendix p. 31): `W(h) = h_ψ(b₀) + E[h_b'Z(Y_l + (Y_u − Y_l)1{b₀'Z > 0})] +
E[min{h_b'Z, 0}(Y_u − Y_l)1{b₀'Z = 0}]`. -/
noncomputable def intervalRegMinDeriv (P : Measure Ω) (Z : Ω → F) (Yl Yu : Ω → ℝ)
    (B : Set F) (b₀ : F) (h : F × LInf B) : ℝ :=
  linfEval ℝ B b₀ h.2 + ∫ ω, (inner ℝ h.1 (Z ω) * (Yl ω + (Yu ω - Yl ω) *
    (if 0 < inner ℝ b₀ (Z ω) then 1 else 0)) +
      min (inner ℝ h.1 (Z ω)) 0 * (Yu ω - Yl ω) * (if inner ℝ b₀ (Z ω) = 0 then 1 else 0)) ∂P

variable (hZ : AEStronglyMeasurable Z P) (hYl : AEStronglyMeasurable Yl P)
  (hYu : AEStronglyMeasurable Yu P) (hw : Integrable (intervalRegEnvelope Z Yl Yu) P)
include hZ hYl hYu hw

/-- The integrand of `intervalRegLowerDeriv` is integrable, with envelope
`2‖h‖‖Z‖(|Y_l| + |Y_u − Y_l|)`. -/
theorem integrable_intervalRegLowerDeriv_integrand (b₀ v h : F) :
    Integrable (fun ω => inner ℝ h (Z ω) * (Yl ω + (Yu ω - Yl ω) *
      ((if 0 < inner ℝ b₀ (Z ω) then 1 else 0) +
        (if inner ℝ b₀ (Z ω) = 0 then 1 else 0) * (if 0 < inner ℝ v (Z ω) then 1 else 0)))) P := by
  have hi : ∀ u : F, AEStronglyMeasurable (fun ω => inner ℝ u (Z ω)) P := fun u =>
    AEStronglyMeasurable.inner aestronglyMeasurable_const hZ
  have hp : ∀ u : F, AEStronglyMeasurable
      (fun ω => if 0 < inner ℝ u (Z ω) then (1 : ℝ) else 0) P := fun u =>
    (measurable_ite_pos_real.comp_aemeasurable (hi u).aemeasurable).aestronglyMeasurable
  have he : AEStronglyMeasurable
      (fun ω => if inner ℝ b₀ (Z ω) = 0 then (1 : ℝ) else 0) P :=
    (measurable_ite_eq_zero_real.comp_aemeasurable (hi b₀).aemeasurable).aestronglyMeasurable
  refine Integrable.mono' (hw.const_mul (2 * ‖h‖))
    ((hi h).mul (hYl.add ((hYu.sub hYl).mul ((hp b₀).add (he.mul (hp v)))))) ?_
  refine Eventually.of_forall fun ω => ?_
  have h01 : |(if 0 < inner ℝ b₀ (Z ω) then (1 : ℝ) else 0) +
      (if inner ℝ b₀ (Z ω) = 0 then 1 else 0) * (if 0 < inner ℝ v (Z ω) then 1 else 0)| ≤ 1 := by
    rcases lt_trichotomy (inner ℝ b₀ (Z ω)) 0 with hc | hc | hc
    · simp [hc.ne, not_lt.2 hc.le]
    · simp only [hc, lt_irrefl, ite_false, ite_true, zero_add, one_mul]
      split_ifs <;> norm_num
    · simp [hc, hc.ne']
  have hiZ := abs_real_inner_le_norm h (Z ω)
  rw [Real.norm_eq_abs, abs_mul]
  unfold intervalRegEnvelope
  calc |inner ℝ h (Z ω)| * |Yl ω + (Yu ω - Yl ω) * _|
      ≤ (‖h‖ * ‖Z ω‖) * (|Yl ω| + |Yu ω - Yl ω| * 1) := by
        gcongr
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul]; gcongr
    _ ≤ 2 * ‖h‖ * (‖Z ω‖ * (|Yl ω| + |Yu ω - Yl ω|)) := by
        have : 0 ≤ ‖h‖ * ‖Z ω‖ * (|Yl ω| + |Yu ω - Yl ω|) := by positivity
        nlinarith

/-- **Display (S.146)** of Fang and Santos (2019, Supplementary Appendix p. 31), in the form
used for the critical value `c⋆` of p. 397: if `Y_l ≤ Y_u` almost surely, then for every
`h, a ∈ F × ℓ^∞(B)` the increment of the derivative (15) is bounded below by the functional
`W_v` of `intervalRegLowerDeriv` with `v = a_b`:
`φ'(h + a) − φ'(a) ≥ h_ψ(b₀) + E[h_b'Z(Y_l + (Y_u − Y_l)(1{b₀'Z > 0} + 1{b₀'Z = 0, a_b'Z > 0}))]`.
The paper states it for `h = G₀` and `a = θ'(λ)`, whose `b`-component it calls `Δ(λ)`. -/
theorem intervalRegLowerDeriv_le_sub (hle : ∀ᵐ ω ∂P, Yl ω ≤ Yu ω) {B : Set F} (b₀ : F)
    (h a : F × LInf B) :
    intervalRegLowerDeriv P Z Yl Yu B b₀ a.1 h ≤
      intervalRegFullDeriv P Z Yl Yu B b₀ (h + a) - intervalRegFullDeriv P Z Yl Yu B b₀ a := by
  unfold intervalRegLowerDeriv intervalRegFullDeriv intervalRegDeriv
  rw [Prod.fst_add, Prod.snd_add, map_add]
  have key : ∫ ω, inner ℝ h.1 (Z ω) * (Yl ω + (Yu ω - Yl ω) *
      ((if 0 < inner ℝ b₀ (Z ω) then 1 else 0) +
        (if inner ℝ b₀ (Z ω) = 0 then 1 else 0) * (if 0 < inner ℝ a.1 (Z ω) then 1 else 0))) ∂P ≤
      ∫ ω, intervalRegDerivIntegrand Z Yl Yu b₀ (h.1 + a.1) ω ∂P -
        ∫ ω, intervalRegDerivIntegrand Z Yl Yu b₀ a.1 ω ∂P := by
    rw [← integral_sub (integrable_intervalRegDerivIntegrand hZ hYl hYu hw _ _)
      (integrable_intervalRegDerivIntegrand hZ hYl hYu hw _ _)]
    refine integral_mono_ae (integrable_intervalRegLowerDeriv_integrand hZ hYl hYu hw _ _ _)
      ((integrable_intervalRegDerivIntegrand hZ hYl hYu hw _ _).sub
        (integrable_intervalRegDerivIntegrand hZ hYl hYu hw _ _)) ?_
    filter_upwards [hle] with ω hω
    unfold intervalRegDerivIntegrand
    rw [inner_add_left]
    have := mul_le_mul_of_nonneg_right (mul_ite_le_maxZeroDeriv_add_sub (inner ℝ b₀ (Z ω))
      (inner ℝ h.1 (Z ω)) (inner ℝ a.1 (Z ω))) (sub_nonneg.2 hω)
    show _ ≤ _
    nlinarith
  linarith

/-- The conservative functional of (S.147) lies below every `W_v` (when `Y_l ≤ Y_u` a.s.). -/
theorem intervalRegMinDeriv_le_lowerDeriv (hle : ∀ᵐ ω ∂P, Yl ω ≤ Yu ω) {B : Set F}
    (b₀ v : F) (h : F × LInf B) :
    intervalRegMinDeriv P Z Yl Yu B b₀ h ≤ intervalRegLowerDeriv P Z Yl Yu B b₀ v h := by
  unfold intervalRegMinDeriv intervalRegLowerDeriv
  have hi : AEStronglyMeasurable (fun ω => inner ℝ h.1 (Z ω)) P :=
    AEStronglyMeasurable.inner aestronglyMeasurable_const hZ
  have he : AEStronglyMeasurable
      (fun ω => if inner ℝ b₀ (Z ω) = 0 then (1 : ℝ) else 0) P :=
    (measurable_ite_eq_zero_real.comp_aemeasurable
      (AEStronglyMeasurable.inner aestronglyMeasurable_const hZ).aemeasurable
      ).aestronglyMeasurable
  have hp : AEStronglyMeasurable
      (fun ω => if 0 < inner ℝ b₀ (Z ω) then (1 : ℝ) else 0) P :=
    (measurable_ite_pos_real.comp_aemeasurable
      (AEStronglyMeasurable.inner aestronglyMeasurable_const hZ).aemeasurable
      ).aestronglyMeasurable
  have hint : Integrable (fun ω => inner ℝ h.1 (Z ω) * (Yl ω + (Yu ω - Yl ω) *
      (if 0 < inner ℝ b₀ (Z ω) then 1 else 0)) +
        min (inner ℝ h.1 (Z ω)) 0 * (Yu ω - Yl ω) *
          (if inner ℝ b₀ (Z ω) = 0 then 1 else 0)) P := by
    refine Integrable.mono' (hw.const_mul (2 * ‖h.1‖))
      (((hi.mul (hYl.add ((hYu.sub hYl).mul hp))).add
        (((hi.aemeasurable.min aemeasurable_const).aestronglyMeasurable.mul
          (hYu.sub hYl)).mul he))) (Eventually.of_forall fun ω => ?_)
    have hx : |inner ℝ h.1 (Z ω)| ≤ ‖h.1‖ * ‖Z ω‖ := abs_real_inner_le_norm h.1 (Z ω)
    have hm : |min (inner ℝ h.1 (Z ω)) 0| ≤ |inner ℝ h.1 (Z ω)| := by
      rcases le_total (inner ℝ h.1 (Z ω)) 0 with hh | hh
      · rw [min_eq_left hh]
      · rw [min_eq_right hh, abs_zero]; exact abs_nonneg _
    have hp1 : |(if 0 < inner ℝ b₀ (Z ω) then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have he1 : |(if inner ℝ b₀ (Z ω) = 0 then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    rw [Real.norm_eq_abs]
    unfold intervalRegEnvelope
    calc _ ≤ |inner ℝ h.1 (Z ω)| * (|Yl ω| + |Yu ω - Yl ω| * 1) +
          |inner ℝ h.1 (Z ω)| * |Yu ω - Yl ω| * 1 := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            gcongr
            refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [abs_mul]; gcongr
          · rw [abs_mul, abs_mul]
            gcongr
      _ ≤ 2 * ‖h.1‖ * (‖Z ω‖ * (|Yl ω| + |Yu ω - Yl ω|)) := by
          have : 0 ≤ |Yl ω| := abs_nonneg _
          have : 0 ≤ |Yu ω - Yl ω| := abs_nonneg _
          have : 0 ≤ ‖h.1‖ * ‖Z ω‖ := by positivity
          nlinarith
  refine add_le_add le_rfl (integral_mono_ae hint
    (integrable_intervalRegLowerDeriv_integrand hZ hYl hYu hw _ _ _) ?_)
  filter_upwards [hle] with ω hω
  have := mul_le_mul_of_nonneg_right (min_mul_ite_le_mul_ite (inner ℝ b₀ (Z ω))
    (inner ℝ h.1 (Z ω)) (inner ℝ v (Z ω))) (sub_nonneg.2 hω)
  show _ ≤ _
  nlinarith

/-- **The critical value `c⋆` of Fang and Santos (2019), p. 397** (Example 2.2 (cont.); the
argument of the Supplementary Appendix, pp. 30–31, displays (S.144)–(S.146)): local size
control of the test of `H₀ : φ(θ(P)) ≥ c₀` (display (37)) that rejects when
`r_n(φ(θ̂_n) − c₀) < c`, for the interval outcome regression, without convexity.

Setting: the map `φ(b, ψ) = ψ(b)` on `F × ℓ^∞(B)` at `θ₀ = (b₀, ψ₀)`, `ψ₀` the criterion (7),
with derivative (15) (`intervalRegFullDeriv`); data laws `μ_n` (the paper's local laws
`P^n_{λ/√n}`) under which `r_n(θ̂_n − θ_n) ⇝ G₀ ∼ L` (Assumption 5 (ii)), with deterministic
`θ_n` satisfying `r_n(θ_n − θ₀) → θ'` (Assumption 5 (i)) and the null `φ(θ_n) ≥ c₀`. If
`Y_l ≤ Y_u` a.s. and `c` satisfies, for every `v ∈ F`,
`P(G_ψ(b₀) + G_b'E[Z(Y_l + (Y_u − Y_l)(1{b₀'Z > 0} + 1{Z ∈ A_v}))] ≤ c) ≤ α` with
`A_v = {z : b₀'z = 0, v'z > 0}` (`intervalRegLowerDeriv`), then
`limsup P_n(r_n(φ(θ̂_n) − c₀) < c) ≤ α`.

Comparison with the paper. The paper requires the bound for every `A ⊆ {z : z'b₀ = 0}`; the
half-space sets `A_v` are among them, so every `c⋆` of p. 397 satisfies the hypothesis here
(as far as the event `{· < c⋆}` versus `{· ≤ c}` goes, see below), and the hypothesis here is
weaker. The paper writes the probability with `< c⋆` and its proof (S.145) uses
`lim P_n(r_nφ(θ̂_n) < c⋆) = P(φ'(G₀ + θ') < c⋆)`, which weak convergence guarantees only when
`c⋆` is a continuity point of the limit law; with `≤ c` no continuity is needed (portmanteau
for the closed set `(−∞, c]`). If each `W_{A_v}(G₀)` has a law continuous at `c` (e.g. a
non-degenerate Gaussian), `P(W ≤ c) = P(W < c)` and the `< c` form suffices.
Neither Gaussianity, nor `r_n = √n`, nor i.i.d. data, nor `θ'` arising from a path is used.
`hcpt` (the law of `G₀ + θ'` is concentrated on compacts inside the tangent set) replaces the
paper's contiguity argument, as in `HadamardDirDiff.weakConv_local`. -/
theorem intervalRegression_limsup_lowerRejection_local_le (hle : ∀ᵐ ω ∂P, Yl ω ≤ Yu ω)
    {B : Set F} [MeasurableSpace (F × LInf B)] [BorelSpace (F × LInf B)]
    (hB : Bornology.IsBounded B) {b₀ : F} (hb₀ : b₀ ∈ B)
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → F × LInf B} (hθs : ∀ᶠ n in atTop, (θs n).1 ∈ B) {θ' : F × LInf B}
    (hθ' : θ'.2 ∈ evalContSubmodule (linfEval ℝ B) B b₀)
    (hlim : Tendsto (fun n => r n • (θs n - (b₀, intervalRegCritLInf P Z Yl Yu B hB hw)))
      atTop (𝓝 θ'))
    {θh : ∀ n, Ωn n → F × LInf B} (hθh : ∀ n ω, (θh n ω).1 ∈ B) {L : Measure (F × LInf B)}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧
      K ⊆ ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
        Set (F × LInf B)) ∧ L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {c₀ : ℝ} (hnull : ∀ᶠ n in atTop, c₀ ≤ linfEval ℝ B (θs n).1 (θs n).2) (c : ℝ)
    {α : ℝ≥0∞} (hc : ∀ v : F, L {h | intervalRegLowerDeriv P Z Yl Yu B b₀ v h ≤ c} ≤ α) :
    limsup (fun n => μ n {ω | r n * (linfEval ℝ B (θh n ω).1 (θh n ω).2 - c₀) < c}) atTop ≤
      α := by
  have hdd := hadamardDirDiff_intervalRegression hZ hYl hYu hw hB hb₀
  have hmem : θ' ∈ ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
      Set (F × LInf B)) := ⟨Submodule.mem_top, hθ'⟩
  refine le_trans ?_ (hc θ'.1)
  exact HadamardDirDiff.limsup_lowerRejection_local_le (φ' := intervalRegFullDeriv P Z Yl Yu B b₀)
    hdd (continuous_intervalRegFullDeriv hZ hYl hYu hw B b₀) hr hθs hmem hlim hθh hconv hcpt
    hnull (ae_of_all _ fun h => intervalRegLowerDeriv_le_sub hZ hYl hYu hw hle b₀ h θ') c

/-- **The conservative critical value of (S.147)** (Fang and Santos (2019), Supplementary
Appendix p. 31): under the hypotheses of `intervalRegression_limsup_lowerRejection_local_le`,
any `c` with `P(G_ψ(b₀) + E[G_b'Z(Y_l + (Y_u − Y_l)1{b₀'Z > 0})] +
E[min{G_b'Z, 0}(Y_u − Y_l)1{b₀'Z = 0}] ≤ c) ≤ α` controls the local size at level `α`. -/
theorem intervalRegression_limsup_lowerRejection_local_le_of_min
    (hle : ∀ᵐ ω ∂P, Yl ω ≤ Yu ω)
    {B : Set F} [MeasurableSpace (F × LInf B)] [BorelSpace (F × LInf B)]
    (hB : Bornology.IsBounded B) {b₀ : F} (hb₀ : b₀ ∈ B)
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → F × LInf B} (hθs : ∀ᶠ n in atTop, (θs n).1 ∈ B) {θ' : F × LInf B}
    (hθ' : θ'.2 ∈ evalContSubmodule (linfEval ℝ B) B b₀)
    (hlim : Tendsto (fun n => r n • (θs n - (b₀, intervalRegCritLInf P Z Yl Yu B hB hw)))
      atTop (𝓝 θ'))
    {θh : ∀ n, Ωn n → F × LInf B} (hθh : ∀ n ω, (θh n ω).1 ∈ B) {L : Measure (F × LInf B)}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧
      K ⊆ ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
        Set (F × LInf B)) ∧ L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {c₀ : ℝ} (hnull : ∀ᶠ n in atTop, c₀ ≤ linfEval ℝ B (θs n).1 (θs n).2) (c : ℝ)
    {α : ℝ≥0∞} (hc : L {h | intervalRegMinDeriv P Z Yl Yu B b₀ h ≤ c} ≤ α) :
    limsup (fun n => μ n {ω | r n * (linfEval ℝ B (θh n ω).1 (θh n ω).2 - c₀) < c}) atTop ≤
      α :=
  intervalRegression_limsup_lowerRejection_local_le hZ hYl hYu hw hle hB hb₀ hr hθs hθ' hlim hθh
    hconv hcpt hnull c fun v => by
      refine le_trans (measure_mono ?_) hc
      intro h hh
      simp only [Set.mem_ofPred_eq] at hh ⊢
      exact (intervalRegMinDeriv_le_lowerDeriv hZ hYl hYu hw hle b₀ v h).trans hh

end IntervalRegressionCritical


section Example


/-- The functional `W_v` of (S.146) in the one-point design `Z = 1`, `Y_l = 1`, `Y_u = 2`,
`b₀ = 0`: `W_v(h) = h_ψ(0) + h_b(1 + 1{v > 0})`. -/
theorem intervalRegLowerDeriv_example (v : ℝ) (h : ℝ × LInf (Icc (-1 : ℝ) 1)) :
    intervalRegLowerDeriv (Measure.dirac ()) (fun _ : Unit => (1 : ℝ)) (fun _ => 1)
      (fun _ => 2) (Icc (-1 : ℝ) 1) 0 v h =
      linfEval ℝ (Icc (-1 : ℝ) 1) 0 h.2 + h.1 * (1 + if 0 < v then 1 else 0) := by
  unfold intervalRegLowerDeriv
  rw [integral_dirac]
  simp only [inner_zero_left, lt_irrefl, ite_false, ite_true, zero_add, one_mul]
  congr 1
  have e : ∀ x : ℝ, inner ℝ x (1 : ℝ) = x := fun x => by simp
  rw [e, e]
  norm_num

variable [MeasurableSpace (ℝ × LInf (Icc (-1 : ℝ) 1))] [BorelSpace (ℝ × LInf (Icc (-1 : ℝ) 1))]

/-- **Non-vacuity of `intervalRegression_limsup_lowerRejection_local_le`** (the critical value
`c⋆` of p. 397), in the one-point design `Z = 1`, `Y_l = 1`, `Y_u = 2`, `b₀ = 0`,
`B = [−1, 1]`, where `P(b₀'Z = 0) = 1`, `ψ₀(b) = b + max{b, 0}` and the derivative (15),
`h ↦ h_ψ(0) + h_b + max{h_b, 0}`, is not linear. Data `x ∼ N(0, 1)` for every `n`, `r_n = n + 1`,
`θ̂_n = θ₀ + r_n⁻¹ (c(x), 0)` with `c(x) = max{−1, min{x, 1}}`, local parameters `θ_n = θ₀`
(`θ' = 0`) and `c₀ = φ(θ₀) = 0`. For `−1 < c < 0` every hypothesis is discharged with
`α = N(0, 1)((−∞, c/2])`: the test that rejects `H₀ : φ(θ) ≥ 0` when `r_nφ(θ̂_n) < c` has
asymptotic size at most `Φ(c/2) < 1/2` (its actual rejection probability is `Φ(c)`). -/
theorem intervalRegression_limsup_lowerRejection_example {c : ℝ} (hc1 : -1 < c) (hc0 : c < 0) :
    let θ₀ : ℝ × LInf (Icc (-1 : ℝ) 1) := ((0 : ℝ), intervalRegCritLInf (Measure.dirac ())
      (fun _ : Unit => (1 : ℝ)) (fun _ => 1) (fun _ => 2) (Icc (-1) 1)
      (Metric.isBounded_Icc _ _) (integrable_const _))
    let X : ℝ → ℝ × LInf (Icc (-1 : ℝ) 1) := fun x => fstLineMap _ (max (-1) (min x 1))
    let θh : ℕ → ℝ → ℝ × LInf (Icc (-1 : ℝ) 1) := fun n x => θ₀ + ((n : ℝ) + 1)⁻¹ • X x
    limsup (fun n : ℕ => gaussianReal 0 1 {x | ((n : ℝ) + 1) *
      (linfEval ℝ (Icc (-1 : ℝ) 1) (θh n x).1 (θh n x).2 - 0) < c}) atTop ≤
      gaussianReal 0 1 (Iic (c / 2)) := by
  intro θ₀ X θh
  have hXc : Continuous X :=
    (fstLineMap _).continuous.comp (continuous_const.max (continuous_id.min continuous_const))
  have hclamp : ∀ x : ℝ, max (-1) (min x 1) ∈ Icc (-1 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hXK : ∀ x, X x ∈ fstLineMap (Icc (-1 : ℝ) 1) '' Icc (-1) 1 := fun x =>
    ⟨_, hclamp x, rfl⟩
  have hK : IsCompact (fstLineMap (Icc (-1 : ℝ) 1) '' Icc (-1) 1) :=
    isCompact_Icc.image (fstLineMap _).continuous
  have hconv : WeakConv (fun _ : ℕ => gaussianReal 0 1)
      (fun n x => ((n : ℝ) + 1) • (θh n x - θ₀)) atTop ((gaussianReal 0 1).map X) := by
    have : (fun (n : ℕ) (x : ℝ) => ((n : ℝ) + 1) • (θh n x - θ₀)) = fun _ => X := by
      funext n x
      simp only [θh]
      rw [add_sub_cancel_left, smul_inv_smul₀ (by positivity)]
    rw [this]
    exact weakConv_const_map hXc.measurable
  have h := intervalRegression_limsup_lowerRejection_local_le (P := Measure.dirac ())
    (Z := fun _ : Unit => (1 : ℝ)) (Yl := fun _ => 1) (Yu := fun _ => 2)
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (integrable_const _) (Eventually.of_forall fun _ => by norm_num)
    (Metric.isBounded_Icc _ _) (b₀ := 0) (by norm_num) (μ := fun _ : ℕ => gaussianReal 0 1)
    (r := fun n : ℕ => (n : ℝ) + 1)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    (θs := fun _ => θ₀) (Eventually.of_forall fun _ => by simp [θ₀]) (θ' := 0) (zero_mem _)
    (by simp only [θ₀, sub_self, smul_zero]; exact tendsto_const_nhds) (θh := θh) (fun n x => ?_)
    hconv
    (fun η hη => ⟨_, hK, ?_, ?_⟩) (c₀ := 0) (Eventually.of_forall fun _ => ?_) c
    (α := gaussianReal 0 1 (Iic (c / 2))) (fun v => ?_)
  · exact h
  · have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg' (α := ℝ)])
    have h0 : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨h1, h2⟩ := hclamp x
    simp only [θh, θ₀, X, Prod.fst_add, Prod.smul_fst, fstLineMap_apply, smul_eq_mul, zero_add]
    constructor <;> nlinarith
  · rintro _ ⟨x, -, rfl⟩
    exact SetLike.coe_subset_coe.2 (fstLineSubmodule_le 0) (mem_fstLineSubmodule.2 ⟨x, rfl⟩)
  · have e : (fun h : ℝ × LInf (Icc (-1 : ℝ) 1) => h + 0) = id := funext fun h => add_zero h
    rw [e, Measure.map_id, Measure.map_apply hXc.measurable hK.isClosed.measurableSet.compl,
      preimage_compl, preimage_eq_univ_iff.2 (range_subset_iff.2 hXK), compl_univ,
      measure_empty]
    exact zero_le
  · show (0 : ℝ) ≤ linfEval ℝ (Icc (-1 : ℝ) 1) θ₀.1 θ₀.2
    rw [linfEval_intervalRegCritLInf (Metric.isBounded_Icc _ _) (integrable_const _)
      (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)]
    simp [intervalRegCrit, intervalRegIntegrand]
  · have hW : {h : ℝ × LInf (Icc (-1 : ℝ) 1) | intervalRegLowerDeriv (Measure.dirac ())
        (fun _ : Unit => (1 : ℝ)) (fun _ => 1) (fun _ => 2) (Icc (-1 : ℝ) 1) 0 v h ≤ c} =
        {h | linfEval ℝ (Icc (-1 : ℝ) 1) 0 h.2 + h.1 * (1 + if 0 < v then 1 else 0) ≤ c} := by
      ext h; rw [mem_ofPred_eq, mem_ofPred_eq, intervalRegLowerDeriv_example]
    have hcl : IsClosed {h : ℝ × LInf (Icc (-1 : ℝ) 1) |
        linfEval ℝ (Icc (-1 : ℝ) 1) 0 h.2 + h.1 * (1 + if 0 < v then 1 else 0) ≤ c} :=
      isClosed_le (((linfEval ℝ (Icc (-1 : ℝ) 1) 0).continuous.comp continuous_snd).add
        (continuous_fst.mul continuous_const)) continuous_const
    rw [hW, Measure.map_apply hXc.measurable hcl.measurableSet]
    refine measure_mono fun x hx => ?_
    simp only [X, mem_preimage, mem_ofPred_eq, fstLineMap_apply, map_zero, zero_add] at hx
    show x ≤ c / 2
    have hmin : min x 1 ≤ max (-1) (min x 1) := le_max_right _ _
    split_ifs at hx with hv
    · by_contra hxc
      replace hxc := lt_of_not_ge hxc
      have : c / 2 < min x 1 := lt_min hxc (by linarith)
      linarith
    · by_contra hxc
      replace hxc := lt_of_not_ge hxc
      have : c / 2 < min x 1 := lt_min hxc (by linarith)
      linarith

omit [MeasurableSpace (ℝ × LInf (Icc (-1 : ℝ) 1))] [BorelSpace (ℝ × LInf (Icc (-1 : ℝ) 1))] in
/-- The functional `W` of (S.147) in the one-point design `Z = 1`, `Y_l = 1`, `Y_u = 2`,
`b₀ = 0`: `W(h) = h_ψ(0) + h_b + min{h_b, 0}`. -/
theorem intervalRegMinDeriv_example (h : ℝ × LInf (Icc (-1 : ℝ) 1)) :
    intervalRegMinDeriv (Measure.dirac ()) (fun _ : Unit => (1 : ℝ)) (fun _ => 1)
      (fun _ => 2) (Icc (-1 : ℝ) 1) 0 h =
      linfEval ℝ (Icc (-1 : ℝ) 1) 0 h.2 + (h.1 + min h.1 0) := by
  unfold intervalRegMinDeriv
  rw [integral_dirac]
  simp only [inner_zero_left, lt_irrefl, ite_false, ite_true]
  congr 1
  have e : inner ℝ h.1 (1 : ℝ) = h.1 := by simp
  rw [e]
  norm_num

/-- **Non-vacuity of `intervalRegression_limsup_lowerRejection_local_le_of_min`** (the
conservative critical value of (S.147)), in the design of
`intervalRegression_limsup_lowerRejection_example`: there `W(G₀) = c(x) + min{c(x), 0}`, and
for `c < 0` the event `{W(G₀) ≤ c}` is `{2c(x) ≤ c} = {x ≤ c/2}`, so every hypothesis is
discharged with `α = N(0, 1)((−∞, c/2])` for `−1 < c < 0`. -/
theorem intervalRegression_limsup_lowerRejection_of_min_example {c : ℝ} (hc1 : -1 < c)
    (hc0 : c < 0) :
    let θ₀ : ℝ × LInf (Icc (-1 : ℝ) 1) := ((0 : ℝ), intervalRegCritLInf (Measure.dirac ())
      (fun _ : Unit => (1 : ℝ)) (fun _ => 1) (fun _ => 2) (Icc (-1) 1)
      (Metric.isBounded_Icc _ _) (integrable_const _))
    let X : ℝ → ℝ × LInf (Icc (-1 : ℝ) 1) := fun x => fstLineMap _ (max (-1) (min x 1))
    let θh : ℕ → ℝ → ℝ × LInf (Icc (-1 : ℝ) 1) := fun n x => θ₀ + ((n : ℝ) + 1)⁻¹ • X x
    limsup (fun n : ℕ => gaussianReal 0 1 {x | ((n : ℝ) + 1) *
      (linfEval ℝ (Icc (-1 : ℝ) 1) (θh n x).1 (θh n x).2 - 0) < c}) atTop ≤
      gaussianReal 0 1 (Iic (c / 2)) := by
  intro θ₀ X θh
  have hXc : Continuous X :=
    (fstLineMap _).continuous.comp (continuous_const.max (continuous_id.min continuous_const))
  have hclamp : ∀ x : ℝ, max (-1) (min x 1) ∈ Icc (-1 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hXK : ∀ x, X x ∈ fstLineMap (Icc (-1 : ℝ) 1) '' Icc (-1) 1 := fun x =>
    ⟨_, hclamp x, rfl⟩
  have hK : IsCompact (fstLineMap (Icc (-1 : ℝ) 1) '' Icc (-1) 1) :=
    isCompact_Icc.image (fstLineMap _).continuous
  have hconv : WeakConv (fun _ : ℕ => gaussianReal 0 1)
      (fun n x => ((n : ℝ) + 1) • (θh n x - θ₀)) atTop ((gaussianReal 0 1).map X) := by
    have : (fun (n : ℕ) (x : ℝ) => ((n : ℝ) + 1) • (θh n x - θ₀)) = fun _ => X := by
      funext n x
      simp only [θh]
      rw [add_sub_cancel_left, smul_inv_smul₀ (by positivity)]
    rw [this]
    exact weakConv_const_map hXc.measurable
  have h := intervalRegression_limsup_lowerRejection_local_le_of_min (P := Measure.dirac ())
    (Z := fun _ : Unit => (1 : ℝ)) (Yl := fun _ => 1) (Yu := fun _ => 2)
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (integrable_const _) (Eventually.of_forall fun _ => by norm_num)
    (Metric.isBounded_Icc _ _) (b₀ := 0) (by norm_num) (μ := fun _ : ℕ => gaussianReal 0 1)
    (r := fun n : ℕ => (n : ℝ) + 1)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    (θs := fun _ => θ₀) (Eventually.of_forall fun _ => by simp [θ₀]) (θ' := 0) (zero_mem _)
    (by simp only [θ₀, sub_self, smul_zero]; exact tendsto_const_nhds) (θh := θh) (fun n x => ?_)
    hconv
    (fun η hη => ⟨_, hK, ?_, ?_⟩) (c₀ := 0) (Eventually.of_forall fun _ => ?_) c
    (α := gaussianReal 0 1 (Iic (c / 2))) ?_
  · exact h
  · have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg' (α := ℝ)])
    have h0 : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨h1, h2⟩ := hclamp x
    simp only [θh, θ₀, X, Prod.fst_add, Prod.smul_fst, fstLineMap_apply, smul_eq_mul, zero_add]
    constructor <;> nlinarith
  · rintro _ ⟨x, -, rfl⟩
    exact SetLike.coe_subset_coe.2 (fstLineSubmodule_le 0) (mem_fstLineSubmodule.2 ⟨x, rfl⟩)
  · have e : (fun h : ℝ × LInf (Icc (-1 : ℝ) 1) => h + 0) = id := funext fun h => add_zero h
    rw [e, Measure.map_id, Measure.map_apply hXc.measurable hK.isClosed.measurableSet.compl,
      preimage_compl, preimage_eq_univ_iff.2 (range_subset_iff.2 hXK), compl_univ,
      measure_empty]
    exact zero_le
  · show (0 : ℝ) ≤ linfEval ℝ (Icc (-1 : ℝ) 1) θ₀.1 θ₀.2
    rw [linfEval_intervalRegCritLInf (Metric.isBounded_Icc _ _) (integrable_const _)
      (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)]
    simp [intervalRegCrit, intervalRegIntegrand]
  · have hW : {h : ℝ × LInf (Icc (-1 : ℝ) 1) | intervalRegMinDeriv (Measure.dirac ())
        (fun _ : Unit => (1 : ℝ)) (fun _ => 1) (fun _ => 2) (Icc (-1 : ℝ) 1) 0 h ≤ c} =
        {h | linfEval ℝ (Icc (-1 : ℝ) 1) 0 h.2 + (h.1 + min h.1 0) ≤ c} := by
      ext h; rw [mem_ofPred_eq, mem_ofPred_eq, intervalRegMinDeriv_example]
    have hcl : IsClosed {h : ℝ × LInf (Icc (-1 : ℝ) 1) |
        linfEval ℝ (Icc (-1 : ℝ) 1) 0 h.2 + (h.1 + min h.1 0) ≤ c} :=
      isClosed_le (((linfEval ℝ (Icc (-1 : ℝ) 1) 0).continuous.comp continuous_snd).add
        (continuous_fst.add (continuous_fst.min continuous_const))) continuous_const
    rw [hW, Measure.map_apply hXc.measurable hcl.measurableSet]
    refine measure_mono fun x hx => ?_
    simp only [X, mem_preimage, mem_ofPred_eq, fstLineMap_apply, map_zero, zero_add] at hx
    show x ≤ c / 2
    have hmin : min x 1 ≤ max (-1) (min x 1) := le_max_right _ _
    by_contra hxc
    replace hxc := lt_of_not_ge hxc
    have h1 : c / 2 < min x 1 := lt_min hxc (by linarith)
    have h2 : c / 2 < max (-1) (min x 1) := h1.trans_le hmin
    have h3 : c / 2 < min (max (-1) (min x 1)) 0 := lt_min h2 (by linarith)
    linarith

end Example

end EmpiricalProcess
