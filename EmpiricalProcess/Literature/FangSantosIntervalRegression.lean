/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantos
import EmpiricalProcess.Statistics.ZEstimatorMap

/-!
# Fang and Santos (2019), Example 2.2: interval outcome regression

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Example 2.2 (p. 382, displays (5)–(7)) and its continuations
(pp. 385–386, displays (15)–(16); p. 392, display (27)).

## Setting

In the best linear prediction model `Y = Z'β₀ + ε` with `Y` observed only through bounds
`Y_l ≤ Y ≤ Y_u`, the largest value of `p'β` over the identified set equals `ψ₀(b₀)` (display (6),
after Bontemps et al. (2012)), where `b₀ = (E[ZZ'])⁻¹ p` and

  `ψ₀(b) = E[b'Z Y_l + max{b'Z, 0}(Y_u − Y_l)]`   (display (7)).

With `B` a compact set containing `b₀` in its interior, the paper writes the parameter as
`φ(θ₀)` for `θ₀ = (b₀, ψ₀) ∈ ℝ^{d_z} × ℓ^∞(B)` and `φ(b, ψ) = ψ(b)`. It states (p. 385) that `φ`
is Hadamard directionally differentiable at `θ₀` tangentially to `ℝ^{d_z} × C(B)` with
derivative (15),

  `φ'(h) = h_ψ(b₀) + E[h_b'Z(Y_l + (Y_u − Y_l)1{b₀'Z > 0})]`
  `        + E[max{h_b'Z, 0}(Y_u − Y_l)1{b₀'Z = 0}]`,

and (p. 385; p. 392, display (27)) that `φ` is (fully) Hadamard differentiable at `θ₀` iff
`P(b₀'Z = 0) = 0`.

## Main declarations

* `hadamardDirDiff_linfEval_prod` — the evaluation map `(b, ψ) ↦ ψ(b)` on `E × ℓ^∞(B)` is
  Hadamard directionally differentiable at `(b₀, ψ₀)` tangentially to `D₀ × {h_ψ continuous at
  b₀}` whenever `ψ₀` (as a function on `B`) is, at `b₀` tangentially to `D₀`; the derivative is
  `h ↦ h_ψ(b₀) + ψ₀'(h_b)`. This is the general mechanism behind (15).
* `intervalRegCrit`, `intervalRegDeriv` — the criterion (7) and the second part of (15), written
  with the derivative (12) of `max{·, 0}`: `maxZeroDeriv c x = x` if `c > 0`, `max{x, 0}` if
  `c = 0`, `0` if `c < 0` (`maxZeroDeriv_eq_indicator` gives the indicator form of (15)).
* `hadamardDirDiff_intervalRegCrit` — `ψ₀` is Hadamard directionally differentiable at every
  `b₀` tangentially to the whole space, with derivative `intervalRegDeriv`.
* `hadamardDirDiff_intervalRegression` — display (15): `φ` is Hadamard directionally
  differentiable at `(b₀, ψ₀)`.
* `isLinearOn_intervalRegDeriv`, `ae_of_isLinearOn_intervalRegDeriv`,
  `hadamardDiff_intervalRegression_iff` — the corrected form of (27): when `Y_l ≤ Y_u` a.s. and
  `b₀` is interior to `B`, `φ` is Hadamard differentiable at `θ₀` iff
  `P(b₀'Z = 0, Z ≠ 0, Y_u ≠ Y_l) = 0`.
* `intervalRegression_example` — non-vacuity in a degenerate case (`b₀ = 0`, one-point law):
  the derivative is nonlinear and `φ` is not Hadamard differentiable.
  `intervalRegression_example_kink` — the same conclusion in a non-degenerate design:
  `Z = (1, X)`, `X` uniform on `{−1, 0, 1}`, `b₀ = (0, 1)`.
  `intervalRegression_example_atom` — witness for the correction of (27): `P(b₀'Z = 0) = 1/2`,
  yet `φ` is Hadamard differentiable.
* `HadamardDirDiff.eq_of_eventually` — uniqueness of the directional derivative along
  admissible directions.

## Generality and deviations

* `ℝ^{d_z}` is any real inner product space `F` (finite-dimensional only for the "only if" of
  (27)); `b₀` is any point of `B` (the paper's `b₀ = (E[ZZ'])⁻¹ p` plays no role in the
  differentiability), and `B` need only be bounded; `b₀ ∈ interior B` is used only in the
  converse direction of (27). The law is any measure `P` on any measurable space (`P` need not be
  a probability measure), under the moment condition `E[‖Z‖(|Y_l| + |Y_u − Y_l|)] < ∞` and
  a.e. strong measurability of `Z`, `Y_l`, `Y_u`; `Y_l ≤ Y_u` is not needed for (15).
* The tangent set is `F × {h_ψ ∈ ℓ^∞(B) : h_ψ continuous at b₀}`, which contains the paper's
  `ℝ^{d_z} × C(B)`.
* **Display (27).** The paper's condition `P(b₀'Z = 0) = 0` is sufficient but not necessary in
  general: if `P(b₀'Z = 0) > 0` but almost surely on `{b₀'Z = 0}` either `Z = 0` or
  `Y_u = Y_l`, the derivative is still linear (`intervalRegression_example_atom`).
  The exact condition (given `Y_l ≤ Y_u` a.s.) is `P(b₀'Z = 0, Z ≠ 0, Y_u ≠ Y_l) = 0`; it reduces
  to (27) when `Z ≠ 0` and `Y_l < Y_u` almost surely.
* The limit (16) and the bootstrap consequence of (27) (p. 392, corrected) are in
  `Literature/FangSantosOpen.lean` (`intervalRegression_deltaMethod`,
  `intervalRegression_standardBootstrap_iff`), with the weak convergence of `√n(θ̂_n − θ₀)` in
  `ℝ^{d_z} × ℓ^∞(B)` (p. 385) as a hypothesis. The analytic derivative estimator (28) is in
  `Literature/FangSantosDerivEstimator.lean`, the critical values of p. 397 in
  `Literature/FangSantosCritical.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open ZEstimator (linfEval evalContSubmodule linfEval_apply_of_mem norm_linfEval_le
  mem_evalContSubmodule_linfEval_iff)

section Evaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a Hadamard directionally differentiable map is unique at the directions
`h ∈ D₀` along which `θ + t h ∈ D_φ` for all small `t > 0`. -/
theorem HadamardDirDiff.eq_of_eventually {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : X → Y} {Dφ : Set X}
    {θ : X} {D₀ : Set X} {φ₁ φ₂ : X → Y} (h₁ : HadamardDirDiff φ Dφ θ D₀ φ₁)
    (h₂ : HadamardDirDiff φ Dφ θ D₀ φ₂) {x : X} (hx : x ∈ D₀)
    (hdom : ∀ᶠ t in 𝓝[>] (0 : ℝ), θ + t • x ∈ Dφ) : φ₁ x = φ₂ x := by
  have hs0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hspos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hw : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hs0, Eventually.of_forall hspos⟩
  exact tendsto_nhds_unique
    (h₁.tendsto_of_eventually hx (Eventually.of_forall hspos) hs0 tendsto_const_nhds
      (hw.eventually hdom))
    (h₂.tendsto_of_eventually hx (Eventually.of_forall hspos) hs0 tendsto_const_nhds
      (hw.eventually hdom))

/-- **The evaluation map is Hadamard directionally differentiable** (the mechanism behind
display (15) of Fang and Santos (2019), p. 385). Let `B ⊆ E`, `b₀ ∈ B`, and `ψ₀ ∈ ℓ^∞(B)` agree
on `B` with `f₀ : E → ℝ`, which is Hadamard directionally differentiable at `b₀` (domain `B`)
tangentially to `D₀` with derivative `f₀'`. Then `φ(b, ψ) = ψ(b)` (domain `{b ∈ B}`) is Hadamard
directionally differentiable at `(b₀, ψ₀)` tangentially to `D₀ × {h_ψ continuous at b₀ within
B}`, with derivative `h ↦ h_ψ(b₀) + f₀'(h_b)`. -/
theorem hadamardDirDiff_linfEval_prod {B : Set E} {b₀ : E} (hb₀ : b₀ ∈ B) {ψ₀ : LInf B}
    {f₀ f₀' : E → ℝ} (hψ : ∀ b (hb : b ∈ B), ψ₀ ⟨b, hb⟩ = f₀ b) {D₀ : Set E}
    (hf : HadamardDirDiff f₀ B b₀ D₀ f₀') :
    HadamardDirDiff (fun θ : E × LInf B => linfEval ℝ B θ.1 θ.2) {θ | θ.1 ∈ B} (b₀, ψ₀)
      (D₀ ×ˢ (evalContSubmodule (linfEval ℝ B) B b₀ : Set (LInf B)))
      (fun h => linfEval ℝ B b₀ h.2 + f₀' h.1) where
  continuousOn := by
    refine ((linfEval ℝ B b₀).continuous.comp continuous_snd).continuousOn.add ?_
    exact hf.continuousOn.comp continuous_fst.continuousOn fun h hh => hh.1
  tendsto := by
    intro t h h₀ hh₀ ht ht0 hh hdom
    have hb : ∀ n, b₀ + t n • (h n).1 ∈ B := fun n => hdom n
    have h1 : Tendsto (fun n => (h n).1) atTop (𝓝 h₀.1) := (continuous_fst.tendsto _).comp hh
    have h2 : Tendsto (fun n => (h n).2) atTop (𝓝 h₀.2) := (continuous_snd.tendsto _).comp hh
    have hA := hf.tendsto t (fun n => (h n).1) h₀.1 hh₀.1 ht ht0 h1 hb
    have hbn : Tendsto (fun n => b₀ + t n • (h n).1) atTop (𝓝[B] b₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hb⟩
      have : Tendsto (fun n => t n • (h n).1) atTop (𝓝 0) := by simpa using ht0.smul h1
      simpa using tendsto_const_nhds.add this
    have hC : Tendsto (fun n => linfEval ℝ B (b₀ + t n • (h n).1) h₀.2) atTop
        (𝓝 (linfEval ℝ B b₀ h₀.2)) :=
      (show ContinuousWithinAt (fun θ => linfEval ℝ B θ h₀.2) B b₀ from hh₀.2).tendsto.comp hbn
    have hD : Tendsto (fun n => linfEval ℝ B (b₀ + t n • (h n).1) ((h n).2 - h₀.2)) atTop
        (𝓝 0) := by
      have hn : Tendsto (fun n => ‖(h n).2 - h₀.2‖) atTop (𝓝 0) := by
        simpa using (h2.sub_const h₀.2).norm
      refine squeeze_zero_norm (fun n => ?_) hn
      refine ((linfEval ℝ B _).le_opNorm _).trans ?_
      simpa using mul_le_mul_of_nonneg_right (norm_linfEval_le B (b₀ + t n • (h n).1))
        (norm_nonneg ((h n).2 - h₀.2))
    have key := (hD.add hC).add hA
    rw [zero_add] at key
    refine key.congr fun n => ?_
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul,
      map_sub, smul_eq_mul]
    rw [linfEval_apply_of_mem (hb n) ψ₀, linfEval_apply_of_mem hb₀ ψ₀, hψ, hψ]
    field_simp [(ht n).ne']
    ring

end Evaluation

section Criterion

variable {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- The integrand of the criterion (7) of Fang and Santos (2019, p. 382):
`b'Z Y_l + max{b'Z, 0}(Y_u − Y_l)`. -/
def intervalRegIntegrand (Z : Ω → F) (Yl Yu : Ω → ℝ) (b : F) (ω : Ω) : ℝ :=
  inner ℝ b (Z ω) * Yl ω + max (inner ℝ b (Z ω)) 0 * (Yu ω - Yl ω)

/-- The criterion (7) of Fang and Santos (2019, p. 382):
`ψ₀(b) = E[b'Z Y_l + max{b'Z, 0}(Y_u − Y_l)]`. -/
noncomputable def intervalRegCrit (P : Measure Ω) (Z : Ω → F) (Yl Yu : Ω → ℝ) (b : F) : ℝ :=
  ∫ ω, intervalRegIntegrand Z Yl Yu b ω ∂P

/-- The integrand of the derivative of the criterion (7) at `b₀` in direction `h` (the second
and third terms of (15), Fang and Santos (2019), p. 385). -/
noncomputable def intervalRegDerivIntegrand (Z : Ω → F) (Yl Yu : Ω → ℝ) (b₀ h : F) (ω : Ω) :
    ℝ :=
  inner ℝ h (Z ω) * Yl ω + maxZeroDeriv (inner ℝ b₀ (Z ω)) (inner ℝ h (Z ω)) * (Yu ω - Yl ω)

/-- The derivative of the criterion (7) at `b₀` (Fang and Santos (2019), display (15), p. 385,
without the `h_ψ(b₀)` term): `E[h'Z Y_l + maxZeroDeriv(b₀'Z)(h'Z)(Y_u − Y_l)]`, which equals
`E[h'Z(Y_l + (Y_u − Y_l)1{b₀'Z > 0})] + E[max{h'Z, 0}(Y_u − Y_l)1{b₀'Z = 0}]`
(`maxZeroDeriv_eq_indicator`). -/
noncomputable def intervalRegDeriv (P : Measure Ω) (Z : Ω → F) (Yl Yu : Ω → ℝ) (b₀ h : F) :
    ℝ :=
  ∫ ω, intervalRegDerivIntegrand Z Yl Yu b₀ h ω ∂P

/-- The indicator form of the derivative (12) used in (15): `maxZeroDeriv c x =
x 1{c > 0} + max{x, 0} 1{c = 0}`. -/
theorem maxZeroDeriv_eq_indicator (c x : ℝ) :
    maxZeroDeriv c x = x * (if 0 < c then 1 else 0) + max x 0 * (if c = 0 then 1 else 0) := by
  unfold maxZeroDeriv
  split_ifs <;> simp_all

theorem continuous_maxZeroDeriv (c : ℝ) : Continuous (maxZeroDeriv c) := by
  unfold maxZeroDeriv
  split_ifs
  · exact continuous_id
  · exact continuous_id.max continuous_const
  · exact continuous_const

theorem abs_maxZeroDeriv_le (c x : ℝ) : |maxZeroDeriv c x| ≤ |x| := by
  unfold maxZeroDeriv
  split_ifs
  · exact le_rfl
  · rcases le_total x 0 with h | h
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg x
    · rw [max_eq_left h]
  · rw [abs_zero]; exact abs_nonneg x

/-- `maxZeroDeriv c x + maxZeroDeriv c (−x)` is `|x|` at the kink `c = 0` and `0` elsewhere. -/
theorem maxZeroDeriv_add_neg (c x : ℝ) :
    maxZeroDeriv c x + maxZeroDeriv c (-x) = if c = 0 then |x| else 0 := by
  unfold maxZeroDeriv
  split_ifs <;> simp_all

/-- The envelope `‖Z‖(|Y_l| + |Y_u − Y_l|)` that dominates all integrands, per unit of `‖b‖`. -/
def intervalRegEnvelope (Z : Ω → F) (Yl Yu : Ω → ℝ) (ω : Ω) : ℝ :=
  ‖Z ω‖ * (|Yl ω| + |Yu ω - Yl ω|)

variable {P : Measure Ω} {Z : Ω → F} {Yl Yu : Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem abs_intervalRegIntegrand_le (b : F) (ω : Ω) :
    |intervalRegIntegrand Z Yl Yu b ω| ≤ ‖b‖ * intervalRegEnvelope Z Yl Yu ω := by
  unfold intervalRegIntegrand intervalRegEnvelope
  have hi := abs_real_inner_le_norm b (Z ω)
  have hm : |max (inner ℝ b (Z ω)) 0| ≤ |inner ℝ b (Z ω)| := by
    rcases le_total (inner ℝ b (Z ω)) 0 with h | h
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left h]
  calc _ ≤ |inner ℝ b (Z ω)| * |Yl ω| + |max (inner ℝ b (Z ω)) 0| * |Yu ω - Yl ω| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (‖b‖ * ‖Z ω‖) * |Yl ω| + (‖b‖ * ‖Z ω‖) * |Yu ω - Yl ω| := by
        gcongr
        exact hm.trans hi
    _ = _ := by ring

omit [MeasurableSpace Ω] in
theorem abs_intervalRegDerivIntegrand_le (b₀ h : F) (ω : Ω) :
    |intervalRegDerivIntegrand Z Yl Yu b₀ h ω| ≤ ‖h‖ * intervalRegEnvelope Z Yl Yu ω := by
  unfold intervalRegDerivIntegrand intervalRegEnvelope
  have hi := abs_real_inner_le_norm h (Z ω)
  calc _ ≤ |inner ℝ h (Z ω)| * |Yl ω| +
        |maxZeroDeriv (inner ℝ b₀ (Z ω)) (inner ℝ h (Z ω))| * |Yu ω - Yl ω| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (‖h‖ * ‖Z ω‖) * |Yl ω| + (‖h‖ * ‖Z ω‖) * |Yu ω - Yl ω| := by
        gcongr
        exact (abs_maxZeroDeriv_le _ _).trans hi
    _ = _ := by ring

omit [MeasurableSpace Ω] in
/-- The difference quotient of the integrand of (7), split into its linear and kinked parts. -/
theorem intervalRegIntegrand_quotient (b₀ h : F) {t : ℝ} (ht : t ≠ 0) (ω : Ω) :
    t⁻¹ * (intervalRegIntegrand Z Yl Yu (b₀ + t • h) ω - intervalRegIntegrand Z Yl Yu b₀ ω) =
      inner ℝ h (Z ω) * Yl ω + t⁻¹ * (max (inner ℝ b₀ (Z ω) + t * inner ℝ h (Z ω)) 0 -
        max (inner ℝ b₀ (Z ω)) 0) * (Yu ω - Yl ω) := by
  unfold intervalRegIntegrand
  rw [inner_add_left, real_inner_smul_left]
  field_simp
  ring

omit [MeasurableSpace Ω] in
theorem abs_intervalRegIntegrand_quotient_le (b₀ h : F) {t : ℝ} (ht : 0 < t) (ω : Ω) :
    |t⁻¹ * (intervalRegIntegrand Z Yl Yu (b₀ + t • h) ω - intervalRegIntegrand Z Yl Yu b₀ ω)| ≤
      ‖h‖ * intervalRegEnvelope Z Yl Yu ω := by
  rw [intervalRegIntegrand_quotient b₀ h ht.ne']
  unfold intervalRegEnvelope
  set c := inner ℝ b₀ (Z ω)
  set x := inner ℝ h (Z ω)
  have hi : |x| ≤ ‖h‖ * ‖Z ω‖ := abs_real_inner_le_norm h (Z ω)
  have hq : |t⁻¹ * (max (c + t * x) 0 - max c 0)| ≤ |x| := by
    rw [abs_mul, abs_inv, abs_of_pos ht]
    have := abs_max_sub_max_le_abs (c + t * x) c 0
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ht] at this
    rw [inv_mul_le_iff₀ ht]
    exact this
  calc _ ≤ |x| * |Yl ω| + |t⁻¹ * (max (c + t * x) 0 - max c 0)| * |Yu ω - Yl ω| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (‖h‖ * ‖Z ω‖) * |Yl ω| + (‖h‖ * ‖Z ω‖) * |Yu ω - Yl ω| := by
        gcongr
        exact hq.trans hi
    _ = _ := by ring

omit [MeasurableSpace Ω] in
/-- The derivative integrand is the pointwise limit of difference quotients of the integrand
of (7) (Example 2.1 at `c = b₀'Z`). -/
theorem tendsto_intervalRegIntegrand_quotient (b₀ : F) {t : ℕ → ℝ} (htpos : ∀ n, 0 < t n)
    (ht0 : Tendsto t atTop (𝓝 0)) {h : ℕ → F} {h₀ : F} (hh : Tendsto h atTop (𝓝 h₀))
    (ω : Ω) :
    Tendsto (fun n => (t n)⁻¹ * (intervalRegIntegrand Z Yl Yu (b₀ + t n • h n) ω -
      intervalRegIntegrand Z Yl Yu b₀ ω)) atTop
      (𝓝 (intervalRegDerivIntegrand Z Yl Yu b₀ h₀ ω)) := by
  simp only [intervalRegIntegrand_quotient b₀ _ (htpos _).ne']
  have hx : Tendsto (fun n => inner ℝ (h n) (Z ω)) atTop (𝓝 (inner ℝ h₀ (Z ω))) :=
    ((continuous_id.inner continuous_const).tendsto h₀).comp hh
  have hk := (hadamardDirDiff_max_zero (inner ℝ b₀ (Z ω))).tendsto t
    (fun n => inner ℝ (h n) (Z ω)) (inner ℝ h₀ (Z ω)) trivial htpos ht0 hx (fun _ => trivial)
  simp only [smul_eq_mul] at hk
  exact (hx.mul_const _).add (hk.mul_const _)

variable (hZ : AEStronglyMeasurable Z P) (hYl : AEStronglyMeasurable Yl P)
  (hYu : AEStronglyMeasurable Yu P)
include hZ hYl hYu

theorem aestronglyMeasurable_intervalRegIntegrand (b : F) :
    AEStronglyMeasurable (intervalRegIntegrand Z Yl Yu b) P := by
  have hi : AEStronglyMeasurable (fun ω => inner ℝ b (Z ω)) P :=
    AEStronglyMeasurable.inner aestronglyMeasurable_const hZ
  have hmax : AEStronglyMeasurable (fun ω => max (inner ℝ b (Z ω)) 0) P :=
    (hi.aemeasurable.max aemeasurable_const).aestronglyMeasurable
  exact (hi.mul hYl).add (hmax.mul (hYu.sub hYl))

theorem aestronglyMeasurable_intervalRegDerivIntegrand (b₀ h : F) :
    AEStronglyMeasurable (intervalRegDerivIntegrand Z Yl Yu b₀ h) P := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) ω =>
    (1 / ((n : ℝ) + 1))⁻¹ * (intervalRegIntegrand Z Yl Yu (b₀ + (1 / ((n : ℝ) + 1)) • h) ω -
      intervalRegIntegrand Z Yl Yu b₀ ω)) (fun n => ?_) (Eventually.of_forall fun ω => ?_)
  · exact aestronglyMeasurable_const.mul
      ((aestronglyMeasurable_intervalRegIntegrand hZ hYl hYu _).sub
        (aestronglyMeasurable_intervalRegIntegrand hZ hYl hYu _))
  · exact tendsto_intervalRegIntegrand_quotient b₀ hpos
      tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds ω

variable (hw : Integrable (intervalRegEnvelope Z Yl Yu) P)
include hw

theorem integrable_intervalRegIntegrand (b : F) :
    Integrable (intervalRegIntegrand Z Yl Yu b) P :=
  Integrable.mono' (hw.const_mul ‖b‖) (aestronglyMeasurable_intervalRegIntegrand hZ hYl hYu b)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact abs_intervalRegIntegrand_le b ω)

theorem integrable_intervalRegDerivIntegrand (b₀ h : F) :
    Integrable (intervalRegDerivIntegrand Z Yl Yu b₀ h) P :=
  Integrable.mono' (hw.const_mul ‖h‖)
    (aestronglyMeasurable_intervalRegDerivIntegrand hZ hYl hYu b₀ h)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact abs_intervalRegDerivIntegrand_le b₀ h ω)

/-- **Example 2.2 (cont.)** (Fang and Santos (2019), p. 385, the `h_b` part of display (15)):
the criterion `ψ₀(b) = E[b'Z Y_l + max{b'Z, 0}(Y_u − Y_l)]` of (7) is Hadamard directionally
differentiable at every `b₀` tangentially to the whole space, with derivative
`h ↦ E[h'Z Y_l + maxZeroDeriv(b₀'Z)(h'Z)(Y_u − Y_l)]` (`intervalRegDeriv`). Hypotheses: `Z`,
`Y_l`, `Y_u` a.e. strongly measurable and `E[‖Z‖(|Y_l| + |Y_u − Y_l|)] < ∞`. -/
theorem hadamardDirDiff_intervalRegCrit (b₀ : F) :
    HadamardDirDiff (intervalRegCrit P Z Yl Yu) univ b₀ univ (intervalRegDeriv P Z Yl Yu b₀) where
  continuousOn := by
    refine (continuous_iff_seqContinuous.2 fun {h} {h₀} hh => ?_).continuousOn
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto h hh)
    refine tendsto_integral_of_dominated_convergence (fun ω => C * intervalRegEnvelope Z Yl Yu ω)
      (fun n => aestronglyMeasurable_intervalRegDerivIntegrand hZ hYl hYu b₀ (h n))
      (hw.const_mul C) (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => ?_)
    · rw [Real.norm_eq_abs]
      refine (abs_intervalRegDerivIntegrand_le b₀ (h n) ω).trans ?_
      have : 0 ≤ intervalRegEnvelope Z Yl Yu ω := by
        unfold intervalRegEnvelope; positivity
      exact mul_le_mul_of_nonneg_right (hC _ (mem_range_self n)) this
    · have hx : Tendsto (fun n => inner ℝ (h n) (Z ω)) atTop (𝓝 (inner ℝ h₀ (Z ω))) :=
        ((continuous_id.inner continuous_const).tendsto h₀).comp hh
      exact (hx.mul_const _).add
        ((((continuous_maxZeroDeriv _).tendsto _).comp hx).mul_const _)
  tendsto := by
    intro t h h₀ _ htpos ht0 hh _
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto h hh)
    have heq : ∀ n, (t n)⁻¹ • (intervalRegCrit P Z Yl Yu (b₀ + t n • h n) -
        intervalRegCrit P Z Yl Yu b₀) = ∫ ω, (t n)⁻¹ *
          (intervalRegIntegrand Z Yl Yu (b₀ + t n • h n) ω -
            intervalRegIntegrand Z Yl Yu b₀ ω) ∂P := by
      intro n
      rw [smul_eq_mul, integral_const_mul, integral_sub
        (integrable_intervalRegIntegrand hZ hYl hYu hw _)
        (integrable_intervalRegIntegrand hZ hYl hYu hw _)]
      rfl
    simp only [heq]
    refine tendsto_integral_of_dominated_convergence (fun ω => C * intervalRegEnvelope Z Yl Yu ω)
      (fun n => aestronglyMeasurable_const.mul
        ((aestronglyMeasurable_intervalRegIntegrand hZ hYl hYu _).sub
          (aestronglyMeasurable_intervalRegIntegrand hZ hYl hYu _)))
      (hw.const_mul C) (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => tendsto_intervalRegIntegrand_quotient b₀ htpos
        ht0 hh ω)
    rw [Real.norm_eq_abs]
    refine (abs_intervalRegIntegrand_quotient_le b₀ (h n) (htpos n) ω).trans ?_
    have : 0 ≤ intervalRegEnvelope Z Yl Yu ω := by
      unfold intervalRegEnvelope; positivity
    exact mul_le_mul_of_nonneg_right (hC _ (mem_range_self n)) this

/-- **Linearity of the derivative under the corrected (27)** (Fang and Santos (2019), p. 385):
if almost surely `b₀'Z = 0` implies `Z = 0` or `Y_u = Y_l`, then the derivative of (7) at `b₀`
is linear. In particular this holds under the paper's condition (27), `P(b₀'Z = 0) = 0`. -/
theorem isLinearOn_intervalRegDeriv {b₀ : F}
    (hcond : ∀ᵐ ω ∂P, inner ℝ b₀ (Z ω) = 0 → Z ω = 0 ∨ Yu ω = Yl ω) :
    IsLinearOn (intervalRegDeriv P Z Yl Yu b₀) univ := by
  have hlin : ∀ᵐ ω ∂P, ∀ x y : F, ∀ c : ℝ,
      intervalRegDerivIntegrand Z Yl Yu b₀ (x + y) ω =
        intervalRegDerivIntegrand Z Yl Yu b₀ x ω + intervalRegDerivIntegrand Z Yl Yu b₀ y ω ∧
      intervalRegDerivIntegrand Z Yl Yu b₀ (c • x) ω =
        c * intervalRegDerivIntegrand Z Yl Yu b₀ x ω := by
    filter_upwards [hcond] with ω hω x y c
    unfold intervalRegDerivIntegrand
    simp only [inner_add_left, real_inner_smul_left]
    by_cases hc : inner ℝ b₀ (Z ω) = 0
    · rcases hω hc with hZ0 | hY
      · simp [hZ0, maxZeroDeriv]
      · simp only [hY, sub_self, mul_zero, add_zero]
        constructor <;> ring
    · unfold maxZeroDeriv
      simp only [hc, ite_false]
      split_ifs <;> constructor <;> ring
  refine ⟨fun x _ y _ => ?_, fun c x _ => ?_⟩
  · unfold intervalRegDeriv
    rw [← integral_add (integrable_intervalRegDerivIntegrand hZ hYl hYu hw b₀ x)
      (integrable_intervalRegDerivIntegrand hZ hYl hYu hw b₀ y)]
    exact integral_congr_ae (hlin.mono fun ω hω => (hω x y 0).1)
  · unfold intervalRegDeriv
    rw [smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (hlin.mono fun ω hω => (hω x x c).2)

/-- **Necessity in (27)** (Fang and Santos (2019), p. 385), corrected: in finite dimensions,
if `Y_l ≤ Y_u` almost surely and the derivative of (7) at `b₀` is linear, then almost surely
`b₀'Z = 0` implies `Z = 0` or `Y_u = Y_l`. -/
theorem ae_of_isLinearOn_intervalRegDeriv [FiniteDimensional ℝ F] {b₀ : F}
    (hle : ∀ᵐ ω ∂P, Yl ω ≤ Yu ω) (hlin : IsLinearOn (intervalRegDeriv P Z Yl Yu b₀) univ) :
    ∀ᵐ ω ∂P, inner ℝ b₀ (Z ω) = 0 → Z ω = 0 ∨ Yu ω = Yl ω := by
  -- For each direction `h`: a.s., `b₀'Z = 0` forces `|h'Z| (Y_u − Y_l) = 0`.
  have hdir : ∀ h : F, ∀ᵐ ω ∂P, inner ℝ b₀ (Z ω) = 0 →
      |inner ℝ h (Z ω)| * (Yu ω - Yl ω) = 0 := by
    intro h
    have hD0 : intervalRegDeriv P Z Yl Yu b₀ 0 = 0 := by
      have := hlin.2 0 0 trivial
      simpa using this
    have hsum : intervalRegDeriv P Z Yl Yu b₀ h + intervalRegDeriv P Z Yl Yu b₀ (-h) = 0 := by
      rw [← hlin.1 h trivial (-h) trivial, add_neg_cancel, hD0]
    unfold intervalRegDeriv at hsum
    rw [← integral_add (integrable_intervalRegDerivIntegrand hZ hYl hYu hw b₀ h)
      (integrable_intervalRegDerivIntegrand hZ hYl hYu hw b₀ (-h))] at hsum
    have hpt : ∀ ω, intervalRegDerivIntegrand Z Yl Yu b₀ h ω +
        intervalRegDerivIntegrand Z Yl Yu b₀ (-h) ω =
          (if inner ℝ b₀ (Z ω) = 0 then |inner ℝ h (Z ω)| else 0) * (Yu ω - Yl ω) := by
      intro ω
      unfold intervalRegDerivIntegrand
      rw [← maxZeroDeriv_add_neg, inner_neg_left]
      ring
    simp only [hpt] at hsum
    have hnn : 0 ≤ᵐ[P] fun ω =>
        (if inner ℝ b₀ (Z ω) = 0 then |inner ℝ h (Z ω)| else 0) * (Yu ω - Yl ω) := by
      filter_upwards [hle] with ω hω
      refine mul_nonneg ?_ (sub_nonneg.2 hω)
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    have hint : Integrable (fun ω =>
        (if inner ℝ b₀ (Z ω) = 0 then |inner ℝ h (Z ω)| else 0) * (Yu ω - Yl ω)) P := by
      have := (integrable_intervalRegDerivIntegrand hZ hYl hYu hw b₀ h).add
        (integrable_intervalRegDerivIntegrand hZ hYl hYu hw b₀ (-h))
      exact this.congr (Eventually.of_forall hpt)
    have := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hsum
    filter_upwards [this] with ω hω hc
    simpa [hc] using hω
  set e := stdOrthonormalBasis ℝ F
  have hall := ae_all_iff.2 fun i => hdir (e i)
  filter_upwards [hall] with ω hω hc
  by_cases hY : Yu ω = Yl ω
  · exact Or.inr hY
  · left
    have hY' : Yu ω - Yl ω ≠ 0 := sub_ne_zero.2 hY
    have hzero : ∀ i, inner ℝ (e i) (Z ω) = 0 := fun i => by
      have := hω i hc
      rcases mul_eq_zero.1 this with h | h
      · exact abs_eq_zero.1 h
      · exact absurd h hY'
    rw [← e.sum_repr' (Z ω)]
    simp [hzero]

end Criterion


section Example

variable {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {P : Measure Ω} {Z : Ω → F} {Yl Yu : Ω → ℝ}

omit [MeasurableSpace Ω] [InnerProductSpace ℝ F] in
theorem intervalRegEnvelope_nonneg (ω : Ω) : 0 ≤ intervalRegEnvelope Z Yl Yu ω := by
  unfold intervalRegEnvelope; positivity

/-- `|ψ₀(b)| ≤ ‖b‖ E[‖Z‖(|Y_l| + |Y_u − Y_l|)]` for the criterion (7). -/
theorem abs_intervalRegCrit_le (hw : Integrable (intervalRegEnvelope Z Yl Yu) P) (b : F) :
    |intervalRegCrit P Z Yl Yu b| ≤ ‖b‖ * ∫ ω, intervalRegEnvelope Z Yl Yu ω ∂P := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hw.const_mul ‖b‖) (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact abs_intervalRegIntegrand_le b ω)

/-- The criterion (7) restricted to a bounded `B`, as the element `ψ₀ ∈ ℓ^∞(B)` of Fang and
Santos (2019, p. 382). -/
noncomputable def intervalRegCritLInf (P : Measure Ω) (Z : Ω → F) (Yl Yu : Ω → ℝ) (B : Set F)
    (hB : Bornology.IsBounded B) (hw : Integrable (intervalRegEnvelope Z Yl Yu) P) : LInf B :=
  ⟨fun b => intervalRegCrit P Z Yl Yu b, by
    obtain ⟨R, hR⟩ := hB.subset_closedBall 0
    refine memℓp_infty_iff.2 ⟨R * ∫ ω, intervalRegEnvelope Z Yl Yu ω ∂P, ?_⟩
    rintro _ ⟨b, rfl⟩
    have hb : ‖(b : F)‖ ≤ R := by simpa using hR b.2
    have h0 : 0 ≤ ∫ ω, intervalRegEnvelope Z Yl Yu ω ∂P :=
      integral_nonneg intervalRegEnvelope_nonneg
    beta_reduce
    rw [Real.norm_eq_abs]
    exact (abs_intervalRegCrit_le hw b).trans (mul_le_mul_of_nonneg_right hb h0)⟩

variable (hZ : AEStronglyMeasurable Z P) (hYl : AEStronglyMeasurable Yl P)
  (hYu : AEStronglyMeasurable Yu P) (hw : Integrable (intervalRegEnvelope Z Yl Yu) P)
include hZ hYl hYu

/-- **Example 2.2 (cont.), display (15)** (Fang and Santos (2019), p. 385): for a bounded
`B ⊆ F` and `b₀ ∈ B`, the map `φ(b, ψ) = ψ(b)` on `F × ℓ^∞(B)` is Hadamard directionally
differentiable at `θ₀ = (b₀, ψ₀)`, `ψ₀` the criterion (7) on `B`, tangentially to
`F × {h_ψ continuous at b₀}` (which contains the paper's `ℝ^{d_z} × C(B)`), with derivative
`h ↦ h_ψ(b₀) + E[h_b'Z Y_l + maxZeroDeriv(b₀'Z)(h_b'Z)(Y_u − Y_l)]`, which is (15). -/
theorem hadamardDirDiff_intervalRegression {B : Set F} (hB : Bornology.IsBounded B) {b₀ : F}
    (hb₀ : b₀ ∈ B) :
    HadamardDirDiff (fun θ : F × LInf B => linfEval ℝ B θ.1 θ.2) {θ | θ.1 ∈ B}
      (b₀, intervalRegCritLInf P Z Yl Yu B hB hw)
      ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀))
      (fun h => linfEval ℝ B b₀ h.2 + intervalRegDeriv P Z Yl Yu b₀ h.1) := by
  have hf := hadamardDirDiff_intervalRegCrit hZ hYl hYu hw b₀
  have hf' : HadamardDirDiff (intervalRegCrit P Z Yl Yu) B b₀ univ
      (intervalRegDeriv P Z Yl Yu b₀) :=
    ⟨hf.continuousOn, fun t h h₀ hh₀ ht ht0 hh _ =>
      hf.tendsto t h h₀ hh₀ ht ht0 hh fun _ => trivial⟩
  rw [Submodule.prod_coe, Submodule.top_coe]
  exact hadamardDirDiff_linfEval_prod hb₀ (ψ₀ := intervalRegCritLInf P Z Yl Yu B hB hw)
    (fun _ _ => rfl) hf'

/-- **Example 2.2 (cont.), display (27), corrected** (Fang and Santos (2019), pp. 385 and 392):
in finite dimensions, with `Y_l ≤ Y_u` almost surely and `b₀` in the interior of a bounded `B`,
the map `φ(b, ψ) = ψ(b)` is (fully) Hadamard differentiable at `θ₀ = (b₀, ψ₀)` tangentially to
`F × {h_ψ continuous at b₀}` (with some derivative) iff almost surely `b₀'Z = 0` implies `Z = 0`
or `Y_u = Y_l`. The paper states the condition as `P(b₀'Z = 0) = 0`, which is equivalent when
`Z ≠ 0` and `Y_l < Y_u` almost surely, and sufficient in general. The paper deduces from
Theorem 3.1 that this is the condition for the standard bootstrap to be consistent; that step
is in `Literature/FangSantosOpen.lean`: `intervalRegression_standardBootstrap_iff` gives the
condition above when the support of `G₀` projects onto all of `F`, and
`intervalRegression_standardBootstrap_iff_support` gives the exact condition for any support
(`v'Z = 0` a.s. on `{b₀'Z = 0, Y_u ≠ Y_l}` for `v` in the projection), which refutes the
"only if" direction of the paper's claim (also display (S.143)) in its own binary-regressor
model, with the limit law of the paper's estimator. -/
theorem hadamardDiff_intervalRegression_iff [FiniteDimensional ℝ F] {B : Set F}
    (hB : Bornology.IsBounded B) {b₀ : F} (hb₀ : b₀ ∈ interior B)
    (hle : ∀ᵐ ω ∂P, Yl ω ≤ Yu ω) :
    (∃ φ' : F × LInf B → ℝ, HadamardDiff (fun θ : F × LInf B => linfEval ℝ B θ.1 θ.2)
      {θ | θ.1 ∈ B} (b₀, intervalRegCritLInf P Z Yl Yu B hB hw)
      ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀)) φ') ↔
    ∀ᵐ ω ∂P, inner ℝ b₀ (Z ω) = 0 → Z ω = 0 ∨ Yu ω = Yl ω := by
  have hdd := hadamardDirDiff_intervalRegression hZ hYl hYu hw hB (interior_subset hb₀)
  set D₀ := (⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) with hD₀
  constructor
  · rintro ⟨φ'', hd⟩
    have hdd'' := ((hadamardDirDiff_and_isLinearOn_iff D₀).2 hd).1
    -- Every direction is admissible for small `t > 0`, since `b₀` is interior to `B`.
    have hdom : ∀ x : F × LInf B, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (b₀, intervalRegCritLInf P Z Yl Yu B hB hw) + t • x ∈ {θ : F × LInf B | θ.1 ∈ B} := by
      intro x
      have hc : Tendsto (fun t : ℝ => b₀ + t • x.1) (𝓝[>] 0) (𝓝 b₀) := by
        have : Tendsto (fun t : ℝ => b₀ + t • x.1) (𝓝 0) (𝓝 (b₀ + (0 : ℝ) • x.1)) :=
          (tendsto_const_nhds.add (tendsto_id.smul_const x.1))
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (hc.eventually (isOpen_interior.mem_nhds hb₀)).mono fun t ht =>
        show b₀ + t • x.1 ∈ B from interior_subset ht
    have hagree : ∀ x ∈ D₀, φ'' x =
        linfEval ℝ B b₀ x.2 + intervalRegDeriv P Z Yl Yu b₀ x.1 := fun x hx =>
      hdd''.eq_of_eventually hdd hx (hdom x)
    have hmem : ∀ y : F, ((y, 0) : F × LInf B) ∈ D₀ := fun y =>
      Submodule.mem_prod.2 ⟨Submodule.mem_top, zero_mem _⟩
    have hlin := hd.isLinearOn
    refine ae_of_isLinearOn_intervalRegDeriv hZ hYl hYu hw hle ⟨fun x _ y _ => ?_,
      fun c x _ => ?_⟩
    · have := hlin.1 (x, 0) (hmem x) (y, 0) (hmem y)
      rw [Prod.mk_add_mk, add_zero, hagree _ (hmem _), hagree _ (hmem x),
        hagree _ (hmem y)] at this
      simpa using this
    · have := hlin.2 c (x, 0) (hmem x)
      rw [Prod.smul_mk, smul_zero, hagree _ (hmem _), hagree _ (hmem x)] at this
      simpa using this
  · intro hcond
    refine ⟨_, (hadamardDirDiff_and_isLinearOn_iff D₀).1 ⟨hdd, ?_⟩⟩
    have hL := isLinearOn_intervalRegDeriv hZ hYl hYu hw hcond
    refine ⟨fun x _ y _ => ?_, fun c x _ => ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, map_add, hL.1 x.1 trivial y.1 trivial]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, hL.2 c x.1 trivial, smul_eq_mul]
      ring

end Example

section NonVacuity

/-- **Non-vacuity** for Example 2.2, in a degenerate case (`b₀ = 0`): the one-point law with
`Z = 1 ∈ ℝ`, `Y_l = 0`, `Y_u = 1`, `b₀ = 0` and `B = [−1, 1]`. Here `ψ₀(b) = max{b, 0}`, the
directional derivative (15) exists (`hadamardDirDiff_intervalRegression`), its `h_b` part is
`max{h_b, 0}` and so nonlinear, and `φ` is not Hadamard differentiable at `θ₀`
(`hadamardDiff_intervalRegression_iff`). -/
theorem intervalRegression_example :
    (∀ h : ℝ, intervalRegDeriv (Measure.dirac ()) (fun _ : Unit => (1 : ℝ)) (fun _ => 0)
      (fun _ => 1) 0 h = max h 0) ∧
    ¬ ∃ φ' : ℝ × LInf (Icc (-1 : ℝ) 1) → ℝ,
      HadamardDiff (fun θ : ℝ × LInf (Icc (-1 : ℝ) 1) => linfEval ℝ (Icc (-1) 1) θ.1 θ.2)
        {θ | θ.1 ∈ Icc (-1 : ℝ) 1}
        (0, intervalRegCritLInf (Measure.dirac ()) (fun _ : Unit => (1 : ℝ)) (fun _ => 0)
          (fun _ => 1) (Icc (-1) 1) (Metric.isBounded_Icc _ _) (integrable_const _))
        ((⊤ : Submodule ℝ ℝ).prod
          (evalContSubmodule (linfEval ℝ (Icc (-1 : ℝ) 1)) (Icc (-1) 1) 0)) φ' := by
  constructor
  · intro h
    simp [intervalRegDeriv, intervalRegDerivIntegrand, maxZeroDeriv]
  · rw [hadamardDiff_intervalRegression_iff aestronglyMeasurable_const
      aestronglyMeasurable_const aestronglyMeasurable_const (integrable_const _)
      (Metric.isBounded_Icc _ _) (by rw [interior_Icc]; constructor <;> norm_num)
      (Eventually.of_forall fun _ => zero_le_one)]
    simp

open scoped NNReal in
/-- **Witness for the correction of (27)** (Fang and Santos (2019), p. 392): `d_z = 1`, `Z`
equal to `0` or `1` with probability `1/2` each, `b₀ = 1`, `Y_l = 0 < 1 = Y_u`,
`B = [−2, 2]`. Here `P(b₀'Z = 0) = 1/2 > 0`, so the paper's condition (27) fails, yet `φ` is
Hadamard differentiable at `θ₀`, because `Z = 0` on `{b₀'Z = 0}`. -/
theorem intervalRegression_example_atom :
    0 < ((2 : ℝ≥0)⁻¹ • Measure.count : Measure (Fin 2))
        {ω | inner ℝ (1 : ℝ) ((ω : ℕ) : ℝ) = 0} ∧
    ∃ φ' : ℝ × LInf (Icc (-2 : ℝ) 2) → ℝ,
      HadamardDiff (fun θ : ℝ × LInf (Icc (-2 : ℝ) 2) => linfEval ℝ (Icc (-2) 2) θ.1 θ.2)
        {θ | θ.1 ∈ Icc (-2 : ℝ) 2}
        (1, intervalRegCritLInf ((2 : ℝ≥0)⁻¹ • Measure.count) (fun ω : Fin 2 => ((ω : ℕ) : ℝ))
          (fun _ => 0) (fun _ => 1) (Icc (-2) 2) (Metric.isBounded_Icc _ _) Integrable.of_finite)
        ((⊤ : Submodule ℝ ℝ).prod
          (evalContSubmodule (linfEval ℝ (Icc (-2 : ℝ) 2)) (Icc (-2) 2) 1)) φ' := by
  constructor
  · refine lt_of_lt_of_le ?_ (measure_mono (s := {(0 : Fin 2)}) fun ω hω => ?_)
    · simp [Measure.smul_apply]
    · rw [mem_singleton_iff] at hω
      subst hω
      simp
  · refine (hadamardDiff_intervalRegression_iff (Measurable.of_discrete).aestronglyMeasurable
      aestronglyMeasurable_const aestronglyMeasurable_const Integrable.of_finite
      (Metric.isBounded_Icc _ _) (by rw [interior_Icc]; constructor <;> norm_num)
      (Eventually.of_forall fun _ => zero_le_one)).2
      (Eventually.of_forall fun ω h => Or.inl ?_)
    simpa using h

open scoped NNReal in
/-- **Non-vacuity** for Example 2.2 in a non-degenerate design: `Z = (1, X)` with `X` uniform on
`{−1, 0, 1}`, `b₀ = (0, 1)` (so `p = E[ZZ'] b₀ = (0, 2/3) ≠ 0`), `Y_l = 0 < 1 = Y_u`, and
`B` the open ball of radius `2`. Here `P(b₀'Z = 0) = P(X = 0) = 1/3` with `Z ≠ 0` there, so `φ`
is not Hadamard differentiable at `θ₀` (`hadamardDiff_intervalRegression_iff`). -/
theorem intervalRegression_example_kink :
    ¬ ∃ φ' : EuclideanSpace ℝ (Fin 2) × LInf (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) → ℝ,
      HadamardDiff (fun θ : EuclideanSpace ℝ (Fin 2) × LInf (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)
          => linfEval ℝ (ball 0 2) θ.1 θ.2)
        {θ | θ.1 ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 2}
        (!₂[0, 1], intervalRegCritLInf ((3 : ℝ≥0)⁻¹ • Measure.count)
          (fun ω : Fin 3 => !₂[1, ((ω : ℕ) : ℝ) - 1]) (fun _ => 0) (fun _ => 1) (ball 0 2)
          isBounded_ball Integrable.of_finite)
        ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).prod
          (evalContSubmodule (linfEval ℝ (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) (ball 0 2)
            !₂[0, 1])) φ' := by
  have hb₀ : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ interior (ball 0 2) := by
    rw [isOpen_ball.interior_eq, mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    simp
  rw [hadamardDiff_intervalRegression_iff (Measurable.of_discrete).aestronglyMeasurable
    aestronglyMeasurable_const aestronglyMeasurable_const Integrable.of_finite isBounded_ball hb₀
    (Eventually.of_forall fun _ => zero_le_one), ae_iff]
  refine (lt_of_lt_of_le ?_ (measure_mono (s := {(1 : Fin 3)}) fun ω hω => ?_)).ne'
  · simp [Measure.smul_apply]
  · rw [mem_singleton_iff] at hω
    subst hω
    simp only [mem_ofPred_eq, not_imp, not_or]
    refine ⟨by simp [PiLp.inner_apply, Fin.sum_univ_two], fun h => ?_, by norm_num⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp at this

end NonVacuity

end EmpiricalProcess
