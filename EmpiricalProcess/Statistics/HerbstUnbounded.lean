/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.EntropyProblems
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Herbst's argument for unbounded variables (Problem 2.15.4)

van der Vaart and Wellner (2023), §2.15, Problem 2.15.4 (printed p. 375): if a random variable
`X` satisfies `Ent(e^{λX}) ≤ ½σ²λ² E e^{λX}` for every `λ ∈ ℝ`, then `X − EX` is sub-Gaussian,
`E e^{λ(X − EX)} ≤ e^{σ²λ²/2}` for every `λ ∈ ℝ`. Here `Ent(Y) = E Y log Y − EY log EY`.

The statement presupposes that the Laplace transform `F(λ) = E e^{λX}` is finite. This file
proves the result under exactly that assumption, with no boundedness of `X`, and also a local
and a one-sided form.

## Main results

* `log_mgf_le_of_entropy_le_of_Icc_subset`: local form. If `l > 0`, `F` is finite on a
  neighbourhood of `[0, l]` (`[0, l] ⊆ interior {t : E e^{tX} < ∞}`) and the entropy bound holds
  for `λ ∈ (0, l]`, then `log F(l) ≤ l EX + σ²l²/2`.
* `mgf_sub_le_of_entropy_le_of_Ici_subset`: one-sided form. If `F` is finite on a neighbourhood
  of `[0, ∞)` and the entropy bound holds for `λ > 0`, then `E e^{λ(X − EX)} ≤ e^{σ²λ²/2}` for
  `λ ≥ 0`.
* `mgf_sub_le_of_entropy_le_of_integrable`: **Problem 2.15.4** in the book's generality: `F`
  finite on `ℝ` and the entropy bound for every `λ ∈ ℝ`.
* `entropy_exp_mul_gaussianReal`, `mgf_sub_le_gaussianReal_example`: non-vacuity with an
  unbounded variable. For `X ~ N(0, v)`, `Ent(e^{λX}) = ½vλ² E e^{λX}` exactly, so the hypothesis
  holds with `σ² = v` and the conclusion is sharp.

## Proof

`Φ(t) = t⁻¹ log F(t) − σ²t/2` has derivative `t⁻² (t F'(t)/F(t) − log F(t)) − σ²/2`, and
`Ent(e^{tX}) = tF'(t) − F(t) log F(t)`, so the entropy bound gives `Φ' ≤ 0` on `(0, l)`. Since
`F(0) = 1` and `F'(0) = EX`, `t⁻¹ log F(t) → EX` as `t ↓ 0`; hence `Φ(l) ≤ EX`. This is the
book's hint.

## What is not covered

The case where `F` is finite on `[0, ∞)` but not on any neighbourhood of `0` (heavy left tail)
is not treated: then `F` need not be differentiable at `0` and `EX` may be `−∞`.
-/

namespace EmpiricalProcess.EntropyMethod

open MeasureTheory ProbabilityTheory Real Set Filter Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- `Ent(e^{tX}) = t E X e^{tX} − F(t) log F(t)`, with no integrability assumption. -/
private theorem entropy_exp_mul_eq (X : α → ℝ) (t : ℝ) :
    entropy μ (fun x => exp (t * X x)) =
      t * ∫ x, X x * exp (t * X x) ∂μ - mgf X μ t * log (mgf X μ t) := by
  unfold entropy
  simp only [log_exp]
  have : ∀ x, exp (t * X x) * (t * X x) = t * (X x * exp (t * X x)) := fun x => by ring
  simp_rw [this]
  rw [integral_const_mul]
  rfl

/-- Herbst's argument, local form (**Problem 2.15.4**, p. 375): if `l > 0`, the Laplace
transform `F(t) = E e^{tX}` is finite on a neighbourhood of `[0, l]`, and
`Ent(e^{tX}) ≤ ½σ²t² F(t)` for `t ∈ (0, l]`, then `log F(l) ≤ l EX + σ²l²/2`. No boundedness or
measurability of `X` is assumed beyond the finiteness of `F`. -/
theorem log_mgf_le_of_entropy_le_of_Icc_subset {X : α → ℝ} {σ2 l : ℝ} (hl : 0 < l)
    (hI : Icc 0 l ⊆ interior (integrableExpSet X μ))
    (h : ∀ t ∈ Ioc 0 l, entropy μ (fun x => exp (t * X x)) ≤ σ2 / 2 * t ^ 2 * mgf X μ t) :
    log (mgf X μ l) ≤ l * ∫ x, X x ∂μ + σ2 * l ^ 2 / 2 := by
  set G : ℝ → ℝ := fun t => ∫ x, X x * exp (t * X x) ∂μ with hG
  have hF : ∀ t ∈ Icc 0 l, HasDerivAt (mgf X μ) (G t) t := fun t ht => hasDerivAt_mgf (hI ht)
  have hFpos : ∀ t ∈ Icc 0 l, 0 < mgf X μ t := fun t ht =>
    mgf_pos (interior_subset (s := integrableExpSet X μ) (hI ht))
  set Φ : ℝ → ℝ := fun t => log (mgf X μ t) / t - σ2 * t / 2 with hΦ
  have hΦd : ∀ t ∈ Ioc 0 l, HasDerivAt Φ
      (((G t / mgf X μ t) * t - log (mgf X μ t) * 1) / t ^ 2 - σ2 * 1 / 2) t := fun t ht => by
    have ht' : t ∈ Icc 0 l := Ioc_subset_Icc_self ht
    have h1 := ((hF t ht').log (hFpos t ht').ne').div (hasDerivAt_id' t) ht.1.ne'
    have h2 := ((hasDerivAt_id' t).const_mul σ2).div_const 2
    exact h1.sub h2
  have hanti : AntitoneOn Φ (Ioc 0 l) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 l)
      (fun t ht => (hΦd t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ioc] at ht; exact (hΦd t (Ioo_subset_Ioc_self ht)).hasDerivWithinAt)
      fun t ht => ?_
    rw [interior_Ioc] at ht
    have ht0 : 0 < t := ht.1
    have hE := h t (Ioo_subset_Ioc_self ht)
    rw [entropy_exp_mul_eq X t] at hE
    have hF0 := hFpos t (Ioo_subset_Icc_self ht)
    have : (G t / mgf X μ t) * t - log (mgf X μ t) * 1 ≤ σ2 / 2 * t ^ 2 := by
      rw [div_mul_eq_mul_div, mul_one, div_sub' hF0.ne', div_le_iff₀ hF0]
      nlinarith
    have h2 : ((G t / mgf X μ t) * t - log (mgf X μ t) * 1) / t ^ 2 ≤ σ2 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  -- the right limit of `Φ` at `0`
  have h0 : (0 : ℝ) ∈ Icc 0 l := ⟨le_rfl, hl.le⟩
  have hL : HasDerivAt (fun t => log (mgf X μ t)) (G 0 / mgf X μ 0) 0 :=
    (hF 0 h0).log (hFpos 0 h0).ne'
  have hG0 : G 0 / mgf X μ 0 = ∫ x, X x ∂μ := by
    simp [hG]
  rw [hG0] at hL
  have hT : Tendsto (fun t => t⁻¹ * log (mgf X μ t)) (𝓝[>] 0) (𝓝 (∫ x, X x ∂μ)) :=
    hL.tendsto_slope_zero_right.congr fun t => by simp
  have hT2 : Tendsto Φ (𝓝[>] 0) (𝓝 (∫ x, X x ∂μ - σ2 * 0 / 2)) := by
    refine Tendsto.sub ?_ ?_
    · exact hT.congr fun t => by ring
    · exact ((continuous_const.mul continuous_id).div_const 2).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  simp only [mul_zero, zero_div, sub_zero] at hT2
  have hΦl : Φ l ≤ ∫ x, X x ∂μ := by
    refine ge_of_tendsto hT2 ?_
    filter_upwards [Ioo_mem_nhdsGT hl] with t ht
    exact hanti ⟨ht.1, ht.2.le⟩ ⟨hl, le_rfl⟩ ht.2.le
  simp only [hΦ] at hΦl
  rw [sub_le_iff_le_add, div_le_iff₀ hl] at hΦl
  nlinarith

omit [IsProbabilityMeasure μ] in
/-- `E e^{λ(X − EX)} = e^{−λEX} F(λ)`. -/
private theorem mgf_sub_integral (X : α → ℝ) (t : ℝ) :
    mgf (fun x => X x - ∫ y, X y ∂μ) μ t = exp (-(t * ∫ y, X y ∂μ)) * mgf X μ t := by
  unfold mgf
  rw [← integral_const_mul]
  congr 1; funext x; rw [← exp_add]; ring_nf

/-- Herbst's argument, one-sided form (**Problem 2.15.4**, p. 375): if the Laplace transform
`F(t) = E e^{tX}` is finite on a neighbourhood of `[0, ∞)` and `Ent(e^{tX}) ≤ ½σ²t² F(t)` for
every `t > 0`, then `E e^{λ(X − EX)} ≤ e^{σ²λ²/2}` for every `λ ≥ 0`. -/
theorem mgf_sub_le_of_entropy_le_of_Ici_subset {X : α → ℝ} {σ2 : ℝ}
    (hI : Ici 0 ⊆ interior (integrableExpSet X μ))
    (h : ∀ t, 0 < t → entropy μ (fun x => exp (t * X x)) ≤ σ2 / 2 * t ^ 2 * mgf X μ t)
    {l : ℝ} (hl : 0 ≤ l) :
    mgf (fun x => X x - ∫ y, X y ∂μ) μ l ≤ exp (σ2 * l ^ 2 / 2) := by
  rcases hl.eq_or_lt with rfl | hl
  · simp
  have hpos : 0 < mgf X μ l :=
    mgf_pos (interior_subset (s := integrableExpSet X μ) (hI (mem_Ici.2 hl.le)))
  have := log_mgf_le_of_entropy_le_of_Icc_subset hl (Icc_subset_Ici_self.trans hI)
    (fun t ht => h t ht.1)
  rw [mgf_sub_integral, ← exp_log hpos, ← exp_add]
  exact exp_le_exp.2 (by linarith)

/-- **Problem 2.15.4** (Herbst argument, p. 375) in the book's generality: if `E e^{tX} < ∞` for
every `t ∈ ℝ` and `Ent(e^{λX}) ≤ ½σ²λ² E e^{λX}` for every `λ ∈ ℝ`, then `X − EX` is
sub-Gaussian: `E e^{λ(X − EX)} ≤ e^{σ²λ²/2}` for every `λ ∈ ℝ`. No boundedness is assumed. -/
theorem mgf_sub_le_of_entropy_le_of_integrable {X : α → ℝ}
    (hint : ∀ t : ℝ, Integrable (fun x => exp (t * X x)) μ) {σ2 : ℝ}
    (h : ∀ l : ℝ, entropy μ (fun x => exp (l * X x)) ≤ σ2 / 2 * l ^ 2 * mgf X μ l)
    (l : ℝ) : mgf (fun x => X x - ∫ y, X y ∂μ) μ l ≤ exp (σ2 * l ^ 2 / 2) := by
  have hset : ∀ Z : α → ℝ, (∀ t : ℝ, Integrable (fun x => exp (t * Z x)) μ) →
      Ici 0 ⊆ interior (integrableExpSet Z μ) := fun Z hZ => by
    have : integrableExpSet Z μ = univ := by
      ext t; simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]; exact hZ t
    rw [this, interior_univ]; exact subset_univ _
  rcases le_or_gt 0 l with hl | hl
  · exact mgf_sub_le_of_entropy_le_of_Ici_subset (hset X hint) (fun t _ => h t) hl
  · -- apply the one-sided form to `−X` at `−λ`
    have hint' : ∀ t : ℝ, Integrable (fun x => exp (t * -X x)) μ := fun t => by
      simpa only [mul_neg, neg_mul] using hint (-t)
    have h' : ∀ t : ℝ, 0 < t → entropy μ (fun x => exp (t * -X x)) ≤
        σ2 / 2 * t ^ 2 * mgf (fun x => -X x) μ t := fun t _ => by
      have := h (-t)
      have e1 : (fun x => exp (-t * X x)) = fun x => exp (t * -X x) := by
        funext x; ring_nf
      have e2 : mgf X μ (-t) = mgf (fun x => -X x) μ t := by
        unfold mgf; simp only [neg_mul, mul_neg]
      rw [e1, e2, neg_sq] at this
      exact this
    have hm := mgf_sub_le_of_entropy_le_of_Ici_subset (hset _ hint') h' (neg_pos.2 hl).le
    have e3 : mgf (fun x => X x - ∫ y, X y ∂μ) μ l =
        mgf (fun x => -X x - ∫ y, -X y ∂μ) μ (-l) := by
      unfold mgf; congr 1; funext x; rw [integral_neg]; ring_nf
    rw [e3]
    simpa only [neg_sq] using hm

/-! ### Non-vacuity: Gaussian variables -/

/-- For `X ~ N(0, v)` (the identity on `ℝ` under `gaussianReal 0 v`),
`Ent(e^{λX}) = ½vλ² E e^{λX}` for every `λ`: equality in the hypothesis of Problem 2.15.4. -/
theorem entropy_exp_mul_gaussianReal (v : NNReal) (l : ℝ) :
    entropy (gaussianReal 0 v) (fun x => exp (l * x)) =
      (v : ℝ) / 2 * l ^ 2 * mgf id (gaussianReal 0 v) l := by
  have hmgf : mgf id (gaussianReal 0 v) = fun t => exp ((v : ℝ) * t ^ 2 / 2) := by
    rw [mgf_id_gaussianReal]; funext t; simp
  have hd1 : HasDerivAt (mgf id (gaussianReal 0 v))
      (∫ x, id x * exp (l * id x) ∂gaussianReal 0 v) l := by
    apply hasDerivAt_mgf
    rw [integrableExpSet_id_gaussianReal, interior_univ]; exact mem_univ l
  have hd2 : HasDerivAt (mgf id (gaussianReal 0 v))
      (exp ((v : ℝ) * l ^ 2 / 2) * ((v : ℝ) * (2 * l) / 2)) l := by
    rw [hmgf]
    have := (((hasDerivAt_pow 2 l).const_mul (v : ℝ)).div_const 2).exp
    simpa using this
  have hG := hd1.unique hd2
  have e := entropy_exp_mul_eq (μ := gaussianReal 0 v) id l
  simp only [id] at e hG
  rw [e, hG]
  have : mgf id (gaussianReal 0 v) l = exp ((v : ℝ) * l ^ 2 / 2) := by rw [hmgf]
  rw [this, log_exp]
  ring

/-- Non-vacuity of **Problem 2.15.4** with an unbounded variable: for `v > 0`, the identity `X`
under `N(0, v)` is not a.s. bounded (every half-line `(K, ∞)` has positive probability), has a
finite Laplace transform, satisfies the entropy hypothesis with `σ² = v`, and the
conclusion `E e^{λ(X − EX)} ≤ e^{vλ²/2}` holds with equality. -/
theorem mgf_sub_le_gaussianReal_example (v : NNReal) (hv : 0 < v) :
    (∀ K : ℝ, 0 < gaussianReal 0 v (Ioi K)) ∧
      (∀ t : ℝ, Integrable (fun x => exp (t * x)) (gaussianReal 0 v)) ∧
      (∀ l : ℝ, entropy (gaussianReal 0 v) (fun x => exp (l * x)) ≤
        (v : ℝ) / 2 * l ^ 2 * mgf (fun x => x) (gaussianReal 0 v) l) ∧
      ∀ l : ℝ, mgf (fun x => x - ∫ y, y ∂gaussianReal 0 v) (gaussianReal 0 v) l ≤
          exp ((v : ℝ) * l ^ 2 / 2) ∧
        mgf (fun x => x - ∫ y, y ∂gaussianReal 0 v) (gaussianReal 0 v) l =
          exp ((v : ℝ) * l ^ 2 / 2) := by
  have hint : ∀ t : ℝ, Integrable (fun x => exp (t * x)) (gaussianReal 0 v) := fun t =>
    integrable_exp_mul_gaussianReal t
  have hent : ∀ l : ℝ, entropy (gaussianReal 0 v) (fun x => exp (l * x)) ≤
      (v : ℝ) / 2 * l ^ 2 * mgf (fun x => x) (gaussianReal 0 v) l := fun l =>
    (entropy_exp_mul_gaussianReal v l).le
  refine ⟨fun K => ?_, hint, hent, fun l => ⟨?_, ?_⟩⟩
  · refine pos_iff_ne_zero.2 fun h0 => ?_
    have := gaussianReal_absolutelyContinuous' 0 hv.ne' h0
    simp at this
  · exact mgf_sub_le_of_entropy_le_of_integrable (X := fun x => x) hint hent l
  · have hm : ∫ y, y ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
    simp only [hm, sub_zero]
    have e : mgf (fun x => x) (gaussianReal 0 v) l = mgf id (gaussianReal 0 v) l := rfl
    rw [e, mgf_id_gaussianReal]
    simp

end EmpiricalProcess.EntropyMethod
