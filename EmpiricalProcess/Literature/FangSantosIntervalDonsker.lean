/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosDerivEstimator
import EmpiricalProcess.Bracketing.Euclidean
import EmpiricalProcess.Donsker.CharacterizationMore
import EmpiricalProcess.Donsker.Unions

/-!
# Fang and Santos (2019), Example 2.2: the Donsker inputs

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Example 2.2 (cont.) (p. 385: "under appropriate moment conditions … the
estimator `θ̂_n` satisfies `√n{θ̂_n − θ₀} ⇝ G₀`"), and Supplementary Appendix, §S.4.2, proofs
of Lemmas S.4.3 and S.4.4 (pp. 31–32), which use that the class

  `{(y_l, y_u, z) ↦ b'z y_l + max{b'z, 0}(y_u − y_l) : b ∈ B}`

is Donsker (citing van der Vaart (1998), Example 19.7). The statement of Lemma S.4.4 (p. 30)
refers to "Assumption S.3", which does not exist for this example; Assumption S.2 is meant (its
proof uses S.2). Here the products `z ↦ z_j z_k` are added to this class, under `E‖Z‖⁴ < ∞`,
to carry the joint behaviour of `Σ̂_n = ∑ ZᵢZᵢ'/n` with `ψ̂_n`; the union

  `𝓕 = {z ↦ z_j z_k : 1 ≤ j, k ≤ d_z} ∪ {(y_l, y_u, z) ↦ b'z y_l + max{b'z, 0}(y_u − y_l) : b ∈ B}`

is the class of `isDonsker_intervalRegClass`.

## Setting

The observation is `ω ∈ Ω` with measurable coordinates `Z(ω) ∈ ℝ^{d_z}`
(`EuclideanSpace ℝ (Fin d)`), `Y_l(ω)`, `Y_u(ω)`, under a probability law `P`; the second
family is `intervalRegIntegrand Z Y_l Y_u b`, the integrand of the criterion (7), and
`intervalRegEnvelope = ‖Z‖(|Y_l| + |Y_u − Y_l|)`.

## Main results

* `abs_intervalRegIntegrand_sub_le` — the integrand is Lipschitz in `b`:
  `|f_b − f_{b'}| ≤ ‖b − b'‖ ‖Z‖(|Y_l| + |Y_u − Y_l|)` (any real inner product space).
* `isDonsker_intervalRegIntegrand` — for a bounded `B ⊆ ℝ^{d_z}` and
  `E[‖Z‖²(|Y_l| + |Y_u − Y_l|)²] < ∞`, `{f_b : b ∈ B}` is `P`-Donsker (bracketing entropy for
  classes Lipschitz in a finite-dimensional parameter, van der Vaart and Wellner (2023),
  Theorem 2.7.17, p. 246, and the bracketing central limit theorem, Theorem 2.5.6).
* `isDonsker_regProductClass` — for `E‖Z‖⁴ < ∞` the finite class `{z_j z_k}` is `P`-Donsker.
* `isDonsker_intervalRegClass` — the union `𝓕` above is `P`-Donsker (for `d_z ≥ 1`).
* `empProc_intervalRegIntegrand` — the linearisation of `ψ̂_n` is exact:
  `√n(ψ̂_n(b) − ψ₀(b)) = 𝔾ₙ f_b`.
* Non-vacuity: `isDonsker_intervalRegClass_example` (any bounded measurable `Z`, `Y_l`, `Y_u`
  and `B` the closed unit ball; the moment conditions hold automatically).

## Relation to the paper

* The paper's Assumption S.2 asks `E[(Y_u² + Y_l²)(1 + ‖Z‖²)] < ∞` and `E‖Z‖⁴ < ∞`. The second
  family needs only `E[‖Z‖²(|Y_l| + |Y_u − Y_l|)²] < ∞`, which is implied by the paper's
  condition; `E‖Z‖⁴ < ∞` is used for the products only. `B` need only be bounded (the paper:
  compact).
* The linearisation of `b̂_n = (∑ ZᵢZᵢ'/n)⁻¹ p` (through the derivative of the matrix inverse)
  and of its bootstrap version is in `Literature/FangSantosIntervalLinear.lean`; the
  linearisation of `ψ̂_n` is exact and needs no remainder.

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

section Lipschitz

variable {Ω : Type*} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The integrand of (7) is Lipschitz in `b`** (Fang and Santos (2019), p. 382):
`|f_b − f_{b'}| ≤ ‖b − b'‖ ‖Z‖(|Y_l| + |Y_u − Y_l|)`. -/
theorem abs_intervalRegIntegrand_sub_le (Z : Ω → F) (Yl Yu : Ω → ℝ) (b b' : F) (ω : Ω) :
    |intervalRegIntegrand Z Yl Yu b ω - intervalRegIntegrand Z Yl Yu b' ω| ≤
      ‖b - b'‖ * intervalRegEnvelope Z Yl Yu ω := by
  unfold intervalRegIntegrand intervalRegEnvelope
  have hi : |inner ℝ b (Z ω) - inner ℝ b' (Z ω)| ≤ ‖b - b'‖ * ‖Z ω‖ := by
    rw [← inner_sub_left]
    exact abs_real_inner_le_norm _ _
  have hm := abs_max_sub_max_le_abs (inner ℝ b (Z ω)) (inner ℝ b' (Z ω)) 0
  have e : inner ℝ b (Z ω) * Yl ω + max (inner ℝ b (Z ω)) 0 * (Yu ω - Yl ω) -
      (inner ℝ b' (Z ω) * Yl ω + max (inner ℝ b' (Z ω)) 0 * (Yu ω - Yl ω)) =
      (inner ℝ b (Z ω) - inner ℝ b' (Z ω)) * Yl ω +
        (max (inner ℝ b (Z ω)) 0 - max (inner ℝ b' (Z ω)) 0) * (Yu ω - Yl ω) := by ring
  rw [e]
  calc _ ≤ |(inner ℝ b (Z ω) - inner ℝ b' (Z ω)) * Yl ω| +
        |(max (inner ℝ b (Z ω)) 0 - max (inner ℝ b' (Z ω)) 0) * (Yu ω - Yl ω)| :=
        abs_add_le _ _
    _ ≤ ‖b - b'‖ * ‖Z ω‖ * |Yl ω| + ‖b - b'‖ * ‖Z ω‖ * |Yu ω - Yl ω| := by
        rw [abs_mul, abs_mul]
        gcongr
        exact hm.trans hi
    _ = _ := by ring

end Lipschitz

section Donsker

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {Z : Ω → EuclideanSpace ℝ (Fin d)} {Yl Yu : Ω → ℝ}

theorem measurable_intervalRegIntegrand (hZ : Measurable Z) (hYl : Measurable Yl)
    (hYu : Measurable Yu) (b : EuclideanSpace ℝ (Fin d)) :
    Measurable (intervalRegIntegrand Z Yl Yu b) := by
  unfold intervalRegIntegrand
  have hi : Measurable fun ω => inner ℝ b (Z ω) := hZ.const_inner
  exact (hi.mul hYl).add ((hi.max measurable_const).mul (hYu.sub hYl))

/-- **The criterion class of Example 2.2 is Donsker** (Fang and Santos (2019), p. 385;
Supplementary Appendix pp. 31–32, proofs of Lemmas S.4.3 and S.4.4, under Assumption S.2;
the statement of Lemma S.4.4 prints "Assumption S.3"): for a bounded
`B ⊆ ℝ^{d_z}` and
`E[‖Z‖²(|Y_l| + |Y_u − Y_l|)²] < ∞`, the class `{f_b : b ∈ B}`,
`f_b = b'Z Y_l + max{b'Z, 0}(Y_u − Y_l)`, is `P`-Donsker. Proof: the class is Lipschitz in
`b` (`abs_intervalRegIntegrand_sub_le`), so its `L₂(P)` bracketing integral is finite
(van der Vaart and Wellner (2023), Theorem 2.7.17, p. 246), and Theorem 2.5.6 applies
(`isDonsker_of_l2BracketingIntegral`). -/
theorem isDonsker_intervalRegIntegrand (hZ : Measurable Z) (hYl : Measurable Yl)
    (hYu : Measurable Yu) (hw : MemLp (intervalRegEnvelope Z Yl Yu) 2 P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : Bornology.IsBounded B) :
    IsDonsker P ((fun b => intervalRegIntegrand Z Yl Yu b) '' B) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · rw [image_empty]
    have : IsEmpty (∅ : Set (Ω → ℝ)) := ⟨fun x => x.2⟩
    exact isDonsker_of_isEmpty
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  have hR0 : 0 ≤ R := by
    have := hR hb₀
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (norm_nonneg _).trans this
  set A : Set (Fin d → ℝ) := WithLp.ofLp '' B with hAdef
  have hA : ∀ x ∈ A, ∀ i, |x i| ≤ R := by
    rintro _ ⟨b, hb, rfl⟩ i
    have h1 := PiLp.norm_apply_le b i
    have h2 := hR hb
    rw [Metric.mem_closedBall, dist_zero_right] at h2
    rw [← Real.norm_eq_abs]
    exact h1.trans h2
  set C : ℝ := (((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal : ℝ≥0) : ℝ) with hCdef
  have hC0 : 0 ≤ C := NNReal.coe_nonneg _
  set f : A → Ω → ℝ := fun a => intervalRegIntegrand Z Yl Yu (WithLp.toLp 2 a.1) with hfdef
  have hrange : range f = (fun b => intervalRegIntegrand Z Yl Yu b) '' B := by
    ext g
    constructor
    · rintro ⟨⟨_, b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, by simp [hfdef]⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨WithLp.ofLp b, b, hb, rfl⟩, by simp [hfdef]⟩
  have hlipC : ∀ a a' : Fin d → ℝ,
      ‖WithLp.toLp 2 a - WithLp.toLp 2 a'‖ ≤ C * dist a a' := by
    intro a a'
    rw [← dist_eq_norm]
    exact (PiLp.lipschitzWith_toLp 2 (fun _ : Fin d => ℝ)).dist_le_mul a a'
  have hlip : ∀ s t : A, ∀ x, |f s x - f t x| ≤ dist s t * (C * intervalRegEnvelope Z Yl Yu x) := by
    intro s t x
    refine (abs_intervalRegIntegrand_sub_le Z Yl Yu _ _ x).trans ?_
    have := hlipC s.1 t.1
    rw [Subtype.dist_eq]
    calc _ ≤ C * dist s.1 t.1 * intervalRegEnvelope Z Yl Yu x :=
          mul_le_mul_of_nonneg_right this (intervalRegEnvelope_nonneg x)
      _ = _ := by ring
  have hfm : ∀ a, Measurable (f a) := fun a => measurable_intervalRegIntegrand hZ hYl hYu _
  have hf0 : MemLp (f ⟨WithLp.ofLp b₀, b₀, hb₀, rfl⟩) 2 P := by
    refine (hw.const_mul ‖b₀‖).of_le (hfm _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_norm,
      abs_of_nonneg (intervalRegEnvelope_nonneg x)]
    simpa [hfdef] using abs_intervalRegIntegrand_le (Z := Z) (Yl := Yl) (Yu := Yu) b₀ x
  have hJ := l2BracketingIntegral_ne_top_of_lipschitz_box hR0 hA hfm hf0
    ((measurable_intervalRegEnvelope hZ hYl hYu).const_mul C)
    (fun x => mul_nonneg hC0 (intervalRegEnvelope_nonneg x)) (hw.const_mul C) hlip
  rw [← hrange]
  exact isDonsker_of_l2BracketingIntegral (by rintro _ ⟨a, rfl⟩; exact hfm a) hJ

/-- The products `z ↦ z_j z_k` of the coordinates of the regressor. -/
def regProductClass (Z : Ω → EuclideanSpace ℝ (Fin d)) : Set (Ω → ℝ) :=
  range fun jk : Fin d × Fin d => fun ω => Z ω jk.1 * Z ω jk.2

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
theorem abs_mem_regProductClass_le {g : Ω → ℝ} (hg : g ∈ regProductClass Z) (ω : Ω) :
    |g ω| ≤ ‖Z ω‖ ^ 2 := by
  obtain ⟨⟨j, k⟩, rfl⟩ := hg
  simp only
  rw [abs_mul, sq]
  have hj := PiLp.norm_apply_le (Z ω) j
  have hk := PiLp.norm_apply_le (Z ω) k
  rw [Real.norm_eq_abs] at hj hk
  exact mul_le_mul hj hk (abs_nonneg _) (norm_nonneg _)

theorem measurable_of_mem_regProductClass (hZ : Measurable Z) {g : Ω → ℝ}
    (hg : g ∈ regProductClass Z) : Measurable g := by
  obtain ⟨⟨j, k⟩, rfl⟩ := hg
  have hc : ∀ i, Measurable fun ω => Z ω i := fun i =>
    (measurable_pi_apply i).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hZ)
  exact (hc j).mul (hc k)

omit [IsProbabilityMeasure P] in
theorem memLp_of_mem_regProductClass (hZ : Measurable Z)
    (hZ4 : MemLp (fun ω => ‖Z ω‖ ^ 2) 2 P) {g : Ω → ℝ} (hg : g ∈ regProductClass Z) :
    MemLp g 2 P :=
  hZ4.of_le (measurable_of_mem_regProductClass hZ hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖Z ω‖)]
      exact abs_mem_regProductClass_le hg ω)

/-- **The product class `{z_j z_k}` is Donsker** when `E‖Z‖⁴ < ∞` (a finite class of square
integrable functions). The paper's class (Supplementary Appendix p. 32) does not contain the
products; they are added here for the joint behaviour of `Σ̂_n = ∑ ZᵢZᵢ'/n`. -/
theorem isDonsker_regProductClass (hZ : Measurable Z) (hZ4 : MemLp (fun ω => ‖Z ω‖ ^ 2) 2 P) :
    IsDonsker P (regProductClass Z) := by
  rcases isEmpty_or_nonempty (regProductClass Z) with h | h
  · exact isDonsker_of_isEmpty
  · have := h
    exact (isDonskerL2_of_finite (𝓕 := regProductClass Z) (finite_range _)
      fun g hg => memLp_of_mem_regProductClass hZ hZ4 hg).isDonsker
      (fun g hg => measurable_of_mem_regProductClass hZ hg) (hZ4.integrable one_le_two)
      fun g hg ω => abs_mem_regProductClass_le hg ω

/-- **The Donsker class of Example 2.2** (Fang and Santos (2019), p. 385; Supplementary
Appendix, proof of Lemma S.4.4, p. 32): for `d_z ≥ 1`, a bounded `B`, `E‖Z‖⁴ < ∞` and
`E[‖Z‖²(|Y_l| + |Y_u − Y_l|)²] < ∞`, the class
`{z_j z_k} ∪ {b'z y_l + max{b'z, 0}(y_u − y_l) : b ∈ B}` is `P`-Donsker. The paper's class is
the second family only; the products are added here for the joint behaviour of
`Σ̂_n = ∑ ZᵢZᵢ'/n` under `E‖Z‖⁴ < ∞`. (The statement of Lemma S.4.4, p. 30, refers to a
nonexistent "Assumption S.3"; Assumption S.2 is meant, and its proof uses S.2.) -/
theorem isDonsker_intervalRegClass [NeZero d] (hZ : Measurable Z) (hYl : Measurable Yl)
    (hYu : Measurable Yu) (hZ4 : MemLp (fun ω => ‖Z ω‖ ^ 2) 2 P)
    (hw : MemLp (intervalRegEnvelope Z Yl Yu) 2 P) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : Bornology.IsBounded B) :
    IsDonsker P (regProductClass Z ∪ (fun b => intervalRegIntegrand Z Yl Yu b) '' B) := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  have : Nonempty ↥(regProductClass Z ∪ (fun b => intervalRegIntegrand Z Yl Yu b) '' B) :=
    ⟨⟨_, Or.inl ⟨(0, 0), rfl⟩⟩⟩
  have hbB : ∀ b ∈ B, ‖b‖ ≤ |R| := fun b hb => by
    have := hR hb
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_abs_self R)
  have hFm : ∀ g ∈ regProductClass Z ∪ (fun b => intervalRegIntegrand Z Yl Yu b) '' B,
      Measurable g := by
    rintro g (hg | ⟨b, -, rfl⟩)
    · exact measurable_of_mem_regProductClass hZ hg
    · exact measurable_intervalRegIntegrand hZ hYl hYu b
  refine (isDonsker_regProductClass hZ hZ4).union (isDonsker_intervalRegIntegrand hZ hYl hYu hw hB)
    hFm ?_ (G := fun ω => ‖Z ω‖ ^ 2 + |R| * intervalRegEnvelope Z Yl Yu ω)
    ((hZ4.integrable one_le_two).add ((hw.integrable one_le_two).const_mul _)) ?_
  · rintro g (hg | ⟨b, hb, rfl⟩)
    · exact memLp_of_mem_regProductClass hZ hZ4 hg
    · refine (hw.const_mul ‖b‖).of_le (hFm _ (Or.inr ⟨b, hb, rfl⟩)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_norm,
        abs_of_nonneg (intervalRegEnvelope_nonneg x)]
      exact abs_intervalRegIntegrand_le b x
  · rintro g (hg | ⟨b, hb, rfl⟩) ω
    · have := intervalRegEnvelope_nonneg (Z := Z) (Yl := Yl) (Yu := Yu) ω
      have := abs_mem_regProductClass_le hg ω
      nlinarith [abs_nonneg R]
    · have h1 := abs_intervalRegIntegrand_le (Z := Z) (Yl := Yl) (Yu := Yu) b ω
      have h2 := mul_le_mul_of_nonneg_right (hbB b hb)
        (intervalRegEnvelope_nonneg (Z := Z) (Yl := Yl) (Yu := Yu) ω)
      nlinarith [sq_nonneg ‖Z ω‖]

omit [IsProbabilityMeasure P] in
/-- **The linearisation of `ψ̂_n` is exact** (Fang and Santos (2019), p. 385): with
`ψ̂_n(b) = n⁻¹ ∑ f_b(ωᵢ)` and `ψ₀(b) = ∫ f_b dP`, `√n(ψ̂_n(b) − ψ₀(b)) = 𝔾ₙ f_b`. -/
theorem empProc_intervalRegIntegrand {n : ℕ} (y : Fin n → Ω) (b : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, intervalRegIntegrand Z Yl Yu b (y i) -
      intervalRegCrit P Z Yl Yu b) = empProc P (intervalRegIntegrand Z Yl Yu b) y := by
  unfold empProc intervalRegCrit
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    have key : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    linear_combination (∑ i, intervalRegIntegrand Z Yl Yu b (y i) -
      n * ∫ ω, intervalRegIntegrand Z Yl Yu b ω ∂P) * key

end Donsker

section Example

/-- **Non-vacuity of `isDonsker_intervalRegClass`**: for any probability law `P` and any
bounded measurable regressor and bounds (`‖Z‖ ≤ 1`, `|Y_l|, |Y_u| ≤ 1`),
the class of Example 2.2 with `B` the closed unit ball is Donsker; the moment conditions hold
automatically. -/
theorem isDonsker_intervalRegClass_example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {Yl Yu : Ω → ℝ} (hZ : Measurable Z) (hYl : Measurable Yl) (hYu : Measurable Yu)
    (hZb : ∀ ω, ‖Z ω‖ ≤ 1) (hlb : ∀ ω, |Yl ω| ≤ 1) (hub : ∀ ω, |Yu ω| ≤ 1) :
    IsDonsker P (regProductClass Z ∪
      (fun b => intervalRegIntegrand Z Yl Yu b) '' Metric.closedBall 0 1) := by
  refine isDonsker_intervalRegClass hZ hYl hYu ?_ ?_ Metric.isBounded_closedBall
  · refine MemLp.of_bound (hZ.norm.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := hZb ω
    nlinarith [norm_nonneg (Z ω)]
  · refine MemLp.of_bound (measurable_intervalRegEnvelope hZ hYl hYu).aestronglyMeasurable 3
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalRegEnvelope_nonneg ω)]
    unfold intervalRegEnvelope
    have h1 := hZb ω
    have h2 : |Yu ω - Yl ω| ≤ 2 := (abs_sub _ _).trans (by linarith [hlb ω, hub ω])
    have h3 : |Yl ω| + |Yu ω - Yl ω| ≤ 3 := by linarith [hlb ω]
    calc ‖Z ω‖ * (|Yl ω| + |Yu ω - Yl ω|) ≤ 1 * 3 :=
          mul_le_mul h1 h3 (by positivity) zero_le_one
      _ = 3 := one_mul 3

end Example

end EmpiricalProcess
