/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorMixtureNormalInvertible
import EmpiricalProcess.Statistics.DeltaMethodExamplesCov

/-!
# Asymptotic normality for the normal location mixture (Example 3.3.10)

Example 3.3.10 of van der Vaart and Wellner (2023), pp. 422–427, observes i.i.d. pairs `(X, Y)`
with `X` drawn from the normal location mixture `p_{θ,η}(x) = ∫ φ((x − z)/θ)/θ dη(z)` and `Y`
from `η`, and estimates `(θ, η)` by a zero of the estimating equations (p. 423)
`Ψₙ(θ, η) = (ℙₙℓ̇_{θ,η}, h ↦ ℙₙA_{θ,η}h − P_{θ,η}A_{θ,η}h)` in `ℝ × ℓ^∞(H)`, where
`A_{θ,η}h(x, y) = B_{θ,η}h(x) + h(y)` and `B_{θ,η}h(x) = E_{θ,η}(h(Z) | X = x)`. The book ends
(p. 427) with the claim that `√n(θ̂ₙ − θ₀)` is asymptotically normal with mean zero and variance
`1/P₀(ℓ̇₀ − A₀(A*₀A₀)⁻¹A*₀ℓ̇₀)²`. This file assembles Theorem 3.3.1 (p. 418) for this model and
proves that claim, with every model condition of the theorem discharged.

## Main results

* `tendsto_measure_linearization_gaussianMixture`: **Theorem 3.3.1, first assertion**: if
  `(θ̂ₙ, η̂ₙ)` lies in the parameter set, is an approximate zero (`√n Ψₙ(θ̂ₙ, η̂ₙ) → 0` in outer
  probability) and is consistent, then
  `√n Ψ̇₀(θ̂ₙ − θ₀, η̂ₙ − η₀) = −√n(Ψₙ − Ψ)(θ₀, η₀) + o_{P*}(1)` in `ℝ × ℓ^∞(H)`, with a bounded
  linear `Ψ̇₀` given by the book's four-block formula (p. 425) on parameter differences.
* `weakConv_sqrt_sub_gaussianMixture`: **the final claim of Example 3.3.10**: under the same
  hypotheses there is a bounded measurable solution `h` of the normal equation
  `h + B*₀B₀h = B*₀ℓ̇₀` on `[−M, M]`, and with the centered efficient score `ℓ̃₀ = ℓ̇₀ − A₀h`
  (`gaussianMixtureEffScore`) and `Ĩ₀ = P₀ℓ̃₀² > 0`,
  `Ĩ₀ √n(θ̂ₙ − θ₀) = 𝔾ₙℓ̃₀ + o_{P*}(1)` and `√n(θ̂ₙ − θ₀) ⇝ N(0, Ĩ₀⁻¹)`.
* `weakConv_sqrt_sub_gaussianMixture_of_normal_equation`: the same limit for every bounded
  measurable solution `h` of the normal equation, with uniqueness on `[−M, M]` from
  `MixtureInvertibilityHyp.eq_of_normal_equation` (injectivity of `I + B*₀B₀`, p. 427).
* `exists_gaussianMixture_efficient`: the normal equation has a solution in `H` up to scaling
  and an additive constant, and the efficient information is strictly positive.
* `variance_gaussianMixture_score_sub`: `Var_{P₀}(βℓ̇₀ − A₀k)` in terms of `P₀ℓ̇₀²`,
  `P₀(B₀k ℓ̇₀)`, `P₀(B₀k)²` and the first two moments of `k` under `η₀`.
* Supporting results: the estimating equations `gaussianMixtureEstEq` and the centered process
  `gaussianMixtureEmpProc` (p. 424), the change of variables `integral_gaussianMixtureLaw_prod`,
  `O_P(1)` of `√n(Ψₙ − Ψ)(θ₀, η₀)`
  (`exists_eventually_measure_norm_gaussianMixtureEmpProc_gt_le`), and the integrated normal
  equations `MixtureInvertibilityHyp.integral_normal_equation`,
  `MixtureInvertibilityHyp.integral_sq_add_integral_sq_of_normal_equation`.
* Non-vacuity at the two-component truth `½N(−1, 1) + ½N(1, 1)`: positive efficient
  information, and the parameter-set and consistency hypotheses for the constant sequence at
  the truth.

## Conventions and deviations

* The scale enters through the variance `v = θ²` (`ℝ≥0`, `v ≥ v₁ > 0`), and the parameter
  `(v, η)` is embedded in `ℝ × ℓ^∞(H)` by `(v, η) ↦ (√v, h ↦ ∫ h dη)` (`gaussianMixtureEmb`), so
  the `θ`-coordinate of `θ̂ₙ − θ₀` is `√v̂ₙ − √v₀`. `H` is `lipUnitClass`, the mixing laws are
  probability measures on `[−M, M]`, and consistency is measured by
  `|v̂ₙ − v₀| + lipUnitDist η̂ₙ η₀` (`gaussianMixtureDev`).
* The observations are the canonical i.i.d. sequence under `P₀ = P_{v₀,η₀} ⊗ η₀`. No
  measurability of the estimator is assumed: probabilities of arbitrary sets are outer measures.
* The estimator enters only through the two hypotheses of Theorem 3.3.1 left to the user,
  approximate zero and consistency. The book assumes consistency but omits its discussion
  (p. 424, "We omit a discussion"), and does not show that an approximate zero exists.
* The book's `(A*₀A₀)⁻¹A*₀ℓ̇₀` is represented by a bounded measurable solution `h` of the
  normal equation `h + B*₀B₀h = B*₀ℓ̇₀` on `[−M, M]`, which carries `η₀`; together with the
  centring `η₀h = 0` (equivalent to `P₀ℓ̃₀ = 0`,
  proved here) it is `A*₀A₀h = A*₀ℓ̇₀`. Such an `h` is
  obtained from the Fredholm argument, whose solution satisfies the equation only up to an
  additive constant; the constant is removed using that `B₀` and `B*₀` fix constants. The
  theorem also shows that `ℓ̃₀` is centered, so `Var_{P₀}ℓ̃₀ = P₀ℓ̃₀²`. The solution is unique
  on `[−M, M]` (`MixtureInvertibilityHyp.eq_of_normal_equation`: `η₀`-a.e. from the integrated
  equation, then pointwise by reinsertion, p. 427), and the limit theorem holds for every
  solution (`weakConv_sqrt_sub_gaussianMixture_of_normal_equation`).
* The book takes `Θ` and `𝒵` to be compact intervals in `(0, ∞)` (p. 422). Here the mixing
  laws live on `[−M, M]` and there is no upper bound on `v`, a generalisation; the two-point
  example below has support `{−1, 1}`, outside `(0, ∞)`.
* The weak limit is stated for `√n(θ̂ₙ − θ₀)` alone, as in the book; the joint limit of
  `(θ̂ₙ, η̂ₙ)` in `ℝ × ℓ^∞(H)` (second assertion of Theorem 3.3.1) is not stated here.

## Not formalized

Existence of estimators satisfying the approximate-zero and consistency hypotheses together
(for example, consistency of the maximum likelihood estimator). The linear representation
`Ĩ₀√n(θ̂ₙ − θ₀) = 𝔾ₙℓ̃₀ + o_{P*}(1)` is stated for the solution `h` constructed in
`weakConv_sqrt_sub_gaussianMixture` only.
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped NNReal ENNReal

section Translation

private theorem measurableEmbedding_fin_one_const :
    MeasurableEmbedding fun t : ℝ => fun _ : Fin 1 => t where
  injective t s h := congr_fun h 0
  measurable := measurable_const_fun_fin_one
  measurableSet_image' s hs := by
    have e : (fun t : ℝ => fun _ : Fin 1 => t) '' s = (fun g : Fin 1 → ℝ => g 0) ⁻¹' s := by
      ext g
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hg
        exact ⟨g 0, hg, funext fun i => by rw [Subsingleton.elim i 0]⟩
    rw [e]
    exact (measurable_pi_apply 0) hs

/-- **Integrals against `P_{v,η} ⊗ η'` in density form**: for every `F : ℝ × ℝ → ℝ`,
`∫ F(x, y) d(P_{v,η} ⊗ η')(x, y) = ∫ p(x | η) F(x, y) d(λ ⊗ η')(x, y)`, where `P_{v,η}` is the
normal location mixture law (`gaussianMixtureLaw`) and `λ` is Lebesgue measure. No
integrability of `F` is needed. -/
theorem integral_gaussianMixtureLaw_prod {v : ℝ≥0} (hv : v ≠ 0) (η η' : Measure ℝ)
    [IsProbabilityMeasure η] [SFinite η'] (F : ℝ × ℝ → ℝ) :
    ∫ w, F (w.1 0, w.2) ∂((gaussianMixtureLaw v η).prod η') =
      ∫ p, mixtureDensity (fun x z => gaussianPDFReal z v x) η p.1 * F p
        ∂((volume : Measure ℝ).prod η') := by
  have hd : Measurable fun x =>
      ENNReal.ofReal (mixtureDensity (fun x z => gaussianPDFReal z v x) η x) :=
    (isDensityKernel_gaussianPDFReal hv).measurable_mixtureDensity.ennreal_ofReal
  have hE : MeasurableEmbedding (Prod.map (fun t : ℝ => fun _ : Fin 1 => t) (id : ℝ → ℝ)) :=
    measurableEmbedding_fin_one_const.prodMap MeasurableEmbedding.id
  have hm : (gaussianMixtureLaw v η).prod η' =
      (((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal
        (mixtureDensity (fun x z => gaussianPDFReal z v x) η x)).prod η').map
        (Prod.map (fun t : ℝ => fun _ : Fin 1 => t) id) := by
    rw [gaussianMixtureLaw]
    simpa using Measure.map_prod_map ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal
        (mixtureDensity (fun x z => gaussianPDFReal z v x) η x)) η'
      measurable_const_fun_fin_one measurable_id
  rw [hm, hE.integral_map, prod_withDensity_left hd,
    integral_withDensity_eq_integral_toReal_smul (f := fun p : ℝ × ℝ => ENNReal.ofReal
      (mixtureDensity (fun x z => gaussianPDFReal z v x) η p.1)) (hd.comp measurable_fst)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Prod.map, id, smul_eq_mul]
  rw [ENNReal.toReal_ofReal
    ((isDensityKernel_gaussianPDFReal hv).mixtureDensity_nonneg (η := η) p.1)]

/-- The one-variable form of `integral_gaussianMixtureLaw_prod`:
`∫ F(x) d(P_{v,η} ⊗ η')(x, y) = ∫ F(x) p(x | η) dx` for a probability measure `η'`. -/
theorem integral_gaussianMixtureLaw_prod_fst {v : ℝ≥0} (hv : v ≠ 0) (η η' : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure η'] (F : ℝ → ℝ) :
    ∫ w, F (w.1 0) ∂((gaussianMixtureLaw v η).prod η') =
      ∫ x, F x * mixtureDensity (fun x z => gaussianPDFReal z v x) η x := by
  rw [integral_gaussianMixtureLaw_prod hv η η' (fun p => F p.1),
    integral_fun_fst (fun x => mixtureDensity (fun x z => gaussianPDFReal z v x) η x * F x)]
  simp only [probReal_univ, one_smul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

end Translation

section EstimatingEquations

/-- The scores `A_{θ,η}h = B_{θ,η}h + h(y)`, `h ∈ lipUnitClass`, take values in `[0, 2]`. -/
theorem abs_gaussianMixtureScore_some_le (q : ℝ≥0 × Measure ℝ) (h : lipUnitClass)
    (w : (Fin 1 → ℝ) × ℝ) : |gaussianMixtureScore q (some h) w| ≤ 2 := by
  have h1 := mixtureScoreOperator_mem_Icc (fun x z => gaussianPDFReal_nonneg z q.1 x) q.2 h.2.1
    (w.1 0)
  have h2 := h.2.1 w.2
  simp only [gaussianMixtureScore]
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `|𝔾ₙA_{θ,η}h| ≤ 4√n` (written `(√n)⁻¹ · 4n`), uniformly in `h ∈ lipUnitClass`. -/
theorem abs_empProc_gaussianMixtureScore_some_le (P : Measure ((Fin 1 → ℝ) × ℝ))
    [IsProbabilityMeasure P] {n : ℕ} (y : Fin n → (Fin 1 → ℝ) × ℝ) (q : ℝ≥0 × Measure ℝ)
    (h : lipUnitClass) :
    |empProc P (gaussianMixtureScore q (some h)) y| ≤ (√(n : ℝ))⁻¹ * (n * 4) := by
  have hint : |∫ w, gaussianMixtureScore q (some h) w ∂P| ≤ 2 := by
    rw [← Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := P)
      (Eventually.of_forall fun w => (Real.norm_eq_abs _).trans_le
        (abs_gaussianMixtureScore_some_le q h w))
    simpa using this
  rw [empProc, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |gaussianMixtureScore q (some h) (y i) - ∫ w, gaussianMixtureScore q (some h) w ∂P|
      ≤ ∑ _i : Fin n, (4 : ℝ) := Finset.sum_le_sum fun i _ => (abs_sub _ _).trans (by
        linarith [abs_gaussianMixtureScore_some_le q h (y i)])
    _ = n * 4 := by simp

/-- **The centered and scaled estimating equations** `√n(Ψₙ − Ψ)(θ, η)` of Example 3.3.10
(p. 424) at the sample `y`, as an element of `ℝ × ℓ^∞(H)`: the empirical process
`(𝔾ₙℓ̇_{θ,η}, h ↦ 𝔾ₙA_{θ,η}h)` under `P`. -/
noncomputable def gaussianMixtureEmpProc (P : Measure ((Fin 1 → ℝ) × ℝ)) [IsProbabilityMeasure P]
    {n : ℕ} (y : Fin n → (Fin 1 → ℝ) × ℝ) (q : ℝ≥0 × Measure ℝ) : ℝ × LInf lipUnitClass :=
  (empProc P (gaussianMixtureScore q none) y,
    lInfOfBound (fun h : lipUnitClass => empProc P (gaussianMixtureScore q (some h)) y)
      (abs_empProc_gaussianMixtureScore_some_le P y q))

/-- **The estimating equations `Ψₙ(θ, η)` of Example 3.3.10** (p. 423) at the sample `y`,
coordinatewise: `none ↦ Ψₙ₁(θ, η) = ℙₙℓ̇_{θ,η}` and
`some h ↦ Ψₙ₂(θ, η)h = ℙₙA_{θ,η}h − P_{θ,η}A_{θ,η}h`, where `P_{θ,η}` is the law of `(X, Y)`
under the parameter `(θ, η)` (`θ² = v`), here `P_{v,η} ⊗ η`. -/
noncomputable def gaussianMixtureEstEq {n : ℕ} (y : Fin n → (Fin 1 → ℝ) × ℝ)
    (q : ℝ≥0 × Measure ℝ) : Option lipUnitClass → ℝ
  | none => (n : ℝ)⁻¹ * ∑ i, gaussianMixtureScore q none (y i)
  | some h => (n : ℝ)⁻¹ * ∑ i, gaussianMixtureScore q (some h) (y i) -
      ∫ w, gaussianMixtureScore q (some h) w ∂((gaussianMixtureLaw q.1 q.2).prod q.2)

/-- The coordinates of `ℝ × ℓ^∞(H)` indexed by `Option H`. -/
private def coordOpt (x : ℝ × LInf lipUnitClass) : Option lipUnitClass → ℝ
  | none => x.1
  | some h => x.2 h

private theorem abs_coordOpt_le (x : ℝ × LInf lipUnitClass) (k : Option lipUnitClass) :
    |coordOpt x k| ≤ ‖x‖ := by
  cases k with
  | none => exact (Real.norm_eq_abs x.1).symm.trans_le (norm_fst_le x)
  | some h => exact (abs_apply_le_norm x.2 h).trans (norm_snd_le x)

/-- The max-norm of `ℝ × ℓ^∞(H)` exceeds `ε ≥ 0` iff some coordinate does. -/
private theorem lt_norm_iff_exists_coordOpt (x : ℝ × LInf lipUnitClass) {ε : ℝ} (hε : 0 ≤ ε) :
    ε < ‖x‖ ↔ ∃ k, ε < |coordOpt x k| := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    refine (not_le.2 hlt) ((norm_prod_le_iff).2 ⟨?_, ?_⟩)
    · rw [Real.norm_eq_abs]; exact hno none
    · exact lp.norm_le_of_forall_le hε fun h => (Real.norm_eq_abs _).trans_le (hno (some h))
  · rintro ⟨k, hk⟩
    exact hk.trans_le (abs_coordOpt_le x k)

private theorem coordOpt_add (x y : ℝ × LInf lipUnitClass) (k : Option lipUnitClass) :
    coordOpt (x + y) k = coordOpt x k + coordOpt y k := by
  cases k <;> rfl

private theorem coordOpt_sub (x y : ℝ × LInf lipUnitClass) (k : Option lipUnitClass) :
    coordOpt (x - y) k = coordOpt x k - coordOpt y k := by
  cases k <;> rfl

private theorem coordOpt_smul (c : ℝ) (x : ℝ × LInf lipUnitClass) (k : Option lipUnitClass) :
    coordOpt (c • x) k = c * coordOpt x k := by
  cases k <;> rfl

private theorem coordOpt_empProc (P : Measure ((Fin 1 → ℝ) × ℝ)) [IsProbabilityMeasure P]
    {n : ℕ} (y : Fin n → (Fin 1 → ℝ) × ℝ) (q : ℝ≥0 × Measure ℝ) (k : Option lipUnitClass) :
    coordOpt (gaussianMixtureEmpProc P y q) k = empProc P (gaussianMixtureScore q k) y := by
  cases k <;> rfl

end EstimatingEquations

section Linearization

/-- The truth `(v₀, η₀)` as a point of the parameter set `gaussianMixtureParamSet v₁ M`. -/
def gaussianMixtureParam (v₀ : ℝ≥0) (η₀ : Measure ℝ) [IsProbabilityMeasure η₀] {v₁ M : ℝ}
    (hv₁₀ : v₁ ≤ v₀) (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) : gaussianMixtureParamSet v₁ M :=
  ⟨(v₀, η₀), hv₁₀, inferInstance, hη₀⟩

/-- `|√a − √b| ≤ |a − b| / √b` for `a ≥ 0`, `b > 0`. -/
private theorem abs_sqrt_sub_sqrt_le_of_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    |√a - √b| ≤ |a - b| / √b := by
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  rw [le_div_iff₀ hsb]
  have e : (√a - √b) * (√a + √b) = a - b := by
    have h1 := Real.mul_self_sqrt ha
    have h2 := Real.mul_self_sqrt hb.le
    nlinarith
  calc |√a - √b| * √b ≤ |√a - √b| * (√a + √b) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg a]) (abs_nonneg _)
    _ = |a - b| := by
        rw [← e, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]

/-- The distance of embedded parameters in `ℝ × ℓ^∞(H)` is controlled by
`gaussianMixtureDev = |v − v₀| + lipUnitDist η η₀`. -/
theorem norm_gaussianMixtureEmb_sub_le {v₁ M : ℝ} (q q₀ : gaussianMixtureParamSet v₁ M)
    (hv₀ : 0 < (q₀.1.1 : ℝ)) :
    ‖gaussianMixtureEmb q - gaussianMixtureEmb q₀‖ ≤
      ((√(q₀.1.1 : ℝ))⁻¹ + 1) * gaussianMixtureDev q₀.1.1 q₀.1.2 q.1 := by
  have := q.2.2.1
  have := q₀.2.2.1
  have ha : 0 ≤ dist q.1.1 q₀.1.1 := dist_nonneg
  have hb : 0 ≤ lipUnitDist q.1.2 q₀.1.2 := lipUnitDist_nonneg
  have hs : 0 < (√(q₀.1.1 : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hv₀)
  unfold gaussianMixtureDev
  rw [norm_prod_le_iff]
  constructor
  · rw [Prod.fst_sub, gaussianMixtureEmb_fst, gaussianMixtureEmb_fst, Real.norm_eq_abs]
    have h1 := abs_sqrt_sub_sqrt_le_of_pos (NNReal.coe_nonneg q.1.1) hv₀
    rw [← NNReal.dist_eq, div_eq_mul_inv, mul_comm] at h1
    nlinarith
  · refine lp.norm_le_of_forall_le (by positivity) fun h => ?_
    rw [Prod.snd_sub, FunLike.coe_sub, Pi.sub_apply, gaussianMixtureEmb_snd_apply,
      gaussianMixtureEmb_snd_apply, Real.norm_eq_abs]
    have h2 := abs_integral_sub_le_lipUnitDist (η := q.1.2) (η₀ := q₀.1.2) h.2
    nlinarith

variable (v₀ : ℝ≥0) [hv₀ : Fact (v₀ ≠ 0)] {η₀ : Measure ℝ} [IsProbabilityMeasure η₀] {v₁ M : ℝ}

/-- **`√n(Ψₙ − Ψ)(θ₀, η₀)` is bounded in probability** in `ℝ × ℓ^∞(H)`: the scores at the
truth form a Donsker class (a subclass of the class of (3.3.11)) with the integrable envelope
`|ℓ̇₀| + 2`, so the empirical process converges weakly in `ℓ^∞` and its norm is `O_P(1)`. -/
theorem exists_eventually_measure_norm_gaussianMixtureEmpProc_gt_le
    (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ R : ℝ, ∀ᶠ n in atTop, canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀)
      {ω | R < ‖gaussianMixtureEmpProc ((gaussianMixtureLaw v₀ η₀).prod η₀)
        (fun i : Fin n => canonSample i ω) (v₀, η₀)‖} ≤ ENNReal.ofReal γ := by
  have hM : 0 ≤ M := by
    obtain ⟨z₀, hz₀⟩ := hη₀.exists
    exact (abs_nonneg z₀).trans hz₀
  have hvp : (0 : ℝ) < v₀ := lt_of_le_of_ne v₀.2 (Ne.symm (by exact_mod_cast hv₀.out))
  have h0 : ((v₀, η₀) : ℝ≥0 × Measure ℝ) ∈ gaussianMixtureParamSet v₀ M :=
    ⟨le_rfl, inferInstance, hη₀⟩
  set P₀ := (gaussianMixtureLaw v₀ η₀).prod η₀ with hP₀
  have hD := isDonskerL2_gaussianMixtureScoreFullClass v₀ hη₀ hvp hM
  have hD0 : IsDonskerL2 P₀ (range (gaussianMixtureScore (v₀, η₀))) :=
    hD.mono (by rintro _ ⟨k, rfl⟩; exact gaussianMixtureScore_mem_fullClass h0 k)
  have : Nonempty (range (gaussianMixtureScore (v₀, η₀))) := ⟨⟨_, mem_range_self none⟩⟩
  have hfst : Measurable fun w : (Fin 1 → ℝ) × ℝ => w.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  have hFm : ∀ f ∈ range (gaussianMixtureScore (v₀, η₀)), Measurable f := by
    rintro _ ⟨k, rfl⟩
    cases k with
    | none => exact (measurable_gaussianScaleScore hv₀.out η₀).comp hfst
    | some h =>
      exact (((isDensityKernel_gaussianPDFReal hv₀.out).measurable_mixtureScoreOperator
        (η := η₀) (measurable_of_mem_lipUnitClass h.2)).comp hfst).add
        ((measurable_of_mem_lipUnitClass h.2).comp measurable_snd)
  have hℓ : Integrable (gaussianMixtureScore (v₀, η₀) none) P₀ :=
    (hD.1 _ (gaussianMixtureScore_mem_fullClass h0 none)).integrable one_le_two
  have hGi : Integrable (fun w => |gaussianMixtureScore (v₀, η₀) none w| + 2) P₀ :=
    hℓ.abs.add (integrable_const 2)
  have hG : ∀ f ∈ range (gaussianMixtureScore (v₀, η₀)), ∀ w,
      |f w| ≤ |gaussianMixtureScore (v₀, η₀) none w| + 2 := by
    rintro _ ⟨k, rfl⟩ w
    cases k with
    | none => linarith
    | some h =>
      have := abs_gaussianMixtureScore_some_le (v₀, η₀) h w
      have := abs_nonneg (gaussianMixtureScore (v₀, η₀) none w)
      linarith
  obtain ⟨ν, hν, -, hw, -⟩ := hD0.exists_weakConv hFm hGi hG
  have := hν
  obtain ⟨R, hR⟩ := hw.exists_eventually_measure_norm_gt_le hγ
  refine ⟨R, hR.mono fun n hn => (measure_mono fun ω hω => ?_).trans hn⟩
  simp only [mem_ofPred_eq] at hω ⊢
  refine hω.trans_le ((norm_prod_le_iff).2 ⟨?_, ?_⟩)
  · exact (Real.norm_eq_abs _).trans_le (abs_apply_le_norm
      (empProcLInf P₀ hGi hG (fun i : Fin n => canonSample i ω)) ⟨_, mem_range_self none⟩)
  · exact lp.norm_le_of_forall_le (norm_nonneg _) fun h => (Real.norm_eq_abs _).trans_le
      (abs_apply_le_norm (empProcLInf P₀ hGi hG (fun i : Fin n => canonSample i ω))
        ⟨_, mem_range_self (some h)⟩)

/-- The estimating equations against the score map: for `n ≥ 1` and `(v, η)` in the parameter
set, `√n Ψₙ(θ, η) = √n Ψ(θ, η) + √n(Ψₙ − Ψ)(θ, η)` coordinatewise, where `ΨE` is any map equal to
the book's `Ψ` at embedded parameters. -/
private theorem sqrt_mul_gaussianMixtureEstEq (hv₁ : 0 < v₁) (hv₁₀ : v₁ ≤ v₀)
    (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) {ΨE : ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass}
    (hΨ : IsGaussianMixtureScoreExt (gaussianMixtureParam v₀ η₀ hv₁₀ hη₀) ΨE)
    (q : gaussianMixtureParamSet v₁ M) {n : ℕ} (hn : 1 ≤ n)
    (y : Fin n → (Fin 1 → ℝ) × ℝ) (k : Option lipUnitClass) :
    √(n : ℝ) * gaussianMixtureEstEq y q.1 k =
      √(n : ℝ) * coordOpt (ΨE (gaussianMixtureEmb q)) k +
        coordOpt (gaussianMixtureEmpProc ((gaussianMixtureLaw v₀ η₀).prod η₀) y q.1) k := by
  have := q.2.2.1
  have hvq : q.1.1 ≠ 0 := fun h => by
    have := q.2.1
    rw [h, NNReal.coe_zero] at this
    linarith
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hns : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  have alg : ∀ S m c : ℝ, √(n : ℝ) * ((n : ℝ)⁻¹ * S - c) =
      √(n : ℝ) * (m - c) + (√(n : ℝ))⁻¹ * (S - n * m) := by
    intro S m c
    generalize √(n : ℝ) = s at hs hns ⊢
    rw [hns]
    field_simp
    ring
  rw [coordOpt_empProc, empProc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨h1, h2⟩ := hΨ q
  cases k with
  | none =>
    have e : (ΨE (gaussianMixtureEmb q)).1 =
        ∫ w, gaussianMixtureScore q.1 none w ∂((gaussianMixtureLaw v₀ η₀).prod η₀) := by
      rw [h1]
      exact (integral_gaussianMixtureLaw_prod_fst hv₀.out η₀ η₀ _).symm
    simp only [gaussianMixtureEstEq, coordOpt]
    rw [e]
    simpa using alg (∑ i, gaussianMixtureScore q.1 none (y i))
      (∫ w, gaussianMixtureScore q.1 none w ∂((gaussianMixtureLaw v₀ η₀).prod η₀)) 0
  | some h =>
    have e : (ΨE (gaussianMixtureEmb q)).2 h =
        ∫ w, gaussianMixtureScore q.1 (some h) w ∂((gaussianMixtureLaw v₀ η₀).prod η₀) -
          ∫ w, gaussianMixtureScore q.1 (some h) w
            ∂((gaussianMixtureLaw q.1.1 q.1.2).prod q.1.2) := by
      rw [h2 h]
      congr 1
      · exact (integral_gaussianMixtureLaw_prod hv₀.out η₀ η₀ (fun p =>
          mixtureScoreOperator (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 h p.1 +
            (h : ℝ → ℝ) p.2)).symm
      · exact (integral_gaussianMixtureLaw_prod hvq q.1.2 q.1.2 (fun p =>
          mixtureScoreOperator (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 h p.1 +
            (h : ℝ → ℝ) p.2)).symm
    simp only [gaussianMixtureEstEq, coordOpt]
    rw [e]
    have := alg (∑ i, gaussianMixtureScore q.1 (some h) (y i))
      (∫ w, gaussianMixtureScore q.1 (some h) w ∂((gaussianMixtureLaw v₀ η₀).prod η₀))
      (∫ w, gaussianMixtureScore q.1 (some h) w ∂((gaussianMixtureLaw q.1.1 q.1.2).prod q.1.2))
    exact this

end Linearization

section Linearization

variable (v₀ : ℝ≥0) [hv₀ : Fact (v₀ ≠ 0)] {η₀ : Measure ℝ} [IsProbabilityMeasure η₀] {v₁ M : ℝ}

/-- **Theorem 3.3.1, first assertion, for the normal location mixture of Example 3.3.10**
(pp. 418 and 422–427). Observe `(X₁, Y₁), (X₂, Y₂), …` i.i.d. from `P₀ = P_{θ₀,η₀} ⊗ η₀`, where
`P_{θ₀,η₀}` is the normal location mixture with variance `v₀ = θ₀²` and mixing law `η₀`
concentrated on `[−M, M]`, on the canonical sequence space. Let `(v̂ₙ, η̂ₙ)` (`v̂ₙ = θ̂ₙ²`) take
values in the parameter set `gaussianMixtureParamSet v₁ M` (`0 < v₁ ≤ v₀`) and assume, as
properties of the estimator:
* (approximate zero) `√n Ψₙ(θ̂ₙ, η̂ₙ) → 0` in outer probability in `ℝ × ℓ^∞(H)`, that is,
  `P*(∃ k, ε < √n |Ψₙ(θ̂ₙ, η̂ₙ)_k|) → 0` for every `ε > 0`, with the book's estimating
  equations `Ψₙ₁ = ℙₙℓ̇_{θ,η}` and `Ψₙ₂h = ℙₙA_{θ,η}h − P_{θ,η}A_{θ,η}h`
  (`gaussianMixtureEstEq`);
* (consistency) `|v̂ₙ − v₀| + lipUnitDist η̂ₙ η₀ → 0` in outer probability.
Then there is a bounded linear `L` on `ℝ × ℓ^∞(H)`, equal on differences of embedded parameters
to the book's derivative `Ψ̇₀` (p. 425; `IsGaussianMixtureDeriv`), with
`√n L(θ̂ₙ − θ₀, η̂ₙ − η₀) = −√n(Ψₙ − Ψ)(θ₀, η₀) + o_{P*}(1)` in `ℝ × ℓ^∞(H)`, where the
parameters are embedded by `(v, η) ↦ (√v, h ↦ ∫ h dη)` (`gaussianMixtureEmb`) and
`√n(Ψₙ − Ψ)(θ₀, η₀) = (𝔾ₙℓ̇₀, h ↦ 𝔾ₙA₀h)` (`gaussianMixtureEmpProc`). The library does not
show that the approximate-zero and consistency hypotheses hold together for any estimator (for
example, the maximum likelihood estimator).

Every model condition of Theorem 3.3.1 is discharged: (3.3.2) through Lemma 3.3.5 and (3.3.11)
(`tendsto_measure_gaussianMixture_sqrt_sub`), the weak convergence of `√n(Ψₙ − Ψ)(θ₀, η₀)` in
the `O_P(1)` form used by the proof
(`exists_eventually_measure_norm_gaussianMixtureEmpProc_gt_le`), the Fréchet differentiability
of `Ψ` and the continuous invertibility of `Ψ̇₀` on the parameter set
(`exists_invertibility_bound_gaussianMixture`), and `Ψ(θ₀, η₀) = 0`. The theorem applied is
`tendsto_measure_linearization_dirDiff`. -/
theorem tendsto_measure_linearization_gaussianMixture (hv₁ : 0 < v₁) (hv₁₀ : v₁ ≤ v₀)
    (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) {θh : ℕ → (ℕ → (Fin 1 → ℝ) × ℝ) → ℝ≥0 × Measure ℝ}
    (hθ : ∀ n ω, θh n ω ∈ gaussianMixtureParamSet v₁ M)
    (hzero : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀) {ω | ∃ k, ε <
        √(n : ℝ) * |gaussianMixtureEstEq (fun i : Fin n => canonSample i ω) (θh n ω) k|})
      atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀)
      {ω | ε < gaussianMixtureDev v₀ η₀ (θh n ω)}) atTop (𝓝 0)) :
    ∃ L : (ℝ × LInf lipUnitClass) →L[ℝ] (ℝ × LInf lipUnitClass),
      IsGaussianMixtureDeriv (gaussianMixtureParam v₀ η₀ hv₁₀ hη₀) L ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀)
        {ω | ε < ‖√(n : ℝ) • L (gaussianMixtureEmb ⟨θh n ω, hθ n ω⟩ -
            gaussianMixtureEmb (gaussianMixtureParam v₀ η₀ hv₁₀ hη₀)) +
          gaussianMixtureEmpProc ((gaussianMixtureLaw v₀ η₀).prod η₀)
            (fun i : Fin n => canonSample i ω) (v₀, η₀)‖}) atTop (𝓝 0) := by
  set q₀ := gaussianMixtureParam v₀ η₀ hv₁₀ hη₀ with hq₀
  set P₀ := (gaussianMixtureLaw v₀ η₀).prod η₀ with hP₀
  obtain ⟨ΨE, hΨ, L, hfd, hL, hinv⟩ := exists_invertibility_bound_gaussianMixture hv₁ q₀
  refine ⟨L, hL, ?_⟩
  have hvp : (0 : ℝ) < v₀ := lt_of_le_of_ne v₀.2 (Ne.symm (by exact_mod_cast hv₀.out))
  -- the random maps
  have : Nonempty (gaussianMixtureParamSet v₁ M) := ⟨q₀⟩
  set emb := gaussianMixtureEmb (v₁ := v₁) (M := M) with hemb
  set G : ∀ n : ℕ, (ℕ → (Fin 1 → ℝ) × ℝ) → ℝ≥0 × Measure ℝ → ℝ × LInf lipUnitClass :=
    fun n ω q => gaussianMixtureEmpProc P₀ (fun i : Fin n => canonSample i ω) q with hG
  set Ψn : ∀ n : ℕ, (ℕ → (Fin 1 → ℝ) × ℝ) → ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass :=
    fun n ω e => ΨE e + (√(n : ℝ))⁻¹ • G n ω (Function.invFun emb e).1 with hΨn
  have hinvq : ∀ q, Function.invFun emb (emb q) = q :=
    Function.leftInverse_invFun injective_gaussianMixtureEmb
  have hΨnq : ∀ n ω q, Ψn n ω (emb q) = ΨE (emb q) + (√(n : ℝ))⁻¹ • G n ω q.1 := by
    intro n ω q
    simp only [hΨn, hinvq]
  set θh' : ∀ n : ℕ, (ℕ → (Fin 1 → ℝ) × ℝ) → ℝ × LInf lipUnitClass :=
    fun n ω => emb ⟨θh n ω, hθ n ω⟩ with hθh'
  have hsmul : ∀ (n : ℕ) (a : ℝ × LInf lipUnitClass),
      ‖√(n : ℝ) • ((√(n : ℝ))⁻¹ • a)‖ ≤ ‖a‖ := by
    intro n a
    rw [smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rcases (Real.sqrt_nonneg (n : ℝ)).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [mul_inv_cancel₀ h0.ne']
  -- `Ψ(θ₀) = 0`
  have hzero0 : ΨE (emb q₀) = 0 := by
    obtain ⟨h1, h2⟩ := hΨ q₀
    refine Prod.ext ?_ ?_
    · rw [h1]
      exact integral_gaussianScaleScore_mul_eq_zero hv₀.out η₀
    · ext h
      rw [h2 h, sub_self]
      rfl
  -- the hypotheses of `tendsto_measure_linearization_dirDiff`
  have hr : ∀ᶠ n : ℕ in atTop, 0 < √(n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hθmem : ∀ n ω, θh' n ω ∈ range emb := fun n ω => mem_range_self _
  have hstoch : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P₀
      {ω | ε * (1 + √(n : ℝ) * ‖θh' n ω - emb q₀‖) < ‖√(n : ℝ) •
        ((Ψn n ω (θh' n ω) - ΨE (θh' n ω)) - (Ψn n ω (emb q₀) - ΨE (emb q₀)))‖})
      atTop (𝓝 0) := by
    intro ε hε
    have H := tendsto_measure_gaussianMixture_sqrt_sub v₀ hv₁ hv₁₀ hη₀ hθ hcons ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω ⊢
    rw [hΨnq, hΨnq, add_sub_cancel_left, add_sub_cancel_left, ← smul_sub] at hω
    have h1 : ε ≤ ε * (1 + √(n : ℝ) * ‖θh' n ω - emb q₀‖) :=
      le_mul_of_one_le_right hε.le
        (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    have h2 := (h1.trans_lt hω).trans_le (hsmul n _)
    obtain ⟨k, hk⟩ := (lt_norm_iff_exists_coordOpt _ hε.le).1 h2
    refine ⟨k, ?_⟩
    rwa [coordOpt_sub, coordOpt_empProc, coordOpt_empProc] at hk
  have hZbdd : ∀ γ : ℝ, 0 < γ → ∃ R : ℝ, ∀ᶠ n : ℕ in atTop, canonLaw P₀
      {ω | R < ‖√(n : ℝ) • (Ψn n ω (emb q₀) - ΨE (emb q₀))‖} ≤ ENNReal.ofReal γ := by
    intro γ hγ
    obtain ⟨R, hR⟩ := exists_eventually_measure_norm_gaussianMixtureEmpProc_gt_le v₀ hη₀ hγ
    refine ⟨R, hR.mono fun n hn => (measure_mono fun ω hω => ?_).trans hn⟩
    simp only [mem_ofPred_eq] at hω ⊢
    rw [hΨnq, add_sub_cancel_left] at hω
    exact hω.trans_le (hsmul n _)
  have hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => canonLaw P₀ {ω | ε < ‖√(n : ℝ) • Ψn n ω (θh' n ω)‖}) atTop
        (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hzero ε hε)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω ⊢
    obtain ⟨k, hk⟩ := (lt_norm_iff_exists_coordOpt _ hε.le).1 hω
    refine ⟨k, ?_⟩
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [hΨnq, smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, coordOpt_add,
      coordOpt_smul] at hk
    rw [← abs_of_pos hs, ← abs_mul,
      sqrt_mul_gaussianMixtureEstEq v₀ hv₁ hv₁₀ hη₀ hΨ ⟨θh n ω, hθ n ω⟩ hn]
    exact hk
  have hconsE : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => canonLaw P₀ {ω | ε < ‖θh' n ω - emb q₀‖}) atTop (𝓝 0) := by
    intro ε hε
    have hC : 0 < (√(v₀ : ℝ))⁻¹ + 1 := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hcons (ε / ((√(v₀ : ℝ))⁻¹ + 1)) (div_pos hε hC)) (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω ⊢
    have := norm_gaussianMixtureEmb_sub_le ⟨θh n ω, hθ n ω⟩ q₀ hvp
    rw [div_lt_iff₀ hC, mul_comm]
    exact hω.trans_le this
  have H := tendsto_measure_linearization_dirDiff (Ψn := Ψn) (Ψ := ΨE) hr hθmem hstoch hZbdd
    hfd hinv hzero0 hnear hconsE
  intro ε hε
  refine (H ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [hΨnq, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rfl

end Linearization

section NormalEquation

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} {p : 𝒳 → ℝ → ℝ} {η₀ : Measure ℝ}
  {M : ℝ} {E ℓ : 𝒳 → ℝ}

/-- A measurable function bounded almost everywhere is integrable for a finite measure. -/
private theorem integrable_of_ae_abs_le' {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ᵐ z ∂ν, |f z| ≤ C) : Integrable f ν :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (hC.mono fun z hz => by rwa [Real.norm_eq_abs])

private theorem measurable_mixtureAdjoint' (hp : IsDensityKernel μ p) [SFinite μ] {f : 𝒳 → ℝ}
    (hf : Measurable f) : Measurable (mixtureAdjoint μ p f) := by
  have h1 : Measurable fun q : ℝ × 𝒳 => f q.2 * p q.2 q.1 :=
    (hf.comp measurable_snd).mul (hp.measurable.comp (measurable_snd.prodMk measurable_fst))
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

private theorem abs_mixtureAdjoint_le' (hp : IsDensityKernel μ p) {f : 𝒳 → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (z : ℝ) : |mixtureAdjoint μ p f z| ≤ C := by
  have h1 : |mixtureAdjoint μ p f z| ≤ ∫ x, C * p x z ∂μ := by
    rw [← Real.norm_eq_abs, mixtureAdjoint]
    refine norm_integral_le_of_norm_le ((hp.integrable_left z).const_mul C)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg x z)]
    exact mul_le_mul_of_nonneg_right (hC x) (hp.nonneg x z)
  rwa [integral_const_mul, hp.integral_eq_one, mul_one] at h1

namespace MixtureInvertibilityHyp

variable (H : MixtureInvertibilityHyp μ p η₀ M E ℓ)
include H

/-- `B*₀ℓ̇₀` is bounded and Lipschitz on `[−M, M]`. -/
theorem exists_abs_mixtureAdjoint_score_le [IsProbabilityMeasure η₀] :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ (∀ z, |z| ≤ M → |mixtureAdjoint μ p ℓ z| ≤ C) ∧
      ∀ z z', |z| ≤ M → |z'| ≤ M →
        |mixtureAdjoint μ p ℓ z - mixtureAdjoint μ p ℓ z'| ≤ L * |z - z'| := by
  have hM : 0 ≤ M := by
    obtain ⟨z, hz⟩ := H.support.exists
    exact (abs_nonneg z).trans hz
  set L := ∫ x, |ℓ x * E x| ∂μ with hL
  have hL0 : 0 ≤ L := integral_nonneg fun x => abs_nonneg _
  have hlip : ∀ z z', |z| ≤ M → |z'| ≤ M →
      |mixtureAdjoint μ p ℓ z - mixtureAdjoint μ p ℓ z'| ≤ L * |z - z'| := by
    intro z z' hz hz'
    rw [mixtureAdjoint, mixtureAdjoint, ← integral_sub (H.integrable_score_kernel z hz)
      (H.integrable_score_kernel z' hz'), hL, ← integral_mul_const, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (H.integrable_score_env.abs.mul_const _)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (H.lipschitz x z z' hz hz').trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
  refine ⟨|mixtureAdjoint μ p ℓ 0| + L * M, L, add_nonneg (abs_nonneg _) (mul_nonneg hL0 hM), hL0,
    fun z hz => ?_, hlip⟩
  have h0 : |(0 : ℝ)| ≤ M := by rwa [abs_zero]
  have := hlip z 0 hz h0
  rw [sub_zero] at this
  have h2 : L * |z| ≤ L * M := mul_le_mul_of_nonneg_left hz hL0
  have h3 := abs_sub_abs_le_abs_sub (mixtureAdjoint μ p ℓ z) (mixtureAdjoint μ p ℓ 0)
  linarith

/-- **An affine image of `B*₀ℓ̇₀` in `H`**: some `g ∈ lipUnitClass` equals `a B*₀ℓ̇₀ + b` on
`[−M, M]` with `a > 0` (clamp to `[−M, M]`, shift and rescale). -/
theorem exists_mem_lipUnitClass_affine_adjoint [IsProbabilityMeasure η₀] :
    ∃ g ∈ lipUnitClass, ∃ a b : ℝ, 0 < a ∧
      ∀ z, |z| ≤ M → g z = a * mixtureAdjoint μ p ℓ z + b := by
  obtain ⟨C, L, hC, hL, hbd, hlip⟩ := H.exists_abs_mixtureAdjoint_score_le
  have hM : 0 ≤ M := by
    obtain ⟨z, hz⟩ := H.support.exists
    exact (abs_nonneg z).trans hz
  set D := 2 * C + L + 1 with hD
  have hD0 : 0 < D := by positivity
  set cl : ℝ → ℝ := fun z => max (-M) (min M z) with hcl
  have hclM : ∀ z, |cl z| ≤ M := fun z => by
    rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have hcl1 : LipschitzWith 1 cl := (LipschitzWith.id.const_min M).const_max (-M)
  have hclid : ∀ z, |z| ≤ M → cl z = z := fun z hz => by
    obtain ⟨h1, h2⟩ := abs_le.1 hz
    simp only [hcl, min_eq_right h2, max_eq_right h1]
  refine ⟨fun z => (mixtureAdjoint μ p ℓ (cl z) + C) / D, ⟨fun z => ?_, ?_⟩, D⁻¹, C / D,
    inv_pos.2 hD0, fun z hz => ?_⟩
  · have := abs_le.1 (hbd _ (hclM z))
    constructor
    · exact div_nonneg (by linarith) hD0.le
    · rw [div_le_one hD0]; linarith
  · refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hD0, NNReal.coe_one, one_mul,
      div_le_iff₀ hD0, add_sub_add_right_eq_sub]
    have h1 := hlip _ _ (hclM z) (hclM z')
    have h2 : |cl z - cl z'| ≤ |z - z'| := by
      have := hcl1.dist_le_mul z z'
      rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this
    have h3 : L * |cl z - cl z'| ≤ L * |z - z'| := mul_le_mul_of_nonneg_left h2 hL
    have h4 : L * |z - z'| ≤ |z - z'| * D := by
      have := abs_nonneg (z - z')
      nlinarith
    linarith
  · simp only [hclid z hz]
    field_simp

/-- **The normal equation for the least favourable direction.** For some `k ∈ H` and constants
`α, c`, `k + B*₀B₀k = αB*₀ℓ̇₀ + c` on `[−M, M]`, where `α − P₀(ℓ̇₀B₀k)/I₀ > 0`. Obtained from
`exists_mem_lipUnitClass_solution` with an affine image of `B*₀ℓ̇₀` on the right. -/
theorem exists_normal_equation [IsProbabilityMeasure η₀] [SigmaFinite μ] :
    ∃ k ∈ lipUnitClass, ∃ α c : ℝ,
      0 < α - (∫ x, mixtureScoreOperator p η₀ k x * (ℓ x * mixtureDensity p η₀ x) ∂μ) /
        ∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ ∧
      ∀ z, |z| ≤ M → k z + mixtureAdjoint μ p (mixtureScoreOperator p η₀ k) z =
        α * mixtureAdjoint μ p ℓ z + c := by
  obtain ⟨g, hg, a, b, ha, hgab⟩ := H.exists_mem_lipUnitClass_affine_adjoint
  obtain ⟨S, hS, hsol⟩ := H.exists_mem_lipUnitClass_solution
  obtain ⟨k, hk, hid⟩ := hsol g hg
  set d := ∫ x, mixtureScoreOperator p η₀ k x * (ℓ x * mixtureDensity p η₀ x) ∂μ
  set I := ∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x ∂μ
  refine ⟨k, hk, d / I + S⁻¹ * a, S⁻¹ * b + 1, by
    rw [add_sub_cancel_left]; exact mul_pos (inv_pos.2 hS) ha, fun z hz => ?_⟩
  have := hid z hz
  rw [hgab z hz] at this
  linear_combination this

/-- `ℓ̇₀p₀` is integrable. -/
theorem integrable_score_mul_density [IsProbabilityMeasure η₀] [SigmaFinite μ] :
    Integrable (fun x => ℓ x * mixtureDensity p η₀ x) μ := by
  refine (H.integrable_score_sq.add (H.kernel.integrable_mixtureDensity (η := η₀))).mono'
    (H.measurable_score.mul
      (H.kernel.measurable_mixtureDensity (η := η₀))).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hp0 := H.kernel.mixtureDensity_nonneg (η := η₀) x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0]
  have : |ℓ x| ≤ ℓ x ^ 2 + 1 := by nlinarith [abs_nonneg (ℓ x), sq_abs (ℓ x)]
  simp only [Pi.add_apply]
  nlinarith

/-- The score operator maps constants to themselves where `p₀ > 0`. -/
theorem mixtureScoreOperator_one (x : 𝒳) :
    mixtureScoreOperator p η₀ (fun _ => (1 : ℝ)) x = 1 := by
  have := H.pos x
  simp only [mixtureScoreOperator, one_mul]
  exact div_self this.ne'

/-- `B₀` is affine on bounded measurable functions: `B₀(a(k − b)) = a(B₀k − b)` (uses
`p₀ > 0`). -/
theorem mixtureScoreOperator_affine {k : ℝ → ℝ} (hkm : Measurable k) {C : ℝ}
    (hkC : ∀ z, |k z| ≤ C) (a b : ℝ) (x : 𝒳) :
    mixtureScoreOperator p η₀ (fun z => a * (k z - b)) x =
      a * (mixtureScoreOperator p η₀ k x - b) := by
  have hD : ∫ z, p x z ∂η₀ ≠ 0 := (H.pos x).ne'
  have hint : Integrable (fun z => p x z) η₀ := Integrable.of_integral_ne_zero hD
  have hpm : Measurable fun z => p x z :=
    H.kernel.measurable.comp (measurable_const.prodMk measurable_id)
  have hkp : Integrable (fun z => k z * p x z) η₀ :=
    hint.bdd_mul hkm.aestronglyMeasurable
      (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hkC z))
  have e : ∫ z, a * (k z - b) * p x z ∂η₀ =
      a * ∫ z, k z * p x z ∂η₀ - a * b * ∫ z, p x z ∂η₀ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hkp.const_mul a)
      (hint.const_mul (a * b))]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  simp only [mixtureScoreOperator]
  rw [e]
  field_simp

/-- `B*₀` is affine on bounded measurable functions: `B*₀(a(f − b)) = a(B*₀f − b)` (uses
`∫ p(x | z) dμ(x) = 1`). -/
theorem mixtureAdjoint_affine {f : 𝒳 → ℝ} (hfm : Measurable f) {C : ℝ}
    (hfC : ∀ x, |f x| ≤ C) (a b : ℝ) (z : ℝ) :
    mixtureAdjoint μ p (fun x => a * (f x - b)) z = a * (mixtureAdjoint μ p f z - b) := by
  have hint : Integrable (fun x => p x z) μ := H.kernel.integrable_left z
  have hfp : Integrable (fun x => f x * p x z) μ :=
    hint.bdd_mul hfm.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hfC x))
  simp only [mixtureAdjoint]
  rw [integral_congr_ae (g := fun x => a * (f x * p x z) - a * b * p x z)
      (Eventually.of_forall fun x => by ring),
    integral_sub (hfp.const_mul a) (hint.const_mul (a * b)), integral_const_mul,
    integral_const_mul, H.kernel.integral_eq_one, mul_one, mul_sub]

/-- `B₀` is additive on bounded measurable functions (uses `p₀ > 0`). -/
theorem mixtureScoreOperator_sub {g₁ g₂ : ℝ → ℝ} (hm₁ : Measurable g₁) (hm₂ : Measurable g₂)
    {C : ℝ} (hb₁ : ∀ z, |g₁ z| ≤ C) (hb₂ : ∀ z, |g₂ z| ≤ C) (x : 𝒳) :
    mixtureScoreOperator p η₀ (fun z => g₁ z - g₂ z) x =
      mixtureScoreOperator p η₀ g₁ x - mixtureScoreOperator p η₀ g₂ x := by
  have hD : ∫ z, p x z ∂η₀ ≠ 0 := (H.pos x).ne'
  have hint : Integrable (fun z => p x z) η₀ := Integrable.of_integral_ne_zero hD
  have i₁ : Integrable (fun z => g₁ z * p x z) η₀ :=
    hint.bdd_mul hm₁.aestronglyMeasurable
      (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hb₁ z))
  have i₂ : Integrable (fun z => g₂ z * p x z) η₀ :=
    hint.bdd_mul hm₂.aestronglyMeasurable
      (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hb₂ z))
  simp only [mixtureScoreOperator]
  rw [integral_congr_ae (g := fun z => g₁ z * p x z - g₂ z * p x z)
    (Eventually.of_forall fun z => by ring), integral_sub i₁ i₂, sub_div]

/-- `B*₀` is additive on bounded measurable functions. -/
theorem mixtureAdjoint_sub {f₁ f₂ : 𝒳 → ℝ} (hm₁ : Measurable f₁) (hm₂ : Measurable f₂)
    {C : ℝ} (hb₁ : ∀ x, |f₁ x| ≤ C) (hb₂ : ∀ x, |f₂ x| ≤ C) (z : ℝ) :
    mixtureAdjoint μ p (fun x => f₁ x - f₂ x) z =
      mixtureAdjoint μ p f₁ z - mixtureAdjoint μ p f₂ z := by
  have hint : Integrable (fun x => p x z) μ := H.kernel.integrable_left z
  have i₁ : Integrable (fun x => f₁ x * p x z) μ :=
    hint.bdd_mul hm₁.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb₁ x))
  have i₂ : Integrable (fun x => f₂ x * p x z) μ :=
    hint.bdd_mul hm₂.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb₂ x))
  simp only [mixtureAdjoint]
  rw [integral_congr_ae (g := fun x => f₁ x * p x z - f₂ x * p x z)
    (Eventually.of_forall fun x => by ring), integral_sub i₁ i₂]

/-- **Injectivity of `I + B*₀B₀` on `[−M, M]`** (p. 427): if a bounded measurable `g` satisfies
`g + B*₀B₀g = 0` on `[−M, M]`, then `g = 0` on `[−M, M]`. Integrating the equation against
`g dη₀` gives `∫ g² dη₀ + P₀(B₀g)² = 0`, so `g = 0` `η₀`-a.e.; then `B₀g ≡ 0`, hence
`B*₀B₀g ≡ 0`, and the equation gives `g = 0` pointwise. -/
theorem eq_zero_of_add_adjoint_eq_zero [IsProbabilityMeasure η₀] [SigmaFinite μ] {g : ℝ → ℝ}
    (hgm : Measurable g) {C : ℝ} (hgC : ∀ z, |g z| ≤ C)
    (heq : ∀ z, |z| ≤ M →
      g z + mixtureAdjoint μ p (mixtureScoreOperator p η₀ g) z = 0) :
    ∀ z, |z| ≤ M → g z = 0 := by
  set u := mixtureScoreOperator p η₀ g with hu
  set p0 := mixtureDensity p η₀ with hp0
  have hum : Measurable u := H.kernel.measurable_mixtureScoreOperator hgm
  have hu1 : ∀ x, |u x| ≤ C := H.kernel.abs_mixtureScoreOperator_le hgC
  have hp0n : ∀ x, 0 ≤ p0 x := fun x => H.kernel.mixtureDensity_nonneg x
  have hup : Integrable (fun x => u x * p0 x) μ :=
    ((H.kernel.integrable_mixtureDensity (η := η₀)).const_mul C).mono'
      (hum.mul (H.kernel.measurable_mixtureDensity (η := η₀))).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0n x)]
        exact mul_le_mul_of_nonneg_right (hu1 x) (hp0n x))
  have A1 : ∫ x, u x * u x * p0 x ∂μ = ∫ z, g z * mixtureAdjoint μ p u z ∂η₀ :=
    H.kernel.integral_mul_mixtureScoreOperator_mul hum hup hgm hgC
  have e : ∫ z, g z * mixtureAdjoint μ p u z ∂η₀ = -∫ z, g z ^ 2 ∂η₀ := by
    rw [← integral_neg]
    refine integral_congr_ae (H.support.mono fun z hz => ?_)
    have := heq z hz
    simp only
    rw [eq_neg_of_add_eq_zero_right this]
    ring
  have i2 : Integrable (fun z => g z ^ 2) η₀ :=
    integrable_of_ae_abs_le' (C := C ^ 2) (hgm.pow_const 2) (Eventually.of_forall fun z => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgC z) 2)
  have n1 : 0 ≤ ∫ x, u x * u x * p0 x ∂μ :=
    integral_nonneg fun x => mul_nonneg (mul_self_nonneg _) (hp0n x)
  have n2 : 0 ≤ ∫ z, g z ^ 2 ∂η₀ := integral_nonneg fun z => sq_nonneg _
  have h0 : ∫ z, g z ^ 2 ∂η₀ = 0 := by linarith
  have hae : ∀ᵐ z ∂η₀, g z = 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (g z)) i2).1 h0
    exact this.mono fun z hz => pow_eq_zero_iff (n := 2) two_ne_zero |>.1 hz
  have hu0 : ∀ x, u x = 0 := fun x => by
    rw [hu, mixtureScoreOperator, integral_congr_ae (g := fun _ => (0 : ℝ))
      (hae.mono fun z hz => by simp only [hz, zero_mul]), integral_zero, zero_div]
  intro z hz
  have := heq z hz
  have hB : mixtureAdjoint μ p u z = 0 := by
    simp only [mixtureAdjoint, hu0, zero_mul, integral_zero]
  rw [hB, add_zero] at this
  exact this

/-- **Uniqueness of the solution of the normal equation** on `[−M, M]`: two bounded measurable
solutions of `h + B*₀B₀h = B*₀ℓ̇₀` on `[−M, M]` agree on `[−M, M]`. -/
theorem eq_of_normal_equation [IsProbabilityMeasure η₀] [SigmaFinite μ] {h₁ h₂ : ℝ → ℝ}
    (hm₁ : Measurable h₁) (hm₂ : Measurable h₂) {C : ℝ} (hb₁ : ∀ z, |h₁ z| ≤ C)
    (hb₂ : ∀ z, |h₂ z| ≤ C)
    (heq₁ : ∀ z, |z| ≤ M → h₁ z + mixtureAdjoint μ p (mixtureScoreOperator p η₀ h₁) z =
      mixtureAdjoint μ p ℓ z)
    (heq₂ : ∀ z, |z| ≤ M → h₂ z + mixtureAdjoint μ p (mixtureScoreOperator p η₀ h₂) z =
      mixtureAdjoint μ p ℓ z) :
    ∀ z, |z| ≤ M → h₁ z = h₂ z := by
  have hB : mixtureScoreOperator p η₀ (fun z => h₁ z - h₂ z) =
      fun x => mixtureScoreOperator p η₀ h₁ x - mixtureScoreOperator p η₀ h₂ x :=
    funext fun x => H.mixtureScoreOperator_sub hm₁ hm₂ hb₁ hb₂ x
  have hzero := H.eq_zero_of_add_adjoint_eq_zero (g := fun z => h₁ z - h₂ z) (hm₁.sub hm₂)
    (C := C + C) (fun z => (abs_sub _ _).trans (add_le_add (hb₁ z) (hb₂ z))) (fun z hz => by
      rw [hB, H.mixtureAdjoint_sub (H.kernel.measurable_mixtureScoreOperator hm₁)
        (H.kernel.measurable_mixtureScoreOperator hm₂)
        (H.kernel.abs_mixtureScoreOperator_le hb₁) (H.kernel.abs_mixtureScoreOperator_le hb₂)]
      linear_combination heq₁ z hz - heq₂ z hz)
  exact fun z hz => sub_eq_zero.1 (hzero z hz)

/-- **The normal equation integrated against a mixing law** on `[−M, M]`:
`∫ k dν + ∫ B*₀B₀k dν = α ∫ B*₀ℓ̇₀ dν + c`. -/
theorem integral_normal_equation [IsProbabilityMeasure η₀] [SigmaFinite μ] {k : ℝ → ℝ}
    (hk : k ∈ lipUnitClass) {α c : ℝ}
    (heq : ∀ z, |z| ≤ M → k z + mixtureAdjoint μ p (mixtureScoreOperator p η₀ k) z =
      α * mixtureAdjoint μ p ℓ z + c)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ᵐ z ∂ν, |z| ≤ M) :
    ∫ z, k z ∂ν + ∫ z, mixtureAdjoint μ p (mixtureScoreOperator p η₀ k) z ∂ν =
      α * ∫ z, mixtureAdjoint μ p ℓ z ∂ν + c := by
  obtain ⟨C, L, -, -, hbd, -⟩ := H.exists_abs_mixtureAdjoint_score_le
  have hkm : Measurable k := measurable_of_mem_lipUnitClass hk
  have hk1 : ∀ z, |k z| ≤ 1 := abs_le_one_of_mem_lipUnitClass hk
  have hum : Measurable (mixtureScoreOperator p η₀ k) :=
    H.kernel.measurable_mixtureScoreOperator hkm
  have hu1 : ∀ x, |mixtureScoreOperator p η₀ k x| ≤ 1 := H.kernel.abs_mixtureScoreOperator_le hk1
  have i1 : Integrable k ν := integrable_of_ae_abs_le' hkm (Eventually.of_forall hk1)
  have i2 : Integrable (mixtureAdjoint μ p (mixtureScoreOperator p η₀ k)) ν :=
    integrable_of_ae_abs_le' (measurable_mixtureAdjoint' H.kernel hum)
      (Eventually.of_forall (abs_mixtureAdjoint_le' H.kernel hu1))
  have i3 : Integrable (mixtureAdjoint μ p ℓ) ν :=
    integrable_of_ae_abs_le' (measurable_mixtureAdjoint' H.kernel H.measurable_score)
      (hν.mono fun z hz => hbd z hz)
  have e : ∫ z, α * mixtureAdjoint μ p ℓ z + c ∂ν = α * ∫ z, mixtureAdjoint μ p ℓ z ∂ν + c := by
    rw [integral_add (i3.const_mul α) (integrable_const c), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  rw [← integral_add i1 i2, ← e]
  exact integral_congr_ae (hν.mono fun z hz => heq z hz)

/-- **The normal equation integrated against `k dη₀` and `dη₀`**: with `u = B₀k`,
`m = ∫ k dη₀` and `d = P₀(u ℓ̇₀)`, `∫ k² dη₀ + P₀u² = αd + cm` and `2m = c`. -/
theorem integral_sq_add_integral_sq_of_normal_equation [IsProbabilityMeasure η₀] [SigmaFinite μ]
    {k : ℝ → ℝ} (hk : k ∈ lipUnitClass) {α c : ℝ}
    (heq : ∀ z, |z| ≤ M → k z + mixtureAdjoint μ p (mixtureScoreOperator p η₀ k) z =
      α * mixtureAdjoint μ p ℓ z + c) :
    ∫ z, k z ^ 2 ∂η₀ + ∫ x, mixtureScoreOperator p η₀ k x ^ 2 * mixtureDensity p η₀ x ∂μ =
      α * ∫ x, mixtureScoreOperator p η₀ k x * (ℓ x * mixtureDensity p η₀ x) ∂μ +
        c * ∫ z, k z ∂η₀ ∧ 2 * ∫ z, k z ∂η₀ = c := by
  obtain ⟨C, L, -, -, hbd, -⟩ := H.exists_abs_mixtureAdjoint_score_le
  set u := mixtureScoreOperator p η₀ k with hu
  set p0 := mixtureDensity p η₀ with hp0
  have hkm : Measurable k := measurable_of_mem_lipUnitClass hk
  have hk1 : ∀ z, |k z| ≤ 1 := abs_le_one_of_mem_lipUnitClass hk
  have hum : Measurable u := H.kernel.measurable_mixtureScoreOperator hkm
  have hu1 : ∀ x, |u x| ≤ 1 := H.kernel.abs_mixtureScoreOperator_le hk1
  have hp0i : Integrable p0 μ := H.kernel.integrable_mixtureDensity (η := η₀)
  have hup : Integrable (fun x => u x * p0 x) μ :=
    hp0i.mono' (hum.mul (H.kernel.measurable_mixtureDensity (η := η₀))).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.kernel.mixtureDensity_nonneg x)]
        exact mul_le_of_le_one_left (H.kernel.mixtureDensity_nonneg x) (hu1 x))
  have hℓp := H.integrable_score_mul_density
  -- adjoint identities
  have A1 : ∫ x, u x * u x * p0 x ∂μ = ∫ z, k z * mixtureAdjoint μ p u z ∂η₀ :=
    H.kernel.integral_mul_mixtureScoreOperator_mul hum hup hkm hk1
  have A2 : ∫ x, ℓ x * u x * p0 x ∂μ = ∫ z, k z * mixtureAdjoint μ p ℓ z ∂η₀ :=
    H.kernel.integral_mul_mixtureScoreOperator_mul H.measurable_score hℓp hkm hk1
  have A3 : ∫ x, u x * p0 x ∂μ = ∫ z, mixtureAdjoint μ p u z ∂η₀ := by
    have := H.kernel.integral_mul_mixtureScoreOperator_mul hum hup (h := fun _ => (1 : ℝ))
      measurable_const (C := 1) (fun _ => by rw [abs_one])
    simp only [H.mixtureScoreOperator_one, mul_one, one_mul] at this
    exact this
  have A4 : ∫ x, ℓ x * p0 x ∂μ = ∫ z, mixtureAdjoint μ p ℓ z ∂η₀ := by
    have := H.kernel.integral_mul_mixtureScoreOperator_mul H.measurable_score hℓp
      (h := fun _ => (1 : ℝ)) measurable_const (C := 1) (fun _ => by rw [abs_one])
    simp only [H.mixtureScoreOperator_one, mul_one, one_mul] at this
    exact this
  have hum1 : ∫ x, u x * p0 x ∂μ = ∫ z, k z ∂η₀ :=
    H.kernel.integral_mixtureScoreOperator_mul hkm hk1
  -- integrability on `η₀`
  have iB : ∀ z, |mixtureAdjoint μ p u z| ≤ 1 := abs_mixtureAdjoint_le' H.kernel hu1
  have mB : Measurable (mixtureAdjoint μ p u) := measurable_mixtureAdjoint' H.kernel hum
  have mℓ : Measurable (mixtureAdjoint μ p ℓ) :=
    measurable_mixtureAdjoint' H.kernel H.measurable_score
  have i1 : Integrable (fun z => k z ^ 2) η₀ :=
    integrable_of_ae_abs_le' (hkm.pow_const 2) (Eventually.of_forall fun z => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hk1 z))
  have i2 : Integrable (fun z => k z * mixtureAdjoint μ p u z) η₀ :=
    integrable_of_ae_abs_le' (C := 1 * 1) (hkm.mul mB) (Eventually.of_forall fun z => by
      rw [abs_mul]; exact mul_le_mul (hk1 z) (iB z) (abs_nonneg _) zero_le_one)
  have i3 : Integrable (fun z => k z * mixtureAdjoint μ p ℓ z) η₀ :=
    integrable_of_ae_abs_le' (C := 1 * C) (hkm.mul mℓ) (H.support.mono fun z hz => by
      rw [abs_mul]
      exact mul_le_mul (hk1 z) (hbd z hz) (abs_nonneg _) zero_le_one)
  have i4 : Integrable k η₀ := integrable_of_ae_abs_le' hkm (Eventually.of_forall hk1)
  have hint1 : ∫ z, (k z + mixtureAdjoint μ p u z) * k z ∂η₀ =
      ∫ z, (α * mixtureAdjoint μ p ℓ z + c) * k z ∂η₀ :=
    integral_congr_ae (H.support.mono fun z hz => by simp only; rw [heq z hz])
  have e1 : ∫ z, (k z + mixtureAdjoint μ p u z) * k z ∂η₀ =
      ∫ z, k z ^ 2 ∂η₀ + ∫ x, u x * u x * p0 x ∂μ := by
    rw [A1, ← integral_add i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have e2 : ∫ z, (α * mixtureAdjoint μ p ℓ z + c) * k z ∂η₀ =
      α * ∫ x, ℓ x * u x * p0 x ∂μ + c * ∫ z, k z ∂η₀ := by
    rw [A2, ← integral_const_mul, ← integral_const_mul, ← integral_add (i3.const_mul α)
      (i4.const_mul c)]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have hn := H.integral_normal_equation hk heq η₀ H.support
  have e3 : ∫ z, mixtureAdjoint μ p u z ∂η₀ = ∫ z, k z ∂η₀ := by
    rw [← hum1, A3]
  have e4 : ∫ z, mixtureAdjoint μ p ℓ z ∂η₀ = 0 := by
    rw [← A4]; exact H.mean_zero
  rw [e3, e4, mul_zero, zero_add] at hn
  refine ⟨?_, by linarith⟩
  have hsq : ∫ x, u x ^ 2 * p0 x ∂μ = ∫ x, u x * u x * p0 x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have hd : ∫ x, u x * (ℓ x * p0 x) ∂μ = ∫ x, ℓ x * u x * p0 x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [hsq, hd]
  linarith [hint1, e1, e2]

end MixtureInvertibilityHyp

end NormalEquation

section Efficient

/-- **The residual of the `θ`-score** in Example 3.3.10 for a nuisance direction `h`:
`ℓ̇₀(x) − A₀h(x, y)`, with `A₀h = B₀h(x) + h(y)`, at the truth `(v₀, η₀)` (`θ₀² = v₀`). For
`h = (A*₀A₀)⁻¹A*₀ℓ̇₀` this is the efficient score `ℓ̇₀ − A₀(A*₀A₀)⁻¹A*₀ℓ̇₀` of p. 427. -/
noncomputable def gaussianMixtureEffScore (v₀ : ℝ≥0) (η₀ : Measure ℝ) (h : ℝ → ℝ)
    (w : (Fin 1 → ℝ) × ℝ) : ℝ :=
  gaussianScaleScore v₀ η₀ (w.1 0) -
    (mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h (w.1 0) + h w.2)

variable (v₀ : ℝ≥0) [hv₀ : Fact (v₀ ≠ 0)] {η₀ : Measure ℝ} [IsProbabilityMeasure η₀] {M : ℝ}

/-- **The variance of `βℓ̇₀ − A₀k` under `P₀`** for `k ∈ lipUnitClass`: with `u = B₀k`,
`I₀ = P₀ℓ̇₀²`, `d = P₀(uℓ̇₀)` and `m = ∫ k dη₀`,
`Var_{P₀}(βℓ̇₀ − A₀k) = β²I₀ − 2βd + P₀u² + ∫ k² dη₀ − 2m²`. Here `P₀ = P_{v₀,η₀} ⊗ η₀` is the
law of `(X, Y)`; `X` and `Y` are independent under `P₀`. -/
theorem variance_gaussianMixture_score_sub (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) {k : ℝ → ℝ}
    (hk : k ∈ lipUnitClass) (β : ℝ) :
    Var[fun w : (Fin 1 → ℝ) × ℝ => β * gaussianScaleScore v₀ η₀ (w.1 0) -
        (mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ k (w.1 0) + k w.2);
      (gaussianMixtureLaw v₀ η₀).prod η₀] =
    β ^ 2 * (∫ x, gaussianScaleScore v₀ η₀ x ^ 2 *
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) -
      2 * β * (∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ k x *
        (gaussianScaleScore v₀ η₀ x * mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x)) +
      ((∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ k x ^ 2 *
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) + ∫ z, k z ^ 2 ∂η₀ -
        2 * (∫ z, k z ∂η₀) ^ 2) := by
  have hv : v₀ ≠ 0 := hv₀.out
  have hvp : (0 : ℝ) < v₀ := lt_of_le_of_ne v₀.2 (Ne.symm (by exact_mod_cast hv))
  have hM : 0 ≤ M := by
    obtain ⟨z, hz⟩ := hη₀.exists
    exact (abs_nonneg z).trans hz
  obtain ⟨E, H⟩ := mixtureInvertibilityHyp_gaussian hv hη₀
  have hkm : Measurable k := measurable_of_mem_lipUnitClass hk
  have hk1 : ∀ z, |k z| ≤ 1 := abs_le_one_of_mem_lipUnitClass hk
  have hum : Measurable (mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ k) :=
    H.kernel.measurable_mixtureScoreOperator hkm
  have hu1 : ∀ x, |mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ k x| ≤ 1 :=
    H.kernel.abs_mixtureScoreOperator_le hk1
  have hum1 : ∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ k x *
      mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x = ∫ z, k z ∂η₀ :=
    H.kernel.integral_mixtureScoreOperator_mul hkm hk1
  have hmean := H.mean_zero
  set P₀ := (gaussianMixtureLaw v₀ η₀).prod η₀ with hP₀
  set p : ℝ → ℝ → ℝ := fun x z => gaussianPDFReal z v₀ x with hp
  set ℓ := gaussianScaleScore v₀ η₀ with hℓ
  set u := mixtureScoreOperator p η₀ k with hu
  set p0 := mixtureDensity p η₀ with hp0
  set L : (Fin 1 → ℝ) × ℝ → ℝ := fun w => ℓ (w.1 0) with hL
  set U : (Fin 1 → ℝ) × ℝ → ℝ := fun w => u (w.1 0) with hU
  set K : (Fin 1 → ℝ) × ℝ → ℝ := fun w => k w.2 with hK
  have hq : ((v₀, η₀) : ℝ≥0 × Measure ℝ) ∈ gaussianMixtureParamSet (v₀ : ℝ) M :=
    ⟨le_rfl, inferInstance, hη₀⟩
  have hL2 : MemLp L 2 P₀ :=
    (isDonskerL2_gaussianMixtureScoreFullClass v₀ hη₀ hvp hM).1 _
      (gaussianMixtureScore_mem_fullClass hq none)
  have hπ : Measurable fun w : (Fin 1 → ℝ) × ℝ => w.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  have hUm : Measurable U := hum.comp hπ
  have hKm : Measurable K := hkm.comp measurable_snd
  have hU1 : ∀ᵐ w ∂P₀, ‖U w‖ ≤ 1 :=
    Eventually.of_forall fun w => (Real.norm_eq_abs _).trans_le (hu1 _)
  have hK1 : ∀ᵐ w ∂P₀, ‖K w‖ ≤ 1 :=
    Eventually.of_forall fun w => (Real.norm_eq_abs _).trans_le (hk1 _)
  have hU2 : MemLp U 2 P₀ := MemLp.of_bound hUm.aestronglyMeasurable 1 hU1
  have hK2 : MemLp K 2 P₀ := MemLp.of_bound hKm.aestronglyMeasurable 1 hK1
  have hF2 : MemLp (fun w => β * L w - (U w + K w)) 2 P₀ :=
    (hL2.const_mul β).sub (hU2.add hK2)
  have hL1 : Integrable L P₀ := hL2.integrable one_le_two
  have iU : Integrable U P₀ := hU2.integrable one_le_two
  have iK : Integrable K P₀ := hK2.integrable one_le_two
  have iLL : Integrable (fun w => L w ^ 2) P₀ := hL2.integrable_sq
  have iUU : Integrable (fun w => U w ^ 2) P₀ := hU2.integrable_sq
  have iKK : Integrable (fun w => K w ^ 2) P₀ := hK2.integrable_sq
  have iLU : Integrable (fun w => L w * U w) P₀ := hL1.mul_bdd hUm.aestronglyMeasurable hU1
  have iLK : Integrable (fun w => L w * K w) P₀ := hL1.mul_bdd hKm.aestronglyMeasurable hK1
  have iUK : Integrable (fun w => U w * K w) P₀ := iU.mul_bdd hKm.aestronglyMeasurable hK1
  -- the moments
  have fL : ∫ w, L w ∂P₀ = 0 :=
    (integral_gaussianMixtureLaw_prod_fst hv η₀ η₀ ℓ).trans hmean
  have fLL : ∫ w, L w ^ 2 ∂P₀ = ∫ x, ℓ x ^ 2 * p0 x :=
    integral_gaussianMixtureLaw_prod_fst hv η₀ η₀ (fun x => ℓ x ^ 2)
  have fLU : ∫ w, L w * U w ∂P₀ = ∫ x, u x * (ℓ x * p0 x) :=
    (integral_gaussianMixtureLaw_prod_fst hv η₀ η₀ (fun x => ℓ x * u x)).trans
      (integral_congr_ae (Eventually.of_forall fun x => by ring))
  have fUU : ∫ w, U w ^ 2 ∂P₀ = ∫ x, u x ^ 2 * p0 x :=
    integral_gaussianMixtureLaw_prod_fst hv η₀ η₀ (fun x => u x ^ 2)
  have fU : ∫ w, U w ∂P₀ = ∫ z, k z ∂η₀ :=
    (integral_gaussianMixtureLaw_prod_fst hv η₀ η₀ u).trans hum1
  have fK : ∫ w, K w ∂P₀ = ∫ z, k z ∂η₀ := by
    rw [hK, integral_fun_snd k, probReal_univ, one_smul]
  have fKK : ∫ w, K w ^ 2 ∂P₀ = ∫ z, k z ^ 2 ∂η₀ := by
    rw [hK, integral_fun_snd (fun z => k z ^ 2), probReal_univ, one_smul]
  have hmarg : ∀ f : ℝ → ℝ, ∫ x, f (x 0) ∂(gaussianMixtureLaw v₀ η₀) = ∫ w, f (w.1 0) ∂P₀ :=
    fun f => by rw [hP₀, integral_fun_fst (fun x : Fin 1 → ℝ => f (x 0)), probReal_univ,
      one_smul]
  have fLK : ∫ w, L w * K w ∂P₀ = 0 := by
    rw [hL, hK, integral_prod_mul (fun x : Fin 1 → ℝ => ℓ (x 0)) k, hmarg ℓ]
    rw [show ∫ w, ℓ (w.1 0) ∂P₀ = 0 from fL, zero_mul]
  have fUK : ∫ w, U w * K w ∂P₀ = (∫ z, k z ∂η₀) * ∫ z, k z ∂η₀ := by
    rw [hU, hK, integral_prod_mul (fun x : Fin 1 → ℝ => u (x 0)) k, hmarg u]
    rw [show ∫ w, u (w.1 0) ∂P₀ = ∫ z, k z ∂η₀ from fU]
  -- expansion
  have i2 : Integrable (fun w => β ^ 2 * L w ^ 2 - 2 * β * (L w * U w)) P₀ :=
    (iLL.const_mul _).sub (iLU.const_mul _)
  have i3 : Integrable (fun w => β ^ 2 * L w ^ 2 - 2 * β * (L w * U w) -
      2 * β * (L w * K w)) P₀ := i2.sub (iLK.const_mul _)
  have i4 : Integrable (fun w => β ^ 2 * L w ^ 2 - 2 * β * (L w * U w) -
      2 * β * (L w * K w) + U w ^ 2) P₀ := i3.add iUU
  have i5 : Integrable (fun w => β ^ 2 * L w ^ 2 - 2 * β * (L w * U w) -
      2 * β * (L w * K w) + U w ^ 2 + 2 * (U w * K w)) P₀ := i4.add (iUK.const_mul _)
  have expand : ∫ w, (β * L w - (U w + K w)) ^ 2 ∂P₀ =
      β ^ 2 * ∫ w, L w ^ 2 ∂P₀ - 2 * β * ∫ w, L w * U w ∂P₀ -
        2 * β * ∫ w, L w * K w ∂P₀ + ∫ w, U w ^ 2 ∂P₀ + 2 * ∫ w, U w * K w ∂P₀ +
        ∫ w, K w ^ 2 ∂P₀ := by
    rw [integral_congr_ae (g := fun w => β ^ 2 * L w ^ 2 - 2 * β * (L w * U w) -
      2 * β * (L w * K w) + U w ^ 2 + 2 * (U w * K w) + K w ^ 2)
      (Eventually.of_forall fun w => by ring)]
    rw [integral_add i5 iKK, integral_add i4 (iUK.const_mul _), integral_add i3 iUU,
      integral_sub i2 (iLK.const_mul _), integral_sub (iLL.const_mul _) (iLU.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have mean : ∫ w, (β * L w - (U w + K w)) ∂P₀ =
      β * ∫ w, L w ∂P₀ - (∫ w, U w ∂P₀ + ∫ w, K w ∂P₀) := by
    have iUK' : Integrable (fun w => U w + K w) P₀ := iU.add iK
    rw [integral_sub (hL1.const_mul β) iUK', integral_const_mul, integral_add iU iK]
  rw [variance_eq_sub hF2]
  change ∫ w, (β * L w - (U w + K w)) ^ 2 ∂P₀ - (∫ w, (β * L w - (U w + K w)) ∂P₀) ^ 2 = _
  rw [expand, mean, fL, fLL, fLU, fUU, fU, fK, fKK, fLK, fUK]
  ring

/-- **The efficient information of Example 3.3.10 is positive** (p. 427). There are
`k ∈ lipUnitClass`, `α > 0` and `c` with `k + B*₀B₀k = αB*₀ℓ̇₀ + c` on `[−M, M]`, and then
`Var_{P₀}(αℓ̇₀ − A₀k) = α(αI₀ − d)` with `αI₀ − d > 0`, where `I₀ = P₀ℓ̇₀²` and
`d = P₀(B₀k ℓ̇₀)`. So `h = α⁻¹k` solves `h + B*₀B₀h = B*₀ℓ̇₀ + α⁻¹c` and
`Var_{P₀}(ℓ̇₀ − A₀h) = I₀ − d/α > 0`. -/
theorem exists_gaussianMixture_efficient (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) :
    ∃ k ∈ lipUnitClass, ∃ α c : ℝ, 0 < α ∧
      (∀ z, |z| ≤ M → k z + mixtureAdjoint volume (fun x z => gaussianPDFReal z v₀ x)
          (mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ k) z =
        α * mixtureAdjoint volume (fun x z => gaussianPDFReal z v₀ x)
          (gaussianScaleScore v₀ η₀) z + c) ∧
      0 < α * (∫ x, gaussianScaleScore v₀ η₀ x ^ 2 *
          mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) -
        (∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ k x *
          (gaussianScaleScore v₀ η₀ x * mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x)) ∧
      Var[fun w : (Fin 1 → ℝ) × ℝ => α * gaussianScaleScore v₀ η₀ (w.1 0) -
          (mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ k (w.1 0) + k w.2);
        (gaussianMixtureLaw v₀ η₀).prod η₀] =
        α * (α * (∫ x, gaussianScaleScore v₀ η₀ x ^ 2 *
            mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) -
          (∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ k x *
            (gaussianScaleScore v₀ η₀ x *
              mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x))) := by
  obtain ⟨E, H⟩ := mixtureInvertibilityHyp_gaussian hv₀.out hη₀
  obtain ⟨k, hk, α, c, hpos, heq⟩ := H.exists_normal_equation
  obtain ⟨h1, h2⟩ := H.integral_sq_add_integral_sq_of_normal_equation hk heq
  have hI := H.info_pos
  have hvar := variance_gaussianMixture_score_sub v₀ hη₀ hk
  set I := ∫ x, gaussianScaleScore v₀ η₀ x ^ 2 *
    mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x with hIdef
  set d := ∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ k x *
    (gaussianScaleScore v₀ η₀ x * mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x)
    with hddef
  set m := ∫ z, k z ∂η₀ with hm
  have e : (d / I) ^ 2 * I = d * (d / I) := by field_simp
  have key : d * (α - d / I) = Var[fun w : (Fin 1 → ℝ) × ℝ => d / I *
      gaussianScaleScore v₀ η₀ (w.1 0) -
      (mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ k (w.1 0) + k w.2);
      (gaussianMixtureLaw v₀ η₀).prod η₀] := by
    rw [hvar (d / I)]
    linear_combination (-1 : ℝ) * e - h1 + m * h2
  have hd : 0 ≤ d := (mul_nonneg_iff_of_pos_right hpos).1 (key ▸ variance_nonneg _ _)
  have hα : 0 < α := lt_of_le_of_lt (div_nonneg hd hI.le) (sub_pos.1 hpos)
  refine ⟨k, hk, α, c, hα, heq, ?_, ?_⟩
  · have := mul_pos hpos hI
    rwa [sub_mul, div_mul_cancel₀ _ hI.ne'] at this
  · rw [hvar α]
    linear_combination h1 - m * h2

end Efficient

section Normality

variable (v₀ : ℝ≥0) [hv₀ : Fact (v₀ ≠ 0)] {η₀ : Measure ℝ} [IsProbabilityMeasure η₀] {v₁ M : ℝ}

/-- **Example 3.3.10: asymptotic normality of `θ̂ₙ`** (p. 427). Under the hypotheses of
`tendsto_measure_linearization_gaussianMixture` (an approximate zero of the estimating
equations, consistency, and a truth `(v₀, η₀)` with `0 < v₁ ≤ v₀` and `η₀` concentrated on
`[−M, M]`) there is a bounded measurable `h` solving the normal equation
`h + B*₀B₀h = B*₀ℓ̇₀` on `[−M, M]` (with `A₀h = B₀h + h(y)`; together with the centring
`η₀h = 0` it is `A*₀A₀h = A*₀ℓ̇₀`, so `h = (A*₀A₀)⁻¹A*₀ℓ̇₀`) such that the efficient score
`ℓ̃₀ = ℓ̇₀ − A₀h` (`gaussianMixtureEffScore`) is centered under `P₀`, the efficient information
`Ĩ₀ = Var_{P₀} ℓ̃₀ = P₀ℓ̃₀²` is positive, and
* `Ĩ₀ √n(θ̂ₙ − θ₀) = 𝔾ₙℓ̃₀ + o_{P*}(1)`, and
* `√n(θ̂ₙ − θ₀) ⇝ N(0, Ĩ₀⁻¹)`,
where `θ = √v`. This is the book's limit `N(0, 1/P₀(ℓ̇₀ − A₀(A*₀A₀)⁻¹A*₀ℓ̇₀)²)`. The solution
`h` is unique on `[−M, M]`, and the conclusion holds for every solution
(`weakConv_sqrt_sub_gaussianMixture_of_normal_equation`). The library does not show that the
approximate-zero and consistency hypotheses hold together for any estimator (for example, the
maximum likelihood estimator). -/
theorem weakConv_sqrt_sub_gaussianMixture (hv₁ : 0 < v₁) (hv₁₀ : v₁ ≤ v₀)
    (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) {θh : ℕ → (ℕ → (Fin 1 → ℝ) × ℝ) → ℝ≥0 × Measure ℝ}
    (hθ : ∀ n ω, θh n ω ∈ gaussianMixtureParamSet v₁ M)
    (hzero : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀) {ω | ∃ k, ε <
        √(n : ℝ) * |gaussianMixtureEstEq (fun i : Fin n => canonSample i ω) (θh n ω) k|})
      atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀)
      {ω | ε < gaussianMixtureDev v₀ η₀ (θh n ω)}) atTop (𝓝 0)) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∃ C, ∀ z, |h z| ≤ C) ∧
      (∀ z, |z| ≤ M → h z + mixtureAdjoint volume (fun x z => gaussianPDFReal z v₀ x)
          (mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h) z =
        mixtureAdjoint volume (fun x z => gaussianPDFReal z v₀ x)
          (gaussianScaleScore v₀ η₀) z) ∧
      ∫ w, gaussianMixtureEffScore v₀ η₀ h w ∂((gaussianMixtureLaw v₀ η₀).prod η₀) = 0 ∧
      0 < Var[gaussianMixtureEffScore v₀ η₀ h; (gaussianMixtureLaw v₀ η₀).prod η₀] ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀)
        {ω | ε < |Var[gaussianMixtureEffScore v₀ η₀ h; (gaussianMixtureLaw v₀ η₀).prod η₀] *
            (√(n : ℝ) * (√((θh n ω).1 : ℝ) - √(v₀ : ℝ))) -
          empProc ((gaussianMixtureLaw v₀ η₀).prod η₀) (gaussianMixtureEffScore v₀ η₀ h)
            (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀))
        (fun n ω => √(n : ℝ) * (√((θh n ω).1 : ℝ) - √(v₀ : ℝ))) atTop
        (gaussianReal 0
          (Var[gaussianMixtureEffScore v₀ η₀ h;
            (gaussianMixtureLaw v₀ η₀).prod η₀])⁻¹.toNNReal) := by
  have hv : v₀ ≠ 0 := hv₀.out
  have hvp : (0 : ℝ) < v₀ := lt_of_le_of_ne v₀.2 (Ne.symm (by exact_mod_cast hv))
  have hM : 0 ≤ M := by
    obtain ⟨z, hz⟩ := hη₀.exists
    exact (abs_nonneg z).trans hz
  obtain ⟨E, H⟩ := mixtureInvertibilityHyp_gaussian hv hη₀
  obtain ⟨k, hk, α, c, hα, heq, hαI, hvar⟩ := exists_gaussianMixture_efficient v₀ hη₀
  obtain ⟨L, hL, hlin⟩ :=
    tendsto_measure_linearization_gaussianMixture v₀ hv₁ hv₁₀ hη₀ hθ hzero hcons
  have hkm : Measurable k := measurable_of_mem_lipUnitClass hk
  have hk1 : ∀ z, |k z| ≤ 1 := abs_le_one_of_mem_lipUnitClass hk
  set P₀ := (gaussianMixtureLaw v₀ η₀).prod η₀ with hP₀
  set p : ℝ → ℝ → ℝ := fun x z => gaussianPDFReal z v₀ x with hp
  set ℓ := gaussianScaleScore v₀ η₀ with hℓ
  set I := ∫ x, ℓ x ^ 2 * mixtureDensity p η₀ x with hI
  set d := ∫ x, mixtureScoreOperator p η₀ k x * (ℓ x * mixtureDensity p η₀ x) with hd
  set h : ℝ → ℝ := fun z => α⁻¹ * (k z - c / 2) with hh
  set J := I - d / α with hJ
  have hJpos : 0 < J := by
    have : J = (α * I - d) / α := by rw [hJ]; field_simp
    rw [this]; exact div_pos hαI hα
  -- the efficient score
  have hπ : Measurable fun w : (Fin 1 → ℝ) × ℝ => w.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  have hum : Measurable (mixtureScoreOperator p η₀ k) :=
    H.kernel.measurable_mixtureScoreOperator hkm
  have hu1 : ∀ x, |mixtureScoreOperator p η₀ k x| ≤ 1 := H.kernel.abs_mixtureScoreOperator_le hk1
  have hBh : mixtureScoreOperator p η₀ h =
      fun x => α⁻¹ * (mixtureScoreOperator p η₀ k x - c / 2) :=
    funext fun x => H.mixtureScoreOperator_affine hkm hk1 α⁻¹ (c / 2) x
  have heffα : gaussianMixtureEffScore v₀ η₀ h = fun w => α⁻¹ *
      (α * ℓ (w.1 0) - (mixtureScoreOperator p η₀ k (w.1 0) + k w.2)) + α⁻¹ * c := by
    funext w
    change ℓ (w.1 0) - (mixtureScoreOperator p η₀ h (w.1 0) + h w.2) = _
    rw [hBh, hh]
    field_simp
    ring
  have hFm : Measurable fun w : (Fin 1 → ℝ) × ℝ => α⁻¹ *
      (α * ℓ (w.1 0) - (mixtureScoreOperator p η₀ k (w.1 0) + k w.2)) :=
    ((((measurable_gaussianScaleScore hv η₀).comp hπ).const_mul α).sub
      ((hum.comp hπ).add (hkm.comp measurable_snd))).const_mul α⁻¹
  have hVar : Var[gaussianMixtureEffScore v₀ η₀ h; P₀] = J := by
    rw [heffα, variance_add_const hFm.aestronglyMeasurable, variance_const_mul, hvar, hJ]
    field_simp
  have hq0 : ((v₀, η₀) : ℝ≥0 × Measure ℝ) ∈ gaussianMixtureParamSet (v₀ : ℝ) M :=
    ⟨le_rfl, inferInstance, hη₀⟩
  have hDon := isDonskerL2_gaussianMixtureScoreFullClass v₀ hη₀ hvp hM
  have hs0 := hDon.1 _ (gaussianMixtureScore_mem_fullClass hq0 none)
  have hs1 := hDon.1 _ (gaussianMixtureScore_mem_fullClass hq0 (some ⟨k, hk⟩))
  have heffS : gaussianMixtureEffScore v₀ η₀ h = (gaussianMixtureScore (v₀, η₀) none -
      fun w => α⁻¹ * gaussianMixtureScore (v₀, η₀) (some ⟨k, hk⟩) w) + fun _ => α⁻¹ * c := by
    funext w
    change ℓ (w.1 0) - (mixtureScoreOperator p η₀ h (w.1 0) + h w.2) =
      ℓ (w.1 0) - α⁻¹ * (mixtureScoreOperator p η₀ k (w.1 0) + k w.2) + α⁻¹ * c
    rw [hBh, hh]
    ring
  have hi0 : Integrable (gaussianMixtureScore (v₀, η₀) none -
      fun w => α⁻¹ * gaussianMixtureScore (v₀, η₀) (some ⟨k, hk⟩) w) P₀ :=
    (hs0.integrable one_le_two).sub ((hs1.integrable one_le_two).const_mul _)
  have heff2 : MemLp (gaussianMixtureEffScore v₀ η₀ h) 2 P₀ := by
    rw [heffS]; exact (hs0.sub (hs1.const_mul α⁻¹)).add (memLp_const _)
  have hhm : Measurable h := (hkm.sub_const _).const_mul α⁻¹
  have heffm : Measurable (gaussianMixtureEffScore v₀ η₀ h) :=
    ((measurable_gaussianScaleScore hv η₀).comp hπ).sub
      (((H.kernel.measurable_mixtureScoreOperator hhm).comp hπ).add (hhm.comp measurable_snd))
  have hGeff : ∀ {n : ℕ} (y : Fin n → (Fin 1 → ℝ) × ℝ),
      empProc P₀ (gaussianMixtureEffScore v₀ η₀ h) y =
        empProc P₀ (gaussianMixtureScore (v₀, η₀) none) y -
          α⁻¹ * empProc P₀ (gaussianMixtureScore (v₀, η₀) (some ⟨k, hk⟩)) y := by
    intro n y
    have hconst : empProc P₀ (fun _ => α⁻¹ * c) y = 0 := by
      simp only [empProc, integral_const, probReal_univ, one_smul, sub_self,
        Finset.sum_const_zero, mul_zero]
    rw [heffS, empProc_add P₀ hi0 (integrable_const _), hconst, add_zero,
      ZEstimator.empProc_sub (hs0.integrable one_le_two)
      ((hs1.integrable one_le_two).const_mul _), empProc_const_mul]
  -- the functional `x ↦ x₁ − α⁻¹ x₂(k)` applied to the linearization
  set q₀ := gaussianMixtureParam v₀ η₀ hv₁₀ hη₀ with hq₀
  have hkey : ∀ (n : ℕ) (ω : ℕ → (Fin 1 → ℝ) × ℝ),
      coordOpt (√(n : ℝ) • L (gaussianMixtureEmb ⟨θh n ω, hθ n ω⟩ - gaussianMixtureEmb q₀) +
          gaussianMixtureEmpProc P₀ (fun i : Fin n => canonSample i ω) (v₀, η₀)) none -
        α⁻¹ * coordOpt (√(n : ℝ) • L (gaussianMixtureEmb ⟨θh n ω, hθ n ω⟩ -
          gaussianMixtureEmb q₀) +
          gaussianMixtureEmpProc P₀ (fun i : Fin n => canonSample i ω) (v₀, η₀))
          (some ⟨k, hk⟩) =
      empProc P₀ (gaussianMixtureEffScore v₀ η₀ h) (fun i : Fin n => canonSample i ω) -
        J * (√(n : ℝ) * (√((θh n ω).1 : ℝ) - √(v₀ : ℝ))) := by
    intro n ω
    have : IsProbabilityMeasure (θh n ω).2 := (hθ n ω).2.1
    obtain ⟨hL1, hL2⟩ := hL ⟨θh n ω, hθ n ω⟩
    have hL2k := hL2 ⟨k, hk⟩
    have nq := H.integral_normal_equation hk heq (θh n ω).2 (hθ n ω).2.2
    have n0 := H.integral_normal_equation hk heq η₀ hη₀
    rw [coordOpt_add, coordOpt_add, coordOpt_smul, coordOpt_smul, coordOpt_empProc,
      coordOpt_empProc, hGeff]
    change √(n : ℝ) * (L (gaussianMixtureEmb ⟨θh n ω, hθ n ω⟩ - gaussianMixtureEmb q₀)).1 +
        _ - α⁻¹ * (√(n : ℝ) *
          (L (gaussianMixtureEmb ⟨θh n ω, hθ n ω⟩ - gaussianMixtureEmb q₀)).2 ⟨k, hk⟩ + _) = _
    rw [hL1, hL2k]
    change √(n : ℝ) * (-((√((θh n ω).1 : ℝ) - √(v₀ : ℝ)) * I) -
        (∫ z, mixtureAdjoint volume p ℓ z ∂(θh n ω).2 -
          ∫ z, mixtureAdjoint volume p ℓ z ∂η₀)) + _ -
      α⁻¹ * (√(n : ℝ) * (-((√((θh n ω).1 : ℝ) - √(v₀ : ℝ)) * d) -
        ((∫ z, k z ∂(θh n ω).2 - ∫ z, k z ∂η₀) +
          (∫ z, mixtureAdjoint volume p (mixtureScoreOperator p η₀ k) z ∂(θh n ω).2 -
            ∫ z, mixtureAdjoint volume p (mixtureScoreOperator p η₀ k) z ∂η₀))) + _) = _
    rw [hJ]
    field_simp
    linear_combination (√(n : ℝ)) * nq - (√(n : ℝ)) * n0
  have hbound : ∀ x : ℝ × LInf lipUnitClass,
      |coordOpt x none - α⁻¹ * coordOpt x (some ⟨k, hk⟩)| ≤ (1 + α⁻¹) * ‖x‖ := by
    intro x
    have h1 := abs_coordOpt_le x none
    have h2 := abs_coordOpt_le x (some ⟨k, hk⟩)
    have hα' : 0 < α⁻¹ := inv_pos.2 hα
    calc |coordOpt x none - α⁻¹ * coordOpt x (some ⟨k, hk⟩)|
        ≤ |coordOpt x none| + α⁻¹ * |coordOpt x (some ⟨k, hk⟩)| := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_mul, abs_of_pos hα']
      _ ≤ ‖x‖ + α⁻¹ * ‖x‖ := add_le_add h1 (mul_le_mul_of_nonneg_left h2 hα'.le)
      _ = (1 + α⁻¹) * ‖x‖ := by ring
  -- the linear representation
  have hrep : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P₀
      {ω | ε < |J * (√(n : ℝ) * (√((θh n ω).1 : ℝ) - √(v₀ : ℝ))) -
        empProc P₀ (gaussianMixtureEffScore v₀ η₀ h) (fun i : Fin n => canonSample i ω)|})
      atTop (𝓝 0) := by
    intro ε hε
    have hC : 0 < 1 + α⁻¹ := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlin (ε / (1 + α⁻¹)) (div_pos hε hC)) (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω ⊢
    rw [div_lt_iff₀ hC, mul_comm]
    refine hω.trans_le ?_
    rw [abs_sub_comm, ← hkey n ω]
    exact hbound _
  refine ⟨h, hhm, ⟨α⁻¹ * (1 + |c / 2|), fun z => ?_⟩, fun z hz => ?_, ?_, hVar ▸ hJpos,
    hVar ▸ hrep, ?_⟩
  · rw [hh, abs_mul, abs_of_pos (inv_pos.2 hα)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add_left ?_ _))
      (inv_pos.2 hα).le
    exact hk1 z
  · rw [hBh, H.mixtureAdjoint_affine hum hu1 α⁻¹ (c / 2), hh]
    have := heq z hz
    field_simp
    linear_combination 2 * this
  · -- `P₀ℓ̃₀ = 0`
    obtain ⟨-, h2⟩ := H.integral_sq_add_integral_sq_of_normal_equation hk heq
    have e0 : ∫ w, gaussianMixtureScore (v₀, η₀) none w ∂P₀ = 0 :=
      (integral_gaussianMixtureLaw_prod_fst hv η₀ η₀ ℓ).trans H.mean_zero
    have iU : Integrable (fun w : (Fin 1 → ℝ) × ℝ => mixtureScoreOperator p η₀ k (w.1 0)) P₀ :=
      (integrable_const (1 : ℝ)).mono' (hum.comp hπ).aestronglyMeasurable
        (Eventually.of_forall fun w => (Real.norm_eq_abs _).trans_le (hu1 _))
    have iK : Integrable (fun w : (Fin 1 → ℝ) × ℝ => k w.2) P₀ :=
      (integrable_const (1 : ℝ)).mono' (hkm.comp measurable_snd).aestronglyMeasurable
        (Eventually.of_forall fun w => (Real.norm_eq_abs _).trans_le (hk1 _))
    have e1 : ∫ w, gaussianMixtureScore (v₀, η₀) (some ⟨k, hk⟩) w ∂P₀ =
        2 * ∫ z, k z ∂η₀ := by
      change ∫ w, (mixtureScoreOperator p η₀ k (w.1 0) + k w.2) ∂P₀ = _
      rw [integral_add iU iK, integral_gaussianMixtureLaw_prod_fst hv η₀ η₀
        (mixtureScoreOperator p η₀ k), H.kernel.integral_mixtureScoreOperator_mul hkm hk1,
        hP₀, integral_fun_snd k, probReal_univ, one_smul]
      ring
    rw [heffS]
    change ∫ w, (gaussianMixtureScore (v₀, η₀) none w -
      α⁻¹ * gaussianMixtureScore (v₀, η₀) (some ⟨k, hk⟩) w + α⁻¹ * c) ∂P₀ = 0
    have hi0' : Integrable (fun w => gaussianMixtureScore (v₀, η₀) none w -
        α⁻¹ * gaussianMixtureScore (v₀, η₀) (some ⟨k, hk⟩) w) P₀ := hi0
    rw [integral_add hi0' (integrable_const _), integral_sub (hs0.integrable one_le_two)
      ((hs1.integrable one_le_two).const_mul _), integral_const_mul, e0, e1, integral_const,
      probReal_univ, one_smul]
    linear_combination (-α⁻¹) * h2
  · rw [hVar]
    have hX : WeakConv (fun _ : ℕ => canonLaw P₀)
        (fun n ω => J⁻¹ * empProc P₀ (gaussianMixtureEffScore v₀ η₀ h)
          (fun i : Fin n => canonSample i ω)) atTop (gaussianReal 0 J⁻¹.toNNReal) := by
      have := weakConv_mul_empProc_gaussianReal P₀ heffm heff2 (m := id) tendsto_id
        (a := fun _ => J⁻¹) (c := J⁻¹) tendsto_const_nhds
      rw [hVar, inv_pow, sq, inv_mul_eq_div, div_mul_cancel_right₀ hJpos.ne'] at this
      exact this
    refine weakConvOfOuterProbDistStatement _ atTop _ _ _ hX fun ε hε => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hrep (J * ε) (mul_pos hJpos hε)) (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω ⊢
    rw [Real.dist_eq] at hω
    have e : J⁻¹ * empProc P₀ (gaussianMixtureEffScore v₀ η₀ h)
          (fun i : Fin n => canonSample i ω) -
        √(n : ℝ) * (√((θh n ω).1 : ℝ) - √(v₀ : ℝ)) =
        -J⁻¹ * (J * (√(n : ℝ) * (√((θh n ω).1 : ℝ) - √(v₀ : ℝ))) -
          empProc P₀ (gaussianMixtureEffScore v₀ η₀ h) (fun i : Fin n => canonSample i ω)) := by
      field_simp
      ring
    rw [e, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hJpos), ← div_eq_inv_mul,
      lt_div_iff₀ hJpos, mul_comm] at hω
    exact hω

/-- **The efficient score does not depend on the solution of the normal equation**: two
bounded measurable solutions of `h + B*₀B₀h = B*₀ℓ̇₀` on `[−M, M]` agree on `[−M, M]`
(`MixtureInvertibilityHyp.eq_of_normal_equation`, p. 427), so their efficient scores agree
`P₀`-almost everywhere. -/
theorem gaussianMixtureEffScore_ae_eq_of_normal_equation (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M)
    {h₁ h₂ : ℝ → ℝ} (hm₁ : Measurable h₁) (hm₂ : Measurable h₂) {C : ℝ}
    (hb₁ : ∀ z, |h₁ z| ≤ C) (hb₂ : ∀ z, |h₂ z| ≤ C)
    (heq₁ : ∀ z, |z| ≤ M → h₁ z + mixtureAdjoint volume (fun x z => gaussianPDFReal z v₀ x)
        (mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h₁) z =
      mixtureAdjoint volume (fun x z => gaussianPDFReal z v₀ x) (gaussianScaleScore v₀ η₀) z)
    (heq₂ : ∀ z, |z| ≤ M → h₂ z + mixtureAdjoint volume (fun x z => gaussianPDFReal z v₀ x)
        (mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h₂) z =
      mixtureAdjoint volume (fun x z => gaussianPDFReal z v₀ x) (gaussianScaleScore v₀ η₀) z) :
    gaussianMixtureEffScore v₀ η₀ h₁ =ᵐ[(gaussianMixtureLaw v₀ η₀).prod η₀]
      gaussianMixtureEffScore v₀ η₀ h₂ := by
  obtain ⟨E, H⟩ := mixtureInvertibilityHyp_gaussian hv₀.out hη₀
  have hon := H.eq_of_normal_equation hm₁ hm₂ hb₁ hb₂ heq₁ heq₂
  have hae : ∀ᵐ z ∂η₀, h₁ z = h₂ z := hη₀.mono fun z hz => hon z hz
  have hB : mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h₁ =
      mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h₂ := by
    funext x
    simp only [mixtureScoreOperator]
    rw [integral_congr_ae (g := fun z => h₂ z * gaussianPDFReal z v₀ x)
      (hae.mono fun z hz => by simp only [hz])]
  have hY : ∀ᵐ w ∂((gaussianMixtureLaw v₀ η₀).prod η₀), |w.2| ≤ M := by
    refine ae_of_ae_map (f := Prod.snd) (p := fun y : ℝ => |y| ≤ M)
      measurable_snd.aemeasurable ?_
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact hη₀
  filter_upwards [hY] with w hw
  simp only [gaussianMixtureEffScore, hB, hon w.2 hw]

/-- **Example 3.3.10 for every solution of the normal equation** (p. 427): under the
hypotheses of `weakConv_sqrt_sub_gaussianMixture`, for EVERY bounded measurable `h` with
`h + B*₀B₀h = B*₀ℓ̇₀` on `[−M, M]`, the efficient score `ℓ̃₀ = ℓ̇₀ − A₀h` is centered, its
variance `Ĩ₀` is positive, and `√n(θ̂ₙ − θ₀) ⇝ N(0, Ĩ₀⁻¹)`. The solution is unique on
`[−M, M]` (`MixtureInvertibilityHyp.eq_of_normal_equation`). The library does not show that the
approximate-zero and consistency hypotheses hold together for any estimator (for example, the
maximum likelihood estimator). -/
theorem weakConv_sqrt_sub_gaussianMixture_of_normal_equation (hv₁ : 0 < v₁) (hv₁₀ : v₁ ≤ v₀)
    (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) {θh : ℕ → (ℕ → (Fin 1 → ℝ) × ℝ) → ℝ≥0 × Measure ℝ}
    (hθ : ∀ n ω, θh n ω ∈ gaussianMixtureParamSet v₁ M)
    (hzero : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀) {ω | ∃ k, ε <
        √(n : ℝ) * |gaussianMixtureEstEq (fun i : Fin n => canonSample i ω) (θh n ω) k|})
      atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀)
      {ω | ε < gaussianMixtureDev v₀ η₀ (θh n ω)}) atTop (𝓝 0))
    {h : ℝ → ℝ} (hhm : Measurable h) {C : ℝ} (hhC : ∀ z, |h z| ≤ C)
    (heqh : ∀ z, |z| ≤ M → h z + mixtureAdjoint volume (fun x z => gaussianPDFReal z v₀ x)
        (mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h) z =
      mixtureAdjoint volume (fun x z => gaussianPDFReal z v₀ x) (gaussianScaleScore v₀ η₀) z) :
    ∫ w, gaussianMixtureEffScore v₀ η₀ h w ∂((gaussianMixtureLaw v₀ η₀).prod η₀) = 0 ∧
      0 < Var[gaussianMixtureEffScore v₀ η₀ h; (gaussianMixtureLaw v₀ η₀).prod η₀] ∧
      WeakConv (fun _ : ℕ => canonLaw ((gaussianMixtureLaw v₀ η₀).prod η₀))
        (fun n ω => √(n : ℝ) * (√((θh n ω).1 : ℝ) - √(v₀ : ℝ))) atTop
        (gaussianReal 0
          (Var[gaussianMixtureEffScore v₀ η₀ h;
            (gaussianMixtureLaw v₀ η₀).prod η₀])⁻¹.toNNReal) := by
  obtain ⟨h₀, hm₀, ⟨C₀, hC₀⟩, heq₀, hint₀, hpos₀, -, hw₀⟩ :=
    weakConv_sqrt_sub_gaussianMixture v₀ hv₁ hv₁₀ hη₀ hθ hzero hcons
  have hae := gaussianMixtureEffScore_ae_eq_of_normal_equation v₀ hη₀ hhm hm₀
    (C := max C C₀) (fun z => (hhC z).trans (le_max_left _ _))
    (fun z => (hC₀ z).trans (le_max_right _ _)) heqh heq₀
  rw [variance_congr hae, integral_congr_ae hae]
  exact ⟨hint₀, hpos₀, hw₀⟩

end Normality

section NormalityExamples

/-- The mixing law `(δ₋₁ + δ₁)/2` of the two-component normal mixture `½N(−1, 1) + ½N(1, 1)`. -/
private noncomputable def twoPointMixingNormality : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (-1) + Measure.dirac 1)

private instance : IsProbabilityMeasure twoPointMixingNormality := by
  constructor
  simp only [twoPointMixingNormality, _root_.smul_apply, _root_.add_apply, measure_univ,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private theorem ae_abs_le_one_twoPointMixingNormality :
    ∀ᵐ z ∂twoPointMixingNormality, |z| ≤ 1 := by
  have hs : MeasurableSet {z : ℝ | |z| ≤ 1} := measurableSet_le (by fun_prop) (by fun_prop)
  refine Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨?_, ?_⟩) _
  · exact (ae_dirac_iff hs).2 (by norm_num)
  · exact (ae_dirac_iff hs).2 (by norm_num)

private instance : Fact ((1 : ℝ≥0) ≠ 0) := ⟨one_ne_zero⟩

/-- Non-vacuity of `exists_gaussianMixture_efficient`: at the two-component truth
`½N(−1, 1) + ½N(1, 1)` (`v₀ = 1`, `M = 1`) the efficient information is strictly positive, in
the form `Var_{P₀}(αℓ̇₀ − A₀k) > 0` for a solution `k` of the normal equation. -/
example : ∃ k ∈ lipUnitClass, ∃ α : ℝ, 0 < α ∧
    0 < Var[fun w : (Fin 1 → ℝ) × ℝ => α * gaussianScaleScore 1 twoPointMixingNormality (w.1 0) -
        (mixtureScoreOperator (fun x z => gaussianPDFReal z 1 x) twoPointMixingNormality k
          (w.1 0) + k w.2);
      (gaussianMixtureLaw 1 twoPointMixingNormality).prod twoPointMixingNormality] := by
  obtain ⟨k, hk, α, -, hα, -, hpos, hvar⟩ :=
    exists_gaussianMixture_efficient 1 ae_abs_le_one_twoPointMixingNormality
  exact ⟨k, hk, α, hα, hvar ▸ mul_pos hα hpos⟩

/-- Non-vacuity of the model and consistency hypotheses of
`weakConv_sqrt_sub_gaussianMixture` at the two-component truth: with `v₁ = 1/2 ≤ v₀ = 1` and
`M = 1`, the constant sequence at the truth lies in the parameter set and satisfies the
consistency hypothesis. (It does not satisfy the approximate-zero hypothesis, since
`√n Ψₙ(θ₀, η₀) = √n(Ψₙ − Ψ)(θ₀, η₀)` is not `o_P(1)`.) -/
example : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ ((1 : ℝ≥0) : ℝ) ∧
    ((1 : ℝ≥0), twoPointMixingNormality) ∈ gaussianMixtureParamSet (1 / 2) 1 ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun _ : ℕ =>
      canonLaw ((gaussianMixtureLaw 1 twoPointMixingNormality).prod twoPointMixingNormality)
        {_ω : ℕ → (Fin 1 → ℝ) × ℝ | ε < gaussianMixtureDev 1 twoPointMixingNormality
          ((1 : ℝ≥0), twoPointMixingNormality)}) atTop (𝓝 0) := by
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, inferInstance,
    ae_abs_le_one_twoPointMixingNormality⟩, fun ε hε => ?_⟩
  have h0 : gaussianMixtureDev 1 twoPointMixingNormality ((1 : ℝ≥0), twoPointMixingNormality)
      = 0 := by
    rw [gaussianMixtureDev, dist_self, lipUnitDist_self, add_zero]
  simp only [h0, not_lt.2 hε.le, ofPred_false, measure_empty]
  exact tendsto_const_nhds

end NormalityExamples

end ZEstimator

end EmpiricalProcess
