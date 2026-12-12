/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianConcentrationSharp

/-!
# The Gaussian heat flow

For a bounded function `f` on a finite-dimensional real inner product space `E` let
`u_f(t, x) = E f(x + √t Z)`, `Z ~ N(0, I_E)`, be its Gaussian heat flow (the function written
`u(t, ·) = E u(· + √t Z)` in van der Vaart and Wellner (2023), proof of Proposition A.2.7,
p. 608). This file collects the calculus facts used in the maximum-principle proof of the
Ehrhard inequality (`EmpiricalProcess.Probability.Ehrhard`).

## Main results

* `continuous_heatFlow`: `(t, x) ↦ u_g(t, x)` is jointly continuous for bounded continuous `g`;
  `heatFlow_zero`: `u_f(0, ·) = f`; `heatFlow_le`, `le_heatFlow`: `u_g` keeps the bounds of `g`.
* `hasDerivAt_heatFlow_line`: for `g` differentiable, bounded, with bounded derivative,
  `s ↦ u_g(t, x + s v)` has derivative `u_{D_v g}(t, x + s v)` (differentiation under the
  integral sign).
* `hasDerivAt_heatFlow_time`: **the heat equation** `∂ₜ u_f = ½ ∑ᵢ u_{D_{bᵢ} D_{bᵢ} f}` at every
  `t > 0`, for an orthonormal basis `b` and `f` with bounded first and second derivatives along
  the basis. The book states this as "it can be checked (by partial integration or the
  Feynman-Kac formula)"; here the time derivative is taken under the integral sign and the
  factor `⟪bᵢ, Z⟫` is removed by Gaussian integration by parts in each basis direction.
-/

namespace EmpiricalProcess
namespace GaussianHeatFlow

open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian heat flow `u(t, x) = E f(x + √t Z)`, `Z ~ N(0, I_E)`. For `t > 0` and smooth
`f` it solves `∂ₜu = ½ Δu` with `u(0, ·) = f`. -/
noncomputable def heatFlow (f : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  ∫ z, f (x + √t • z) ∂stdGaussian E

omit [BorelSpace E] in
lemma heatFlow_zero (f : E → ℝ) (x : E) : heatFlow f 0 x = f x := by
  simp [heatFlow]

lemma integrable_comp_of_bound {g : E → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    (t : ℝ) (x : E) : Integrable (fun z => g (x + √t • z)) (stdGaussian E) :=
  Integrable.of_bound (by fun_prop : Continuous fun z => g (x + √t • z)).aestronglyMeasurable M
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hM _)

lemma heatFlow_le {g : E → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ y, g y ≤ M) {m : ℝ}
    (hm : ∀ y, m ≤ g y) (t : ℝ) (x : E) : heatFlow g t x ≤ M := by
  have hb : ∀ y, |g y| ≤ max |m| |M| := fun y => abs_le_max_abs_abs (hm y) (hM y)
  have := integral_mono (integrable_comp_of_bound hg hb t x) (integrable_const M)
    (fun z => hM (x + √t • z))
  simpa [heatFlow] using this

lemma le_heatFlow {g : E → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ y, g y ≤ M) {m : ℝ}
    (hm : ∀ y, m ≤ g y) (t : ℝ) (x : E) : m ≤ heatFlow g t x := by
  have hb : ∀ y, |g y| ≤ max |m| |M| := fun y => abs_le_max_abs_abs (hm y) (hM y)
  have := integral_mono (integrable_const m) (integrable_comp_of_bound hg hb t x)
    (fun z => hm (x + √t • z))
  simpa [heatFlow] using this

/-- The heat flow of a bounded continuous function is jointly continuous in `(t, x)`. -/
lemma continuous_heatFlow {g : E → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    Continuous fun p : ℝ × E => heatFlow g p.1 p.2 := by
  refine continuous_of_dominated (bound := fun _ => M) (fun p => ?_) (fun p => ?_)
    (integrable_const M) (ae_of_all _ fun z => ?_)
  · exact (by fun_prop : Continuous fun z => g (p.2 + √p.1 • z)).aestronglyMeasurable
  · exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hM _
  · fun_prop

/-- **Space derivative of the heat flow along a line.** For `g` differentiable, bounded, with
bounded derivative, `s ↦ u_g(t, x + s v)` has derivative `u_{D_v g}(t, x + s v)`. -/
theorem hasDerivAt_heatFlow_line {g : E → ℝ} (hg : Differentiable ℝ g) {M K : ℝ}
    (hM : ∀ y, |g y| ≤ M) (hK : ∀ y, ‖fderiv ℝ g y‖ ≤ K) (t : ℝ) (x v : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => heatFlow g t (x + s • v))
      (heatFlow (fun y => fderiv ℝ g y v) t (x + s • v)) s := by
  have hgc := hg.continuous
  have hline : ∀ (z : E) (s' : ℝ),
      HasDerivAt (fun s : ℝ => x + s • v + √t • z) v s' := fun z s' => by
    have := (((hasDerivAt_id s').smul_const v).const_add x).add_const (√t • z)
    simpa using this
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussian E)
    (F := fun s z => g (x + s • v + √t • z)) (F' := fun s z => fderiv ℝ g (x + s • v + √t • z) v)
    (x₀ := s) (bound := fun _ => K * ‖v‖) univ_mem
    (Eventually.of_forall fun s' =>
      (by fun_prop : Continuous fun z => g (x + s' • v + √t • z)).aestronglyMeasurable)
    (integrable_comp_of_bound hgc hM t (x + s • v))
    ((measurable_fderiv_apply_const ℝ g v).comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun z s' _ => ((fderiv ℝ g _).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg v)))
    (integrable_const _)
    (ae_of_all _ fun z s' _ => (hg _).hasFDerivAt.comp_hasDerivAt s' (hline z s'))
  exact key.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `fderiv` of `z ↦ k(x + c z)` at `z`, applied to `w`, is `c · Dk(x + c z) w`. -/
lemma fderiv_comp_affine_apply {k : E → ℝ} (hk : Differentiable ℝ k) (x : E) (c : ℝ)
    (z w : E) :
    fderiv ℝ (fun z => k (x + c • z)) z w = c * fderiv ℝ k (x + c • z) w := by
  have h1 : HasFDerivAt (fun z : E => x + c • z) (c • ContinuousLinearMap.id ℝ E) z := by
    simpa using ((hasFDerivAt_id z).const_smul c).const_add x
  rw [show (fun z => k (x + c • z)) = k ∘ (fun z : E => x + c • z) from rfl,
    ((hk _).hasFDerivAt.comp z h1).fderiv]
  simp

/-- **Time derivative of the heat flow** (`∂ₜu = ½ Δu`). Let `b` be an orthonormal basis of `E`,
`f` differentiable and bounded with bounded derivative, and each `D_{bᵢ} f` differentiable with
bounded derivative. For `t > 0`, `τ ↦ u_f(τ, x)` has derivative
`½ ∑ᵢ u_{D_{bᵢ} D_{bᵢ} f}(t, x)` at `t`. -/
theorem hasDerivAt_heatFlow_time {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} (hf : Differentiable ℝ f) {M K K2 : ℝ} (hM : ∀ y, |f y| ≤ M)
    (hK : ∀ y, ‖fderiv ℝ f y‖ ≤ K)
    (hf2 : ∀ i, Differentiable ℝ fun y => fderiv ℝ f y (b i))
    (hK2 : ∀ i y, ‖fderiv ℝ (fun y => fderiv ℝ f y (b i)) y‖ ≤ K2)
    {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun τ => heatFlow f τ x)
      ((1 / 2) * ∑ i, heatFlow (fun y => fderiv ℝ (fun y => fderiv ℝ f y (b i)) y (b i)) t x)
      t := by
  set γ := stdGaussian E
  have hfc := hf.continuous
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hexp' : ∀ y z : E, fderiv ℝ f y z = ∑ i, ⟪b i, z⟫_ℝ * fderiv ℝ f y (b i) := by
    intro y z
    have hz := b.sum_repr' z
    calc fderiv ℝ f y z = fderiv ℝ f y (∑ i, ⟪b i, z⟫_ℝ • b i) := by rw [hz]
      _ = _ := by simp [map_sum, map_smul, smul_eq_mul]
  have hexp : ∀ z, fderiv ℝ f (x + √t • z) z =
      ∑ i, ⟪b i, z⟫_ℝ * fderiv ℝ f (x + √t • z) (b i) := fun z => hexp' _ z
  set k : ι → E → ℝ := fun i z => fderiv ℝ f (x + √t • z) (b i)
  have hkd : ∀ i, Differentiable ℝ (k i) := fun i =>
    (hf2 i).comp (by fun_prop : Differentiable ℝ fun z : E => x + √t • z)
  have hkc : ∀ i, Continuous (k i) := fun i => (hkd i).continuous
  have hin : ∀ i, Continuous fun z : E => ⟪b i, z⟫_ℝ := fun i =>
    continuous_const.inner continuous_id
  have hF'c : Continuous fun z => (1 / (2 * √t)) * ∑ i, ⟪b i, z⟫_ℝ * k i z :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => (hin i).mul (hkc i))
  -- Step A: differentiate under the integral sign
  have hs : Ioi (t / 2) ∈ 𝓝 t := Ioi_mem_nhds (by linarith)
  have hpath : ∀ (z : E) (τ : ℝ), τ ∈ Ioi (t / 2) →
      HasDerivAt (fun τ : ℝ => x + √τ • z) ((1 / (2 * √τ)) • z) τ := fun z τ hτ => by
    have hτ0 : τ ≠ 0 := by simp only [mem_Ioi] at hτ; linarith
    simpa using ((Real.hasDerivAt_sqrt hτ0).smul_const z).const_add x
  have hsq : 0 < √(t / 2) := Real.sqrt_pos.2 (by linarith)
  have keyA := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ)
    (F := fun τ z => f (x + √τ • z))
    (F' := fun τ z => (1 / (2 * √τ)) * fderiv ℝ f (x + √τ • z) z) (x₀ := t)
    (bound := fun z => (1 / (2 * √(t / 2))) * (K * ‖z‖)) hs
    (Eventually.of_forall fun τ =>
      (by fun_prop : Continuous fun z => f (x + √τ • z)).aestronglyMeasurable)
    (integrable_comp_of_bound hfc hM t x)
    (by
      refine hF'c.aestronglyMeasurable.congr (ae_of_all _ fun z => ?_)
      simp only [k]
      rw [hexp])
    (ae_of_all _ fun z τ hτ => by
      simp only [mem_Ioi] at hτ
      have hτ' : √(t / 2) ≤ √τ := Real.sqrt_le_sqrt hτ.le
      have hτ0 : 0 < √τ := Real.sqrt_pos.2 (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · exact one_div_le_one_div_of_le (by positivity) (by linarith)
      · exact (le_of_eq_of_le (Real.norm_eq_abs _).symm ((fderiv ℝ f _).le_opNorm z)).trans
          (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg z)))
    (((GaussianConcentration.integrable_norm_stdGaussian (E := E)).const_mul K).const_mul _)
    (ae_of_all _ fun z τ hτ => by
      refine ((hf _).hasFDerivAt.comp_hasDerivAt τ (hpath z τ hτ)).congr_deriv ?_
      simp [map_smul, smul_eq_mul])
  -- Step B: Gaussian integration by parts in each basis direction
  have hkM : ∀ i z, |k i z| ≤ K := fun i z => by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ f _).le_opNorm _).trans ?_
    rw [b.orthonormal.1 i, mul_one]; exact hK _
  have hkK : ∀ i z, ‖fderiv ℝ (k i) z‖ ≤ √t * K2 := fun i z => by
    have h1 : HasFDerivAt (fun z : E => x + √t • z) (√t • ContinuousLinearMap.id ℝ E) z := by
      simpa using ((hasFDerivAt_id z).const_smul √t).const_add x
    rw [show k i = (fun y => fderiv ℝ f y (b i)) ∘ (fun z : E => x + √t • z) from rfl,
      ((hf2 i _).hasFDerivAt.comp z h1).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have := hK2 i (x + √t • z)
    have hK20 : 0 ≤ K2 := (norm_nonneg _).trans this
    calc _ ≤ K2 * (√t * 1) := mul_le_mul this
            (mul_le_mul_of_nonneg_left hid (Real.sqrt_nonneg _)) (by positivity) hK20
      _ = √t * K2 := by ring
  have hibp : ∀ i, ∫ z, ⟪b i, z⟫_ℝ * k i z ∂γ =
      √t * heatFlow (fun y => fderiv ℝ (fun y => fderiv ℝ f y (b i)) y (b i)) t x := fun i => by
    rw [GaussianConcentrationSharp.integral_inner_mul_eq_integral_fderiv (hkd i) (hkM i)
      (hkK i) (b i), heatFlow, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    exact fderiv_comp_affine_apply (hf2 i) x √t z (b i)
  have hint : ∀ i, Integrable (fun z => ⟪b i, z⟫_ℝ * k i z) γ := fun i => by
    refine Integrable.mono'
      ((GaussianConcentration.integrable_norm_stdGaussian (E := E)).mul_const K)
      ((hin i).mul (hkc i)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hkM i z) (abs_nonneg _) (norm_nonneg _)
    have := abs_real_inner_le_norm (b i) z
    rwa [b.orthonormal.1 i, one_mul] at this
  have hB : ∫ z, (1 / (2 * √t)) * fderiv ℝ f (x + √t • z) z ∂γ =
      (1 / 2) * ∑ i, heatFlow (fun y => fderiv ℝ (fun y => fderiv ℝ f y (b i)) y (b i)) t x := by
    rw [integral_const_mul]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ => hint i]
    simp_rw [hibp]
    rw [← Finset.mul_sum]
    have hst : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    field_simp
  have := keyA.2
  rwa [hB] at this

end GaussianHeatFlow
end EmpiricalProcess
