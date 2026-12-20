/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreMulti
import EmpiricalProcess.Literature.CubeRootMaxScore

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.1: a concrete law with `d = 2`

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 4.1 and Theorem 1, display (9)
(p. 2210); Supplemental Material, Condition MS and Corollary MS (pp. 14–15).

A concrete binary response model with two free coefficients, `x₂ ∈ E = ℝ²` (Euclidean), for
which every hypothesis of `weakConv_msVecEstimator_argmax` is verified and the limit process is
constructed, so display (9) holds for the exact maximum score estimator with no hypotheses.

## The model

`x₂` is one of the two standard basis vectors `b₀`, `b₁` with probability `1/2` each,
independent of `x₁ ~ Uniform[0, 1]`, and `P(y = 1 | x) = x₁` (`msVecExample`); that is,
`y = 1(x₁ + ⟪x₂, θ₀⟫ + u ≥ 0)` with `θ₀ = −(b₀ + b₁)/2` and `u | x ~ Uniform[−1/2, 1/2]`, so
`Median(u | x) = 0`. On `Θ = {‖θ − θ₀‖ ≤ 1/2}`:

* the conditional density of `x₁` given `x₂` is `f(x₂, t) = 1(0 ≤ t ≤ 1)`, continuous at
  `−⟪x₂, θ₀⟫ = 1/2`;
* `M_MS(θ) = ½‖θ₀‖² − ½‖θ − θ₀‖²`, so `θ₀` is the unique maximizer and `H_MS = I`;
* `C_MS(s, t) = ½ ∑ⱼ K(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)`, `K(a, b) = a ∧ b − a ∧ 0 − 0 ∧ b`; the limit process
  is `G₀(s) = B₀(⟪b₀, s⟫) + B₁(⟪b₁, s⟫)` for two independent two-sided Brownian motions with
  variance parameter `1/2`, and the maximizer of `G₀(s) − ½‖s‖²` is
  `ŝ = ŝ₀ b₀ + ŝ₁ b₁` with `ŝⱼ` the a.s. unique maximizer of `Bⱼ(u) − u²/2`.

## Relation to Condition MS

This law is not an instance of the paper's Condition MS: `x₁ ~ Uniform[0, 1]` has no everywhere
positive conditional density (Condition MS (ii)), and `u ~ Uniform[−1/2, 1/2]` has no
`S_F` times continuously differentiable distribution function (Condition MS (i)). It satisfies
the hypotheses of `weakConv_msVecEstimator_argmax`, which use only the bounded conditional
density, its continuity at `−⟪x₂, θ₀⟫`, and the smoothness of `M_MS` near `θ₀`.

## Main declarations

* `msVecExample`, `msVecDensity`, `msVecTheta0`, `hasMsCondDensity_msVecExample`,
  `integral_msCritVec_msVecExample`.
* `exists_msVecLimit`: the limit process and its maximizer.
* `exists_isMaxOn_sampleMean_msCritVec`, `msVecEstimator`: exact maximizers exist.
* `weakConv_msVecExample_argmax`: **display (9) for the concrete model**, no hypotheses.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Exact maximizers -/

section Estimator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `M̂ₙ(θ) = n⁻¹ ∑ᵢ m_MS(zᵢ, θ)` takes finitely many values, so it attains its maximum on every
nonempty `Θ`: exact maximizers exist. -/
theorem exists_isMaxOn_sampleMean_msCritVec {Θ : Set E} (hΘ : Θ.Nonempty) (n : ℕ)
    (x : Fin n → Bool × ℝ × E) : ∃ θ ∈ Θ, ∀ θ' ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCritVec θ' (x i) ≤ (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i) := by
  set g : E → ℝ := fun θ => (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)
  set G : (Fin n → Bool) → ℝ := fun v => (n : ℝ)⁻¹ * ∑ i,
    boolSign (x i).1 * (if v i then 1 else 0)
  have hgG : ∀ θ, g θ = G fun i => decide (0 ≤ msIndex θ (x i)) := by
    intro θ
    simp only [g, G]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ msIndex θ (x i) <;> simp [msCritVec, h]
  have hfin : (g '' Θ).Finite :=
    (Set.finite_range G).subset (by rintro _ ⟨θ, -, rfl⟩; exact ⟨_, (hgG θ).symm⟩)
  have hne : (g '' Θ).Nonempty := hΘ.image g
  obtain ⟨θ, hθ, hθeq⟩ := hne.csSup_mem hfin
  refine ⟨θ, hθ, fun θ' hθ' => ?_⟩
  change g θ' ≤ g θ
  rw [hθeq]
  exact le_csSup hfin.bddAbove (mem_image_of_mem g hθ')

/-- An exact maximizer of the maximum score criterion `M̂ₙ` over `Θ` (for `Θ` nonempty). -/
noncomputable def msVecEstimator {Θ : Set E} (hΘ : Θ.Nonempty) (n : ℕ)
    (x : Fin n → Bool × ℝ × E) : E :=
  Classical.choose (exists_isMaxOn_sampleMean_msCritVec hΘ n x)

theorem msVecEstimator_mem {Θ : Set E} (hΘ : Θ.Nonempty) (n : ℕ) (x : Fin n → Bool × ℝ × E) :
    msVecEstimator hΘ n x ∈ Θ :=
  (Classical.choose_spec (exists_isMaxOn_sampleMean_msCritVec hΘ n x)).1

/-- **Exact maximizers satisfy the near-maximization hypothesis** of
`weakConv_msVecEstimator_argmax`, for every law `P` (the events are empty). -/
theorem tendsto_near_msVecEstimator [MeasurableSpace E] (P : Measure (Bool × ℝ × E))
    {Θ : Set E} (hΘ : Θ.Nonempty) {r : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCritVec (msVecEstimator hΘ n x) (x i) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr fun n => ?_
  symm
  refine Eq.trans (congrArg (fun s => (Measure.pi fun _ : Fin n => P) s) ?_)
    (measure_empty (μ := Measure.pi fun _ : Fin n => P))
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
  intro θ hθ
  have h := (Classical.choose_spec (exists_isMaxOn_sampleMean_msCritVec hΘ n x)).2 θ hθ
  have : 0 ≤ ε / r n ^ 2 := div_nonneg hε.le (sq_nonneg _)
  exact h.trans (le_add_of_nonneg_right this)

end Estimator

/-! ### The model -/

section Model

/-- The plane `ℝ²` with the Euclidean inner product. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The standard orthonormal basis `b₀, b₁` of `ℝ²`. -/
noncomputable abbrev msVecBasis : OrthonormalBasis (Fin 2) ℝ E2 := EuclideanSpace.basisFun (Fin 2) ℝ

/-- `w = (y, x) ↦ (y, x, v)`. -/
def msVecEmbed (v : E2) (w : Bool × ℝ) : Bool × ℝ × E2 := (w.1, w.2, v)

theorem measurable_msVecEmbed (v : E2) : Measurable (msVecEmbed v) := by
  unfold msVecEmbed; fun_prop

/-- **The model**: the mixture with weights `1/2` of the images of `ermExample`
(`x₁ ~ Uniform[0, 1]`, `P(y = 1 | x₁) = x₁`) under `w ↦ (w, b₀)` and `w ↦ (w, b₁)`. -/
noncomputable def msVecExample : Measure (Bool × ℝ × E2) :=
  (2⁻¹ : ℝ≥0) • ermExample.map (msVecEmbed (msVecBasis 0)) +
    (2⁻¹ : ℝ≥0) • ermExample.map (msVecEmbed (msVecBasis 1))

instance : IsProbabilityMeasure msVecExample := by
  constructor
  rw [msVecExample, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply (measurable_msVecEmbed _) MeasurableSet.univ,
    Measure.map_apply (measurable_msVecEmbed _) MeasurableSet.univ, preimage_univ,
    preimage_univ, measure_univ, ← add_smul, show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by norm_num, one_smul]

/-- Lower integrals against `msVecExample`. -/
theorem lintegral_msVecExample {g : Bool × ℝ × E2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂msVecExample = 2⁻¹ * ∫⁻ w, g (msVecEmbed (msVecBasis 0) w) ∂ermExample +
      2⁻¹ * ∫⁻ w, g (msVecEmbed (msVecBasis 1) w) ∂ermExample := by
  rw [msVecExample, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hg (measurable_msVecEmbed _), lintegral_map hg (measurable_msVecEmbed _)]
  simp [ENNReal.smul_def]

/-- Integrals against `msVecExample`. -/
theorem integral_msVecExample {g : Bool × ℝ × E2 → ℝ} (hg : Measurable g)
    (hi : ∀ j : Fin 2, Integrable (fun w => g (msVecEmbed (msVecBasis j) w)) ermExample) :
    ∫ z, g z ∂msVecExample = 2⁻¹ * ∫ w, g (msVecEmbed (msVecBasis 0) w) ∂ermExample +
      2⁻¹ * ∫ w, g (msVecEmbed (msVecBasis 1) w) ∂ermExample := by
  have hint : ∀ j : Fin 2, Integrable g (ermExample.map (msVecEmbed (msVecBasis j))) := fun j =>
    (integrable_map_measure hg.aestronglyMeasurable
      (measurable_msVecEmbed _).aemeasurable).2 (hi j)
  rw [msVecExample, integral_add_measure (hint 0).smul_measure_nnreal
      (hint 1).smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_map (measurable_msVecEmbed _).aemeasurable hg.aestronglyMeasurable,
    integral_map (measurable_msVecEmbed _).aemeasurable hg.aestronglyMeasurable]
  simp only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul]

/-- **The marginal of `x₁` under `ermExample` is uniform on `[0, 1]`**. -/
theorem lintegral_snd_ermExample {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ w, h w.2 ∂ermExample = ∫⁻ x, h x * ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator 1 x) := by
  rw [ermExample, lintegral_add_measure,
    lintegral_map (f := fun a : Bool × ℝ => h a.2) (hh.comp measurable_snd)
      measurable_prodMk_left,
    lintegral_map (f := fun a : Bool × ℝ => h a.2) (hh.comp measurable_snd)
      measurable_prodMk_left]
  simp only [unitWithDensity]
  rw [lintegral_withDensity_eq_lintegral_mul _ (f := fun x => ENNReal.ofReal x)
      ENNReal.measurable_ofReal hh,
    lintegral_withDensity_eq_lintegral_mul _ (f := fun x => ENNReal.ofReal (1 - x))
      (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)) hh,
    ← lintegral_add_left (f := (fun x => ENNReal.ofReal x) * h)
      (ENNReal.measurable_ofReal.mul hh)]
  have hr : (fun x => h x * ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator 1 x)) =
      (Icc (0 : ℝ) 1).indicator h := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, indicator_of_mem hx]; simp
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
  rw [hr, lintegral_indicator measurableSet_Icc]
  refine setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  simp only [Pi.mul_apply]
  rw [← add_mul, ← ENNReal.ofReal_add hx.1 (by linarith [hx.2])]
  simp

/-- The conditional density `f(x₂, t) = 1(0 ≤ t ≤ 1)` of `x₁` given `x₂`. -/
noncomputable def msVecDensity (_v : E2) (t : ℝ) : ℝ := (Icc (0 : ℝ) 1).indicator 1 t

theorem measurable_msVecDensity : Measurable (Function.uncurry msVecDensity) :=
  (measurable_one.indicator measurableSet_Icc).comp measurable_snd

theorem msVecDensity_nonneg (v : E2) (t : ℝ) : 0 ≤ msVecDensity v t :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem msVecDensity_le_one (v : E2) (t : ℝ) : msVecDensity v t ≤ 1 := by
  unfold msVecDensity
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem ht]; rfl
  · rw [indicator_of_notMem ht]; norm_num

/-- **The density part of Condition MS (ii)** for the model. -/
theorem hasMsCondDensity_msVecExample : HasMsCondDensity msVecExample msVecDensity := by
  intro g hg
  have hΦ : Measurable fun v : E2 => ∫⁻ t, g (v, t) * ENNReal.ofReal (msVecDensity v t) :=
    Measurable.lintegral_prod_right' (f := fun p : E2 × ℝ =>
      g p * ENNReal.ofReal (msVecDensity p.1 p.2))
      (hg.mul (ENNReal.measurable_ofReal.comp measurable_msVecDensity))
  rw [lintegral_msVecExample (g := fun z => g (z.2.2, z.2.1)) (hg.comp measurable_x2x1),
    lintegral_msVecExample (g := fun z => ∫⁻ t, g (z.2.2, t) *
      ENNReal.ofReal (msVecDensity z.2.2 t)) (hΦ.comp (measurable_snd.comp measurable_snd))]
  simp only [msVecEmbed]
  rw [lintegral_const, lintegral_const, measure_univ, mul_one, mul_one,
    lintegral_snd_ermExample (h := fun x => g (msVecBasis 0, x))
      (hg.comp (measurable_const.prodMk measurable_id)),
    lintegral_snd_ermExample (h := fun x => g (msVecBasis 1, x))
      (hg.comp (measurable_const.prodMk measurable_id))]
  rfl

theorem integrable_norm_x2_msVecExample :
    Integrable (fun z : Bool × ℝ × E2 => ‖z.2.2‖) msVecExample := by
  have hm : Measurable fun z : Bool × ℝ × E2 => ‖z.2.2‖ :=
    (measurable_snd.comp measurable_snd).norm
  have hint : ∀ j : Fin 2, Integrable (fun z : Bool × ℝ × E2 => ‖z.2.2‖)
      (ermExample.map (msVecEmbed (msVecBasis j))) := fun j =>
    (integrable_map_measure hm.aestronglyMeasurable
      (measurable_msVecEmbed _).aemeasurable).2 (by
        simp only [Function.comp_def, msVecEmbed]; exact integrable_const _)
  exact (hint 0).smul_measure_nnreal.add_measure (hint 1).smul_measure_nnreal

/-- The true parameter `θ₀ = −(b₀ + b₁)/2`. -/
noncomputable def msVecTheta0 : E2 := -(2⁻¹ : ℝ) • (msVecBasis 0 + msVecBasis 1)

theorem msVec_inner_basis_basis (i j : Fin 2) :
    ⟪msVecBasis i, msVecBasis j⟫ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.1 msVecBasis.orthonormal i j

theorem inner_basis_msVecTheta0 (j : Fin 2) : ⟪msVecBasis j, msVecTheta0⟫ = -2⁻¹ := by
  rw [msVecTheta0, inner_smul_right, inner_add_right, msVec_inner_basis_basis,
    msVec_inner_basis_basis]
  fin_cases j <;> simp

/-- `m_MS((y, x, bⱼ), θ) = m_ERM((y, x), −⟪bⱼ, θ⟫) + 1(y = 1)`. -/
theorem msCritVec_msVecEmbed (θ v : E2) (w : Bool × ℝ) :
    msCritVec θ (msVecEmbed v w) = ermCrit (-⟪v, θ⟫) w + if w.1 then 1 else 0 := by
  rw [ermCrit_eq]
  simp only [msCritVec, msIndex, msVecEmbed]
  rcases lt_or_ge w.2 (-⟪v, θ⟫) with h | h
  · have h' : ¬ 0 ≤ w.2 + ⟪v, θ⟫ := by linarith
    rw [ltInd_of_lt h]
    simp only [h', ite_false]
    cases w.1 <;> simp
  · have h' : 0 ≤ w.2 + ⟪v, θ⟫ := by linarith
    rw [ltInd_of_le h]
    simp only [h', ite_true]
    cases w.1 <;> simp

/-- `‖θ − θ₀‖ ≤ 1/2` gives `0 ≤ −⟪bⱼ, θ⟫ ≤ 1`. -/
theorem msVec_neg_inner_basis_mem {θ : E2} (hθ : θ ∈ closedBall msVecTheta0 2⁻¹) (j : Fin 2) :
    0 ≤ -⟪msVecBasis j, θ⟫ ∧ -⟪msVecBasis j, θ⟫ ≤ 1 := by
  rw [mem_closedBall, dist_eq_norm] at hθ
  have h1 : |⟪msVecBasis j, θ - msVecTheta0⟫| ≤ ‖θ - msVecTheta0‖ := by
    have := abs_real_inner_le_norm (msVecBasis j) (θ - msVecTheta0)
    rwa [msVecBasis.orthonormal.1 j, one_mul] at this
  rw [inner_sub_right, inner_basis_msVecTheta0] at h1
  have := abs_le.1 (h1.trans hθ)
  constructor <;> linarith [this.1, this.2]

/-- `‖θ − θ₀‖² = ∑ⱼ (⟪bⱼ, θ⟫ + 1/2)²`. -/
theorem norm_sub_msVecTheta0_sq (θ : E2) :
    ‖θ - msVecTheta0‖ ^ 2 = ∑ j : Fin 2, (⟪msVecBasis j, θ⟫ + 2⁻¹) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← msVecBasis.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm, inner_sub_right, inner_basis_msVecTheta0]; ring

/-- **The population criterion of the model**: `M_MS(θ) = ½‖θ₀‖² − ½‖θ − θ₀‖²` on
`Θ = {‖θ − θ₀‖ ≤ 1/2}` (`‖θ₀‖² = 1/2`). -/
theorem integral_msCritVec_msVecExample {θ : E2} (hθ : θ ∈ closedBall msVecTheta0 2⁻¹) :
    ∫ z, msCritVec θ z ∂msVecExample = 4⁻¹ - 2⁻¹ * ‖θ - msVecTheta0‖ ^ 2 := by
  have hb : ∀ z : Bool × ℝ × E2, |msCritVec θ z| ≤ 1 := abs_msCritVec_le_one θ
  rw [integral_msVecExample (measurable_msCritVec θ) (fun j => Integrable.of_bound
    ((measurable_msCritVec θ).comp (measurable_msVecEmbed _)).aestronglyMeasurable 1
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hb _))]
  simp_rw [msCritVec_msVecEmbed]
  obtain ⟨h00, h01⟩ := msVec_neg_inner_basis_mem hθ 0
  obtain ⟨h10, h11⟩ := msVec_neg_inner_basis_mem hθ 1
  rw [integral_ermCrit_add_label_ermExample h00 h01,
    integral_ermCrit_add_label_ermExample h10 h11, norm_sub_msVecTheta0_sq, Fin.sum_univ_two]
  ring

end Model

/-! ### The limit process -/

section Limit

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- `‖s‖² = ∑ⱼ ⟪bⱼ, s⟫²`. -/
theorem msVec_norm_sq_eq_sum_inner_basis (s : E2) :
    ‖s‖ ^ 2 = ∑ j : Fin 2, ⟪msVecBasis j, s⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← msVecBasis.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm]; ring

/-- **The limit process of the model**: on a probability space there are
`G₀(s) = B₀(⟪b₀, s⟫) + B₁(⟪b₁, s⟫)`, a centred Gaussian process with covariance
`∑ⱼ K_{1/2}(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)` (`K_v(a, b) = v (a ∧ b − a ∧ 0 − 0 ∧ b)`), every path continuous,
and a measurable `ŝ`, almost surely the unique maximizer of `G₀(s) − ½‖s‖²`. Built from two
independent copies of the two-sided Brownian motion of `exists_twoSidedBrownianMotion_argmax`
(variance parameter `1/2`, drift `−u²/2`); the maximizer is `ŝ = ŝ₀ b₀ + ŝ₁ b₁`. -/
theorem exists_msVecLimit :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → E2 → ℝ) (sl : Ω' → E2),
      IsProbabilityMeasure P' ∧ (∀ s, Measurable fun ω => G0 ω s) ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s)
        (fun s t => ∑ j : Fin 2, twoSidedBrownianCov 2⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫)
        P' ∧
      Measurable sl ∧
      ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - ‖s‖ ^ 2 / 2 < G0 ω (sl ω) - ‖sl ω‖ ^ 2 / 2 := by
  obtain ⟨Ω, _, P, G, sl1, hP, hGm, hGc, -, hG, hslm, hsl⟩ :=
    exists_twoSidedBrownianMotion_argmax 2⁻¹ 2⁻¹ (by norm_num) (by norm_num)
  set c : Fin 2 → E2 → ℝ := fun j s => ⟪msVecBasis j, s⟫ with hc
  set Z : ℝ ⊕ ℝ → Ω × Ω → ℝ := Sum.elim (fun u ω => G u ω.1) fun u ω => G u ω.2 with hZ
  have hZG := isCenteredGaussianProcess_sumElim_prod hG hG
  rw [← hZ] at hZG
  have hZ2 : ∀ a, MemLp (Z a) 2 (P.prod P) :=
    fun a => (hZG.isGaussianProcess.hasGaussianLaw_eval a).memLp_two
  set G0 : Ω × Ω → E2 → ℝ := fun ω s => G (c 0 s) ω.1 + G (c 1 s) ω.2 with hG0def
  have hrep : ∀ s, (fun ω => G0 ω s) = fun ω => Z (.inl (c 0 s)) ω + Z (.inr (c 1 s)) ω :=
    fun s => rfl
  have hcont : ∀ j, Continuous (c j) := fun j => continuous_const.inner continuous_id
  set sl : Ω × Ω → E2 := fun ω => sl1 ω.1 • msVecBasis 0 + sl1 ω.2 • msVecBasis 1 with hsldef
  have hcsl : ∀ ω, c 0 (sl ω) = sl1 ω.1 ∧ c 1 (sl ω) = sl1 ω.2 := fun ω => by
    simp only [hc, hsldef, inner_add_right, inner_smul_right, msVec_inner_basis_basis]
    norm_num
  refine ⟨Ω × Ω, inferInstance, P.prod P, G0, sl, inferInstance, fun s => ?_, fun ω => ?_,
    ⟨?_, fun s => ?_, fun s t => ?_⟩, ?_, ?_⟩
  · exact ((hGm _).comp measurable_fst).add ((hGm _).comp measurable_snd)
  · exact ((hGc ω.1).comp (hcont 0)).add ((hGc ω.2).comp (hcont 1))
  · classical
    refine hZG.isGaussianProcess.of_isGaussianProcess fun s =>
      ⟨{.inl (c 0 s), .inr (c 1 s)},
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({.inl (c 0 s), .inr (c 1 s)} :
            Finset (ℝ ⊕ ℝ)) => ℝ) ⟨.inl (c 0 s), by simp⟩) +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({.inl (c 0 s), .inr (c 1 s)} :
            Finset (ℝ ⊕ ℝ)) => ℝ) ⟨.inr (c 1 s), by simp⟩,
        fun ω => ?_⟩
    simp [hZ, hG0def]
  · rw [hrep, integral_add ((hZ2 _).integrable one_le_two) ((hZ2 _).integrable one_le_two),
      hZG.integral_eq_zero, hZG.integral_eq_zero, add_zero]
  · rw [hrep, hrep, covariance_fun_add_fun_add (hZ2 _) (hZ2 _) (hZ2 _) (hZ2 _)]
    simp only [hZG.covariance_eq, sumKernel, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      add_zero, zero_add, Fin.sum_univ_two, hc]
  · exact ((hslm.comp measurable_fst).smul_const _).add ((hslm.comp measurable_snd).smul_const _)
  · have h1 := (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae hsl
    have h2 := (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae hsl
    filter_upwards [h1, h2] with ω hω1 hω2 s hs
    have hmax : ∀ (h : ∀ u, u ≠ sl1 ω.1 → G u ω.1 - 2⁻¹ * u ^ 2 <
        G (sl1 ω.1) ω.1 - 2⁻¹ * sl1 ω.1 ^ 2) (u : ℝ),
        G u ω.1 - 2⁻¹ * u ^ 2 ≤ G (sl1 ω.1) ω.1 - 2⁻¹ * sl1 ω.1 ^ 2 := fun h u => by
      rcases eq_or_ne u (sl1 ω.1) with hu | hu
      · rw [hu]
      · exact (h u hu).le
    have hmax2 : ∀ u : ℝ, G u ω.2 - 2⁻¹ * u ^ 2 ≤ G (sl1 ω.2) ω.2 - 2⁻¹ * sl1 ω.2 ^ 2 := by
      intro u
      rcases eq_or_ne u (sl1 ω.2) with hu | hu
      · rw [hu]
      · exact (hω2 u hu).le
    have hdec : ∀ s : E2, G0 ω s - ‖s‖ ^ 2 / 2 =
        (G (c 0 s) ω.1 - 2⁻¹ * c 0 s ^ 2) + (G (c 1 s) ω.2 - 2⁻¹ * c 1 s ^ 2) := fun s => by
      rw [msVec_norm_sq_eq_sum_inner_basis, Fin.sum_univ_two]
      simp only [hG0def, hc]; ring
    rw [hdec, hdec, (hcsl ω).1, (hcsl ω).2]
    have hne : c 0 s ≠ sl1 ω.1 ∨ c 1 s ≠ sl1 ω.2 := by
      by_contra h
      push Not at h
      apply hs
      rw [← msVecBasis.sum_repr' s, Fin.sum_univ_two]
      simp only [hsldef]
      rw [← h.1, ← h.2]
    rcases hne with h0 | h1
    · linarith [hω1 _ h0, hmax2 (c 1 s)]
    · linarith [hmax hω1 (c 0 s), hω2 _ h1]

/-- **The covariance kernel `C_MS` of the model**:
`C_MS(s, t) = ½ ∑ⱼ K(⟪bⱼ, s⟫, ⟪bⱼ, t⟫) = ∑ⱼ K_{1/2}(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)`. -/
theorem msCov_msVecExample (s t : E2) :
    msCov msVecExample msVecDensity msVecTheta0 s t =
      ∑ j : Fin 2, twoSidedBrownianCov 2⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ := by
  have hm : Measurable fun z : Bool × ℝ × E2 => msVecDensity z.2.2 (-⟪z.2.2, msVecTheta0⟫) *
      twoSidedBrownianCov 1 ⟪z.2.2, s⟫ ⟪z.2.2, t⟫ := by
    have hv : Measurable fun z : Bool × ℝ × E2 => z.2.2 := measurable_snd.comp measurable_snd
    have hi : ∀ u : E2, Measurable fun z : Bool × ℝ × E2 => ⟪z.2.2, u⟫ := fun u =>
      (continuous_id.inner continuous_const).measurable.comp hv
    refine (measurable_msVecDensity.comp (hv.prodMk (hi msVecTheta0).neg)).mul ?_
    unfold twoSidedBrownianCov
    exact measurable_const.mul ((((hi s).min (hi t)).sub ((hi s).min (measurable_const (a := 0)))).sub
      ((measurable_const (a := 0)).min (hi t)))
  rw [msCov, integral_msVecExample hm (fun j => by
    simp only [msVecEmbed]; exact integrable_const _)]
  have hu : ermExample.real (univ : Set (Bool × ℝ)) = 1 := by simp [Measure.real]
  simp only [msVecEmbed, integral_const, hu, one_smul, Fin.sum_univ_two]
  have hd : ∀ j : Fin 2, msVecDensity (msVecBasis j) (-⟪msVecBasis j, msVecTheta0⟫) = 1 :=
    fun j => by
      rw [inner_basis_msVecTheta0, msVecDensity, indicator_of_mem]
      · rfl
      · constructor <;> norm_num
  rw [hd, hd]
  simp only [twoSidedBrownianCov]
  ring

end Limit

/-! ### Display (9) for the model -/

section Display9Example

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **Theorem 1, display (9), for the maximum score estimator in the concrete model with
`d = 2`, with no hypotheses**: for `msVecExample` (`x₂ ∈ {b₀, b₁}` uniformly, independent of
`x₁ ~ Uniform[0, 1]`, `P(y = 1 | x) = x₁`), `Θ = {‖θ − θ₀‖ ≤ 1/2}`, `θ₀ = −(b₀ + b₁)/2`, and the
exact maximum score estimator `θ̂ₙ = msVecEstimator`, there are a probability space `(Ω', P')`,
a centred Gaussian process `G₀` on `ℝ²` with covariance
`C_MS(s, t) = ∑ⱼ K_{1/2}(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)` (`K_v(a, b) = v (a ∧ b − a ∧ 0 − 0 ∧ b)`), every
path continuous, and a measurable `ŝ`, almost surely the unique maximizer of `G₀(s) − ½‖s‖²`
(here `H_MS = I`), with `n^{1/3}(θ̂ₙ − θ₀) ⇝ ŝ`.

The law is not an instance of the paper's Condition MS (no everywhere positive density of `x₁`
given `x₂`, and a uniform `u` whose distribution function is not continuously differentiable);
it satisfies the hypotheses of `weakConv_msVecEstimator_argmax`. -/
theorem weakConv_msVecExample_argmax :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → E2 → ℝ) (sl : Ω' → E2),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s)
        (fun s t => ∑ j : Fin 2, twoSidedBrownianCov 2⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫)
        P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - ‖s‖ ^ 2 / 2 < G0 ω (sl ω) - ‖sl ω‖ ^ 2 / 2) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => msVecExample)
        (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) •
          (msVecEstimator (Θ := closedBall msVecTheta0 2⁻¹)
            (nonempty_closedBall.2 (by norm_num : (0 : ℝ) ≤ 2⁻¹)) n x -
            msVecTheta0)) atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, sl, hP', hG0m, hG0c, hG0, hslm, hsl⟩ := exists_msVecLimit
  refine ⟨Ω', inferInstance, P', G0, sl, hP', hG0c, hG0, hslm, hsl, ?_⟩
  set θ0 := msVecTheta0
  set Θ : Set E2 := closedBall θ0 2⁻¹
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  -- the population criterion and its derivatives
  set DM : E2 → E2 →L[ℝ] ℝ := fun θ => -(innerSL ℝ (θ - θ0)) with hDMdef
  set D2M : E2 → E2 →L[ℝ] E2 →L[ℝ] ℝ := fun _ => -(innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)
    with hD2Mdef
  have hform : ∀ θ : E2, HasFDerivAt (fun θ => 4⁻¹ - 2⁻¹ * ‖θ - θ0‖ ^ 2) (DM θ) θ := by
    intro θ
    have h1 := (hasStrictFDerivAt_norm_sq (θ - θ0)).hasFDerivAt.comp θ
      ((hasFDerivAt_id θ).sub_const θ0)
    have h2 := (h1.const_mul (2⁻¹ : ℝ)).const_sub (4⁻¹ : ℝ)
    refine h2.congr_fderiv ?_
    ext h
    simp [hDMdef, innerSL_apply_apply]
  have hDM : ∀ θ ∈ ball θ0 2⁻¹,
      HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂msVecExample) (DM θ) θ := by
    intro θ hθ
    refine (hform θ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hθ] with θ' hθ'
    exact integral_msCritVec_msVecExample (ball_subset_closedBall hθ')
  have hD2M : ∀ θ ∈ ball θ0 2⁻¹, HasFDerivAt DM (D2M θ) θ := by
    intro θ _
    have heq : DM = fun θ => -((innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) θ - innerSL ℝ θ0) := by
      funext θ; simp [hDMdef, map_sub]
    rw [heq]
    exact ((innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ).hasFDerivAt.sub_const _).neg
  have hi : ∀ v : E2, D2M θ0 v v = -‖v‖ ^ 2 := fun v => by
    show -⟪v, v⟫ = _
    rw [real_inner_self_eq_norm_sq]
  have hpd : ∀ h : E2, h ≠ 0 → D2M θ0 h h < 0 := by
    intro h hh
    rw [hi, neg_lt_zero]
    exact pow_pos (norm_pos_iff.2 hh) 2
  have huniq : ∀ θ ∈ Θ, θ ≠ θ0 →
      ∫ z, msCritVec θ z ∂msVecExample < ∫ z, msCritVec θ0 z ∂msVecExample := by
    intro θ hθ hne
    rw [integral_msCritVec_msVecExample hθ,
      integral_msCritVec_msVecExample (mem_closedBall_self hη.le), sub_self, norm_zero]
    have : 0 < ‖θ - θ0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  -- almost every `x₂` is a basis vector, where `f` is continuous at `1/2`
  have hfc : ∀ᵐ z ∂msVecExample, ContinuousAt (msVecDensity z.2.2) (-⟪z.2.2, θ0⟫) := by
    have hS : MeasurableSet {z : Bool × ℝ × E2 | z.2.2 ∉ ({msVecBasis 0, msVecBasis 1} :
        Set E2)} :=
      ((measurableSet_insert.2 (measurableSet_singleton _)).compl).preimage
        (measurable_snd.comp measurable_snd)
    have hnull : msVecExample {z : Bool × ℝ × E2 | z.2.2 ∉ ({msVecBasis 0, msVecBasis 1} :
        Set E2)} = 0 := by
      rw [msVecExample, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.map_apply (measurable_msVecEmbed _) hS,
        Measure.map_apply (measurable_msVecEmbed _) hS]
      have e : ∀ j : Fin 2, msVecEmbed (msVecBasis j) ⁻¹' {z : Bool × ℝ × E2 |
          z.2.2 ∉ ({msVecBasis 0, msVecBasis 1} : Set E2)} = ∅ := fun j => by
        ext w; fin_cases j <;> simp [msVecEmbed]
      rw [e, e]; simp
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hnull
    simp only [mem_ofPred_eq] at hz ⊢
    intro hmem
    apply hz
    have hval : -⟪z.2.2, θ0⟫ = 2⁻¹ := by
      rcases hmem with h | h <;> rw [h, inner_basis_msVecTheta0] <;> norm_num
    rw [hval]
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 (2⁻¹ : ℝ) := isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hIoo] with t ht
    simp [msVecDensity, indicator_of_mem (Ioo_subset_Icc_self ht)]
  -- the limit process in the form of the general theorem
  have hcov : msCov msVecExample msVecDensity θ0 = fun s t =>
      ∑ j : Fin 2, twoSidedBrownianCov 2⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ :=
    funext fun s => funext fun t => msCov_msVecExample s t
  have hsl' : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M θ0 s s / 2 < G0 ω (sl ω) + D2M θ0 (sl ω) (sl ω) / 2 := by
    filter_upwards [hsl] with ω h s hs
    rw [hi, hi]
    have := h s hs
    linarith
  exact weakConv_msVecEstimator_argmax msVecExample hasMsCondDensity_msVecExample
    measurable_msVecDensity msVecDensity_nonneg msVecDensity_le_one
    integrable_norm_x2_msVecExample (isCompact_closedBall θ0 2⁻¹) (convex_closedBall θ0 2⁻¹)
    hη ball_subset_closedBall hfc hDM hD2M continuousAt_const hpd huniq hG0m hG0c
    (hcov ▸ hG0) hslm hsl' (fun n x => msVecEstimator_mem _ n x)
    (fun ε hε => tendsto_near_msVecEstimator msVecExample _ hε)

end Display9Example

end CubeRoot

end EmpiricalProcess
