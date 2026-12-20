/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootPanelMaxScore
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrapExample

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.2: a concrete panel law with `d = 2`

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 4.2 and Theorem 1, displays (9) and
(10) (p. 2210); Supplemental Material, Condition PMS and Corollary PMS (p. 21).

A concrete panel binary response law with two free coefficients, `x₂ ∈ ℝ²`, for which every
hypothesis of `weakConv_pmsEstimator_argmax` and `condWeakConvOuterProb_pmsBootstrap_argmax` is
verified and the limit process is constructed, so displays (9) and (10) hold for the panel
maximum score estimator with no hypotheses.

## The model

`x₂` is one of the standard basis vectors `b₀, b₁` of `ℝ²` with probability `1/2` each,
independent of `x₁ ~ Uniform[0, 1]`. Given `(x₁, x₂)`, with probability `1/2` there is no
switch (`Y₁ = Y₂ = 0`, so `y = 0`), and with probability `1/2` there is a switch with
`P(Y₂ = 1, Y₁ = 0 | x) = x₁` and `P(Y₂ = 0, Y₁ = 1 | x) = 1 − x₁` (`pmsExample`). Thus
`P(y = 1 | x) = x₁/2`, `P(y = −1 | x) = (1 − x₁)/2`, `P(y = 0 | x) = 1/2`, so
`E[y | x] = x₁ − 1/2` changes sign at the index `x₁ + ⟪x₂, θ₀⟫ = 0` for `θ₀ = −(b₀ + b₁)/2`,
and `E[y² | x] = 1/2`. On `Θ = {‖θ − θ₀‖ ≤ 1/2}`:

* the conditional density of `x₁` given `x₂` is `f(x₂, t) = 1(0 ≤ t ≤ 1)` and the weighted
  conditional density is `ψ = f/2`;
* `M_PMS(θ) = 1/8 − ¼‖θ − θ₀‖²`, so `θ₀` is the unique maximizer and `H_PMS = ½ I`;
* `C_PMS(s, t) = ∑ⱼ K_{1/4}(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)`, `K_v(a, b) = v (a ∧ b − a ∧ 0 − 0 ∧ b)`; the
  limit process is `G₀(s) = B₀(⟪b₀, s⟫) + B₁(⟪b₁, s⟫)` for two independent two-sided Brownian
  motions with variance parameter `1/4`, and the maximizer of `G₀(s) − ¼‖s‖²` is
  `ŝ = ŝ₀ b₀ + ŝ₁ b₁` with `ŝⱼ` the a.s. unique maximizer of `Bⱼ(u) − u²/4`.

The law is the mixture `½ (switch image of msVecExample) + ½ (no-switch image)` of the maximum
score law `msVecExample` of `EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample`.

## Relation to Condition PMS

As for the maximum score example, `x₁ ~ Uniform[0, 1]` has no everywhere positive density, so
this law is not an instance of the paper's Condition PMS (ii); it satisfies the hypotheses of
the Lean theorems, which use only the bounded densities and their continuity at the index.
It is a genuine panel law: `y = 0` with probability `1/2`, so `E[y² | x] ≠ 1` and the weighted
density `ψ` differs from `f`.

## Main declarations

* `pmsExample`, `map_regressors_pmsExample`, `hasMsCondDensity_pmsExample`,
  `hasIndexWeightDensity_pmsExample`, `integral_pmsCrit_pmsExample`, `indexCov_pmsExample`.
* `exists_basisLimit`, `exists_pmsLimit`: the limit process and its maximizer.
* `exists_isMaxOn_sampleMean_indexCrit`, `indexEstimator`: exact maximizers exist.
* `weakConv_pmsExample_argmax`: **display (9) for the concrete model**, no hypotheses.
* `condWeakConvOuterProb_pmsExample_bootstrap_argmax`: **display (10) for the concrete model**,
  no hypotheses (measurable near maximizers, `H̃ₙ = H_PMS`).
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Exact maximizers of weighted index criteria -/

section Estimator

variable {Z : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `M̂ₙ(θ) = n⁻¹∑ᵢ w(zᵢ) 1(x₁ᵢ + ⟪x₂ᵢ, θ⟫ ≥ 0)` takes finitely many values, so it attains its
maximum on every nonempty `Θ`. -/
theorem exists_isMaxOn_sampleMean_indexCrit (w x1 : Z → ℝ) (x2 : Z → E) {Θ : Set E}
    (hΘ : Θ.Nonempty) (n : ℕ) (x : Fin n → Z) : ∃ θ ∈ Θ, ∀ θ' ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 θ' (x i) ≤
        (n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 θ (x i) := by
  set g : E → ℝ := fun θ => (n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 θ (x i)
  set G : (Fin n → Bool) → ℝ := fun v => (n : ℝ)⁻¹ * ∑ i, w (x i) * (if v i then 1 else 0)
  have hgG : ∀ θ, g θ = G fun i => decide (0 ≤ x1 (x i) + ⟪x2 (x i), θ⟫) := by
    intro θ
    simp only [g, G]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ x1 (x i) + ⟪x2 (x i), θ⟫ <;> simp [indexCrit, h]
  have hfin : (g '' Θ).Finite :=
    (Set.finite_range G).subset (by rintro _ ⟨θ, -, rfl⟩; exact ⟨_, (hgG θ).symm⟩)
  have hne : (g '' Θ).Nonempty := hΘ.image g
  obtain ⟨θ, hθ, hθeq⟩ := hne.csSup_mem hfin
  refine ⟨θ, hθ, fun θ' hθ' => ?_⟩
  change g θ' ≤ g θ
  rw [hθeq]
  exact le_csSup hfin.bddAbove (mem_image_of_mem g hθ')

/-- An exact maximizer of the weighted index criterion over `Θ` (for `Θ` nonempty). -/
noncomputable def indexEstimator (w x1 : Z → ℝ) (x2 : Z → E) {Θ : Set E} (hΘ : Θ.Nonempty)
    (n : ℕ) (x : Fin n → Z) : E :=
  Classical.choose (exists_isMaxOn_sampleMean_indexCrit w x1 x2 hΘ n x)

theorem indexEstimator_mem (w x1 : Z → ℝ) (x2 : Z → E) {Θ : Set E} (hΘ : Θ.Nonempty) (n : ℕ)
    (x : Fin n → Z) : indexEstimator w x1 x2 hΘ n x ∈ Θ :=
  (Classical.choose_spec (exists_isMaxOn_sampleMean_indexCrit w x1 x2 hΘ n x)).1

/-- **Exact maximizers satisfy the near-maximization hypothesis**, for every law (the events
are empty). -/
theorem tendsto_near_indexEstimator [MeasurableSpace Z] (P : Measure Z) (w x1 : Z → ℝ)
    (x2 : Z → E) {Θ : Set E} (hΘ : Θ.Nonempty) {r : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 (indexEstimator w x1 x2 hΘ n x) (x i) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 θ (x i)}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr fun n => ?_
  symm
  refine Eq.trans (congrArg (fun s => (Measure.pi fun _ : Fin n => P) s) ?_)
    (measure_empty (μ := Measure.pi fun _ : Fin n => P))
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
  intro θ hθ
  have h := (Classical.choose_spec (exists_isMaxOn_sampleMean_indexCrit w x1 x2 hΘ n x)).2 θ hθ
  have : 0 ≤ ε / r n ^ 2 := div_nonneg hε.le (sq_nonneg _)
  exact h.trans (le_add_of_nonneg_right this)

/-- **Candidates for the weighted tilted criterion**: for a convex `Θ` containing a ball around
`θ₀` there is a sequence `dₖ ∈ Θ` such that every `θ ∈ Θ` is the limit of a subsequence
`d_{u_j}` with `m̃(z, d_{u_j}) = m̃(z, θ)` eventually, for every `z`. -/
theorem exists_indexTilt_candidates [FiniteDimensional ℝ E] (w x1 : Z → ℝ) (x2 : Z → E)
    (θ0 : E) {Θ : Set E} (hΘ : Convex ℝ Θ) {η : ℝ} (hη : 0 < η) (hball : ball θ0 η ⊆ Θ) :
    ∃ d : ℕ → E, (∀ k, d k ∈ Θ) ∧ ∀ θ ∈ Θ, ∃ u : ℕ → ℕ,
      Tendsto (fun j => d (u j)) atTop (𝓝 θ) ∧
        ∀ z, ∀ᶠ j in atTop, indexTiltCrit w x1 x2 θ0 (d (u j)) z =
          indexTiltCrit w x1 x2 θ0 θ z := by
  obtain ⟨d, hdΘ, hd⟩ := exists_msTilt_candidates θ0 hΘ hη hball
  refine ⟨d, hdΘ, fun θ hθ => ?_⟩
  obtain ⟨u, hu, hz⟩ := hd θ hθ
  refine ⟨u, hu, fun z => ?_⟩
  filter_upwards [hz (indexPt x1 x2 z)] with j hj
  rw [indexTiltCrit_eq_mul_msTiltCrit, indexTiltCrit_eq_mul_msTiltCrit, hj]

end Estimator

/-! ### The model -/

section Model

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- A switch: `(y, x₁, x₂) ↦ (Y₁, Y₂, x₁, x₂) = (¬y, y, x₁, x₂)`, so that `Y₂ − Y₁ = 2y − 1`. -/
def pmsSwitch (z : Bool × ℝ × E2) : Bool × Bool × ℝ × E2 := (!z.1, z.1, z.2.1, z.2.2)

/-- No switch: `(y, x₁, x₂) ↦ (0, 0, x₁, x₂)`, so that `Y₂ − Y₁ = 0`. -/
def pmsStay (z : Bool × ℝ × E2) : Bool × Bool × ℝ × E2 := (false, false, z.2.1, z.2.2)

theorem measurable_pmsSwitch : Measurable pmsSwitch := by unfold pmsSwitch; fun_prop

theorem measurable_pmsStay : Measurable pmsStay := by unfold pmsStay; fun_prop

/-- **The panel model**: the mixture with weights `1/2` of the switch and no-switch images of
the maximum score law `msVecExample`. -/
noncomputable def pmsExample : Measure (Bool × Bool × ℝ × E2) :=
  (2⁻¹ : ℝ≥0) • msVecExample.map pmsSwitch + (2⁻¹ : ℝ≥0) • msVecExample.map pmsStay

instance : IsProbabilityMeasure pmsExample := by
  constructor
  rw [pmsExample, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply measurable_pmsSwitch MeasurableSet.univ,
    Measure.map_apply measurable_pmsStay MeasurableSet.univ, preimage_univ,
    preimage_univ, measure_univ, ← add_smul, show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by norm_num, one_smul]

theorem pmsY_pmsSwitch (z : Bool × ℝ × E2) : pmsY (pmsSwitch z) = boolSign z.1 := by
  cases h : z.1 <;> simp [pmsY, pmsSwitch, h, boolSign]

theorem pmsY_pmsStay (z : Bool × ℝ × E2) : pmsY (pmsStay z) = 0 := by
  simp [pmsY, pmsStay]

/-- **The regressors have the law of the maximum score model**: the law of
`(true, x₁, x₂)` under `pmsExample` is that of `(true, x₁, x₂)` under `msVecExample`. -/
theorem map_regressors_pmsExample :
    pmsExample.map (indexPt pmsX1 pmsX2) =
      msVecExample.map fun z : Bool × ℝ × E2 => ((true, z.2) : Bool × ℝ × E2) := by
  have hm := measurable_indexPt (E := E2) measurable_pmsX1 measurable_pmsX2
  have hφ : Measurable fun z : Bool × ℝ × E2 => ((true, z.2) : Bool × ℝ × E2) :=
    measurable_const.prodMk measurable_snd
  rw [pmsExample, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_map hm measurable_pmsSwitch, Measure.map_map hm measurable_pmsStay]
  have e1 : indexPt pmsX1 pmsX2 ∘ pmsSwitch = fun z : Bool × ℝ × E2 =>
      ((true, z.2) : Bool × ℝ × E2) := rfl
  have e2 : indexPt pmsX1 pmsX2 ∘ pmsStay = fun z : Bool × ℝ × E2 =>
      ((true, z.2) : Bool × ℝ × E2) := rfl
  rw [e1, e2, ← add_smul, show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by norm_num, one_smul]
  all_goals exact hm.aemeasurable

/-- Lower integrals against `pmsExample`. -/
theorem lintegral_pmsExample {g : Bool × Bool × ℝ × E2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂pmsExample = 2⁻¹ * ∫⁻ z, g (pmsSwitch z) ∂msVecExample +
      2⁻¹ * ∫⁻ z, g (pmsStay z) ∂msVecExample := by
  rw [pmsExample, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hg measurable_pmsSwitch, lintegral_map hg measurable_pmsStay]
  simp [ENNReal.smul_def]

/-- Integrals against `pmsExample` of bounded measurable functions. -/
theorem integral_pmsExample {g : Bool × Bool × ℝ × E2 → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, |g z| ≤ C) :
    ∫ z, g z ∂pmsExample = 2⁻¹ * ∫ z, g (pmsSwitch z) ∂msVecExample +
      2⁻¹ * ∫ z, g (pmsStay z) ∂msVecExample := by
  have hint : ∀ (φ : Bool × ℝ × E2 → Bool × Bool × ℝ × E2), Measurable φ →
      Integrable g (msVecExample.map φ) := fun φ hφ =>
    Integrable.of_bound hg.aestronglyMeasurable C
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC z)
  rw [pmsExample, integral_add_measure (hint _ measurable_pmsSwitch).smul_measure_nnreal
      (hint _ measurable_pmsStay).smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_map measurable_pmsSwitch.aemeasurable hg.aestronglyMeasurable,
    integral_map measurable_pmsStay.aemeasurable hg.aestronglyMeasurable]
  simp only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul]

/-- **The density part of Condition PMS (ii)** for the model: `f(x₂, t) = 1(0 ≤ t ≤ 1)`. -/
theorem hasMsCondDensity_pmsExample :
    HasMsCondDensity (pmsExample.map (indexPt pmsX1 pmsX2)) msVecDensity := by
  rw [map_regressors_pmsExample]
  have hφ : Measurable fun z : Bool × ℝ × E2 => ((true, z.2) : Bool × ℝ × E2) :=
    measurable_const.prodMk measurable_snd
  intro g hg
  have hΦ : Measurable fun v : E2 => ∫⁻ t, g (v, t) * ENNReal.ofReal (msVecDensity v t) :=
    Measurable.lintegral_prod_right' (f := fun p : E2 × ℝ =>
      g p * ENNReal.ofReal (msVecDensity p.1 p.2))
      (hg.mul (ENNReal.measurable_ofReal.comp measurable_msVecDensity))
  rw [lintegral_map (f := fun p : Bool × ℝ × E2 => g (p.2.2, p.2.1))
      (hg.comp measurable_x2x1) hφ,
    lintegral_map (f := fun p : Bool × ℝ × E2 =>
      ∫⁻ t, g (p.2.2, t) * ENNReal.ofReal (msVecDensity p.2.2 t))
      (hΦ.comp (measurable_snd.comp measurable_snd)) hφ]
  exact hasMsCondDensity_msVecExample g hg

/-- The weighted conditional density `ψ = E[y² | x] f = f/2` of the model. -/
noncomputable def pmsExampleWeightDensity (v : E2) (t : ℝ) : ℝ := 2⁻¹ * msVecDensity v t

theorem measurable_pmsExampleWeightDensity :
    Measurable (Function.uncurry pmsExampleWeightDensity) :=
  measurable_const.mul measurable_msVecDensity

/-- **The weighted conditional density of the model**:
`E[y² g(x₂, x₁)] = E ∫ g(x₂, t) f(x₂, t)/2 dt`. -/
theorem hasIndexWeightDensity_pmsExample :
    HasIndexWeightDensity pmsExample pmsY pmsX1 pmsX2 pmsExampleWeightDensity := by
  intro g hg
  have hΦ : Measurable fun v : E2 => ∫⁻ t, g (v, t) * ENNReal.ofReal (msVecDensity v t) :=
    Measurable.lintegral_prod_right' (f := fun p : E2 × ℝ =>
      g p * ENNReal.ofReal (msVecDensity p.1 p.2))
      (hg.mul (ENNReal.measurable_ofReal.comp measurable_msVecDensity))
  have hΨ : Measurable fun v : E2 =>
      ∫⁻ t, g (v, t) * ENNReal.ofReal (pmsExampleWeightDensity v t) :=
    Measurable.lintegral_prod_right' (f := fun p : E2 × ℝ =>
      g p * ENNReal.ofReal (pmsExampleWeightDensity p.1 p.2))
      (hg.mul (ENNReal.measurable_ofReal.comp measurable_pmsExampleWeightDensity))
  have hyw : Measurable fun z : Bool × Bool × ℝ × E2 => ENNReal.ofReal (pmsY z ^ 2) :=
    ENNReal.measurable_ofReal.comp (measurable_pmsY.pow_const 2)
  have hreg : Measurable fun z : Bool × Bool × ℝ × E2 => (pmsX2 z, pmsX1 z) :=
    measurable_pmsX2.prodMk measurable_pmsX1
  rw [lintegral_pmsExample (g := fun z => ENNReal.ofReal (pmsY z ^ 2) * g (pmsX2 z, pmsX1 z))
      (hyw.mul (hg.comp hreg)),
    lintegral_pmsExample (g := fun z => ∫⁻ t, g (pmsX2 z, t) *
      ENNReal.ofReal (pmsExampleWeightDensity (pmsX2 z) t)) (hΨ.comp measurable_pmsX2)]
  simp only [pmsY_pmsSwitch, pmsY_pmsStay]
  simp only [pmsX1, pmsX2, pmsSwitch, pmsStay]
  have hsq : ∀ b : Bool, boolSign b ^ 2 = 1 := fun b => by
    cases b <;> simp [boolSign]
  simp only [hsq, ENNReal.ofReal_one, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ENNReal.ofReal_zero, zero_mul, lintegral_zero, mul_zero, add_zero]
  rw [hasMsCondDensity_msVecExample g hg]
  have e : ∀ v : E2, ∫⁻ t, g (v, t) * ENNReal.ofReal (pmsExampleWeightDensity v t) =
      2⁻¹ * ∫⁻ t, g (v, t) * ENNReal.ofReal (msVecDensity v t) := fun v => by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 two_ne_zero)]
    refine lintegral_congr fun t => ?_
    rw [pmsExampleWeightDensity, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos
      (by norm_num), ENNReal.ofReal_ofNat]
    ring
  simp only [e]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 two_ne_zero), ← mul_add, ← add_mul,
    ENNReal.inv_two_add_inv_two, one_mul]

theorem integrable_norm_pmsX2_pmsExample :
    Integrable (fun z : Bool × Bool × ℝ × E2 => ‖pmsX2 z‖) pmsExample := by
  have hm : Measurable fun p : Bool × ℝ × E2 => ‖p.2.2‖ :=
    (measurable_snd.comp measurable_snd).norm
  have h := (integrable_map_measure (μ := pmsExample) hm.aestronglyMeasurable
    (measurable_indexPt (E := E2) measurable_pmsX1 measurable_pmsX2).aemeasurable).1
  refine h ?_
  rw [map_regressors_pmsExample]
  exact (integrable_map_measure hm.aestronglyMeasurable
    (measurable_const.prodMk measurable_snd).aemeasurable).2 integrable_norm_x2_msVecExample

/-- **The population criterion of the model**: `M_PMS(θ) = ½ M_MS(θ) = 1/8 − ¼‖θ − θ₀‖²` on
`Θ = {‖θ − θ₀‖ ≤ 1/2}`. -/
theorem integral_pmsCrit_pmsExample {θ : E2} (hθ : θ ∈ closedBall msVecTheta0 2⁻¹) :
    ∫ z, pmsCrit θ z ∂pmsExample = 8⁻¹ - 4⁻¹ * ‖θ - msVecTheta0‖ ^ 2 := by
  have hm : Measurable (pmsCrit (E := E2) θ) :=
    measurable_indexCrit measurable_pmsY measurable_pmsX1 measurable_pmsX2 θ
  rw [integral_pmsExample hm (C := 1) (fun z => (abs_indexCrit_le _ _ _ θ z).trans
    (abs_pmsY_le_one z))]
  have e1 : ∀ z, pmsCrit θ (pmsSwitch z) = msCritVec θ z := fun z => by
    rw [pmsCrit, indexCrit_eq_mul_msCritVec, pmsY_pmsSwitch]
    simp only [msCritVec, boolSign, indexPt, pmsSwitch, msIndex, pmsX1, pmsX2, ite_true,
      one_mul]
    by_cases h : 0 ≤ z.2.1 + ⟪z.2.2, θ⟫ <;> simp [h]
  have e2 : ∀ z, pmsCrit θ (pmsStay z) = 0 := fun z => by
    rw [pmsCrit, indexCrit_eq_mul_msCritVec, pmsY_pmsStay, zero_mul]
  simp only [e1, e2, integral_zero, mul_zero, add_zero]
  rw [integral_msCritVec_msVecExample hθ]
  ring

/-- **The covariance kernel `C_PMS` of the model**: `C_PMS(s, t) = ½ C_MS(s, t) =
∑ⱼ K_{1/4}(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)`. -/
theorem indexCov_pmsExample (s t : E2) :
    indexCov pmsExample pmsX2 pmsExampleWeightDensity msVecTheta0 s t =
      ∑ j : Fin 2, twoSidedBrownianCov 4⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ := by
  have hφ : Measurable fun z : Bool × ℝ × E2 => ((true, z.2) : Bool × ℝ × E2) :=
    measurable_const.prodMk measurable_snd
  set F : Bool × ℝ × E2 → ℝ := fun p => pmsExampleWeightDensity p.2.2 (-⟪p.2.2, msVecTheta0⟫) *
    twoSidedBrownianCov 1 ⟪p.2.2, s⟫ ⟪p.2.2, t⟫ with hFdef
  have hv : Measurable fun z : Bool × ℝ × E2 => z.2.2 := measurable_snd.comp measurable_snd
  have hi : ∀ u : E2, Measurable fun z : Bool × ℝ × E2 => ⟪z.2.2, u⟫ := fun u =>
    (continuous_id.inner continuous_const).measurable.comp hv
  have hFm : Measurable F := by
    refine (measurable_pmsExampleWeightDensity.comp (hv.prodMk (hi msVecTheta0).neg)).mul ?_
    unfold twoSidedBrownianCov
    exact measurable_const.mul ((((hi s).min (hi t)).sub ((hi s).min (measurable_const (a := 0)))).sub
      ((measurable_const (a := 0)).min (hi t)))
  have h1 : indexCov pmsExample pmsX2 pmsExampleWeightDensity msVecTheta0 s t =
      ∫ p, F p ∂(pmsExample.map (indexPt pmsX1 pmsX2)) :=
    (integral_map_indexPt measurable_pmsX1 measurable_pmsX2 hFm).symm
  rw [h1, map_regressors_pmsExample, integral_map hφ.aemeasurable hFm.aestronglyMeasurable]
  have h2 : (fun z : Bool × ℝ × E2 => F (true, z.2)) = fun z =>
      2⁻¹ * (msVecDensity z.2.2 (-⟪z.2.2, msVecTheta0⟫) *
        twoSidedBrownianCov 1 ⟪z.2.2, s⟫ ⟪z.2.2, t⟫) := funext fun z => by
    simp only [hFdef, pmsExampleWeightDensity]; ring
  rw [h2, integral_const_mul]
  have h3 := msCov_msVecExample s t
  rw [msCov] at h3
  rw [h3]
  simp only [twoSidedBrownianCov, Fin.sum_univ_two]
  ring

end Model

/-! ### The limit process -/

section Limit

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **Limit processes along the coordinate axes of `ℝ²`**: for `v ≥ 0`, `k > 0`, on a
probability space there are `G₀(s) = B₀(⟪b₀, s⟫) + B₁(⟪b₁, s⟫)`, a centred Gaussian process with
covariance `∑ⱼ K_v(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)`, every path continuous, and a measurable `ŝ`, almost surely
the unique maximizer of `G₀(s) − k‖s‖²`. Built from two independent copies of the two-sided
Brownian motion of `exists_twoSidedBrownianMotion_argmax` (variance parameter `v`, drift
`−ku²`). -/
theorem exists_basisLimit (v k : ℝ) (hv : 0 ≤ v) (hk : 0 < k) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → E2 → ℝ) (sl : Ω' → E2),
      IsProbabilityMeasure P' ∧ (∀ s, Measurable fun ω => G0 ω s) ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s)
        (fun s t => ∑ j : Fin 2, twoSidedBrownianCov v ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫)
        P' ∧
      Measurable sl ∧
      ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - k * ‖s‖ ^ 2 < G0 ω (sl ω) - k * ‖sl ω‖ ^ 2 := by
  obtain ⟨Ω, _, P, G, sl1, hP, hGm, hGc, -, hG, hslm, hsl⟩ :=
    exists_twoSidedBrownianMotion_argmax v k hv hk
  set c : Fin 2 → E2 → ℝ := fun j s => ⟪msVecBasis j, s⟫ with hc
  set Zp : ℝ ⊕ ℝ → Ω × Ω → ℝ := Sum.elim (fun u ω => G u ω.1) fun u ω => G u ω.2 with hZ
  have hZG := isCenteredGaussianProcess_sumElim_prod hG hG
  rw [← hZ] at hZG
  have hZ2 : ∀ a, MemLp (Zp a) 2 (P.prod P) :=
    fun a => (hZG.isGaussianProcess.hasGaussianLaw_eval a).memLp_two
  set G0 : Ω × Ω → E2 → ℝ := fun ω s => G (c 0 s) ω.1 + G (c 1 s) ω.2 with hG0def
  have hrep : ∀ s, (fun ω => G0 ω s) = fun ω => Zp (.inl (c 0 s)) ω + Zp (.inr (c 1 s)) ω :=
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
    have hmax : ∀ (h : ∀ u, u ≠ sl1 ω.1 → G u ω.1 - k * u ^ 2 <
        G (sl1 ω.1) ω.1 - k * sl1 ω.1 ^ 2) (u : ℝ),
        G u ω.1 - k * u ^ 2 ≤ G (sl1 ω.1) ω.1 - k * sl1 ω.1 ^ 2 := fun h u => by
      rcases eq_or_ne u (sl1 ω.1) with hu | hu
      · rw [hu]
      · exact (h u hu).le
    have hmax2 : ∀ u : ℝ, G u ω.2 - k * u ^ 2 ≤ G (sl1 ω.2) ω.2 - k * sl1 ω.2 ^ 2 := by
      intro u
      rcases eq_or_ne u (sl1 ω.2) with hu | hu
      · rw [hu]
      · exact (hω2 u hu).le
    have hdec : ∀ s : E2, G0 ω s - k * ‖s‖ ^ 2 =
        (G (c 0 s) ω.1 - k * c 0 s ^ 2) + (G (c 1 s) ω.2 - k * c 1 s ^ 2) := fun s => by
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

/-- **The limit process of the panel model**: `exists_basisLimit` with `v = c = 1/4`: the
covariance is `∑ⱼ K_{1/4}(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)` and `ŝ` maximizes `G₀(s) − ¼‖s‖²`. -/
theorem exists_pmsLimit :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → E2 → ℝ) (sl : Ω' → E2),
      IsProbabilityMeasure P' ∧ (∀ s, Measurable fun ω => G0 ω s) ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s)
        (fun s t => ∑ j : Fin 2, twoSidedBrownianCov 4⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫)
        P' ∧
      Measurable sl ∧
      ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - ‖s‖ ^ 2 / 4 < G0 ω (sl ω) - ‖sl ω‖ ^ 2 / 4 := by
  obtain ⟨Ω', _, P', G0, sl, h1, h2, h3, h4, h5, h6⟩ :=
    exists_basisLimit 4⁻¹ 4⁻¹ (by norm_num) (by norm_num)
  refine ⟨Ω', inferInstance, P', G0, sl, h1, h2, h3, h4, h5, ?_⟩
  filter_upwards [h6] with ω h s hs
  have := h s hs
  linarith

end Limit

/-! ### Displays (9) and (10) for the model -/

section Displays

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The model satisfies the population hypotheses of `weakConv_pmsEstimator_argmax` and
`condWeakConvOuterProb_pmsBootstrap_argmax` with `θ₀ = −(b₀ + b₁)/2`, `Θ = {‖θ − θ₀‖ ≤ 1/2}`,
`DM(θ) = −½⟪θ − θ₀, ·⟫`, `D²M = −½⟪·, ·⟫`. -/
theorem pmsExample_conditions :
    (∀ θ ∈ ball msVecTheta0 2⁻¹, HasFDerivAt (fun θ => ∫ z, pmsCrit θ z ∂pmsExample)
      (-(2⁻¹ : ℝ) • innerSL ℝ (θ - msVecTheta0)) θ) ∧
    (∀ θ ∈ ball msVecTheta0 2⁻¹, HasFDerivAt (fun θ : E2 => -(2⁻¹ : ℝ) •
      innerSL ℝ (θ - msVecTheta0)) (-(2⁻¹ : ℝ) • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)) θ) ∧
    (∀ v : E2, (-(2⁻¹ : ℝ) • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)) v v = -(2⁻¹ * ‖v‖ ^ 2)) ∧
    (∀ θ ∈ closedBall msVecTheta0 2⁻¹, θ ≠ msVecTheta0 →
      ∫ z, pmsCrit θ z ∂pmsExample < ∫ z, pmsCrit msVecTheta0 z ∂pmsExample) ∧
    (∀ᵐ z ∂pmsExample, ContinuousAt (pmsExampleWeightDensity (pmsX2 z))
      (-⟪pmsX2 z, msVecTheta0⟫)) := by
  set θ0 := msVecTheta0
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  have hform : ∀ θ : E2, HasFDerivAt (fun θ => 8⁻¹ - 4⁻¹ * ‖θ - θ0‖ ^ 2)
      (-(2⁻¹ : ℝ) • innerSL ℝ (θ - θ0)) θ := by
    intro θ
    have h1 := (hasStrictFDerivAt_norm_sq (θ - θ0)).hasFDerivAt.comp θ
      ((hasFDerivAt_id θ).sub_const θ0)
    have h2 := (h1.const_mul (4⁻¹ : ℝ)).const_sub (8⁻¹ : ℝ)
    refine h2.congr_fderiv ?_
    ext h
    simp
    ring
  refine ⟨fun θ hθ => (hform θ).congr_of_eventuallyEq ?_, fun θ _ => ?_, fun v => ?_,
    fun θ hθ hne => ?_, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hθ] with θ' hθ'
    exact integral_pmsCrit_pmsExample (ball_subset_closedBall hθ')
  · have heq : (fun θ : E2 => -(2⁻¹ : ℝ) • innerSL ℝ (θ - θ0)) = fun θ =>
        -(2⁻¹ : ℝ) • ((innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ) θ - innerSL ℝ θ0) := by
      funext θ; simp [map_sub]
    rw [heq]
    exact (((innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ).hasFDerivAt.sub_const _).const_smul
      (-(2⁻¹ : ℝ)))
  · show -(2⁻¹ : ℝ) * ⟪v, v⟫ = _
    rw [real_inner_self_eq_norm_sq]; ring
  · rw [integral_pmsCrit_pmsExample hθ,
      integral_pmsCrit_pmsExample (mem_closedBall_self hη.le), sub_self, norm_zero]
    have : 0 < ‖θ - θ0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  · have hS : MeasurableSet {z : Bool × Bool × ℝ × E2 | pmsX2 z ∉
        ({msVecBasis 0, msVecBasis 1} : Set E2)} :=
      ((measurableSet_insert.2 (measurableSet_singleton _)).compl).preimage measurable_pmsX2
    have hnull' : pmsExample {z : Bool × Bool × ℝ × E2 | pmsX2 z ∉
        ({msVecBasis 0, msVecBasis 1} : Set E2)} = 0 := by
      rw [pmsExample, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.map_apply measurable_pmsSwitch hS, Measure.map_apply measurable_pmsStay hS]
      have hS' : MeasurableSet {z : Bool × ℝ × E2 | z.2.2 ∉
          ({msVecBasis 0, msVecBasis 1} : Set E2)} :=
        ((measurableSet_insert.2 (measurableSet_singleton _)).compl).preimage
          (measurable_snd.comp measurable_snd)
      have h0 : msVecExample {z : Bool × ℝ × E2 | z.2.2 ∉
          ({msVecBasis 0, msVecBasis 1} : Set E2)} = 0 := by
        rw [msVecExample, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
          Measure.map_apply (measurable_msVecEmbed _) hS',
          Measure.map_apply (measurable_msVecEmbed _) hS']
        have e : ∀ j : Fin 2, msVecEmbed (msVecBasis j) ⁻¹' {z : Bool × ℝ × E2 |
            z.2.2 ∉ ({msVecBasis 0, msVecBasis 1} : Set E2)} = ∅ := fun j => by
          ext w; fin_cases j <;> simp [msVecEmbed]
        rw [e, e]; simp
      have e1 : pmsSwitch ⁻¹' {z : Bool × Bool × ℝ × E2 | pmsX2 z ∉
          ({msVecBasis 0, msVecBasis 1} : Set E2)} = {z : Bool × ℝ × E2 | z.2.2 ∉
          ({msVecBasis 0, msVecBasis 1} : Set E2)} := rfl
      have e2 : pmsStay ⁻¹' {z : Bool × Bool × ℝ × E2 | pmsX2 z ∉
          ({msVecBasis 0, msVecBasis 1} : Set E2)} = {z : Bool × ℝ × E2 | z.2.2 ∉
          ({msVecBasis 0, msVecBasis 1} : Set E2)} := rfl
      rw [e1, e2, h0]; simp
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hnull'
    simp only [mem_ofPred_eq] at hz ⊢
    intro hmem
    apply hz
    have hval : -⟪pmsX2 z, θ0⟫ = 2⁻¹ := by
      rcases hmem with h | h <;> rw [h, inner_basis_msVecTheta0] <;> norm_num
    rw [hval]
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 (2⁻¹ : ℝ) := isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
    refine (continuousAt_const (y := (2⁻¹ : ℝ))).congr ?_
    filter_upwards [hIoo] with t ht
    simp [pmsExampleWeightDensity, msVecDensity, indicator_of_mem (Ioo_subset_Icc_self ht)]

/-- **Theorem 1, display (9), for the panel maximum score estimator in the concrete model with
`d = 2`, with no hypotheses**: for `pmsExample` (`y = 0` with probability `1/2`;
`E[y | x] = x₁ − 1/2`), `Θ = {‖θ − θ₀‖ ≤ 1/2}`, `θ₀ = −(b₀ + b₁)/2`, and the exact panel maximum
score estimator `θ̂ₙ = indexEstimator`, there are a probability space `(Ω', P')`, a centred
Gaussian process `G₀` on `ℝ²` with covariance `C_PMS(s, t) = ∑ⱼ K_{1/4}(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)`, every
path continuous, and a measurable `ŝ`, almost surely the unique maximizer of
`G₀(s) − ¼‖s‖²` (here `H_PMS = ½ I`), with `n^{1/3}(θ̂ₙ − θ₀) ⇝ ŝ`. -/
theorem weakConv_pmsExample_argmax :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → E2 → ℝ) (sl : Ω' → E2),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s)
        (fun s t => ∑ j : Fin 2, twoSidedBrownianCov 4⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫)
        P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - ‖s‖ ^ 2 / 4 < G0 ω (sl ω) - ‖sl ω‖ ^ 2 / 4) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => pmsExample)
        (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) •
          (indexEstimator pmsY pmsX1 pmsX2 (Θ := closedBall msVecTheta0 2⁻¹)
            (nonempty_closedBall.2 (by norm_num : (0 : ℝ) ≤ 2⁻¹)) n x -
            msVecTheta0)) atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, sl, hP', hG0m, hG0c, hG0, hslm, hsl⟩ := exists_pmsLimit
  refine ⟨Ω', inferInstance, P', G0, sl, hP', hG0c, hG0, hslm, hsl, ?_⟩
  set θ0 := msVecTheta0
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  obtain ⟨hDM, hD2M, hi, huniq, hψc⟩ := pmsExample_conditions
  have hpd : ∀ h : E2, h ≠ 0 → (-(2⁻¹ : ℝ) • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)) h h < 0 := by
    intro h hh
    rw [hi]
    have := pow_pos (norm_pos_iff.2 hh) 2
    linarith
  have hcov : indexCov pmsExample pmsX2 pmsExampleWeightDensity θ0 = fun s t =>
      ∑ j : Fin 2, twoSidedBrownianCov 4⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ :=
    funext fun s => funext fun t => indexCov_pmsExample s t
  have hsl' : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + (-(2⁻¹ : ℝ) • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)) s s / 2 <
        G0 ω (sl ω) + (-(2⁻¹ : ℝ) • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)) (sl ω) (sl ω) / 2 := by
    filter_upwards [hsl] with ω h s hs
    rw [hi, hi]
    have := h s hs
    linarith
  exact weakConv_pmsEstimator_argmax pmsExample hasMsCondDensity_pmsExample
    msVecDensity_nonneg msVecDensity_le_one hasIndexWeightDensity_pmsExample
    measurable_pmsExampleWeightDensity (Bψ := 2⁻¹)
    (fun v t => mul_nonneg (by norm_num) (msVecDensity_nonneg v t))
    (fun v t => by
      have := msVecDensity_le_one v t
      simp only [pmsExampleWeightDensity]; linarith)
    integrable_norm_pmsX2_pmsExample (isCompact_closedBall θ0 2⁻¹) (convex_closedBall θ0 2⁻¹)
    hη ball_subset_closedBall hψc hDM hD2M continuousAt_const hpd huniq hG0m hG0c
    (hcov ▸ hG0) hslm hsl' (fun n x => indexEstimator_mem _ _ _ _ n x)
    (fun ε hε => tendsto_near_indexEstimator pmsExample _ _ _ _ hε)

end Displays
/-! ### Display (10) for the model -/

section Display10Example

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **Theorem 1, display (10), for the panel maximum score estimator in the concrete model with
`d = 2`, with no hypotheses** (non-vacuity of `condWeakConvOuterProb_pmsBootstrap_argmax`): for
`pmsExample`, `Θ = {‖θ − θ₀‖ ≤ 1/2}`, `θ₀ = −(b₀ + b₁)/2`, the canonical i.i.d. data
`Xᵢ(ω) = ωᵢ` under `pmsExample^∞`, and `H̃ₙ = H_PMS = ½ I` (a constant estimator), there are
measurable `θ̂ₙ ∈ Θ` and jointly measurable `θ̃*ₙ ∈ Θ` maximizing the paper's sample criterion
and reshaped bootstrap criterion up to `o_P(n^{−2/3})`, a probability space `(Ω', P')`, a
centred Gaussian process `G₀` with covariance `C_PMS(s, t) = ∑ⱼ K_{1/4}(⟪bⱼ, s⟫, ⟪bⱼ, t⟫)`, every
path continuous, and a measurable `ŝ`, almost surely the unique maximizer of `G₀(s) − ¼‖s‖²`,
such that `n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P ŝ` conditionally on the data. The near maximizers are
measurable selections over countably many candidates for the tilted criterion
(`exists_indexTilt_candidates`, `exists_measurable_near_maxOn_of_approx`), transferred to the
paper's criteria by `tendsto_near_indexTilt_iff_indexCrit_iid` and
`tendsto_near_reshape_indexTilt_iff_indexCrit`. -/
theorem condWeakConvOuterProb_pmsExample_bootstrap_argmax :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → E2 → ℝ) (sl : Ω' → E2)
      (θhat : ℕ → (ℕ → Bool × Bool × ℝ × E2) → E2)
      (θt : ∀ n, (ℕ → Bool × Bool × ℝ × E2) → (Fin n → Fin n) → E2),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s)
        (fun s t => ∑ j : Fin 2, twoSidedBrownianCov 4⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫)
        P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - ‖s‖ ^ 2 / 4 < G0 ω (sl ω) - ‖sl ω‖ ^ 2 / 4) ∧
      (∀ n, Measurable (θhat n)) ∧ (∀ n, Measurable (Function.uncurry (θt n))) ∧
      (∀ n ω, θhat n ω ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ n ω v, θt n ω v ∈ closedBall msVecTheta0 2⁻¹) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => pmsExample)
        {ω | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          (n : ℝ)⁻¹ * ∑ i : Fin n, pmsCrit (θhat n ω) (ω i) +
            ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, pmsCrit θ (ω i)})
        atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
        ((Measure.infinitePi fun _ : ℕ => pmsExample).prod (efronMeasure n))
        {p | ∃ θ ∈ closedBall msVecTheta0 2⁻¹,
          reshape (sampleMean (fun z θ => pmsCrit θ z) (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => pmsCrit θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
            ((2⁻¹ : ℝ) • innerSL ℝ) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          reshape (sampleMean (fun z θ => pmsCrit θ z) (fun j => p.1 (p.2 j)))
            (sampleMean (fun z θ => pmsCrit θ z) (fun i : Fin n => p.1 i)) (θhat n p.1)
            ((2⁻¹ : ℝ) • innerSL ℝ) θ}) atTop (𝓝 0)) ∧
      CondWeakConvOuterProb (Measure.infinitePi fun _ : ℕ => pmsExample)
        (fun n ω => (efronMeasure n).map fun v =>
          (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω v - θhat n ω)) atTop (P'.map sl) := by
  obtain ⟨Ω', _, P', G0, sl, hP', hG0m, hG0c, hG0, hslm, hsl⟩ := exists_pmsLimit
  set θ0 := msVecTheta0
  set Θ : Set E2 := closedBall θ0 2⁻¹
  set Z := Bool × Bool × ℝ × E2
  set μ : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ => pmsExample with hμdef
  set H : E2 →L[ℝ] E2 →L[ℝ] ℝ := (2⁻¹ : ℝ) • innerSL ℝ with hHdef
  have hη : (0 : ℝ) < 2⁻¹ := by norm_num
  have hΘc : Convex ℝ Θ := convex_closedBall θ0 2⁻¹
  have hball : ball θ0 2⁻¹ ⊆ Θ := ball_subset_closedBall
  have hnull : ∀ θ : E2, pmsExample {z | pmsX1 z + ⟪pmsX2 z, θ⟫ = 0} = 0 :=
    measure_index_eq_zero measurable_pmsX1 measurable_pmsX2 hasMsCondDensity_pmsExample
      msVecDensity_le_one
  have hX : ∀ i, Measurable fun ω : ℕ → Z => ω i := fun i => measurable_pi_apply i
  have hlawn : ∀ n, μ.map (fun (ω : ℕ → Z) (i : Fin n) => ω i) =
      Measure.pi fun _ => pmsExample :=
    fun n => Measure.map_infinitePi_fin_eq_pi pmsExample n
  set m : E2 → Z → ℝ := indexTiltCrit pmsY pmsX1 pmsX2 θ0 with hmdef
  have hm : ∀ θ, Measurable (m θ) :=
    measurable_indexTiltCrit measurable_pmsY measurable_pmsX1 measurable_pmsX2 θ0
  have hmb : ∀ θ z, |m θ z| ≤ 1 := fun θ z =>
    (abs_indexTiltCrit_le _ _ _ θ0 θ z).trans (abs_pmsY_le_one z)
  obtain ⟨d, hdΘ, hdapprox⟩ := exists_indexTilt_candidates pmsY pmsX1 pmsX2 θ0 hΘc hη hball
  -- the tilted sample criterion and a measurable near maximizer
  have hsel1 : ∀ n : ℕ, ∃ g : (ℕ → Z) → E2, Measurable g ∧ (∀ ω, g ω ∈ Θ) ∧
      ∀ ω, ∀ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i : Fin n, m θ (ω i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, m (g ω) (ω i) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d k)
      (f := fun (ω : ℕ → Z) θ => (n : ℝ)⁻¹ * ∑ i : Fin n, m θ (ω i))
      (fun k => measurable_const) (fun k _ => hdΘ k) (fun k => ?_) (fun ω θ hθ τ hτ => ?_)
      (fun ω => ⟨1, ?_⟩) (ermBootTol_pos n)
    · exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
        (hm (d k)).comp (measurable_pi_apply (i : ℕ)))
    · obtain ⟨u, -, hu⟩ := hdapprox θ hθ
      obtain ⟨j, hj⟩ := (eventually_all.2 fun i : Fin n => hu (ω i)).exists
      refine ⟨u j, ?_⟩
      simp only [hmdef, hj]
      linarith
    · rintro _ ⟨k, rfl⟩
      exact (le_abs_self _).trans (abs_inv_mul_sum_le_one (hmb (d k)) fun i : Fin n => ω i)
  choose θhat hθhatm hθhatΘ hθhatmax using hsel1
  -- the tilted reshaped bootstrap criterion and a measurable near maximizer
  have hboot : ∀ n (j : Fin n), Measurable fun p : (ℕ → Z) × (Fin n → Fin n) => p.1 (p.2 j) :=
    fun n j => measurable_from_prod_countable_left fun w => by
      exact measurable_pi_apply ((w j : Fin n) : ℕ)
  have hquad0 : ∀ θh θ : E2, quadDrift θh H θ ≤ 0 := fun θh θ => by
    show -(1 / 2) * ((2⁻¹ : ℝ) * ⟪θ - θh, θ - θh⟫) ≤ 0
    rw [real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖θ - θh‖]
  have hsel2 : ∀ n : ℕ, ∃ g : (ℕ → Z) × (Fin n → Fin n) → E2, Measurable g ∧ (∀ p, g p ∈ Θ) ∧
      ∀ p, ∀ θ ∈ Θ,
        reshape (sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => m θ z) (fun i : Fin n => p.1 i)) (θhat n p.1) H θ ≤
        reshape (sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => m θ z) (fun i : Fin n => p.1 i)) (θhat n p.1) H
          (g p) + ermBootTol n := by
    intro n
    refine exists_measurable_near_maxOn_of_approx (c := fun k _ => d k)
      (f := fun (p : (ℕ → Z) × (Fin n → Fin n)) θ =>
        reshape (sampleMean (fun z θ => m θ z) (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => m θ z) (fun i : Fin n => p.1 i)) (θhat n p.1) H θ)
      (fun k => measurable_const) (fun k _ => hdΘ k) (fun k => ?_) (fun p θ hθ τ hτ => ?_)
      (fun p => ⟨2, ?_⟩) (ermBootTol_pos n)
    · simp only [reshape, sampleMean]
      refine ((measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        (hm (d k)).comp (hboot n j))).sub
        (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          (hm (d k)).comp ((measurable_pi_apply _).comp measurable_fst)))).add ?_
      have hcq : Continuous fun u : E2 => quadDrift u H (d k) := by
        simp only [quadDrift]; fun_prop
      exact hcq.measurable.comp ((hθhatm n).comp measurable_fst)
    · obtain ⟨u, hut, hu⟩ := hdapprox θ hθ
      have hev : ∀ᶠ j in atTop, (∀ i : Fin n, m (d (u j)) (p.1 (p.2 i)) =
          m θ (p.1 (p.2 i))) ∧ ∀ i : Fin n, m (d (u j)) (p.1 i) = m θ (p.1 i) :=
        (eventually_all.2 fun i => hu _).and (eventually_all.2 fun i => hu _)
      have hcq : Continuous fun θ' : E2 => quadDrift (θhat n p.1) H θ' := by
        simp only [quadDrift]; fun_prop
      have hql := (hcq.tendsto θ).comp hut
      have hlt := hql.eventually (lt_mem_nhds (show quadDrift (θhat n p.1) H θ - τ <
        quadDrift (θhat n p.1) H θ by linarith))
      obtain ⟨j, hj1, hj2⟩ := (hev.and hlt).exists
      refine ⟨u j, ?_⟩
      simp only [reshape, sampleMean, hj1.1, hj1.2]
      simp only [Function.comp_apply] at hj2
      linarith
    · rintro _ ⟨k, rfl⟩
      simp only [reshape, sampleMean]
      have h1 := (le_abs_self _).trans (abs_inv_mul_sum_le_one (hmb (d k))
        fun j : Fin n => p.1 (p.2 j))
      have h2 := neg_abs_le ((n : ℝ)⁻¹ * ∑ i : Fin n, m (d k) (p.1 i))
      have h3 := abs_inv_mul_sum_le_one (hmb (d k)) fun i : Fin n => p.1 i
      have h4 := hquad0 (θhat n p.1) (d k)
      linarith
  choose g hgm hgΘ hgmax using hsel2
  set θt : ∀ n, (ℕ → Z) → (Fin n → Fin n) → E2 := fun n ω v => g n (ω, v) with hθtdef
  -- near maximization of the tilted criteria, then of the paper's criteria
  have hnearT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit pmsY pmsX1 pmsX2 θ0 (θhat n ω) (ω i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit pmsY pmsX1 pmsX2 θ0 θ (ω i)})
      atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le hε] with n hn
    symm
    refine measure_mono_null (fun ω ⟨θ, hθ, hlt⟩ => ?_) measure_empty
    have := hθhatmax n ω θ hθ
    simp only [hmdef] at this
    linarith
  have hnearbT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => indexTiltCrit pmsY pmsX1 pmsX2 θ0 θ z)
          (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => indexTiltCrit pmsY pmsX1 pmsX2 θ0 θ z)
            (fun i : Fin n => p.1 i)) (θhat n p.1) H (θt n p.1 p.2) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => indexTiltCrit pmsY pmsX1 pmsX2 θ0 θ z)
          (fun j => p.1 (p.2 j)))
          (sampleMean (fun z θ => indexTiltCrit pmsY pmsX1 pmsX2 θ0 θ z)
            (fun i : Fin n => p.1 i)) (θhat n p.1) H θ}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le hε] with n hn
    symm
    refine measure_mono_null (fun p ⟨θ, hθ, hlt⟩ => ?_) measure_empty
    have := hgmax n p θ hθ
    simp only [hθtdef] at hlt
    simp only [hmdef] at this
    linarith
  have hnear := (tendsto_near_indexTilt_iff_indexCrit_iid (μ := μ) (P := pmsExample)
    measurable_pmsX1 measurable_pmsX2 abs_pmsY_le_one hnull θ0 (Θ := Θ)
    (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat)).2 hnearT
  have hnearb := (tendsto_near_reshape_indexTilt_iff_indexCrit (μ := μ) (P := pmsExample)
    measurable_pmsX1 measurable_pmsX2 abs_pmsY_le_one hnull θ0 (Θ := Θ)
    (X := fun i (ω : ℕ → Z) => ω i) hX hlawn (θhat := θhat) (Ht := fun _ _ => H)
    (θt := θt)).2 hnearbT
  refine ⟨Ω', inferInstance, P', G0, sl, θhat, θt, hP', hG0c, hG0, hslm, hsl, hθhatm,
    fun n => hgm n, hθhatΘ, fun n ω v => hgΘ n (ω, v), hnear, hnearb, ?_⟩
  -- the population hypotheses
  obtain ⟨hDM, hD2M, hi, huniq, hψc⟩ := pmsExample_conditions
  have hpd : ∀ h : E2, h ≠ 0 → (-(2⁻¹ : ℝ) • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)) h h < 0 := by
    intro h hh
    rw [hi]
    have := pow_pos (norm_pos_iff.2 hh) 2
    linarith
  have hcov : indexCov pmsExample pmsX2 pmsExampleWeightDensity θ0 = fun s t =>
      ∑ j : Fin 2, twoSidedBrownianCov 4⁻¹ ⟪msVecBasis j, s⟫ ⟪msVecBasis j, t⟫ :=
    funext fun s => funext fun t => indexCov_pmsExample s t
  have hsl' : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + (-(2⁻¹ : ℝ) • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)) s s / 2 <
        G0 ω (sl ω) + (-(2⁻¹ : ℝ) • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)) (sl ω) (sl ω) / 2 := by
    filter_upwards [hsl] with ω h s hs
    rw [hi, hi]
    have := h s hs
    linarith
  have hH : TendstoOuterProb μ (fun (_ : ℕ) (_ : ℕ → Z) => H) atTop
      fun _ => -(-(2⁻¹ : ℝ) • (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)) := by
    intro ε hε
    have h0 : dist H ((2⁻¹ : ℝ) • innerSL ℝ) = 0 := by rw [hHdef, dist_self]
    simp [h0, not_lt.2 hε.le]
  exact condWeakConvOuterProb_pmsBootstrap_argmax pmsExample hasMsCondDensity_pmsExample
    msVecDensity_nonneg msVecDensity_le_one hasIndexWeightDensity_pmsExample
    measurable_pmsExampleWeightDensity (Bψ := 2⁻¹)
    (fun v t => mul_nonneg (by norm_num) (msVecDensity_nonneg v t))
    (fun v t => by
      have := msVecDensity_le_one v t
      simp only [pmsExampleWeightDensity]; linarith)
    integrable_norm_pmsX2_pmsExample (isCompact_closedBall θ0 2⁻¹) hΘc hη hball hψc hDM hD2M
    continuousAt_const hpd huniq hG0m hG0c (hcov ▸ hG0) hslm hsl' hX hlawn hθhatm hθhatΘ hnear
    hH (θt := θt) (fun n => hgm n) (fun n ω v => hgΘ n (ω, v)) hnearb

end Display10Example

end CubeRoot

end EmpiricalProcess
