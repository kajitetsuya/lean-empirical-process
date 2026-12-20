/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesBrenierCLT
import EmpiricalProcess.Literature.DelBarrioLoubesGradientConvergence

/-!
# The converse of Brenier's theorem, uniqueness of the potential, and Remark 2.9

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951. The paper uses (pp. 930–931, 934) that a
plan is optimal for the quadratic cost exactly when it is carried by the graph of the
subdifferential of a proper lower semicontinuous convex function, that the potential is unique
up to an additive constant under its condition (3) (Corollary 2.2, p. 932), and, in Remark 2.9
(p. 936), that the gradients of the potentials converge almost everywhere. This file proves the
converse direction of Brenier's theorem and the uniqueness of the potential, and gives a form
of Remark 2.9 whose hypotheses are only on the measures.

## Main declarations

* `exists_isQuadDualFeasible_of_ae_mem_subdiffOn` — a coupling of laws with finite second
  moments carried by the graph of `∂ψ` (no convexity assumed) admits an integrable dual pair
  `(ψ**, ψ*)` with `⟪x, y⟫ ≤ ψ**(x) + ψ*(y)` and equality on the plan.
* `isQuadOptimalPlan_of_ae_mem_subdiffOn`, `isQuadOptimalPlan_of_ae_mem_of_isCyclicallyMonotone`
  — **the converse of Brenier's theorem**, general form: such a plan, or a plan carried by any
  cyclically monotone set, is optimal (separable real inner product spaces, finite second
  moments).
* `isQuadOptimalPlan_iff_isCyclicallyMonotone_support` — in finite dimension, a coupling of
  laws with finite second moments is optimal if and only if its support is cyclically monotone.
* `isQuadOptimalPlan_map_gradient`, `isQuadOptimalPlan_map_gradient_of_absolutelyContinuous` —
  for `φ` convex, `(Id, ∇φ)_# P` is optimal from `P` to `(∇φ)_# P`.
* `quadKantorovichDuality_of_memLp` — Kantorovich duality with attainment (display (2),
  p. 930) for finite second moments, which proves `QuadKantorovichDuality`;
  `exists_const_of_isQuadDualMinimizer_of_memLp`, `exists_const_ae_of_isQuadDualMinimizer_of_memLp`
  — Corollary 2.2 without that hypothesis.
* `isBrenierPotential_of_map_gradient`, `IsBrenierPotential.map_gradient_eq` — under (3) for
  `P` and finite second moments, the Brenier potentials are exactly the functions convex on the
  interior of `S` whose gradient pushes `P` to `Q`.
* `IsBrenierPotential.ae_gradient_eq`, `IsBrenierPotential.exists_const`,
  `exists_const_of_map_gradient_eq` — **uniqueness of the Brenier potential** up to an additive
  constant on the interior of `S` under (3).
* `exists_ae_tendsto_gradient_of_tendsto_quadTransportCost` — **Remark 2.9 with hypotheses only
  on the measures**; `ae_tendsto_gradient_of_tendsto_quadTransportCost_of_isBrenierPotential`
  and `ae_tendsto_gradient_of_tendsto_quadTransportCost_of_map_gradient` — the same for every
  Brenier potential and every choice of the potentials `ψₙ`.
* Non-vacuity: `isQuadOptimalPlan_map_two_mul_uniformIcc01` (the law of `(U, 2U)` is optimal),
  `eq_sq_add_const_of_map_gradient_uniformIcc01` with `map_gradient_sq_uniformIcc01`, and
  `exists_ae_tendsto_gradient_of_tendsto_quadTransportCost_example`.

## Method

Let `π` be carried by `{(x, y) | y ∈ ∂ψ(x)}`, where `∂ψ` is the subdifferential of the function
equal to `ψ` on `D` and `+∞` off `D`. The conjugate `ψ*(y) = sup_{x ∈ D} (⟪x, y⟫ − ψ x)` and the
biconjugate `ψ**(x) = sup_{y : ψ*(y) < ∞} (⟪x, y⟫ − ψ*(y))` are suprema of continuous functions,
hence lower semicontinuous and Borel as extended-real functions. If `y ∈ ∂ψ(x)` then
`ψ*(y) = ⟪x, y⟫ − ψ x` and `ψ**(x) = ψ x`, so both are finite on the plan and
`ψ**(x) + ψ*(y) = ⟪x, y⟫` there; elsewhere `⟪x, y⟫ ≤ ψ**(x) + ψ*(y)` where both are finite (the
Fenchel–Young inequality), which holds on a product of sets of full `P`- and `Q`-measure. With
one point `(x₀, y₀)` of the graph, `ψ*(y) ≥ ⟪x₀, y⟫ − ψ x₀` and `ψ**(x) ≥ ⟪x, y₀⟫ − ψ*(y₀)`;
together with the equality on the plan this bounds `ψ**` and `ψ*` between functions that are
integrable under finite second moments. Integrating gives `∫ ⟪x, y⟫ dπ' ≤ ∫ ⟪x, y⟫ dπ` for every
coupling `π'`, that is, `∫ ‖x − y‖² dπ ≤ ∫ ‖x − y‖² dπ'`. Cyclically monotone sets lie in such
graphs by Rockafellar's theorem (`exists_isProperLSCConvex_subset_subdiffOn`).

Uniqueness: two Brenier potentials carry the same unique optimal plan, so their gradients agree
`P`-almost everywhere; under (3) this holds Lebesgue-almost everywhere on the interior of `S`,
and Lemma 2.1 (`exists_const_of_ae_fderiv_eq`) gives the constant. With the converse, every
convex `φ` with `(∇φ)_# P = Q` is a Brenier potential.

Remark 2.9: Theorem 2.8 in the form `ae_tendsto_gradient_of_tendsto_quadTransportCost_of_convexOn`
needs a convex `ψ` with `π = (Id, ∇ψ)_# Q` the unique optimal plan and plans `πₙ` carried by
`∂ψₙ`. Brenier's theorem (`exists_isBrenierPotential`) supplies `ψ` under (3) and
`W₂(Q, P) < ∞`; cyclical monotonicity of optimal plans and Rockafellar's theorem
(`exists_isProperLSCConvex_ae_mem_subdiffOn`) supply `ψₙ` when `W₂(Qₙ, Pₙ) < ∞`.

## Scope and deviations

* The converse is proved under finite second moments of `P` and `Q`. The more general statement
  (finite transport cost only) is proved in `EmpiricalProcess.Literature.DelBarrioLoubesFiniteCost`
  (`isQuadOptimalPlan_of_ae_mem_subdiffOn_of_ne_top`).
* No literature result enters as a hypothesis.
* Remark 2.9 in the paper concerns the case `Qₙ = Q`; the forms here allow `W₂(Qₙ, Q) → 0` with
  condition (3) for `Q` only. Finiteness of `W₂(Q, P)` and of each `W₂(Qₙ, Pₙ)` is assumed
  (it holds under finite second moments).
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology Metric MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

section Conjugate

/-- The supremum `sup_i f_i(x)` in `EReal` of a family of real functions. -/
private noncomputable def supE {X ι : Type*} (f : ι → X → ℝ) (x : X) : EReal :=
  ⨆ i, ((f i x : ℝ) : EReal)

private theorem le_supE {X ι : Type*} (f : ι → X → ℝ) (i : ι) (x : X) :
    ((f i x : ℝ) : EReal) ≤ supE f x :=
  le_iSup (fun i => ((f i x : ℝ) : EReal)) i

private theorem measurable_supE {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ι : Type*} {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Measurable (supE f) :=
  (lowerSemicontinuous_iSup fun i =>
    (continuous_coe_real_ereal.comp (hf i)).lowerSemicontinuous).measurable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The conjugate `ψ*(y) = sup_{x ∈ D} (⟪x, y⟫ − ψ x)` of the function equal to `ψ` on `D`. -/
private noncomputable def conjE (D : Set E) (ψ : E → ℝ) : E → EReal :=
  supE (ι := D) fun x y => ⟪(x : E), y⟫ - ψ x

/-- The real conjugate potential (meaningful where `conjE D ψ` is finite). -/
private noncomputable def conjR (D : Set E) (ψ : E → ℝ) (y : E) : ℝ := (conjE D ψ y).toReal

/-- The biconjugate `sup_{y : ψ*(y) < ∞} (⟪x, y⟫ − ψ*(y))`. -/
private noncomputable def biconjE (D : Set E) (ψ : E → ℝ) : E → EReal :=
  supE (ι := {y : E // conjE D ψ y ≠ ⊤}) fun y x => ⟪x, (y : E)⟫ - conjR D ψ y

private noncomputable def biconjR (D : Set E) (ψ : E → ℝ) (x : E) : ℝ := (biconjE D ψ x).toReal

variable {D : Set E} {ψ : E → ℝ}

private theorem le_conjE {x : E} (hx : x ∈ D) (y : E) :
    ((⟪x, y⟫ - ψ x : ℝ) : EReal) ≤ conjE D ψ y :=
  le_supE (ι := D) (fun x y => ⟪(x : E), y⟫ - ψ x) ⟨x, hx⟩ y

private theorem le_biconjE {y : E} (hy : conjE D ψ y ≠ ⊤) (x : E) :
    ((⟪x, y⟫ - conjR D ψ y : ℝ) : EReal) ≤ biconjE D ψ x :=
  le_supE (ι := {y : E // conjE D ψ y ≠ ⊤}) (fun y x => ⟪x, (y : E)⟫ - conjR D ψ y) ⟨y, hy⟩ x

private theorem conjE_ne_bot (hD : D.Nonempty) (y : E) : conjE D ψ y ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hD
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_conjE hx y)

private theorem coe_conjR (hD : D.Nonempty) {y : E} (hy : conjE D ψ y ≠ ⊤) :
    ((conjR D ψ y : ℝ) : EReal) = conjE D ψ y :=
  EReal.coe_toReal hy (conjE_ne_bot hD y)

private theorem le_conjR (hD : D.Nonempty) {x y : E} (hx : x ∈ D) (hy : conjE D ψ y ≠ ⊤) :
    ⟪x, y⟫ - ψ x ≤ conjR D ψ y := by
  have h := le_conjE (ψ := ψ) hx y
  rw [← coe_conjR hD hy, EReal.coe_le_coe_iff] at h
  exact h

private theorem conjE_eq_of_mem_subdiffOn {x s : E} (h : s ∈ subdiffOn D ψ x) :
    conjE D ψ s = ((⟪x, s⟫ - ψ x : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun z => ?_) (le_conjE h.1 s)
  rw [EReal.coe_le_coe_iff]
  have := h.2 z z.2
  rw [inner_sub_right, real_inner_comm (z : E) s, real_inner_comm x s] at this
  show ⟪(z : E), s⟫ - ψ z ≤ ⟪x, s⟫ - ψ x
  linarith

private theorem conjE_ne_top_of_mem_subdiffOn {x s : E} (h : s ∈ subdiffOn D ψ x) :
    conjE D ψ s ≠ ⊤ := by
  rw [conjE_eq_of_mem_subdiffOn h]; exact EReal.coe_ne_top _

private theorem conjR_eq_of_mem_subdiffOn {x s : E} (h : s ∈ subdiffOn D ψ x) :
    conjR D ψ s = ⟪x, s⟫ - ψ x := by
  rw [conjR, conjE_eq_of_mem_subdiffOn h, EReal.toReal_coe]

private theorem biconjE_ne_bot {x₀ s₀ : E} (h₀ : s₀ ∈ subdiffOn D ψ x₀) (x : E) :
    biconjE D ψ x ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_biconjE (conjE_ne_top_of_mem_subdiffOn h₀) x)

private theorem coe_biconjR {x₀ s₀ : E} (h₀ : s₀ ∈ subdiffOn D ψ x₀) {x : E}
    (hx : biconjE D ψ x ≠ ⊤) : ((biconjR D ψ x : ℝ) : EReal) = biconjE D ψ x :=
  EReal.coe_toReal hx (biconjE_ne_bot h₀ x)

private theorem biconjE_eq_of_mem_subdiffOn (hD : D.Nonempty) {x s : E}
    (h : s ∈ subdiffOn D ψ x) : biconjE D ψ x = ((ψ x : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun y => ?_) ?_
  · rw [EReal.coe_le_coe_iff]
    have := le_conjR hD h.1 y.2
    linarith
  · have := le_biconjE (conjE_ne_top_of_mem_subdiffOn h) x
    rw [conjR_eq_of_mem_subdiffOn h] at this
    convert this using 2
    ring

private theorem biconjR_eq_of_mem_subdiffOn (hD : D.Nonempty) {x s : E}
    (h : s ∈ subdiffOn D ψ x) : biconjR D ψ x = ψ x := by
  rw [biconjR, biconjE_eq_of_mem_subdiffOn hD h, EReal.toReal_coe]

/-- Fenchel–Young: `⟪x, y⟫ ≤ ψ**(x) + ψ*(y)` where both are finite. -/
private theorem inner_le_biconjR_add_conjR {x₀ s₀ : E} (h₀ : s₀ ∈ subdiffOn D ψ x₀) {x y : E}
    (hx : biconjE D ψ x ≠ ⊤) (hy : conjE D ψ y ≠ ⊤) :
    ⟪x, y⟫ ≤ biconjR D ψ x + conjR D ψ y := by
  have h := le_biconjE hy x
  rw [← coe_biconjR h₀ hx, EReal.coe_le_coe_iff] at h
  linarith

private theorem biconjR_ge {x₀ s₀ : E} (h₀ : s₀ ∈ subdiffOn D ψ x₀) {x : E}
    (hx : biconjE D ψ x ≠ ⊤) : ⟪x, s₀⟫ - conjR D ψ s₀ ≤ biconjR D ψ x := by
  have h := le_biconjE (conjE_ne_top_of_mem_subdiffOn h₀) x
  rw [← coe_biconjR h₀ hx, EReal.coe_le_coe_iff] at h
  exact h

private theorem conjR_ge {x₀ s₀ : E} (h₀ : s₀ ∈ subdiffOn D ψ x₀) {y : E}
    (hy : conjE D ψ y ≠ ⊤) : ⟪x₀, y⟫ - ψ x₀ ≤ conjR D ψ y :=
  le_conjR ⟨x₀, h₀.1⟩ h₀.1 hy

variable [MeasurableSpace E] [OpensMeasurableSpace E]

private theorem measurable_conjE : Measurable (conjE D ψ) :=
  measurable_supE fun _ => (continuous_const.inner continuous_id).sub continuous_const

private theorem measurable_biconjE : Measurable (biconjE D ψ) :=
  measurable_supE fun _ => (continuous_id.inner continuous_const).sub continuous_const

end Conjugate

section Duality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
variable {P Q : Measure E} {π : Measure (E × E)}

omit [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
private theorem memLp_fst_of_isCoupling (hπ : IsCoupling π P Q) (hP2 : MemLp id 2 P) :
    MemLp (fun z : E × E => z.1) 2 π := by
  have h : MemLp id 2 (π.map Prod.fst) := by rw [hπ.map_fst]; exact hP2
  exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_fst.aemeasurable).1 h

omit [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
private theorem memLp_snd_of_isCoupling (hπ : IsCoupling π P Q) (hQ2 : MemLp id 2 Q) :
    MemLp (fun z : E × E => z.2) 2 π := by
  have h : MemLp id 2 (π.map Prod.snd) := by rw [hπ.map_snd]; exact hQ2
  exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_snd.aemeasurable).1 h

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem integrable_sq_norm_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → E} (h : MemLp f 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

/-- Under a coupling of two laws with finite second moments, `⟪x, y⟫` is integrable. -/
private theorem integrable_inner_of_isCoupling (hπ : IsCoupling π P Q) (hP2 : MemLp id 2 P)
    (hQ2 : MemLp id 2 Q) : Integrable (fun z : E × E => ⟪z.1, z.2⟫) π := by
  have h1 := integrable_sq_norm_of_memLp (memLp_fst_of_isCoupling hπ hP2)
  have h2 := integrable_sq_norm_of_memLp (memLp_snd_of_isCoupling hπ hQ2)
  refine (h1.add h2).mono' (continuous_fst.inner continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  show ‖⟪z.1, z.2⟫‖ ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
  rw [Real.norm_eq_abs]
  have h3 := abs_real_inner_le_norm z.1 z.2
  nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖), norm_nonneg z.1, norm_nonneg z.2]

/-- The quadratic cost of a coupling of two laws with finite second moments:
`∫ ‖x − y‖² dπ = ∫ ‖x‖² dP + ∫ ‖y‖² dQ − 2 ∫ ⟪x, y⟫ dπ`. -/
private theorem quadPlanCost_eq_ofReal_of_isCoupling (hπ : IsCoupling π P Q)
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) :
    quadPlanCost π = ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂P + ∫ y, ‖y‖ ^ 2 ∂Q -
      2 * ∫ z, ⟪z.1, z.2⟫ ∂π) := by
  have hi1 := integrable_sq_norm_of_memLp (memLp_fst_of_isCoupling hπ hP2)
  have hi2 := integrable_sq_norm_of_memLp (memLp_snd_of_isCoupling hπ hQ2)
  have hi3 := integrable_inner_of_isCoupling hπ hP2 hQ2
  have e : (fun z : E × E => ‖z.1 - z.2‖ ^ 2) =
      fun z => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 - 2 * ⟪z.1, z.2⟫ :=
    funext fun z => by rw [norm_sub_sq_real]; ring
  have hint : Integrable (fun z : E × E => ‖z.1 - z.2‖ ^ 2) π := by
    rw [e]; exact (hi1.add hi2).sub (hi3.const_mul 2)
  have hl : ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂π = ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π :=
    lintegral_congr fun z => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [quadPlanCost, hl, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z => by positivity)]
  congr 1
  have hP' : Integrable (fun x : E => ‖x‖ ^ 2) P := integrable_sq_norm_of_memLp hP2
  have hQ' : Integrable (fun y : E => ‖y‖ ^ 2) Q := integrable_sq_norm_of_memLp hQ2
  have hadd : Integrable (fun z : E × E => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) π := hi1.add hi2
  rw [e, integral_sub hadd (hi3.const_mul 2), integral_add hi1 hi2, integral_const_mul,
    (hπ.integral_fst hP').2, (hπ.integral_snd hQ').2]

private lemma integrable_of_lower_bounds_and_sum {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {a b f u v : A → ℝ} (ha : AEStronglyMeasurable a μ)
    (hu : Integrable u μ) (hv : Integrable v μ) (hf : Integrable f μ)
    (h : ∀ᵐ z ∂μ, u z ≤ a z ∧ v z ≤ b z ∧ a z + b z = f z) :
    Integrable a μ ∧ Integrable b μ := by
  have hai : Integrable a μ := by
    refine (hu.abs.add (hf.sub hv).abs).mono' ha ?_
    filter_upwards [h] with z hz
    change ‖a z‖ ≤ |u z| + |f z - v z|
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [neg_abs_le (u z), le_abs_self (f z - v z),
      abs_nonneg (u z), abs_nonneg (f z - v z), hz.1, hz.2.1, hz.2.2]
  refine ⟨hai, (hf.sub hai).congr ?_⟩
  filter_upwards [h] with z hz
  change f z - a z = b z
  linarith only [hz.2.2]

private lemma integrable_dual_on_coupling [IsProbabilityMeasure P]
    (hπ : IsCoupling π P Q) (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q)
    {a b : E → ℝ} (ham : Measurable a) (z₀ : E × E) (r : ℝ)
    (hae : ∀ᵐ z ∂π, ⟪z.1, z₀.2⟫ - b z₀.2 ≤ a z.1 ∧
      ⟪z₀.1, z.2⟫ - r ≤ b z.2 ∧ a z.1 + b z.2 = ⟪z.1, z.2⟫) :
    Integrable (fun z : E × E => a z.1) π ∧ Integrable (fun z : E × E => b z.2) π := by
  have := hπ.isProbabilityMeasure_of_fst
  have h1 : Integrable (fun z : E × E => z.1) π :=
    (memLp_fst_of_isCoupling hπ hP2).integrable one_le_two
  have h2 : Integrable (fun z : E × E => z.2) π :=
    (memLp_snd_of_isCoupling hπ hQ2).integrable one_le_two
  have h12 := integrable_inner_of_isCoupling hπ hP2 hQ2
  have hu : Integrable (fun z : E × E => ⟪z.1, z₀.2⟫) π := h1.inner_const z₀.2
  have hv : Integrable (fun z : E × E => ⟪z₀.1, z.2⟫) π := h2.const_inner z₀.1
  exact integrable_of_lower_bounds_and_sum (μ := π) (f := fun z => ⟪z.1, z.2⟫)
    (a := fun z : E × E => a z.1) (b := fun z : E × E => b z.2)
    (u := fun z => ⟪z.1, z₀.2⟫ - b z₀.2) (v := fun z => ⟪z₀.1, z.2⟫ - r)
    (ham.comp measurable_fst).aestronglyMeasurable
    (hu.sub (integrable_const (b z₀.2))) (hv.sub (integrable_const r)) h12
    hae

/-- **Kantorovich potentials from a subdifferential.** Let `π` be a coupling of probability
measures `P` and `Q` with finite second moments, concentrated on the graph
`{(x, y) | y ∈ ∂ψ(x)}` of the subdifferential of the function equal to `ψ` on `D` and `+∞` off
`D` (no convexity is assumed). Then there is a dual-feasible pair `(φ₀, ψ₀)` (`φ₀ ∈ L¹(P)`,
`ψ₀ ∈ L¹(Q)`, `⟪x, y⟫ ≤ φ₀ x + ψ₀ y` on a product of sets of full measure) with
`φ₀ x + ψ₀ y = ⟪x, y⟫` for `π`-almost every `(x, y)`: the conjugate `ψ₀ = ψ*` and the
biconjugate `φ₀ = ψ**`, both finite on sets of full measure. -/
theorem exists_isQuadDualFeasible_of_ae_mem_subdiffOn [IsProbabilityMeasure P]
    (hπ : IsCoupling π P Q) (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {D : Set E}
    {ψ : E → ℝ} (hsub : ∀ᵐ z ∂π, z.2 ∈ subdiffOn D ψ z.1) :
    ∃ φ₀ ψ₀ : E → ℝ, IsQuadDualFeasible P Q φ₀ ψ₀ ∧
      ∀ᵐ z ∂π, φ₀ z.1 + ψ₀ z.2 = ⟪z.1, z.2⟫ := by
  have := hπ.isProbabilityMeasure_of_fst
  obtain ⟨z₀, hz₀⟩ : ∃ z : E × E, z.2 ∈ subdiffOn D ψ z.1 := by
    have : (ae π).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero π)
    exact hsub.exists
  have hD : D.Nonempty := ⟨_, hz₀.1⟩
  set a := biconjR D ψ with ha_def
  set b := conjR D ψ with hb_def
  set SP : Set E := {x | biconjE D ψ x ≠ ⊤} with hSP
  set SQ : Set E := {y | conjE D ψ y ≠ ⊤} with hSQ
  have hSPm : MeasurableSet SP :=
    ((measurableSet_singleton ⊤).preimage measurable_biconjE).compl
  have hSQm : MeasurableSet SQ :=
    ((measurableSet_singleton ⊤).preimage measurable_conjE).compl
  have hae : ∀ᵐ z ∂π, z.1 ∈ SP ∧ z.2 ∈ SQ ∧ a z.1 + b z.2 = ⟪z.1, z.2⟫ := by
    filter_upwards [hsub] with z hz
    refine ⟨?_, conjE_ne_top_of_mem_subdiffOn hz, ?_⟩
    · show biconjE D ψ z.1 ≠ ⊤
      rw [biconjE_eq_of_mem_subdiffOn hD hz]; exact EReal.coe_ne_top _
    · rw [ha_def, hb_def, biconjR_eq_of_mem_subdiffOn hD hz, conjR_eq_of_mem_subdiffOn hz]
      ring
  have hPSP : P SPᶜ = 0 := by
    rw [← hπ.map_fst, Measure.map_apply measurable_fst hSPm.compl]
    exact ae_iff.1 (hae.mono fun z hz => hz.1)
  have hQSQ : Q SQᶜ = 0 := by
    rw [← hπ.map_snd, Measure.map_apply measurable_snd hSQm.compl]
    exact ae_iff.1 (hae.mono fun z hz => hz.2.1)
  have ham : Measurable a := measurable_biconjE.ereal_toReal
  have hbm : Measurable b := measurable_conjE.ereal_toReal
  obtain ⟨hai, hbi⟩ := integrable_dual_on_coupling hπ hP2 hQ2 (b := b) ham z₀ (ψ z₀.1)
    (hae.mono fun z hz => ⟨biconjR_ge hz₀ hz.1, conjR_ge hz₀ hz.2.1, hz.2.2⟩)
  refine ⟨a, b, ⟨?_, ?_, SP, SQ, hPSP, hQSQ, fun x hx y hy => ?_⟩,
    hae.mono fun z hz => hz.2.2⟩
  · rw [← hπ.map_fst]
    exact (integrable_map_measure ham.aestronglyMeasurable measurable_fst.aemeasurable).2 hai
  · rw [← hπ.map_snd]
    exact (integrable_map_measure hbm.aestronglyMeasurable measurable_snd.aemeasurable).2 hbi
  · exact inner_le_biconjR_add_conjR hz₀ hx hy

/-- **Optimality of plans carried by a subdifferential** (the converse direction of
Brenier's theorem, general form). Let `P` and `Q` be probability measures with finite second
moments and `π` a coupling of `P` and `Q` concentrated on the graph of the subdifferential of
the function equal to `ψ` on `D` and `+∞` off `D`. Then `π` is an optimal plan for the
quadratic cost. -/
theorem isQuadOptimalPlan_of_ae_mem_subdiffOn [IsProbabilityMeasure P]
    (hπ : IsCoupling π P Q) (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {D : Set E}
    {ψ : E → ℝ} (hsub : ∀ᵐ z ∂π, z.2 ∈ subdiffOn D ψ z.1) : IsQuadOptimalPlan π P Q := by
  obtain ⟨φ₀, ψ₀, hf, heq⟩ := exists_isQuadDualFeasible_of_ae_mem_subdiffOn hπ hP2 hQ2 hsub
  have hJ : quadDualValue P Q φ₀ ψ₀ = ∫ z, ⟪z.1, z.2⟫ ∂π := by
    rw [hf.quadDualValue_eq hπ]; exact integral_congr_ae heq
  refine ⟨hπ, le_antisymm (le_iInf₂ fun π' hπ' => ?_) (quadTransportCost_le hπ)⟩
  rw [quadPlanCost_eq_ofReal_of_isCoupling hπ hP2 hQ2,
    quadPlanCost_eq_ofReal_of_isCoupling hπ' hP2 hQ2]
  apply ENNReal.ofReal_le_ofReal
  have := integral_inner_le_quadDualValue hπ' (integrable_inner_of_isCoupling hπ' hP2 hQ2) hf
  linarith

end Duality

section Cyclic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
variable {P Q : Measure E} {π : Measure (E × E)}

/-- **Optimality of plans carried by a cyclically monotone set.** Let `P` and `Q` be
probability measures with finite second moments and `π` a coupling of `P` and `Q` concentrated
on a cyclically monotone set `Γ` (`∑ᵢ ⟪yᵢ, x_{i+1} − xᵢ⟫ ≤ 0` along every cycle of points
`(xᵢ, yᵢ)` of `Γ`; `Γ` need not be measurable). Then `π` is an optimal plan for the quadratic
cost. -/
theorem isQuadOptimalPlan_of_ae_mem_of_isCyclicallyMonotone [IsProbabilityMeasure P]
    (hπ : IsCoupling π P Q) (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {Γ : Set (E × E)}
    (hΓ : IsCyclicallyMonotone (fun x => {y | (x, y) ∈ Γ})) (hae : ∀ᵐ z ∂π, z ∈ Γ) :
    IsQuadOptimalPlan π P Q := by
  have := hπ.isProbabilityMeasure_of_fst
  have hne : Γ.Nonempty := by
    have : (ae π).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero π)
    exact hae.exists
  obtain ⟨D, ψ, -, hsub⟩ := exists_isProperLSCConvex_subset_subdiffOn hne hΓ
  exact isQuadOptimalPlan_of_ae_mem_subdiffOn hπ hP2 hQ2 (hae.mono fun z hz => hsub z hz)

end Cyclic

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {P Q : Measure E} {π : Measure (E × E)}

/-- **Optimal plans are those with cyclically monotone support.** For probability measures `P`
and `Q` with finite second moments on a finite-dimensional real inner product space, a coupling
`π` of `P` and `Q` is optimal for the quadratic cost if and only if its support is cyclically
monotone. -/
theorem isQuadOptimalPlan_iff_isCyclicallyMonotone_support [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hπ : IsCoupling π P Q) (hP2 : MemLp id 2 P)
    (hQ2 : MemLp id 2 Q) :
    IsQuadOptimalPlan π P Q ↔ IsCyclicallyMonotone (fun x => {y | (x, y) ∈ π.support}) := by
  have := hπ.isProbabilityMeasure_of_fst
  refine ⟨fun h => isCyclicallyMonotone_support_of_isQuadOptimalPlan h ?_, fun h =>
    isQuadOptimalPlan_of_ae_mem_of_isCyclicallyMonotone hπ hP2 hQ2 h Measure.support_mem_ae⟩
  rw [h.2]
  exact quadTransportCost_ne_top hP2 hQ2

/-- **Kantorovich duality with attainment** (display (2), p. 930) for any two Borel
probability measures with finite second moments on a finite-dimensional real inner product
space: some coupling `π` and some dual-feasible pair `(φ, ψ)` have
`J(φ, ψ) = ∫ ⟪x, y⟫ dπ`. This proves `QuadKantorovichDuality P Q`. -/
theorem quadKantorovichDuality_of_memLp [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) : QuadKantorovichDuality P Q := by
  obtain ⟨π, hπ⟩ := exists_isQuadOptimalPlan P Q
  obtain ⟨D, ψ, -, hsub⟩ := exists_isProperLSCConvex_ae_mem_subdiffOn hπ
    (by rw [hπ.2]; exact quadTransportCost_ne_top hP2 hQ2)
  obtain ⟨φ₀, ψ₀, hf, heq⟩ := exists_isQuadDualFeasible_of_ae_mem_subdiffOn hπ.1 hP2 hQ2 hsub
  exact ⟨π, φ₀, ψ₀, hπ.1, integrable_inner_of_isCoupling hπ.1 hP2 hQ2, hf,
    by rw [hf.quadDualValue_eq hπ.1]; exact integral_congr_ae heq⟩

/-- **Corollary 2.2** (p. 932) without a duality hypothesis: let `P` and `Q` have finite second
moments, `Q` satisfy (3) relative to the convex set `S`, and let `(φ₁, ψ₁)`, `(φ₂, ψ₂)` minimize
the dual objective `J` with `ψ₁, ψ₂` convex on the interior of `S`. Then `ψ₂ = ψ₁ + C` on the
interior of `S`. -/
theorem exists_const_of_isQuadDualMinimizer_of_memLp {μ : Measure E} [μ.IsAddHaarMeasure]
    {S : Set E} (hQ : PosDensityOnConvex μ Q S) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {φ₁ ψ₁ φ₂ ψ₂ : E → ℝ}
    (hm₁ : IsQuadDualMinimizer P Q φ₁ ψ₁) (hm₂ : IsQuadDualMinimizer P Q φ₂ ψ₂)
    (hc₁ : ConvexOn ℝ (interior S) ψ₁) (hc₂ : ConvexOn ℝ (interior S) ψ₂) :
    ∃ C, ∀ y ∈ interior S, ψ₂ y = ψ₁ y + C :=
  exists_const_of_isQuadDualMinimizer hQ (quadKantorovichDuality_of_memLp hP2 hQ2) hm₁ hm₂ hc₁ hc₂

/-- **Corollary 2.2** (p. 932), last assertion, without a duality hypothesis: under the
hypotheses of `exists_const_of_isQuadDualMinimizer_of_memLp`, `ψ₂ = ψ₁ + C` `Q`-almost
surely. -/
theorem exists_const_ae_of_isQuadDualMinimizer_of_memLp {μ : Measure E} [μ.IsAddHaarMeasure]
    {S : Set E} (hQ : PosDensityOnConvex μ Q S) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {φ₁ ψ₁ φ₂ ψ₂ : E → ℝ}
    (hm₁ : IsQuadDualMinimizer P Q φ₁ ψ₁) (hm₂ : IsQuadDualMinimizer P Q φ₂ ψ₂)
    (hc₁ : ConvexOn ℝ (interior S) ψ₁) (hc₂ : ConvexOn ℝ (interior S) ψ₂) :
    ∃ C, ∀ᵐ y ∂Q, ψ₂ y = ψ₁ y + C :=
  exists_const_ae_of_isQuadDualMinimizer hQ (quadKantorovichDuality_of_memLp hP2 hQ2) hm₁ hm₂
    hc₁ hc₂

private theorem measurable_gradient' (φ : E → ℝ) : Measurable (gradient φ) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ φ)

/-- **The converse direction of Brenier's theorem.** Let `φ` be convex on a set `A` that
carries `P`, differentiable at `P`-almost every point, and let `P` and `Q = (∇φ)_# P` have
finite second moments. Then `(Id, ∇φ)_# P` is an optimal plan from `P` to `Q` for the
quadratic cost. -/
theorem isQuadOptimalPlan_map_gradient [IsProbabilityMeasure P] {A : Set E} {φ : E → ℝ}
    (hφ : ConvexOn ℝ A φ) (hA : ∀ᵐ x ∂P, x ∈ A) (hd : ∀ᵐ x ∂P, DifferentiableAt ℝ φ x)
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 (P.map (gradient φ))) :
    IsQuadOptimalPlan (P.map fun x => (x, gradient φ x)) P (P.map (gradient φ)) := by
  have hg := measurable_gradient' φ
  have hgm : Measurable fun x => (x, gradient φ x) := measurable_id.prodMk hg
  have hcoup : IsCoupling (P.map fun x => (x, gradient φ x)) P (P.map (gradient φ)) :=
    ⟨by rw [Measure.map_map measurable_fst hgm]; exact Measure.map_id,
      by rw [Measure.map_map measurable_snd hgm]; rfl⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hA.and hd))
  have hM : MeasurableSet {z : E × E | z.1 ∈ Nᶜ ∧ z.2 = gradient φ z.1} :=
    (measurable_fst hNm.compl).inter (measurableSet_eq_fun measurable_snd (hg.comp measurable_fst))
  have hae : ∀ᵐ z ∂(P.map fun x => (x, gradient φ x)), z.1 ∈ Nᶜ ∧ z.2 = gradient φ z.1 :=
    (ae_map_iff hgm.aemeasurable hM).2
      ((measure_eq_zero_iff_ae_notMem.1 hN0).mono fun x hx => ⟨hx, rfl⟩)
  refine isQuadOptimalPlan_of_ae_mem_subdiffOn hcoup hP2 hQ2 (D := A) (ψ := φ) ?_
  filter_upwards [hae] with z hz
  have hgood : z.1 ∈ A ∧ DifferentiableAt ℝ φ z.1 := by
    by_contra h
    exact hz.1 (hN h)
  rw [hz.2]
  exact ⟨hgood.1, le_of_convexOn_of_differentiableAt hφ hgood.1 hgood.2⟩

/-- **The converse direction of Brenier's theorem** for `P` absolutely continuous with respect
to an additive Haar measure: if `φ` is convex on an open set `A` carrying `P`, and `P` and
`(∇φ)_# P` have finite second moments, then `(Id, ∇φ)_# P` is an optimal plan from `P` to
`(∇φ)_# P`. -/
theorem isQuadOptimalPlan_map_gradient_of_absolutelyContinuous (μH : Measure E)
    [μH.IsAddHaarMeasure] [IsProbabilityMeasure P] (hac : P ≪ μH) {A : Set E} (hAo : IsOpen A)
    {φ : E → ℝ} (hφ : ConvexOn ℝ A φ) (hA : ∀ᵐ x ∂P, x ∈ A) (hP2 : MemLp id 2 P)
    (hQ2 : MemLp id 2 (P.map (gradient φ))) :
    IsQuadOptimalPlan (P.map fun x => (x, gradient φ x)) P (P.map (gradient φ)) := by
  refine isQuadOptimalPlan_map_gradient hφ hA ?_ hP2 hQ2
  filter_upwards [hA, hac.ae_le (ae_differentiableAt_of_convexOn μH hAo hφ)] with x hx hd
  exact hd hx

/-- **Brenier potentials are exactly the convex functions whose gradient pushes `P` to `Q`.**
Under (3) for `P` relative to `S` and finite second moments of `P` and `Q`, a function `φ`
convex on the interior of `S` with `(∇φ)_# P = Q` is a Brenier potential: `(Id, ∇φ)_# P` is
the unique optimal plan from `P` to `Q`. -/
theorem isBrenierPotential_of_map_gradient (μH : Measure E) [μH.IsAddHaarMeasure]
    {S : Set E} (hP : PosDensityOnConvex μH P S) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {φ : E → ℝ}
    (hφ : ConvexOn ℝ (interior S) φ) (hmap : P.map (gradient φ) = Q) :
    IsBrenierPotential P Q S φ := by
  subst hmap
  have hg := measurable_gradient' φ
  have hgm : Measurable fun x => (x, gradient φ x) := measurable_id.prodMk hg
  have hopt := isQuadOptimalPlan_map_gradient_of_absolutelyContinuous μH hP.absolutelyContinuous
    isOpen_interior hφ (ae_iff.2 hP.measure_compl_interior) hP2 hQ2
  refine ⟨hφ, ⟨P.map fun x => (x, gradient φ x), inferInstance⟩,
    hopt, fun π' h' => eq_of_isQuadOptimalPlan μH hP (quadTransportCost_ne_top hP2 hQ2) h' hopt,
    ?_⟩
  exact (ae_map_iff hgm.aemeasurable
    (measurableSet_eq_fun measurable_snd (hg.comp measurable_fst))).2
    (Eventually.of_forall fun x => rfl)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem measurableSet_eq_gradient' [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (φ₁ φ₂ : E → ℝ) : MeasurableSet {x | gradient φ₁ x = gradient φ₂ x} :=
  measurableSet_eq_fun (measurable_gradient' φ₁) (measurable_gradient' φ₂)

/-- A Brenier potential pushes `P` to `Q`: `(∇φ)_# P = Q`. -/
theorem IsBrenierPotential.map_gradient_eq {S : Set E} {φ : E → ℝ}
    (h : IsBrenierPotential P Q S φ) : P.map (gradient φ) = Q := by
  obtain ⟨-, π, hπ, -, hgrad⟩ := h
  have hmap := hπ.1.eq_map_of_ae_eq (measurable_gradient' φ) hgrad
  have hgm : Measurable fun x : E => (x, gradient φ x) :=
    measurable_id.prodMk (measurable_gradient' φ)
  rw [← hπ.1.map_snd, hmap, Measure.map_map measurable_snd hgm]
  rfl

/-- **Two Brenier potentials have the same gradient `P`-almost everywhere** (no condition on
`P` beyond the definition: both are carried by the unique optimal plan). -/
theorem IsBrenierPotential.ae_gradient_eq {S : Set E} {φ₁ φ₂ : E → ℝ}
    (h₁ : IsBrenierPotential P Q S φ₁) (h₂ : IsBrenierPotential P Q S φ₂) :
    ∀ᵐ x ∂P, gradient φ₁ x = gradient φ₂ x := by
  obtain ⟨-, π₁, hπ₁, -, hg₁⟩ := h₁
  obtain ⟨-, π₂, hπ₂, hu₂, hg₂⟩ := h₂
  have he : (π₁ : Measure (E × E)) = π₂ := hu₂ _ hπ₁
  rw [he] at hg₁
  have h : ∀ᵐ z ∂(π₂ : Measure (E × E)), gradient φ₁ z.1 = gradient φ₂ z.1 := by
    filter_upwards [hg₁, hg₂] with z h1 h2
    rw [← h1, ← h2]
  rw [← hπ₂.1.map_fst]
  exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_gradient' φ₁ φ₂)).2 h

/-- **Uniqueness of the Brenier potential up to an additive constant.** Under (3) for `P`
relative to `S`, two Brenier potentials from `P` to `Q` differ by a constant on the interior
of `S`. -/
theorem IsBrenierPotential.exists_const (μH : Measure E) [μH.IsAddHaarMeasure] {S : Set E}
    (hP : PosDensityOnConvex μH P S) {φ₁ φ₂ : E → ℝ} (h₁ : IsBrenierPotential P Q S φ₁)
    (h₂ : IsBrenierPotential P Q S φ₂) : ∃ C, ∀ x ∈ interior S, φ₁ x = φ₂ x + C := by
  set N : Set E := {x | fderiv ℝ φ₁ x = fderiv ℝ φ₂ x}ᶜ ∩ interior S with hNdef
  have hNm : MeasurableSet N :=
    (measurableSet_eq_fun (measurable_fderiv ℝ φ₁) (measurable_fderiv ℝ φ₂)).compl.inter
      isOpen_interior.measurableSet
  have hPN : P N = 0 := by
    have h0 : P {x | ¬gradient φ₁ x = gradient φ₂ x} = 0 := ae_iff.1 (h₁.ae_gradient_eq h₂)
    refine measure_mono_null (fun x hx => ?_) h0
    intro hgx
    exact hx.1 ((InnerProductSpace.toDual ℝ E).symm.injective hgx)
  have hμN : μH N = 0 := hP.measure_eq_zero_of_subset hNm inter_subset_right hPN
  have hfd : ∀ᵐ x ∂μH, x ∈ interior S → fderiv ℝ φ₁ x = fderiv ℝ φ₂ x := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hμN
    obtain ⟨hxS, hne⟩ := Classical.not_imp.1 hx
    exact ⟨hne, hxS⟩
  exact exists_const_of_ae_fderiv_eq μH isOpen_interior hP.convex.interior h₁.1 h₂.1 hfd

/-- **Uniqueness of the Brenier potential** (convex functions with the same gradient image):
under (3) for `P` relative to `S` and finite second moments of `P` and `Q`, if `φ₁` and `φ₂`
are convex on the interior of `S` and `(∇φ₁)_# P = (∇φ₂)_# P = Q`, then `φ₁ = φ₂ + C` on the
interior of `S` for a constant `C`. -/
theorem exists_const_of_map_gradient_eq (μH : Measure E) [μH.IsAddHaarMeasure] {S : Set E}
    (hP : PosDensityOnConvex μH P S) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {φ₁ φ₂ : E → ℝ}
    (hc₁ : ConvexOn ℝ (interior S) φ₁) (hc₂ : ConvexOn ℝ (interior S) φ₂)
    (hm₁ : P.map (gradient φ₁) = Q) (hm₂ : P.map (gradient φ₂) = Q) :
    ∃ C, ∀ x ∈ interior S, φ₁ x = φ₂ x + C :=
  IsBrenierPotential.exists_const μH hP (isBrenierPotential_of_map_gradient μH hP hP2 hQ2 hc₁ hm₁)
    (isBrenierPotential_of_map_gradient μH hP hP2 hQ2 hc₂ hm₂)

end FiniteDim

section Remark29

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Remark 2.9** (p. 936) for a Brenier potential: if `Q` satisfies (3) relative to `S`,
`ψ` is a Brenier potential from `Q` to `P`, `W₂(Qₙ, Q) → 0`, `W₂(Pₙ, P) → 0`, and `πₙ` is an
optimal plan from `Qₙ` to `Pₙ` concentrated on the graph of `∂ψₙ` with `ψₙ` convex on `Dₙ`,
then `∇ψₙ(x) → ∇ψ(x)` for `Q`-almost every `x`. -/
theorem ae_tendsto_gradient_of_tendsto_quadTransportCost_of_isBrenierPotential (μ : Measure E)
    [μ.IsAddHaarMeasure] {Q P : Measure E} {Qs Ps : ℕ → Measure E} {S : Set E}
    (hQ : PosDensityOnConvex μ Q S) {ψ : E → ℝ} (hψ : IsBrenierPotential Q P S ψ)
    {πs : ℕ → ProbabilityMeasure (E × E)}
    (hQs : Tendsto (fun n => quadTransportCost (Qs n) Q) atTop (𝓝 0))
    (hPs : Tendsto (fun n => quadTransportCost (Ps n) P) atTop (𝓝 0))
    (hopt : ∀ n, IsQuadOptimalPlan (πs n) (Qs n) (Ps n))
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ} (hconv : ∀ n, ConvexOn ℝ (D n) (ψs n))
    (hπs : ∀ n, ∀ᵐ p ∂(πs n : Measure (E × E)), p.2 ∈ subdiffOn (D n) (ψs n) p.1) :
    ∀ᵐ x ∂Q, Tendsto (fun n => gradient (ψs n) x) atTop (𝓝 (gradient ψ x)) := by
  obtain ⟨hc, π, hπ, huniq, hgrad⟩ := hψ
  exact ae_tendsto_gradient_of_tendsto_quadTransportCost_of_convexOn μ hQ hc hQs hPs hopt hπ
    huniq hgrad hconv hπs

/-- **Remark 2.9** (p. 936) with hypotheses only on the measures: let `Q` satisfy (3) relative
to `S`, `W₂(Q, P) < ∞`, `W₂(Qₙ, Q) → 0`, `W₂(Pₙ, P) → 0`, and let `πₙ` be optimal plans from
`Qₙ` to `Pₙ` with finite cost. Then there are a Brenier potential `ψ` from `Q` to `P` and
proper lower semicontinuous convex `ψₙ` (domains `Dₙ`) whose subdifferential graphs carry
`πₙ`, and for these `∇ψₙ(x) → ∇ψ(x)` for `Q`-almost every `x`. By
`ae_tendsto_gradient_of_tendsto_quadTransportCost_of_isBrenierPotential` the convergence holds
for every such choice of `ψ` and `ψₙ`. -/
theorem exists_ae_tendsto_gradient_of_tendsto_quadTransportCost (μH : Measure E)
    [μH.IsAddHaarMeasure] {Q P : Measure E} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {Qs Ps : ℕ → Measure E} {S : Set E} (hQ : PosDensityOnConvex μH Q S)
    (hW : quadTransportCost Q P ≠ ∞) {πs : ℕ → ProbabilityMeasure (E × E)}
    (hQs : Tendsto (fun n => quadTransportCost (Qs n) Q) atTop (𝓝 0))
    (hPs : Tendsto (fun n => quadTransportCost (Ps n) P) atTop (𝓝 0))
    (hopt : ∀ n, IsQuadOptimalPlan (πs n) (Qs n) (Ps n))
    (hfin : ∀ n, quadTransportCost (Qs n) (Ps n) ≠ ∞) :
    ∃ ψ : E → ℝ, IsBrenierPotential Q P S ψ ∧ ∃ (D : ℕ → Set E) (ψs : ℕ → E → ℝ),
      (∀ n, IsProperLSCConvex (D n) (ψs n)) ∧
      (∀ n, ∀ᵐ z ∂(πs n : Measure (E × E)), z.2 ∈ subdiffOn (D n) (ψs n) z.1) ∧
      ∀ᵐ x ∂Q, Tendsto (fun n => gradient (ψs n) x) atTop (𝓝 (gradient ψ x)) := by
  obtain ⟨ψ, hψ⟩ := exists_isBrenierPotential μH hQ hW
  have hex : ∀ n, ∃ (D : Set E) (ψ' : E → ℝ), IsProperLSCConvex D ψ' ∧
      ∀ᵐ z ∂(πs n : Measure (E × E)), z.2 ∈ subdiffOn D ψ' z.1 := fun n =>
    exists_isProperLSCConvex_ae_mem_subdiffOn (hopt n) (by rw [(hopt n).2]; exact hfin n)
  choose D ψs hψs hπs using hex
  exact ⟨ψ, hψ, D, ψs, hψs, hπs,
    ae_tendsto_gradient_of_tendsto_quadTransportCost_of_isBrenierPotential μH hQ hψ hQs hPs hopt
      (fun n => (hψs n).2.1) hπs⟩

/-- **Remark 2.9** (p. 936) for a convex `ψ` with `(∇ψ)_# Q = P`: under (3) for `Q` and finite
second moments of `Q` and `P`, such a `ψ` is a Brenier potential, so `∇ψₙ → ∇ψ`
`Q`-almost everywhere for every choice of optimal plans `πₙ` and potentials `ψₙ` as in
`ae_tendsto_gradient_of_tendsto_quadTransportCost_of_isBrenierPotential`. -/
theorem ae_tendsto_gradient_of_tendsto_quadTransportCost_of_map_gradient (μ : Measure E)
    [μ.IsAddHaarMeasure] {Q P : Measure E} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {Qs Ps : ℕ → Measure E} {S : Set E} (hQ : PosDensityOnConvex μ Q S) (hQ2 : MemLp id 2 Q)
    (hP2 : MemLp id 2 P) {ψ : E → ℝ} (hψ : ConvexOn ℝ (interior S) ψ)
    (hmap : Q.map (gradient ψ) = P) {πs : ℕ → ProbabilityMeasure (E × E)}
    (hQs : Tendsto (fun n => quadTransportCost (Qs n) Q) atTop (𝓝 0))
    (hPs : Tendsto (fun n => quadTransportCost (Ps n) P) atTop (𝓝 0))
    (hopt : ∀ n, IsQuadOptimalPlan (πs n) (Qs n) (Ps n))
    {D : ℕ → Set E} {ψs : ℕ → E → ℝ} (hconv : ∀ n, ConvexOn ℝ (D n) (ψs n))
    (hπs : ∀ n, ∀ᵐ p ∂(πs n : Measure (E × E)), p.2 ∈ subdiffOn (D n) (ψs n) p.1) :
    ∀ᵐ x ∂Q, Tendsto (fun n => gradient (ψs n) x) atTop (𝓝 (gradient ψ x)) :=
  ae_tendsto_gradient_of_tendsto_quadTransportCost_of_isBrenierPotential μ hQ
    (isBrenierPotential_of_map_gradient μ hQ hQ2 hP2 hψ hmap) hQs hPs hopt hconv hπs

end Remark29

/-! ### Non-vacuity -/

section Examples

/-- The gradient of `‖x‖²` is `2x`. -/
private theorem gradient_norm_sq' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) : gradient (fun x : E => ‖x‖ ^ 2) x = (2 : ℝ) • x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have e : (2 • innerSL ℝ x : E →L[ℝ] ℝ) = InnerProductSpace.toDual ℝ E ((2 : ℝ) • x) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, nsmul_eq_mul]
  rw [gradient, h.fderiv, e, LinearIsometryEquiv.symm_apply_apply]

private theorem gradient_sq_real : gradient (fun x : ℝ => ‖x‖ ^ 2) = fun x => 2 * x :=
  funext fun x => by rw [gradient_norm_sq', smul_eq_mul]

private theorem convexOn_norm_sq' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : ConvexOn ℝ s (fun x : E => ‖x‖ ^ 2) :=
  ((convexOn_norm hs).pow (fun _ _ => norm_nonneg _) 2).congr fun _ _ => rfl

private theorem memLp_two_mul_uniformIcc01 :
    MemLp id 2 (uniformIcc01.map fun x : ℝ => 2 * x) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (measurable_const_mul 2).aemeasurable).2
    (memLp_id_two_uniformIcc01.const_mul 2)

/-- Non-vacuity of the converse direction of Brenier's theorem
(`isQuadOptimalPlan_map_gradient`): for `P` uniform on `[0, 1]` and `φ(x) = x²`, the plan
`(Id, 2·Id)_# P` (the law of `(U, 2U)`) is optimal from `P` to the uniform law on `[0, 2]`. -/
theorem isQuadOptimalPlan_map_two_mul_uniformIcc01 :
    IsQuadOptimalPlan (uniformIcc01.map fun x : ℝ => (x, 2 * x)) uniformIcc01
      (uniformIcc01.map fun x => 2 * x) := by
  have h := isQuadOptimalPlan_map_gradient (P := uniformIcc01) (A := univ)
    (convexOn_norm_sq' convex_univ) (Eventually.of_forall fun x => mem_univ x)
    (Eventually.of_forall fun x => (hasStrictFDerivAt_norm_sq x).differentiableAt)
    memLp_id_two_uniformIcc01 (by rw [gradient_sq_real]; exact memLp_two_mul_uniformIcc01)
  rwa [gradient_sq_real] at h

/-- Non-vacuity of the uniqueness of the Brenier potential
(`exists_const_of_map_gradient_eq`): for `P` uniform on `[0, 1]` and `Q` uniform on `[0, 2]`,
every `φ` convex on `(0, 1)` whose gradient pushes `P` to `Q` equals `x² + C` on `(0, 1)`. The
hypotheses hold for `φ(x) = x²`. -/
theorem eq_sq_add_const_of_map_gradient_uniformIcc01 {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Ioo 0 1) φ)
    (hmap : uniformIcc01.map (gradient φ) = uniformIcc01.map fun x => 2 * x) :
    ∃ C, ∀ x ∈ Ioo (0 : ℝ) 1, φ x = x ^ 2 + C := by
  have hS : interior (Icc (0 : ℝ) 1) = Ioo 0 1 := interior_Icc
  obtain ⟨C, hC⟩ := exists_const_of_map_gradient_eq volume posDensityOnConvex_uniformIcc01
    memLp_id_two_uniformIcc01 memLp_two_mul_uniformIcc01 (φ₂ := fun x : ℝ => ‖x‖ ^ 2)
    (by rwa [hS]) (convexOn_norm_sq' (convex_Icc 0 1).interior) hmap
    (by rw [gradient_sq_real])
  refine ⟨C, fun x hx => ?_⟩
  rw [hC x (hS ▸ hx), Real.norm_eq_abs, sq_abs]

/-- The hypotheses of `eq_sq_add_const_of_map_gradient_uniformIcc01` hold for `φ(x) = x²`. -/
theorem map_gradient_sq_uniformIcc01 :
    ConvexOn ℝ (Ioo 0 1) (fun x : ℝ => x ^ 2) ∧
      uniformIcc01.map (gradient fun x : ℝ => x ^ 2) = uniformIcc01.map fun x => 2 * x := by
  have e : (fun x : ℝ => x ^ 2) = fun x : ℝ => ‖x‖ ^ 2 :=
    funext fun x => by rw [Real.norm_eq_abs, sq_abs]
  rw [e, gradient_sq_real]
  exact ⟨convexOn_norm_sq' (convex_Ioo 0 1), rfl⟩

/-- Non-vacuity of `exists_ae_tendsto_gradient_of_tendsto_quadTransportCost` (Remark 2.9 with
hypotheses only on the measures), in the case `Qₙ = Q` of the paper's remark: `Q = P` uniform
on `[0, 1]`, `Pₙ = Q` shifted by `sₙ = 1/(n+1)` and `πₙ = (Id, Id + sₙ)_# Q`. -/
theorem exists_ae_tendsto_gradient_of_tendsto_quadTransportCost_example :
    ∃ ψ : ℝ → ℝ, IsBrenierPotential uniformIcc01 uniformIcc01 (Icc 0 1) ψ ∧
      ∃ (D : ℕ → Set ℝ) (ψs : ℕ → ℝ → ℝ), (∀ n, IsProperLSCConvex (D n) (ψs n)) ∧
      (∀ n, ∀ᵐ z ∂(shiftPlan uniformIcc01 0 (1 / ((n : ℝ) + 1)) : Measure (ℝ × ℝ)),
        z.2 ∈ subdiffOn (D n) (ψs n) z.1) ∧
      ∀ᵐ x ∂uniformIcc01, Tendsto (fun n => gradient (ψs n) x) atTop (𝓝 (gradient ψ x)) := by
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hsdef
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Q : Measure ℝ := uniformIcc01 with hQdef
  have hQs : Tendsto (fun _ : ℕ => quadTransportCost Q Q) atTop (𝓝 0) := by
    rw [quadTransportCost_self]
    exact tendsto_const_nhds
  have hle : ∀ n, quadTransportCost (Q.map fun x => x + s n) Q ≤ ‖s n‖ₑ ^ 2 := fun n => by
    have h := quadTransportCost_map_add_le Q (s n) 0
    rwa [map_add_zero, sub_zero] at h
  have hPs : Tendsto (fun n => quadTransportCost (Q.map fun x => x + s n) Q) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_enorm_sq_zero hs) (fun _ => bot_le) hle
  have hopt : ∀ n, IsQuadOptimalPlan (shiftPlan Q 0 (s n) : Measure (ℝ × ℝ)) Q
      (Q.map fun x => x + s n) := fun n => by
    have h := isQuadOptimalPlan_shiftPlan Q integrable_id_uniformIcc01 0 (s n)
    rwa [map_add_zero] at h
  have hfin : ∀ n, quadTransportCost Q (Q.map fun x => x + s n) ≠ ∞ := fun n => by
    have h := quadTransportCost_map_add_le Q 0 (s n)
    rw [map_add_zero] at h
    exact ne_top_of_le_ne_top (by simp) h
  exact exists_ae_tendsto_gradient_of_tendsto_quadTransportCost volume
    posDensityOnConvex_uniformIcc01 (by rw [quadTransportCost_self]; simp) hQs hPs hopt hfin

end Examples

end EmpiricalProcess.DelBarrioLoubes
