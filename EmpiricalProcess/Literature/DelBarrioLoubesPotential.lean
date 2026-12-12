/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesConvexPotential
import EmpiricalProcess.Literature.DelBarrioLoubesUniqueness

/-!
# del Barrio and Loubes (2019), Corollary 2.2: uniqueness of the optimal potential

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Corollary 2.2 (p. 932): let `P, Q` be Borel probabilities on `ℝᵈ` with finite second moments,
`Q` satisfying condition (3) (*`Q` has a positive density in the interior of its convex
support*). If `ψ₁, ψ₂` are lower semicontinuous convex functions with
`J(ψ₁*, ψ₁) = J(ψ₂*, ψ₂) = min_{(φ, ψ) ∈ Φ} J(φ, ψ)` (display (1), p. 930), then
`ψ₂ = ψ₁ + C` on the interior of the support of `Q`, hence `Q`-almost surely.

## Setting

`E` is a real inner product space (finite-dimensional for the corollary). For measures `P, Q`
on `E`, a pair `(φ, ψ)` of real functions is dual feasible (`IsQuadDualFeasible`) if
`φ ∈ L¹(P)`, `ψ ∈ L¹(Q)` and `⟪x, y⟫ ≤ φ x + ψ y` for `x` in a set of full `P`-measure and `y`
in a set of full `Q`-measure; `quadDualValue P Q φ ψ = ∫ φ dP + ∫ ψ dQ` is the paper's `J`, and
`IsQuadDualMinimizer` means feasible with minimal `J`. A coupling (`IsCoupling`) is a measure on
`E × E` with marginals `P` and `Q`. Kantorovich duality with attainment
(`QuadKantorovichDuality P Q`) is the statement that `J(φ, ψ) = ∫ ⟪x, y⟫ dπ` for some coupling
`π` and some feasible `(φ, ψ)`; for finite second moments on `ℝᵈ` it is display (2) of the
paper, quoted from Villani (2003), *Topics in Optimal Transportation*, Theorems 1.3 and 2.9.

## Main declarations

* `integral_inner_le_quadDualValue` — weak duality `∫ ⟪x, y⟫ dπ ≤ J(φ, ψ)`;
  `isQuadDualMinimizer_of_quadDualValue_eq` — equality certifies a minimizer.
* `IsQuadDualFeasible.ae_subgradient` — complementary slackness (p. 930): if `J(φ, ψ)` equals
  `∫ ⟪x, y⟫ dπ`, then `x` is a subgradient of `ψ` at `y` for `π`-almost every `(x, y)`
  (relative to a set of full `Q`-measure).
* `PosDensityOnConvex.measure_eq_zero_of_subset`, `PosDensityOnConvex.le_of_ae` — under (3),
  `Q`-null measurable subsets of the interior are Haar-null, and an affine minorant valid
  `Q`-a.e. extends to the interior for a continuous function.
* `exists_const_of_isQuadDualMinimizer` — **Corollary 2.2**: under `QuadKantorovichDuality P Q`
  and (3), any two minimizers whose second components are convex on the interior of `S` have
  `ψ₂ = ψ₁ + C` there; `exists_const_ae_of_isQuadDualMinimizer` — `Q`-almost surely.
* `quadKantorovichDuality_self`, `isQuadDualMinimizer_halfSqNorm`,
  `exists_const_of_isQuadDualMinimizer_self` — for `P = Q` the duality is proved (diagonal
  coupling, `φ = ψ = ‖·‖²/2`), and Corollary 2.2 holds unconditionally: every optimal potential
  is `‖y‖²/2 + C` on the interior of `S`.
* `uniformIcc01_isQuadDualMinimizer_and_unique` — non-vacuity: `Q` uniform on `[0, 1]`, where
  a minimizer exists and every minimizer has potential `y²/2 + C` on `(0, 1)`.

## Method and deviations

* **Kantorovich duality is a hypothesis** (`QuadKantorovichDuality`), a true statement for
  finite second moments with the citation above; it is proved in this file only for `P = Q`; for
  finite second moments in finite dimension it is proved in
  `EmpiricalProcess.Literature.DelBarrioLoubesBrenierConverse`
  (`quadKantorovichDuality_of_memLp`), and on separable real Hilbert spaces in
  `EmpiricalProcess.Literature.DelBarrioLoubesHilbertDuality`
  (`quadKantorovichDuality_of_memLp_of_completeSpace`). For
  finitely supported `P` the semi-discrete duality
  (`semiDiscreteCost_eq_semiDiscreteDual` in `EmpiricalProcess.Literature.DelBarrioLoubesDuality`)
  is the same statement in a different encoding (plans `πᵢ` instead of couplings on `E × E`,
  potentials on the atoms instead of functions on `E`); the translation is derived in
  `EmpiricalProcess.Literature.DelBarrioLoubesFiniteDuality`
  (`quadKantorovichDuality_finiteLaw`), which discharges `QuadKantorovichDuality` for finitely
  supported `P` and any `Q` with a finite first moment. Finite second
  moments enter only through it. The feasibility constraint is required on sets of full
  measure, so that the paper's convex conjugate pairs, which may take the value `+∞` off null
  sets, are represented by real functions; under the duality the paper's minimizers are
  minimizers in this sense (weak duality gives the lower bound), and the minimal value is the
  same.
* The paper's proof combines the uniqueness of the optimal map (Villani (2003), Theorem 2.12)
  with Lemma 2.1. Here uniqueness of the map is not used: one optimal coupling `π` serves both
  minimizers, and complementary slackness makes `x` a common subgradient of `ψ₁` and `ψ₂` at
  `y` for `π`-almost every `(x, y)`. Under (3) the subgradient inequality extends from a set of
  full `Q`-measure to the interior of `S` by continuity. To pass from `π`-almost every pair to
  Haar-almost every `y`, Rademacher's theorem for convex functions and the uniqueness of the
  subgradient at points of differentiability reduce the exceptional set to the measurable set
  where both gradients exist and differ; it is `Q`-null, hence Haar-null by (3). Lemma 2.1
  (`exists_const_of_ae_fderiv_eq`) concludes.
* The potentials need only be real-valued and convex on the interior of `S`; lower
  semicontinuity, global convexity and the conjugacy `φᵢ = ψᵢ*` are not used. A proper convex
  `ψ ∈ L¹(Q)` is finite on the interior of `S` under (3) (its domain is convex and dense there),
  so the paper's potentials are covered.
* Condition (3) is `PosDensityOnConvex μ Q S` for an additive Haar measure `μ` and a convex set
  `S` carrying `Q` (see `EmpiricalProcess.Literature.DelBarrioLoubesUniqueness`); the paper's
  "interior of the support of `Q`" is the interior of `S`.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace

section Duality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- `π` is a coupling of `P` and `Q`: its marginals are `P` and `Q`. -/
structure IsCoupling (π : Measure (E × E)) (P Q : Measure E) : Prop where
  map_fst : π.map Prod.fst = P
  map_snd : π.map Prod.snd = Q

/-- Dual feasibility for the quadratic transport problem (the set `Φ` of p. 930):
`φ ∈ L¹(P)`, `ψ ∈ L¹(Q)` and `⟪x, y⟫ ≤ φ x + ψ y` for `x` in a set of full `P`-measure and `y`
in a set of full `Q`-measure. -/
structure IsQuadDualFeasible (P Q : Measure E) (φ ψ : E → ℝ) : Prop where
  integrable_left : Integrable φ P
  integrable_right : Integrable ψ Q
  le_add : ∃ SP SQ : Set E, P SPᶜ = 0 ∧ Q SQᶜ = 0 ∧ ∀ x ∈ SP, ∀ y ∈ SQ, ⟪x, y⟫ ≤ φ x + ψ y

/-- The dual objective `J(φ, ψ) = ∫ φ dP + ∫ ψ dQ` of display (1), p. 930. -/
noncomputable def quadDualValue (P Q : Measure E) (φ ψ : E → ℝ) : ℝ :=
  ∫ x, φ x ∂P + ∫ y, ψ y ∂Q

/-- `(φ, ψ)` minimizes `J` over the dual-feasible pairs. -/
def IsQuadDualMinimizer (P Q : Measure E) (φ ψ : E → ℝ) : Prop :=
  IsQuadDualFeasible P Q φ ψ ∧
    ∀ φ' ψ', IsQuadDualFeasible P Q φ' ψ' → quadDualValue P Q φ ψ ≤ quadDualValue P Q φ' ψ'

/-- **Kantorovich duality with attainment** for the quadratic cost (display (2), p. 930):
some coupling `π` of `P` and `Q` and some dual-feasible pair `(φ, ψ)` satisfy
`J(φ, ψ) = ∫ ⟪x, y⟫ dπ(x, y)`. For Borel probabilities on `ℝᵈ` with finite second moments this
is C. Villani, *Topics in Optimal Transportation* (AMS, 2003), Theorem 1.3 (duality and an
optimal plan) together with Theorem 2.9 (an optimal pair of convex conjugate potentials, finite
almost everywhere since they are integrable), as quoted in the paper. -/
def QuadKantorovichDuality (P Q : Measure E) : Prop :=
  ∃ (π : Measure (E × E)) (φ ψ : E → ℝ), IsCoupling π P Q ∧
    Integrable (fun z : E × E => ⟪z.1, z.2⟫) π ∧ IsQuadDualFeasible P Q φ ψ ∧
      quadDualValue P Q φ ψ = ∫ z, ⟪z.1, z.2⟫ ∂π

variable {P Q : Measure E} {π : Measure (E × E)} {φ ψ : E → ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem IsCoupling.ae_fst {p : E → Prop} (hπ : IsCoupling π P Q) (hp : ∀ᵐ x ∂P, p x) :
    ∀ᵐ z ∂π, p z.1 := by
  rw [← hπ.map_fst, ae_iff] at hp
  rw [ae_iff]
  exact measure_mono_null (fun z hz => hz) (le_antisymm
    ((Measure.le_map_apply measurable_fst.aemeasurable _).trans_eq hp) bot_le)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem IsCoupling.ae_snd {p : E → Prop} (hπ : IsCoupling π P Q) (hp : ∀ᵐ y ∂Q, p y) :
    ∀ᵐ z ∂π, p z.2 := by
  rw [← hπ.map_snd, ae_iff] at hp
  rw [ae_iff]
  exact measure_mono_null (fun z hz => hz) (le_antisymm
    ((Measure.le_map_apply measurable_snd.aemeasurable _).trans_eq hp) bot_le)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem IsCoupling.integral_fst (hπ : IsCoupling π P Q) (hφ : Integrable φ P) :
    Integrable (fun z : E × E => φ z.1) π ∧ ∫ z, φ z.1 ∂π = ∫ x, φ x ∂P := by
  rw [← hπ.map_fst] at hφ ⊢
  exact ⟨hφ.comp_measurable measurable_fst,
    (integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable).symm⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem IsCoupling.integral_snd (hπ : IsCoupling π P Q) (hψ : Integrable ψ Q) :
    Integrable (fun z : E × E => ψ z.2) π ∧ ∫ z, ψ z.2 ∂π = ∫ y, ψ y ∂Q := by
  rw [← hπ.map_snd] at hψ ⊢
  exact ⟨hψ.comp_measurable measurable_snd,
    (integral_map measurable_snd.aemeasurable hψ.aestronglyMeasurable).symm⟩

/-- The value of a feasible pair as an integral against a coupling. -/
theorem IsQuadDualFeasible.quadDualValue_eq (hf : IsQuadDualFeasible P Q φ ψ)
    (hπ : IsCoupling π P Q) :
    quadDualValue P Q φ ψ = ∫ z, (φ z.1 + ψ z.2) ∂π := by
  obtain ⟨h1, e1⟩ := hπ.integral_fst hf.integrable_left
  obtain ⟨h2, e2⟩ := hπ.integral_snd hf.integrable_right
  rw [quadDualValue, integral_add h1 h2, e1, e2]

theorem IsQuadDualFeasible.ae_le (hf : IsQuadDualFeasible P Q φ ψ) (hπ : IsCoupling π P Q) :
    ∀ᵐ z ∂π, ⟪z.1, z.2⟫ ≤ φ z.1 + ψ z.2 := by
  obtain ⟨SP, SQ, hP, hQ, hle⟩ := hf.le_add
  have h1 : ∀ᵐ z ∂π, z.1 ∈ SP := hπ.ae_fst (measure_eq_zero_iff_ae_notMem.1 hP |>.mono
    fun x hx => by simpa using hx)
  have h2 : ∀ᵐ z ∂π, z.2 ∈ SQ := hπ.ae_snd (measure_eq_zero_iff_ae_notMem.1 hQ |>.mono
    fun x hx => by simpa using hx)
  filter_upwards [h1, h2] with z hz1 hz2
  exact hle _ hz1 _ hz2

/-- **Weak duality**: `Ĩ[π] = ∫ ⟪x, y⟫ dπ ≤ J(φ, ψ)` for every coupling and feasible pair. -/
theorem integral_inner_le_quadDualValue (hπ : IsCoupling π P Q)
    (hint : Integrable (fun z : E × E => ⟪z.1, z.2⟫) π) (hf : IsQuadDualFeasible P Q φ ψ) :
    ∫ z, ⟪z.1, z.2⟫ ∂π ≤ quadDualValue P Q φ ψ := by
  rw [hf.quadDualValue_eq hπ]
  exact integral_mono_ae hint ((hπ.integral_fst hf.integrable_left).1.add
    (hπ.integral_snd hf.integrable_right).1) (hf.ae_le hπ)

/-- A feasible pair whose value is attained by a coupling is a minimizer. -/
theorem isQuadDualMinimizer_of_quadDualValue_eq (hπ : IsCoupling π P Q)
    (hint : Integrable (fun z : E × E => ⟪z.1, z.2⟫) π) (hf : IsQuadDualFeasible P Q φ ψ)
    (heq : quadDualValue P Q φ ψ = ∫ z, ⟪z.1, z.2⟫ ∂π) : IsQuadDualMinimizer P Q φ ψ :=
  ⟨hf, fun _ _ hf' => heq ▸ integral_inner_le_quadDualValue hπ hint hf'⟩

/-- Under Kantorovich duality, a minimizer attains the value of the optimal coupling. -/
theorem IsQuadDualMinimizer.exists_coupling (hK : QuadKantorovichDuality P Q)
    (hm : IsQuadDualMinimizer P Q φ ψ) :
    ∃ π : Measure (E × E), IsCoupling π P Q ∧ Integrable (fun z : E × E => ⟪z.1, z.2⟫) π ∧
      quadDualValue P Q φ ψ = ∫ z, ⟪z.1, z.2⟫ ∂π := by
  obtain ⟨π, φ₀, ψ₀, hπ, hint, hf₀, hval⟩ := hK
  exact ⟨π, hπ, hint, le_antisymm ((hm.2 _ _ hf₀).trans hval.le)
    (integral_inner_le_quadDualValue hπ hint hm.1)⟩

/-- Complementary slackness: if a feasible pair attains the value of a coupling `π`, then for
`π`-almost every `(x, y)` the point `x` is a subgradient of `ψ` at `y` relative to a set of full
`Q`-measure: `ψ y + ⟪x, y' − y⟫ ≤ ψ y'` for all `y'` in that set. -/
theorem IsQuadDualFeasible.ae_subgradient (hf : IsQuadDualFeasible P Q φ ψ)
    (hπ : IsCoupling π P Q) (hint : Integrable (fun z : E × E => ⟪z.1, z.2⟫) π)
    (heq : quadDualValue P Q φ ψ = ∫ z, ⟪z.1, z.2⟫ ∂π) :
    ∃ SQ : Set E, Q SQᶜ = 0 ∧
      ∀ᵐ z ∂π, ∀ y ∈ SQ, ψ z.2 + ⟪z.1, y - z.2⟫ ≤ ψ y := by
  obtain ⟨SP, SQ, hP, hQ, hle⟩ := hf.le_add
  refine ⟨SQ, hQ, ?_⟩
  have hi1 := (hπ.integral_fst hf.integrable_left).1
  have hi2 := (hπ.integral_snd hf.integrable_right).1
  have hgap : ∫ z, (φ z.1 + ψ z.2 - ⟪z.1, z.2⟫) ∂π = 0 := by
    have hi12 : Integrable (fun z : E × E => φ z.1 + ψ z.2) π := hi1.add hi2
    rw [integral_sub hi12 hint, ← hf.quadDualValue_eq hπ, heq, sub_self]
  have hnn : 0 ≤ᵐ[π] fun z : E × E => φ z.1 + ψ z.2 - ⟪z.1, z.2⟫ :=
    (hf.ae_le hπ).mono fun z hz => sub_nonneg.2 hz
  have hz0 := (integral_eq_zero_iff_of_nonneg_ae hnn ((hi1.add hi2).sub hint)).1 hgap
  have h1 : ∀ᵐ z ∂π, z.1 ∈ SP := hπ.ae_fst (measure_eq_zero_iff_ae_notMem.1 hP |>.mono
    fun x hx => by simpa using hx)
  filter_upwards [hz0, h1] with z hz hz1 y hy
  have := hle _ hz1 _ hy
  simp only [Pi.zero_apply] at hz
  rw [inner_sub_right]
  linarith

end Duality

/-! ### Corollary 2.2 -/

section Corollary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {P Q : Measure E} {S : Set E}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Under (3) a measurable subset of the interior of `S` that is `Q`-null is `μ`-null. -/
theorem PosDensityOnConvex.measure_eq_zero_of_subset (hQ : PosDensityOnConvex μ Q S)
    {D : Set E} (hD : MeasurableSet D) (hDS : D ⊆ interior S) (h0 : Q D = 0) : μ D = 0 := by
  obtain ⟨f, hfm, hf, hpos⟩ := hQ.exists_density
  rw [hf, withDensity_apply _ hD, lintegral_eq_zero_iff hfm, Filter.EventuallyEq,
    ae_restrict_iff' hD, ae_iff] at h0
  refine measure_mono_null (fun x hx => ?_) h0
  simp only [mem_ofPred_eq, Pi.zero_apply, Classical.not_imp]
  exact ⟨hx, (hpos x (hDS hx)).ne'⟩

omit [FiniteDimensional ℝ E] in
/-- Under (3), an inequality `c + ⟪x, y⟫ ≤ ψ y` that holds on a set of full `Q`-measure holds on
the whole interior of `S` when `ψ` is continuous there. -/
theorem PosDensityOnConvex.le_of_ae (hQ : PosDensityOnConvex μ Q S) {ψ : E → ℝ}
    (hψ : ContinuousOn ψ (interior S)) {SQ : Set E} (hSQ : Q SQᶜ = 0) {c : ℝ} {x : E}
    (h : ∀ y ∈ SQ, c + ⟪x, y⟫ ≤ ψ y) : ∀ y ∈ interior S, c + ⟪x, y⟫ ≤ ψ y := by
  intro y hy
  by_contra hlt
  push Not at hlt
  set U := interior S ∩ (fun y => ψ y - ⟪x, y⟫) ⁻¹' Iio c
  have hU : IsOpen U := (hψ.sub (continuous_const.inner continuous_id).continuousOn)
    |>.isOpen_inter_preimage isOpen_interior isOpen_Iio
  have hyU : y ∈ U := ⟨hy, by simp only [mem_preimage, mem_Iio]; linarith⟩
  have hpos := hQ.pos_of_isOpen hU inter_subset_left ⟨y, hyU⟩
  refine hpos.ne' (measure_mono_null (fun w hw => ?_) hSQ)
  rw [mem_compl_iff]
  intro hwS
  have := h w hwS
  have hw2 : ψ w - ⟪x, w⟫ < c := hw.2
  linarith

/-- **Corollary 2.2** (p. 932). Let `P` and `Q` be probabilities with Kantorovich duality
(`QuadKantorovichDuality`, which holds for finite second moments: `quadKantorovichDuality_of_memLp`
in finite dimension), `Q` satisfying (3) relative
to the convex set `S`, and let `(φ₁, ψ₁)`, `(φ₂, ψ₂)` minimize the dual objective `J`, with
`ψ₁, ψ₂` convex on the interior of `S`. Then `ψ₂ = ψ₁ + C` on the interior of `S`. -/
theorem exists_const_of_isQuadDualMinimizer (hQ : PosDensityOnConvex μ Q S)
    (hK : QuadKantorovichDuality P Q) {φ₁ ψ₁ φ₂ ψ₂ : E → ℝ}
    (hm₁ : IsQuadDualMinimizer P Q φ₁ ψ₁) (hm₂ : IsQuadDualMinimizer P Q φ₂ ψ₂)
    (hc₁ : ConvexOn ℝ (interior S) ψ₁) (hc₂ : ConvexOn ℝ (interior S) ψ₂) :
    ∃ C, ∀ y ∈ interior S, ψ₂ y = ψ₁ y + C := by
  set A := interior S
  have hAo : IsOpen A := isOpen_interior
  -- one optimal coupling for both minimizers
  obtain ⟨π, φ₀, ψ₀, hπ, hint, hf₀, hval⟩ := hK
  have heq : ∀ {φ ψ : E → ℝ}, IsQuadDualMinimizer P Q φ ψ →
      quadDualValue P Q φ ψ = ∫ z, ⟪z.1, z.2⟫ ∂π := fun hm =>
    le_antisymm ((hm.2 _ _ hf₀).trans hval.le) (integral_inner_le_quadDualValue hπ hint hm.1)
  -- subgradients relative to the interior of `S`
  have hsub : ∀ {φ ψ : E → ℝ}, IsQuadDualMinimizer P Q φ ψ → ConvexOn ℝ A ψ →
      ∀ᵐ z ∂π, z.2 ∈ A →
        IsSubgradientOn A ψ z.2 (innerSL ℝ z.1 : E →L[ℝ] ℝ).toLinearMap := by
    intro φ ψ hm hc
    obtain ⟨SQ, hSQ, hae⟩ := hm.1.ae_subgradient hπ hint (heq hm)
    filter_upwards [hae] with z hz _ y hy
    have := hQ.le_of_ae (hc.continuousOn hAo) hSQ (c := ψ z.2 - ⟪z.1, z.2⟫) (x := z.1)
      (fun y' hy' => by have := hz y' hy'; rw [inner_sub_right] at this; linarith) y hy
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_right]
    linarith
  have hs₁ := hsub hm₁ hc₁
  have hs₂ := hsub hm₂ hc₂
  -- the set where both gradients exist but differ is `Q`-null, hence `μ`-null
  set D : Set E := A ∩ {y | DifferentiableAt ℝ ψ₁ y} ∩ {y | DifferentiableAt ℝ ψ₂ y} ∩
    {y | DifferentiableAt ℝ (ψ₁ - ψ₂) y ∧ fderiv ℝ (ψ₁ - ψ₂) y ∈ ({0} : Set (E →L[ℝ] ℝ))}ᶜ
  have hDm : MeasurableSet D :=
    ((hAo.measurableSet.inter (measurableSet_of_differentiableAt ℝ ψ₁)).inter
      (measurableSet_of_differentiableAt ℝ ψ₂)).inter
      (measurableSet_of_differentiableAt_of_isComplete ℝ (ψ₁ - ψ₂)
        isClosed_singleton.isComplete).compl
  have hgrad : ∀ y ∈ A, ∀ x : E, DifferentiableAt ℝ ψ₁ y → DifferentiableAt ℝ ψ₂ y →
      IsSubgradientOn A ψ₁ y (innerSL ℝ x : E →L[ℝ] ℝ).toLinearMap →
      IsSubgradientOn A ψ₂ y (innerSL ℝ x : E →L[ℝ] ℝ).toLinearMap → y ∉ D := by
    intro y hy x hd₁ hd₂ h₁ h₂ hyD
    apply hyD.2
    refine ⟨hd₁.sub hd₂, ?_⟩
    rw [mem_singleton_iff, fderiv_sub hd₁ hd₂,
      fderiv_eq_of_isSubgradientOn (hAo.mem_nhds hy) hd₁ h₁,
      fderiv_eq_of_isSubgradientOn (hAo.mem_nhds hy) hd₂ h₂, sub_self]
  have hQD : Q D = 0 := by
    rw [← hπ.map_snd, Measure.map_apply measurable_snd hDm]
    rw [ae_iff] at hs₁ hs₂
    refine measure_mono_null (fun z hz => ?_) (measure_union_null hs₁ hs₂)
    simp only [mem_preimage] at hz
    have hzA : z.2 ∈ A := hz.1.1.1
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, Classical.not_imp, not_or, not_and, not_not] at hcon
    exact hgrad z.2 hzA z.1 hz.1.1.2 hz.1.2 (hcon.1 hzA) (hcon.2 hzA) hz
  have hμD : μ D = 0 :=
    hQ.measure_eq_zero_of_subset hDm (fun y hy => hy.1.1.1) hQD
  -- gradients agree almost everywhere in the interior
  have hae : ∀ᵐ y ∂μ, y ∈ A → fderiv ℝ ψ₁ y = fderiv ℝ ψ₂ y := by
    filter_upwards [ae_differentiableAt_of_convexOn μ hAo hc₁,
      ae_differentiableAt_of_convexOn μ hAo hc₂, measure_eq_zero_iff_ae_notMem.1 hμD]
      with y hd₁ hd₂ hyD hyA
    have hd := (hd₁ hyA).sub (hd₂ hyA)
    have : fderiv ℝ (ψ₁ - ψ₂) y = 0 := by
      by_contra hne
      exact hyD ⟨⟨⟨hyA, hd₁ hyA⟩, hd₂ hyA⟩, fun h => hne h.2⟩
    rw [fderiv_sub (hd₁ hyA) (hd₂ hyA), sub_eq_zero] at this
    exact this
  obtain ⟨C, hC⟩ := exists_const_of_ae_fderiv_eq μ hAo hQ.convex.interior hc₁ hc₂ hae
  exact ⟨-C, fun y hy => by rw [hC y hy]; ring⟩

/-- **Corollary 2.2**, last assertion: `ψ₂ = ψ₁ + C` `Q`-almost surely. -/
theorem exists_const_ae_of_isQuadDualMinimizer (hQ : PosDensityOnConvex μ Q S)
    (hK : QuadKantorovichDuality P Q) {φ₁ ψ₁ φ₂ ψ₂ : E → ℝ}
    (hm₁ : IsQuadDualMinimizer P Q φ₁ ψ₁) (hm₂ : IsQuadDualMinimizer P Q φ₂ ψ₂)
    (hc₁ : ConvexOn ℝ (interior S) ψ₁) (hc₂ : ConvexOn ℝ (interior S) ψ₂) :
    ∃ C, ∀ᵐ y ∂Q, ψ₂ y = ψ₁ y + C := by
  obtain ⟨C, hC⟩ := exists_const_of_isQuadDualMinimizer hQ hK hm₁ hm₂ hc₁ hc₂
  refine ⟨C, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hQ.measure_compl_interior] with y hy
  exact hC y (by simpa using hy)


/-! ### The case `P = Q` -/

/-- The half squared norm `‖y‖² / 2`, the optimal potential for transporting a law to itself. -/
noncomputable def halfSqNorm (y : E) : ℝ := ‖y‖ ^ 2 / 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem convexOn_halfSqNorm (s : Set E) (hs : Convex ℝ s) : ConvexOn ℝ s halfSqNorm := by
  have h := ((convexOn_norm hs).pow (fun _ _ => norm_nonneg _) 2).smul
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  refine h.congr fun y _ => ?_
  simp only [halfSqNorm, Pi.pow_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_le_halfSqNorm_add (x y : E) : ⟪x, y⟫ ≤ halfSqNorm x + halfSqNorm y := by
  have := norm_sub_sq_real x y
  have h0 : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
  simp only [halfSqNorm]
  linarith

/-- **Kantorovich duality for `P = Q`**: the diagonal coupling and the pair
`(‖·‖²/2, ‖·‖²/2)` have equal values `∫ ‖x‖² dP`, for every `P` with a finite second moment. -/
theorem quadKantorovichDuality_self {P : Measure E}
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) :
    IsCoupling (P.map fun x => (x, x)) P P ∧
      Integrable (fun z : E × E => ⟪z.1, z.2⟫) (P.map fun x => (x, x)) ∧
      IsQuadDualFeasible P P halfSqNorm halfSqNorm ∧
      quadDualValue P P halfSqNorm halfSqNorm =
        ∫ z, ⟪z.1, z.2⟫ ∂(P.map fun x => (x, x)) := by
  have hd : Measurable fun x : E => (x, x) := measurable_id.prodMk measurable_id
  have hcont : Continuous fun z : E × E => ⟪z.1, z.2⟫ := continuous_fst.inner continuous_snd
  have hhalf : Integrable halfSqNorm P := hP.div_const 2
  refine ⟨⟨?_, ?_⟩, ?_, ⟨hhalf, hhalf, univ, univ, by simp, by simp,
    fun x _ y _ => inner_le_halfSqNorm_add x y⟩, ?_⟩
  · rw [Measure.map_map measurable_fst hd]; exact Measure.map_id
  · rw [Measure.map_map measurable_snd hd]; exact Measure.map_id
  · rw [integrable_map_measure hcont.aestronglyMeasurable hd.aemeasurable]
    refine hP.congr (Eventually.of_forall fun x => ?_)
    simp [Function.comp]
  · rw [integral_map hd.aemeasurable hcont.aestronglyMeasurable, quadDualValue]
    simp only [real_inner_self_eq_norm_sq, halfSqNorm, integral_div]
    ring

/-- The pair `(‖·‖²/2, ‖·‖²/2)` minimizes the dual objective for `P = Q`. -/
theorem isQuadDualMinimizer_halfSqNorm {P : Measure E}
    (hP : Integrable (fun x => ‖x‖ ^ 2) P) :
    IsQuadDualMinimizer P P halfSqNorm halfSqNorm := by
  obtain ⟨hπ, hint, hf, heq⟩ := quadKantorovichDuality_self hP
  exact isQuadDualMinimizer_of_quadDualValue_eq hπ hint hf heq

/-- **Corollary 2.2 for `P = Q`**, unconditionally: if `Q` satisfies (3) and has a finite second
moment, every optimal potential `ψ` for transporting `Q` to itself that is convex on the interior
of `S` is `‖y‖²/2 + C` there; so the optimal map is the identity and the potential is unique up
to a constant. Kantorovich duality is proved here for this case
(`quadKantorovichDuality_self`); for other `P` it remains the hypothesis
`QuadKantorovichDuality` of `exists_const_of_isQuadDualMinimizer`, except for finitely
supported `P` (`quadKantorovichDuality_finiteLaw`) and for finite second moments in finite
dimension (`quadKantorovichDuality_of_memLp` in
`EmpiricalProcess.Literature.DelBarrioLoubesBrenierConverse`). -/
theorem exists_const_of_isQuadDualMinimizer_self (hQ : PosDensityOnConvex μ Q S)
    (hQ2 : Integrable (fun x => ‖x‖ ^ 2) Q) {φ ψ : E → ℝ} (hm : IsQuadDualMinimizer Q Q φ ψ)
    (hc : ConvexOn ℝ (interior S) ψ) :
    ∃ C, ∀ y ∈ interior S, ψ y = ‖y‖ ^ 2 / 2 + C := by
  obtain ⟨hπ, hint, hf, heq⟩ := quadKantorovichDuality_self hQ2
  obtain ⟨C, hC⟩ := exists_const_of_isQuadDualMinimizer hQ ⟨_, _, _, hπ, hint, hf, heq⟩
    (isQuadDualMinimizer_halfSqNorm hQ2) hm
    (convexOn_halfSqNorm _ hQ.convex.interior) hc
  exact ⟨C, fun y hy => hC y hy⟩

end Corollary

/-- **Non-vacuity of Corollary 2.2**: for `Q` uniform on `[0, 1]` (which satisfies (3)), the
dual problem for `(Q, Q)` has a minimizer whose potential is convex, and every minimizer whose
potential `ψ` is convex on `(0, 1)` has `ψ y = y²/2 + C` on `(0, 1)`. -/
theorem uniformIcc01_isQuadDualMinimizer_and_unique :
    IsQuadDualMinimizer uniformIcc01 uniformIcc01 halfSqNorm halfSqNorm ∧
      ConvexOn ℝ (Ioo 0 1) (halfSqNorm : ℝ → ℝ) ∧
      ∀ φ ψ : ℝ → ℝ, IsQuadDualMinimizer uniformIcc01 uniformIcc01 φ ψ →
        ConvexOn ℝ (Ioo 0 1) ψ → ∃ C, ∀ y ∈ Ioo (0 : ℝ) 1, ψ y = y ^ 2 / 2 + C := by
  have h2 : Integrable (fun x : ℝ => ‖x‖ ^ 2) uniformIcc01 := by
    have : IntegrableOn (fun x : ℝ => ‖x‖ ^ 2) (Icc 0 1) volume :=
      (continuous_norm.pow 2).integrableOn_Icc
    exact this
  refine ⟨isQuadDualMinimizer_halfSqNorm h2, convexOn_halfSqNorm _ (convex_Ioo 0 1),
    fun φ ψ hm hc => ?_⟩
  have hint : interior (Icc (0 : ℝ) 1) = Ioo 0 1 := interior_Icc
  obtain ⟨C, hC⟩ := exists_const_of_isQuadDualMinimizer_self posDensityOnConvex_uniformIcc01 h2
    hm (by rwa [hint])
  exact ⟨C, fun y hy => by rw [hC y (by rwa [hint]), Real.norm_eq_abs, sq_abs]⟩

end EmpiricalProcess.DelBarrioLoubes
