/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesBrenierConverse
import EmpiricalProcess.Literature.DelBarrioLoubesMaxMonotone

/-!
# Optimality and duality for the quadratic cost under finite transport cost only

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951, use (pp. 930–931) that a plan for the
quadratic cost is optimal exactly when it is carried by the graph of the subdifferential of a
convex function, and Kantorovich duality (display (2), p. 930). In
`EmpiricalProcess.Literature.DelBarrioLoubesBrenierConverse` both are proved under finite second
moments of the marginals, through the integrable potentials `(ψ**, ψ*)`. This file removes the
moment assumption: only the cost of the plan is assumed finite, and the potentials are replaced
by bounded truncations, which are integrable under any law.

## Main declarations

* `IsBoundedQuadCostPair u v` — `u`, `v` are bounded measurable real functions with
  `u x + v y ≤ ‖x − y‖²` for all `x, y`; `IsBoundedQuadCostPair.ofReal_le_quadPlanCost` is weak
  duality: `∫ u dP + ∫ v dQ ≤ ∫ ‖x − y‖² dπ` for every coupling `π` of `P` and `Q`.
* `exists_quadCostPotentials_of_ae_mem_subdiffOn` — a coupling carried by the graph of a
  subdifferential (no convexity assumed) admits measurable real potentials `u`, `v` with
  `u x + v y ≤ ‖x − y‖²` on a product of sets of full `P`- and `Q`-measure and equality on the
  plan (the potentials need not be integrable).
* `exists_isBoundedQuadCostPair_tendsto_of_ae_mem_subdiffOn` — if moreover the plan has finite
  cost, bounded pairs `(uₙ, vₙ)` have `∫ uₙ dP + ∫ vₙ dQ → ∫ ‖x − y‖² dπ`.
* `isQuadOptimalPlan_of_ae_mem_subdiffOn_of_ne_top`,
  `isQuadOptimalPlan_of_ae_mem_of_isCyclicallyMonotone_of_ne_top` — **the converse of
  Brenier's theorem under finite transport cost**: a coupling with `∫ ‖x − y‖² dπ < ∞` carried by
  the graph of a subdifferential, or by any cyclically monotone set, is optimal (separable real
  inner product spaces; no moment assumption).
* `isQuadOptimalPlan_iff_isCyclicallyMonotone_support_of_ne_top` — in finite dimension, a
  coupling with finite cost is optimal if and only if its support is cyclically monotone.
* `quadTransportCost_eq_iSup_isBoundedQuadCostPair` — **Kantorovich duality without moment
  assumptions** (finite dimension): if `W₂²(P, Q) < ∞`, then `W₂²(P, Q)` is the supremum of
  `∫ u dP + ∫ v dQ` over bounded pairs; `exists_quadCostPotentials_of_ne_top` — the dual problem
  is attained by (possibly non-integrable) measurable potentials, equality holding on an optimal
  plan.
* Non-vacuity: `isQuadOptimalPlan_shift_dyadic_example` — on `ℝ`, the law `P` with atoms `2ᵏ`
  of mass `2^{-(k+1)}` has no finite second moment, and the shift coupling of `P` and its
  translate by `1` (cost `1`) is optimal, with `W₂²(P, P(· − 1)) = 1`.

## Method

Let `π` be carried by `{(x, y) | y ∈ ∂ψ(x)}`. The conjugate `ψ*` and the biconjugate `ψ**` give
`⟪x, y⟫ ≤ ψ**(x) + ψ*(y)` where both are finite (sets of full measure) with equality on the
plan, so `u = ‖·‖² − 2ψ**` and `v = ‖·‖² − 2ψ*` have `u x + v y ≤ ‖x − y‖²` there and equality on
the plan. With the clamp `Tₙ(t) = max(min(t, n), −n)`, the bounded pair `(Tₙ ∘ u, Tₙ ∘ v)` (set
to `−n` off the sets of full measure) still has `Tₙ(u x) + Tₙ(v y) ≤ ‖x − y‖²` for all `x, y`,
because the cost is nonnegative: if one argument is clamped up to `−n` the sum is at most `0`,
and otherwise clamping only decreases values. On the plan `u x + v y ≥ 0`, so
`0 ≤ Tₙ(u x) + Tₙ(v y) ≤ ‖x − y‖²`, and dominated convergence (with dominating function the cost,
integrable since the plan has finite cost) gives `∫ Tₙ ∘ u dP + ∫ Tₙ ∘ v dQ → ∫ ‖x − y‖² dπ`.
Every coupling `π'` has cost at least `∫ Tₙ ∘ u dP + ∫ Tₙ ∘ v dQ` (weak duality for bounded
pairs), hence at least the cost of `π`. This is the truncation argument for `c`-cyclically
monotone plans with finite cost, here for the quadratic cost.

## Scope

* No literature result enters as a hypothesis.
* The duality formula assumes `W₂²(P, Q) < ∞`; the case `W₂²(P, Q) = ∞` is not formalized.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology Metric MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

section Conjugate

/-- The supremum `sup_i f_i(x)` in `EReal` of a family of real functions. -/
private noncomputable def fcSupE {X ι : Type*} (f : ι → X → ℝ) (x : X) : EReal :=
  ⨆ i, ((f i x : ℝ) : EReal)

private theorem le_fcSupE {X ι : Type*} (f : ι → X → ℝ) (i : ι) (x : X) :
    ((f i x : ℝ) : EReal) ≤ fcSupE f x :=
  le_iSup (fun i => ((f i x : ℝ) : EReal)) i

private theorem measurable_fcSupE {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ι : Type*} {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Measurable (fcSupE f) :=
  (lowerSemicontinuous_iSup fun i =>
    (continuous_coe_real_ereal.comp (hf i)).lowerSemicontinuous).measurable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The conjugate `ψ*(y) = sup_{x ∈ D} (⟪x, y⟫ − ψ x)`. -/
private noncomputable def fcConjE (D : Set E) (ψ : E → ℝ) : E → EReal :=
  fcSupE (ι := D) fun x y => ⟪(x : E), y⟫ - ψ x

private noncomputable def fcConjR (D : Set E) (ψ : E → ℝ) (y : E) : ℝ := (fcConjE D ψ y).toReal

/-- The biconjugate `sup_{y : ψ*(y) < ∞} (⟪x, y⟫ − ψ*(y))`. -/
private noncomputable def fcBiconjE (D : Set E) (ψ : E → ℝ) : E → EReal :=
  fcSupE (ι := {y : E // fcConjE D ψ y ≠ ⊤}) fun y x => ⟪x, (y : E)⟫ - fcConjR D ψ y

private noncomputable def fcBiconjR (D : Set E) (ψ : E → ℝ) (x : E) : ℝ :=
  (fcBiconjE D ψ x).toReal

variable {D : Set E} {ψ : E → ℝ}

private theorem le_fcConjE {x : E} (hx : x ∈ D) (y : E) :
    ((⟪x, y⟫ - ψ x : ℝ) : EReal) ≤ fcConjE D ψ y :=
  le_fcSupE (ι := D) (fun x y => ⟪(x : E), y⟫ - ψ x) ⟨x, hx⟩ y

private theorem le_fcBiconjE {y : E} (hy : fcConjE D ψ y ≠ ⊤) (x : E) :
    ((⟪x, y⟫ - fcConjR D ψ y : ℝ) : EReal) ≤ fcBiconjE D ψ x :=
  le_fcSupE (ι := {y : E // fcConjE D ψ y ≠ ⊤}) (fun y x => ⟪x, (y : E)⟫ - fcConjR D ψ y)
    ⟨y, hy⟩ x

private theorem fcConjE_ne_bot (hD : D.Nonempty) (y : E) : fcConjE D ψ y ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hD
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_fcConjE hx y)

private theorem coe_fcConjR (hD : D.Nonempty) {y : E} (hy : fcConjE D ψ y ≠ ⊤) :
    ((fcConjR D ψ y : ℝ) : EReal) = fcConjE D ψ y :=
  EReal.coe_toReal hy (fcConjE_ne_bot hD y)

private theorem le_fcConjR (hD : D.Nonempty) {x y : E} (hx : x ∈ D)
    (hy : fcConjE D ψ y ≠ ⊤) : ⟪x, y⟫ - ψ x ≤ fcConjR D ψ y := by
  have h := le_fcConjE (ψ := ψ) hx y
  rw [← coe_fcConjR hD hy, EReal.coe_le_coe_iff] at h
  exact h

private theorem fcConjE_eq_of_mem_subdiffOn {x s : E} (h : s ∈ subdiffOn D ψ x) :
    fcConjE D ψ s = ((⟪x, s⟫ - ψ x : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun z => ?_) (le_fcConjE h.1 s)
  rw [EReal.coe_le_coe_iff]
  have := h.2 z z.2
  rw [inner_sub_right, real_inner_comm (z : E) s, real_inner_comm x s] at this
  show ⟪(z : E), s⟫ - ψ z ≤ ⟪x, s⟫ - ψ x
  linarith

private theorem fcConjE_ne_top_of_mem_subdiffOn {x s : E} (h : s ∈ subdiffOn D ψ x) :
    fcConjE D ψ s ≠ ⊤ := by
  rw [fcConjE_eq_of_mem_subdiffOn h]; exact EReal.coe_ne_top _

private theorem fcConjR_eq_of_mem_subdiffOn {x s : E} (h : s ∈ subdiffOn D ψ x) :
    fcConjR D ψ s = ⟪x, s⟫ - ψ x := by
  rw [fcConjR, fcConjE_eq_of_mem_subdiffOn h, EReal.toReal_coe]

private theorem fcBiconjE_ne_bot {x₀ s₀ : E} (h₀ : s₀ ∈ subdiffOn D ψ x₀) (x : E) :
    fcBiconjE D ψ x ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
    (le_fcBiconjE (fcConjE_ne_top_of_mem_subdiffOn h₀) x)

private theorem coe_fcBiconjR {x₀ s₀ : E} (h₀ : s₀ ∈ subdiffOn D ψ x₀) {x : E}
    (hx : fcBiconjE D ψ x ≠ ⊤) : ((fcBiconjR D ψ x : ℝ) : EReal) = fcBiconjE D ψ x :=
  EReal.coe_toReal hx (fcBiconjE_ne_bot h₀ x)

private theorem fcBiconjE_eq_of_mem_subdiffOn (hD : D.Nonempty) {x s : E}
    (h : s ∈ subdiffOn D ψ x) : fcBiconjE D ψ x = ((ψ x : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun y => ?_) ?_
  · rw [EReal.coe_le_coe_iff]
    have := le_fcConjR hD h.1 y.2
    linarith
  · have := le_fcBiconjE (fcConjE_ne_top_of_mem_subdiffOn h) x
    rw [fcConjR_eq_of_mem_subdiffOn h] at this
    convert this using 2
    ring

private theorem fcBiconjR_eq_of_mem_subdiffOn (hD : D.Nonempty) {x s : E}
    (h : s ∈ subdiffOn D ψ x) : fcBiconjR D ψ x = ψ x := by
  rw [fcBiconjR, fcBiconjE_eq_of_mem_subdiffOn hD h, EReal.toReal_coe]

/-- Fenchel–Young: `⟪x, y⟫ ≤ ψ**(x) + ψ*(y)` where both are finite. -/
private theorem inner_le_fcBiconjR_add_fcConjR {x₀ s₀ : E} (h₀ : s₀ ∈ subdiffOn D ψ x₀)
    {x y : E} (hx : fcBiconjE D ψ x ≠ ⊤) (hy : fcConjE D ψ y ≠ ⊤) :
    ⟪x, y⟫ ≤ fcBiconjR D ψ x + fcConjR D ψ y := by
  have h := le_fcBiconjE hy x
  rw [← coe_fcBiconjR h₀ hx, EReal.coe_le_coe_iff] at h
  linarith

variable [MeasurableSpace E] [OpensMeasurableSpace E]

private theorem measurable_fcConjE : Measurable (fcConjE D ψ) :=
  measurable_fcSupE fun _ => (continuous_const.inner continuous_id).sub continuous_const

private theorem measurable_fcBiconjE : Measurable (fcBiconjE D ψ) :=
  measurable_fcSupE fun _ => (continuous_id.inner continuous_const).sub continuous_const

end Conjugate

section Clamp

/-- The clamp `Tₙ(t) = max(min(t, n), −n)`. -/
private def fcClamp (n : ℕ) (t : ℝ) : ℝ := max (min t n) (-n)

private theorem fcClamp_le (n : ℕ) (t : ℝ) : fcClamp n t ≤ n := by
  unfold fcClamp
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  exact max_le (min_le_right _ _) (by linarith)

private theorem neg_le_fcClamp (n : ℕ) (t : ℝ) : -(n : ℝ) ≤ fcClamp n t := le_max_right _ _

private theorem fcClamp_le_self (n : ℕ) {t : ℝ} (ht : -(n : ℝ) ≤ t) : fcClamp n t ≤ t :=
  max_le (min_le_left _ _) ht

private theorem self_le_fcClamp (n : ℕ) {t : ℝ} (ht : t ≤ n) : t ≤ fcClamp n t :=
  le_max_of_le_left (le_min le_rfl ht)

private theorem fcClamp_of_lt (n : ℕ) {t : ℝ} (ht : t < -(n : ℝ)) : fcClamp n t = -n := by
  unfold fcClamp
  exact max_eq_right ((min_le_left _ _).trans ht.le)

private theorem fcClamp_of_gt (n : ℕ) {t : ℝ} (ht : (n : ℝ) < t) : fcClamp n t = n := by
  unfold fcClamp
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [min_eq_right ht.le, max_eq_left (by linarith)]

private theorem abs_fcClamp_le (n : ℕ) (t : ℝ) : |fcClamp n t| ≤ n :=
  abs_le.2 ⟨neg_le_fcClamp n t, fcClamp_le n t⟩

private theorem fcClamp_add_le {n : ℕ} {a b c : ℝ} (hc : 0 ≤ c) (h : a + b ≤ c) :
    fcClamp n a + fcClamp n b ≤ c := by
  by_cases ha : a < -(n : ℝ)
  · rw [fcClamp_of_lt n ha]; linarith [fcClamp_le n b]
  by_cases hb : b < -(n : ℝ)
  · rw [fcClamp_of_lt n hb]; linarith [fcClamp_le n a]
  push Not at ha hb
  linarith [fcClamp_le_self n ha, fcClamp_le_self n hb]

private theorem fcClamp_add_nonneg {n : ℕ} {a b : ℝ} (h : 0 ≤ a + b) :
    0 ≤ fcClamp n a + fcClamp n b := by
  by_cases ha : (n : ℝ) < a
  · rw [fcClamp_of_gt n ha]; linarith [neg_le_fcClamp n b]
  by_cases hb : (n : ℝ) < b
  · rw [fcClamp_of_gt n hb]; linarith [neg_le_fcClamp n a]
  push Not at ha hb
  linarith [self_le_fcClamp n ha, self_le_fcClamp n hb]

private theorem fcClamp_eventually_eq (t : ℝ) : ∀ᶠ n : ℕ in atTop, fcClamp n t = t := by
  obtain ⟨N, hN⟩ := exists_nat_ge |t|
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : |t| ≤ n := hN.trans (by exact_mod_cast hn)
  rw [abs_le] at h
  exact le_antisymm (fcClamp_le_self n h.1) (self_le_fcClamp n h.2)

private theorem measurable_fcClamp (n : ℕ) : Measurable (fcClamp n) := by
  unfold fcClamp; fun_prop

end Clamp

section Converse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
variable {P Q : Measure E} {π : Measure (E × E)}

omit [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
private theorem lintegral_ofReal_cost (π : Measure (E × E)) :
    ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π = quadPlanCost π := by
  rw [quadPlanCost]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [InnerProductSpace ℝ E] in
private theorem integrable_cost (hfin : quadPlanCost π ≠ ∞) :
    Integrable (fun z : E × E => ‖z.1 - z.2‖ ^ 2) π := by
  have h := integrable_toReal_of_lintegral_ne_top (μ := π)
    (f := fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2))
    (by fun_prop) (by rw [lintegral_ofReal_cost]; exact hfin)
  refine h.congr (Eventually.of_forall fun z => ?_)
  exact ENNReal.toReal_ofReal (by positivity)

omit [InnerProductSpace ℝ E] in
private theorem ofReal_integral_cost (hfin : quadPlanCost π ≠ ∞) :
    ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) = quadPlanCost π := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_cost hfin)
    (Eventually.of_forall fun z => by positivity), lintegral_ofReal_cost]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
private theorem isProbabilityMeasure_snd_of_isCoupling [IsProbabilityMeasure P]
    (hπ : IsCoupling π P Q) : IsProbabilityMeasure Q := by
  have := hπ.isProbabilityMeasure_of_fst
  rw [← hπ.map_snd]
  infer_instance

variable (E) in
/-- A **bounded dual pair for the quadratic cost**: bounded measurable real functions `u`, `v`
on `E` with `u x + v y ≤ ‖x − y‖²` for all `x, y`. -/
def IsBoundedQuadCostPair (u v : E → ℝ) : Prop :=
  Measurable u ∧ Measurable v ∧ (∃ C, ∀ x, |u x| ≤ C) ∧ (∃ C, ∀ y, |v y| ≤ C) ∧
    ∀ x y, u x + v y ≤ ‖x - y‖ ^ 2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
private theorem integrable_of_bounded {μ : Measure E} [IsFiniteMeasure μ] {u : E → ℝ}
    (hu : Measurable u) (hC : ∃ C, ∀ x, |u x| ≤ C) : Integrable u μ := by
  obtain ⟨C, hC⟩ := hC
  exact Integrable.of_bound hu.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

omit [InnerProductSpace ℝ E] in
/-- **Weak duality for bounded pairs**: for a bounded dual pair `(u, v)` and every coupling `π`
of probability measures `P` and `Q`, `∫ u dP + ∫ v dQ ≤ ∫ ‖x − y‖² dπ`. -/
theorem IsBoundedQuadCostPair.ofReal_le_quadPlanCost [IsProbabilityMeasure P] {u v : E → ℝ}
    (h : IsBoundedQuadCostPair E u v) (hπ : IsCoupling π P Q) :
    ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q) ≤ quadPlanCost π := by
  have := hπ.isProbabilityMeasure_of_fst
  have := isProbabilityMeasure_snd_of_isCoupling hπ
  obtain ⟨hum, hvm, hub, hvb, hle⟩ := h
  have h1 := hπ.integral_fst (integrable_of_bounded (μ := P) hum hub)
  have h2 := hπ.integral_snd (integrable_of_bounded (μ := Q) hvm hvb)
  rw [← h1.2, ← h2.2, ← integral_add h1.1 h2.1]
  by_cases htop : quadPlanCost π = ∞
  · rw [htop]; exact le_top
  rw [← ofReal_integral_cost htop]
  exact ENNReal.ofReal_le_ofReal
    (integral_mono (h1.1.add h2.1) (integrable_cost htop) fun z => hle z.1 z.2)

omit [InnerProductSpace ℝ E] in
/-- Weak duality, supremum form: `sup (∫ u dP + ∫ v dQ) ≤ W₂²(P, Q)` over bounded pairs. -/
theorem iSup_isBoundedQuadCostPair_le_quadTransportCost [IsProbabilityMeasure P] :
    (⨆ (u : E → ℝ) (v : E → ℝ) (_ : IsBoundedQuadCostPair E u v),
      ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q)) ≤ quadTransportCost P Q :=
  iSup₂_le fun _ _ => iSup_le fun h => le_iInf₂ fun _ hπ => h.ofReal_le_quadPlanCost hπ

omit [SecondCountableTopology E] in
/-- **Potentials from a subdifferential, without moments.** Let `π` be a coupling of a
probability measure `P` and `Q`, concentrated on the graph `{(x, y) | y ∈ ∂ψ(x)}` of the
subdifferential of the function equal to `ψ` on `D` and `+∞` off `D` (no convexity assumed).
Then there are measurable real functions `u`, `v` and measurable sets `SP`, `SQ` of full `P`-
and `Q`-measure with `u x + v y ≤ ‖x − y‖²` for `x ∈ SP`, `y ∈ SQ`, and `π`-almost surely
`(x, y) ∈ SP × SQ` and `u x + v y = ‖x − y‖²`: `u = ‖·‖² − 2ψ**`, `v = ‖·‖² − 2ψ*`. -/
theorem exists_quadCostPotentials_of_ae_mem_subdiffOn [IsProbabilityMeasure P]
    (hπ : IsCoupling π P Q) {D : Set E} {ψ : E → ℝ}
    (hsub : ∀ᵐ z ∂π, z.2 ∈ subdiffOn D ψ z.1) :
    ∃ (u v : E → ℝ) (SP SQ : Set E), Measurable u ∧ Measurable v ∧ MeasurableSet SP ∧
      MeasurableSet SQ ∧ P SPᶜ = 0 ∧ Q SQᶜ = 0 ∧
      (∀ x ∈ SP, ∀ y ∈ SQ, u x + v y ≤ ‖x - y‖ ^ 2) ∧
      ∀ᵐ z ∂π, z.1 ∈ SP ∧ z.2 ∈ SQ ∧ u z.1 + v z.2 = ‖z.1 - z.2‖ ^ 2 := by
  have := hπ.isProbabilityMeasure_of_fst
  obtain ⟨z₀, hz₀⟩ : ∃ z : E × E, z.2 ∈ subdiffOn D ψ z.1 := by
    have : (ae π).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero π)
    exact hsub.exists
  have hD : D.Nonempty := ⟨_, hz₀.1⟩
  set a := fcBiconjR D ψ with ha_def
  set b := fcConjR D ψ with hb_def
  set SP : Set E := {x | fcBiconjE D ψ x ≠ ⊤} with hSP
  set SQ : Set E := {y | fcConjE D ψ y ≠ ⊤} with hSQ
  have hSPm : MeasurableSet SP :=
    ((measurableSet_singleton ⊤).preimage measurable_fcBiconjE).compl
  have hSQm : MeasurableSet SQ :=
    ((measurableSet_singleton ⊤).preimage measurable_fcConjE).compl
  have hae : ∀ᵐ z ∂π, z.1 ∈ SP ∧ z.2 ∈ SQ ∧ a z.1 + b z.2 = ⟪z.1, z.2⟫ := by
    filter_upwards [hsub] with z hz
    refine ⟨?_, fcConjE_ne_top_of_mem_subdiffOn hz, ?_⟩
    · show fcBiconjE D ψ z.1 ≠ ⊤
      rw [fcBiconjE_eq_of_mem_subdiffOn hD hz]; exact EReal.coe_ne_top _
    · rw [ha_def, hb_def, fcBiconjR_eq_of_mem_subdiffOn hD hz,
        fcConjR_eq_of_mem_subdiffOn hz]
      ring
  have hPSP : P SPᶜ = 0 := by
    rw [← hπ.map_fst, Measure.map_apply measurable_fst hSPm.compl]
    exact ae_iff.1 (hae.mono fun z hz => hz.1)
  have hQSQ : Q SQᶜ = 0 := by
    rw [← hπ.map_snd, Measure.map_apply measurable_snd hSQm.compl]
    exact ae_iff.1 (hae.mono fun z hz => hz.2.1)
  have ham : Measurable a := measurable_fcBiconjE.ereal_toReal
  have hbm : Measurable b := measurable_fcConjE.ereal_toReal
  have hcost : ∀ x y : E, ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ := fun x y => by
    rw [norm_sub_sq_real]; ring
  refine ⟨fun x => ‖x‖ ^ 2 - 2 * a x, fun y => ‖y‖ ^ 2 - 2 * b y, SP, SQ,
    (continuous_norm.pow 2).measurable.sub (ham.const_mul 2),
    (continuous_norm.pow 2).measurable.sub (hbm.const_mul 2), hSPm, hSQm, hPSP, hQSQ,
    fun x hx y hy => ?_, hae.mono fun z hz => ⟨hz.1, hz.2.1, ?_⟩⟩
  · have := inner_le_fcBiconjR_add_fcConjR hz₀ hx hy
    rw [hcost]; linarith
  · rw [hcost, ← hz.2.2]; ring

/-- **Bounded dual pairs approximating the cost of a plan carried by a subdifferential.** Let
`π` be a coupling of a probability measure `P` and `Q` with `∫ ‖x − y‖² dπ < ∞`, concentrated
on the graph of the subdifferential of the function equal to `ψ` on `D` and `+∞` off `D`. Then
there are bounded dual pairs `(uₙ, vₙ)` with `∫ uₙ dP + ∫ vₙ dQ → ∫ ‖x − y‖² dπ`. No moment
assumption is made. -/
theorem exists_isBoundedQuadCostPair_tendsto_of_ae_mem_subdiffOn [IsProbabilityMeasure P]
    (hπ : IsCoupling π P Q) (hfin : quadPlanCost π ≠ ∞) {D : Set E} {ψ : E → ℝ}
    (hsub : ∀ᵐ z ∂π, z.2 ∈ subdiffOn D ψ z.1) :
    ∃ u v : ℕ → E → ℝ, (∀ n, IsBoundedQuadCostPair E (u n) (v n)) ∧
      Tendsto (fun n => ∫ x, u n x ∂P + ∫ y, v n y ∂Q) atTop
        (𝓝 (quadPlanCost π).toReal) := by
  classical
  have := hπ.isProbabilityMeasure_of_fst
  have := isProbabilityMeasure_snd_of_isCoupling hπ
  obtain ⟨u, v, SP, SQ, hum, hvm, hSPm, hSQm, -, -, hle, hae⟩ :=
    exists_quadCostPotentials_of_ae_mem_subdiffOn hπ hsub
  set un : ℕ → E → ℝ := fun n x => if x ∈ SP then fcClamp n (u x) else -n with hun
  set vn : ℕ → E → ℝ := fun n y => if y ∈ SQ then fcClamp n (v y) else -n with hvn
  have hunm : ∀ n, Measurable (un n) := fun n =>
    Measurable.ite hSPm ((measurable_fcClamp n).comp hum) measurable_const
  have hvnm : ∀ n, Measurable (vn n) := fun n =>
    Measurable.ite hSQm ((measurable_fcClamp n).comp hvm) measurable_const
  have hunb : ∀ n x, |un n x| ≤ n := fun n x => by
    simp only [hun]
    split_ifs
    · exact abs_fcClamp_le n _
    · rw [abs_neg, abs_of_nonneg n.cast_nonneg]
  have hvnb : ∀ n y, |vn n y| ≤ n := fun n y => by
    simp only [hvn]
    split_ifs
    · exact abs_fcClamp_le n _
    · rw [abs_neg, abs_of_nonneg n.cast_nonneg]
  have hpair : ∀ n, IsBoundedQuadCostPair E (un n) (vn n) := by
    intro n
    refine ⟨hunm n, hvnm n, ⟨n, hunb n⟩, ⟨n, hvnb n⟩, fun x y => ?_⟩
    have hc : (0 : ℝ) ≤ ‖x - y‖ ^ 2 := by positivity
    simp only [hun, hvn]
    split_ifs with hx hy hy
    · exact fcClamp_add_le hc (hle x hx y hy)
    · linarith [fcClamp_le n (u x)]
    · linarith [fcClamp_le n (v y)]
    · have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
  refine ⟨un, vn, hpair, ?_⟩
  have hint : ∀ n, Integrable (fun z : E × E => un n z.1 + vn n z.2) π ∧
      ∫ z, un n z.1 + vn n z.2 ∂π = ∫ x, un n x ∂P + ∫ y, vn n y ∂Q := by
    intro n
    have h1 := hπ.integral_fst (integrable_of_bounded (μ := P) (hunm n) ⟨n, hunb n⟩)
    have h2 := hπ.integral_snd (integrable_of_bounded (μ := Q) (hvnm n) ⟨n, hvnb n⟩)
    exact ⟨h1.1.add h2.1, by rw [integral_add h1.1 h2.1, h1.2, h2.2]⟩
  have hlim : Tendsto (fun n => ∫ z, un n z.1 + vn n z.2 ∂π) atTop
      (𝓝 (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖z.1 - z.2‖ ^ 2)
      (fun n => (hint n).1.aestronglyMeasurable) (integrable_cost hfin) (fun n => ?_) ?_
    · filter_upwards [hae] with z hz
      have hnn : 0 ≤ u z.1 + v z.2 := by rw [hz.2.2]; positivity
      simp only [hun, hvn, hz.1, hz.2.1, ↓reduceIte]
      rw [Real.norm_eq_abs, abs_of_nonneg (fcClamp_add_nonneg hnn)]
      exact fcClamp_add_le (by positivity) hz.2.2.le
    · filter_upwards [hae] with z hz
      simp only [hun, hvn, hz.1, hz.2.1, ↓reduceIte]
      rw [← hz.2.2]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [fcClamp_eventually_eq (u z.1), fcClamp_eventually_eq (v z.2)] with n h1 h2
      rw [h1, h2]
  have e : (quadPlanCost π).toReal = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
    rw [← ofReal_integral_cost hfin, ENNReal.toReal_ofReal (integral_nonneg fun z => by
      positivity)]
  rw [e]
  exact hlim.congr fun n => (hint n).2

/-- **The converse of Brenier's theorem under finite transport cost.** Let `π` be a coupling of
a probability measure `P` and `Q` with `∫ ‖x − y‖² dπ < ∞`, concentrated on the graph of the
subdifferential of the function equal to `ψ` on `D` and `+∞` off `D`. Then `π` is an optimal
plan for the quadratic cost. No moment assumption is made on `P` or `Q`. -/
theorem isQuadOptimalPlan_of_ae_mem_subdiffOn_of_ne_top [IsProbabilityMeasure P]
    (hπ : IsCoupling π P Q) (hfin : quadPlanCost π ≠ ∞) {D : Set E} {ψ : E → ℝ}
    (hsub : ∀ᵐ z ∂π, z.2 ∈ subdiffOn D ψ z.1) : IsQuadOptimalPlan π P Q := by
  obtain ⟨u, v, hpair, hlim⟩ := exists_isBoundedQuadCostPair_tendsto_of_ae_mem_subdiffOn hπ hfin
    hsub
  refine ⟨hπ, le_antisymm (le_iInf₂ fun π' hπ' => ?_) (quadTransportCost_le hπ)⟩
  have h := (ENNReal.tendsto_ofReal hlim)
  rw [ENNReal.ofReal_toReal hfin] at h
  exact le_of_tendsto' h fun n => (hpair n).ofReal_le_quadPlanCost hπ'

/-- **Optimality of plans carried by a cyclically monotone set, under finite transport cost.**
A coupling `π` of a probability measure `P` and `Q` with `∫ ‖x − y‖² dπ < ∞`, concentrated on a
cyclically monotone set `Γ` (not necessarily measurable), is optimal for the quadratic cost. -/
theorem isQuadOptimalPlan_of_ae_mem_of_isCyclicallyMonotone_of_ne_top [IsProbabilityMeasure P]
    (hπ : IsCoupling π P Q) (hfin : quadPlanCost π ≠ ∞) {Γ : Set (E × E)}
    (hΓ : IsCyclicallyMonotone (fun x => {y | (x, y) ∈ Γ})) (hae : ∀ᵐ z ∂π, z ∈ Γ) :
    IsQuadOptimalPlan π P Q := by
  have := hπ.isProbabilityMeasure_of_fst
  have hne : Γ.Nonempty := by
    have : (ae π).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero π)
    exact hae.exists
  obtain ⟨D, ψ, -, hsub⟩ := exists_isProperLSCConvex_subset_subdiffOn hne hΓ
  exact isQuadOptimalPlan_of_ae_mem_subdiffOn_of_ne_top hπ hfin (hae.mono fun z hz => hsub z hz)

end Converse

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {P Q : Measure E} {π : Measure (E × E)}

/-- **Optimal plans with finite cost are those with cyclically monotone support** (finite
dimension, no moment assumption): a coupling `π` of probability measures `P` and `Q` with
`∫ ‖x − y‖² dπ < ∞` is optimal if and only if its support is cyclically monotone. -/
theorem isQuadOptimalPlan_iff_isCyclicallyMonotone_support_of_ne_top [IsProbabilityMeasure P]
    (hπ : IsCoupling π P Q) (hfin : quadPlanCost π ≠ ∞) :
    IsQuadOptimalPlan π P Q ↔ IsCyclicallyMonotone (fun x => {y | (x, y) ∈ π.support}) := by
  have := hπ.isProbabilityMeasure_of_fst
  exact ⟨fun h => isCyclicallyMonotone_support_of_isQuadOptimalPlan h hfin, fun h =>
    isQuadOptimalPlan_of_ae_mem_of_isCyclicallyMonotone_of_ne_top hπ hfin h
      Measure.support_mem_ae⟩

/-- **Attainment in the dual problem without moments** (finite dimension): if
`W₂²(P, Q) < ∞`, some optimal plan `π` and measurable real potentials `u`, `v` have
`u x + v y ≤ ‖x − y‖²` on a product `SP × SQ` of sets of full `P`- and `Q`-measure and
`u x + v y = ‖x − y‖²` for `π`-almost every `(x, y)`. The potentials need not be integrable. -/
theorem exists_quadCostPotentials_of_ne_top (P Q : Measure E) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hW : quadTransportCost P Q ≠ ∞) :
    ∃ (π : Measure (E × E)) (u v : E → ℝ) (SP SQ : Set E), IsQuadOptimalPlan π P Q ∧
      Measurable u ∧ Measurable v ∧ P SPᶜ = 0 ∧ Q SQᶜ = 0 ∧
      (∀ x ∈ SP, ∀ y ∈ SQ, u x + v y ≤ ‖x - y‖ ^ 2) ∧
      ∀ᵐ z ∂π, u z.1 + v z.2 = ‖z.1 - z.2‖ ^ 2 := by
  obtain ⟨π, hπ⟩ := exists_isQuadOptimalPlan P Q
  obtain ⟨D, ψ, -, hsub⟩ := exists_isProperLSCConvex_ae_mem_subdiffOn hπ (by rw [hπ.2]; exact hW)
  obtain ⟨u, v, SP, SQ, hum, hvm, -, -, hP, hQ, hle, hae⟩ :=
    exists_quadCostPotentials_of_ae_mem_subdiffOn hπ.1 hsub
  exact ⟨π, u, v, SP, SQ, hπ, hum, hvm, hP, hQ, hle, hae.mono fun z hz => hz.2.2⟩

/-- **Kantorovich duality without moment assumptions** (finite dimension): if
`W₂²(P, Q) < ∞`, then `W₂²(P, Q) = sup (∫ u dP + ∫ v dQ)` over bounded measurable `u`, `v` with
`u x + v y ≤ ‖x − y‖²` for all `x, y`. -/
theorem quadTransportCost_eq_iSup_isBoundedQuadCostPair (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hW : quadTransportCost P Q ≠ ∞) :
    quadTransportCost P Q = ⨆ (u : E → ℝ) (v : E → ℝ) (_ : IsBoundedQuadCostPair E u v),
      ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q) := by
  refine le_antisymm ?_ iSup_isBoundedQuadCostPair_le_quadTransportCost
  obtain ⟨π, hπ⟩ := exists_isQuadOptimalPlan P Q
  have hfin : quadPlanCost (π : Measure (E × E)) ≠ ∞ := by rw [hπ.2]; exact hW
  obtain ⟨D, ψ, -, hsub⟩ := exists_isProperLSCConvex_ae_mem_subdiffOn hπ hfin
  obtain ⟨u, v, hpair, hlim⟩ :=
    exists_isBoundedQuadCostPair_tendsto_of_ae_mem_subdiffOn hπ.1 hfin hsub
  have h := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_toReal hfin, hπ.2] at h
  exact le_of_tendsto' h fun n =>
    le_iSup₂_of_le (f := fun u v => ⨆ (_ : IsBoundedQuadCostPair E u v),
      ENNReal.ofReal (∫ x, u x ∂P + ∫ y, v y ∂Q)) (u n) (v n) (le_iSup_of_le (hpair n) le_rfl)

end FiniteDim

section Example

/-- A law on `ℝ` without a finite second moment: atoms `2ᵏ` of mass `2^{-(k+1)}`, `k ∈ ℕ`.
Each atom contributes `2^{-(k+1)} 2ᵏ = 1/2` to `∫ |x| dP`, so the first moment is infinite as
well (not formalized). -/
noncomputable def dyadicHeavyTailLaw : Measure ℝ :=
  Measure.sum fun k : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac ((2 : ℝ) ^ k)

instance isProbabilityMeasure_dyadicHeavyTailLaw : IsProbabilityMeasure dyadicHeavyTailLaw := by
  constructor
  rw [dyadicHeavyTailLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- `dyadicHeavyTailLaw` has no finite second moment: `∑ₖ 2^{-(k+1)} 4ᵏ = ∞`. -/
theorem not_memLp_two_dyadicHeavyTailLaw : ¬ MemLp id 2 dyadicHeavyTailLaw := by
  intro h
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  have hfin := hi.lintegral_lt_top
  have hterm : ∀ k : ℕ, (2 : ℝ≥0∞)⁻¹ ≤ ∫⁻ x, ENNReal.ofReal (‖id x‖ ^ 2) ∂
      (((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac ((2 : ℝ) ^ k)) := by
    intro k
    rw [lintegral_smul_measure, lintegral_dirac]
    have e1 : ENNReal.ofReal (‖id ((2 : ℝ) ^ k)‖ ^ 2) = (2 : ℝ≥0∞) ^ k * 2 ^ k := by
      rw [id, Real.norm_eq_abs, sq_abs, sq, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have e2 : (2 : ℝ≥0∞)⁻¹ ^ k * 2 ^ k = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    rw [e1, smul_eq_mul, pow_succ, show (2 : ℝ≥0∞)⁻¹ ^ k * 2⁻¹ * (2 ^ k * 2 ^ k) =
      2⁻¹ * ((2⁻¹ ^ k * 2 ^ k) * 2 ^ k) by ring, e2, one_mul]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)
  have htop : ∫⁻ x, ENNReal.ofReal (‖id x‖ ^ 2) ∂dyadicHeavyTailLaw = ∞ := by
    rw [dyadicHeavyTailLaw, lintegral_sum_measure]
    refine top_unique ?_
    calc (∞ : ℝ≥0∞) = ∑' _ : ℕ, (2 : ℝ≥0∞)⁻¹ :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (by simp)).symm
      _ ≤ _ := ENNReal.tsum_le_tsum hterm
  exact absurd hfin (by rw [htop]; exact lt_irrefl _)

/-- **Non-vacuity of the converse under finite transport cost, beyond finite second moments.**
Let `P` be `dyadicHeavyTailLaw` (no finite second moment; in fact the first moment is infinite
as well) and `Q` its translate by `1`. The
shift coupling `(X, X + 1)`, `X ∼ P`, is carried by the graph of the gradient `x ↦ x + 1` of the
convex function `x²/2 + x`, has cost `1`, and is optimal, so `W₂²(P, Q) = 1`. -/
theorem isQuadOptimalPlan_shift_dyadic_example :
    ¬ MemLp id 2 dyadicHeavyTailLaw ∧
      IsQuadOptimalPlan (dyadicHeavyTailLaw.map fun x => (x, x + 1)) dyadicHeavyTailLaw
        (dyadicHeavyTailLaw.map (· + 1)) ∧
      quadPlanCost (dyadicHeavyTailLaw.map fun x => (x, x + 1)) = 1 ∧
      quadTransportCost dyadicHeavyTailLaw (dyadicHeavyTailLaw.map (· + 1)) = 1 := by
  set P := dyadicHeavyTailLaw with hP
  have hf : Measurable fun x : ℝ => (x, x + 1) := by fun_prop
  have hcoup : IsCoupling (P.map fun x => (x, x + 1)) P (P.map (· + 1)) := by
    constructor
    · rw [Measure.map_map measurable_fst hf]
      exact Measure.map_id
    · rw [Measure.map_map measurable_snd hf]
      rfl
  have hcost : quadPlanCost (P.map fun x => (x, x + 1)) = 1 := by
    rw [quadPlanCost, lintegral_map (by fun_prop) hf]
    simp
  have hset : MeasurableSet {z : ℝ × ℝ | z.2 = z.1 + 1} :=
    (isClosed_eq continuous_snd (continuous_fst.add continuous_const)).measurableSet
  have hsub : ∀ᵐ z ∂(P.map fun x => (x, x + 1)),
      z.2 ∈ subdiffOn univ (fun x : ℝ => ‖x‖ ^ 2 / 2 + ⟪(1 : ℝ), x⟫) z.1 := by
    simp only [subdiffOn_univ_halfSqNorm_add_inner, mem_singleton_iff]
    exact (ae_map_iff hf.aemeasurable hset).2 (Eventually.of_forall fun x => rfl)
  have hopt := isQuadOptimalPlan_of_ae_mem_subdiffOn_of_ne_top hcoup
    (by rw [hcost]; exact ENNReal.one_ne_top) hsub
  exact ⟨not_memLp_two_dyadicHeavyTailLaw, hopt, hcost, by rw [← hopt.2, hcost]⟩

end Example

end EmpiricalProcess.DelBarrioLoubes
