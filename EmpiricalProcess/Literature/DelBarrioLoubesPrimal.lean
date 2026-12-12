/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesEfronStein
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# del Barrio and Loubes (2019), Theorem 3.1: the primal variance bound

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Theorem 3.1 (p. 938): if `Q` has a density and `P`, `Q` have finite fourth moments, then
`Var W₂²(Pₙ, Q) ≤ C(P, Q)/n` with
`C(P, Q) = 8 [E ‖X₁ − X₂‖² ‖X₁‖² + (E ‖X₁ − X₂‖⁴)^{1/2} (∫ ‖y‖⁴ dQ)^{1/2}]`,
`X₁, X₂` i.i.d. with law `P`. This file proves the bound in a pseudometric space, with
`‖·‖` replaced by the distance to a base point `o`, and **without the density assumption**.

## The transport cost

For a probability `Q` on `E` and a sample `x : ℕ → E`, a *transport plan* of size `n`
(`IsTransportPlan`) is a family `π₀, …, π_{n-1}` of measures with `πᵢ(E) = 1/n` and
`∑_{i<n} πᵢ = Q`; `πᵢ` is the part of `Q` sent to the atom `xᵢ`. The cost of the plan is
`planCost π n x = ∑_{i<n} ∫ d(xᵢ, y)² dπᵢ(y)`, and
`empiricalTransportCost Q n x = inf_π planCost π n x`.
When `Q` has a finite second moment this infimum is the quadratic transportation cost
`W₂²(Pₙ, Q)` between the empirical measure `Pₙ = n⁻¹ ∑_{i<n} δ_{xᵢ}` and `Q`: a plan defines the
coupling `∑ᵢ δ_{xᵢ} ⊗ πᵢ` with the same cost, and conversely every coupling of `Pₙ` and `Q` splits
into a plan with the same cost (the slice of the coupling over an atom of `Pₙ` of multiplicity
`k` is divided into `k` equal parts). This identification is a remark, not formalized: the file
works with `empiricalTransportCost` as defined. (If `Q` has no finite second moment the Bochner
integrals in `planCost` may be the junk value `0`, and `empiricalTransportCost` is then not
`W₂²(Pₙ, Q)`; every theorem below assumes a finite fourth moment of `Q`.)

## Main declarations

* `planCost_update_sub_le` — the primal sandwich of the proof of Theorem 3.1 (p. 939, first
  displays): changing `xᵢ` to `z` raises the cost of a fixed plan by at most
  `d(z, xᵢ) [(d(z, o) + d(xᵢ, o))/n + 2 ∫ d(y, o) dπᵢ]`.
* `sum_sq_max_update_sub_le_of` — the deterministic bound for an abstract `F` admitting
  near-optimal plans, with arbitrary replacements `zᵢ` (`transportBoundAt`); it is reused for the
  two-sample cost of Theorem 3.3.
* `sum_sq_max_update_sub_le` — the deterministic bound
  `∑_{i<n} (Zᵢ − Z)²₊ ≤ transportBound Q o n x`, where `Zᵢ` is the cost with `xᵢ` replaced by
  `x_{n+i}`. It uses near-optimal plans (no optimal plan is needed, which is why the density of
  `Q` can be dropped) and the moment bound `(∫ d(y, o) dπᵢ)⁴ ≤ n⁻³ ∫ d(y, o)⁴ dπᵢ` (p. 939).
* `measurable_empiricalTransportCost` — the cost is upper semicontinuous, hence measurable.
* `variance_empiricalTransportCost_le` — **Theorem 3.1**: for i.i.d. `X₀, X₁, …` with law `P`,
  `Var W₂²(Pₙ, Q) ≤ C(P, Q)/n` (`transportVarConst P Q o`).

## Deviations

* `ℝᵈ` with the Euclidean norm is replaced by a pseudometric space `E` (second countable, with
  opens measurable) and a base point `o`; `‖x‖` becomes `d(x, o)` and `‖x − y‖` becomes
  `d(x, y)`. The paper's identity `‖y − X₁'‖² − ‖y − X₁‖² = ⟨X₁ − X₁', …⟩` is replaced by the
  metric inequality `d(b, y)² − d(a, y)² ≤ d(b, a)(d(b, o) + d(a, o) + 2 d(y, o))`; after the
  paper's own estimate `‖∫ y dQ‖ ≤ ∫ ‖y‖ dQ` the constants coincide.
* `Q` need not have a density (the paper uses it for the existence of an optimal map; an
  `ε`-optimal plan suffices).
* The paper's exchangeability step `E ∫_{C₁} ‖y‖⁴ dQ = n⁻¹ ∫ ‖y‖⁴ dQ` is replaced by the
  Cauchy–Schwarz inequality over `i` for one plan, `∑ᵢ dᵢ² bᵢ^{1/2} ≤ (∑ᵢ dᵢ⁴)^{1/2}
  (∑ᵢ bᵢ)^{1/2}` with `∑ᵢ bᵢ = ∫ d(y, o)⁴ dQ`, followed by Jensen's inequality; this gives the
  same constant and needs no measurable selection of plans.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

/-! ### Two real inequalities -/

section Real

variable {α : Type*} [MeasurableSpace α]

/-- Cauchy–Schwarz against the constant `1`: `(∫ f dν)² ≤ ν(α) ∫ f² dν`. -/
theorem sq_integral_le_measureReal_mul {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ}
    (hf : Integrable f ν) (hf2 : Integrable (fun y => f y ^ 2) ν) :
    (∫ y, f y ∂ν) ^ 2 ≤ ν.real Set.univ * ∫ y, f y ^ 2 ∂ν := by
  set m := ν.real Set.univ with hm_def
  set A := ∫ y, f y ∂ν with hA_def
  set B := ∫ y, f y ^ 2 ∂ν with hB_def
  have key : ∀ c : ℝ, 0 ≤ B - 2 * c * A + c ^ 2 * m := by
    intro c
    have h0 : 0 ≤ ∫ y, (f y - c) ^ 2 ∂ν := integral_nonneg fun y => sq_nonneg _
    have hexp : ∫ y, (f y - c) ^ 2 ∂ν = B - 2 * c * A + c ^ 2 * m := by
      have : ∀ y, (f y - c) ^ 2 = (f y ^ 2 - 2 * c * f y) + c ^ 2 := fun y => by ring
      simp_rw [this]
      rw [integral_add (f := fun y => f y ^ 2 - 2 * c * f y) (g := fun _ => c ^ 2)
          (hf2.sub (hf.const_mul _)) (integrable_const _),
        integral_sub (f := fun y => f y ^ 2) (g := fun y => 2 * c * f y) hf2 (hf.const_mul _),
        integral_const_mul, integral_const, smul_eq_mul]
      ring
    linarith
  rcases (measureReal_nonneg : 0 ≤ m).eq_or_lt with hm | hm
  · have hν : ν = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have h0 : ν.real Set.univ = 0 := hm.symm
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top _ _)
    simp [A, B, m, hν]
  · have := key (A / m)
    have h2 : A ^ 2 / m ≤ B := by
      have : B - 2 * (A / m) * A + (A / m) ^ 2 * m = B - A ^ 2 / m := by
        field_simp
        ring
      linarith
    rw [div_le_iff₀ hm] at h2
    linarith

/-- `√u ≤ 1 + u` for `u ≥ 0`. -/
theorem sqrt_le_one_add {u : ℝ} (hu : 0 ≤ u) : Real.sqrt u ≤ 1 + u := by
  have h := Real.sq_sqrt hu
  nlinarith [sq_nonneg (Real.sqrt u - 1), Real.sqrt_nonneg u]

theorem add_pow_four_le {A B : ℝ} : (A + B) ^ 4 ≤ 8 * (A ^ 4 + B ^ 4) := by
  nlinarith [sq_nonneg (A - B), sq_nonneg (A + B), sq_nonneg (A ^ 2 - B ^ 2),
    sq_nonneg ((A - B) ^ 2), mul_self_nonneg (A * B), sq_nonneg (A * B - A ^ 2),
    sq_nonneg (A * B - B ^ 2)]

end Real

/-! ### Transport plans and the empirical transport cost -/

section Cost

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- A transport plan of size `n` for `Q`: measures `π₀, …, π_{n-1}` with `πᵢ(E) = 1/n` and
`∑_{i<n} πᵢ = Q` (the part of `Q` sent to the `i`-th atom of the empirical measure). The values
`π i` for `i ≥ n` are irrelevant. -/
structure IsTransportPlan (Q : Measure E) (n : ℕ) (π : ℕ → Measure E) : Prop where
  mass : ∀ i < n, π i Set.univ = (n : ℝ≥0∞)⁻¹
  sum : ∑ i ∈ range n, π i = Q

/-- The cost `∑_{i<n} ∫ d(xᵢ, y)² dπᵢ(y)` of a plan. -/
noncomputable def planCost (π : ℕ → Measure E) (n : ℕ) (x : ℕ → E) : ℝ :=
  ∑ i ∈ range n, ∫ y, dist (x i) y ^ 2 ∂(π i)

/-- The empirical quadratic transport cost `inf_π planCost π n x` over the transport plans of
size `n` for `Q`; for `Q` with a finite second moment it is `W₂²(Pₙ, Q)` (unformalized; see the
module docstring), `Pₙ` the empirical measure of `x₀, …, x_{n-1}`. -/
noncomputable def empiricalTransportCost (Q : Measure E) (n : ℕ) (x : ℕ → E) : ℝ :=
  ⨅ π : {π : ℕ → Measure E // IsTransportPlan Q n π}, planCost π.1 n x

theorem planCost_nonneg (π : ℕ → Measure E) (n : ℕ) (x : ℕ → E) : 0 ≤ planCost π n x :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem bddBelow_planCost (Q : Measure E) (n : ℕ) (x : ℕ → E) :
    BddBelow (Set.range fun π : {π : ℕ → Measure E // IsTransportPlan Q n π} =>
      planCost π.1 n x) :=
  ⟨0, by rintro _ ⟨π, rfl⟩; exact planCost_nonneg _ _ _⟩

theorem empiricalTransportCost_nonneg (Q : Measure E) (n : ℕ) (x : ℕ → E) :
    0 ≤ empiricalTransportCost Q n x := by
  rcases isEmpty_or_nonempty {π : ℕ → Measure E // IsTransportPlan Q n π} with h | h
  · simp [empiricalTransportCost]
  · exact le_ciInf fun π => planCost_nonneg _ _ _

theorem empiricalTransportCost_le_planCost {Q : Measure E} {n : ℕ} {π : ℕ → Measure E}
    (hπ : IsTransportPlan Q n π) (x : ℕ → E) :
    empiricalTransportCost Q n x ≤ planCost π n x :=
  ciInf_le (bddBelow_planCost Q n x) ⟨π, hπ⟩

omit [PseudoMetricSpace E] in
theorem IsTransportPlan.le {Q : Measure E} {n : ℕ} {π : ℕ → Measure E}
    (hπ : IsTransportPlan Q n π) {i : ℕ} (hi : i < n) : π i ≤ Q := by
  rw [← hπ.sum, Measure.le_iff']
  intro s
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  exact single_le_sum (f := fun j => π j s) (fun j _ => by positivity) (mem_range.2 hi)

omit [PseudoMetricSpace E] in
theorem IsTransportPlan.isFiniteMeasure {Q : Measure E} [IsFiniteMeasure Q] {n : ℕ}
    {π : ℕ → Measure E} (hπ : IsTransportPlan Q n π) {i : ℕ} (hi : i < n) :
    IsFiniteMeasure (π i) :=
  isFiniteMeasure_of_le Q (hπ.le hi)

omit [PseudoMetricSpace E] in
theorem IsTransportPlan.measureReal_univ {Q : Measure E} {n : ℕ} {π : ℕ → Measure E}
    (hπ : IsTransportPlan Q n π) {i : ℕ} (hi : i < n) :
    (π i).real Set.univ = (n : ℝ)⁻¹ := by
  rw [measureReal_def, hπ.mass i hi, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The plan sending the fraction `1/n` of `Q` to every atom. -/
noncomputable def uniformPlan (Q : Measure E) (n : ℕ) : ℕ → Measure E :=
  fun _ => (n : ℝ≥0∞)⁻¹ • Q

omit [PseudoMetricSpace E] in
theorem isTransportPlan_uniformPlan (Q : Measure E) [IsProbabilityMeasure Q] {n : ℕ}
    (hn : 0 < n) : IsTransportPlan Q n (uniformPlan Q n) where
  mass i _ := by simp [uniformPlan]
  sum := by
    ext s hs
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    simp only [uniformPlan, Measure.smul_apply, smul_eq_mul, sum_const, card_range,
      nsmul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n),
      one_mul]

omit [PseudoMetricSpace E] in
theorem nonempty_transportPlan (Q : Measure E) [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n) :
    Nonempty {π : ℕ → Measure E // IsTransportPlan Q n π} :=
  ⟨⟨_, isTransportPlan_uniformPlan Q hn⟩⟩

omit [PseudoMetricSpace E] [MeasurableSpace E] in
theorem sum_range_update_eq (G : ℕ → E → ℝ) {n i : ℕ} (hi : i < n) (x : ℕ → E) (z : E) :
    ∑ j ∈ range n, G j (Function.update x i z j) =
      ∑ j ∈ range n, G j (x j) - G i (x i) + G i z := by
  have hmem : i ∈ range n := mem_range.2 hi
  rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem]
  have : ∑ j ∈ (range n).erase i, G j (Function.update x i z j) =
      ∑ j ∈ (range n).erase i, G j (x j) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this, Function.update_self]
  ring

theorem planCost_update (π : ℕ → Measure E) {n i : ℕ} (hi : i < n) (x : ℕ → E) (z : E) :
    planCost π n (Function.update x i z) =
      planCost π n x - ∫ y, dist (x i) y ^ 2 ∂(π i) + ∫ y, dist z y ^ 2 ∂(π i) :=
  sum_range_update_eq (fun j a => ∫ y, dist a y ^ 2 ∂(π j)) hi x z

theorem empiricalTransportCost_dependsOn (Q : Measure E) (n : ℕ) :
    DependsOn (empiricalTransportCost Q n) (range n : Set ℕ) := by
  intro x x' hxx'
  simp only [empiricalTransportCost, planCost]
  congr 1
  funext π
  exact sum_congr rfl fun i hi => by rw [hxx' i (by simpa using hi)]

/-! ### The metric inequality and its integrated form -/

omit [MeasurableSpace E] in
/-- `d(b, y)² − d(a, y)² ≤ d(b, a) (d(b, o) + d(a, o) + 2 d(y, o))`. -/
theorem dist_sq_sub_dist_sq_le (a b y o : E) :
    dist b y ^ 2 - dist a y ^ 2 ≤ dist b a * (dist b o + dist a o + 2 * dist y o) := by
  have h1 : dist b y - dist a y ≤ dist b a := by linarith [dist_triangle b a y]
  have h2 : dist b y + dist a y ≤ dist b o + dist a o + 2 * dist y o := by
    linarith [dist_triangle_right b y o, dist_triangle_right a y o]
  have hw : 0 ≤ dist b y + dist a y := by positivity
  have hfac : dist b y ^ 2 - dist a y ^ 2 = (dist b y - dist a y) * (dist b y + dist a y) := by
    ring
  rw [hfac]
  rcases le_total (dist b y - dist a y) 0 with hu | hu
  · have : (dist b y - dist a y) * (dist b y + dist a y) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hu hw
    exact this.trans (by positivity)
  · calc (dist b y - dist a y) * (dist b y + dist a y)
        ≤ dist b a * (dist b y + dist a y) := mul_le_mul_of_nonneg_right h1 hw
      _ ≤ dist b a * (dist b o + dist a o + 2 * dist y o) :=
        mul_le_mul_of_nonneg_left h2 dist_nonneg

variable [OpensMeasurableSpace E]

theorem integrable_dist_sq {ν : Measure E} [IsFiniteMeasure ν] {o : E}
    (h2 : Integrable (fun y => dist y o ^ 2) ν) (a : E) :
    Integrable (fun y => dist a y ^ 2) ν := by
  refine ((integrable_const (2 * dist a o ^ 2)).add (h2.const_mul 2)).mono'
    ((continuous_const.dist continuous_id).measurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg dist_nonneg]
  show dist a y ^ 2 ≤ 2 * dist a o ^ 2 + 2 * dist y o ^ 2
  have := dist_triangle_right a y o
  nlinarith [dist_nonneg (x := a) (y := y), dist_nonneg (x := a) (y := o),
    dist_nonneg (x := y) (y := o), sq_nonneg (dist a o - dist y o)]

theorem integrable_dist_of_sq {ν : Measure E} [IsFiniteMeasure ν] {o : E}
    (h2 : Integrable (fun y => dist y o ^ 2) ν) : Integrable (fun y => dist y o) ν := by
  refine ((integrable_const 1).add h2).mono'
    (continuous_id.dist continuous_const).measurable.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  show dist y o ≤ 1 + dist y o ^ 2
  nlinarith [sq_nonneg (dist y o - 1)]

theorem integrable_dist_sq_of_four {ν : Measure E} [IsFiniteMeasure ν] {o : E}
    (h4 : Integrable (fun y => dist y o ^ 4) ν) : Integrable (fun y => dist y o ^ 2) ν := by
  refine ((integrable_const 1).add h4).mono'
    ((continuous_id.dist continuous_const).measurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  show dist y o ^ 2 ≤ 1 + dist y o ^ 4
  nlinarith [sq_nonneg (dist y o ^ 2 - 1)]

/-- The integrated metric inequality: for a finite measure `ν` with a finite second moment,
`∫ d(b, y)² dν − ∫ d(a, y)² dν ≤ d(b, a) ((d(b, o) + d(a, o)) ν(E) + 2 ∫ d(y, o) dν)`. -/
theorem integral_dist_sq_sub_le {ν : Measure E} [IsFiniteMeasure ν] {o : E}
    (h2 : Integrable (fun y => dist y o ^ 2) ν) (a b : E) :
    ∫ y, dist b y ^ 2 ∂ν - ∫ y, dist a y ^ 2 ∂ν ≤
      dist b a * ((dist b o + dist a o) * ν.real Set.univ + 2 * ∫ y, dist y o ∂ν) := by
  have h1 := integrable_dist_of_sq h2
  rw [← integral_sub (integrable_dist_sq h2 b) (integrable_dist_sq h2 a)]
  have hR : dist b a * ((dist b o + dist a o) * ν.real Set.univ + 2 * ∫ y, dist y o ∂ν) =
      ∫ y, dist b a * (dist b o + dist a o + 2 * dist y o) ∂ν := by
    rw [integral_const_mul, integral_add (integrable_const _) (h1.const_mul 2),
      integral_const, integral_const_mul, smul_eq_mul]
    ring
  rw [hR]
  exact integral_mono ((integrable_dist_sq h2 b).sub (integrable_dist_sq h2 a))
    (((integrable_const _).add (h1.const_mul 2)).const_mul _)
    fun y => dist_sq_sub_dist_sq_le a b y o

/-- `a ↦ ∫ d(a, y)² dν` is continuous for a finite measure with a finite second moment. -/
theorem continuous_integral_dist_sq {ν : Measure E} [IsFiniteMeasure ν] {o : E}
    (h2 : Integrable (fun y => dist y o ^ 2) ν) :
    Continuous fun a => ∫ y, dist a y ^ 2 ∂ν := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  set m := ν.real Set.univ
  set s := ∫ y, dist y o ∂ν
  refine squeeze_zero (fun a => dist_nonneg)
    (g := fun a => dist a b * ((dist a o + dist b o) * m + 2 * s)) (fun a => ?_) ?_
  · rw [Real.dist_eq, abs_sub_le_iff]
    constructor
    · exact integral_dist_sq_sub_le h2 b a
    · have := integral_dist_sq_sub_le h2 a b
      rw [dist_comm b a, add_comm (dist b o)] at this
      exact this
  · have hc : Continuous fun a => dist a b * ((dist a o + dist b o) * m + 2 * s) := by
      fun_prop
    simpa using hc.tendsto b

theorem continuous_planCost {Q : Measure E} [IsFiniteMeasure Q] {n : ℕ} {π : ℕ → Measure E}
    (hπ : IsTransportPlan Q n π) {o : E} (hQ2 : Integrable (fun y => dist y o ^ 2) Q) :
    Continuous (planCost π n) := by
  refine continuous_finsetSum _ fun i hi => ?_
  have hi' := mem_range.1 hi
  have := hπ.isFiniteMeasure hi'
  exact (continuous_integral_dist_sq (hQ2.mono_measure (hπ.le hi'))).comp (continuous_apply i)

/-- The empirical transport cost is upper semicontinuous (an infimum of continuous functions),
hence measurable. -/
theorem measurable_empiricalTransportCost [SecondCountableTopology E] {Q : Measure E}
    [IsFiniteMeasure Q] {o : E} (hQ2 : Integrable (fun y => dist y o ^ 2) Q) (n : ℕ) :
    Measurable (empiricalTransportCost Q n) := by
  rcases isEmpty_or_nonempty {π : ℕ → Measure E // IsTransportPlan Q n π} with h | h
  · have : empiricalTransportCost Q n = fun _ => 0 := by
      funext x
      simp [empiricalTransportCost]
    rw [this]
    exact measurable_const
  · refine measurable_of_Iio fun c => ?_
    have : empiricalTransportCost Q n ⁻¹' Set.Iio c =
        ⋃ π : {π : ℕ → Measure E // IsTransportPlan Q n π}, {x | planCost π.1 n x < c} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ciInf_lt_iff (bddBelow_planCost Q n x)
    rw [this]
    exact (isOpen_iUnion fun π => isOpen_lt (continuous_planCost π.2 hQ2)
      continuous_const).measurableSet

/-! ### The primal sandwich and the deterministic bound -/

/-- **The primal sandwich** (proof of Theorem 3.1, p. 939): for a plan `π` and `i < n`,
changing `xᵢ` to `z` raises the plan cost by at most
`d(z, xᵢ) [(d(z, o) + d(xᵢ, o))/n + 2 ∫ d(y, o) dπᵢ]`. -/
theorem planCost_update_sub_le {Q : Measure E} [IsFiniteMeasure Q] {n : ℕ}
    {π : ℕ → Measure E} (hπ : IsTransportPlan Q n π) {o : E}
    (hQ2 : Integrable (fun y => dist y o ^ 2) Q) {i : ℕ} (hi : i < n) (x : ℕ → E) (z : E) :
    planCost π n (Function.update x i z) - planCost π n x ≤
      dist z (x i) * ((dist z o + dist (x i) o) * (n : ℝ)⁻¹ + 2 * ∫ y, dist y o ∂(π i)) := by
  have := hπ.isFiniteMeasure hi
  have h := integral_dist_sq_sub_le (hQ2.mono_measure (hπ.le hi)) (x i) z
  rw [hπ.measureReal_univ hi] at h
  rw [planCost_update π hi]
  linarith

/-- The moment bound of p. 939: `(∫ d(y, o) dπᵢ)⁴ ≤ n⁻³ ∫ d(y, o)⁴ dπᵢ`. -/
theorem integral_dist_pow_four_le {Q : Measure E} [IsFiniteMeasure Q] {n : ℕ}
    {π : ℕ → Measure E} (hπ : IsTransportPlan Q n π) {o : E}
    (hQ4 : Integrable (fun y => dist y o ^ 4) Q) {i : ℕ} (hi : i < n) :
    (∫ y, dist y o ∂(π i)) ^ 4 ≤ ((n : ℝ)⁻¹) ^ 3 * ∫ y, dist y o ^ 4 ∂(π i) := by
  have := hπ.isFiniteMeasure hi
  have h4 := hQ4.mono_measure (hπ.le hi)
  have h2 := integrable_dist_sq_of_four h4
  have h1 := integrable_dist_of_sq h2
  have c1 := sq_integral_le_measureReal_mul h1 h2
  have c2 := sq_integral_le_measureReal_mul h2 (by simpa [← pow_mul] using h4)
  rw [hπ.measureReal_univ hi] at c1 c2
  simp only [← pow_mul] at c2
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hs : 0 ≤ ∫ y, dist y o ∂(π i) := integral_nonneg fun _ => dist_nonneg
  calc (∫ y, dist y o ∂(π i)) ^ 4 = ((∫ y, dist y o ∂(π i)) ^ 2) ^ 2 := by ring
    _ ≤ ((n : ℝ)⁻¹ * ∫ y, dist y o ^ 2 ∂(π i)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) c1 2
    _ = ((n : ℝ)⁻¹) ^ 2 * (∫ y, dist y o ^ 2 ∂(π i)) ^ 2 := by ring
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ)⁻¹ * ∫ y, dist y o ^ 4 ∂(π i)) :=
        mul_le_mul_of_nonneg_left c2 (by positivity)
    _ = _ := by ring

omit [OpensMeasurableSpace E] in
theorem sum_integral_dist_pow_four {Q : Measure E} [IsFiniteMeasure Q] {n : ℕ}
    {π : ℕ → Measure E} (hπ : IsTransportPlan Q n π) {o : E}
    (hQ4 : Integrable (fun y => dist y o ^ 4) Q) :
    ∑ i ∈ range n, ∫ y, dist y o ^ 4 ∂(π i) = ∫ y, dist y o ^ 4 ∂Q := by
  conv_rhs => rw [← hπ.sum]
  rw [integral_finsetSum_measure fun i hi => hQ4.mono_measure (hπ.le (mem_range.1 hi))]

/-- The deterministic bound of the proof of Theorem 3.1 for replacing each `xᵢ` by `zᵢ`: with
`dᵢ = d(zᵢ, xᵢ)` and `aᵢ = d(zᵢ, o) + d(xᵢ, o)`,
`transportBoundAt Q o n x z = 2 n⁻² ∑_{i<n} dᵢ² aᵢ² + 8 n^{-3/2} (∑_{i<n} dᵢ⁴)^{1/2}
(∫ d(y, o)⁴ dQ)^{1/2}`. -/
noncomputable def transportBoundAt (Q : Measure E) (o : E) (n : ℕ) (x z : ℕ → E) : ℝ :=
  2 * ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ range n,
      dist (z i) (x i) ^ 2 * (dist (z i) o + dist (x i) o) ^ 2 +
    8 * Real.sqrt (((n : ℝ)⁻¹) ^ 3) * Real.sqrt (∑ i ∈ range n, dist (z i) (x i) ^ 4) *
      Real.sqrt (∫ y, dist y o ^ 4 ∂Q)

/-- `transportBoundAt` with the replacement `zᵢ = x_{n+i}` taken from the sample itself. -/
noncomputable def transportBound (Q : Measure E) (o : E) (n : ℕ) (x : ℕ → E) : ℝ :=
  transportBoundAt Q o n x (fun i => x (n + i))

/-- For one plan, the sum of the squared sandwich bounds is at most `transportBoundAt`. -/
theorem sum_sq_sandwich_le {Q : Measure E} [IsFiniteMeasure Q] {n : ℕ}
    {π : ℕ → Measure E} (hπ : IsTransportPlan Q n π) {o : E}
    (hQ4 : Integrable (fun y => dist y o ^ 4) Q) (x z : ℕ → E) :
    ∑ i ∈ range n, (dist (z i) (x i) * ((dist (z i) o + dist (x i) o) *
      (n : ℝ)⁻¹ + 2 * ∫ y, dist y o ∂(π i))) ^ 2 ≤ transportBoundAt Q o n x z := by
  set d : ℕ → ℝ := fun i => dist (z i) (x i)
  set a : ℕ → ℝ := fun i => dist (z i) o + dist (x i) o
  set s : ℕ → ℝ := fun i => ∫ y, dist y o ∂(π i)
  set b : ℕ → ℝ := fun i => ∫ y, dist y o ^ 4 ∂(π i)
  have hb0 : ∀ i, 0 ≤ b i := fun i => integral_nonneg fun _ => by positivity
  have hn3 : (0 : ℝ) ≤ ((n : ℝ)⁻¹) ^ 3 := by positivity
  -- `sᵢ² ≤ n^{-3/2} bᵢ^{1/2}`
  have hs2 : ∀ i ∈ range n, s i ^ 2 ≤ Real.sqrt (((n : ℝ)⁻¹) ^ 3) * Real.sqrt (b i) := by
    intro i hi
    have h4 := integral_dist_pow_four_le hπ hQ4 (mem_range.1 hi)
    rw [← Real.sqrt_mul hn3, ← Real.sqrt_sq (sq_nonneg (s i))]
    exact Real.sqrt_le_sqrt (by simpa [s, b, ← pow_mul] using h4)
  -- Cauchy–Schwarz over `i`
  have hCS : ∑ i ∈ range n, d i ^ 2 * Real.sqrt (b i) ≤
      Real.sqrt (∑ i ∈ range n, d i ^ 4) * Real.sqrt (∑ i ∈ range n, b i) := by
    rw [← Real.sqrt_mul (sum_nonneg fun i _ => by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    have := sum_mul_sq_le_sq_mul_sq (range n) (fun i => d i ^ 2) (fun i => Real.sqrt (b i))
    simpa [← pow_mul, Real.sq_sqrt (hb0 _)] using this
  rw [sum_integral_dist_pow_four hπ hQ4] at hCS
  calc ∑ i ∈ range n, (d i * (a i * (n : ℝ)⁻¹ + 2 * s i)) ^ 2
      ≤ ∑ i ∈ range n, (2 * ((n : ℝ)⁻¹) ^ 2 * (d i ^ 2 * a i ^ 2) +
          8 * Real.sqrt (((n : ℝ)⁻¹) ^ 3) * (d i ^ 2 * Real.sqrt (b i))) := by
        refine sum_le_sum fun i hi => ?_
        have h := hs2 i hi
        have hd : 0 ≤ d i ^ 2 := sq_nonneg _
        nlinarith [sq_nonneg (d i * a i * (n : ℝ)⁻¹ - 2 * d i * s i),
          mul_le_mul_of_nonneg_left h hd]
    _ = 2 * ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ range n, d i ^ 2 * a i ^ 2 +
          8 * Real.sqrt (((n : ℝ)⁻¹) ^ 3) * ∑ i ∈ range n, d i ^ 2 * Real.sqrt (b i) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ transportBoundAt Q o n x z := by
        simp only [transportBoundAt]
        have : 0 ≤ 8 * Real.sqrt (((n : ℝ)⁻¹) ^ 3) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hCS this]

/-- **Deterministic bound, abstract form** (proof of Theorem 3.1, pp. 938–939). Let `F` be a
function of the sample such that for every `x` and `ε > 0` some transport plan `π` for `Q` is
`ε`-optimal at `x` (`planCost π n x < F x + ε`) and is admissible everywhere
(`F ≤ planCost π n`). Then `∑_{i<n} (F(x with xᵢ ↦ zᵢ) − F(x))²₊ ≤ transportBoundAt Q o n x z`.
Near-optimal plans suffice, so no optimal plan is needed. -/
theorem sum_sq_max_update_sub_le_of {Q : Measure E} [IsFiniteMeasure Q] {o : E}
    (hQ4 : Integrable (fun y => dist y o ^ 4) Q) {n : ℕ} {F : (ℕ → E) → ℝ}
    (hF : ∀ x, ∀ ε > 0, ∃ π : ℕ → Measure E, IsTransportPlan Q n π ∧
      planCost π n x < F x + ε ∧ ∀ x', F x' ≤ planCost π n x') (x z : ℕ → E) :
    ∑ i ∈ range n, max (F (Function.update x i (z i)) - F x) 0 ^ 2 ≤
      transportBoundAt Q o n x z := by
  have hQ2 := integrable_dist_sq_of_four hQ4
  set G := transportBoundAt Q o n x z
  set S := ∑ i ∈ range n, max (F (Function.update x i (z i)) - F x) 0 ^ 2
  -- for every `ε > 0`
  have hε : ∀ ε > 0, S ≤ G + 2 * ε * n * Real.sqrt G + n * ε ^ 2 := by
    intro ε hε
    obtain ⟨π, hπ, hlt, hle⟩ := hF x ε hε
    set B : ℕ → ℝ := fun i => dist (z i) (x i) * ((dist (z i) o + dist (x i) o) *
      (n : ℝ)⁻¹ + 2 * ∫ y, dist y o ∂(π i))
    have hB0 : ∀ i, 0 ≤ B i := fun i => mul_nonneg dist_nonneg (by
      have : 0 ≤ ∫ y, dist y o ∂(π i) := integral_nonneg fun _ => dist_nonneg
      positivity)
    have hBG : ∑ i ∈ range n, B i ^ 2 ≤ G := sum_sq_sandwich_le hπ hQ4 x z
    have hBi : ∀ i ∈ range n, B i ≤ Real.sqrt G := by
      intro i hi
      refine Real.le_sqrt_of_sq_le ?_
      exact (single_le_sum (f := fun j => B j ^ 2) (fun j _ => sq_nonneg _) hi).trans hBG
    have hmax : ∀ i ∈ range n, max (F (Function.update x i (z i)) - F x) 0 ≤ B i + ε := by
      intro i hi
      refine max_le ?_ (by linarith [hB0 i])
      have h1 := hle (Function.update x i (z i))
      have h2 := planCost_update_sub_le hπ hQ2 (mem_range.1 hi) x (z i)
      linarith
    calc S ≤ ∑ i ∈ range n, (B i + ε) ^ 2 :=
          sum_le_sum fun i hi => pow_le_pow_left₀ (le_max_right _ _) (hmax i hi) 2
      _ ≤ ∑ i ∈ range n, (B i ^ 2 + (2 * ε * Real.sqrt G + ε ^ 2)) :=
          sum_le_sum fun i hi => by nlinarith [hBi i hi, hB0 i]
      _ = ∑ i ∈ range n, B i ^ 2 + n * (2 * ε * Real.sqrt G + ε ^ 2) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      _ ≤ G + 2 * ε * n * Real.sqrt G + n * ε ^ 2 := by nlinarith [hBG]
  -- let `ε → 0`
  have hlim : Tendsto (fun ε : ℝ => G + 2 * ε * n * Real.sqrt G + n * ε ^ 2) (𝓝[>] 0)
      (𝓝 G) := by
    have hc : Continuous fun ε : ℝ => G + 2 * ε * n * Real.sqrt G + n * ε ^ 2 := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε' => hε ε hε')

/-- **Deterministic bound** (proof of Theorem 3.1, pp. 938–939): with `Zᵢ` the cost with `xᵢ`
replaced by `x_{n+i}`, `∑_{i<n} (Zᵢ − Z)²₊ ≤ transportBound Q o n x`. -/
theorem sum_sq_max_update_sub_le {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    (hQ4 : Integrable (fun y => dist y o ^ 4) Q) {n : ℕ} (hn : 0 < n) (x : ℕ → E) :
    ∑ i ∈ range n, max (empiricalTransportCost Q n (Function.update x i (x (n + i))) -
      empiricalTransportCost Q n x) 0 ^ 2 ≤ transportBound Q o n x := by
  have := nonempty_transportPlan Q hn
  refine sum_sq_max_update_sub_le_of hQ4 (fun x ε hε => ?_) x (fun i => x (n + i))
  obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right
    (empiricalTransportCost Q n x) hε)
  exact ⟨π, hπ, hlt, fun x' => empiricalTransportCost_le_planCost hπ x'⟩

/-- The cost is at most that of the uniform plan:
`Z ≤ n⁻¹ ∑_{i<n} (2 d(xᵢ, o)² + 2 ∫ d(y, o)² dQ)`. -/
theorem empiricalTransportCost_le {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    (hQ2 : Integrable (fun y => dist y o ^ 2) Q) {n : ℕ} (hn : 0 < n) (x : ℕ → E) :
    empiricalTransportCost Q n x ≤
      ∑ i ∈ range n, (n : ℝ)⁻¹ * (2 * dist (x i) o ^ 2 + 2 * ∫ y, dist y o ^ 2 ∂Q) := by
  refine (empiricalTransportCost_le_planCost (isTransportPlan_uniformPlan Q hn) x).trans ?_
  refine sum_le_sum fun i _ => ?_
  simp only [uniformPlan, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hb : ∀ y, dist (x i) y ^ 2 ≤ 2 * dist (x i) o ^ 2 + 2 * dist y o ^ 2 := fun y => by
    have := dist_triangle_right (x i) y o
    nlinarith [dist_nonneg (x := x i) (y := y), dist_nonneg (x := x i) (y := o),
      dist_nonneg (x := y) (y := o), sq_nonneg (dist (x i) o - dist y o)]
  calc ∫ y, dist (x i) y ^ 2 ∂Q ≤ ∫ y, (2 * dist (x i) o ^ 2 + 2 * dist y o ^ 2) ∂Q :=
        integral_mono (integrable_dist_sq hQ2 _) ((integrable_const _).add (hQ2.const_mul 2)) hb
    _ = _ := by
        rw [integral_add (integrable_const _) (hQ2.const_mul 2), integral_const_mul]
        simp [integral_const_mul]

end Cost

/-! ### Theorem 3.1 -/

section Probability

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E]

/-- The constant of Theorem 3.1 (p. 938):
`C(P, Q) = 8 [E d(X₁, X₂)² d(X₁, o)² + (E d(X₁, X₂)⁴)^{1/2} (∫ d(y, o)⁴ dQ)^{1/2}]`,
`X₁, X₂` i.i.d. with law `P` (in the paper `d(x, y) = ‖x − y‖`, `o = 0`). -/
noncomputable def transportVarConst (P Q : Measure E) (o : E) : ℝ :=
  8 * (∫ p, dist p.1 p.2 ^ 2 * dist p.1 o ^ 2 ∂(P.prod P) +
    Real.sqrt (∫ p, dist p.1 p.2 ^ 4 ∂(P.prod P)) * Real.sqrt (∫ y, dist y o ^ 4 ∂Q))

theorem measurable_transportBound (Q : Measure E) (o : E) (n : ℕ) :
    Measurable (transportBound Q o n) := by
  have hd : ∀ i j, Measurable fun x : ℕ → E => dist (x i) (x j) := fun i j =>
    (measurable_pi_apply i).dist (measurable_pi_apply j)
  have ho : ∀ i, Measurable fun x : ℕ → E => dist (x i) o := fun i =>
    (measurable_pi_apply i).dist measurable_const
  refine Measurable.add ?_ ?_
  · exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      ((hd _ _).pow_const 2).mul (((ho _).add (ho _)).pow_const 2))
  · exact (measurable_const.mul
      (Finset.measurable_sum _ fun i _ => (hd _ _).pow_const 4).sqrt).mul measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → E}

omit [PseudoMetricSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] in
theorem integral_pair_eq (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {j k : ℕ} (hjk : j ≠ k) {h : E × E → ℝ}
    (hh : Measurable h) :
    ∫ ω, h (X j ω, X k ω) ∂μ = ∫ p, h p ∂((μ.map (X 0)).prod (μ.map (X 0))) := by
  have e := integral_map (μ := μ) ((hXm j).prodMk (hXm k)).aemeasurable
    (f := h) hh.aestronglyMeasurable
  rw [← e, (hX.indepFun hjk).map_prod_eq_prod_map_map (hXm j).aemeasurable
    (hXm k).aemeasurable, (hident j).map_eq, (hident k).map_eq]

omit [IsProbabilityMeasure μ] in
theorem integrable_dist_pow_four_of_identDistrib (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {o : E} (hP4 : Integrable (fun ω => dist (X 0 ω) o ^ 4) μ) (i : ℕ) :
    Integrable (fun ω => dist (X i ω) o ^ 4) μ :=
  ((hident i).comp ((measurable_id.dist measurable_const).pow_const 4 :
    Measurable fun y : E => dist y o ^ 4)).integrable_iff.2 hP4

omit [IsProbabilityMeasure μ] in
/-- A nonnegative measurable function bounded by `(d(Xⱼ, o) + d(Xₖ, o))⁴` is integrable. -/
theorem integrable_of_le_add_pow_four (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {o : E}
    (hP4 : Integrable (fun ω => dist (X 0 ω) o ^ 4) μ) {g : Ω → ℝ}
    (hg : AEStronglyMeasurable g μ) (j k : ℕ) (hg0 : ∀ ω, 0 ≤ g ω)
    (hgle : ∀ ω, g ω ≤ (dist (X j ω) o + dist (X k ω) o) ^ 4) : Integrable g μ := by
  refine (((integrable_dist_pow_four_of_identDistrib hident hP4 j).add
    (integrable_dist_pow_four_of_identDistrib hident hP4 k)).const_mul 8).mono' hg
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg0 ω)]
  exact (hgle ω).trans add_pow_four_le

omit [IsProbabilityMeasure μ] in
theorem integrable_dist_pow_four_copy (hXm : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {o : E}
    (hP4 : Integrable (fun ω => dist (X 0 ω) o ^ 4) μ) (n i : ℕ) :
    Integrable (fun ω => dist (X (n + i) ω) (X i ω) ^ 4) μ :=
  integrable_of_le_add_pow_four hident hP4
    (((hXm _).dist (hXm _)).pow_const 4).aestronglyMeasurable (o := o)
    (n + i) i (fun ω => by positivity) fun ω =>
      pow_le_pow_left₀ dist_nonneg (dist_triangle_right _ _ _) 4

omit [IsProbabilityMeasure μ] in
/-- `d(X_{n+i}, Xᵢ)² d(Xⱼ, o)²` is integrable for `j ∈ {i, n + i}`. -/
theorem integrable_dist_sq_mul_dist_sq (hXm : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {o : E}
    (hP4 : Integrable (fun ω => dist (X 0 ω) o ^ 4) μ) (n i : ℕ) {j : ℕ}
    (hj : j = i ∨ j = n + i) :
    Integrable (fun ω => dist (X (n + i) ω) (X i ω) ^ 2 * dist (X j ω) o ^ 2) μ := by
  refine integrable_of_le_add_pow_four hident hP4
    ((((hXm _).dist (hXm _)).pow_const 2).mul
      (((hXm _).dist measurable_const).pow_const 2)).aestronglyMeasurable
    (n + i) i (fun ω => by positivity) fun ω => ?_
  have h1 := pow_le_pow_left₀ dist_nonneg (dist_triangle_right (X (n + i) ω) (X i ω) o) 2
  have h2 : dist (X j ω) o ^ 2 ≤ (dist (X (n + i) ω) o + dist (X i ω) o) ^ 2 := by
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    rcases hj with h | h <;> rw [h] <;>
      linarith [dist_nonneg (x := X (n + i) ω) (y := o), dist_nonneg (x := X i ω) (y := o)]
  calc _ ≤ (dist (X (n + i) ω) o + dist (X i ω) o) ^ 2 *
        (dist (X (n + i) ω) o + dist (X i ω) o) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

omit [IsProbabilityMeasure μ] in
theorem integrable_dist_sq_mul_add_sq (hXm : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {o : E}
    (hP4 : Integrable (fun ω => dist (X 0 ω) o ^ 4) μ) (n i : ℕ) :
    Integrable (fun ω => dist (X (n + i) ω) (X i ω) ^ 2 *
      (dist (X (n + i) ω) o + dist (X i ω) o) ^ 2) μ :=
  integrable_of_le_add_pow_four hident hP4
    ((((hXm _).dist (hXm _)).pow_const 2).mul ((((hXm _).dist measurable_const).add
      ((hXm _).dist measurable_const)).pow_const 2)).aestronglyMeasurable
    (n + i) i (fun ω => by positivity) fun ω => by
      have := pow_le_pow_left₀ dist_nonneg (dist_triangle_right (X (n + i) ω) (X i ω) o) 2
      calc _ ≤ (dist (X (n + i) ω) o + dist (X i ω) o) ^ 2 *
            (dist (X (n + i) ω) o + dist (X i ω) o) ^ 2 :=
            mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = _ := by ring

theorem integrable_sqrt_sum_dist_pow_four (hXm : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {o : E}
    (hP4 : Integrable (fun ω => dist (X 0 ω) o ^ 4) μ) (n : ℕ) :
    Integrable (fun ω => Real.sqrt (∑ i ∈ range n, dist (X (n + i) ω) (X i ω) ^ 4)) μ := by
  have hS : Integrable (fun ω => ∑ i ∈ range n, dist (X (n + i) ω) (X i ω) ^ 4) μ :=
    integrable_finsetSum _ fun i _ => integrable_dist_pow_four_copy hXm hident hP4 n i
  refine ((integrable_const 1).add hS).mono'
    (Finset.measurable_sum _ fun i _ =>
      ((hXm _).dist (hXm _)).pow_const 4).sqrt.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_le_one_add (sum_nonneg fun i _ => by positivity)

theorem integrable_transportBound (hXm : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (Q : Measure E) {o : E}
    (hP4 : Integrable (fun ω => dist (X 0 ω) o ^ 4) μ) (n : ℕ) :
    Integrable (fun ω => transportBound Q o n (fun k => X k ω)) μ := by
  simp only [transportBound, transportBoundAt]
  exact ((integrable_finsetSum _ fun i _ =>
    integrable_dist_sq_mul_add_sq hXm hident hP4 n i).const_mul _).add
    (((integrable_sqrt_sum_dist_pow_four hXm hident hP4 n).const_mul _).mul_const _)

/-- **Theorem 3.1**, intermediate form: `Var Z ≤ E transportBound`, for `Z` the empirical
transport cost of i.i.d. `X₀, …, X_{n-1}`. -/
theorem variance_empiricalTransportCost_le_integral (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E}
    [IsProbabilityMeasure Q] {o : E} (hQ4 : Integrable (fun y => dist y o ^ 4) Q)
    (hP4 : Integrable (fun ω => dist (X 0 ω) o ^ 4) μ) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (empiricalTransportCost Q n (fun k => X k ω) -
        ∫ ω', empiricalTransportCost Q n (fun k => X k ω') ∂μ) ^ 2 ∂μ ≤
      ∫ ω, transportBound Q o n (fun k => X k ω) ∂μ := by
  have hQ2 := integrable_dist_sq_of_four hQ4
  set F := empiricalTransportCost Q n with hF_def
  have hFm : Measurable F := measurable_empiricalTransportCost hQ2 n
  have hFd : DependsOn F (range n : Set ℕ) := empiricalTransportCost_dependsOn Q n
  have hsample : Measurable fun ω k => X k ω := measurable_pi_iff.2 hXm
  -- square integrability of the cost
  set M2 := ∫ y, dist y o ^ 2 ∂Q
  have hU : MemLp (fun ω => ∑ i ∈ range n, (n : ℝ)⁻¹ * (2 * dist (X i ω) o ^ 2 + 2 * M2)) 2 μ
      := by
    refine memLp_finsetSum _ fun i _ => ?_
    refine (((MemLp.const_mul ?_ 2).add (memLp_const (2 * M2)))).const_mul _
    refine (memLp_two_iff_integrable_sq
      (((hXm i).dist measurable_const).pow_const 2).aestronglyMeasurable).2 ?_
    simpa [← pow_mul] using integrable_dist_pow_four_of_identDistrib hident hP4 i
  have hF2 : Integrable (fun ω => F (fun k => X k ω) ^ 2) μ := by
    refine hU.integrable_sq.mono' ((hFm.comp hsample).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (empiricalTransportCost_nonneg Q n _)]
    exact pow_le_pow_left₀ (empiricalTransportCost_nonneg Q n _)
      (empiricalTransportCost_le hQ2 hn _) 2
  have hcopy : ∀ i < n, μ.map (X (n + i)) = μ.map (X i) := fun i _ =>
    (hident (n + i)).map_eq.trans (hident i).map_eq.symm
  refine (variance_le_sum_posPart hXm hX hcopy hFm hFd hF2).trans ?_
  rw [← integral_finsetSum _ fun i hi =>
    integrable_sq_max_update_sub hXm hX (mem_range.1 hi) (hcopy i (mem_range.1 hi)) hFm hFd hF2]
  exact integral_mono (integrable_finsetSum _ fun i hi =>
    integrable_sq_max_update_sub hXm hX (mem_range.1 hi) (hcopy i (mem_range.1 hi)) hFm hFd hF2)
    (integrable_transportBound hXm hident Q hP4 n)
    fun ω => sum_sq_max_update_sub_le hQ4 hn _

/-- The expectation of `transportBound` is at most `C(P, Q)/n`, `P` the law of `X₀`. -/
theorem integral_transportBound_le (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (Q : Measure E) {o : E}
    (hP4 : Integrable (fun ω => dist (X 0 ω) o ^ 4) μ) {n : ℕ} (hn : 0 < n) :
    ∫ ω, transportBound Q o n (fun k => X k ω) ∂μ ≤ transportVarConst (μ.map (X 0)) Q o / n := by
  set P := μ.map (X 0)
  set K := ∫ p, dist p.1 p.2 ^ 2 * dist p.1 o ^ 2 ∂(P.prod P)
  set K4 := ∫ p, dist p.1 p.2 ^ 4 ∂(P.prod P)
  set M4 := ∫ y, dist y o ^ 4 ∂Q
  have hpd : Measurable fun p : E × E => dist p.1 p.2 := measurable_fst.dist measurable_snd
  have hpo : Measurable fun p : E × E => dist p.1 o := measurable_fst.dist measurable_const
  have hne : ∀ i, n + i ≠ i := fun i => by omega
  have hK1 : ∀ i, ∫ ω, dist (X (n + i) ω) (X i ω) ^ 2 * dist (X (n + i) ω) o ^ 2 ∂μ = K :=
    fun i => integral_pair_eq hXm hX hident (hne i) (h := fun p => dist p.1 p.2 ^ 2 *
      dist p.1 o ^ 2) ((hpd.pow_const 2).mul (hpo.pow_const 2))
  have hK2 : ∀ i, ∫ ω, dist (X (n + i) ω) (X i ω) ^ 2 * dist (X i ω) o ^ 2 ∂μ = K := by
    intro i
    have := integral_pair_eq hXm hX hident (hne i).symm (h := fun p => dist p.1 p.2 ^ 2 *
      dist p.1 o ^ 2) ((hpd.pow_const 2).mul (hpo.pow_const 2))
    have e : (fun ω => dist (X (n + i) ω) (X i ω) ^ 2 * dist (X i ω) o ^ 2) =
        fun ω => dist (X i ω) (X (n + i) ω) ^ 2 * dist (X i ω) o ^ 2 := by
      funext ω
      rw [dist_comm (X (n + i) ω)]
    rw [e]
    exact this
  have hK4 : ∀ i, ∫ ω, dist (X (n + i) ω) (X i ω) ^ 4 ∂μ = K4 := fun i =>
    integral_pair_eq hXm hX hident (hne i) (h := fun p => dist p.1 p.2 ^ 4) (hpd.pow_const 4)
  -- the first term
  have hT1 : ∀ i, ∫ ω, dist (X (n + i) ω) (X i ω) ^ 2 *
      (dist (X (n + i) ω) o + dist (X i ω) o) ^ 2 ∂μ ≤ 4 * K := by
    intro i
    have iA := integrable_dist_sq_mul_dist_sq hXm hident hP4 n i (j := n + i) (Or.inr rfl)
    have iB := integrable_dist_sq_mul_dist_sq hXm hident hP4 n i (j := i) (Or.inl rfl)
    calc _ ≤ ∫ ω, (2 * (dist (X (n + i) ω) (X i ω) ^ 2 * dist (X (n + i) ω) o ^ 2) +
          2 * (dist (X (n + i) ω) (X i ω) ^ 2 * dist (X i ω) o ^ 2)) ∂μ := by
          refine integral_mono (integrable_dist_sq_mul_add_sq hXm hident hP4 n i)
            ((iA.const_mul 2).add (iB.const_mul 2)) fun ω => ?_
          have h0 := sq_nonneg (dist (X (n + i) ω) (X i ω))
          have : (dist (X (n + i) ω) o + dist (X i ω) o) ^ 2 ≤
              2 * dist (X (n + i) ω) o ^ 2 + 2 * dist (X i ω) o ^ 2 := by
            nlinarith [sq_nonneg (dist (X (n + i) ω) o - dist (X i ω) o)]
          nlinarith [mul_le_mul_of_nonneg_left this h0]
      _ = 4 * K := by
          rw [integral_add (iA.const_mul 2) (iB.const_mul 2), integral_const_mul,
            integral_const_mul, hK1, hK2]
          ring
  -- the second term, by Jensen
  have hsq := integrable_sqrt_sum_dist_pow_four hXm hident hP4 n
  have hS : Integrable (fun ω => ∑ i ∈ range n, dist (X (n + i) ω) (X i ω) ^ 4) μ :=
    integrable_finsetSum _ fun i _ => integrable_dist_pow_four_copy hXm hident hP4 n i
  have hT2 : ∫ ω, Real.sqrt (∑ i ∈ range n, dist (X (n + i) ω) (X i ω) ^ 4) ∂μ ≤
      Real.sqrt (n * K4) := by
    have hJ := sq_integral_le_measureReal_mul hsq (hS.congr (Eventually.of_forall fun ω =>
      (Real.sq_sqrt (sum_nonneg fun i _ => by positivity)).symm))
    have hsum : ∫ ω, Real.sqrt (∑ i ∈ range n, dist (X (n + i) ω) (X i ω) ^ 4) ^ 2 ∂μ =
        n * K4 := by
      have e : (fun ω => Real.sqrt (∑ i ∈ range n, dist (X (n + i) ω) (X i ω) ^ 4) ^ 2) =
          fun ω => ∑ i ∈ range n, dist (X (n + i) ω) (X i ω) ^ 4 :=
        funext fun ω => Real.sq_sqrt (sum_nonneg fun i _ => by positivity)
      rw [e, integral_finsetSum _ fun i _ => integrable_dist_pow_four_copy hXm hident hP4 n i]
      simp [hK4]
    rw [hsum] at hJ
    have h1 : μ.real Set.univ = 1 := by simp
    rw [h1, one_mul] at hJ
    exact Real.le_sqrt_of_sq_le hJ
  -- assembly
  have hK0 : 0 ≤ K := integral_nonneg fun _ => by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : Real.sqrt (((n : ℝ)⁻¹) ^ 3) * Real.sqrt (n * K4) =
      (n : ℝ)⁻¹ * Real.sqrt K4 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : ((n : ℝ)⁻¹) ^ 3 * (n * K4) = ((n : ℝ)⁻¹) ^ 2 * K4 := by
      field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  simp only [transportBound, transportBoundAt]
  rw [integral_add ((integrable_finsetSum _ fun i _ =>
      integrable_dist_sq_mul_add_sq hXm hident hP4 n i).const_mul _)
      ((hsq.const_mul _).mul_const _), integral_const_mul, integral_mul_const,
    integral_const_mul, integral_finsetSum _ fun i _ =>
      integrable_dist_sq_mul_add_sq hXm hident hP4 n i]
  have h1 : ∑ i ∈ range n, ∫ ω, dist (X (n + i) ω) (X i ω) ^ 2 *
      (dist (X (n + i) ω) o + dist (X i ω) o) ^ 2 ∂μ ≤ n * (4 * K) := by
    calc _ ≤ ∑ _i ∈ range n, 4 * K := sum_le_sum fun i _ => hT1 i
      _ = n * (4 * K) := by simp
  have h2 : 8 * Real.sqrt (((n : ℝ)⁻¹) ^ 3) * (∫ ω, Real.sqrt (∑ i ∈ range n,
      dist (X (n + i) ω) (X i ω) ^ 4) ∂μ) * Real.sqrt M4 ≤
      8 * ((n : ℝ)⁻¹ * Real.sqrt K4) * Real.sqrt M4 := by
    rw [← hsqrt]
    have := Real.sqrt_nonneg M4
    have := Real.sqrt_nonneg (((n : ℝ)⁻¹) ^ 3)
    have := mul_le_mul_of_nonneg_left hT2 (by positivity :
      (0 : ℝ) ≤ 8 * Real.sqrt (((n : ℝ)⁻¹) ^ 3))
    nlinarith
  have h1' : 2 * ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ range n, ∫ ω, dist (X (n + i) ω) (X i ω) ^ 2 *
      (dist (X (n + i) ω) o + dist (X i ω) o) ^ 2 ∂μ ≤ 2 * ((n : ℝ)⁻¹) ^ 2 * (n * (4 * K)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hfin : 2 * ((n : ℝ)⁻¹) ^ 2 * (n * (4 * K)) + 8 * ((n : ℝ)⁻¹ * Real.sqrt K4) *
      Real.sqrt M4 = transportVarConst P Q o / n := by
    simp only [transportVarConst]
    field_simp
    ring
  linarith

/-- **Theorem 3.1** (del Barrio and Loubes (2019), p. 938): for i.i.d. `X₀, X₁, …` with law
`P` in a second-countable pseudometric space `E` and a probability `Q` on `E`, both with finite
fourth moments about a base point `o`,
`Var W₂²(Pₙ, Q) ≤ C(P, Q)/n` for `n ≥ 1`, with `C(P, Q) = transportVarConst P Q o` and
`W₂²(Pₙ, Q)` the empirical transport cost `empiricalTransportCost Q n` of `X₀, …, X_{n-1}`.
Unlike the paper, `Q` need not have a density, and `ℝᵈ` is replaced by `E`. -/
theorem variance_empiricalTransportCost_le (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E}
    [IsProbabilityMeasure Q] {o : E} (hQ4 : Integrable (fun y => dist y o ^ 4) Q)
    (hP4 : Integrable (fun ω => dist (X 0 ω) o ^ 4) μ) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (empiricalTransportCost Q n (fun k => X k ω) -
        ∫ ω', empiricalTransportCost Q n (fun k => X k ω') ∂μ) ^ 2 ∂μ ≤
      transportVarConst (μ.map (X 0)) Q o / n :=
  (variance_empiricalTransportCost_le_integral hXm hX hident hQ4 hP4 hn).trans
    (integral_transportBound_le hXm hX hident Q hP4 hn)

end Probability

/-! ### The canonical i.i.d. model -/

section Canonical

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E]

/-- **Theorem 3.1** on the canonical product space: for probabilities `P` and `Q` on `E` with
finite fourth moments about `o` and `n ≥ 1`, under `P^∞` (`Measure.infinitePi`) the variance
of `x ↦ W₂²(Pₙ(x), Q)` is at most `C(P, Q)/n`. Its hypotheses hold for every such pair, e.g.
for Dirac masses, so the theorem is not vacuous. -/
theorem variance_empiricalTransportCost_le_infinitePi (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {o : E}
    (hP4 : Integrable (fun y => dist y o ^ 4) P) (hQ4 : Integrable (fun y => dist y o ^ 4) Q)
    {n : ℕ} (hn : 0 < n) :
    ∫ x, (empiricalTransportCost Q n x -
        ∫ x', empiricalTransportCost Q n x' ∂(Measure.infinitePi fun _ : ℕ => P)) ^ 2
          ∂(Measure.infinitePi fun _ : ℕ => P) ≤ transportVarConst P Q o / n := by
  have hXm : ∀ i, Measurable fun x : ℕ → E => x i := measurable_pi_apply
  have hX : iIndepFun (fun i (x : ℕ → E) => x i) (Measure.infinitePi fun _ : ℕ => P) :=
    iIndepFun_infinitePi (X := fun _ (y : E) => y) fun _ => measurable_id
  have hmap : ∀ i, (Measure.infinitePi fun _ : ℕ => P).map (fun x : ℕ → E => x i) = P :=
    fun i => Measure.infinitePi_map_eval _ i
  have hident : ∀ i, IdentDistrib (fun x : ℕ → E => x i) (fun x : ℕ → E => x 0)
      (Measure.infinitePi fun _ : ℕ => P) (Measure.infinitePi fun _ : ℕ => P) := fun i =>
    { aemeasurable_fst := (hXm i).aemeasurable
      aemeasurable_snd := (hXm 0).aemeasurable
      map_eq := by rw [hmap, hmap] }
  have hP4' : Integrable (fun x : ℕ → E => dist (x 0) o ^ 4)
      (Measure.infinitePi fun _ : ℕ => P) := by
    have := (integrable_map_measure (f := fun x : ℕ → E => x 0)
      (g := fun y => dist y o ^ 4)
      ((measurable_id.dist measurable_const).pow_const 4).aestronglyMeasurable
      (hXm 0).aemeasurable).1 (by rw [hmap]; exact hP4)
    exact this
  have h := variance_empiricalTransportCost_le hXm hX hident hQ4 hP4' hn
  rw [hmap] at h
  exact h

/-- Non-vacuity: the hypotheses of `variance_empiricalTransportCost_le_infinitePi` hold for the
standard Gaussian law on `ℝ` (for `P` and for `Q`), a law with no atoms and unbounded support. -/
example {n : ℕ} (hn : 0 < n) :
    ∫ x, (empiricalTransportCost (gaussianReal 0 1) n x -
        ∫ x', empiricalTransportCost (gaussianReal 0 1) n x'
          ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)) ^ 2
          ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) ≤
      transportVarConst (gaussianReal 0 1) (gaussianReal 0 1) 0 / n := by
  have hm : MemLp id ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)
  have h4 : Integrable (fun y : ℝ => dist y 0 ^ 4) (gaussianReal 0 1) := by
    simpa [Real.dist_eq, Real.norm_eq_abs] using hm.integrable_norm_pow (by norm_num)
  exact variance_empiricalTransportCost_le_infinitePi _ _ h4 h4 hn

end Canonical

end EmpiricalProcess.DelBarrioLoubes
