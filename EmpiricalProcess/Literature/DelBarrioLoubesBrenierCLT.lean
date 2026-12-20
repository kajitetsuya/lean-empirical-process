/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesBrenier
import EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleUnbounded

/-!
# del Barrio and Loubes (2019) with Brenier's theorem proved

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

The formalized Theorems 2.8, 3.2, 3.3 and 4.1 take the population Brenier facts as hypotheses:
a potential `φ₀` convex on the interior of `S_P` such that some optimal plan `π` from `P` to `Q`
is the unique optimal plan and is concentrated on the graph of `∇φ₀`. Brenier's theorem is
proved in `EmpiricalProcess.Literature.DelBarrioLoubesBrenier`; this file discharges those
hypotheses from condition (3) and the moment conditions of the theorems.

## Main declarations

* `IsBrenierPotential P Q S φ` — the bundled Brenier facts used by the theorems.
* `exists_isBrenierPotential`, `exists_isBrenierPotential_of_integrable_dist_rpow` — a Brenier
  potential exists under (3) for `P` and `W₂(P, Q) < ∞`, in particular under moments of order
  `2p ≥ 2` of `P` and `Q`.
* `exists_tendsto_mul_variance_remainder_empiricalTransportCost`,
  `exists_tendsto_mul_variance_empiricalTransportCost`,
  `exists_tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub` — **Theorems 3.2 and 4.1
  for `W₂²(Pₙ, Q)`** (pp. 940, 944) under moments of order `2p > 4` of `P` and `Q` and (3) for
  `P` only: there is a Brenier potential `φ₀` for which the conclusions hold.
* `exists_tendsto_mul_variance_remainder₂_discreteTransportCost`,
  `exists_tendsto_mul_variance_discreteTransportCost`,
  `exists_tendstoInDistribution_discreteTransportCost` — **Theorems 3.3 and 4.1 for
  `W₂²(Pₙ, Qₘ)`** (pp. 942, 944) under moments of order `2p > 4` and (3) for `P` and `Q`.
* `exists_tendsto_sub_of_tendsto_quadTransportCost_of_brenier` — **Theorem 2.8** (p. 935) under
  `W₂` convergence, with the potentials constructed: the limit potential is a Brenier
  potential, and every optimal plan `πₙ` with finite cost lies in the graph of the
  subdifferential of a proper lower semicontinuous convex `ψₙ` (Rockafellar's theorem).
* `…_of_isBrenierPotential` — the same conclusions for every Brenier potential.
* Non-vacuity: `exists_tendstoInDistribution_empiricalTransportCost_shift_gaussian` (i.i.d.
  `N(1, 1)` observations and a translated Gaussian target),
  `exists_tendstoInDistribution_discreteTransportCost_shift_gaussian` and
  `exists_tendsto_mul_variance_discreteTransportCost_shift_gaussian` (a Gaussian sample and an
  independent translated Gaussian sample), and
  `exists_tendsto_sub_of_tendsto_quadTransportCost_shift_gaussian` (Theorem 2.8 with
  `Qₙ = N(1 + 1/(n + 1), 1)`, `Q = N(1, 1)` and `Pₙ = P = N(1 + v, 1)`).

## Deviations

* The `…_of_isBrenierPotential` forms hold for every Brenier potential (`IsBrenierPotential`);
  the `exists_…` forms add the existence of one. A Brenier potential is unique up to an
  additive constant on the interior of `S_P` (Corollary 2.2) by `IsBrenierPotential.exists_const`
  in `EmpiricalProcess.Literature.DelBarrioLoubesBrenierConverse`.
* The one-sample theorems impose condition (3) on `P` only; the two-sample theorems also impose
  it on `Q`, for the potential from `Q` to `P`.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Potential

/-- The population Brenier facts for `(P, Q)` relative to `S`: `φ` is convex on the interior of
`S`, and some optimal plan from `P` to `Q` is the unique optimal plan and is concentrated on the
graph of `∇φ`. -/
def IsBrenierPotential (P Q : Measure E) (S : Set E) (φ : E → ℝ) : Prop :=
  ConvexOn ℝ (interior S) φ ∧ ∃ π : ProbabilityMeasure (E × E),
    IsQuadOptimalPlan (π : Measure (E × E)) P Q ∧
    (∀ π' : Measure (E × E), IsQuadOptimalPlan π' P Q → π' = π) ∧
    ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ z.1

/-- **Existence of a Brenier potential** under (3) for `P` and `W₂(P, Q) < ∞`. -/
theorem exists_isBrenierPotential (μH : Measure E) [μH.IsAddHaarMeasure] {P Q : Measure E}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set E}
    (hP : PosDensityOnConvex μH P S) (hW : quadTransportCost P Q ≠ ∞) :
    ∃ φ, IsBrenierPotential P Q S φ := by
  obtain ⟨φ, π, hφ, hπ, huniq, hgrad, -, -⟩ := exists_brenier μH hP hW
  exact ⟨φ, hφ, π, hπ, huniq, hgrad⟩

/-- A moment of order `2p ≥ 2` gives a finite second moment. -/
theorem memLp_id_two_of_integrable_dist_rpow {P : Measure E} [IsFiniteMeasure P] {o : E}
    {p : ℝ} (hp : 1 ≤ p) (h : Integrable (fun x => dist x o ^ (2 * p)) P) : MemLp id 2 P := by
  have h' : Integrable (fun x => ‖x - o‖ ^ (ENNReal.ofReal (2 * p)).toReal) P := by
    rw [ENNReal.toReal_ofReal (by linarith)]
    simpa only [dist_eq_norm] using h
  have hm := (integrable_norm_rpow_iff (continuous_id.sub continuous_const).aestronglyMeasurable
    (by rw [Ne, ENNReal.ofReal_eq_zero]; linarith) ENNReal.ofReal_ne_top).1 h'
  have h2 : MemLp (fun x => x - o) 2 P := hm.mono_exponent (by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith))
  have e : ((fun x : E => x - o) + fun _ => o) = id := by
    funext x; simp
  exact e ▸ h2.add (memLp_const o)

/-- **Existence of a Brenier potential** under (3) for `P` and moments of order `2p ≥ 2` of
`P` and `Q`. -/
theorem exists_isBrenierPotential_of_integrable_dist_rpow (μH : Measure E)
    [μH.IsAddHaarMeasure] {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {S : Set E} (hP : PosDensityOnConvex μH P S) {o : E} {p : ℝ} (hp : 1 ≤ p)
    (hPq : Integrable (fun x => dist x o ^ (2 * p)) P)
    (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q) :
    ∃ φ, IsBrenierPotential P Q S φ :=
  exists_isBrenierPotential μH hP (quadTransportCost_ne_top
    (memLp_id_two_of_integrable_dist_rpow hp hPq) (memLp_id_two_of_integrable_dist_rpow hp hQq))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_map_dist_rpow {Z : Ω → E} (hZ : Measurable Z) {o : E} {p : ℝ}
    (h : Integrable (fun ω => dist (Z ω) o ^ (2 * p)) μ) :
    Integrable (fun x => dist x o ^ (2 * p)) (μ.map Z) :=
  (integrable_map_measure
    ((continuous_id.dist continuous_const).measurable.pow_const _).aestronglyMeasurable
    hZ.aemeasurable).2 h

/-- A Brenier potential for the law of an observation. -/
theorem exists_isBrenierPotential_map [IsProbabilityMeasure μ] {Z : Ω → E} (hZ : Measurable Z)
    (μH : Measure E) [μH.IsAddHaarMeasure] {Q : Measure E} [IsProbabilityMeasure Q] {S : Set E}
    (hP : PosDensityOnConvex μH (μ.map Z) S) {o : E} {p : ℝ} (hp : 1 ≤ p)
    (hPq : Integrable (fun ω => dist (Z ω) o ^ (2 * p)) μ)
    (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q) :
    ∃ φ, IsBrenierPotential (μ.map Z) Q S φ := by
  have : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  exact exists_isBrenierPotential_of_integrable_dist_rpow μH hP hp
    (integrable_map_dist_rpow hZ hPq) hQq

end Potential

/-! ### Theorems 3.2 and 4.1 for `W₂²(Pₙ, Q)` -/

section OneSample

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → E}

/-- **Theorem 3.2** (p. 940) **for `W₂²(Pₙ, Q)` with unbounded supports, for every Brenier
potential**: for i.i.d. `X₀, X₁, …` with law `P`, moments of order `2p > 4` of `P` and `Q`, and
`P` satisfying (3) relative to a convex `S_P`, every Brenier potential `φ₀` from `P` to `Q`
gives `n Var (W₂²(Pₙ, Q) − n⁻¹ ∑ a₀(Xⱼ)) → 0` with `a₀ = ‖·‖² − 2φ₀`. -/
theorem tendsto_mul_variance_remainder_empiricalTransportCost_of_isBrenierPotential
    [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : IsBrenierPotential (μ.map (X 0)) Q SP φ₀) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder (empiricalTransportCost Q)
      (fun y => ‖y‖ ^ 2 - 2 * φ₀ y) n (fun j => X j ω) - ∫ ω', remainder
        (empiricalTransportCost Q) (fun y => ‖y‖ ^ 2 - 2 * φ₀ y) n (fun j => X j ω') ∂μ) ^ 2
          ∂μ) atTop (𝓝 0) := by
  obtain ⟨hc, π, hπ, huniq, hgrad⟩ := hφ₀
  exact tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier_convex hXm hX hident hp
    hQq hPq hS μH hP hc hπ huniq hgrad

/-- **Theorem 4.1** (p. 944), **variance limit, for `W₂²(Pₙ, Q)` with unbounded supports, for
every Brenier potential**: under the hypotheses of
`tendsto_mul_variance_remainder_empiricalTransportCost_of_isBrenierPotential`, every Brenier
potential `φ₀` gives `n Var W₂²(Pₙ, Q) → Var(‖X₀‖² − 2φ₀(X₀))`. -/
theorem tendsto_mul_variance_empiricalTransportCost_of_isBrenierPotential
    [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : IsBrenierPotential (μ.map (X 0)) Q SP φ₀) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      Var[fun ω => empiricalTransportCost Q n (fun j => X j ω); μ]) atTop
      (𝓝 (Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ])) := by
  obtain ⟨hc, π, hπ, huniq, hgrad⟩ := hφ₀
  exact tendsto_mul_variance_empiricalTransportCost_of_brenier_convex hXm hX hident hp hQq hPq hS
    μH hP hc hπ huniq hgrad

/-- **Theorem 4.1** (p. 944), **CLT, for `W₂²(Pₙ, Q)` with unbounded supports, for every
Brenier potential**: under the hypotheses of
`tendsto_mul_variance_remainder_empiricalTransportCost_of_isBrenierPotential`, every Brenier
potential `φ₀` gives `√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, σ²(P, Q))`,
`σ²(P, Q) = Var(‖X₀‖² − 2φ₀(X₀))`. -/
theorem tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_isBrenierPotential
    [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : IsBrenierPotential (μ.map (X 0)) Q SP φ₀)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      (Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (empiricalTransportCost Q n (fun j => X j ω) -
        ∫ ω', empiricalTransportCost Q n (fun j => X j ω') ∂μ)) atTop Y (fun _ => μ) P' := by
  obtain ⟨hc, π, hπ, huniq, hgrad⟩ := hφ₀
  exact tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier_convex hXm hX hident
    hp hQq hPq hS μH hP hc hπ huniq hgrad hY

/-- **Theorem 3.2** (p. 940) **for `W₂²(Pₙ, Q)` with unbounded supports, Brenier's theorem
proved**: for i.i.d. `X₀, X₁, …` with law `P`, moments of order `2p > 4` of `P` and `Q`, and `P`
satisfying (3) relative to a convex `S_P`, there is a Brenier potential `φ₀` from `P` to `Q`
(convex on the interior of `S_P`, with `(Id, ∇φ₀)_# P` the unique optimal plan) such that
`n Var (W₂²(Pₙ, Q) − n⁻¹ ∑ a₀(Xⱼ)) → 0` with `a₀ = ‖·‖² − 2φ₀`. -/
theorem exists_tendsto_mul_variance_remainder_empiricalTransportCost
    [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) :
    ∃ φ₀ : E → ℝ, IsBrenierPotential (μ.map (X 0)) Q SP φ₀ ∧
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder (empiricalTransportCost Q)
        (fun y => ‖y‖ ^ 2 - 2 * φ₀ y) n (fun j => X j ω) - ∫ ω', remainder
          (empiricalTransportCost Q) (fun y => ‖y‖ ^ 2 - 2 * φ₀ y) n (fun j => X j ω') ∂μ) ^ 2
            ∂μ) atTop (𝓝 0) := by
  obtain ⟨φ₀, hφ₀, π, hπ, huniq, hgrad⟩ :=
    exists_isBrenierPotential_map (hXm 0) μH hP (by linarith) hPq hQq
  exact ⟨φ₀, ⟨hφ₀, π, hπ, huniq, hgrad⟩,
    tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier_convex hXm hX hident hp hQq
      hPq hS μH hP hφ₀ hπ huniq hgrad⟩

/-- **Theorem 4.1** (p. 944), **variance limit, for `W₂²(Pₙ, Q)` with unbounded supports,
Brenier's theorem proved**: under the hypotheses of
`exists_tendsto_mul_variance_remainder_empiricalTransportCost`, there is a Brenier potential
`φ₀` with `n Var W₂²(Pₙ, Q) → Var(‖X₀‖² − 2φ₀(X₀))`. -/
theorem exists_tendsto_mul_variance_empiricalTransportCost
    [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) :
    ∃ φ₀ : E → ℝ, IsBrenierPotential (μ.map (X 0)) Q SP φ₀ ∧
      Tendsto (fun n : ℕ => (n : ℝ) *
        Var[fun ω => empiricalTransportCost Q n (fun j => X j ω); μ]) atTop
        (𝓝 (Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ])) := by
  obtain ⟨φ₀, hφ₀, π, hπ, huniq, hgrad⟩ :=
    exists_isBrenierPotential_map (hXm 0) μH hP (by linarith) hPq hQq
  exact ⟨φ₀, ⟨hφ₀, π, hπ, huniq, hgrad⟩,
    tendsto_mul_variance_empiricalTransportCost_of_brenier_convex hXm hX hident hp hQq hPq hS μH
      hP hφ₀ hπ huniq hgrad⟩

/-- **Theorem 4.1** (p. 944), **CLT, for `W₂²(Pₙ, Q)` with unbounded supports, Brenier's
theorem proved**: under the hypotheses of
`exists_tendsto_mul_variance_remainder_empiricalTransportCost`, there is a Brenier potential
`φ₀` such that `√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, σ²(P, Q))`,
`σ²(P, Q) = Var(‖X₀‖² − 2φ₀(X₀))`. -/
theorem exists_tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub
    [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) :
    ∃ φ₀ : E → ℝ, IsBrenierPotential (μ.map (X 0)) Q SP φ₀ ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Y : Ω' → ℝ}, HasLaw Y (gaussianReal 0
          (Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ]).toNNReal) P' →
        TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
          (empiricalTransportCost Q n (fun j => X j ω) -
            ∫ ω', empiricalTransportCost Q n (fun j => X j ω') ∂μ)) atTop Y (fun _ => μ) P' := by
  obtain ⟨φ₀, hφ₀, π, hπ, huniq, hgrad⟩ :=
    exists_isBrenierPotential_map (hXm 0) μH hP (by linarith) hPq hQq
  exact ⟨φ₀, ⟨hφ₀, π, hπ, huniq, hgrad⟩, fun hY =>
    tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier_convex hXm hX hident hp
      hQq hPq hS μH hP hφ₀ hπ huniq hgrad hY⟩

end OneSample

/-! ### Theorems 3.3 and 4.1 for `W₂²(Pₙ, Qₘ)` -/

section TwoSample

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : ℕ → Ω → E}

/-- **Theorem 3.3** (p. 942), **second claim, for `W₂²(Pₙ, Qₘ)` with unbounded supports, for
every pair of Brenier potentials**: for independent i.i.d. samples `X₀, X₁, … ~ P` and
`Y₀, Y₁, … ~ Q`, moments of order `2p > 4`, `P` and `Q` satisfying (3) relative to convex `S_P`,
`S_Q`, and sizes `n_k, m_k → ∞`, every Brenier potential `φ₀` from `P` to `Q` and `ψ₀` from `Q`
to `P` give `nm/(n+m) Var (W₂²(Pₙ, Qₘ) − n⁻¹ ∑ a₀(Xⱼ) − m⁻¹ ∑ c₀(Yₗ)) → 0`,
`a₀ = ‖·‖² − 2φ₀`, `c₀ = ‖·‖² − 2ψ₀`. -/
theorem tendsto_mul_variance_remainder₂_discreteTransportCost_of_isBrenierPotential
    (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) {o : E} {p : ℝ} (hp : 2 < p)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ)
    (hQq : Integrable (fun ω => dist (Y 0 ω) o ^ (2 * p)) μ)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP SQ : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) (hQ : PosDensityOnConvex μH (μ.map (Y 0)) SQ)
    {φ₀ ψ₀ : E → ℝ} (hφ₀ : IsBrenierPotential (μ.map (X 0)) (μ.map (Y 0)) SP φ₀)
    (hψ₀ : IsBrenierPotential (μ.map (Y 0)) (μ.map (X 0)) SQ ψ₀)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) :
    Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => remainder₂ discreteTransportCost (fun u => ‖u‖ ^ 2 - 2 * φ₀ u)
        (fun u => ‖u‖ ^ 2 - 2 * ψ₀ u) (n k) (m k) (fun j => X j ω) (fun j => Y j ω); μ])
      atTop (𝓝 0) := by
  obtain ⟨hc, π, hπ, huniq, hgrad⟩ := hφ₀
  obtain ⟨hc', π', hπ', huniq', hgrad'⟩ := hψ₀
  exact tendsto_mul_variance_remainder₂_discreteTransportCost_of_brenier hXm hYm hXY hXid hYid hp
    hPq hQq μH hP hQ hc hc' hπ huniq hgrad hπ' huniq' hgrad' hn hm

/-- **Theorem 4.1** (p. 944), **second part, variance limit, for `W₂²(Pₙ, Qₘ)` with unbounded
supports, for every pair of Brenier potentials**: under the hypotheses of
`tendsto_mul_variance_remainder₂_discreteTransportCost_of_isBrenierPotential` and
`n_k/(n_k + m_k) → ρ`,
`nm/(n+m) Var W₂²(Pₙ, Qₘ) → (1 − ρ) Var(‖X₀‖² − 2φ₀(X₀)) + ρ Var(‖Y₀‖² − 2ψ₀(Y₀))`. -/
theorem tendsto_mul_variance_discreteTransportCost_of_isBrenierPotential
    (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) {o : E} {p : ℝ} (hp : 2 < p)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ)
    (hQq : Integrable (fun ω => dist (Y 0 ω) o ^ (2 * p)) μ)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP SQ : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) (hQ : PosDensityOnConvex μH (μ.map (Y 0)) SQ)
    {φ₀ ψ₀ : E → ℝ} (hφ₀ : IsBrenierPotential (μ.map (X 0)) (μ.map (Y 0)) SP φ₀)
    (hψ₀ : IsBrenierPotential (μ.map (Y 0)) (μ.map (X 0)) SQ ψ₀)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) {ρ : ℝ}
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ)) :
    Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => discreteTransportCost (n k) (m k) (fun j => X j ω) (fun l => Y l ω); μ])
      atTop (𝓝 ((1 - ρ) * Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ] +
        ρ * Var[fun ω => ‖Y 0 ω‖ ^ 2 - 2 * ψ₀ (Y 0 ω); μ])) := by
  obtain ⟨hc, π, hπ, huniq, hgrad⟩ := hφ₀
  obtain ⟨hc', π', hπ', huniq', hgrad'⟩ := hψ₀
  exact tendsto_mul_variance_discreteTransportCost_of_brenier hXm hYm hXY hXid hYid hp hPq hQq μH
    hP hQ hc hc' hπ huniq hgrad hπ' huniq' hgrad' hn hm hρ

/-- **Theorem 4.1** (p. 944), **second part, CLT, for `W₂²(Pₙ, Qₘ)` with unbounded supports, for
every pair of Brenier potentials**: under the hypotheses of
`tendsto_mul_variance_discreteTransportCost_of_isBrenierPotential`,
`√(nm/(n+m)) (W₂²(Pₙ, Qₘ) − E W₂²(Pₙ, Qₘ)) ⇝ N(0, (1 − ρ)σ²(P, Q) + ρσ²(Q, P))`,
`σ²(P, Q) = Var(‖X₀‖² − 2φ₀(X₀))`, `σ²(Q, P) = Var(‖Y₀‖² − 2ψ₀(Y₀))`. -/
theorem tendstoInDistribution_discreteTransportCost_of_isBrenierPotential
    (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) {o : E} {p : ℝ} (hp : 2 < p)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ)
    (hQq : Integrable (fun ω => dist (Y 0 ω) o ^ (2 * p)) μ)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP SQ : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) (hQ : PosDensityOnConvex μH (μ.map (Y 0)) SQ)
    {φ₀ ψ₀ : E → ℝ} (hφ₀ : IsBrenierPotential (μ.map (X 0)) (μ.map (Y 0)) SP φ₀)
    (hψ₀ : IsBrenierPotential (μ.map (Y 0)) (μ.map (X 0)) SQ ψ₀)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) {ρ : ℝ}
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      ((1 - ρ) * Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ] +
        ρ * Var[fun ω => ‖Y 0 ω‖ ^ 2 - 2 * ψ₀ (Y 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun k ω => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
      (discreteTransportCost (n k) (m k) (fun j => X j ω) (fun l => Y l ω) -
        ∫ ω', discreteTransportCost (n k) (m k) (fun j => X j ω') (fun l => Y l ω') ∂μ))
      atTop Z (fun _ => μ) P' := by
  obtain ⟨hc, π, hπ, huniq, hgrad⟩ := hφ₀
  obtain ⟨hc', π', hπ', huniq', hgrad'⟩ := hψ₀
  exact tendstoInDistribution_discreteTransportCost_of_brenier hXm hYm hXY hXid hYid hp hPq hQq μH
    hP hQ hc hc' hπ huniq hgrad hπ' huniq' hgrad' hn hm hρ hZ

/-- **Theorem 3.3** (p. 942), **second claim, for `W₂²(Pₙ, Qₘ)` with unbounded supports,
Brenier's theorem proved**: for independent i.i.d. samples `X₀, X₁, … ~ P` and
`Y₀, Y₁, … ~ Q`, moments of order `2p > 4`, `P` and `Q` satisfying (3) relative to convex `S_P`,
`S_Q`, and sizes `n_k, m_k → ∞`, there are Brenier potentials `φ₀` (from `P` to `Q`) and `ψ₀`
(from `Q` to `P`) with `nm/(n+m) Var (W₂²(Pₙ, Qₘ) − n⁻¹ ∑ a₀(Xⱼ) − m⁻¹ ∑ c₀(Yₗ)) → 0`,
`a₀ = ‖·‖² − 2φ₀`, `c₀ = ‖·‖² − 2ψ₀`. -/
theorem exists_tendsto_mul_variance_remainder₂_discreteTransportCost
    (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) {o : E} {p : ℝ} (hp : 2 < p)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ)
    (hQq : Integrable (fun ω => dist (Y 0 ω) o ^ (2 * p)) μ)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP SQ : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) (hQ : PosDensityOnConvex μH (μ.map (Y 0)) SQ)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) :
    ∃ φ₀ ψ₀ : E → ℝ, IsBrenierPotential (μ.map (X 0)) (μ.map (Y 0)) SP φ₀ ∧
      IsBrenierPotential (μ.map (Y 0)) (μ.map (X 0)) SQ ψ₀ ∧
      Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
        Var[fun ω => remainder₂ discreteTransportCost (fun u => ‖u‖ ^ 2 - 2 * φ₀ u)
          (fun u => ‖u‖ ^ 2 - 2 * ψ₀ u) (n k) (m k) (fun j => X j ω) (fun j => Y j ω); μ])
        atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hYm 0).aemeasurable).2 inferInstance
  have hQq' := integrable_map_dist_rpow (hYm 0) hQq
  have hPq' := integrable_map_dist_rpow (hXm 0) hPq
  obtain ⟨φ₀, hφ₀, π, hπ, huniq, hgrad⟩ :=
    exists_isBrenierPotential_map (hXm 0) μH hP (by linarith) hPq hQq'
  obtain ⟨ψ₀, hψ₀, π', hπ', huniq', hgrad'⟩ :=
    exists_isBrenierPotential_map (hYm 0) μH hQ (by linarith) hQq hPq'
  exact ⟨φ₀, ψ₀, ⟨hφ₀, π, hπ, huniq, hgrad⟩, ⟨hψ₀, π', hπ', huniq', hgrad'⟩,
    tendsto_mul_variance_remainder₂_discreteTransportCost_of_brenier hXm hYm hXY hXid hYid hp hPq
      hQq μH hP hQ hφ₀ hψ₀ hπ huniq hgrad hπ' huniq' hgrad' hn hm⟩

/-- **Theorem 4.1** (p. 944), **second part, variance limit, for `W₂²(Pₙ, Qₘ)` with unbounded
supports, Brenier's theorem proved**: under the hypotheses of
`exists_tendsto_mul_variance_remainder₂_discreteTransportCost` and
`n_k/(n_k + m_k) → ρ`, there are Brenier potentials `φ₀`, `ψ₀` with
`nm/(n+m) Var W₂²(Pₙ, Qₘ) → (1 − ρ) Var(‖X₀‖² − 2φ₀(X₀)) + ρ Var(‖Y₀‖² − 2ψ₀(Y₀))`. -/
theorem exists_tendsto_mul_variance_discreteTransportCost
    (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) {o : E} {p : ℝ} (hp : 2 < p)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ)
    (hQq : Integrable (fun ω => dist (Y 0 ω) o ^ (2 * p)) μ)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP SQ : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) (hQ : PosDensityOnConvex μH (μ.map (Y 0)) SQ)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) {ρ : ℝ}
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ)) :
    ∃ φ₀ ψ₀ : E → ℝ, IsBrenierPotential (μ.map (X 0)) (μ.map (Y 0)) SP φ₀ ∧
      IsBrenierPotential (μ.map (Y 0)) (μ.map (X 0)) SQ ψ₀ ∧
      Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
        Var[fun ω => discreteTransportCost (n k) (m k) (fun j => X j ω) (fun l => Y l ω); μ])
        atTop (𝓝 ((1 - ρ) * Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ] +
          ρ * Var[fun ω => ‖Y 0 ω‖ ^ 2 - 2 * ψ₀ (Y 0 ω); μ])) := by
  have : IsProbabilityMeasure (μ.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hYm 0).aemeasurable).2 inferInstance
  have hQq' := integrable_map_dist_rpow (hYm 0) hQq
  have hPq' := integrable_map_dist_rpow (hXm 0) hPq
  obtain ⟨φ₀, hφ₀, π, hπ, huniq, hgrad⟩ :=
    exists_isBrenierPotential_map (hXm 0) μH hP (by linarith) hPq hQq'
  obtain ⟨ψ₀, hψ₀, π', hπ', huniq', hgrad'⟩ :=
    exists_isBrenierPotential_map (hYm 0) μH hQ (by linarith) hQq hPq'
  exact ⟨φ₀, ψ₀, ⟨hφ₀, π, hπ, huniq, hgrad⟩, ⟨hψ₀, π', hπ', huniq', hgrad'⟩,
    tendsto_mul_variance_discreteTransportCost_of_brenier hXm hYm hXY hXid hYid hp hPq hQq μH hP
      hQ hφ₀ hψ₀ hπ huniq hgrad hπ' huniq' hgrad' hn hm hρ⟩

/-- **Theorem 4.1** (p. 944), **second part, CLT, for `W₂²(Pₙ, Qₘ)` with unbounded supports,
Brenier's theorem proved**: under the hypotheses of
`exists_tendsto_mul_variance_discreteTransportCost`, there are Brenier potentials `φ₀`, `ψ₀`
with `√(nm/(n+m)) (W₂²(Pₙ, Qₘ) − E W₂²(Pₙ, Qₘ)) ⇝ N(0, (1 − ρ)σ²(P, Q) + ρσ²(Q, P))`,
`σ²(P, Q) = Var(‖X₀‖² − 2φ₀(X₀))`, `σ²(Q, P) = Var(‖Y₀‖² − 2ψ₀(Y₀))`. -/
theorem exists_tendstoInDistribution_discreteTransportCost
    (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) {o : E} {p : ℝ} (hp : 2 < p)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ)
    (hQq : Integrable (fun ω => dist (Y 0 ω) o ^ (2 * p)) μ)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP SQ : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) (hQ : PosDensityOnConvex μH (μ.map (Y 0)) SQ)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) {ρ : ℝ}
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ)) :
    ∃ φ₀ ψ₀ : E → ℝ, IsBrenierPotential (μ.map (X 0)) (μ.map (Y 0)) SP φ₀ ∧
      IsBrenierPotential (μ.map (Y 0)) (μ.map (X 0)) SQ ψ₀ ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Z : Ω' → ℝ}, HasLaw Z (gaussianReal 0
          ((1 - ρ) * Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ] +
            ρ * Var[fun ω => ‖Y 0 ω‖ ^ 2 - 2 * ψ₀ (Y 0 ω); μ]).toNNReal) P' →
        TendstoInDistribution (fun k ω => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
          (discreteTransportCost (n k) (m k) (fun j => X j ω) (fun l => Y l ω) -
            ∫ ω', discreteTransportCost (n k) (m k) (fun j => X j ω') (fun l => Y l ω') ∂μ))
          atTop Z (fun _ => μ) P' := by
  have : IsProbabilityMeasure (μ.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hYm 0).aemeasurable).2 inferInstance
  have hQq' := integrable_map_dist_rpow (hYm 0) hQq
  have hPq' := integrable_map_dist_rpow (hXm 0) hPq
  obtain ⟨φ₀, hφ₀, π, hπ, huniq, hgrad⟩ :=
    exists_isBrenierPotential_map (hXm 0) μH hP (by linarith) hPq hQq'
  obtain ⟨ψ₀, hψ₀, π', hπ', huniq', hgrad'⟩ :=
    exists_isBrenierPotential_map (hYm 0) μH hQ (by linarith) hQq hPq'
  exact ⟨φ₀, ψ₀, ⟨hφ₀, π, hπ, huniq, hgrad⟩, ⟨hψ₀, π', hπ', huniq', hgrad'⟩, fun hZ =>
    tendstoInDistribution_discreteTransportCost_of_brenier hXm hYm hXY hXid hYid hp hPq hQq μH hP
      hQ hφ₀ hψ₀ hπ huniq hgrad hπ' huniq' hgrad' hn hm hρ hZ⟩

end TwoSample

/-! ### Theorem 2.8 with the potentials constructed -/

section Stability

/-- An optimal plan with finite cost is concentrated on the graph of the subdifferential of a
proper lower semicontinuous convex function (cyclical monotonicity of its support and
Rockafellar's theorem). -/
theorem exists_isProperLSCConvex_ae_mem_subdiffOn {P Q : Measure E} {π : Measure (E × E)}
    [IsFiniteMeasure π] (hπ : IsQuadOptimalPlan π P Q) (hfin : quadPlanCost π ≠ ∞) :
    ∃ (D : Set E) (ψ : E → ℝ), IsProperLSCConvex D ψ ∧
      ∀ᵐ z ∂π, z.2 ∈ subdiffOn D ψ z.1 := by
  rcases π.support.eq_empty_or_nonempty with h0 | hne
  · refine ⟨univ, fun x => ‖x‖ ^ 2 / 2, isProperLSCConvex_halfSqNorm, ?_⟩
    rw [Measure.support_eq_empty_iff.1 h0]
    simp
  obtain ⟨D, ψ, hψ, hsub⟩ := exists_isProperLSCConvex_subset_subdiffOn hne
    (isCyclicallyMonotone_support_of_isQuadOptimalPlan hπ hfin)
  refine ⟨D, ψ, hψ, ?_⟩
  filter_upwards [Measure.support_mem_ae (μ := π)] with z hz using hsub z hz

/-- **Theorem 2.8** (p. 935) under `W₂` convergence, **with the potentials constructed**: let
`Q` satisfy (3) relative to `S`, `W₂(Q, P) < ∞`, `W₂(Qₙ, Q) → 0`, `W₂(Pₙ, P) → 0`, and let `πₙ`
be optimal plans from `Qₙ` to `Pₙ` with finite cost. Then there are a Brenier potential `ψ`
from `Q` to `P` and proper lower semicontinuous convex `ψₙ` (domains `Dₙ`) whose
subdifferential graphs carry `πₙ`, and constants `aₙ` with `ψₙ(x) − aₙ → ψ(x)` for every `x` in
the interior of `S` (with `x ∈ Dₙ` eventually). -/
theorem exists_tendsto_sub_of_tendsto_quadTransportCost_of_brenier (μH : Measure E)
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
      ∃ a : ℕ → ℝ, ∀ x ∈ interior S, (∀ᶠ n in atTop, x ∈ D n) ∧
        Tendsto (fun n => ψs n x - a n) atTop (𝓝 (ψ x)) := by
  obtain ⟨ψ, hψ, π, hπ, huniq, hgrad⟩ := exists_isBrenierPotential μH hQ hW
  have hex : ∀ n, ∃ (D : Set E) (ψ' : E → ℝ), IsProperLSCConvex D ψ' ∧
      ∀ᵐ z ∂(πs n : Measure (E × E)), z.2 ∈ subdiffOn D ψ' z.1 := fun n =>
    exists_isProperLSCConvex_ae_mem_subdiffOn (hopt n) (by rw [(hopt n).2]; exact hfin n)
  choose D ψs hψs hπs using hex
  exact ⟨ψ, ⟨hψ, π, hπ, huniq, hgrad⟩, D, ψs, hψs, hπs,
    exists_tendsto_sub_of_tendsto_quadTransportCost' μH hQ hψ hQs hPs hopt hπ huniq hgrad
      (fun n => (hψs n).2.1) hπs⟩

end Stability

/-! ### Non-vacuity -/

section ShiftExample

/-- **Non-vacuity**: for i.i.d. `N(1, 1)` observations and the target `Q = N(1, 1)` translated
by `v`, `exists_tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub` applies with every
hypothesis discharged (moments of order 6, condition (3) on the whole line): some Brenier
potential `φ₀` gives `√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, Var(X₀² − 2φ₀(X₀)))`. -/
theorem exists_tendstoInDistribution_empiricalTransportCost_shift_gaussian (v : ℝ) :
    ∃ φ₀ : ℝ → ℝ, IsBrenierPotential (iidGaussianLaw.map fun ω : ℕ → ℝ => ω 0)
      ((gaussianReal 1 1).map fun x => x + v) univ φ₀ ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Y : Ω' → ℝ}, HasLaw Y (gaussianReal 0
          (Var[fun ω : ℕ → ℝ => ‖ω 0‖ ^ 2 - 2 * φ₀ (ω 0); iidGaussianLaw]).toNNReal) P' →
        TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) => Real.sqrt n *
          (empiricalTransportCost ((gaussianReal 1 1).map fun x => x + v) n (fun j => ω j) -
            ∫ ω', empiricalTransportCost ((gaussianReal 1 1).map fun x => x + v) n
              (fun j => ω' j) ∂iidGaussianLaw)) atTop Y (fun _ => iidGaussianLaw) P' := by
  obtain ⟨hXm, hX, hident, hmap⟩ := iidGaussianLaw_hyps
  have hmv : Measurable fun x : ℝ => x + v := by fun_prop
  have : IsProbabilityMeasure ((gaussianReal 1 1).map fun x => x + v) :=
    (Measure.isProbabilityMeasure_map_iff hmv.aemeasurable).2 inferInstance
  exact exists_tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub
    (X := fun i (ω : ℕ → ℝ) => ω i) (o := 0) (p := 3) (S := univ) hXm hX hident
    (by norm_num)
    (by rw [gaussianReal_map_add_const]; exact integrable_dist_rpow_six_gaussianReal _)
    iidGaussianLaw_sixth_moment (by simp) volume
    (by rw [hmap]; exact posDensityOnConvex_gaussianReal_one)

/-- The Gaussian law `N(a, 1)` satisfies condition (3) on the whole line. -/
private theorem posDensityOnConvex_gaussianReal_mean_univ (a : ℝ) :
    PosDensityOnConvex (volume : Measure ℝ) (gaussianReal a 1) univ :=
  ⟨convex_univ, by simp, ⟨gaussianPDF a 1, measurable_gaussianPDF a 1,
    gaussianReal_of_var_ne_zero a one_ne_zero, fun x _ => gaussianPDF_pos a one_ne_zero x⟩⟩

/-- The hypotheses of the two-sample theorems for `Xⱼ = ω_{2j}` and `Yₗ = ω_{2l+1} + v` under
i.i.d. `N(1, 1)` coordinates `ω`. -/
private theorem shiftGaussian_twoSample_hyps (v : ℝ) :
    (∀ j, Measurable fun ω : ℕ → ℝ => ω (2 * j)) ∧
    (∀ l, Measurable fun ω : ℕ → ℝ => ω (2 * l + 1) + v) ∧
    iIndepFun (Sum.elim (fun j (ω : ℕ → ℝ) => ω (2 * j))
      (fun l (ω : ℕ → ℝ) => ω (2 * l + 1) + v)) iidGaussianLaw ∧
    (∀ j, IdentDistrib (fun ω : ℕ → ℝ => ω (2 * j)) (fun ω => ω (2 * 0))
      iidGaussianLaw iidGaussianLaw) ∧
    (∀ l, IdentDistrib (fun ω : ℕ → ℝ => ω (2 * l + 1) + v) (fun ω => ω (2 * 0 + 1) + v)
      iidGaussianLaw iidGaussianLaw) ∧
    Integrable (fun ω : ℕ → ℝ => dist (ω (2 * 0)) 0 ^ (2 * 3 : ℝ)) iidGaussianLaw ∧
    Integrable (fun ω : ℕ → ℝ => dist (ω (2 * 0 + 1) + v) 0 ^ (2 * 3 : ℝ)) iidGaussianLaw ∧
    iidGaussianLaw.map (fun ω : ℕ → ℝ => ω (2 * 0)) = gaussianReal 1 1 ∧
    iidGaussianLaw.map (fun ω : ℕ → ℝ => ω (2 * 0 + 1) + v) = gaussianReal (1 + v) 1 := by
  obtain ⟨hUm, hU, hUid, hmap⟩ := iidGaussianLaw_hyps
  have hmv : ∀ c : ℝ, Measurable fun x : ℝ => x + c := fun c => by fun_prop
  have hYm : ∀ l, Measurable fun ω : ℕ → ℝ => ω (2 * l + 1) + v := fun l => (hUm _).add_const v
  have hXY : iIndepFun (Sum.elim (fun j (ω : ℕ → ℝ) => ω (2 * j))
      (fun l (ω : ℕ → ℝ) => ω (2 * l + 1) + v)) iidGaussianLaw := by
    let e : ℕ ⊕ ℕ → ℕ := Sum.elim (fun j => 2 * j) (fun k => 2 * k + 1)
    have he : Function.Injective e := by
      rintro (a | a) (b | b) h <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at h
      · rw [show a = b by omega]
      · omega
      · omega
      · rw [show a = b by omega]
    have h1 := (hU.precomp he).comp
      (fun s => Sum.elim (fun _ => fun x : ℝ => x) (fun _ => fun x : ℝ => x + v) s)
      (fun s => by rcases s with s | s
                   · exact measurable_id
                   · exact hmv v)
    convert h1 using 1
    funext s
    rcases s with s | s <;> rfl
  have hlaw1 : iidGaussianLaw.map (fun ω : ℕ → ℝ => ω 1) = gaussianReal 1 1 := by
    rw [(hUid 1).map_eq, hmap]
  have hlawY : iidGaussianLaw.map (fun ω : ℕ → ℝ => ω (2 * 0 + 1) + v) =
      gaussianReal (1 + v) 1 := by
    rw [← gaussianReal_map_add_const, ← hlaw1, Measure.map_map (hmv v) (hUm 1)]
    rfl
  have hd : Measurable fun y : ℝ => dist y 0 ^ (2 * 3 : ℝ) :=
    (measurable_id.dist measurable_const).pow_const _
  refine ⟨fun j => hUm _, hYm, hXY, fun j => (hUid (2 * j)).trans (hUid (2 * 0)).symm,
    fun l => ((hUid (2 * l + 1)).trans (hUid (2 * 0 + 1)).symm).comp (hmv v),
    iidGaussianLaw_sixth_moment, ?_, hmap, hlawY⟩
  refine (integrable_map_measure hd.aestronglyMeasurable (hYm 0).aemeasurable).1 ?_
  rw [hlawY]
  exact integrable_dist_rpow_six_gaussianReal _

/-- **Non-vacuity of `exists_tendstoInDistribution_discreteTransportCost`**: let `ω` have
i.i.d. `N(1, 1)` coordinates, `Xⱼ = ω_{2j} ~ P = N(1, 1)` and `Yₗ = ω_{2l+1} + v ~ Q = N(1 + v, 1)`
(independent samples), and `n_k, m_k → ∞` with `n_k/(n_k + m_k) → ρ`. Every hypothesis is
discharged (moments of order 6, condition (3) on the whole line for both laws), so there are
Brenier potentials `φ₀` from `P` to `Q` and `ψ₀` from `Q` to `P` with
`√(nm/(n+m)) (W₂²(Pₙ, Qₘ) − E W₂²(Pₙ, Qₘ)) ⇝ N(0, (1 − ρ)σ²(P, Q) + ρσ²(Q, P))`. -/
theorem exists_tendstoInDistribution_discreteTransportCost_shift_gaussian (v : ℝ)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) {ρ : ℝ}
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ)) :
    ∃ φ₀ ψ₀ : ℝ → ℝ, IsBrenierPotential (gaussianReal 1 1) (gaussianReal (1 + v) 1) univ φ₀ ∧
      IsBrenierPotential (gaussianReal (1 + v) 1) (gaussianReal 1 1) univ ψ₀ ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Z : Ω' → ℝ}, HasLaw Z (gaussianReal 0
          ((1 - ρ) * Var[fun ω : ℕ → ℝ => ‖ω 0‖ ^ 2 - 2 * φ₀ (ω 0); iidGaussianLaw] +
            ρ * Var[fun ω : ℕ → ℝ => ‖ω 1 + v‖ ^ 2 - 2 * ψ₀ (ω 1 + v);
              iidGaussianLaw]).toNNReal) P' →
        TendstoInDistribution (fun k (ω : ℕ → ℝ) => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
          (discreteTransportCost (n k) (m k) (fun j => ω (2 * j)) (fun l => ω (2 * l + 1) + v) -
            ∫ ω', discreteTransportCost (n k) (m k) (fun j => ω' (2 * j))
              (fun l => ω' (2 * l + 1) + v) ∂iidGaussianLaw)) atTop Z
          (fun _ => iidGaussianLaw) P' := by
  obtain ⟨hXm, hYm, hXY, hXid, hYid, hPq, hQq, hlawX, hlawY⟩ := shiftGaussian_twoSample_hyps v
  have h := exists_tendstoInDistribution_discreteTransportCost
    (X := fun j (ω : ℕ → ℝ) => ω (2 * j)) (Y := fun l (ω : ℕ → ℝ) => ω (2 * l + 1) + v)
    (o := 0) (p := 3) hXm hYm hXY hXid hYid (by norm_num) hPq hQq volume
    (by rw [hlawX]; exact posDensityOnConvex_gaussianReal_mean_univ 1)
    (by rw [hlawY]; exact posDensityOnConvex_gaussianReal_mean_univ (1 + v)) hn hm hρ
  rw [hlawX, hlawY] at h
  exact h

/-- **Non-vacuity of `exists_tendsto_mul_variance_discreteTransportCost`**: in the setting of
`exists_tendstoInDistribution_discreteTransportCost_shift_gaussian`, there are Brenier
potentials `φ₀`, `ψ₀` with
`nm/(n+m) Var W₂²(Pₙ, Qₘ) → (1 − ρ) Var(X₀² − 2φ₀(X₀)) + ρ Var(Y₀² − 2ψ₀(Y₀))`. -/
theorem exists_tendsto_mul_variance_discreteTransportCost_shift_gaussian (v : ℝ)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) {ρ : ℝ}
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ)) :
    ∃ φ₀ ψ₀ : ℝ → ℝ, IsBrenierPotential (gaussianReal 1 1) (gaussianReal (1 + v) 1) univ φ₀ ∧
      IsBrenierPotential (gaussianReal (1 + v) 1) (gaussianReal 1 1) univ ψ₀ ∧
      Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
        Var[fun ω : ℕ → ℝ => discreteTransportCost (n k) (m k) (fun j => ω (2 * j))
          (fun l => ω (2 * l + 1) + v); iidGaussianLaw])
        atTop (𝓝 ((1 - ρ) * Var[fun ω : ℕ → ℝ => ‖ω 0‖ ^ 2 - 2 * φ₀ (ω 0); iidGaussianLaw] +
          ρ * Var[fun ω : ℕ → ℝ => ‖ω 1 + v‖ ^ 2 - 2 * ψ₀ (ω 1 + v); iidGaussianLaw])) := by
  obtain ⟨hXm, hYm, hXY, hXid, hYid, hPq, hQq, hlawX, hlawY⟩ := shiftGaussian_twoSample_hyps v
  have h := exists_tendsto_mul_variance_discreteTransportCost
    (X := fun j (ω : ℕ → ℝ) => ω (2 * j)) (Y := fun l (ω : ℕ → ℝ) => ω (2 * l + 1) + v)
    (o := 0) (p := 3) hXm hYm hXY hXid hYid (by norm_num) hPq hQq volume
    (by rw [hlawX]; exact posDensityOnConvex_gaussianReal_mean_univ 1)
    (by rw [hlawY]; exact posDensityOnConvex_gaussianReal_mean_univ (1 + v)) hn hm hρ
  rw [hlawX, hlawY] at h
  exact h

/-- **Non-vacuity of `exists_tendsto_sub_of_tendsto_quadTransportCost_of_brenier`**: take
`Qₙ = N(1 + 1/(n + 1), 1) → Q = N(1, 1)` and `Pₙ = P = N(1 + v, 1)`, with `πₙ` optimal plans from
`Qₙ` to `P`. Every hypothesis is discharged (`W₂²(Qₙ, Q) ≤ (n + 1)⁻²`, finite costs from second
moments, condition (3) for `Q` on the whole line), so there are a Brenier potential `ψ` from `Q`
to `P` and proper lower semicontinuous convex `ψₙ` whose subdifferentials carry `πₙ`, with
`ψₙ(x) − aₙ → ψ(x)` for every real `x`. -/
theorem exists_tendsto_sub_of_tendsto_quadTransportCost_shift_gaussian (v : ℝ) :
    ∃ πs : ℕ → ProbabilityMeasure (ℝ × ℝ), (∀ n : ℕ, IsQuadOptimalPlan (πs n : Measure (ℝ × ℝ))
      (gaussianReal (1 + 1 / ((n : ℝ) + 1)) 1) (gaussianReal (1 + v) 1)) ∧
      ∃ ψ : ℝ → ℝ, IsBrenierPotential (gaussianReal 1 1) (gaussianReal (1 + v) 1) univ ψ ∧
        ∃ (D : ℕ → Set ℝ) (ψs : ℕ → ℝ → ℝ), (∀ n, IsProperLSCConvex (D n) (ψs n)) ∧
          (∀ n, ∀ᵐ z ∂(πs n : Measure (ℝ × ℝ)), z.2 ∈ subdiffOn (D n) (ψs n) z.1) ∧
          ∃ a : ℕ → ℝ, ∀ x : ℝ, (∀ᶠ n in atTop, x ∈ D n) ∧
            Tendsto (fun n => ψs n x - a n) atTop (𝓝 (ψ x)) := by
  have hfin : ∀ a b : ℝ, quadTransportCost (gaussianReal a 1) (gaussianReal b 1) ≠ ∞ :=
    fun a b => quadTransportCost_ne_top (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)
  choose πs hπs using fun n : ℕ =>
    exists_isQuadOptimalPlan (gaussianReal (1 + 1 / ((n : ℝ) + 1)) 1) (gaussianReal (1 + v) 1)
  have hle : ∀ n : ℕ, quadTransportCost (gaussianReal (1 + 1 / ((n : ℝ) + 1)) 1)
      (gaussianReal 1 1) ≤ ‖1 / ((n : ℝ) + 1) - 0‖ₑ ^ 2 := fun n => by
    have h := quadTransportCost_map_add_le (gaussianReal 1 1) (1 / ((n : ℝ) + 1)) 0
    rwa [map_add_zero, gaussianReal_map_add_const] at h
  have hc : Continuous fun t : ℝ => ‖t - 0‖ₑ ^ 2 :=
    (ENNReal.continuous_pow 2).comp (continuous_eNorm.comp (continuous_sub_right 0))
  have hlim : Tendsto (fun n : ℕ => ‖1 / ((n : ℝ) + 1) - 0‖ₑ ^ 2) atTop (𝓝 0) := by
    have h := (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Function.comp_def] using h
  have hQs : Tendsto (fun n : ℕ => quadTransportCost (gaussianReal (1 + 1 / ((n : ℝ) + 1)) 1)
      (gaussianReal 1 1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hle
  have hPs : Tendsto (fun _ : ℕ => quadTransportCost (gaussianReal (1 + v) 1)
      (gaussianReal (1 + v) 1)) atTop (𝓝 0) := by
    simp only [quadTransportCost_self]
    exact tendsto_const_nhds
  obtain ⟨ψ, hψ, D, ψs, h1, h2, a, h3⟩ :=
    exists_tendsto_sub_of_tendsto_quadTransportCost_of_brenier volume
      (posDensityOnConvex_gaussianReal_mean_univ 1) (hfin 1 (1 + v)) hQs hPs hπs
      (fun n => hfin _ _)
  exact ⟨πs, hπs, ψ, hψ, D, ψs, h1, h2, a, fun x => h3 x (by simp)⟩

end ShiftExample

end EmpiricalProcess.DelBarrioLoubes
