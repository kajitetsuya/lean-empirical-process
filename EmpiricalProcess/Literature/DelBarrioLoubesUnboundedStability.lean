/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesUnboundedCLT
import EmpiricalProcess.Literature.DelBarrioLoubesPlanStability
import EmpiricalProcess.Literature.DelBarrioLoubesOptimalPlan
import EmpiricalProcess.Literature.DelBarrioLoubesConjugatePotential
import EmpiricalProcess.Donsker.Empirical

/-!
# del Barrio and Loubes (2019): the stability (9) for `W₂²(Pₙ, Q)` with unbounded supports

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

`EmpiricalProcess.Literature.DelBarrioLoubesUnboundedCLT` proves Theorems 3.2 (p. 940) and 4.1
(p. 944) for `Tₙ = W₂²(Pₙ, Q)` with unbounded supports, assuming only a stability hypothesis
`hstab`: for every `η > 0` a set `K` with `P(X₀ ∉ K) ≤ η` such that, almost surely, `K` is
eventually inside the domain of the sample-side `c`-transform `hₙ = cTransformOn S ψₙ` of the
optimal target potential `ψₙ`, and `hₙ − a₀` is eventually uniformly within `ε` of a constant on
`K`. This is the paper's (9) in uniform-on-`K` form. This file derives `hstab` along the paper's
route (proof of Theorem 3.2, p. 940): almost sure `W₂` convergence of `Pₙ` to `P` and Theorem 2.8
(p. 935), here in the formalized form `exists_tendsto_sub_of_tendsto_quadTransportCost'`.

## Main declarations

* `eventually_forall_mem_abs_sub_le_of_convexOn` — **pointwise convergence of convex functions
  is uniform on compact sets** (the statement of Rockafellar (1970), *Convex Analysis*,
  Theorem 10.8, for functions convex on varying convex domains `Dₙ`; proved here): if
  `fₙ(x) − aₙ → φ(x)` and `x ∈ Dₙ` eventually, for every `x` in an open `A` with `φ` continuous on
  `A`, then every compact `K ⊆ A` is eventually inside `Dₙ` and the convergence is uniform on
  `K`. The proof uses a simplex around each point (upper bound by the maximum principle) and
  reflection through the point (lower bound by midpoint convexity).
* `convex_cTransformDom`, `convexOn_halfSqSubCTransform`, `mem_subdiffOn_halfSqSubCTransform` —
  for the quadratic cost on an inner product space, the domain of `h = cTransformOn S ψ` is
  convex, `φ = (‖·‖² − h)/2` is convex on it, and points attaining the infimum defining `h(z)` are
  subgradients of `φ` at `z`. `empiricalSamplePot` is `φₙ` for the optimal `ψₙ`.
* `quadTransportCost_empiricalMeasure` — **the plan-based empirical cost is `W₂²(Pₙ, Q)`**: the
  coupling form `quadTransportCost (empiricalMeasure x) Q` equals `empiricalTransportCost Q n x`
  for `n ≥ 1` and `Q` with a finite second moment (weak duality for every coupling, with a
  measurable dual function on the sample side, and an optimal semi-discrete plan).
* `exists_isQuadOptimalPlan_ae_mem_subdiffOn` — an optimal coupling of `Pₙ` and `Q` concentrated
  on the graph of `∂φₙ` (complementary slackness on the closed cells).
* `exists_forall_isCompact_eventually_abs_cTransformOn_sub_le` — **(9) along one sample path,
  uniformly on compact subsets of the interior of the support**: Theorem 2.8 applied directly on
  the `P` side (reference measure `P` satisfying (3), empirical measures `Pₙ`, fixed `Q`) and the
  uniform convergence above.
* `exists_stability_empiricalTransportCost` — **`hstab` derived** from (3) for `P`, a Brenier
  potential `φ₀` (`(Id, ∇φ₀)_# P` the unique optimal plan), and almost sure `W₂` convergence of
  the empirical measures, with `a₀ = ‖·‖² − 2φ₀`; `K` is a compact subset of the interior of the
  support carrying all but `η` of the mass (inner regularity).
* `EmpiricalQuadStrongLaw` — the strong law of large numbers for empirical measures in `W₂`,
  stated as a hypothesis here; it is proved (`empiricalQuadStrongLaw`) in
  `EmpiricalProcess.Literature.DelBarrioLoubesQuadStrongLaw`, which also restates the theorems
  below without it.
* `tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier`,
  `tendsto_mul_variance_empiricalTransportCost_of_brenier`,
  `tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier` — **Theorems 3.2 and
  4.1 for `W₂²(Pₙ, Q)` with unbounded supports and no stability hypothesis**: moments of order
  `2p > 4`, (3) for `P`, a Brenier potential, `E|a₀(X₀)|^p < ∞`, and `EmpiricalQuadStrongLaw`.
* Non-vacuity, every hypothesis other than the strong law discharged (the strong law too in
  `EmpiricalProcess.Literature.DelBarrioLoubesQuadStrongLaw`):
  `tendsto_mul_variance_empiricalTransportCost_self_gaussian` (`P = Q = N(1, 1)`, `a₀ = 0`, so
  the remainder is the nonlinear statistic `W₂²(Pₙ, P)` itself and `n Var W₂²(Pₙ, P) → 0`) and
  `tendstoInDistribution_empiricalTransportCost_shift_gaussian` (`P = N(1, 1)`, `Q = P`
  translated by `v`, limit `N(0, 4v²)`, nondegenerate for `v ≠ 0`), using
  `eq_map_add_of_isQuadOptimalPlan` (the translation plan is the unique optimal plan on `ℝ`) and
  `gradient_halfSqNorm_add_inner`.

## Hypotheses, deviations and what is not formalized

* **The strong law as a hypothesis.** `EmpiricalQuadStrongLaw E` (a.s. `W₂²(Pₙ, P) → 0` for
  i.i.d. sequences with a finite second moment) is a hypothesis of the theorems in this file;
  the paper uses it without proof ("with probability one, `W₂(Pₙ, P) → 0`", p. 940). It is
  proved in `EmpiricalProcess.Literature.DelBarrioLoubesQuadStrongLaw`.
* **Brenier facts as hypotheses on the population.** The potential `φ₀` is assumed convex on the
  interior of `S_P` with `π = (Id, ∇φ₀)_# P` optimal and the unique optimal plan; by Brenier's
  theorem such `φ₀` exists when `P ≪` Lebesgue and both laws have finite second moments (proved
  under (3) in `EmpiricalProcess.Literature.DelBarrioLoubesBrenier`). The
  measurability of `φ₀` (true on the interior of `S_P`, where `φ₀` is continuous; off it `φ₀` may
  be modified) and `E|a₀(X₀)|^p < ∞` are also assumed. For the latter the paper recalls
  Theorem 2.10 (p. 937), which gives a finite second moment of `a₀(X₀)` from fourth moments; the
  paper states only that case, and the `p`-th moment follows from the same bounds (4)–(6) under
  moments of order `2p`. This is proved in
  `EmpiricalProcess.Literature.DelBarrioLoubesPotentialMoment`, which restates the theorems
  without this hypothesis.
* **Route.** As in `EmpiricalProcess.Literature.DelBarrioLoubesStabilityCLT`, Theorem 2.8 is
  applied with reference measure `P` (which satisfies (3) in Theorem 3.2) rather than with
  reference measure `Q` and conjugation as in the paper (p. 940). Condition (3) is not needed for
  `Q`, and `S` is any set carrying `Q`. The paper's pointwise (9) is strengthened to uniform
  convergence on compact subsets of the interior of the support, which the abstract theorem needs.
* **Selection.** `hstab` is about the dual maximizer chosen by `Classical.epsilon`; the derivation
  holds for that selection (Theorem 2.8 needs no uniqueness of the empirical potentials).
* **Elsewhere.** Brenier's theorem under (3) is proved in
  `EmpiricalProcess.Literature.DelBarrioLoubesBrenier`, and the theorems are restated with the
  potential constructed in `EmpiricalProcess.Literature.DelBarrioLoubesBrenierCLT`. The domination
  giving `E|a₀(X₀)|^p < ∞` from the moments is in
  `EmpiricalProcess.Literature.DelBarrioLoubesPotentialMoment`.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal RealInnerProductSpace

/-! ### Locally uniform convergence of convex functions -/

section ConvexUniform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Pointwise convergence of convex functions is locally uniform** (neighbourhood form). Let
`fₙ` be convex on convex sets `Dₙ`, and suppose that every point `x` of an open set `A` is
eventually in `Dₙ` with `fₙ(x) − aₙ → φ(x)`, where `φ` is continuous on `A`. Then every `y ∈ A`
has a neighbourhood `V` such that, eventually, `V ⊆ Dₙ` and `|fₙ − aₙ − φ| ≤ ε` on `V`. -/
theorem exists_mem_nhds_eventually_abs_sub_le_of_convexOn {A : Set E} (hA : IsOpen A)
    {φ : E → ℝ} (hφ : ContinuousOn φ A) {D : ℕ → Set E} {f : ℕ → E → ℝ} {a : ℕ → ℝ}
    (hconv : ∀ n, ConvexOn ℝ (D n) (f n))
    (hpt : ∀ x ∈ A, (∀ᶠ n in atTop, x ∈ D n) ∧
      Tendsto (fun n => f n x - a n) atTop (𝓝 (φ x)))
    {y : E} (hy : y ∈ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 y, ∀ᶠ n in atTop, ∀ z ∈ V, z ∈ D n ∧ |f n z - a n - φ z| ≤ ε := by
  -- a ball around `y` inside `A` on which `φ` is within `ε/4` of `φ y`
  have hφy : ContinuousAt φ y := hφ.continuousAt (hA.mem_nhds hy)
  obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousAt_iff.1 hφy (ε / 4) (by positivity)
  obtain ⟨δ', hδ', hδA⟩ := Metric.isOpen_iff.1 hA y hy
  set r := min δ δ' with hr
  have hr0 : 0 < r := lt_min hδ hδ'
  have hball : Metric.ball y r ∈ 𝓝 y := Metric.ball_mem_nhds y hr0
  obtain ⟨b, hbint, hbsub⟩ := exists_mem_interior_convexHull_affineBasis hball
  set H := convexHull ℝ (Set.range b) with hH
  obtain ⟨ρ, hρ, hρH⟩ := Metric.isOpen_iff.1 isOpen_interior y hbint
  have hHball : ∀ w ∈ H, |φ w - φ y| < ε / 4 := by
    intro w hw
    have hw' := hbsub hw
    rw [Metric.mem_ball] at hw'
    have := hδφ (lt_of_lt_of_le hw' (min_le_left _ _))
    rwa [Real.dist_eq] at this
  refine ⟨Metric.ball y ρ, Metric.ball_mem_nhds y hρ, ?_⟩
  -- eventually: the vertices are in `Dₙ`, their values are controlled, and the value at `y`
  have hvert : ∀ᶠ n in atTop, ∀ i, b i ∈ D n ∧ f n (b i) - a n ≤ φ (b i) + ε / 4 := by
    rw [eventually_all]
    intro i
    have hbi : b i ∈ A := by
      have h1 := hbsub (subset_convexHull ℝ _ (Set.mem_range_self i))
      exact hδA (Metric.ball_subset_ball (min_le_right _ _) h1)
    obtain ⟨h1, h2⟩ := hpt (b i) hbi
    filter_upwards [h1, (tendsto_order.1 h2).2 _ (lt_add_of_pos_right (φ (b i))
      (by positivity : 0 < ε / 4))] with n hn1 hn2 using ⟨hn1, hn2.le⟩
  obtain ⟨hy1, hy2⟩ := hpt y hy
  filter_upwards [hvert, (tendsto_order.1 hy2).1 _ (sub_lt_self (φ y)
    (by positivity : 0 < ε / 8))] with n hn hny z hz
  have hHD : H ⊆ D n := convexHull_min (Set.range_subset_iff.2 fun i => (hn i).1) (hconv n).1
  -- upper bound on `H`
  have hup : ∀ w ∈ H, f n w - a n ≤ φ y + ε / 2 := by
    intro w hw
    obtain ⟨v, hv, hfv⟩ := (hconv n).exists_ge_of_mem_convexHull
      (Set.range_subset_iff.2 fun i => (hn i).1) hw
    obtain ⟨i, rfl⟩ := hv
    have h1 := (hn i).2
    have h2 := hHball (b i) (subset_convexHull ℝ _ (Set.mem_range_self i))
    rw [abs_lt] at h2
    linarith
  have hzH : z ∈ H := interior_subset (hρH hz)
  set z' : E := (2 : ℝ) • y - z with hz'
  have hz'b : z' ∈ Metric.ball y ρ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have : z' - y = y - z := by rw [hz']; module
    rw [this, ← norm_neg, neg_sub]
    exact hz
  have hz'H : z' ∈ H := interior_subset (hρH hz'b)
  have hyz : y = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z' := by rw [hz']; module
  have hmid : f n y ≤ (1 / 2 : ℝ) • f n z + (1 / 2 : ℝ) • f n z' := by
    have := (hconv n).2 (hHD hzH) (hHD hz'H) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [← hyz] at this
  simp only [smul_eq_mul] at hmid
  have hzφ := hHball z hzH
  rw [abs_lt] at hzφ
  have hu1 := hup z hzH
  have hu2 := hup z' hz'H
  refine ⟨hHD hzH, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **Pointwise convergence of convex functions is uniform on compact sets** (Rockafellar (1970),
*Convex Analysis*, Theorem 10.8, in the form needed here): under the hypotheses of
`exists_mem_nhds_eventually_abs_sub_le_of_convexOn`, every compact `K ⊆ A` is eventually
contained in `Dₙ`, and `fₙ − aₙ → φ` uniformly on `K`. -/
theorem eventually_forall_mem_abs_sub_le_of_convexOn {A : Set E} (hA : IsOpen A)
    {φ : E → ℝ} (hφ : ContinuousOn φ A) {D : ℕ → Set E} {f : ℕ → E → ℝ} {a : ℕ → ℝ}
    (hconv : ∀ n, ConvexOn ℝ (D n) (f n))
    (hpt : ∀ x ∈ A, (∀ᶠ n in atTop, x ∈ D n) ∧
      Tendsto (fun n => f n x - a n) atTop (𝓝 (φ x)))
    {K : Set E} (hK : IsCompact K) (hKA : K ⊆ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ K, z ∈ D n ∧ |f n z - a n - φ z| ≤ ε := by
  classical
  have hloc : ∀ y, ∃ V ∈ 𝓝 y, y ∈ A →
      ∀ᶠ n in atTop, ∀ z ∈ V, z ∈ D n ∧ |f n z - a n - φ z| ≤ ε := by
    intro y
    by_cases hy : y ∈ A
    · obtain ⟨V, hV, hev⟩ :=
        exists_mem_nhds_eventually_abs_sub_le_of_convexOn hA hφ hconv hpt hy hε
      exact ⟨V, hV, fun _ => hev⟩
    · exact ⟨Set.univ, Filter.univ_mem, fun h => absurd h hy⟩
  choose V hV hVev using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover V fun y _ => hV y
  have hall : ∀ᶠ n in atTop, ∀ y ∈ t, ∀ z ∈ V y, z ∈ D n ∧ |f n z - a n - φ z| ≤ ε :=
    (eventually_all_finset t).2 fun y hy => hVev y (hKA (htK y hy))
  filter_upwards [hall] with n hn z hz
  obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 (hcover hz)
  exact hn y hy z hzy

end ConvexUniform

/-! ### The sample-side potential of `W₂²(Pₙ, Q)` -/

section SamplePot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem cTransformOn_le {S : Set E} {ψ : E → ℝ} {z y : E}
    (hz : z ∈ cTransformDom S ψ) (hy : y ∈ S) :
    cTransformOn S ψ z ≤ dist z y ^ 2 - ψ y :=
  ciInf_le hz ⟨y, hy⟩

private theorem dist_sq_eq (z y : E) : dist z y ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, y⟫ + ‖y‖ ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real]

/-- The domain of the `c`-transform of a target potential (for the quadratic cost on an inner
product space) is convex. -/
theorem convex_cTransformDom (S : Set E) (ψ : E → ℝ) : Convex ℝ (cTransformDom S ψ) := by
  intro z₁ hz₁ z₂ hz₂ s t hs ht hst
  refine ⟨‖s • z₁ + t • z₂‖ ^ 2 + s * (cTransformOn S ψ z₁ - ‖z₁‖ ^ 2) +
    t * (cTransformOn S ψ z₂ - ‖z₂‖ ^ 2), ?_⟩
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  show _ ≤ dist (s • z₁ + t • z₂) y ^ 2 - ψ y
  have h1 := cTransformOn_le hz₁ hy
  have h2 := cTransformOn_le hz₂ hy
  rw [dist_sq_eq] at h1 h2 ⊢
  have hin : ⟪s • z₁ + t • z₂, y⟫ = s * ⟪z₁, y⟫ + t * ⟪z₂, y⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hin]
  have e : ‖y‖ ^ 2 - ψ y = s * (‖y‖ ^ 2 - ψ y) + t * (‖y‖ ^ 2 - ψ y) := by
    rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]

/-- The convex sample-side potential `z ↦ (‖z‖² − h(z))/2` associated with a target potential `ψ`,
where `h = cTransformOn S ψ`; on `cTransformDom S ψ` it is
`sup_{y ∈ S} (⟪z, y⟫ − (‖y‖² − ψ y)/2)`. -/
noncomputable def halfSqSubCTransform (S : Set E) (ψ : E → ℝ) (z : E) : ℝ :=
  (‖z‖ ^ 2 - cTransformOn S ψ z) / 2

/-- The sample-side potential is convex on the domain of the `c`-transform. -/
theorem convexOn_halfSqSubCTransform {S : Set E} [Nonempty S] (ψ : E → ℝ) :
    ConvexOn ℝ (cTransformDom S ψ) (halfSqSubCTransform S ψ) := by
  refine ⟨convex_cTransformDom S ψ, fun z₁ hz₁ z₂ hz₂ s t hs ht hst => ?_⟩
  simp only [halfSqSubCTransform, smul_eq_mul]
  have key : ‖s • z₁ + t • z₂‖ ^ 2 + s * (cTransformOn S ψ z₁ - ‖z₁‖ ^ 2) +
      t * (cTransformOn S ψ z₂ - ‖z₂‖ ^ 2) ≤ cTransformOn S ψ (s • z₁ + t • z₂) := by
    refine le_ciInf fun ⟨y, hy⟩ => ?_
    show _ ≤ dist (s • z₁ + t • z₂) y ^ 2 - ψ y
    have h1 := cTransformOn_le hz₁ hy
    have h2 := cTransformOn_le hz₂ hy
    rw [dist_sq_eq] at h1 h2 ⊢
    have hin : ⟪s • z₁ + t • z₂, y⟫ = s * ⟪z₁, y⟫ + t * ⟪z₂, y⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [hin]
    have e : ‖y‖ ^ 2 - ψ y = s * (‖y‖ ^ 2 - ψ y) + t * (‖y‖ ^ 2 - ψ y) := by
      rw [← add_mul, hst, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]
  have e2 : s * ‖z₁‖ ^ 2 + t * ‖z₂‖ ^ 2 - ‖s • z₁ + t • z₂‖ ^ 2 =
      s * ‖z₁‖ ^ 2 + t * ‖z₂‖ ^ 2 - ‖s • z₁ + t • z₂‖ ^ 2 := rfl
  nlinarith [key]

/-- A point `y ∈ S` attaining the infimum defining `h(z)` is a subgradient of the sample-side
potential at `z`. -/
theorem mem_subdiffOn_halfSqSubCTransform {S : Set E} {ψ : E → ℝ} {z y : E}
    (hz : z ∈ cTransformDom S ψ) (hy : y ∈ S) (heq : cTransformOn S ψ z = dist z y ^ 2 - ψ y) :
    y ∈ subdiffOn (cTransformDom S ψ) (halfSqSubCTransform S ψ) z := by
  refine ⟨hz, fun w hw => ?_⟩
  have h1 := cTransformOn_le hw hy
  simp only [halfSqSubCTransform]
  rw [heq]
  rw [dist_sq_eq] at h1 ⊢
  rw [inner_sub_right, real_inner_comm w y, real_inner_comm z y]
  linarith

end SamplePot

/-! ### An optimal plan for `W₂²(Pₙ, Q)` carried by the graph of `∂φₙ` -/

section EmpiricalPlan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- The sample-side potential `φₙ = (‖·‖² − hₙ)/2` of `W₂²(Pₙ, Q)`, where `hₙ` is the
`c`-transform (relative to `S`) of the optimal target potential `ψₙ`; it is convex on the domain
`cTransformDom S ψₙ` of `hₙ`, and `hₙ = ‖·‖² − 2φₙ`. -/
noncomputable def empiricalSamplePot (S : Set E) (Q : Measure E) (n : ℕ) (x : ℕ → E) :
    E → ℝ :=
  halfSqSubCTransform S (empiricalTargetPot Q n x)

/-- The plan `∑ⱼ δ_{xⱼ} ⊗ σⱼ` built from a semi-discrete plan `σ`. -/
noncomputable def samplePlan (n : ℕ) (x : ℕ → E) (σ : Fin n → Measure E) : Measure (E × E) :=
  ∑ j, (σ j).map (fun y => ((x j : E), y))

omit [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
/-- The sample points lie in the domain of `hₙ`, and `hₙ(xⱼ) ≥ gⱼ`. -/
theorem mem_cTransformDom_empiricalTargetPot {Q : Measure E} {S : Set E} [Nonempty S] {n : ℕ}
    [NeZero n] (x : ℕ → E) (j : Fin n) :
    x j ∈ cTransformDom S (empiricalTargetPot Q n x) ∧
      empiricalDualWeights Q n x j ≤ cTransformOn S (empiricalTargetPot Q n x) (x j) := by
  have hψ : ∀ y, empiricalTargetPot Q n x y ≤ dist (x j) y ^ 2 - empiricalDualWeights Q n x j :=
    fun y => by
      rw [empiricalTargetPot_eq]
      exact cMin_le (sampleCost n x) _ y j
  refine ⟨⟨empiricalDualWeights Q n x j, ?_⟩, le_ciInf fun ⟨y, _⟩ => ?_⟩
  · rintro _ ⟨⟨y, _⟩, rfl⟩
    show _ ≤ dist (x j) y ^ 2 - empiricalTargetPot Q n x y
    linarith [hψ y]
  · show _ ≤ dist (x j) y ^ 2 - empiricalTargetPot Q n x y
    linarith [hψ y]

omit [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
/-- On the closed cell of `xⱼ` (within `S`), the infimum defining `hₙ(xⱼ)` is attained. -/
theorem cTransformOn_empiricalTargetPot_eq {Q : Measure E} {S : Set E} [Nonempty S] {n : ℕ}
    [NeZero n] (x : ℕ → E) {j : Fin n} {y : E} (hyS : y ∈ S)
    (hy : y ∈ closedCell (sampleCost n x) (empiricalDualWeights Q n x) j) :
    cTransformOn S (empiricalTargetPot Q n x) (x j) =
      dist (x j) y ^ 2 - empiricalTargetPot Q n x y := by
  obtain ⟨hdom, hle⟩ := mem_cTransformDom_empiricalTargetPot (Q := Q) (S := S) x j
  have hψ : empiricalTargetPot Q n x y = dist (x j) y ^ 2 - empiricalDualWeights Q n x j := by
    rw [empiricalTargetPot_eq]
    exact le_antisymm (cMin_le (sampleCost n x) _ y j) (le_cMin_iff.2 fun k => hy k)
  refine le_antisymm (cTransformOn_le hdom hyS) ?_
  rw [hψ]
  linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]
  [SecondCountableTopology E] in
/-- The plan that sends the mass `σ j` of `Q` to the sample point `x j` is a coupling of the
empirical measure of `x 0, …, x (n − 1)` and `Q`. -/
theorem isCoupling_samplePlan {Q : Measure E} {n : ℕ} [NeZero n] (x : ℕ → E)
    {σ : Fin n → Measure E} (hσ : IsSemiDiscretePlan Q (fun _ : Fin n => (n : ℝ)⁻¹) σ) :
    IsCoupling (samplePlan n x σ) (empiricalMeasure (fun j : Fin n => x j)) Q := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hmass : ENNReal.ofReal (n : ℝ)⁻¹ = (n : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
  have hmk : ∀ j : Fin n, Measurable (fun y : E => ((x j : E), y)) := fun j =>
    measurable_prodMk_left
  constructor
  · ext s hs
    rw [Measure.map_apply measurable_fst hs, samplePlan, Measure.finsetSum_apply,
      empiricalMeasure, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.map_apply (hmk j) (measurable_fst hs), Measure.dirac_apply' _ hs]
    have hpre : (fun y : E => ((x j : E), y)) ⁻¹' (Prod.fst ⁻¹' s) =
        (fun _ : E => (x j : E)) ⁻¹' s := rfl
    rw [hpre, Set.preimage_const]
    by_cases hj : (x j : E) ∈ s
    · simp [hj, hσ.mass j, hmass]
    · simp [hj]
  · ext s hs
    rw [Measure.map_apply measurable_snd hs, samplePlan, Measure.finsetSum_apply, ← hσ.sum,
      Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.map_apply (hmk j) (measurable_snd hs)]
    rfl

omit [InnerProductSpace ℝ E] in
/-- The quadratic cost of `samplePlan n x σ` equals the semi-discrete transport cost of `σ`. -/
theorem quadPlanCost_samplePlan {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    (hQ2 : Integrable (fun y => dist y o ^ 2) Q) {n : ℕ} [NeZero n] (x : ℕ → E)
    {σ : Fin n → Measure E} (hσ : IsSemiDiscretePlan Q (fun _ : Fin n => (n : ℝ)⁻¹) σ) :
    quadPlanCost (samplePlan n x σ) =
      ENNReal.ofReal (semiDiscretePlanCost (sampleCost n x) σ) := by
  have hmk : ∀ j : Fin n, Measurable (fun y : E => ((x j : E), y)) := fun j =>
    measurable_prodMk_left
  rw [quadPlanCost, samplePlan, lintegral_finsetSum_measure, semiDiscretePlanCost,
    ENNReal.ofReal_sum_of_nonneg (f := fun j => ∫ y, sampleCost n x j y ∂(σ j))
      fun j _ => integral_nonneg fun y => sq_nonneg _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_map (by fun_prop) (hmk j)]
  have hint : Integrable (sampleCost n x j) (σ j) :=
    (integrable_sampleCost hQ2 n x j).mono_measure (hσ.le j)
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => sq_nonneg _)]
  congr 1
  funext y
  simp only [sampleCost, dist_eq_norm]
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

omit [InnerProductSpace ℝ E] in
/-- **Weak duality for couplings of `Pₙ` and `Q`**: every semi-discrete dual value bounds the
quadratic cost of every coupling of the empirical measure `Pₙ` and `Q` from below. -/
theorem ofReal_semiDiscreteDual_le_quadPlanCost {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    (hQ2 : Integrable (fun y => dist y o ^ 2) Q) {n : ℕ} [NeZero n] (x : ℕ → E) (g : Fin n → ℝ)
    {γ : Measure (E × E)} (hγ : IsCoupling γ (empiricalMeasure (fun j : Fin n => x j)) Q) :
    ENNReal.ofReal (semiDiscreteDual (fun _ : Fin n => (n : ℝ)⁻¹) (sampleCost n x) Q g) ≤
      quadPlanCost γ := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have : IsProbabilityMeasure (empiricalMeasure (fun j : Fin n => x j)) :=
    isProbabilityMeasure_empiricalMeasure _ hn
  have : IsProbabilityMeasure γ := by
    constructor
    have h := congrArg (fun ν : Measure E => ν Set.univ) hγ.map_fst
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ] at h
    exact h
  by_cases hfin : quadPlanCost γ = ∞
  · rw [hfin]; exact le_top
  -- a measurable dual function on the sample side
  set gmin := univ.inf' univ_nonempty g with hgmin
  set G : E → ℝ := fun z => univ.sup' univ_nonempty
    (fun j : Fin n => if (x j : E) = z then g j else gmin) with hG
  have hGm : Measurable G := by
    have h := Finset.measurable_sup' (univ_nonempty (α := Fin n))
      (f := fun (j : Fin n) (z : E) => if (x j : E) = z then g j else gmin) fun j _ =>
        Measurable.ite (by
          rw [show {a : E | (x j : E) = a} = {(x j : E)} by ext; simp [eq_comm]]
          exact measurableSet_singleton _) measurable_const measurable_const
    convert h using 1
    funext z
    rw [Finset.sup'_apply]
  have hGge : ∀ k : Fin n, g k ≤ G (x k) := fun k =>
    le_trans (by simp) (Finset.le_sup' (fun j : Fin n => if (x j : E) = x k then g j else gmin)
      (mem_univ k))
  set ψ := cMin (sampleCost n x) g with hψ
  have hfeas : ∀ k : Fin n, ∀ y, G (x k) + ψ y ≤ dist (x k) y ^ 2 := by
    intro k y
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := Fin n))
      (fun j : Fin n => if (x j : E) = x k then g j else gmin)
    rw [hG]
    simp only
    rw [hj]
    split_ifs with hjk
    · have := cMin_le (sampleCost n x) g y j
      simp only [sampleCost, hjk] at this
      linarith
    · have h1 := cMin_le (sampleCost n x) g y k
      have h2 : gmin ≤ g k := Finset.inf'_le _ (mem_univ k)
      simp only [sampleCost] at h1
      linarith
  -- integrability
  have hψi : Integrable ψ Q :=
    integrable_cMin (measurable_sampleCost n x) (integrable_sampleCost hQ2 n x) g
  have hGi : Integrable G (empiricalMeasure (fun j : Fin n => x j)) :=
    integrable_empiricalMeasure _ hGm
  obtain ⟨hGi', hGe⟩ := hγ.integral_fst hGi
  obtain ⟨hψi', hψe⟩ := hγ.integral_snd hψi
  set f : E × E → ℝ := fun p => ‖p.1 - p.2‖ ^ 2 with hf
  have hfi : Integrable f γ := by
    refine ⟨(by fun_prop : Measurable fun p : E × E => ‖p.1 - p.2‖ ^ 2).aestronglyMeasurable,
      ?_⟩
    rw [HasFiniteIntegral]
    have : ∫⁻ p, ‖f p‖ₑ ∂γ = quadPlanCost γ := by
      rw [quadPlanCost]
      congr 1
      funext p
      simp only [hf]
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [this]
    exact lt_top_iff_ne_top.2 hfin
  -- the sample side is concentrated on the sample points
  have hsupp : ∀ᵐ z ∂(empiricalMeasure (fun j : Fin n => x j)), ∃ k : Fin n, (x k : E) = z := by
    rw [ae_iff]
    have hms : MeasurableSet {z : E | ¬∃ k : Fin n, (x k : E) = z} := by
      have : {z : E | ¬∃ k : Fin n, (x k : E) = z} = (Set.range fun k : Fin n => (x k : E))ᶜ := by
        ext z; simp
      rw [this]
      exact (Set.finite_range _).measurableSet.compl
    rw [empiricalMeasure, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    simp only [Measure.dirac_apply' _ hms]
    simp
  have hae : ∀ᵐ p ∂γ, G p.1 + ψ p.2 ≤ f p := by
    filter_upwards [hγ.ae_fst hsupp] with p hp
    obtain ⟨k, hk⟩ := hp
    have := hfeas k p.2
    rw [hk, dist_eq_norm] at this
    exact this
  have hint : ∫ p, (G p.1 + ψ p.2) ∂γ ≤ ∫ p, f p ∂γ := integral_mono_ae (hGi'.add hψi') hfi hae
  rw [integral_add hGi' hψi', hGe, hψe, integral_empiricalMeasure _ hGm] at hint
  have hdual : semiDiscreteDual (fun _ : Fin n => (n : ℝ)⁻¹) (sampleCost n x) Q g ≤
      ∫ p, f p ∂γ := by
    refine le_trans ?_ hint
    simp only [semiDiscreteDual, ← hψ]
    rw [← Finset.mul_sum]
    gcongr with k
    exact hGge k
  calc ENNReal.ofReal (semiDiscreteDual (fun _ : Fin n => (n : ℝ)⁻¹) (sampleCost n x) Q g)
      ≤ ENNReal.ofReal (∫ p, f p ∂γ) := ENNReal.ofReal_le_ofReal hdual
    _ = ∫⁻ p, ENNReal.ofReal (f p) ∂γ :=
        ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun p => sq_nonneg _)
    _ = quadPlanCost γ := by
        rw [quadPlanCost]
        congr 1
        funext p
        simp only [hf]
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [InnerProductSpace ℝ E] in
/-- **The empirical transport cost is the quadratic transport cost of the empirical measure**:
`W₂²(Pₙ, Q)` defined through couplings equals the plan-based `empiricalTransportCost`, for `Q`
with a finite second moment and `n ≥ 1`. -/
theorem quadTransportCost_empiricalMeasure {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    (hQ2 : Integrable (fun y => dist y o ^ 2) Q) {n : ℕ} [NeZero n] (x : ℕ → E) :
    quadTransportCost (empiricalMeasure (fun j : Fin n => x j)) Q =
      ENNReal.ofReal (empiricalTransportCost Q n x) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hpos : ∀ _j : Fin n, (0 : ℝ) < (n : ℝ)⁻¹ := fun _ => by positivity
  have hp1 : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (by exact_mod_cast hn.ne')]
  obtain ⟨σ, hσ, hσc⟩ := exists_isSemiDiscretePlan_planCost_eq (measurable_sampleCost n x)
    (integrable_sampleCost hQ2 n x) hpos hp1
  have hT := empiricalTransportCost_eq_semiDiscreteCost (n := n) hQ2 x
  have hD := semiDiscreteCost_eq_semiDiscreteDual (measurable_sampleCost n x)
    (integrable_sampleCost hQ2 n x) hpos hp1 (isMaxOn_empiricalDualWeights (n := n) hQ2 x)
  refine le_antisymm ?_ ?_
  · unfold quadTransportCost
    refine (iInf₂_le (f := fun π (_ : IsCoupling π (empiricalMeasure (fun j : Fin n => x j))
      Q) => quadPlanCost π) _ (isCoupling_samplePlan x hσ)).trans ?_
    rw [quadPlanCost_samplePlan hQ2 x hσ, hσc, hT]
  · unfold quadTransportCost
    refine le_iInf₂ fun γ hγ => ?_
    rw [hT, hD]
    exact ofReal_semiDiscreteDual_le_quadPlanCost (n := n) hQ2 x _ hγ

/-- **An optimal plan for `W₂²(Pₙ, Q)` carried by the graph of `∂φₙ`**: for `Q` with a finite
second moment, `S` carrying `Q` and `n ≥ 1`, some optimal coupling of `Pₙ` and `Q` is
concentrated on `{(x, y) : y ∈ ∂φₙ(x)}`, with `φₙ = empiricalSamplePot S Q n x` convex on
`cTransformDom S ψₙ` (subgradients relative to that domain). -/
theorem exists_isQuadOptimalPlan_ae_mem_subdiffOn {Q : Measure E} [IsProbabilityMeasure Q]
    {o : E} (hQ2 : Integrable (fun y => dist y o ^ 2) Q) {S : Set E} (hS : Q Sᶜ = 0) {n : ℕ}
    [NeZero n] (x : ℕ → E) :
    ∃ π : ProbabilityMeasure (E × E),
      IsQuadOptimalPlan π (empiricalMeasure (fun j : Fin n => x j)) Q ∧
      ∀ᵐ p ∂(π : Measure (E × E)), p.2 ∈ subdiffOn (cTransformDom S (empiricalTargetPot Q n x))
        (empiricalSamplePot S Q n x) p.1 := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff, Set.isEmpty_coe_sort] at h
    rw [h, Set.compl_empty, measure_univ] at hS
    exact one_ne_zero hS
  have hpos : ∀ _j : Fin n, (0 : ℝ) < (n : ℝ)⁻¹ := fun _ => by positivity
  have hp1 : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (by exact_mod_cast hn.ne')]
  obtain ⟨σ, hσ, hσc⟩ := exists_isSemiDiscretePlan_planCost_eq (measurable_sampleCost n x)
    (integrable_sampleCost hQ2 n x) hpos hp1
  have hcpl := isCoupling_samplePlan x hσ
  have : IsProbabilityMeasure (empiricalMeasure (fun j : Fin n => x j)) :=
    isProbabilityMeasure_empiricalMeasure _ hn
  have : IsProbabilityMeasure (samplePlan n x σ) := by
    constructor
    have h := congrArg (fun ν : Measure E => ν Set.univ) hcpl.map_fst
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ] at h
    exact h
  refine ⟨⟨samplePlan n x σ, inferInstance⟩, ⟨hcpl, ?_⟩, ?_⟩
  · show quadPlanCost (samplePlan n x σ) = _
    rw [quadTransportCost_empiricalMeasure hQ2 x, quadPlanCost_samplePlan hQ2 x hσ, hσc,
      empiricalTransportCost_eq_semiDiscreteCost (n := n) hQ2 x]
  · -- the plan is carried by the closed cells, within a measurable subset of `S`
    set g := empiricalDualWeights Q n x with hg
    set T : Set E := (toMeasurable Q Sᶜ)ᶜ with hT
    have hTm : MeasurableSet T := (measurableSet_toMeasurable Q Sᶜ).compl
    have hTS : T ⊆ S := by
      intro y hy
      by_contra h
      exact hy (subset_toMeasurable Q Sᶜ h)
    have hQT : Q Tᶜ = 0 := by rw [hT, compl_compl, measure_toMeasurable, hS]
    set W : Set (E × E) := ⋃ j : Fin n,
      ({(x j : E)} ×ˢ (closedCell (sampleCost n x) g j ∩ T)) with hW
    have hWm : MeasurableSet W := MeasurableSet.iUnion fun j =>
      (measurableSet_singleton _).prod
        ((measurableSet_closedCell (measurable_sampleCost n x) g j).inter hTm)
    have hslack : ∀ j, σ j (closedCell (sampleCost n x) g j)ᶜ = 0 := fun j =>
      measure_compl_closedCell_eq_zero (measurable_sampleCost n x)
        (integrable_sampleCost hQ2 n x) hpos hp1 hσ hσc
        (isMaxOn_empiricalDualWeights (n := n) hQ2 x) j
    have hσT : ∀ j, σ j Tᶜ = 0 := fun j => le_antisymm ((hσ.le j Tᶜ).trans_eq hQT) bot_le
    have hWc : samplePlan n x σ Wᶜ = 0 := by
      rw [samplePlan, Measure.finsetSum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Measure.map_apply measurable_prodMk_left hWm.compl]
      refine measure_mono_null (t := (closedCell (sampleCost n x) g j)ᶜ ∪ Tᶜ) ?_
        (measure_union_null (hslack j) (hσT j))
      intro y hy
      by_contra h
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at h
      apply hy
      exact Set.mem_iUnion.2 ⟨j, Set.mk_mem_prod rfl ⟨h.1, h.2⟩⟩
    rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) hWc
    intro hpW
    apply hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hpW
    obtain ⟨hp1', hp2'⟩ := hj
    rw [Set.mem_singleton_iff] at hp1'
    rw [hp1']
    have hyS : p.2 ∈ S := hTS hp2'.2
    exact mem_subdiffOn_halfSqSubCTransform (mem_cTransformDom_empiricalTargetPot x j).1 hyS
      (cTransformOn_empiricalTargetPot_eq x hyS hp2'.1)

end EmpiricalPlan

/-! ### The stability condition `hstab` from Theorem 2.8 along almost every sample path -/

section Stability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **(9) along one sample path, uniformly on compact sets.** Let `P` satisfy (3) relative to
`S_P` (`PosDensityOnConvex μH P S_P`), let `φ₀` be convex on the interior of `S_P` with
`(Id, ∇φ₀)_# P` the unique optimal plan `π` from `P` to `Q` (Brenier's theorem), and let `x` be
a sample path whose empirical measures converge to `P` in `W₂`. Then there are constants `cₙ`
such that, for every compact `K` in the interior of `S_P`, eventually `K` lies in the domain of
`hₙ = cTransformOn S ψₙ` and `hₙ − (‖·‖² − 2φ₀) − cₙ → 0` uniformly on `K`. -/
theorem exists_forall_isCompact_eventually_abs_cTransformOn_sub_le
    (μH : Measure E) [μH.IsAddHaarMeasure] {P Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    (hQ2 : Integrable (fun y => dist y o ^ 2) Q) {S : Set E} (hS : Q Sᶜ = 0) {SP : Set E}
    (hP : PosDensityOnConvex μH P SP) {φ₀ : E → ℝ} (hφ₀ : ConvexOn ℝ (interior SP) φ₀)
    {π : ProbabilityMeasure (E × E)} (hπ : IsQuadOptimalPlan π P Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' P Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1) {x : ℕ → E}
    (hx : Tendsto (fun n => quadTransportCost (empiricalMeasure (fun j : Fin n => x j)) P)
      atTop (𝓝 0)) :
    ∃ c : ℕ → ℝ, ∀ K : Set E, IsCompact K → K ⊆ interior SP → ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ y ∈ K, y ∈ cTransformDom S (empiricalTargetPot Q n x) ∧
        |cTransformOn S (empiricalTargetPot Q n x) y - (‖y‖ ^ 2 - 2 * φ₀ y) - c n| ≤ ε := by
  classical
  have : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff, Set.isEmpty_coe_sort] at h
    rw [h, Set.compl_empty, measure_univ] at hS
    exact one_ne_zero hS
  have hopt := fun m : ℕ => exists_isQuadOptimalPlan_ae_mem_subdiffOn (n := m + 1) hQ2 hS x
  choose πs hπs hsub using hopt
  have hQs : Tendsto (fun m : ℕ => quadTransportCost
      (empiricalMeasure (fun j : Fin (m + 1) => x j)) P) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 hx
  have hPs : Tendsto (fun _ : ℕ => quadTransportCost Q Q) atTop (𝓝 0) := by
    rw [quadTransportCost_self]; exact tendsto_const_nhds
  obtain ⟨a, ha⟩ := exists_tendsto_sub_of_tendsto_quadTransportCost' μH hP hφ₀ hQs hPs hπs hπ
    huniq hgrad (D := fun m => cTransformDom S (empiricalTargetPot Q (m + 1) x))
    (ψs := fun m => empiricalSamplePot S Q (m + 1) x)
    (fun m => convexOn_halfSqSubCTransform _) hsub
  refine ⟨fun n => -2 * a (n - 1), fun K hK hKA ε hε => ?_⟩
  have hunif := eventually_forall_mem_abs_sub_le_of_convexOn isOpen_interior
    (hφ₀.continuousOn isOpen_interior) (fun m => convexOn_halfSqSubCTransform _) ha hK hKA
    (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hunif
  refine eventually_atTop.2 ⟨N + 1, fun n hn y hy => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hdom, habs⟩ := hN m (by omega) y hy
  refine ⟨hdom, ?_⟩
  simp only [halfSqSubCTransform] at habs
  simp only [Nat.add_sub_cancel]
  have e : cTransformOn S (empiricalTargetPot Q (m + 1) x) y - (‖y‖ ^ 2 - 2 * φ₀ y) -
      -2 * a m = -2 * ((‖y‖ ^ 2 - cTransformOn S (empiricalTargetPot Q (m + 1) x) y) / 2 -
        a m - φ₀ y) := by ring
  rw [e, abs_mul, abs_neg, abs_two]
  linarith

/-- A compact subset of the interior of `S_P` carrying all but `η` of the mass of `P`. -/
theorem exists_isCompact_subset_interior_measureReal_compl_le (μH : Measure E)
    [μH.IsAddHaarMeasure] {P : Measure E} [IsFiniteMeasure P] {SP : Set E}
    (hP : PosDensityOnConvex μH P SP) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ interior SP ∧ P.real Kᶜ ≤ η := by
  obtain ⟨K, hKA, hKc, hKlt⟩ := isOpen_interior.measurableSet.exists_isCompact_sdiff_lt
    (μ := P) (measure_ne_top P _) (ENNReal.ofReal_pos.2 hη).ne'
  refine ⟨K, hKc, hKA, ?_⟩
  have hle : P Kᶜ ≤ P (interior SP)ᶜ + P (interior SP \ K) := by
    refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
    by_cases hzA : z ∈ interior SP
    · exact Or.inr ⟨hzA, hz⟩
    · exact Or.inl hzA
  rw [hP.measure_compl_interior, zero_add] at hle
  exact ENNReal.toReal_le_of_le_ofReal hη.le (hle.trans hKlt.le)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → E}

/-- **The stability hypothesis `hstab` derived** (the paper's (9), p. 940, from Theorem 2.8,
p. 935): for i.i.d. observations whose law `P` satisfies (3), a Brenier potential `φ₀` (convex on
the interior of `S_P`, with `(Id, ∇φ₀)_# P` the unique optimal plan from `P` to `Q`), and almost
sure `W₂` convergence of the empirical measures, the stability hypothesis of
`tendsto_mul_variance_remainder_empiricalTransportCost` holds with `a₀ = ‖·‖² − 2φ₀`. -/
theorem exists_stability_empiricalTransportCost (hXm : ∀ i, Measurable (X i)) (μH : Measure E)
    [μH.IsAddHaarMeasure] {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    (hQ2 : Integrable (fun y => dist y o ^ 2) Q) {S : Set E} (hS : Q Sᶜ = 0) {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀) {π : ProbabilityMeasure (E × E)}
    (hπ : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1)
    (hW2 : ∀ᵐ ω ∂μ, Tendsto (fun n => quadTransportCost
      (empiricalMeasure (fun j : Fin n => X j ω)) (μ.map (X 0))) atTop (𝓝 0)) :
    ∀ η > 0, ∃ K : Set E, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
        y ∈ cTransformDom S (empiricalTargetPot Q n (fun j => X j ω)) ∧
        |cTransformOn S (empiricalTargetPot Q n (fun j => X j ω)) y - (‖y‖ ^ 2 - 2 * φ₀ y) -
          c n| ≤ ε := by
  intro η hη
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    ⟨by rw [Measure.map_apply (hXm 0) MeasurableSet.univ]; simp⟩
  obtain ⟨K, hKc, hKA, hKη⟩ := exists_isCompact_subset_interior_measureReal_compl_le μH hP hη
  refine ⟨K, hKc.measurableSet, ?_, ?_⟩
  · have e : {ω | X 0 ω ∉ K} = X 0 ⁻¹' Kᶜ := rfl
    rw [e, ← map_measureReal_apply (hXm 0) hKc.measurableSet.compl]
    exact hKη
  · filter_upwards [hW2] with ω hω
    obtain ⟨c, hc⟩ := exists_forall_isCompact_eventually_abs_cTransformOn_sub_le μH hQ2 hS hP
      hφ₀ hπ huniq hgrad (x := fun j => X j ω) hω
    exact ⟨c, fun ε hε => hc K hKc hKA ε hε⟩

end Stability

/-! ### Theorems 3.2 and 4.1 for `W₂²(Pₙ, Q)` without the stability hypothesis -/

section StrongLaw

universe u v

/-- **The strong law of large numbers for empirical measures in `W₂`**, stated for a
finite-dimensional real inner product space `E` with its Borel σ-algebra (`InnerProductSpace ℝ E`,
`FiniteDimensional ℝ E`, `BorelSpace E`): for every i.i.d. sequence `X₀, X₁, …` with values in
`E` and a finite second moment, almost surely `W₂²(Pₙ, P) → 0`, where
`Pₙ = n⁻¹ ∑_{j<n} δ_{Xⱼ}` and `P` is the law of `X₀`. Here `W₂²` is `quadTransportCost`, the
infimum of `∫ ‖x − y‖² dπ` over couplings.

It holds for every such `E`: it is proved as `empiricalQuadStrongLaw` in
`EmpiricalProcess.Literature.DelBarrioLoubesQuadStrongLaw` (by a quantization coupling and the
strong law of large numbers, for separable normed groups). The classical route: by Varadarajan's
theorem (R. M. Dudley, *Real Analysis and Probability*, Cambridge University Press, 2002,
Theorem 11.4.1, p. 399) `Pₙ → P` weakly almost surely on a separable metric space; by the strong
law of large numbers for i.i.d. real variables with finite mean (Dudley 2002, Theorem 8.3.5,
p. 263) `∫ ‖x − o‖² dPₙ → ∫ ‖x − o‖² dP` almost surely; and on a Polish space `W₂` convergence is
equivalent to weak convergence together with convergence of second moments (C. Villani,
*Optimal Transport: Old and New*, Springer, 2009, Theorem 6.9 and Definition 6.8 (i), p. 96).
del Barrio and Loubes use it in the proof of Theorem 3.2 (p. 940, "with probability one,
`W₂(Pₙ, P) → 0`"). For `n = 0` the empirical measure is `0` and the cost is `∞`, which does not
affect the limit. -/
def EmpiricalQuadStrongLaw (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → E), (∀ i, Measurable (X i)) → iIndepFun X μ →
    (∀ i, IdentDistrib (X i) (X 0) μ μ) → (∃ o : E, Integrable (fun ω => dist (X 0 ω) o ^ 2) μ) →
    ∀ᵐ ω ∂μ, Tendsto (fun n => quadTransportCost
      (empiricalMeasure (fun j : Fin n => X j ω)) (μ.map (X 0))) atTop (𝓝 0)

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A finite moment of order `q ≥ 2` gives a finite second moment. -/
private theorem integrable_sq_of_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) {q : ℝ}
    (hq : 2 ≤ q) (hfq : Integrable (fun ω => f ω ^ q) μ) : Integrable (fun ω => f ω ^ 2) μ := by
  refine Integrable.mono' ((integrable_const 1).add hfq) (hfm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hq0 : 0 ≤ f ω ^ q := Real.rpow_nonneg (hf0 ω) q
  by_cases h1 : f ω ≤ 1
  · have : f ω ^ 2 ≤ 1 := pow_le_one₀ (hf0 ω) h1
    simp only [Pi.add_apply]
    linarith
  · rw [not_le] at h1
    have : f ω ^ (2 : ℝ) ≤ f ω ^ q := Real.rpow_le_rpow_of_exponent_le h1.le hq
    rw [Real.rpow_two] at this
    simp only [Pi.add_apply]
    linarith

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → E}

/-- The hypotheses shared by the main theorems below, with `hstab` discharged. -/
theorem empiricalTransportCost_brenier_hyps (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀) {π : ProbabilityMeasure (E × E)}
    (hπ : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1)
    (hlaw : EmpiricalQuadStrongLaw.{u, v} E) :
    ∀ η > 0, ∃ K : Set E, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
        y ∈ cTransformDom S (empiricalTargetPot Q n (fun j => X j ω)) ∧
        |cTransformOn S (empiricalTargetPot Q n (fun j => X j ω)) y - (‖y‖ ^ 2 - 2 * φ₀ y) -
          c n| ≤ ε := by
  obtain ⟨hQ2, -⟩ := empiricalTransportCost_clt_hyps hXm hident hp hQq hPq
  have hP2 : Integrable (fun ω => dist (X 0 ω) o ^ 2) μ :=
    integrable_sq_of_rpow ((hXm 0).dist measurable_const) (fun _ => dist_nonneg)
      (by linarith) hPq
  exact exists_stability_empiricalTransportCost hXm μH hQ2 hS hP hφ₀ hπ huniq hgrad
    (hlaw Ω μ X hXm hX hident ⟨o, hP2⟩)

/-- **Theorem 3.2** (p. 940) **for `W₂²(Pₙ, Q)` with unbounded supports, stability derived**:
for i.i.d. `X₀, X₁, …` in a finite-dimensional real inner product space, `Q` with a set `S`
carrying it, moments of order `2p > 4` of `P` (the law of `X₀`) and `Q`, `P` satisfying (3)
relative to a convex `S_P` (`PosDensityOnConvex`), and a Brenier potential `φ₀` (convex on the
interior of `S_P`, with `π = (Id, ∇φ₀)_# P` the unique optimal plan from `P` to `Q`), with
`a₀ = ‖·‖² − 2φ₀` measurable and `E|a₀(X₀)|^p < ∞`: given the strong law of large numbers for
empirical measures in `W₂` (`EmpiricalQuadStrongLaw`, a hypothesis here, proved as
`empiricalQuadStrongLaw`),
`n Var (W₂²(Pₙ, Q) − n⁻¹ ∑ a₀(Xⱼ)) → 0`. -/
theorem tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hφ₀m : Measurable φ₀)
    (ha₀p : Integrable (fun ω => |‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω)| ^ p) μ)
    {π : ProbabilityMeasure (E × E)} (hπ : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1)
    (hlaw : EmpiricalQuadStrongLaw.{u, v} E) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder (empiricalTransportCost Q)
      (fun y => ‖y‖ ^ 2 - 2 * φ₀ y) n (fun j => X j ω) - ∫ ω', remainder
        (empiricalTransportCost Q) (fun y => ‖y‖ ^ 2 - 2 * φ₀ y) n (fun j => X j ω') ∂μ) ^ 2
          ∂μ) atTop (𝓝 0) :=
  tendsto_mul_variance_remainder_empiricalTransportCost hXm hX hident hp hQq hPq hS
    ((continuous_norm.measurable.pow_const 2).sub (hφ₀m.const_mul 2)) ha₀p
    (empiricalTransportCost_brenier_hyps hXm hX hident hp hQq hPq hS μH hP hφ₀ hπ huniq hgrad
      hlaw)

/-- **Theorem 4.1** (p. 944), **variance limit, for `W₂²(Pₙ, Q)` with unbounded supports,
stability derived**: under the hypotheses of
`tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier`,
`n Var W₂²(Pₙ, Q) → Var(‖X₀‖² − 2φ₀(X₀)) = σ²(P, Q)`. -/
theorem tendsto_mul_variance_empiricalTransportCost_of_brenier
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hφ₀m : Measurable φ₀)
    (ha₀p : Integrable (fun ω => |‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω)| ^ p) μ)
    {π : ProbabilityMeasure (E × E)} (hπ : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1)
    (hlaw : EmpiricalQuadStrongLaw.{u, v} E) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      Var[fun ω => empiricalTransportCost Q n (fun j => X j ω); μ]) atTop
      (𝓝 (Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ])) :=
  tendsto_mul_variance_empiricalTransportCost (a₀ := fun y => ‖y‖ ^ 2 - 2 * φ₀ y) hXm hX hident
    hp hQq hPq hS ((continuous_norm.measurable.pow_const 2).sub (hφ₀m.const_mul 2)) ha₀p
    (empiricalTransportCost_brenier_hyps hXm hX hident hp hQq hPq hS μH hP hφ₀ hπ huniq hgrad
      hlaw)

/-- **Theorem 4.1** (p. 944), **CLT, for `W₂²(Pₙ, Q)` with unbounded supports, stability
derived**: under the hypotheses of
`tendsto_mul_variance_remainder_empiricalTransportCost_of_brenier`,
`√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, σ²(P, Q))`, `σ²(P, Q) = Var(‖X₀‖² − 2φ₀(X₀))`. -/
theorem tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hφ₀m : Measurable φ₀)
    (ha₀p : Integrable (fun ω => |‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω)| ^ p) μ)
    {π : ProbabilityMeasure (E × E)} (hπ : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1)
    (hlaw : EmpiricalQuadStrongLaw.{u, v} E)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      (Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (empiricalTransportCost Q n (fun j => X j ω) -
        ∫ ω', empiricalTransportCost Q n (fun j => X j ω') ∂μ)) atTop Y (fun _ => μ) P' :=
  tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub
    (a₀ := fun y => ‖y‖ ^ 2 - 2 * φ₀ y) hXm hX hident hp hQq hPq hS
    ((continuous_norm.measurable.pow_const 2).sub (hφ₀m.const_mul 2)) ha₀p
    (empiricalTransportCost_brenier_hyps hXm hX hident hp hQq hPq hS μH hP hφ₀ hπ huniq hgrad
      hlaw) hY

end StrongLaw

/-! ### Non-vacuity: `W₂²(Pₙ, P)` for Gaussian observations -/

section GaussianExample

/-- A Gaussian law has finite moments of order six. -/
theorem integrable_dist_rpow_six_gaussianReal (m : ℝ) :
    Integrable (fun y : ℝ => dist y 0 ^ (2 * 3 : ℝ)) (gaussianReal m 1) := by
  have h := (memLp_id_gaussianReal (μ := m) (v := 1) 6).integrable_norm_rpow
    (by norm_num) (by simp)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [id, Real.norm_eq_abs, Real.dist_eq, sub_zero]
  norm_num

/-- The Gaussian law `N(1, 1)` satisfies condition (3) on the whole line. -/
theorem posDensityOnConvex_gaussianReal_one :
    PosDensityOnConvex (volume : Measure ℝ) (gaussianReal 1 1) Set.univ :=
  ⟨convex_univ, by simp, ⟨gaussianPDF 1 1, measurable_gaussianPDF 1 1,
    gaussianReal_of_var_ne_zero 1 one_ne_zero, fun x _ => gaussianPDF_pos 1 one_ne_zero x⟩⟩

/-- **Non-vacuity with a nonzero remainder**: for i.i.d. `N(1, 1)` observations and
`Q = P = N(1, 1)`, given the strong law for empirical measures in `W₂` (a hypothesis here,
proved as `empiricalQuadStrongLaw`), every hypothesis
of `tendsto_mul_variance_empiricalTransportCost_of_brenier` is discharged (condition
(3), sixth moments, the Brenier potential `φ₀ = ‖·‖²/2` with the diagonal plan, which is the
unique optimal plan), and `tendsto_mul_variance_empiricalTransportCost_of_brenier` gives
`n Var W₂²(Pₙ, P) → 0`. Here `a₀ = ‖·‖² − 2φ₀ = 0`, so the remainder is the nonlinear statistic
`W₂²(Pₙ, P)` itself (positive for every sample when `n ≥ 1`, since `Pₙ` is then discrete and `P`
is not); the limit variance `σ²(P, P)` is `0`. -/
theorem tendsto_mul_variance_empiricalTransportCost_self_gaussian
    (hlaw : EmpiricalQuadStrongLaw.{0, 0} ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      Var[fun ω : ℕ → ℝ => empiricalTransportCost (gaussianReal 1 1) n (fun j => ω j);
        iidGaussianLaw]) atTop (𝓝 0) := by
  obtain ⟨hXm, hX, hident, hmap⟩ := iidGaussianLaw_hyps
  have hzero : (fun ω : ℕ → ℝ => ‖ω 0‖ ^ 2 - 2 * (‖ω 0‖ ^ 2 / 2)) = fun _ => 0 := by
    funext ω; ring
  have h := tendsto_mul_variance_empiricalTransportCost_of_brenier
    (X := fun i (ω : ℕ → ℝ) => ω i) (Q := gaussianReal 1 1) (o := 0) (p := 3)
    (φ₀ := fun x : ℝ => ‖x‖ ^ 2 / 2) (π := diagPlan (gaussianReal 1 1)) (S := Set.univ)
    hXm hX hident (by norm_num) (integrable_dist_rpow_six_gaussianReal 1)
    iidGaussianLaw_sixth_moment (by simp) volume (by rw [hmap]; exact
      posDensityOnConvex_gaussianReal_one)
    (convexOn_halfSqNorm _ convex_univ.interior) (by fun_prop)
    (by
      refine (integrable_zero _ _ _).congr (Eventually.of_forall fun ω => ?_)
      show (0 : ℝ) = |‖ω 0‖ ^ 2 - 2 * (‖ω 0‖ ^ 2 / 2)| ^ (3 : ℝ)
      rw [show ‖ω 0‖ ^ 2 - 2 * (‖ω 0‖ ^ 2 / 2) = 0 by ring]
      simp) (by rw [hmap]; exact isQuadOptimalPlan_map_diag _)
    (fun π' hπ' => by rw [hmap] at hπ'; exact eq_map_diag_of_isQuadOptimalPlan hπ')
    (by
      have hm : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
      show ∀ᵐ p ∂((gaussianReal 1 1).map fun x => (x, x)), _
      simp_rw [gradient_halfSqNorm]
      rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_snd measurable_fst)]
      exact Eventually.of_forall fun x => rfl)
    hlaw
  have hv : Var[fun _ : ℕ → ℝ => (0 : ℝ); iidGaussianLaw] = 0 := variance_zero _
  rw [hzero, hv] at h
  exact h

end GaussianExample

/-! ### Non-vacuity with a nondegenerate limit for `v ≠ 0`: a translated Gaussian target -/

section ShiftExample

/-- The gradient of `‖x‖²/2 + ⟪v, x⟫` is `x + v`. -/
theorem gradient_halfSqNorm_add_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v x : E) : gradient (fun x : E => ‖x‖ ^ 2 / 2 + ⟪v, x⟫) x = x + v := by
  have h1 : HasFDerivAt (fun x : E => ‖x‖ ^ 2 / 2) (innerSL ℝ x) x := by
    have h2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (1 / 2 : ℝ)
    convert h2 using 1
    · funext y; ring
    · ext w; simp
  have h : HasFDerivAt (fun x : E => ‖x‖ ^ 2 / 2 + ⟪v, x⟫) (innerSL ℝ x + innerSL ℝ v) x :=
    h1.add (innerSL ℝ v).hasFDerivAt
  refine ext_inner_right ℝ fun w => ?_
  simp [gradient, InnerProductSpace.toDual_symm_apply, h.fderiv, inner_add_left]

/-- **Uniqueness of the optimal plan for a translation on `ℝ`**: if `P` has a finite second
moment, the only optimal plan from `P` to `P` translated by `v` is `(Id, Id + v)_# P`. -/
theorem eq_map_add_of_isQuadOptimalPlan {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP2 : Integrable (fun x => x ^ 2) P) (v : ℝ) {π' : Measure (ℝ × ℝ)}
    (h : IsQuadOptimalPlan π' P (P.map fun x => x + v)) :
    π' = P.map fun x => (x, x + v) := by
  have hP1 : Integrable id P :=
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hP2).integrable one_le_two
  have hmv : Measurable fun x : ℝ => x + v := by fun_prop
  have hQ1 : Integrable id (P.map fun x => x + v) :=
    (integrable_map_measure aestronglyMeasurable_id hmv.aemeasurable).2
      (hP1.add (integrable_const v))
  have hQe : ∫ y, id y ∂(P.map fun x => x + v) = ∫ x, x ∂P + v := by
    rw [integral_map hmv.aemeasurable aestronglyMeasurable_id]
    simp only [id]
    rw [integral_add (f := fun x : ℝ => x) hP1 (integrable_const v)]
    simp
  have hopt := isQuadOptimalPlan_shiftPlan P hP1 0 v
  rw [map_add_zero] at hopt
  have hcost : quadPlanCost π' = ENNReal.ofReal (v ^ 2) := by
    rw [h.2, ← hopt.2, quadPlanCost_shiftPlan, zero_sub, enorm_neg, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have : IsProbabilityMeasure π' := h.1.isProbabilityMeasure
  set g : ℝ × ℝ → ℝ := fun p => p.1 - p.2 with hg
  obtain ⟨h1i, h1⟩ := h.1.integral_fst hP1
  obtain ⟨h2i, h2⟩ := h.1.integral_snd hQ1
  have hgi : Integrable g π' := h1i.sub h2i
  have hge : ∫ p, g p ∂π' = -v := by
    have e1 := integral_sub h1i h2i
    simp only [id] at e1 h1 h2 hQe
    rw [hg]
    simp only
    rw [e1, h1, h2, hQe]
    ring
  have hlin : ∫⁻ p, ENNReal.ofReal (g p ^ 2) ∂π' = quadPlanCost π' := by
    rw [quadPlanCost]
    congr 1
    funext p
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hgm : Measurable g := by rw [hg]; fun_prop
  have hfi : Integrable (fun p => g p ^ 2) π' := by
    refine ⟨(hgm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have e : ∫⁻ p, ‖g p ^ 2‖ₑ ∂π' = ∫⁻ p, ENNReal.ofReal (g p ^ 2) ∂π' := by
      congr 1
      funext p
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [e, hlin, hcost]
    exact ENNReal.ofReal_lt_top
  have hfe : ∫ p, g p ^ 2 ∂π' = v ^ 2 := by
    have e := ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun p => sq_nonneg _)
    rw [hlin, hcost] at e
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun p => sq_nonneg _)
      (sq_nonneg v)).1 e
  have e : (fun p => (g p + v) ^ 2) = fun p => g p ^ 2 + (2 * v * g p + v ^ 2) := by
    funext p; ring
  have hsqi : Integrable (fun p => (g p + v) ^ 2) π' := by
    rw [e]; exact hfi.add ((hgi.const_mul (2 * v)).add (integrable_const _))
  have hsq : ∫ p, (g p + v) ^ 2 ∂π' = 0 := by
    have i1 : Integrable (fun p => 2 * v * g p) π' := hgi.const_mul (2 * v)
    rw [e, integral_add (f := fun p => g p ^ 2) (g := fun p => 2 * v * g p + v ^ 2) hfi
      (i1.add (integrable_const _)),
      integral_add (f := fun p => 2 * v * g p) (g := fun _ => v ^ 2) i1 (integrable_const _),
      integral_const_mul, hfe, hge]
    simp
    ring
  have hae := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg (g p + v)) hsqi).1 hsq
  have hm : Measurable fun x : ℝ => (x, x + v) := measurable_id.prodMk hmv
  have hshift : (fun p : ℝ × ℝ => p) =ᵐ[π'] fun p => (p.1, p.1 + v) := by
    filter_upwards [hae] with p hp
    have h0 : p.1 - p.2 + v = 0 := pow_eq_zero_iff two_ne_zero |>.1 hp
    exact Prod.ext rfl (by simp only; linarith)
  calc π' = π'.map (fun p : ℝ × ℝ => p) := Measure.map_id.symm
    _ = π'.map (fun p : ℝ × ℝ => (p.1, p.1 + v)) := Measure.map_congr hshift
    _ = (π'.map Prod.fst).map (fun x => (x, x + v)) := by
        rw [Measure.map_map hm measurable_fst]; rfl
    _ = P.map (fun x => (x, x + v)) := by rw [h.1.map_fst]

/-- **Non-vacuity with a nonzero remainder and, for `v ≠ 0`, a nondegenerate limit**: for
i.i.d. `N(1, 1)`
observations, the target `Q = N(1, 1)` translated by `v`, and the Brenier potential
`φ₀(x) = x²/2 + v x` (optimal map `x ↦ x + v`, whose plan is the unique optimal plan by
`eq_map_add_of_isQuadOptimalPlan`), every hypothesis of
`tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier` except the strong law
(proved as `empiricalQuadStrongLaw`) is discharged, and
`√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, 4v²)`, with `a₀ = ‖·‖² − 2φ₀ = −2v·`. The limit
`N(0, 4v²)` is nondegenerate exactly when `v ≠ 0`; for `v = 0` it is the point mass at `0`.
The statistic `W₂²(Pₙ, Q)` is not linear in the sample. -/
theorem tendstoInDistribution_empiricalTransportCost_shift_gaussian
    (hlaw : EmpiricalQuadStrongLaw.{0, 0} ℝ) (v : ℝ) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (4 * v ^ 2).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) => Real.sqrt n *
      (empiricalTransportCost ((gaussianReal 1 1).map fun x => x + v) n (fun j => ω j) -
        ∫ ω', empiricalTransportCost ((gaussianReal 1 1).map fun x => x + v) n
          (fun j => ω' j) ∂iidGaussianLaw)) atTop Y (fun _ => iidGaussianLaw) P' := by
  obtain ⟨hXm, hX, hident, hmap⟩ := iidGaussianLaw_hyps
  obtain ⟨h3, -, hvar⟩ := iidGaussianLaw_moments
  set P := gaussianReal 1 1 with hP
  have hmv : Measurable fun x : ℝ => x + v := by fun_prop
  have : IsProbabilityMeasure (P.map fun x => x + v) :=
    ⟨by rw [Measure.map_apply hmv MeasurableSet.univ]; simp⟩
  have hinner : ∀ y : ℝ, ⟪v, y⟫ = v * y := fun y => by simp [mul_comm]
  have ha₀ : ∀ y : ℝ, ‖y‖ ^ 2 - 2 * (‖y‖ ^ 2 / 2 + ⟪v, y⟫) = -2 * v * y := fun y => by
    rw [hinner]; ring
  have hP2 : Integrable (fun x : ℝ => x ^ 2) P :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).1 (memLp_id_gaussianReal 2)
  have hP1 : Integrable id P :=
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hP2).integrable one_le_two
  have hopt := isQuadOptimalPlan_shiftPlan P hP1 0 v
  rw [map_add_zero] at hopt
  have hplan : ((shiftPlan P 0 v : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) =
      P.map fun x => (x, x + v) := by
    simp [shiftPlan]
  have hVar : Var[fun ω : ℕ → ℝ => ‖ω 0‖ ^ 2 - 2 * (‖ω 0‖ ^ 2 / 2 + ⟪v, ω 0⟫);
      iidGaussianLaw] = 4 * v ^ 2 := by
    simp_rw [ha₀]
    rw [variance_const_mul, hvar]
    ring
  have hY' : HasLaw Y (gaussianReal 0 (Var[fun ω : ℕ → ℝ =>
      ‖ω 0‖ ^ 2 - 2 * (‖ω 0‖ ^ 2 / 2 + ⟪v, ω 0⟫); iidGaussianLaw]).toNNReal) P' := by
    rw [hVar]; exact hY
  refine tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub_of_brenier
    (X := fun i (ω : ℕ → ℝ) => ω i) (o := 0) (p := 3) (S := Set.univ)
    (φ₀ := fun x : ℝ => ‖x‖ ^ 2 / 2 + ⟪v, x⟫) (π := shiftPlan P 0 v)
    hXm hX hident (by norm_num) ?_ iidGaussianLaw_sixth_moment (by simp) volume
    (by rw [hmap]; exact posDensityOnConvex_gaussianReal_one)
    ((convexOn_halfSqNorm _ convex_univ.interior).add
      ((innerSL ℝ v).toLinearMap.convexOn convex_univ.interior)) (by fun_prop) ?_
    (by rw [hmap]; exact hopt) ?_ ?_ hlaw hY'
  · rw [hP, gaussianReal_map_add_const]
    exact integrable_dist_rpow_six_gaussianReal _
  · refine (h3.const_mul ((2 * |v|) ^ (3 : ℝ))).congr (Eventually.of_forall fun ω => ?_)
    show (2 * |v|) ^ (3 : ℝ) * |ω 0| ^ (3 : ℝ) =
      |‖ω 0‖ ^ 2 - 2 * (‖ω 0‖ ^ 2 / 2 + ⟪v, ω 0⟫)| ^ (3 : ℝ)
    rw [ha₀, ← Real.mul_rpow (by positivity) (abs_nonneg _)]
    congr 1
    rw [abs_mul, abs_mul, abs_neg, abs_two]
  · intro π' hπ'
    rw [hmap] at hπ'
    rw [eq_map_add_of_isQuadOptimalPlan hP2 v hπ', hplan]
  · rw [hplan]
    have hm : Measurable fun x : ℝ => (x, x + v) := measurable_id.prodMk hmv
    simp_rw [gradient_halfSqNorm_add_inner]
    rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_snd
      (measurable_fst.add_const v))]
    exact Eventually.of_forall fun x => rfl

end ShiftExample

end EmpiricalProcess.DelBarrioLoubes
