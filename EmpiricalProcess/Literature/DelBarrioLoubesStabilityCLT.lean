/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesStability
import EmpiricalProcess.Literature.DelBarrioLoubesGradientStability
import Mathlib.Probability.StrongLaw

/-!
# del Barrio and Loubes (2019): the stability condition `hstab` from Theorem 2.8

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

The abstract Theorems 3.2 and 4.1 (`tendsto_mul_variance_remainder`,
`tendstoInDistribution_sqrt_mul_sub`) take the stability hypothesis `hstab`: the averaged
sandwich increments `n⁻¹ ∑_{i<n} E incr` tend to `0`. In the proof of Theorem 3.2 (pp. 940–942)
the paper obtains the corresponding condition (10) from the almost sure convergence (9) of the
centred optimal potentials, which is Theorem 2.8 (p. 935) applied along almost every sample path
(`W₂(Pₙ, P) → 0` almost surely). This file follows that route:

* the potential differences `pdiff a a₀ (θ̂ₙ)` converge, up to constants, uniformly on a set `G`
  of full measure, almost surely (the abstract form of (9)) ⟹ `hstab`;
* pointwise convergence on a totally bounded `G` with a common Lipschitz bound ⟹ uniform
  convergence on `G`;
* Theorem 2.8 (`exists_tendsto_sub_of_tendsto_plan`), applied along almost every path directly
  on the `P` side (reference measure `P` satisfying (3), empirical measures `Pₙ` in place of
  `Qₙ`), supplies the pointwise convergence on the interior of the support of `P`. This is a
  deviation: the paper (proof of Theorem 3.2, p. 940) applies Theorem 2.8 with reference measure
  `Q`, `Qₙ = Q` and targets `Pₙ`, and passes to the `P` side through the conjugates,
  `φₙ = ψₙ*` evaluated at `∇ψ₀`, to obtain (9). The direct route is valid because Theorem 3.2
  assumes that `P` satisfies (3).

## Main declarations

* `integral_sample_comp_perm` — exchangeability: expectations of measurable functions of an
  i.i.d. sequence are invariant under permutations of the indices.
* `incr_eq_incrFirst_add` and `integral_incr_eq_two_mul` — the two summands of `incr` have equal
  expectations (swap `Xᵢ` and `X_{n+i}`), so `E incr = 2 E (Δₙ(Xᵢ) − Δₙ(X_{n+i}))²` with
  `Δₙ = pdiff a a₀ θ̂ₙ`; this is the paper's identity `½ E(Z − Zᵢ)² = E(Z − Zᵢ)²₊`.
* `tendsto_avg_integral_incr_of_ae_uniform` — **`hstab` from (9) in uniform form**: i.i.d.
  observations, measurable `θ̂ₙ` depending on the first `n` coordinates, bounded `a` and `a₀`,
  and, almost surely, constants `cₙ` with `sup_{y ∈ G} |Δₙ(y) − cₙ| → 0` for a measurable `G`
  carrying the law of `X₀`.
* `eventually_forall_abs_sub_le_of_lipschitzOnWith` — pointwise convergence on a totally bounded
  set with a common Lipschitz constant is uniform.
* `tendsto_avg_integral_incr_of_tendsto_plan` — **`hstab` from Theorem 2.8**: on `E`
  finite-dimensional, if the law `P` of `X₀` satisfies (3) relative to a bounded `S`, and almost
  every path carries plans `πₙ → π = (Id, ∇ψ)_# P` concentrated on the graphs of `∂ψₙ` with
  `Δₙ = κ (ψₙ − ψ)` and `Δₙ` `L`-Lipschitz on the interior of `S`, then `hstab` holds.
  `tendsto_avg_integral_incr_of_tendsto_quadTransportCost` replaces the plan convergence by
  `W₂` convergence of the empirical measures, optimality and uniqueness of the plans
  (`QuadPlanStabilityAt`).
* `tendstoInDistribution_sqrt_mul_sub_of_ae_uniform`,
  `tendstoInDistribution_sqrt_mul_sub_of_tendsto_plan`,
  `tendsto_mul_variance_remainder_of_tendsto_plan` — Theorems 3.2 and 4.1 (first assertion) in
  abstract form with `hstab` discharged by these routes.
* Non-vacuity: `tendsto_avg_integral_incr_quadMean_ae_uniform` and
  `tendstoInDistribution_quadMean_ae_uniform` (the quadratic functional `α m̂ₙ² + β m̂ₙ + γ`,
  uniform convergence by the strong law of large numbers, `ae_uniform_quadMean_Icc`);
  `tendsto_avg_integral_incr_quadMean_tendsto_plan` and
  `tendstoInDistribution_quadMean_tendsto_plan` (the same functional of observations uniform on
  `[0, 1]`, with `ψₙ(y) = y²/2 + (m̂ₙ − p) y` and plans `πₙ = (Id, Id + m̂ₙ − p)_# P` that
  converge but are not constant; every hypothesis of
  `tendsto_avg_integral_incr_of_tendsto_plan` is verified along almost every path,
  `ae_path_quadMean_clampUnitIcc`); `tendsto_avg_integral_incr_quadMean_tendsto_quadTransportCost`
  (the same under `W₂` convergence, with translated measures and optimal translation plans).
  The remainder of the quadratic functional is not affine in the
  sample when `α ≠ 0`, and the limit law is nondegenerate when `2αp + β ≠ 0`.

## Relation to the paper, deviations, and what remains

* **Route and strength.** The paper proves (10) from the almost sure convergence (9) and uniform
  integrability via moments of order `4 + δ` (pp. 941–942), with unbounded supports. Here
  `a` and `a₀` are bounded (bounded supports, as in the rest of the abstract framework) and the
  convergence is required uniformly on `G`, which follows from Theorem 2.8 for potentials with a
  common Lipschitz constant on the bounded interior of the support (for the quadratic cost with
  bounded supports, a convex potential `ψ(x) = sup_{y ∈ supp Q} (⟪x, y⟫ − ψ*(y))` on the `P` side
  is `sup_{supp Q} ‖y‖`-Lipschitz, so `pdiff = −2(ψₙ − ψ)` is `4 sup_{supp Q} ‖y‖`-Lipschitz on
  `S`). Theorem 2.10 and Remark 2.9 are not needed on this route: the `L²`
  convergence of Theorem 2.10 is replaced by bounded convergence, and gradients do not enter
  `incr`.
* **Hypotheses beyond the paper's.** Measurability of `θ̂ₙ` and of `(θ, y) ↦ a θ y` (a measurable
  selection of optimal potentials is not addressed by the paper); `θ̂ₙ` depends on the first `n`
  observations only.
* **The concrete transport cost.** Theorems 3.2 and 4.1 for `Tₙ = W₂²(Pₙ, Q)` itself, with
  bounded supports, are in `EmpiricalProcess.Literature.DelBarrioLoubesEmpiricalCLT`, by the
  compact route of `EmpiricalProcess.Literature.DelBarrioLoubesStability` (dual representation
  over a compact space of Lipschitz potentials, a measurable optimal selection, uniqueness of the
  population potential up to a constant). Along the route of this file one would still need:
  almost sure `W₂(Pₙ, P) → 0` (a strong law in `W₂`); the concentration of optimal plans on
  the graphs of subdifferentials of the potentials and the form `(Id, ∇ψ)_# P` of the limit plan
  and its uniqueness (Villani (2003), *Topics in Optimal Transportation*, Theorem 2.12). None of
  these is derived here. The stability of optimal plans is proved, with no moment condition, in
  `EmpiricalProcess.Literature.DelBarrioLoubesPlanStability` (`quadPlanStabilityAt`,
  `quadPlanStability`), where `tendsto_avg_integral_incr_of_tendsto_quadTransportCost'` drops
  it from the path hypothesis.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal RealInnerProductSpace

/-! ### Exchangeability and the two summands of `incr` -/

section Exchange

variable {𝒳 Θ : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

omit [IsProbabilityMeasure μ] in
/-- The law of an i.i.d. sequence is invariant under permutations of the indices. -/
theorem map_sample_comp_perm (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (σ : Equiv.Perm ℕ) :
    μ.map (fun ω j => X (σ j) ω) = μ.map (fun ω j => X j ω) := by
  rw [(hX.precomp σ.injective).map_fun_eq_infinitePi_map (fun i => hXm (σ i)),
    hX.map_fun_eq_infinitePi_map hXm]
  congr 1
  funext i
  rw [(hident (σ i)).map_eq, (hident i).map_eq]

omit [IsProbabilityMeasure μ] in
/-- **Exchangeability**: `E F(X ∘ σ) = E F(X)` for an i.i.d. sequence `X`, a permutation `σ` of
the indices and a measurable `F`. -/
theorem integral_sample_comp_perm (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {F : (ℕ → 𝒳) → ℝ} (hF : Measurable F)
    (σ : Equiv.Perm ℕ) :
    ∫ ω, F (fun j => X (σ j) ω) ∂μ = ∫ ω, F (fun j => X j ω) ∂μ := by
  have h1 : Measurable fun ω j => X (σ j) ω := measurable_pi_iff.2 fun j => hXm (σ j)
  have h2 : Measurable fun ω j => X j ω := measurable_pi_iff.2 hXm
  rw [← integral_map h1.aemeasurable hF.aestronglyMeasurable,
    ← integral_map h2.aemeasurable hF.aestronglyMeasurable, map_sample_comp_perm hXm hX hident σ]

/-- The first summand of `incr` with the independent copy `x (n + i)`:
`(Δ(x i) − Δ(x (n + i)))²`, `Δ = pdiff a a₀ (θhat n x)`. -/
noncomputable def incrFirst (a : Θ → 𝒳 → ℝ) (a₀ : 𝒳 → ℝ) (θhat : ℕ → (ℕ → 𝒳) → Θ)
    (n i : ℕ) (x : ℕ → 𝒳) : ℝ :=
  (pdiff a a₀ (θhat n x) (x i) - pdiff a a₀ (θhat n x) (x (n + i))) ^ 2

variable {a : Θ → 𝒳 → ℝ} {a₀ : 𝒳 → ℝ} {θhat : ℕ → (ℕ → 𝒳) → Θ}

omit [MeasurableSpace 𝒳] in
/-- If `θhat n` depends only on the first `n` coordinates, the second summand of `incr` is the
first summand at the sample with coordinates `i` and `n + i` swapped. -/
theorem incr_eq_incrFirst_add (hθd : ∀ n, DependsOn (θhat n) (range n : Set ℕ)) {n i : ℕ}
    (hi : i < n) (x : ℕ → 𝒳) :
    incr a a₀ θhat n i x (x (n + i)) =
      incrFirst a a₀ θhat n i x + incrFirst a a₀ θhat n i (x ∘ Equiv.swap i (n + i)) := by
  have hne : i ≠ n + i := by omega
  have hθ : θhat n (x ∘ Equiv.swap i (n + i)) = θhat n (Function.update x i (x (n + i))) := by
    refine hθd n fun j hj => ?_
    have hj' : j < n := by simpa using hj
    rcases eq_or_ne j i with rfl | hji
    · simp [Equiv.swap_apply_left]
    · have hjn : j ≠ n + i := by omega
      simp [Function.update_of_ne hji, Equiv.swap_apply_of_ne_of_ne hji hjn]
  simp only [incr, incrFirst, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, hθ]

variable [MeasurableSpace Θ]

theorem measurable_incrFirst (hθm : ∀ n, Measurable (θhat n))
    (ham : Measurable (Function.uncurry a)) (ha₀m : Measurable a₀) (n i : ℕ) :
    Measurable (incrFirst a a₀ θhat n i) := by
  have hp : ∀ j, Measurable fun x : ℕ → 𝒳 => pdiff a a₀ (θhat n x) (x j) := fun j =>
    (ham.comp ((hθm n).prodMk (measurable_pi_apply j))).sub (ha₀m.comp (measurable_pi_apply j))
  exact ((hp i).sub (hp (n + i))).pow_const 2

omit [MeasurableSpace 𝒳] [MeasurableSpace Θ] in
theorem incrFirst_le {K : ℝ} (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K) (n i : ℕ)
    (x : ℕ → 𝒳) : incrFirst a a₀ θhat n i x ≤ (4 * K) ^ 2 := by
  have hp : ∀ θ y, |pdiff a a₀ θ y| ≤ 2 * K := fun θ y => by
    simp only [pdiff]
    linarith [abs_sub (a θ y) (a₀ y), haK θ y, ha₀K y]
  have h := abs_sub (pdiff a a₀ (θhat n x) (x i)) (pdiff a a₀ (θhat n x) (x (n + i)))
  have h' : |pdiff a a₀ (θhat n x) (x i) - pdiff a a₀ (θhat n x) (x (n + i))| ≤ 4 * K := by
    linarith [hp (θhat n x) (x i), hp (θhat n x) (x (n + i))]
  exact abs_sq_le_of_le h' |>.trans' (le_abs_self _)

theorem integrable_incrFirst (hXm : ∀ i, Measurable (X i)) (hθm : ∀ n, Measurable (θhat n))
    (ham : Measurable (Function.uncurry a)) (ha₀m : Measurable a₀) {K : ℝ}
    (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K) (n i : ℕ) (σ : Equiv.Perm ℕ) :
    Integrable (fun ω => incrFirst a a₀ θhat n i (fun j => X (σ j) ω)) μ := by
  have hs : Measurable fun ω j => X (σ j) ω := measurable_pi_iff.2 fun j => hXm (σ j)
  refine integrable_of_abs_le ((measurable_incrFirst hθm ham ha₀m n i).comp hs)
    (C := (4 * K) ^ 2) fun ω => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact incrFirst_le haK ha₀K n i _

/-- The integrability hypothesis `hint` of the abstract theorems, from measurability and
boundedness. -/
theorem integrable_incr (hXm : ∀ i, Measurable (X i)) (hθm : ∀ n, Measurable (θhat n))
    (hθd : ∀ n, DependsOn (θhat n) (range n : Set ℕ)) (ham : Measurable (Function.uncurry a))
    (ha₀m : Measurable a₀) {K : ℝ} (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K) :
    ∀ n, ∀ i < n,
      Integrable (fun ω => incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω)) μ := by
  intro n i hi
  have e : (fun ω => incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω)) = fun ω =>
      incrFirst a a₀ θhat n i (fun j => X ((1 : Equiv.Perm ℕ) j) ω) +
        incrFirst a a₀ θhat n i (fun j => X (Equiv.swap i (n + i) j) ω) := by
    funext ω
    exact incr_eq_incrFirst_add (x := fun j => X j ω) hθd hi
  rw [e]
  exact (integrable_incrFirst hXm hθm ham ha₀m haK ha₀K n i 1).add
    (integrable_incrFirst hXm hθm ham ha₀m haK ha₀K n i _)

/-- The two summands of `incr` have equal expectations:
`E incr = 2 E (Δₙ(Xᵢ) − Δₙ(X_{n+i}))²` (swap `Xᵢ` and `X_{n+i}`). -/
theorem integral_incr_eq_two_mul (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hθm : ∀ n, Measurable (θhat n))
    (hθd : ∀ n, DependsOn (θhat n) (range n : Set ℕ)) (ham : Measurable (Function.uncurry a))
    (ha₀m : Measurable a₀) {K : ℝ} (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K)
    {n i : ℕ} (hi : i < n) :
    ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ =
      2 * ∫ ω, incrFirst a a₀ θhat n i (fun j => X j ω) ∂μ := by
  have e : (fun ω => incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω)) = fun ω =>
      incrFirst a a₀ θhat n i (fun j => X ((1 : Equiv.Perm ℕ) j) ω) +
        incrFirst a a₀ θhat n i (fun j => X (Equiv.swap i (n + i) j) ω) := by
    funext ω
    exact incr_eq_incrFirst_add (x := fun j => X j ω) hθd hi
  rw [e, integral_add (integrable_incrFirst hXm hθm ham ha₀m haK ha₀K n i 1)
    (integrable_incrFirst hXm hθm ham ha₀m haK ha₀K n i _),
    integral_sample_comp_perm hXm hX hident (measurable_incrFirst hθm ham ha₀m n i)
      (Equiv.swap i (n + i))]
  simp only [Equiv.Perm.one_apply]
  ring

end Exchange

/-! ### `hstab` from uniform almost sure convergence of the potentials -/

section Uniform

variable {𝒳 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Θ] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}
  {T : ℕ → (ℕ → 𝒳) → ℝ} {a : Θ → 𝒳 → ℝ} {b : Θ → ℝ} {θhat : ℕ → (ℕ → 𝒳) → Θ}
  {a₀ : 𝒳 → ℝ}

theorem inv_mul_sum_le_of_le {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) {n : ℕ}
    (h : ∀ i < n, f i ≤ B) : (n : ℝ)⁻¹ * ∑ i ∈ range n, f i ≤ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hB
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [inv_mul_le_iff₀ hn']
  calc ∑ i ∈ range n, f i ≤ ∑ _i ∈ range n, B := sum_le_sum fun i hi => h i (mem_range.1 hi)
    _ = n * B := by simp

/-- **`hstab` from the almost sure convergence (9) in uniform form** (the route of the proof of
Theorem 3.2, pp. 940–942, with bounded potentials). Let `X₀, X₁, …` be i.i.d., `θ̂ₙ` measurable
and depending only on the first `n` observations, `(θ, y) ↦ a θ y` and `a₀` measurable and
bounded by `K`, and `G` a measurable set with `X₀ ∈ G` almost surely. If almost surely there are
constants `cₙ` with `sup_{y ∈ G} |pdiff a a₀ θ̂ₙ(y) − cₙ| → 0`, then the averaged increments tend
to `0`, which is the hypothesis `hstab` of `tendsto_mul_variance_remainder`. No dual
representation is needed for this implication. -/
theorem tendsto_avg_integral_incr_of_ae_uniform (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hθm : ∀ n, Measurable (θhat n)) (hθd : ∀ n, DependsOn (θhat n) (range n : Set ℕ))
    (ham : Measurable (Function.uncurry a)) (ha₀m : Measurable a₀) {K : ℝ}
    (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K) {G : Set 𝒳} (hGm : MeasurableSet G)
    (hG : ∀ᵐ ω ∂μ, X 0 ω ∈ G)
    (hunif : ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ G,
      |pdiff a a₀ (θhat n (fun j => X j ω)) y - c n| ≤ ε) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ)
      atTop (𝓝 0) := by
  set g : ℕ → Ω → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * ∑ i ∈ range n, incrFirst a a₀ θhat n i (fun j => X j ω) with hgdef
  have hsample : Measurable fun ω j => X j ω := measurable_pi_iff.2 hXm
  have hint1 : ∀ n i, Integrable (fun ω => incrFirst a a₀ θhat n i (fun j => X j ω)) μ :=
    fun n i => integrable_incrFirst (σ := 1) hXm hθm ham ha₀m haK ha₀K n i
  -- the average of the increments is `2 E gₙ`
  have he : ∀ n : ℕ, (n : ℝ)⁻¹ *
      ∑ i ∈ range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ =
      2 * ∫ ω, g n ω ∂μ := by
    intro n
    simp only [hgdef]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint1 n i,
      sum_congr rfl fun i hi => integral_incr_eq_two_mul hXm hX hident hθm hθd ham ha₀m haK
        ha₀K (mem_range.1 hi), ← mul_sum]
    ring
  simp_rw [he]
  rw [show (0 : ℝ) = 2 * 0 by ring]
  refine Tendsto.const_mul 2 ?_
  rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂μ by simp]
  -- every observation lies in `G` almost surely
  have hGj : ∀ j, ∀ᵐ ω ∂μ, X j ω ∈ G := by
    intro j
    have h := (hident j).measure_mem_eq hGm.compl
    rw [ae_iff] at hG ⊢
    show μ (X j ⁻¹' Gᶜ) = 0
    rw [h]
    exact hG
  refine tendsto_integral_of_dominated_convergence (fun _ => (4 * K) ^ 2)
    (fun n => (Measurable.aestronglyMeasurable (measurable_const.mul (Finset.measurable_sum (Finset.range n)
      fun i _ => (measurable_incrFirst hθm ham ha₀m n i).comp hsample))))
    (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) ?_
  · have hnn : 0 ≤ g n ω :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (sum_nonneg fun i _ => sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact inv_mul_sum_le_of_le (sq_nonneg _) fun i _ => incrFirst_le haK ha₀K n i _
  · filter_upwards [hunif, ae_all_iff.2 hGj] with ω ⟨c, hc⟩ hωG
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ := min 1 (ε / 8) with hδdef
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    filter_upwards [hc δ hδ] with n hn
    have hnn : 0 ≤ g n ω :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (sum_nonneg fun i _ => sq_nonneg _)
    have hle : g n ω ≤ (2 * δ) ^ 2 := by
      refine inv_mul_sum_le_of_le (sq_nonneg _) fun i _ => ?_
      have h1 := hn _ (hωG i)
      have h2 := hn _ (hωG (n + i))
      have h3 : |pdiff a a₀ (θhat n (fun j => X j ω)) (X i ω) -
          pdiff a a₀ (θhat n (fun j => X j ω)) (X (n + i) ω)| ≤ 2 * δ := by
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      exact abs_sq_le_of_le h3 |>.trans' (le_abs_self _)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδε : δ ≤ ε / 8 := min_le_right _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    calc g n ω ≤ (2 * δ) ^ 2 := hle
      _ = 4 * δ * δ := by ring
      _ ≤ 4 * δ * 1 := by gcongr
      _ ≤ 4 * (ε / 8) := by linarith
      _ < ε := by linarith

/-- **Theorem 4.1** (p. 944), first assertion, abstract form, with `hstab` discharged by
`tendsto_avg_integral_incr_of_ae_uniform`: `√n(Tₙ − E Tₙ) ⇝ N(0, Var a₀(X₀))`. -/
theorem tendstoInDistribution_sqrt_mul_sub_of_ae_uniform (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hrep : IsDualRep T a b θhat) {C K : ℝ} (hTm : ∀ n, Measurable (T n))
    (hTC : ∀ n x, |T n x| ≤ C) (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (hθm : ∀ n, Measurable (θhat n)) (hθd : ∀ n, DependsOn (θhat n) (range n : Set ℕ))
    (ham : Measurable (Function.uncurry a)) (ha₀m : Measurable a₀)
    (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K) {G : Set 𝒳} (hGm : MeasurableSet G)
    (hG : ∀ᵐ ω ∂μ, X 0 ω ∈ G)
    (hunif : ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ G,
      |pdiff a a₀ (θhat n (fun j => X j ω)) y - c n| ≤ ε)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => a₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (T n (fun j => X j ω) - ∫ ω', T n (fun j => X j ω') ∂μ))
      atTop Y (fun _ => μ) P' :=
  tendstoInDistribution_sqrt_mul_sub hXm hX hident hrep hTm hTC hTd ha₀m ha₀K
    (integrable_incr hXm hθm hθd ham ha₀m haK ha₀K)
    (tendsto_avg_integral_incr_of_ae_uniform hXm hX hident hθm hθd ham ha₀m haK ha₀K hGm hG
      hunif) hY

end Uniform

/-! ### Pointwise convergence with a Lipschitz bound is uniform -/

section Lipschitz

/-- If `fₙ − cₙ → 0` pointwise on a totally bounded set `G` and the `fₙ` are eventually
`L`-Lipschitz on `G`, the convergence is uniform on `G`. -/
theorem eventually_forall_abs_sub_le_of_lipschitzOnWith {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {G : Set 𝒳} (hG : TotallyBounded G) {f : ℕ → 𝒳 → ℝ} {c : ℕ → ℝ} {L : ℝ≥0}
    (hlip : ∀ᶠ n in atTop, LipschitzOnWith L (f n) G)
    (hconv : ∀ y ∈ G, Tendsto (fun n => f n y - c n) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ G, |f n y - c n| ≤ ε := by
  intro ε hε
  have hL : (0 : ℝ) < L + 1 := by positivity
  set δ := ε / (2 * (L + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨t, htG, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hG δ hδ
  have hnet : ∀ᶠ n in atTop, ∀ y ∈ t, |f n y - c n| < ε / 2 := by
    refine (eventually_all_finite htfin).2 fun y hy => ?_
    have := Metric.tendsto_nhds.1 (hconv y (htG hy)) (ε / 2) (by positivity)
    simpa [Real.dist_eq] using this
  filter_upwards [hnet, hlip] with n hn hln z hz
  obtain ⟨y, hyt, hzy⟩ : ∃ y ∈ t, z ∈ Metric.ball y δ := by
    simpa using hcover hz
  have h1 : dist (f n z) (f n y) ≤ L * dist z y := hln.dist_le_mul z hz y (htG hyt)
  have h2 : dist z y < δ := hzy
  have h3 : (L : ℝ) * dist z y ≤ ε / 2 := by
    have : (L : ℝ) * dist z y ≤ (L + 1) * δ :=
      mul_le_mul (by linarith) h2.le dist_nonneg hL.le
    calc (L : ℝ) * dist z y ≤ (L + 1) * δ := this
      _ = ε / 2 := by rw [hδdef]; field_simp
  rw [Real.dist_eq] at h1
  have h4 := hn y hyt
  calc |f n z - c n| = |(f n z - f n y) + (f n y - c n)| := by ring_nf
    _ ≤ |f n z - f n y| + |f n y - c n| := abs_add_le _ _
    _ ≤ ε := by linarith

end Lipschitz

/-! ### `hstab` from Theorem 2.8 -/

section Plans

variable {E Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Θ] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → E}
  {T : ℕ → (ℕ → E) → ℝ} {a : Θ → E → ℝ} {b : Θ → ℝ} {θhat : ℕ → (ℕ → E) → Θ} {a₀ : E → ℝ}

/-- **`hstab` from Theorem 2.8** (toward (10) in the proof of Theorem 3.2, pp. 940–942). Unlike
the paper, which applies Theorem 2.8 with reference measure `Q` and passes to the `P` side
through conjugates to obtain (9), Theorem 2.8 is applied here directly on the `P` side: reference
measure `P`, the law of `X₀`, satisfying (3), and empirical measures in place of `Qₙ`. Let
`X₀, X₁, …` be i.i.d. in a finite-dimensional `E` with law `P` satisfying (3) relative to a bounded
convex `S` (`PosDensityOnConvex`), `ψ` convex on the
interior of `S`, `π` a plan with first marginal `P` and `p.2 = ∇ψ(p.1)` `π`-a.e. Suppose that
almost every path `ω` carries convex `ψₙ` (on `Dₙ`) and plans `πₙ → π` concentrated on the
graphs of `∂ψₙ`, such that on the interior of `S`, `pdiff a a₀ θ̂ₙ = κ (ψₙ − ψ)` and
`pdiff a a₀ θ̂ₙ` is `L`-Lipschitz. With the measurability, dependence and boundedness hypotheses
of `tendsto_avg_integral_incr_of_ae_uniform`, the averaged increments tend to `0` (`hstab`).
For the transport cost, `κ = −2` and `ψₙ`, `ψ` are optimal potentials from `Pₙ` and `P` to
`Q` (the paper's `φₙ`, `φ₀`), and the plan convergence comes from `W₂(Pₙ, P) → 0` almost surely
(see
`tendsto_avg_integral_incr_of_tendsto_quadTransportCost`). -/
theorem tendsto_avg_integral_incr_of_tendsto_plan (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hθm : ∀ n, Measurable (θhat n)) (hθd : ∀ n, DependsOn (θhat n) (range n : Set ℕ))
    (ham : Measurable (Function.uncurry a)) (ha₀m : Measurable a₀) {K : ℝ}
    (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (ν : Measure E) [ν.IsAddHaarMeasure] {S : Set E}
    (hP : PosDensityOnConvex ν (μ.map (X 0)) S) (hSb : Bornology.IsBounded S) {ψ : E → ℝ}
    (hψ : ConvexOn ℝ (interior S) ψ) {π : ProbabilityMeasure (E × E)}
    (hfst : (π : Measure (E × E)).map Prod.fst = μ.map (X 0))
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {D : Ω → ℕ → Set E} {ψs : Ω → ℕ → E → ℝ} {πs : Ω → ℕ → ProbabilityMeasure (E × E)}
    {κ : ℝ} {L : ℝ≥0}
    (hpath : ∀ᵐ ω ∂μ, Tendsto (πs ω) atTop (𝓝 π) ∧ (∀ n, ConvexOn ℝ (D ω n) (ψs ω n)) ∧
      (∀ n, ∀ᵐ p ∂(πs ω n : Measure (E × E)), p.2 ∈ subdiffOn (D ω n) (ψs ω n) p.1) ∧
      (∀ n, ∀ y ∈ interior S,
        pdiff a a₀ (θhat n (fun j => X j ω)) y = κ * (ψs ω n y - ψ y)) ∧
      ∀ n, LipschitzOnWith L (pdiff a a₀ (θhat n (fun j => X j ω))) (interior S)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ)
      atTop (𝓝 0) := by
  have hGm : MeasurableSet (interior S) := isOpen_interior.measurableSet
  have hG : ∀ᵐ ω ∂μ, X 0 ω ∈ interior S := by
    have h := hP.measure_compl_interior
    rw [Measure.map_apply (hXm 0) hGm.compl] at h
    rw [ae_iff]
    exact h
  have htb : TotallyBounded (interior S) :=
    (hSb.subset interior_subset).isCompact_closure.totallyBounded.subset subset_closure
  refine tendsto_avg_integral_incr_of_ae_uniform hXm hX hident hθm hθd ham ha₀m haK ha₀K hGm hG
    ?_
  filter_upwards [hpath] with ω ⟨hl, hc, hπ, hpd, hlip⟩
  obtain ⟨c, hcv⟩ := exists_tendsto_sub_of_tendsto_plan ν hP hψ hl hfst hgrad hc hπ
  refine ⟨fun n => κ * c n, eventually_forall_abs_sub_le_of_lipschitzOnWith htb
    (Eventually.of_forall hlip) fun y hy => ?_⟩
  have h := (((hcv y hy).2.sub_const (ψ y)).const_mul κ)
  rw [sub_self, mul_zero] at h
  refine h.congr fun n => ?_
  rw [hpd n y hy]
  ring

/-- **`hstab` from Theorem 2.8 under `W₂` convergence**: as
`tendsto_avg_integral_incr_of_tendsto_plan`, with the plan convergence along almost every path
replaced by `W₂(Pₙ, P) → 0` for measures `Pₙ` (in the paper the empirical measures), optimality
of `πₙ` from `Pₙ` to `Q` and of `π` from `P` to `Q`, uniqueness of `π`, and the plan stability
hypothesis `QuadPlanStabilityAt` (which always holds, with no moment condition, by
`quadPlanStabilityAt`; the form without it is
`tendsto_avg_integral_incr_of_tendsto_quadTransportCost'`). -/
theorem tendsto_avg_integral_incr_of_tendsto_quadTransportCost (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hθm : ∀ n, Measurable (θhat n)) (hθd : ∀ n, DependsOn (θhat n) (range n : Set ℕ))
    (ham : Measurable (Function.uncurry a)) (ha₀m : Measurable a₀) {K : ℝ}
    (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (ν : Measure E) [ν.IsAddHaarMeasure] {S : Set E}
    (hP : PosDensityOnConvex ν (μ.map (X 0)) S) (hSb : Bornology.IsBounded S) {ψ : E → ℝ}
    (hψ : ConvexOn ℝ (interior S) ψ) {Q : Measure E} {π : ProbabilityMeasure (E × E)}
    (hπopt : IsQuadOptimalPlan π (μ.map (X 0)) Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) Q → π' = π)
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {Ps : Ω → ℕ → Measure E} {D : Ω → ℕ → Set E} {ψs : Ω → ℕ → E → ℝ}
    {πs : Ω → ℕ → ProbabilityMeasure (E × E)} {κ : ℝ} {L : ℝ≥0}
    (hpath : ∀ᵐ ω ∂μ, QuadPlanStabilityAt (Ps ω) (fun _ => Q) (μ.map (X 0)) Q (πs ω) π ∧
      Tendsto (fun n => quadTransportCost (Ps ω n) (μ.map (X 0))) atTop (𝓝 0) ∧
      (∀ n, IsQuadOptimalPlan (πs ω n) (Ps ω n) Q) ∧
      (∀ n, ConvexOn ℝ (D ω n) (ψs ω n)) ∧
      (∀ n, ∀ᵐ p ∂(πs ω n : Measure (E × E)), p.2 ∈ subdiffOn (D ω n) (ψs ω n) p.1) ∧
      (∀ n, ∀ y ∈ interior S,
        pdiff a a₀ (θhat n (fun j => X j ω)) y = κ * (ψs ω n y - ψ y)) ∧
      ∀ n, LipschitzOnWith L (pdiff a a₀ (θhat n (fun j => X j ω))) (interior S)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ)
      atTop (𝓝 0) := by
  refine tendsto_avg_integral_incr_of_tendsto_plan hXm hX hident hθm hθd ham ha₀m haK ha₀K ν
    hP hSb hψ hπopt.1.map_fst hgrad (D := D) (ψs := ψs) (πs := πs) (κ := κ) (L := L) ?_
  filter_upwards [hpath] with ω ⟨hst, hW, hopt, hc, hπ, hpd, hlip⟩
  have hQ : Tendsto (fun _ : ℕ => quadTransportCost Q Q) atTop (𝓝 0) := by
    rw [quadTransportCost_self]
    exact tendsto_const_nhds
  unfold QuadPlanStabilityAt at hst
  exact ⟨hst hW hQ hopt hπopt huniq, hc, hπ, hpd, hlip⟩

/-- **Theorem 3.2** (p. 940), abstract form, with `hstab` discharged through Theorem 2.8
(`tendsto_avg_integral_incr_of_tendsto_plan`): `n Var Rₙ → 0`. -/
theorem tendsto_mul_variance_remainder_of_tendsto_plan (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hrep : IsDualRep T a b θhat) {C K : ℝ} (hTm : ∀ n, Measurable (T n))
    (hTC : ∀ n x, |T n x| ≤ C) (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (hθm : ∀ n, Measurable (θhat n)) (hθd : ∀ n, DependsOn (θhat n) (range n : Set ℕ))
    (ham : Measurable (Function.uncurry a)) (ha₀m : Measurable a₀)
    (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (ν : Measure E) [ν.IsAddHaarMeasure] {S : Set E}
    (hP : PosDensityOnConvex ν (μ.map (X 0)) S) (hSb : Bornology.IsBounded S) {ψ : E → ℝ}
    (hψ : ConvexOn ℝ (interior S) ψ) {π : ProbabilityMeasure (E × E)}
    (hfst : (π : Measure (E × E)).map Prod.fst = μ.map (X 0))
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {D : Ω → ℕ → Set E} {ψs : Ω → ℕ → E → ℝ} {πs : Ω → ℕ → ProbabilityMeasure (E × E)}
    {κ : ℝ} {L : ℝ≥0}
    (hpath : ∀ᵐ ω ∂μ, Tendsto (πs ω) atTop (𝓝 π) ∧ (∀ n, ConvexOn ℝ (D ω n) (ψs ω n)) ∧
      (∀ n, ∀ᵐ p ∂(πs ω n : Measure (E × E)), p.2 ∈ subdiffOn (D ω n) (ψs ω n) p.1) ∧
      (∀ n, ∀ y ∈ interior S,
        pdiff a a₀ (θhat n (fun j => X j ω)) y = κ * (ψs ω n y - ψ y)) ∧
      ∀ n, LipschitzOnWith L (pdiff a a₀ (θhat n (fun j => X j ω))) (interior S)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder T a₀ n (fun j => X j ω) -
      ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ) ^ 2 ∂μ) atTop (𝓝 0) :=
  tendsto_mul_variance_remainder hXm hX hrep hTm hTC hTd ha₀m ha₀K
    (integrable_incr hXm hθm hθd ham ha₀m haK ha₀K)
    (tendsto_avg_integral_incr_of_tendsto_plan hXm hX hident hθm hθd ham ha₀m haK ha₀K ν hP hSb
      hψ hfst hgrad hpath)

/-- **Theorem 4.1** (p. 944), first assertion, abstract form, with `hstab` discharged through
Theorem 2.8 (`tendsto_avg_integral_incr_of_tendsto_plan`):
`√n(Tₙ − E Tₙ) ⇝ N(0, Var a₀(X₀))`. -/
theorem tendstoInDistribution_sqrt_mul_sub_of_tendsto_plan (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hrep : IsDualRep T a b θhat) {C K : ℝ} (hTm : ∀ n, Measurable (T n))
    (hTC : ∀ n x, |T n x| ≤ C) (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (hθm : ∀ n, Measurable (θhat n)) (hθd : ∀ n, DependsOn (θhat n) (range n : Set ℕ))
    (ham : Measurable (Function.uncurry a)) (ha₀m : Measurable a₀)
    (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (ν : Measure E) [ν.IsAddHaarMeasure] {S : Set E}
    (hP : PosDensityOnConvex ν (μ.map (X 0)) S) (hSb : Bornology.IsBounded S) {ψ : E → ℝ}
    (hψ : ConvexOn ℝ (interior S) ψ) {π : ProbabilityMeasure (E × E)}
    (hfst : (π : Measure (E × E)).map Prod.fst = μ.map (X 0))
    (hgrad : ∀ᵐ p ∂(π : Measure (E × E)), p.2 = gradient ψ p.1)
    {D : Ω → ℕ → Set E} {ψs : Ω → ℕ → E → ℝ} {πs : Ω → ℕ → ProbabilityMeasure (E × E)}
    {κ : ℝ} {L : ℝ≥0}
    (hpath : ∀ᵐ ω ∂μ, Tendsto (πs ω) atTop (𝓝 π) ∧ (∀ n, ConvexOn ℝ (D ω n) (ψs ω n)) ∧
      (∀ n, ∀ᵐ p ∂(πs ω n : Measure (E × E)), p.2 ∈ subdiffOn (D ω n) (ψs ω n) p.1) ∧
      (∀ n, ∀ y ∈ interior S,
        pdiff a a₀ (θhat n (fun j => X j ω)) y = κ * (ψs ω n y - ψ y)) ∧
      ∀ n, LipschitzOnWith L (pdiff a a₀ (θhat n (fun j => X j ω))) (interior S))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => a₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (T n (fun j => X j ω) - ∫ ω', T n (fun j => X j ω') ∂μ))
      atTop Y (fun _ => μ) P' :=
  tendstoInDistribution_sqrt_mul_sub hXm hX hident hrep hTm hTC hTd ha₀m ha₀K
    (integrable_incr hXm hθm hθd ham ha₀m haK ha₀K)
    (tendsto_avg_integral_incr_of_tendsto_plan hXm hX hident hθm hθd ham ha₀m haK ha₀K ν hP hSb
      hψ hfst hgrad hpath) hY

end Plans

/-! ### Non-vacuity -/

section Examples

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

omit [MeasurableSpace 𝒳] in
theorem dependsOn_quadMeanIccHat {h : 𝒳 → ℝ} {H : ℝ} (hH : ∀ y, |h y| ≤ H) (n : ℕ) :
    DependsOn (quadMeanIccHat hH n) (range n : Set ℕ) := by
  intro x y hxy
  apply Subtype.ext
  simp only [quadMeanIccHat, empiricalMean]
  congr 1
  exact sum_congr rfl fun j hj => by rw [hxy j (by simpa using hj)]

theorem measurable_quadMeanIccHat {h : 𝒳 → ℝ} (hm : Measurable h) {H : ℝ}
    (hH : ∀ y, |h y| ≤ H) (n : ℕ) : Measurable (quadMeanIccHat hH n) :=
  (measurable_empiricalMean hm n).subtype_mk

theorem measurable_uncurry_quadMean_Icc {h : 𝒳 → ℝ} (hm : Measurable h) (H α β : ℝ) :
    Measurable (Function.uncurry fun (θ : Set.Icc (-H) H) (y : 𝒳) => (2 * α * θ + β) * h y) :=
  ((measurable_const.mul (measurable_subtypeVal.comp measurable_fst)).add
    measurable_const).mul (hm.comp measurable_snd)

/-- The strong law of large numbers for the empirical mean of a bounded measurable `h`. -/
theorem ae_tendsto_empiricalMean (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {h : 𝒳 → ℝ} (hm : Measurable h) {H : ℝ}
    (hH : ∀ y, |h y| ≤ H) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalMean h n (fun j => X j ω)) atTop
      (𝓝 (∫ ω, h (X 0 ω) ∂μ)) := by
  have hY := strong_law_ae (μ := μ) (fun i ω => h (X i ω))
    (integrable_of_abs_le (hm.comp (hXm 0)) fun ω => hH _)
    (fun i j hij => (hX.comp (fun _ => h) fun _ => hm).indepFun hij)
    (fun i => (hident i).comp hm)
  filter_upwards [hY] with ω hω
  simpa [empiricalMean, smul_eq_mul] using hω

omit [MeasurableSpace 𝒳] in
theorem abs_integral_comp_le_of_abs_le {h : 𝒳 → ℝ} {H : ℝ} (hH : ∀ y, |h y| ≤ H) :
    |∫ ω, h (X 0 ω) ∂μ| ≤ H := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => h (X 0 ω)) (C := H)
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hH _)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this

/-- For the quadratic functional with potentials in `[−H, H]` (`|h| ≤ H`), the potential
differences `2α(m̂ₙ − p) h` converge to `0` uniformly on `𝒳`, almost surely (the strong law of
large numbers): the hypothesis `hunif` of `tendsto_avg_integral_incr_of_ae_uniform` with
`G = 𝒳` and `cₙ = 0`. -/
theorem ae_uniform_quadMean_Icc (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {α : ℝ} (hα : 0 ≤ α) (β : ℝ) {h : 𝒳 → ℝ}
    (hm : Measurable h) {H : ℝ} (hH : ∀ y, |h y| ≤ H) :
    ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ (Set.univ : Set 𝒳),
      |pdiff (fun (θ : Set.Icc (-H) H) y => (2 * α * θ + β) * h y)
        (fun y => (2 * α * ∫ ω, h (X 0 ω) ∂μ + β) * h y)
        (quadMeanIccHat hH n (fun j => X j ω)) y - c n| ≤ ε := by
  filter_upwards [ae_tendsto_empiricalMean hXm hX hident hm hH] with ω hω
  refine ⟨fun _ => 0, fun ε hε => ?_⟩
  set p := ∫ ω, h (X 0 ω) ∂μ
  have hc : 0 < 2 * α * |H| + 1 := by positivity
  filter_upwards [Metric.tendsto_nhds.1 hω (ε / (2 * α * |H| + 1)) (by positivity)]
    with n hn y _
  rw [Real.dist_eq] at hn
  simp only [pdiff, quadMeanIccHat, sub_zero]
  have e : (2 * α * empiricalMean h n (fun j => X j ω) + β) * h y - (2 * α * p + β) * h y =
      2 * α * (empiricalMean h n (fun j => X j ω) - p) * h y := by ring
  rw [e, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * α)]
  have hy : |h y| ≤ |H| := (hH y).trans (le_abs_self H)
  calc 2 * α * |empiricalMean h n (fun j => X j ω) - p| * |h y|
      ≤ 2 * α * (ε / (2 * α * |H| + 1)) * |H| := by gcongr
    _ = ε * (2 * α * |H| / (2 * α * |H| + 1)) := by ring
    _ ≤ ε * 1 := by
        gcongr
        rw [div_le_one hc]
        linarith
    _ = ε := mul_one ε

/-- **Non-vacuity of `tendsto_avg_integral_incr_of_ae_uniform`**: for the quadratic functional
`α m̂ₙ² + β m̂ₙ + γ` (`α ≥ 0`, `|h| ≤ H`) with potentials `θ ∈ [−H, H]` and
`a₀ = (2αp + β) h`, `p = E h(X₀)`, every hypothesis holds with `G = 𝒳` and `cₙ = 0`
(`ae_uniform_quadMean_Icc`). -/
theorem tendsto_avg_integral_incr_quadMean_ae_uniform (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {α : ℝ} (hα : 0 ≤ α)
    (β : ℝ) {h : 𝒳 → ℝ} (hm : Measurable h) {H : ℝ} (hH : ∀ y, |h y| ≤ H) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, incr
      (fun (θ : Set.Icc (-H) H) y => (2 * α * θ + β) * h y)
      (fun y => (2 * α * ∫ ω, h (X 0 ω) ∂μ + β) * h y) (quadMeanIccHat hH) n i
      (fun j => X j ω) (X (n + i) ω) ∂μ) atTop (𝓝 0) := by
  obtain ⟨θ₀, K, h1, h2, -⟩ := quadMean_Icc_hyps (μ := μ) (X := X) hα β 0 hH
  exact tendsto_avg_integral_incr_of_ae_uniform hXm hX hident (measurable_quadMeanIccHat hm hH)
    (dependsOn_quadMeanIccHat hH) (measurable_uncurry_quadMean_Icc hm H α β)
    (measurable_const.mul hm) h1 h2 MeasurableSet.univ (Eventually.of_forall fun _ => trivial)
    (ae_uniform_quadMean_Icc hXm hX hident hα β hm hH)

/-- **Non-vacuity of `tendstoInDistribution_sqrt_mul_sub_of_ae_uniform`**: the CLT for the
quadratic functional with potentials in `[−H, H]`,
`√n(Tₙ − E Tₙ) ⇝ N(0, (2αp + β)² Var h(X₀))`; nondegenerate when `2αp + β ≠ 0` and `h(X₀)` is
not almost surely constant. -/
theorem tendstoInDistribution_quadMean_ae_uniform (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {α : ℝ} (hα : 0 ≤ α)
    (β γ : ℝ) {h : 𝒳 → ℝ} (hm : Measurable h) {H : ℝ} (hH : ∀ y, |h y| ≤ H)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0
      (Var[fun ω => (2 * α * ∫ ω, h (X 0 ω) ∂μ + β) * h (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (quadMean α β γ h n (fun j => X j ω) - ∫ ω', quadMean α β γ h n (fun j => X j ω') ∂μ))
      atTop Y (fun _ => μ) P' := by
  obtain ⟨hTm, ⟨C, hTC⟩, hTd, -⟩ := quadMean_hyps (μ := μ) hXm hX hident (α := α) β γ hm hH
  obtain ⟨θ₀, K, h1, h2, -⟩ := quadMean_Icc_hyps (μ := μ) (X := X) hα β γ hH
  exact tendstoInDistribution_sqrt_mul_sub_of_ae_uniform hXm hX hident
    (isDualRep_quadMean_Icc hα β γ hH) hTm hTC hTd (measurable_quadMeanIccHat hm hH)
    (dependsOn_quadMeanIccHat hH) (measurable_uncurry_quadMean_Icc hm H α β)
    (measurable_const.mul hm) h1 h2 MeasurableSet.univ (Eventually.of_forall fun _ => trivial)
    (ae_uniform_quadMean_Icc hXm hX hident hα β hm hH) hY

/-- The clamp `y ↦ max 0 (min y 1)` onto `[0, 1]`. -/
def clampUnitIcc (y : ℝ) : ℝ := max 0 (min y 1)

theorem abs_clampUnitIcc_le (y : ℝ) : |clampUnitIcc y| ≤ 1 := by
  simp only [clampUnitIcc]
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_right _ _)

theorem measurable_clampUnitIcc : Measurable clampUnitIcc :=
  measurable_const.max (measurable_id.min measurable_const)

theorem clampUnitIcc_of_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) : clampUnitIcc y = y := by
  simp only [clampUnitIcc]
  rw [min_eq_left hy.2.le, max_eq_right hy.1.le]

section UnitInterval

variable {X : ℕ → Ω → ℝ}

/-- The path hypothesis `hpath` of `tendsto_avg_integral_incr_of_tendsto_plan` for the quadratic
functional of the clamped observations, `X₀` uniform on `[0, 1]`, `p = E h(X₀)`: along almost
every path, with `sₙ = m̂ₙ − p`, the plans `(Id, Id + sₙ)_# P` converge to the diagonal plan,
`ψₙ(y) = y²/2 + sₙ y` is convex with `∂ψₙ(x) ∋ x + sₙ`, and on `(0, 1)` the potential differences
are `2α(ψₙ − ψ)` with `ψ(y) = y²/2` and are `4α`-Lipschitz. -/
theorem ae_path_quadMean_clampUnitIcc (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => shiftDiagPlan uniformIcc01
        (empiricalMean clampUnitIcc n (fun j => X j ω) - ∫ ω, clampUnitIcc (X 0 ω) ∂μ)) atTop
        (𝓝 (diagPlan uniformIcc01)) ∧
      (∀ n, ConvexOn ℝ Set.univ (fun y : ℝ => ‖y‖ ^ 2 / 2 +
        (empiricalMean clampUnitIcc n (fun j => X j ω) - ∫ ω, clampUnitIcc (X 0 ω) ∂μ) * y)) ∧
      (∀ n, ∀ᵐ q ∂(shiftDiagPlan uniformIcc01
          (empiricalMean clampUnitIcc n (fun j => X j ω) - ∫ ω, clampUnitIcc (X 0 ω) ∂μ) :
          Measure (ℝ × ℝ)),
        q.2 ∈ subdiffOn Set.univ (fun y : ℝ => ‖y‖ ^ 2 / 2 +
          (empiricalMean clampUnitIcc n (fun j => X j ω) - ∫ ω, clampUnitIcc (X 0 ω) ∂μ) * y) q.1) ∧
      (∀ n, ∀ y ∈ interior (Set.Icc (0 : ℝ) 1),
        pdiff (fun (θ : Set.Icc (-1 : ℝ) 1) y => (2 * α * θ + β) * clampUnitIcc y)
          (fun y => (2 * α * ∫ ω, clampUnitIcc (X 0 ω) ∂μ + β) * clampUnitIcc y)
          (quadMeanIccHat abs_clampUnitIcc_le n (fun j => X j ω)) y =
        2 * α * ((‖y‖ ^ 2 / 2 + (empiricalMean clampUnitIcc n (fun j => X j ω) -
          ∫ ω, clampUnitIcc (X 0 ω) ∂μ) * y) - ‖y‖ ^ 2 / 2)) ∧
      ∀ n, LipschitzOnWith (4 * α).toNNReal
        (pdiff (fun (θ : Set.Icc (-1 : ℝ) 1) y => (2 * α * θ + β) * clampUnitIcc y)
          (fun y => (2 * α * ∫ ω, clampUnitIcc (X 0 ω) ∂μ + β) * clampUnitIcc y)
          (quadMeanIccHat abs_clampUnitIcc_le n (fun j => X j ω))) (interior (Set.Icc 0 1)) := by
  set p := ∫ ω, clampUnitIcc (X 0 ω) ∂μ with hpdef
  have hp : |p| ≤ 1 := abs_integral_comp_le_of_abs_le abs_clampUnitIcc_le
  have hinner : ∀ x y : ℝ, ⟪x, y⟫ = x * y := fun x y => by
    simp [RCLike.inner_apply, mul_comm]
  have hsub : ∀ (c x : ℝ), x + c ∈ subdiffOn Set.univ (fun y : ℝ => ‖y‖ ^ 2 / 2 + c * y) x := by
    intro c x
    refine ⟨Set.mem_univ x, fun z _ => ?_⟩
    simp only [hinner, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z - x)]
  have hconv : ∀ c : ℝ, ConvexOn ℝ Set.univ (fun y : ℝ => ‖y‖ ^ 2 / 2 + c * y) := fun c =>
    ((convexOn_halfSqNorm Set.univ convex_univ).add
      ((LinearMap.mulLeft ℝ c).convexOn convex_univ)).congr fun y _ => by
        simp [halfSqNorm]
  filter_upwards [ae_tendsto_empiricalMean hXm hX hident measurable_clampUnitIcc
    abs_clampUnitIcc_le] with ω hω
  set s : ℕ → ℝ := fun n => empiricalMean clampUnitIcc n (fun j => X j ω) - p with hsdef
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have := hω.sub_const p
    rwa [sub_self] at this
  refine ⟨tendsto_shiftDiagPlan uniformIcc01 hs0, fun n => hconv (s n), fun n => ?_,
    fun n y hy => ?_, fun n => ?_⟩
  · show ∀ᵐ q ∂(uniformIcc01.map (fun x : ℝ => (x, x + s n))), _
    have hae : ∀ᵐ q ∂(uniformIcc01.map (fun x : ℝ => (x, x + s n))), q.2 = q.1 + s n :=
      (ae_map_iff (by fun_prop) (measurableSet_eq_fun measurable_snd (by fun_prop))).2
        (Eventually.of_forall fun x => rfl)
    filter_upwards [hae] with q hq
    rw [hq]
    exact hsub (s n) q.1
  · rw [interior_Icc] at hy
    simp only [pdiff, quadMeanIccHat, clampUnitIcc_of_mem_Ioo hy]
    ring
  · refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    rw [interior_Icc] at hy hz
    simp only [pdiff, quadMeanIccHat, clampUnitIcc_of_mem_Ioo hy, clampUnitIcc_of_mem_Ioo hz,
      Real.dist_eq, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 4 * α)]
    have hm1 : |empiricalMean clampUnitIcc n (fun j => X j ω)| ≤ 1 :=
      abs_inv_mul_sum_le abs_clampUnitIcc_le n _
    have e : (2 * α * empiricalMean clampUnitIcc n (fun j => X j ω) + β) * y -
        (2 * α * p + β) * y - ((2 * α * empiricalMean clampUnitIcc n (fun j => X j ω) + β) * z -
        (2 * α * p + β) * z) = 2 * α * (empiricalMean clampUnitIcc n (fun j => X j ω) - p) *
        (y - z) := by ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * α)]
    have hd : |empiricalMean clampUnitIcc n (fun j => X j ω) - p| ≤ 2 := by
      have := abs_sub (empiricalMean clampUnitIcc n (fun j => X j ω)) p
      linarith
    calc 2 * α * |empiricalMean clampUnitIcc n (fun j => X j ω) - p| * |y - z|
        ≤ 2 * α * 2 * |y - z| := by gcongr
      _ = 4 * α * |y - z| := by ring

omit [IsProbabilityMeasure μ] in
theorem map_fst_diagPlan_eq (hlaw : μ.map (X 0) = uniformIcc01) :
    (diagPlan uniformIcc01 : Measure (ℝ × ℝ)).map Prod.fst = μ.map (X 0) := by
  have hdm : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
  rw [hlaw]
  show (uniformIcc01.map (fun x : ℝ => (x, x))).map Prod.fst = uniformIcc01
  rw [Measure.map_map measurable_fst hdm]
  exact Measure.map_id

theorem ae_diagPlan_gradient :
    ∀ᵐ q ∂(diagPlan uniformIcc01 : Measure (ℝ × ℝ)),
      q.2 = gradient (fun y : ℝ => ‖y‖ ^ 2 / 2) q.1 := by
  have hdm : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
  show ∀ᵐ q ∂(uniformIcc01.map (fun x : ℝ => (x, x))), _
  have hae : ∀ᵐ q ∂(uniformIcc01.map (fun x : ℝ => (x, x))), q.2 = q.1 :=
    (ae_map_iff hdm.aemeasurable (measurableSet_eq_fun measurable_snd measurable_fst)).2
      (Eventually.of_forall fun x => rfl)
  filter_upwards [hae] with q hq
  rw [gradient_halfSqNorm, hq]

/-- **Non-vacuity of `tendsto_avg_integral_incr_of_tendsto_plan`** (`hstab` through
Theorem 2.8): `X₀, X₁, …` i.i.d. uniform on `[0, 1]` (condition (3) with `S = [0, 1]`), the
quadratic functional of the clamped observations `h(y) = max 0 (min y 1)` with potentials in
`[−1, 1]`, `a₀ = (2αp + β) h`, `p = E h(X₀)`; the path hypotheses are
`ae_path_quadMean_clampUnitIcc` (plans `(Id, Id + m̂ₙ − p)_# P` that converge but are not
constant, potentials `ψₙ(y) = y²/2 + (m̂ₙ − p) y`, `κ = 2α`, `L = 4α`). -/
theorem tendsto_avg_integral_incr_quadMean_tendsto_plan (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hlaw : μ.map (X 0) = uniformIcc01) {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, incr
      (fun (θ : Set.Icc (-1 : ℝ) 1) y => (2 * α * θ + β) * clampUnitIcc y)
      (fun y => (2 * α * ∫ ω, clampUnitIcc (X 0 ω) ∂μ + β) * clampUnitIcc y)
      (quadMeanIccHat abs_clampUnitIcc_le) n i (fun j => X j ω) (X (n + i) ω) ∂μ) atTop
      (𝓝 0) := by
  obtain ⟨θ₀, K, h1, h2, -⟩ := quadMean_Icc_hyps (μ := μ) (X := X) hα β 0 abs_clampUnitIcc_le
  have hP : PosDensityOnConvex volume (μ.map (X 0)) (Set.Icc 0 1) := by
    rw [hlaw]; exact posDensityOnConvex_uniformIcc01
  exact tendsto_avg_integral_incr_of_tendsto_plan hXm hX hident
    (measurable_quadMeanIccHat measurable_clampUnitIcc abs_clampUnitIcc_le)
    (dependsOn_quadMeanIccHat abs_clampUnitIcc_le)
    (measurable_uncurry_quadMean_Icc measurable_clampUnitIcc 1 α β)
    (measurable_const.mul measurable_clampUnitIcc) h1 h2 volume hP (Metric.isBounded_Icc 0 1)
    (convexOn_halfSqNorm _ (convex_Icc 0 1).interior) (map_fst_diagPlan_eq hlaw)
    ae_diagPlan_gradient (ae_path_quadMean_clampUnitIcc hXm hX hident hα β)

/-- **Non-vacuity of `tendsto_avg_integral_incr_of_tendsto_quadTransportCost`** (`hstab` through
Theorem 2.8 under `W₂` convergence), in the setting of
`tendsto_avg_integral_incr_quadMean_tendsto_plan` with target `Q = P` uniform on `[0, 1]`:
along almost every path, with `sₙ = m̂ₙ − p`, the measures `Pₙ = P − sₙ` satisfy
`W₂²(Pₙ, P) ≤ sₙ² → 0`, the plans `πₙ = (Id − sₙ, Id)_# P` from `Pₙ` to `Q` are optimal
(`isQuadOptimalPlan_shiftPlan`) and concentrated on the graphs of `∂ψₙ`, `ψₙ(y) = y²/2 + sₙ y`,
the diagonal plan is the unique optimal plan from `P` to `Q`, and the plan stability hypothesis
holds (`tendsto_shiftPlan`). -/
theorem tendsto_avg_integral_incr_quadMean_tendsto_quadTransportCost
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = uniformIcc01) {α : ℝ}
    (hα : 0 ≤ α) (β : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, incr
      (fun (θ : Set.Icc (-1 : ℝ) 1) y => (2 * α * θ + β) * clampUnitIcc y)
      (fun y => (2 * α * ∫ ω, clampUnitIcc (X 0 ω) ∂μ + β) * clampUnitIcc y)
      (quadMeanIccHat abs_clampUnitIcc_le) n i (fun j => X j ω) (X (n + i) ω) ∂μ) atTop
      (𝓝 0) := by
  obtain ⟨θ₀, K, h1, h2, -⟩ := quadMean_Icc_hyps (μ := μ) (X := X) hα β 0 abs_clampUnitIcc_le
  have hP : PosDensityOnConvex volume (μ.map (X 0)) (Set.Icc 0 1) := by
    rw [hlaw]; exact posDensityOnConvex_uniformIcc01
  set p := ∫ ω, clampUnitIcc (X 0 ω) ∂μ with hpdef
  have hinner : ∀ x y : ℝ, ⟪x, y⟫ = x * y := fun x y => by
    simp [RCLike.inner_apply, mul_comm]
  have hsub : ∀ (c x : ℝ), x + c ∈ subdiffOn Set.univ (fun y : ℝ => ‖y‖ ^ 2 / 2 + c * y) x := by
    intro c x
    refine ⟨Set.mem_univ x, fun z _ => ?_⟩
    simp only [hinner, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z - x)]
  have hπopt : IsQuadOptimalPlan (diagPlan uniformIcc01 : Measure (ℝ × ℝ)) (μ.map (X 0))
      uniformIcc01 := by
    rw [hlaw]; exact isQuadOptimalPlan_map_diag _
  have huniq : ∀ π' : Measure (ℝ × ℝ), IsQuadOptimalPlan π' (μ.map (X 0)) uniformIcc01 →
      π' = diagPlan uniformIcc01 := by
    rw [hlaw]; exact fun π' h => eq_map_diag_of_isQuadOptimalPlan h
  refine tendsto_avg_integral_incr_of_tendsto_quadTransportCost hXm hX hident
    (measurable_quadMeanIccHat measurable_clampUnitIcc abs_clampUnitIcc_le)
    (dependsOn_quadMeanIccHat abs_clampUnitIcc_le)
    (measurable_uncurry_quadMean_Icc measurable_clampUnitIcc 1 α β)
    (measurable_const.mul measurable_clampUnitIcc) h1 h2 volume hP (Metric.isBounded_Icc 0 1)
    (ψ := fun y : ℝ => ‖y‖ ^ 2 / 2) (convexOn_halfSqNorm _ (convex_Icc 0 1).interior)
    hπopt huniq ae_diagPlan_gradient
    (Ps := fun ω n => uniformIcc01.map fun x =>
      x + -(empiricalMean clampUnitIcc n (fun j => X j ω) - p))
    (D := fun _ _ => Set.univ)
    (ψs := fun ω n y => ‖y‖ ^ 2 / 2 + (empiricalMean clampUnitIcc n (fun j => X j ω) - p) * y)
    (πs := fun ω n => shiftPlan uniformIcc01
      (-(empiricalMean clampUnitIcc n (fun j => X j ω) - p)) 0)
    (κ := 2 * α) (L := (4 * α).toNNReal) ?_
  filter_upwards [ae_path_quadMean_clampUnitIcc hXm hX hident hα β,
    ae_tendsto_empiricalMean hXm hX hident measurable_clampUnitIcc abs_clampUnitIcc_le]
    with ω ⟨_, hc, _, hpd, hlip⟩ hω
  set s : ℕ → ℝ := fun n => empiricalMean clampUnitIcc n (fun j => X j ω) - p with hsdef
  have hs0 : Tendsto (fun n => -s n) atTop (𝓝 0) := by
    have := (hω.sub_const p).neg
    rwa [sub_self, neg_zero] at this
  refine ⟨fun _ _ _ _ _ => tendsto_shiftPlan _ hs0 tendsto_const_nhds, ?_, fun n => ?_, hc,
    fun n => ?_, hpd, hlip⟩
  · rw [hlaw]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_enorm_sq_zero hs0) (fun _ => bot_le) fun n => ?_
    have h := quadTransportCost_map_add_le uniformIcc01 (-s n) 0
    rwa [map_add_zero, sub_zero] at h
  · have h := isQuadOptimalPlan_shiftPlan uniformIcc01 integrable_id_uniformIcc01 (-s n) 0
    rwa [map_add_zero] at h
  · show ∀ᵐ q ∂(uniformIcc01.map (fun x : ℝ => (x + -s n, x + 0))), _
    have hae : ∀ᵐ q ∂(uniformIcc01.map (fun x : ℝ => (x + -s n, x + 0))), q.2 = q.1 + s n :=
      (ae_map_iff (by fun_prop) (measurableSet_eq_fun measurable_snd (by fun_prop))).2
        (Eventually.of_forall fun x => by simp)
    filter_upwards [hae] with q hq
    rw [hq]
    exact hsub (s n) q.1

/-- **Non-vacuity of `tendstoInDistribution_sqrt_mul_sub_of_tendsto_plan`** (and of
`tendsto_mul_variance_remainder_of_tendsto_plan`, with the same hypotheses): the CLT
`√n(Tₙ − E Tₙ) ⇝ N(0, (2αp + β)² Var h(X₀))` for the quadratic functional of the clamped
uniform observations, `hstab` discharged through Theorem 2.8; nondegenerate when
`2αp + β ≠ 0` (`p = 1/2`). -/
theorem tendstoInDistribution_quadMean_tendsto_plan (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hlaw : μ.map (X 0) = uniformIcc01) {α : ℝ} (hα : 0 ≤ α) (β γ : ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω =>
      (2 * α * ∫ ω, clampUnitIcc (X 0 ω) ∂μ + β) * clampUnitIcc (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (quadMean α β γ clampUnitIcc n (fun j => X j ω) -
        ∫ ω', quadMean α β γ clampUnitIcc n (fun j => X j ω') ∂μ))
      atTop Y (fun _ => μ) P' := by
  obtain ⟨hTm, ⟨C, hTC⟩, hTd, -⟩ := quadMean_hyps (μ := μ) hXm hX hident (α := α) β γ
    measurable_clampUnitIcc abs_clampUnitIcc_le
  obtain ⟨θ₀, K, h1, h2, -⟩ := quadMean_Icc_hyps (μ := μ) (X := X) hα β γ abs_clampUnitIcc_le
  have hP : PosDensityOnConvex volume (μ.map (X 0)) (Set.Icc 0 1) := by
    rw [hlaw]; exact posDensityOnConvex_uniformIcc01
  exact tendstoInDistribution_sqrt_mul_sub_of_tendsto_plan hXm hX hident
    (isDualRep_quadMean_Icc hα β γ abs_clampUnitIcc_le) hTm hTC hTd
    (measurable_quadMeanIccHat measurable_clampUnitIcc abs_clampUnitIcc_le)
    (dependsOn_quadMeanIccHat abs_clampUnitIcc_le)
    (measurable_uncurry_quadMean_Icc measurable_clampUnitIcc 1 α β)
    (measurable_const.mul measurable_clampUnitIcc) h1 h2 volume hP (Metric.isBounded_Icc 0 1)
    (convexOn_halfSqNorm _ (convex_Icc 0 1).interior) (map_fst_diagPlan_eq hlaw)
    ae_diagPlan_gradient (ae_path_quadMean_clampUnitIcc hXm hX hident hα β) hY

end UnitInterval

end Examples

end EmpiricalProcess.DelBarrioLoubes
