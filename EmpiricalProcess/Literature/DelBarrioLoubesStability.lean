/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesQuadratic
import EmpiricalProcess.Bootstrap.InProbability

/-!
# del Barrio and Loubes (2019): stability of optimal potentials and the condition `hstab`

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

The abstract Theorems 3.2 and 4.1 (`tendsto_mul_variance_remainder`,
`tendstoInDistribution_sqrt_mul_sub`, `tendsto_mul_variance`) take a stability hypothesis
`hstab`: the averaged sandwich increments `n⁻¹ ∑_{i<n} E incr` tend to `0`. In the paper the
corresponding condition (10) (p. 940) comes from the a.s. convergence of centred optimal
potentials (Theorem 2.8, p. 935) and an `L²` upgrade (Theorem 2.10, p. 937). This file

* proves the pointwise potential bound of the proof of Theorem 2.10 (displays (4)–(6), p. 937);
* derives `hstab` from primitive conditions on the dual representation — a compact space of
  potentials, continuity of `θ ↦ a θ` in the uniform norm, an upper semicontinuous constant term
  and a population dual objective maximized only by potentials that differ from `a₀` by a
  constant — by an argmax-consistency argument (a finite net, Chebyshev's inequality and
  exchangeability), which replaces the graphical-convergence route of §2;
* states the abstract Theorems 3.2 and 4.1 with `hstab` discharged;
* gives a non-vacuity example (the quadratic functional of
  `EmpiricalProcess.Literature.DelBarrioLoubesQuadratic` on a compact interval of potentials).

## Main declarations

* `abs_sub_le_of_conjugate` — the bound of the proof of **Theorem 2.10** (p. 937): if
  `z₀` is a subgradient of `φ` at `x₀`, `x₀` one of `ψ` at `z₀`, and the pairs `(x₀, z₀)`,
  `(x, z)` attain equality in the Fenchel–Young inequality `φ(u) + ψ(v) ≥ ⟪u, v⟫`, then
  `|φ(x) − φ(x₀)| ≤ ‖x − x₀‖² + ‖z₀‖²/2 + ‖z‖²/2`. Only the two subgradient inequalities at the
  points used and the two equalities are assumed (no convexity, no conjugacy).
* `exists_pos_forall_abs_sub_lt_of_lt` — well-separatedness of the population maximizer on a
  compact space: near-maximizers have potentials close to `a₀` up to a constant.
* `tendsto_avg_integral_incr_of_compact` — **`hstab` discharged**: for i.i.d. observations,
  `Θ` compact, `θ ↦ a θ` continuous in the uniform norm, `a` and `a₀` bounded, `b` upper
  semicontinuous and the population objective `D(θ) = E a θ(X₀) + b θ` maximized at `θ₀` with
  every maximizer satisfying `a θ − a₀ = const`, the averaged increments tend to `0`.
* `tendsto_mul_variance_remainder_of_compact`, `tendsto_mul_variance_of_compact`,
  `tendstoInDistribution_sqrt_mul_sub_of_compact` — Theorem 3.2 and Theorem 4.1 (first two
  displays, p. 944) in abstract form, without `hstab`.
* `quadMean_Icc_hyps`, `tendsto_avg_integral_incr_quadMean_Icc`,
  `tendstoInDistribution_quadMean_Icc` — non-vacuity of `tendsto_avg_integral_incr_of_compact`
  and `tendstoInDistribution_sqrt_mul_sub_of_compact`:
  the quadratic functional `α m̂ₙ² + β m̂ₙ + γ` with potentials `θ ∈ [−H, H]` satisfies every
  hypothesis (`α ≥ 0`); its remainder is not affine in the sample when `α ≠ 0`
  (`remainder_quadMean_ne`).

## Relation to the paper, deviations, and what is not formalized

* **Route.** The paper obtains (10) from Theorem 2.8 (pointwise convergence of centred optimal
  potentials, via graphical convergence of subdifferentials, Lemma 2.1 and Proposition 2.7) and
  uniform integrability from moment bounds. Here the convergence of `a θ̂ₙ − a₀` to a constant,
  uniformly on the sample space, is proved directly from the dual representation: `θ̂ₙ`
  maximizes the empirical dual objective, the empirical objective is uniformly close to the
  population one on a finite net (Chebyshev), and uniqueness up to constants plus compactness
  turns near-optimality into closeness. Uniqueness up to constants is the abstract form of
  Corollary 2.2 (p. 932; `EmpiricalProcess.Literature.DelBarrioLoubesPotential`); for the
  quadratic transport cost with `P` of bounded support, normalised potentials on the support are
  uniformly Lipschitz and bounded, so `Θ` can be taken compact for the uniform norm
  (Arzelà–Ascoli); this is formalized in
  `EmpiricalProcess.Literature.DelBarrioLoubesConjugatePotential` (`isCompact_potSet`) and used
  for `Tₙ = W₂²(Pₙ, Q)` in `EmpiricalProcess.Literature.DelBarrioLoubesEmpiricalCLT`.
* **Hypotheses beyond the paper's.** Bounded `a` and `a₀` (bounded supports), compact `Θ`, and
  the integrability `hint` of the increments (which implicitly requires measurability of
  `ω ↦ θ̂ₙ(X(ω))`; for the transport cost a measurable selection is constructed in
  `EmpiricalProcess.Literature.DelBarrioLoubesEmpiricalCLT`). The
  conclusion is uniform in the sample space `𝒳` rather than `P`-a.s. on the interior of a
  support, so `𝒳` should be taken to be the interior of the support (of full measure under
  (3)): lower semicontinuous convex potentials can differ on the boundary.
* **Elsewhere and not formalized.** Theorem 2.8 (with the weak convergence of optimal plans as
  a hypothesis) and Proposition 2.7 are in
  `EmpiricalProcess.Literature.DelBarrioLoubesPotentialStability`, both assertions of
  Theorem 2.10 (in abstract form) in `EmpiricalProcess.Literature.DelBarrioLoubesL2Stability`;
  Remark 2.9 is in `EmpiricalProcess.Literature.DelBarrioLoubesGradientStability`. The `L²`
  convergence of Theorem 2.10 is not used to derive `hstab`; the paper's route through
  Theorem 2.8 is in `EmpiricalProcess.Literature.DelBarrioLoubesStabilityCLT`
  (`tendsto_avg_integral_incr_of_tendsto_plan`). Proposition 2.4, Theorem 2.5 and the first
  assertion of Theorem 2.6 are in `EmpiricalProcess.Literature.DelBarrioLoubesGraphical`, its
  second and third assertions in `EmpiricalProcess.Literature.DelBarrioLoubesSubdifferential`.
  Kantorovich duality for the quadratic cost (`QuadKantorovichDuality`) is proved for `P = Q`
  and for finitely supported `P` (`quadKantorovichDuality_finiteLaw`), and for finite second
  moments in finite dimension (`quadKantorovichDuality_of_memLp` in
  `EmpiricalProcess.Literature.DelBarrioLoubesBrenierConverse`); otherwise it remains a
  hypothesis.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

/-! ### Theorem 2.10: the pointwise potential bound -/

section PotentialBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace

theorem abs_inner_le_half_add (u v : E) : |⟪u, v⟫| ≤ ‖u‖ ^ 2 / 2 + ‖v‖ ^ 2 / 2 := by
  have h := abs_real_inner_le_norm u v
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- **The potential bound of Theorem 2.10** (p. 937, displays (4)–(6) and the next line): if
`φ(w) ≥ φ(x₀) + ⟪z₀, w − x₀⟫` at `w = x` ((4)), `ψ(w) ≥ ψ(z₀) + ⟪x₀, w − z₀⟫` at `w = z` ((5)),
and `φ(x₀) + ψ(z₀) = ⟪x₀, z₀⟫`, `φ(x) + ψ(z) = ⟪x, z⟫` (optimality), then
`|φ(x) − φ(x₀)| ≤ ‖x − x₀‖² + ‖z₀‖²/2 + ‖z‖²/2`. In the paper `ψ = φ*`, `z₀ ∈ ∂φ(x₀)` and
`z = ∇φ(x)`; only the inequalities at the points used are needed. -/
theorem abs_sub_le_of_conjugate {φ ψ : E → ℝ} {x₀ z₀ x z : E}
    (h4 : φ x₀ + ⟪z₀, x - x₀⟫ ≤ φ x) (h5 : ψ z₀ + ⟪x₀, z - z₀⟫ ≤ ψ z)
    (h0 : φ x₀ + ψ z₀ = ⟪x₀, z₀⟫) (h1 : φ x + ψ z = ⟪x, z⟫) :
    |φ x - φ x₀| ≤ ‖x - x₀‖ ^ 2 + ‖z₀‖ ^ 2 / 2 + ‖z‖ ^ 2 / 2 := by
  have hup : φ x - φ x₀ ≤ ⟪x - x₀, z⟫ := by
    rw [inner_sub_right] at h5
    rw [inner_sub_left]
    linarith
  have hA := abs_le.1 (abs_inner_le_half_add z₀ (x - x₀))
  have hB := abs_le.1 (abs_inner_le_half_add (x - x₀) z)
  have hd : 0 ≤ ‖x - x₀‖ ^ 2 := sq_nonneg _
  have hz₀ : 0 ≤ ‖z₀‖ ^ 2 := sq_nonneg _
  have hz : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  rw [abs_le]
  constructor <;> linarith [hA.1, hB.2]

end PotentialBound

/-! ### Well-separated maximizers and finite nets on a compact space of potentials -/

section Compact

variable {Θ 𝒳 : Type*} [TopologicalSpace Θ] [CompactSpace Θ]

/-- **Well-separatedness.** On a compact space, if `θ ↦ F θ` is continuous in the uniform norm,
`D` is upper semicontinuous and maximized at `θ₀`, and every maximizer `θ` has `F θ` constant,
then near-maximizers have small oscillation: for `η > 0` there is `κ > 0` with
`D θ > D θ₀ − κ → |F θ y − F θ z| < η` for all `y`, `z`. -/
theorem exists_pos_forall_abs_sub_lt_of_lt {F : Θ → 𝒳 → ℝ} {D : Θ → ℝ} {θ₀ : Θ}
    (hF : ∀ θ, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ y, |F θ' y - F θ y| ≤ ε)
    (hD : UpperSemicontinuous D) (hmax : ∀ θ, D θ ≤ D θ₀)
    (huniq : ∀ θ, D θ = D θ₀ → ∀ y z, F θ y = F θ z) {η : ℝ} (hη : 0 < η) :
    ∃ κ > 0, ∀ θ, D θ₀ - κ < D θ → ∀ y z, |F θ y - F θ z| < η := by
  set S : Set Θ := {θ | ∃ y z, η ≤ |F θ y - F θ z|} with hS
  have hcl : ∀ θ ∈ closure S, D θ < D θ₀ := by
    intro θ hθ
    obtain ⟨θ', hθ'W, y, z, hyz⟩ :=
      mem_closure_iff_nhds.1 hθ _ (hF θ (η / 4) (by positivity))
    simp only [Set.mem_ofPred_eq] at hθ'W
    have h1 := abs_le.1 (hθ'W y)
    have h2 := abs_le.1 (hθ'W z)
    have hpos : η / 2 ≤ |F θ y - F θ z| := by
      rcases le_abs.1 hyz with h | h
      · exact le_abs.2 (Or.inl (by linarith [h1.1, h1.2, h2.1, h2.2]))
      · exact le_abs.2 (Or.inr (by linarith [h1.1, h1.2, h2.1, h2.2]))
    refine lt_of_le_of_ne (hmax θ) fun he => ?_
    rw [huniq θ he y z, sub_self, abs_zero] at hpos
    linarith
  rcases (closure S).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun θ _ y z => ?_⟩
    by_contra hc
    have hm : θ ∈ closure S := subset_closure ⟨y, z, not_lt.1 hc⟩
    rw [he] at hm
    exact hm
  · obtain ⟨θ₁, hθ₁, hmax₁⟩ :=
      (hD.upperSemicontinuousOn _).exists_isMaxOn hne isClosed_closure.isCompact
    refine ⟨D θ₀ - D θ₁, sub_pos.2 (hcl θ₁ hθ₁), fun θ hθ y z => ?_⟩
    by_contra hc
    have hm : θ ∈ closure S := subset_closure ⟨y, z, not_lt.1 hc⟩
    have := isMaxOn_iff.1 hmax₁ θ hm
    linarith

/-- A finite `η`-net for the uniform norm, from compactness of `Θ` and continuity of `θ ↦ a θ`
in the uniform norm. -/
theorem exists_finset_forall_abs_sub_le {a : Θ → 𝒳 → ℝ}
    (ha : ∀ θ, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ y, |a θ' y - a θ y| ≤ ε) {η : ℝ} (hη : 0 < η) :
    ∃ N : Finset Θ, ∀ θ, ∃ k ∈ N, ∀ y, |a θ y - a k y| ≤ η := by
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun θ => {θ' | ∀ y, |a θ' y - a θ y| ≤ η}) fun θ => ha θ η hη
  refine ⟨t, fun θ => ?_⟩
  have hθ : θ ∈ ⋃ k ∈ t, {θ' | ∀ y, |a θ' y - a k y| ≤ η} := by
    rw [ht]
    trivial
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hθ
  exact hθ

end Compact

/-! ### Deterministic consistency of the empirical dual optimizer -/

section Consistency

variable {𝒳 Θ : Type*} {T : ℕ → (ℕ → 𝒳) → ℝ} {a : Θ → 𝒳 → ℝ} {b : Θ → ℝ}
  {θhat : ℕ → (ℕ → 𝒳) → Θ}

theorem empiricalMean_sub_empiricalMean (f g : 𝒳 → ℝ) (n : ℕ) (x : ℕ → 𝒳) :
    empiricalMean f n x - empiricalMean g n x = empiricalMean (fun y => f y - g y) n x := by
  simp only [empiricalMean, sum_sub_distrib, mul_sub]

/-- If the empirical means of a finite `η`-net are within `η` of their population values `M`,
the empirical dual optimizer is `6η`-optimal for the population objective `M + b`. -/
theorem le_add_of_net (hrep : IsDualRep T a b θhat) {M : Θ → ℝ} {η : ℝ} {N : Finset Θ}
    (hnet : ∀ θ, ∃ k ∈ N, ∀ y, |a θ y - a k y| ≤ η)
    (hM : ∀ θ θ', (∀ y, |a θ y - a θ' y| ≤ η) → |M θ - M θ'| ≤ η)
    {n : ℕ} (hn : 0 < n) {x : ℕ → 𝒳} (hx : ∀ k ∈ N, |empiricalMean (a k) n x - M k| ≤ η)
    (θ₀ : Θ) : M θ₀ + b θ₀ - 6 * η ≤ M (θhat n x) + b (θhat n x) := by
  have hdev : ∀ θ, |empiricalMean (a θ) n x - M θ| ≤ 3 * η := by
    intro θ
    obtain ⟨k, hk, hθk⟩ := hnet θ
    have h1 : |empiricalMean (a θ) n x - empiricalMean (a k) n x| ≤ η := by
      rw [empiricalMean_sub_empiricalMean]
      exact abs_inv_mul_sum_le hθk n x
    have h1' := abs_le.1 h1
    have h2 := abs_le.1 (hx k hk)
    have h3 := abs_le.1 (hM θ k hθk)
    rw [abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2.1, h2.2, h3.1, h3.2]
  have hle := hrep.le n hn θ₀ x
  rw [hrep.eq n hn x] at hle
  have e : ∀ θ, dualObj a b n θ x = empiricalMean (a θ) n x + b θ := fun θ => rfl
  rw [e, e] at hle
  have d0 := abs_le.1 (hdev θ₀)
  have d1 := abs_le.1 (hdev (θhat n x))
  linarith [d0.1, d0.2, d1.1, d1.2]

/-- The samples of size `n` at which some member of the net `N` has an empirical mean more
than `η` away from its population value `M k`. -/
def netDevSet (a : Θ → 𝒳 → ℝ) (M : Θ → ℝ) (N : Finset Θ) (η : ℝ) (n : ℕ) :
    Set (Fin n → 𝒳) :=
  {y | ∃ k ∈ N, η < |(n : ℝ)⁻¹ * ∑ j, a k (y j) - M k|}

theorem mem_netDevSet_iff {M : Θ → ℝ} {N : Finset Θ} {η : ℝ} {n : ℕ} (x : ℕ → 𝒳) :
    (fun j : Fin n => x j) ∈ netDevSet a M N η n ↔
      ∃ k ∈ N, η < |empiricalMean (a k) n x - M k| := by
  have h : ∀ k, ∑ j : Fin n, a k (x j) = ∑ j ∈ range n, a k (x j) := fun k =>
    Fin.sum_univ_eq_sum_range (fun j => a k (x j)) n
  simp only [netDevSet, Set.mem_ofPred_eq, empiricalMean, h]

theorem measurableSet_netDevSet [MeasurableSpace 𝒳] (ham : ∀ θ, Measurable (a θ))
    (M : Θ → ℝ) (N : Finset Θ) (η : ℝ) (n : ℕ) : MeasurableSet (netDevSet a M N η n) := by
  have : netDevSet a M N η n =
      ⋃ k ∈ N, {y : Fin n → 𝒳 | η < |(n : ℝ)⁻¹ * ∑ j, a k (y j) - M k|} := by
    ext y
    simp [netDevSet]
  rw [this]
  refine Finset.measurableSet_biUnion _ fun k _ => measurableSet_lt measurable_const ?_
  exact continuous_abs.measurable.comp ((measurable_const.mul (Finset.measurable_sum _
    fun j _ => (ham k).comp (measurable_pi_apply j))).sub measurable_const)

end Consistency

/-! ### Probability bounds and the discharge of `hstab` -/

section Probability

variable {𝒳 Θ : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}
  {T : ℕ → (ℕ → 𝒳) → ℝ} {a : Θ → 𝒳 → ℝ} {b : Θ → ℝ} {θhat : ℕ → (ℕ → 𝒳) → Θ}
  {a₀ : 𝒳 → ℝ}

/-- Events defined by `n` distinct observations of an i.i.d. sequence have the same
probability whichever observations are used. -/
theorem measureReal_sample_comp_injective (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {n : ℕ} {A : Set (Fin n → 𝒳)}
    (hA : MeasurableSet A) {g : Fin n → ℕ} (hg : Function.Injective g) :
    μ.real {ω | (fun j => X (g j) ω) ∈ A} = μ.real {ω | (fun j : Fin n => X j ω) ∈ A} := by
  have hm : ∀ g : Fin n → ℕ, Measurable fun ω (j : Fin n) => X (g j) ω := fun g =>
    measurable_pi_iff.2 fun j => hXm (g j)
  have e1 := map_fun_eq_pi hXm hX hident hg
  have e2 := map_fun_eq_pi hXm hX hident (g := fun j : Fin n => (j : ℕ)) Fin.val_injective
  have p1 : {ω | (fun j => X (g j) ω) ∈ A} = (fun ω (j : Fin n) => X (g j) ω) ⁻¹' A := rfl
  have p2 : {ω | (fun j : Fin n => X j ω) ∈ A} =
      (fun ω (j : Fin n) => X ((fun j : Fin n => (j : ℕ)) j) ω) ⁻¹' A := rfl
  simp only [measureReal_def]
  rw [p1, p2, ← Measure.map_apply (hm g) hA, ← Measure.map_apply (hm _) hA, e1, e2]

/-- **Chebyshev over a finite net**: the probability that some member of the net deviates by
more than `η` is at most `n⁻¹ ∑_{k ∈ N} Var a k(X₀) / η²`. -/
theorem measureReal_netDevSet_le (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (ham : ∀ θ, Measurable (a θ)) {K : ℝ}
    (haK : ∀ θ y, |a θ y| ≤ K) (N : Finset Θ) {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 0 < n) :
    μ.real {ω | (fun j : Fin n => X j ω) ∈
        netDevSet a (fun θ => ∫ ω, a θ (X 0 ω) ∂μ) N η n} ≤
      (n : ℝ)⁻¹ * ∑ k ∈ N, Var[fun ω => a k (X 0 ω); μ] / η ^ 2 := by
  set M : Θ → ℝ := fun θ => ∫ ω, a θ (X 0 ω) ∂μ with hMdef
  have hset : {ω | (fun j : Fin n => X j ω) ∈ netDevSet a M N η n} ⊆
      ⋃ k ∈ N, {ω | η ^ 2 ≤ (empiricalMean (a k) n (fun j => X j ω) - M k) ^ 2} := by
    intro ω hω
    obtain ⟨k, hk, hlt⟩ := (mem_netDevSet_iff (fun j => X j ω)).1 hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨k, hk, ?_⟩
    rw [← sq_abs (empiricalMean (a k) n (fun j => X j ω) - M k)]
    exact pow_le_pow_left₀ hη.le hlt.le 2
  refine (measureReal_mono hset (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hsample : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have hmeas : Measurable fun ω => (empiricalMean (a k) n (fun j => X j ω) - M k) ^ 2 :=
    (((measurable_empiricalMean (ham k) n).comp hsample).sub measurable_const).pow_const 2
  have hint : Integrable (fun ω => (empiricalMean (a k) n (fun j => X j ω) - M k) ^ 2) μ :=
    integrable_of_abs_le hmeas (C := (K + |M k|) ^ 2) fun ω =>
      abs_sq_le_of_le (abs_sub_le_add_of_le (abs_inv_mul_sum_le (haK k) n _) le_rfl)
  have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
    hint (η ^ 2)
  rw [integral_sq_empiricalMean_sub hXm hX hident (ham k) (haK k) hn] at hm
  have hη2 : 0 < η ^ 2 := by positivity
  calc μ.real {ω | η ^ 2 ≤ (empiricalMean (a k) n (fun j => X j ω) - M k) ^ 2}
      ≤ ((n : ℝ)⁻¹ * Var[fun ω => a k (X 0 ω); μ]) / η ^ 2 := by
        rw [le_div_iff₀ hη2]
        linarith
    _ = (n : ℝ)⁻¹ * (Var[fun ω => a k (X 0 ω); μ] / η ^ 2) := by ring

/-- **`hstab` from compactness and uniqueness of the population potential** (library's own; it
replaces the stability route of Theorems 2.8 and 2.10, pp. 935–937, toward (10), p. 940).
Let `X₀, X₁, …` be i.i.d., `T` have a dual representation (`IsDualRep`) over a compact space `Θ`
of potentials with `θ ↦ a θ` continuous in the uniform norm, `a` and `a₀` bounded by `K`, `b`
upper semicontinuous, and let `D(θ) = E a θ(X₀) + b θ` be maximized at `θ₀`, every maximizer
`θ` having `a θ − a₀` constant (uniqueness of the optimal potential up to a constant, the
abstract form of Corollary 2.2, p. 932). Then the averaged increment bound tends to `0`, which is
the hypothesis `hstab` of `tendsto_mul_variance_remainder`. `hint` implicitly requires
measurability of `ω ↦ θhat n (X ω)`. -/
theorem tendsto_avg_integral_incr_of_compact [TopologicalSpace Θ] [CompactSpace Θ]
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hrep : IsDualRep T a b θhat) {K : ℝ}
    (ham : ∀ θ, Measurable (a θ)) (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (hacont : ∀ θ, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ y, |a θ' y - a θ y| ≤ ε)
    (hb : UpperSemicontinuous b) {θ₀ : Θ}
    (hmax : ∀ θ, ∫ ω, a θ (X 0 ω) ∂μ + b θ ≤ ∫ ω, a θ₀ (X 0 ω) ∂μ + b θ₀)
    (huniq : ∀ θ, ∫ ω, a θ (X 0 ω) ∂μ + b θ = ∫ ω, a θ₀ (X 0 ω) ∂μ + b θ₀ →
      ∀ y z, pdiff a a₀ θ y = pdiff a a₀ θ z)
    (hint : ∀ n, ∀ i < n,
      Integrable (fun ω => incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω)) μ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ)
      atTop (𝓝 0) := by
  classical
  set M : Θ → ℝ := fun θ => ∫ ω, a θ (X 0 ω) ∂μ with hMdef
  have hai : ∀ θ, Integrable (fun ω => a θ (X 0 ω)) μ := fun θ =>
    integrable_of_abs_le ((ham θ).comp (hXm 0)) fun ω => haK θ _
  have hM : ∀ θ θ' (ε : ℝ), (∀ y, |a θ y - a θ' y| ≤ ε) → |M θ - M θ'| ≤ ε := by
    intro θ θ' ε h
    simp only [hMdef]
    rw [← integral_sub (hai θ) (hai θ')]
    have h1 : ∫ ω, (a θ (X 0 ω) - a θ' (X 0 ω)) ∂μ ≤ ε := by
      have := integral_mono ((hai θ).sub (hai θ')) (integrable_const ε)
        fun ω => (abs_le.1 (h (X 0 ω))).2
      simpa using this
    have h2 : -ε ≤ ∫ ω, (a θ (X 0 ω) - a θ' (X 0 ω)) ∂μ := by
      have := integral_mono (integrable_const (-ε)) ((hai θ).sub (hai θ'))
        fun ω => (abs_le.1 (h (X 0 ω))).1
      simpa using this
    exact abs_le.2 ⟨h2, h1⟩
  have hMc : Continuous M := by
    rw [Metric.continuous_iff']
    intro θ ε hε
    filter_upwards [hacont θ (ε / 2) (by positivity)] with θ' h
    rw [Real.dist_eq]
    exact (hM θ' θ (ε / 2) h).trans_lt (by linarith)
  have hD : UpperSemicontinuous fun θ => M θ + b θ := hMc.upperSemicontinuous.add hb
  have hF : ∀ θ, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ y, |pdiff a a₀ θ' y - pdiff a a₀ θ y| ≤ ε := by
    intro θ ε hε
    filter_upwards [hacont θ ε hε] with θ' h y
    simp only [pdiff]
    rw [show a θ' y - a₀ y - (a θ y - a₀ y) = a θ' y - a θ y by ring]
    exact h y
  have hsq : ∀ θ y z, (pdiff a a₀ θ y - pdiff a a₀ θ z) ^ 2 ≤ 16 * K ^ 2 := by
    intro θ y z
    have hpd : ∀ w, |pdiff a a₀ θ w| ≤ 2 * K := fun w => by
      simp only [pdiff]
      linarith [abs_sub (a θ w) (a₀ w), haK θ w, ha₀K w]
    have h4 : |pdiff a a₀ θ y - pdiff a a₀ θ z| ≤ 4 * K := by
      linarith [abs_sub (pdiff a a₀ θ y) (pdiff a a₀ θ z), hpd y, hpd z]
    calc (pdiff a a₀ θ y - pdiff a a₀ θ z) ^ 2 = |pdiff a a₀ θ y - pdiff a a₀ θ z| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (4 * K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
      _ = 16 * K ^ 2 := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ρ := Real.sqrt (ε / 8) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ2 : ρ ^ 2 = ε / 8 := Real.sq_sqrt (by positivity)
  obtain ⟨κ, hκ, hsep⟩ := exists_pos_forall_abs_sub_lt_of_lt hF hD hmax huniq hρ
  set η := κ / 7 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨N, hnet⟩ := exists_finset_forall_abs_sub_le hacont hη
  set c : ℝ := ∑ k ∈ N, Var[fun ω => a k (X 0 ω); μ] / η ^ 2 with hc
  have hc0 : 0 ≤ c := sum_nonneg fun k _ => div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  have hgood : ∀ n, 0 < n → ∀ x : ℕ → 𝒳, (fun j : Fin n => x j) ∉ netDevSet a M N η n →
      ∀ y z, |pdiff a a₀ (θhat n x) y - pdiff a a₀ (θhat n x) z| < ρ := by
    intro n hn x hx
    have hx' : ∀ k ∈ N, |empiricalMean (a k) n x - M k| ≤ η := fun k hk =>
      not_lt.1 fun h => hx ((mem_netDevSet_iff x).2 ⟨k, hk, h⟩)
    have := le_add_of_net hrep hnet (fun θ θ' h => hM θ θ' η h) hn hx' θ₀
    exact hsep _ (by linarith)
  have hsmall : ∀ u : ℝ, |u| < ρ → u ^ 2 ≤ ρ ^ 2 := fun u hu => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hu.le 2
  have hterm : ∀ n, 0 < n → ∀ i < n,
      ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ ≤
        2 * ρ ^ 2 + 16 * K ^ 2 * (2 * ((n : ℝ)⁻¹ * c)) := by
    intro n hn i hi
    set A := netDevSet a M N η n with hAdef
    have hA : MeasurableSet A := measurableSet_netDevSet ham M N η n
    let g : Fin n → ℕ := fun j => if (j : ℕ) = i then n + i else j
    have hg : Function.Injective g := by
      intro j j' h
      simp only [g] at h
      apply Fin.ext
      split_ifs at h with h1 h2 h2 <;> omega
    have hupd : ∀ ω, (fun j : Fin n => Function.update (fun k => X k ω) i (X (n + i) ω) j) =
        fun j => X (g j) ω := by
      intro ω
      funext j
      simp only [g]
      split_ifs with h
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h]
    have hsm : ∀ g : Fin n → ℕ, Measurable fun ω (j : Fin n) => X (g j) ω := fun g =>
      measurable_pi_iff.2 fun j => hXm (g j)
    set B1 : Set Ω := {ω | (fun j : Fin n => X j ω) ∈ A} with hB1def
    set B2 : Set Ω := {ω | (fun j => X (g j) ω) ∈ A} with hB2def
    have hB1 : MeasurableSet B1 := (hsm fun j : Fin n => (j : ℕ)) hA
    have hB2 : MeasurableSet B2 := (hsm g) hA
    have hP1 : μ.real B1 ≤ (n : ℝ)⁻¹ * c :=
      measureReal_netDevSet_le hXm hX hident ham haK N hη hn
    have hP2 : μ.real B2 ≤ (n : ℝ)⁻¹ * c := by
      rw [hB2def, measureReal_sample_comp_injective hXm hX hident hA hg]
      exact hP1
    have hpt : ∀ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ≤
        2 * ρ ^ 2 + 16 * K ^ 2 * (B1.indicator 1 ω + B2.indicator 1 ω) := by
      intro ω
      simp only [incr]
      have t1 : (pdiff a a₀ (θhat n fun j => X j ω) (X i ω) -
          pdiff a a₀ (θhat n fun j => X j ω) (X (n + i) ω)) ^ 2 ≤
          ρ ^ 2 + 16 * K ^ 2 * B1.indicator 1 ω := by
        by_cases h : ω ∈ B1
        · rw [Set.indicator_of_mem h]
          have := hsq (θhat n fun j => X j ω) (X i ω) (X (n + i) ω)
          simp only [Pi.one_apply, mul_one]
          nlinarith [sq_nonneg ρ]
        · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
          exact hsmall _ (hgood n hn (fun k => X k ω) (fun hmem => h hmem) _ _)
      have t2 : (pdiff a a₀ (θhat n (Function.update (fun j => X j ω) i (X (n + i) ω)))
          (X (n + i) ω) - pdiff a a₀ (θhat n (Function.update (fun j => X j ω) i
          (X (n + i) ω))) (X i ω)) ^ 2 ≤ ρ ^ 2 + 16 * K ^ 2 * B2.indicator 1 ω := by
        by_cases h : ω ∈ B2
        · rw [Set.indicator_of_mem h]
          have := hsq (θhat n (Function.update (fun j => X j ω) i (X (n + i) ω)))
            (X (n + i) ω) (X i ω)
          simp only [Pi.one_apply, mul_one]
          nlinarith [sq_nonneg ρ]
        · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
          refine hsmall _ (hgood n hn _ ?_ _ _)
          rw [hupd ω]
          exact fun hmem => h hmem
      linarith
    have i1 : Integrable (B1.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hB1
    have i2 : Integrable (B2.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hB2
    have hbi : Integrable (fun ω => 2 * ρ ^ 2 + 16 * K ^ 2 *
        (B1.indicator 1 ω + B2.indicator 1 ω)) μ :=
      (integrable_const _).add ((i1.add i2).const_mul _)
    calc ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ
        ≤ ∫ ω, (2 * ρ ^ 2 + 16 * K ^ 2 * (B1.indicator 1 ω + B2.indicator 1 ω)) ∂μ :=
          integral_mono (hint n i hi) hbi hpt
      _ = 2 * ρ ^ 2 + 16 * K ^ 2 * (μ.real B1 + μ.real B2) := by
          have i12 : Integrable (fun ω => B1.indicator (1 : Ω → ℝ) ω + B2.indicator 1 ω) μ :=
            i1.add i2
          have e : ∫ ω, (2 * ρ ^ 2 + 16 * K ^ 2 * (B1.indicator 1 ω + B2.indicator 1 ω)) ∂μ =
              ∫ _ω, 2 * ρ ^ 2 ∂μ + ∫ ω, 16 * K ^ 2 * (B1.indicator 1 ω + B2.indicator 1 ω) ∂μ :=
            integral_add (integrable_const _) (i12.const_mul _)
          rw [e, integral_const, integral_const_mul (16 * K ^ 2), integral_add i1 i2,
            integral_indicator_one hB1, integral_indicator_one hB2]
          simp
      _ ≤ 2 * ρ ^ 2 + 16 * K ^ 2 * (2 * ((n : ℝ)⁻¹ * c)) := by
          have hK2 : 0 ≤ 16 * K ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add hP1 hP2) hK2]
  have hlim : Tendsto (fun n : ℕ => 16 * K ^ 2 * (2 * ((n : ℝ)⁻¹ * c))) atTop (𝓝 0) := by
    have := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const c).const_mul 2
      |>.const_mul (16 * K ^ 2)
    simpa using this
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < ε / 2)))
  refine ⟨max N0 1, fun n hn => ?_⟩
  have hn0 : 0 < n := lt_of_lt_of_le one_pos (le_of_max_le_right hn)
  have hincr0 : ∀ i, 0 ≤ ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ :=
    fun i => integral_nonneg fun ω => by simp only [incr]; positivity
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ *
      ∑ i ∈ range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sum_nonneg fun i _ => hincr0 i)
  have hsum : (n : ℝ)⁻¹ *
      ∑ i ∈ range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ ≤
      2 * ρ ^ 2 + 16 * K ^ 2 * (2 * ((n : ℝ)⁻¹ * c)) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    calc (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ
        ≤ (n : ℝ)⁻¹ * ∑ _i ∈ range n, (2 * ρ ^ 2 + 16 * K ^ 2 * (2 * ((n : ℝ)⁻¹ * c))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => hterm n hn0 i (mem_range.1 hi))
            (inv_nonneg.2 hn'.le)
      _ = 2 * ρ ^ 2 + 16 * K ^ 2 * (2 * ((n : ℝ)⁻¹ * c)) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          field_simp
  have h2 := hN0 n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- **Theorem 3.2** (p. 940), abstract form, with `hstab` discharged
(`tendsto_avg_integral_incr_of_compact`): `n Var Rₙ → 0`. -/
theorem tendsto_mul_variance_remainder_of_compact [TopologicalSpace Θ] [CompactSpace Θ]
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hrep : IsDualRep T a b θhat) {C K : ℝ}
    (hTm : ∀ n, Measurable (T n)) (hTC : ∀ n x, |T n x| ≤ C)
    (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ)) (ha₀m : Measurable a₀)
    (ham : ∀ θ, Measurable (a θ)) (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (hacont : ∀ θ, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ y, |a θ' y - a θ y| ≤ ε)
    (hb : UpperSemicontinuous b) {θ₀ : Θ}
    (hmax : ∀ θ, ∫ ω, a θ (X 0 ω) ∂μ + b θ ≤ ∫ ω, a θ₀ (X 0 ω) ∂μ + b θ₀)
    (huniq : ∀ θ, ∫ ω, a θ (X 0 ω) ∂μ + b θ = ∫ ω, a θ₀ (X 0 ω) ∂μ + b θ₀ →
      ∀ y z, pdiff a a₀ θ y = pdiff a a₀ θ z)
    (hint : ∀ n, ∀ i < n,
      Integrable (fun ω => incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω)) μ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder T a₀ n (fun j => X j ω) -
      ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ) ^ 2 ∂μ) atTop (𝓝 0) :=
  tendsto_mul_variance_remainder hXm hX hrep hTm hTC hTd ha₀m ha₀K hint
    (tendsto_avg_integral_incr_of_compact hXm hX hident hrep ham haK ha₀K hacont hb hmax huniq
      hint)

/-- **Theorem 4.1** (p. 944), first display, abstract form, with `hstab` discharged:
`n Var Tₙ → Var a₀(X₀)`. -/
theorem tendsto_mul_variance_of_compact [TopologicalSpace Θ] [CompactSpace Θ]
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hrep : IsDualRep T a b θhat) {C K : ℝ}
    (hTm : ∀ n, Measurable (T n)) (hTC : ∀ n x, |T n x| ≤ C)
    (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ)) (ha₀m : Measurable a₀)
    (ham : ∀ θ, Measurable (a θ)) (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (hacont : ∀ θ, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ y, |a θ' y - a θ y| ≤ ε)
    (hb : UpperSemicontinuous b) {θ₀ : Θ}
    (hmax : ∀ θ, ∫ ω, a θ (X 0 ω) ∂μ + b θ ≤ ∫ ω, a θ₀ (X 0 ω) ∂μ + b θ₀)
    (huniq : ∀ θ, ∫ ω, a θ (X 0 ω) ∂μ + b θ = ∫ ω, a θ₀ (X 0 ω) ∂μ + b θ₀ →
      ∀ y z, pdiff a a₀ θ y = pdiff a a₀ θ z)
    (hint : ∀ n, ∀ i < n,
      Integrable (fun ω => incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω)) μ) :
    Tendsto (fun n : ℕ => (n : ℝ) * Var[fun ω => T n (fun j => X j ω); μ]) atTop
      (𝓝 (Var[fun ω => a₀ (X 0 ω); μ])) :=
  tendsto_mul_variance hXm hX hident hrep hTm hTC hTd ha₀m ha₀K hint
    (tendsto_avg_integral_incr_of_compact hXm hX hident hrep ham haK ha₀K hacont hb hmax huniq
      hint)

/-- **Theorem 4.1** (p. 944), CLT, abstract form, with `hstab` discharged:
`√n(Tₙ − E Tₙ) ⇝ N(0, Var a₀(X₀))`. -/
theorem tendstoInDistribution_sqrt_mul_sub_of_compact [TopologicalSpace Θ] [CompactSpace Θ]
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hrep : IsDualRep T a b θhat) {C K : ℝ}
    (hTm : ∀ n, Measurable (T n)) (hTC : ∀ n x, |T n x| ≤ C)
    (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ)) (ha₀m : Measurable a₀)
    (ham : ∀ θ, Measurable (a θ)) (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (hacont : ∀ θ, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ y, |a θ' y - a θ y| ≤ ε)
    (hb : UpperSemicontinuous b) {θ₀ : Θ}
    (hmax : ∀ θ, ∫ ω, a θ (X 0 ω) ∂μ + b θ ≤ ∫ ω, a θ₀ (X 0 ω) ∂μ + b θ₀)
    (huniq : ∀ θ, ∫ ω, a θ (X 0 ω) ∂μ + b θ = ∫ ω, a θ₀ (X 0 ω) ∂μ + b θ₀ →
      ∀ y z, pdiff a a₀ θ y = pdiff a a₀ θ z)
    (hint : ∀ n, ∀ i < n,
      Integrable (fun ω => incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω)) μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => a₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (T n (fun j => X j ω) - ∫ ω', T n (fun j => X j ω') ∂μ))
      atTop Y (fun _ => μ) P' :=
  tendstoInDistribution_sqrt_mul_sub hXm hX hident hrep hTm hTC hTd ha₀m ha₀K hint
    (tendsto_avg_integral_incr_of_compact hXm hX hident hrep ham haK ha₀K hacont hb hmax huniq
      hint) hY

/-! ### Non-vacuity: the quadratic functional with a compact interval of potentials -/

/-- The empirical mean as a point of `[−H, H]` when `|h| ≤ H`. -/
noncomputable def quadMeanIccHat {h : 𝒳 → ℝ} {H : ℝ} (hH : ∀ y, |h y| ≤ H) (n : ℕ)
    (x : ℕ → 𝒳) : Set.Icc (-H) H :=
  ⟨empiricalMean h n x, abs_le.1 (abs_inv_mul_sum_le hH n x)⟩

omit [MeasurableSpace 𝒳] in
/-- The tangent-line dual representation of `quadMean` with potentials in `[−H, H]`. -/
theorem isDualRep_quadMean_Icc {α : ℝ} (hα : 0 ≤ α) (β γ : ℝ) {h : 𝒳 → ℝ} {H : ℝ}
    (hH : ∀ y, |h y| ≤ H) :
    IsDualRep (quadMean α β γ h) (fun (θ : Set.Icc (-H) H) y => (2 * α * θ + β) * h y)
      (fun θ => γ - α * (θ : ℝ) ^ 2) (quadMeanIccHat hH) where
  le n hn θ x := (isDualRep_quadMean hα β γ h).le n hn θ x
  eq n hn x := (isDualRep_quadMean hα β γ h).eq n hn x

omit [MeasurableSpace 𝒳] in
/-- The hypotheses of `tendsto_avg_integral_incr_of_compact` other than the dual representation
and integrability, for the quadratic functional with potentials in `[−H, H]` (`α ≥ 0`,
`|h| ≤ H`): `θ₀ = p = E h(X₀)`, `a₀ = (2αp + β) h`. -/
theorem quadMean_Icc_hyps {α : ℝ} (hα : 0 ≤ α) (β γ : ℝ)
    {h : 𝒳 → ℝ} {H : ℝ} (hH : ∀ y, |h y| ≤ H) :
    ∃ (θ₀ : Set.Icc (-H) H) (K : ℝ),
      (∀ (θ : Set.Icc (-H) H) y, |(2 * α * (θ : ℝ) + β) * h y| ≤ K) ∧
      (∀ y, |(2 * α * ∫ ω, h (X 0 ω) ∂μ + β) * h y| ≤ K) ∧
      (∀ θ : Set.Icc (-H) H, ∀ ε > 0, ∀ᶠ θ' : Set.Icc (-H) H in 𝓝 θ,
        ∀ y, |(2 * α * (θ' : ℝ) + β) * h y - (2 * α * (θ : ℝ) + β) * h y| ≤ ε) ∧
      UpperSemicontinuous (fun θ : Set.Icc (-H) H => γ - α * (θ : ℝ) ^ 2) ∧
      (∀ θ : Set.Icc (-H) H, ∫ ω, (2 * α * (θ : ℝ) + β) * h (X 0 ω) ∂μ + (γ - α * (θ : ℝ) ^ 2)
        ≤ ∫ ω, (2 * α * (θ₀ : ℝ) + β) * h (X 0 ω) ∂μ + (γ - α * (θ₀ : ℝ) ^ 2)) ∧
      (∀ θ : Set.Icc (-H) H,
        ∫ ω, (2 * α * (θ : ℝ) + β) * h (X 0 ω) ∂μ + (γ - α * (θ : ℝ) ^ 2) =
          ∫ ω, (2 * α * (θ₀ : ℝ) + β) * h (X 0 ω) ∂μ + (γ - α * (θ₀ : ℝ) ^ 2) →
        ∀ y z, pdiff (fun (θ : Set.Icc (-H) H) y => (2 * α * θ + β) * h y)
          (fun y => (2 * α * ∫ ω, h (X 0 ω) ∂μ + β) * h y) θ y =
          pdiff (fun (θ : Set.Icc (-H) H) y => (2 * α * θ + β) * h y)
          (fun y => (2 * α * ∫ ω, h (X 0 ω) ∂μ + β) * h y) θ z) := by
  set p := ∫ ω, h (X 0 ω) ∂μ with hpdef
  have hp : |p| ≤ H := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => h (X 0 ω)) (C := H)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hH _)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  have hpI : p ∈ Set.Icc (-H) H := abs_le.1 hp
  have hcoef : ∀ θ : ℝ, |θ| ≤ H → ∀ y, |(2 * α * θ + β) * h y| ≤ (2 * α * |H| + |β|) * |H| := by
    intro θ hθ y
    rw [abs_mul]
    have h1 : |2 * α * θ + β| ≤ 2 * α * |H| + |β| := by
      calc |2 * α * θ + β| ≤ |2 * α * θ| + |β| := abs_add_le _ _
        _ = 2 * α * |θ| + |β| := by rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ 2 * α * |H| + |β| := add_le_add_left
          (mul_le_mul_of_nonneg_left (hθ.trans (le_abs_self H)) (by positivity)) _
    exact mul_le_mul h1 ((hH y).trans (le_abs_self H)) (abs_nonneg _) (by positivity)
  refine ⟨⟨p, hpI⟩, (2 * α * |H| + |β|) * |H|, fun θ y => hcoef θ (abs_le.2 θ.2) y,
    fun y => hcoef p hp y, ?_, ?_, ?_, ?_⟩
  · intro θ ε hε
    have hd : 0 < 2 * α * |H| + 1 := by positivity
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε / (2 * α * |H| + 1), by positivity, fun θ' hθ' y => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hθ'
    have e : (2 * α * (θ' : ℝ) + β) * h y - (2 * α * (θ : ℝ) + β) * h y =
        2 * α * ((θ' : ℝ) - θ) * h y := by ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * α)]
    have hy : |h y| ≤ |H| := (hH y).trans (le_abs_self H)
    calc 2 * α * |(θ' : ℝ) - θ| * |h y| ≤ 2 * α * (ε / (2 * α * |H| + 1)) * |H| := by
          gcongr
      _ = ε * (2 * α * |H| / (2 * α * |H| + 1)) := by ring
      _ ≤ ε * 1 := by
          gcongr
          rw [div_le_one hd]
          linarith
      _ = ε := mul_one ε
  · exact (continuous_const.sub (continuous_const.mul
      (continuous_subtype_val.pow 2))).upperSemicontinuous
  · intro θ
    simp only [integral_const_mul]
    rw [← hpdef]
    nlinarith [mul_nonneg hα (sq_nonneg ((θ : ℝ) - p))]
  · intro θ hθ y z
    simp only [integral_const_mul] at hθ
    rw [← hpdef] at hθ
    have hq : α * ((θ : ℝ) - p) ^ 2 = 0 := by linarith
    have h2 : (α * ((θ : ℝ) - p)) ^ 2 = 0 := by
      have : (α * ((θ : ℝ) - p)) ^ 2 = α * (α * ((θ : ℝ) - p) ^ 2) := by ring
      rw [this, hq, mul_zero]
    have h3 : α * ((θ : ℝ) - p) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
    have hz : ∀ w, pdiff (fun (θ : Set.Icc (-H) H) y => (2 * α * θ + β) * h y)
        (fun y => (2 * α * p + β) * h y) θ w = 0 := fun w => by
      simp only [pdiff]
      have : (2 * α * (θ : ℝ) + β) * h w - (2 * α * p + β) * h w =
          2 * (α * ((θ : ℝ) - p)) * h w := by ring
      rw [this, h3]
      ring
    rw [hz, hz]

/-- **Non-vacuity of `tendsto_avg_integral_incr_of_compact`**: for the quadratic functional
`α m̂ₙ² + β m̂ₙ + γ` (`α ≥ 0`, `|h| ≤ H`) with potentials `θ ∈ [−H, H]`, every hypothesis holds
with `a₀ = (2αp + β) h`, `p = E h(X₀)`, `θ₀ = p` (`quadMean_Icc_hyps`), and the conclusion
`hstab` follows. -/
theorem tendsto_avg_integral_incr_quadMean_Icc (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {α : ℝ} (hα : 0 ≤ α)
    (β γ : ℝ) {h : 𝒳 → ℝ} (hm : Measurable h) {H : ℝ} (hH : ∀ y, |h y| ≤ H) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, incr
      (fun (θ : Set.Icc (-H) H) y => (2 * α * θ + β) * h y)
      (fun y => (2 * α * ∫ ω, h (X 0 ω) ∂μ + β) * h y) (quadMeanIccHat hH) n i
      (fun j => X j ω) (X (n + i) ω) ∂μ) atTop (𝓝 0) := by
  obtain ⟨θ₀, K, h1, h2, h3, h4, h5, h6⟩ := quadMean_Icc_hyps (μ := μ) (X := X) hα β γ hH
  exact tendsto_avg_integral_incr_of_compact hXm hX hident (isDualRep_quadMean_Icc hα β γ hH)
    (fun θ => measurable_const.mul hm) h1 h2 h3 h4 h5 h6
    (quadMean_hyps (μ := μ) hXm hX hident (α := α) β γ hm hH).2.2.2.2.2.1

/-- **Non-vacuity of `tendstoInDistribution_sqrt_mul_sub_of_compact`**: the CLT for the
quadratic functional with potentials in `[−H, H]`, `√n(Tₙ − E Tₙ) ⇝ N(0, (2αp + β)² Var h(X₀))`,
in the form `N(0, Var a₀(X₀))` with `a₀ = (2αp + β) h`; nondegenerate when `2αp + β ≠ 0` and
`h(X₀)` is not a.s. constant. -/
theorem tendstoInDistribution_quadMean_Icc (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {α : ℝ} (hα : 0 ≤ α)
    (β γ : ℝ) {h : 𝒳 → ℝ} (hm : Measurable h) {H : ℝ} (hH : ∀ y, |h y| ≤ H)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0
      (Var[fun ω => (2 * α * ∫ ω, h (X 0 ω) ∂μ + β) * h (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (quadMean α β γ h n (fun j => X j ω) - ∫ ω', quadMean α β γ h n (fun j => X j ω') ∂μ))
      atTop Y (fun _ => μ) P' := by
  obtain ⟨hTm, ⟨C, hTC⟩, hTd, ha₀m, -, hint, -⟩ :=
    quadMean_hyps (μ := μ) hXm hX hident (α := α) β γ hm hH
  obtain ⟨θ₀, K, h1, h2, h3, h4, h5, h6⟩ := quadMean_Icc_hyps (μ := μ) (X := X) hα β γ hH
  exact tendstoInDistribution_sqrt_mul_sub_of_compact hXm hX hident
    (isDualRep_quadMean_Icc hα β γ hH) hTm hTC hTd ha₀m (fun θ => measurable_const.mul hm)
    h1 h2 h3 h4 h5 h6 hint hY

end Probability

end EmpiricalProcess.DelBarrioLoubes
