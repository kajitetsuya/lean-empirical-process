/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodMartingaleLimitPoints
import Mathlib.Probability.Martingale.OptionalSampling

/-!
# Theorem 1.14.27 for cadlag martingales with continuous compensators

van der Vaart and Wellner (2023), §1.14.2.4, pp. 103–104: Lenglart's inequality in continuous
time, in the form used in the proof of **Theorem 1.14.27**, and the theorem itself, for cadlag
square-integrable martingales `Xₙ` on filtrations indexed by `[0, ∞)` whose predictable quadratic
variation `⟨Xₙ⟩` is continuous.

## Main declarations

* `isStoppingTime_coe_iff`: stopping times with values in the index set.
* `integral_sq_sub_eq_integral_sub_of_martingale`: for a square-integrable martingale `X` and a
  process `A` with `X² − A` a martingale (the compensator property), and stopping times
  `σ ≤ ρ` with finitely many values and bounded, `E(X_ρ − X_σ)² = E(A_ρ − A_σ)` (through
  Mathlib's optional sampling theorem).
* `measure_lt_abs_sub_le_of_continuous_compensator`: **Lenglart's inequality for increments**
  (p. 103): if moreover `A` is nondecreasing and continuous, then
  `P(|X_{σ'} − X_σ| > r) ≤ η / r² + P(A_{σ'} − A_σ ≥ η)` for bounded stopping times `σ ≤ σ'`
  with finitely many values. The proof discretizes along grids of mesh `→ 0` and stops at the
  first grid time where `A` has increased by `η`; the continuity of `A` controls the overshoot.
* `asymptoticallyTight_skorokhodHalfLine_of_continuous_compensator`: **Theorem 1.14.27**
  (p. 104) for cadlag square-integrable martingales with continuous compensators, with the
  limit-point condition in modulus form; `..._limitPoints` takes the book's form (asymptotically
  tight compensators; the continuity of their weak limit points follows from the continuity of
  the compensators, and `tendsto_measure_halfLineModulus_of_continuous_limitPoints'` gives the
  modulus form).

## Conventions and deviations

* **The predictable quadratic variation.** Continuous-time stochastic calculus (the Doob–Meyer
  decomposition, predictable projections) is not available, so `⟨Xₙ⟩` enters through its
  defining property: `Aₙ` is a process with `Xₙ² − Aₙ` a martingale (the compensator property).
  It is assumed nondecreasing and continuous almost surely, and `Aₙ(0) = 0`. A continuous
  adapted process is predictable, so `Aₙ` is then the predictable quadratic variation `⟨Xₙ⟩` by
  the uniqueness in the Doob–Meyer decomposition; that uniqueness is not used. The continuity
  covers, for instance, counting-process martingales with continuous compensators and
  continuous martingales. Compensators with jumps are treated, for step martingales, in
  `EmpiricalProcess.Weak.SkorokhodMartingale`, and for level-announceable (predictable)
  compensators, through Lenglart's inequality for predictable dominating processes, in
  `EmpiricalProcess.Weak.SkorokhodMartingaleJumps`, whose theorem contains the one here.
* **Square-integrable martingales.** The book's `Xₙ` is a locally square-integrable martingale
  and `Xₙ² − ⟨Xₙ⟩` a local martingale. Here `Xₙ` is a square-integrable martingale (`Xₙ(t) ∈ L²`
  for every `t`) and `Xₙ² − Aₙ` a true martingale; the local case is treated by localization in
  `EmpiricalProcess.Weak.SkorokhodMartingaleJumps`.
* **Lenglart's inequality** is proved in the increment form that the proof of Theorem 1.14.27
  uses (the display on p. 103 with `σ = 0` and `X(0) = 0`, and its version between two stopping
  times), for stopping times with finitely many values, which are the stopping times of
  Aldous's criterion (Corollary 1.14.19). It needs no right-continuity of the paths of `X`.
* `Xₙ(0) = 0` is weakened to the asymptotic tightness of `Xₙ(0)`. The filtrations need not
  satisfy the usual conditions; `Xₙ` is a martingale for `ℱₙ` and its paths are cadlag.
* Non-vacuity: constant paths `Xₙ(t) = ξ` with a fair sign `ξ` known at time `0` and `Aₙ = 0`.
  A zero compensator forces the martingale to be constant in time (`E(X_t − X_0)² = 0`), so this
  example exercises the hypotheses only in a degenerate way. An example with a nonzero, random
  continuous compensator (`1{ξ ≤ t} − r (t ∧ ξ)` for an exponential `ξ` in its natural
  filtration) is in `EmpiricalProcess.Weak.SkorokhodExponentialJump`;
  `EmpiricalProcess.Weak.SkorokhodMartingaleJumps` has a nondegenerate example with a jumping
  compensator.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory
open scoped ENNReal NNReal

/-! ### Stopping times with finitely many values -/

section Stopping

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ι : Type*} [PartialOrder ι] {ℱ : Filtration ι m0}

omit [PartialOrder ι] in
/-- A time with finitely many values has, after coercion to `WithTop ι`, a countable range. -/
theorem countable_range_coe_of_finite {σ : Ω → ι} (hσf : (range σ).Finite) :
    (range fun ω => (σ ω : WithTop ι)).Countable :=
  (hσf.image _).countable.mono (by rintro _ ⟨ω, rfl⟩; exact ⟨σ ω, ⟨ω, rfl⟩, rfl⟩)

/-- A time `σ : Ω → ι` is a stopping time (in Mathlib's sense, for its coercion to `WithTop ι`)
iff `{σ ≤ i} ∈ ℱᵢ` for every `i`. -/
theorem isStoppingTime_coe_iff {σ : Ω → ι} :
    IsStoppingTime ℱ (fun ω => (σ ω : WithTop ι)) ↔ ∀ i, MeasurableSet[ℱ i] {ω | σ ω ≤ i} := by
  simp only [IsStoppingTime, WithTop.coe_le_coe]

theorem measurableSet_eq_of_isStoppingTime_coe {σ : Ω → ι}
    (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ι))) (hσf : (range σ).Finite) (i : ι) :
    MeasurableSet[ℱ i] {ω | σ ω = i} := by
  have h := hσ.measurableSet_eq_of_countable_range (countable_range_coe_of_finite hσf) i
  simpa only [WithTop.coe_eq_coe] using h

end Stopping

/-! ### The isometry at stopping times with finitely many values -/

section Isometry

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℝ≥0 m0} {X A : ℝ≥0 → Ω → ℝ}

omit [IsFiniteMeasure μ] in
theorem stoppedValue_coe {β : Type*} (u : ℝ≥0 → Ω → β) (σ : Ω → ℝ≥0) :
    stoppedValue u (fun ω => (σ ω : WithTop ℝ≥0)) = fun ω => u (σ ω) ω :=
  rfl

omit [IsFiniteMeasure μ] in
theorem memLp_apply_of_finite_range {u : ℝ≥0 → Ω → ℝ} {p : ℝ≥0∞} (hu : ∀ t, MemLp (u t) p μ)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)))
    (hσf : (range σ).Finite) : MemLp (fun ω => u (σ ω) ω) p μ := by
  rw [← stoppedValue_coe]
  exact memLp_stoppedValue_of_mem_finset hσ hu (s := hσf.toFinset) fun ω =>
    ⟨σ ω, by simp, rfl⟩

omit [IsFiniteMeasure μ] in
theorem integrable_apply_of_finite_range {u : ℝ≥0 → Ω → ℝ} (hu : ∀ t, Integrable (u t) μ)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)))
    (hσf : (range σ).Finite) : Integrable (fun ω => u (σ ω) ω) μ := by
  rw [← stoppedValue_coe]
  exact integrable_stoppedValue_of_mem_finset hσ hu (s := hσf.toFinset) fun ω =>
    ⟨σ ω, by simp, rfl⟩

/-- **Optional sampling at stopping times with finitely many values**: for a martingale `f` and
stopping times `σ ≤ ρ ≤ T` with finitely many values, `∫ f_σ = ∫ f_ρ` and
`f_σ = E[f_ρ | ℱ_σ]` almost everywhere. -/
theorem integral_apply_eq_of_martingale {f : ℝ≥0 → Ω → ℝ} (hf : Martingale f ℱ μ)
    {σ ρ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)))
    (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) (hσf : (range σ).Finite)
    (hρf : (range ρ).Finite) (hle : ∀ ω, σ ω ≤ ρ ω) {T : ℝ≥0} (hT : ∀ ω, ρ ω ≤ T) :
    (fun ω => f (σ ω) ω) =ᵐ[μ] μ[fun ω => f (ρ ω) ω | hσ.measurableSpace] ∧
      ∫ ω, f (σ ω) ω ∂μ = ∫ ω, f (ρ ω) ω ∂μ := by
  have h := hf.stoppedValue_ae_eq_condExp_of_le_of_countable_range hρ hσ
    (fun ω => WithTop.coe_le_coe.2 (hle ω)) (n := T) (fun ω => WithTop.coe_le_coe.2 (hT ω))
    (countable_range_coe_of_finite hρf) (countable_range_coe_of_finite hσf)
  rw [stoppedValue_coe, stoppedValue_coe] at h
  refine ⟨h, ?_⟩
  rw [integral_congr_ae h, integral_condExp]

/-- **The isometry at stopping times**: if `X` is a square-integrable martingale and `X² − A` is a
martingale, then `E(X_ρ − X_σ)² = E(A_ρ − A_σ)` for stopping times `σ ≤ ρ ≤ T` with finitely
many values. -/
theorem integral_sq_sub_eq_integral_sub_of_martingale (hX : Martingale X ℱ μ)
    (hX2 : ∀ t, MemLp (X t) 2 μ) (hY : Martingale (fun t ω => X t ω ^ 2 - A t ω) ℱ μ)
    {σ ρ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)))
    (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) (hσf : (range σ).Finite)
    (hρf : (range ρ).Finite) (hle : ∀ ω, σ ω ≤ ρ ω) {T : ℝ≥0} (hT : ∀ ω, ρ ω ≤ T) :
    ∫ ω, (X (ρ ω) ω - X (σ ω) ω) ^ 2 ∂μ = ∫ ω, (A (ρ ω) ω - A (σ ω) ω) ∂μ := by
  set xσ : Ω → ℝ := fun ω => X (σ ω) ω with hxσ
  set xρ : Ω → ℝ := fun ω => X (ρ ω) ω with hxρ
  have hσ2 : MemLp xσ 2 μ := memLp_apply_of_finite_range hX2 hσ hσf
  have hρ2 : MemLp xρ 2 μ := memLp_apply_of_finite_range hX2 hρ hρf
  have hAi : ∀ t, Integrable (A t) μ := fun t => by
    have : A t = fun ω => X t ω ^ 2 - (X t ω ^ 2 - A t ω) := funext fun ω => by ring
    rw [this]
    exact (hX2 t).integrable_sq.sub (hY.integrable t)
  have hAσ : Integrable (fun ω => A (σ ω) ω) μ := integrable_apply_of_finite_range hAi hσ hσf
  have hAρ : Integrable (fun ω => A (ρ ω) ω) μ := integrable_apply_of_finite_range hAi hρ hρf
  -- the compensator property at the two stopping times
  have hYeq := (integral_apply_eq_of_martingale hY hσ hρ hσf hρf hle hT).2
  have hint : ∫ ω, xρ ω ^ 2 ∂μ - ∫ ω, xσ ω ^ 2 ∂μ =
      ∫ ω, A (ρ ω) ω ∂μ - ∫ ω, A (σ ω) ω ∂μ := by
    rw [integral_sub hσ2.integrable_sq hAσ, integral_sub hρ2.integrable_sq hAρ] at hYeq
    linarith
  -- the cross term
  obtain ⟨hce, -⟩ := integral_apply_eq_of_martingale hX hσ hρ hσf hρf hle hT
  set g := μ[xρ | hσ.measurableSpace] with hg
  have hgm : StronglyMeasurable[hσ.measurableSpace] g := stronglyMeasurable_condExp
  have hxx : Integrable (fun ω => xσ ω * xρ ω) μ := hσ2.integrable_mul hρ2
  have hgx : Integrable (g * xρ) μ := hxx.congr (hce.mul (ae_eq_refl _))
  have hcross : ∫ ω, xσ ω * xρ ω ∂μ = ∫ ω, xσ ω ^ 2 ∂μ := by
    calc ∫ ω, xσ ω * xρ ω ∂μ = ∫ ω, (g * xρ) ω ∂μ :=
          integral_congr_ae (hce.mul (ae_eq_refl _))
      _ = ∫ ω, (μ[g * xρ | hσ.measurableSpace]) ω ∂μ :=
          (integral_condExp hσ.measurableSpace_le).symm
      _ = ∫ ω, (g * g) ω ∂μ :=
          integral_congr_ae
            (condExp_mul_of_stronglyMeasurable_left hgm hgx (hρ2.integrable one_le_two))
      _ = ∫ ω, xσ ω ^ 2 ∂μ :=
          integral_congr_ae ((hce.mul hce).symm.trans (Eventually.of_forall fun ω => by
            simp only [Pi.mul_apply]; ring))
  have hexp : (fun ω => (xρ ω - xσ ω) ^ 2) =
      fun ω => xρ ω ^ 2 - 2 * (xσ ω * xρ ω) + xσ ω ^ 2 := funext fun ω => by ring
  calc ∫ ω, (X (ρ ω) ω - X (σ ω) ω) ^ 2 ∂μ = ∫ ω, (xρ ω - xσ ω) ^ 2 ∂μ := rfl
    _ = ∫ ω, xρ ω ^ 2 ∂μ - 2 * ∫ ω, xσ ω * xρ ω ∂μ + ∫ ω, xσ ω ^ 2 ∂μ := by
        have h1 : Integrable (fun ω => xρ ω ^ 2 - 2 * (xσ ω * xρ ω)) μ :=
          hρ2.integrable_sq.sub (hxx.const_mul 2)
        rw [hexp, integral_add h1 hσ2.integrable_sq,
          integral_sub hρ2.integrable_sq (hxx.const_mul 2), integral_const_mul]
    _ = ∫ ω, (A (ρ ω) ω - A (σ ω) ω) ∂μ := by
        rw [integral_sub hAρ hAσ, hcross]
        linarith

end Isometry

/-! ### Stopping at the first grid time of a given increase -/

section Grid

open Classical in
/-- The first time `g` of a finite grid `G` with `s ≤ g ≤ s'` at which the path `a` has
increased by at least `η` since `s`, or `s'` if there is none. -/
noncomputable def firstGridIncrease (G : Finset ℝ≥0) (a : ℝ≥0 → ℝ) (η : ℝ) (s s' : ℝ≥0) :
    ℝ≥0 :=
  if h : (G.filter fun g => s ≤ g ∧ g ≤ s' ∧ η ≤ a g - a s).Nonempty then
    (G.filter fun g => s ≤ g ∧ g ≤ s' ∧ η ≤ a g - a s).min' h
  else s'

variable {G : Finset ℝ≥0} {a : ℝ≥0 → ℝ} {η : ℝ} {s s' : ℝ≥0}

theorem firstGridIncrease_mem (hs' : s' ∈ G) : firstGridIncrease G a η s s' ∈ G := by
  classical
  unfold firstGridIncrease
  split_ifs with h
  · exact (Finset.mem_filter.1 (Finset.min'_mem _ h)).1
  · exact hs'

theorem le_firstGridIncrease (hss' : s ≤ s') : s ≤ firstGridIncrease G a η s s' := by
  classical
  unfold firstGridIncrease
  split_ifs with h
  · exact (Finset.mem_filter.1 (Finset.min'_mem _ h)).2.1
  · exact hss'

theorem firstGridIncrease_le : firstGridIncrease G a η s s' ≤ s' := by
  classical
  unfold firstGridIncrease
  split_ifs with h
  · exact (Finset.mem_filter.1 (Finset.min'_mem _ h)).2.2.1
  · exact le_rfl

theorem firstGridIncrease_eq_or : firstGridIncrease G a η s s' = s' ∨
    η ≤ a (firstGridIncrease G a η s s') - a s := by
  classical
  unfold firstGridIncrease
  split_ifs with h
  · exact Or.inr (Finset.mem_filter.1 (Finset.min'_mem _ h)).2.2.2
  · exact Or.inl rfl

theorem firstGridIncrease_le_of_mem {g : ℝ≥0} (hg : g ∈ G) (h1 : s ≤ g) (h2 : g ≤ s')
    (h3 : η ≤ a g - a s) : firstGridIncrease G a η s s' ≤ g := by
  classical
  have hmem : g ∈ G.filter fun g => s ≤ g ∧ g ≤ s' ∧ η ≤ a g - a s :=
    Finset.mem_filter.2 ⟨hg, h1, h2, h3⟩
  unfold firstGridIncrease
  split_ifs with h
  · exact Finset.min'_le _ _ hmem
  · exact absurd ⟨g, hmem⟩ h

/-- Before the stopped time, the increase since `s` is below `η` at the grid times. -/
theorem sub_lt_of_lt_firstGridIncrease {g : ℝ≥0} (hg : g ∈ G) (h1 : s ≤ g)
    (h2 : g < firstGridIncrease G a η s s') : a g - a s < η := by
  by_contra h
  exact absurd (firstGridIncrease_le_of_mem hg h1 (h2.le.trans firstGridIncrease_le)
    (not_lt.1 h)) (not_le.2 h2)

/-- If a nondecreasing path increases by less than `η` on `[s, s']`, nothing is stopped early. -/
theorem firstGridIncrease_eq_of_sub_lt (ha : Monotone a) (h : a s' - a s < η) :
    firstGridIncrease G a η s s' = s' := by
  rcases firstGridIncrease_eq_or (G := G) (a := a) (η := η) (s := s) (s' := s') with h' | h'
  · exact h'
  · have := ha (firstGridIncrease_le (G := G) (a := a) (η := η) (s := s) (s' := s'))
    linarith

/-- **The overshoot at the stopped time**: if every `x ∈ (0, T]` has a grid point `p < x` with
`x − p ≤ d`, the path is uniformly continuous to within `ε` at scale `d` on `[0, T]`, and
`s ∈ G`, `s' ≤ T`, `η ≥ 0`, then the increase at the stopped time exceeds `η` by less than `ε`. -/
theorem max_sub_sub_lt_of_firstGridIncrease {T : ℝ≥0} (hss' : s ≤ s') (hs : s ∈ G)
    (hs'T : s' ≤ T) (hη : 0 ≤ η) {d ε : ℝ} (hε : 0 < ε)
    (hgrid : ∀ x : ℝ≥0, 0 < x → x ≤ T → ∃ p ∈ G, p < x ∧ (x : ℝ) - p ≤ d)
    (hcont : ∀ u v : ℝ≥0, u ≤ T → v ≤ T → |(u : ℝ) - v| ≤ d → |a u - a v| < ε) :
    max (a (firstGridIncrease G a η s s') - a s - η) 0 < ε := by
  have hsx : s ≤ firstGridIncrease G a η s s' := le_firstGridIncrease hss'
  have hxT : firstGridIncrease G a η s s' ≤ T := firstGridIncrease_le.trans hs'T
  refine max_lt ?_ hε
  rcases eq_or_lt_of_le hsx with heq | hlt
  · rw [← heq, sub_self, zero_sub]
    linarith
  · obtain ⟨p, hpG, hpx, hpd⟩ := hgrid _ (lt_of_le_of_lt zero_le hlt) hxT
    have hqG : max s p ∈ G := by
      rcases max_choice s p with h | h <;> rw [h] <;> assumption
    have hqx : max s p < firstGridIncrease G a η s s' := max_lt hlt hpx
    have h1 : a (max s p) - a s < η :=
      sub_lt_of_lt_firstGridIncrease hqG (le_max_left _ _) hqx
    have hqd : |(firstGridIncrease G a η s s' : ℝ) - (max s p : ℝ≥0)| ≤ d := by
      rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hqx.le))]
      have : (p : ℝ) ≤ (max s p : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_right _ _)
      linarith
    have h2 := (abs_lt.1 (hcont _ _ hxT (hqx.le.trans hxT) hqd)).2
    linarith

/-- The uniform grid `{T j / (m + 1) : j ≤ m}` has, below every `x ∈ (0, T]`, a point `p < x`
with `x − p ≤ 2T / (m + 1)`. -/
theorem exists_uniformGrid_lt (T : ℝ≥0) (m : ℕ) {x : ℝ≥0} (hx : 0 < x) (hxT : x ≤ T) :
    ∃ j ∈ Finset.range (m + 1), T * j / (m + 1) < x ∧
      (x : ℝ) - ((T * j / (m + 1) : ℝ≥0) : ℝ) ≤ 2 * T / (m + 1) := by
  have hT : (0 : ℝ) < T := NNReal.coe_pos.2 (hx.trans_le hxT)
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hx' : (0 : ℝ) < x := NNReal.coe_pos.2 hx
  have hxT' : (x : ℝ) ≤ T := NNReal.coe_le_coe.2 hxT
  set k : ℕ := ⌊(x : ℝ) * (m + 1) / T⌋₊ with hk
  have hk1 : (k : ℝ) ≤ (x : ℝ) * (m + 1) / T := Nat.floor_le (by positivity)
  have hk2 : (x : ℝ) * (m + 1) / T < k + 1 := Nat.lt_floor_add_one _
  have hkm : k ≤ m + 1 := by
    rw [hk]
    refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ hT]
    push_cast
    nlinarith
  have hcoe : ∀ j : ℕ, ((T * j / (m + 1) : ℝ≥0) : ℝ) = T * j / (m + 1) := fun j => by
    push_cast; ring
  have hlo : (T : ℝ) * k / (m + 1) ≤ x := by
    rw [div_le_iff₀ hm]
    rw [le_div_iff₀ hT] at hk1
    linarith
  have hhi : (x : ℝ) < T * (k + 1) / (m + 1) := by
    rw [lt_div_iff₀ hm]
    rw [div_lt_iff₀ hT] at hk2
    linarith
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · refine ⟨0, Finset.mem_range.2 (Nat.succ_pos m), ?_, ?_⟩
    · simp [hx]
    · rw [hcoe]
      rw [hk0, Nat.cast_zero, zero_add, mul_one] at hhi
      have : (T : ℝ) * ((0 : ℕ) : ℝ) / (m + 1) = 0 := by simp
      rw [this, sub_zero]
      have h2 : (T : ℝ) / (m + 1) ≤ 2 * T / (m + 1) :=
        div_le_div_of_nonneg_right (by linarith) hm.le
      linarith
  · refine ⟨k - 1, Finset.mem_range.2 (by omega), ?_, ?_⟩
    · rw [← NNReal.coe_lt_coe, hcoe]
      rw [Nat.cast_sub hkpos, Nat.cast_one]
      have : (T : ℝ) * (k - 1) / (m + 1) = T * k / (m + 1) - T / (m + 1) := by ring
      rw [this]
      have : 0 < (T : ℝ) / (m + 1) := by positivity
      linarith
    · rw [hcoe, Nat.cast_sub hkpos, Nat.cast_one]
      have : (T : ℝ) * (k - 1) / (m + 1) = T * (k + 1) / (m + 1) - 2 * T / (m + 1) := by ring
      rw [this]
      linarith

end Grid

/-! ### Lenglart's inequality for increments, with a continuous compensator -/

section Lenglart

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℝ≥0 m0}
  {X A : ℝ≥0 → Ω → ℝ}

/-- The compensator `A` of `X²` (with `X` and `X² − A` martingales) is adapted. -/
theorem stronglyAdapted_of_martingale_sq_sub (hX : Martingale X ℱ μ)
    (hY : Martingale (fun t ω => X t ω ^ 2 - A t ω) ℱ μ) : StronglyAdapted ℱ A := fun t => by
  have h := ((hX.stronglyAdapted t).pow 2).sub (hY.stronglyAdapted t)
  convert h using 1
  funext ω
  simp only [Pi.sub_apply, Pi.pow_apply]
  ring

/-- **Stopping at the first grid time of a given increase is a stopping time**: for an adapted
`A`, stopping times `σ ≤ σ'` with finitely many values and a finite grid `G` containing the
values of `σ'`, the first `g ∈ G ∩ [σ, σ']` with `A_g − A_σ ≥ η` (or `σ'`) is a stopping time. -/
theorem isStoppingTime_firstGridIncrease (hA : StronglyAdapted ℱ A) {σ σ' : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)))
    (hσ' : IsStoppingTime ℱ (fun ω => (σ' ω : WithTop ℝ≥0))) (hσf : (range σ).Finite)
    (hle : ∀ ω, σ ω ≤ σ' ω) {G : Finset ℝ≥0} (hσ'G : ∀ ω, σ' ω ∈ G) (η : ℝ) :
    IsStoppingTime ℱ (fun ω =>
      (firstGridIncrease G (fun t => A t ω) η (σ ω) (σ' ω) : WithTop ℝ≥0)) := by
  classical
  have hσ0 := hσ
  rw [isStoppingTime_coe_iff] at hσ' ⊢
  intro t
  have hset : {ω | firstGridIncrease G (fun t => A t ω) η (σ ω) (σ' ω) ≤ t} =
      {ω | σ' ω ≤ t} ∪ ⋃ g ∈ G.filter (· ≤ t), ⋃ v ∈ hσf.toFinset.filter (· ≤ g),
        ({ω | σ ω = v} ∩ {ω | η ≤ A g ω - A v ω}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, Finset.mem_filter, Set.Finite.mem_toFinset,
      mem_range, mem_inter_iff, exists_prop]
    constructor
    · intro h
      rcases firstGridIncrease_eq_or (G := G) (a := fun t => A t ω) (η := η) (s := σ ω)
        (s' := σ' ω) with h' | h'
      · exact Or.inl (h' ▸ h)
      · exact Or.inr ⟨_, ⟨firstGridIncrease_mem (hσ'G ω), h⟩, σ ω,
          ⟨⟨ω, rfl⟩, le_firstGridIncrease (hle ω)⟩, rfl, h'⟩
    · rintro (h | ⟨g, ⟨hg, hgt⟩, v, ⟨-, hvg⟩, hv, hA'⟩)
      · exact firstGridIncrease_le.trans h
      · by_cases hgσ' : g ≤ σ' ω
        · refine (firstGridIncrease_le_of_mem hg (hv ▸ hvg) hgσ' ?_).trans hgt
          rw [hv]
          exact hA'
        · exact firstGridIncrease_le.trans ((not_le.1 hgσ').le.trans hgt)
  rw [hset]
  refine (hσ' t).union (Finset.measurableSet_biUnion _ fun g hg =>
    Finset.measurableSet_biUnion _ fun v hv => ?_)
  have hgt := (Finset.mem_filter.1 hg).2
  have hvg := (Finset.mem_filter.1 hv).2
  refine MeasurableSet.inter (ℱ.mono (hvg.trans hgt) _
    (measurableSet_eq_of_isStoppingTime_coe hσ0 hσf v)) (ℱ.mono hgt _ ?_)
  exact measurableSet_le measurable_const
    ((hA g).measurable.sub ((hA v).measurable.mono (ℱ.mono hvg) le_rfl))

variable [IsProbabilityMeasure μ]

/-- **Lenglart's inequality for increments** (p. 103), for a continuous compensator: let `X` be a
square-integrable martingale and `A` a process with `X² − A` a martingale (the compensator
property) whose paths are almost surely nondecreasing and continuous. For stopping times
`σ ≤ σ' ≤ T` with finitely many values, `r > 0` and `η ≥ 0`,
`P(|X_{σ'} − X_σ| > r) ≤ η / r² + P(A_{σ'} − A_σ ≥ η)`.

The book's display (p. 103, `P(sup_{t ≤ τ} X_t² ≥ ε) ≤ η / ε + P(⟨X⟩_τ ≥ η)`, citing Jacod and
Shiryaev (1987), Lemma I.3.30) is used in the proof of Theorem 1.14.27 in this increment form.
Proof: along the grids `{T j / (m + 1)}` refined by the values of `σ, σ'`, stop at the first grid
time `ρₘ` where `A` has increased by `η` since `σ`. Chebyshev's inequality and the isometry
`E(X_{ρₘ} − X_σ)² = E(A_{ρₘ} − A_σ)` bound the probability by
`(η + E(A_{ρₘ} − A_σ − η)⁺) / r² + P(A_{σ'} − A_σ ≥ η)`; the overshoot `(A_{ρₘ} − A_σ − η)⁺`
tends to zero by the uniform continuity of `A` on `[0, T]`, dominated by `A_{σ'} − A_σ`. -/
theorem measure_lt_abs_sub_le_of_continuous_compensator (hX : Martingale X ℱ μ)
    (hX2 : ∀ t, MemLp (X t) 2 μ) (hY : Martingale (fun t ω => X t ω ^ 2 - A t ω) ℱ μ)
    (hA : ∀ᵐ ω ∂μ, Monotone (fun t => A t ω) ∧ Continuous (fun t => A t ω))
    {σ σ' : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)))
    (hσ' : IsStoppingTime ℱ (fun ω => (σ' ω : WithTop ℝ≥0))) (hσf : (range σ).Finite)
    (hσ'f : (range σ').Finite) (hle : ∀ ω, σ ω ≤ σ' ω) {T : ℝ≥0} (hT : ∀ ω, σ' ω ≤ T)
    {r η : ℝ} (hr : 0 < r) (hη : 0 ≤ η) :
    μ {ω | r < |X (σ' ω) ω - X (σ ω) ω|} ≤
      ENNReal.ofReal (η / r ^ 2) + μ {ω | η ≤ A (σ' ω) ω - A (σ ω) ω} := by
  classical
  have hAad := stronglyAdapted_of_martingale_sq_sub hX hY
  have hAi : ∀ t, Integrable (A t) μ := fun t => by
    have : A t = fun ω => X t ω ^ 2 - (X t ω ^ 2 - A t ω) := funext fun ω => by ring
    rw [this]
    exact (hX2 t).integrable_sq.sub (hY.integrable t)
  set G : ℕ → Finset ℝ≥0 := fun m => hσf.toFinset ∪ hσ'f.toFinset ∪
    (Finset.range (m + 1)).image fun j : ℕ => T * j / (m + 1) with hG
  have hσG : ∀ m ω, σ ω ∈ G m := fun m ω => by
    simp only [hG, Finset.mem_union, Set.Finite.mem_toFinset, mem_range]
    exact Or.inl (Or.inl ⟨ω, rfl⟩)
  have hσ'G : ∀ m ω, σ' ω ∈ G m := fun m ω => by
    simp only [hG, Finset.mem_union, Set.Finite.mem_toFinset, mem_range]
    exact Or.inl (Or.inr ⟨ω, rfl⟩)
  set ρ : ℕ → Ω → ℝ≥0 := fun m ω => firstGridIncrease (G m) (fun t => A t ω) η (σ ω) (σ' ω)
    with hρ
  have hρst : ∀ m, IsStoppingTime ℱ (fun ω => (ρ m ω : WithTop ℝ≥0)) := fun m =>
    isStoppingTime_firstGridIncrease hAad hσ hσ' hσf hle (hσ'G m) η
  have hρf : ∀ m, (range (ρ m)).Finite := fun m =>
    (G m).finite_toSet.subset (range_subset_iff.2 fun ω => firstGridIncrease_mem (hσ'G m ω))
  have hσρ : ∀ m ω, σ ω ≤ ρ m ω := fun m ω => le_firstGridIncrease (hle ω)
  have hρσ' : ∀ m ω, ρ m ω ≤ σ' ω := fun m ω => firstGridIncrease_le
  have hAσ : Integrable (fun ω => A (σ ω) ω) μ := integrable_apply_of_finite_range hAi hσ hσf
  have hAσ' : Integrable (fun ω => A (σ' ω) ω) μ :=
    integrable_apply_of_finite_range hAi hσ' hσ'f
  have hAρ : ∀ m, Integrable (fun ω => A (ρ m ω) ω) μ := fun m =>
    integrable_apply_of_finite_range hAi (hρst m) (hρf m)
  set h : ℕ → Ω → ℝ := fun m ω => max (A (ρ m ω) ω - A (σ ω) ω - η) 0 with hh
  have hhi : ∀ m, Integrable (h m) μ := fun m =>
    (((hAρ m).sub hAσ).sub (integrable_const η)).pos_part
  set B : Set Ω := {ω | η ≤ A (σ' ω) ω - A (σ ω) ω} with hB
  -- the bound along the grid of index `m`
  have hstep : ∀ m, μ {ω | r < |X (σ' ω) ω - X (σ ω) ω|} ≤
      μ B + ENNReal.ofReal ((η + ∫ ω, h m ω ∂μ) / r ^ 2) := by
    intro m
    set Z : Ω → ℝ := fun ω => (X (ρ m ω) ω - X (σ ω) ω) ^ 2 with hZ
    have hincl : {ω | r < |X (σ' ω) ω - X (σ ω) ω|} ≤ᵐ[μ]
        (B ∪ {ω | r ^ 2 ≤ Z ω} : Set Ω) := by
      filter_upwards [hA] with ω hω hmem
      by_cases hBω : η ≤ A (σ' ω) ω - A (σ ω) ω
      · exact Or.inl hBω
      · right
        have heq : ρ m ω = σ' ω := firstGridIncrease_eq_of_sub_lt hω.1 (not_le.1 hBω)
        change r ^ 2 ≤ (X (ρ m ω) ω - X (σ ω) ω) ^ 2
        rw [heq, ← sq_abs (X (σ' ω) ω - X (σ ω) ω)]
        exact pow_le_pow_left₀ hr.le (le_of_lt hmem) 2
    have hZi : Integrable Z μ :=
      ((memLp_apply_of_finite_range hX2 (hρst m) (hρf m)).sub
        (memLp_apply_of_finite_range hX2 hσ hσf)).integrable_sq
    have hcheb :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hZi (r ^ 2)
    have hiso : ∫ ω, Z ω ∂μ = ∫ ω, (A (ρ m ω) ω - A (σ ω) ω) ∂μ :=
      integral_sq_sub_eq_integral_sub_of_martingale hX hX2 hY hσ (hρst m) hσf (hρf m) (hσρ m)
        (fun ω => (hρσ' m ω).trans (hT ω))
    have hle2 : ∫ ω, (A (ρ m ω) ω - A (σ ω) ω) ∂μ ≤ η + ∫ ω, h m ω ∂μ := by
      have heq : ∫ ω, (η + h m ω) ∂μ = η + ∫ ω, h m ω ∂μ := by
        rw [integral_add (integrable_const η) (hhi m), integral_const, probReal_univ, one_smul]
      rw [← heq]
      refine integral_mono ((hAρ m).sub hAσ) ((integrable_const η).add (hhi m)) fun ω => ?_
      have := le_max_left (A (ρ m ω) ω - A (σ ω) ω - η) 0
      simp only [hh]
      linarith
    have hr2 : 0 < r ^ 2 := by positivity
    have hreal : μ.real {ω | r ^ 2 ≤ Z ω} ≤ (η + ∫ ω, h m ω ∂μ) / r ^ 2 := by
      rw [le_div_iff₀ hr2]
      linarith
    calc μ {ω | r < |X (σ' ω) ω - X (σ ω) ω|} ≤ μ (B ∪ {ω | r ^ 2 ≤ Z ω}) :=
          measure_mono_ae hincl
      _ ≤ μ B + μ {ω | r ^ 2 ≤ Z ω} := measure_union_le _ _
      _ = μ B + ENNReal.ofReal (μ.real {ω | r ^ 2 ≤ Z ω}) := by rw [ofReal_measureReal]
      _ ≤ μ B + ENNReal.ofReal ((η + ∫ ω, h m ω ∂μ) / r ^ 2) :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal hreal)
  -- the overshoot vanishes along the grids
  have hlim : Tendsto (fun m => ∫ ω, h m ω ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun ω => |A (σ' ω) ω - A (σ ω) ω|)
      (fun m => (hhi m).aestronglyMeasurable) (hAσ'.sub hAσ).abs (fun m => ?_) ?_
      (f := fun _ => (0 : ℝ))
    · simpa using this
    · filter_upwards [hA] with ω hω
      have hmono := hω.1 (hρσ' m ω)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (abs_nonneg _)
      have := le_abs_self (A (σ' ω) ω - A (σ ω) ω)
      simp only at hmono
      linarith
    · filter_upwards [hA] with ω hω
      rw [Metric.tendsto_atTop]
      intro ε hε
      have huc : UniformContinuousOn (fun t => A t ω) (Iic T) :=
        (isCompact_Iic_nnreal T).uniformContinuousOn_of_continuous hω.2.continuousOn
      obtain ⟨δ₀, hδ₀, hδw⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (T : ℝ) / δ₀)
      refine ⟨N, fun n hn => ?_⟩
      have hd : 2 * (T : ℝ) / ((n : ℝ) + 1) < δ₀ := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hδ₀] at hN
        have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
        nlinarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
      refine max_sub_sub_lt_of_firstGridIncrease (a := fun t => A t ω) (hle ω) (hσG n ω) (hT ω)
        hη hε
        (d := 2 * (T : ℝ) / ((n : ℝ) + 1)) (fun x hx hxT => ?_) fun u v hu hv huv => ?_
      · obtain ⟨j, hj, hjx, hjd⟩ := exists_uniformGrid_lt T n hx hxT
        exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj), hjx, hjd⟩
      · have := hδw u hu v hv (by rw [NNReal.dist_eq]; linarith)
        rwa [Real.dist_eq] at this
  -- conclusion
  have hfin : Tendsto (fun m => μ B + ENNReal.ofReal ((η + ∫ ω, h m ω ∂μ) / r ^ 2)) atTop
      (𝓝 (μ B + ENNReal.ofReal (η / r ^ 2))) := by
    refine tendsto_const_nhds.add (ENNReal.tendsto_ofReal ?_)
    simpa using ((tendsto_const_nhds (x := η)).add hlim).div_const (r ^ 2)
  rw [add_comm]
  exact ge_of_tendsto' hfin hstep

end Lenglart

/-! ### Stopping times of the natural filtration -/

section Natural

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m0}
  {X : Ω → SkorokhodHalfLine ℝ}

/-- The natural filtration of an adapted process in `D[0, ∞)` at time `v` is contained in
`ℱ(v ∨ 0)`. -/
theorem halfLineNaturalFiltration_le_of_stronglyAdapted
    (hXa : StronglyAdapted ℱ fun t ω => X ω t) (hX : ∀ t, Measurable fun ω => X ω t) (v : ℝ) :
    halfLineNaturalFiltration X hX v ≤ ℱ (Real.toNNReal v) := by
  refine iSup₂_le fun j hj => ?_
  refine Measurable.comap_le ?_
  exact ((hXa _).mono (ℱ.mono (Real.toNNReal_le_toNNReal hj))).measurable

/-- A finitely discrete stopping time `τ` of the natural filtration of an adapted process,
shifted by `d ≥ 0`, gives the stopping time `(τ + d) ∨ 0` of `ℱ`, with finitely many values. -/
theorem isStoppingTime_toNNReal_add_of_isFinitelyDiscreteStoppingTime
    (hXa : StronglyAdapted ℱ fun t ω => X ω t) (hX : ∀ t, Measurable fun ω => X ω t)
    {a b : ℝ} {τ : Ω → ℝ} (hτ : IsFinitelyDiscreteStoppingTime (halfLineNaturalFiltration X hX)
      a b τ) {d : ℝ} (hd : 0 ≤ d) :
    IsStoppingTime ℱ (fun ω => (Real.toNNReal (τ ω + d) : WithTop ℝ≥0)) ∧
      (range fun ω => Real.toNNReal (τ ω + d)).Finite := by
  refine ⟨isStoppingTime_coe_iff.2 fun t => ?_, ?_⟩
  · have hS : {ω | Real.toNNReal (τ ω + d) ≤ t} =
        ⋃ v ∈ {v ∈ range τ | Real.toNNReal (v + d) ≤ t}, {ω | τ ω ≤ v} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_range, exists_prop]
      constructor
      · intro h
        exact ⟨τ ω, ⟨⟨ω, rfl⟩, h⟩, le_rfl⟩
      · rintro ⟨v, ⟨-, hv⟩, hτv⟩
        exact (Real.toNNReal_le_toNNReal (by linarith)).trans hv
    rw [hS]
    refine MeasurableSet.biUnion (hτ.2.1.subset (sep_subset _ _)).countable fun v hv => ?_
    refine ℱ.mono ?_ _
      (halfLineNaturalFiltration_le_of_stronglyAdapted hXa hX v _ (hτ.measurableSet_le v))
    exact (Real.toNNReal_le_toNNReal (by linarith)).trans hv.2
  · have : (range fun ω => Real.toNNReal (τ ω + d)) =
        (fun v => Real.toNNReal (v + d)) '' range τ := by
      rw [← range_comp]
      rfl
    rw [this]
    exact hτ.2.1.image _

end Natural

/-! ### Theorem 1.14.27 -/

section Theorem

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℝ≥0 (m n)}
  {X : ∀ n, Ω n → SkorokhodHalfLine ℝ}

/-- **Theorem 1.14.27** (p. 104) for cadlag martingales with continuous compensators: let `Xₙ`
be maps into `D[0, ∞)` whose coordinate processes are square-integrable martingales for
filtrations `ℱₙ` indexed by `[0, ∞)`, with `Xₙ(0)` asymptotically tight, and let `Aₙ` be
processes with `Xₙ² − Aₙ` a martingale (the compensator property of the predictable quadratic
variation `⟨Xₙ⟩`), `Aₙ(0) = 0`, and paths that are almost surely nondecreasing and continuous.
If the marginals `Aₙ(t)` are asymptotically tight and the modulus of continuity of `Aₙ` on every
`[0, T]` tends to zero in probability along every `δₙ → 0` (the content of "asymptotically tight
with continuous weak limit points" used in the proof; see
`asymptoticallyTight_skorokhodHalfLine_of_continuous_compensator_limitPoints` for the book's
form), then `Xₙ` is asymptotically tight in `D[0, ∞)`.

Deviations: `Xₙ` is a square-integrable martingale and `Xₙ² − Aₙ` a true martingale (the book:
locally square-integrable and a local martingale); `⟨Xₙ⟩` enters through the compensator property
and is assumed continuous (see the module docstring); `Xₙ(0) = 0` is weakened to the asymptotic
tightness of `Xₙ(0)`. The proof is the book's: Lenglart's inequality at stopping times
(`measure_lt_abs_sub_le_of_continuous_compensator`) gives Aldous's condition and the tightness
of the marginals, and Corollary 1.14.19
(`asymptoticallyTight_skorokhodHalfLine_of_aldousStoppingTimes`) concludes. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_continuous_compensator
    (hX : ∀ n, Martingale (fun t ω => X n ω t) (ℱ n) (μ n))
    (hX2 : ∀ n t, MemLp (fun ω => X n ω t) 2 (μ n))
    (hX0 : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop) {A : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hY : ∀ n, Martingale (fun t ω => X n ω t ^ 2 - A n ω t) (ℱ n) (μ n))
    (hA : ∀ n, ∀ᵐ ω ∂μ n, Monotone (A n ω) ∧ Continuous (A n ω))
    (hA0 : ∀ n, ∀ᵐ ω ∂μ n, A n ω 0 = 0)
    (hAt : ∀ t, AsymptoticallyTight μ (fun n ω => A n ω t) atTop)
    (hAc : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
        ε < |A n ω s - A n ω t|}) atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop := by
  have hXmeas : ∀ n t, Measurable fun ω => X n ω t := fun n t =>
    ((hX n).stronglyAdapted t).measurable.mono ((ℱ n).le t) le_rfl
  -- Lenglart's inequality between stopping times with finitely many values
  have hkey : ∀ n (κ κ' : Ω n → ℝ≥0), IsStoppingTime (ℱ n) (fun ω => (κ ω : WithTop ℝ≥0)) →
      IsStoppingTime (ℱ n) (fun ω => (κ' ω : WithTop ℝ≥0)) → (range κ).Finite →
      (range κ').Finite → (∀ ω, κ ω ≤ κ' ω) → ∀ T : ℝ≥0, (∀ ω, κ' ω ≤ T) →
      ∀ r η : ℝ, 0 < r → 0 ≤ η →
      μ n {ω | r < |X n ω (κ' ω) - X n ω (κ ω)|} ≤ ENNReal.ofReal (η / r ^ 2) +
        μ n {ω | η ≤ A n ω (κ' ω) - A n ω (κ ω)} :=
    fun n κ κ' h1 h2 h3 h4 h5 T hT r η hr hη =>
      measure_lt_abs_sub_le_of_continuous_compensator (X := fun t ω => X n ω t)
        (A := fun t ω => A n ω t) (hX n) (hX2 n) (hY n) (hA n) h1 h2 h3 h4 h5 hT hr hη
  have hconst : ∀ n (c : ℝ≥0), IsStoppingTime (ℱ n) (fun _ : Ω n => (c : WithTop ℝ≥0)) ∧
      (range fun _ : Ω n => c).Finite := fun n c =>
    ⟨isStoppingTime_coe_iff.2 fun _ => MeasurableSet.const _, finite_range_const⟩
  refine asymptoticallyTight_skorokhodHalfLine_of_aldousStoppingTimes hXmeas dense_univ
    (fun t _ => ?_) fun c τ hτ δ hδ0 hδa hδ r hr => ?_
  · -- tightness of the marginals
    refine asymptoticallyTight_of_forall_limsup_lt_abs_le fun ε hε => ?_
    obtain ⟨R₀, hR₀⟩ := hX0.exists_limsup_norm_gt_le (show 0 < ε / 3 by positivity)
    obtain ⟨R, hR⟩ := (hAt t).exists_limsup_norm_gt_le (show 0 < ε / 3 by positivity)
    set η : ℝ := max R 0 + 1 with hη
    have hη0 : 0 < η := by positivity
    set r : ℝ := Real.sqrt (3 * η / ε) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hηr : η / r ^ 2 = ε / 3 := by
      rw [hr, Real.sq_sqrt (by positivity)]
      field_simp
    refine ⟨max R₀ 0 + r, ?_⟩
    have hbound : ∀ n, μ n {ω | max R₀ 0 + r < |X n ω t|} ≤
        μ n {ω | R₀ < ‖X n ω 0‖} + (ENNReal.ofReal (ε / 3) + μ n {ω | R < ‖A n ω t‖}) :=
      fun n => by
      have h := hkey n (fun _ => 0) (fun _ => t) (hconst n 0).1 (hconst n t).1 (hconst n 0).2
        (hconst n t).2 (fun _ => zero_le) t (fun _ => le_rfl) r η hr0 hη0.le
      rw [hηr] at h
      calc μ n {ω | max R₀ 0 + r < |X n ω t|}
          ≤ μ n ({ω | R₀ < ‖X n ω 0‖} ∪ {ω | r < |X n ω t - X n ω 0|}) := by
            refine measure_mono fun ω hω => ?_
            simp only [mem_ofPred_eq, mem_union, Real.norm_eq_abs] at hω ⊢
            by_contra hcon
            push Not at hcon
            have := abs_sub_abs_le_abs_sub (X n ω t) (X n ω 0)
            have := le_max_left R₀ 0
            linarith [hcon.1, hcon.2]
        _ ≤ μ n {ω | R₀ < ‖X n ω 0‖} + μ n {ω | r < |X n ω t - X n ω 0|} :=
            measure_union_le _ _
        _ ≤ μ n {ω | R₀ < ‖X n ω 0‖} + (ENNReal.ofReal (ε / 3) + μ n {ω | R < ‖A n ω t‖}) := by
            refine add_le_add le_rfl (h.trans (add_le_add le_rfl (measure_mono_ae ?_)))
            filter_upwards [hA0 n] with ω hω hmem
            simp only [hω, sub_zero] at hmem
            simp only [Real.norm_eq_abs]
            have := le_max_left R 0
            exact lt_of_lt_of_le (by linarith) (hmem.trans (le_abs_self _))
    calc limsup (fun n => μ n {ω | max R₀ 0 + r < |X n ω t|}) atTop
        ≤ limsup (fun n => μ n {ω | R₀ < ‖X n ω 0‖} +
            (ENNReal.ofReal (ε / 3) + μ n {ω | R < ‖A n ω t‖})) atTop :=
          limsup_mono_ennreal hbound
      _ ≤ limsup (fun n => μ n {ω | R₀ < ‖X n ω 0‖}) atTop +
            limsup (fun n => ENNReal.ofReal (ε / 3) + μ n {ω | R < ‖A n ω t‖}) atTop :=
          limsup_add_le_ennreal _ _
      _ = limsup (fun n => μ n {ω | R₀ < ‖X n ω 0‖}) atTop + (ENNReal.ofReal (ε / 3) +
            limsup (fun n => μ n {ω | R < ‖A n ω t‖}) atTop) := by
          rw [limsup_const_add atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
      _ ≤ ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) :=
          add_le_add hR₀ (add_le_add le_rfl hR)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  · -- Aldous's condition
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    rcases eq_or_ne ε ⊤ with hεt | hεt
    · exact Eventually.of_forall fun _ => hεt ▸ le_top
    have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    set e := ε.toReal with he_def
    set η : ℝ := r ^ 2 * e / 2 with hη
    have hη0 : 0 < η := by positivity
    have hηr : η / r ^ 2 = e / 2 := by rw [hη]; field_simp
    set T : ℝ≥0 := Real.toNNReal (c + δ 0) with hT
    have hev := ENNReal.tendsto_nhds_zero.1 (hAc T (η / 2) (by positivity) δ hδ)
      (ENNReal.ofReal (e / 2)) (ENNReal.ofReal_pos.2 (by positivity))
    filter_upwards [hev] with n hn
    have hτ0 : ∀ ω, 0 ≤ τ n ω := fun ω => ((hτ n).1 ω).1
    have hτc : ∀ ω, τ n ω ≤ c := fun ω => ((hτ n).1 ω).2
    have hδn : δ n ≤ δ 0 := hδa (Nat.zero_le n)
    obtain ⟨hκst, hκf⟩ := isStoppingTime_toNNReal_add_of_isFinitelyDiscreteStoppingTime
      ((hX n).stronglyAdapted) (hXmeas n) (hτ n) le_rfl
    obtain ⟨hκ'st, hκ'f⟩ := isStoppingTime_toNNReal_add_of_isFinitelyDiscreteStoppingTime
      ((hX n).stronglyAdapted) (hXmeas n) (hτ n) (hδ0 n).le
    have hle : ∀ ω, Real.toNNReal (τ n ω + 0) ≤ Real.toNNReal (τ n ω + δ n) := fun ω =>
      Real.toNNReal_le_toNNReal (by linarith [hδ0 n])
    have hK : ∀ ω, Real.toNNReal (τ n ω + δ n) ≤ T := fun ω =>
      Real.toNNReal_le_toNNReal (by linarith [hτc ω])
    have h := hkey n _ _ hκst hκ'st hκf hκ'f hle T hK r η hr hη0.le
    rw [hηr] at h
    calc μ n {ω | r < dist (X n ω (Real.toNNReal (τ n ω + δ n)))
            (X n ω (Real.toNNReal (τ n ω)))}
        ≤ μ n {ω | r < |X n ω (Real.toNNReal (τ n ω + δ n)) -
            X n ω (Real.toNNReal (τ n ω + 0))|} := by
          refine measure_mono fun ω hω => ?_
          simp only [mem_ofPred_eq, Real.dist_eq, add_zero] at hω ⊢
          exact hω
      _ ≤ ENNReal.ofReal (e / 2) + μ n {ω | η ≤ A n ω (Real.toNNReal (τ n ω + δ n)) -
            A n ω (Real.toNNReal (τ n ω + 0))} := h
      _ ≤ ENNReal.ofReal (e / 2) + μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧
            |(s : ℝ) - t| ≤ δ n ∧ η / 2 < |A n ω s - A n ω t|} := by
          refine add_le_add le_rfl (measure_mono fun ω hmem => ?_)
          refine ⟨Real.toNNReal (τ n ω + δ n), Real.toNNReal (τ n ω + 0), hK ω,
            (hle ω).trans (hK ω), ?_, ?_⟩
          · rw [Real.coe_toNNReal _ (by linarith [hτ0 ω, hδ0 n]),
              Real.coe_toNNReal _ (by linarith [hτ0 ω]), add_zero, add_sub_cancel_left,
              abs_of_pos (hδ0 n)]
          · exact lt_of_lt_of_le (half_lt_self hη0) (hmem.trans (le_abs_self _))
      _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) := add_le_add le_rfl hn
      _ = ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
            ENNReal.ofReal_toReal hεt]

variable [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)]

/-- **Theorem 1.14.27** (p. 104) for cadlag martingales with continuous compensators, with the
book's hypothesis on the predictable quadratic variation: the compensators are given as maps `Aₙ`
into `D[0, ∞)` with measurable coordinates and are asymptotically tight. The book also assumes
that the weak limit points are concentrated on continuous paths; here this follows from the
almost sure continuity of the `Aₙ` (`ae_continuous_of_weakConv_of_ae_continuous`: the continuous
paths form a closed set of `D[0, ∞)`), and is turned into the modulus form by
`tendsto_measure_halfLineModulus_of_continuous_limitPoints'`. The other hypotheses and the
deviations are those of `asymptoticallyTight_skorokhodHalfLine_of_continuous_compensator`. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_continuous_compensator_limitPoints
    (hX : ∀ n, Martingale (fun t ω => X n ω t) (ℱ n) (μ n))
    (hX2 : ∀ n t, MemLp (fun ω => X n ω t) 2 (μ n))
    (hX0 : AsymptoticallyTight μ (fun n ω => X n ω 0) atTop)
    {A : ∀ n, Ω n → SkorokhodHalfLine ℝ}
    (hY : ∀ n, Martingale (fun t ω => X n ω t ^ 2 - A n ω t) (ℱ n) (μ n))
    (hA : ∀ n, ∀ᵐ ω ∂μ n, Monotone (A n ω) ∧ Continuous (A n ω))
    (hA0 : ∀ n, ∀ᵐ ω ∂μ n, A n ω 0 = 0) (hAm : ∀ n t, Measurable fun ω => A n ω t)
    (hAtight : AsymptoticallyTight μ A atTop) :
    AsymptoticallyTight μ X atTop :=
  have hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ L : Measure (SkorokhodHalfLine ℝ),
      IsProbabilityMeasure L → WeakConv (fun k => μ (φ k)) (fun k => A (φ k)) atTop L →
        ∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z) := fun φ _ L _ hconv =>
    ae_continuous_of_weakConv_of_ae_continuous (fun n => (hA n).mono fun _ h => h.2) φ L hconv
  asymptoticallyTight_skorokhodHalfLine_of_continuous_compensator (A := fun n ω t => A n ω t)
    hX hX2 hX0 hY hA hA0 (fun t => hAtight.apply_skorokhodHalfLine t) fun T ε hε δ hδ => by
      simpa only [Real.dist_eq] using
        tendsto_measure_halfLineModulus_of_continuous_limitPoints' hAtight hAm hlim T hε hδ

end Theorem

/-! ### Non-vacuity -/

section Examples

/-- The fair coin on `Bool`. -/
private noncomputable def coinCC : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coinCC :=
  ⟨by simp [coinCC, ENNReal.inv_two_add_inv_two]⟩

/-- The fair sign `ξ = ±1`. -/
private def signCC (ω : Bool) : ℝ := if ω then 1 else -1

private theorem abs_signCC_le (ω : Bool) : signCC ω ∈ Icc (-1 : ℝ) 1 := by
  cases ω <;> norm_num [signCC]

/-- The filtration on `[0, ∞)` in which everything is known at time `0`. -/
private noncomputable def fullCC : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) :=
  Filtration.const ℝ≥0 _ le_rfl

private theorem fullCC_apply (t : ℝ≥0) : fullCC t = (inferInstance : MeasurableSpace Bool) :=
  rfl

/-- On the full filtration every process constant in time is a martingale. -/
private theorem martingale_fullCC (g : Bool → ℝ) :
    Martingale (fun (_ : ℝ≥0) ω => g ω) fullCC coinCC := by
  refine ⟨fun t => ?_, fun {i j} _ => ?_⟩
  · rw [fullCC_apply]
    exact (measurable_of_countable _).stronglyMeasurable
  · rw [fullCC_apply, condExp_of_stronglyMeasurable le_rfl
      (measurable_of_countable _).stronglyMeasurable Integrable.of_finite]

/-- The constant path `ξ` in `D[0, ∞)`. -/
private noncomputable def constPathCC (ω : Bool) : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk (fun _ => signCC ω) IsCadlag.const

/-- **Non-vacuity of Theorem 1.14.27 for continuous compensators**
(`asymptoticallyTight_skorokhodHalfLine_of_continuous_compensator`): the constant paths
`Xₙ(t) = ξ`, with a fair sign `ξ` known at time `0`, form a nonzero square-integrable martingale
with compensator `Aₙ = 0`. A zero compensator forces a martingale that is constant in time, so the
example is degenerate (see the module docstring). -/
example : AsymptoticallyTight (fun _ : ℕ => coinCC) (fun _ => constPathCC) atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_continuous_compensator
    (ℱ := fun _ => fullCC) (A := fun _ _ _ => 0) (fun _ => martingale_fullCC signCC)
    (fun _ _ => MemLp.of_discrete)
    (asymptoticallyTight_of_forall_mem isCompact_Icc fun _ ω => abs_signCC_le ω)
    (fun _ => martingale_fullCC fun ω => signCC ω ^ 2 - 0)
    (fun _ => Eventually.of_forall fun _ => ⟨monotone_const, continuous_const⟩)
    (fun _ => Eventually.of_forall fun _ => rfl)
    (fun _ => asymptoticallyTight_of_forall_mem isCompact_singleton fun _ _ => rfl)
    fun T ε hε δ _ => ?_
  refine tendsto_const_nhds.congr fun n => (measure_mono_null (fun ω hω => ?_) measure_empty).symm
  obtain ⟨s, t, -, -, -, hlt⟩ := hω
  simp only [sub_self, abs_zero] at hlt
  exact absurd hlt (not_lt.2 hε.le)

end Examples

end EmpiricalProcess
