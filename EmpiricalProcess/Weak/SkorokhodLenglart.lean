/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Martingale.Centering
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Lenglart's inequality and the predictable quadratic variation in discrete time

van der Vaart and Wellner (2023), §1.14.2.4, p. 103: Lenglart domination, Lenglart's inequality
and the predictable quadratic variation of a square-integrable martingale, in discrete time
(processes indexed by `ℕ`). These are the tools of the proofs of Theorems 1.14.27 and 1.14.29.

## Main declarations

* `LenglartDominated ℱ μ X A`: `∫⁻ X_σ ≤ ∫⁻ A_σ` for every bounded stopping time `σ`
  (p. 103, "Lenglart-dominates").
* `LenglartDominated.measure_exists_le_le`: **Lenglart's inequality** (p. 103), in the sharper
  form `μ(max_{k ≤ τ} X_k ≥ ε) ≤ ε⁻¹ ∫ (A_τ ∧ η) dμ + μ(A_τ ≥ η)` for a bounded stopping time
  `τ`; `LenglartDominated.measure_exists_le_le_ofReal_div_add` is the book's form
  `η / ε + μ(A_τ ≥ η)`.
* `predictableQuadVar f ℱ μ`: the predictable quadratic variation
  `⟨f⟩_k = ∑_{j < k} E[f_{j+1}² − f_j² | ℱ_j]` (the predictable part of the Doob decomposition of
  `f²`); `condExp_sq_sub_ae_eq_of_martingale` identifies its increments with
  `E[(f_{j+1} − f_j)² | ℱ_j]`, and `monotone_predictableQuadVar` shows that it is
  nondecreasing.
* `integral_sq_martingaleTransform`: the isometry
  `E(∑_{j < K} H_j Δf_j)² = ∑_{j < K} E H_j² Δ⟨f⟩_j` for bounded predictable `H`.
* `lenglartDominated_sq_martingaleTransform`: the squared martingale transform is
  Lenglart-dominated by `∑_{j < k} H_j² Δ⟨f⟩_j` (Problem 1.14.27, p. 112, in discrete time and
  for martingale transforms).
* `measure_exists_le_sq_le_of_martingale`: the display of p. 103,
  `P(max_{k ≤ τ} (f_k − f_0)² ≥ ε) ≤ η / ε + P(⟨f⟩_τ ≥ η)`.
* `measure_sq_sub_le_of_martingale`: the same bound for the increment `f_β − f_α` between two
  bounded stopping times `α ≤ β`, with `⟨f⟩_β − ⟨f⟩_α` in place of `⟨f⟩_τ`; this is the form
  used in the proof of Theorem 1.14.27.

## Conventions and deviations

* Discrete time: processes are indexed by `ℕ` and stopping times are `ℕ`-valued, bounded and
  stopping times in Mathlib's sense (`IsStoppingTime` of the coercion to `WithTop ℕ`). The book
  states the inequality in continuous time for cadlag processes, citing Jacod and Shiryaev (1987),
  Lemma I.3.30; the discrete-time statement is proved here in full and covers processes that are
  constant between the times of a deterministic grid (see
  `EmpiricalProcess.Weak.SkorokhodMartingale`). An increment form in continuous time, for
  compensators with continuous paths and stopping times with finitely many values, is
  `measure_lt_abs_sub_le_of_continuous_compensator`
  (`EmpiricalProcess.Weak.SkorokhodMartingaleContinuous`).
* Only bounded stopping times are formalized. The book's display (p. 103) and Problem 1.14.27
  (p. 112) are stated for every stopping time `τ`; the extension from `τ ∧ N` to `τ` by monotone
  limits as `N → ∞` is not formalized. Lenglart domination (`LenglartDominated`) is likewise
  required only at bounded stopping times.
* Lenglart's inequality needs neither `X ≥ 0` nor a finite measure; the dominating process `A`
  need only be nondecreasing and `0` at time `0` almost everywhere, with `A_{k+1}`
  `ℱ_k`-measurable (predictable). Domination is required in the `[0, ∞]`-valued form
  `∫⁻ (X_σ)⁺ ≤ ∫⁻ (A_σ)⁺`, which needs no integrability.
* The martingale results assume a finite measure and square-integrable martingales; the book's
  locally square-integrable martingales reduce to these by localization, which is not needed in
  discrete time with bounded stopping times.
* Non-vacuity: `measure_sq_sub_le_of_martingale` (and through it the whole chain) is applied in
  `EmpiricalProcess.Weak.SkorokhodMartingale`, whose examples use a nonconstant martingale (a fair
  sign revealed at step `1`) with a nonzero predictable quadratic variation.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Set
open scoped ENNReal NNReal

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-! ### Stopping times with values in `ℕ` -/

section StoppingTimes

theorem isStoppingTime_natCast_iff {σ : Ω → ℕ} :
    IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℕ)) ↔
      ∀ k : ℕ, MeasurableSet[ℱ k] {ω | σ ω ≤ k} := by
  simp only [IsStoppingTime, Nat.cast_withTop, WithTop.coe_le_coe]

theorem measurable_of_isStoppingTime_natCast {σ : Ω → ℕ}
    (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℕ))) : Measurable σ := by
  rw [isStoppingTime_natCast_iff] at hσ
  refine measurable_to_countable' fun k => ?_
  have hk : MeasurableSet {ω | σ ω ≤ k} := ℱ.le k _ (hσ k)
  rcases k with _ | k
  · convert hk using 1
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    omega
  · have hk' : MeasurableSet {ω | σ ω ≤ k} := ℱ.le k _ (hσ k)
    convert hk.diff hk' using 1
    ext ω
    simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]
    omega

/-- The value of a process with measurable coordinates at a measurable random index is
measurable. -/
theorem measurable_apply_nat {β : Type*} [MeasurableSpace β] {X : ℕ → Ω → β}
    (hX : ∀ k, Measurable (X k)) {σ : Ω → ℕ} (hσ : Measurable σ) :
    Measurable fun ω => X (σ ω) ω :=
  (measurable_from_prod_countable_left (f := fun p : Ω × ℕ => X p.2 p.1) hX).comp
    (measurable_id.prodMk hσ)

end StoppingTimes

/-! ### Lenglart's inequality -/

section Lenglart

/-- **Lenglart domination** (p. 103): `X` is Lenglart-dominated by `A` if
`∫⁻ (X_σ)⁺ dμ ≤ ∫⁻ (A_σ)⁺ dμ` for every bounded `ℕ`-valued stopping time `σ`. -/
def LenglartDominated (ℱ : Filtration ℕ m0) (μ : Measure Ω) (X A : ℕ → Ω → ℝ) : Prop :=
  ∀ σ : Ω → ℕ, IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℕ)) → (∃ N : ℕ, ∀ ω, σ ω ≤ N) →
    ∫⁻ ω, ENNReal.ofReal (X (σ ω) ω) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (A (σ ω) ω) ∂μ

open Classical in
/-- The first index `k ≤ σ ω` with `ε ≤ X k ω`, or `σ ω` if there is none. -/
private noncomputable def firstGeBefore (X : ℕ → Ω → ℝ) (ε : ℝ) (σ : Ω → ℕ) (ω : Ω) : ℕ :=
  if h : ∃ k, k ≤ σ ω ∧ ε ≤ X k ω then Nat.find h else σ ω

private theorem firstGeBefore_le (X : ℕ → Ω → ℝ) (ε : ℝ) (σ : Ω → ℕ) (ω : Ω) :
    firstGeBefore X ε σ ω ≤ σ ω := by
  classical
  unfold firstGeBefore
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

private theorem le_apply_firstGeBefore {X : ℕ → Ω → ℝ} {ε : ℝ} {σ : Ω → ℕ} {ω : Ω}
    (h : ∃ k, k ≤ σ ω ∧ ε ≤ X k ω) : ε ≤ X (firstGeBefore X ε σ ω) ω := by
  classical
  unfold firstGeBefore
  simp only [h, ↓reduceDIte]
  exact (Nat.find_spec h).2

private theorem isStoppingTime_firstGeBefore {X : ℕ → Ω → ℝ} (hX : Adapted ℱ X) {ε : ℝ}
    {σ : Ω → ℕ} (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℕ))) :
    IsStoppingTime ℱ (fun ω => (firstGeBefore X ε σ ω : WithTop ℕ)) := by
  classical
  rw [isStoppingTime_natCast_iff] at hσ ⊢
  intro k
  have hset : {ω | firstGeBefore X ε σ ω ≤ k} =
      {ω | σ ω ≤ k} ∪ ⋃ j ∈ Finset.range (k + 1), X j ⁻¹' Ici ε := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, Finset.mem_range, mem_preimage, mem_Ici,
      exists_prop]
    constructor
    · intro hk
      unfold firstGeBefore at hk
      split_ifs at hk with h
      · exact Or.inr ⟨Nat.find h, by omega, (Nat.find_spec h).2⟩
      · exact Or.inl hk
    · rintro (hk | ⟨j, hj, hXj⟩)
      · exact (firstGeBefore_le X ε σ ω).trans hk
      · by_cases hjσ : j ≤ σ ω
        · have h : ∃ k, k ≤ σ ω ∧ ε ≤ X k ω := ⟨j, hjσ, hXj⟩
          unfold firstGeBefore
          simp only [h, ↓reduceDIte]
          exact (Nat.find_min' h ⟨hjσ, hXj⟩).trans (by omega)
        · exact (firstGeBefore_le X ε σ ω).trans (by omega)
  rw [hset]
  refine (hσ k).union (MeasurableSet.biUnion (Finset.range (k + 1)).countable_toSet
    fun j hj => ?_)
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact ℱ.mono hjk _ (hX j measurableSet_Ici)

/-- **The maximal inequality of Lenglart domination**: if `X` is Lenglart-dominated by a
nondecreasing `A`, then `ε μ(max_{k ≤ σ} X_k ≥ ε) ≤ ∫⁻ (A_σ)⁺` for every bounded stopping time
`σ`. -/
theorem LenglartDominated.ofReal_mul_measure_exists_le_le {X A : ℕ → Ω → ℝ}
    (hdom : LenglartDominated ℱ μ X A) (hX : Adapted ℱ X)
    (hmono : ∀ᵐ ω ∂μ, Monotone fun k => A k ω) {σ : Ω → ℕ}
    (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℕ))) {N : ℕ} (hN : ∀ ω, σ ω ≤ N) (ε : ℝ) :
    ENNReal.ofReal ε * μ {ω | ∃ k ≤ σ ω, ε ≤ X k ω} ≤
      ∫⁻ ω, ENNReal.ofReal (A (σ ω) ω) ∂μ := by
  set ρ := firstGeBefore X ε σ with hρ
  have hρst : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℕ)) := isStoppingTime_firstGeBefore hX hσ
  have hXm : ∀ k, Measurable (X k) := fun k => (hX k).mono (ℱ.le k) le_rfl
  have hXρ : Measurable fun ω => X (ρ ω) ω :=
    measurable_apply_nat hXm (measurable_of_isStoppingTime_natCast hρst)
  calc ENNReal.ofReal ε * μ {ω | ∃ k ≤ σ ω, ε ≤ X k ω}
      ≤ ENNReal.ofReal ε * μ {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (X (ρ ω) ω)} := by
        refine mul_le_mul' le_rfl (measure_mono fun ω hω => ?_)
        obtain ⟨k, hk, hXk⟩ := hω
        exact ENNReal.ofReal_le_ofReal (le_apply_firstGeBefore ⟨k, hk, hXk⟩)
    _ ≤ ∫⁻ ω, ENNReal.ofReal (X (ρ ω) ω) ∂μ :=
        mul_meas_ge_le_lintegral₀ hXρ.ennreal_ofReal.aemeasurable _
    _ ≤ ∫⁻ ω, ENNReal.ofReal (A (ρ ω) ω) ∂μ :=
        hdom ρ hρst ⟨N, fun ω => (firstGeBefore_le X ε σ ω).trans (hN ω)⟩
    _ ≤ ∫⁻ ω, ENNReal.ofReal (A (σ ω) ω) ∂μ :=
        lintegral_mono_ae (hmono.mono fun ω h =>
          ENNReal.ofReal_le_ofReal (h (firstGeBefore_le X ε σ ω)))

open Classical in
/-- The first index `k < τ ω` with `η ≤ A (k + 1) ω`, or `τ ω` if there is none. -/
private noncomputable def firstNextGeBefore (A : ℕ → Ω → ℝ) (η : ℝ) (τ : Ω → ℕ) (ω : Ω) : ℕ :=
  if h : ∃ k, k < τ ω ∧ η ≤ A (k + 1) ω then Nat.find h else τ ω

private theorem firstNextGeBefore_le (A : ℕ → Ω → ℝ) (η : ℝ) (τ : Ω → ℕ) (ω : Ω) :
    firstNextGeBefore A η τ ω ≤ τ ω := by
  classical
  unfold firstNextGeBefore
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

private theorem isStoppingTime_firstNextGeBefore {A : ℕ → Ω → ℝ}
    (hA : ∀ k, Measurable[ℱ k] (A (k + 1))) {η : ℝ} {τ : Ω → ℕ}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℕ))) :
    IsStoppingTime ℱ (fun ω => (firstNextGeBefore A η τ ω : WithTop ℕ)) := by
  classical
  rw [isStoppingTime_natCast_iff] at hτ ⊢
  intro k
  have hset : {ω | firstNextGeBefore A η τ ω ≤ k} =
      {ω | τ ω ≤ k} ∪ ⋃ j ∈ Finset.range (k + 1), (A (j + 1) ⁻¹' Ici η ∩ {ω | τ ω ≤ j}ᶜ) := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, Finset.mem_range, mem_inter_iff,
      mem_preimage, mem_Ici, mem_compl_iff, not_le, exists_prop]
    constructor
    · intro hk
      unfold firstNextGeBefore at hk
      split_ifs at hk with h
      · exact Or.inr ⟨Nat.find h, by omega, (Nat.find_spec h).2, (Nat.find_spec h).1⟩
      · exact Or.inl hk
    · rintro (hk | ⟨j, hj, hAj, hjτ⟩)
      · exact (firstNextGeBefore_le A η τ ω).trans hk
      · have h : ∃ k, k < τ ω ∧ η ≤ A (k + 1) ω := ⟨j, hjτ, hAj⟩
        unfold firstNextGeBefore
        simp only [h, ↓reduceDIte]
        exact (Nat.find_min' h ⟨hjτ, hAj⟩).trans (by omega)
  rw [hset]
  refine (hτ k).union (MeasurableSet.biUnion (Finset.range (k + 1)).countable_toSet
    fun j hj => ?_)
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact ℱ.mono hjk _ ((hA j measurableSet_Ici).inter (hτ j).compl)

private theorem apply_firstNextGeBefore_le {A : ℕ → Ω → ℝ} {η : ℝ} (hη : 0 ≤ η) {τ : Ω → ℕ}
    {ω : Ω} (hA0 : A 0 ω = 0) : A (firstNextGeBefore A η τ ω) ω ≤ η := by
  classical
  unfold firstNextGeBefore
  split_ifs with h
  · rcases hj : Nat.find h with _ | i
    · rw [hA0]; exact hη
    · have hi : i < Nat.find h := by omega
      have := Nat.find_min h hi
      have hiτ : i < τ ω := by have := (Nat.find_spec h).1; omega
      push Not at this
      exact (this hiτ).le
  · rcases hτω : τ ω with _ | i
    · rw [hA0]; exact hη
    · push Not at h
      exact (h i (by omega)).le

private theorem firstNextGeBefore_eq {A : ℕ → Ω → ℝ} {η : ℝ} {τ : Ω → ℕ} {ω : Ω}
    (hmono : Monotone fun k => A k ω) (hlt : A (τ ω) ω < η) :
    firstNextGeBefore A η τ ω = τ ω := by
  classical
  unfold firstNextGeBefore
  split_ifs with h
  · obtain ⟨k, hk, hAk⟩ := h
    exact absurd (hAk.trans (hmono (show k + 1 ≤ τ ω by omega))) (not_le.2 hlt)
  · rfl

/-- **Lenglart's inequality** (p. 103; Jacod and Shiryaev (1987), Lemma I.3.30, in discrete
time): if `X` is adapted and Lenglart-dominated by a predictable, nondecreasing process `A` with
`A_0 = 0`, then for every bounded stopping time `τ`, `ε > 0` and `η ≥ 0`,
`μ(max_{k ≤ τ} X_k ≥ ε) ≤ ε⁻¹ ∫ (A_τ ∧ η) dμ + μ(A_τ ≥ η)`.

The book's form `η / ε + P(A_τ ≥ η)` is
`LenglartDominated.measure_exists_le_le_ofReal_div_add`. No sign condition on `X` and no
finiteness of `μ` is needed; `A` need only be nondecreasing and `0` at `0` almost everywhere.
Only bounded `τ` is covered (the book: every stopping time). -/
theorem LenglartDominated.measure_exists_le_le {X A : ℕ → Ω → ℝ}
    (hdom : LenglartDominated ℱ μ X A) (hX : Adapted ℱ X)
    (hA : ∀ k, Measurable[ℱ k] (A (k + 1))) (hmono : ∀ᵐ ω ∂μ, Monotone fun k => A k ω)
    (hA0 : ∀ᵐ ω ∂μ, A 0 ω = 0) {τ : Ω → ℕ}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℕ))) {N : ℕ} (hN : ∀ ω, τ ω ≤ N)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) :
    μ {ω | ∃ k ≤ τ ω, ε ≤ X k ω} ≤
      (∫⁻ ω, min (ENNReal.ofReal (A (τ ω) ω)) (ENNReal.ofReal η) ∂μ) / ENNReal.ofReal ε +
        μ {ω | η ≤ A (τ ω) ω} := by
  set σ := firstNextGeBefore A η τ with hσdef
  have hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℕ)) :=
    isStoppingTime_firstNextGeBefore hA hτ
  have hσN : ∀ ω, σ ω ≤ N := fun ω => (firstNextGeBefore_le A η τ ω).trans (hN ω)
  -- the event splits into the event up to `σ` and `{A_τ ≥ η}`
  have hsplit : μ {ω | ∃ k ≤ τ ω, ε ≤ X k ω} ≤
      μ {ω | ∃ k ≤ σ ω, ε ≤ X k ω} + μ {ω | η ≤ A (τ ω) ω} := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hmono] with ω hω hmem
    obtain ⟨k, hk, hXk⟩ := hmem
    by_cases hAη : η ≤ A (τ ω) ω
    · exact Or.inr hAη
    · left
      refine ⟨k, ?_, hXk⟩
      rw [hσdef, firstNextGeBefore_eq hω (not_le.1 hAη)]
      exact hk
  refine hsplit.trans (add_le_add_left ?_ _)
  have hεne : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  rw [ENNReal.le_div_iff_mul_le (Or.inl hεne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine (hdom.ofReal_mul_measure_exists_le_le hX hmono hσ hσN ε).trans
    (lintegral_mono_ae ?_)
  filter_upwards [hmono, hA0] with ω hω hω0
  exact le_min (ENNReal.ofReal_le_ofReal (hω (firstNextGeBefore_le A η τ ω)))
    (ENNReal.ofReal_le_ofReal (apply_firstNextGeBefore_le hη hω0))

/-- **Lenglart's inequality** in the book's form (p. 103): for a probability measure,
`μ(max_{k ≤ τ} X_k ≥ ε) ≤ η / ε + μ(A_τ ≥ η)`. -/
theorem LenglartDominated.measure_exists_le_le_ofReal_div_add [IsProbabilityMeasure μ]
    {X A : ℕ → Ω → ℝ} (hdom : LenglartDominated ℱ μ X A) (hX : Adapted ℱ X)
    (hA : ∀ k, Measurable[ℱ k] (A (k + 1))) (hmono : ∀ᵐ ω ∂μ, Monotone fun k => A k ω)
    (hA0 : ∀ᵐ ω ∂μ, A 0 ω = 0) {τ : Ω → ℕ}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℕ))) {N : ℕ} (hN : ∀ ω, τ ω ≤ N)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) :
    μ {ω | ∃ k ≤ τ ω, ε ≤ X k ω} ≤ ENNReal.ofReal (η / ε) + μ {ω | η ≤ A (τ ω) ω} := by
  refine (hdom.measure_exists_le_le hX hA hmono hA0 hτ hN hε hη).trans
    (add_le_add_left ?_ _)
  rw [ENNReal.ofReal_div_of_pos hε]
  gcongr
  calc ∫⁻ ω, min (ENNReal.ofReal (A (τ ω) ω)) (ENNReal.ofReal η) ∂μ
      ≤ ∫⁻ _, ENNReal.ofReal η ∂μ := lintegral_mono fun ω => min_le_right _ _
    _ = ENNReal.ofReal η := by simp

end Lenglart

/-! ### The predictable quadratic variation -/

section QuadVar

/-- **The predictable quadratic variation** (p. 103) in discrete time,
`⟨f⟩_k = ∑_{j < k} E[f_{j+1}² − f_j² | ℱ_j]`: the predictable part of the Doob decomposition of
`f²`, so that `f² − ⟨f⟩` is a martingale for a square-integrable martingale `f` (Mathlib's
`martingale_martingalePart`). -/
noncomputable def predictableQuadVar (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    ℕ → Ω → ℝ :=
  predictablePart (fun k ω => f k ω ^ 2) ℱ μ

variable {f : ℕ → Ω → ℝ}

@[simp]
theorem predictableQuadVar_zero : predictableQuadVar f ℱ μ 0 = 0 :=
  predictablePart_zero

theorem predictableQuadVar_add_one_sub (k : ℕ) :
    predictableQuadVar f ℱ μ (k + 1) - predictableQuadVar f ℱ μ k =
      μ[f (k + 1) ^ 2 - f k ^ 2 | ℱ k] := by
  simp only [predictableQuadVar, predictablePart_add_one, add_sub_cancel_left]
  rfl

/-- `⟨f⟩` is predictable: `⟨f⟩_{k+1}` is `ℱ_k`-measurable. -/
theorem measurable_predictableQuadVar_add_one (k : ℕ) :
    Measurable[ℱ k] (predictableQuadVar f ℱ μ (k + 1)) :=
  (stronglyAdapted_predictablePart (f := fun k ω => f k ω ^ 2) (ℱ := ℱ) (μ := μ) k).measurable

theorem stronglyMeasurable_predictableQuadVar (k : ℕ) :
    StronglyMeasurable[ℱ k] (predictableQuadVar f ℱ μ k) :=
  stronglyAdapted_predictablePart' (f := fun k ω => f k ω ^ 2) (ℱ := ℱ) (μ := μ) k

theorem integrable_predictableQuadVar (k : ℕ) : Integrable (predictableQuadVar f ℱ μ k) μ := by
  unfold predictableQuadVar predictablePart
  exact integrable_finsetSum' _ fun _ _ => integrable_condExp

variable [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- The increments of a martingale are conditionally centered against `ℱ_k`-measurable
multipliers: `E[g (f_{k+1} − f_k) | ℱ_k] = 0`. -/
theorem condExp_mul_sub_ae_eq_zero_of_martingale (hf : Martingale f ℱ μ) {k : ℕ} {g : Ω → ℝ}
    (hg : StronglyMeasurable[ℱ k] g) (hgf : Integrable (g * (f (k + 1) - f k)) μ) :
    μ[g * (f (k + 1) - f k) | ℱ k] =ᵐ[μ] 0 := by
  have hΔ : Integrable (f (k + 1) - f k) μ := (hf.integrable _).sub (hf.integrable _)
  have h2 : μ[f (k + 1) - f k | ℱ k] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (hf.integrable (k + 1)) (hf.integrable k) (ℱ k),
      hf.condExp_ae_eq (Nat.le_succ k), hf.condExp_ae_eq (le_refl k)] with ω h h1 h2
    rw [h, Pi.sub_apply, h1, h2, sub_self, Pi.zero_apply]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hg hgf hΔ, h2] with ω h1 h2
  rw [h1, Pi.mul_apply, h2]
  simp

/-- `E[g (f_{k+1} − f_k)] = 0` for `ℱ_k`-measurable `g`. -/
theorem integral_mul_sub_eq_zero_of_martingale (hf : Martingale f ℱ μ) {k : ℕ} {g : Ω → ℝ}
    (hg : StronglyMeasurable[ℱ k] g) (hgf : Integrable (g * (f (k + 1) - f k)) μ) :
    ∫ ω, g ω * (f (k + 1) ω - f k ω) ∂μ = 0 := by
  have h := integral_condExp (μ := μ) (f := g * (f (k + 1) - f k)) (ℱ.le k)
  rw [integral_congr_ae (condExp_mul_sub_ae_eq_zero_of_martingale hf hg hgf)] at h
  simp only [Pi.zero_apply, integral_zero] at h
  exact h.symm

omit [IsFiniteMeasure μ] in
/-- **The increments of the predictable quadratic variation** of a square-integrable martingale
are the conditional variances of its increments:
`E[(f_{k+1} − f_k)² | ℱ_k] = E[f_{k+1}² − f_k² | ℱ_k]`. -/
theorem condExp_sq_sub_ae_eq_of_martingale (hf : Martingale f ℱ μ) (hf2 : ∀ k, MemLp (f k) 2 μ)
    (k : ℕ) : μ[(f (k + 1) - f k) ^ 2 | ℱ k] =ᵐ[μ] μ[f (k + 1) ^ 2 - f k ^ 2 | ℱ k] := by
  set g : Ω → ℝ := fun ω => 2 * f k ω with hg
  have heq : (f (k + 1) - f k) ^ 2 = (f (k + 1) ^ 2 - f k ^ 2) - g * (f (k + 1) - f k) := by
    ext ω
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, hg]
    ring
  have I1 : Integrable (f (k + 1) ^ 2 - f k ^ 2) μ :=
    (hf2 (k + 1)).integrable_sq.sub (hf2 k).integrable_sq
  have I2 : Integrable (g * (f (k + 1) - f k)) μ :=
    ((hf2 k).const_mul 2).integrable_mul ((hf2 (k + 1)).sub (hf2 k))
  have hgm : StronglyMeasurable[ℱ k] g := (hf.stronglyAdapted k).const_mul 2
  rw [heq]
  filter_upwards [condExp_sub I1 I2 (ℱ k), condExp_mul_sub_ae_eq_zero_of_martingale hf hgm I2]
    with ω h1 h2
  rw [h1, Pi.sub_apply, h2, Pi.zero_apply, sub_zero]

omit [IsFiniteMeasure μ] in
/-- The increments of `⟨f⟩` are nonnegative almost everywhere. -/
theorem predictableQuadVar_add_one_sub_nonneg (hf : Martingale f ℱ μ)
    (hf2 : ∀ k, MemLp (f k) 2 μ) (k : ℕ) :
    0 ≤ᵐ[μ] predictableQuadVar f ℱ μ (k + 1) - predictableQuadVar f ℱ μ k := by
  rw [predictableQuadVar_add_one_sub]
  filter_upwards [condExp_nonneg (m := ℱ k) (μ := μ) (f := (f (k + 1) - f k) ^ 2)
    (ae_of_all _ fun ω => sq_nonneg _), condExp_sq_sub_ae_eq_of_martingale hf hf2 k] with ω h1 h2
  rw [← h2]
  exact h1

omit [IsFiniteMeasure μ] in
/-- **The predictable quadratic variation is nondecreasing** almost everywhere. -/
theorem monotone_predictableQuadVar (hf : Martingale f ℱ μ)
    (hf2 : ∀ k, MemLp (f k) 2 μ) : ∀ᵐ ω ∂μ, Monotone fun k => predictableQuadVar f ℱ μ k ω := by
  filter_upwards [ae_all_iff.2 (predictableQuadVar_add_one_sub_nonneg hf hf2)] with ω hω
  refine monotone_nat_of_le_succ fun k => ?_
  have := hω k
  simp only [Pi.zero_apply, Pi.sub_apply, sub_nonneg] at this
  exact this

/-- The martingale transform `(H · f)_k = ∑_{j < k} H_j (f_{j+1} − f_j)`. -/
noncomputable def martingaleTransform (H f : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, H j ω * (f (j + 1) ω - f j ω)

omit [IsFiniteMeasure μ] in
@[simp]
theorem martingaleTransform_zero (H f : ℕ → Ω → ℝ) : martingaleTransform H f 0 = 0 := by
  ext ω
  simp [martingaleTransform]

omit [IsFiniteMeasure μ] in
theorem martingaleTransform_add_one (H f : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    martingaleTransform H f (k + 1) ω =
      martingaleTransform H f k ω + H k ω * (f (k + 1) ω - f k ω) := by
  simp [martingaleTransform, Finset.sum_range_succ]

omit [IsFiniteMeasure μ] in
theorem stronglyMeasurable_martingaleTransform (hf : Martingale f ℱ μ)
    {H : ℕ → Ω → ℝ} (hH : ∀ j, StronglyMeasurable[ℱ j] (H j)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (martingaleTransform H f k) := by
  unfold martingaleTransform
  refine Finset.stronglyMeasurable_fun_sum (f := fun j ω => H j ω * (f (j + 1) ω - f j ω))
    _ fun j hj => ?_
  have hjk : j + 1 ≤ k := Finset.mem_range.1 hj
  exact ((hH j).mono (ℱ.mono (by omega))).mul
    (((hf.stronglyAdapted (j + 1)).mono (ℱ.mono hjk)).sub
      ((hf.stronglyAdapted j).mono (ℱ.mono (by omega))))

omit [IsFiniteMeasure μ] in
theorem memLp_mul_sub_of_abs_le {H : Ω → ℝ} {C : ℝ} (hH : AEStronglyMeasurable H μ)
    (hHb : ∀ ω, |H ω| ≤ C) {a b : Ω → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    MemLp (fun ω => H ω * (a ω - b ω)) 2 μ :=
  (ha.sub hb).of_le_mul (hH.mul (ha.sub hb).aestronglyMeasurable) (ae_of_all _ fun ω => by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hHb ω) (norm_nonneg _))

omit [IsFiniteMeasure μ] in
theorem memLp_martingaleTransform (hf2 : ∀ k, MemLp (f k) 2 μ)
    {H : ℕ → Ω → ℝ} (hH : ∀ j, StronglyMeasurable[ℱ j] (H j)) {C : ℝ}
    (hHb : ∀ j ω, |H j ω| ≤ C) (k : ℕ) : MemLp (martingaleTransform H f k) 2 μ := by
  unfold martingaleTransform
  exact memLp_finsetSum (ε' := ℝ) (Finset.range k)
    (f := fun j ω => H j ω * (f (j + 1) ω - f j ω)) fun j _ => memLp_mul_sub_of_abs_le
    ((hH j).mono (ℱ.le j)).aestronglyMeasurable (hHb j) (hf2 (j + 1)) (hf2 j)

private theorem mt_last_term (hf : Martingale f ℱ μ) (hf2 : ∀ k, MemLp (f k) 2 μ)
    {H : ℕ → Ω → ℝ} (hH : ∀ j, StronglyMeasurable[ℱ j] (H j)) (K : ℕ)
    (I3 : Integrable (H K ^ 2 * (f (K + 1) - f K) ^ 2) μ)
    (hΔ2 : Integrable ((f (K + 1) - f K) ^ 2) μ) :
    ∫ ω, (H K ^ 2 * (f (K + 1) - f K) ^ 2) ω ∂μ =
    ∫ ω, H K ω ^ 2 * (predictableQuadVar f ℱ μ (K + 1) ω - predictableQuadVar f ℱ μ K ω) ∂μ := by
    calc ∫ ω, (H K ^ 2 * (f (K + 1) - f K) ^ 2) ω ∂μ
        = ∫ ω, (μ[H K ^ 2 * (f (K + 1) - f K) ^ 2 | ℱ K]) ω ∂μ :=
          (integral_condExp (μ := μ) (f := H K ^ 2 * (f (K + 1) - f K) ^ 2) (ℱ.le K)).symm
      _ = ∫ ω, H K ω ^ 2 * (μ[(f (K + 1) - f K) ^ 2 | ℱ K]) ω ∂μ :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left ((hH K).pow 2) I3 hΔ2)
      _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [condExp_sq_sub_ae_eq_of_martingale hf hf2 K] with ω h
          rw [h, ← predictableQuadVar_add_one_sub, Pi.sub_apply]

/-- **The isometry of discrete martingale transforms**: for a square-integrable martingale `f` and
a bounded predictable `H` (`H_j` is `ℱ_j`-measurable),
`E(∑_{j < K} H_j (f_{j+1} − f_j))² = ∑_{j < K} E H_j² (⟨f⟩_{j+1} − ⟨f⟩_j)`. -/
theorem integral_sq_martingaleTransform (hf : Martingale f ℱ μ)
    (hf2 : ∀ k, MemLp (f k) 2 μ) {H : ℕ → Ω → ℝ} (hH : ∀ j, StronglyMeasurable[ℱ j] (H j))
    {C : ℝ} (hHb : ∀ j ω, |H j ω| ≤ C) (K : ℕ) :
    ∫ ω, martingaleTransform H f K ω ^ 2 ∂μ = ∑ j ∈ Finset.range K,
      ∫ ω, H j ω ^ 2 * (predictableQuadVar f ℱ μ (j + 1) ω - predictableQuadVar f ℱ μ j ω) ∂μ := by
  induction K with
  | zero => simp
  | succ K ih =>
    set S := martingaleTransform H f K with hS
    have hSm : MemLp S 2 μ := memLp_martingaleTransform hf2 hH hHb K
    have hΔ : MemLp (f (K + 1) - f K) 2 μ := (hf2 (K + 1)).sub (hf2 K)
    have hHm : AEStronglyMeasurable (H K) μ := ((hH K).mono (ℱ.le K)).aestronglyMeasurable
    -- the three terms of the square
    set g : Ω → ℝ := fun ω => 2 * S ω * H K ω with hg
    have hgm : StronglyMeasurable[ℱ K] g :=
      ((stronglyMeasurable_martingaleTransform hf hH K).const_mul 2).mul (hH K)
    have hgL : MemLp g 2 μ :=
      hSm.of_le_mul (c := 2 * C) ((hSm.aestronglyMeasurable.const_mul 2).mul hHm)
      (ae_of_all _ fun ω => by
        simp only [hg, norm_mul, Real.norm_eq_abs, abs_two]
        have := hHb K ω
        have : 0 ≤ |S ω| := abs_nonneg _
        nlinarith)
    have I2 : Integrable (g * (f (K + 1) - f K)) μ := hgL.integrable_mul hΔ
    have hΔ2 : Integrable ((f (K + 1) - f K) ^ 2) μ := hΔ.integrable_sq
    have hH2b : ∀ ω, ‖(H K ^ 2) ω‖ ≤ C ^ 2 := fun ω => by
      simp only [Pi.pow_apply, norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hHb K ω) 2
    have I3 : Integrable (H K ^ 2 * (f (K + 1) - f K) ^ 2) μ :=
      hΔ2.bdd_mul (hHm.pow 2) (ae_of_all _ hH2b)
    have hsq : ∀ ω, martingaleTransform H f (K + 1) ω ^ 2 =
        S ω ^ 2 + (g * (f (K + 1) - f K)) ω + (H K ^ 2 * (f (K + 1) - f K) ^ 2) ω := by
      intro ω
      simp only [martingaleTransform_add_one, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, hg, hS]
      ring
    simp_rw [hsq]
    rw [integral_add (f := fun ω => S ω ^ 2 + (g * (f (K + 1) - f K)) ω)
      (hSm.integrable_sq.add I2) I3,
      integral_add (f := fun ω => S ω ^ 2) hSm.integrable_sq I2, ih,
      Finset.sum_range_succ]
    have hcross : ∫ ω, (g * (f (K + 1) - f K)) ω ∂μ = 0 :=
      integral_mul_sub_eq_zero_of_martingale hf hgm I2
    rw [hcross, add_zero]
    congr 1
    exact mt_last_term hf hf2 hH K I3 hΔ2

private theorem sum_range_ite_lt {g : ℕ → ℝ} {a K : ℕ} (h : a ≤ K) :
    ∑ j ∈ Finset.range K, (if j < a then g j else 0) = ∑ j ∈ Finset.range a, g j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- **Lenglart domination of the squared martingale transform** (Problem 1.14.27, p. 112, in
discrete time): for a square-integrable martingale `f` and a bounded predictable `H`, the process
`((H · f)_k)²` is Lenglart-dominated by `∑_{j < k} H_j² (⟨f⟩_{j+1} − ⟨f⟩_j)`. For `H = 1` and
`f_0 = 0` this is the book's statement that `⟨f⟩` Lenglart-dominates `f²`, at bounded stopping
times only (the book: `E M_τ² ≤ E⟨M⟩_τ` for every stopping time `τ`). -/
theorem lenglartDominated_sq_martingaleTransform (hf : Martingale f ℱ μ)
    (hf2 : ∀ k, MemLp (f k) 2 μ) {H : ℕ → Ω → ℝ} (hH : ∀ j, StronglyMeasurable[ℱ j] (H j))
    {C : ℝ} (hHb : ∀ j ω, |H j ω| ≤ C) :
    LenglartDominated ℱ μ (fun k ω => martingaleTransform H f k ω ^ 2)
      (fun k ω => ∑ j ∈ Finset.range k,
        H j ω ^ 2 * (predictableQuadVar f ℱ μ (j + 1) ω - predictableQuadVar f ℱ μ j ω)) := by
  classical
  intro σ hσ ⟨N, hN⟩
  set D : ℕ → Ω → ℝ :=
    fun j ω => predictableQuadVar f ℱ μ (j + 1) ω - predictableQuadVar f ℱ μ j ω with hD
  set H' : ℕ → Ω → ℝ := fun j ω => if j < σ ω then H j ω else 0 with hH'
  have hmeas : ∀ j, MeasurableSet[ℱ j] {ω | j < σ ω} := fun j => by
    have := (isStoppingTime_natCast_iff.1 hσ j).compl
    simpa only [compl_ofPred, not_le] using this
  have hH'm : ∀ j, StronglyMeasurable[ℱ j] (H' j) := fun j =>
    StronglyMeasurable.ite (hmeas j) (hH j) stronglyMeasurable_const
  have hH'b : ∀ j ω, |H' j ω| ≤ max C 0 := fun j ω => by
    simp only [hH']
    split_ifs
    · exact (hHb j ω).trans (le_max_left _ _)
    · simp
  have hX : ∀ ω, martingaleTransform H' f N ω = martingaleTransform H f (σ ω) ω := fun ω => by
    unfold martingaleTransform
    rw [← sum_range_ite_lt (hN ω)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hH']
    split_ifs <;> simp
  have hA : ∀ ω, ∑ j ∈ Finset.range N, H' j ω ^ 2 * D j ω =
      ∑ j ∈ Finset.range (σ ω), H j ω ^ 2 * D j ω := fun ω => by
    rw [← sum_range_ite_lt (hN ω)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hH']
    split_ifs <;> simp
  have hDi : ∀ j, Integrable (D j) μ := fun j =>
    (integrable_predictableQuadVar (j + 1)).sub (integrable_predictableQuadVar j)
  have hDn : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ D j ω := by
    filter_upwards [ae_all_iff.2 (predictableQuadVar_add_one_sub_nonneg hf hf2)]
      with ω hω j
    simpa only [hD, Pi.zero_apply, Pi.sub_apply] using hω j
  have hterm : ∀ j, Integrable (fun ω => H' j ω ^ 2 * D j ω) μ := fun j =>
    (hDi j).bdd_mul ((((hH'm j).mono (ℱ.le j)).aestronglyMeasurable).pow 2)
      (ae_of_all _ fun ω => by
        simp only [norm_pow, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hH'b j ω) 2)
  have hXL := memLp_martingaleTransform hf2 hH'm hH'b N
  show ∫⁻ ω, ENNReal.ofReal (martingaleTransform H f (σ ω) ω ^ 2) ∂μ ≤
    ∫⁻ ω, ENNReal.ofReal (∑ j ∈ Finset.range (σ ω), H j ω ^ 2 * D j ω) ∂μ
  refine le_of_eq ?_
  calc ∫⁻ ω, ENNReal.ofReal (martingaleTransform H f (σ ω) ω ^ 2) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (martingaleTransform H' f N ω ^ 2) ∂μ := by simp_rw [hX]
    _ = ENNReal.ofReal (∫ ω, martingaleTransform H' f N ω ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hXL.integrable_sq
          (ae_of_all _ fun ω => sq_nonneg _)).symm
    _ = ENNReal.ofReal (∫ ω, ∑ j ∈ Finset.range N, H' j ω ^ 2 * D j ω ∂μ) := by
        rw [integral_sq_martingaleTransform hf hf2 hH'm hH'b N,
          integral_finsetSum _ fun j _ => hterm j]
    _ = ∫⁻ ω, ENNReal.ofReal (∑ j ∈ Finset.range N, H' j ω ^ 2 * D j ω) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun j _ => hterm j)
          (by filter_upwards [hDn] with ω hω
              exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hω j))
    _ = _ := lintegral_congr fun ω => by rw [hA]

end QuadVar

/-! ### Lenglart's inequality for martingales -/

section LenglartMartingale

variable {f : ℕ → Ω → ℝ} [IsProbabilityMeasure μ]

/-- **Lenglart's inequality for martingale transforms**: for a square-integrable martingale `f`,
a bounded predictable `H` and a bounded stopping time `τ`,
`P(max_{k ≤ τ} ((H · f)_k)² ≥ ε) ≤ η / ε + P(∑_{j < τ} H_j² (⟨f⟩_{j+1} − ⟨f⟩_j) ≥ η)`. -/
theorem measure_exists_le_sq_martingaleTransform_le (hf : Martingale f ℱ μ)
    (hf2 : ∀ k, MemLp (f k) 2 μ) {H : ℕ → Ω → ℝ} (hH : ∀ j, StronglyMeasurable[ℱ j] (H j))
    {C : ℝ} (hHb : ∀ j ω, |H j ω| ≤ C) {τ : Ω → ℕ}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℕ))) {N : ℕ} (hN : ∀ ω, τ ω ≤ N)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) :
    μ {ω | ∃ k ≤ τ ω, ε ≤ martingaleTransform H f k ω ^ 2} ≤ ENNReal.ofReal (η / ε) +
      μ {ω | η ≤ ∑ j ∈ Finset.range (τ ω),
        H j ω ^ 2 * (predictableQuadVar f ℱ μ (j + 1) ω - predictableQuadVar f ℱ μ j ω)} := by
  have hDn : ∀ᵐ ω ∂μ, ∀ j,
      0 ≤ predictableQuadVar f ℱ μ (j + 1) ω - predictableQuadVar f ℱ μ j ω := by
    filter_upwards [ae_all_iff.2 (predictableQuadVar_add_one_sub_nonneg hf hf2)]
      with ω hω j
    simpa only [Pi.zero_apply, Pi.sub_apply] using hω j
  refine LenglartDominated.measure_exists_le_le_ofReal_div_add
    (lenglartDominated_sq_martingaleTransform hf hf2 hH hHb)
    (fun k => ((stronglyMeasurable_martingaleTransform hf hH k).pow 2).measurable)
    (fun k => ?_) ?_ (ae_of_all _ fun ω => by simp) hτ hN hε hη
  · refine (Finset.stronglyMeasurable_fun_sum (f := fun j ω => H j ω ^ 2 *
      (predictableQuadVar f ℱ μ (j + 1) ω - predictableQuadVar f ℱ μ j ω)) _
      fun j hj => ?_).measurable
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact (((hH j).pow 2).mul ((measurable_predictableQuadVar_add_one j).stronglyMeasurable.sub
      (stronglyMeasurable_predictableQuadVar j))).mono (ℱ.mono hjk)
  · filter_upwards [hDn] with ω hω
    refine monotone_nat_of_le_succ fun k => ?_
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hω k))

/-- **Lenglart's inequality for square-integrable martingales** (the display on p. 103):
`P(max_{k ≤ τ} (f_k − f_0)² ≥ ε) ≤ η / ε + P(⟨f⟩_τ ≥ η)` for every bounded stopping time `τ`,
`ε > 0` and `η ≥ 0`. The book takes `f_0 = 0`, continuous time and every stopping time `τ`;
the unbounded case is not formalized. -/
theorem measure_exists_le_sq_le_of_martingale (hf : Martingale f ℱ μ)
    (hf2 : ∀ k, MemLp (f k) 2 μ) {τ : Ω → ℕ}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℕ))) {N : ℕ} (hN : ∀ ω, τ ω ≤ N)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) :
    μ {ω | ∃ k ≤ τ ω, ε ≤ (f k ω - f 0 ω) ^ 2} ≤ ENNReal.ofReal (η / ε) +
      μ {ω | η ≤ predictableQuadVar f ℱ μ (τ ω) ω} := by
  have h := measure_exists_le_sq_martingaleTransform_le hf hf2
    (H := fun _ _ => 1) (fun _ => stronglyMeasurable_const) (C := 1) (fun _ _ => by simp) hτ hN
    hε hη
  have e1 : ∀ k ω, ∑ j ∈ Finset.range k, (f (j + 1) ω - f j ω) = f k ω - f 0 ω :=
    fun k ω => Finset.sum_range_sub (fun j => f j ω) k
  have e2 : ∀ k ω, ∑ j ∈ Finset.range k,
      (predictableQuadVar f ℱ μ (j + 1) ω - predictableQuadVar f ℱ μ j ω) =
      predictableQuadVar f ℱ μ k ω := fun k ω => by
    rw [Finset.sum_range_sub (fun j => predictableQuadVar f ℱ μ j ω) k]
    simp
  simpa only [martingaleTransform, one_mul, one_pow, e1, e2] using h

private theorem sum_range_ite_and_mul {g : ℕ → ℝ} {a b K : ℕ} (hab : a ≤ b) (hbK : b ≤ K) :
    ∑ j ∈ Finset.range K, (if a ≤ j ∧ j < b then (1 : ℝ) else 0) * (g (j + 1) - g j) =
      g b - g a := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have : Finset.filter (fun j => a ≤ j ∧ j < b) (Finset.range K) = Finset.Ico a b := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]
  ring

/-- **Lenglart's inequality for the increment of a martingale between two stopping times**:
for bounded stopping times `α ≤ β ≤ N`,
`P((f_β − f_α)² ≥ ε) ≤ η / ε + P(⟨f⟩_β − ⟨f⟩_α ≥ η)`. This is the bound used in the proof of
Theorem 1.14.27 (p. 104), where the book applies Lenglart's inequality to the martingale
`f − f^α` with predictable quadratic variation `⟨f⟩ − ⟨f⟩^α`; here the increment is the
martingale transform with `H_j = 1{α ≤ j < β}`. -/
theorem measure_sq_sub_le_of_martingale (hf : Martingale f ℱ μ) (hf2 : ∀ k, MemLp (f k) 2 μ)
    {α β : Ω → ℕ} (hα : IsStoppingTime ℱ (fun ω => (α ω : WithTop ℕ)))
    (hβ : IsStoppingTime ℱ (fun ω => (β ω : WithTop ℕ))) (hαβ : ∀ ω, α ω ≤ β ω) {N : ℕ}
    (hN : ∀ ω, β ω ≤ N) {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) :
    μ {ω | ε ≤ (f (β ω) ω - f (α ω) ω) ^ 2} ≤ ENNReal.ofReal (η / ε) +
      μ {ω | η ≤ predictableQuadVar f ℱ μ (β ω) ω - predictableQuadVar f ℱ μ (α ω) ω} := by
  classical
  set H : ℕ → Ω → ℝ := fun j ω => if α ω ≤ j ∧ j < β ω then 1 else 0 with hHdef
  have hH : ∀ j, StronglyMeasurable[ℱ j] (H j) := fun j => by
    refine StronglyMeasurable.ite ?_ stronglyMeasurable_const stronglyMeasurable_const
    have h1 := isStoppingTime_natCast_iff.1 hα j
    have h2 := (isStoppingTime_natCast_iff.1 hβ j).compl
    convert h1.inter h2 using 1
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_le]
  have hHb : ∀ j ω, |H j ω| ≤ 1 := fun j ω => by
    simp only [hHdef]
    split_ifs <;> simp
  have hτ : IsStoppingTime ℱ (fun _ : Ω => ((N : ℕ) : WithTop ℕ)) :=
    isStoppingTime_natCast_iff.2 fun k => MeasurableSet.const _
  have h := measure_exists_le_sq_martingaleTransform_le hf hf2 hH hHb hτ
    (fun _ => le_rfl) hε hη
  have hX : ∀ ω, martingaleTransform H f N ω = f (β ω) ω - f (α ω) ω := fun ω =>
    sum_range_ite_and_mul (g := fun j => f j ω) (hαβ ω) (hN ω)
  have hA : ∀ ω, ∑ j ∈ Finset.range N,
      H j ω ^ 2 * (predictableQuadVar f ℱ μ (j + 1) ω - predictableQuadVar f ℱ μ j ω) =
      predictableQuadVar f ℱ μ (β ω) ω - predictableQuadVar f ℱ μ (α ω) ω := fun ω => by
    rw [← sum_range_ite_and_mul (g := fun j => predictableQuadVar f ℱ μ j ω) (hαβ ω) (hN ω)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hHdef]
    split_ifs <;> simp
  refine le_trans (measure_mono fun ω hω => ?_) (h.trans_eq (by simp_rw [hA]))
  exact ⟨N, le_rfl, by rw [hX]; exact hω⟩

end LenglartMartingale

end EmpiricalProcess
