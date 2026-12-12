/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodStoppingTimes
import EmpiricalProcess.Weak.SkorokhodRandomTimes
import EmpiricalProcess.Weak.SkorokhodWeakConvergence

/-!
# Tightness in `D[a, b]` through oscillation times

van der Vaart and Wellner (2023), §1.14.1, pp. 87–91: the forward and backward `ε`-oscillation
times of a cadlag path, and the sufficient criterion for asymptotic tightness stated on p. 88 and
proved in the first and last steps of the proof of Theorem 1.14.8.

## Main declarations

* `forwardOscillationTime`, `backwardOscillationTime`: the times
  `τᵢ = inf{t ≥ τᵢ₋₁ : d(x(t), x(τᵢ₋₁)) > ε}` (infimum of the empty set `b`) and
  `σᵢ = sup{t ≤ τᵢ : d(x(t), x(τᵢ)) ≥ ε}` (supremum of the empty set `a`) of p. 87, for a path
  `x : ℝ → E` and times in `[a, b]`.
* `dist_forwardOscillationTime_le`, `dist_backwardOscillationTime_le`,
  `le_dist_forwardOscillationTime_succ`, `forwardOscillationTime_le_backwardOscillationTime_succ`:
  their properties used on pp. 88–89; `exists_forwardOscillationTime_succ_eq`: only finitely many
  of them lie before `b`.
* `skorokhodModulus_half_le_of_oscillationTimes`: the deterministic step of the proof of
  Theorem 1.14.8 (pp. 88–89) for the oscillation times of a cadlag path:
  `minᵢ (τᵢ − σᵢ₋₁) > 2δ` over `τᵢ < b` gives `w'(z, δ/2) ≤ 6ε + d(z(b − δ), z(b−))`.
  `exists_pos_skorokhodModulus_half_le`: such a `δ` exists for every cadlag path.
* `measure_lt_le_two_mul_iSup_spacing'`: **Lemma 1.14.10** (p. 92) for arbitrary, possibly
  nonmeasurable random variables and events, with outer measures.
* `tendsto_measure_exists_spacing_lt`: the last step of the proof of Theorem 1.14.8 (p. 91): the
  convergence `supᵢ P*(τ_{n,i} − σ_{n,i−1} < δₙ, τ_{n,i} < b) → 0` for every `δₙ ↓ 0` implies
  `P*(min_{i : τ_{n,i} < b} (τ_{n,i} − σ_{n,i−1}) < δₙ) → 0`, for abstract random times.
* `asymptoticallyTight_skorokhodSpace_of_min_oscillationTimes`: the first step of the proof of
  Theorem 1.14.8 (p. 89), combined with Theorem 1.14.5.
* `asymptoticallyTight_skorokhodSpace_of_oscillationTimes`: the sufficiency part of the
  criterion stated on p. 88: a sequence of arbitrary maps into `D[a, b]` with asymptotically
  tight marginals on a dense set containing `b`, with `Xₙ(b − δₙ) − Xₙ(b−) → 0` in outer
  probability and `supᵢ P*(τ_{n,i} − σ_{n,i−1} < δₙ, τ_{n,i} < b) → 0` for every `δₙ ↓ 0` and
  `ε > 0`, is asymptotically tight.
* `exists_forall_ge_lt_of_tendsto_antitone`: a condition "for every `δₙ ↓ 0`" gives a fixed
  `δ` (the diagonal argument behind such conditions).
* Non-vacuity: a constant sequence of cadlag paths satisfies the hypotheses of the criterion.

## Conventions and deviations

* The time set is `[a, b]` (the book: `[0, 1]`) and the values lie in a metric space (the book:
  `ℝ`); a path `z` on `[a, b]` is evaluated at real times through `Set.IccExtend` (the
  projection onto `[a, b]`). In particular `Xₙ(b − δₙ)` is `Xₙ(a)` if `δₙ > b − a`.
* The book's indices are shifted: the book's `τᵢ − σᵢ₋₁`, `i ≥ 1`, is `τ (i + 1) − σ i`, and
  the book's `k = max{i : τᵢ < 1}` is the index `k` with `τ k < b = τ (k + 1)`. The book's event
  `min_{i : τᵢ < 1} (τᵢ − σᵢ₋₁) < δ` is `∃ i, τ (i + 1) < b ∧ τ (i + 1) − σ i < δ`.
* The constant `6ε` replaces the book's `8ε` in the bound on `w'`, because the library's
  modulus is one-sided (`skorokhodModulus_half_le_of_forward_backward`).
* The maps `Xₙ` are arbitrary (the book: Borel measurable), all probabilities are outer
  probabilities (measures of possibly nonmeasurable sets), and the measures need not be
  probability measures. The book applies Lemma 1.14.10 to measurable random variables; here it is
  proved for arbitrary ones through measurable hulls, so no measurability of the oscillation times
  is needed.
* Conditions "for every `δₙ ↓ 0`" are taken for positive, nonincreasing sequences with limit
  `0`, as in the book. The conclusion of `tendsto_measure_exists_spacing_lt` holds for every
  sequence `δₙ → 0`.

## Related files

The derivation of the oscillation-time condition from conditions (ii) and (iii) of
Theorem 1.14.8 (pp. 89–91), through the natural filtrations of the `Xₙ`, the optional times
`τ_{n,i}` and `τ_{n,i−1} + Δ_{n,i}`, their discretizations `ρ_m` into finitely discrete
`Xₙ`-stopping times and the application of Lemma 1.14.9, together with Theorem 1.14.8 itself,
are in `EmpiricalProcess.Weak.SkorokhodAldous`; Lemma 1.14.9 itself is in
`EmpiricalProcess.Weak.SkorokhodRandomTimes`. Here condition (i) of Theorem 1.14.8 and the second
half of (ii) are hypotheses of `asymptoticallyTight_skorokhodSpace_of_oscillationTimes`, while
the first half of (ii) and condition (iii) are replaced by the oscillation-time condition they
imply.
-/

namespace EmpiricalProcess

open Filter Topology Set Function MeasureTheory
open scoped ENNReal

/-! ### Oscillation times of a path -/

section OscillationTimes

variable {E : Type*} [PseudoMetricSpace E]

/-- The first time `t ∈ [s, b]` at which a path `x` leaves the closed `ε`-ball around `x(s)`:
`inf{t ∈ [s, b] : d(x(t), x(s)) > ε}`, with infimum `b` if there is no such time (p. 87). -/
noncomputable def forwardOscillationExit (x : ℝ → E) (b ε s : ℝ) : ℝ :=
  sInf (insert b {t | s ≤ t ∧ t ≤ b ∧ ε < dist (x t) (x s)})

/-- **The forward oscillation times** `τ₀ = a`,
`τᵢ = inf{t ∈ [τᵢ₋₁, b] : d(x(t), x(τᵢ₋₁)) > ε}` (infimum `b` over the empty set) of a path
`x` (p. 87; the book: `[0, 1]`, real values, `|·|`). -/
noncomputable def forwardOscillationTime (x : ℝ → E) (a b ε : ℝ) : ℕ → ℝ
  | 0 => a
  | i + 1 => forwardOscillationExit x b ε (forwardOscillationTime x a b ε i)

/-- **The backward oscillation times** `σᵢ = sup{t ∈ [a, τᵢ] : d(x(t), x(τᵢ)) ≥ ε}`
(supremum `a` over the empty set) of a path `x` (p. 87). Here `σ₀ = a`, as in the book. -/
noncomputable def backwardOscillationTime (x : ℝ → E) (a b ε : ℝ) (i : ℕ) : ℝ :=
  sSup (insert a {t | a ≤ t ∧ t ≤ forwardOscillationTime x a b ε i ∧
    ε ≤ dist (x t) (x (forwardOscillationTime x a b ε i))})

variable {x : ℝ → E} {a b ε s : ℝ}

private theorem bddBelow_exitSet (hsb : s ≤ b) :
    BddBelow (insert b {t | s ≤ t ∧ t ≤ b ∧ ε < dist (x t) (x s)}) :=
  ⟨s, by rintro t (rfl | ht); exacts [hsb, ht.1]⟩

theorem le_forwardOscillationExit (hsb : s ≤ b) : s ≤ forwardOscillationExit x b ε s :=
  le_csInf (insert_nonempty _ _) (by rintro t (rfl | ht); exacts [hsb, ht.1])

theorem forwardOscillationExit_le (hsb : s ≤ b) : forwardOscillationExit x b ε s ≤ b :=
  csInf_le (bddBelow_exitSet hsb) (mem_insert _ _)

/-- Before its exit time the path stays in the closed `ε`-ball around `x(s)`. -/
theorem dist_le_of_lt_forwardOscillationExit (hsb : s ≤ b) {t : ℝ} (hst : s ≤ t)
    (ht : t < forwardOscillationExit x b ε s) : dist (x t) (x s) ≤ ε := by
  have hn := notMem_of_lt_csInf ht (bddBelow_exitSet hsb)
  by_contra h
  exact hn (mem_insert_of_mem _ ⟨hst, ht.le.trans (forwardOscillationExit_le hsb), not_le.1 h⟩)

/-- At an exit time before `b` at which the path is right-continuous, the path is at distance
at least `ε` from `x(s)`. -/
theorem le_dist_forwardOscillationExit (hsb : s ≤ b)
    (hc : ContinuousWithinAt x (Ioi (forwardOscillationExit x b ε s))
      (forwardOscillationExit x b ε s))
    (he : forwardOscillationExit x b ε s < b) :
    ε ≤ dist (x (forwardOscillationExit x b ε s)) (x s) := by
  set e := forwardOscillationExit x b ε s with he_def
  have hglb : IsGLB (insert b {t | s ≤ t ∧ t ≤ b ∧ ε < dist (x t) (x s)}) e :=
    isGLB_csInf (insert_nonempty _ _) (bddBelow_exitSet hsb)
  have hev : ∀ᶠ u in 𝓝[≥] e, u < b := eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds he)
  have hfreq : ∃ᶠ u in 𝓝[≥] e, dist (x u) (x s) ∈ Ici ε := by
    refine ((hglb.frequently_mem (insert_nonempty _ _)).and_eventually hev).mono ?_
    rintro u ⟨hu | hu, hub⟩
    · exact absurd (hu ▸ hub) (lt_irrefl _)
    · exact hu.2.2.le
  exact isClosed_Ici.mem_of_frequently_of_tendsto hfreq
    ((continuousWithinAt_Ioi_iff_Ici.1 hc).tendsto.dist tendsto_const_nhds)

@[simp] theorem forwardOscillationTime_zero : forwardOscillationTime x a b ε 0 = a := rfl

theorem forwardOscillationTime_succ (i : ℕ) :
    forwardOscillationTime x a b ε (i + 1) =
      forwardOscillationExit x b ε (forwardOscillationTime x a b ε i) := rfl

theorem forwardOscillationTime_mem_Icc (hab : a ≤ b) (i : ℕ) :
    forwardOscillationTime x a b ε i ∈ Icc a b := by
  induction i with
  | zero => exact ⟨le_rfl, hab⟩
  | succ i ih =>
    exact ⟨ih.1.trans (le_forwardOscillationExit ih.2), forwardOscillationExit_le ih.2⟩

theorem forwardOscillationTime_le_succ (hab : a ≤ b) (i : ℕ) :
    forwardOscillationTime x a b ε i ≤ forwardOscillationTime x a b ε (i + 1) :=
  le_forwardOscillationExit (forwardOscillationTime_mem_Icc hab i).2

theorem monotone_forwardOscillationTime (hab : a ≤ b) :
    Monotone (forwardOscillationTime x a b ε) :=
  monotone_nat_of_le_succ (forwardOscillationTime_le_succ hab)

/-- Between consecutive forward times the path stays within `ε` of its value at the earlier
one (p. 89). -/
theorem dist_forwardOscillationTime_le (hab : a ≤ b) {i : ℕ} {t : ℝ}
    (h1 : forwardOscillationTime x a b ε i ≤ t) (h2 : t < forwardOscillationTime x a b ε (i + 1)) :
    dist (x t) (x (forwardOscillationTime x a b ε i)) ≤ ε :=
  dist_le_of_lt_forwardOscillationExit (forwardOscillationTime_mem_Icc hab i).2 h1 h2

/-- A forward time before `b` is at distance at least `ε` from the preceding one, for a path
that is right-continuous on `[a, b)` (p. 88). -/
theorem le_dist_forwardOscillationTime_succ (hab : a ≤ b)
    (hx : ∀ t ∈ Ico a b, ContinuousWithinAt x (Ioi t) t) {i : ℕ}
    (h : forwardOscillationTime x a b ε (i + 1) < b) :
    ε ≤ dist (x (forwardOscillationTime x a b ε (i + 1))) (x (forwardOscillationTime x a b ε i)) :=
  le_dist_forwardOscillationExit (forwardOscillationTime_mem_Icc hab i).2
    (hx _ ⟨(forwardOscillationTime_mem_Icc (ε := ε) hab (i + 1)).1, h⟩) h

theorem forwardOscillationTime_lt_succ (hab : a ≤ b)
    (hx : ∀ t ∈ Ico a b, ContinuousWithinAt x (Ioi t) t) (hε : 0 < ε) {i : ℕ}
    (h : forwardOscillationTime x a b ε (i + 1) < b) :
    forwardOscillationTime x a b ε i < forwardOscillationTime x a b ε (i + 1) := by
  refine lt_of_le_of_ne (forwardOscillationTime_le_succ hab i) fun heq => ?_
  have := le_dist_forwardOscillationTime_succ hab hx h
  rw [← heq, dist_self] at this
  exact absurd hε (not_lt.2 this)

private theorem bddAbove_backwardSet (hab : a ≤ b) (i : ℕ) :
    BddAbove (insert a {t | a ≤ t ∧ t ≤ forwardOscillationTime x a b ε i ∧
      ε ≤ dist (x t) (x (forwardOscillationTime x a b ε i))}) :=
  ⟨forwardOscillationTime x a b ε i, by
    rintro t (rfl | ht); exacts [(forwardOscillationTime_mem_Icc hab i).1, ht.2.1]⟩

theorem le_backwardOscillationTime (hab : a ≤ b) (i : ℕ) : a ≤ backwardOscillationTime x a b ε i :=
  le_csSup (bddAbove_backwardSet hab i) (mem_insert _ _)

theorem backwardOscillationTime_le (hab : a ≤ b) (i : ℕ) :
    backwardOscillationTime x a b ε i ≤ forwardOscillationTime x a b ε i :=
  csSup_le (insert_nonempty _ _) (by
    rintro t (rfl | ht); exacts [(forwardOscillationTime_mem_Icc hab i).1, ht.2.1])

theorem backwardOscillationTime_zero (hab : a ≤ b) : backwardOscillationTime x a b ε 0 = a :=
  le_antisymm (backwardOscillationTime_le hab 0) (le_backwardOscillationTime hab 0)

/-- After the backward time the path stays strictly within `ε` of its value at the forward
time (p. 89). -/
theorem dist_lt_of_backwardOscillationTime_lt (hab : a ≤ b) {i : ℕ} {t : ℝ}
    (h1 : backwardOscillationTime x a b ε i < t) (h2 : t ≤ forwardOscillationTime x a b ε i) :
    dist (x t) (x (forwardOscillationTime x a b ε i)) < ε := by
  have hn := notMem_of_csSup_lt h1 (bddAbove_backwardSet hab i)
  by_contra h
  exact hn (mem_insert_of_mem _ ⟨(le_backwardOscillationTime hab i).trans h1.le, h2, not_lt.1 h⟩)

/-- At the backward time itself the path is within `ε` of its value at the forward time, by
right-continuity (p. 89). -/
theorem dist_backwardOscillationTime_le (hab : a ≤ b)
    (hx : ∀ t ∈ Ico a b, ContinuousWithinAt x (Ioi t) t) (hε : 0 ≤ ε) (i : ℕ) :
    dist (x (backwardOscillationTime x a b ε i)) (x (forwardOscillationTime x a b ε i)) ≤ ε := by
  rcases eq_or_lt_of_le (backwardOscillationTime_le (x := x) (ε := ε) hab i) with h | h
  · rw [h, dist_self]; exact hε
  · have hmem : backwardOscillationTime x a b ε i ∈ Ico a b :=
      ⟨le_backwardOscillationTime hab i, h.trans_le (forwardOscillationTime_mem_Icc hab i).2⟩
    refine le_of_tendsto ((hx _ hmem).tendsto.dist tendsto_const_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT h] with u hu
    exact (dist_lt_of_backwardOscillationTime_lt hab hu.1 hu.2.le).le

/-- Between the backward and the forward time the path is within `ε` of its value at the
forward time. -/
theorem dist_le_of_backwardOscillationTime_le (hab : a ≤ b)
    (hx : ∀ t ∈ Ico a b, ContinuousWithinAt x (Ioi t) t) (hε : 0 ≤ ε) {i : ℕ} {t : ℝ}
    (h1 : backwardOscillationTime x a b ε i ≤ t) (h2 : t ≤ forwardOscillationTime x a b ε i) :
    dist (x t) (x (forwardOscillationTime x a b ε i)) ≤ ε := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h]; exact dist_backwardOscillationTime_le hab hx hε i
  · exact (dist_lt_of_backwardOscillationTime_lt hab h h2).le

/-- `τᵢ ≤ σᵢ₊₁` when `τᵢ₊₁ < b` (p. 89). -/
theorem forwardOscillationTime_le_backwardOscillationTime_succ (hab : a ≤ b)
    (hx : ∀ t ∈ Ico a b, ContinuousWithinAt x (Ioi t) t) {i : ℕ}
    (h : forwardOscillationTime x a b ε (i + 1) < b) :
    forwardOscillationTime x a b ε i ≤ backwardOscillationTime x a b ε (i + 1) :=
  le_csSup (bddAbove_backwardSet hab (i + 1)) (mem_insert_of_mem _
    ⟨(forwardOscillationTime_mem_Icc hab i).1, forwardOscillationTime_le_succ hab i, by
      rw [dist_comm]; exact le_dist_forwardOscillationTime_succ hab hx h⟩)

/-- **Only finitely many forward times lie before `b`** (p. 89), for `ε > 0` and a path that
is right-continuous on `[a, b)` and has left limits on `(a, b]`: the times before `b` increase
strictly with jumps of size at least `ε` of the path, so they cannot accumulate. -/
theorem exists_forwardOscillationTime_succ_eq (hab : a < b)
    (hx : ∀ t ∈ Ico a b, ContinuousWithinAt x (Ioi t) t)
    (hxl : ∀ t ∈ Ioc a b, ∃ L, Tendsto x (𝓝[<] t) (𝓝 L)) (hε : 0 < ε) :
    ∃ i, forwardOscillationTime x a b ε (i + 1) = b := by
  set τ := forwardOscillationTime x a b ε with hτ
  by_contra hne
  push Not at hne
  have hlt : ∀ i, τ (i + 1) < b := fun i =>
    lt_of_le_of_ne (forwardOscillationTime_mem_Icc hab.le _).2 (hne i)
  have hsm : ∀ i, τ i < τ (i + 1) := fun i => forwardOscillationTime_lt_succ hab.le hx hε (hlt i)
  have hbdd : BddAbove (range τ) :=
    ⟨b, by rintro _ ⟨i, rfl⟩; exact (forwardOscillationTime_mem_Icc hab.le i).2⟩
  have hτL := tendsto_atTop_ciSup (monotone_forwardOscillationTime hab.le) hbdd
  have hltL : ∀ i, τ i < ⨆ j, τ j := fun i => (hsm i).trans_le (le_ciSup hbdd (i + 1))
  obtain ⟨ℓ, hℓ⟩ := hxl (⨆ j, τ j)
    ⟨hltL 0, ciSup_le fun i => (forwardOscillationTime_mem_Icc hab.le i).2⟩
  have h1 : Tendsto (fun i => x (τ i)) atTop (𝓝 ℓ) :=
    hℓ.comp (tendsto_nhdsWithin_iff.2 ⟨hτL, Eventually.of_forall hltL⟩)
  have h3 := (h1.comp (tendsto_add_atTop_nat 1)).dist h1
  rw [dist_self] at h3
  obtain ⟨i, hi⟩ := (h3.eventually (gt_mem_nhds hε)).exists
  exact absurd (le_dist_forwardOscillationTime_succ hab.le hx (hlt i)) (not_le.2 hi)

end OscillationTimes

/-! ### Paths on `[a, b]` -/

section Paths

variable {a b : ℝ} {E : Type*} [PseudoMetricSpace E]

/-- A right-continuous path on `[a, b]`, extended to `ℝ` through the projection onto `[a, b]`,
is right-continuous everywhere. -/
theorem continuousWithinAt_Ioi_IccExtend (hab : a ≤ b) {z : Icc a b → E}
    (hz : IsRightContinuous z) (t : ℝ) : ContinuousWithinAt (IccExtend hab z) (Ioi t) t := by
  have h1 : ContinuousWithinAt z (Ici (projIcc a b hab t)) (projIcc a b hab t) :=
    continuousWithinAt_Ioi_iff_Ici.1 (hz _)
  have h2 : ContinuousWithinAt (IccExtend hab z) (Ici t) t :=
    h1.comp continuous_projIcc.continuousWithinAt fun u hu => monotone_projIcc hab hu
  exact h2.mono Ioi_subset_Ici_self

/-- The projection onto `[a, b]` maps left neighbourhoods of `t ∈ (a, b]` to left
neighbourhoods. -/
theorem tendsto_projIcc_nhdsLT (hab : a ≤ b) {t : ℝ} (ht : t ∈ Ioc a b) :
    Tendsto (projIcc a b hab) (𝓝[<] t) (𝓝[<] (⟨t, Ioc_subset_Icc_self ht⟩ : Icc a b)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (continuous_projIcc (a := a) (b := b) (h := hab)).tendsto t
    rw [projIcc_of_mem hab (Ioc_subset_Icc_self ht)] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT ht.1] with u hu
    rw [mem_Iio, projIcc_of_mem hab ⟨hu.1.le, hu.2.le.trans ht.2⟩]
    exact Subtype.mk_lt_mk.2 hu.2

/-- The extension of a cadlag path on `[a, b]` converges to the left limit from the left. -/
theorem IsCadlag.tendsto_IccExtend_nhdsLT (hab : a ≤ b) {z : Icc a b → E} (hz : IsCadlag z)
    {t : ℝ} (ht : t ∈ Ioc a b) :
    Tendsto (IccExtend hab z) (𝓝[<] t) (𝓝 (leftLim z ⟨t, Ioc_subset_Icc_self ht⟩)) :=
  (hz.tendsto_nhdsLT_leftLim _).comp (tendsto_projIcc_nhdsLT hab ht)

/-- **The deterministic step of the proof of Theorem 1.14.8** (pp. 88–89) for the oscillation
times `τᵢ`, `σᵢ` of a cadlag path `z` on `[a, b]` at level `ε > 0`: if every gap
`τᵢ₊₁ − σᵢ` with `τᵢ₊₁ < b` exceeds `2δ`, where `0 < δ < b − a`, then
`w'(z, δ/2) ≤ 6ε + d(z(b − δ), z(b−))`. Deviation: `6ε` instead of the book's `8ε`, because of
the library's one-sided modulus; values in a pseudometric space and `[a, b]` instead of `ℝ`
and `[0, 1]`. -/
theorem skorokhodModulus_half_le_of_oscillationTimes (hab : a < b) {z : Icc a b → E}
    (hz : IsCadlag z) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδb : δ < b - a)
    (hgap : ∀ i, forwardOscillationTime (IccExtend hab.le z) a b ε (i + 1) < b →
      2 * δ < forwardOscillationTime (IccExtend hab.le z) a b ε (i + 1) -
        backwardOscillationTime (IccExtend hab.le z) a b ε i) :
    skorokhodModulus z (δ / 2) ≤ ENNReal.ofReal (6 * ε +
      dist (z (projIcc a b hab.le (b - δ))) (leftLim z ⟨b, right_mem_Icc.2 hab.le⟩)) := by
  classical
  set x := IccExtend hab.le z with hxdef
  have hx : ∀ t ∈ Ico a b, ContinuousWithinAt x (Ioi t) t := fun t _ =>
    continuousWithinAt_Ioi_IccExtend hab.le hz.isRightContinuous t
  have hxl : ∀ t ∈ Ioc a b, ∃ L, Tendsto x (𝓝[<] t) (𝓝 L) := fun t ht =>
    ⟨_, IsCadlag.tendsto_IccExtend_nhdsLT hab.le hz ht⟩
  set τ := forwardOscillationTime x a b ε with hτ
  set σ := backwardOscillationTime x a b ε with hσ
  have hF := exists_forwardOscillationTime_succ_eq hab hx hxl hε
  have hk1 : τ (Nat.find hF + 1) = b := Nat.find_spec hF
  have hlt : ∀ i < Nat.find hF, τ (i + 1) < b := fun i hi =>
    lt_of_le_of_ne (forwardOscillationTime_mem_Icc hab.le _).2 (Nat.find_min hF hi)
  have hτk : τ (Nat.find hF) < b := by
    by_cases hk0 : Nat.find hF = 0
    · rw [hk0]; exact hab
    · have := hlt (Nat.find hF - 1) (by omega)
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at this
  have hval : ∀ t : Icc a b, x t = z t := fun t => IccExtend_val hab.le z t
  refine skorokhodModulus_half_le_of_forward_backward hab hδ hδb (k := Nat.find hF) (τ := τ)
    (σ := σ) rfl (backwardOscillationTime_zero hab.le) hτk hk1
    (fun i _ => backwardOscillationTime_le hab.le i)
    (fun i hi => forwardOscillationTime_le_backwardOscillationTime_succ hab.le hx (hlt i hi))
    (fun i hi => hgap i (hlt i hi)) (fun i _ t h1 h2 => ?_) (fun i _ t h1 h2 => ?_)
    (IsCadlag.tendsto_IccExtend_nhdsLT hab.le hz ⟨hab, le_rfl⟩)
  · have h := dist_forwardOscillationTime_le (x := x) (ε := ε) hab.le h1 h2
    rw [hval t] at h
    exact h
  · have h := dist_le_of_backwardOscillationTime_le (x := x) hab.le hx hε.le h1 h2
    rw [hval t] at h
    exact h

/-- For a cadlag path and `ε > 0`, all gaps `τᵢ₊₁ − σᵢ` with `τᵢ₊₁ < b` are positive, and
there are finitely many of them; hence some `δ > 0` is below half of each. -/
theorem exists_pos_forall_oscillationTime_gap (hab : a < b) {z : Icc a b → E}
    (hz : IsCadlag z) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ i, forwardOscillationTime (IccExtend hab.le z) a b ε (i + 1) < b →
      2 * δ < forwardOscillationTime (IccExtend hab.le z) a b ε (i + 1) -
        backwardOscillationTime (IccExtend hab.le z) a b ε i := by
  classical
  set x := IccExtend hab.le z with hxdef
  have hx : ∀ t ∈ Ico a b, ContinuousWithinAt x (Ioi t) t := fun t _ =>
    continuousWithinAt_Ioi_IccExtend hab.le hz.isRightContinuous t
  have hxl : ∀ t ∈ Ioc a b, ∃ L, Tendsto x (𝓝[<] t) (𝓝 L) := fun t ht =>
    ⟨_, IsCadlag.tendsto_IccExtend_nhdsLT hab.le hz ht⟩
  set τ := forwardOscillationTime x a b ε with hτ
  set σ := backwardOscillationTime x a b ε with hσ
  obtain ⟨k, hk⟩ := exists_forwardOscillationTime_succ_eq hab hx hxl hε
  have hpos : ∀ i, τ (i + 1) < b → 0 < τ (i + 1) - σ i := fun i hi => by
    have h1 := forwardOscillationTime_lt_succ hab.le hx hε hi
    have h2 := backwardOscillationTime_le (x := x) (ε := ε) hab.le i
    linarith
  have hfin : ∀ m : ℕ, ∃ δ > 0, ∀ i < m, τ (i + 1) < b → 2 * δ < τ (i + 1) - σ i := by
    intro m
    induction m with
    | zero => exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨δ, hδ, h⟩ := ih
      by_cases hm : τ (m + 1) < b
      · refine ⟨min δ ((τ (m + 1) - σ m) / 3), lt_min hδ (by linarith [hpos m hm]),
          fun i hi hib => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · linarith [h i hi hib, min_le_left δ ((τ (m + 1) - σ m) / 3)]
        · linarith [hpos i hib, min_le_right δ ((τ (i + 1) - σ i) / 3)]
      · refine ⟨δ, hδ, fun i hi hib => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h i hi hib
        · exact absurd hib hm
  obtain ⟨δ, hδ, h⟩ := hfin (k + 1)
  refine ⟨δ, hδ, fun i hib => h i ?_ hib⟩
  by_contra hik
  have : τ (k + 1) ≤ τ (i + 1) := monotone_forwardOscillationTime hab.le (by omega)
  have hb : b ≤ τ (i + 1) := calc b = τ (k + 1) := hk.symm
    _ ≤ τ (i + 1) := this
  exact absurd hib (not_lt.2 hb)

/-- **Non-vacuity of `skorokhodModulus_half_le_of_oscillationTimes`**: for every cadlag path
`z` on `[a, b]` and `ε > 0` there is `δ ∈ (0, b − a)` satisfying its hypotheses, so
`w'(z, δ/2) ≤ 6ε + d(z(b − δ), z(b−))`. -/
theorem exists_pos_skorokhodModulus_half_le (hab : a < b) {z : Icc a b → E} (hz : IsCadlag z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < b - a ∧ skorokhodModulus z (δ / 2) ≤ ENNReal.ofReal (6 * ε +
      dist (z (projIcc a b hab.le (b - δ))) (leftLim z ⟨b, right_mem_Icc.2 hab.le⟩)) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_oscillationTime_gap hab hz hε
  set δ' := min δ ((b - a) / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by linarith)
  have hδ'b : δ' < b - a := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨δ', hδ'0, hδ'b, skorokhodModulus_half_le_of_oscillationTimes hab hz hε hδ'0 hδ'b
    fun i hi => ?_⟩
  linarith [h i hi, min_le_left δ ((b - a) / 2)]

end Paths

/-! ### Lemma 1.14.10 for arbitrary random variables -/

section OuterSpacing

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- **A counting form of Markov's inequality for outer measures**: if every point of `C` lies
in at least `r` of the sets `D₀, …, D_{k−1}`, then `r μ(C) ≤ ∑ⱼ μ(Dⱼ)`. No set needs to be
measurable: the `Dⱼ` are replaced by measurable hulls of the same measure. -/
theorem ofReal_mul_measure_le_sum_of_le_card {C : Set Ω} {D : ℕ → Set Ω}
    [∀ j (ω : Ω), Decidable (ω ∈ D j)] {k : ℕ} {r : ℝ}
    (h : ∀ ω ∈ C, r ≤ (((Finset.range k).filter fun j => ω ∈ D j).card : ℝ)) :
    ENNReal.ofReal r * μ C ≤ ∑ j ∈ Finset.range k, μ (D j) := by
  classical
  set B : ℕ → Set Ω := fun j => toMeasurable μ (D j) with hB
  set f : Ω → ℝ≥0∞ := fun ω => ∑ j ∈ Finset.range k, (B j).indicator 1 ω with hf
  have hfm : Measurable f :=
    Finset.measurable_sum _ fun j _ => measurable_one.indicator (measurableSet_toMeasurable μ _)
  have hC : C ⊆ {ω | ENNReal.ofReal r ≤ f ω} := by
    intro ω hω
    have hcard : ((((Finset.range k).filter fun j => ω ∈ D j).card : ℕ) : ℝ≥0∞) ≤ f ω := by
      rw [← Finset.sum_boole]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : ω ∈ D j
      · simp only [hj, ↓reduceIte]
        rw [indicator_of_mem (show ω ∈ B j from subset_toMeasurable μ (D j) hj)]
        rfl
      · simp only [hj, ↓reduceIte]; exact zero_le
    calc ENNReal.ofReal r
        ≤ ENNReal.ofReal ((((Finset.range k).filter fun j => ω ∈ D j).card : ℕ) : ℝ) :=
          ENNReal.ofReal_le_ofReal (h ω hω)
      _ = _ := ENNReal.ofReal_natCast _
      _ ≤ f ω := hcard
  calc ENNReal.ofReal r * μ C ≤ ENNReal.ofReal r * μ {ω | ENNReal.ofReal r ≤ f ω} := by
        gcongr
    _ ≤ ∫⁻ ω, f ω ∂μ := mul_meas_ge_le_lintegral₀ hfm.aemeasurable _
    _ = ∑ j ∈ Finset.range k, μ (B j) := by
        rw [hf, lintegral_finsetSum _ fun j _ =>
          measurable_one.indicator (measurableSet_toMeasurable μ _)]
        exact Finset.sum_congr rfl fun j _ =>
          lintegral_indicator_one (measurableSet_toMeasurable μ _)
    _ = ∑ j ∈ Finset.range k, μ (D j) := by simp only [hB, measure_toMeasurable]

/-- **Lemma 1.14.10** (p. 92) for arbitrary random variables and events: if `S₀ ≥ 0`, `S` is
nondecreasing, `δ ≥ 0` and `kδ ≥ 2T`, then
`P*(S_k < T, A) ≤ 2 max_{i<k} P*(S_{i+1} − S_i < δ, S_k < T, A)`, with outer measures. The
book's statement is the case `T = 1` for measurable `Sᵢ` and `A` with `0 = S₀ < S₁ < ⋯`
(`measure_lt_le_two_mul_iSup_spacing` is the measurable form). The book's proof integrates the
counting inequality; here the integration is replaced by
`ofReal_mul_measure_le_sum_of_le_card`. -/
theorem measure_lt_le_two_mul_iSup_spacing' {S : ℕ → Ω → ℝ} (hS0 : ∀ ω, 0 ≤ S 0 ω)
    (hmono : ∀ i ω, S i ω ≤ S (i + 1) ω) (A : Set Ω) {k : ℕ} {δ T : ℝ} (hδ : 0 ≤ δ)
    (hkδ : 2 * T ≤ k * δ) :
    μ ({ω | S k ω < T} ∩ A) ≤
      2 * ⨆ i ∈ Finset.range k, μ ({ω | S (i + 1) ω - S i ω < δ} ∩ ({ω | S k ω < T} ∩ A)) := by
  classical
  set C := {ω | S k ω < T} ∩ A with hC
  set D : ℕ → Set Ω := fun i => {ω | S (i + 1) ω - S i ω < δ} ∩ C with hD
  set M := ⨆ i ∈ Finset.range k, μ (D i) with hM
  rcases le_or_gt T 0 with hT | hT
  · have hS : ∀ ω, S 0 ω ≤ S k ω := fun ω =>
      monotone_nat_of_le_succ (fun i => hmono i ω) (Nat.zero_le k)
    have : C = ∅ := by
      ext ω; simp only [hC, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h; linarith [hS0 ω, hS ω]
    rw [this, measure_empty]; exact zero_le
  have hkδ0 : 0 < (k : ℝ) * δ := by linarith
  have hδ0 : 0 < δ := by
    rcases eq_or_lt_of_le hδ with h | h
    · rw [← h, mul_zero] at hkδ0; exact absurd hkδ0 (lt_irrefl _)
    · exact h
  have hk0 : (0 : ℝ) < k := by
    by_contra h
    have : (k : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg k)
    rw [this, zero_mul] at hkδ0; exact lt_irrefl _ hkδ0
  -- every point of `C` lies in at least `k / 2` of the sets `D i`
  have hcount : ∀ ω ∈ C, (k : ℝ) / 2 ≤
      (((Finset.range k).filter fun j => ω ∈ D j).card : ℝ) := by
    intro ω hω
    have hfil : (Finset.range k).filter (fun j => ω ∈ D j) =
        (Finset.range k).filter fun j => S (j + 1) ω - S j ω < δ :=
      Finset.filter_congr fun j _ => ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩
    have hsum := mul_sub_le_sum_ite_spacing (hS0 ω) (fun i => hmono i ω) k δ
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hsum
    rw [hfil]
    have hSk : S k ω < T := hω.1
    by_contra hlt
    rw [not_le] at hlt
    have : ((((Finset.range k).filter fun j => S (j + 1) ω - S j ω < δ).card : ℕ) : ℝ) * δ <
        k / 2 * δ := mul_lt_mul_of_pos_right hlt hδ0
    linarith
  have hmain := ofReal_mul_measure_le_sum_of_le_card μ hcount
  have hsum : ∑ i ∈ Finset.range k, μ (D i) ≤ k * M := by
    have := Finset.sum_le_card_nsmul (Finset.range k) (fun i => μ (D i)) M
      fun i hi => le_iSup₂ (f := fun i (_ : i ∈ Finset.range k) => μ (D i)) i hi
    simpa [nsmul_eq_mul] using this
  set c : ℝ≥0∞ := ENNReal.ofReal ((k : ℝ) / 2) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hk2 : (k : ℝ≥0∞) * M = c * (2 * M) := by
    rw [← mul_assoc, hc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast]
    congr 2
    ring
  have h1 : c * μ C ≤ c * (2 * M) := (hmain.trans hsum).trans_eq hk2
  calc μ C = c⁻¹ * (c * μ C) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    _ ≤ c⁻¹ * (c * (2 * M)) := by gcongr
    _ = 2 * M := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

end OuterSpacing

/-! ### From a supremum over the gaps to their minimum -/

section MinSpacing

/-- The sum of the gaps `τⱼ₊₁ − σⱼ`, `j < k`, is at most twice the increase of the midpoints
`(σⱼ + τⱼ)/2` from `j = 0` to `j = k`, as long as `τⱼ ≤ σⱼ₊₁` for `j < k` (p. 91). -/
theorem sum_spacing_le_of_le {τ σ : ℕ → ℝ} {k : ℕ} (hτσ : ∀ j < k, τ j ≤ σ (j + 1)) :
    ∑ j ∈ Finset.range k, (τ (j + 1) - σ j) ≤ σ k + τ k - (σ 0 + τ 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun j hj => hτσ j (by omega)
    have h2 := hτσ k (Nat.lt_succ_self k)
    linarith

variable {a b : ℝ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- **The count of the times before `b`** (p. 91): for random times with `a ≤ σ₀`, `σ ≤ τ`,
`τ` nondecreasing, and `τᵢ ≤ σᵢ₊₁` whenever `τᵢ₊₁ < b`, if `k c ≥ 4(b − a)` and `c ≥ 0`, then
`P*(τ_k < b) ≤ 2 max_{j<k} P*(τⱼ₊₁ < b, τⱼ₊₁ − σⱼ < c)`. This is the book's bound
`P(kₙ > k) ≤ 2 max_{i ≤ k} P(sᵢ − sᵢ₋₁ < δ, kₙ > k)`, through Lemma 1.14.10 applied to the
partial sums of the gaps. -/
theorem measure_lt_le_two_mul_iSup_gap {τ σ : ℕ → Ω → ℝ} (hσ0 : ∀ ω, a ≤ σ 0 ω)
    (hστ : ∀ i ω, σ i ω ≤ τ i ω) (hτ : ∀ i ω, τ i ω ≤ τ (i + 1) ω)
    (hτσ : ∀ i ω, τ (i + 1) ω < b → τ i ω ≤ σ (i + 1) ω) {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hkc : 4 * (b - a) ≤ k * c) :
    μ {ω | τ k ω < b} ≤
      2 * ⨆ j ∈ Finset.range k, μ {ω | τ (j + 1) ω < b ∧ τ (j + 1) ω - σ j ω < c} := by
  set S : ℕ → Ω → ℝ := fun j ω => ∑ l ∈ Finset.range j, (τ (l + 1) ω - σ l ω) with hS
  have hS0 : ∀ ω, 0 ≤ S 0 ω := fun ω => by simp [hS]
  have hgap : ∀ i ω, S (i + 1) ω - S i ω = τ (i + 1) ω - σ i ω := fun i ω => by
    simp only [hS, Finset.sum_range_succ]; ring
  have hSm : ∀ i ω, S i ω ≤ S (i + 1) ω := fun i ω => by
    have := hgap i ω
    linarith [hστ i ω, hτ i ω]
  have hmono : ∀ ω, Monotone fun i => τ i ω := fun ω => monotone_nat_of_le_succ fun i => hτ i ω
  set A := {ω | τ k ω < b} with hA
  have hAS : {ω | S k ω < 2 * (b - a)} ∩ A = A := by
    refine inter_eq_right.2 fun ω hω => ?_
    have hlt : ∀ j < k, τ (j + 1) ω < b := fun j hj => (hmono ω (by omega : j + 1 ≤ k)).trans_lt hω
    have h1 := sum_spacing_le_of_le (τ := fun i => τ i ω) (σ := fun i => σ i ω) (k := k)
      fun j hj => hτσ j ω (hlt j hj)
    have h2 := hστ k ω
    have h3 := hστ 0 ω
    show S k ω < 2 * (b - a)
    simp only [hS]
    have h4 : τ k ω < b := hω
    linarith [hσ0 ω]
  have hL := measure_lt_le_two_mul_iSup_spacing' μ hS0 hSm A hc (T := 2 * (b - a)) (by linarith)
  rw [hAS] at hL
  refine hL.trans ?_
  gcongr with j hj
  rintro ω ⟨hω1, hω2⟩
  refine ⟨(hmono ω (by simp only [Finset.mem_range] at hj; omega : j + 1 ≤ k)).trans_lt hω2, ?_⟩
  rw [← hgap]; exact hω1

/-- **A fixed `δ` from a condition for all `δₙ ↓ 0`**: if `f n (δₙ) → 0` for every positive,
nonincreasing sequence `δₙ → 0`, then for every `η > 0` and `δ₀ > 0` there are `δ ∈ (0, δ₀]`
and `N` with `f n δ < η` for all `n ≥ N`. The proof is the diagonal argument: otherwise a
nonincreasing step sequence through `δ₀/(m + 1)` contradicts the hypothesis. -/
theorem exists_forall_ge_lt_of_tendsto_antitone {f : ℕ → ℝ → ℝ≥0∞}
    (h : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => f n (δ n)) atTop (𝓝 0))
    {η : ℝ≥0∞} (hη : 0 < η) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ ∈ Ioc 0 δ₀, ∃ N, ∀ n ≥ N, f n δ < η := by
  classical
  by_contra hcon
  push Not at hcon
  set d : ℕ → ℝ := fun m => δ₀ / ((m : ℝ) + 1) with hd
  have hdpos : ∀ m, 0 < d m := fun m => by positivity
  have hdle : ∀ m, d m ≤ δ₀ := fun m =>
    div_le_self hδ₀.le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hdanti : Antitone d := fun m m' hmm' => by
    have : (m : ℝ) ≤ m' := Nat.cast_le.2 hmm'
    exact div_le_div_of_nonneg_left hδ₀.le (by positivity) (by linarith)
  choose g hg using fun m N => hcon (d m) ⟨hdpos m, hdle m⟩ N
  obtain ⟨nn, hnn0, hnn_succ⟩ : ∃ nn : ℕ → ℕ, nn 0 = g 0 0 ∧
      ∀ m, nn (m + 1) = g (m + 1) (nn m + 1) :=
    ⟨fun m => Nat.rec (motive := fun _ => ℕ) (g 0 0) (fun m nm => g (m + 1) (nm + 1)) m, rfl,
      fun _ => rfl⟩
  have hnn_mono : StrictMono nn := strictMono_nat_of_lt_succ fun m => by
    rw [hnn_succ]; exact (Nat.lt_succ_self _).trans_le (hg (m + 1) (nn m + 1)).1
  have hnn_val : ∀ m, η ≤ f (nn m) (d m) := by
    intro m
    cases m with
    | zero => rw [hnn0]; exact (hg 0 0).2
    | succ m => rw [hnn_succ]; exact (hg (m + 1) (nn m + 1)).2
  set G : ℕ → ℕ := fun n => Nat.findGreatest (fun m => nn m ≤ n) n with hG
  set δs : ℕ → ℝ := fun n => d (G n) with hδs
  have hGmono : Monotone G := fun n n' hnn' =>
    Nat.findGreatest_mono (fun m hm => hm.trans hnn') hnn'
  have hGnn : ∀ m, G (nn m) = m := fun m => by
    refine Nat.findGreatest_eq_iff.2 ⟨hnn_mono.id_le m, fun _ => le_rfl, fun m' hm' _ => ?_⟩
    exact not_le.2 (hnn_mono hm')
  have hGge : ∀ M n, nn M ≤ n → M ≤ G n := fun M n hn =>
    Nat.le_findGreatest ((hnn_mono.id_le M).trans hn) hn
  have hδs_tend : Tendsto δs atTop (𝓝 0) := by
    have hd0 : Tendsto d atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ₀
      rw [mul_zero] at this
      refine this.congr fun m => ?_
      simp only [hd]; ring
    have hGt : Tendsto G atTop atTop :=
      tendsto_atTop_atTop.2 fun M => ⟨nn M, fun n hn => hGge M n hn⟩
    exact hd0.comp hGt
  have hlim := h δs (fun n => hdpos _) (hdanti.comp_monotone hGmono) hδs_tend
  have hev := (hlim.eventually (gt_mem_nhds hη))
  obtain ⟨m, hm⟩ := (hnn_mono.tendsto_atTop.eventually hev).exists
  have hm' : f (nn m) (d m) < η := by
    have := hm
    simp only [hδs, hGnn] at this
    exact this
  exact absurd (hnn_val m) (not_le.2 hm')

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {τ σ : ∀ n, ℕ → Ω n → ℝ}

/-- **The last step of the proof of Theorem 1.14.8** (p. 91), for abstract random times on
arbitrary measure spaces with outer probabilities: let `a ≤ σ_{n,0}`, `σ_{n,i} ≤ τ_{n,i}`,
`τ_{n,i}` nondecreasing in `i`, and `τ_{n,i} ≤ σ_{n,i+1}` whenever `τ_{n,i+1} < b`. If
`supᵢ P*(τ_{n,i+1} < b, τ_{n,i+1} − σ_{n,i} < δₙ) → 0` for every positive nonincreasing
`δₙ → 0`, then `P*(∃ i, τ_{n,i+1} < b, τ_{n,i+1} − σ_{n,i} < δₙ) → 0` for every `δₙ → 0`.
The book's version is for the oscillation times of `Xₙ`; the conclusion here holds for every
sequence `δₙ → 0`, not only nonincreasing positive ones. -/
theorem tendsto_measure_exists_spacing_lt (hab : a < b) (hσ0 : ∀ n ω, a ≤ σ n 0 ω)
    (hστ : ∀ n i ω, σ n i ω ≤ τ n i ω) (hτ : ∀ n i ω, τ n i ω ≤ τ n (i + 1) ω)
    (hτσ : ∀ n i ω, τ n (i + 1) ω < b → τ n i ω ≤ σ n (i + 1) ω)
    (h : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ i, μ n {ω | τ n (i + 1) ω < b ∧ τ n (i + 1) ω - σ n i ω < δ n})
        atTop (𝓝 0))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ∃ i, τ n (i + 1) ω < b ∧ τ n (i + 1) ω - σ n i ω < δ n})
      atTop (𝓝 0) := by
  set f : ℕ → ℝ → ℝ≥0∞ := fun n c =>
    ⨆ i, μ n {ω | τ n (i + 1) ω < b ∧ τ n (i + 1) ω - σ n i ω < c} with hf
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ∞ with htop | htop
    · exact ⟨1, one_pos, htop ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  obtain ⟨c, ⟨hc0, -⟩, N1, hN1⟩ := exists_forall_ge_lt_of_tendsto_antitone (f := f) h
    (η := ENNReal.ofReal (e / 4)) (ENNReal.ofReal_pos.2 (by linarith)) one_pos
  set k := ⌈4 * (b - a) / c⌉₊ with hk
  have hkc : 4 * (b - a) ≤ k * c := by
    have := Nat.le_ceil (4 * (b - a) / c)
    rw [← hk] at this
    rwa [div_le_iff₀ hc0] at this
  have hkpos : (0 : ℝ) < k := by
    by_contra h0
    have : (k : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg k)
    rw [this, zero_mul] at hkc
    linarith
  obtain ⟨c', ⟨hc'0, hc'c⟩, N2, hN2⟩ := exists_forall_ge_lt_of_tendsto_antitone (f := f) h
    (η := ENNReal.ofReal (e / (4 * k))) (ENNReal.ofReal_pos.2 (by positivity)) hc0
  filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2,
    hδ.eventually (gt_mem_nhds hc'0)] with n hn1 hn2 hn3
  have hsub : {ω | ∃ i, τ n (i + 1) ω < b ∧ τ n (i + 1) ω - σ n i ω < δ n} ⊆
      {ω | τ n k ω < b} ∪ ⋃ i ∈ Finset.range k,
        {ω | τ n (i + 1) ω < b ∧ τ n (i + 1) ω - σ n i ω < c'} := by
    rintro ω ⟨i, hi1, hi2⟩
    by_cases hik : i < k
    · exact Or.inr (mem_biUnion (Finset.mem_range.2 hik) ⟨hi1, hi2.trans hn3⟩)
    · exact Or.inl ((monotone_nat_of_le_succ (fun j => hτ n j ω) (by omega : k ≤ i + 1)).trans_lt
        hi1)
  have hA := measure_lt_le_two_mul_iSup_gap (μ n) (hσ0 n) (hστ n) (hτ n) (hτσ n) hc0.le hkc
  have hA' : μ n {ω | τ n k ω < b} ≤ 2 * ENNReal.ofReal (e / 4) :=
    hA.trans (by
      gcongr
      exact (iSup₂_le fun j _ => le_iSup (fun i =>
        μ n {ω | τ n (i + 1) ω < b ∧ τ n (i + 1) ω - σ n i ω < c}) j).trans (hN1 n hn1).le)
  have hB : ∑ i ∈ Finset.range k, μ n {ω | τ n (i + 1) ω < b ∧ τ n (i + 1) ω - σ n i ω < c'} ≤
      k * ENNReal.ofReal (e / (4 * k)) := by
    have := Finset.sum_le_card_nsmul (Finset.range k)
      (fun i => μ n {ω | τ n (i + 1) ω < b ∧ τ n (i + 1) ω - σ n i ω < c'})
      (ENNReal.ofReal (e / (4 * k))) fun i _ => (le_iSup (fun i =>
        μ n {ω | τ n (i + 1) ω < b ∧ τ n (i + 1) ω - σ n i ω < c'}) i).trans (hN2 n hn2).le
    simpa [nsmul_eq_mul] using this
  calc μ n {ω | ∃ i, τ n (i + 1) ω < b ∧ τ n (i + 1) ω - σ n i ω < δ n}
      ≤ μ n {ω | τ n k ω < b} + ∑ i ∈ Finset.range k,
          μ n {ω | τ n (i + 1) ω < b ∧ τ n (i + 1) ω - σ n i ω < c'} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    _ ≤ 2 * ENNReal.ofReal (e / 4) + k * ENNReal.ofReal (e / (4 * k)) := add_le_add hA' hB
    _ = ENNReal.ofReal (2 * (e / 4) + k * (e / (4 * k))) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (Nat.cast_nonneg k),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal e := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : (k : ℝ) * (e / (4 * k)) = e / 4 := by field_simp
        linarith
    _ ≤ ε := he

end MinSpacing

/-! ### Tightness through oscillation times -/

section Tightness

variable {a b : ℝ} {E : Type*} [MetricSpace E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → SkorokhodSpace (Icc a b) E}

/-- **The first step of the proof of Theorem 1.14.8** (p. 89), combined with
**Theorem 1.14.5**: a sequence of arbitrary maps `Xₙ` into `D[a, b]` is asymptotically tight if
`Xₙ(t)` is asymptotically tight for every `t` in a dense set containing `b`,
`Xₙ(b − δₙ) − Xₙ(b−) → 0` in outer probability, and
`P*(min_{i : τ_{n,i} < b} (τ_{n,i} − σ_{n,i−1}) < δₙ) → 0`, for every positive nonincreasing
`δₙ → 0` and every `ε > 0`, where `τ_{n,i}`, `σ_{n,i}` are the `ε`-oscillation times of the
path `Xₙ`. Deviations: values in a complete metric space and `[a, b]` (the book: `ℝ`,
`[0, 1]`); arbitrary maps with outer probabilities (the book: Borel measurable maps). -/
theorem asymptoticallyTight_skorokhodSpace_of_min_oscillationTimes [CompleteSpace E]
    (hab : a < b) {S : Set (Icc a b)} (hS : Dense S)
    (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S)
    (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
    (hend : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (projIcc a b hab.le (b - δ n)))
        (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩)}) atTop (𝓝 0))
    (hmin : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ i,
        forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) < b ∧
        forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) -
          backwardOscillationTime (IccExtend hab.le (X n ω)) a b ε i < δ n}) atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop := by
  refine asymptoticallyTight_skorokhodSpace_of_skorokhodModulus hab hS hbS hmarg
    fun ε η hε hη => ?_
  set ε' := ε / 12 with hε'
  have hε'0 : 0 < ε' := by positivity
  set M : ℕ → ℝ → ℝ≥0∞ := fun n c => μ n {ω | ∃ i,
    forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε' (i + 1) < b ∧
      forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε' (i + 1) -
        backwardOscillationTime (IccExtend hab.le (X n ω)) a b ε' i < c} with hM
  set R : ℕ → ℝ → ℝ≥0∞ := fun n δ => μ n {ω | ε / 2 < dist (X n ω (projIcc a b hab.le (b - δ)))
    (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩)} with hR
  obtain ⟨c, ⟨hc0, hcle⟩, N1, hN1⟩ := exists_forall_ge_lt_of_tendsto_antitone (f := M)
    (hmin ε' hε'0)
    (η := ENNReal.ofReal (η / 4)) (ENNReal.ofReal_pos.2 (by linarith)) (δ₀ := (b - a) / 2)
    (by linarith)
  obtain ⟨δ, ⟨hδ0, hδle⟩, N2, hN2⟩ := exists_forall_ge_lt_of_tendsto_antitone (f := R)
    (hend (ε / 2) (by linarith)) (η := ENNReal.ofReal (η / 4))
    (ENNReal.ofReal_pos.2 (by linarith)) (δ₀ := c / 3) (by linarith)
  have hδb : δ < b - a := by linarith
  refine ⟨δ / 2, by linarith, ?_⟩
  have hsub : ∀ n, {ω | ENNReal.ofReal ε < skorokhodModulus (X n ω : Icc a b → E) (δ / 2)} ⊆
      {ω | ∃ i, forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε' (i + 1) < b ∧
        forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε' (i + 1) -
          backwardOscillationTime (IccExtend hab.le (X n ω)) a b ε' i < c} ∪
      {ω | ε / 2 < dist (X n ω (projIcc a b hab.le (b - δ)))
        (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩)} := by
    intro n ω hω
    by_contra hgood
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hgood
    obtain ⟨hg1, hg2⟩ := hgood
    have hw := skorokhodModulus_half_le_of_oscillationTimes hab (X n ω).isCadlag hε'0 hδ0 hδb
      fun i hi => by linarith [hg1 i hi]
    have : skorokhodModulus (X n ω : Icc a b → E) (δ / 2) ≤ ENNReal.ofReal ε :=
      hw.trans (ENNReal.ofReal_le_ofReal (by linarith))
    exact absurd hω (not_lt.2 this)
  have hev : ∀ᶠ n in atTop,
      μ n {ω | ENNReal.ofReal ε < skorokhodModulus (X n ω : Icc a b → E) (δ / 2)} ≤
        ENNReal.ofReal (η / 2) := by
    filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2] with n hn1 hn2
    calc _ ≤ _ := (measure_mono (hsub n)).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) :=
          add_le_add (hN1 n hn1).le (hN2 n hn2).le
      _ = ENNReal.ofReal (η / 2) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  exact (limsup_le_of_le (by isBoundedDefault) hev).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hη).2 (by linarith))

/-- **Tightness through oscillation times** (the criterion stated on p. 88, sufficiency, and
proved in the proof of Theorem 1.14.8, pp. 88–91): a sequence of arbitrary maps `Xₙ` into
`D[a, b]` is asymptotically tight for the Skorokhod topology if
* `Xₙ(t)` is asymptotically tight for every `t` in a dense set containing `b` (condition (i) of
  Theorem 1.14.8),
* `Xₙ(b − δₙ) − Xₙ(b−) → 0` in outer probability (the second half of condition (ii)), and
* `supᵢ P*(τ_{n,i} − σ_{n,i−1} < δₙ, τ_{n,i} < b) → 0`,
for every positive nonincreasing `δₙ → 0` and every `ε > 0`, where `τ_{n,i}`, `σ_{n,i}` are the
`ε`-oscillation times of the path `Xₙ` (p. 87). The book derives the last condition from the
first half of (ii) and condition (iii) through stopping times and Lemma 1.14.9
(`tendsto_iSup_measure_oscillationGap` in `EmpiricalProcess.Weak.SkorokhodAldous`).
Deviations: values in a complete metric space and `[a, b]` (the book: `ℝ`, `[0, 1]`); arbitrary
maps with outer probabilities (the book: Borel measurable maps), which is possible because
Lemma 1.14.10 holds for outer measures (`measure_lt_le_two_mul_iSup_spacing'`). -/
theorem asymptoticallyTight_skorokhodSpace_of_oscillationTimes [CompleteSpace E]
    (hab : a < b) {S : Set (Icc a b)} (hS : Dense S)
    (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S)
    (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
    (hend : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (projIcc a b hab.le (b - δ n)))
        (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩)}) atTop (𝓝 0))
    (hsup : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ i, μ n {ω |
        forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) < b ∧
        forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) -
          backwardOscillationTime (IccExtend hab.le (X n ω)) a b ε i < δ n}) atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop := by
  refine asymptoticallyTight_skorokhodSpace_of_min_oscillationTimes hab hS hbS hmarg hend
    fun ε hε δ _ _ hδ => ?_
  have hx : ∀ n (ω : Ω n), ∀ t ∈ Ico a b,
      ContinuousWithinAt (IccExtend hab.le (X n ω)) (Ioi t) t := fun n ω t _ =>
    continuousWithinAt_Ioi_IccExtend hab.le (X n ω).isCadlag.isRightContinuous t
  exact tendsto_measure_exists_spacing_lt (μ := μ)
    (τ := fun n i ω => forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε i)
    (σ := fun n i ω => backwardOscillationTime (IccExtend hab.le (X n ω)) a b ε i) hab
    (fun n ω => le_backwardOscillationTime hab.le 0)
    (fun n i ω => backwardOscillationTime_le hab.le i)
    (fun n i ω => forwardOscillationTime_le_succ hab.le i)
    (fun n i ω h => forwardOscillationTime_le_backwardOscillationTime_succ hab.le (hx n ω) h)
    (hsup ε hε) hδ

/-- **Non-vacuity of `asymptoticallyTight_skorokhodSpace_of_oscillationTimes`**: a constant
sequence `Xₙ = z` of a cadlag path satisfies its hypotheses, with the dense set `[a, b]`. -/
example [CompleteSpace E] (hab : a < b) (z : SkorokhodSpace (Icc a b) E) :
    AsymptoticallyTight μ (fun _ _ => z) atTop := by
  refine asymptoticallyTight_skorokhodSpace_of_oscillationTimes (X := fun _ _ => z) hab dense_univ
    (mem_univ _) (fun t _ => ?_) (fun ε hε δ hδ0 _ hδ => ?_) (fun ε hε δ hδ0 _ hδ => ?_)
  · intro ε _
    refine ⟨{z t}, isCompact_singleton, fun r hr => ?_⟩
    have : ∀ n, {ω : Ω n | z t ∉ Metric.thickening r {z t}} = ∅ := fun n =>
      eq_empty_iff_forall_notMem.2 fun ω hω =>
        hω (Metric.self_subset_thickening hr _ (mem_singleton _))
    simp only [this, measure_empty, limsup_const]
    exact zero_le
  · have hlim : Tendsto (fun n => IccExtend hab.le z (b - δ n)) atTop
        (𝓝 (leftLim z ⟨b, right_mem_Icc.2 hab.le⟩)) :=
      (IsCadlag.tendsto_IccExtend_nhdsLT hab.le z.isCadlag ⟨hab, le_rfl⟩).comp
        (tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_const_nhds (x := b)).sub hδ,
          Eventually.of_forall fun n => by simp [hδ0 n]⟩)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ hε)] with n hn
    have : {ω : Ω n | ε < dist (z (projIcc a b hab.le (b - δ n)))
        (leftLim z ⟨b, right_mem_Icc.2 hab.le⟩)} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun ω hω => lt_asymm hn hω
    rw [this, measure_empty]
  · obtain ⟨δ', hδ', hgap⟩ := exists_pos_forall_oscillationTime_gap hab z.isCadlag hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hδ.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 2 * δ'))] with n hn
    refine (ENNReal.iSup_eq_zero.2 fun i => ?_).symm
    have : {ω : Ω n | forwardOscillationTime (IccExtend hab.le z) a b ε (i + 1) < b ∧
        forwardOscillationTime (IccExtend hab.le z) a b ε (i + 1) -
          backwardOscillationTime (IccExtend hab.le z) a b ε i < δ n} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun ω hω => by linarith [hgap i hω.1, hω.2]
    rw [this, measure_empty]

end Tightness

end EmpiricalProcess
