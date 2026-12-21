/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Cadlag functions on a compact time set

van der Vaart and Wellner (2023), Example 1.7.3 (p. 46) and §1.14 (pp. 83–88): the elementary
properties of cadlag functions behind the space `D[a, b]`.

A function `z : T → E` is *cadlag* (`IsCadlag z`, from Mathlib) if it is continuous from the
right and has limits from the left at every point. The book's `D[a, b]` is the set of cadlag
functions `[a, b] → ℝ` (p. 46); here the time set is any linearly ordered space `T` with the
order topology (compact where needed), so `T = [a, b] ⊆ ℝ` (the subtype `Set.Icc a b`) and
`T = [−∞, ∞]` are both covered, and the values lie in a general (pseudo)metric space `E`.

## Main declarations

* `isCadlag_indicator_of_isUpperSet`, `isCadlag_indicator_Ici`, `isCadlag_indicator_Ico`,
  `isCadlag_finset_sum`, `isCadlag_empiricalCDF`: non-vacuity examples. The indicator
  `s ↦ 1{x ≤ s}` and the empirical distribution function `t ↦ n⁻¹ ∑ᵢ 1{Xᵢ ≤ t}` are cadlag.
  (The function `s ↦ 1_{[a, t]}(s)` is not right-continuous at `t`; as a function of its upper
  endpoint, `t ↦ 1_{[a, t]}(x) = 1{x ≤ t}`, it is cadlag.)
* `IsCadlag.isBounded_range`: **Problem 1.14.1**, first part (p. 107): a cadlag function on a
  compact time set is bounded.
* `IsCadlag.finite_setOf_lt_dist_leftLim`: **Problem 1.14.1**, second part: for every
  `ε > 0` a cadlag function on a compact time set has finitely many jumps of size bigger than
  `ε`.
* `IsCadlag.of_tendstoUniformly`: a uniform limit of cadlag functions with values in a complete
  space is cadlag (so `D[a, b]` is closed in `ℓ^∞[a, b]`).
* `IsRightContinuous.mem_of_forall_mem`: a right-continuous function is determined by its
  values on any set `S` such that every point is in `S` or a limit from the right of points of
  `S` (for `[a, b]`: the rationals together with `b`). This is the fact behind Example 1.7.3 and
  the proof of Theorem 1.14.2 (p. 84: "cadlag processes are determined by their values at any
  dense subset of `[0, 1]` that contains `1`").
* `IsCadlag.exists_finset_forall_dist_lt`: for every `ε > 0` there is a finite partition of the
  time set into blocks `[tᵢ₋₁, tᵢ)` on which `z` stays within `ε` of its value at the left
  endpoint.
* `skorokhodModulus`: the Skorokhod modulus `w'(z, δ)` of display **(1.14.4)** (p. 85);
  `skorokhodModulus_mono`; `IsCadlag.exists_skorokhodModulus_le` and
  `IsCadlag.tendsto_skorokhodModulus`: `w'(z, δ) → 0` as `δ ↓ 0` for every cadlag `z`
  (**Problem 1.14.11** (i), p. 109).
* `measurable_leftLim_of_isCadlag`: the left limit `X(t−)` of a process with cadlag paths and
  measurable coordinates is measurable.
* `finite_setOf_le_measure_lt_dist_leftLim`, `countable_setOf_measure_ne_leftLim`:
  **Addendum 1.14.3**, second sentence (p. 84): for a process with cadlag paths and measurable
  coordinates, `X(t) = X(t−)` almost surely except for at most countably many `t`;
  `countable_setOf_measure_ne_leftLim_indicator` is a non-vacuity example (one random jump).

## Conventions and deviations

* The time set is a general linearly ordered space with the order topology instead of
  `[a, b] ⊆ ℝ̄`; compactness is assumed where the book's arguments use it. The values lie in a
  (pseudo)metric space instead of `ℝ`. Mathlib's right-continuity is continuity within
  `(t, ∞)`, equivalent to continuity within `[t, ∞)`.
* The jump at `t` is `d(z(t), z(t−))` with `z(t−)` Mathlib's `Function.leftLim`, which equals
  `z(t)` at a point that is isolated from the left (for instance the left endpoint).
* In `skorokhodModulus` a partition `t₀ < ⋯ < t_k` is a finite set `P` containing the least
  and the greatest point of the time set; the block of `p ∈ P` is the set of `t ≥ p` with no
  point of `P` in `(p, t]`, the book's `[tᵢ₋₁, tᵢ)` (the greatest point forms its own block, on
  which the oscillation is zero). The mesh condition `min (tᵢ − tᵢ₋₁) > δ` is
  `δ < d(p, q)` for `p < q` in `P`, for a time set with a metric (for `[a, b]` the usual
  one). The modulus takes values in `[0, ∞]`; the infimum over the empty set (no partition
  has mesh width bigger than `δ`) is `∞`.
* Addendum 1.14.3: "measurable map into `D[0, 1]`" is replaced by measurability of every
  coordinate `X(t)` (for `T = [a, b]` and separable `E`, equivalent by Lemma 1.14.1,
  `measurable_skorokhodSpace_iff` in `EmpiricalProcess.Weak.SkorokhodCompactness`); `μ` is any
  finite measure; the time set is compact and first countable.

## Not formalized

The Skorokhod (J₁) metric, the bounds (1.14.7) and Problem 1.14.11 (ii) (upper semicontinuity
of `w'(·, δ)` for the Skorokhod metric) are in `EmpiricalProcess.Weak.SkorokhodMetric`; the
compactness criteria through `w'` are in `EmpiricalProcess.Weak.SkorokhodTightness`; the
uniform-norm parts are in `EmpiricalProcess.Weak.SkorokhodSpace`; the complete metric `d₀` and
the Polish property are in `EmpiricalProcess.Weak.SkorokhodComplete`; Lemma 1.14.1, relative
compactness, the "only if" direction of Theorem 1.14.2 and the first sentence of Addendum
1.14.3 are in `EmpiricalProcess.Weak.SkorokhodCompactness`; the "if" direction of
Theorem 1.14.2 (for marginal sets with countable complement), Theorem 1.14.5 for nets of
arbitrary maps and Problems 1.14.4 (i) ("only if"), 1.14.5 and 1.14.10 (which is false) are in
`EmpiricalProcess.Weak.SkorokhodWeakConvergence`; Theorem 1.14.8 is in
`EmpiricalProcess.Weak.SkorokhodAldous`. Not formalized: the "if" direction of Theorem 1.14.2
for an arbitrary dense marginal set.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory
open scoped ENNReal

/-! ### Examples -/

section Examples

variable {T E : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T] [TopologicalSpace E]

/-- **The indicator of a closed upper set is cadlag**: `s ↦ c · 1{s ∈ U}` for `U` closed and
upward closed (for instance `U = [x, ∞)`, or `U = {s : r ≤ g(s)}` for a nondecreasing continuous
`g`). -/
theorem isCadlag_indicator_of_isUpperSet [Zero E] {U : Set T} (hU : IsUpperSet U)
    (hc : IsClosed U) (c : E) : IsCadlag (U.indicator fun _ => c) where
  isRightContinuous t := by
    refine tendsto_const_nhds.congr' ?_
    by_cases h : t ∈ U
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_mem (hU (le_of_lt hs) h), indicator_of_mem h]
    · filter_upwards [nhdsWithin_le_nhds (hc.isOpen_compl.mem_nhds h)] with s hs
      rw [indicator_of_notMem hs, indicator_of_notMem h]
  tendsto_nhdsLT t := by
    by_cases h : ∃ x ∈ U, x < t
    · obtain ⟨x, hx, hxt⟩ := h
      refine ⟨c, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hxt)] with s hs
      rw [indicator_of_mem (hU (le_of_lt hs) hx)]
    · push Not at h
      refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_notMem fun hsU => not_le.2 hs (h s hsU)]

/-- The indicator `s ↦ c · 1{x ≤ s}` is cadlag. This is the empirical distribution function of
one observation `x` (with `c = 1`). -/
theorem isCadlag_indicator_Ici [Zero E] (x : T) (c : E) :
    IsCadlag ((Ici x).indicator fun _ => c) :=
  isCadlag_indicator_of_isUpperSet (IsUpperSet.Ici x) isClosed_Ici c

/-- The indicator `c · 1_{[x, y)}` is cadlag. -/
theorem isCadlag_indicator_Ico [AddGroup E] [ContinuousSub E] (x y : T) (c : E) :
    IsCadlag ((Ico x y).indicator fun _ => c) := by
  rcases le_or_gt x y with h | h
  · have : (Ico x y).indicator (fun _ => c) =
        (Ici x).indicator (fun _ => c) - (Ici y).indicator (fun _ => c) := by
      rw [← Ici_sdiff_Ici, indicator_sdiff (Ici_subset_Ici.2 h)]
    rw [this]
    exact (isCadlag_indicator_Ici x c).sub (isCadlag_indicator_Ici y c)
  · rw [Ico_eq_empty (not_lt.2 h.le), indicator_empty]
    exact IsCadlag.const

omit [OrderTopology T] in
/-- A finite sum of cadlag functions is cadlag. -/
theorem isCadlag_finset_sum {ι : Type*} [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι)
    {f : ι → T → E} (hf : ∀ i ∈ s, IsCadlag (f i)) : IsCadlag fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **The empirical distribution function is cadlag**: `t ↦ n⁻¹ ∑_{i ∈ s} 1{xᵢ ≤ t}` with
`n = #s`, for any points `xᵢ` of a linearly ordered time set. -/
theorem isCadlag_empiricalCDF {ι : Type*} (s : Finset ι) (x : ι → T) :
    IsCadlag fun t => ((s.card : ℝ))⁻¹ * ∑ i ∈ s, (Ici (x i)).indicator (fun _ => (1 : ℝ)) t :=
  (isCadlag_finset_sum s fun i _ => isCadlag_indicator_Ici (x i) (1 : ℝ)).const_smul
    ((s.card : ℝ))⁻¹

end Examples

/-! ### Boundedness, jumps and uniform limits -/

section Jumps

variable {T E : Type*} [LinearOrder T] [TopologicalSpace T]

/-- **Problem 1.14.1**, first part (p. 107): a cadlag function on a compact time set is
bounded. -/
theorem IsCadlag.isBounded_range [CompactSpace T] [PseudoMetricSpace E] {z : T → E}
    (hz : IsCadlag z) : Bornology.IsBounded (range z) := by
  simpa [image_univ] using isBounded_image_of_isCadlag_of_isCompact hz isCompact_univ

variable [OrderTopology T]

/-- If `z` stays within `r` of `c` just to the left of `t` and at `t`, then so does `z(t−)`. -/
theorem IsCadlag.dist_leftLim_le [PseudoMetricSpace E] {z : T → E} (hz : IsCadlag z) {t : T}
    {c : E} {r : ℝ} (h : ∀ᶠ s in 𝓝[<] t, dist (z s) c ≤ r) (ht : dist (z t) c ≤ r) :
    dist (leftLim z t) c ≤ r := by
  rcases eq_or_neBot (𝓝[<] t) with h' | h'
  · rw [leftLim_eq_of_eq_bot _ h']
    exact ht
  · exact le_of_tendsto ((hz.tendsto_nhdsLT_leftLim t).dist tendsto_const_nhds) h

omit [OrderTopology T] in
/-- If a property holds eventually in `𝓝[S] t` for an open set `S`, then eventually in `𝓝[S] t`
it holds just to the left of the point. -/
private theorem eventually_eventually_nhdsLT_of_open {S : Set T} (hS : IsOpen S)
    {t : T} {p : T → Prop} (h : ∀ᶠ s in 𝓝[S] t, p s) :
    ∀ᶠ s in 𝓝[S] t, ∀ᶠ r in 𝓝[<] s, p r := by
  filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with s hs hsS
  rw [nhdsWithin_eq_nhds.2 (hS.mem_nhds hsS)] at hs
  exact nhdsWithin_le_nhds hs

/-- **Problem 1.14.1**, second part (p. 107): for every `ε > 0`, a cadlag function on a compact
time set has at most finitely many jumps `d(z(t), z(t−))` bigger than `ε`. -/
theorem IsCadlag.finite_setOf_lt_dist_leftLim [CompactSpace T] [PseudoMetricSpace E]
    {z : T → E} (hz : IsCadlag z) {ε : ℝ} (hε : 0 < ε) :
    {t | ε < dist (z t) (leftLim z t)}.Finite := by
  have key : ∀ t, insert t {s | dist (z s) (leftLim z s) ≤ ε} ∈ 𝓝 t := by
    intro t
    rw [insert_mem_nhds_iff, ← nhdsLT_sup_nhdsGT, mem_sup]
    have h2 : ε / 2 + ε / 2 = ε := by ring
    constructor
    · obtain ⟨L, hL⟩ := hz.tendsto_nhdsLT t
      have hH : ∀ᶠ s in 𝓝[<] t, dist (z s) L ≤ ε / 2 :=
        hL (closedBall_mem_nhds L (half_pos hε))
      filter_upwards [hH, eventually_eventually_nhdsLT_of_open isOpen_Iio hH] with s hs hs2
      calc dist (z s) (leftLim z s) ≤ dist (z s) L + dist (leftLim z s) L :=
            dist_triangle_right _ _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hs (IsCadlag.dist_leftLim_le hz hs2 hs)
        _ = ε := h2
    · have hG : ∀ᶠ s in 𝓝[>] t, dist (z s) (z t) ≤ ε / 2 :=
        hz.isRightContinuous t (closedBall_mem_nhds (z t) (half_pos hε))
      filter_upwards [hG, eventually_eventually_nhdsLT_of_open isOpen_Ioi hG] with s hs hs2
      calc dist (z s) (leftLim z s) ≤ dist (z s) (z t) + dist (leftLim z s) (z t) :=
            dist_triangle_right _ _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hs (IsCadlag.dist_leftLim_le hz hs2 hs)
        _ = ε := h2
  obtain ⟨F, -, hF⟩ := isCompact_univ.elim_nhds_subcover _ fun t _ => key t
  refine F.finite_toSet.subset fun s hs => ?_
  obtain ⟨t, htF, hst⟩ := mem_iUnion₂.1 (hF (mem_univ s))
  rcases hst with rfl | h
  · exact htF
  · exact absurd (show ε < dist (z s) (leftLim z s) from hs) (not_lt.2 h)

end Jumps

section UniformLimit

variable {T E : Type*} [LinearOrder T] [TopologicalSpace T] [PseudoMetricSpace E]

/-- **Uniform limits of cadlag functions are cadlag** (values in a complete space). This is the
closedness of `D[a, b]` in `ℓ^∞[a, b]`. -/
theorem IsCadlag.of_tendstoUniformly [CompleteSpace E] {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → T → E} {z : T → E} (hF : ∀ i, IsCadlag (F i)) (h : TendstoUniformly F z l) :
    IsCadlag z where
  isRightContinuous t := by
    refine continuousWithinAt_Ioi_iff_Ici.2
      (continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt
        (self_mem_Ici) fun u hu => ?_)
    obtain ⟨i, hi⟩ := (h u hu).exists
    exact ⟨univ, univ_mem, F i, continuousWithinAt_Ioi_iff_Ici.1 ((hF i).isRightContinuous t),
      fun y _ => hi y⟩
  tendsto_nhdsLT t := by
    rcases eq_or_neBot (𝓝[<] t) with h0 | h0
    · exact ⟨z t, by rw [h0]; exact tendsto_bot⟩
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨i, hi⟩ := (Metric.tendstoUniformly_iff.1 h (ε / 4) (by linarith)).exists
    obtain ⟨L, hL⟩ := (hF i).tendsto_nhdsLT t
    refine ⟨z '' {x | dist (F i x) L < ε / 4}, image_mem_map (hL (ball_mem_nhds L
      (div_pos hε (by norm_num : (0:ℝ) < 4)))), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h1 := hi x
    have h2 := hi y
    have hx' : dist (F i x) L < ε / 4 := hx
    have hy' : dist (F i y) L < ε / 4 := hy
    calc dist (z x) (z y) ≤ dist (z x) (F i x) + dist (F i x) L + (dist (F i y) L
          + dist (z y) (F i y)) := by
            have := dist_triangle4 (z x) (F i x) L (F i y)
            have := dist_triangle (F i y) (z y) (F i y)
            rw [dist_comm L (F i y)] at *
            linarith [dist_triangle (z x) (F i y) (z y), dist_comm (F i y) (z y)]
      _ < ε / 4 + ε / 4 + (ε / 4 + ε / 4) := by gcongr
      _ = ε := by ring

end UniformLimit

/-! ### Determination by countably many values -/

/-- **A right-continuous function is determined by its values on a set `S`** such that every
point is in `S` or is a limit from the right of points of `S`: if `z(s) ∈ C` for `s ∈ S` with
`C` closed, then `z(t) ∈ C` for every `t`. For `[a, b]` one can take `S` = the rationals in
`[a, b]` together with `b` (used on p. 84 for the proof of Theorem 1.14.2 and in Problem
1.7.2). -/
theorem IsRightContinuous.mem_of_forall_mem {T E : Type*} [LinearOrder T] [TopologicalSpace T]
    [TopologicalSpace E] {z : T → E} (hz : IsRightContinuous z) {S : Set T}
    (hS : ∀ t, t ∈ S ∨ ∃ᶠ s in 𝓝[>] t, s ∈ S) {C : Set E} (hC : IsClosed C)
    (h : ∀ s ∈ S, z s ∈ C) (t : T) : z t ∈ C := by
  rcases hS t with ht | ht
  · exact h t ht
  · exact hC.mem_of_frequently_of_tendsto (ht.mono fun s hs => h s hs) (hz t)

/-! ### Fine partitions and the Skorokhod modulus -/

section Partition

variable {T E : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
  [PseudoMetricSpace E] {z : T → E}

/-- A finite set `P` of points `≤ s` is an `ε`-fine partition of `{t ≤ s}` for `z`: every
`t ≤ s` has a point of `P` below it, and on every block `z` stays within `ε` of its value at
the left endpoint. -/
private def FinePartitionUpTo (z : T → E) (ε : ℝ) (s : T) (P : Finset T) : Prop :=
  (∀ p ∈ P, p ≤ s) ∧ (∀ t ≤ s, ∃ p ∈ P, p ≤ t) ∧
    ∀ p ∈ P, ∀ t ≤ s, p ≤ t → (∀ q ∈ P, p < q → t < q) → dist (z t) (z p) < ε

omit [TopologicalSpace T] [OrderTopology T] in
/-- Extending an `ε`-fine partition of `{t ≤ s}` by one block `[s, x)`. -/
private theorem finePartitionUpTo_extend [DecidableEq T] {ε : ℝ} (hε : 0 < ε) {s x : T}
    {P : Finset T} (hP : FinePartitionUpTo z ε s P) (hsx : s < x)
    (h : ∀ t, s < t → t < x → dist (z t) (z s) < ε) :
    FinePartitionUpTo z ε x (insert x (insert s P)) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact le_rfl
    · exact hsx.le
    · exact (h1 p hp).trans hsx.le
  · intro t _
    rcases le_or_gt t s with hts | hts
    · obtain ⟨p, hp, hpt⟩ := h2 t hts
      exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp), hpt⟩
    · exact ⟨s, Finset.mem_insert_of_mem (Finset.mem_insert_self s P), hts.le⟩
  · intro p hp t htx hpt hq
    have hxq : p < x → t < x := hq x (Finset.mem_insert_self _ _)
    have hsq : p < s → t < s :=
      hq s (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    by_cases hpx : p = x
    · subst hpx
      rw [le_antisymm htx hpt, dist_self]
      exact hε
    by_cases hps : p = s
    · subst hps
      rcases eq_or_lt_of_le hpt with rfl | hlt
      · rw [dist_self]; exact hε
      · exact h t hlt (hxq hsx)
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact absurd rfl hpx
    · exact absurd rfl hps
    · have hps' : p < s := lt_of_le_of_ne (h1 p hp) hps
      exact h3 p hp t (hsq hps').le hpt fun q hqP hpq =>
        hq q (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqP)) hpq

/-- **Fine partitions of a cadlag function.** For a cadlag `z` on a compact nonempty time set and
`ε > 0` there is a finite set `P` containing the least and the greatest point such that on each
block `[p, p⁺)` (`p ∈ P`, `p⁺` the next point of `P`) `z` stays within `ε` of `z(p)`. This is the
existence statement behind `w'(z, δ) → 0` (Problem 1.14.11, p. 109). -/
theorem IsCadlag.exists_finset_forall_dist_lt [CompactSpace T] [Nonempty T] (hz : IsCadlag z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset T, (∀ t, ∃ p ∈ P, p ≤ t) ∧ (∀ t, ∃ p ∈ P, t ≤ p) ∧
      ∀ p ∈ P, ∀ t, p ≤ t → (∀ q ∈ P, p < q → t < q) → dist (z t) (z p) < ε := by
  classical
  set S : Set T := {s | ∃ P, FinePartitionUpTo z ε s P} with hSdef
  obtain ⟨m, hm⟩ := isCompact_univ.exists_isLeast (univ_nonempty (α := T))
  have hmS : m ∈ S := by
    refine ⟨{m}, ?_, ?_, ?_⟩
    · intro p hp; rw [Finset.mem_singleton.1 hp]
    · intro t _; exact ⟨m, Finset.mem_singleton_self m, hm.2 (mem_univ t)⟩
    · intro p hp t ht hpt _
      rw [Finset.mem_singleton.1 hp] at hpt ⊢
      rw [le_antisymm ht hpt, dist_self]
      exact hε
  obtain ⟨x, hxcl, hx⟩ := isClosed_closure.isCompact.exists_isLUB (s := closure S)
    ⟨m, subset_closure hmS⟩
  have upper : ∀ s ∈ S, s ≤ x := fun s hs => hx.1 (subset_closure hs)
  have hxS : x ∈ S := by
    by_cases hl : ∃ l, l < x
    · obtain ⟨L, hL⟩ := hz.tendsto_nhdsLT x
      have hH : {t | dist (z t) L < ε / 2} ∈ 𝓝[<] x := hL (ball_mem_nhds L (half_pos hε))
      obtain ⟨l, hl'⟩ := hl
      obtain ⟨l', hl'x, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hl').1 hH
      obtain ⟨s, hls, hsS⟩ := mem_closure_iff_nhds.1 hxcl _ (Ioi_mem_nhds hl'x)
      rcases eq_or_lt_of_le (upper s hsS) with rfl | hsx
      · exact hsS
      · obtain ⟨P, hP⟩ := hsS
        refine ⟨_, finePartitionUpTo_extend hε hP hsx fun t hst htx => ?_⟩
        have ht : dist (z t) L < ε / 2 := hsub ⟨(show l' < s from hls).trans hst, htx⟩
        have hs : dist (z s) L < ε / 2 := hsub ⟨hls, hsx⟩
        calc dist (z t) (z s) ≤ dist (z t) L + dist (z s) L := dist_triangle_right _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add ht hs
          _ = ε := by ring
    · push Not at hl
      rw [le_antisymm (hl m) (hm.2 (mem_univ x))]
      exact hmS
  have hxtop : ∀ t, t ≤ x := by
    intro t
    by_contra hcon
    push Not at hcon
    obtain ⟨P, hP⟩ := hxS
    have hG : {t | dist (z t) (z x) < ε} ∈ 𝓝[≥] x :=
      continuousWithinAt_Ioi_iff_Ici.1 (hz.isRightContinuous x) (ball_mem_nhds _ hε)
    obtain ⟨u, hxu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hcon).1 hG
    have huS : u ∈ S :=
      ⟨_, finePartitionUpTo_extend hε hP hxu fun t hxt htu => hsub ⟨hxt.le, htu⟩⟩
    exact absurd (upper u huS) (not_le.2 hxu)
  obtain ⟨P, h1, h2, h3⟩ := hxS
  refine ⟨insert x P, fun t => ?_, fun t => ⟨x, Finset.mem_insert_self _ _, hxtop t⟩, ?_⟩
  · obtain ⟨p, hp, hpt⟩ := h2 t (hxtop t)
    exact ⟨p, Finset.mem_insert_of_mem hp, hpt⟩
  · intro p hp t hpt hq
    rcases Finset.mem_insert.1 hp with rfl | hp
    · rw [le_antisymm (hxtop t) hpt, dist_self]
      exact hε
    · exact h3 p hp t (hxtop t) hpt fun q hq' hpq => hq q (Finset.mem_insert_of_mem hq') hpq

end Partition

section Modulus

variable {T E : Type*} [LinearOrder T] [PseudoMetricSpace E]

/-- **The Skorokhod modulus** `w'(z, δ)` of display **(1.14.4)** (p. 85): the infimum, over
partitions `t₀ < t₁ < ⋯ < t_k` of the time set (finite sets `P` containing its least and greatest
points) of mesh width `min (tᵢ − tᵢ₋₁)` bigger than `δ`, of
`max_i sup_{t ∈ [tᵢ₋₁, tᵢ)} d(z(t), z(tᵢ₋₁))`. The block of `p ∈ P` is the set of `t ≥ p` with no
point of `P` in `(p, t]`. Values in `[0, ∞]`; the infimum over no partition is `∞`. -/
noncomputable def skorokhodModulus [PseudoMetricSpace T] (z : T → E) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (P : Finset T) (_ : (∀ t, ∃ p ∈ P, p ≤ t) ∧ (∀ t, ∃ p ∈ P, t ≤ p) ∧
      ∀ p ∈ P, ∀ q ∈ P, p < q → δ < dist p q),
    ⨆ p ∈ P, ⨆ (t : T) (_ : p ≤ t ∧ ∀ q ∈ P, p < q → t < q), edist (z t) (z p)

/-- The Skorokhod modulus is nondecreasing in `δ`. -/
theorem skorokhodModulus_mono [PseudoMetricSpace T] (z : T → E) {δ δ' : ℝ} (h : δ ≤ δ') :
    skorokhodModulus z δ ≤ skorokhodModulus z δ' :=
  iInf_mono fun _ => iInf_mono' fun hP =>
    ⟨⟨hP.1, hP.2.1, fun p hp q hq hpq => lt_of_le_of_lt h (hP.2.2 p hp q hq hpq)⟩, le_rfl⟩

/-- Distinct points of a finite set in a metric space are at least some `δ > 0` apart. -/
private theorem exists_pos_forall_lt_dist {T : Type*} [LinearOrder T] [MetricSpace T]
    (P : Finset T) : ∃ δ > 0, ∀ p ∈ P, ∀ q ∈ P, p < q → δ < dist p q := by
  classical
  set D := ((P ×ˢ P).filter fun pq => pq.1 < pq.2).image fun pq => dist pq.1 pq.2 with hD
  have hmem : ∀ p ∈ P, ∀ q ∈ P, p < q → dist p q ∈ D := fun p hp q hq hpq =>
    Finset.mem_image.2 ⟨(p, q), by simp [hp, hq, hpq], rfl⟩
  rcases D.eq_empty_or_nonempty with hDe | hDn
  · refine ⟨1, one_pos, fun p hp q hq hpq => ?_⟩
    have := hmem p hp q hq hpq
    rw [hDe] at this
    simp at this
  · have hpos : 0 < D.min' hDn := by
      obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.1 (D.min'_mem hDn)
      simp only [Finset.mem_filter, Finset.mem_product] at hab
      rw [← he]
      exact dist_pos.2 (ne_of_lt hab.2)
    refine ⟨D.min' hDn / 2, half_pos hpos, fun p hp q hq hpq => ?_⟩
    have := D.min'_le _ (hmem p hp q hq hpq)
    linarith

variable [MetricSpace T] [OrderTopology T] [CompactSpace T] {z : T → E}

/-- **`w'(z, δ)` is small for small `δ`**: for a cadlag `z` on a compact nonempty metric time set
and `ε > 0` there is `δ > 0` with `w'(z, δ) ≤ ε` (Problem 1.14.11 (i), p. 109). -/
theorem IsCadlag.exists_skorokhodModulus_le [Nonempty T] (hz : IsCadlag z) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, skorokhodModulus z δ ≤ ENNReal.ofReal ε := by
  obtain ⟨P, h1, h2, h3⟩ := IsCadlag.exists_finset_forall_dist_lt hz hε
  obtain ⟨δ, hδ, hgap⟩ := exists_pos_forall_lt_dist P
  refine ⟨δ, hδ, (iInf₂_le P ⟨h1, h2, hgap⟩).trans ?_⟩
  refine iSup₂_le fun p hp => iSup₂_le fun t ht => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (h3 p hp t ht.1 ht.2).le

/-- **`w'(z, δ) → 0` as `δ ↓ 0`** for every cadlag `z` on a compact metric time set (Problem
1.14.11 (i), p. 109; used in the proof of Theorem 1.14.5, p. 87). -/
theorem IsCadlag.tendsto_skorokhodModulus [Nonempty T] (hz : IsCadlag z) :
    Tendsto (skorokhodModulus z) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hne
  · exact Eventually.of_forall fun _ => le_top
  obtain ⟨δ, hδ, h⟩ := IsCadlag.exists_skorokhodModulus_le hz (ENNReal.toReal_pos hε.ne' hne)
  filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ'
  exact (skorokhodModulus_mono z hδ'.2.le).trans (h.trans (ENNReal.ofReal_toReal hne).le)

end Modulus

/-! ### Jumps of processes with cadlag paths -/

section Processes

variable {T E Ω : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

/-- **The left limit of a process with cadlag paths is measurable**: if every coordinate
`ω ↦ X(ω)(s)` is measurable and every path is cadlag, then `ω ↦ X(ω)(t−)` is measurable (for a
first countable time set). -/
theorem measurable_leftLim_of_isCadlag [FirstCountableTopology T] {X : Ω → T → E}
    (hX : ∀ ω, IsCadlag (X ω)) (hXm : ∀ s, Measurable fun ω => X ω s) (t : T) :
    Measurable fun ω => leftLim (X ω) t := by
  rcases eq_or_neBot (𝓝[<] t) with h0 | h0
  · simp_rw [leftLim_eq_of_eq_bot _ h0]
    exact hXm t
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[<] t)
  exact measurable_of_tendsto_metrizable (fun n => hXm (u n))
    (tendsto_pi_nhds.2 fun ω => ((hX ω).tendsto_nhdsLT_leftLim t).comp hu)

variable [CompactSpace T] [FirstCountableTopology T] [SecondCountableTopology E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → T → E}

/-- For `ε > 0` and `c ≠ 0`, only finitely many `t` have `P(d(X(t), X(t−)) > ε) ≥ c` (the proof
of Addendum 1.14.3, p. 85). -/
theorem finite_setOf_le_measure_lt_dist_leftLim (hX : ∀ ω, IsCadlag (X ω))
    (hXm : ∀ s, Measurable fun ω => X ω s) {ε : ℝ} (hε : 0 < ε) {c : ℝ≥0∞} (hc : c ≠ 0) :
    {t | c ≤ μ {ω | ε < dist (X ω t) (leftLim (X ω) t)}}.Finite := by
  set J : T → Set Ω := fun t => {ω | ε < dist (X ω t) (leftLim (X ω) t)} with hJ
  have hJm : ∀ t, MeasurableSet (J t) := fun t =>
    measurableSet_lt measurable_const ((hXm t).dist (measurable_leftLim_of_isCadlag hX hXm t))
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf
  set τ : ℕ → T := fun n => (e n : T) with hτ
  have hτinj : Injective τ := fun m n h => e.injective (Subtype.ext h)
  have hτc : ∀ n, c ≤ μ (J (τ n)) := fun n => (e n).2
  set B : ℕ → Set Ω := fun N => ⋃ n ≥ N, J (τ n) with hB
  have hBanti : Antitone B := fun N M hNM =>
    iUnion₂_mono' fun n hn => ⟨n, hNM.trans hn, le_rfl⟩
  have hBm : ∀ N, MeasurableSet (B N) := fun N =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hJm (τ n)
  have hBc : ∀ N, c ≤ μ (B N) := fun N =>
    (hτc N).trans (measure_mono fun ω hω => mem_iUnion₂.2 ⟨N, le_refl N, hω⟩)
  have hI : c ≤ μ (⋂ N, B N) := by
    rw [hBanti.measure_iInter (fun N => (hBm N).nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩]
    exact le_iInf hBc
  obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero (ne_bot_of_le_ne_bot hc hI)
  have hinfω : {n | ω ∈ J (τ n)}.Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
    obtain ⟨n, hn, hωn⟩ := mem_iUnion₂.1 (mem_iInter.1 hω (N + 1))
    exact absurd (hN hωn) (by simp only [ge_iff_le] at hn; omega)
  exact (hinfω.image hτinj.injOn).not_finite
    ((IsCadlag.finite_setOf_lt_dist_leftLim (hX ω) hε).subset (by
      rintro _ ⟨n, hn, rfl⟩
      exact hn))

/-- **Addendum 1.14.3**, second sentence (p. 84): for a process `X` with cadlag paths on a
compact, first countable time set and measurable coordinates, the set of `t` with
`P(X(t) ≠ X(t−)) > 0` is at most countable. The book: a measurable map into `D[0, 1]` and a
probability measure; here any finite measure, and measurability of every coordinate. -/
theorem countable_setOf_measure_ne_leftLim (hX : ∀ ω, IsCadlag (X ω))
    (hXm : ∀ s, Measurable fun ω => X ω s) :
    {t | μ {ω | X ω t ≠ leftLim (X ω) t} ≠ 0}.Countable := by
  refine (countable_iUnion fun m : ℕ => countable_iUnion fun k : ℕ =>
    (finite_setOf_le_measure_lt_dist_leftLim (μ := μ) hX hXm (ε := 1 / ((m : ℝ) + 1))
      (by positivity) (c := ((k : ℝ≥0∞))⁻¹) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
      ).countable).mono fun t ht => ?_
  have hsub : {ω | X ω t ≠ leftLim (X ω) t} =
      ⋃ m : ℕ, {ω | 1 / ((m : ℝ) + 1) < dist (X ω t) (leftLim (X ω) t)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.2 h)
      exact ⟨m, hm⟩
    · rintro ⟨m, hm⟩ h
      rw [h, dist_self] at hm
      exact absurd hm (not_lt.2 (by positivity))
  have ht' : μ {ω | X ω t ≠ leftLim (X ω) t} ≠ 0 := ht
  rw [hsub] at ht'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, μ {ω | 1 / ((m : ℝ) + 1) < dist (X ω t) (leftLim (X ω) t)} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ht' (measure_iUnion_null hcon)
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hm
  exact mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨k, hk.le⟩⟩

/-- **Non-vacuity of Addendum 1.14.3**: the single-jump process `X(t) = 1{ξ ≤ t}` of a measurable
random time `ξ` has cadlag paths and measurable coordinates, so its fixed jump times (the atoms
of the law of `ξ`) form a countable set. -/
theorem countable_setOf_measure_ne_leftLim_indicator [MeasurableSpace T] [OpensMeasurableSpace T]
    {ξ : Ω → T} (hξ : Measurable ξ) :
    {t | μ {ω | (Ici (ξ ω)).indicator (fun _ => (1 : ℝ)) t ≠
      leftLim ((Ici (ξ ω)).indicator fun _ => (1 : ℝ)) t} ≠ 0}.Countable := by
  refine countable_setOf_measure_ne_leftLim (fun ω => isCadlag_indicator_Ici (ξ ω) 1)
    fun t => ?_
  have h : (fun ω => (Ici (ξ ω)).indicator (fun _ => (1 : ℝ)) t) =
      {ω | ξ ω ≤ t}.indicator fun _ => (1 : ℝ) := by
    ext ω
    simp only [indicator_apply, mem_Ici, mem_ofPred_eq]
  rw [h]
  exact measurable_const.indicator (hξ measurableSet_Iic)

end Processes

end EmpiricalProcess
