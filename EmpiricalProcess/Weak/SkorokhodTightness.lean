/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodMetric
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Compact sets of the Skorokhod space through the modulus `w'`

van der Vaart and Wellner (2023), §1.14.1, proof of Theorem 1.14.5 (pp. 85–87): the
deterministic content of the characterization of tightness in `D[a, b]` through the Skorokhod
modulus `w'` of (1.14.4).

## Main declarations

* `exists_forall_skorokhodModulus_lt_of_isCompact`: on a compact subset of `D(T, E)` the modulus
  `w'(z, δ)` tends to zero uniformly as `δ ↓ 0` (necessity part of the proof of Theorem 1.14.5,
  p. 87, deterministic form: upper semicontinuity of `w'(·, δ)`, Problem 1.14.11 (ii), plus
  `w'(z, δ) → 0`, Problem 1.14.11 (i)).
* `exists_forall_dist_le_of_isCompact`: the functions in a compact subset of `D(T, E)` are
  uniformly bounded (the last sentence of Theorem 1.14.5 in deterministic form).
* `totallyBounded_of_forall_skorokhodModulus_lt`: a set of `D[a, b]` whose values lie in a
  totally bounded set and whose moduli `w'(z, δ)` are uniformly small for small `δ` is totally
  bounded for the Skorokhod metric (sufficiency part of the proof of Theorem 1.14.5, pp. 86–87:
  "the set `K` is closed and totally bounded for the Skorohod metric `d`").
* `skorokhodModulus_unitJump_eq_zero`, `totallyBounded_unitJump`: non-vacuity. A single jump
  has `w'(z, δ) = 0` for small `δ`, and the jumps `1{u ≤ ·}`, `1/3 ≤ u ≤ 2/3`, form a totally
  bounded set for the Skorokhod metric (distinct ones are at uniform distance `1`).
* `not_completeSpace_skorokhodSpace_Icc`: **Problem 1.14.7** (p. 108), `D[0, 1]` is not complete
  for the Skorokhod metric; this is why total boundedness for `d` does not give compactness.
  `skorokhodEDist_comp_le`: composing with a map that does not increase distances does not
  increase the Skorokhod distance.

## Conventions and deviations

* Necessity: the time set is any compact linear order whose order topology comes from a metric,
  and the values lie in any metric space (the book: `[0, 1]` and `ℝ`).
* Sufficiency: the time set is `[a, b]` with `a < b`; the values lie in any metric space, and
  the book's marginal boundedness (with the second bound of (1.14.7)) is replaced by the
  hypothesis that all values lie in one totally bounded set; for `E = ℝ` this is uniform
  boundedness. Given the uniform `w'` condition, this is equivalent to the book's pointwise
  condition on a dense set containing `b`, by the second bound of (1.14.7)
  (`dist_le_of_skorokhodModulus_lt`). `w'(z, δ) < ε` is required for all `z` in the set; the
  book's random version (1.14.6) bounds probabilities instead.
* Problem 1.14.7 uses the Cauchy sequence `1{x < 2^{-(n+2)}}` on `[0, 1]` (the book's hint:
  `1_{[t, t + 2^{-n})}`); values are real.

## Not formalized

* Relative compactness is not proved here: the book passes from total boundedness for `d` to
  compactness through the complete metric `d₀` of Problem 1.14.8
  (`EmpiricalProcess.Weak.SkorokhodComplete`); the resulting criterion is
  `isCompact_closure_of_forall_skorokhodModulus_lt` in
  `EmpiricalProcess.Weak.SkorokhodCompactness`, which also contains Lemma 1.14.1 and the
  "only if" direction of Theorem 1.14.2 with Addendum 1.14.3 (first sentence).

See also `EmpiricalProcess.Weak.SkorokhodWeakConvergence` for Theorem 1.14.5 itself (nets of
arbitrary maps) and the "if" direction of Theorem 1.14.2, and
`EmpiricalProcess.Weak.SkorokhodAldous` for Theorem 1.14.8.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric
open scoped ENNReal

section Necessity

variable {T E : Type*} [LinearOrder T] [MetricSpace T] [OrderTopology T] [CompactSpace T]
  [Nonempty T] [MetricSpace E]

/-- **The modulus `w'` is uniformly small on compact sets** (proof of Theorem 1.14.5, necessity,
p. 87, in deterministic form): for a compact `K ⊆ D(T, E)` and `η > 0` there is `δ > 0` with
`w'(z, δ) < η` for every `z ∈ K`. -/
theorem exists_forall_skorokhodModulus_lt_of_isCompact {K : Set (SkorokhodSpace T E)}
    (hK : IsCompact K) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∀ z ∈ K, skorokhodModulus (z : T → E) δ < η := by
  classical
  have hz : ∀ z : SkorokhodSpace T E, ∃ δ > 0, ∃ r > 0, ∀ w : SkorokhodSpace T E,
      edist w z < r → skorokhodModulus (w : T → E) δ < η := by
    intro z
    obtain ⟨δ, hzδ, hδ⟩ := (((IsCadlag.tendsto_skorokhodModulus z.isCadlag).eventually
      (gt_mem_nhds hη)).and self_mem_nhdsWithin).exists
    obtain ⟨r, hr, hU⟩ := exists_pos_forall_skorokhodEDist_lt_skorokhodModulus_lt hzδ
    exact ⟨δ, hδ, r, hr, fun w hw => hU w hw⟩
  choose δf hδf rf hrf hU using hz
  obtain ⟨t, -, hcover⟩ := hK.elim_nhds_subcover (fun z => Metric.eball z (rf z))
    (fun z _ => Metric.eball_mem_nhds z (hrf z))
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ z ∈ t, δ ≤ δf z := by
    rcases t.eq_empty_or_nonempty with ht | ht
    · exact ⟨1, one_pos, by simp [ht]⟩
    · exact ⟨t.inf' ht δf, (Finset.lt_inf'_iff ht).2 fun z _ => hδf z,
        fun z hz => Finset.inf'_le _ hz⟩
  refine ⟨δ, hδ, fun w hw => ?_⟩
  obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 (hcover hw)
  exact (skorokhodModulus_mono _ (hδle z hzt)).trans_lt (hU z w hwz)

omit [Nonempty T] in
/-- **The functions in a compact subset of `D(T, E)` are uniformly bounded** (the last sentence of
Theorem 1.14.5, p. 85, in deterministic form): all their values lie within a fixed distance of
any given point `c`. -/
theorem exists_forall_dist_le_of_isCompact {K : Set (SkorokhodSpace T E)} (hK : IsCompact K)
    (c : E) : ∃ M, ∀ z ∈ K, ∀ t, dist (z t) c ≤ M := by
  classical
  have hz : ∀ z : SkorokhodSpace T E, ∃ M, ∀ t, dist (z t) c ≤ M := fun z => by
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall c).1
      (IsCadlag.isBounded_range z.isCadlag)
    exact ⟨M, fun t => hM ⟨t, rfl⟩⟩
  choose Mf hMf using hz
  have hlip : ∀ z w : SkorokhodSpace T E, edist w z < 1 → ∀ t, dist (w t) c ≤ Mf z + 1 := by
    intro z w hwz t
    obtain ⟨φ, -, hφ⟩ := exists_of_skorokhodEDist_lt (show skorokhodEDist (w : T → E) z < 1
      from hwz)
    have h := hφ (φ.symm t)
    rw [φ.apply_symm_apply, ← ENNReal.ofReal_one, edist_lt_ofReal] at h
    linarith [dist_triangle (w t) (z (φ.symm t)) c, hMf z (φ.symm t)]
  obtain ⟨t, -, hcover⟩ := hK.elim_nhds_subcover (fun z => Metric.eball z 1)
    (fun z _ => Metric.eball_mem_nhds z one_pos)
  refine ⟨∑ z ∈ t, |Mf z| + 1, fun w hw s => ?_⟩
  obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 (hcover hw)
  have h1 := hlip z w hwz s
  have h2 : |Mf z| ≤ ∑ z ∈ t, |Mf z| :=
    Finset.single_le_sum (f := fun z => |Mf z|) (fun _ _ => abs_nonneg _) hzt
  linarith [le_abs_self (Mf z)]

end Necessity

section Sufficiency

variable {a b : ℝ} {E : Type*} [MetricSpace E]

/-- **Total boundedness through the modulus `w'`** (proof of Theorem 1.14.5, sufficiency,
pp. 86–87, in deterministic form): a set `K ⊆ D[a, b]` whose values all lie in a totally
bounded set `V` and with `w'(z, δ)` uniformly small as `δ ↓ 0` is totally bounded for the
Skorokhod metric. The book's set is built from marginal tightness and (1.14.7); here the values
are assumed to lie in `V` (for `E = ℝ`: uniform boundedness). -/
theorem totallyBounded_of_forall_skorokhodModulus_lt (hab : a < b)
    {K : Set (SkorokhodSpace (Icc a b) E)} {V : Set E} (hV : TotallyBounded V)
    (hKV : ∀ z ∈ K, ∀ t, z t ∈ V)
    (hw : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ K, skorokhodModulus (z : Icc a b → E) δ <
      ENNReal.ofReal ε) : TotallyBounded K := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with hK0 | ⟨z₀, hz₀⟩
  · exact ⟨∅, finite_empty, by simp [hK0]⟩
  obtain ⟨δ, hδ, hKδ⟩ := hw (ε / 8) (by positivity)
  obtain ⟨F, hFfin, hVF⟩ := Metric.totallyBounded_iff.1 hV (ε / 4) (by positivity)
  obtain ⟨e₀, -, -⟩ := mem_iUnion₂.1 (hVF (hKV z₀ hz₀ ⟨a, left_mem_Icc.2 hab.le⟩))
  have : Finite F := hFfin.to_subtype
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / min δ (ε / 4))
  have hm : 0 < min δ (ε / 4) := lt_min hδ (by positivity)
  set N := n + 1
  have hN : (0 : ℝ) < N := by positivity
  have hgap_le : (b - a) / N ≤ min δ (ε / 4) := by
    rw [div_le_iff₀ hN]
    rw [div_lt_iff₀ hm] at hn
    have : (n : ℝ) ≤ N := by simp [N]
    nlinarith [hm]
  set g := uniformGrid a b N
  have hg : ∀ j < N, g j < g (j + 1) := fun j _ => uniformGrid_lt hab (Nat.succ_pos n) j
  have hg0 : g 0 = a := uniformGrid_zero a b _
  have hgl : g N = b := uniformGrid_self a b (Nat.succ_pos n)
  have hgap : ∀ j < N, g (j + 1) - g j ≤ (b - a) / N := fun j _ =>
    (uniformGrid_gap a b (Nat.succ_pos n) j).le
  set ext : (Fin (n + 2) → F) → ℕ → E := fun c j =>
    if h : j < n + 2 then (c ⟨j, h⟩ : E) else e₀ with hext
  set step : (Fin (n + 2) → F) → SkorokhodSpace (Icc a b) E := fun c =>
    SkorokhodSpace.mk (gridStep g N (ext c)) (isCadlag_gridStep hg hg0 hgl _) with hstep
  refine ⟨range step, finite_range step, fun z hz => ?_⟩
  have hval : ∀ j : Fin (n + 2), ∃ y ∈ F,
      dist (z (projIcc a b hab.le (g j))) y < ε / 4 := fun j => by
    obtain ⟨y, hy, hd⟩ := mem_iUnion₂.1 (hVF (hKV z hz _))
    exact ⟨y, hy, hd⟩
  choose c hcF hc using hval
  refine mem_iUnion₂.2 ⟨step fun j => ⟨c j, hcF j⟩, mem_range.2 ⟨fun j => ⟨c j, hcF j⟩, rfl⟩, ?_⟩
  have hη : skorokhodModulus (z : Icc a b → E) ((b - a) / N) < ENNReal.ofReal (ε / 8) :=
    (skorokhodModulus_mono _ (hgap_le.trans (min_le_left _ _))).trans_lt (hKδ z hz)
  have hd := skorokhodEDist_gridStep_le hab hg hg0 hgl hgap (z : Icc a b → E) hη
    (c := ext fun j => ⟨c j, hcF j⟩) (θ := ε / 4) (by positivity) (fun j hj => by
      have hj' : j < n + 2 := by omega
      simp only [hext, hj', ↓reduceDIte]
      exact (hc ⟨j, hj'⟩).le)
  rw [Metric.mem_ball, SkorokhodSpace.dist_eq]
  have hmax : max ((b - a) / (N : ℝ)) (2 * (ε / 8)) + ε / 4 < ε := by
    have : max ((b - a) / (N : ℝ)) (2 * (ε / 8)) ≤ ε / 4 :=
      max_le (hgap_le.trans (min_le_right _ _)) (by linarith)
    linarith
  exact ENNReal.toReal_lt_of_lt_ofReal (hd.trans_lt
    (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hmax, hε⟩))

end Sufficiency

section Example

private theorem dist_Icc_of_lt {x y : Icc (0 : ℝ) 1} (h : (x : ℝ) < y) :
    dist x y = (y : ℝ) - x := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 h)]

/-- **The modulus of a single jump vanishes**: `w'(1{u ≤ ·}, δ) = 0` on `[0, 1]` when
`δ < min (u, 1 − u)`; the partition `0 < u < 1` has mesh width bigger than `δ` and `1{u ≤ ·}` is
constant on its blocks. -/
theorem skorokhodModulus_unitJump_eq_zero {u δ : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hδ : δ < min u (1 - u)) : skorokhodModulus (unitJump u) δ = 0 := by
  classical
  have hδu : δ < u := hδ.trans_le (min_le_left _ _)
  have hδ1 : δ < 1 - u := hδ.trans_le (min_le_right _ _)
  set A : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  set U : Icc (0 : ℝ) 1 := ⟨u, Ioo_subset_Icc_self hu⟩
  set B : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  have h1 : ∀ t : Icc (0 : ℝ) 1, ∃ p ∈ ({A, U, B} : Finset (Icc (0 : ℝ) 1)), p ≤ t :=
    fun t => ⟨A, by simp, Subtype.coe_le_coe.1 t.2.1⟩
  have h2 : ∀ t : Icc (0 : ℝ) 1, ∃ p ∈ ({A, U, B} : Finset (Icc (0 : ℝ) 1)), t ≤ p :=
    fun t => ⟨B, by simp, Subtype.coe_le_coe.1 t.2.2⟩
  have h3 : ∀ p ∈ ({A, U, B} : Finset (Icc (0 : ℝ) 1)), ∀ q ∈ ({A, U, B} : Finset _),
      p < q → δ < dist p q := by
    intro p hp q hq hpq
    have hpq' : (p : ℝ) < q := hpq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rw [dist_Icc_of_lt hpq']
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      simp only [A, U, B] at hpq' ⊢ <;> linarith [hu.1, hu.2]
  refine le_antisymm ((iInf₂_le ({A, U, B} : Finset (Icc (0 : ℝ) 1)) ⟨h1, h2, h3⟩).trans
    (iSup₂_le fun p hp => iSup₂_le fun t ht => ?_)) bot_le
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  have ht1 : (p : ℝ) ≤ t := ht.1
  rcases hp with rfl | rfl | rfl
  · have htu : (t : ℝ) < u := ht.2 U (by simp) (show (0 : ℝ) < u from hu.1)
    simp [unitJump, A, htu.not_ge, hu.1.not_ge]
  · have : u ≤ (t : ℝ) := ht1
    simp [unitJump, U, this]
  · have : t = B := Subtype.ext (le_antisymm t.2.2 ht1)
    rw [this, edist_self]

/-- **Non-vacuity of `totallyBounded_of_forall_skorokhodModulus_lt`**: the jumps `1{u ≤ ·}`,
`1/3 ≤ u ≤ 2/3`, form a totally bounded subset of `D[0, 1]` for the Skorokhod metric, although
any two of them are at uniform distance `1` (`exists_dist_unitJump_eq_one`). -/
theorem totallyBounded_unitJump :
    TotallyBounded (range fun u : Icc ((1 : ℝ) / 3) (2 / 3) =>
      SkorokhodSpace.mk (unitJump u) (isCadlag_unitJump u)) := by
  refine totallyBounded_of_forall_skorokhodModulus_lt (a := 0) (b := 1) one_pos
    (V := {0, 1}) ((Set.toFinite _).totallyBounded) ?_ fun ε hε => ⟨1 / 4, by norm_num, ?_⟩
  · rintro _ ⟨u, rfl⟩ t
    simp only [SkorokhodSpace.coe_mk, unitJump, indicator_apply, mem_ofPred_eq]
    split_ifs <;> simp
  · rintro _ ⟨u, rfl⟩
    have hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
    rw [SkorokhodSpace.coe_mk, skorokhodModulus_unitJump_eq_zero hu
      (lt_min (by linarith [u.2.1]) (by linarith [u.2.2]))]
    exact ENNReal.ofReal_pos.2 hε

end Example

/-! ### The Skorokhod metric is not complete -/

section NotComplete

/-- Composition with a map that does not increase distances does not increase the Skorokhod
distance. -/
theorem skorokhodEDist_comp_le {T E F : Type*} [LinearOrder T] [PseudoEMetricSpace T]
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] {f : E → F}
    (hf : ∀ x y, edist (f x) (f y) ≤ edist x y) (z w : T → E) :
    skorokhodEDist (f ∘ z) (f ∘ w) ≤ skorokhodEDist z w :=
  le_iInf fun φ => (skorokhodEDist_le _ _ φ).trans
    (max_le_max le_rfl (iSup_mono fun _ => hf _ _))

/-- The jump function `x ↦ 1{x < c}` on `[0, 1]`. -/
private noncomputable def downJump (c : ℝ) : Icc (0 : ℝ) 1 → ℝ := fun x => 1 - unitJump c x

private theorem isCadlag_downJump (c : ℝ) : IsCadlag (downJump c) :=
  (IsCadlag.const : IsCadlag fun _ : Icc (0 : ℝ) 1 => (1 : ℝ)).sub (isCadlag_unitJump c)

private theorem skorokhodEDist_downJump_le {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    skorokhodEDist (downJump u) (downJump v) ≤ ENNReal.ofReal |u - v| := by
  refine (skorokhodEDist_comp_le (f := fun x : ℝ => 1 - x) (fun x y => ?_) _ _).trans
    (skorokhodEDist_unitJump_le hu hv)
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    show 1 - x - (1 - y) = -(x - y) by ring, abs_neg]

/-- **Problem 1.14.7** (p. 108): `D[0, 1]` is not complete for the Skorokhod metric. The jumps
`1{x < 2^{-(n+2)}}` form a Cauchy sequence; a limit would equal `1` at `0` (the coordinate at the
left endpoint is continuous) and `0` on `(0, 1]`, so it would not be right-continuous at `0`. -/
theorem not_completeSpace_skorokhodSpace_Icc :
    ¬ CompleteSpace (SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) := by
  intro hcomp
  set c : ℕ → ℝ := fun n => 1 / 2 ^ (n + 2) with hc
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  have hc1 : ∀ n, c n < 1 := fun n => by
    rw [hc, div_lt_one (by positivity)]
    exact one_lt_pow₀ one_lt_two (by omega)
  have hcI : ∀ n, c n ∈ Ioo (0 : ℝ) 1 := fun n => ⟨hc0 n, hc1 n⟩
  set z : ℕ → SkorokhodSpace (Icc (0 : ℝ) 1) ℝ := fun n =>
    SkorokhodSpace.mk (downJump (c n)) (isCadlag_downJump _) with hz
  have hcs : CauchySeq z := by
    refine cauchySeq_of_le_geometric_two (C := 1 / 2) fun n => ?_
    rw [SkorokhodSpace.dist_eq]
    have h := skorokhodEDist_downJump_le (hcI n) (hcI (n + 1))
    have hle : |c n - c (n + 1)| ≤ 1 / 2 / 2 / 2 ^ n := by
      have h1 : c (n + 1) ≤ c n := by
        rw [hc]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
      rw [abs_of_nonneg (sub_nonneg.2 h1)]
      have : c n = 1 / 2 / 2 / 2 ^ n := by rw [hc]; field_simp; ring
      linarith [hc0 (n + 1)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (ENNReal.ofReal_le_ofReal hle))
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcs
  have hy' : Tendsto (fun n => skorokhodEDist (downJump (c n)) y) atTop (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 hy
  set A : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  -- the value at `0` is `1`
  have hyA : y A = 1 := by
    have hle : ∀ n, edist (1 : ℝ) (y A) ≤ skorokhodEDist (downJump (c n)) y := fun n => by
      have := edist_apply_le_skorokhodEDist (t := A)
        (Or.inr fun u => Subtype.coe_le_coe.1 u.2.1) (downJump (c n)) y
      have hval : downJump (c n) A = 1 := by
        simp [downJump, unitJump, A, (hc0 n).not_ge]
      rwa [hval] at this
    have := ge_of_tendsto' hy' hle
    exact (edist_eq_zero.1 (le_antisymm this bot_le)).symm
  -- the values on `(0, 1]` are `0`
  have hypos : ∀ t : Icc (0 : ℝ) 1, 0 < (t : ℝ) → y t = 0 := by
    intro t ht
    refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    set ε' := min ε ((t : ℝ) / 2)
    have hε' : 0 < ε' := lt_min hε (by positivity)
    have hcn : Tendsto c atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num)
        (by norm_num)
      refine (this.comp (tendsto_add_atTop_nat 2)).congr fun n => ?_
      simp [hc]
    obtain ⟨n, hn1, hn2⟩ := ((hy'.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε'))).and
      (hcn.eventually (gt_mem_nhds (half_pos ht)))).exists
    obtain ⟨φ, hφ1, hφ2⟩ := exists_of_skorokhodEDist_lt hn1
    have hφt : dist (φ t) t < ε' := edist_lt_ofReal.1
      ((le_iSup (fun s => edist (φ s) s) t).trans_lt hφ1)
    have hφt' : c n ≤ (φ t : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hφt
      linarith [min_le_right ε ((t : ℝ) / 2)]
    have hval : downJump (c n) (φ t) = 0 := by
      simp [downJump, unitJump, hφt']
    have := edist_lt_ofReal.1 (hφ2 t)
    rw [hval, dist_comm] at this
    exact (this.le.trans (min_le_left _ _))
  -- contradiction with right-continuity at `0`
  have hrc := y.isCadlag.isRightContinuous A
  have hU : {s : Icc (0 : ℝ) 1 | dist (y s) (y A) < 1 / 2} ∈ 𝓝[>] A :=
    hrc (Metric.ball_mem_nhds (y A) (show (0 : ℝ) < 1 / 2 by norm_num))
  set B : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  have hAB : A < B := Subtype.coe_lt_coe.1 (show (0 : ℝ) < 1 from one_pos)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hAB).1 hU
  have hu0 : (0 : ℝ) < u := hu
  set s : Icc (0 : ℝ) 1 := ⟨(u : ℝ) / 2, by positivity, by linarith [u.2.2]⟩
  have hs : s ∈ Ioo A u := ⟨Subtype.coe_lt_coe.1 (show (0 : ℝ) < (u : ℝ) / 2 by positivity),
    Subtype.coe_lt_coe.1 (show (u : ℝ) / 2 < u by linarith)⟩
  have h1 := hsub hs
  simp only [mem_ofPred_eq, hyA, hypos s (show (0 : ℝ) < (u : ℝ) / 2 by positivity),
    Real.dist_eq] at h1
  norm_num at h1

end NotComplete

end EmpiricalProcess
