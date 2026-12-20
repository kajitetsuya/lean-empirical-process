/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The space `ℓ^∞(T)` and tightness through partitioning

van der Vaart and Wellner (2023), §1.5. `ℓ^∞(T)` is the space of bounded real functions on an
arbitrary set `T` with the uniform norm (p. 33); here it is Mathlib's `lp (fun _ : T => ℝ) ∞`,
with its Borel σ-field.

## Main declarations

* `LInf T`; `abs_apply_sub_le`: coordinates are `1`-Lipschitz.
* `isCompact_iInter_of_cover` and `exists_iInter_le_subset_thickening`: the compactness argument
  in the proof of Theorem 1.5.6 (p. 35), for decreasing intersections of closed sets that are
  covered by finitely many balls of radii tending to zero.
* `asymptoticallyTight_of_partition`: **Theorem 1.5.6** (p. 35), sufficiency — a net in `ℓ^∞(T)`
  whose coordinates are asymptotically tight and whose oscillation over the pieces of finite
  covers of `T` is asymptotically small is asymptotically tight. Covers replace partitions;
  this is a (trivially) stronger statement.
* `asymptoticallyTight_of_equicontinuous`: **Theorem 1.5.7** (p. 36), sufficiency, for a
  totally bounded pseudometric on `T`.

The necessity directions of Theorems 1.5.6 and 1.5.7 are in `Weak.BoundedFunctions`;
sufficiency for semimetrics given as functions is in `Weak.TightnessSemimetric`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

/-- `ℓ^∞(T)`: the bounded real functions on `T` with the uniform norm (p. 33). -/
noncomputable abbrev LInf (T : Type*) := lp (fun _ : T => ℝ) ∞

noncomputable instance (T : Type*) : MeasurableSpace (LInf T) := borel _

instance (T : Type*) : BorelSpace (LInf T) := ⟨rfl⟩

/-- Coordinates of `ℓ^∞(T)` are `1`-Lipschitz. -/
theorem abs_apply_sub_le {T : Type*} (z w : LInf T) (t : T) : |z t - w t| ≤ ‖z - w‖ := by
  have := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) t
  simpa [Real.norm_eq_abs] using this

theorem abs_apply_le_norm {T : Type*} (z : LInf T) (t : T) : |z t| ≤ ‖z‖ := by
  simpa using abs_apply_sub_le z 0 t

/-- Pointwise convergence from convergence in `ℓ^∞(T)`. -/
theorem tendsto_apply_of_tendsto_linf {T ι : Type*} {l : Filter ι} {u : ι → LInf T}
    {f : LInf T} (hu : Filter.Tendsto u l (nhds f)) (x : T) :
    Filter.Tendsto (fun i => u i x) l (nhds (f x)) := by
  have h : Filter.Tendsto (fun i => ‖u i - f‖) l (nhds 0) := by
    simpa using (hu.sub_const f).norm
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun i => ?_) h)
  rw [Real.norm_eq_abs]
  exact abs_apply_sub_le _ _ x

/-! ### Compactness of decreasing intersections -/

section Compact

variable {E : Type*} [PseudoMetricSpace E]

/-- A set covered, for every `j`, by finitely many closed balls of radius `r j → 0` is totally
bounded. -/
theorem totallyBounded_of_cover {S : Set E} {Z : ℕ → Finset E} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hS : ∀ j, S ⊆ ⋃ z ∈ Z j, closedBall z (r j)) :
    TotallyBounded S := by
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := ((hr.eventually (gt_mem_nhds hε))).exists
  refine ⟨Z j, (Z j).finite_toSet, (hS j).trans ?_⟩
  exact iUnion₂_mono fun z _ => closedBall_subset_ball hj

variable [CompleteSpace E]

/-- **The compact of Theorem 1.5.6** (p. 35): an intersection of closed sets `K j`, each covered
by finitely many closed balls of radius `r j → 0`, is compact. -/
theorem isCompact_iInter_of_cover {K : ℕ → Set E} (hK : ∀ j, IsClosed (K j)) {Z : ℕ → Finset E}
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hZ : ∀ j, K j ⊆ ⋃ z ∈ Z j, closedBall z (r j)) :
    IsCompact (⋂ j, K j) :=
  isCompact_iff_totallyBounded_isComplete.2
    ⟨totallyBounded_of_cover hr fun j => (iInter_subset _ j).trans (hZ j),
      (isClosed_iInter hK).isComplete⟩

/-- **The enlargement step of Theorem 1.5.6** (p. 35): under the hypotheses of
`isCompact_iInter_of_cover`, for every `δ > 0` some finite intersection `⋂_{i ≤ m} K i` lies in
the `δ`-enlargement of `⋂ i, K i`. -/
theorem exists_iInter_le_subset_thickening {K : ℕ → Set E} (hK : ∀ j, IsClosed (K j))
    {Z : ℕ → Finset E} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hZ : ∀ j, K j ⊆ ⋃ z ∈ Z j, closedBall z (r j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m, (⋂ i ∈ Finset.range (m + 1), K i) ⊆ thickening δ (⋂ j, K j) := by
  by_contra hcon
  push Not at hcon
  have hex : ∀ m, ∃ z, z ∈ (⋂ i ∈ Finset.range (m + 1), K i) ∧ z ∉ thickening δ (⋂ j, K j) :=
    fun m => not_subset.1 (hcon m)
  choose z hzK hzδ using hex
  have hzj : ∀ j m, j ≤ m → z m ∈ K j := fun j m hjm =>
    mem_iInter₂.1 (hzK m) j (Finset.mem_range.2 (Nat.lt_succ_of_le hjm))
  -- the range of `z` is totally bounded
  have htb : TotallyBounded (range z) := by
    refine Metric.totallyBounded_iff.2 fun ε hε => ?_
    obtain ⟨j, hj⟩ := ((hr.eventually (gt_mem_nhds hε))).exists
    refine ⟨(Z j : Set E) ∪ z '' Iio j, (Z j).finite_toSet.union ((finite_Iio j).image z), ?_⟩
    rintro _ ⟨m, rfl⟩
    rcases lt_or_ge m j with hmj | hjm
    · exact mem_iUnion₂.2 ⟨z m, Or.inr ⟨m, hmj, rfl⟩, mem_ball_self hε⟩
    · obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (hZ j (hzj j m hjm))
      exact mem_iUnion₂.2 ⟨c, Or.inl hc, closedBall_subset_ball hj hzc⟩
  have hcpt : IsCompact (closure (range z)) :=
    isCompact_iff_totallyBounded_isComplete.2 ⟨htb.closure, isClosed_closure.isComplete⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq
    (fun n => subset_closure (mem_range_self (f := z) n) : ∀ n, z n ∈ closure (range z))
  have ha : a ∈ ⋂ j, K j := by
    refine mem_iInter.2 fun j => (hK j).mem_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    exact hzj j (φ n) (hn.trans (hφ.id_le n))
  obtain ⟨n, hn⟩ := (hlim.eventually (ball_mem_nhds a hδ)).exists
  exact hzδ (φ n) (mem_thickening_iff.2 ⟨a, ha, mem_ball.1 hn⟩)

end Compact

/-! ### `limsup` of outer probabilities -/

section Limsup

variable {ι : Type*} {l : Filter ι}

theorem limsup_add_le_ennreal (u v : ι → ℝ≥0∞) :
    limsup (fun i => u i + v i) l ≤ limsup u l + limsup v l := by
  by_cases hu : limsup u l = ⊤
  · rw [hu, top_add]; exact le_top
  by_cases hv : limsup v l = ⊤
  · rw [hv, add_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ≥0∞) < (ε / 2 : NNReal) := by
    exact_mod_cast half_pos hε
  have h1 : ∀ᶠ i in l, u i < limsup u l + (ε / 2 : NNReal) :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hu hε2.ne')
  have h2 : ∀ᶠ i in l, v i < limsup v l + (ε / 2 : NNReal) :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv hε2.ne')
  calc limsup (fun i => u i + v i) l
      ≤ (limsup u l + (ε / 2 : NNReal)) + (limsup v l + (ε / 2 : NNReal)) :=
        limsup_le_of_le (h := (h1.and h2).mono fun i hi => add_le_add hi.1.le hi.2.le)
    _ = limsup u l + limsup v l + ε := by
        rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

theorem limsup_sum_le_ennreal {κ : Type*} (s : Finset κ) (u : κ → ι → ℝ≥0∞) :
    limsup (fun i => ∑ j ∈ s, u j i) l ≤ ∑ j ∈ s, limsup (u j) l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact limsup_le_of_le (h := Eventually.of_forall fun _ => le_rfl)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (limsup_add_le_ennreal _ _).trans (add_le_add le_rfl ih)

theorem limsup_mono_ennreal {u v : ι → ℝ≥0∞} (h : ∀ i, u i ≤ v i) : limsup u l ≤ limsup v l :=
  limsup_le_limsup (Eventually.of_forall h)

end Limsup

/-! ### Step functions on finite covers -/

section Steps

variable {T : Type*} [Nonempty T]

/-- A step function, constant `ε vⱼ` on the piece chosen for each point of a finite cover. -/
noncomputable def stepFun {k : ℕ} (jf : T → Fin k) (ε : ℝ) (v : Fin k → ℤ) : LInf T :=
  ⟨fun t => ε * v (jf t), by
    refine memℓp_infty_iff.2 ⟨|ε| * ∑ j, |(v j : ℝ)|, ?_⟩
    rintro _ ⟨t, rfl⟩
    simp only [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
    exact Finset.single_le_sum (f := fun j => |(v j : ℝ)|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ (jf t))⟩

omit [Nonempty T] in
theorem stepFun_apply {k : ℕ} (jf : T → Fin k) (ε : ℝ) (v : Fin k → ℤ) (t : T) :
    stepFun jf ε v t = ε * v (jf t) := rfl

/-- **Step approximation** (proof of Theorem 1.5.6, p. 35): a function with `‖z‖ ≤ M` whose
oscillation on every piece of a finite cover is at most `ε` is within `2ε` of a step function
with integer levels in `[−N − 1, N]`, `N = ⌈M/ε⌉`. -/
theorem exists_stepFun_near {k : ℕ} {P : Fin k → Set T} (hcov : ∀ t, ∃ j, t ∈ P j) {ε M : ℝ}
    (hε : 0 < ε) (z : LInf T) (hz : ‖z‖ ≤ M)
    (hosc : ∀ j, ∀ s ∈ P j, ∀ t ∈ P j, |z s - z t| ≤ ε) :
    ∃ v ∈ Fintype.piFinset fun _ : Fin k => Finset.Icc (-(⌈M / ε⌉₊ : ℤ) - 1) ⌈M / ε⌉₊,
      ‖z - stepFun (fun t => (hcov t).choose) ε v‖ ≤ 2 * ε := by
  classical
  set jf : T → Fin k := fun t => (hcov t).choose
  let c : Fin k → T := fun j => if h : (P j).Nonempty then h.some else Classical.arbitrary T
  have hc : ∀ t, c (jf t) ∈ P (jf t) := fun t => by
    have h : (P (jf t)).Nonempty := ⟨t, (hcov t).choose_spec⟩
    simp only [c]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact h.some_mem
  set v : Fin k → ℤ := fun j => ⌊z (c j) / ε⌋
  have hzc : ∀ j, |z (c j)| ≤ M := fun j => (abs_apply_le_norm z (c j)).trans hz
  refine ⟨v, Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · have h0 : -M ≤ z (c j) := by linarith [neg_abs_le (z (c j)), hzc j]
    have h1 : -(M / ε) ≤ z (c j) / ε := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right h0 hε.le
    have h2 : (⌈M / ε⌉₊ : ℝ) ≥ M / ε := Nat.le_ceil _
    have h3 : (-(⌈M / ε⌉₊ : ℤ) - 1 : ℝ) ≤ ⌊z (c j) / ε⌋ := by
      have := Int.lt_floor_add_one (z (c j) / ε)
      push_cast; linarith
    exact_mod_cast h3
  · have h1 : z (c j) / ε ≤ M / ε :=
      div_le_div_of_nonneg_right ((le_abs_self _).trans (hzc j)) hε.le
    have h2 : (⌈M / ε⌉₊ : ℝ) ≥ M / ε := Nat.le_ceil _
    have h3 : (⌊z (c j) / ε⌋ : ℝ) ≤ (⌈M / ε⌉₊ : ℤ) := by
      have := Int.floor_le (z (c j) / ε)
      push_cast; linarith
    exact_mod_cast h3
  · refine lp.norm_le_of_forall_le (by positivity) fun t => ?_
    rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply, stepFun_apply]
    have hf1 := Int.floor_le (z (c (jf t)) / ε)
    have hf2 := Int.lt_floor_add_one (z (c (jf t)) / ε)
    have hm1 : ε * ⌊z (c (jf t)) / ε⌋ ≤ z (c (jf t)) := by
      have := mul_le_mul_of_nonneg_left hf1 hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    have hm2 : z (c (jf t)) < ε * ⌊z (c (jf t)) / ε⌋ + ε := by
      have := mul_lt_mul_of_pos_left hf2 hε
      rw [mul_div_cancel₀ _ hε.ne', mul_add, mul_one] at this
      exact this
    have hos := hosc (jf t) t (hcov t).choose_spec (c (jf t)) (hc t)
    rw [abs_le] at hos ⊢
    constructor <;> linarith [hos.1, hos.2]

/-- **The compacts of Theorem 1.5.6** (p. 35): from finite covers `P m` of `T` and radii
`ε m → 0`, closed sets `K m`, each a finite union of closed balls of radius `2 ε m`, containing
every `z` with `‖z‖ ≤ M` whose oscillation on the pieces of `P m` is at most `ε m`. -/
theorem exists_closed_cover_of_covers (M : ℝ) {ε : ℕ → ℝ} (hε : ∀ m, 0 < ε m)
    {k : ℕ → ℕ} {P : ∀ m, Fin (k m) → Set T} (hcov : ∀ m t, ∃ j, t ∈ P m j) :
    ∃ (K : ℕ → Set (LInf T)) (Z : ℕ → Finset (LInf T)), (∀ m, IsClosed (K m)) ∧
      (∀ m, K m ⊆ ⋃ z ∈ Z m, closedBall z (2 * ε m)) ∧
      ∀ m (z : LInf T), ‖z‖ ≤ M → (∀ j, ∀ s ∈ P m j, ∀ t ∈ P m j, |z s - z t| ≤ ε m) →
        z ∈ K m := by
  classical
  let Z : ℕ → Finset (LInf T) := fun m =>
    (Fintype.piFinset fun _ : Fin (k m) => Finset.Icc (-(⌈M / ε m⌉₊ : ℤ) - 1) ⌈M / ε m⌉₊).image
      (stepFun (fun t => (hcov m t).choose) (ε m))
  refine ⟨fun m => ⋃ z ∈ Z m, closedBall z (2 * ε m), Z, fun m => ?_, fun m => le_rfl,
    fun m z hz hosc => ?_⟩
  · exact (Z m).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall
  · obtain ⟨v, hv, hzv⟩ := exists_stepFun_near (hcov m) (hε m) z hz hosc
    refine mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hv, ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    exact hzv

end Steps

/-! ### Theorem 1.5.6: tightness through partitioning -/

section Partition

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {T : Type*} {X : ∀ i, Ω i → LInf T}

/-- The event that some piece of the cover `P` carries an oscillation larger than `ε`. -/
def OscEvent {k : ℕ} (P : Fin k → Set T) (ε : ℝ) (z : LInf T) : Prop :=
  ∃ j, ∃ s ∈ P j, ∃ t ∈ P j, ε < |z s - z t|

/-- The finite-approximation condition (1.5.5) (p. 34), with finite covers of `T` (a partition
is a special case): for all `ε, η > 0` some finite cover has
`limsup P*(sup_j sup_{s,t ∈ Tⱼ} |Xα(s) − Xα(t)| > ε) < η`. -/
def PartitionCondition (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → LInf T) (l : Filter ι) :
    Prop :=
  ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ (k : ℕ) (P : Fin k → Set T), (∀ t, ∃ j, t ∈ P j) ∧
    limsup (fun i => μ i {ω | OscEvent P ε (X i ω)}) l < ENNReal.ofReal η

omit [∀ i, MeasurableSpace (Ω i)] in
theorem not_oscEvent {k : ℕ} {P : Fin k → Set T} {ε : ℝ} {z : LInf T} (h : ¬ OscEvent P ε z) :
    ∀ j, ∀ s ∈ P j, ∀ t ∈ P j, |z s - z t| ≤ ε := by
  intro j s hs t ht
  by_contra hlt
  exact h ⟨j, s, hs, t, ht, not_le.1 hlt⟩

/-- The norm of a net with asymptotically tight coordinates and condition (1.5.5) is
asymptotically bounded (proof of Theorem 1.5.6, p. 35). -/
theorem exists_limsup_norm_le [Nonempty T]
    (hcoord : ∀ t, AsymptoticallyTight μ (fun i ω => X i ω t) l)
    (hpart : PartitionCondition μ X l) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ M : ℝ, 0 ≤ M ∧ limsup (fun i => μ i {ω | M < ‖X i ω‖}) l ≤ ENNReal.ofReal ζ := by
  classical
  obtain ⟨k, P, hcov, hosc⟩ := hpart 1 (ζ / 2) one_pos (half_pos hζ)
  let c : Fin k → T := fun j => if h : (P j).Nonempty then h.some else Classical.arbitrary T
  have hc : ∀ t, c (hcov t).choose ∈ P (hcov t).choose := fun t => by
    have h : (P (hcov t).choose).Nonempty := ⟨t, (hcov t).choose_spec⟩
    simp only [c]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact h.some_mem
  set η' : ℝ := ζ / (2 * (k + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  have hK := fun j => hcoord (c j) η' hη'0
  choose K hKc hKlim using hK
  have hR := fun j => (hKc j).isBounded.subset_closedBall (0 : ℝ)
  choose R hR using hR
  set M : ℝ := ∑ j, |R j| + 2 with hMdef
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M, hM0, ?_⟩
  -- the inclusion
  have hsub : ∀ i, {ω | M < ‖X i ω‖} ⊆ {ω | OscEvent P 1 (X i ω)} ∪
      ⋃ j, {ω | X i ω (c j) ∉ thickening 1 (K j)} := by
    intro i ω hω
    by_contra hout
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_exists, not_not] at hout
    obtain ⟨hno, hin⟩ := hout
    have hgood := not_oscEvent hno
    have hcb : ∀ j, |X i ω (c j)| ≤ |R j| + 1 := by
      intro j
      obtain ⟨y, hy, hdy⟩ := mem_thickening_iff.1 (hin j)
      have hy' := hR j hy
      rw [mem_closedBall, Real.dist_eq, sub_zero] at hy'
      rw [Real.dist_eq] at hdy
      calc |X i ω (c j)| ≤ |X i ω (c j) - y| + |y| := by
            have := abs_sub_abs_le_abs_sub (X i ω (c j)) y; linarith
        _ ≤ 1 + |R j| := add_le_add hdy.le (hy'.trans (le_abs_self _))
        _ = |R j| + 1 := add_comm _ _
    have hle : ‖X i ω‖ ≤ M := by
      refine lp.norm_le_of_forall_le hM0 fun t => ?_
      rw [Real.norm_eq_abs]
      set j := (hcov t).choose
      have h1 := hgood j t (hcov t).choose_spec (c j) (hc t)
      have h2 := hcb j
      have h3 : |R j| ≤ ∑ j', |R j'| :=
        Finset.single_le_sum (f := fun j' => |R j'|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      calc |X i ω t| ≤ |X i ω t - X i ω (c j)| + |X i ω (c j)| := by
            have := abs_sub_abs_le_abs_sub (X i ω t) (X i ω (c j)); linarith
        _ ≤ M := by rw [hMdef]; linarith
    exact (not_lt.2 hle) hω
  -- the limsup bound
  calc limsup (fun i => μ i {ω | M < ‖X i ω‖}) l
      ≤ limsup (fun i => μ i {ω | OscEvent P 1 (X i ω)} +
          ∑ j, μ i {ω | X i ω (c j) ∉ thickening 1 (K j)}) l := by
        refine limsup_mono_ennreal fun i => (measure_mono (hsub i)).trans ?_
        exact (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
    _ ≤ limsup (fun i => μ i {ω | OscEvent P 1 (X i ω)}) l +
          ∑ j, limsup (fun i => μ i {ω | X i ω (c j) ∉ thickening 1 (K j)}) l :=
        (limsup_add_le_ennreal _ _).trans (add_le_add le_rfl (limsup_sum_le_ennreal _ _))
    _ ≤ ENNReal.ofReal (ζ / 2) + ∑ _j : Fin k, ENNReal.ofReal η' :=
        add_le_add hosc.le (Finset.sum_le_sum fun j _ => hKlim j 1 one_pos)
    _ ≤ ENNReal.ofReal ζ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hη']
        have hk : (k : ℝ) / (k + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        have : (k : ℝ) * (ζ / (2 * (k + 1))) = ζ / 2 * ((k : ℝ) / (k + 1)) := by
          field_simp
        rw [this]
        nlinarith

/-- **Theorem 1.5.6, sufficiency** (p. 35): a net `Xα : Ωα → ℓ^∞(T)` whose coordinates are
asymptotically tight in `ℝ` and which satisfies the finite-approximation condition (1.5.5) is
asymptotically tight. -/
theorem asymptoticallyTight_of_partition
    (hcoord : ∀ t, AsymptoticallyTight μ (fun i ω => X i ω t) l)
    (hpart : PartitionCondition μ X l) : AsymptoticallyTight μ X l := by
  classical
  intro ε₀ hε₀
  rcases isEmpty_or_nonempty T with hT | hT
  · -- `ℓ^∞(∅) = {0}`
    refine ⟨{0}, isCompact_singleton, fun δ hδ => ?_⟩
    have : ∀ i, {ω | X i ω ∉ thickening δ ({0} : Set (LInf T))} = ∅ := by
      intro i
      refine eq_empty_of_forall_notMem fun ω hω => hω ?_
      refine mem_thickening_iff.2 ⟨0, rfl, ?_⟩
      rw [dist_eq_norm, sub_zero]
      exact lt_of_le_of_lt (lp.norm_le_of_forall_le le_rfl fun t => isEmptyElim t) hδ
    simp only [this, measure_empty]
    exact (limsup_le_of_le (h := Eventually.of_forall fun _ => le_rfl)).trans zero_le
  set ζ := ε₀ / 2 with hζdef
  have hζ : 0 < ζ := half_pos hε₀
  obtain ⟨M, hM0, hMlim⟩ := exists_limsup_norm_le hcoord hpart hζ
  set e : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hedef
  have he : ∀ m, 0 < e m := fun m => by positivity
  set η : ℕ → ℝ := fun m => ζ / 4 * (1 / 2) ^ m with hηdef
  have hη : ∀ m, 0 < η m := fun m => by positivity
  have hp := fun m => hpart (e m) (η m) (he m) (hη m)
  choose k P hcov hosc using hp
  obtain ⟨K, Z, hKc, hKZ, hKmem⟩ := exists_closed_cover_of_covers M he hcov
  have hr : Tendsto (fun m => 2 * e m) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
    simpa [hedef] using this
  refine ⟨⋂ m, K m, isCompact_iInter_of_cover hKc hr hKZ, fun δ hδ => ?_⟩
  obtain ⟨m, hm⟩ := exists_iInter_le_subset_thickening hKc hr hKZ hδ
  have hsub : ∀ i, {ω | X i ω ∉ thickening δ (⋂ j, K j)} ⊆ {ω | M < ‖X i ω‖} ∪
      ⋃ q ∈ Finset.range (m + 1), {ω | OscEvent (P q) (e q) (X i ω)} := by
    intro i ω hω
    by_contra hout
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_exists, not_lt] at hout
    obtain ⟨hnorm, hno⟩ := hout
    refine hω (hm (mem_iInter₂.2 fun q hq => hKmem q _ hnorm (not_oscEvent ?_)))
    exact fun h => hno q hq h
  calc limsup (fun i => μ i {ω | X i ω ∉ thickening δ (⋂ j, K j)}) l
      ≤ limsup (fun i => μ i {ω | M < ‖X i ω‖} +
          ∑ q ∈ Finset.range (m + 1), μ i {ω | OscEvent (P q) (e q) (X i ω)}) l := by
        refine limsup_mono_ennreal fun i => (measure_mono (hsub i)).trans ?_
        exact (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ limsup (fun i => μ i {ω | M < ‖X i ω‖}) l +
          ∑ q ∈ Finset.range (m + 1),
            limsup (fun i => μ i {ω | OscEvent (P q) (e q) (X i ω)}) l :=
        (limsup_add_le_ennreal _ _).trans (add_le_add le_rfl (limsup_sum_le_ennreal _ _))
    _ ≤ ENNReal.ofReal ζ + ∑ q ∈ Finset.range (m + 1), ENNReal.ofReal (η q) :=
        add_le_add hMlim (Finset.sum_le_sum fun q _ => (hosc q).le)
    _ ≤ ENNReal.ofReal ε₀ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => (hη q).le,
          ← ENNReal.ofReal_add hζ.le (Finset.sum_nonneg fun q _ => (hη q).le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hg := sum_geometric_two_le (m + 1)
        have : ∑ q ∈ Finset.range (m + 1), η q =
            ζ / 4 * ∑ q ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ q := by
          rw [Finset.mul_sum]
        rw [this, hζdef]
        nlinarith

end Partition

/-! ### Theorem 1.5.7: tightness through equicontinuity -/

section Equicontinuity

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {T : Type*} [PseudoMetricSpace T] {X : ∀ i, Ω i → LInf T}

/-- **Asymptotic uniform equicontinuity in probability** (p. 36) for the semimetric of `T`:
for all `ε, η > 0` there is `δ > 0` with
`limsup P*(sup_{ρ(s,t) < δ} |Xα(s) − Xα(t)| > ε) < η`. -/
def AsymptoticallyEquicontinuous (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → LInf T)
    (l : Filter ι) : Prop :=
  ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
    limsup (fun i => μ i {ω | ∃ s t, dist s t < δ ∧ ε < |X i ω s - X i ω t|}) l <
      ENNReal.ofReal η

/-- **Theorem 1.5.7, sufficiency** (p. 36): if `T` is totally bounded, the coordinates are
asymptotically tight, and the net is asymptotically uniformly equicontinuous in probability,
then it is asymptotically tight. The proof covers `T` by finitely many balls of radius `δ/2` and
applies Theorem 1.5.6. -/
theorem asymptoticallyTight_of_equicontinuous (hT : TotallyBounded (univ : Set T))
    (hcoord : ∀ t, AsymptoticallyTight μ (fun i ω => X i ω t) l)
    (heq : AsymptoticallyEquicontinuous μ X l) : AsymptoticallyTight μ X l := by
  classical
  refine asymptoticallyTight_of_partition hcoord fun ε η hε hη => ?_
  obtain ⟨δ, hδ, hlim⟩ := heq ε η hε hη
  obtain ⟨u, hu, hcov⟩ := Metric.totallyBounded_iff.1 hT (δ / 2) (half_pos hδ)
  set S := hu.toFinset
  let e := S.equivFin
  refine ⟨S.card, fun j => ball (e.symm j : T) (δ / 2), fun t => ?_, lt_of_le_of_lt ?_ hlim⟩
  · obtain ⟨s, hs, hts⟩ := mem_iUnion₂.1 (hcov (mem_univ t))
    exact ⟨e ⟨s, hu.mem_toFinset.2 hs⟩, by simpa using hts⟩
  · refine limsup_mono_ennreal fun i => measure_mono fun ω hω => ?_
    obtain ⟨j, s, hs, t, ht, hst⟩ := hω
    refine ⟨s, t, ?_, hst⟩
    calc dist s t ≤ dist s (e.symm j) + dist t (e.symm j) := dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (mem_ball.1 hs) (mem_ball.1 ht)
      _ = δ := add_halves δ

end Equicontinuity

end EmpiricalProcess
