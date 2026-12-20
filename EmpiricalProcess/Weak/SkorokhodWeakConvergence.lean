/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodCompactness
import EmpiricalProcess.Weak.Prohorov
import EmpiricalProcess.Weak.LInfty
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Weak convergence and tightness in `D[a, b]`

van der Vaart and Wellner (2023), §1.14.1 (pp. 83–87) and Problems 1.14.4, 1.14.5 and 1.14.10
(pp. 108–109): laws on `D[a, b]` are determined by their marginals on a dense set, Theorem 1.14.2
as an equivalence, Theorem 1.14.5 for nets of arbitrary maps, and the problems on coordinate
projections, addition and the jump times of compact sets.

## Main declarations

* `measure_eq_of_map_apply_eq`: finite Borel measures on `D[a, b]` are determined by their
  finite-dimensional marginals on any dense set `S` containing `b` (proof of Theorem 1.14.2,
  p. 84); `borel_skorokhodSpace_Icc_eq_iSup_dense`: the coordinates in `S` generate the Borel
  σ-field (a refinement of Lemma 1.14.1).
* `asymptoticallyMeasurable_skorokhodSpace_of_marginals`: an asymptotically tight net in
  `D[a, b]` whose marginals on a dense set containing `b` are asymptotically measurable is
  asymptotically measurable (needed for Prohorov's theorem in Theorem 1.14.2; not stated in the
  book).
* `exists_weakConv_skorokhodSpace_of_marginals`, `weakConv_skorokhodSpace_iff`:
  **Theorem 1.14.2** with **Addendum 1.14.3** (p. 84), for marginal sets with countable
  complement; `continuityTimes`, `countable_compl_continuityTimes`: the addendum's set.
* `AsymptoticallyTight.apply_skorokhodSpace`, `AsymptoticallyTight.limsup_skorokhodModulus_lt`,
  `asymptoticallyTight_skorokhodSpace_of_skorokhodModulus`,
  `asymptoticallyTight_skorokhodSpace_iff`: **Theorem 1.14.5** (pp. 85–87) for nets of
  arbitrary maps; `AsymptoticallyTight.iSup_dist_apply`: its last sentence.
* `totallyBounded_iUnion_range_of_isCompact`: the values of a compact set of cadlag functions
  form a totally bounded set; `exists_forall_mem_thickening_skorokhodModulus_lt`: `w'` is
  uniformly small near a compact set; `exists_grid_mem_dense`, `edist_gridStepSkorokhod_le`:
  grids through a dense set and the step-function approximation of (1.14.7).
* `continuousAt_skorokhodSpace_apply_iff`: **Problem 1.14.4 (i)** (p. 108), both directions.
* `measurable_skorokhodAdd`, `continuousAt_skorokhodAdd`, `not_continuousAt_skorokhodAdd`:
  **Problem 1.14.5** (p. 108).
* `not_countable_iUnion_jumps_of_isCompact`: **Problem 1.14.10** (p. 109) is false.
* Non-vacuity: the jumps `1{1/2 + 1/(n + 8) ≤ ·}` in `D[0, 1]` are asymptotically tight by
  Theorem 1.14.5 and converge weakly to the jump at `1/2` by Theorem 1.14.2, with marginal
  convergence off `1/2` only.

## Conventions and deviations

* The time set is `[a, b]` with `a < b` (the book: `[0, 1]`); the values lie in a metric space
  (the book: `ℝ`), separable for the statements about laws and σ-fields, complete for
  compactness. The necessity parts of Theorem 1.14.5, its last sentence and the continuity part
  of Problem 1.14.5 are proved for any compact linear order with a metric inducing its topology
  as time set.
* Theorem 1.14.2: the "if" direction is proved here for marginal sets `S ∋ b` whose complement
  is countable (as for the addendum's set); the book's form, for every dense `S ∋ b`, is
  `weakConv_skorokhodSpace_iff_dense` in `EmpiricalProcess.Weak.SkorokhodDenseMarginals`. Every
  weak limit point along an ultrafilter has the given marginal limits at its own continuity
  times in `S`, a set with countable complement, hence dense; so all limit points agree.
  Asymptotic measurability, which Prohorov's theorem needs, is derived from the marginals
  (`asymptoticallyMeasurable_skorokhodSpace_of_marginals`). In `weakConv_skorokhodSpace_iff` the
  marginal limits are the marginals of `L`; `exists_weakConv_skorokhodSpace_of_marginals` only
  assumes that they exist.
* Theorem 1.14.5: the necessity of marginal tightness is proved for every `t` (the book: a dense
  set), from the total boundedness of the values of a compact set, not through Problem 1.14.10,
  which is false. The necessity of (1.14.6) is proved directly from the compact of asymptotic
  tightness, without Prohorov's theorem. In the sufficiency part the book's discretization uses
  `z(0)` on the first block; here `z(g 1)` is used, so that only grid points in `S` are needed.
  The events of (1.14.6) are `{w'(Xα, δ) > ε}` with outer probabilities.
* Problem 1.14.5: measurability is for the product of the Borel σ-fields, which is the Borel
  σ-field of `D[a, b] × D[a, b]` for separable values; continuity is proved for any compact
  metric linear order as time set and values in a normed group.

## Related files

* Theorem 1.14.8 (tightness through stopping times) is in
  `EmpiricalProcess.Weak.SkorokhodAldous`; the random-time inequalities it uses are in
  `EmpiricalProcess.Weak.SkorokhodRandomTimes`, and the deterministic bound on `w'` from the
  first step of its proof in `EmpiricalProcess.Weak.SkorokhodStoppingTimes`.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory
open scoped ENNReal BoundedContinuousFunction

/-! ### Dense sets of times -/

section Dense

variable {a b : ℝ}

/-- A set of times in `[a, b]` with countable complement is dense, for `a < b`. -/
theorem dense_of_countable_compl_Icc (hab : a < b) {S : Set (Icc a b)} (hS : Sᶜ.Countable) :
    Dense S := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
  have hd := (hS.image (Subtype.val : Icc a b → ℝ)).dense_compl ℝ
  have hx' : (x : ℝ) ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact x.2
  obtain ⟨y, hyW, hy⟩ := mem_closure_iff_nhds.1 hx' W (hW.mem_nhds hx)
  obtain ⟨u, ⟨huW, huI⟩, huC⟩ :=
    hd.inter_open_nonempty (W ∩ Ioo a b) (hW.inter isOpen_Ioo) ⟨y, hyW, hy⟩
  refine ⟨⟨u, Ioo_subset_Icc_self huI⟩, huW, ?_⟩
  by_contra h
  exact huC ⟨_, h, rfl⟩

/-- Points of a dense set of `[a, b]` approach every `t < b` strictly from the right. -/
theorem exists_seq_mem_tendsto_nhdsGT {S : Set (Icc a b)} (hS : Dense S) {t : Icc a b}
    (ht : (t : ℝ) < b) :
    ∃ s : ℕ → Icc a b, (∀ n, s n ∈ S) ∧ Tendsto s atTop (𝓝[>] t) := by
  have hne : ∀ n : ℕ,
      ({u : Icc a b | (u : ℝ) ∈ Ioo (t : ℝ) (t + 1 / ((n : ℝ) + 1))} ∩ S).Nonempty := by
    intro n
    refine hS.inter_open_nonempty _ (isOpen_Ioo.preimage continuous_subtypeVal) ?_
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    set c := min ((b : ℝ) - t) (1 / ((n : ℝ) + 1)) / 2 with hc
    have hc0 : 0 < c := by
      rw [hc]; exact half_pos (lt_min (sub_pos.2 ht) hn)
    have hc1 : c < (b : ℝ) - t := by
      rw [hc]; linarith [min_le_left ((b : ℝ) - t) (1 / ((n : ℝ) + 1))]
    have hc2 : c < 1 / ((n : ℝ) + 1) := by
      rw [hc]; linarith [min_le_right ((b : ℝ) - t) (1 / ((n : ℝ) + 1))]
    exact ⟨⟨t + c, by linarith [t.2.1], by linarith⟩, by
      simp only [mem_ofPred_eq, mem_Ioo]; constructor <;> linarith⟩
  choose s hs using hne
  refine ⟨s, fun n => (hs n).2, tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
    show t < s n from Subtype.coe_lt_coe.1 (hs n).1.1⟩⟩
  rw [tendsto_subtype_rng]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (t : ℝ))
    (fun n => (hs n).1.1.le) fun n => (hs n).1.2.le

end Dense

/-! ### Laws on `D[a, b]` are determined by marginals on a dense set -/

section Unique

variable {a b : ℝ} {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The coordinates in a dense set `S ⊆ [a, b]` containing `b` generate the Borel σ-field of
`D[a, b]`, for values in a separable metric space: a coordinate `z(t)` with `t ∉ S` is the limit
of `z(s)` along points `s ∈ S` decreasing to `t`, by right-continuity. -/
theorem borel_skorokhodSpace_Icc_eq_iSup_dense [TopologicalSpace.SeparableSpace E] (hab : a < b)
    {S : Set (Icc a b)} (hS : Dense S) (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S) :
    borel (SkorokhodSpace (Icc a b) E) = ⨆ t : S,
      MeasurableSpace.comap (fun z : SkorokhodSpace (Icc a b) E => z t) ‹MeasurableSpace E› := by
  set mS := ⨆ t : S,
    MeasurableSpace.comap (fun z : SkorokhodSpace (Icc a b) E => z t) ‹MeasurableSpace E›
    with hmS
  refine le_antisymm ?_ (iSup_le fun t =>
    (measurable_skorokhodSpace_apply (a := a) (b := b) (E := E) t.1).comap_le)
  rw [borel_skorokhodSpace_Icc hab]
  refine iSup_le fun t => ?_
  have hS' : ∀ s : Icc a b, s ∈ S →
      Measurable[mS] (fun z : SkorokhodSpace (Icc a b) E => z s) := fun s hs =>
    Measurable.of_comap_le (le_iSup (fun t : S => MeasurableSpace.comap
      (fun z : SkorokhodSpace (Icc a b) E => z t) ‹MeasurableSpace E›) ⟨s, hs⟩)
  refine Measurable.comap_le ?_
  by_cases htS : t ∈ S
  · exact hS' t htS
  have htb : (t : ℝ) < b := lt_of_le_of_ne t.2.2 fun h => htS (by
    convert hbS using 1; exact Subtype.ext h)
  obtain ⟨s, hsS, hs⟩ := exists_seq_mem_tendsto_nhdsGT hS htb
  exact @measurable_of_tendsto_metrizable _ _ mS _ _ _ _
    (fun n (z : SkorokhodSpace (Icc a b) E) => z (s n)) _ (fun n => hS' _ (hsS n))
    (tendsto_pi_nhds.2 fun z => (z.isCadlag.isRightContinuous t).tendsto.comp hs)

/-- **Borel laws on `D[a, b]` are determined by their marginals on a dense set containing `b`**
(the uniqueness step in the proof of Theorem 1.14.2, p. 84, which combines Lemma 1.14.1 with
the fact that a cadlag function is determined by its values on a dense set containing the right
endpoint). Two finite Borel measures on `D[a, b]`, with values in a separable metric space, whose
finite-dimensional marginals `L ∘ (π_{t₁}, …, π_{t_k})⁻¹` agree for all `t₁, …, t_k ∈ S` are
equal. -/
theorem measure_eq_of_map_apply_eq [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace (SkorokhodSpace (Icc a b) E)] [BorelSpace (SkorokhodSpace (Icc a b) E)]
    (hab : a < b) {S : Set (Icc a b)} (hS : Dense S)
    (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S)
    {L₁ L₂ : Measure (SkorokhodSpace (Icc a b) E)} [IsFiniteMeasure L₁] [IsFiniteMeasure L₂]
    (h : ∀ (k : ℕ) (t : Fin k → Icc a b), (∀ j, t j ∈ S) →
      L₁.map (fun z j => z (t j)) = L₂.map (fun z j => z (t j))) :
    L₁ = L₂ := by
  classical
  set Φ : SkorokhodSpace (Icc a b) E → (S → E) := fun z s => z s with hΦ
  have hcoord : ∀ t : Icc a b, Measurable fun z : SkorokhodSpace (Icc a b) E => z t := fun t =>
    (measurable_skorokhodSpace_apply (E := E) t).mono BorelSpace.measurable_eq.ge le_rfl
  have hΦm : Measurable Φ := Measurable.of_eval fun s => hcoord s
  have hcomap : ‹MeasurableSpace (SkorokhodSpace (Icc a b) E)› =
      MeasurableSpace.comap Φ MeasurableSpace.pi := by
    rw [BorelSpace.measurable_eq (α := SkorokhodSpace (Icc a b) E),
      borel_skorokhodSpace_Icc_eq_iSup_dense hab hS hbS,
      MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    rfl
  have hmarg : ∀ (L : Measure (SkorokhodSpace (Icc a b) E)) (I : Finset S),
      (L.map Φ).map I.restrict = (L.map fun z (j : Fin I.card) => z (I.equivFin.symm j)).map
        fun x i => x (I.equivFin i) := by
    intro L I
    have hg : Measurable fun (x : Fin I.card → E) (i : I) => x (I.equivFin i) :=
      Measurable.of_eval fun i => measurable_pi_apply _
    rw [Measure.map_map (Finset.measurable_restrict I) hΦm, Measure.map_map hg
      (Measurable.of_eval fun j => hcoord _)]
    congr 1
    funext z i
    simp [hΦ, Finset.restrict]
  have hproj : (L₁.map Φ) = (L₂.map Φ) := by
    refine IsProjectiveLimit.unique (P := fun I => (L₁.map Φ).map I.restrict)
      (fun I => rfl) fun I => ?_
    show _ = (L₁.map Φ).map I.restrict
    rw [hmarg, hmarg, h _ _ fun j => (I.equivFin.symm j).1.2]
  ext A hA
  rw [hcomap] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply hΦm hB, ← Measure.map_apply hΦm hB, hproj]

end Unique

/-! ### Grids through a dense set and the modulus at the left endpoint -/

section Grid

variable {a b : ℝ}

/-- **Grids through a dense set** (proof of Theorem 1.14.5, p. 85): for a dense `S ⊆ [a, b]`
containing `b` and `δ > 0` there is a grid `a = g 0 < g 1 < ⋯ < g l = b` with gaps at most `δ`
whose points other than `g 0` lie in `S`. -/
theorem exists_grid_mem_dense (hab : a < b) {S : Set (Icc a b)} (hS : Dense S)
    (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (l : ℕ) (g : ℕ → ℝ), 0 < l ∧ (∀ j < l, g j < g (j + 1)) ∧ g 0 = a ∧ g l = b ∧
      (∀ j < l, g (j + 1) - g j ≤ δ) ∧ ∀ j, 1 ≤ j → j ≤ l → projIcc a b hab.le (g j) ∈ S := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (b - a) / δ)
  have hba : 0 < b - a := sub_pos.2 hab
  have hn0 : 0 < n := by
    have : 0 < 2 * (b - a) / δ := by positivity
    exact_mod_cast this.trans hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  set h := (b - a) / n with hhdef
  have hh0 : 0 < h := div_pos hba hnr
  have hnh : (n : ℝ) * h = b - a := by rw [hhdef]; field_simp
  have hhδ : 2 * h ≤ δ := by
    rw [div_lt_iff₀ hδ] at hn
    nlinarith
  have hex : ∀ j : ℕ, ∃ s : Icc a b, j < n →
      s ∈ S ∧ a + j * h < s ∧ (s : ℝ) < a + j * h + h / 2 := by
    intro j
    by_cases hj : j < n
    · have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hjh : (j : ℝ) * h + h ≤ b - a := by
        calc (j : ℝ) * h + h = ((j : ℝ) + 1) * h := by ring
          _ ≤ n * h := by gcongr
          _ = b - a := hnh
      obtain ⟨s, hs1, hs2⟩ := hS.inter_open_nonempty
        {s : Icc a b | (s : ℝ) ∈ Ioo (a + j * h) (a + j * h + h / 2)}
        (isOpen_Ioo.preimage continuous_subtypeVal)
        ⟨⟨a + j * h + h / 4, by nlinarith, by nlinarith⟩, by
          simp only [mem_ofPred_eq, mem_Ioo]; constructor <;> linarith⟩
      exact ⟨s, fun _ => ⟨hs2, hs1.1, hs1.2⟩⟩
    · exact ⟨⟨a, left_mem_Icc.2 hab.le⟩, fun h' => absurd h' hj⟩
  choose s hs using hex
  set g : ℕ → ℝ := fun j => if j = 0 then a else if j < n then (s j : ℝ) else b with hgdef
  have g0 : g 0 = a := by simp [hgdef]
  have gn : g n = b := by simp [hgdef, hn0.ne']
  have gmid : ∀ j, 1 ≤ j → j < n → g j = s j := fun j h1 h2 => by
    simp [hgdef, show j ≠ 0 by omega, h2]
  -- bounds on consecutive points
  have key : ∀ j < n, a + j * h ≤ g j ∧ g j < a + j * h + h / 2 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [g0]; simp only [CharP.cast_eq_zero, zero_mul, add_zero]
      exact ⟨le_rfl, by linarith⟩
    · rw [gmid j hjpos hj]
      have := hs j hj
      exact ⟨this.2.1.le, this.2.2⟩
  have gnext : ∀ j < n, a + (j + 1 : ℕ) * h ≤ g (j + 1) ∧
      g (j + 1) ≤ a + (j + 1 : ℕ) * h + h / 2 := by
    intro j hj
    rcases lt_or_eq_of_le (show j + 1 ≤ n from hj) with h2 | h2
    · have := (key (j + 1) h2)
      exact ⟨this.1, this.2.le⟩
    · rw [h2, gn]
      have : a + (n : ℝ) * h = b := by linarith
      rw [this]
      constructor <;> linarith
  refine ⟨n, g, hn0, fun j hj => ?_, g0, gn, fun j hj => ?_, fun j hj1 hjl => ?_⟩
  · have h1 := key j hj
    have h2 := gnext j hj
    push_cast at h2
    linarith
  · have h1 := key j hj
    have h2 := gnext j hj
    push_cast at h2
    linarith
  · rcases lt_or_eq_of_le hjl with h2 | h2
    · rw [gmid j hj1 h2, projIcc_val]
      exact (hs j h2).1
    · rw [h2, gn, projIcc_right]
      exact hbS

/-- **The modulus controls the oscillation at the left endpoint**: if `w'(z, δ) < η`, then
`d(z(u), z(a)) < η` for every `u ≤ a + δ` (the first block of a partition with mesh bigger than
`δ` contains `[a, a + δ]`). -/
theorem edist_apply_left_lt_of_skorokhodModulus_lt (hab : a ≤ b) {E : Type*}
    [PseudoMetricSpace E] {z : Icc a b → E} {δ : ℝ} {η : ℝ≥0∞}
    (h : skorokhodModulus z δ < η) {u : Icc a b} (hu : (u : ℝ) ≤ a + δ) :
    edist (z u) (z ⟨a, left_mem_Icc.2 hab⟩) < η := by
  classical
  obtain ⟨P, hP⟩ := iInf_lt_iff.1 h
  obtain ⟨⟨hP1, -, hP3⟩, hlt⟩ := iInf_lt_iff.1 hP
  set A : Icc a b := ⟨a, left_mem_Icc.2 hab⟩ with hAdef
  have hA : A ∈ P := by
    obtain ⟨p, hp, hpA⟩ := hP1 A
    rwa [le_antisymm hpA (Subtype.coe_le_coe.1 p.2.1)] at hp
  have hAu : A ≤ u := Subtype.coe_le_coe.1 u.2.1
  have hblock : ∀ q ∈ P, A < q → u < q := fun q hq hAq => by
    have h1 := hP3 A hA q hq hAq
    have h2 : (A : ℝ) < q := Subtype.coe_lt_coe.2 hAq
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 h2)] at h1
    exact Subtype.coe_lt_coe.1 (show (u : ℝ) < q by simp only [hAdef] at h1; linarith)
  have h1 := le_iSup₂ (f := fun (t : Icc a b) (_ : A ≤ t ∧ ∀ q ∈ P, A < q → t < q) =>
    edist (z t) (z A)) u ⟨hAu, hblock⟩
  have h2 := le_iSup₂ (f := fun p' (_ : p' ∈ P) =>
    ⨆ t, ⨆ (_ : p' ≤ t ∧ ∀ q ∈ P, p' < q → t < q), edist (z t) (z p')) A hA
  exact (h1.trans h2).trans_lt hlt

end Grid

/-! ### Values of compact sets of cadlag functions -/

section Values

/-- The range of a cadlag function on a compact time set is totally bounded. -/
theorem IsCadlag.totallyBounded_range {T E : Type*} [LinearOrder T] [TopologicalSpace T]
    [OrderTopology T] [CompactSpace T] [PseudoMetricSpace E] {z : T → E} (hz : IsCadlag z) :
    TotallyBounded (range z) := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · rw [range_eq_empty]; exact totallyBounded_empty
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨P, h1, -, h3⟩ := IsCadlag.exists_finset_forall_dist_lt hz hε
  refine ⟨z '' P, P.finite_toSet.image z, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hne : (P.filter (· ≤ t)).Nonempty := by
    obtain ⟨p, hp, hpt⟩ := h1 t
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hpt⟩⟩
  set p := (P.filter (· ≤ t)).max' hne
  have hp := Finset.mem_filter.1 ((P.filter (· ≤ t)).max'_mem hne)
  refine mem_iUnion₂.2 ⟨z p, mem_image_of_mem z hp.1, mem_ball.2 (h3 p hp.1 t hp.2 fun q hq hpq =>
    lt_of_not_ge fun hqt => ?_)⟩
  exact absurd ((P.filter (· ≤ t)).le_max' q (Finset.mem_filter.2 ⟨hq, hqt⟩)) (not_le.2 hpq)

variable {T E : Type*} [LinearOrder T] [MetricSpace T] [OrderTopology T] [CompactSpace T]
  [MetricSpace E]

/-- **The values of the functions in a compact subset of `D(T, E)` form a totally bounded set**
(used for the last sentence of Theorem 1.14.5, p. 85, and for the marginal tightness in its
necessity part). -/
theorem totallyBounded_iUnion_range_of_isCompact {K : Set (SkorokhodSpace T E)}
    (hK : IsCompact K) : TotallyBounded (⋃ z ∈ K, range (z : T → E)) := by
  classical
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨t, htK, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded
    (ε / 2) (half_pos hε)
  have hF : ∀ z : SkorokhodSpace T E, ∃ F : Set E, F.Finite ∧
      range (z : T → E) ⊆ ⋃ y ∈ F, ball y (ε / 2) := fun z =>
    Metric.totallyBounded_iff.1 (IsCadlag.totallyBounded_range z.isCadlag) _ (half_pos hε)
  choose F hFfin hFcov using hF
  refine ⟨⋃ z ∈ t, F z, htfin.biUnion fun z _ => hFfin z, ?_⟩
  rintro _ ⟨_, ⟨w, rfl⟩, ⟨_, ⟨hw, rfl⟩, ⟨s, rfl⟩⟩⟩
  obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 (hcover hw)
  rw [mem_ball, ← edist_lt_ofReal, SkorokhodSpace.edist_eq, skorokhodEDist_comm] at hwz
  obtain ⟨φ, -, hφ⟩ := exists_of_skorokhodEDist_lt hwz
  obtain ⟨y, hyF, hy⟩ := mem_iUnion₂.1 (hFcov z ⟨φ s, rfl⟩)
  have h1 := hφ s
  rw [edist_lt_ofReal] at h1
  rw [mem_ball] at hy
  refine mem_iUnion₂.2 ⟨y, mem_iUnion₂.2 ⟨z, hzt, hyF⟩, mem_ball.2 ?_⟩
  calc dist (w s) y ≤ dist (w s) (z (φ s)) + dist (z (φ s)) y := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by rw [dist_comm]; exact add_lt_add h1 hy
    _ = ε := add_halves ε

/-- Points within `r` of a function `z` in the Skorokhod distance take, at every time, values
within `r` of the values of `z`. -/
theorem exists_dist_apply_lt_of_dist_lt {z w : SkorokhodSpace T E} {r : ℝ} (h : dist w z < r)
    (t : T) : ∃ s, dist (w t) (z s) < r := by
  rw [← edist_lt_ofReal, SkorokhodSpace.edist_eq, skorokhodEDist_comm] at h
  obtain ⟨φ, -, hφ⟩ := exists_of_skorokhodEDist_lt h
  have := hφ t
  rw [edist_lt_ofReal, dist_comm] at this
  exact ⟨φ t, this⟩

/-- **`w'` is uniformly small on a neighbourhood of a compact set** (upper semicontinuity of
`w'(·, δ)`, Problem 1.14.11 (ii), together with `w'(z, δ) → 0` on a compact set): for compact
`K ⊆ D(T, E)` and `η > 0` there are `δ, r > 0` with `w'(w, δ) < η` whenever `w` is within `r`
of `K`. -/
theorem exists_forall_mem_thickening_skorokhodModulus_lt [Nonempty T]
    {K : Set (SkorokhodSpace T E)} (hK : IsCompact K) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∃ r > 0, ∀ w ∈ thickening r K, skorokhodModulus (w : T → E) δ < η := by
  obtain ⟨δ, hδ, hKδ⟩ := exists_forall_skorokhodModulus_lt_of_isCompact hK hη
  have hG : IsOpen {w : SkorokhodSpace T E | skorokhodModulus (w : T → E) δ < η} := by
    refine EMetric.isOpen_iff.2 fun z hz => ?_
    obtain ⟨r, hr, hU⟩ := exists_pos_forall_skorokhodEDist_lt_skorokhodModulus_lt hz
    exact ⟨r, hr, fun w hw => hU w hw⟩
  obtain ⟨r, hr, hsub⟩ := hK.exists_thickening_subset_open hG hKδ
  exact ⟨δ, hδ, r, hr, fun w hw => hsub hw⟩

end Values

/-! ### Asymptotic measurability from the marginals -/

section Gap

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Comparison of the measurability gaps of two bounded maps that differ by at most `ε₀` outside
a set `A`: `E* F − E_* F ≤ (E* G − E_* G) + 2ε₀ + 4M P*(A)` when `|F|, |G| ≤ M`. -/
theorem outerExp_sub_innerExp_le_of_abs_sub_le_of_notMem {F G : Ω → ℝ} {M ε₀ : ℝ} (hM : 0 ≤ M)
    (hε₀ : 0 ≤ ε₀) (hF : ∀ ω, |F ω| ≤ M) (hG : ∀ ω, |G ω| ≤ M) (A : Set Ω)
    (hFG : ∀ ω, ω ∉ A → |F ω - G ω| ≤ ε₀) :
    outerExp μ F - innerExp μ F ≤
      (outerExp μ G - innerExp μ G) + 2 * ε₀ + 4 * M * (μ A).toReal := by
  have hbF : IsBoundedMap F := ⟨M, hF⟩
  have hbG : IsBoundedMap G := ⟨M, hG⟩
  have hbI : IsBoundedMap (A.indicator fun _ : Ω => 2 * M) :=
    ⟨2 * M, fun ω => by
      by_cases h : ω ∈ A <;> simp [h, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M)]
      positivity⟩
  have hcmp : ∀ ω, |F ω - G ω| ≤ ε₀ + A.indicator (fun _ => 2 * M) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have h1 := hF ω
      have h2 := hG ω
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    · rw [indicator_of_notMem hω, add_zero]; exact hFG ω hω
  have h1 : outerExp μ F ≤ outerExp μ G + ε₀ + 2 * M * (μ A).toReal := by
    calc outerExp μ F
        ≤ outerExp μ (fun ω => (G ω + ε₀) + A.indicator (fun _ => 2 * M) ω) :=
          outerExp_mono hbF ((hbG.add_const ε₀).add hbI) fun ω => by
            have := (abs_le.1 (hcmp ω)).2; simp only; linarith
      _ ≤ outerExp μ (fun ω => G ω + ε₀) + 2 * M * (μ A).toReal :=
          outerExp_add_indicator_le (hbG.add_const ε₀) A (by positivity)
      _ = _ := by rw [outerExp_add_const hbG]
  have h2 : outerExp μ (fun ω => -F ω) ≤
      outerExp μ (fun ω => -G ω) + ε₀ + 2 * M * (μ A).toReal := by
    calc outerExp μ (fun ω => -F ω)
        ≤ outerExp μ (fun ω => (-G ω + ε₀) + A.indicator (fun _ => 2 * M) ω) :=
          outerExp_mono hbF.neg ((hbG.neg.add_const ε₀).add hbI) fun ω => by
            have := (abs_le.1 (hcmp ω)).1; simp only; linarith
      _ ≤ outerExp μ (fun ω => -G ω + ε₀) + 2 * M * (μ A).toReal :=
          outerExp_add_indicator_le (hbG.neg.add_const ε₀) A (by positivity)
      _ = _ := by rw [outerExp_add_const hbG.neg]
  rw [innerExp, innerExp]
  linarith

end Gap

/-! ### Step functions on a grid as a continuous map -/

section StepMap

variable {a b : ℝ} {E : Type*} [MetricSpace E]

/-- The step function on a grid `a = g 0 < ⋯ < g l = b` with values `c 0, …, c l`, as an element
of `D[a, b]`. -/
noncomputable def gridStepSkorokhod {g : ℕ → ℝ} {l : ℕ} (hg : ∀ j < l, g j < g (j + 1))
    (hg0 : g 0 = a) (hgl : g l = b) (c : Fin (l + 1) → E) : SkorokhodSpace (Icc a b) E :=
  SkorokhodSpace.mk (gridStep g l fun j => c ⟨min j l, Nat.lt_succ_of_le (min_le_right _ _)⟩)
    (isCadlag_gridStep hg hg0 hgl _)

/-- The step function depends `1`-Lipschitz continuously on its values. -/
theorem continuous_gridStepSkorokhod {g : ℕ → ℝ} {l : ℕ} (hg : ∀ j < l, g j < g (j + 1))
    (hg0 : g 0 = a) (hgl : g l = b) : Continuous (gridStepSkorokhod (E := E) hg hg0 hgl) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun c c' => ?_).continuous
  rw [NNReal.coe_one, one_mul]
  exact SkorokhodSpace.dist_le_of_forall_dist_le dist_nonneg fun x => dist_le_pi_dist c c' _

/-- **Approximation by the step function through the grid values** ((1.14.7), p. 86): if
`w'(w, δ) < η` and the grid has gaps at most `δ`, the step function with values `w(g 1)` on the
first block and `w(g j)` on the `j`-th block for `j ≥ 1` is within `max (δ, 2η) + η` of `w`. The
value `w(a)` of the book's discretization is replaced by `w(g 1)`, so that only the grid points
`g 1, …, g l` are used. -/
theorem edist_gridStepSkorokhod_le (hab : a < b) {g : ℕ → ℝ} {l : ℕ} (hl : 0 < l)
    (hg : ∀ j < l, g j < g (j + 1)) (hg0 : g 0 = a) (hgl : g l = b) {δ : ℝ}
    (hgap : ∀ j < l, g (j + 1) - g j ≤ δ) (w : SkorokhodSpace (Icc a b) E) {η : ℝ}
    (hη : skorokhodModulus (w : Icc a b → E) δ < ENNReal.ofReal η) :
    edist w (gridStepSkorokhod hg hg0 hgl fun j => w (projIcc a b hab.le (g (max (j : ℕ) 1))))
      ≤ ENNReal.ofReal (max δ (2 * η) + η) := by
  have hη0 : 0 < η := ENNReal.ofReal_pos.1 (bot_le.trans_lt hη)
  rw [SkorokhodSpace.edist_eq, gridStepSkorokhod, SkorokhodSpace.coe_mk]
  refine skorokhodEDist_gridStep_le hab hg hg0 hgl hgap w hη hη0.le fun j hj => ?_
  simp only [min_eq_left hj]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [Nat.zero_max]
    rw [hg0, projIcc_left]
    have hu : ((projIcc a b hab.le (g 1) : Icc a b) : ℝ) ≤ a + δ := by
      rw [coe_projIcc]
      have := hgap 0 hl
      rw [hg0] at this
      have hδ : 0 ≤ δ := by linarith [hg 0 hl]
      exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    have := edist_apply_left_lt_of_skorokhodModulus_lt hab.le hη hu
    rw [edist_comm, edist_lt_ofReal] at this
    exact this.le
  · rw [max_eq_left hj0, dist_self]
    exact hη0.le

end StepMap

/-! ### Asymptotic measurability from the marginals -/

section Measurability

variable {a b : ℝ} {E : Type*} [MetricSpace E] {ι : Type*} {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {l : Filter ι}

/-- **Asymptotic measurability in `D[a, b]` from the marginals** (used in the proof of
Theorem 1.14.2, p. 84, where Prohorov's theorem needs it; the book does not state it). An
asymptotically tight net `Xα` in `D[a, b]` whose marginals `(Xα(t₁), …, Xα(t_k))` are
asymptotically measurable for all `t₁, …, t_k` in a dense set `S` containing `b` is
asymptotically measurable for the Skorokhod topology. Given `f ∈ C_b(D[a, b])`, a compact `K` of
asymptotic tightness and a grid through `S` on which `w'` is uniformly small near `K`, `f(z)` is
uniformly close near `K` to `f` of the step function through the grid values of `z`, a bounded
continuous function of finitely many marginals. -/
theorem asymptoticallyMeasurable_skorokhodSpace_of_marginals (hab : a < b) {S : Set (Icc a b)}
    (hS : Dense S) (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S)
    {X : ∀ i, Ω i → SkorokhodSpace (Icc a b) E} (htight : AsymptoticallyTight μ X l)
    (hmarg : ∀ (k : ℕ) (t : Fin k → Icc a b), (∀ j, t j ∈ S) →
      AsymptoticallyMeasurable μ (fun i ω j => X i ω (t j)) l) :
    AsymptoticallyMeasurable μ X l := by
  intro f
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set ε0 := ε / 4 with hε0
  have hε0p : 0 < ε0 := by positivity
  set M := ‖f‖ with hMdef
  have hM : 0 ≤ M := norm_nonneg _
  have hfb : ∀ x, |f x| ≤ M := fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x
  set ε' := ε0 / (4 * M + 4) with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨K, hK, hKlim⟩ := htight (ε' / 2) (half_pos hε')
  obtain ⟨θ, hθ0, hθ⟩ := exists_uniform_near_compact f.continuous hK hε0p
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab.le⟩⟩
  obtain ⟨δ, hδ, r, hr, hmodK⟩ := exists_forall_mem_thickening_skorokhodModulus_lt hK
    (η := ENNReal.ofReal (θ / 8)) (ENNReal.ofReal_pos.2 (by positivity))
  set δ' := min δ (θ / 8) with hδ'def
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  obtain ⟨n, g, hn, hg, hg0, hgn, hgap, hgS⟩ := exists_grid_mem_dense hab hS hbS hδ'
  set r' := min r (θ / 2) with hr'def
  have hr' : 0 < r' := lt_min hr (by positivity)
  set t : Fin (n + 1) → Icc a b := fun j => projIcc a b hab.le (g (max (j : ℕ) 1)) with htdef
  have htS : ∀ j, t j ∈ S := fun j =>
    hgS _ (le_max_right _ _) (max_le (Nat.lt_succ_iff.1 j.2) hn)
  set Φ := gridStepSkorokhod (E := E) hg hg0 hgn with hΦdef
  have hΦ : Continuous Φ := continuous_gridStepSkorokhod hg hg0 hgn
  set h : (Fin (n + 1) → E) →ᵇ ℝ := f.compContinuous ⟨Φ, hΦ⟩ with hhdef
  have hh : ∀ w : SkorokhodSpace (Icc a b) E, h (fun j => w (t j)) = f (Φ fun j => w (t j)) :=
    fun _ => rfl
  have hnear : ∀ w ∈ thickening r' K, |f w - f (Φ fun j => w (t j))| ≤ ε0 := by
    intro w hw
    obtain ⟨z, hz, hwz⟩ := mem_thickening_iff.1 hw
    have hw' : w ∈ thickening r K := thickening_mono (min_le_left _ _) K hw
    have hmod : skorokhodModulus (w : Icc a b → E) δ' < ENNReal.ofReal (θ / 8) :=
      (skorokhodModulus_mono _ (min_le_left _ _)).trans_lt (hmodK w hw')
    have hd := edist_gridStepSkorokhod_le hab hn hg hg0 hgn hgap w hmod
    have hle : max δ' (2 * (θ / 8)) + θ / 8 ≤ 3 * θ / 8 := by
      have : δ' ≤ θ / 8 := min_le_right _ _
      have : max δ' (2 * (θ / 8)) ≤ 2 * (θ / 8) := max_le (by linarith) le_rfl
      linarith
    have hd' : dist w (Φ fun j => w (t j)) ≤ 3 * θ / 8 :=
      (edist_le_ofReal (by positivity)).1 (hd.trans (ENNReal.ofReal_le_ofReal hle))
    have hwz' : dist w z < θ / 2 := hwz.trans_le (min_le_right _ _)
    refine (hθ z hz w _ (by linarith) ?_).le
    calc dist (Φ fun j => w (t j)) z ≤ dist (Φ fun j => w (t j)) w + dist w z :=
          dist_triangle _ _ _
      _ < θ := by rw [dist_comm]; linarith
  set A : ∀ i, Set (Ω i) := fun i => {ω | X i ω ∉ thickening r' K} with hAdef
  have hfgap : ∀ i, outerExp (μ i) (fun ω => f (X i ω)) - innerExp (μ i) (fun ω => f (X i ω)) ≤
      (outerExp (μ i) (fun ω => h fun j => X i ω (t j)) -
        innerExp (μ i) (fun ω => h fun j => X i ω (t j))) + 2 * ε0 +
        4 * M * (μ i (A i)).toReal := fun i =>
    outerExp_sub_innerExp_le_of_abs_sub_le_of_notMem hM hε0p.le (fun ω => hfb _)
      (fun ω => hfb _) (A i) fun ω hω => hnear _ (not_not.1 hω)
  have hev1 : ∀ᶠ i in l, μ i (A i) < ENNReal.ofReal ε' :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt (hKlim r' hr')
      ((ENNReal.ofReal_lt_ofReal_iff hε').2 (half_lt_self hε')))
  have hev2 : ∀ᶠ i in l, outerExp (μ i) (fun ω => h fun j => X i ω (t j)) -
      innerExp (μ i) (fun ω => h fun j => X i ω (t j)) < ε0 :=
    (tendsto_order.1 (hmarg (n + 1) t htS h)).2 _ hε0p
  filter_upwards [hev1, hev2] with i h1 h2
  have h1' : (μ i (A i)).toReal ≤ ε' := (ENNReal.toReal_lt_of_lt_ofReal h1).le
  have hMε : 4 * M * (μ i (A i)).toReal ≤ ε0 := by
    calc 4 * M * (μ i (A i)).toReal ≤ 4 * M * ε' := by gcongr
      _ ≤ ε0 := by
          rw [hε'def, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have hnn : 0 ≤ outerExp (μ i) (fun ω => f (X i ω)) - innerExp (μ i) (fun ω => f (X i ω)) :=
    sub_nonneg.2 (innerExp_le_outerExp (isBoundedMap_comp f (X i)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have := hfgap i
  linarith

end Measurability

/-! ### Theorem 1.14.2 -/

section MarginalsWeakConv

variable {a b : ℝ} {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace.SeparableSpace E]
  [MeasurableSpace (SkorokhodSpace (Icc a b) E)] [BorelSpace (SkorokhodSpace (Icc a b) E)]
  {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

/-- The times at which the coordinate projection is continuous almost surely under `L`: the
right endpoint and the `t` with `L(z(t) ≠ z(t−)) = 0` (Addendum 1.14.3, p. 84). -/
def continuityTimes (L : Measure (SkorokhodSpace (Icc a b) E)) : Set (Icc a b) :=
  {t | (t : ℝ) = b ∨ L {z : SkorokhodSpace (Icc a b) E | z t ≠ leftLim (z : Icc a b → E) t} = 0}

/-- **Addendum 1.14.3, second sentence** (p. 84): all but countably many times are continuity
times of a finite Borel law on `D[a, b]`. -/
theorem countable_compl_continuityTimes (L : Measure (SkorokhodSpace (Icc a b) E))
    [IsFiniteMeasure L] : (continuityTimes L)ᶜ.Countable :=
  (countable_setOf_measure_ne_leftLim_skorokhodSpace L).mono (by intro t ht h; exact ht (Or.inr h))

/-- Weak limits of the marginals at continuity times of a limit law are its marginals. -/
private theorem map_eq_of_weakConv_of_marginal {l' : Filter ι} [l'.NeBot]
    {X : ∀ i, Ω i → SkorokhodSpace (Icc a b) E} {ν : Measure (SkorokhodSpace (Icc a b) E)}
    [IsProbabilityMeasure ν] (hν : WeakConv μ X l' ν) {k : ℕ} (t : Fin k → Icc a b)
    (ht : ∀ j, t j ∈ continuityTimes ν) {P : Measure (Fin k → E)} [IsFiniteMeasure P]
    (hP : WeakConv μ (fun i ω j => X i ω (t j)) l' P) :
    ν.map (fun z j => z (t j)) = P := by
  have := UniformSpace.secondCountable_of_separable E
  have : BorelSpace (Fin k → E) := Pi.borelSpace
  exact (hν.apply_skorokhodSpace t ht).unique hP

/-- **Theorem 1.14.2, "if" direction, existence form** (p. 84). An asymptotically tight net of
arbitrary maps `Xα` into `D[a, b]` whose marginals `(Xα(t₁), …, Xα(t_k))` converge weakly to
Borel probability measures for all `t₁, …, t_k` in a set `S ∋ b` with countable complement
converges weakly, for the Skorokhod topology, to a Borel probability measure. The values lie in
any separable metric space (the book: `ℝ`). Deviation: the book allows any dense `S` containing
the right endpoint (`exists_weakConv_skorokhodSpace_of_marginals_dense`); here the complement
of `S` is countable, as for the set of the addendum.
With a countable complement, every weak limit point along an ultrafilter has marginals equal to
the given limits at the times of `S` that are also its own continuity times, and these times
still have a countable complement, so two limit points agree by
`measure_eq_of_map_apply_eq`. Asymptotic measurability, which Prohorov's theorem needs and the
book does not discuss, comes from `asymptoticallyMeasurable_skorokhodSpace_of_marginals`. -/
theorem exists_weakConv_skorokhodSpace_of_marginals [l.NeBot] (hab : a < b)
    {S : Set (Icc a b)} (hSc : Sᶜ.Countable) (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S)
    {X : ∀ i, Ω i → SkorokhodSpace (Icc a b) E} (htight : AsymptoticallyTight μ X l)
    (hmarg : ∀ (k : ℕ) (t : Fin k → Icc a b), (∀ j, t j ∈ S) → ∃ P : Measure (Fin k → E),
      IsProbabilityMeasure P ∧ WeakConv μ (fun i ω j => X i ω (t j)) l P) :
    ∃ L : Measure (SkorokhodSpace (Icc a b) E), IsProbabilityMeasure L ∧ WeakConv μ X l L := by
  have hS : Dense S := dense_of_countable_compl_Icc hab hSc
  have hmeas : AsymptoticallyMeasurable μ X l :=
    asymptoticallyMeasurable_skorokhodSpace_of_marginals hab hS hbS htight fun k t ht =>
      let ⟨_, _, hP⟩ := hmarg k t ht
      hP.asymptoticallyMeasurable
  -- two limit points along ultrafilters finer than `l` agree
  have key : ∀ (U₁ U₂ : Ultrafilter ι), (U₁ : Filter ι) ≤ l → (U₂ : Filter ι) ≤ l →
      ∀ ν₁ ν₂ : Measure (SkorokhodSpace (Icc a b) E), IsProbabilityMeasure ν₁ →
        IsProbabilityMeasure ν₂ → WeakConv μ X U₁ ν₁ → WeakConv μ X U₂ ν₂ → ν₁ = ν₂ := by
    intro U₁ U₂ hU₁ hU₂ ν₁ ν₂ h₁ h₂ hν₁ hν₂
    set S' := S ∩ continuityTimes ν₁ ∩ continuityTimes ν₂ with hS'
    have hS'c : S'ᶜ.Countable := by
      rw [hS', compl_inter, compl_inter]
      exact (hSc.union (countable_compl_continuityTimes ν₁)).union
        (countable_compl_continuityTimes ν₂)
    refine measure_eq_of_map_apply_eq hab (dense_of_countable_compl_Icc hab hS'c)
      ⟨⟨hbS, Or.inl rfl⟩, Or.inl rfl⟩ fun k t ht => ?_
    obtain ⟨P, hP, hXP⟩ := hmarg k t fun j => (ht j).1.1
    rw [map_eq_of_weakConv_of_marginal hν₁ t (fun j => (ht j).1.2)
        (fun f => (hXP f).mono_left hU₁),
      map_eq_of_weakConv_of_marginal hν₂ t (fun j => (ht j).2)
        (fun f => (hXP f).mono_left hU₂)]
  obtain ⟨L, hL, -, hLc⟩ := exists_weakConv_of_ultrafilter htight hmeas (Ultrafilter.of l)
    (Ultrafilter.of_le l)
  refine ⟨L, hL, weakConv_of_forall_ultrafilter_eq htight hmeas fun U hU ν hν _ hνc => ?_⟩
  exact key U (Ultrafilter.of l) hU (Ultrafilter.of_le l) ν L hν hL hνc hLc

/-- **Theorem 1.14.2 with Addendum 1.14.3** (pp. 84–85): a net of arbitrary maps `Xα` into
`D[a, b]` converges weakly, for the Skorokhod topology, to a Borel probability measure `L` if and
only if it is asymptotically tight and its marginals `(Xα(t₁), …, Xα(t_k))` converge weakly to
the marginals `L ∘ (π_{t₁}, …, π_{t_k})⁻¹` for all `t₁, …, t_k` in some set `S` that contains
the right endpoint and has countable complement. The values lie in a complete separable metric
space (the book: `ℝ`; completeness is used only for the "only if" direction, through the
Polish property). In the "only if" direction `S` is the set of continuity times of `L`
(`continuityTimes`, the addendum's set); the book's form, with any dense `S` containing `b`, is
`weakConv_skorokhodSpace_iff_dense`. -/
theorem weakConv_skorokhodSpace_iff [CompleteSpace E] [l.NeBot] (hab : a < b)
    {X : ∀ i, Ω i → SkorokhodSpace (Icc a b) E} {L : Measure (SkorokhodSpace (Icc a b) E)}
    [IsProbabilityMeasure L] :
    WeakConv μ X l L ↔ AsymptoticallyTight μ X l ∧ ∃ S : Set (Icc a b), Sᶜ.Countable ∧
      (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S ∧
      ∀ (k : ℕ) (t : Fin k → Icc a b), (∀ j, t j ∈ S) →
        WeakConv μ (fun i ω j => X i ω (t j)) l (L.map fun z j => z (t j)) := by
  constructor
  · intro h
    exact ⟨h.asymptoticallyTight_skorokhodSpace_Icc hab, continuityTimes L,
      countable_compl_continuityTimes L, Or.inl rfl, fun k t ht => h.apply_skorokhodSpace t ht⟩
  · rintro ⟨htight, S, hSc, hbS, hmarg⟩
    obtain ⟨L', hL', hL'c⟩ := exists_weakConv_skorokhodSpace_of_marginals hab hSc hbS htight
      fun k t ht => ⟨_, inferInstance, hmarg k t ht⟩
    have hS'c : (S ∩ continuityTimes L')ᶜ.Countable := by
      rw [compl_inter]; exact hSc.union (countable_compl_continuityTimes L')
    have : L' = L := measure_eq_of_map_apply_eq hab (dense_of_countable_compl_Icc hab hS'c)
      ⟨hbS, Or.inl rfl⟩ fun k t ht =>
        map_eq_of_weakConv_of_marginal hL'c t (fun j => (ht j).2) (hmarg k t fun j => (ht j).1)
    rwa [← this]

end MarginalsWeakConv

/-! ### Theorem 1.14.5 -/

section TightnessModulus

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι}

section Necessity

variable {T E : Type*} [LinearOrder T] [MetricSpace T] [OrderTopology T] [CompactSpace T]
  [MetricSpace E] {X : ∀ i, Ω i → SkorokhodSpace T E}

/-- **Theorem 1.14.5, necessity of marginal tightness** (p. 85), in a stronger form: if a net
`Xα` in `D(T, E)` is asymptotically tight for the Skorokhod topology, then `Xα(t)` is
asymptotically tight for **every** `t`, for values in a complete metric space (the book: for
`t` in a dense set containing the right endpoint). The values of the functions within `r` of a
compact `K` lie within `r` of the totally bounded set of values of `K`
(`totallyBounded_iUnion_range_of_isCompact`). The book's argument through Problem 1.14.10 is not
used (that problem is false, see `not_countable_iUnion_jumps_of_isCompact`). -/
theorem AsymptoticallyTight.apply_skorokhodSpace [CompleteSpace E]
    (h : AsymptoticallyTight μ X l) (t : T) :
    AsymptoticallyTight μ (fun i ω => X i ω t) l := by
  intro ε hε
  obtain ⟨K, hK, hKX⟩ := h ε hε
  set V := closure (⋃ z ∈ K, range (z : T → E))
  refine ⟨V, (totallyBounded_iUnion_range_of_isCompact hK).closure.isCompact_of_isClosed
    isClosed_closure, fun δ hδ => (limsup_mono_ennreal fun i => measure_mono ?_).trans
    (hKX δ hδ)⟩
  intro ω hω hX
  obtain ⟨z, hz, hXz⟩ := mem_thickening_iff.1 hX
  obtain ⟨s, hs⟩ := exists_dist_apply_lt_of_dist_lt hXz t
  exact hω (mem_thickening_iff.2 ⟨z s, subset_closure (mem_iUnion₂.2 ⟨z, hz, s, rfl⟩), hs⟩)

/-- **Theorem 1.14.5, necessity of (1.14.6)** (p. 87): if `Xα` is asymptotically tight in
`D(T, E)`, then for all `ε, η > 0` there is `δ > 0` with `limsup P*(w'(Xα, δ) > ε) < η`. The
time set is any compact linear order whose order topology comes from a metric, the values any
metric space. The book passes through Prohorov's theorem and the portmanteau theorem; here the
compact `K` of asymptotic tightness is used directly, with `w'(·, δ) < ε` on a neighbourhood of
`K` (`exists_forall_mem_thickening_skorokhodModulus_lt`). -/
theorem AsymptoticallyTight.limsup_skorokhodModulus_lt [Nonempty T]
    (h : AsymptoticallyTight μ X l) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, limsup (fun i => μ i {ω | ENNReal.ofReal ε < skorokhodModulus (X i ω : T → E) δ})
      l < ENNReal.ofReal η := by
  obtain ⟨K, hK, hKX⟩ := h (η / 2) (half_pos hη)
  obtain ⟨δ, hδ, r, hr, hU⟩ := exists_forall_mem_thickening_skorokhodModulus_lt hK
    (ENNReal.ofReal_pos.2 hε)
  refine ⟨δ, hδ, ((limsup_mono_ennreal fun i => measure_mono ?_).trans (hKX r hr)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hη).2 (half_lt_self hη))⟩
  exact fun ω hω hX => (not_lt.2 (hU _ hX).le) hω

end Necessity

section Sufficiency

variable {a b : ℝ} {E : Type*} [MetricSpace E] {X : ∀ i, Ω i → SkorokhodSpace (Icc a b) E}

/-- **Theorem 1.14.5, sufficiency** (pp. 85–87): a net of arbitrary maps `Xα` into `D[a, b]`
such that `Xα(t)` is asymptotically tight for every `t` in a dense set `S` containing `b` and
such that for all `ε, η > 0` some `δ > 0` has `limsup P*(w'(Xα, δ) > ε) < η` (1.14.6) is
asymptotically tight for the Skorokhod topology, for values in a complete metric space (the
book: `[0, 1]` and `ℝ`). As in the book, `Xα` is approximated by step functions on a grid
through `S` with values in compact sets (here `w(g 1)` replaces `w(a)` on the first block,
`edist_gridStepSkorokhod_le`), and the passage from `d`-total boundedness to compactness goes
through the complete metric `d₀` of Problem 1.14.8: the approximation is transferred to `d₀` by
Problem 1.14.9 (`exists_pos_forall_skorokhodEDist_lt_skorokhodLogEDist_lt`), and the compacts,
which may depend on the enlargement, are combined by `asymptoticallyTight_of_forall_isCompact`
in the complete space `(D[a, b], d₀)`. -/
theorem asymptoticallyTight_skorokhodSpace_of_skorokhodModulus [CompleteSpace E] (hab : a < b)
    {S : Set (Icc a b)} (hS : Dense S) (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S)
    (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun i ω => X i ω t) l)
    (hw : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ > 0, limsup (fun i =>
      μ i {ω | ENNReal.ofReal ε < skorokhodModulus (X i ω : Icc a b → E) δ}) l <
        ENNReal.ofReal η) :
    AsymptoticallyTight μ X l := by
  classical
  set e : SkorokhodLogSpace a b E ≃ₜ SkorokhodSpace (Icc a b) E := SkorokhodLogSpace.homeomorph
  suffices h : AsymptoticallyTight μ (fun i ω => e.symm (X i ω)) l by
    simpa using h.comp_continuous e.continuous
  refine asymptoticallyTight_of_forall_isCompact fun εp r0 hεp hr0 => ?_
  obtain ⟨δ1, hδ1, h1⟩ := hw (r0 / 8) (εp / 3) (by positivity) (by positivity)
  obtain ⟨η, hη, hd0⟩ := exists_pos_forall_skorokhodEDist_lt_skorokhodLogEDist_lt (E := E) hab
    hr0 hδ1
  obtain ⟨δ2, hδ2, h2⟩ := hw (η / 8) (εp / 3) (by positivity) (by positivity)
  set δ := min δ2 (η / 8) with hδdef
  have hδ : 0 < δ := lt_min hδ2 (by positivity)
  obtain ⟨n, g, hn, hg, hg0, hgn, hgap, hgS⟩ := exists_grid_mem_dense hab hS hbS hδ
  set t : Fin (n + 1) → Icc a b := fun j => projIcc a b hab.le (g (max (j : ℕ) 1)) with htdef
  have htS : ∀ j, t j ∈ S := fun j =>
    hgS _ (le_max_right _ _) (max_le (Nat.lt_succ_iff.1 j.2) hn)
  set εj := εp / (3 * ((n : ℝ) + 1)) with hεj
  have hεj0 : 0 < εj := by positivity
  have hK : ∀ j : Fin (n + 1), ∃ K : Set E, IsCompact K ∧ limsup (fun i =>
      μ i {ω | X i ω (t j) ∉ thickening (η / 8) K}) l ≤ ENNReal.ofReal εj := fun j => by
    obtain ⟨K, hK, hKX⟩ := hmarg (t j) (htS j) εj hεj0
    exact ⟨K, hK, hKX _ (by positivity)⟩
  choose K hKc hKX using hK
  set Φ := gridStepSkorokhod (E := E) hg hg0 hgn with hΦdef
  have hΦ : Continuous Φ := continuous_gridStepSkorokhod hg hg0 hgn
  set C := Φ '' Set.pi univ K with hCdef
  have hC : IsCompact C := (isCompact_univ_pi hKc).image hΦ
  refine ⟨e.symm '' C, hC.image e.symm.continuous, ?_⟩
  -- the bad events
  set B1 : ∀ i, Set (Ω i) := fun i =>
    {ω | ENNReal.ofReal (r0 / 8) < skorokhodModulus (X i ω : Icc a b → E) δ1}
  set B2 : ∀ i, Set (Ω i) := fun i =>
    {ω | ENNReal.ofReal (η / 8) < skorokhodModulus (X i ω : Icc a b → E) δ2}
  set B3 : ∀ i, Fin (n + 1) → Set (Ω i) := fun i j => {ω | X i ω (t j) ∉ thickening (η / 8) (K j)}
  have hsub : ∀ i, {ω | e.symm (X i ω) ∉ thickening r0 (e.symm '' C)} ⊆
      B1 i ∪ B2 i ∪ ⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))), B3 i j := by
    intro i ω hω
    by_contra hgood
    simp only [mem_union, mem_iUnion, not_or, not_exists, Finset.mem_univ, true_and,
      exists_prop] at hgood
    obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hgood
    have hb1' : skorokhodModulus (X i ω : Icc a b → E) δ1 ≤ ENNReal.ofReal (r0 / 8) := not_lt.1 hb1
    have hb2' : skorokhodModulus (X i ω : Icc a b → E) δ2 ≤ ENNReal.ofReal (η / 8) := not_lt.1 hb2
    have hc : ∀ j, ∃ c ∈ K j, dist (X i ω (t j)) c < η / 8 := fun j =>
      mem_thickening_iff.1 (not_not.1 (hb3 j))
    choose c hcK hcd using hc
    -- distance to the step function through the grid values
    have hmod : skorokhodModulus (X i ω : Icc a b → E) δ < ENNReal.ofReal (η / 4) :=
      ((skorokhodModulus_mono _ (min_le_left _ _)).trans hb2').trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    have hd1 := edist_gridStepSkorokhod_le hab hn hg hg0 hgn hgap (X i ω) hmod
    have hle : max δ (2 * (η / 4)) + η / 4 ≤ 3 * η / 4 := by
      have : δ ≤ η / 8 := min_le_right _ _
      have : max δ (2 * (η / 4)) ≤ 2 * (η / 4) := max_le (by linarith) le_rfl
      linarith
    have hd1' : dist (X i ω) (Φ fun j => X i ω (t j)) ≤ 3 * η / 4 :=
      (edist_le_ofReal (by positivity)).1 (hd1.trans (ENNReal.ofReal_le_ofReal hle))
    have hd2 : dist (Φ fun j => X i ω (t j)) (Φ c) < η / 8 := by
      refine lt_of_le_of_lt (SkorokhodSpace.dist_le_of_forall_dist_le dist_nonneg fun x =>
        dist_le_pi_dist (fun j => X i ω (t j)) c _) ?_
      exact (dist_pi_lt_iff (by positivity)).2 hcd
    have hd : skorokhodEDist (X i ω : Icc a b → E) (Φ c) < ENNReal.ofReal η := by
      rw [← SkorokhodSpace.edist_eq, edist_lt_ofReal]
      linarith [dist_triangle (X i ω) (Φ fun j => X i ω (t j)) (Φ c)]
    have hmod1 : skorokhodModulus (X i ω : Icc a b → E) δ1 < ENNReal.ofReal (r0 / 4) :=
      hb1'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    have hlog := hd0 _ _ hmod1 hd
    refine hω (mem_thickening_iff.2 ⟨e.symm (Φ c), mem_image_of_mem _ ⟨c, fun j _ => hcK j, rfl⟩,
      ?_⟩)
    rw [← edist_lt_ofReal, SkorokhodLogSpace.edist_eq]
    exact hlog
  calc limsup (fun i => μ i {ω | e.symm (X i ω) ∉ thickening r0 (e.symm '' C)}) l
      ≤ limsup (fun i => μ i (B1 i) + μ i (B2 i) + ∑ j, μ i (B3 i j)) l :=
        limsup_mono_ennreal fun i => (measure_mono (hsub i)).trans
          ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _)
            (measure_biUnion_finset_le _ _)))
    _ ≤ limsup (fun i => μ i (B1 i)) l + limsup (fun i => μ i (B2 i)) l +
          ∑ j, limsup (fun i => μ i (B3 i j)) l :=
        (limsup_add_le_ennreal _ _).trans (add_le_add (limsup_add_le_ennreal _ _)
          (limsup_sum_le_ennreal _ _))
    _ ≤ ENNReal.ofReal (εp / 3) + ENNReal.ofReal (εp / 3) + ∑ _j : Fin (n + 1),
          ENNReal.ofReal εj :=
        add_le_add (add_le_add h1.le h2.le) (Finset.sum_le_sum fun j _ => hKX j)
    _ = ENNReal.ofReal εp := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => hεj0.le, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [hεj]
        push_cast
        field_simp
        ring

/-- **Theorem 1.14.5** (pp. 85–87): a net of arbitrary maps `Xα` into `D[a, b]` is
asymptotically tight for the Skorokhod topology if and only if `Xα(t)` is asymptotically tight
for every `t` in some dense set containing the right endpoint `b`, and (1.14.6) holds: for all
`ε, η > 0` some `δ > 0` has `limsup P*(w'(Xα, δ) > ε) < η`. The values lie in a complete metric
space (the book: `ℝ` on `[0, 1]`). By `AsymptoticallyTight.apply_skorokhodSpace` the dense set
can be taken to be all of `[a, b]` in the "only if" direction. -/
theorem asymptoticallyTight_skorokhodSpace_iff [CompleteSpace E] (hab : a < b) :
    AsymptoticallyTight μ X l ↔ (∃ S : Set (Icc a b), Dense S ∧
      (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S ∧
        ∀ t ∈ S, AsymptoticallyTight μ (fun i ω => X i ω t) l) ∧
      ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ > 0, limsup (fun i =>
        μ i {ω | ENNReal.ofReal ε < skorokhodModulus (X i ω : Icc a b → E) δ}) l <
          ENNReal.ofReal η := by
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab.le⟩⟩
  constructor
  · intro h
    exact ⟨⟨univ, dense_univ, mem_univ _, fun t _ => h.apply_skorokhodSpace t⟩,
      fun ε η hε hη => h.limsup_skorokhodModulus_lt hε hη⟩
  · rintro ⟨⟨S, hS, hbS, hmarg⟩, hw⟩
    exact asymptoticallyTight_skorokhodSpace_of_skorokhodModulus hab hS hbS hmarg hw

end Sufficiency

end TightnessModulus

/-! ### The supremum of a tight net -/

section Supremum

variable {T E : Type*} [LinearOrder T] [MetricSpace T] [OrderTopology T] [CompactSpace T]
  [MetricSpace E]

/-- The supremum distance `sup_t d(z(t), c)` of a cadlag function to a point is `1`-Lipschitz for
the Skorokhod distance (the supremum is invariant under time changes). -/
theorem lipschitzWith_iSup_dist_apply (c : E) :
    LipschitzWith 1 fun z : SkorokhodSpace T E => ⨆ t, dist (z t) c := by
  refine LipschitzWith.of_le_add fun w z => Real.iSup_le (fun t => ?_)
    (add_nonneg (Real.iSup_nonneg fun _ => dist_nonneg) dist_nonneg)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall c).1
    (IsCadlag.isBounded_range z.isCadlag)
  have hbdd : BddAbove (range fun s => dist (z s) c) :=
    ⟨r, by rintro _ ⟨s, rfl⟩; exact mem_closedBall.1 (hr ⟨s, rfl⟩)⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := exists_dist_apply_lt_of_dist_lt (lt_add_of_pos_right (dist w z) hε) t
  have h1 := le_ciSup hbdd s
  calc dist (w t) c ≤ dist (w t) (z s) + dist (z s) c := dist_triangle _ _ _
    _ < (⨆ s, dist (z s) c) + dist w z + ε := by linarith

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {X : ∀ i, Ω i → SkorokhodSpace T E}

/-- **Theorem 1.14.5, last sentence** (p. 85): if `Xα` is asymptotically tight in `D(T, E)`, then
the net `sup_t d(Xα(t), c)` is asymptotically tight in `ℝ`, for every `c` (the book:
`sup_t |Xα(t)|` for real values). The map is continuous (`lipschitzWith_iSup_dist_apply`). -/
theorem AsymptoticallyTight.iSup_dist_apply (h : AsymptoticallyTight μ X l) (c : E) :
    AsymptoticallyTight μ (fun i ω => ⨆ t, dist (X i ω t) c) l :=
  h.comp_continuous (g := fun z : SkorokhodSpace T E => ⨆ t, dist (z t) c)
    (lipschitzWith_iSup_dist_apply c).continuous

end Supremum

/-! ### Problem 1.14.10 is false -/

section CompactJumpTimes

/-- The jump function `1{u ≤ ·}` on `[0, 1]` is discontinuous at `u` for `0 < u ≤ 1`. -/
theorem not_continuousAt_unitJump {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ¬ ContinuousAt (unitJump u) ⟨u, hu0.le, hu1⟩ := by
  intro hc
  set s : ℕ → Icc (0 : ℝ) 1 := fun n => ⟨u - u / ((n + 2 : ℕ) : ℝ), by
    have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have h3 : u / ((n + 2 : ℕ) : ℝ) ≤ u := div_le_self hu0.le (by
      have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)]
      linarith)
    constructor
    · linarith
    · have : 0 ≤ u / ((n + 2 : ℕ) : ℝ) := by positivity
      linarith⟩ with hsdef
  have hs : Tendsto s atTop (𝓝 ⟨u, hu0.le, hu1⟩) := by
    rw [tendsto_subtype_rng]
    have := ((tendsto_const_div_atTop_nhds_zero_nat u).comp (tendsto_add_atTop_nat 2)).const_sub u
    simpa [hsdef, Function.comp_def] using this
  have h1 := hc.tendsto.comp hs
  have h0 : (unitJump u ∘ s) = fun _ => 0 := by
    funext n
    simp only [Function.comp_apply, hsdef, unitJump]
    rw [indicator_of_notMem]
    simp only [mem_ofPred_eq, not_le]
    have : 0 < u / ((n + 2 : ℕ) : ℝ) := by positivity
    linarith
  rw [h0] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  simp [unitJump] at this

/-- **Problem 1.14.10 (p. 109) is false.** The problem asserts that the union, over the functions
`z` of a compact subset `K` of `D[0, 1]`, of their jump sets `{t : z(t) ≠ z(t−)}` is at most
countable. For the compact closure `K` of the jumps `1{u ≤ ·}`, `1/3 ≤ u ≤ 2/3`
(`isCompact_closure_unitJump`), every `t ∈ [1/3, 2/3]` is a jump time of a member of `K`, so the
union is uncountable. (The hint's step from "infinitely many `t` with a jump bigger than `ε`" to
"some `z ∈ K` has infinitely many such jumps" fails: the jump times of different `zₙ` may
converge to a single jump time of the limit.) The book uses the problem in the necessity part of
Theorem 1.14.5; `AsymptoticallyTight.apply_skorokhodSpace` proves that part without it. -/
theorem not_countable_iUnion_jumps_of_isCompact :
    ∃ K : Set (SkorokhodSpace (Icc (0 : ℝ) 1) ℝ), IsCompact K ∧
      ¬ (⋃ z ∈ K, {t : Icc (0 : ℝ) 1 | z t ≠ leftLim (z : Icc (0 : ℝ) 1 → ℝ) t}).Countable := by
  refine ⟨_, isCompact_closure_unitJump, fun hc => ?_⟩
  have hsub : (Icc ((1 : ℝ) / 3) (2 / 3)) ⊆ Subtype.val ''
      (⋃ z ∈ closure (range fun u : Icc ((1 : ℝ) / 3) (2 / 3) =>
        SkorokhodSpace.mk (unitJump u) (isCadlag_unitJump u)),
        {t : Icc (0 : ℝ) 1 | z t ≠ leftLim (z : Icc (0 : ℝ) 1 → ℝ) t}) := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hu1 : u ≤ 1 := by linarith [hu.2]
    refine ⟨⟨u, hu0.le, hu1⟩, mem_iUnion₂.2 ⟨SkorokhodSpace.mk (unitJump u) (isCadlag_unitJump u),
      subset_closure ⟨⟨u, hu⟩, rfl⟩, fun h => not_continuousAt_unitJump hu0 hu1 ?_⟩, rfl⟩
    exact IsCadlag.continuousAt_of_leftLim_eq (isCadlag_unitJump u) h.symm
  have hcount := (hc.image Subtype.val).mono hsub
  obtain ⟨x, hx, hxc⟩ := ((hc.image Subtype.val).dense_compl ℝ).inter_open_nonempty
    (Ioo ((1 : ℝ) / 3) (2 / 3)) isOpen_Ioo ⟨1 / 2, by norm_num, by norm_num⟩
  exact hxc (hsub (Ioo_subset_Icc_self hx))

end CompactJumpTimes

/-! ### Problem 1.14.4 (i), "only if" -/

section Projection

variable {a b : ℝ} {E : Type*} [MetricSpace E]

/-- Three nodes `a < p < b`. -/
private noncomputable def nodes3 (a p b : ℝ) : ℕ → ℝ := fun i =>
  if i = 0 then a else if i = 1 then p else b

private theorem nodes3_lt {p : ℝ} (hap : a < p) (hpb : p < b) :
    ∀ i < 2, nodes3 a p b i < nodes3 a p b (i + 1) := by
  intro i hi
  interval_cases i <;> simp [nodes3, hap, hpb]

/-- **Problem 1.14.4 (i), "only if"** (p. 108): for an interior time `a < t < b`, if the
coordinate projection `w ↦ w(t)` of `D[a, b]` is continuous at `z` for the Skorokhod topology,
then `z` is continuous at `t`. As in the book's hint, `zₙ = z ∘ λₙ` with `λₙ` piecewise linear
and `λₙ(t) = t − hₙ` converges to `z` while `zₙ(t) → z(t−)`. The values lie in any metric space
(the book: `ℝ`). -/
theorem continuousAt_of_continuousAt_skorokhodSpace_apply {t : Icc a b} (hat : a < (t : ℝ))
    (htb : (t : ℝ) < b) {z : SkorokhodSpace (Icc a b) E}
    (h : ContinuousAt (fun w : SkorokhodSpace (Icc a b) E => w t) z) :
    ContinuousAt (z : Icc a b → E) t := by
  refine IsCadlag.continuousAt_of_leftLim_eq z.isCadlag ?_
  set h' : ℕ → ℝ := fun n => ((t : ℝ) - a) / ((n + 2 : ℕ) : ℝ) with hh'
  have hpos : ∀ n, 0 < h' n := fun n => div_pos (sub_pos.2 hat) (by positivity)
  have hlt : ∀ n, h' n < (t : ℝ) - a := fun n => div_lt_self (sub_pos.2 hat) (by
    have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)]
    linarith)
  have hlim : Tendsto h' atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 2)
  -- the time changes `λₙ` with `t ↦ t − hₙ`
  have hs : ∀ n, ∀ i < 2, nodes3 a ((t : ℝ) - h' n) b i < nodes3 a ((t : ℝ) - h' n) b (i + 1) :=
    fun n => nodes3_lt (by linarith [hlt n]) (by linarith [hpos n])
  have ht3 : ∀ i < 2, nodes3 a (t : ℝ) b i < nodes3 a (t : ℝ) b (i + 1) := nodes3_lt hat htb
  set lam : ℕ → Icc a b ≃o Icc a b := fun n =>
    piecewiseLinearTimeChange (nodes3 a (t : ℝ) b) (nodes3 a ((t : ℝ) - h' n) b) 2 ht3 (hs n)
      (by simp [nodes3]) (by simp [nodes3]) (by simp [nodes3]) (by simp [nodes3]) with hlam
  have hlamt : ∀ n, (lam n t : ℝ) = (t : ℝ) - h' n := fun n =>
    piecewiseLinear_node ht3 (j := 1) (by norm_num)
  set zn : ℕ → SkorokhodSpace (Icc a b) E := fun n =>
    SkorokhodSpace.mk (z ∘ lam n) (IsCadlag.comp_orderIso z.isCadlag (lam n)) with hzn
  have hzn_lim : Tendsto zn atTop (𝓝 z) := by
    rw [tendsto_iff_edist_tendsto_0]
    have hb : ∀ n, edist (zn n) z ≤ ENNReal.ofReal (h' n) := fun n => by
      rw [SkorokhodSpace.edist_eq]
      refine (skorokhodEDist_le _ _ (lam n).symm).trans (max_le ?_ (iSup_le fun s => ?_))
      · rw [timeChangeEDist_symm]
        refine timeChangeEDist_piecewiseLinearTimeChange_le fun j hj => ?_
        interval_cases j <;> simp [nodes3, abs_of_pos (hpos n), (hpos n).le]
      · simp [hzn]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hb
    simpa using ENNReal.tendsto_ofReal hlim
  have h1 : Tendsto (fun n => zn n t) atTop (𝓝 (z t)) := h.tendsto.comp hzn_lim
  have hseq : Tendsto (fun n => lam n t) atTop (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · rw [tendsto_subtype_rng]
      have := hlim.const_sub (t : ℝ)
      rw [sub_zero] at this
      exact this.congr fun n => (hlamt n).symm
    · show (lam n t : ℝ) < t
      rw [hlamt]; linarith [hpos n]
  have h2 : Tendsto (fun n => zn n t) atTop (𝓝 (leftLim (z : Icc a b → E) t)) :=
    (z.isCadlag.tendsto_nhdsLT_leftLim t).comp hseq
  exact tendsto_nhds_unique h2 h1

/-- **Problem 1.14.4** (p. 108): the coordinate projection `w ↦ w(t)` of `D[a, b]` is continuous
at `z` for the Skorokhod topology if and only if `z` is continuous at `t`, for every interior
time `a < t < b`; it is continuous everywhere at `t = b` (`continuousAt_skorokhodSpace_apply`). -/
theorem continuousAt_skorokhodSpace_apply_iff {t : Icc a b} (hat : a < (t : ℝ)) (htb : (t : ℝ) < b)
    {z : SkorokhodSpace (Icc a b) E} :
    ContinuousAt (fun w : SkorokhodSpace (Icc a b) E => w t) z ↔
      ContinuousAt (z : Icc a b → E) t :=
  ⟨continuousAt_of_continuousAt_skorokhodSpace_apply hat htb,
    fun h => continuousAt_skorokhodSpace_apply (Or.inr h)⟩

end Projection

/-! ### Problem 1.14.5: addition -/

section Addition

/-- The pointwise sum `z₁ + z₂` of two cadlag functions, as an element of `D(T, E)`. -/
def skorokhodAdd {T E : Type*} [LinearOrder T] [TopologicalSpace T] [TopologicalSpace E] [Add E]
    [ContinuousAdd E] (z₁ z₂ : SkorokhodSpace T E) : SkorokhodSpace T E :=
  SkorokhodSpace.mk ((z₁ : T → E) + z₂) (IsCadlag.add z₁.isCadlag z₂.isCadlag)

@[simp] theorem coe_skorokhodAdd {T E : Type*} [LinearOrder T] [TopologicalSpace T]
    [TopologicalSpace E] [Add E] [ContinuousAdd E] (z₁ z₂ : SkorokhodSpace T E) :
    ⇑(skorokhodAdd z₁ z₂) = (z₁ : T → E) + z₂ := rfl

theorem skorokhodAdd_comm {T E : Type*} [LinearOrder T] [TopologicalSpace T]
    [TopologicalSpace E] [AddCommMagma E] [ContinuousAdd E] (z₁ z₂ : SkorokhodSpace T E) :
    skorokhodAdd z₁ z₂ = skorokhodAdd z₂ z₁ :=
  SkorokhodSpace.ext fun t => add_comm (z₁ t) (z₂ t)

/-- **Problem 1.14.5, measurability** (p. 108): addition `D[a, b] × D[a, b] → D[a, b]` is
measurable for the product of the Borel σ-fields of the Skorokhod topology, for values in a
separable normed group (the book: `ℝ`). For separable `E` the space `D[a, b]` is separable
(Problem 1.14.6), so the product σ-field is the Borel σ-field of the product. The proof uses
Lemma 1.14.1 (`measurable_skorokhodSpace_iff`). -/
theorem measurable_skorokhodAdd {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace (SkorokhodSpace (Icc a b) E)] [BorelSpace (SkorokhodSpace (Icc a b) E)]
    (hab : a < b) :
    Measurable fun p : SkorokhodSpace (Icc a b) E × SkorokhodSpace (Icc a b) E =>
      skorokhodAdd p.1 p.2 := by
  have := UniformSpace.secondCountable_of_separable E
  have hcoord : ∀ t : Icc a b, Measurable fun z : SkorokhodSpace (Icc a b) E => z t := fun t =>
    (measurable_skorokhodSpace_apply (E := E) t).mono BorelSpace.measurable_eq.ge le_rfl
  have h := (measurable_skorokhodSpace_iff hab
    (X := fun p : SkorokhodSpace (Icc a b) E × SkorokhodSpace (Icc a b) E =>
      skorokhodAdd p.1 p.2)).2 fun t =>
    ((hcoord t).comp measurable_fst).add ((hcoord t).comp measurable_snd)
  rwa [← BorelSpace.measurable_eq] at h

variable {T E : Type*} [LinearOrder T] [MetricSpace T] [OrderTopology T] [CompactSpace T]
  [NormedAddCommGroup E]

/-- Addition is continuous at `(z₁, z₂)` when `z₁` is continuous. -/
private theorem continuousAt_skorokhodAdd_of_continuous_left {z₁ z₂ : SkorokhodSpace T E}
    (h : Continuous (z₁ : T → E)) :
    ContinuousAt (fun p : SkorokhodSpace T E × SkorokhodSpace T E => skorokhodAdd p.1 p.2)
      (z₁, z₂) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ0, hδ0, hδ0'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous h) (ε / 4) (by positivity)
  set r := min δ0 (ε / 8) with hrdef
  have hr : 0 < r := lt_min hδ0 (by positivity)
  refine ⟨r, hr, fun {p} hp => ?_⟩
  have h1 : dist p.1 z₁ < r := (le_max_left _ _).trans_lt hp
  have h2 : dist p.2 z₂ < r := (le_max_right _ _).trans_lt hp
  have hu : ∀ u, dist (p.1 u) (z₁ u) < r + ε / 4 := by
    intro u
    rw [← edist_lt_ofReal, SkorokhodSpace.edist_eq] at h1
    obtain ⟨ψ, hψ1, hψ2⟩ := exists_of_skorokhodEDist_lt h1
    have a1 := hψ2 (ψ.symm u)
    rw [ψ.apply_symm_apply, edist_lt_ofReal] at a1
    have a2 : edist (ψ (ψ.symm u)) (ψ.symm u) < ENNReal.ofReal r :=
      (le_iSup (fun s => edist (ψ s) s) (ψ.symm u)).trans_lt hψ1
    rw [ψ.apply_symm_apply, edist_lt_ofReal, dist_comm] at a2
    have a3 := hδ0' (a2.trans_le (min_le_left _ _))
    linarith [dist_triangle (p.1 u) (z₁ (ψ.symm u)) (z₁ u)]
  rw [← edist_lt_ofReal, SkorokhodSpace.edist_eq] at h2 ⊢
  obtain ⟨φ, hφ1, hφ2⟩ := exists_of_skorokhodEDist_lt h2
  refine (skorokhodEDist_le _ _ φ).trans_lt (max_lt (hφ1.trans_le
    (ENNReal.ofReal_le_ofReal (by linarith [min_le_right δ0 (ε / 8)]))) ?_)
  refine lt_of_le_of_lt (iSup_le fun t => (edist_le_ofReal (by positivity)).2 ?_)
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 (show 3 * ε / 4 < ε by linarith))
  simp only [coe_skorokhodAdd, Pi.add_apply]
  have b1 := hφ2 t
  rw [edist_lt_ofReal] at b1
  have b2 : edist (φ t) t < ENNReal.ofReal r := (le_iSup (fun s => edist (φ s) s) t).trans_lt hφ1
  rw [edist_lt_ofReal] at b2
  have b3 := hδ0' (b2.trans_le (min_le_left _ _))
  have b4 := hu (φ t)
  have b5 := dist_add_add_le (p.1 (φ t)) (p.2 (φ t)) (z₁ t) (z₂ t)
  have b6 := dist_triangle (p.1 (φ t)) (z₁ (φ t)) (z₁ t)
  have : r ≤ ε / 8 := min_le_right _ _
  linarith

/-- **Problem 1.14.5, continuity** (p. 108): addition `D(T, E) × D(T, E) → D(T, E)` is continuous
for the Skorokhod topology at every `(z₁, z₂)` such that `z₁` or `z₂` is continuous. The time set
is any compact linear order whose order topology comes from a metric (the book: `[0, 1]`); the
values lie in any normed group (the book: `ℝ`). -/
theorem continuousAt_skorokhodAdd {z₁ z₂ : SkorokhodSpace T E}
    (h : Continuous (z₁ : T → E) ∨ Continuous (z₂ : T → E)) :
    ContinuousAt (fun p : SkorokhodSpace T E × SkorokhodSpace T E => skorokhodAdd p.1 p.2)
      (z₁, z₂) := by
  rcases h with h | h
  · exact continuousAt_skorokhodAdd_of_continuous_left h
  · have := (continuousAt_skorokhodAdd_of_continuous_left (z₂ := z₁) h).comp
      (f := Prod.swap) (x := (z₁, z₂)) continuous_swap.continuousAt
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    exact skorokhodAdd_comm _ _

/-- The Skorokhod distance of a function to the zero function is at least each of its values. -/
private theorem edist_le_skorokhodEDist_zero {T F : Type*} [LinearOrder T] [PseudoEMetricSpace T]
    [NormedAddCommGroup F] (w : T → F) (x : T) :
    edist (w x) 0 ≤ skorokhodEDist w fun _ => (0 : F) :=
  le_iInf fun φ => le_max_of_le_right ((by rw [φ.apply_symm_apply] :
    edist (w x) 0 = edist (w (φ (φ.symm x))) 0).trans_le
      (le_iSup (fun t => edist (w (φ t)) ((fun _ => (0 : F)) t)) (φ.symm x)))

/-- **Problem 1.14.5, discontinuity** (p. 108): addition on `D[0, 1]` is not continuous for the
Skorokhod topology. At `(1{1/2 ≤ ·}, −1{1/2 ≤ ·})` the pairs `(1{1/2 − hₙ ≤ ·}, −1{1/2 + hₙ ≤ ·})`
converge, but their sums `1_{[1/2 − hₙ, 1/2 + hₙ)}` stay at Skorokhod distance `1` from the sum
`0` (the book's counterexample). -/
theorem not_continuousAt_skorokhodAdd :
    ¬ ContinuousAt (fun p : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ × SkorokhodSpace (Icc (0 : ℝ) 1) ℝ =>
      skorokhodAdd p.1 p.2)
      (SkorokhodSpace.mk (unitJump (1 / 2)) (isCadlag_unitJump _),
        SkorokhodSpace.mk (-unitJump (1 / 2)) ((isCadlag_unitJump _).continuous_comp
          continuous_neg)) := by
  intro hc
  set h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4) with hhdef
  have hpos : ∀ n, 0 < h n := fun n => by positivity
  have hle : ∀ n, h n ≤ 1 / 4 := fun n => by
    simp only [hhdef]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  have hlim : Tendsto h atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)).congr fun n => by
      simp only [hhdef, Function.comp_apply]; push_cast; ring
  set w₁ : ℕ → SkorokhodSpace (Icc (0 : ℝ) 1) ℝ := fun n =>
    SkorokhodSpace.mk (unitJump (1 / 2 - h n)) (isCadlag_unitJump _) with hw₁
  set w₂ : ℕ → SkorokhodSpace (Icc (0 : ℝ) 1) ℝ := fun n =>
    SkorokhodSpace.mk (-unitJump (1 / 2 + h n))
      ((isCadlag_unitJump _).continuous_comp continuous_neg) with hw₂
  have hmem : ∀ n, 1 / 2 - h n ∈ Ioo (0 : ℝ) 1 ∧ 1 / 2 + h n ∈ Ioo (0 : ℝ) 1 := fun n => by
    have := hpos n; have := hle n
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hb : ∀ n, skorokhodEDist (unitJump (1 / 2 - h n)) (unitJump (1 / 2)) ≤
      ENNReal.ofReal (h n) ∧ skorokhodEDist (unitJump (1 / 2 + h n)) (unitJump (1 / 2)) ≤
      ENNReal.ofReal (h n) := fun n => by
    refine ⟨(skorokhodEDist_unitJump_le (hmem n).1 hhalf).trans (le_of_eq ?_),
      (skorokhodEDist_unitJump_le (hmem n).2 hhalf).trans (le_of_eq ?_)⟩
    · rw [show 1 / 2 - h n - 1 / 2 = -h n by ring, abs_neg, abs_of_pos (hpos n)]
    · rw [show 1 / 2 + h n - 1 / 2 = h n by ring, abs_of_pos (hpos n)]
  have hlim0 : Tendsto (fun n => ENNReal.ofReal (h n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim
  have h1 : Tendsto w₁ atTop (𝓝 (SkorokhodSpace.mk (unitJump (1 / 2)) (isCadlag_unitJump _))) := by
    rw [tendsto_iff_edist_tendsto_0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0 (fun _ => bot_le)
      fun n => (hb n).1
  have h2 : Tendsto w₂ atTop (𝓝 (SkorokhodSpace.mk (-unitJump (1 / 2))
      ((isCadlag_unitJump _).continuous_comp continuous_neg))) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0 (fun _ => bot_le)
      fun n => ?_
    rw [SkorokhodSpace.edist_eq]
    refine le_trans ?_ (hb n).2
    exact skorokhodEDist_comp_le (f := fun x : ℝ => -x)
      (fun x y => by rw [edist_neg_neg]) _ _
  have hsum := hc.tendsto.comp (h1.prodMk_nhds h2)
  rw [tendsto_iff_edist_tendsto_0] at hsum
  have hzero : skorokhodAdd (SkorokhodSpace.mk (unitJump (1 / 2)) (isCadlag_unitJump _))
      (SkorokhodSpace.mk (-unitJump (1 / 2))
        ((isCadlag_unitJump _).continuous_comp continuous_neg)) =
      SkorokhodSpace.mk (fun _ => (0 : ℝ)) IsCadlag.const :=
    SkorokhodSpace.ext fun t => by simp
  have hge : ∀ n, (1 : ℝ≥0∞) ≤ edist (skorokhodAdd (w₁ n) (w₂ n))
      (SkorokhodSpace.mk (fun _ => (0 : ℝ)) IsCadlag.const) := fun n => by
    rw [SkorokhodSpace.edist_eq]
    refine le_trans (le_of_eq ?_) (edist_le_skorokhodEDist_zero _ ⟨1 / 2, by norm_num, by norm_num⟩)
    have e1 : unitJump (1 / 2 - h n) ⟨1 / 2, by norm_num, by norm_num⟩ = 1 := by
      simp only [unitJump]
      rw [indicator_of_mem]
      simp only [mem_ofPred_eq]
      linarith [hpos n]
    have e2 : unitJump (1 / 2 + h n) ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := by
      simp only [unitJump]
      rw [indicator_of_notMem]
      simp only [mem_ofPred_eq, not_le]
      linarith [hpos n]
    simp only [hw₁, hw₂, coe_skorokhodAdd, SkorokhodSpace.coe_mk, Pi.add_apply, Pi.neg_apply,
      e1, e2]
    simp
  simp only [Function.comp_def, hzero] at hsum
  have := ge_of_tendsto' hsum hge
  simp at this

end Addition

/-! ### Non-vacuity -/

section Examples

/-- The Borel σ-field on the real `D[0, 1]`, a local instance for the examples below. -/
private noncomputable abbrev measurableSpaceD01 :
    MeasurableSpace (SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) := borel _

attribute [local instance] measurableSpaceD01

private theorem borelSpaceD01 : BorelSpace (SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) := ⟨rfl⟩

attribute [local instance] borelSpaceD01

/-- Jump times `1/2 + 1/(n + 8)`, decreasing to `1/2`. -/
private noncomputable def jumpTime (n : ℕ) : ℝ := 1 / 2 + 1 / ((n : ℝ) + 8)

private theorem jumpTime_mem (n : ℕ) :
    jumpTime n ∈ Ioo (0 : ℝ) 1 ∧ (1 / 4 : ℝ) < min (jumpTime n) (1 - jumpTime n) := by
  have h0 : 0 < 1 / ((n : ℝ) + 8) := by positivity
  have h1 : 1 / ((n : ℝ) + 8) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simp only [jumpTime]
  exact ⟨⟨by linarith, by linarith⟩, lt_min (by linarith) (by linarith)⟩

private theorem tendsto_jumpTime : Tendsto jumpTime atTop (𝓝 (1 / 2)) := by
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 7)).const_add
    (1 / 2 : ℝ)
  rw [add_zero] at this
  refine this.congr fun n => ?_
  simp only [jumpTime, Function.comp_apply]
  push_cast
  ring

/-- The net of jumps `1{1/2 + 1/(n + 8) ≤ ·}` in `D[0, 1]`, on a one-point probability space. -/
private noncomputable def jumpNet (n : ℕ) (_ : Unit) : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ :=
  SkorokhodSpace.mk (unitJump (jumpTime n)) (isCadlag_unitJump _)

/-- **Non-vacuity of `asymptoticallyTight_skorokhodSpace_of_skorokhodModulus`** (Theorem 1.14.5):
the net of jumps at `1/2 + 1/(n + 8)` satisfies its hypotheses with `S = [0, 1]` (values in
`{0, 1}`, and `w'(Xₙ, 1/4) = 0`), so it is asymptotically tight for the Skorokhod topology,
although its members are at uniform distance `1` from each other. -/
private theorem asymptoticallyTight_jumpNet :
    AsymptoticallyTight (fun _ : ℕ => Measure.dirac ()) jumpNet atTop := by
  refine asymptoticallyTight_skorokhodSpace_of_skorokhodModulus one_pos dense_univ (mem_univ _)
    (fun t _ => ?_) fun ε η hε hη => ⟨1 / 4, by norm_num, ?_⟩
  · intro ε hε
    refine ⟨{0, 1}, (Set.toFinite _).isCompact, fun δ hδ => ?_⟩
    have : ∀ n, {ω : Unit | jumpNet n ω t ∉ thickening δ ({0, 1} : Set ℝ)} = ∅ := by
      intro n
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      refine self_subset_thickening hδ _ ?_
      simp only [jumpNet, SkorokhodSpace.coe_mk, unitJump, indicator_apply]
      split_ifs <;> simp
    simp only [this, measure_empty, limsup_const]
    exact bot_le
  · have : ∀ n, {ω : Unit | ENNReal.ofReal ε <
        skorokhodModulus (jumpNet n ω : Icc (0 : ℝ) 1 → ℝ) (1 / 4)} = ∅ := by
      intro n
      ext ω
      simp only [jumpNet, SkorokhodSpace.coe_mk, mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_lt]
      rw [skorokhodModulus_unitJump_eq_zero (jumpTime_mem n).1 (jumpTime_mem n).2]
      exact bot_le
    simp only [this, measure_empty, limsup_const]
    exact ENNReal.ofReal_pos.2 hη

/-- Non-vacuity of the necessity parts of Theorem 1.14.5 and of its last sentence, for the net
of jumps. -/
example (t : Icc (0 : ℝ) 1) :
    AsymptoticallyTight (fun _ : ℕ => Measure.dirac ()) (fun n ω => jumpNet n ω t) atTop :=
  asymptoticallyTight_jumpNet.apply_skorokhodSpace t

example : ∃ δ > 0, limsup (fun n => Measure.dirac () {ω : Unit | ENNReal.ofReal (1 / 2) <
    skorokhodModulus (jumpNet n ω : Icc (0 : ℝ) 1 → ℝ) δ}) atTop < ENNReal.ofReal (1 / 2) :=
  asymptoticallyTight_jumpNet.limsup_skorokhodModulus_lt (by norm_num) (by norm_num)

example : AsymptoticallyTight (fun _ : ℕ => Measure.dirac ())
    (fun n ω => ⨆ t, dist (jumpNet n ω t) 0) atTop :=
  asymptoticallyTight_jumpNet.iSup_dist_apply 0

/-- The times other than `1/2`. -/
private def offHalf : Set (Icc (0 : ℝ) 1) := {t | (t : ℝ) ≠ 1 / 2}

private theorem countable_compl_offHalf : offHalfᶜ.Countable := by
  refine Set.Subsingleton.countable fun x hx y hy => Subtype.ext ?_
  simp only [offHalf, mem_compl_iff, mem_ofPred_eq, not_not] at hx hy
  rw [hx, hy]

private theorem one_mem_offHalf :
    (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ offHalf := by
  simp only [offHalf, mem_ofPred_eq]
  norm_num

/-- **Non-vacuity of `dense_of_countable_compl_Icc`**: `[0, 1]` without `1/2` is dense. -/
example : Dense offHalf := dense_of_countable_compl_Icc one_pos countable_compl_offHalf

/-- The marginals of the net of jumps off `1/2` converge to those of the jump at `1/2`. -/
private theorem weakConv_jumpNet_marginal {k : ℕ} (t : Fin k → Icc (0 : ℝ) 1)
    (ht : ∀ j, t j ∈ offHalf) :
    WeakConv (fun _ : ℕ => Measure.dirac ()) (fun n ω j => jumpNet n ω (t j)) atTop
      ((Measure.dirac (SkorokhodSpace.mk (unitJump (1 / 2)) (isCadlag_unitJump _))).map
        fun z j => z (t j)) := by
  have hev : ∀ᶠ n in atTop,
      (fun j => unitJump (jumpTime n) (t j)) = fun j => unitJump (1 / 2) (t j) := by
    have : ∀ j, ∀ᶠ n in atTop, unitJump (jumpTime n) (t j) = unitJump (1 / 2) (t j) := by
      intro j
      rcases lt_or_gt_of_ne (show ((t j : ℝ)) ≠ 1 / 2 from ht j) with h | h
      · refine Eventually.of_forall fun n => ?_
        have : (t j : ℝ) < jumpTime n := by
          have : 0 < 1 / ((n : ℝ) + 8) := by positivity
          simp only [jumpTime]; linarith
        simp only [unitJump, indicator_apply, mem_ofPred_eq]
        rw [ite_eq_right (not_le.2 this), ite_eq_right (not_le.2 h)]
      · filter_upwards [tendsto_jumpTime.eventually (gt_mem_nhds h)] with n hn
        simp only [unitJump, indicator_apply, mem_ofPred_eq]
        rw [ite_eq_left hn.le, ite_eq_left h.le]
    filter_upwards [eventually_all.2 this] with n hn
    funext j
    exact hn j
  have hm : Measurable fun (z : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) (j : Fin k) => z (t j) :=
    Measurable.of_eval fun j => measurable_skorokhodSpace_apply (t j)
  have hmap := Measure.map_dirac' hm (SkorokhodSpace.mk (unitJump (1 / 2)) (isCadlag_unitJump _))
  rw [hmap]
  intro f
  rw [integral_dirac]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  simp only [jumpNet, SkorokhodSpace.coe_mk, outerExp_const]
  rw [hn]

/-- **Non-vacuity of `asymptoticallyMeasurable_skorokhodSpace_of_marginals`**: the net of jumps,
with the marginals off `1/2`. -/
example : AsymptoticallyMeasurable (fun _ : ℕ => Measure.dirac ()) jumpNet atTop :=
  asymptoticallyMeasurable_skorokhodSpace_of_marginals one_pos
    (dense_of_countable_compl_Icc one_pos countable_compl_offHalf) one_mem_offHalf
    asymptoticallyTight_jumpNet fun _ t ht =>
      (weakConv_jumpNet_marginal t ht).asymptoticallyMeasurable

/-- **Non-vacuity of Theorem 1.14.2** (`weakConv_skorokhodSpace_iff` and
`exists_weakConv_skorokhodSpace_of_marginals`): the jumps at `1/2 + 1/(n + 8)` converge weakly,
for the Skorokhod topology, to the jump at `1/2`. The marginal at `1/2` itself does not
converge to that of the limit (it is `0` along the net and `1` for the limit), so `S` must avoid
`1/2`. -/
example : WeakConv (fun _ : ℕ => Measure.dirac ()) jumpNet atTop
    (Measure.dirac (SkorokhodSpace.mk (unitJump (1 / 2)) (isCadlag_unitJump _))) :=
  (weakConv_skorokhodSpace_iff one_pos).2 ⟨asymptoticallyTight_jumpNet, offHalf,
    countable_compl_offHalf, one_mem_offHalf, fun _ t ht => weakConv_jumpNet_marginal t ht⟩

example : ∃ L : Measure (SkorokhodSpace (Icc (0 : ℝ) 1) ℝ), IsProbabilityMeasure L ∧
    WeakConv (fun _ : ℕ => Measure.dirac ()) jumpNet atTop L :=
  exists_weakConv_skorokhodSpace_of_marginals one_pos countable_compl_offHalf one_mem_offHalf
    asymptoticallyTight_jumpNet fun _ t ht => ⟨_, inferInstance, weakConv_jumpNet_marginal t ht⟩

/-- **Application of `measure_eq_of_map_apply_eq`** (not a non-vacuity witness: the hypothesis
is assumed, not proved): two Dirac laws on `D[0, 1]` at jumps whose marginals agree off `1/2`
are equal. Non-vacuity of the lemma is witnessed by its use in
`exists_weakConv_skorokhodSpace_of_marginals`, whose example above has a nontrivial conclusion. -/
example (u : ℝ)
    (h : ∀ (k : ℕ) (t : Fin k → Icc (0 : ℝ) 1), (∀ j, t j ∈ offHalf) →
      (Measure.dirac (SkorokhodSpace.mk (unitJump u) (isCadlag_unitJump _))).map
          (fun z j => z (t j)) =
        (Measure.dirac (SkorokhodSpace.mk (unitJump (1 / 2)) (isCadlag_unitJump _))).map
          (fun z j => z (t j))) :
    Measure.dirac (SkorokhodSpace.mk (unitJump u) (isCadlag_unitJump _)) =
      Measure.dirac (SkorokhodSpace.mk (unitJump (1 / 2)) (isCadlag_unitJump _)) :=
  measure_eq_of_map_apply_eq one_pos (dense_of_countable_compl_Icc one_pos countable_compl_offHalf)
    one_mem_offHalf h

/-- **Non-vacuity of `measurable_skorokhodAdd` and `continuousAt_skorokhodAdd`**: addition on the
real `D[0, 1]` is measurable, and continuous at a pair whose first member is constant. -/
example : Measurable fun p : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ × SkorokhodSpace (Icc (0 : ℝ) 1) ℝ =>
    skorokhodAdd p.1 p.2 :=
  measurable_skorokhodAdd one_pos

example (z : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) :
    ContinuousAt (fun p : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ × SkorokhodSpace (Icc (0 : ℝ) 1) ℝ =>
      skorokhodAdd p.1 p.2) (SkorokhodSpace.mk (fun _ => 1) IsCadlag.const, z) :=
  continuousAt_skorokhodAdd (Or.inl continuous_const)

/-- **Non-vacuity of `continuousAt_skorokhodSpace_apply_iff`** (Problem 1.14.4): the projection
at `1/2` is not continuous at the jump `1{1/2 ≤ ·}`. -/
example : ¬ ContinuousAt
    (fun w : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ => w ⟨1 / 2, by norm_num, by norm_num⟩)
    (SkorokhodSpace.mk (unitJump (1 / 2)) (isCadlag_unitJump _)) := by
  rw [continuousAt_skorokhodSpace_apply_iff (by norm_num) (by norm_num)]
  exact not_continuousAt_unitJump (by norm_num) (by norm_num)

end Examples

end EmpiricalProcess
