/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodComplete
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import EmpiricalProcess.Weak.Portmanteau
import EmpiricalProcess.Weak.WeakConvergence

/-!
# Compactness, the Borel σ-field and tightness in `D[a, b]`

van der Vaart and Wellner (2023), §1.14.1 (pp. 83–87): relative compactness through the modulus
`w'`, Lemma 1.14.1 (the Borel σ-field of the Skorokhod topology is the projection σ-field), and
the parts of Theorem 1.14.2 and Addendum 1.14.3 that follow from the Polish property and the
continuity of the coordinate projections.

## Main declarations

* `isCompact_closure_of_forall_skorokhodModulus_lt`: a set of `D[a, b]` with values in a totally
  bounded set and uniformly small modulus `w'` has compact closure for the Skorokhod topology
  (the deterministic sufficiency part of **Theorem 1.14.5**, pp. 86–87; the bound on the values
  replaces the book's marginal condition on a dense set containing the right endpoint, and the
  two are equivalent given the `w'` condition, by the second bound of (1.14.7));
  `isCompact_closure_iff_forall_skorokhodModulus_lt`: for values in a proper space (for
  instance `ℝ`), compact closure is equivalent to uniform boundedness together with
  `sup_{z ∈ K} w'(z, δ) → 0`.
* `measurable_skorokhodSpace_apply`, `borel_skorokhodSpace_Icc`: **Lemma 1.14.1** (p. 83);
  `measurable_skorokhodSpace_iff`: a map into `D[a, b]` is Borel measurable if and only if its
  coordinates are (p. 84).
* `continuousAt_skorokhodSpace_apply`: coordinate projections are continuous at continuity points
  and at the right endpoint (Problem 1.14.4, used for Theorem 1.14.2).
* `isTight_skorokhodSpace_Icc`, `WeakConv.asymptoticallyTight_skorokhodSpace_Icc`: Borel laws on
  `D[a, b]` are tight, and weakly convergent nets are asymptotically tight (**Theorem 1.14.2**,
  "only if", first half).
* `WeakConv.apply_skorokhodSpace`: weak convergence implies convergence of the marginals at the
  right endpoint and at every `t` with `z(t) = z(t−)` almost surely under the limit
  (**Theorem 1.14.2**, "only if", second half, with **Addendum 1.14.3**, first sentence);
  `countable_setOf_measure_ne_leftLim_skorokhodSpace`: the remaining `t` form a countable set
  (Addendum 1.14.3, second sentence, for laws on `D[a, b]`).
* `isCompact_closure_unitJump`: non-vacuity of the compactness criterion; examples with a
  constant net in `D[0, 1]` (weak convergence to a Dirac law) give non-vacuity of
  `WeakConv.asymptoticallyTight_skorokhodSpace_Icc` and `WeakConv.apply_skorokhodSpace`.

## Conventions and deviations

* The time set is `[a, b]` with `a < b` (the book: `[0, 1]`); the values lie in a metric space
  (the book: `ℝ`): complete for the compactness criterion, separable for the description of the
  Borel σ-field and for tightness, complete and separable where the Polish property is used.
* Compactness: the book's set `K` is built from the random conditions of Theorem 1.14.5; here
  the uniform bound on `w'` and the totally bounded set of values are hypotheses. Total
  boundedness for the complete metric `d₀` comes from Problem 1.14.9
  (`skorokhodLogEDist_le_of_skorokhodEDist_lt`), as in the book.
* Lemma 1.14.1: the book proves the measurability of `z ↦ z(t)` through the continuous maps
  `z ↦ ε⁻¹ ∫_t^{t+ε} f(z(s)) ds` for real-valued `z`. Here, for values in any metric space,
  `{z(t) ∈ O}` for open `O` is a countable union of Skorokhod-closed sets of the form
  `{z : z(s) ∈ F for s ∈ [t, t + h)}` with `F` closed. For the converse inclusion the
  discretizations along uniform grids are measurable for the projection σ-field and converge to
  the identity, so the identity is measurable as a pointwise limit (in place of the book's
  passage through balls and separability).
* Theorem 1.14.2: the marginal statement is the "only if" direction with the set `S` of the
  addendum (written `L(z(t) ≠ z(t−)) = 0`). The density of that set is not stated formally; it
  follows from the countability statement `countable_setOf_measure_ne_leftLim_skorokhodSpace`.

## Not formalized

* The "if" direction of Theorem 1.14.2 for an arbitrary dense marginal set.

See also `EmpiricalProcess.Weak.SkorokhodWeakConvergence` for the "if" direction of
Theorem 1.14.2 (marginal sets with countable complement) and Theorem 1.14.5 for nets, and
`EmpiricalProcess.Weak.SkorokhodAldous` for Theorem 1.14.8 (tightness through stopping times);
the random-time inequalities it uses are in `EmpiricalProcess.Weak.SkorokhodRandomTimes`.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory
open scoped ENNReal

/-! ### Relative compactness -/

section Compact

variable {a b : ℝ} {E : Type*} [MetricSpace E]

/-- **Relative compactness through the modulus `w'`** (Theorem 1.14.5, sufficiency part of the
proof, pp. 86–87, in deterministic form): a set `K ⊆ D[a, b]` whose values lie in a totally
bounded set `V` and whose moduli `w'(z, δ)` are uniformly small as `δ ↓ 0` has compact closure
for the Skorokhod topology, for values in a complete metric space. The book derives the
uniform `w'` bound for its set `K` from (1.14.6); here it is a hypothesis. The proof passes to
the complete metric `d₀`, in which `K` is totally bounded by
`skorokhodLogEDist_le_of_skorokhodEDist_lt` (Problem 1.14.9). -/
theorem isCompact_closure_of_forall_skorokhodModulus_lt [CompleteSpace E] (hab : a < b)
    {K : Set (SkorokhodSpace (Icc a b) E)} {V : Set E} (hV : TotallyBounded V)
    (hKV : ∀ z ∈ K, ∀ t, z t ∈ V)
    (hw : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ K, skorokhodModulus (z : Icc a b → E) δ <
      ENNReal.ofReal ε) : IsCompact (closure K) := by
  have hKd : TotallyBounded K := totallyBounded_of_forall_skorokhodModulus_lt hab hV hKV hw
  set e : SkorokhodLogSpace a b E ≃ₜ SkorokhodSpace (Icc a b) E := SkorokhodLogSpace.homeomorph
  have hK' : TotallyBounded (e ⁻¹' K) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨γ, hγ, hKγ⟩ := hw (ε / 4) (by positivity)
    obtain ⟨η, hη, hU⟩ := exists_pos_forall_skorokhodEDist_lt_skorokhodLogEDist_lt (E := E) hab
      hε hγ
    obtain ⟨t, htK, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hKd η hη
    refine ⟨e.symm '' t, htfin.image _, fun y hy => ?_⟩
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hcover (show e y ∈ K from hy))
    refine mem_iUnion₂.2 ⟨e.symm c, mem_image_of_mem _ hc, ?_⟩
    rw [mem_ball, ← edist_lt_ofReal, edist_comm]
    rw [mem_ball, ← edist_lt_ofReal, edist_comm] at hyc
    exact hU c (e y) (hKγ c (htK hc)) hyc
  have hc := ((TotallyBounded.closure hK').isCompact_of_isClosed isClosed_closure).image
    e.continuous
  rwa [e.image_closure, e.image_preimage] at hc

/-- **Characterization of relatively compact subsets of `D[a, b]`** (the deterministic content of
Theorem 1.14.5, pp. 85–87): for values in a proper metric space (for instance `ℝ`), a set
`K ⊆ D[a, b]` has compact closure for the Skorokhod topology if and only if its values are
uniformly bounded and `w'(z, δ) → 0` as `δ ↓ 0` uniformly over `z ∈ K`. The uniform bound on
the values replaces the book's marginal condition on a dense set containing the right endpoint;
given the `w'` condition the two are equivalent, by the second bound of (1.14.7)
(`dist_le_of_skorokhodModulus_lt`). -/
theorem isCompact_closure_iff_forall_skorokhodModulus_lt [ProperSpace E] (hab : a < b)
    (c : E) {K : Set (SkorokhodSpace (Icc a b) E)} :
    IsCompact (closure K) ↔ (∃ M, ∀ z ∈ K, ∀ t, dist (z t) c ≤ M) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ K, skorokhodModulus (z : Icc a b → E) δ < ENNReal.ofReal ε := by
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab.le⟩⟩
  constructor
  · intro hK
    obtain ⟨M, hM⟩ := exists_forall_dist_le_of_isCompact hK c
    refine ⟨⟨M, fun z hz => hM z (subset_closure hz)⟩, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hKδ⟩ := exists_forall_skorokhodModulus_lt_of_isCompact hK
      (ENNReal.ofReal_pos.2 hε)
    exact ⟨δ, hδ, fun z hz => hKδ z (subset_closure hz)⟩
  · rintro ⟨⟨M, hM⟩, hw⟩
    exact isCompact_closure_of_forall_skorokhodModulus_lt hab
      (isCompact_closedBall c M).totallyBounded (fun z hz t => mem_closedBall.2 (hM z hz t)) hw

end Compact

/-! ### The Borel σ-field of `D[a, b]` -/

section Borel

variable {a b : ℝ} {E : Type*} [MetricSpace E]

/-- A neighbourhood of `t` from the right contains a block `[t, t + 1/(n + 1))`. -/
private theorem exists_nat_forall_mem_of_mem_nhdsGE {t : Icc a b} {U : Set (Icc a b)}
    (hU : U ∈ 𝓝[≥] t) :
    ∃ n : ℕ, ∀ s : Icc a b, t ≤ s → (s : ℝ) < t + 1 / ((n : ℝ) + 1) → s ∈ U := by
  by_cases htop : ∃ u, t < u
  · obtain ⟨u', hu'⟩ := htop
    obtain ⟨u, htu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hu').1 hU
    have hpos : (0 : ℝ) < (u : ℝ) - t := sub_pos.2 (Subtype.coe_lt_coe.2 htu)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    refine ⟨n, fun s hts hst => hsub ⟨hts, ?_⟩⟩
    rw [← Subtype.coe_lt_coe]
    linarith
  · push Not at htop
    refine ⟨0, fun s hts _ => ?_⟩
    rw [le_antisymm (htop s) hts]
    exact mem_of_mem_nhdsWithin self_mem_Ici hU

/-- The set of cadlag functions with values in a closed set `F` on a block `[t, t + h)` is closed
for the Skorokhod topology. -/
private theorem isClosed_setOf_forall_mem_block {t : Icc a b} {h : ℝ} {F : Set E}
    (hF : IsClosed F) :
    IsClosed {z : SkorokhodSpace (Icc a b) E |
      ∀ s : Icc a b, t ≤ s → (s : ℝ) < t + h → z s ∈ F} := by
  refine isClosed_of_closure_subset fun z hz s hts hsh => ?_
  -- points strictly to the right of `t`, and the right endpoint
  have key : ∀ s : Icc a b, t ≤ s → (s : ℝ) < t + h → (t < s ∨ (s : ℝ) = b) → z s ∈ F := by
    intro s hts hsh hs
    rw [← hF.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr, hrε, hP⟩ : ∃ r > 0, r ≤ ε ∧
        (t < s → r ≤ (s : ℝ) - t ∧ r ≤ t + h - s) := by
      by_cases hlt : t < s
      · have h1 : (0 : ℝ) < (s : ℝ) - t := sub_pos.2 (Subtype.coe_lt_coe.2 hlt)
        exact ⟨min ε (min ((s : ℝ) - t) (t + h - s)),
          lt_min hε (lt_min h1 (by linarith)), min_le_left _ _,
          fun _ => ⟨(min_le_right _ _).trans (min_le_left _ _),
            (min_le_right _ _).trans (min_le_right _ _)⟩⟩
      · exact ⟨ε, hε, le_rfl, fun h => absurd h hlt⟩
    obtain ⟨w, hwA, hzw⟩ := Metric.mem_closure_iff.1 hz r hr
    have hd : skorokhodEDist (z : Icc a b → E) w < ENNReal.ofReal r := by
      rw [← SkorokhodSpace.edist_eq, edist_lt_ofReal]
      exact hzw
    obtain ⟨φ, hφ1, hφ2⟩ := exists_of_skorokhodEDist_lt hd
    set u := φ.symm s
    have hφu : φ u = s := φ.apply_symm_apply s
    have hu : t ≤ u ∧ (u : ℝ) < t + h := by
      rcases hs with hlt | hb
      · have h0 := (le_iSup (fun v => edist (φ v) v) u).trans_lt hφ1
        rw [edist_lt_ofReal, Subtype.dist_eq, Real.dist_eq, hφu, abs_lt] at h0
        obtain ⟨h1, h2⟩ := hP hlt
        exact ⟨Subtype.coe_le_coe.1 (by linarith), by linarith⟩
      · have hub : (u : ℝ) = b := coe_orderIso_Icc_of_eq_right φ.symm hb
        have hus : u = s := Subtype.ext (hub.trans hb.symm)
        rw [hus]
        exact ⟨hts, hsh⟩
    refine ⟨w u, hwA u hu.1 hu.2, ?_⟩
    have h0 := hφ2 u
    rw [hφu, edist_lt_ofReal] at h0
    linarith
  rcases lt_or_eq_of_le hts with hlt | heq
  · exact key s hts hsh (Or.inl hlt)
  subst heq
  by_cases hb : (t : ℝ) = b
  · exact key t le_rfl hsh (Or.inr hb)
  -- the left endpoint of the block, by right-continuity
  have htb : (t : ℝ) < b := lt_of_le_of_ne t.2.2 hb
  set B : Icc a b := ⟨b, t.2.1.trans t.2.2, le_rfl⟩
  have htB : t < B := Subtype.coe_lt_coe.1 htb
  have hfreq : ∃ᶠ s in 𝓝[>] t, z s ∈ F := by
    refine frequently_iff.2 fun hU => ?_
    obtain ⟨u, htu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' htB).1 hU
    have htu' : (t : ℝ) < u := Subtype.coe_lt_coe.2 htu
    have hm1 := min_le_left (u : ℝ) (t + h)
    have hm2 := min_le_right (u : ℝ) (t + h)
    have htm : (t : ℝ) < min (u : ℝ) (t + h) := lt_min htu' hsh
    set q : Icc a b := ⟨((t : ℝ) + min (u : ℝ) (t + h)) / 2, by linarith [t.2.1],
      by linarith [u.2.2]⟩
    have hq : (q : ℝ) = ((t : ℝ) + min (u : ℝ) (t + h)) / 2 := rfl
    have hq1 : t < q := Subtype.coe_lt_coe.1 (by rw [hq]; linarith)
    exact ⟨q, hsub ⟨hq1, Subtype.coe_lt_coe.1 (by rw [hq]; linarith)⟩,
      key q hq1.le (by rw [hq]; linarith) (Or.inl hq1)⟩
  exact hF.mem_of_frequently_of_tendsto hfreq (z.isCadlag.isRightContinuous t)

/-- **The coordinate projections of `D[a, b]` are Borel measurable** for the Skorokhod topology
(Lemma 1.14.1, p. 83, first half). The book proves this through the continuous maps
`z ↦ ε⁻¹ ∫_t^{t+ε} f(z(s)) ds` for real-valued `z`; here, for values in any metric space, the
event `{z(t) ∈ O}` for open `O` is written as a countable union of Skorokhod-closed sets
`{z : z(s) ∈ F for s ∈ [t, t + h)}`, with `F` closed. -/
theorem measurable_skorokhodSpace_apply [MeasurableSpace E] [BorelSpace E] (t : Icc a b) :
    Measurable[borel (SkorokhodSpace (Icc a b) E)]
      (fun z : SkorokhodSpace (Icc a b) E => z t) := by
  let _ : MeasurableSpace (SkorokhodSpace (Icc a b) E) := borel _
  have _ : BorelSpace (SkorokhodSpace (Icc a b) E) := ⟨rfl⟩
  refine measurable_of_isOpen fun O hO => ?_
  rcases eq_empty_or_nonempty Oᶜ with hc | hc
  · rw [compl_empty_iff.1 hc, preimage_univ]
    exact MeasurableSet.univ
  set F : ℕ → Set E := fun m => {x | 1 / ((m : ℝ) + 1) ≤ infDist x Oᶜ} with hFdef
  have hFc : ∀ m, IsClosed (F m) := fun m =>
    isClosed_le continuous_const (continuous_infDist_pt _)
  have hFO : ∀ m, F m ⊆ O := fun m x hx => by
    by_contra hxO
    have h1 := infDist_zero_of_mem (show x ∈ Oᶜ from hxO)
    have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    simp only [hFdef, mem_ofPred_eq] at hx
    linarith
  set A : ℕ → ℕ → Set (SkorokhodSpace (Icc a b) E) := fun m n =>
    {z | ∀ s : Icc a b, t ≤ s → (s : ℝ) < t + 1 / ((n : ℝ) + 1) → z s ∈ F m} with hAdef
  have hA : ∀ m n, IsClosed (A m n) := fun m n => isClosed_setOf_forall_mem_block (hFc m)
  have hset : (fun z : SkorokhodSpace (Icc a b) E => z t) ⁻¹' O = ⋃ m, ⋃ n, A m n := by
    ext z
    simp only [mem_preimage, mem_iUnion]
    constructor
    · intro hz
      have hpos : 0 < infDist (z t) Oᶜ :=
        (hO.isClosed_compl.notMem_iff_infDist_pos hc).1 (by simpa using hz)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hpos)
      have hU : (z : Icc a b → E) ⁻¹' ball (z t) (infDist (z t) Oᶜ / 2) ∈ 𝓝[≥] t :=
        continuousWithinAt_Ioi_iff_Ici.1 (z.isCadlag.isRightContinuous t)
          (ball_mem_nhds _ (half_pos hpos))
      obtain ⟨n, hn⟩ := exists_nat_forall_mem_of_mem_nhdsGE hU
      refine ⟨m, n, fun s hts hsn => ?_⟩
      have h1 := hn s hts hsn
      have h2 := infDist_le_infDist_add_dist (s := Oᶜ) (x := z t) (y := z s)
      rw [mem_preimage, mem_ball, dist_comm] at h1
      show 1 / ((m : ℝ) + 1) ≤ infDist (z s) Oᶜ
      linarith
    · rintro ⟨m, n, hz⟩
      have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact hFO m (hz t le_rfl (by linarith))
  rw [hset]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n => (hA m n).measurableSet

/-- **Lemma 1.14.1** (p. 83): the Borel σ-field of `D[a, b]` for the Skorokhod topology equals
the σ-field generated by the coordinate projections, for values in a separable metric space `E`
with its Borel σ-field (the book: `[0, 1]` and `ℝ`). The inclusion of the Borel σ-field in the
projection σ-field uses, as in the book, the discretizations `z_δ` along uniform grids, which
depend measurably on finitely many coordinates and converge to `z` by (1.14.7); the book's
passage through balls and the separability of `D[a, b]` is replaced by the measurability of
pointwise limits in a metrizable space. -/
theorem borel_skorokhodSpace_Icc [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] (hab : a < b) :
    borel (SkorokhodSpace (Icc a b) E) = ⨆ t : Icc a b,
      MeasurableSpace.comap (fun z : SkorokhodSpace (Icc a b) E => z t) ‹MeasurableSpace E› := by
  refine le_antisymm ?_ (iSup_le fun t => (measurable_skorokhodSpace_apply t).comap_le)
  set mP := ⨆ t : Icc a b,
    MeasurableSpace.comap (fun z : SkorokhodSpace (Icc a b) E => z t) ‹MeasurableSpace E›
    with hmP
  have := UniformSpace.secondCountable_of_separable E
  have hcoord : ∀ t : Icc a b, Measurable[mP] (fun z : SkorokhodSpace (Icc a b) E => z t) :=
    fun t => Measurable.of_comap_le (le_iSup (fun t => MeasurableSpace.comap
      (fun z : SkorokhodSpace (Icc a b) E => z t) ‹MeasurableSpace E›) t)
  set g : ℕ → ℕ → ℝ := fun n => uniformGrid a b (n + 1) with hgdef
  have hg : ∀ n, ∀ j < n + 1, g n j < g n (j + 1) := fun n j _ =>
    uniformGrid_lt hab (Nat.succ_pos n) j
  have hg0 : ∀ n, g n 0 = a := fun n => uniformGrid_zero a b _
  have hgl : ∀ n, g n (n + 1) = b := fun n => uniformGrid_self a b (Nat.succ_pos n)
  set S : ∀ n, (Fin (n + 2) → E) → SkorokhodSpace (Icc a b) E := fun n c =>
    SkorokhodSpace.mk (gridStep (g n) (n + 1) fun j => c ⟨min j (n + 1), by omega⟩)
      (isCadlag_gridStep (hg n) (hg0 n) (hgl n) _) with hSdef
  have hS : ∀ n, Continuous (S n) := by
    intro n
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun c c' => ?_).continuous
    rw [NNReal.coe_one, one_mul]
    exact SkorokhodSpace.dist_le_of_forall_dist_le dist_nonneg fun x => dist_le_pi_dist c c' _
  set C : ∀ n, SkorokhodSpace (Icc a b) E → Fin (n + 2) → E := fun n z j =>
    z (projIcc a b hab.le (g n j)) with hCdef
  have hC : ∀ n, Measurable[mP] (C n) := fun n => Measurable.of_eval fun j => hcoord _
  have hdisc : ∀ n (z : SkorokhodSpace (Icc a b) E),
      ((S n (C n z) : SkorokhodSpace (Icc a b) E) : Icc a b → E) =
        gridDiscretization hab.le (g n) (n + 1) z := by
    intro n z
    funext x
    simp only [hSdef, hCdef, SkorokhodSpace.coe_mk, gridStep, gridDiscretization]
    rw [min_eq_left (gridIndex_le _)]
  have hlim : ∀ z : SkorokhodSpace (Icc a b) E, Tendsto (fun n => S n (C n z)) atTop (𝓝 z) := by
    intro z
    have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab.le⟩⟩
    rw [tendsto_iff_edist_tendsto_0]
    set δ : ℕ → ℝ := fun n => (b - a) / ((n + 1 : ℕ) : ℝ) with hδdef
    have hδ0 : Tendsto δ atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (tendsto_add_atTop_nat 1)
    have hδ : Tendsto δ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨hδ0, Eventually.of_forall fun n => div_pos (sub_pos.2 hab)
        (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity)⟩
    have hw := (IsCadlag.tendsto_skorokhodModulus z.isCadlag).comp hδ
    have h1 : Tendsto (fun n => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hδ0
    have h2 : Tendsto (fun n => 2 * skorokhodModulus (z : Icc a b → E) (δ n)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hw (Or.inr ENNReal.ofNat_ne_top)
    have hbound := h1.max h2
    rw [max_self] at hbound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ => bot_le) fun n => ?_
    rw [SkorokhodSpace.edist_eq, skorokhodEDist_comm, hdisc]
    exact skorokhodEDist_gridDiscretization_le_skorokhodModulus hab (hg n) (hg0 n) (hgl n)
      (fun j _ => (uniformGrid_gap a b (Nat.succ_pos n) j).le) z
  let _ : MeasurableSpace (SkorokhodSpace (Icc a b) E) := borel _
  have _ : BorelSpace (SkorokhodSpace (Icc a b) E) := ⟨rfl⟩
  have hmeas : Measurable[mP] (id : SkorokhodSpace (Icc a b) E → SkorokhodSpace (Icc a b) E) :=
    @measurable_of_tendsto_metrizable _ _ mP _ _ _ _ (fun n z => S n (C n z)) id
      (fun n => (hS n).measurable.comp (hC n)) (tendsto_pi_nhds.2 hlim)
  simpa [MeasurableSpace.comap_id] using hmeas.comap_le

/-- **Measurability of maps into `D[a, b]`** (p. 84, after Lemma 1.14.1): a map into `D[a, b]`
is Borel measurable for the Skorokhod topology if and only if all its coordinates `X(t)` are
measurable, for values in a separable metric space. -/
theorem measurable_skorokhodSpace_iff [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] (hab : a < b) {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → SkorokhodSpace (Icc a b) E} :
    Measurable[_, borel (SkorokhodSpace (Icc a b) E)] X ↔ ∀ t, Measurable fun ω => X ω t := by
  constructor
  · intro hX t
    exact (measurable_skorokhodSpace_apply t).comp hX
  · intro h
    rw [measurable_iff_comap_le, borel_skorokhodSpace_Icc hab, MeasurableSpace.comap_iSup]
    exact iSup_le fun t => by
      rw [MeasurableSpace.comap_comp]
      exact (h t).comap_le

end Borel

/-! ### Tightness and marginals -/

section Tight

variable {a b : ℝ} {E : Type*} [MetricSpace E]

/-- **Coordinate projections are continuous at continuity points** (Problem 1.14.4, p. 108, in
the form used for Theorem 1.14.2): `w ↦ w(t)` is continuous at `z` if `z` is continuous at `t`,
and at every `z` if `t = b`. -/
theorem continuousAt_skorokhodSpace_apply {t : Icc a b} {z : SkorokhodSpace (Icc a b) E}
    (hz : (t : ℝ) = b ∨ ContinuousAt (z : Icc a b → E) t) :
    ContinuousAt (fun w : SkorokhodSpace (Icc a b) E => w t) z := by
  rw [EMetric.continuousAt_iff]
  intro ε hε
  rcases hz with hb | hc
  · refine ⟨ε, hε, fun {w} hw => ?_⟩
    have hmax : ∀ u : Icc a b, u ≤ t := fun u => Subtype.coe_le_coe.1 (by rw [hb]; exact u.2.2)
    exact (edist_apply_le_skorokhodEDist (Or.inl hmax) _ _).trans_lt hw
  · obtain ⟨r, hr, hU⟩ := exists_pos_forall_skorokhodEDist_lt_edist_apply_lt hc hε
    refine ⟨r, hr, fun {w} hw => ?_⟩
    rw [edist_comm]
    exact hU w (by rw [← SkorokhodSpace.edist_eq, edist_comm]; exact hw)

/-- A cadlag function whose left limit at `t` equals its value is continuous at `t`. -/
theorem IsCadlag.continuousAt_of_leftLim_eq {T F : Type*} [LinearOrder T] [TopologicalSpace T]
    [OrderTopology T] [TopologicalSpace F] {z : T → F} (hz : IsCadlag z) {t : T}
    (h : leftLim z t = z t) : ContinuousAt z t := by
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨continuousWithinAt_Iio_iff_Iic.1 ?_, continuousWithinAt_Ioi_iff_Ici.1
    (hz.isRightContinuous t)⟩
  have := hz.tendsto_nhdsLT_leftLim t
  rwa [h] at this

/-- **Borel laws on `D[a, b]` are tight** (proof of Theorem 1.14.2, p. 84: "Because `D[0, 1]` is
Polish, every random element with values in `D[0, 1]` is tight"), for values in a complete
separable metric space. -/
theorem isTight_skorokhodSpace_Icc [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace (SkorokhodSpace (Icc a b) E)] [BorelSpace (SkorokhodSpace (Icc a b) E)]
    (hab : a < b) (L : Measure (SkorokhodSpace (Icc a b) E)) [IsProbabilityMeasure L] :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set (SkorokhodSpace (Icc a b) E), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ L K :=
  haveI := polishSpace_skorokhodSpace_Icc (E := E) hab
  isTight_of_polishSpace L

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

/-- **Theorem 1.14.2, "only if", tightness** (p. 84): a net of arbitrary maps into `D[a, b]`
that converges weakly for the Skorokhod topology to a Borel probability measure is
asymptotically tight, for values in a complete separable metric space (the book: real values on
`[0, 1]`). -/
theorem WeakConv.asymptoticallyTight_skorokhodSpace_Icc [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace (SkorokhodSpace (Icc a b) E)]
    [BorelSpace (SkorokhodSpace (Icc a b) E)] (hab : a < b)
    {X : ∀ i, Ω i → SkorokhodSpace (Icc a b) E} {L : Measure (SkorokhodSpace (Icc a b) E)}
    [IsProbabilityMeasure L] (h : WeakConv μ X l L) : AsymptoticallyTight μ X l :=
  h.asymptoticallyTight_of_isTight (isTight_skorokhodSpace_Icc hab L)

/-- **Theorem 1.14.2, "only if", marginals, with Addendum 1.14.3, first sentence** (pp. 84–85): if
`Xα ⇝ L` for the Skorokhod topology, then `(Xα(t₁), …, Xα(t_k)) ⇝ L ∘ (π_{t₁}, …, π_{t_k})⁻¹`
whenever every `tⱼ` is the right endpoint `b` or satisfies `z(tⱼ) = z(tⱼ−)` for `L`-almost every
`z`. The values lie in any separable metric space (the book: `ℝ`). -/
theorem WeakConv.apply_skorokhodSpace [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace (SkorokhodSpace (Icc a b) E)]
    [OpensMeasurableSpace (SkorokhodSpace (Icc a b) E)]
    {X : ∀ i, Ω i → SkorokhodSpace (Icc a b) E} {L : Measure (SkorokhodSpace (Icc a b) E)}
    [IsProbabilityMeasure L] (h : WeakConv μ X l L) {k : ℕ} (t : Fin k → Icc a b)
    (ht : ∀ j, (t j : ℝ) = b ∨
      L {z : SkorokhodSpace (Icc a b) E | z (t j) ≠ leftLim (z : Icc a b → E) (t j)} = 0) :
    WeakConv μ (fun i ω j => X i ω (t j)) l (L.map fun z j => z (t j)) := by
  have := UniformSpace.secondCountable_of_separable E
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure L
  have : Nonempty (Fin k → E) := ⟨fun j => z₀ (t j)⟩
  have hall : ∀ᵐ z ∂L, ∀ j, (t j : ℝ) = b ∨
      ContinuousAt ((z : SkorokhodSpace (Icc a b) E) : Icc a b → E) (t j) := by
    rw [ae_all_iff]
    intro j
    rcases ht j with hb | h0
    · exact Eventually.of_forall fun _ => Or.inl hb
    · have hset : {z : SkorokhodSpace (Icc a b) E |
            ¬ leftLim (z : Icc a b → E) (t j) = z (t j)} =
          {z : SkorokhodSpace (Icc a b) E | z (t j) ≠ leftLim (z : Icc a b → E) (t j)} := by
        ext z
        exact not_congr eq_comm
      have h1 : ∀ᵐ z ∂L,
          leftLim ((z : SkorokhodSpace (Icc a b) E) : Icc a b → E) (t j) = z (t j) := by
        rw [ae_iff, hset]
        exact h0
      exact h1.mono fun z hz => Or.inr (IsCadlag.continuousAt_of_leftLim_eq z.isCadlag hz)
  have hg : ∀ᵐ z ∂L, ContinuousAt (fun z : SkorokhodSpace (Icc a b) E => fun j => z (t j)) z := by
    filter_upwards [hall] with z hz
    exact continuousAt_pi.2 fun j => continuousAt_skorokhodSpace_apply (hz j)
  have : BorelSpace (Fin k → E) := Pi.borelSpace
  exact WeakConv.map_of_ae_continuousAt'' (E := Fin k → E)
    (g := fun z : SkorokhodSpace (Icc a b) E => fun j => z (t j)) h hg

/-- **Addendum 1.14.3, second sentence, for laws on `D[a, b]`** (p. 84): for a finite Borel
measure `L` on `D[a, b]`, with values in a separable metric space, `z(t) = z(t−)` for
`L`-almost every `z` except for at most countably many `t`. The coordinates are measurable by
Lemma 1.14.1 (`measurable_skorokhodSpace_apply`). -/
theorem countable_setOf_measure_ne_leftLim_skorokhodSpace [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace (SkorokhodSpace (Icc a b) E)]
    [BorelSpace (SkorokhodSpace (Icc a b) E)] (L : Measure (SkorokhodSpace (Icc a b) E))
    [IsFiniteMeasure L] :
    {t : Icc a b |
      L {z : SkorokhodSpace (Icc a b) E | z t ≠ leftLim (z : Icc a b → E) t} ≠ 0}.Countable := by
  have := UniformSpace.secondCountable_of_separable E
  exact countable_setOf_measure_ne_leftLim (μ := L)
    (X := fun z : SkorokhodSpace (Icc a b) E => (z : Icc a b → E)) (fun z => z.isCadlag)
    fun s => (measurable_skorokhodSpace_apply s).mono BorelSpace.measurable_eq.ge le_rfl

end Tight

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of `polishSpace_skorokhodSpace_Icc` and of the completeness of `d₀`**: the
real Skorokhod space `D[0, 1]` is Polish, although the Skorokhod metric `d` itself is not complete
(`not_completeSpace_skorokhodSpace_Icc`). -/
example : PolishSpace (SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) := polishSpace_skorokhodSpace_Icc one_pos

example : CompleteSpace (SkorokhodLogSpace 0 1 ℝ) := inferInstance

/-- Non-vacuity of Lemma 1.14.1 (`borel_skorokhodSpace_Icc`): the book's case `D[0, 1]` with real
values. -/
example : borel (SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) = ⨆ t : Icc (0 : ℝ) 1,
    MeasurableSpace.comap (fun z : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ => z t)
      Real.measurableSpace :=
  borel_skorokhodSpace_Icc one_pos

/-- **Non-vacuity of `isCompact_closure_of_forall_skorokhodModulus_lt`**: the jumps
`1{u ≤ ·}`, `1/3 ≤ u ≤ 2/3`, have compact closure in `D[0, 1]` for the Skorokhod topology,
although any two of them are at uniform distance `1`. -/
theorem isCompact_closure_unitJump :
    IsCompact (closure (range fun u : Icc ((1 : ℝ) / 3) (2 / 3) =>
      SkorokhodSpace.mk (unitJump u) (isCadlag_unitJump u))) := by
  refine isCompact_closure_of_forall_skorokhodModulus_lt (a := 0) (b := 1) one_pos
    (V := {0, 1}) ((Set.toFinite _).totallyBounded) ?_ fun ε hε => ⟨1 / 4, by norm_num, ?_⟩
  · rintro _ ⟨u, rfl⟩ t
    simp only [SkorokhodSpace.coe_mk, unitJump, indicator_apply, mem_ofPred_eq]
    split_ifs <;> simp
  · rintro _ ⟨u, rfl⟩
    have hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
    rw [SkorokhodSpace.coe_mk, skorokhodModulus_unitJump_eq_zero hu
      (lt_min (by linarith [u.2.1]) (by linarith [u.2.2]))]
    exact ENNReal.ofReal_pos.2 hε

section WeakExamples

/-- The Borel σ-field on the real `D[0, 1]`, a local instance for the examples below. -/
private noncomputable abbrev measurableSpaceExample :
    MeasurableSpace (SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) := borel _

attribute [local instance] measurableSpaceExample

private theorem borelSpaceExample : BorelSpace (SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) := ⟨rfl⟩

attribute [local instance] borelSpaceExample

/-- A constant net in `D[0, 1]` converges weakly to the Dirac law at its value. -/
private theorem weakConv_const_skorokhodSpace (z : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) :
    WeakConv (fun _ : ℕ => Measure.dirac ()) (fun _ _ => z) atTop (Measure.dirac z) := by
  intro f
  rw [integral_dirac]
  simp only [outerExp_const]
  exact tendsto_const_nhds

/-- **Non-vacuity of `WeakConv.asymptoticallyTight_skorokhodSpace_Icc`**: a constant net in
`D[0, 1]` converging weakly to a Dirac law. -/
example (z : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) :
    AsymptoticallyTight (fun _ : ℕ => Measure.dirac ()) (fun _ _ => z) atTop :=
  (weakConv_const_skorokhodSpace z).asymptoticallyTight_skorokhodSpace_Icc one_pos

/-- **Non-vacuity of `WeakConv.apply_skorokhodSpace`**: the marginal at the right endpoint of a
constant net in `D[0, 1]` converges to the image of the Dirac law. -/
example (z : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) :
    WeakConv (fun _ : ℕ => Measure.dirac ())
      (fun _ _ (_ : Fin 1) => z ⟨1, zero_le_one, le_rfl⟩) atTop
      ((Measure.dirac z).map fun w (_ : Fin 1) => w ⟨1, zero_le_one, le_rfl⟩) :=
  (weakConv_const_skorokhodSpace z).apply_skorokhodSpace (fun _ => ⟨1, zero_le_one, le_rfl⟩)
    fun _ => Or.inl rfl

end WeakExamples

end Examples

end EmpiricalProcess
