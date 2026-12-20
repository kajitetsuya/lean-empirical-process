/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Argmax
import EmpiricalProcess.Weak.OuterConvergence
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ConditionalProbability

/-!
# Weak, almost uniform and in probability convergence

van der Vaart and Wellner (2023), §1.10, pp. 57–65. Nets are indexed by a filter `l` on `ι`,
maps `Xα : Ωα → D` are arbitrary, and `μ α s` is the outer probability of an arbitrary set, as in
`EmpiricalProcess.Weak.Basic`.

## Main declarations

* `DistTendstoOuterProb`: `d(Xα, Yα) →P* 0`; Definition 1.10.1 is the case `Yα = c`.
* `WeakConv.of_distTendstoOuterProb`, `weakConv_of_distTendstoOuterProb`, `weakConv_dirac_iff`:
  **Lemma 1.10.2 (i)–(iii)**.
* `exists_continuity_partition`: step (i) of the proof of Theorems 1.10.3–1.10.4.
* `exists_tendsto_atTop_of_eventually`: the net `εα` of step (ii).
* `exists_measurable_distTendstoOuterProb`: **Proposition 1.10.12**.
* `exists_measurePreserving_almostUniform`: the construction of Theorems 1.10.3–1.10.4 and
  Addendum 1.10.5 (measure-preserving `φα`, almost uniform convergence; the perfectness of `φα`
  is `exists_preservesOuterMeasure_almostUniform` in `Weak.AlmostSureRepresentationPerfect`).
* `exists_almostSureRepresentation`, `exists_almostSureRepresentation_tendstoAlmostUniformly`:
  **Theorem 1.10.3**.
* `distTendstoOuterProb_const_iff`: on one probability space, `DistTendstoOuterProb` is
  `TendstoOuterProb` (Definition 1.9.1).
* `DistTendstoOuterProb.piecewise`: Problem 1.10.8 (i).

## Not formalized

* This file covers nontrivial index filters only. Theorem 1.10.4 (ii) with the perfectness of
  Addendum 1.10.5 is in `Weak.AlmostSureRepresentationPerfect`; Problem 1.10.6, the equivalence
  part of Problem 1.10.5, and Theorem 1.10.3 for trivial (hence for all) directed sets are in
  `Weak.TrivialFilter`; Theorem 1.10.4 (ii) fails for trivial directed sets (Problem 1.10.7);
  Examples 1.10.10–1.10.11 are in `Weak.ExpectationConvergence`. Proposition 1.10.12 for
  trivial index sets, and for every nonempty directed set, is in `Weak.MeasurableVersions`.
* Problems 1.10.1 (ii) and 1.10.2. Problems 1.10.3 (i) and 1.10.8 (ii) are in
  `Weak.ConvergenceCounterexamples`; Problems 1.10.3 (ii)–(iii) and 1.10.4 in
  `Weak.ConvergenceModesNets`; Problem 1.10.7 in `Weak.NoAlmostUniformRepresentation`;
  Problem 1.10.1 (i) in `Weak.OuterAlmostSureCovers`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

section InProbability

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  {X Y : ∀ i, Ω i → D} {L : Measure D}

omit [MeasurableSpace D] [OpensMeasurableSpace D] in
/-- **Convergence in outer probability of the distance** (Definition 1.10.1, p. 57, and the
hypothesis `d(Xα, Yα) →P* 0` of Lemma 1.10.2 (i)): `P*(d(Xα, Yα) > ε) → 0` for every `ε > 0`,
with `μ i` of a set being its outer probability. Definition 1.10.1 is `P*(d(Xα, c) > ε) → 0`,
the case of a constant `Yα = c`; the proof of Lemma 1.10.2 (i) uses `d(Xα, Yα)*`, which gives
the same number (`measure_lt_eq_measure_lt_measurableCover`). On a single probability space
this is `TendstoOuterProb` (Definition 1.9.1), see `distTendstoOuterProb_const_iff`. -/
def DistTendstoOuterProb (μ : ∀ i, Measure (Ω i)) (X Y : ∀ i, Ω i → D) (l : Filter ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ε < dist (X i ω) (Y i ω)}) l (𝓝 0)

/-- **Lemma 1.10.2 (i)** (p. 57): if `Xα ⇝ L` and `d(Xα, Yα) →P* 0`, then `Yα ⇝ L`. -/
theorem WeakConv.of_distTendstoOuterProb [IsProbabilityMeasure L] (hX : WeakConv μ X l L)
    (hXY : DistTendstoOuterProb μ X Y l) : WeakConv μ Y l L := by
  refine weakConv_of_forall_isClosed fun F hF => ?_
  have key : ∀ ε : ℝ, 0 < ε → limsup (fun i => μ i {ω | Y i ω ∈ F}) l ≤ L (cthickening ε F) := by
    intro ε hε
    set a : ι → ℝ≥0∞ := fun i => μ i {ω | X i ω ∈ cthickening ε F} with ha
    set b : ι → ℝ≥0∞ := fun i => μ i {ω | ε < dist (X i ω) (Y i ω)} with hb
    calc limsup (fun i => μ i {ω | Y i ω ∈ F}) l ≤ limsup (a + b) l := by
          refine limsup_le_limsup (Eventually.of_forall fun i => ?_)
          rw [Pi.add_apply, ha, hb]
          refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
          by_cases h : ε < dist (X i ω) (Y i ω)
          · exact Or.inr h
          · exact Or.inl (mem_cthickening_of_dist_le _ _ _ _ hω (not_lt.1 h))
      _ = limsup a l := ENNReal.limsup_add_of_right_tendsto_zero (hXY ε hε) a
      _ ≤ L (cthickening ε F) := hX.limsup_measure_le_of_isClosed isClosed_cthickening
  have hlim := tendsto_measure_cthickening_of_isClosed (μ := L) (s := F)
    ⟨1, one_pos, measure_ne_top _ _⟩ hF
  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds hlim (s := Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε

/-- **Lemma 1.10.2 (ii)** (p. 57): if `Xα →P* X` with `X` Borel measurable, then `Xα ⇝ X`. The
limit is a measurable map `Z α : Ω α → D` on the same space as `Xα`, with the same law `L` for
every `α` (as for the book's single `X`). -/
theorem weakConv_of_distTendstoOuterProb [IsProbabilityMeasure L] {Z : ∀ i, Ω i → D}
    (hZ : ∀ i, Measurable (Z i)) (hZL : ∀ i, (μ i).map (Z i) = L)
    (hXZ : DistTendstoOuterProb μ Z X l) : WeakConv μ X l L := by
  refine WeakConv.of_distTendstoOuterProb (fun f => ?_) hXZ
  refine tendsto_const_nhds.congr fun i => ?_
  rw [outerExp_eq_integral (isBoundedMap_comp f (Z i)) (f.continuous.measurable.comp (hZ i)),
    ← hZL i, integral_map (hZ i).aemeasurable f.continuous.aestronglyMeasurable]

/-- **Lemma 1.10.2 (iii)** (p. 57): `Xα →P* c` if and only if `Xα ⇝ c` (the Dirac measure). -/
theorem weakConv_dirac_iff (c : D) :
    WeakConv μ X l (Measure.dirac c) ↔ DistTendstoOuterProb μ X (fun _ _ => c) l := by
  constructor
  · intro h ε hε
    have hle : limsup (fun i => μ i {ω | ε < dist (X i ω) c}) l ≤ 0 := by
      calc limsup (fun i => μ i {ω | ε < dist (X i ω) c}) l
          ≤ limsup (fun i => μ i {ω | X i ω ∈ (ball c ε)ᶜ}) l := by
            refine limsup_le_limsup (Eventually.of_forall fun i => measure_mono fun ω hω => ?_)
            exact fun h' => lt_asymm h' (show ε < dist (X i ω) c from hω)
        _ ≤ Measure.dirac c (ball c ε)ᶜ :=
            h.limsup_measure_le_of_isClosed isOpen_ball.isClosed_compl
        _ = 0 := by
            rw [Measure.dirac_apply' _ isOpen_ball.measurableSet.compl]
            simp [mem_ball_self hε]
    exact tendsto_order.2 ⟨fun a ha => absurd ha (not_lt_zero),
      fun a ha => eventually_lt_of_limsup_lt (hle.trans_lt ha)⟩
  · intro h
    exact weakConv_of_distTendstoOuterProb (fun _ => measurable_const)
      (fun i => by rw [Measure.map_const, measure_univ, one_smul])
      (fun ε hε => (h ε hε).congr fun i => by simp only [dist_comm c])

/-- A constant sequence converges weakly to the Dirac measure at the constant. -/
theorem weakConv_const_dirac (c : D) : WeakConv μ (fun _ _ => c) l (Measure.dirac c) :=
  (weakConv_dirac_iff c).2 fun ε hε => by
    simp only [dist_self, not_lt.2 hε.le, ofPred_false, measure_empty]
    exact tendsto_const_nhds

end InProbability

/-! ### Measurable kernels, continuity partitions and nets -/

section Kernel

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}

/-- The **measurable kernel** `(toMeasurable ν sᶜ)ᶜ` of a set `s`: a measurable subset of `s`
whose measure is the inner measure `ν_*(s) = 1 − ν*(sᶜ)` (p. 6). The library's own name. -/
noncomputable def kernelSet (ν : Measure Ω') (s : Set Ω') : Set Ω' := (toMeasurable ν sᶜ)ᶜ

theorem measurableSet_kernelSet (ν : Measure Ω') (s : Set Ω') :
    MeasurableSet (kernelSet ν s) :=
  (measurableSet_toMeasurable ν _).compl

theorem kernelSet_subset (ν : Measure Ω') (s : Set Ω') : kernelSet ν s ⊆ s :=
  compl_subset_comm.1 (subset_toMeasurable ν _)

theorem measure_kernelSet [IsProbabilityMeasure ν] (s : Set Ω') :
    ν (kernelSet ν s) = 1 - ν sᶜ := by
  rw [kernelSet, prob_compl_eq_one_sub (measurableSet_toMeasurable ν _), measure_toMeasurable]

/-- `ν*(s − s_*) + 1 ≤ ν*(s) + ν*(sᶜ)`: the gap between the outer and the inner measure. -/
theorem measure_diff_kernelSet_add_one_le [IsProbabilityMeasure ν] (s : Set Ω') :
    ν (s \ kernelSet ν s) + 1 ≤ ν s + ν sᶜ := by
  have hsub : s \ kernelSet ν s ⊆ toMeasurable ν s ∩ toMeasurable ν sᶜ := fun ω hω =>
    ⟨subset_toMeasurable ν s hω.1, not_not.1 hω.2⟩
  have hU : toMeasurable ν s ∪ toMeasurable ν sᶜ = univ :=
    eq_univ_of_forall fun ω => (em (ω ∈ s)).imp (fun h => subset_toMeasurable ν s h)
      (fun h => subset_toMeasurable ν sᶜ h)
  have := measure_union_add_inter (μ := ν) (toMeasurable ν s) (measurableSet_toMeasurable ν sᶜ)
  rw [hU, measure_univ, measure_toMeasurable, measure_toMeasurable] at this
  rw [← this, add_comm 1]
  exact add_le_add (measure_mono (μ := ν) hsub) le_rfl

/-- The **kernel index** of a map `g : Ω' → ℕ`: `g ω` if `ω` lies in the measurable kernel of
the fibre `{g = g ω}`, and `0` otherwise. It is measurable even when `g` is not. The library's
own device for the sets `{Xα ∈ Bᵢ}_*` of p. 62. -/
noncomputable def kernelIndex (ν : Measure Ω') (g : Ω' → ℕ) (ω : Ω') : ℕ := by
  classical exact if ω ∈ kernelSet ν {ω' | g ω' = g ω} then g ω else 0

theorem kernelIndex_preimage {g : Ω' → ℕ} {j : ℕ} (hj : j ≠ 0) :
    kernelIndex ν g ⁻¹' {j} = kernelSet ν {ω | g ω = j} := by
  ext ω
  simp only [mem_preimage, mem_singleton_iff, kernelIndex]
  split_ifs with h
  · exact ⟨fun h' => h' ▸ h, fun h' => kernelSet_subset ν _ h'⟩
  · refine ⟨fun h' => absurd h'.symm hj, fun h' => ?_⟩
    have : g ω = j := kernelSet_subset ν _ h'
    exact absurd (this ▸ h') h

theorem measurable_kernelIndex (ν : Measure Ω') (g : Ω' → ℕ) :
    Measurable (kernelIndex ν g) := by
  refine measurable_to_countable' fun j => ?_
  rcases eq_or_ne j 0 with rfl | hj
  · have : kernelIndex ν g ⁻¹' {0} = (⋃ j : ℕ, kernelIndex ν g ⁻¹' {j + 1})ᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun h j h' => by omega, fun h => ?_⟩
      rcases Nat.eq_zero_or_eq_succ_pred (kernelIndex ν g ω) with h' | h'
      · exact h'
      · exact absurd h' (h _)
    rw [this]
    exact (MeasurableSet.iUnion fun j => by
      rw [kernelIndex_preimage (Nat.succ_ne_zero j)]; exact measurableSet_kernelSet ν _).compl
  · rw [kernelIndex_preimage hj]; exact measurableSet_kernelSet ν _

theorem kernelIndex_eq {g : Ω' → ℕ} {ω : Ω'} (h : ω ∈ kernelSet ν {ω' | g ω' = g ω}) :
    kernelIndex ν g ω = g ω := by
  simp [kernelIndex, h]

end Kernel

section Partition

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  {L : Measure D}

omit [MeasurableSpace D] [OpensMeasurableSpace D] in
/-- A map that is locally constant off `N` has the frontiers of its fibres inside `N`. -/
theorem frontier_preimage_singleton_subset {J : D → ℕ} {N : Set D}
    (h : ∀ x ∉ N, ∀ᶠ y in 𝓝 x, J y = J x) (j : ℕ) : frontier (J ⁻¹' {j}) ⊆ N := by
  intro x hx
  by_contra hxN
  have hx' : x ∈ closure (J ⁻¹' {j}) \ interior (J ⁻¹' {j}) := hx
  rcases eq_or_ne (J x) j with hj | hj
  · refine hx'.2 (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [h x hxN] with y hy
    show J y = j
    rw [hy, hj]
  · obtain ⟨y, hy1, hy2⟩ :=
      ((mem_closure_iff_frequently.1 hx'.1).and_eventually (h x hxN)).exists
    exact hj (hy2.symm.trans hy1)

/-- **Step (i) of the proof of Theorems 1.10.3–1.10.4** (p. 59): if `L` is concentrated on a
separable set, then for every `ε > 0` and `η > 0` there is a finite partition of `D` into
`L`-continuity sets `B₀, B₁, …, B_k` with `L(B₀) < η` and `diam Bⱼ < ε` for `j ≥ 1`. The
partition is the fibres `Bⱼ = J⁻¹{j}` of a measurable map `J : D → {0, …, k}` (the library's
encoding), and `diam Bⱼ < ε` is written `dist x y < ε` for `x, y ∈ Bⱼ`. The book takes
`L(B₀) < ε²`; here `η` is free. The radii of the balls are taken in `(ε/4, ε/2)` (the book:
`(ε/3, ε/2)`), the library's choice; any lower bound `> 0` works. Separability of the limit is
`L(Sᶜ) = 0` for a separable `S`. -/
theorem exists_continuity_partition [IsFiniteMeasure L]
    (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ L Sᶜ = 0) {ε : ℝ} (hε : 0 < ε)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (k : ℕ) (J : D → ℕ), Measurable J ∧ (∀ x, J x ≤ k) ∧
      (∀ j, L (frontier (J ⁻¹' {j})) = 0) ∧ (∀ x y, J x = J y → J x ≠ 0 → dist x y < ε) ∧
      L (J ⁻¹' {0}) < η := by
  classical
  obtain ⟨S, ⟨C, hCc, hSC⟩, hLS⟩ := hsep
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · have hS : S = ∅ := by simpa using hSC
    have h0 : L univ = 0 := by simpa [hS] using hLS
    refine ⟨0, fun _ => 0, measurable_const, fun _ => le_rfl,
      fun j => measure_mono_null (subset_univ _) h0, fun x y _ h => absurd rfl h, ?_⟩
    rw [measure_mono_null (subset_univ _) h0]
    exact hη
  obtain ⟨s, rfl⟩ := hCc.exists_eq_range hCne
  have hr : ∀ n, ∃ r ∈ Ioo (ε / 4) (ε / 2), L (frontier (ball (s n) r)) = 0 := fun n => by
    simpa only [thickening_singleton] using
      exists_null_frontier_thickening L {s n} (by linarith : ε / 4 < ε / 2)
  choose r hr hfr using hr
  set B : ℕ → Set D := fun n => ball (s n) (r n) with hB
  have hcover : ∀ x ∈ S, ∃ n, x ∈ B n := by
    intro x hx
    obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.1 (hSC hx) (ε / 4) (by positivity)
    exact ⟨n, (hn.trans (hr n).1 : dist x (s n) < r n)⟩
  set U : ℕ → Set D := fun k => {x | ∀ n < k, x ∉ B n} with hU
  have hUeq : ∀ k, U k = ⋂ n, ⋂ (_ : n < k), (B n)ᶜ := fun k => by ext x; simp [hU]
  have hUm : ∀ k, MeasurableSet (U k) := fun k => by
    rw [hUeq]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => measurableSet_ball.compl
  have hUanti : Antitone U := fun k k' hkk' x hx n hn => hx n (hn.trans_le hkk')
  have hUinter : L (⋂ k, U k) = 0 := by
    refine measure_mono_null (t := Sᶜ) (fun x hx hxS => ?_) hLS
    obtain ⟨n, hn⟩ := hcover x hxS
    exact mem_iInter.1 hx (n + 1) n (Nat.lt_succ_self n) hn
  have hlim := tendsto_measure_iInter_atTop (μ := L) (fun k => (hUm k).nullMeasurableSet)
    hUanti ⟨0, measure_ne_top _ _⟩
  rw [hUinter] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hη).exists
  -- the partition
  set D' : ℕ → Set D := fun n => B n ∩ U n with hD'
  have hD'm : ∀ n, MeasurableSet (D' n) := fun n => measurableSet_ball.inter (hUm n)
  set J : D → ℕ := fun x => ∑ n ∈ Finset.range k, (D' n).indicator (fun _ => n + 1) x
    with hJ
  have hJ0 : ∀ x ∈ U k, J x = 0 := fun x hx => Finset.sum_eq_zero fun n hn =>
    indicator_of_notMem (show x ∉ D' n from fun h => hx n (Finset.mem_range.1 hn) h.1) _
  have hJn : ∀ x, x ∉ U k → ∃ n < k, x ∈ D' n ∧ J x = n + 1 := by
    intro x hx
    have hex : ∃ n, n < k ∧ x ∈ B n := by
      by_contra hne
      exact hx fun n hn hxn => hne ⟨n, hn, hxn⟩
    have hmin : ∀ m < Nat.find hex, x ∉ B m := fun m hm h =>
      Nat.find_min hex hm ⟨hm.trans (Nat.find_spec hex).1, h⟩
    have hmem : x ∈ D' (Nat.find hex) := ⟨(Nat.find_spec hex).2, hmin⟩
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, hmem, ?_⟩
    show ∑ n ∈ Finset.range k, (D' n).indicator (fun _ => n + 1) x = _
    rw [Finset.sum_eq_single (Nat.find hex)]
    · exact indicator_of_mem hmem _
    · intro n _ hne
      refine indicator_of_notMem (fun h => ?_) _
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmin n hlt h.1
      · exact h.2 _ hgt hmem.1
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.find_spec hex).1) h
  refine ⟨k, J, ?_, fun x => ?_, fun j => ?_, fun x y hxy hx0 => ?_, ?_⟩
  · exact Finset.measurable_sum _ fun n _ => measurable_const.indicator (hD'm n)
  · by_cases hx : x ∈ U k
    · rw [hJ0 x hx]; exact Nat.zero_le _
    · obtain ⟨n, hn, -, hJx⟩ := hJn x hx
      omega
  · -- frontiers lie in the null set of the frontiers of the balls
    set N : Set D := ⋃ n, frontier (B n)
    have hN : L N = 0 := measure_iUnion_null hfr
    refine measure_mono_null (frontier_preimage_singleton_subset (N := N) (fun x hxN => ?_) j) hN
    have hball : ∀ n, ∀ᶠ y in 𝓝 x, (y ∈ B n ↔ x ∈ B n) := by
      intro n
      have hfn : x ∉ frontier (B n) := fun h => hxN (mem_iUnion.2 ⟨n, h⟩)
      by_cases hxn : x ∈ B n
      · filter_upwards [isOpen_ball.mem_nhds hxn] with y hy using iff_of_true hy hxn
      · have hcl : x ∉ closure (B n) := fun h => hfn ⟨h, by rwa [isOpen_ball.interior_eq]⟩
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
        exact iff_of_false (fun h => hy (subset_closure h)) hxn
    have hall := (Filter.eventually_all_finset (Finset.range k)).2 fun n _ => hball n
    filter_upwards [hall] with y hy
    refine Finset.sum_congr rfl fun n hn => ?_
    have hU' : (y ∈ U n ↔ x ∈ U n) :=
      forall_congr' fun m => imp_congr_right fun hm => not_congr
        (hy m (Finset.mem_range.2 (hm.trans (Finset.mem_range.1 hn))))
    have hmem : (y ∈ D' n ↔ x ∈ D' n) := and_congr (hy n hn) hU'
    by_cases hxD : x ∈ D' n
    · rw [indicator_of_mem hxD, indicator_of_mem (hmem.2 hxD)]
    · rw [indicator_of_notMem hxD, indicator_of_notMem (fun h => hxD (hmem.1 h))]
  · have hx : x ∉ U k := fun h => hx0 (hJ0 x h)
    have hy : y ∉ U k := fun h => hx0 (hxy.trans (hJ0 y h))
    obtain ⟨n, -, hxn, hJx⟩ := hJn x hx
    obtain ⟨n', -, hyn, hJy⟩ := hJn y hy
    have : n = n' := by omega
    subst this
    have h1 : dist x (s n) < r n := hxn.1
    have h2 : dist y (s n) < r n := hyn.1
    linarith [dist_triangle_right x y (s n), (hr n).2]
  · refine lt_of_le_of_lt (measure_mono fun x hx => ?_) hk
    by_contra h
    obtain ⟨n, -, -, hJx⟩ := hJn x h
    have : J x = 0 := hx
    omega

end Partition

/-- **Nets from a countable family of eventual properties** (step (ii) of the proof of
Theorems 1.10.3–1.10.4, p. 60, and the proof of Proposition 1.10.12, pp. 62–63): if the index
filter is *nontrivial* (it carries a net `δα > 0` with `δα → 0`, p. 58) and each `P m` holds
eventually, with `P 0` always, then there is a net `Mα → ∞` of natural numbers with `P Mα α`
for every `α`. In the book `εα = 1/Mα`. -/
theorem exists_tendsto_atTop_of_eventually {ι : Type*} {l : Filter ι}
    (hl : ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ Tendsto δ l (𝓝 0)) (P : ℕ → ι → Prop)
    (h0 : ∀ i, P 0 i) (hP : ∀ m, ∀ᶠ i in l, P m i) :
    ∃ M : ι → ℕ, Tendsto M l atTop ∧ ∀ i, P (M i) i := by
  classical
  obtain ⟨δ, hδ0, hδ⟩ := hl
  set S : ℕ → Set ι := fun m => {i | ∀ m' ≤ m, P m' i} with hSdef
  have hS : ∀ m, ∀ᶠ i in l, i ∈ S m := fun m => by
    have := (Filter.eventually_all_finset (Finset.range (m + 1))).2 fun m' _ => hP m'
    filter_upwards [this] with i hi m' hm'
    exact hi m' (Finset.mem_range.2 (Nat.lt_succ_of_le hm'))
  let M : ι → ℕ := fun i => if h : ∃ m, i ∉ S m then Nat.find h - 1 else ⌈(δ i)⁻¹⌉₊
  refine ⟨M, ?_, fun i => ?_⟩
  · rw [Filter.tendsto_atTop]
    intro m
    have hδm : ∀ᶠ i in l, δ i < ((m : ℝ) + 1)⁻¹ :=
      hδ.eventually_lt_const (by positivity)
    filter_upwards [hS (m + 1), hδm] with i hi hδi
    simp only [M]
    split_ifs with h
    · have : m + 1 < Nat.find h := by
        by_contra hle
        push Not at hle
        exact Nat.find_spec h fun m' hm' => hi m' (hm'.trans hle)
      omega
    · have h1 : ((m : ℝ) + 1) < (δ i)⁻¹ := (lt_inv_comm₀ (hδ0 i) (by positivity)).1 hδi
      have h2 : (m : ℝ) < ⌈(δ i)⁻¹⌉₊ := by linarith [Nat.le_ceil (δ i)⁻¹]
      exact_mod_cast h2.le
  · simp only [M]
    split_ifs with h
    · have hpos : 0 < Nat.find h := by
        rcases Nat.eq_zero_or_pos (Nat.find h) with h' | h'
        · exfalso
          have := Nat.find_spec h
          rw [h'] at this
          exact this fun m' hm' => by rw [Nat.le_zero.1 hm']; exact h0 i
        · exact h'
      have := Nat.find_min h (Nat.sub_lt hpos one_pos)
      push Not at this
      exact this _ le_rfl
    · push Not at h
      exact h _ _ le_rfl

/-! ### Continuity sets and Proposition 1.10.12 -/

section ContinuitySets

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  {X : ∀ i, Ω i → D} {L : Measure D}

/-- The portmanteau theorem for `L`-continuity sets, outer half (Theorem 1.3.4 (i) ⇒ (iii),
p. 17): `limsup P*(Xα ∈ B) ≤ L(B)` when `L(∂B) = 0`. -/
theorem WeakConv.limsup_measure_le_of_null_frontier [IsFiniteMeasure L]
    (h : WeakConv μ X l L) {B : Set D} (hB : L (frontier B) = 0) :
    limsup (fun i => μ i {ω | X i ω ∈ B}) l ≤ L B := by
  calc limsup (fun i => μ i {ω | X i ω ∈ B}) l
      ≤ limsup (fun i => μ i {ω | X i ω ∈ closure B}) l :=
        limsup_le_limsup (Eventually.of_forall fun i =>
          measure_mono (μ := μ i) fun ω hω => subset_closure hω)
    _ ≤ L (closure B) := h.limsup_measure_le_of_isClosed isClosed_closure
    _ ≤ L B := by
        rw [closure_eq_self_union_frontier]
        exact (measure_union_le _ _).trans (by rw [hB, add_zero])

/-- For an `L`-continuity set `B`, the gap `P*(Xα ∈ B) − P_*(Xα ∈ B)` between outer and inner
probability tends to zero, written as `P*({Xα ∈ B} − {Xα ∈ B}_*) → 0` with the measurable
kernel `{Xα ∈ B}_*` (proof of Proposition 1.10.12, p. 62). -/
theorem WeakConv.tendsto_measure_diff_kernelSet [IsProbabilityMeasure L]
    (h : WeakConv μ X l L) {B : Set D} (hBm : MeasurableSet B) (hB : L (frontier B) = 0) :
    Tendsto (fun i => μ i ({ω | X i ω ∈ B} \ kernelSet (μ i) {ω | X i ω ∈ B})) l (𝓝 0) := by
  have h1 := h.limsup_measure_le_of_null_frontier hB
  have h2 := h.limsup_measure_le_of_null_frontier (B := Bᶜ) (by rwa [frontier_compl])
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ.ne').ne'
  have e1 : ∀ᶠ i in l, μ i {ω | X i ω ∈ B} < L B + δ / 2 :=
    eventually_lt_of_limsup_lt (h1.trans_lt (ENNReal.lt_add_right (measure_ne_top _ _) hδ2))
  have e2 : ∀ᶠ i in l, μ i {ω | X i ω ∈ Bᶜ} < L Bᶜ + δ / 2 :=
    eventually_lt_of_limsup_lt (h2.trans_lt (ENNReal.lt_add_right (measure_ne_top _ _) hδ2))
  filter_upwards [e1, e2] with i h1 h2
  have key := measure_diff_kernelSet_add_one_le (ν := μ i) {ω | X i ω ∈ B}
  have hc : {ω | X i ω ∈ B}ᶜ = {ω | X i ω ∈ Bᶜ} := rfl
  rw [hc] at key
  have hsum : L B + L Bᶜ = 1 := by rw [measure_add_measure_compl hBm, measure_univ]
  have : μ i ({ω | X i ω ∈ B} \ kernelSet (μ i) {ω | X i ω ∈ B}) + 1 ≤ δ + 1 := by
    refine key.trans ?_
    calc μ i {ω | X i ω ∈ B} + μ i {ω | X i ω ∈ Bᶜ}
        ≤ (L B + δ / 2) + (L Bᶜ + δ / 2) := add_le_add h1.le h2.le
      _ = δ + 1 := by rw [add_add_add_comm, hsum, ENNReal.add_halves, add_comm]
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 this

/-- **Proposition 1.10.12** (p. 62): if `Xα ⇝ L` with `L` separable, then there are Borel
measurable maps `Yα : Ωα → D` with `d(Yα, Xα) →P* 0`.

Deviation: the book's proof splits into a nontrivial and a trivial directed set; this is the
nontrivial case, with the hypothesis `hl` (a net `δα > 0` with `δα → 0`, p. 58; it holds for
sequences, `l = atTop` on `ℕ`). The trivial case and the combined statement for directed sets
are in `Weak.MeasurableVersions`. Separability of `L` is `L(Sᶜ) = 0` for a separable
`S`. -/
theorem exists_measurable_distTendstoOuterProb [IsProbabilityMeasure L]
    (h : WeakConv μ X l L) (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ L Sᶜ = 0)
    (hl : ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ Tendsto δ l (𝓝 0)) :
    ∃ Y : ∀ i, Ω i → D, (∀ i, Measurable (Y i)) ∧ DistTendstoOuterProb μ Y X l := by
  classical
  rcases isEmpty_or_nonempty D with hD | hD
  · have hfalse : ∀ i, False := fun i => by
      have := nonempty_of_isProbabilityMeasure (μ i)
      exact hD.false (X i (Classical.arbitrary _))
    exact ⟨X, fun i => (hfalse i).elim, fun ε _ =>
      tendsto_const_nhds.congr fun i => (hfalse i).elim⟩
  choose k J hJm hJk hJfr hJd hJ0 using fun m : ℕ =>
    exists_continuity_partition hsep (L := L) (ε := 1 / ((m : ℝ) + 1)) (by positivity)
      (η := ((m : ℝ≥0∞) + 1)⁻¹) (ENNReal.inv_pos.2 (by simp))
  set c : ℕ → ℕ → D := fun m j => Classical.epsilon fun x => J m x = j with hcdef
  have hc : ∀ m j, (∃ x, J m x = j) → J m (c m j) = j := fun m j h => Classical.epsilon_spec h
  set Y : ℕ → ∀ i, Ω i → D :=
    fun m i ω => c m (kernelIndex (μ i) (fun ω => J m (X i ω)) ω) with hYdef
  have hYm : ∀ m i, Measurable (Y m i) := fun m i =>
    (measurable_from_nat (f := c m)).comp (measurable_kernelIndex (μ i) fun ω => J m (X i ω))
  have hincl : ∀ (m : ℕ) (i : ι), {ω | 1 / ((m : ℝ) + 1) < dist (Y m i ω) (X i ω)} ⊆
      {ω | X i ω ∈ J m ⁻¹' {0}} ∪ ⋃ j ∈ Finset.range (k m + 1),
        ({ω | X i ω ∈ J m ⁻¹' {j}} \ kernelSet (μ i) {ω | X i ω ∈ J m ⁻¹' {j}}) := by
    intro m i ω hω
    by_cases h0 : J m (X i ω) = 0
    · exact Or.inl h0
    · right
      refine mem_iUnion₂.2 ⟨J m (X i ω), Finset.mem_range.2 (Nat.lt_succ_of_le (hJk m _)),
        rfl, fun hK => ?_⟩
      have hidx := kernelIndex_eq (ν := μ i) (g := fun ω => J m (X i ω)) hK
      have hY : J m (Y m i ω) = J m (X i ω) := by
        simp only [hYdef]
        rw [hidx]
        exact hc m _ ⟨X i ω, rfl⟩
      exact lt_asymm hω (hJd m _ _ hY (by rwa [hY]))
  set P : ℕ → ι → Prop := fun m i =>
    μ i {ω | 1 / ((m : ℝ) + 1) < dist (Y m i ω) (X i ω)} <
      ((m : ℝ≥0∞) + 1)⁻¹ + ((m : ℝ≥0∞) + 1)⁻¹ with hPdef
  have hP0 : ∀ i, P 0 i := fun i => by
    simp only [hPdef, Nat.cast_zero, zero_add, inv_one]
    exact prob_le_one.trans_lt (by rw [one_add_one_eq_two]; exact ENNReal.one_lt_two)
  have hP : ∀ m, ∀ᶠ i in l, P m i := by
    intro m
    have hpos : (0 : ℝ≥0∞) < ((m : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.2 (by simp)
    have e1 : ∀ᶠ i in l, μ i {ω | X i ω ∈ J m ⁻¹' {0}} < ((m : ℝ≥0∞) + 1)⁻¹ :=
      eventually_lt_of_limsup_lt ((h.limsup_measure_le_of_null_frontier (hJfr m 0)).trans_lt
        (hJ0 m))
    have hsum : Tendsto (fun i => ∑ j ∈ Finset.range (k m + 1),
        μ i ({ω | X i ω ∈ J m ⁻¹' {j}} \ kernelSet (μ i) {ω | X i ω ∈ J m ⁻¹' {j}})) l
        (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range (k m + 1)) fun j _ =>
        h.tendsto_measure_diff_kernelSet ((hJm m) (measurableSet_singleton j)) (hJfr m j)
      simpa using this
    filter_upwards [e1, hsum.eventually_lt_const hpos] with i h1 h2
    calc μ i {ω | 1 / ((m : ℝ) + 1) < dist (Y m i ω) (X i ω)}
        ≤ μ i {ω | X i ω ∈ J m ⁻¹' {0}} + ∑ j ∈ Finset.range (k m + 1),
            μ i ({ω | X i ω ∈ J m ⁻¹' {j}} \ kernelSet (μ i) {ω | X i ω ∈ J m ⁻¹' {j}}) :=
          (measure_mono (hincl m i)).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
      _ < _ := ENNReal.add_lt_add h1 h2
  obtain ⟨M, hM, hMP⟩ := exists_tendsto_atTop_of_eventually hl P hP0 hP
  refine ⟨fun i => Y (M i) i, fun i => hYm _ i, fun ε hε => ?_⟩
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    refine (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr
      fun n => ?_
    simp
  have hup : Tendsto (fun i => ((M i : ℝ≥0∞) + 1)⁻¹ + ((M i : ℝ≥0∞) + 1)⁻¹) l (𝓝 0) := by
    simpa using (hinv.comp hM).add (hinv.comp hM)
  have hreal : ∀ᶠ i in l, 1 / ((M i : ℝ) + 1) < ε :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hM).eventually_lt_const hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hreal] with i hi
  exact (measure_mono fun ω hω => hi.trans hω).trans (hMP i).le

end ContinuitySets

/-! ### The mixture measure `μα` of (1.10.9) -/

section Mixture

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}

/-- `s` if `ν(s) > 0`, and the whole space otherwise: the set on which the conditional measure
`ν(· | s)` of the proof of Theorem 1.10.4 (p. 60) is taken. When `ν(s) = 0` the book's
conditional measure is undefined; the library's convention uses `ν` itself. -/
noncomputable def posSet (ν : Measure Ω') (s : Set Ω') : Set Ω' := by
  classical exact if ν s = 0 then univ else s

theorem measurableSet_posSet {s : Set Ω'} (hs : MeasurableSet s) :
    MeasurableSet (posSet ν s) := by
  unfold posSet; split_ifs
  · exact MeasurableSet.univ
  · exact hs

theorem measure_posSet_ne_zero [IsProbabilityMeasure ν] (s : Set Ω') : ν (posSet ν s) ≠ 0 := by
  unfold posSet; split_ifs with h
  · simp
  · exact h

theorem posSet_of_ne_zero {s : Set Ω'} (h : ν s ≠ 0) : posSet ν s = s := by
  simp [posSet, h]

/-- `ν(s) ν(t | s) = ν(s ∩ t)`, also when `ν(s) = 0`. -/
theorem measure_mul_cond_posSet [IsFiniteMeasure ν] {s : Set Ω'} (hs : MeasurableSet s)
    (t : Set Ω') : ν s * ν[t | posSet ν s] = ν (s ∩ t) := by
  by_cases h : ν s = 0
  · rw [h, zero_mul, measure_mono_null inter_subset_left h]
  · rw [posSet_of_ne_zero h, mul_comm, cond_mul_eq_inter hs t ν]

/-- **The mixture measure (1.10.9)** (p. 60): `μα = ε⁻¹ Σⱼ (P(Aⱼ) − (1 − ε) wⱼ) P(· | Aⱼ)`, where
in the book `wⱼ = P∞(X∞ ∈ Bⱼ)`. -/
noncomputable def mixMeasure (ν : Measure Ω') (A : ℕ → Set Ω') (w : ℕ → ℝ≥0∞) (e : ℝ≥0∞) :
    Measure Ω' :=
  Measure.sum fun j => (e⁻¹ * (ν (A j) - (1 - e) * w j)) • ν[|posSet ν (A j)]

variable [IsProbabilityMeasure ν] {A : ℕ → Set Ω'} {w : ℕ → ℝ≥0∞} {e : ℝ≥0∞}

/-- The identity behind (1.10.9) (p. 61): `ε μα(S) + (1 − ε) Σⱼ wⱼ P(S | Aⱼ) = P(S)`, for a
measurable partition `Aⱼ` with `(1 − ε) wⱼ ≤ P(Aⱼ)` (this is (1.10.7)). -/
theorem mixMeasure_identity (hA : ∀ j, MeasurableSet (A j))
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (hcov : ⋃ j, A j = univ) (he0 : e ≠ 0) (he1 : e ≤ 1)
    (hw : ∀ j, (1 - e) * w j ≤ ν (A j)) {S : Set Ω'} (hS : MeasurableSet S) :
    e * mixMeasure ν A w e S + (1 - e) * ∑' j, w j * ν[S | posSet ν (A j)] = ν S := by
  have hetop : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top he1
  rw [mixMeasure, Measure.sum_apply _ hS]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  have key : ∀ j, e * (e⁻¹ * (ν (A j) - (1 - e) * w j) * ν[S | posSet ν (A j)]) +
      (1 - e) * (w j * ν[S | posSet ν (A j)]) = ν (A j ∩ S) := by
    intro j
    have h1 : e * (e⁻¹ * (ν (A j) - (1 - e) * w j) * ν[S | posSet ν (A j)]) =
        (ν (A j) - (1 - e) * w j) * ν[S | posSet ν (A j)] := by
      rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel he0 hetop, one_mul]
    rw [h1, ← mul_assoc (1 - e), ← add_mul, tsub_add_cancel_of_le (hw j)]
    exact measure_mul_cond_posSet (hA j) S
  simp_rw [key]
  rw [← measure_iUnion (fun i j hij => (hdisj hij).mono inter_subset_left inter_subset_left)
    (fun j => (hA j).inter hS), ← iUnion_inter, hcov, univ_inter]

theorem mixMeasure_isProbabilityMeasure (hA : ∀ j, MeasurableSet (A j))
    (hdisj : Pairwise (Function.onFun Disjoint A)) (hcov : ⋃ j, A j = univ) (he0 : e ≠ 0)
    (he1 : e ≤ 1)
    (hw : ∀ j, (1 - e) * w j ≤ ν (A j)) (hwsum : ∑' j, w j = 1) :
    IsProbabilityMeasure (mixMeasure ν A w e) := by
  have hetop : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top he1
  have hρ : ∀ j, IsProbabilityMeasure ν[|posSet ν (A j)] := fun j =>
    cond_isProbabilityMeasure (measure_posSet_ne_zero _)
  have h := mixMeasure_identity hA hdisj hcov he0 he1 hw MeasurableSet.univ
  simp only [measure_univ, mul_one, hwsum] at h
  have h' : e * mixMeasure ν A w e univ + (1 - e) = e + (1 - e) := by
    rw [h, add_tsub_cancel_of_le he1]
  rw [ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)] at h'
  exact ⟨(ENNReal.mul_right_inj he0 hetop).1 (h'.trans (mul_one e).symm)⟩

end Mixture

/-- `λ(ξ > 1 − 1/(n+1)) = 1/(n+1)` for the uniform distribution `λ` on `[0, 1]`. -/
theorem volume_Icc_Ioi_one_sub (n : ℕ) :
    (volume.restrict (Icc (0 : ℝ) 1)) (Ioi (1 - 1 / ((n : ℝ) + 1))) = ((n : ℝ≥0∞) + 1)⁻¹ := by
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [Measure.restrict_apply measurableSet_Ioi]
  have : Ioi (1 - 1 / ((n : ℝ) + 1)) ∩ Icc 0 1 = Ioc (1 - 1 / ((n : ℝ) + 1)) 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
  rw [this, Real.volume_Ioc, sub_sub_cancel, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-! ### The almost sure representation theorem -/

section Representation

universe u v w

/-- **The almost sure representation theorem, core construction** (Theorems 1.10.3 and 1.10.4
with Addendum 1.10.5, pp. 58–61, steps (i)–(iv) of the proof). Let `Xα : Ωα → D` be arbitrary
maps with `Xα ⇝ L`, `L` a separable Borel probability measure, and let `X∞` be a measurable map
on `(Ω∞, P∞)` with law `L`. Then there are a probability space `(Ω̃, Ã, P̃)` and measurable,
measure-preserving maps `φα : Ω̃ → Ωα`, `φ∞ : Ω̃ → Ω∞` (`P̃ ∘ φα⁻¹ = Pα`) such that
`X̃α = Xα ∘ φα → X̃∞ = X∞ ∘ φ∞` almost uniformly: for every `δ > 0` there is a measurable `A`
with `P̃(A) ≤ δ` off which `d(X̃α, X̃∞) → 0` uniformly.

The construction is the book's: `Ω̃ = Ω∞ × [0, 1] × Πα Ωα × Π(α, j) Aⱼ^α` with the product of
`P∞`, Lebesgue measure on `[0, 1]` (here `ℝ` with `λ` restricted to `[0, 1]`), the mixtures
`μα` of (1.10.9) and the conditional laws `Pα(· | Aⱼ^α)` (here an infinite product over `α`
of infinite products over `j ∈ ℕ`, `Measure.infinitePi`), and `φα` as on p. 61.

Deviations and gaps.
* Only *nontrivial* index filters are covered: `hl` asks for a net `δα > 0` with `δα → 0`
  (p. 58). The trivial case of Theorem 1.10.3 (via Problem 1.10.6) is
  `exists_almostSureRepresentation_of_trivialFilter` in `Weak.TrivialFilter`; Theorem 1.10.4
  (ii) fails for trivial directed sets (Problem 1.10.7).
* The perfectness of `φα` (Addendum 1.10.5) and its consequence `E*f(X̃α) = E*f(Xα)` for
  every bounded `f` (Theorem 1.10.4 (ii), step (v) of the proof) are not part of this
  statement; they are `exists_preservesOuterMeasure_almostUniform` and
  `exists_almostSureRepresentation_outerExp` (`Weak.AlmostSureRepresentationPerfect`). What is
  proved here,
  `P̃ ∘ φα⁻¹ = Pα`, gives equality of laws of `X̃α` and `Xα` on every σ-field for which `Xα`
  is measurable (Theorem 1.10.3, `exists_almostSureRepresentation`).
* When `Pα(Aⱼ^α) = 0` the conditional law is replaced by `Pα` itself (`posSet`); the book
  leaves this case implicit. The partitions use `L(B₀) < 2⁻ᵐ` instead of `ε²`, and
  `εα = 1/(Mα + 1)` (the book: `1/m`).
* The book states (1.10.7)–(1.10.8) for `i = 1, …, k` only, but the `i = 0` coefficient in
  (1.10.9) is nonnegative only if `Pα(A₀^α) ≥ (1 − εα) P(X∞ ∈ B₀)`, which does not follow from
  the cases `i ≥ 1`. Here (1.10.8) is also required for `i = 0` (same portmanteau argument),
  and `A₀^α ⊇ {Xα ∈ B₀}_*` gives the bound. The book's reference "(1.5.5)" in step (iii)
  is a typo for (1.10.7). -/
theorem exists_measurePreserving_almostUniform {ι : Type u} {Ω : ι → Type v}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter ι} {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
    {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L] (h : WeakConv μ X l L)
    (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ L Sᶜ = 0)
    (hl : ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ Tendsto δ l (𝓝 0))
    {Ωinf : Type w} [MeasurableSpace Ωinf] {Pinf : Measure Ωinf} [IsProbabilityMeasure Pinf]
    {Xinf : Ωinf → D} (hXinf : Measurable Xinf) (hlaw : Pinf.map Xinf = L) :
    ∃ (Ω' : Type (max u v w)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (φ : ∀ i, Ω' → Ω i)
      (φinf : Ω' → Ωinf), IsProbabilityMeasure P' ∧ (∀ i, MeasurePreserving (φ i) P' (μ i)) ∧
      MeasurePreserving φinf P' Pinf ∧
      ∀ δ : ℝ, 0 < δ → ∃ A : Set Ω', MeasurableSet A ∧ P' A ≤ ENNReal.ofReal δ ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ ω ∈ Aᶜ, dist (X i (φ i ω)) (Xinf (φinf ω)) ≤ η := by
  classical
  -- step (i): partitions
  choose k J hJm hJk hJfr hJd hJ0 using fun m : ℕ =>
    exists_continuity_partition hsep (L := L) (ε := 1 / ((m : ℝ) + 1)) (by positivity)
      (η := (2⁻¹ : ℝ≥0∞) ^ m) (ENNReal.pow_pos (by norm_num) m)
  set e : ℕ → ℝ≥0∞ := fun m => ((m : ℝ≥0∞) + 1)⁻¹ with hedef
  have he0 : ∀ m, e m ≠ 0 := fun m => ENNReal.inv_ne_zero.2 (by simp)
  have he1 : ∀ m, e m ≤ 1 := fun m => ENNReal.inv_le_one.2 le_add_self
  have he1' : ∀ m, 1 ≤ m → 1 - e m ≠ 0 := fun m hm => by
    refine (tsub_pos_of_lt (ENNReal.inv_lt_one.2 ?_)).ne'
    have h1 : (1 : ℝ≥0∞) ≤ m := by exact_mod_cast hm
    exact ENNReal.one_lt_two.trans_le (by rw [← one_add_one_eq_two]; exact add_le_add h1 le_rfl)
  set B : ℕ → ℕ → Set D := fun m j => J m ⁻¹' {j} with hBdef
  have hBm : ∀ m j, MeasurableSet (B m j) := fun m j => (hJm m) (measurableSet_singleton j)
  have hBdisj : ∀ m, Pairwise (Function.onFun Disjoint (B m)) := fun m j j' hjj' =>
    disjoint_left.2 fun x hx hx' => hjj' (hx.symm.trans hx')
  have hBsum : ∀ m, ∑' j, L (B m j) = 1 := fun m => by
    rw [← measure_iUnion (hBdisj m) (hBm m)]
    rw [show (⋃ j, B m j) = univ from eq_univ_of_forall fun x => mem_iUnion.2 ⟨J m x, rfl⟩,
      measure_univ]
  have hBempty : ∀ m j, k m < j → L (B m j) = 0 := fun m j hj => by
    rw [show B m j = ∅ from eq_empty_of_forall_notMem fun x hx => by
      have : J m x = j := hx
      have := hJk m x
      omega]
    exact measure_empty
  -- step (ii): the net `εα = 1/(Mα + 1)` and (1.10.7)
  set P : ℕ → ι → Prop := fun m i => ∀ j ≤ k m,
    (1 - e m) * L (B m j) + μ i {ω | X i ω ∈ (B m j)ᶜ} ≤ 1 with hPdef
  have hP0 : ∀ i, P 0 i := fun i j _ => by
    simp only [hedef, Nat.cast_zero, zero_add, inv_one, tsub_self, zero_mul]
    exact prob_le_one
  have hP : ∀ m, ∀ᶠ i in l, P m i := by
    intro m
    have hPj : ∀ j, ∀ᶠ i in l, (1 - e m) * L (B m j) + μ i {ω | X i ω ∈ (B m j)ᶜ} ≤ 1 := by
      intro j
      by_cases hL : L (B m j) = 0
      · exact Eventually.of_forall fun i => by rw [hL, mul_zero, zero_add]; exact prob_le_one
      · have hlt : L (B m j)ᶜ < L (B m j)ᶜ + e m * L (B m j) :=
          ENNReal.lt_add_right (measure_ne_top _ _) (mul_ne_zero (he0 m) hL)
        have hev := eventually_lt_of_limsup_lt ((h.limsup_measure_le_of_null_frontier
          (B := (B m j)ᶜ) (by rw [frontier_compl]; exact hJfr m j)).trans_lt hlt)
        filter_upwards [hev] with i hi
        calc (1 - e m) * L (B m j) + μ i {ω | X i ω ∈ (B m j)ᶜ}
            ≤ (1 - e m) * L (B m j) + (L (B m j)ᶜ + e m * L (B m j)) := add_le_add le_rfl hi.le
          _ = ((1 - e m) + e m) * L (B m j) + L (B m j)ᶜ := by ring
          _ = 1 := by
            rw [tsub_add_cancel_of_le (he1 m), one_mul, measure_add_measure_compl (hBm m j),
              measure_univ]
    filter_upwards [(Filter.eventually_all_finset (Finset.range (k m + 1))).2
      fun j _ => hPj j] with i hi j hj
    exact hi j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  obtain ⟨M, hM, hMP⟩ := exists_tendsto_atTop_of_eventually hl P hP0 hP
  -- step (iii): the sets `Aⱼ^α`
  set Kr : ∀ i, ℕ → Set (Ω i) := fun i j => kernelSet (μ i) {ω | X i ω ∈ B (M i) j}
    with hKrdef
  have hKsub : ∀ i j, Kr i j ⊆ {ω | X i ω ∈ B (M i) j} := fun i j => kernelSet_subset _ _
  set A : ∀ i, ℕ → Set (Ω i) := fun i j => if j = 0 then (⋃ j', Kr i (j' + 1))ᶜ else Kr i j
    with hAdef
  have hA0 : ∀ i, A i 0 = (⋃ j', Kr i (j' + 1))ᶜ := fun i =>
    ite_eq_left_iff.2 fun h => absurd rfl h
  have hAs : ∀ i j, A i (j + 1) = Kr i (j + 1) := fun i j =>
    ite_eq_right_iff.2 fun h => absurd h (Nat.succ_ne_zero j)
  have hAm : ∀ i j, MeasurableSet (A i j) := fun i j => by
    rcases j with _ | j
    · rw [hA0]; exact (MeasurableSet.iUnion fun j' => measurableSet_kernelSet _ _).compl
    · rw [hAs]; exact measurableSet_kernelSet _ _
  have hAdisj : ∀ i, Pairwise (Function.onFun Disjoint (A i)) := by
    intro i j j' hne
    simp only [Function.onFun]
    rcases j with _ | j <;> rcases j' with _ | j'
    · exact absurd rfl hne
    · rw [hA0, hAs]; exact disjoint_left.2 fun x hx hx' => hx (mem_iUnion.2 ⟨j', hx'⟩)
    · rw [hA0, hAs]; exact disjoint_left.2 fun x hx' hx => hx (mem_iUnion.2 ⟨j, hx'⟩)
    · rw [hAs, hAs]
      exact disjoint_left.2 fun x hx hx' => hne ((hKsub i _ hx).symm.trans (hKsub i _ hx'))
  have hAcov : ∀ i, ⋃ j, A i j = univ := fun i => eq_univ_of_forall fun x => by
    by_cases hx : x ∈ ⋃ j', Kr i (j' + 1)
    · obtain ⟨j', h'⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨j' + 1, by rw [hAs]; exact h'⟩
    · exact mem_iUnion.2 ⟨0, by rw [hA0]; exact hx⟩
  have hw : ∀ i j, (1 - e (M i)) * L (B (M i) j) ≤ μ i (A i j) := by
    intro i j
    have hKr : ∀ j ≤ k (M i), (1 - e (M i)) * L (B (M i) j) ≤ μ i (Kr i j) := fun j hj => by
      rw [hKrdef, measure_kernelSet]
      exact ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) (hMP i j hj)
    rcases j with _ | j
    · refine (hKr 0 (Nat.zero_le _)).trans (measure_mono fun x hx => ?_)
      rw [hA0]
      intro hx'
      obtain ⟨j', h'⟩ := mem_iUnion.1 hx'
      have h1 : J (M i) (X i x) = 0 := hKsub i 0 hx
      have h2 : J (M i) (X i x) = j' + 1 := hKsub i _ h'
      omega
    · rw [hAs]
      by_cases hj : j + 1 ≤ k (M i)
      · exact hKr _ hj
      · rw [hBempty _ _ (by omega), mul_zero]; exact zero_le
  -- the mixtures `μα` of (1.10.9)
  set μα : ∀ i, Measure (Ω i) := fun i =>
    mixMeasure (μ i) (A i) (fun j => L (B (M i) j)) (e (M i)) with hμαdef
  have : ∀ i, IsProbabilityMeasure (μα i) := fun i =>
    mixMeasure_isProbabilityMeasure (hAm i) (hAdisj i) (hAcov i) (he0 _) (he1 _) (hw i)
      (hBsum _)
  have hid : ∀ i (S : Set (Ω i)), MeasurableSet S →
      e (M i) * μα i S + (1 - e (M i)) *
        ∑' j, L (B (M i) j) * (μ i)[S | posSet (μ i) (A i j)] = μ i S := fun i S hS =>
    mixMeasure_identity (hAm i) (hAdisj i) (hAcov i) (he0 _) (he1 _) (hw i) hS
  -- the conditional coordinates
  set A' : ∀ i, ℕ → Set (Ω i) := fun i j => posSet (μ i) (A i j) with hA'def
  have hA'm : ∀ i j, MeasurableSet (A' i j) := fun i j => measurableSet_posSet (hAm _ _)
  set ν : ∀ i j, Measure (A' i j) := fun i j => ((μ i)[|A' i j]).comap Subtype.val
    with hνdef
  have hνS : ∀ i j (S : Set (Ω i)), MeasurableSet S →
      ν i j (Subtype.val ⁻¹' S) = (μ i)[S | A' i j] := by
    intro i j S hS
    rw [hνdef, Measure.comap_apply _ Subtype.val_injective
      (fun s hs => (MeasurableEmbedding.subtypeVal (hA'm i j)).measurableSet_image' hs) _
      (measurable_subtypeVal hS), Subtype.image_preimage_coe, cond_inter_self (hA'm i j)]
  have : ∀ i j, IsProbabilityMeasure (ν i j) := fun i j => by
    have h1 := hνS i j univ MeasurableSet.univ
    rw [preimage_univ] at h1
    have := cond_isProbabilityMeasure (μ := μ i) (measure_posSet_ne_zero (s := A i j))
    exact ⟨h1.trans measure_univ⟩
  -- the probability space
  set lam : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hlamdef
  have : IsProbabilityMeasure lam := ⟨by simp [hlamdef, Real.volume_Icc]⟩
  set Q₁ : Measure (∀ i, Ω i) := Measure.infinitePi μα with hQ₁
  set Q₂ : Measure (∀ i, ∀ j, A' i j) := Measure.infinitePi fun i => Measure.infinitePi (ν i)
    with hQ₂
  set P' : Measure (Ωinf × ℝ × (∀ i, Ω i) × ∀ i, ∀ j, A' i j) :=
    Pinf.prod (lam.prod (Q₁.prod Q₂)) with hP'def
  set εr : ι → ℝ := fun i => 1 / ((M i : ℝ) + 1) with hεr
  set φ : ∀ i, (Ωinf × ℝ × (∀ i, Ω i) × ∀ i, ∀ j, A' i j) → Ω i := fun i ω =>
    if ω.2.1 ∈ Ioi (1 - εr i) then ω.2.2.1 i else (ω.2.2.2 i (J (M i) (Xinf ω.1))).val
    with hφdef
  have hcoord : ∀ i j, Measurable fun x : (∀ i, ∀ j, A' i j) => (x i j).val := fun i j =>
    measurable_subtypeVal.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hφm : ∀ i, Measurable (φ i) := by
    intro i
    have hF : Measurable fun q : (∀ i, ∀ j, A' i j) × ℕ => (q.1 i q.2).val := by
      apply measurable_from_prod_countable_left
      intro j
      exact hcoord i j
    refine Measurable.ite (measurableSet_Ioi.preimage (measurable_fst.comp measurable_snd))
      ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      ?_
    exact hF.comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
      ((hJm _).comp (hXinf.comp measurable_fst)))
  have hlamI : ∀ i, lam (Ioi (1 - εr i)) = e (M i) := fun i => volume_Icc_Ioi_one_sub (M i)
  have hlamIc : ∀ i, lam (Ioi (1 - εr i))ᶜ = 1 - e (M i) := fun i => by
    rw [prob_compl_eq_one_sub measurableSet_Ioi, hlamI]
  have hPinfB : ∀ T : Set D, MeasurableSet T → Pinf (Xinf ⁻¹' T) = L T := fun T hT => by
    rw [← hlaw, Measure.map_apply hXinf hT]
  -- step (iii) continued: `P' ∘ φα⁻¹ = Pα`
  have hpres : ∀ i, MeasurePreserving (φ i) P' (μ i) := by
    intro i
    refine ⟨hφm i, Measure.ext fun S hS => ?_⟩
    rw [Measure.map_apply (hφm i) hS]
    set R₁ : Set (Ωinf × ℝ × (∀ i, Ω i) × ∀ i, ∀ j, A' i j) :=
      univ ×ˢ (Ioi (1 - εr i) ×ˢ (((fun ω₁ : ∀ i, Ω i => ω₁ i) ⁻¹' S) ×ˢ univ)) with hR₁
    set R₂ : ℕ → Set (Ωinf × ℝ × (∀ i, Ω i) × ∀ i, ∀ j, A' i j) := fun j =>
      (Xinf ⁻¹' B (M i) j) ×ˢ ((Ioi (1 - εr i))ᶜ ×ˢ
        (univ ×ˢ ((fun ω₂ : ∀ i, ∀ j, A' i j => (ω₂ i j).val) ⁻¹' S))) with hR₂
    have hset : φ i ⁻¹' S = R₁ ∪ ⋃ j, R₂ j := by
      ext ⟨ω0, ξ, ω₁, ω₂⟩
      by_cases hξ : ξ ∈ Ioi (1 - εr i)
      · have hφ : φ i (ω0, ξ, ω₁, ω₂) = ω₁ i := ite_eq_left_iff.2 fun h => absurd hξ h
        simp only [mem_preimage, hφ, mem_union, mem_iUnion, hR₁, hR₂, mem_prod, mem_univ,
          true_and, and_true, hξ, not_true_eq_false, false_and, and_false, exists_false,
          or_false, mem_compl_iff]
      · have hφ : φ i (ω0, ξ, ω₁, ω₂) = (ω₂ i (J (M i) (Xinf ω0))).val :=
          ite_eq_right_iff.2 fun h => absurd h hξ
        simp only [mem_preimage, hφ, mem_union, mem_iUnion, hR₁, hR₂, mem_prod, mem_univ,
          true_and, hξ, false_and, false_or, mem_compl_iff, not_false_eq_true]
        constructor
        · intro hS'
          exact ⟨_, rfl, hS'⟩
        · rintro ⟨j, hj, hS'⟩
          have hj' : J (M i) (Xinf ω0) = j := hj
          subst hj'
          exact hS'
    have hR₁m : MeasurableSet R₁ := MeasurableSet.univ.prod (measurableSet_Ioi.prod
      ((measurable_pi_apply i hS).prod MeasurableSet.univ))
    have hR₂m : ∀ j, MeasurableSet (R₂ j) := fun j => (hXinf (hBm _ j)).prod
      (measurableSet_Ioi.compl.prod (MeasurableSet.univ.prod
        (hcoord i j hS)))
    have hdisj : Disjoint R₁ (⋃ j, R₂ j) := disjoint_left.2 fun x hx hx' => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
      exact hj.2.1 hx.2.1
    have hdisj₂ : Pairwise (Function.onFun Disjoint R₂) := fun j j' hne =>
      disjoint_left.2 fun x hx hx' => hne ((show J (M i) (Xinf x.1) = j from hx.1).symm.trans
        hx'.1)
    have hQ₁S : Q₁ ((fun ω₁ : ∀ i, Ω i => ω₁ i) ⁻¹' S) = μα i S :=
      (measurePreserving_eval_infinitePi μα i).measure_preimage hS.nullMeasurableSet
    have hQ₂S : ∀ j, Q₂ ((fun ω₂ : ∀ i, ∀ j, A' i j => (ω₂ i j).val) ⁻¹' S) =
        (μ i)[S | posSet (μ i) (A i j)] := fun j => by
      have h1 := (measurePreserving_eval_infinitePi (fun i => Measure.infinitePi (ν i)) i
        ).measure_preimage (((measurable_pi_apply j).subtype_val) hS).nullMeasurableSet
      have h2 := (measurePreserving_eval_infinitePi (ν i) j).measure_preimage
        (measurable_subtypeVal hS).nullMeasurableSet
      rw [hνS i j S hS] at h2
      exact h1.trans h2
    rw [hset, measure_union hdisj (MeasurableSet.iUnion hR₂m), measure_iUnion hdisj₂ hR₂m]
    simp only [hR₁, hR₂, hP'def, Measure.prod_prod, measure_univ, one_mul, mul_one, hQ₁S,
      hQ₂S, hlamI, hlamIc, hPinfB _ (hBm _ _)]
    rw [← hid i S hS, ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun j => ?_
    ring
  -- step (iv): almost uniform convergence
  refine ⟨Ωinf × ℝ × (∀ i, Ω i) × ∀ i, ∀ j, A' i j, inferInstance, P', φ, Prod.fst,
    inferInstance, hpres, measurePreserving_fst, fun δ hδ => ?_⟩
  set a : ℕ → ℝ≥0∞ := fun m => L (B m 0) with hadef
  have ha : ∑' m, a m ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun m => (hJ0 m).le)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)).ne'
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    refine (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr
      fun n => ?_
    simp
  have hT : Tendsto (fun K : ℕ => ∑' n, a (n + K) + ((K : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_sum_nat_add a ha).add hinv
  obtain ⟨K, hKδ, hK1⟩ := ((hT.eventually_lt_const (ENNReal.ofReal_pos.2 hδ)).and
    (eventually_ge_atTop 1)).exists
  set N : Set D := ⋃ m, J m ⁻¹' {j | L (J m ⁻¹' {j}) = 0} with hNdef
  have hNm : MeasurableSet N := MeasurableSet.iUnion fun m =>
    (hJm m) (Set.to_countable _).measurableSet
  have hN : L N = 0 := measure_iUnion_null fun m => by
    rw [show J m ⁻¹' {j | L (J m ⁻¹' {j}) = 0} = ⋃ j ∈ {j | L (J m ⁻¹' {j}) = 0}, J m ⁻¹' {j}
      by ext x; simp]
    exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun j hj => hj
  set G : Set D := ⋃ n, B (n + K) 0 with hGdef
  have hGm : MeasurableSet G := MeasurableSet.iUnion fun n => hBm _ 0
  set E : Set (Ωinf × ℝ × (∀ i, Ω i) × ∀ i, ∀ j, A' i j) :=
    Prod.fst ⁻¹' (Xinf ⁻¹' (G ∪ N)) ∪ univ ×ˢ (Ioi (1 - 1 / ((K : ℝ) + 1)) ×ˢ univ) with hEdef
  refine ⟨E, (measurable_fst (hXinf (hGm.union hNm))).union
    (MeasurableSet.univ.prod (measurableSet_Ioi.prod MeasurableSet.univ)), ?_, ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [measurePreserving_fst.measure_preimage (hXinf (hGm.union hNm)).nullMeasurableSet,
      hPinfB _ (hGm.union hNm)]
    simp only [hP'def, Measure.prod_prod, measure_univ, one_mul, mul_one]
    rw [volume_Icc_Ioi_one_sub K]
    refine le_trans ?_ hKδ.le
    refine add_le_add ((measure_union_le _ _).trans ?_) le_rfl
    rw [hN, add_zero]
    exact measure_iUnion_le _
  · intro η hη
    filter_upwards [hM.eventually_ge_atTop K,
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hM).eventually_lt_const hη]
      with i hiK hiη
    rintro ⟨ω0, ξ, ω₁, ω₂⟩ hω
    simp only [hEdef, mem_compl_iff, mem_union, mem_preimage, mem_prod, mem_univ, true_and,
      and_true, not_or] at hω
    obtain ⟨hGN, hξK⟩ := hω
    have hξ : ξ ∉ Ioi (1 - εr i) := by
      intro hξ'
      apply hξK
      have : 1 / ((M i : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hiK 1)
      have h2 : εr i ≤ 1 / ((K : ℝ) + 1) := this
      have h3 : 1 - εr i < ξ := hξ'
      show 1 - 1 / ((K : ℝ) + 1) < ξ
      linarith
    set j := J (M i) (Xinf ω0) with hjdef
    have hj0 : j ≠ 0 := by
      intro hj
      refine hGN.1 (mem_iUnion.2 ⟨M i - K, ?_⟩)
      show J (M i - K + K) (Xinf ω0) = 0
      rw [Nat.sub_add_cancel hiK]
      exact hj
    have hφ : φ i (ω0, ξ, ω₁, ω₂) = (ω₂ i j).val := ite_eq_right_iff.2 fun h => absurd h hξ
    have hpos : μ i (A i j) ≠ 0 := by
      intro h0
      have h1 := hw i j
      rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at h1
      rcases h1 with h1 | h1
      · exact he1' (M i) (hK1.trans hiK) h1
      · exact hGN.2 (mem_iUnion.2 ⟨M i, h1⟩)
    have hmem : (ω₂ i j).val ∈ A i j := by
      have hA'eq : A' i j = A i j := posSet_of_ne_zero hpos
      exact hA'eq.subset (ω₂ i j).prop
    have hXj : J (M i) (X i (φ i (ω0, ξ, ω₁, ω₂))) = j := by
      rw [hφ]
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      rw [hj', hAs] at hmem
      rw [hj']
      exact hKsub i _ hmem
    have := hJd (M i) _ _ hXj (by rw [hXj]; exact hj0)
    exact (this.trans hiη).le


/-- **Theorem 1.10.3** (a.s. representations, p. 58), for nontrivial index filters. Let
`Xα : Ωα → D` be `𝒟α`-measurable maps for σ-fields `𝒟α` on `D` (arbitrary here; the book takes
them no larger than the Borel σ-field, which is not needed). If `Xα ⇝ L` with `L` a separable
Borel probability measure, there are `𝒟α`-measurable maps `X̃α` and a Borel measurable `X̃∞`
with law `L`, all on one probability space, with `X̃α → X̃∞` almost uniformly and `X̃α`, `Xα`
equal in law on `𝒟α`. The book's limit `X∞` is represented by its law `L`. Index filters
must be nontrivial (`hl`; see `exists_measurePreserving_almostUniform`). This measurable
version, for arbitrary σ-fields `𝒟α`, follows from measure preservation `P̃ ∘ φα⁻¹ = Pα` alone;
the book's route goes through perfectness, completeness and Problem 1.2.10. See
`exists_almostSureRepresentation_tendstoAlmostUniformly` for the conclusion stated with
`TendstoAlmostUniformly` (Definition 1.9.1 (ii)). -/
theorem exists_almostSureRepresentation {ι : Type u} {Ω : ι → Type v}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter ι} {D : Type w} [PseudoMetricSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L]
    (h : WeakConv μ X l L) (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ L Sᶜ = 0)
    (hl : ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ Tendsto δ l (𝓝 0)) (mD : ι → MeasurableSpace D)
    (hXm : ∀ i, @Measurable (Ω i) D _ (mD i) (X i)) :
    ∃ (Ω' : Type (max u v w)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (X' : ι → Ω' → D)
      (Xinf : Ω' → D), IsProbabilityMeasure P' ∧ (∀ i, @Measurable Ω' D _ (mD i) (X' i)) ∧
      (∀ i, @Measure.map Ω' D _ (mD i) (X' i) P' = @Measure.map (Ω i) D _ (mD i) (X i) (μ i)) ∧
      Measurable Xinf ∧ P'.map Xinf = L ∧
      ∀ δ : ℝ, 0 < δ → ∃ A : Set Ω', MeasurableSet A ∧ P' A ≤ ENNReal.ofReal δ ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ ω ∈ Aᶜ, dist (X' i ω) (Xinf ω) ≤ η := by
  obtain ⟨Ω', mΩ', P', φ, φinf, hP', hφ, hφinf, hau⟩ :=
    exists_measurePreserving_almostUniform h hsep hl (Pinf := L) (Xinf := id) measurable_id
      Measure.map_id
  refine ⟨Ω', mΩ', P', fun i => X i ∘ φ i, φinf, hP', fun i => ?_, fun i => ?_,
    hφinf.measurable, hφinf.map_eq, hau⟩
  · exact Measurable.comp (mγ := mD i) (hXm i) (hφ i).measurable
  · rw [← Measure.map_map (mγ := mD i) (hXm i) (hφ i).measurable, (hφ i).map_eq]

/-- Sequences are indexed by a nontrivial directed set (p. 58). -/
theorem exists_pos_tendsto_zero_atTop_nat :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) :=
  ⟨fun n => 1 / ((n : ℝ) + 1), fun _ => Nat.one_div_pos_of_nat,
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

end Representation

/-- **Problem 1.10.8 (i)** (p. 65): if `Xα →P X` and `Yα = Xα` on `{X ∈ B}`, `Yα = X` off it,
then `Yα →P X`. Stated for outer probabilities and arbitrary maps (the book: Borel measurable
sequences); `B` need not be Borel. -/
theorem DistTendstoOuterProb.piecewise {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {l : Filter ι} {D : Type*} [PseudoMetricSpace D]
    {X Z : ∀ i, Ω i → D} (h : DistTendstoOuterProb μ X Z l) (B : Set D) :
    DistTendstoOuterProb μ
      (fun i ω => by classical exact if Z i ω ∈ B then X i ω else Z i ω) Z l := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hε)
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun i => measure_mono ?_)
  intro ω hω
  by_cases hB : Z i ω ∈ B
  · simpa [hB] using hω
  · simp [hB] at hω
    linarith

/-! ### Bridges to the notions of §1.9 -/

section Bridge

variable {ι : Type*} {l : Filter ι} {D : Type*} [PseudoMetricSpace D]
  {Ω' : Type*} [MeasurableSpace Ω']

/-- On a single probability space, `DistTendstoOuterProb` is convergence in outer probability
(Definition 1.9.1 (i), p. 52). -/
theorem distTendstoOuterProb_const_iff {ν : Measure Ω'} {X : ι → Ω' → D} {X₀ : Ω' → D} :
    DistTendstoOuterProb (Ω := fun _ => Ω') (fun _ => ν) X (fun _ => X₀) l ↔
      TendstoOuterProb ν X l X₀ :=
  Iff.rfl

/-- The almost uniform clause of `exists_measurePreserving_almostUniform` and
`exists_almostSureRepresentation` implies `TendstoAlmostUniformly` (Definition 1.9.1 (ii),
p. 52). -/
theorem tendstoAlmostUniformly_of_forall {P : Measure Ω'} {X : ι → Ω' → D} {X₀ : Ω' → D}
    (h : ∀ δ : ℝ, 0 < δ → ∃ A : Set Ω', MeasurableSet A ∧ P A ≤ ENNReal.ofReal δ ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ ω ∈ Aᶜ, dist (X i ω) (X₀ ω) ≤ η) :
    TendstoAlmostUniformly P X l X₀ := by
  intro ε hε
  obtain ⟨A, hA, hPA, hu⟩ := h ε hε
  refine ⟨Aᶜ, hA.compl, by rwa [compl_compl], Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_⟩
  filter_upwards [hu (η / 2) (half_pos hη)] with i hi ω hω
  rw [dist_comm]
  exact (hi ω hω).trans_lt (half_lt_self hη)

end Bridge

/-- **Theorem 1.10.3** (p. 58), with the conclusion `X̃α → X̃∞` almost uniformly stated as the
library's `TendstoAlmostUniformly` (Definition 1.9.1 (ii)). Hypotheses and deviations as in
`exists_almostSureRepresentation`. -/
theorem exists_almostSureRepresentation_tendstoAlmostUniformly.{u, v, w} {ι : Type u}
    {Ω : ι → Type v} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D : Type w} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}
    [IsProbabilityMeasure L] (h : WeakConv μ X l L)
    (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ L Sᶜ = 0)
    (hl : ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ Tendsto δ l (𝓝 0)) (mD : ι → MeasurableSpace D)
    (hXm : ∀ i, @Measurable (Ω i) D _ (mD i) (X i)) :
    ∃ (Ω' : Type (max u v w)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (X' : ι → Ω' → D)
      (Xinf : Ω' → D), IsProbabilityMeasure P' ∧ (∀ i, @Measurable Ω' D _ (mD i) (X' i)) ∧
      (∀ i, @Measure.map Ω' D _ (mD i) (X' i) P' = @Measure.map (Ω i) D _ (mD i) (X i) (μ i)) ∧
      Measurable Xinf ∧ P'.map Xinf = L ∧ TendstoAlmostUniformly P' X' l Xinf := by
  obtain ⟨Ω', mΩ', P', X', Xinf, hP', hX'm, hX'law, hXinf, hXinfL, hau⟩ :=
    exists_almostSureRepresentation h hsep hl mD hXm
  exact ⟨Ω', mΩ', P', X', Xinf, hP', hX'm, hX'law, hXinf, hXinfL,
    tendstoAlmostUniformly_of_forall hau⟩

end EmpiricalProcess
