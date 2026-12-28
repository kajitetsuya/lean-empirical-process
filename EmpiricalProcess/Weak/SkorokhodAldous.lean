/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodStoppingTimesTight
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.Floor

/-!
# Tightness in `D[a, b]` through stopping times

van der Vaart and Wellner (2023), §1.14.1, pp. 87–92: **Theorem 1.14.8** (tightness through
stopping), with the derivation, in its proof (pp. 89–91), of the oscillation-time criterion
stated on p. 88 from conditions (ii) and (iii), through **Lemma 1.14.9**, filtrations,
stopping times and their discretization (Lemma 1.14.9 itself is in
`EmpiricalProcess.Weak.SkorokhodRandomTimes`; `measure_dist_ge_inter_le_two_mul` applies it at an
optional time).

## Main declarations

* `asymptoticallyTight_skorokhodSpace_of_stoppingTimes`: **Theorem 1.14.8** for maps `Xₙ` into
  `D[a, b]` with measurable coordinates; `asymptoticallyTight_skorokhodSpace_of_stoppingTimes'`
  is the book's form for Borel measurable maps.
* `tendsto_iSup_measure_oscillationGap`: the part of the proof of Theorem 1.14.8 on pp. 89–91:
  the first half of condition (ii) and condition (iii) give
  `supᵢ P(τ_{n,i} − σ_{n,i−1} < δₙ, τ_{n,i} < b) → 0` for the oscillation times of p. 87.
* `measure_oscillationGap_le`: the bound on a single gap through Lemma 1.14.9 (pp. 89–90),
  including the separate case of the first gap (p. 90).
* `skorokhodNaturalFiltration`: the natural filtration `σ(X(s) : s ≤ t)` of a random element of
  `D[a, b]`, a Mathlib `Filtration ℝ`; `IsFinitelyDiscreteStoppingTime`: the finitely discrete
  stopping times of p. 88, through Mathlib's `IsStoppingTime`.
* `measurableSet_forwardOscillationTime_lt`: the forward oscillation times are optional times,
  `{τᵢ < t} ∈ 𝓕ₜ`, so stopping times for the right-continuous version of the natural
  filtration, without completion; this sharpens the footnote on p. 88 (the book: the completed
  right-continuous filtration);
  `measurable_forwardOscillationTime`, `measurable_uncurry_of_continuousWithinAt_Ici`:
  measurability of the oscillation times and joint measurability of a right-continuous process.
* `gridRoundUp`, `isFinitelyDiscreteStoppingTime_gridRoundUp`: the discretization `ρₘ ↓ ρ` of
  an optional time into finitely discrete stopping times (p. 90);
  `measure_forwardBackwardEvent_le_iSup_gridRoundUp`: the passage from `ρ` to the `ρₘ` by
  right-continuity.
* `exists_measurable_backward_lag`: the random time `vₙ` of p. 90, chosen measurably;
  `tendsto_measure_forwardBackwardEvent`: condition (iii) applied at the times arising in the
  proof.
* `tendsto_apply_of_forall_antitone`: conditions stated for `δₙ ↓ 0` hold along every
  nonnegative null sequence of shifts; `tendsto_iSup_of_forall_choice`: suprema over choices.
* `exists_pos_forall_min_dist_le`: every cadlag path satisfies the increment condition of (iii)
  uniformly; it gives the non-vacuity example of Theorem 1.14.8 (a constant sequence of an
  arbitrary cadlag path). A second, random example: single jumps `1{Uₙ ≤ ·}` on `[0, 1]` at
  measurable random times `Uₙ ∈ [1/3, 2/3]` (`IccExtend_unitJump`).

## Conventions and deviations

* The time set is `[a, b]` with `a < b` (the book: `[0, 1]`) and the values lie in a complete
  separable metric space `E` (the book: `ℝ`). A path is evaluated at real times through the
  projection onto `[a, b]` (`IccExtend`), so it is constant before `a` and after `b`, as in the
  book's extension "as being constant beyond `[0, 1]`"; `X(τ + δ)` is `X((τ + δ) ∧ b)`.
* The maps `Xₙ` need only have measurable coordinates `Xₙ(t)` (Borel measurability for the
  Skorokhod topology implies this by Lemma 1.14.1), and the measures need only be s-finite (the
  book: probability measures). Condition (i) and the conclusion use outer probabilities, as
  in `AsymptoticallyTight`.
* An `Xₙ`-stopping time is a stopping time for `skorokhodNaturalFiltration`; the book also
  allows `{τ ≤ t}` to differ from an event of the filtration by a null set. Condition (iii) is
  required only for exact stopping times, which is a weaker hypothesis. Random times `vₙ` are
  measurable, as in the book ("nonnegative random variables").
* "`δₙ ↓ 0`" is read as positive, nonincreasing and tending to zero, as in
  `asymptoticallyTight_skorokhodSpace_of_oscillationTimes`.
* Two steps of the book's proof are made explicit. The book applies (iii) with forward shifts
  `s ∈ [0, 2δₙ]` (chosen as near-maximizers, hence possibly non-monotone in `n`) and with a
  backward lag up to `2δₙ`, while (iii) has the forward shift `δₙ` and the lag at most `δₙ`.
  Non-monotone shifts are reduced to monotone ones by passing to subsequences
  (`tendsto_apply_of_forall_antitone`), and a lag longer than the shift is handled by splitting
  at the time `Dₙ = 2Sₙ + cₙ` and applying (iii) also at the stopping time `(ρₙ + sₙ) ∧ b`
  (`tendsto_measure_forwardBackwardEvent`). The book's thresholds `ε/2` in the bound through
  `Wₙ(ρ)` are replaced by `ε/4`, since `Vₙ,ᵢ ≥ ε` and `Vₙ,ᵢ ≤ 2Wₙ(ρ)` give only `Wₙ(ρ) ≥ ε/2`
  (harmless: any fixed positive threshold works).
* The discretization of p. 90 uses the grid of mesh `(b − a)/(m + 1)` (the book: `1/m`).

## Related files

Aldous's condition (1.14.11), Problem 1.14.15 (the converse of the criterion stated on p. 88)
and the characterization of tightness stated on p. 88 are in
`EmpiricalProcess.Weak.SkorokhodAldousCondition`. The space `D[0, ∞)` of §1.14.2, with
Lemma 1.14.12 and Theorem 1.14.13, is in `EmpiricalProcess.Weak.SkorokhodHalfLine`; Theorem 1.14.18
(the analogue of Theorem 1.14.8 on `D[0, ∞)`), under an additional bound on
`sup_{t ≤ T} ‖Xₙ(t)‖`, is in `EmpiricalProcess.Weak.SkorokhodHalfLineStoppingCriteria`, and
without it in `EmpiricalProcess.Weak.SkorokhodHalfLineStoppingTightness`.
-/

namespace EmpiricalProcess

open Filter Topology Set Function MeasureTheory
open scoped ENNReal

/-! ### Deterministic facts about oscillation times -/

section Deterministic

variable {E : Type*} [PseudoMetricSpace E] {a b ε : ℝ}

/-- If a set has an element below `t`, its infimum is that of its part below `t`. -/
theorem csInf_inter_Iio_eq {A : Set ℝ} (hA : BddBelow A) {t : ℝ} (hne : (A ∩ Iio t).Nonempty) :
    sInf (A ∩ Iio t) = sInf A := by
  obtain ⟨u, huA, hut⟩ := hne
  refine le_antisymm (le_csInf ⟨u, huA⟩ fun v hv => ?_)
    (csInf_le_csInf hA ⟨u, huA, hut⟩ inter_subset_left)
  by_cases hvt : v < t
  · exact csInf_le (hA.mono inter_subset_left) ⟨hv, hvt⟩
  · exact (csInf_le (hA.mono inter_subset_left) ⟨huA, hut⟩).trans (hut.le.trans (not_lt.1 hvt))

/-- The forward oscillation times before `t` depend only on the path up to time `t`: if two
paths agree on `(-∞, t]` and `τᵢ(x) < t`, then `τᵢ(y) = τᵢ(x)`. -/
theorem forwardOscillationTime_eq_of_eqOn_Iic (hab : a ≤ b) {x y : ℝ → E} {t : ℝ}
    (hxy : ∀ u ≤ t, x u = y u) :
    ∀ i, forwardOscillationTime x a b ε i < t →
      forwardOscillationTime y a b ε i = forwardOscillationTime x a b ε i
  | 0, _ => rfl
  | i + 1, h => by
    have hi : forwardOscillationTime x a b ε i < t :=
      (forwardOscillationTime_le_succ hab i).trans_lt h
    have IH := forwardOscillationTime_eq_of_eqOn_Iic hab hxy i hi
    set c := forwardOscillationTime x a b ε i with hc
    have hcb : c ≤ b := (forwardOscillationTime_mem_Icc hab i).2
    rw [forwardOscillationTime_succ, forwardOscillationTime_succ, IH, ← hc]
    rw [forwardOscillationTime_succ, ← hc] at h
    set Ax := insert b {u | c ≤ u ∧ u ≤ b ∧ ε < dist (x u) (x c)} with hAx
    set Ay := insert b {u | c ≤ u ∧ u ≤ b ∧ ε < dist (y u) (y c)} with hAy
    have hbdd : ∀ z : ℝ → E, BddBelow (insert b {u | c ≤ u ∧ u ≤ b ∧ ε < dist (z u) (z c)}) :=
      fun z => ⟨c, by rintro u (rfl | hu); exacts [hcb, hu.1]⟩
    have hxc : x c = y c := hxy c hi.le
    have hsame : Ax ∩ Iio t = Ay ∩ Iio t := by
      ext u
      simp only [hAx, hAy, mem_inter_iff, mem_insert_iff, mem_ofPred_eq, mem_Iio]
      constructor
      · rintro ⟨hu | hu, hut⟩
        · exact ⟨Or.inl hu, hut⟩
        · exact ⟨Or.inr ⟨hu.1, hu.2.1, by rw [← hxy u hut.le, ← hxc]; exact hu.2.2⟩, hut⟩
      · rintro ⟨hu | hu, hut⟩
        · exact ⟨Or.inl hu, hut⟩
        · exact ⟨Or.inr ⟨hu.1, hu.2.1, by rw [hxy u hut.le, hxc]; exact hu.2.2⟩, hut⟩
    have hne : (Ax ∩ Iio t).Nonempty := by
      obtain ⟨u, hu, hut⟩ := (csInf_lt_iff (hbdd x) (insert_nonempty _ _)).1 h
      exact ⟨u, hu, hut⟩
    change sInf Ay = sInf Ax
    rw [← csInf_inter_Iio_eq (hbdd x) hne, ← csInf_inter_Iio_eq (hbdd y) (hsame ▸ hne), hsame]

/-- Whether a forward oscillation time lies before `t` depends only on the path up to `t`. -/
theorem forwardOscillationTime_lt_iff_of_eqOn_Iic (hab : a ≤ b) {x y : ℝ → E} {t : ℝ}
    (hxy : ∀ u ≤ t, x u = y u) (i : ℕ) :
    forwardOscillationTime x a b ε i < t ↔ forwardOscillationTime y a b ε i < t := by
  constructor
  · intro h; rwa [forwardOscillationTime_eq_of_eqOn_Iic hab hxy i h]
  · intro h; rwa [forwardOscillationTime_eq_of_eqOn_Iic hab (fun u hu => (hxy u hu).symm) i h]

/-- **Exit before `t` through rational times**: for a path right-continuous on `[s, b)`, the
exit time from the closed `ε`-ball around `x(s)` is before `t` iff `b < t` or the path is
farther than `ε` from `x(s)` at some rational time `q ∈ [s, b]` with `q < t`. -/
theorem forwardOscillationExit_lt_iff {x : ℝ → E} {s t : ℝ} (hsb : s ≤ b)
    (hx : ∀ u ∈ Ico s b, ContinuousWithinAt x (Ici u) u) :
    forwardOscillationExit x b ε s < t ↔
      b < t ∨ ∃ q : ℚ, (q : ℝ) < t ∧ s ≤ q ∧ (q : ℝ) ≤ b ∧ ε < dist (x q) (x s) := by
  have hbdd : BddBelow (insert b {u | s ≤ u ∧ u ≤ b ∧ ε < dist (x u) (x s)}) :=
    ⟨s, by rintro u (rfl | hu); exacts [hsb, hu.1]⟩
  constructor
  · intro h
    obtain ⟨u, hu, hut⟩ := (csInf_lt_iff hbdd (insert_nonempty _ _)).1 h
    rcases hu with rfl | ⟨hsu, hub, hd⟩
    · exact Or.inl hut
    rcases eq_or_lt_of_le hub with rfl | hub'
    · exact Or.inl hut
    right
    have h1 : ∀ᶠ w in 𝓝[≥] u, ε < dist (x w) (x s) :=
      ((hx u ⟨hsu, hub'⟩).tendsto.dist tendsto_const_nhds).eventually (lt_mem_nhds hd)
    have h2 : ∀ᶠ w in 𝓝[≥] u, w < min t b :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (lt_min hut hub'))
    obtain ⟨w, hw, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 (h1.and h2)
    obtain ⟨q, huq, hqw⟩ := exists_rat_btwn (show u < w from hw)
    have hq := hsub ⟨huq.le, hqw⟩
    exact ⟨q, hq.2.trans_le (min_le_left _ _), hsu.trans huq.le,
      (hq.2.trans_le (min_le_right _ _)).le, hq.1⟩
  · rintro (h | ⟨q, hqt, hsq, hqb, hq⟩)
    · exact (csInf_le hbdd (mem_insert _ _)).trans_lt h
    · exact (csInf_le hbdd (mem_insert_of_mem _ ⟨hsq, hqb, hq⟩)).trans_lt hqt

/-- **Rational backward increments**: if `r < d(x(c), x(c − u))` for some `u ∈ [0, δ]` and the
path is right-continuous at `c − u`, the same holds at a rational `q ∈ [0, δ]`. -/
theorem exists_rat_lt_dist_sub {x : ℝ → E} {c δ r u : ℝ} (hu : u ∈ Icc 0 δ)
    (hx : ContinuousWithinAt x (Ici (c - u)) (c - u)) (hr : r < dist (x c) (x (c - u))) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc 0 δ ∧ r < dist (x c) (x (c - q)) := by
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · refine ⟨0, by simpa using hu.1.trans hu.2, ?_⟩
    rw [← h0] at hr; simpa using hr
  have h1 : ∀ᶠ w in 𝓝[≥] (c - u), r < dist (x c) (x w) :=
    (tendsto_const_nhds.dist hx.tendsto).eventually (lt_mem_nhds hr)
  obtain ⟨w, hw, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 h1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show max 0 (c - w) < u from max_lt h0 (by have := mem_Ioi.1 hw; linarith))
  have hq0 : (0 : ℝ) ≤ q := (le_max_left _ _).trans hq1.le
  have hqw : c - w < q := (le_max_right _ _).trans_lt hq1
  exact ⟨q, ⟨hq0, hq2.le.trans hu.2⟩, hsub ⟨by linarith, by linarith⟩⟩

end Deterministic

/-! ### Measurability of processes with right-continuous paths -/

section Measurability

variable {Ω E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] {a b : ℝ}

/-- **Joint measurability of a right-continuous process**: if every `Y(t)` is measurable and
every path `t ↦ Y(t, ω)` is right-continuous, then `(t, ω) ↦ Y(t, ω)` is measurable on
`ℝ × Ω` (the progressive measurability of cadlag processes invoked on p. 88). -/
theorem measurable_uncurry_of_continuousWithinAt_Ici {m : MeasurableSpace Ω} {Y : ℝ → Ω → E}
    (hY : ∀ t, Measurable[m] (Y t)) (hrc : ∀ ω t, ContinuousWithinAt (fun u => Y u ω) (Ici t) t) :
    Measurable (Function.uncurry Y) := by
  set c : ℕ → ℝ → ℝ := fun k t => (⌈t * ((k : ℝ) + 1)⌉ : ℝ) / ((k : ℝ) + 1) with hc
  have hf : ∀ k, Measurable fun p : ℝ × Ω => Y (c k p.1) p.2 := by
    intro k
    have h1 : Measurable fun q : Ω × ℤ => Y ((q.2 : ℝ) / ((k : ℝ) + 1)) q.1 :=
      measurable_from_prod_countable_left fun j => hY ((j : ℝ) / ((k : ℝ) + 1))
    exact h1.comp (measurable_snd.prodMk (Int.measurable_ceil.comp
      (measurable_fst.mul_const _)))
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.2 fun p => ?_)
  have hk : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  have hlow : ∀ k, p.1 ≤ c k p.1 := fun k => by
    rw [hc, le_div_iff₀ (hk k)]; exact Int.le_ceil _
  have hup : ∀ k, c k p.1 ≤ p.1 + 1 / ((k : ℝ) + 1) := fun k => by
    rw [hc, div_le_iff₀ (hk k), add_mul, one_div_mul_cancel (hk k).ne']
    exact (Int.ceil_lt_add_one _).le
  have ht : Tendsto (fun k => c k p.1) atTop (𝓝[≥] p.1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hlow⟩
    have h0 : Tendsto (fun k : ℕ => p.1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 p.1) := by
      have := (tendsto_const_nhds (x := p.1)).add tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [add_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hlow hup
  exact (hrc p.2 p.1).tendsto.comp ht

variable [SecondCountableTopology E]

/-- **The forward oscillation times are random variables**: for a process with measurable
coordinates and right-continuous paths, `ω ↦ τᵢ(ω)` is measurable, for every `ε` and `i`. -/
theorem measurable_forwardOscillationTime {m : MeasurableSpace Ω} {Y : ℝ → Ω → E}
    (hY : ∀ t, Measurable[m] (Y t)) (hrc : ∀ ω t, ContinuousWithinAt (fun u => Y u ω) (Ici t) t)
    (hab : a ≤ b) (ε : ℝ) :
    ∀ i, Measurable[m] fun ω => forwardOscillationTime (fun u => Y u ω) a b ε i
  | 0 => measurable_const
  | i + 1 => by
    have IH := measurable_forwardOscillationTime hY hrc hab ε i
    have hJ := measurable_uncurry_of_continuousWithinAt_Ici hY hrc
    have hYτ : Measurable[m] fun ω => Y (forwardOscillationTime (fun u => Y u ω) a b ε i) ω :=
      hJ.comp (IH.prodMk measurable_id)
    refine measurable_of_Iio fun t => ?_
    have hset : (fun ω => forwardOscillationTime (fun u => Y u ω) a b ε (i + 1)) ⁻¹' Iio t =
        {_ω | b < t} ∪ ⋃ q : ℚ, ({ω | forwardOscillationTime (fun u => Y u ω) a b ε i ≤ q} ∩
          {ω | (q : ℝ) < t ∧ (q : ℝ) ≤ b ∧
            ε < dist (Y q ω) (Y (forwardOscillationTime (fun u => Y u ω) a b ε i) ω)}) := by
      ext ω
      simp only [mem_preimage, mem_Iio, forwardOscillationTime_succ, mem_union, mem_ofPred_eq,
        mem_iUnion, mem_inter_iff]
      rw [forwardOscillationExit_lt_iff (forwardOscillationTime_mem_Icc hab i).2
        fun u _ => hrc ω u]
      constructor
      · rintro (h | ⟨q, h1, h2, h3, h4⟩)
        exacts [Or.inl h, Or.inr ⟨q, h2, h1, h3, h4⟩]
      · rintro (h | ⟨q, h2, h1, h3, h4⟩)
        exacts [Or.inl h, Or.inr ⟨q, h1, h2, h3, h4⟩]
    rw [hset]
    refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun q => ?_)
    refine (measurableSet_le IH measurable_const).inter ?_
    rw [ofPred_and, ofPred_and]
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_lt measurable_const ((hY q).dist hYτ)))

end Measurability

/-! ### The natural filtration and finitely discrete stopping times -/

section Filtration

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MetricSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {a b : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- A cadlag path on `[a, b]`, extended to `ℝ` through the projection onto `[a, b]`, is
right-continuous at every real time (in the `Ici` form). -/
theorem continuousWithinAt_Ici_IccExtend (hab : a ≤ b) (z : SkorokhodSpace (Icc a b) E)
    (t : ℝ) : ContinuousWithinAt (IccExtend hab z) (Ici t) t :=
  continuousWithinAt_Ioi_iff_Ici.1
    (continuousWithinAt_Ioi_IccExtend hab z.isCadlag.isRightContinuous t)

/-- **The natural filtration of a random element of `D[a, b]`**: `𝓕ₜ = σ(X(s) : s ≤ t)`, for
the process `t ↦ X(t)` extended to `ℝ` through the projection onto `[a, b]` (constant before
`a` and after `b`). For `t ∈ [a, b]` this is the σ-field generated by `X(s)`, `a ≤ s ≤ t`, as
in the definition of an `X`-stopping time on p. 88. -/
noncomputable def skorokhodNaturalFiltration (hab : a ≤ b) (X : Ω → SkorokhodSpace (Icc a b) E)
    (hX : ∀ t, Measurable fun ω => X ω t) : Filtration ℝ mΩ :=
  Filtration.natural (β := fun _ => E) (fun t ω => IccExtend hab (X ω) t)
    fun t => (hX (projIcc a b hab t)).stronglyMeasurable

/-- The process stopped at `t`, `ω ↦ X(min(u, t))`, is measurable for `𝓕ₜ`. -/
theorem measurable_IccExtend_min (hab : a ≤ b) {X : Ω → SkorokhodSpace (Icc a b) E}
    (hX : ∀ t, Measurable fun ω => X ω t) (t u : ℝ) :
    Measurable[skorokhodNaturalFiltration hab X hX t] fun ω => IccExtend hab (X ω) (min u t) :=
  ((Filtration.stronglyAdapted_natural (β := fun _ => E)
    (u := fun t ω => IccExtend hab (X ω) t)
    (fun t => (hX (projIcc a b hab t)).stronglyMeasurable) (min u t)).measurable).mono
    ((skorokhodNaturalFiltration hab X hX).mono (min_le_right u t)) le_rfl

/-- **The forward oscillation times are optional times**: `{τᵢ < t} ∈ 𝓕ₜ` for the natural
filtration, for every `t`. In particular `τᵢ` is a stopping time for the right-continuous
version of the natural filtration, without completion; this sharpens the footnote on p. 88 (the
book: the completed right-continuous filtration). -/
theorem measurableSet_forwardOscillationTime_lt (hab : a ≤ b)
    {X : Ω → SkorokhodSpace (Icc a b) E} (hX : ∀ t, Measurable fun ω => X ω t) (ε : ℝ) (i : ℕ)
    (t : ℝ) :
    MeasurableSet[skorokhodNaturalFiltration hab X hX t]
      {ω | forwardOscillationTime (IccExtend hab (X ω)) a b ε i < t} := by
  have hrc : ∀ ω u, ContinuousWithinAt (fun v => IccExtend hab (X ω) (min v t)) (Ici u) u :=
    fun ω u => by
      have h2 : ContinuousWithinAt (fun v : ℝ => min v t) (Ici u) u :=
        (continuous_id.min continuous_const).continuousWithinAt
      exact ContinuousWithinAt.comp (f := fun v : ℝ => min v t) (x := u)
        (continuousWithinAt_Ici_IccExtend hab (X ω) (min u t)) h2
        fun v (hv : u ≤ v) => min_le_min_right t hv
  have key := measurable_forwardOscillationTime (m := skorokhodNaturalFiltration hab X hX t)
    (Y := fun v ω => IccExtend hab (X ω) (min v t)) (fun v => measurable_IccExtend_min hab hX t v)
    hrc hab ε i
  have heq : {ω | forwardOscillationTime (IccExtend hab (X ω)) a b ε i < t} =
      (fun ω => forwardOscillationTime (fun v => IccExtend hab (X ω) (min v t)) a b ε i) ⁻¹'
        Iio t := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Iio]
    exact forwardOscillationTime_lt_iff_of_eqOn_Iic hab (fun u hu => by rw [min_eq_left hu]) i
  rw [heq]
  exact key measurableSet_Iio

/-- An optional time (`{ρ < t} ∈ 𝓕ₜ` for every `t`) is measurable. -/
theorem measurable_of_measurableSet_lt (𝓕 : Filtration ℝ mΩ) {ρ : Ω → ℝ}
    (h : ∀ t, MeasurableSet[𝓕 t] {ω | ρ ω < t}) : Measurable ρ :=
  measurable_of_Iio fun t => 𝓕.le t _ (h t)

/-- **A finitely discrete stopping time** with values in `[a, b]` (p. 88): a random variable
`τ` with values in `[a, b]`, with finitely many values, such that `{τ ≤ t} ∈ 𝓕ₜ` for every `t`.
The book allows `{τ ≤ t}` to differ from a set of `𝓕ₜ` by a null set; here it is in `𝓕ₜ`. -/
def IsFinitelyDiscreteStoppingTime (𝓕 : Filtration ℝ mΩ) (a b : ℝ) (τ : Ω → ℝ) : Prop :=
  (∀ ω, τ ω ∈ Icc a b) ∧ (range τ).Finite ∧ IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ)

theorem IsFinitelyDiscreteStoppingTime.measurableSet_le {𝓕 : Filtration ℝ mΩ} {τ : Ω → ℝ}
    (hτ : IsFinitelyDiscreteStoppingTime 𝓕 a b τ) (t : ℝ) :
    MeasurableSet[𝓕 t] {ω | τ ω ≤ t} := by
  have := hτ.2.2 t
  simpa only [WithTop.coe_le_coe] using this

theorem IsFinitelyDiscreteStoppingTime.measurable {𝓕 : Filtration ℝ mΩ} {τ : Ω → ℝ}
    (hτ : IsFinitelyDiscreteStoppingTime 𝓕 a b τ) : Measurable τ :=
  measurable_of_Iic fun t => 𝓕.le t _ (hτ.measurableSet_le t)

/-- A constant time in `[a, b]` is a finitely discrete stopping time. -/
theorem isFinitelyDiscreteStoppingTime_const (𝓕 : Filtration ℝ mΩ) {c : ℝ} (hc : c ∈ Icc a b) :
    IsFinitelyDiscreteStoppingTime 𝓕 a b fun _ => c :=
  ⟨fun _ => hc, (finite_singleton c).subset range_const_subset, isStoppingTime_const 𝓕 c⟩

/-- A finitely discrete stopping time shifted forward by a deterministic `s ≥ 0` and capped at
`b` is a finitely discrete stopping time. -/
theorem IsFinitelyDiscreteStoppingTime.min_add {𝓕 : Filtration ℝ mΩ} {τ : Ω → ℝ}
    (hτ : IsFinitelyDiscreteStoppingTime 𝓕 a b τ) {s : ℝ} (hs : 0 ≤ s) :
    IsFinitelyDiscreteStoppingTime 𝓕 a b fun ω => min (τ ω + s) b := by
  refine ⟨fun ω => ⟨le_min (by linarith [(hτ.1 ω).1]) ((hτ.1 ω).1.trans (hτ.1 ω).2),
    min_le_right _ _⟩, ?_, fun t => ?_⟩
  · have : range (fun ω => min (τ ω + s) b) = (fun r => min (r + s) b) '' range τ := by
      rw [← range_comp]; rfl
    rw [this]; exact hτ.2.1.image _
  · simp only [WithTop.coe_le_coe]
    by_cases hbt : b ≤ t
    · have : {ω | min (τ ω + s) b ≤ t} = univ :=
        eq_univ_of_forall fun ω => (min_le_right _ _).trans hbt
      rw [this]; exact MeasurableSet.univ
    · have : {ω | min (τ ω + s) b ≤ t} = {ω | τ ω ≤ t - s} := by
        ext ω
        simp only [mem_ofPred_eq, min_le_iff]
        constructor
        · rintro (h | h)
          · linarith
          · exact absurd h hbt
        · intro h; left; linarith
      rw [this]
      exact 𝓕.mono (by linarith) _ (hτ.measurableSet_le (t - s))

/-! ### Discretization of optional times -/

/-- The grid point of `[a, b]` strictly above `r`, for the grid of mesh `(b − a)/(m + 1)`,
capped at `b`: `min(b, a + h(⌊(r − a)/h⌋ + 1))` with `h = (b − a)/(m + 1)`. This is the
discretization `ρₘ` of p. 90 (the book: `[0, 1]`, mesh `1/m`). -/
noncomputable def gridRoundUp (a b : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  min b (a + (b - a) / (m + 1) * (⌊(r - a) / ((b - a) / (m + 1))⌋ + 1))

section Grid

variable {m : ℕ} {r : ℝ}

private theorem gridMesh_pos (hab : a < b) (m : ℕ) : 0 < (b - a) / ((m : ℝ) + 1) :=
  div_pos (by linarith) (by positivity)

theorem le_gridRoundUp (hab : a < b) (hrb : r ≤ b) : r ≤ gridRoundUp a b m r := by
  have hh := gridMesh_pos hab m
  refine le_min hrb ?_
  have h1 := Int.lt_floor_add_one ((r - a) / ((b - a) / (m + 1)))
  have h2 : (r - a) / ((b - a) / (m + 1)) * ((b - a) / (m + 1)) = r - a :=
    div_mul_cancel₀ _ hh.ne'
  nlinarith

theorem gridRoundUp_le_add (hab : a < b) :
    gridRoundUp a b m r ≤ r + (b - a) / (m + 1) := by
  have hh := gridMesh_pos hab m
  refine (min_le_right _ _).trans ?_
  have h1 := Int.floor_le ((r - a) / ((b - a) / (m + 1)))
  have h2 : (r - a) / ((b - a) / (m + 1)) * ((b - a) / (m + 1)) = r - a :=
    div_mul_cancel₀ _ hh.ne'
  nlinarith

theorem gridRoundUp_mem_Icc (hab : a < b) (hr : r ∈ Icc a b) :
    gridRoundUp a b m r ∈ Icc a b := by
  have hh := gridMesh_pos hab m
  refine ⟨le_min hab.le ?_, min_le_left _ _⟩
  have h0 : (0 : ℝ) ≤ ⌊(r - a) / ((b - a) / (m + 1))⌋ := by
    exact_mod_cast Int.floor_nonneg.2 (div_nonneg (by linarith [hr.1]) hh.le)
  nlinarith

theorem tendsto_gridRoundUp (hab : a < b) (hrb : r ≤ b) :
    Tendsto (fun m => gridRoundUp a b m r) atTop (𝓝[≥] r) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => le_gridRoundUp hab hrb⟩
  have h0 : Tendsto (fun m : ℕ => r + (b - a) / ((m : ℝ) + 1)) atTop (𝓝 r) := by
    have := (tendsto_const_nhds (x := r)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (b - a))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun m => ?_
    rw [mul_one_div]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun m => le_gridRoundUp hab hrb) fun m => gridRoundUp_le_add hab

/-- For `t < b`, `ρₘ ≤ t` iff `ρ` is strictly below the last grid point not exceeding `t`. -/
theorem gridRoundUp_le_iff (hab : a < b) {t : ℝ} (htb : t < b) :
    gridRoundUp a b m r ≤ t ↔
      r < a + (b - a) / (m + 1) * ⌊(t - a) / ((b - a) / (m + 1))⌋ := by
  have hh := gridMesh_pos hab m
  set h := (b - a) / ((m : ℝ) + 1) with hh_def
  unfold gridRoundUp
  rw [← hh_def, min_le_iff, or_iff_right (not_le.2 htb)]
  rw [show a + h * ((⌊(r - a) / h⌋ : ℝ) + 1) ≤ t ↔
      ((⌊(r - a) / h⌋ + 1 : ℤ) : ℝ) ≤ (t - a) / h by
    rw [le_div_iff₀ hh]; push_cast; constructor <;> intro <;> linarith]
  rw [← Int.le_floor, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hh]
  constructor <;> intro <;> linarith

theorem gridRoundUp_lastGrid_le (hab : a < b) (t : ℝ) :
    a + (b - a) / (m + 1) * ⌊(t - a) / ((b - a) / (m + 1))⌋ ≤ t := by
  have hh := gridMesh_pos hab m
  have h1 := Int.floor_le ((t - a) / ((b - a) / (m + 1)))
  have h2 : (t - a) / ((b - a) / (m + 1)) * ((b - a) / (m + 1)) = t - a :=
    div_mul_cancel₀ _ hh.ne'
  nlinarith

end Grid

/-- **The discretizations of an optional time are finitely discrete stopping times** (p. 90):
if `{ρ < t} ∈ 𝓕ₜ` for every `t` and `ρ` takes values in `[a, b]`, then the grid point
`ρₘ ≥ ρ` of `gridRoundUp` is a finitely discrete stopping time. -/
theorem isFinitelyDiscreteStoppingTime_gridRoundUp (hab : a < b) (𝓕 : Filtration ℝ mΩ)
    {ρ : Ω → ℝ} (hρ : ∀ ω, ρ ω ∈ Icc a b) (hopt : ∀ t, MeasurableSet[𝓕 t] {ω | ρ ω < t})
    (m : ℕ) : IsFinitelyDiscreteStoppingTime 𝓕 a b fun ω => gridRoundUp a b m (ρ ω) := by
  have hh := gridMesh_pos hab m
  refine ⟨fun ω => gridRoundUp_mem_Icc hab (hρ ω), ?_, fun t => ?_⟩
  · refine ((finite_Iic (m + 1)).image fun k : ℕ =>
      min b (a + (b - a) / (m + 1) * ((k : ℝ) + 1))).subset ?_
    rintro _ ⟨ω, rfl⟩
    set y := (ρ ω - a) / ((b - a) / (m + 1)) with hy
    have hy0 : 0 ≤ y := div_nonneg (by linarith [(hρ ω).1]) hh.le
    have hy1 : y ≤ m + 1 := by
      rw [hy, div_le_iff₀ hh, mul_div_cancel₀ _ (by positivity : (m : ℝ) + 1 ≠ 0)]
      linarith [(hρ ω).2]
    have hf0 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.2 hy0
    have hcast : ((⌊y⌋.toNat : ℕ) : ℝ) = (⌊y⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hf0
    refine ⟨⌊y⌋.toNat, ?_, ?_⟩
    · have : ((⌊y⌋.toNat : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
        rw [hcast]; exact (Int.floor_le y).trans hy1
      exact_mod_cast this
    · simp only [gridRoundUp, hcast, ← hy]
  · simp only [WithTop.coe_le_coe]
    by_cases hbt : b ≤ t
    · have : {ω | gridRoundUp a b m (ρ ω) ≤ t} = univ :=
        eq_univ_of_forall fun ω => (gridRoundUp_mem_Icc hab (hρ ω)).2.trans hbt
      rw [this]; exact MeasurableSet.univ
    · have : {ω | gridRoundUp a b m (ρ ω) ≤ t} =
          {ω | ρ ω < a + (b - a) / (m + 1) * ⌊(t - a) / ((b - a) / (m + 1))⌋} := by
        ext ω
        exact gridRoundUp_le_iff hab (not_le.1 hbt)
      rw [this]
      exact 𝓕.mono (gridRoundUp_lastGrid_le hab t) _ (hopt _)

end Filtration

/-! ### Forward and backward increments at random times -/

section Events

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [PseudoMetricSpace E] {a b : ℝ}

/-- The event that, at the random time `ρ`, the forward increment over `[ρ, ρ + s]` and some
backward increment over `[ρ − v, ρ]` with `0 ≤ v ≤ c` both exceed `r`:
`{d(x(ρ + s), x(ρ)) > r} ∩ {sup_{0 ≤ v ≤ c} d(x(ρ), x(ρ − v)) > r}` (pp. 89–90). -/
def forwardBackwardEvent (x : Ω → ℝ → E) (ρ : Ω → ℝ) (s c r : ℝ) : Set Ω :=
  {ω | r < dist (x ω (ρ ω + s)) (x ω (ρ ω)) ∧
    ∃ v ∈ Icc 0 c, r < dist (x ω (ρ ω)) (x ω (ρ ω - v))}

/-- The countable version of the backward part of `forwardBackwardEvent`: some rational
`q ∈ [0, c]` has `d(x(ρ), x(ρ − q)) > r`. -/
def backwardRatEvent (x : Ω → ℝ → E) (ρ : Ω → ℝ) (c r : ℝ) : Set Ω :=
  {ω | ∃ q : ℚ, (q : ℝ) ∈ Icc 0 c ∧ r < dist (x ω (ρ ω)) (x ω (ρ ω - q))}

theorem backwardRatEvent_subset {x : Ω → ℝ → E} {ρ : Ω → ℝ} {c r : ℝ} :
    backwardRatEvent x ρ c r ⊆ {ω | ∃ v ∈ Icc 0 c, r < dist (x ω (ρ ω)) (x ω (ρ ω - v))} :=
  fun _ ⟨q, hq, h⟩ => ⟨q, hq, h⟩

/-- **Passing from an optional time to its discretizations** (p. 90): by right-continuity of
the paths, the event at `ρ` is contained in the lim inf of the events at the grid points
`ρₘ ↓ ρ`, so its outer probability is at most `supₘ P*(event at ρₘ)`. No measurability is
needed (continuity from below holds for outer measures). -/
theorem measure_forwardBackwardEvent_le_iSup_gridRoundUp (μ : Measure Ω) (hab : a < b)
    {x : Ω → ℝ → E} (hrc : ∀ ω t, ContinuousWithinAt (x ω) (Ici t) t) {ρ : Ω → ℝ}
    (hρ : ∀ ω, ρ ω ≤ b) (s c r : ℝ) :
    μ (forwardBackwardEvent x ρ s c r) ≤
      ⨆ m, μ (forwardBackwardEvent x (fun ω => gridRoundUp a b m (ρ ω)) s c r) := by
  set C : ℕ → Set Ω := fun M => {ω | ∀ m ≥ M,
    ω ∈ forwardBackwardEvent x (fun ω => gridRoundUp a b m (ρ ω)) s c r} with hC
  have hmono : Monotone C := fun M M' h ω hω m hm => hω m (h.trans hm)
  have hsub : forwardBackwardEvent x ρ s c r ⊆ ⋃ M, C M := by
    rintro ω ⟨h1, v, hv, h2⟩
    have hg := tendsto_gridRoundUp hab (hρ ω)
    have hshift : ∀ c' : ℝ, Tendsto (fun m => gridRoundUp a b m (ρ ω) + c') atTop
        (𝓝[≥] (ρ ω + c')) := fun c' =>
      tendsto_nhdsWithin_iff.2 ⟨(tendsto_nhdsWithin_iff.1 hg).1.add_const c',
        (tendsto_nhdsWithin_iff.1 hg).2.mono fun m hm => by
          simp only [mem_Ici] at hm ⊢; linarith⟩
    have t1 : Tendsto (fun m => dist (x ω (gridRoundUp a b m (ρ ω) + s))
        (x ω (gridRoundUp a b m (ρ ω)))) atTop
        (𝓝 (dist (x ω (ρ ω + s)) (x ω (ρ ω)))) :=
      ((hrc ω _).tendsto.comp (hshift s)).dist ((hrc ω _).tendsto.comp hg)
    have t2 : Tendsto (fun m => dist (x ω (gridRoundUp a b m (ρ ω)))
        (x ω (gridRoundUp a b m (ρ ω) - v))) atTop
        (𝓝 (dist (x ω (ρ ω)) (x ω (ρ ω - v)))) := by
      simp only [sub_eq_add_neg]
      exact ((hrc ω _).tendsto.comp hg).dist ((hrc ω _).tendsto.comp (hshift (-v)))
    obtain ⟨M, hM⟩ := eventually_atTop.1
      ((t1.eventually (lt_mem_nhds h1)).and (t2.eventually (lt_mem_nhds h2)))
    exact mem_iUnion.2 ⟨M, fun m hm => ⟨(hM m hm).1, v, hv, (hM m hm).2⟩⟩
  calc μ (forwardBackwardEvent x ρ s c r) ≤ μ (⋃ M, C M) := measure_mono hsub
    _ = ⨆ M, μ (C M) := hmono.measure_iUnion
    _ ≤ _ := iSup_mono fun M => measure_mono fun ω hω => hω M le_rfl

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The countable backward event is measurable for a jointly measurable process and a
measurable random time. -/
theorem measurableSet_backwardRatEvent {x : Ω → ℝ → E}
    (hJ : Measurable fun p : ℝ × Ω => x p.2 p.1) {ρ : Ω → ℝ} (hρ : Measurable ρ) (c r : ℝ) :
    MeasurableSet (backwardRatEvent x ρ c r) := by
  have hev : ∀ q : ℝ, Measurable fun ω => x ω (ρ ω - q) := fun q =>
    hJ.comp ((hρ.sub_const q).prodMk measurable_id)
  have h0 : Measurable fun ω => x ω (ρ ω) := hJ.comp (hρ.prodMk measurable_id)
  have : backwardRatEvent x ρ c r = ⋃ q : ℚ, ({_ω | (q : ℝ) ∈ Icc 0 c} ∩
      {ω | r < dist (x ω (ρ ω)) (x ω (ρ ω - q))}) := by
    ext ω; simp [backwardRatEvent]
  rw [this]
  exact MeasurableSet.iUnion fun q =>
    (MeasurableSet.const _).inter (measurableSet_lt measurable_const (h0.dist (hev q)))

/-- **A measurable choice of the backward lag** (p. 90, "write the supremum inside the
probability as `|X(ρ) − X(ρ − vₙ)|` for a random time `vₙ`"): for right-continuous paths there
is a measurable `v` with values in `[0, c]` such that `d(x(ρ), x(ρ − v)) > r` whenever some
`u ∈ [0, c]` has `d(x(ρ), x(ρ − u)) > r`. -/
theorem exists_measurable_backward_lag {x : Ω → ℝ → E}
    (hJ : Measurable fun p : ℝ × Ω => x p.2 p.1) (hrc : ∀ ω t, ContinuousWithinAt (x ω) (Ici t) t)
    {ρ : Ω → ℝ} (hρ : Measurable ρ) {c : ℝ} (hc : 0 ≤ c) (r : ℝ) :
    ∃ v : Ω → ℝ, Measurable v ∧ (∀ ω, v ω ∈ Icc 0 c) ∧
      ∀ ω, (∃ u ∈ Icc 0 c, r < dist (x ω (ρ ω)) (x ω (ρ ω - u))) →
        r < dist (x ω (ρ ω)) (x ω (ρ ω - v ω)) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  have hev : ∀ q : ℝ, Measurable fun ω => x ω (ρ ω - q) := fun q =>
    hJ.comp ((hρ.sub_const q).prodMk measurable_id)
  have h0 : Measurable fun ω => x ω (ρ ω) := hJ.comp (hρ.prodMk measurable_id)
  set P : ℕ → Ω → Prop := fun k ω =>
    ((e k : ℚ) : ℝ) ∈ Icc 0 c ∧ r < dist (x ω (ρ ω)) (x ω (ρ ω - (e k : ℝ))) with hP
  have hPm : ∀ k, MeasurableSet {ω | P k ω} := fun k => by
    simp only [hP, ofPred_and]
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const (h0.dist (hev _)))
  set W := {ω | ∃ k, P k ω} with hW
  have hWm : MeasurableSet W := by
    rw [hW, ofPred_exists]; exact MeasurableSet.iUnion hPm
  set p : ℕ → Ω → Prop := fun k ω => P k ω ∨ ω ∉ W with hp
  have hex : ∀ ω, ∃ k, p k ω := fun ω => by
    by_cases hω : ω ∈ W
    · obtain ⟨k, hk⟩ := hω; exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr hω⟩
  have hpm : ∀ k, MeasurableSet {ω | p k ω} := fun k => by
    simp only [hp, ofPred_or]; exact (hPm k).union hWm.compl
  refine ⟨fun ω => max 0 (min c (e (Nat.find (hex ω)) : ℝ)), ?_, fun ω => ⟨le_max_left _ _,
    max_le hc (min_le_left _ _)⟩, fun ω hω => ?_⟩
  · exact Measurable.find (f := fun k _ => max 0 (min c (e k : ℝ))) (fun _ => measurable_const)
      hpm hex
  · obtain ⟨u, hu, hd⟩ := hω
    obtain ⟨q, hq, hq'⟩ := exists_rat_lt_dist_sub hu (hrc ω _) hd
    obtain ⟨k, rfl⟩ := he q
    have hωW : ω ∈ W := ⟨k, hq, hq'⟩
    have hspec := Nat.find_spec (hex ω)
    rcases hspec with hspec | hspec
    · show r < dist (x ω (ρ ω)) (x ω (ρ ω - max 0 (min c (e (Nat.find (hex ω)) : ℝ))))
      rw [min_eq_right hspec.1.2, max_eq_right hspec.1.1]
      exact hspec.2
    · exact absurd hωW hspec

end Events

/-! ### The bound on a single gap through Lemma 1.14.9 -/

section GapBound

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MetricSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {a b : ℝ} (μ : Measure Ω)

/-- The supremum, over finitely discrete stopping times `ρ` with values in `[a, b]` and
deterministic `s ∈ [0, 2δ]`, of the outer probability that the forward increment over
`[ρ, ρ + s]` and some backward increment over `[ρ − v, ρ]`, `0 ≤ v ≤ δ`, both exceed `r`. This is
the quantity bounded through condition (iii) of Theorem 1.14.8 on p. 90. -/
noncomputable def stoppingIncrementSup (𝓕 : Filtration ℝ mΩ) (x : Ω → ℝ → E) (a b δ r : ℝ) :
    ℝ≥0∞ :=
  ⨆ p : {p : (Ω → ℝ) × ℝ // IsFinitelyDiscreteStoppingTime 𝓕 a b p.1 ∧ p.2 ∈ Icc 0 (2 * δ)},
    μ (forwardBackwardEvent x p.1.1 p.1.2 δ r)

/-- For an optional time `ρ` with values in `[a, b]` and an event `A` on which some rational
backward increment within `δ` exceeds `r < ε/2`, the suprema produced by Lemma 1.14.9 are at
most `stoppingIncrementSup` (p. 90: discretize `ρ` and use right-continuity). -/
theorem iSup_measure_inter_le_stoppingIncrementSup (hab : a < b)
    {X : Ω → SkorokhodSpace (Icc a b) E} (hX : ∀ t, Measurable fun ω => X ω t) {ρ : Ω → ℝ}
    (hρ : ∀ ω, ρ ω ∈ Icc a b)
    (hopt : ∀ t, MeasurableSet[skorokhodNaturalFiltration hab.le X hX t] {ω | ρ ω < t})
    {δ ε r : ℝ} (hr : r < ε / 2) {A : Set Ω}
    (hA : A ⊆ backwardRatEvent (fun ω => IccExtend hab.le (X ω)) ρ δ r) :
    ⨆ s ∈ Icc 0 (2 * δ), μ ({ω | ε / 2 ≤ dist (IccExtend hab.le (X ω) (ρ ω + s))
        (IccExtend hab.le (X ω) (ρ ω))} ∩ A) ≤
      stoppingIncrementSup μ (skorokhodNaturalFiltration hab.le X hX)
        (fun ω => IccExtend hab.le (X ω)) a b δ r := by
  refine iSup₂_le fun s hs => ?_
  have hsub : {ω | ε / 2 ≤ dist (IccExtend hab.le (X ω) (ρ ω + s))
      (IccExtend hab.le (X ω) (ρ ω))} ∩ A ⊆
      forwardBackwardEvent (fun ω => IccExtend hab.le (X ω)) ρ s δ r :=
    fun ω ⟨h1, h2⟩ => ⟨hr.trans_le h1, backwardRatEvent_subset (hA h2)⟩
  refine (measure_mono hsub).trans ((measure_forwardBackwardEvent_le_iSup_gridRoundUp μ hab
    (fun ω t => continuousWithinAt_Ici_IccExtend hab.le (X ω) t) (fun ω => (hρ ω).2)
    s δ r).trans (iSup_le fun m => ?_))
  exact le_iSup_of_le (⟨((fun ω => gridRoundUp a b m (ρ ω)), s),
    isFinitelyDiscreteStoppingTime_gridRoundUp hab _ hρ hopt m, hs⟩ :
      {p : (Ω → ℝ) × ℝ // IsFinitelyDiscreteStoppingTime (skorokhodNaturalFiltration hab.le X hX)
        a b p.1 ∧ p.2 ∈ Icc 0 (2 * δ)}) le_rfl

variable [SFinite μ]

/-- **Lemma 1.14.9 at an optional time** (pp. 90–91): for a measurable `σ` and an optional
time `ρ'` with `σ ≤ ρ' ≤ σ + δ`, and a measurable event `A` on which some rational backward
increment of `X` at `ρ'` within `δ` exceeds `ε/4`,
`P(d(X(ρ'), X(σ)) ≥ ε, A) ≤ 2 (sup_{0≤s≤2δ} P(d(X(σ + s), X(σ)) ≥ ε/2, A) + T)` with
`T = stoppingIncrementSup … δ (ε/4)`. -/
theorem measure_dist_ge_inter_le_two_mul (hab : a < b)
    {X : Ω → SkorokhodSpace (Icc a b) E} (hX : ∀ t, Measurable fun ω => X ω t)
    {σ ρ' : Ω → ℝ} (hσ : Measurable σ) (hρ' : ∀ ω, ρ' ω ∈ Icc a b)
    (hopt : ∀ t, MeasurableSet[skorokhodNaturalFiltration hab.le X hX t] {ω | ρ' ω < t})
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hσρ : ∀ ω, σ ω ≤ ρ' ω) (hρσ : ∀ ω, ρ' ω ≤ σ ω + δ)
    {A : Set Ω} (hAm : MeasurableSet A)
    (hA : A ⊆ backwardRatEvent (fun ω => IccExtend hab.le (X ω)) ρ' δ (ε / 4)) :
    μ ({ω | ε ≤ dist (IccExtend hab.le (X ω) (ρ' ω)) (IccExtend hab.le (X ω) (σ ω))} ∩ A) ≤
      2 * ((⨆ s ∈ Icc 0 (2 * δ), μ ({ω | ε / 2 ≤ dist (IccExtend hab.le (X ω) (σ ω + s))
        (IccExtend hab.le (X ω) (σ ω))} ∩ A)) +
        stoppingIncrementSup μ (skorokhodNaturalFiltration hab.le X hX)
          (fun ω => IccExtend hab.le (X ω)) a b δ (ε / 4)) := by
  set Xp : ℝ → Ω → E := fun t ω => IccExtend hab.le (X ω) t with hXp
  have hJ : Measurable (Function.uncurry Xp) :=
    measurable_uncurry_of_continuousWithinAt_Ici (Y := Xp) (fun t => hX _)
      fun ω t => continuousWithinAt_Ici_IccExtend hab.le (X ω) t
  have hρm : Measurable ρ' := measurable_of_measurableSet_lt _ hopt
  have h := measure_dist_ge_le_two_mul_iSup_add_iSup μ Xp σ ρ' (ε := ε) hδ hσρ hρσ hAm
    (measurableSet_dist_shift_ge hJ hσ _) (measurableSet_dist_shift_ge hJ hρm _)
  refine h.trans ?_
  gcongr
  exact iSup_measure_inter_le_stoppingIncrementSup μ hab hX hρ' hopt (by linarith) hA

/-- **The bound on a single gap** (pp. 89–90): for the `ε`-oscillation times `τᵢ`, `σᵢ` of
`X` and `δ > 0`,
`P(τ_{i+1} < b, τ_{i+1} − σᵢ < δ) ≤ 2 Ψ + 4 T`, where
`Ψ = sup_{0≤s≤2δ} P(d(X(a + s), X(a)) > ε/4)` and `T = stoppingIncrementSup … δ (ε/4)`.
For `i ≥ 1` (the book's `i ≥ 2`) Lemma 1.14.9 is applied with `σ = τᵢ`,
`τ = τᵢ + Δ = min(τᵢ₊₁, τᵢ + δ)` and the event that both have a large backward increment; for
`i = 0` with `σ = a` (the book's separate treatment of `i = 1`). -/
theorem measure_oscillationGap_le (hab : a < b) {X : Ω → SkorokhodSpace (Icc a b) E}
    (hX : ∀ t, Measurable fun ω => X ω t) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (i : ℕ) :
    μ {ω | forwardOscillationTime (IccExtend hab.le (X ω)) a b ε (i + 1) < b ∧
        forwardOscillationTime (IccExtend hab.le (X ω)) a b ε (i + 1) -
          backwardOscillationTime (IccExtend hab.le (X ω)) a b ε i < δ} ≤
      2 * (⨆ s ∈ Icc 0 (2 * δ), μ {ω | ε / 4 < dist (IccExtend hab.le (X ω) (a + s))
        (IccExtend hab.le (X ω) a)}) +
      4 * stoppingIncrementSup μ (skorokhodNaturalFiltration hab.le X hX)
        (fun ω => IccExtend hab.le (X ω)) a b δ (ε / 4) := by
  set x : Ω → ℝ → E := fun ω => IccExtend hab.le (X ω) with hx_def
  set 𝓕 := skorokhodNaturalFiltration hab.le X hX with h𝓕
  set T := stoppingIncrementSup μ 𝓕 x a b δ (ε / 4) with hT
  set τ : ℕ → Ω → ℝ := fun j ω => forwardOscillationTime (x ω) a b ε j with hτ
  have hJ : Measurable fun p : ℝ × Ω => x p.2 p.1 :=
    measurable_uncurry_of_continuousWithinAt_Ici (Y := fun t ω => x ω t) (fun t => hX _)
      fun ω t => continuousWithinAt_Ici_IccExtend hab.le (X ω) t
  have hxI : ∀ ω t, ContinuousWithinAt (x ω) (Ici t) t := fun ω t =>
    continuousWithinAt_Ici_IccExtend hab.le (X ω) t
  have hxo : ∀ ω, ∀ t ∈ Ico a b, ContinuousWithinAt (x ω) (Ioi t) t := fun ω t _ =>
    (hxI ω t).mono Ioi_subset_Ici_self
  have hτI : ∀ j ω, τ j ω ∈ Icc a b := fun j ω => forwardOscillationTime_mem_Icc hab.le j
  have hτmono : ∀ j ω, τ j ω ≤ τ (j + 1) ω := fun j ω => forwardOscillationTime_le_succ hab.le j
  have hτopt : ∀ j t, MeasurableSet[𝓕 t] {ω | τ j ω < t} := fun j t =>
    measurableSet_forwardOscillationTime_lt hab.le hX ε j t
  -- the second time `ρ' = min(τᵢ₊₁, τᵢ + δ)`
  set ρ' : Ω → ℝ := fun ω => min (τ (i + 1) ω) (τ i ω + δ) with hρ'
  have hρ'I : ∀ ω, ρ' ω ∈ Icc a b := fun ω =>
    ⟨le_min (hτI _ ω).1 (by linarith [(hτI i ω).1]), (min_le_left _ _).trans (hτI _ ω).2⟩
  have hρ'opt : ∀ t, MeasurableSet[𝓕 t] {ω | ρ' ω < t} := fun t => by
    have : {ω | ρ' ω < t} = {ω | τ (i + 1) ω < t} ∪ {ω | τ i ω < t - δ} := by
      ext ω; simp only [hρ', mem_ofPred_eq, mem_union, min_lt_iff]
      constructor <;> rintro (h | h) <;> [left; (right; linarith); left; (right; linarith)] <;>
        exact h
    rw [this]
    exact (hτopt _ t).union (𝓕.mono (by linarith) _ (hτopt i (t - δ)))
  have hτρ' : ∀ ω, τ i ω ≤ ρ' ω := fun ω => le_min (hτmono i ω) (by linarith)
  have hρ'τ : ∀ ω, ρ' ω ≤ τ i ω + δ := fun ω => min_le_right _ _
  have hρ'm : Measurable ρ' := measurable_of_measurableSet_lt _ hρ'opt
  -- on the event, `ρ' = τᵢ₊₁` and the increment from `τᵢ` to `ρ'` is at least `ε`
  have hkey : ∀ ω, τ (i + 1) ω < b → τ (i + 1) ω - τ i ω < δ →
      ρ' ω = τ (i + 1) ω ∧ ε ≤ dist (x ω (ρ' ω)) (x ω (τ i ω)) := by
    intro ω h1 h2
    have he : ρ' ω = τ (i + 1) ω := min_eq_left (by linarith)
    exact ⟨he, he ▸ le_dist_forwardOscillationTime_succ hab.le (hxo ω) h1⟩
  have hA' : ∀ ω, τ (i + 1) ω < b → τ (i + 1) ω - τ i ω < δ →
      ω ∈ backwardRatEvent x ρ' δ (ε / 4) := by
    intro ω h1 h2
    obtain ⟨he, hd⟩ := hkey ω h1 h2
    obtain ⟨q, hq, hq'⟩ := exists_rat_lt_dist_sub (x := x ω) (c := ρ' ω) (δ := δ) (r := ε / 4)
      (u := ρ' ω - τ i ω) ⟨by linarith [hτρ' ω], by linarith [hρ'τ ω]⟩ (hxI ω _)
      (by rw [sub_sub_cancel]; linarith)
    exact ⟨q, hq, hq'⟩
  have hσle : ∀ ω, backwardOscillationTime (x ω) a b ε i ≤ τ i ω := fun ω =>
    backwardOscillationTime_le hab.le i
  have hT4 : (2 : ℝ≥0∞) * (T + T) = 4 * T := by ring
  cases i with
  | zero =>
    set A := backwardRatEvent x ρ' δ (ε / 4) with hA
    have hsub : {ω | τ 1 ω < b ∧ τ 1 ω - backwardOscillationTime (x ω) a b ε 0 < δ} ⊆
        {ω | ε ≤ dist (x ω (ρ' ω)) (x ω ((fun _ => a) ω))} ∩ A := by
      rintro ω ⟨h1, h2⟩
      rw [backwardOscillationTime_zero hab.le] at h2
      have h2' : τ 1 ω - τ 0 ω < δ := h2
      exact ⟨(hkey ω h1 h2').2, hA' ω h1 h2'⟩
    have hmain := measure_dist_ge_inter_le_two_mul μ hab hX (σ := fun _ => a) measurable_const
      hρ'I hρ'opt hδ hε hτρ' hρ'τ
      (measurableSet_backwardRatEvent hJ hρ'm δ (ε / 4)) subset_rfl
    refine (measure_mono hsub).trans (hmain.trans ?_)
    have hΨ : ⨆ s ∈ Icc 0 (2 * δ), μ ({ω | ε / 2 ≤ dist (x ω ((fun _ => a) ω + s))
        (x ω ((fun _ => a) ω))} ∩ A) ≤
        ⨆ s ∈ Icc 0 (2 * δ), μ {ω | ε / 4 < dist (x ω (a + s)) (x ω a)} :=
      iSup₂_mono fun s _ => measure_mono fun ω h => by
        have := h.1; simp only [mem_ofPred_eq] at this ⊢; linarith
    calc 2 * ((⨆ s ∈ Icc 0 (2 * δ), μ ({ω | ε / 2 ≤ dist (x ω ((fun _ => a) ω + s))
          (x ω ((fun _ => a) ω))} ∩ A)) + T)
        ≤ 2 * ((⨆ s ∈ Icc 0 (2 * δ), μ {ω | ε / 4 < dist (x ω (a + s)) (x ω a)}) + T) := by
          gcongr
      _ ≤ _ := by
          rw [mul_add]; gcongr; norm_num
  | succ j =>
    set ρ := τ (j + 1) with hρ
    set A := backwardRatEvent x ρ δ (ε / 4) ∩ backwardRatEvent x ρ' δ (ε / 4) with hA
    have hsub : {ω | τ (j + 2) ω < b ∧ τ (j + 2) ω - backwardOscillationTime (x ω) a b ε (j + 1) <
        δ} ⊆ {ω | ε ≤ dist (x ω (ρ' ω)) (x ω (ρ ω))} ∩ A := by
      rintro ω ⟨h1, h2⟩
      have h2' : τ (j + 2) ω - τ (j + 1) ω < δ := by linarith [hσle ω]
      refine ⟨(hkey ω h1 h2').2, ?_, hA' ω h1 h2'⟩
      -- a large backward increment at `τ_{j+1}` within `δ`
      set S := {t | a ≤ t ∧ t ≤ τ (j + 1) ω ∧ ε ≤ dist (x ω t) (x ω (τ (j + 1) ω))} with hS
      have hj1 : τ (j + 1) ω < b := (hτmono (j + 1) ω).trans_lt h1
      have hjS : τ j ω ∈ S := ⟨(hτI j ω).1, hτmono j ω, by
        rw [dist_comm]; exact le_dist_forwardOscillationTime_succ hab.le (hxo ω) hj1⟩
      have hσdef : backwardOscillationTime (x ω) a b ε (j + 1) = sSup (insert a S) := rfl
      obtain ⟨t, ht, htlt⟩ := exists_lt_of_lt_csSup (insert_nonempty a S)
        (show τ (j + 2) ω - δ < sSup (insert a S) by rw [← hσdef]; linarith)
      obtain ⟨t', ht'S, ht'lt⟩ : ∃ t' ∈ S, τ (j + 2) ω - δ < t' := by
        rcases ht with rfl | ht
        · exact ⟨τ j ω, hjS, htlt.trans_le (hτI j ω).1⟩
        · exact ⟨t, ht, htlt⟩
      obtain ⟨q, hq, hq'⟩ := exists_rat_lt_dist_sub (x := x ω) (c := ρ ω) (δ := δ) (r := ε / 4)
        (u := ρ ω - t') ⟨by linarith [ht'S.2.1], by linarith [hτmono (j + 1) ω]⟩ (hxI ω _)
        (by rw [sub_sub_cancel, dist_comm]; linarith [ht'S.2.2])
      exact ⟨q, hq, hq'⟩
    have hρopt : ∀ t, MeasurableSet[𝓕 t] {ω | ρ ω < t} := hτopt (j + 1)
    have hρm : Measurable ρ := measurable_of_measurableSet_lt _ hρopt
    have hAm : MeasurableSet A := (measurableSet_backwardRatEvent hJ hρm δ (ε / 4)).inter
      (measurableSet_backwardRatEvent hJ hρ'm δ (ε / 4))
    have hmain := measure_dist_ge_inter_le_two_mul μ hab hX hρm hρ'I hρ'opt hδ hε hτρ' hρ'τ
      hAm inter_subset_right
    have hσT := iSup_measure_inter_le_stoppingIncrementSup μ hab hX (hτI (j + 1)) hρopt
      (ε := ε) (by linarith) (A := A) inter_subset_left
    refine (measure_mono hsub).trans (hmain.trans ?_)
    calc _ ≤ 2 * (T + T) := by gcongr
      _ = 4 * T := hT4
      _ ≤ _ := le_add_self

end GapBound

/-! ### Two limit devices -/

section Limits

/-- **From nonincreasing sequences to all null sequences**: if `fₙ(δₙ) → 0` for every positive
nonincreasing `δₙ → 0` and `fₙ(0) = 0`, then `fₙ(sₙ) → 0` for every nonnegative `sₙ → 0`. Every
subsequence of `sₙ` has a further nonincreasing subsequence, which a nonincreasing step
sequence interpolates. This is how the proof of Theorem 1.14.8 (p. 90) applies conditions (ii)
and (iii), stated for `δₙ ↓ 0`, to shifts `sₙ ∈ [0, 2δₙ]` that need not be monotone. -/
theorem tendsto_apply_of_forall_antitone {f : ℕ → ℝ → ℝ≥0∞} (h0 : ∀ n, f n 0 = 0)
    (h : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => f n (δ n)) atTop (𝓝 0))
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 ≤ s n) (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => f n (s n)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, hnsφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) fun k => s (ns (φ k))
  set N : ℕ → ℕ := fun k => ns (φ (g k)) with hN
  have hNm : StrictMono N := hnsφ.comp g.strictMono
  set u : ℕ → ℝ := fun k => s (N k) with hu
  have hu0 : Tendsto u atTop (𝓝 0) := hs.comp hNm.tendsto_atTop
  rcases hg with hinc | hdec
  · exfalso
    have h01 : u 0 < u 1 := hinc 0 1 one_pos
    have hpos : 0 < u 1 := (hs0 _).trans_lt h01
    obtain ⟨k, hk⟩ := ((hu0.eventually (gt_mem_nhds hpos)).and (eventually_gt_atTop 1)).exists
    exact lt_asymm hk.1 (hinc 1 k hk.2)
  have hanti : Antitone u := fun m n hmn => by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · exact not_lt.1 (hdec m n hlt)
  by_cases hz : ∃ k, u k = 0
  · obtain ⟨k, hk⟩ := hz
    refine ⟨fun j => φ (g (j + k)), tendsto_const_nhds.congr fun j => ?_⟩
    have : u (j + k) = 0 := le_antisymm (hk ▸ hanti (Nat.le_add_left k j)) (hs0 _)
    change 0 = f (N (j + k)) (u (j + k))
    rw [this, h0]
  push Not at hz
  have hupos : ∀ k, 0 < u k := fun k => lt_of_le_of_ne (hs0 _) (hz k).symm
  set J : ℕ → ℕ := fun n => Nat.findGreatest (fun j => N j ≤ n) n with hJ
  have hJmono : Monotone J := fun n n' hnn' =>
    Nat.findGreatest_mono (fun m hm => hm.trans hnn') hnn'
  have hJN : ∀ k, J (N k) = k := fun k => by
    refine Nat.findGreatest_eq_iff.2 ⟨hNm.id_le k, fun _ => le_rfl, fun m hm _ => ?_⟩
    exact not_le.2 (hNm hm)
  have hJge : ∀ M n, N M ≤ n → M ≤ J n := fun M n hn =>
    Nat.le_findGreatest ((hNm.id_le M).trans hn) hn
  have hJt : Tendsto J atTop atTop :=
    tendsto_atTop_atTop.2 fun M => ⟨N M, fun n hn => hJge M n hn⟩
  have hlim := h (fun n => u (J n)) (fun n => hupos _) (hanti.comp_monotone hJmono)
    (hu0.comp hJt)
  refine ⟨fun k => φ (g k), (hlim.comp hNm.tendsto_atTop).congr fun k => ?_⟩
  simp only [Function.comp_apply, hJN]
  rfl

/-- **A supremum tends to zero if every choice does**: if `Fₙ(cₙ) → 0` for every choice of
`cₙ ∈ αₙ`, then `sup_{c ∈ αₙ} Fₙ(c) → 0`. -/
theorem tendsto_iSup_of_forall_choice {α : ℕ → Type*} [∀ n, Nonempty (α n)]
    (F : ∀ n, α n → ℝ≥0∞) (h : ∀ c : ∀ n, α n, Tendsto (fun n => F n (c n)) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ p, F n p) atTop (𝓝 0) := by
  classical
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_contra hcon
  rw [not_eventually] at hcon
  set c : ∀ n, α n := fun n =>
    if hn : η < ⨆ p, F n p then (lt_iSup_iff.1 hn).choose else Classical.arbitrary _ with hc
  have hc' : ∀ n, η < ⨆ p, F n p → η < F n (c n) := fun n hn => by
    simp only [hc, hn, ↓reduceDIte]; exact (lt_iSup_iff.1 hn).choose_spec
  obtain ⟨n, hn1, hn2⟩ := (hcon.and_eventually ((h c).eventually (gt_mem_nhds hη))).exists
  exact lt_asymm hn2 (hc' n (not_le.1 hn1))

end Limits

/-! ### Condition (iii) at shifted times -/

section Sequences

variable {a b : ℝ} {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → SkorokhodSpace (Icc a b) E}

omit [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Clamping a backward lag at the distance to `a` does not change the extended path. -/
theorem IccExtend_sub_min_sub {β : Type*} (hab : a ≤ b) (f : Icc a b → β) {ρ v : ℝ} :
    IccExtend hab f (ρ - min v (ρ - a)) = IccExtend hab f (ρ - v) := by
  rcases le_total v (ρ - a) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, sub_sub_cancel, IccExtend_of_le_left _ _ le_rfl,
      IccExtend_of_le_left _ _ (by linarith)]

omit [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Capping a time at `b` before a forward shift `y ≥ 0` does not change the extended path. -/
theorem IccExtend_min_add {β : Type*} (hab : a ≤ b) (f : Icc a b → β) {t y : ℝ} (hy : 0 ≤ y) :
    IccExtend hab f (min t b + y) = IccExtend hab f (t + y) := by
  rcases le_total t b with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, IccExtend_of_right_le _ _ (by linarith),
      IccExtend_of_right_le _ _ (by linarith)]

/-- **Condition (iii) at arbitrary shifts** (p. 90): let condition (iii) of Theorem 1.14.8 hold.
For finitely discrete stopping times `ρₙ`, deterministic `sₙ ∈ [0, Sₙ]` and `cₙ ≥ 0` with
`Sₙ, cₙ → 0`, and `r > 0`, the outer probability that the forward increment over
`[ρₙ, ρₙ + sₙ]` and some backward increment over `[ρₙ − v, ρₙ]`, `0 ≤ v ≤ cₙ`, both exceed `r`
tends to zero. The book writes the backward supremum through a random time `vₙ` and applies
(iii) directly; here `vₙ` is chosen measurably, and since (iii) shifts forward by a deterministic
amount at least as large as the backward lag, the event is split at the time
`Dₙ = 2Sₙ + cₙ`: either the increment over `[ρₙ, ρₙ + Dₙ]` is large, or the increment over
`[ρₙ + sₙ, ρₙ + Dₙ]` is, and then (iii) is applied at the stopping time `min(ρₙ + sₙ, b)` with
backward lag `sₙ`. Non-monotone shifts are handled by `tendsto_apply_of_forall_antitone`. -/
theorem tendsto_measure_forwardBackwardEvent (hab : a < b)
    (hX : ∀ n t, Measurable fun ω => X n ω t)
    (h3 : ∀ τ : ∀ n, Ω n → ℝ,
      (∀ n, IsFinitelyDiscreteStoppingTime (skorokhodNaturalFiltration hab.le (X n) (hX n)) a b
        (τ n)) →
      ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      ∀ v : ∀ n, Ω n → ℝ, (∀ n, Measurable (v n)) →
      (∀ n ω, 0 ≤ v n ω ∧ v n ω ≤ min (δ n) (τ n ω - a)) →
      ∀ r > 0, Tendsto (fun n => μ n {ω | r < min
        (dist (IccExtend hab.le (X n ω) (τ n ω + δ n)) (IccExtend hab.le (X n ω) (τ n ω)))
        (dist (IccExtend hab.le (X n ω) (τ n ω)) (IccExtend hab.le (X n ω) (τ n ω - v n ω)))})
        atTop (𝓝 0))
    {ρ : ∀ n, Ω n → ℝ}
    (hρ : ∀ n, IsFinitelyDiscreteStoppingTime (skorokhodNaturalFiltration hab.le (X n) (hX n)) a b
      (ρ n))
    {s S c : ℕ → ℝ} (hs : ∀ n, s n ∈ Icc 0 (S n)) (hc : ∀ n, 0 ≤ c n)
    (hS : Tendsto S atTop (𝓝 0)) (hcl : Tendsto c atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => μ n (forwardBackwardEvent (fun ω => IccExtend hab.le (X n ω)) (ρ n) (s n)
      (c n) r)) atTop (𝓝 0) := by
  set x : ∀ n, Ω n → ℝ → E := fun n ω => IccExtend hab.le (X n ω) with hx
  have hJ : ∀ n, Measurable fun p : ℝ × Ω n => x n p.2 p.1 := fun n =>
    measurable_uncurry_of_continuousWithinAt_Ici (Y := fun t ω => x n ω t) (fun t => hX n _)
      fun ω t => continuousWithinAt_Ici_IccExtend hab.le (X n ω) t
  have hrc : ∀ n ω t, ContinuousWithinAt (x n ω) (Ici t) t := fun n ω t =>
    continuousWithinAt_Ici_IccExtend hab.le (X n ω) t
  choose v hvm hvI hvspec using fun n =>
    exists_measurable_backward_lag (hJ n) (hrc n) (hρ n).measurable (hc n) r
  set D : ℕ → ℝ := fun n => 2 * S n + c n with hD
  have hS0 : ∀ n, 0 ≤ S n := fun n => (hs n).1.trans (hs n).2
  have hD0 : ∀ n, 0 ≤ D n := fun n => by simp only [hD]; linarith [hS0 n, hc n]
  have hDs0 : ∀ n, 0 ≤ D n - s n := fun n => by simp only [hD]; linarith [(hs n).2, hS0 n, hc n]
  have hDt : Tendsto D atTop (𝓝 0) := by
    have := (hS.const_mul 2).add hcl; simpa using this
  have hDst : Tendsto (fun n => D n - s n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDt hDs0
      fun n => by linarith [(hs n).1]
  -- the generic quantity of condition (iii)
  let Q : (∀ n, Ω n → ℝ) → (∀ n, Ω n → ℝ) → ℕ → ℝ → ℝ≥0∞ := fun τ w n d => μ n {ω | r / 2 < min
    (dist (x n ω (τ n ω + d)) (x n ω (τ n ω)))
    (dist (x n ω (τ n ω)) (x n ω (τ n ω - min (min (w n ω) d) (τ n ω - a))))}
  have hQ : ∀ τ w, (∀ n, IsFinitelyDiscreteStoppingTime
      (skorokhodNaturalFiltration hab.le (X n) (hX n)) a b (τ n)) → (∀ n, Measurable (w n)) →
      (∀ n ω, 0 ≤ w n ω) → ∀ d : ℕ → ℝ, (∀ n, 0 ≤ d n) → Tendsto d atTop (𝓝 0) →
      Tendsto (fun n => Q τ w n (d n)) atTop (𝓝 0) := by
    intro τ w hτ hwm hw0 d hd0 hd
    refine tendsto_apply_of_forall_antitone (f := Q τ w) (fun n => ?_) (fun δ hδ0 _ hδ => ?_)
      hd0 hd
    · have : {ω | r / 2 < min (dist (x n ω (τ n ω + 0)) (x n ω (τ n ω)))
          (dist (x n ω (τ n ω)) (x n ω (τ n ω - min (min (w n ω) 0) (τ n ω - a))))} = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun ω hω => ?_
        have h1 : min (dist (x n ω (τ n ω + 0)) (x n ω (τ n ω)))
            (dist (x n ω (τ n ω)) (x n ω (τ n ω - min (min (w n ω) 0) (τ n ω - a)))) ≤ 0 :=
          (min_le_left _ _).trans (by rw [add_zero, dist_self])
        simp only [mem_ofPred_eq] at hω
        linarith
      simp only [Q, this, measure_empty]
    · refine h3 τ hτ δ hδ0 ‹_› hδ (fun n ω => min (min (w n ω) (δ n)) (τ n ω - a))
        (fun n => ((hwm n).min measurable_const).min ((hτ n).measurable.sub_const a))
        (fun n ω => ⟨le_min (le_min (hw0 n ω) (hδ0 n).le) (by linarith [((hτ n).1 ω).1]),
          le_min ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)⟩)
        (r / 2) (by linarith)
  -- the shifted stopping time and its backward lag
  set ρh : ∀ n, Ω n → ℝ := fun n ω => min (ρ n ω + s n) b with hρh
  set vh : ∀ n, Ω n → ℝ := fun n ω => ρh n ω - ρ n ω with hvh
  have hρhst : ∀ n, IsFinitelyDiscreteStoppingTime
      (skorokhodNaturalFiltration hab.le (X n) (hX n)) a b (ρh n) := fun n =>
    (hρ n).min_add (hs n).1
  have hvh0 : ∀ n ω, 0 ≤ vh n ω := fun n ω => by
    simp only [hvh, hρh]
    exact sub_nonneg.2 (le_min (by linarith [(hs n).1]) ((hρ n).1 ω).2)
  have hvhs : ∀ n ω, vh n ω ≤ s n := fun n ω => by
    simp only [hvh, hρh]; linarith [min_le_left (ρ n ω + s n) b]
  have hvhm : ∀ n, Measurable (vh n) := fun n =>
    (((hρ n).measurable.add_const _).min measurable_const).sub (hρ n).measurable
  have hT1 := hQ ρ v hρ hvm (fun n ω => (hvI n ω).1) D hD0 hDt
  have hT2 := hQ ρh vh hρhst hvhm hvh0 (fun n => D n - s n) hDs0 hDst
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hT1.add hT2) (fun n => zero_le) fun n => ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨h1, u, hu, hu'⟩
  have hv := hvspec n ω ⟨u, hu, hu'⟩
  have hvD : min (v n ω) (D n) = v n ω :=
    min_eq_left ((hvI n ω).2.trans (by simp only [hD]; linarith [hS0 n]))
  by_cases hcase : r / 2 < dist (x n ω (ρ n ω + D n)) (x n ω (ρ n ω))
  · left
    simp only [mem_ofPred_eq]
    rw [hvD]
    refine lt_min hcase ?_
    simp only [hx]
    rw [IccExtend_sub_min_sub hab.le _]
    linarith
  · right
    have hvmin : min (min (vh n ω) (D n - s n)) (ρh n ω - a) = vh n ω := by
      rw [min_eq_left (show vh n ω ≤ D n - s n by
        linarith [hvhs n ω, (hs n).2, hc n]), min_eq_left (show vh n ω ≤ ρh n ω - a by
        simp only [hvh]; linarith [((hρ n).1 ω).1])]
    have e1 : x n ω (ρh n ω + (D n - s n)) = x n ω (ρ n ω + D n) := by
      simp only [hx, hρh]
      rw [IccExtend_min_add hab.le _ (hDs0 n)]; congr 1; ring
    have e2 : x n ω (ρh n ω) = x n ω (ρ n ω + s n) := by
      simpa [hx, hρh] using IccExtend_min_add hab.le (X n ω) (t := ρ n ω + s n) le_rfl
    have e3 : ρh n ω - vh n ω = ρ n ω := by simp only [hvh]; ring
    simp only [mem_ofPred_eq]
    rw [hvmin, e1, e2, e3]
    have h1' : r < dist (x n ω (ρ n ω + s n)) (x n ω (ρ n ω)) := h1
    have htri := dist_triangle (x n ω (ρ n ω + s n)) (x n ω (ρ n ω + D n)) (x n ω (ρ n ω))
    have hc2 := dist_comm (x n ω (ρ n ω + D n)) (x n ω (ρ n ω + s n))
    exact lt_min (by linarith [not_lt.1 hcase]) (by linarith)

end Sequences

/-! ### Theorem 1.14.8 -/

section Theorem

variable {a b : ℝ} {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → SkorokhodSpace (Icc a b) E}

/-- **The oscillation-time condition from conditions (ii) and (iii) of Theorem 1.14.8**
(pp. 89–91): if `Xₙ(a + δₙ) − Xₙ(a) → 0` in probability for every `δₙ ↓ 0` (the first half of
(ii)) and condition (iii) holds, then for every `ε > 0` and every positive `δₙ → 0`,
`supᵢ P(τ_{n,i} − σ_{n,i−1} < δₙ, τ_{n,i} < b) → 0`, for the `ε`-oscillation times of `Xₙ`.
Here `δₙ` need not be nonincreasing. -/
theorem tendsto_iSup_measure_oscillationGap [∀ n, SFinite (μ n)] (hab : a < b)
    (hX : ∀ n t, Measurable fun ω => X n ω t)
    (hstart : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (IccExtend hab.le (X n ω) (a + δ n))
        (IccExtend hab.le (X n ω) a)}) atTop (𝓝 0))
    (h3 : ∀ τ : ∀ n, Ω n → ℝ,
      (∀ n, IsFinitelyDiscreteStoppingTime (skorokhodNaturalFiltration hab.le (X n) (hX n)) a b
        (τ n)) →
      ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      ∀ v : ∀ n, Ω n → ℝ, (∀ n, Measurable (v n)) →
      (∀ n ω, 0 ≤ v n ω ∧ v n ω ≤ min (δ n) (τ n ω - a)) →
      ∀ r > 0, Tendsto (fun n => μ n {ω | r < min
        (dist (IccExtend hab.le (X n ω) (τ n ω + δ n)) (IccExtend hab.le (X n ω) (τ n ω)))
        (dist (IccExtend hab.le (X n ω) (τ n ω)) (IccExtend hab.le (X n ω) (τ n ω - v n ω)))})
        atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ i, μ n {ω |
      forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) < b ∧
      forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) -
        backwardOscillationTime (IccExtend hab.le (X n ω)) a b ε i < δ n}) atTop (𝓝 0) := by
  set Ψ : ℕ → ℝ≥0∞ := fun n => ⨆ s ∈ Icc 0 (2 * δ n), μ n {ω | ε / 4 <
    dist (IccExtend hab.le (X n ω) (a + s)) (IccExtend hab.le (X n ω) a)} with hΨ
  set T : ℕ → ℝ≥0∞ := fun n => stoppingIncrementSup (μ n)
    (skorokhodNaturalFiltration hab.le (X n) (hX n)) (fun ω => IccExtend hab.le (X n ω)) a b
    (δ n) (ε / 4) with hT
  have h2δ : Tendsto (fun n => 2 * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul 2
  -- the start of the path
  have hΨt : Tendsto Ψ atTop (𝓝 0) := by
    have : ∀ n, Nonempty (Icc (0 : ℝ) (2 * δ n)) := fun n =>
      ⟨⟨0, le_rfl, by linarith [hδ0 n]⟩⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iSup_of_forall_choice (fun n (p : Icc (0 : ℝ) (2 * δ n)) => μ n {ω | ε / 4 <
        dist (IccExtend hab.le (X n ω) (a + p)) (IccExtend hab.le (X n ω) a)}) fun c => ?_)
      (fun n => zero_le) fun n => iSup₂_le fun s hs => le_iSup_of_le
        (⟨s, hs⟩ : Icc (0 : ℝ) (2 * δ n)) le_rfl
    refine tendsto_apply_of_forall_antitone (f := fun n d => μ n {ω | ε / 4 <
        dist (IccExtend hab.le (X n ω) (a + d)) (IccExtend hab.le (X n ω) a)})
      (fun n => ?_) (fun δ' hδ'0 hδ'a hδ' => hstart (ε / 4) (by linarith) δ' hδ'0 hδ'a hδ')
      (fun n => (c n).2.1) (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2δ
        (fun n => (c n).2.1) fun n => (c n).2.2)
    have : {ω | ε / 4 < dist (IccExtend hab.le (X n ω) (a + 0))
        (IccExtend hab.le (X n ω) a)} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun ω hω => by
        have h : ε / 4 < dist (IccExtend hab.le (X n ω) (a + 0)) (IccExtend hab.le (X n ω) a) :=
          hω
        rw [add_zero, dist_self] at h
        linarith
    simp only [this, measure_empty]
  -- the stopping-time supremum
  have hTt : Tendsto T atTop (𝓝 0) := by
    have : ∀ n, Nonempty {p : (Ω n → ℝ) × ℝ // IsFinitelyDiscreteStoppingTime
        (skorokhodNaturalFiltration hab.le (X n) (hX n)) a b p.1 ∧ p.2 ∈ Icc 0 (2 * δ n)} :=
      fun n => ⟨⟨(fun _ => b, 0), isFinitelyDiscreteStoppingTime_const _ ⟨hab.le, le_rfl⟩,
        le_rfl, by linarith [hδ0 n]⟩⟩
    exact tendsto_iSup_of_forall_choice _ fun c =>
      tendsto_measure_forwardBackwardEvent hab hX h3 (ρ := fun n => (c n).1.1)
        (fun n => (c n).2.1) (s := fun n => (c n).1.2) (S := fun n => 2 * δ n) (c := δ)
        (fun n => (c n).2.2) (fun n => (hδ0 n).le) h2δ hδ (by linarith)
  have hbound : ∀ n, ⨆ i, μ n {ω |
      forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) < b ∧
      forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) -
        backwardOscillationTime (IccExtend hab.le (X n ω)) a b ε i < δ n} ≤
      2 * Ψ n + 4 * T n := fun n =>
    iSup_le fun i => measure_oscillationGap_le (μ n) hab (hX n) (hδ0 n) hε i
  have hlim : Tendsto (fun n => 2 * Ψ n + 4 * T n) atTop (𝓝 0) := by
    have := (ENNReal.Tendsto.const_mul hΨt (Or.inr (ENNReal.ofNat_ne_top (n := 2)))).add
      (ENNReal.Tendsto.const_mul hTt (Or.inr (ENNReal.ofNat_ne_top (n := 4))))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
    hbound

/-- **Theorem 1.14.8 (tightness through stopping)** (p. 88): a sequence of maps `Xₙ` into
`D[a, b]` with measurable coordinates `Xₙ(t)` is asymptotically tight for the Skorokhod topology
if
* (i) `Xₙ(t)` is asymptotically tight for every `t` in a dense subset of `[a, b]` containing
  `b`;
* (ii) `Xₙ(a + δₙ) − Xₙ(a) → 0` and `Xₙ(b − δₙ) − Xₙ(b−) → 0` in probability, for every
  `δₙ ↓ 0`;
* (iii) for every sequence of finitely discrete `Xₙ`-stopping times `τₙ` with values in
  `[a, b]`, every `δₙ ↓ 0` and all random times `vₙ` with `0 ≤ vₙ ≤ δₙ ∧ (τₙ − a)`,
  `d(Xₙ((τₙ + δₙ) ∧ b), Xₙ(τₙ)) ∧ d(Xₙ(τₙ), Xₙ(τₙ − vₙ)) → 0` in probability.

Conventions: paths are evaluated at real times through the projection onto `[a, b]`
(`IccExtend`), so `Xₙ(τₙ + δₙ)` is `Xₙ((τₙ + δₙ) ∧ b)`; "`δₙ ↓ 0`" means positive,
nonincreasing and tending to zero; convergence in probability is `P(d > ε) → 0` for every
`ε > 0`; an `Xₙ`-stopping time is a stopping time for the natural filtration
`skorokhodNaturalFiltration` of `t ↦ Xₙ(t)`, and "finitely discrete" means finitely many
values (`IsFinitelyDiscreteStoppingTime`); random times are measurable.

Deviations from the book, all generalizations:
* `[a, b]` with values in a complete separable metric space `E` (the book: `[0, 1]`, `ℝ`);
* the `Xₙ` need only have measurable coordinates (the book: Borel measurable maps, see
  `asymptoticallyTight_skorokhodSpace_of_stoppingTimes'`), the measures need only be s-finite
  (the book: probability measures), and the probabilities in (i) and in the conclusion are
  outer probabilities as in `AsymptoticallyTight`;
* in (iii) the stopping times are exact stopping times of the natural filtration (the book also
  allows `{τ ≤ t}` to differ from an event of the filtration by a null set), which makes (iii)
  a weaker hypothesis.
The proof follows the book: the criterion stated on p. 88
(`asymptoticallyTight_skorokhodSpace_of_oscillationTimes`), whose oscillation-time condition is
derived from the first half of (ii) and (iii) in `tendsto_iSup_measure_oscillationGap`, through
Lemma 1.14.9, the discretization of the optional times `τ_{n,i}` and `τ_{n,i−1} + Δ_{n,i}`, and a
measurable choice of the backward lag. -/
theorem asymptoticallyTight_skorokhodSpace_of_stoppingTimes [CompleteSpace E]
    [∀ n, SFinite (μ n)] (hab : a < b) (hX : ∀ n t, Measurable fun ω => X n ω t)
    {S : Set (Icc a b)} (hS : Dense S) (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S)
    (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
    (hstart : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (IccExtend hab.le (X n ω) (a + δ n))
        (IccExtend hab.le (X n ω) a)}) atTop (𝓝 0))
    (hend : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (projIcc a b hab.le (b - δ n)))
        (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩)}) atTop (𝓝 0))
    (h3 : ∀ τ : ∀ n, Ω n → ℝ,
      (∀ n, IsFinitelyDiscreteStoppingTime (skorokhodNaturalFiltration hab.le (X n) (hX n)) a b
        (τ n)) →
      ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      ∀ v : ∀ n, Ω n → ℝ, (∀ n, Measurable (v n)) →
      (∀ n ω, 0 ≤ v n ω ∧ v n ω ≤ min (δ n) (τ n ω - a)) →
      ∀ r > 0, Tendsto (fun n => μ n {ω | r < min
        (dist (IccExtend hab.le (X n ω) (τ n ω + δ n)) (IccExtend hab.le (X n ω) (τ n ω)))
        (dist (IccExtend hab.le (X n ω) (τ n ω)) (IccExtend hab.le (X n ω) (τ n ω - v n ω)))})
        atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodSpace_of_oscillationTimes hab hS hbS hmarg hend
    fun _ hε _ hδ0 _ hδ => tendsto_iSup_measure_oscillationGap hab hX hstart h3 hε hδ0 hδ

omit [SecondCountableTopology E] in
/-- The coordinates of a Borel measurable map into `D[a, b]` are measurable (Lemma 1.14.1). -/
theorem measurable_apply_of_measurable_skorokhodSpace
    [MeasurableSpace (SkorokhodSpace (Icc a b) E)] [BorelSpace (SkorokhodSpace (Icc a b) E)]
    {Ω' : Type*} [MeasurableSpace Ω'] {Y : Ω' → SkorokhodSpace (Icc a b) E} (hY : Measurable Y)
    (t : Icc a b) : Measurable fun ω => Y ω t :=
  ((measurable_skorokhodSpace_apply t).mono BorelSpace.measurable_eq.ge le_rfl).comp hY

/-- **Theorem 1.14.8 for Borel measurable maps** (p. 88), the book's form: the maps `Xₙ` are
Borel measurable for the Skorokhod topology (their coordinates are then measurable by
Lemma 1.14.1), the other hypotheses as in
`asymptoticallyTight_skorokhodSpace_of_stoppingTimes`. -/
theorem asymptoticallyTight_skorokhodSpace_of_stoppingTimes' [CompleteSpace E]
    [MeasurableSpace (SkorokhodSpace (Icc a b) E)] [BorelSpace (SkorokhodSpace (Icc a b) E)]
    [∀ n, SFinite (μ n)] (hab : a < b) (hXm : ∀ n, Measurable (X n))
    {S : Set (Icc a b)} (hS : Dense S) (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S)
    (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
    (hstart : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (IccExtend hab.le (X n ω) (a + δ n))
        (IccExtend hab.le (X n ω) a)}) atTop (𝓝 0))
    (hend : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (projIcc a b hab.le (b - δ n)))
        (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩)}) atTop (𝓝 0))
    (h3 : ∀ τ : ∀ n, Ω n → ℝ,
      (∀ n, IsFinitelyDiscreteStoppingTime (skorokhodNaturalFiltration hab.le (X n)
        (measurable_apply_of_measurable_skorokhodSpace (hXm n))) a b (τ n)) →
      ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      ∀ v : ∀ n, Ω n → ℝ, (∀ n, Measurable (v n)) →
      (∀ n ω, 0 ≤ v n ω ∧ v n ω ≤ min (δ n) (τ n ω - a)) →
      ∀ r > 0, Tendsto (fun n => μ n {ω | r < min
        (dist (IccExtend hab.le (X n ω) (τ n ω + δ n)) (IccExtend hab.le (X n ω) (τ n ω)))
        (dist (IccExtend hab.le (X n ω) (τ n ω)) (IccExtend hab.le (X n ω) (τ n ω - v n ω)))})
        atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodSpace_of_stoppingTimes hab
    (fun n => measurable_apply_of_measurable_skorokhodSpace (hXm n)) hS hbS hmarg hstart hend h3

end Theorem

/-! ### Non-vacuity -/

section NonVacuity

variable {a b : ℝ} {E : Type*} [PseudoMetricSpace E]

/-- **Every cadlag path satisfies the increment condition of (iii) uniformly**: for a cadlag
`z` on `[a, b]` and `r > 0` there is `η > 0` such that
`min(d(z(t + d), z(t)), d(z(t), z(t − v))) ≤ r` for all `t ∈ [a, b]`, `0 ≤ v ≤ d ≤ η`. The
proof cuts `[a, b]` at the `r/2`-oscillation times `τᵢ`, whose consecutive gaps before `b` are
positive and finitely many: an interval `[t − v, t + d]` of length at most `2η` cannot meet two
of them on both sides of `t`. -/
theorem exists_pos_forall_min_dist_le (hab : a < b) {z : Icc a b → E} (hz : IsCadlag z)
    {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ t ∈ Icc a b, ∀ d ∈ Icc 0 η, ∀ v ∈ Icc 0 d,
      min (dist (IccExtend hab.le z (t + d)) (IccExtend hab.le z t))
        (dist (IccExtend hab.le z t) (IccExtend hab.le z (t - v))) ≤ r := by
  classical
  set x := IccExtend hab.le z with hxdef
  have hε : 0 < r / 2 := by linarith
  set τ := forwardOscillationTime x a b (r / 2) with hτ
  have hx : ∀ t ∈ Ico a b, ContinuousWithinAt x (Ioi t) t := fun t _ =>
    continuousWithinAt_Ioi_IccExtend hab.le hz.isRightContinuous t
  have hxl : ∀ t ∈ Ioc a b, ∃ L, Tendsto x (𝓝[<] t) (𝓝 L) := fun t ht =>
    ⟨_, IsCadlag.tendsto_IccExtend_nhdsLT hab.le hz ht⟩
  have hexK : ∃ i, τ (i + 1) = b := exists_forwardOscillationTime_succ_eq hab hx hxl hε
  set K := Nat.find hexK with hK
  have hKb : τ (K + 1) = b := Nat.find_spec hexK
  have hlt : ∀ i < K, τ (i + 1) < b := fun i hi =>
    lt_of_le_of_ne (forwardOscillationTime_mem_Icc hab.le _).2 (Nat.find_min hexK hi)
  have hτKb : τ K < b := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0]; exact hab
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hk]; exact hlt k (by omega)
  have hgap : ∀ i ∈ Finset.range (K + 1), 0 < τ (i + 1) - τ i := fun i hi => by
    rw [Finset.mem_range] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact sub_pos.2 (forwardOscillationTime_lt_succ hab.le hx hε (hlt i hi))
    · rw [hKb]; exact sub_pos.2 hτKb
  obtain ⟨i0, hi0, hmin⟩ := (Finset.range (K + 1)).exists_min_image (fun i => τ (i + 1) - τ i)
    ⟨0, Finset.mem_range.2 (Nat.succ_pos K)⟩
  refine ⟨(τ (i0 + 1) - τ i0) / 2, by linarith [hgap i0 hi0], fun t ht d hd v hv => ?_⟩
  rcases eq_or_lt_of_le ht.2 with htb | htb
  · refine (min_le_left _ _).trans ?_
    rw [htb, hxdef, IccExtend_of_right_le _ _ (by linarith [hd.1] : b ≤ b + d),
      IccExtend_of_right_le _ _ (le_refl b), dist_self]
    exact hr.le
  -- the oscillation interval `[τᵢ, τᵢ₊₁)` containing `t`
  set i := Nat.findGreatest (fun j => τ j ≤ t) K with hi
  have hiK : i ≤ K := Nat.findGreatest_le K
  have hτi : τ i ≤ t := Nat.findGreatest_spec (P := fun j => τ j ≤ t) (Nat.zero_le K) ht.1
  have hτi1 : t < τ (i + 1) := by
    by_contra hcon
    rcases Nat.lt_or_ge i K with hlt' | hge
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self i) (by omega) (not_lt.1 hcon)
    · have : i = K := le_antisymm hiK hge
      rw [this, hKb] at hcon
      exact hcon htb
  have hwidth : 2 * ((τ (i0 + 1) - τ i0) / 2) ≤ τ (i + 1) - τ i := by
    have := hmin i (Finset.mem_range.2 (Nat.lt_succ_of_le hiK)); linarith
  have hin : ∀ u, τ i ≤ u → u < τ (i + 1) → dist (x u) (x (τ i)) ≤ r / 2 := fun u h1 h2 =>
    dist_forwardOscillationTime_le hab.le h1 h2
  by_cases hcase : t + d < τ (i + 1)
  · refine (min_le_left _ _).trans ?_
    have h1 := hin (t + d) (by linarith [hd.1]) hcase
    have h2 := hin t hτi hτi1
    have := dist_triangle_right (x (t + d)) (x t) (x (τ i))
    linarith
  · refine (min_le_right _ _).trans ?_
    have h1 := hin t hτi hτi1
    have h2 := hin (t - v) (by linarith [hv.2, hd.2, not_lt.1 hcase]) (by linarith [hv.1])
    have := dist_triangle_right (x t) (x (t - v)) (x (τ i))
    linarith

end NonVacuity

section NonVacuityExample

variable {a b : ℝ} {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)}

/-- **Non-vacuity of Theorem 1.14.8** (`asymptoticallyTight_skorokhodSpace_of_stoppingTimes`):
a constant sequence `Xₙ = z` of an arbitrary cadlag path `z` (jumps allowed) satisfies all its
hypotheses, with the dense set `[a, b]`; condition (iii) holds by
`exists_pos_forall_min_dist_le`. -/
example [CompleteSpace E] [∀ n, SFinite (μ n)] (hab : a < b)
    (z : SkorokhodSpace (Icc a b) E) : AsymptoticallyTight μ (fun _ _ => z) atTop := by
  refine asymptoticallyTight_skorokhodSpace_of_stoppingTimes (X := fun _ _ => z) hab
    (fun _ _ => measurable_const) dense_univ (mem_univ _) (fun t _ => ?_)
    (fun ε hε δ hδ0 _ hδ => ?_) (fun ε hε δ hδ0 _ hδ => ?_)
    (fun τ hτ δ hδ0 _ hδ v _ hv r hr => ?_)
  · intro ε _
    refine ⟨{z t}, isCompact_singleton, fun r hr => ?_⟩
    have : ∀ n, {ω : Ω n | z t ∉ Metric.thickening r {z t}} = ∅ := fun n =>
      eq_empty_iff_forall_notMem.2 fun ω hω =>
        hω (Metric.self_subset_thickening hr _ (mem_singleton _))
    simp only [this, measure_empty, limsup_const]
    exact zero_le
  · have hlim : Tendsto (fun n => IccExtend hab.le z (a + δ n)) atTop
        (𝓝 (IccExtend hab.le z a)) :=
      (continuousWithinAt_Ici_IccExtend hab.le z a).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_const_nhds (x := a)).add hδ,
          Eventually.of_forall fun n => by simp [(hδ0 n).le]⟩)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ hε)] with n hn
    have : {ω : Ω n | ε < dist (IccExtend hab.le z (a + δ n)) (IccExtend hab.le z a)} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun ω hω => lt_asymm hn hω
    rw [this, measure_empty]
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
  · obtain ⟨η, hη, hmin⟩ := exists_pos_forall_min_dist_le hab z.isCadlag hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hδ.eventually (ge_mem_nhds hη)] with n hn
    have : {ω : Ω n | r < min (dist (IccExtend hab.le z (τ n ω + δ n)) (IccExtend hab.le z (τ n ω)))
        (dist (IccExtend hab.le z (τ n ω)) (IccExtend hab.le z (τ n ω - v n ω)))} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun ω hω => by
        have := hmin (τ n ω) ((hτ n).1 ω) (δ n) ⟨(hδ0 n).le, hn⟩ (v n ω)
          ⟨(hv n ω).1, (hv n ω).2.trans (min_le_left _ _)⟩
        exact absurd hω (not_lt.2 this)
    rw [this, measure_empty]

end NonVacuityExample

/-! ### A random non-vacuity example -/

section RandomJump

/-- The extended jump function `1{c ≤ ·}` on `[0, 1]`, for `0 < c ≤ 1`. -/
theorem IccExtend_unitJump {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (s : ℝ) :
    IccExtend zero_le_one (unitJump c) s = if c ≤ s then 1 else 0 := by
  have hiff : c ≤ max 0 (min 1 s) ↔ c ≤ s := by
    constructor
    · intro h
      rcases le_total s 0 with hs | hs
      · rw [min_eq_right (hs.trans zero_le_one), max_eq_left hs] at h; linarith
      · rw [max_eq_right (le_min zero_le_one hs)] at h; exact h.trans (min_le_right _ _)
    · intro h
      exact le_max_of_le_right (le_min hc1 h)
  simp only [IccExtend, Function.comp_apply, unitJump, projIcc, indicator_apply, mem_ofPred_eq]
  by_cases h : c ≤ s
  · simp only [hiff.2 h, h, ↓reduceIte]
  · simp only [mt hiff.1 h, h, ↓reduceIte]

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **A random non-vacuity example for Theorem 1.14.8**
(`asymptoticallyTight_skorokhodSpace_of_stoppingTimes`): single jumps
`Xₙ = 1{Uₙ ≤ ·}` on `[0, 1]` at measurable random times `Uₙ ∈ [1/3, 2/3]` satisfy all its
hypotheses: the marginals take values in `{0, 1}`; condition (ii) holds once `δₙ < 1/3`; and
condition (iii) holds pathwise, since a single jump cannot lie both in `(τ, τ + δ]` and in
`(τ − v, τ]`, so the minimum of the two increments is `0`. -/
example [∀ n, SFinite (μ n)] {U : ∀ n, Ω n → ℝ} (hU : ∀ n, Measurable (U n))
    (hUI : ∀ n ω, U n ω ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    AsymptoticallyTight μ (fun n ω => (SkorokhodSpace.mk (unitJump (U n ω))
      (isCadlag_unitJump (U n ω)) : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ)) atTop := by
  have h0 : ∀ n ω, 0 < U n ω := fun n ω => by linarith [(hUI n ω).1]
  have h1 : ∀ n ω, U n ω ≤ 1 := fun n ω => by linarith [(hUI n ω).2]
  have hx : ∀ n ω s, IccExtend zero_le_one (unitJump (U n ω)) s =
      if U n ω ≤ s then 1 else 0 := fun n ω s => IccExtend_unitJump (h0 n ω) (h1 n ω) s
  have hev : ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) → ∀ᶠ n in atTop, δ n < 1 / 3 := fun δ hδ =>
    hδ.eventually (gt_mem_nhds (by norm_num))
  refine asymptoticallyTight_skorokhodSpace_of_stoppingTimes (a := 0) (b := 1)
    (X := fun n ω => SkorokhodSpace.mk (unitJump (U n ω)) (isCadlag_unitJump (U n ω)))
    zero_lt_one (fun n t => ?_) dense_univ (mem_univ _) (fun t _ => ?_)
    (fun ε hε δ hδ0 _ hδ => ?_) (fun ε hε δ hδ0 _ hδ => ?_)
    (fun τ hτ δ hδ0 _ hδ v _ hv r hr => ?_)
  · change Measurable fun ω => unitJump (U n ω) t
    simp only [unitJump, indicator_apply, mem_ofPred_eq]
    exact Measurable.ite (measurableSet_le (hU n) measurable_const) measurable_const
      measurable_const
  · intro ε _
    refine ⟨{0, 1}, (finite_singleton 1).insert 0 |>.isCompact, fun r hr => ?_⟩
    have : ∀ n, {ω : Ω n | (SkorokhodSpace.mk (unitJump (U n ω)) (isCadlag_unitJump (U n ω)) :
        SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) t ∉ Metric.thickening r ({0, 1} : Set ℝ)} = ∅ :=
      fun n => eq_empty_iff_forall_notMem.2 fun ω hω => hω (Metric.self_subset_thickening hr _
        (by
          change unitJump (U n ω) t ∈ ({0, 1} : Set ℝ)
          simp only [unitJump, indicator_apply, mem_ofPred_eq]
          split_ifs <;> simp))
    simp only [this, measure_empty, limsup_const]
    exact zero_le
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev δ hδ] with n hn
    have : {ω : Ω n | ε < dist (IccExtend zero_le_one (unitJump (U n ω)) (0 + δ n))
        (IccExtend zero_le_one (unitJump (U n ω)) 0)} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun ω hω => by
        have h : ε < dist (IccExtend zero_le_one (unitJump (U n ω)) (0 + δ n))
          (IccExtend zero_le_one (unitJump (U n ω)) 0) := hω
        rw [hx, hx] at h
        simp only [show ¬ U n ω ≤ 0 + δ n by linarith [(hUI n ω).1],
          show ¬ U n ω ≤ 0 by linarith [h0 n ω], ↓reduceIte, dist_self] at h
        linarith
    exact (congrArg (μ n) this).trans measure_empty |>.symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev δ hδ] with n hn
    have : {ω : Ω n | ε < dist (unitJump (U n ω) (projIcc 0 1 zero_le_one (1 - δ n)))
        (leftLim (unitJump (U n ω)) ⟨1, right_mem_Icc.2 zero_le_one⟩)} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun ω hω => by
        have hL : leftLim (unitJump (U n ω)) ⟨1, right_mem_Icc.2 zero_le_one⟩ = 1 := by
          have ht := IsCadlag.tendsto_IccExtend_nhdsLT zero_le_one (isCadlag_unitJump (U n ω))
            (t := 1) ⟨zero_lt_one, le_rfl⟩
          have hc : Tendsto (IccExtend zero_le_one (unitJump (U n ω))) (𝓝[<] (1 : ℝ))
              (𝓝 1) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [Ioo_mem_nhdsLT (show (2 / 3 : ℝ) < 1 by norm_num)] with s hs
            rw [hx]
            simp only [show U n ω ≤ s by linarith [(hUI n ω).2, hs.1], ↓reduceIte]
          exact tendsto_nhds_unique ht hc
        have h : ε < dist (IccExtend zero_le_one (unitJump (U n ω)) (1 - δ n))
          (leftLim (unitJump (U n ω)) ⟨1, right_mem_Icc.2 zero_le_one⟩) := hω
        rw [hL, hx] at h
        simp only [show U n ω ≤ 1 - δ n by linarith [(hUI n ω).2], ↓reduceIte, dist_self] at h
        linarith
    exact (congrArg (μ n) this).trans measure_empty |>.symm
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have : {ω : Ω n | r < min
        (dist (IccExtend zero_le_one (unitJump (U n ω)) (τ n ω + δ n))
          (IccExtend zero_le_one (unitJump (U n ω)) (τ n ω)))
        (dist (IccExtend zero_le_one (unitJump (U n ω)) (τ n ω))
          (IccExtend zero_le_one (unitJump (U n ω)) (τ n ω - v n ω)))} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun ω hω => by
        have h : r < min
          (dist (IccExtend zero_le_one (unitJump (U n ω)) (τ n ω + δ n))
            (IccExtend zero_le_one (unitJump (U n ω)) (τ n ω)))
          (dist (IccExtend zero_le_one (unitJump (U n ω)) (τ n ω))
            (IccExtend zero_le_one (unitJump (U n ω)) (τ n ω - v n ω))) := hω
        have hv0 := (hv n ω).1
        rw [hx, hx, hx] at h
        have hδ0' := (hδ0 n).le
        split_ifs at h with ha hb hc' <;>
          first
          | (exfalso; linarith)
          | (norm_num [Real.dist_eq] at h; linarith)
    exact ((congrArg (μ n) this).trans measure_empty).symm

end RandomJump

end EmpiricalProcess
