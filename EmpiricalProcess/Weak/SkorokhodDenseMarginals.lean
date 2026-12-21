/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodWeakConvergence

/-!
# Theorem 1.14.2 for an arbitrary dense marginal set

van der Vaart and Wellner (2023), §1.14.1, Theorem 1.14.2 (p. 84): a net of arbitrary maps in
`D[a, b]` converges weakly if it is asymptotically tight and its marginals converge on a dense
set of times containing the right endpoint.

## Main declarations

* `WeakConv.tendsto_marginal_limits`: the identification of the marginals of a limit point. If
  `Xα ⇝ ν` along a filter and the marginals `(Xα(s₁), …, Xα(s_k))` converge to `P_s`, then
  `P_{sⁿ} → ν ∘ (π_{t₁}, …, π_{t_k})⁻¹` weakly whenever `sⁿ_j ↓ t_j` strictly (or
  `sⁿ_j = t_j = b`). No continuity of `ν` at the times `t_j` is needed.
* `eq_of_weakConv_of_marginals_dense`: two weak limit points along filters finer than `l` of a
  net whose marginals converge along `l` on a dense set `S ∋ b` are equal; tightness is not
  needed.
* `exists_weakConv_skorokhodSpace_of_marginals_dense`,
  `weakConv_skorokhodSpace_iff_dense`: **Theorem 1.14.2** (p. 84) with an arbitrary dense
  marginal set containing `b`, the book's form.
* `tendsto_of_forall_isOpen_limsup_le_closure`: a portmanteau-type criterion for weak
  convergence of probability measures on a pseudometric space: `limsup Pₙ(O) ≤ Q(closure O)` for
  every open `O`.
* Non-vacuity: the jumps `1{1/2 + 1/(n + 8) ≤ ·}` in `D[0, 1]` converge weakly to the jump at
  `1/2` by the theorem with the marginal set of rational times other than `1/2`, which is
  countable and dense, so outside the countable-complement form of the theorem. At `t = 1/2`
  the marginals of the net converge to `δ₀`, the marginal of the limit is `δ₁`, and the marginal
  limits at times decreasing to `1/2` converge to `δ₁`.

## Conventions and deviations

* The time set is `[a, b]` with `a < b` (the book: `[0, 1]`), the values lie in a separable
  metric space (the book: `ℝ`), complete for the "only if" direction of the equivalence.
* The book's proof says that limit points are determined by the marginal limits on `S`. This
  needs an argument the book does not give when the limit points have fixed jumps at points of
  `S`: the marginal limit `P_s` at such a time need not be the marginal of a limit point. Here
  the marginal of a limit point `ν` at any tuple `t` is identified as the weak limit of the
  marginal limits `P_{sⁿ}`, `sⁿ ∈ S`, `sⁿ ↓ t`: every `P_s` is carried, in the sense of the
  portmanteau theorem, by the closure of `{z : z(s) ∈ O}`, and a function in the closure is,
  up to a time change moving `s` by little, close to `O` at times just right of `t`.
* Asymptotic measurability, which Prohorov's theorem needs, is derived from the marginals
  (`asymptoticallyMeasurable_skorokhodSpace_of_marginals`), as for the countable-complement
  version.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory
open scoped ENNReal

/-! ### A portmanteau criterion through closures of open sets -/

section Criterion

/-- **A portmanteau criterion**: probability measures `Pₙ` on a pseudometric space converge
weakly to `Q` if `limsup Pₙ(O) ≤ Q(closure O)` for every open `O`. Applied to the open
thickenings `F^r` of a closed set `F`, the hypothesis gives `limsup Pₙ(F) ≤ Q(closure F^r)`,
which decreases to `Q(F)` as `r ↓ 0`. -/
theorem tendsto_of_forall_isOpen_limsup_le_closure {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {P : ℕ → ProbabilityMeasure Y}
    {Q : ProbabilityMeasure Y}
    (h : ∀ O : Set Y, IsOpen O →
      limsup (fun n => (P n : Measure Y) O) atTop ≤ (Q : Measure Y) (closure O)) :
    Tendsto P atTop (𝓝 Q) := by
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
  have hlim := tendsto_measure_cthickening_of_isClosed (μ := (Q : Measure Y))
    ⟨1, one_pos, measure_ne_top _ _⟩ hF
  refine ge_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  calc limsup (fun n => (P n : Measure Y) F) atTop
      ≤ limsup (fun n => (P n : Measure Y) (thickening r F)) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n =>
          measure_mono (self_subset_thickening hr F))
    _ ≤ (Q : Measure Y) (closure (thickening r F)) := h _ isOpen_thickening
    _ ≤ _ := measure_mono (closure_thickening_subset_cthickening r F)

end Criterion

/-! ### Values near a closure of a cylinder set -/

section Geometry

variable {a b : ℝ} {E : Type*} [MetricSpace E]

/-- A function within `r` of `z` in the Skorokhod distance is, after a time change that moves
every time by less than `r`, uniformly within `r` of `z`. -/
theorem exists_orderIso_skorokhodSpace_dist_lt_of_dist_lt {z w : SkorokhodSpace (Icc a b) E}
    {r : ℝ} (h : dist w z < r) :
    ∃ φ : Icc a b ≃o Icc a b, (∀ t, dist (φ t) t < r) ∧ ∀ t, dist (w (φ t)) (z t) < r := by
  rw [← edist_lt_ofReal, SkorokhodSpace.edist_eq] at h
  obtain ⟨φ, hφ, hfit⟩ := exists_of_skorokhodEDist_lt h
  refine ⟨φ, fun t => ?_, fun t => ?_⟩
  · rw [← edist_lt_ofReal]
    exact (le_iSup (fun s => edist (φ s) s) t).trans_lt hφ
  · rw [← edist_lt_ofReal]
    exact hfit t

/-- A function in the closure of the cylinder set `{z : (z(s₁), …, z(s_k)) ∈ O}` takes values
within `r` of `O` at the times `φ(s₁), …, φ(s_k)`, for a time change `φ` that moves every time by
less than `r`. -/
theorem exists_orderIso_skorokhodSpace_mem_thickening_of_mem_closure {k : ℕ}
    {s : Fin k → Icc a b} {O : Set (Fin k → E)} {w : SkorokhodSpace (Icc a b) E}
    (hw : w ∈ closure {z : SkorokhodSpace (Icc a b) E | (fun j => z (s j)) ∈ O}) {r : ℝ}
    (hr : 0 < r) :
    ∃ φ : Icc a b ≃o Icc a b, (∀ t, dist (φ t) t < r) ∧
      (fun j => w (φ (s j))) ∈ thickening r O := by
  obtain ⟨z, hz, hwz⟩ := Metric.mem_closure_iff.1 hw r hr
  obtain ⟨φ, hφ, hfit⟩ := exists_orderIso_skorokhodSpace_dist_lt_of_dist_lt hwz
  exact ⟨φ, hφ, mem_thickening_iff.2 ⟨_, hz, (dist_pi_lt_iff hr).2 fun j => hfit (s j)⟩⟩

/-- **Closures of cylinder sets at times decreasing to `t`**: if `sⁿ_j → t_j` with
`sⁿ_j > t_j`, or `sⁿ_j = t_j = b`, then for every finite Borel measure `ν` on `D[a, b]` and
every `O`,
`limsup_n ν(closure {z : (z(sⁿ₁), …, z(sⁿ_k)) ∈ O}) ≤ ν{z : (z(t₁), …, z(t_k)) ∈ closure O}`.
A function in infinitely many of the closures is close to `O` at times `φₙ(sⁿ_j) > t_j`
tending to `t_j`, by `exists_orderIso_skorokhodSpace_mem_thickening_of_mem_closure`, and
right-continuity gives the claim. Time changes fix `b`. -/
theorem skorokhodSpace_limsup_measure_closure_cylinder_le {k : ℕ}
    [MeasurableSpace (SkorokhodSpace (Icc a b) E)]
    [OpensMeasurableSpace (SkorokhodSpace (Icc a b) E)]
    (ν : Measure (SkorokhodSpace (Icc a b) E)) [IsFiniteMeasure ν]
    {t : Fin k → Icc a b} {s : ℕ → Fin k → Icc a b}
    (hlim : ∀ j, Tendsto (fun n => s n j) atTop (𝓝 (t j)))
    (hlt : ∀ n j, t j < s n j ∨ (s n j = t j ∧ (t j : ℝ) = b)) (O : Set (Fin k → E)) :
    limsup (fun n => ν (closure {z : SkorokhodSpace (Icc a b) E | (fun j => z (s n j)) ∈ O}))
      atTop ≤ ν {z | (fun j => z (t j)) ∈ closure O} := by
  set A : ℕ → Set (SkorokhodSpace (Icc a b) E) :=
    fun n => closure {z | (fun j => z (s n j)) ∈ O} with hA
  set B : ℕ → Set (SkorokhodSpace (Icc a b) E) := fun n => ⋃ m ≥ n, A m with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => isClosed_closure.measurableSet
  have hBanti : Antitone B := fun n n' hnn' =>
    iUnion₂_mono' fun m hm => ⟨m, hnn'.trans hm, subset_rfl⟩
  have hlimB := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hBm n).nullMeasurableSet)
    hBanti ⟨0, measure_ne_top _ _⟩
  have hsub : (⋂ n, B n) ⊆ {z | (fun j => z (t j)) ∈ closure O} := by
    intro w hw
    rw [mem_iInter] at hw
    have hfreq : ∃ᶠ n in atTop, w ∈ A n := frequently_atTop.2 fun n => by
      obtain ⟨m, hm, hwm⟩ := mem_iUnion₂.1 (hw n)
      exact ⟨m, hm, hwm⟩
    show (fun j => w (t j)) ∈ closure O
    rw [Metric.mem_closure_iff]
    intro ε hε
    -- a common radius of right-continuity at the times `t j`
    have hrc : ∀ j, ∃ η > 0, ∀ u : Icc a b, dist u (t j) < η → t j < u →
        dist (w u) (w (t j)) < ε / 2 := fun j => by
      have h := Metric.tendsto_nhds.1 (w.isCadlag.isRightContinuous (t j)) (ε / 2) (half_pos hε)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
      obtain ⟨η, hη, hηw⟩ := h
      exact ⟨η, hη, fun u hu htu => hηw hu htu⟩
    choose η hη hηw using hrc
    obtain ⟨η₀, hη₀j, hη₀⟩ : ∃ η₀ : ℝ, (∀ j, η₀ < η j) ∧ 0 < η₀ :=
      ((eventually_all.2 fun j => (eventually_lt_nhds (hη j)).filter_mono
        nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    have hev : ∀ᶠ n in atTop, ∀ j, dist (s n j) (t j) < η₀ / 2 :=
      eventually_all.2 fun j => Metric.tendsto_nhds.1 (hlim j) _ (half_pos hη₀)
    obtain ⟨n, hwn, hn⟩ := (hfreq.and_eventually hev).exists
    -- a radius below the gaps `s n j - t j`
    obtain ⟨r, ⟨hrη, hrε, hrs⟩, hr⟩ : ∃ r : ℝ, (r < η₀ / 2 ∧ r < ε / 2 ∧
        ∀ j, t j < s n j → r < (s n j : ℝ) - t j) ∧ 0 < r := by
      refine (Eventually.and ?_ self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
      refine ((eventually_lt_nhds (half_pos hη₀)).and ((eventually_lt_nhds (half_pos hε)).and
        (eventually_all.2 fun j => ?_))).filter_mono nhdsWithin_le_nhds
      by_cases hj : t j < s n j
      · exact (eventually_lt_nhds (sub_pos.2 (Subtype.coe_lt_coe.2 hj))).mono
          fun r hr _ => hr
      · exact Eventually.of_forall fun r h => absurd h hj
    obtain ⟨φ, hφ, hφO⟩ := exists_orderIso_skorokhodSpace_mem_thickening_of_mem_closure hwn hr
    obtain ⟨y, hyO, hxy⟩ := mem_thickening_iff.1 hφO
    have hclose : ∀ j, dist (w (t j)) (w (φ (s n j))) < ε / 2 := by
      intro j
      rcases hlt n j with hj | ⟨hj, hjb⟩
      · have h1 := hφ (s n j)
        have h2 := hn j
        have h3 := hrs j hj
        rw [Subtype.dist_eq, Real.dist_eq] at h1 h2
        have hu : t j < φ (s n j) := by
          rw [← Subtype.coe_lt_coe]
          rw [abs_lt] at h1
          linarith
        have hdu : dist (φ (s n j)) (t j) < η j := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
          rw [abs_lt] at h1 h2
          constructor <;> linarith [hη₀j j]
        rw [dist_comm]
        exact hηw j _ hdu hu
      · have hmax : ∀ u : Icc a b, u ≤ t j := fun u =>
          Subtype.coe_le_coe.1 (by rw [hjb]; exact u.2.2)
        have hfix : φ (t j) = t j := le_antisymm (hmax _) (by
          have := hmax (φ.symm (t j))
          rwa [← φ.le_iff_le, φ.apply_symm_apply] at this)
        rw [hj, hfix, dist_self]
        exact half_pos hε
    refine ⟨y, hyO, ?_⟩
    calc dist (fun j => w (t j)) y
        ≤ dist (fun j => w (t j)) (fun j => w (φ (s n j))) + dist (fun j => w (φ (s n j))) y :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add ((dist_pi_lt_iff (half_pos hε)).2 hclose)
          (hxy.trans hrε)
      _ = ε := add_halves ε
  calc limsup (fun n => ν (A n)) atTop ≤ limsup (fun n => ν (B n)) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n => measure_mono
          (subset_iUnion₂ (s := fun m (_ : m ≥ n) => A m) n le_rfl))
    _ = ν (⋂ n, B n) := hlimB.limsup_eq
    _ ≤ _ := measure_mono hsub

end Geometry

/-! ### The marginals of limit points -/

section Identification

variable {a b : ℝ} {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (SkorokhodSpace (Icc a b) E)] [BorelSpace (SkorokhodSpace (Icc a b) E)]
  {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)]

/-- The finite-dimensional projection `z ↦ (z(t₁), …, z(t_k))` of `D[a, b]` is Borel
measurable. -/
theorem measurable_skorokhodSpace_apply_fin {k : ℕ} (t : Fin k → Icc a b) :
    Measurable fun (z : SkorokhodSpace (Icc a b) E) (j : Fin k) => z (t j) :=
  Measurable.of_eval fun j =>
    (measurable_skorokhodSpace_apply (E := E) (t j)).mono BorelSpace.measurable_eq.ge le_rfl

/-- Points of a dense set `S ∋ b` approach every tuple of times from the right: for
`t₁, …, t_k ∈ [a, b]` there are `sⁿ_j ∈ S` with `sⁿ_j → t_j`, and `sⁿ_j > t_j` unless
`t_j = b`, in which case `sⁿ_j = b`. -/
theorem exists_seq_fin_mem_dense_Icc (hab : a < b) {S : Set (Icc a b)} (hS : Dense S)
    (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S) {k : ℕ} (t : Fin k → Icc a b) :
    ∃ s : ℕ → Fin k → Icc a b, (∀ n j, s n j ∈ S) ∧
      (∀ j, Tendsto (fun n => s n j) atTop (𝓝 (t j))) ∧
      ∀ n j, t j < s n j ∨ (s n j = t j ∧ (t j : ℝ) = b) := by
  have h1 : ∀ j, ∃ u : ℕ → Icc a b, (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 (t j)) ∧
      ∀ n, t j < u n ∨ (u n = t j ∧ (t j : ℝ) = b) := by
    intro j
    by_cases htb : (t j : ℝ) < b
    · obtain ⟨u, huS, hu⟩ := exists_seq_mem_tendsto_nhdsGT hS htb
      obtain ⟨hu1, hu2⟩ := tendsto_nhdsWithin_iff.1 hu
      obtain ⟨N, hN⟩ := eventually_atTop.1 hu2
      exact ⟨fun n => u (n + N), fun n => huS _, hu1.comp (tendsto_add_atTop_nat N),
        fun n => Or.inl (hN _ (Nat.le_add_left N n))⟩
    · have htb' : t j = ⟨b, right_mem_Icc.2 hab.le⟩ :=
        Subtype.ext (le_antisymm (t j).2.2 (not_lt.1 htb))
      exact ⟨fun _ => t j, fun _ => by rw [htb']; exact hbS, tendsto_const_nhds,
        fun _ => Or.inr ⟨rfl, congrArg Subtype.val htb'⟩⟩
  choose u huS hu hlt using h1
  exact ⟨fun n j => u j n, fun n j => huS j n, hu, fun n j => hlt j n⟩

/-- **A marginal limit is carried by the closure of the cylinder set**: if `Xα ⇝ ν` and
`(Xα(s₁), …, Xα(s_k)) ⇝ P` along the same filter, then
`P(O) ≤ ν(closure {z : (z(s₁), …, z(s_k)) ∈ O})` for every open `O`. By the portmanteau
theorem, `P(O) ≤ liminf P_*((Xα(s_j))_j ∈ O)` and `limsup P*(Xα ∈ F) ≤ ν(F)` for the closed
set `F` of the claim. The times `s_j` need not be continuity times of `ν`. -/
theorem WeakConv.skorokhodSpace_measure_le_measure_closure_cylinder
    [TopologicalSpace.SeparableSpace E] {U : Filter ι} [U.NeBot]
    {X : ∀ i, Ω i → SkorokhodSpace (Icc a b) E}
    {ν : Measure (SkorokhodSpace (Icc a b) E)} [IsFiniteMeasure ν] (hν : WeakConv μ X U ν)
    {k : ℕ} {s : Fin k → Icc a b} {P : Measure (Fin k → E)} [IsProbabilityMeasure P]
    (hP : WeakConv μ (fun i ω j => X i ω (s j)) U P) {O : Set (Fin k → E)} (hO : IsOpen O) :
    P O ≤ ν (closure {z : SkorokhodSpace (Icc a b) E | (fun j => z (s j)) ∈ O}) := by
  have := UniformSpace.secondCountable_of_separable E
  set A := closure {z : SkorokhodSpace (Icc a b) E | (fun j => z (s j)) ∈ O} with hA
  calc P O ≤ liminf (fun i => 1 - μ i {ω | (fun j => X i ω (s j)) ∉ O}) U :=
        hP.le_liminf_one_sub_measure_of_isOpen hO
    _ ≤ liminf (fun i => μ i {ω | X i ω ∈ A}) U := by
        refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
        have h1 : (1 : ℝ≥0∞) ≤ μ i {ω | X i ω ∈ A} + μ i {ω | (fun j => X i ω (s j)) ∉ O} :=
          calc (1 : ℝ≥0∞) = μ i univ := measure_univ.symm
            _ ≤ μ i ({ω | X i ω ∈ A} ∪ {ω | (fun j => X i ω (s j)) ∉ O}) :=
                measure_mono fun ω _ => by
                  by_cases h : (fun j => X i ω (s j)) ∈ O
                  · exact Or.inl (subset_closure h)
                  · exact Or.inr h
            _ ≤ _ := measure_union_le _ _
        exact tsub_le_iff_right.2 h1
    _ ≤ limsup (fun i => μ i {ω | X i ω ∈ A}) U := liminf_le_limsup
    _ ≤ ν A := hν.limsup_measure_le_of_isClosed isClosed_closure

/-- **The marginals of `ν` from bounds on closures of cylinder sets**: if probability measures
`Pₙ` on `E^k` satisfy `Pₙ(O) ≤ ν(closure {z : (z(sⁿ₁), …, z(sⁿ_k)) ∈ O})` for open `O`, with
`sⁿ_j → t_j` and `sⁿ_j > t_j` or `sⁿ_j = t_j = b`, then `Pₙ` converges weakly to the marginal
`ν ∘ (π_{t₁}, …, π_{t_k})⁻¹`. -/
theorem skorokhodSpace_tendsto_of_measure_le_measure_closure [TopologicalSpace.SeparableSpace E]
    {k : ℕ}
    (ν : Measure (SkorokhodSpace (Icc a b) E)) [IsFiniteMeasure ν]
    {t : Fin k → Icc a b} {s : ℕ → Fin k → Icc a b}
    (hlim : ∀ j, Tendsto (fun n => s n j) atTop (𝓝 (t j)))
    (hlt : ∀ n j, t j < s n j ∨ (s n j = t j ∧ (t j : ℝ) = b))
    {P : ℕ → ProbabilityMeasure (Fin k → E)} {Q : ProbabilityMeasure (Fin k → E)}
    (hQ : (Q : Measure (Fin k → E)) = ν.map fun z j => z (t j))
    (hP : ∀ n (O : Set (Fin k → E)), IsOpen O →
      (P n : Measure (Fin k → E)) O ≤ ν (closure {z | (fun j => z (s n j)) ∈ O})) :
    Tendsto P atTop (𝓝 Q) := by
  have := UniformSpace.secondCountable_of_separable E
  refine tendsto_of_forall_isOpen_limsup_le_closure fun O hO => ?_
  rw [hQ, Measure.map_apply (measurable_skorokhodSpace_apply_fin t)
    isClosed_closure.measurableSet]
  exact (limsup_le_limsup (Eventually.of_forall fun n => hP n O hO)).trans
    (skorokhodSpace_limsup_measure_closure_cylinder_le ν hlim hlt O)

/-- **The marginals of a limit point are limits of marginal limits from the right** (the step
the proof of Theorem 1.14.2, p. 84, needs for an arbitrary dense marginal set). If `Xα ⇝ ν`
along a filter and `(Xα(sⁿ₁), …, Xα(sⁿ_k)) ⇝ Pₙ` along the same filter, where `sⁿ_j → t_j`
with `sⁿ_j > t_j` (or `sⁿ_j = t_j = b`), then `Pₙ` converges weakly to the marginal
`ν ∘ (π_{t₁}, …, π_{t_k})⁻¹`. The times need not be continuity times of `ν`: at a fixed jump
of `ν` the marginal limits `P_s` need not be marginals of `ν`, but their limit as `s ↓ t` is.
The book does not state this step. -/
theorem WeakConv.tendsto_marginal_limits [TopologicalSpace.SeparableSpace E] {U : Filter ι}
    [U.NeBot] {X : ∀ i, Ω i → SkorokhodSpace (Icc a b) E}
    {ν : Measure (SkorokhodSpace (Icc a b) E)} [IsFiniteMeasure ν] (hν : WeakConv μ X U ν)
    {k : ℕ} {t : Fin k → Icc a b} {s : ℕ → Fin k → Icc a b}
    (hlim : ∀ j, Tendsto (fun n => s n j) atTop (𝓝 (t j)))
    (hlt : ∀ n j, t j < s n j ∨ (s n j = t j ∧ (t j : ℝ) = b))
    {P : ℕ → ProbabilityMeasure (Fin k → E)}
    (hP : ∀ n, WeakConv μ (fun i ω j => X i ω (s n j)) U (P n))
    {Q : ProbabilityMeasure (Fin k → E)}
    (hQ : (Q : Measure (Fin k → E)) = ν.map fun z j => z (t j)) :
    Tendsto P atTop (𝓝 Q) :=
  skorokhodSpace_tendsto_of_measure_le_measure_closure ν hlim hlt hQ fun n _ hO =>
    hν.skorokhodSpace_measure_le_measure_closure_cylinder (hP n) hO

/-- **Limit points are determined by the marginal limits on a dense set** (the uniqueness step
of Theorem 1.14.2, p. 84, for an arbitrary dense marginal set `S ∋ b`). If the marginals
`(Xα(t₁), …, Xα(t_k))` converge weakly along `l` for all `t₁, …, t_k ∈ S`, then any two
weak limits of `Xα` along filters `l₁, l₂ ≤ l` are equal. Neither tightness nor continuity
of the limits at the times of `S` is needed: by `WeakConv.tendsto_marginal_limits`, every
finite-dimensional marginal of a limit point is the weak limit of marginal limits at times of
`S` decreasing to the given times. -/
theorem eq_of_weakConv_of_marginals_dense [TopologicalSpace.SeparableSpace E] (hab : a < b)
    {S : Set (Icc a b)} (hS : Dense S) (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S)
    {l : Filter ι} {X : ∀ i, Ω i → SkorokhodSpace (Icc a b) E}
    (hmarg : ∀ (k : ℕ) (t : Fin k → Icc a b), (∀ j, t j ∈ S) → ∃ P : Measure (Fin k → E),
      IsProbabilityMeasure P ∧ WeakConv μ (fun i ω j => X i ω (t j)) l P)
    {l₁ l₂ : Filter ι} [l₁.NeBot] [l₂.NeBot] (h₁ : l₁ ≤ l) (h₂ : l₂ ≤ l)
    {ν₁ ν₂ : Measure (SkorokhodSpace (Icc a b) E)} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (hν₁ : WeakConv μ X l₁ ν₁) (hν₂ : WeakConv μ X l₂ ν₂) :
    ν₁ = ν₂ := by
  have := UniformSpace.secondCountable_of_separable E
  refine measure_eq_of_map_apply_eq hab dense_univ (mem_univ _) fun k t _ => ?_
  have : BorelSpace (Fin k → E) := Pi.borelSpace
  obtain ⟨s, hsS, hlim, hlt⟩ := exists_seq_fin_mem_dense_Icc hab hS hbS t
  choose P hP hXP using fun n => hmarg k (s n) (hsS n)
  have hm := measurable_skorokhodSpace_apply_fin (E := E) t
  have t1 := hν₁.tendsto_marginal_limits hlim hlt
    (P := fun n => (⟨P n, hP n⟩ : ProbabilityMeasure (Fin k → E)))
    (fun n f => (hXP n f).mono_left h₁)
    (Q := (⟨ν₁.map fun z j => z (t j), inferInstance⟩ : ProbabilityMeasure (Fin k → E))) rfl
  have t2 := hν₂.tendsto_marginal_limits hlim hlt
    (P := fun n => (⟨P n, hP n⟩ : ProbabilityMeasure (Fin k → E)))
    (fun n f => (hXP n f).mono_left h₂)
    (Q := (⟨ν₂.map fun z j => z (t j), inferInstance⟩ : ProbabilityMeasure (Fin k → E))) rfl
  exact congrArg (fun Q : ProbabilityMeasure (Fin k → E) => (Q : Measure (Fin k → E)))
    (tendsto_nhds_unique t1 t2)

end Identification

/-! ### Theorem 1.14.2 -/

section MarginalsWeakConv

variable {a b : ℝ} {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace.SeparableSpace E]
  [MeasurableSpace (SkorokhodSpace (Icc a b) E)] [BorelSpace (SkorokhodSpace (Icc a b) E)]
  {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

/-- **Theorem 1.14.2, "if" direction** (p. 84), for an arbitrary dense marginal set. An
asymptotically tight net of arbitrary maps `Xα` into `D[a, b]` whose marginals
`(Xα(t₁), …, Xα(t_k))` converge weakly to Borel probability measures for all `t₁, …, t_k` in a
dense set `S ⊆ [a, b]` containing `b` converges weakly, for the Skorokhod topology, to a Borel
probability measure. The values lie in any separable metric space (the book: `ℝ`). Asymptotic
measurability, which Prohorov's theorem needs and the book does not discuss, comes from
`asymptoticallyMeasurable_skorokhodSpace_of_marginals`; uniqueness of limit points from
`eq_of_weakConv_of_marginals_dense`. -/
theorem exists_weakConv_skorokhodSpace_of_marginals_dense [l.NeBot] (hab : a < b)
    {S : Set (Icc a b)} (hS : Dense S) (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S)
    {X : ∀ i, Ω i → SkorokhodSpace (Icc a b) E} (htight : AsymptoticallyTight μ X l)
    (hmarg : ∀ (k : ℕ) (t : Fin k → Icc a b), (∀ j, t j ∈ S) → ∃ P : Measure (Fin k → E),
      IsProbabilityMeasure P ∧ WeakConv μ (fun i ω j => X i ω (t j)) l P) :
    ∃ L : Measure (SkorokhodSpace (Icc a b) E), IsProbabilityMeasure L ∧ WeakConv μ X l L := by
  have hmeas : AsymptoticallyMeasurable μ X l :=
    asymptoticallyMeasurable_skorokhodSpace_of_marginals hab hS hbS htight fun k t ht =>
      let ⟨_, _, hP⟩ := hmarg k t ht
      hP.asymptoticallyMeasurable
  obtain ⟨L, hL, -, hLc⟩ := exists_weakConv_of_ultrafilter htight hmeas (Ultrafilter.of l)
    (Ultrafilter.of_le l)
  refine ⟨L, hL, weakConv_of_forall_ultrafilter_eq htight hmeas fun U hU ν hν _ hνc => ?_⟩
  exact eq_of_weakConv_of_marginals_dense hab hS hbS hmarg hU (Ultrafilter.of_le l) hνc hLc

/-- **Theorem 1.14.2** (p. 84), in the book's form: a net of arbitrary maps `Xα` into `D[a, b]`
converges weakly, for the Skorokhod topology, to a Borel probability measure `L` if and only if
it is asymptotically tight and its marginals `(Xα(t₁), …, Xα(t_k))` converge weakly to the
marginals `L ∘ (π_{t₁}, …, π_{t_k})⁻¹` for all `t₁, …, t_k` in some dense set `S ⊆ [a, b]`
containing `b`. The values lie in a complete separable metric space (the book: `ℝ`;
completeness is used only for the "only if" direction). In the "only if" direction `S` can be
taken to be the set of continuity times of `L` (Addendum 1.14.3, `weakConv_skorokhodSpace_iff`).
In the "if" direction `L` is identified through `WeakConv.tendsto_marginal_limits` and the
right-continuity of the paths of `L`. -/
theorem weakConv_skorokhodSpace_iff_dense [CompleteSpace E] [l.NeBot] (hab : a < b)
    {X : ∀ i, Ω i → SkorokhodSpace (Icc a b) E} {L : Measure (SkorokhodSpace (Icc a b) E)}
    [IsProbabilityMeasure L] :
    WeakConv μ X l L ↔ AsymptoticallyTight μ X l ∧ ∃ S : Set (Icc a b), Dense S ∧
      (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S ∧
      ∀ (k : ℕ) (t : Fin k → Icc a b), (∀ j, t j ∈ S) →
        WeakConv μ (fun i ω j => X i ω (t j)) l (L.map fun z j => z (t j)) := by
  constructor
  · intro h
    obtain ⟨ht, S, hSc, hbS, hm⟩ := (weakConv_skorokhodSpace_iff hab).1 h
    exact ⟨ht, S, dense_of_countable_compl_Icc hab hSc, hbS, hm⟩
  · rintro ⟨htight, S, hS, hbS, hmarg⟩
    have := UniformSpace.secondCountable_of_separable E
    have hm : ∀ {k : ℕ} (u : Fin k → Icc a b),
        Measurable fun (z : SkorokhodSpace (Icc a b) E) (j : Fin k) => z (u j) :=
      fun u => measurable_skorokhodSpace_apply_fin u
    obtain ⟨L', hL', hL'c⟩ := exists_weakConv_skorokhodSpace_of_marginals_dense hab hS hbS
      htight fun k t ht => ⟨_, inferInstance, hmarg k t ht⟩
    suffices L' = L by rwa [← this]
    refine measure_eq_of_map_apply_eq hab dense_univ (mem_univ _) fun k t _ => ?_
    have : BorelSpace (Fin k → E) := Pi.borelSpace
    obtain ⟨s, hsS, hlim, hlt⟩ := exists_seq_fin_mem_dense_Icc hab hS hbS t
    let P : ℕ → ProbabilityMeasure (Fin k → E) := fun n =>
      ⟨L.map fun z j => z (s n j), inferInstance⟩
    have t1 := hL'c.tendsto_marginal_limits hlim hlt (P := P)
      (fun n => hmarg k (s n) (hsS n))
      (Q := (⟨L'.map fun z j => z (t j), inferInstance⟩ : ProbabilityMeasure (Fin k → E))) rfl
    have t2 := skorokhodSpace_tendsto_of_measure_le_measure_closure L hlim hlt (P := P)
      (Q := (⟨L.map fun z j => z (t j), inferInstance⟩ : ProbabilityMeasure (Fin k → E))) rfl
      fun n O hO => by
        change (L.map fun z j => z (s n j)) O ≤ _
        rw [Measure.map_apply (hm _) hO.measurableSet]
        exact measure_mono subset_closure
    exact congrArg (fun Q : ProbabilityMeasure (Fin k → E) => (Q : Measure (Fin k → E)))
      (tendsto_nhds_unique t1 t2)

end MarginalsWeakConv

/-! ### Non-vacuity -/

section Examples

/-- The Borel σ-field on the real `D[0, 1]`, a local instance for the examples below. -/
private noncomputable abbrev borelD01 : MeasurableSpace (SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) :=
  borel _

attribute [local instance] borelD01

private theorem borelSpace_borelD01 : BorelSpace (SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) := ⟨rfl⟩

attribute [local instance] borelSpace_borelD01

/-- Jump times `1/2 + 1/(n + 8)`, decreasing to `1/2`. -/
private noncomputable def rightJumpTime (n : ℕ) : ℝ := 1 / 2 + 1 / ((n : ℝ) + 8)

private theorem rightJumpTime_mem (n : ℕ) :
    rightJumpTime n ∈ Ioo (0 : ℝ) 1 ∧ (1 / 4 : ℝ) < min (rightJumpTime n) (1 - rightJumpTime n) ∧
      (1 / 2 : ℝ) < rightJumpTime n := by
  have h0 : 0 < 1 / ((n : ℝ) + 8) := by positivity
  have h1 : 1 / ((n : ℝ) + 8) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simp only [rightJumpTime]
  exact ⟨⟨by linarith, by linarith⟩, lt_min (by linarith) (by linarith), by linarith⟩

private theorem tendsto_rightJumpTime : Tendsto rightJumpTime atTop (𝓝 (1 / 2)) := by
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 7)).const_add
    (1 / 2 : ℝ)
  rw [add_zero] at this
  refine this.congr fun n => ?_
  simp only [rightJumpTime, Function.comp_apply]
  push_cast
  ring

/-- The net of jumps `1{1/2 + 1/(n + 8) ≤ ·}` in `D[0, 1]`, on a one-point probability space. -/
private noncomputable def rightJumpNet (n : ℕ) (_ : Unit) : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ :=
  SkorokhodSpace.mk (unitJump (rightJumpTime n)) (isCadlag_unitJump _)

/-- The jump at `1/2`, the weak limit of `rightJumpNet`. -/
private noncomputable def halfJump : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ :=
  SkorokhodSpace.mk (unitJump (1 / 2)) (isCadlag_unitJump _)

private theorem asymptoticallyTight_rightJumpNet :
    AsymptoticallyTight (fun _ : ℕ => Measure.dirac ()) rightJumpNet atTop := by
  refine asymptoticallyTight_skorokhodSpace_of_skorokhodModulus one_pos dense_univ (mem_univ _)
    (fun t _ => ?_) fun ε η hε hη => ⟨1 / 4, by norm_num, ?_⟩
  · intro ε hε
    refine ⟨{0, 1}, (Set.toFinite _).isCompact, fun δ hδ => ?_⟩
    have : ∀ n, {ω : Unit | rightJumpNet n ω t ∉ thickening δ ({0, 1} : Set ℝ)} = ∅ := by
      intro n
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      refine self_subset_thickening hδ _ ?_
      simp only [rightJumpNet, SkorokhodSpace.coe_mk, unitJump, indicator_apply]
      split_ifs <;> simp
    simp only [this, measure_empty, limsup_const]
    exact bot_le
  · have : ∀ n, {ω : Unit | ENNReal.ofReal ε <
        skorokhodModulus (rightJumpNet n ω : Icc (0 : ℝ) 1 → ℝ) (1 / 4)} = ∅ := by
      intro n
      ext ω
      simp only [rightJumpNet, SkorokhodSpace.coe_mk, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_lt]
      rw [skorokhodModulus_unitJump_eq_zero (rightJumpTime_mem n).1 (rightJumpTime_mem n).2.1]
      exact bot_le
    simp only [this, measure_empty, limsup_const]
    exact ENNReal.ofReal_pos.2 hη

/-- The marginals of the net of jumps at times other than `1/2` converge to those of the jump at
`1/2`. -/
private theorem weakConv_rightJumpNet_marginal {k : ℕ} (t : Fin k → Icc (0 : ℝ) 1)
    (ht : ∀ j, (t j : ℝ) ≠ 1 / 2) :
    WeakConv (fun _ : ℕ => Measure.dirac ()) (fun n ω j => rightJumpNet n ω (t j)) atTop
      ((Measure.dirac halfJump).map fun z j => z (t j)) := by
  have hev : ∀ᶠ n in atTop,
      (fun j => unitJump (rightJumpTime n) (t j)) = fun j => unitJump (1 / 2) (t j) := by
    have : ∀ j, ∀ᶠ n in atTop, unitJump (rightJumpTime n) (t j) = unitJump (1 / 2) (t j) := by
      intro j
      rcases lt_or_gt_of_ne (ht j) with h | h
      · refine Eventually.of_forall fun n => ?_
        have : (t j : ℝ) < rightJumpTime n := h.trans (rightJumpTime_mem n).2.2
        simp only [unitJump, indicator_apply, mem_ofPred_eq]
        rw [ite_eq_right (not_le.2 this), ite_eq_right (not_le.2 h)]
      · filter_upwards [tendsto_rightJumpTime.eventually (gt_mem_nhds h)] with n hn
        simp only [unitJump, indicator_apply, mem_ofPred_eq]
        rw [ite_eq_left hn.le, ite_eq_left h.le]
    filter_upwards [eventually_all.2 this] with n hn
    funext j
    exact hn j
  rw [Measure.map_dirac' (measurable_skorokhodSpace_apply_fin t) halfJump]
  intro f
  rw [integral_dirac]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  simp only [rightJumpNet, halfJump, SkorokhodSpace.coe_mk, outerExp_const]
  rw [hn]

/-- The rational times other than `1/2`: a countable dense subset of `[0, 1]` containing `1`,
with uncountable complement. -/
private def ratTimes : Set (Icc (0 : ℝ) 1) :=
  {t | (t : ℝ) ≠ 1 / 2 ∧ (t : ℝ) ∈ range ((↑) : ℚ → ℝ)}

private theorem dense_ratTimes : Dense ratTimes := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
  have hx' : (x : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact x.2
  obtain ⟨y, hyW, hy⟩ := mem_closure_iff_nhds.1 hx' W (hW.mem_nhds hx)
  have hne : (W ∩ Ioo (0 : ℝ) 1 ∩ {1 / 2}ᶜ).Nonempty :=
    (dense_compl_singleton (1 / 2 : ℝ)).inter_open_nonempty _ (hW.inter isOpen_Ioo)
      ⟨y, hyW, hy⟩
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open
    ((hW.inter isOpen_Ioo).inter isOpen_compl_singleton) hne
  exact ⟨⟨q, Ioo_subset_Icc_self hq.1.2⟩, hq.1.1, hq.2, q, rfl⟩

private theorem one_mem_ratTimes :
    (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ ratTimes :=
  ⟨by norm_num, 1, Rat.cast_one⟩

/-- `ratTimes` is countable, so its complement in `[0, 1]` is not, and the countable-complement
form of Theorem 1.14.2 does not apply to it. -/
example : ratTimes.Countable :=
  ((countable_range ((↑) : ℚ → ℝ)).preimage Subtype.val_injective).mono fun _ ht => ht.2

private theorem weakConv_rightJumpNet :
    WeakConv (fun _ : ℕ => Measure.dirac ()) rightJumpNet atTop (Measure.dirac halfJump) :=
  (weakConv_skorokhodSpace_iff_dense one_pos).2 ⟨asymptoticallyTight_rightJumpNet, ratTimes,
    dense_ratTimes, one_mem_ratTimes, fun _ t ht => weakConv_rightJumpNet_marginal t
      fun j => (ht j).1⟩

/-- **Non-vacuity of `weakConv_skorokhodSpace_iff_dense`** (Theorem 1.14.2 with an arbitrary
dense marginal set): the jumps at `1/2 + 1/(n + 8)` converge weakly to the jump at `1/2`, from
marginal convergence at the rational times other than `1/2`, a countable dense set. -/
example : WeakConv (fun _ : ℕ => Measure.dirac ()) rightJumpNet atTop
    (Measure.dirac halfJump) :=
  weakConv_rightJumpNet

/-- **Non-vacuity of `exists_weakConv_skorokhodSpace_of_marginals_dense`**, with the countable
dense marginal set of rational times other than `1/2`. -/
example : ∃ L : Measure (SkorokhodSpace (Icc (0 : ℝ) 1) ℝ), IsProbabilityMeasure L ∧
    WeakConv (fun _ : ℕ => Measure.dirac ()) rightJumpNet atTop L :=
  exists_weakConv_skorokhodSpace_of_marginals_dense one_pos dense_ratTimes one_mem_ratTimes
    asymptoticallyTight_rightJumpNet fun _ t ht =>
      ⟨_, inferInstance, weakConv_rightJumpNet_marginal t fun j => (ht j).1⟩

/-- **Non-vacuity of `eq_of_weakConv_of_marginals_dense`**: every weak limit of the jumps at
`1/2 + 1/(n + 8)` is the jump at `1/2`, from the marginal limits at the rational times other
than `1/2`. -/
example {ν : Measure (SkorokhodSpace (Icc (0 : ℝ) 1) ℝ)} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun _ : ℕ => Measure.dirac ()) rightJumpNet atTop ν) :
    ν = Measure.dirac halfJump :=
  eq_of_weakConv_of_marginals_dense one_pos dense_ratTimes one_mem_ratTimes
    (fun _ t ht => ⟨_, inferInstance, weakConv_rightJumpNet_marginal t fun j => (ht j).1⟩)
    le_rfl le_rfl hν weakConv_rightJumpNet

/-- The law of `z(u)` under the jump at `1/2`, as a probability measure on `ℝ^1`. -/
private noncomputable def halfJumpMarginal (u : Icc (0 : ℝ) 1) :
    ProbabilityMeasure (Fin 1 → ℝ) :=
  ⟨(Measure.dirac halfJump).map fun z (_ : Fin 1) => z u, inferInstance⟩

/-- **Non-vacuity of `WeakConv.tendsto_marginal_limits`** at a fixed jump of the limit: at
`t = 1/2` every `rightJumpNet n` vanishes, so `Xₙ(1/2) ⇝ δ₀`, while the marginal of the limit is
`δ₁`. The marginal limits at the times `rightJumpTime n ↓ 1/2` converge to `δ₁`, the marginal
of the limit. -/
example : Tendsto (fun n => halfJumpMarginal
      ⟨rightJumpTime n, Ioo_subset_Icc_self (rightJumpTime_mem n).1⟩) atTop
    (𝓝 (halfJumpMarginal ⟨1 / 2, by norm_num, by norm_num⟩)) :=
  weakConv_rightJumpNet.tendsto_marginal_limits (k := 1)
    (P := fun n => halfJumpMarginal ⟨rightJumpTime n, Ioo_subset_Icc_self (rightJumpTime_mem n).1⟩)
    (Q := halfJumpMarginal ⟨1 / 2, by norm_num, by norm_num⟩)
    (t := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩)
    (s := fun n _ => ⟨rightJumpTime n, Ioo_subset_Icc_self (rightJumpTime_mem n).1⟩)
    (fun _ => tendsto_subtype_rng.2 tendsto_rightJumpTime)
    (fun n _ => Or.inl (Subtype.coe_lt_coe.1 (rightJumpTime_mem n).2.2))
    (fun n => weakConv_rightJumpNet_marginal
      (fun _ : Fin 1 => ⟨rightJumpTime n, Ioo_subset_Icc_self (rightJumpTime_mem n).1⟩)
      fun _ => (rightJumpTime_mem n).2.2.ne') rfl

/-- **The strict approach `sⁿ > t` is needed** in `WeakConv.tendsto_marginal_limits`: at
`t = 1/2` the marginals of the jumps at `1/2 + 1/(n + 8)` converge weakly to `δ₀`. -/
example : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun n ω (_ : Fin 1) => rightJumpNet n ω ⟨1 / 2, by norm_num, by norm_num⟩) atTop
    (Measure.dirac fun _ => (0 : ℝ)) := by
  intro f
  rw [integral_dirac]
  refine tendsto_const_nhds.congr fun n => ?_
  have h : (fun _ : Fin 1 => rightJumpNet n () ⟨1 / 2, by norm_num, by norm_num⟩) =
      fun _ => (0 : ℝ) := by
    funext j
    simp only [rightJumpNet, SkorokhodSpace.coe_mk, unitJump, indicator_apply, mem_ofPred_eq]
    rw [ite_eq_right (not_le.2 (rightJumpTime_mem n).2.2)]
  simp only [h, outerExp_const]

/-- ... and the marginal of the limit at `1/2` is a different law, `δ₁`. -/
example : (halfJumpMarginal ⟨1 / 2, by norm_num, by norm_num⟩ : Measure (Fin 1 → ℝ)) ≠
    Measure.dirac fun _ => (0 : ℝ) := by
  intro h
  have hA : MeasurableSet {x : Fin 1 → ℝ | x 0 = 0} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have h1 := congrArg (fun P : Measure (Fin 1 → ℝ) => P {x | x 0 = 0}) h
  simp only [halfJumpMarginal, ProbabilityMeasure.coe_mk] at h1
  rw [Measure.map_dirac' (measurable_skorokhodSpace_apply_fin _), Measure.dirac_apply' _ hA,
    Measure.dirac_apply' _ hA] at h1
  simp [halfJump, unitJump] at h1

end Examples

end EmpiricalProcess
