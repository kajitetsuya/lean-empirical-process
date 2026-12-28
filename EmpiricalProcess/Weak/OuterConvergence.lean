/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Basic
import EmpiricalProcess.Outer.Signed
import EmpiricalProcess.Outer.InnerCoverFubini
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Almost sure and in probability convergence (§1.9)

van der Vaart and Wellner (2023), §1.9, pp. 52–56. All maps `Xα, X : Ω → D` live on one fixed
probability space `(Ω, A, P)` (the book's setting for this section) and take values in a
(pseudo)metric space `D`; they need not be measurable. Outer probabilities are `μ` of arbitrary
sets, `d(Xα, X)*` is the library's `[0, ∞]`-valued `measurableCover` of `edist (Xα ·) (X ·)`,
and `T_*` is `measurableMinorant`. Nets are indexed by a filter `l` on `ι` (sequences:
`atTop` on `ℕ`); where the book's argument uses `sup_{β ≥ α}`, the index is a nonempty directed
preorder with `atTop`. The definitions are intended for finite `μ` (the book uses probability
measures); the minimality of `measurableCover` needs `IsFiniteMeasure`, and most results are
stated for a finite measure. "Borel measurable `X`" is encoded as `Measurable X₀` under
`[OpensMeasurableSpace D]`: at least as strong as the book's hypothesis, and equal to it when
`D` carries `borel D`.

## Main declarations

* Definition 1.9.1: `TendstoOuterProb` (i), `TendstoAlmostUniformly` (ii), `TendstoOuterAS`
  (iii), `TendstoAS` (iv). `tendstoOuterProb_iff_measurableCover` gives the book's form of (i)
  (`d(Xα, X)* → 0` in probability). For a countable index set
  `tendstoOuterAS_iff_ae_tendsto` removes the choice of versions in (iii);
  `TendstoOuterAS.tendstoAS` ((iii) ⇒ (iv)); `TendstoAS.tendstoOuterAS_of_measurable` (p. 55).
* Lemma 1.9.2 (sequences): (i) `TendstoOuterAS.tendstoOuterProb`; (ii)
  `tendstoOuterProb_iff_subseq`; (iii) `tendstoOuterAS_iff_tendstoAlmostUniformly` (Egorov),
  with `⇐` (`TendstoAlmostUniformly.tendstoOuterAS`) for any countable index set and filter.
* Lemma 1.9.3 (nets): (i) `tendstoAlmostUniformly_iff_sup`,
  `tendstoAlmostUniformly_iff_measurableCover_sup`; (ii)
  `TendstoAlmostUniformly.tendstoOuterProb` (any filter).
* Counterexample 1.9.4: `exists_tendsto_not_tendstoOuterAS`, with the sets from
  `exists_antitone_outer_measure_one` (Hamel basis and Steinhaus theorem).
* Theorem 1.9.5: (i) `TendstoOuterProb.comp`, (ii) `TendstoAlmostUniformly.comp`; for sequences
  also `TendstoOuterAS.comp`.
* Theorem 1.9.6: `StronglyAsymptoticallyMeasurable` (p. 55); (i) ⇔ (ii)
  `tendstoOuterAS_iff_tendstoAS_and_cover_sub_minorant`; (i) ⇒ (iii)
  `TendstoOuterAS.stronglyAsymptoticallyMeasurable`; (iii) ⇒ (iv), strong asymptotic
  measurability of `d(Xn, s)`: `StronglyAsymptoticallyMeasurable.comp_dist`.

## Deviations and gaps

* The Borel measurability of `X` assumed in Lemmas 1.9.2–1.9.3 is not used and not assumed.
* In Definition 1.9.1 (ii) the condition `P(A) ≥ 1 − ε` is written `P(Ω − A) ≤ ε`, which is the
  same for a probability measure.
* Lemma 1.9.3 (i): the book's middle statement uses `sup_{β ≥ α} d(Xβ, X)*` (supremum of
  covers). This middle statement is not formalized: for an uncountable index set the supremum
  of covers need not be measurable, and the book's step "first ⇒ second" also seems to need
  countably many null sets. `tendstoAlmostUniformly_iff_measurableCover_sup` restates the
  third statement through the cover of the supremum, `(sup_{β ≥ α} d(Xβ, X))*`, by Lemma 1.2.2.
* Theorem 1.9.5: `D₀` is an arbitrary set with `X ∈ D₀` almost surely. The book assumes `D₀`
  Borel with `P(X ∈ D₀) = 1`.
* Counterexample 1.9.4 uses `ℝ` with Lebesgue measure restricted to `[0, 1]`, not `[0, 1]`
  itself. `Cₙ` is the `ℚ`-span of the basis vectors whose index (under a surjection onto `ℕ`)
  is at most `n`. Mathlib's Steinhaus theorem stands in for the book's argument with a compact
  `K`, and the Hamel basis is Mathlib's `Basis.ofVectorSpace`.
* Theorem 1.9.6 (iv) ⇒ (i) is `tendstoOuterAS_of_tendstoAS_of_dist` in
  `EmpiricalProcess.Weak.OuterConvergenceConverse`; its "in particular" clause is not
  formalized. The book's
  proof "assumes without loss of generality that `S` is countable and `D` complete", takes a
  compact `K` with `P(X ∈ K) ≥ 1 − ε`, and uses the semimetric `e` built from
  `x ↦ (1 − m d(x, s))⁺`. The formal proof instead takes a countable `S₀` dense in `S ∩ T`
  (`T` separable and carrying `X`) and a totally bounded `K` (see the header of
  `EmpiricalProcess.Weak.OuterConvergenceConverse`); a countable `S` itself cannot carry a
  diffuse `X`. In (iii) ⇒ (iv) the
  clause `Xn →as X` is common to (iii) and (iv), so only the strong asymptotic measurability
  of `d(Xn, s)` needs proof (`StronglyAsymptoticallyMeasurable.comp_dist`). Problem 1.9.1 is
  in `Weak.AlmostSureAsymptoticMeasurability`. The relation between
  convergence in outer probability and weak convergence to a constant is Lemma 1.10.2 in
  §1.10, not §1.9.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {D : Type*} [PseudoMetricSpace D] {ι : Type*}

/-- **Convergence in outer probability** (Definition 1.9.1 (i), p. 52): `Xα →P* X` if
`P*(d(Xα, X) > ε) → 0` for every `ε > 0`. Outer probabilities are `μ` of arbitrary sets.
Intended for finite `μ`; the book uses probability measures. -/
def TendstoOuterProb (μ : Measure Ω) (X : ι → Ω → D) (l : Filter ι) (X₀ : Ω → D) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ {ω | ε < dist (X i ω) (X₀ ω)}) l (𝓝 0)

/-- **Almost uniform convergence** (Definition 1.9.1 (ii), p. 52): for every `ε > 0` there is a
measurable `A` with `P(Ω − A) ≤ ε` on which `d(Xα, X) → 0` uniformly. Intended for finite `μ`;
the book uses probability measures. -/
def TendstoAlmostUniformly (μ : Measure Ω) (X : ι → Ω → D) (l : Filter ι) (X₀ : Ω → D) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : Set Ω, MeasurableSet A ∧ μ Aᶜ ≤ ENNReal.ofReal ε ∧
    TendstoUniformlyOn X X₀ l A

/-- **Outer almost sure convergence** (Definition 1.9.1 (iii), p. 52): `d(Xα, X)* → 0` almost
surely for some versions of the minimal measurable majorants `d(Xα, X)*`. For uncountable index
sets this depends on the choice of versions and can hold trivially (see p. 53; e.g. `ι` the
finite subsets of `Ω` ordered by inclusion, with `V_F = 1` off the finite null set `F`). The book
uses (iii) and (iv) only for sequences. Most results here assume `[Countable ι]` or `ℕ`;
`TendstoAlmostUniformly.tendstoOuterAS_net` (`Weak.ConvergenceModesNets`) holds for every
filter.
Intended for finite `μ`; the book uses probability measures. -/
def TendstoOuterAS (μ : Measure Ω) (X : ι → Ω → D) (l : Filter ι) (X₀ : Ω → D) : Prop :=
  ∃ V : ι → Ω → ℝ≥0∞, (∀ i, Measurable (V i) ∧
      V i =ᵐ[μ] measurableCover μ (fun ω => edist (X i ω) (X₀ ω))) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun i => V i ω) l (𝓝 0)

/-- **Almost sure convergence** (Definition 1.9.1 (iv), p. 52): `P_*(lim d(Xα, X) = 0) = 1`,
i.e. the set where `Xα(ω) ↛ X(ω)` has outer probability zero. Intended for finite `μ`; the book
uses probability measures. -/
def TendstoAS (μ : Measure Ω) (X : ι → Ω → D) (l : Filter ι) (X₀ : Ω → D) : Prop :=
  ∀ᵐ ω ∂μ, Tendsto (fun i => X i ω) l (𝓝 (X₀ ω))

theorem exists_inv_natSucc_lt {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ j : ℕ, ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ < η := by
  obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt hη.ne'
  exact ⟨j, lt_of_le_of_lt (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ j)) hj⟩

theorem inv_natSucc_pos (j : ℕ) : 0 < ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
  ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)

theorem lt_dist_iff_ofReal_lt_edist {ε : ℝ} (hε : 0 ≤ ε) (x y : D) :
    ε < dist x y ↔ ENNReal.ofReal ε < edist x y := by
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff']
  exact ⟨fun h => ⟨h, hε.trans_lt h⟩, fun h => h.1⟩

theorem exists_ofReal_one_div_lt {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ J : ℕ, ∀ j, J ≤ j → ENNReal.ofReal (1 / ((j : ℝ) + 1)) < η := by
  by_cases ht : η = ⊤
  · exact ⟨0, fun j _ => ht ▸ ENNReal.ofReal_lt_top⟩
  obtain ⟨J, hJ⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hη.ne' ht)
  refine ⟨J, fun j hj => (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) ht).2 ?_⟩
  exact lt_of_le_of_lt (Nat.one_div_le_one_div hj) hJ

section Basic

variable {μ : Measure Ω} {X : ι → Ω → D} {l : Filter ι} {X₀ : Ω → D}

/-- Definition 1.9.1 (i) in the book's form: `Xα →P* X` iff `d(Xα, X)* → 0` in probability, by
the final assertion of Lemma 1.2.2 (`P*(T > c) = P(T* > c)`). -/
theorem tendstoOuterProb_iff_measurableCover [IsFiniteMeasure μ] :
    TendstoOuterProb μ X l X₀ ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ {ω | ENNReal.ofReal ε <
      measurableCover μ (fun ω => edist (X i ω) (X₀ ω)) ω}) l (𝓝 0) := by
  have h : ∀ ε : ℝ, 0 < ε → ∀ i, μ {ω | ε < dist (X i ω) (X₀ ω)} = μ {ω | ENNReal.ofReal ε <
      measurableCover μ (fun ω => edist (X i ω) (X₀ ω)) ω} := fun ε hε i => by
    rw [← measure_lt_eq_measure_lt_measurableCover (T := fun ω => edist (X i ω) (X₀ ω))]
    congr 1
    ext ω
    exact lt_dist_iff_ofReal_lt_edist hε.le _ _
  refine ⟨fun H ε hε => ?_, fun H ε hε => ?_⟩
  · exact (H ε hε).congr fun i => h ε hε i
  · exact (H ε hε).congr fun i => (h ε hε i).symm

/-- For a countable index set (in particular for sequences) the choice of versions in
Definition 1.9.1 (iii) is immaterial: `Xα →as* X` iff `d(Xα, X)* → 0` almost surely for the
cover `measurableCover`. -/
theorem tendstoOuterAS_iff_ae_tendsto [Countable ι] :
    TendstoOuterAS μ X l X₀ ↔ ∀ᵐ ω ∂μ,
      Tendsto (fun i => measurableCover μ (fun ω => edist (X i ω) (X₀ ω)) ω) l (𝓝 0) := by
  constructor
  · rintro ⟨V, hV, hlim⟩
    filter_upwards [ae_all_iff.2 fun i => (hV i).2, hlim] with ω h1 h2
    exact h2.congr fun i => h1 i
  · intro h
    exact ⟨fun i => measurableCover μ _, fun i => ⟨measurable_measurableCover _ _,
      EventuallyEq.rfl⟩, h⟩

/-- For a countable index set, outer almost sure convergence implies almost sure convergence
(the step "trivially `Xn →as X`" on p. 55, in the proof of Theorem 1.9.6 (i) ⇒ (iii)). -/
theorem TendstoOuterAS.tendstoAS [Countable ι] (h : TendstoOuterAS μ X l X₀) :
    TendstoAS μ X l X₀ := by
  rw [tendstoOuterAS_iff_ae_tendsto] at h
  filter_upwards [h] with ω hω
  rw [tendsto_iff_edist_tendsto_0]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω (fun _ => zero_le)
    fun i => le_measurableCover μ (fun ω => edist (X i ω) (X₀ ω)) ω

/-- The "trivial but useful" sufficient condition (p. 55): `Xα →as X` together with
measurability of every `d(Xα, X)` implies `Xα →as* X`. -/
theorem TendstoAS.tendstoOuterAS_of_measurable [IsFiniteMeasure μ] (h : TendstoAS μ X l X₀)
    (hm : ∀ i, Measurable fun ω => edist (X i ω) (X₀ ω)) : TendstoOuterAS μ X l X₀ := by
  refine ⟨fun i ω => edist (X i ω) (X₀ ω), fun i => ⟨hm i,
    (measurableCover_ae_eq_of_measurable (hm i)).symm⟩, ?_⟩
  filter_upwards [h] with ω hω
  exact tendsto_iff_edist_tendsto_0.1 hω

/-- **Lemma 1.9.3 (ii)** (p. 53), for an arbitrary filter: `Xα →au X` implies `Xα →P* X`. -/
theorem TendstoAlmostUniformly.tendstoOuterProb (h : TendstoAlmostUniformly μ X l X₀) :
    TendstoOuterProb μ X l X₀ := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδt : δ = ⊤
  · exact Eventually.of_forall fun _ => hδt ▸ le_top
  obtain ⟨A, -, hA, hu⟩ := h δ.toReal (ENNReal.toReal_pos hδ.ne' hδt)
  rw [ENNReal.ofReal_toReal hδt] at hA
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with i hi
  refine (measure_mono ?_).trans hA
  intro ω hω hωA
  have := hi ω hωA
  rw [dist_comm] at this
  exact lt_asymm this hω

/-- **Lemma 1.9.2 (iii)**, `⇐` (p. 53), for a countable index set and an arbitrary filter:
almost uniform convergence implies outer almost sure convergence. -/
theorem TendstoAlmostUniformly.tendstoOuterAS [IsFiniteMeasure μ] [Countable ι]
    (h : TendstoAlmostUniformly μ X l X₀) : TendstoOuterAS μ X l X₀ := by
  classical
  rw [tendstoOuterAS_iff_ae_tendsto]
  set c : ι → Ω → ℝ≥0∞ := fun i => measurableCover μ (fun ω => edist (X i ω) (X₀ ω)) with hc
  set r : ℕ → ℝ≥0∞ := fun j => ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ with hr
  have hA : ∀ m : ℕ, ∃ A : Set Ω, MeasurableSet A ∧ μ Aᶜ ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) ∧
      TendstoUniformlyOn X X₀ l A := fun m => h _ (by positivity)
  choose A hAm hAμ hAu using hA
  have hS : ∀ m j : ℕ, ∀ᶠ i in l, ∀ ω ∈ A m, edist (X₀ ω) (X i ω) < r j := fun m j =>
    EMetric.tendstoUniformlyOn_iff.1 (hAu m) _ (inv_natSucc_pos j)
  have hP : ∀ m j : ℕ, ∀ i, ∀ᵐ ω ∂μ, (∀ ω' ∈ A m, edist (X₀ ω') (X i ω') < r j) →
      ω ∈ A m → c i ω ≤ r j := by
    intro m j i
    by_cases hi : ∀ ω' ∈ A m, edist (X₀ ω') (X i ω') < r j
    · have hU : Measurable ((A m).piecewise (fun _ => r j) (fun _ => ⊤)) :=
        Measurable.piecewise (hAm m) measurable_const measurable_const
      have hle := measurableCover_ae_le (μ := μ) (T := fun ω => edist (X i ω) (X₀ ω)) hU
        (Eventually.of_forall fun ω => by
          by_cases hω : ω ∈ A m
          · rw [piecewise_eq_of_mem _ _ _ hω]
            exact (edist_comm (X i ω) (X₀ ω)).trans_le (hi ω hω).le
          · rw [piecewise_eq_of_notMem _ _ _ hω]
            exact le_top)
      filter_upwards [hle] with ω hω _ hωA
      rwa [piecewise_eq_of_mem _ _ _ hωA] at hω
    · exact Eventually.of_forall fun ω h' => absurd h' hi
  have hall := ae_all_iff.2 fun m => ae_all_iff.2 fun j => ae_all_iff.2 fun i => hP m j i
  have hcov : ∀ᵐ ω ∂μ, ∃ m, ω ∈ A m := by
    rw [ae_iff]
    have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' ht fun m => (measure_mono fun ω hω => ?_).trans
      (hAμ m))
    exact fun hωm => hω ⟨m, hωm⟩
  filter_upwards [hall, hcov] with ω h1 h2
  obtain ⟨m, hm⟩ := h2
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨j, hj⟩ := exists_inv_natSucc_lt hη
  filter_upwards [hS m j] with i hi
  exact (h1 m j i hi hm).trans hj.le

end Basic

section Sequences

variable {μ : Measure Ω} {X : ℕ → Ω → D} {X₀ : Ω → D}

/-- **Lemma 1.9.2 (iii)**, `⇒` (p. 53; Egorov's theorem): for sequences, outer almost sure
convergence implies almost uniform convergence. The book assumes `X` Borel measurable; the
proof does not use it. -/
theorem TendstoOuterAS.tendstoAlmostUniformly [IsFiniteMeasure μ]
    (h : TendstoOuterAS μ X atTop X₀) : TendstoAlmostUniformly μ X atTop X₀ := by
  rw [tendstoOuterAS_iff_ae_tendsto] at h
  set c : ℕ → Ω → ℝ≥0∞ := fun n => measurableCover μ (fun ω => edist (X n ω) (X₀ ω)) with hc
  have hcm : ∀ n, Measurable (c n) := fun n => measurable_measurableCover _ _
  set B : ℕ → ℕ → Set Ω := fun k n => ⋃ m, ⋃ (_ : n ≤ m), {ω | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < c m ω}
    with hB
  have hBm : ∀ k n, MeasurableSet (B k n) := fun k n =>
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (hcm m)
  have hBanti : ∀ k, Antitone (B k) := fun k n n' hnn' ω hω => by
    simp only [hB, mem_iUnion] at hω ⊢
    obtain ⟨m, hm, h⟩ := hω
    exact ⟨m, hnn'.trans hm, h⟩
  have hBnull : ∀ k, μ (⋂ n, B k n) = 0 := by
    intro k
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
    intro ht
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 _ (inv_natSucc_pos k))
    have := mem_iInter.1 hω N
    simp only [hB, mem_iUnion, mem_ofPred_eq] at this
    obtain ⟨m, hm, hlt⟩ := this
    exact lt_asymm (hN m hm) hlt
  have hBlim : ∀ k, Tendsto (fun n => μ (B k n)) atTop (𝓝 0) := fun k => by
    have := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hBm k n).nullMeasurableSet)
      (hBanti k) ⟨0, measure_ne_top _ _⟩
    rwa [hBnull k] at this
  intro ε hε
  obtain ⟨δ, hδpos, hδsum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.ofReal_pos.2 hε).ne' ℕ
  have hex : ∀ k, ∃ n, μ (B k n) < δ k := fun k =>
    ((tendsto_order.1 (hBlim k)).2 _ (by exact_mod_cast hδpos k)).exists
  choose N hN using hex
  refine ⟨(⋃ k, B k (N k))ᶜ, (MeasurableSet.iUnion fun k => hBm k (N k)).compl, ?_, ?_⟩
  · rw [compl_compl]
    calc μ (⋃ k, B k (N k)) ≤ ∑' k, μ (B k (N k)) := measure_iUnion_le _
      _ ≤ ∑' k, (δ k : ℝ≥0∞) := tsum_le_tsum fun k => (hN k).le
      _ ≤ ENNReal.ofReal ε := hδsum.le
  · rw [EMetric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨k, hk⟩ := exists_inv_natSucc_lt hη
    filter_upwards [eventually_ge_atTop (N k)] with n hn ω hω
    simp only [mem_compl_iff, mem_iUnion, not_exists] at hω
    have h1 := hω k
    simp only [hB, mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at h1
    calc edist (X₀ ω) (X n ω) = edist (X n ω) (X₀ ω) := edist_comm _ _
      _ ≤ c n ω := le_measurableCover μ (fun ω => edist (X n ω) (X₀ ω)) ω
      _ ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := h1 n hn
      _ < η := hk

/-- **Lemma 1.9.2 (iii)** (p. 53; Egorov's theorem): for sequences, `Xn →as* X` iff `Xn →au X`.
The book assumes `X` Borel measurable; the proof does not use it. -/
theorem tendstoOuterAS_iff_tendstoAlmostUniformly [IsFiniteMeasure μ] :
    TendstoOuterAS μ X atTop X₀ ↔ TendstoAlmostUniformly μ X atTop X₀ :=
  ⟨TendstoOuterAS.tendstoAlmostUniformly, TendstoAlmostUniformly.tendstoOuterAS⟩

/-- **Lemma 1.9.2 (i)** (p. 53): `Xn →as* X` implies `Xn →P* X`. The book assumes `X` Borel
measurable; the proof does not use it. -/
theorem TendstoOuterAS.tendstoOuterProb [IsFiniteMeasure μ] (h : TendstoOuterAS μ X atTop X₀) :
    TendstoOuterProb μ X atTop X₀ :=
  h.tendstoAlmostUniformly.tendstoOuterProb

/-- **Lemma 1.9.2 (ii)** (p. 53): `Xn →P* X` iff every subsequence `Xn'` has a further
subsequence `Xn''` with `Xn'' →as* X`. The book assumes `X` Borel measurable; the proof does
not use it. -/
theorem tendstoOuterProb_iff_subseq [IsFiniteMeasure μ] :
    TendstoOuterProb μ X atTop X₀ ↔ ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      TendstoOuterAS μ (fun n => X (φ (ψ n))) atTop X₀ := by
  constructor
  · intro h φ hφ
    have hφ' : TendstoOuterProb μ (fun n => X (φ n)) atTop X₀ := fun ε hε =>
      (h ε hε).comp hφ.tendsto_atTop
    rw [tendstoOuterProb_iff_measurableCover] at hφ'
    have hev : ∀ j : ℕ, ∀ᶠ n in atTop, μ {ω | ENNReal.ofReal (1 / ((j : ℝ) + 1)) <
        measurableCover μ (fun ω => edist (X (φ n) ω) (X₀ ω)) ω} < (2⁻¹ : ℝ≥0∞) ^ j :=
      fun j => (tendsto_order.1 (hφ' _ (by positivity))).2 _
        (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) j)
    obtain ⟨ψ, hψ, hψj⟩ := extraction_forall_of_eventually hev
    refine ⟨ψ, hψ, ?_⟩
    rw [tendstoOuterAS_iff_ae_tendsto]
    have hsum : ∑' j : ℕ, μ {ω | ENNReal.ofReal (1 / ((j : ℝ) + 1)) <
        measurableCover μ (fun ω => edist (X (φ (ψ j)) ω) (X₀ ω)) ω} ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_ne_top)
        (tsum_le_tsum fun j => (hψj j).le)
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨J, hJ⟩ := exists_ofReal_one_div_lt hη
    filter_upwards [hω, eventually_ge_atTop J] with j hj hjJ
    simp only [not_lt] at hj
    exact hj.trans (hJ j hjJ).le
  · intro h ε hε
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨φ, hφ, hφ'⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨ψ, -, hψ⟩ := h _ hφ'
    exact ⟨fun n => φ (ψ n), hψ.tendstoOuterProb ε hε⟩

end Sequences

section Nets

variable {μ : Measure Ω} {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
  {X : ι → Ω → D} {X₀ : Ω → D}

/-- **Lemma 1.9.3 (i)** (p. 53), equivalence of the first and third statements, for nets indexed
by a nonempty directed set: `Xα →au X` iff `sup_{β ≥ α} d(Xβ, X) →P* 0`. -/
theorem tendstoAlmostUniformly_iff_sup :
    TendstoAlmostUniformly μ X atTop X₀ ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun α =>
      μ {ω | ENNReal.ofReal ε < ⨆ β ≥ α, edist (X β ω) (X₀ ω)}) atTop (𝓝 0) := by
  constructor
  · intro h ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    by_cases hδt : δ = ⊤
    · exact Eventually.of_forall fun _ => hδt ▸ le_top
    obtain ⟨A, -, hA, hu⟩ := h δ.toReal (ENNReal.toReal_pos hδ.ne' hδt)
    rw [ENNReal.ofReal_toReal hδt] at hA
    obtain ⟨α₀, hα₀⟩ :=
      eventually_atTop.1 (EMetric.tendstoUniformlyOn_iff.1 hu _ (ENNReal.ofReal_pos.2 hε))
    filter_upwards [eventually_ge_atTop α₀] with α hα
    refine (measure_mono fun ω hω => ?_).trans hA
    intro hωA
    simp only [mem_ofPred_eq] at hω
    refine not_lt.2 ?_ hω
    refine iSup₂_le fun β hβ => ?_
    exact (edist_comm (X β ω) (X₀ ω)).trans_le (hα₀ β (hα.trans hβ) ω hωA).le
  · intro h ε hε
    obtain ⟨δ, hδpos, hδsum⟩ :=
      ENNReal.exists_pos_sum_of_countable (ENNReal.ofReal_pos.2 hε).ne' ℕ
    have hex : ∀ k : ℕ, ∃ α, μ {ω | ENNReal.ofReal (1 / ((k : ℝ) + 1)) <
        ⨆ β ≥ α, edist (X β ω) (X₀ ω)} < δ k := fun k =>
      ((tendsto_order.1 (h _ (by positivity))).2 _ (by exact_mod_cast hδpos k)).exists
    choose α hα using hex
    set S : ℕ → Set Ω := fun k => toMeasurable μ {ω | ENNReal.ofReal (1 / ((k : ℝ) + 1)) <
        ⨆ β ≥ α k, edist (X β ω) (X₀ ω)} with hS
    refine ⟨(⋃ k, S k)ᶜ, (MeasurableSet.iUnion fun k => measurableSet_toMeasurable _ _).compl,
      ?_, ?_⟩
    · rw [compl_compl]
      calc μ (⋃ k, S k) ≤ ∑' k, μ (S k) := measure_iUnion_le _
        _ ≤ ∑' k, (δ k : ℝ≥0∞) := tsum_le_tsum fun k => by
            rw [hS, measure_toMeasurable]
            exact (hα k).le
        _ ≤ ENNReal.ofReal ε := hδsum.le
    · rw [EMetric.tendstoUniformlyOn_iff]
      intro η hη
      obtain ⟨J, hJ⟩ := exists_ofReal_one_div_lt hη
      filter_upwards [eventually_ge_atTop (α J)] with β hβ ω hω
      simp only [mem_compl_iff, mem_iUnion, not_exists] at hω
      have h1 : ω ∉ {ω | ENNReal.ofReal (1 / ((J : ℝ) + 1)) <
          ⨆ β ≥ α J, edist (X β ω) (X₀ ω)} := fun h' => hω J (subset_toMeasurable _ _ h')
      simp only [mem_ofPred_eq, not_lt] at h1
      refine (edist_comm (X₀ ω) (X β ω)).trans_lt (lt_of_le_of_lt ?_ (hJ J le_rfl))
      exact (le_iSup₂ (f := fun β (_ : β ≥ α J) => edist (X β ω) (X₀ ω)) β hβ).trans h1

/-- **Lemma 1.9.3 (i)** (p. 53), with the measurable cover of the supremum: `Xα →au X` iff
`(sup_{β ≥ α} d(Xβ, X))* → 0` in probability. This restates the third statement via Lemma 1.2.2.
The book's middle statement (supremum of the covers `d(Xβ, X)*`) is not formalized; the
supremum of covers need not be measurable for uncountable `ι`. -/
theorem tendstoAlmostUniformly_iff_measurableCover_sup [IsFiniteMeasure μ] :
    TendstoAlmostUniformly μ X atTop X₀ ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun α =>
      μ {ω | ENNReal.ofReal ε < measurableCover μ (fun ω => ⨆ β ≥ α, edist (X β ω) (X₀ ω)) ω})
      atTop (𝓝 0) := by
  rw [tendstoAlmostUniformly_iff_sup]
  simp only [← measure_lt_eq_measure_lt_measurableCover]

end Nets

section ContinuousMapping

variable {μ : Measure Ω} [MeasurableSpace D] [OpensMeasurableSpace D] {E : Type*}
  [PseudoMetricSpace E]

/-- The open set `B_r` of points `x` near which `g` oscillates by more than `ε`: there exist `y`,
`z` in the open ball of radius `r` around `x` with `e(g(y), g(z)) > ε` (proof of Theorem 1.9.5,
p. 54, with `r = 1/k`). -/
def oscSet (g : D → E) (ε r : ℝ) : Set D :=
  ⋃ (p : D × D) (_ : ε < dist (g p.1) (g p.2)), Metric.ball p.1 r ∩ Metric.ball p.2 r

omit [MeasurableSpace D] [OpensMeasurableSpace D] in
theorem isOpen_oscSet (g : D → E) (ε r : ℝ) : IsOpen (oscSet g ε r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball.inter Metric.isOpen_ball

omit [MeasurableSpace D] [OpensMeasurableSpace D] in
theorem oscSet_mono (g : D → E) (ε : ℝ) {r r' : ℝ} (h : r' ≤ r) :
    oscSet g ε r' ⊆ oscSet g ε r :=
  iUnion₂_mono fun _ _ => inter_subset_inter (Metric.ball_subset_ball h)
    (Metric.ball_subset_ball h)

omit [MeasurableSpace D] [OpensMeasurableSpace D] in
theorem mem_oscSet_or {g : D → E} {ε r : ℝ} (hr : 0 < r) {x y : D}
    (h : ε < dist (g y) (g x)) : x ∈ oscSet g ε r ∨ r ≤ dist y x := by
  by_contra hc
  push Not at hc
  apply hc.1
  exact mem_iUnion₂.2 ⟨(y, x), h, Metric.mem_ball.2 (by rw [dist_comm]; exact hc.2),
    Metric.mem_ball_self hr⟩

omit [MeasurableSpace D] [OpensMeasurableSpace D] in
/-- Every point of `⋂ₖ B_{1/k}` is a point of discontinuity of `g` (p. 54). -/
theorem iInter_oscSet_subset {g : D → E} {D₀ : Set D} (hg : ∀ x ∈ D₀, ContinuousAt g x)
    {ε : ℝ} (hε : 0 < ε) : (⋂ k : ℕ, oscSet g ε (1 / ((k : ℝ) + 1))) ⊆ D₀ᶜ := by
  intro x hx hxD
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 (hg x hxD) (ε / 2) (half_pos hε)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨p, hp, h1, h2⟩ := mem_iUnion₂.1 (mem_iInter.1 hx k)
  have h1' := hδg ((Metric.mem_ball'.1 h1).trans hk)
  have h2' := hδg ((Metric.mem_ball'.1 h2).trans hk)
  have := dist_triangle_right (g p.1) (g p.2) (g x)
  linarith

theorem tendsto_measure_preimage_oscSet [IsFiniteMeasure μ] {X₀ : Ω → D} (hX₀ : Measurable X₀)
    {g : D → E} {D₀ : Set D} (hg : ∀ x ∈ D₀, ContinuousAt g x) (hD₀ : ∀ᵐ ω ∂μ, X₀ ω ∈ D₀)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ => μ (X₀ ⁻¹' oscSet g ε (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
  have hanti : Antitone fun k : ℕ => X₀ ⁻¹' oscSet g ε (1 / ((k : ℝ) + 1)) :=
    fun k k' hkk' => preimage_mono (oscSet_mono g ε (Nat.one_div_le_one_div hkk'))
  have := tendsto_measure_iInter_atTop (μ := μ)
    (fun k => (hX₀ (isOpen_oscSet g ε _).measurableSet).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h0 : μ (⋂ k : ℕ, X₀ ⁻¹' oscSet g ε (1 / ((k : ℝ) + 1))) = 0 := by
    rw [← preimage_iInter]
    exact measure_mono_null (preimage_mono (iInter_oscSet_subset hg hε)) (ae_iff.1 hD₀)
  rwa [h0] at this

variable {X : ι → Ω → D} {X₀ : Ω → D}

/-- **Theorem 1.9.5 (i)** (continuous mapping, p. 54), for an arbitrary filter: if `g` is
continuous at every point of `D₀`, `X` is Borel measurable and `X ∈ D₀` almost surely, then
`Xα →P* X` implies `g(Xα) →P* g(X)`. The book takes `D₀` Borel with `P(X ∈ D₀) = 1`; here `D₀`
is arbitrary and `X ∈ D₀` almost surely. -/
theorem TendstoOuterProb.comp [IsFiniteMeasure μ] {l : Filter ι}
    (h : TendstoOuterProb μ X l X₀) (hX₀ : Measurable X₀) {g : D → E} {D₀ : Set D}
    (hg : ∀ x ∈ D₀, ContinuousAt g x) (hD₀ : ∀ᵐ ω ∂μ, X₀ ω ∈ D₀) :
    TendstoOuterProb μ (fun i ω => g (X i ω)) l (fun ω => g (X₀ ω)) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨k, hk⟩ :=
    ((tendsto_order.1 (tendsto_measure_preimage_oscSet hX₀ hg hD₀ hε)).2 _ hδ2).exists
  have hr : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  filter_upwards [(tendsto_order.1 (h _ (half_pos hr))).2 _ hδ2] with i hi
  calc μ {ω | ε < dist (g (X i ω)) (g (X₀ ω))}
      ≤ μ (X₀ ⁻¹' oscSet g ε (1 / ((k : ℝ) + 1)) ∪
          {ω | 1 / ((k : ℝ) + 1) / 2 < dist (X i ω) (X₀ ω)}) :=
        measure_mono fun ω hω => (mem_oscSet_or hr hω).imp id fun h' => by
          change 1 / ((k : ℝ) + 1) / 2 < dist (X i ω) (X₀ ω)
          linarith
    _ ≤ _ := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hk.le hi.le
    _ = δ := ENNReal.add_halves δ

/-- **Theorem 1.9.5 (ii)** (continuous mapping, p. 54), for nets indexed by a nonempty directed
set: under the hypotheses of (i), `Xα →au X` implies `g(Xα) →au g(X)`. -/
theorem TendstoAlmostUniformly.comp [IsFiniteMeasure μ] {ι : Type*} [Preorder ι] [Nonempty ι]
    [IsDirected ι (· ≤ ·)] {X : ι → Ω → D} (h : TendstoAlmostUniformly μ X atTop X₀)
    (hX₀ : Measurable X₀) {g : D → E} {D₀ : Set D} (hg : ∀ x ∈ D₀, ContinuousAt g x)
    (hD₀ : ∀ᵐ ω ∂μ, X₀ ω ∈ D₀) :
    TendstoAlmostUniformly μ (fun i ω => g (X i ω)) atTop (fun ω => g (X₀ ω)) := by
  rw [tendstoAlmostUniformly_iff_sup] at h ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨k, hk⟩ :=
    ((tendsto_order.1 (tendsto_measure_preimage_oscSet hX₀ hg hD₀ hε)).2 _ hδ2).exists
  have hr : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  filter_upwards [(tendsto_order.1 (h _ (half_pos hr))).2 _ hδ2] with α hα
  calc μ {ω | ENNReal.ofReal ε < ⨆ β ≥ α, edist (g (X β ω)) (g (X₀ ω))}
      ≤ μ (X₀ ⁻¹' oscSet g ε (1 / ((k : ℝ) + 1)) ∪ {ω | ENNReal.ofReal (1 / ((k : ℝ) + 1) / 2) <
          ⨆ β ≥ α, edist (X β ω) (X₀ ω)}) := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_ofPred_eq] at hω
        obtain ⟨β, hβ'⟩ := lt_iSup_iff.1 hω
        obtain ⟨hβ, hβε⟩ := lt_iSup_iff.1 hβ'
        rw [← lt_dist_iff_ofReal_lt_edist hε.le] at hβε
        refine (mem_oscSet_or hr hβε).imp id fun h' => ?_
        show ENNReal.ofReal (1 / ((k : ℝ) + 1) / 2) < ⨆ β ≥ α, edist (X β ω) (X₀ ω)
        refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun β (_ : β ≥ α) => edist (X β ω) (X₀ ω))
          β hβ)
        rw [← lt_dist_iff_ofReal_lt_edist (by positivity)]
        linarith
    _ ≤ _ := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hk.le hα.le
    _ = δ := ENNReal.add_halves δ

/-- The continuous mapping theorem for outer almost sure convergence of sequences (used in the
proof of Theorem 1.9.6, p. 55), from Theorem 1.9.5 (ii) and Lemma 1.9.2 (iii). -/
theorem TendstoOuterAS.comp [IsFiniteMeasure μ] {X : ℕ → Ω → D}
    (h : TendstoOuterAS μ X atTop X₀) (hX₀ : Measurable X₀) {g : D → E} {D₀ : Set D}
    (hg : ∀ x ∈ D₀, ContinuousAt g x) (hD₀ : ∀ᵐ ω ∂μ, X₀ ω ∈ D₀) :
    TendstoOuterAS μ (fun i ω => g (X i ω)) atTop (fun ω => g (X₀ ω)) :=
  (h.tendstoAlmostUniformly.comp hX₀ hg hD₀).tendstoOuterAS

end ContinuousMapping

section StrongAsymptoticMeasurability

/-- **Strong asymptotic measurability** (p. 55): `f(Xn)* − f(Xn)_* →as 0` for every bounded
continuous `f`. The covers are the library's extended-real `erealCover` and `erealMinorant`;
since the difference is measurable, `→as` is almost everywhere convergence. -/
def StronglyAsymptoticallyMeasurable (μ : Measure Ω) {E : Type*} [TopologicalSpace E]
    (X : ℕ → Ω → E) : Prop :=
  ∀ f : E →ᵇ ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n => erealCover μ (fun ω => (f (X n ω) : EReal)) ω -
    erealMinorant μ (fun ω => (f (X n ω) : EReal)) ω) atTop (𝓝 0)

theorem ereal_sub_le_two_mul {a b : EReal} {y r : ℝ} (ha : a ≤ ((y + r : ℝ) : EReal))
    (hb : ((y - r : ℝ) : EReal) ≤ b) : a - b ≤ ((2 * r : ℝ) : EReal) := by
  calc a - b ≤ ((y + r : ℝ) : EReal) - ((y - r : ℝ) : EReal) := EReal.sub_le_sub ha hb
    _ = ((2 * r : ℝ) : EReal) := by
      rw [← EReal.coe_sub]
      congr 1
      ring

theorem coe_edist_real (a y : ℝ) : ((edist a y : ℝ≥0∞) : EReal) = ((dist a y : ℝ) : EReal) := by
  rw [edist_dist, EReal.coe_ennreal_ofReal, max_eq_left dist_nonneg]

theorem coe_le_add_coe_edist (a y : ℝ) : (a : EReal) ≤ (y : EReal) + (edist a y : EReal) := by
  rw [coe_edist_real, ← EReal.coe_add]
  refine EReal.coe_le_coe_iff.2 ?_
  rw [Real.dist_eq]
  linarith [le_abs_self (a - y)]

theorem coe_add_neg_coe_edist_le (a y : ℝ) : (y : EReal) + -(edist a y : EReal) ≤ (a : EReal) := by
  rw [coe_edist_real, ← EReal.coe_neg, ← EReal.coe_add]
  refine EReal.coe_le_coe_iff.2 ?_
  rw [Real.dist_eq]
  linarith [neg_abs_le (a - y)]

variable {μ : Measure Ω} {X : ℕ → Ω → D} {X₀ : Ω → D}

/-- **Theorem 1.9.6**, (i) `⇔` (ii) (p. 55): `Xn →as* X` iff `Xn →as X` and
`d(Xn, X)* − d(Xn, X)_* →as 0`. The covers are the library's `[0, ∞]`-valued `measurableCover`
and `measurableMinorant`, with truncated subtraction (exact here, since `T_* ≤ T ≤ T*`). The
book's hypotheses that `X` be Borel measurable and separable are not needed for this part. -/
theorem tendstoOuterAS_iff_tendstoAS_and_cover_sub_minorant [IsFiniteMeasure μ] :
    TendstoOuterAS μ X atTop X₀ ↔ TendstoAS μ X atTop X₀ ∧ ∀ᵐ ω ∂μ, Tendsto (fun n =>
      measurableCover μ (fun ω => edist (X n ω) (X₀ ω)) ω -
        measurableMinorant μ (fun ω => edist (X n ω) (X₀ ω)) ω) atTop (𝓝 0) := by
  constructor
  · intro h
    refine ⟨h.tendstoAS, ?_⟩
    rw [tendstoOuterAS_iff_ae_tendsto] at h
    filter_upwards [h] with ω hω
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω (fun _ => zero_le)
      fun n => tsub_le_self
  · rintro ⟨h1, h2⟩
    rw [tendstoOuterAS_iff_ae_tendsto]
    filter_upwards [h1, h2] with ω hω1 hω2
    have hd := tendsto_iff_edist_tendsto_0.1 hω1
    have hm : Tendsto (fun n => measurableMinorant μ (fun ω => edist (X n ω) (X₀ ω)) ω) atTop
        (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd (fun _ => zero_le)
        fun n => measurableMinorant_le μ (fun ω => edist (X n ω) (X₀ ω)) ω
    have := hω2.add hm
    rw [add_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le)
      fun n => le_tsub_add

/-- **Theorem 1.9.6**, (iii) `⇒` (iv) (p. 55), strong asymptotic measurability part: if `Xn` is
strongly asymptotically measurable, so is `d(Xn, s)` for every `s`. -/
theorem StronglyAsymptoticallyMeasurable.comp_dist (h : StronglyAsymptoticallyMeasurable μ X)
    (s : D) : StronglyAsymptoticallyMeasurable μ (fun n ω => dist (X n ω) s) := fun f =>
  h (f.compContinuous ⟨fun x => dist x s, continuous_id.dist continuous_const⟩)

/-- **Theorem 1.9.6**, (i) `⇒` (iii) (p. 55): for Borel measurable `X`, `Xn →as* X` implies
that `Xn` is strongly asymptotically measurable. (Separability of `X` is not needed.) -/
theorem TendstoOuterAS.stronglyAsymptoticallyMeasurable [MeasurableSpace D]
    [OpensMeasurableSpace D] [IsFiniteMeasure μ] (h : TendstoOuterAS μ X atTop X₀)
    (hX₀ : Measurable X₀) : StronglyAsymptoticallyMeasurable μ X := by
  intro f
  have hf := h.comp hX₀ (g := f) (D₀ := univ) (fun x _ => f.continuous.continuousAt)
    (Eventually.of_forall fun _ => mem_univ _)
  rw [tendstoOuterAS_iff_ae_tendsto] at hf
  set c : ℕ → Ω → ℝ≥0∞ := fun n => measurableCover μ (fun ω => edist (f (X n ω)) (f (X₀ ω)))
    with hc
  set F : ℕ → Ω → EReal := fun n ω => (f (X n ω) : EReal) with hF
  have hY : Measurable fun ω => ((f (X₀ ω) : ℝ) : EReal) :=
    measurable_coe_real_ereal.comp (f.continuous.measurable.comp hX₀)
  have hcm : ∀ n, Measurable fun ω => ((c n ω : ℝ≥0∞) : EReal) := fun n =>
    measurable_coe_ennreal_ereal.comp (measurable_measurableCover _ _)
  have hup : ∀ n, ∀ᵐ ω ∂μ, erealCover μ (F n) ω ≤ (f (X₀ ω) : EReal) + (c n ω : EReal) :=
    fun n => erealCover_ae_le (hY.add (hcm n)) (Eventually.of_forall fun ω =>
      (coe_le_add_coe_edist _ _).trans (add_le_add le_rfl
        (EReal.coe_ennreal_le_coe_ennreal_iff.2
          (le_measurableCover μ (fun ω => edist (f (X n ω)) (f (X₀ ω))) ω))))
  have hlo : ∀ n, ∀ᵐ ω ∂μ, (f (X₀ ω) : EReal) + -(c n ω : EReal) ≤ erealMinorant μ (F n) ω :=
    fun n => ae_le_erealMinorant (hY.add (hcm n).neg) (Eventually.of_forall fun ω =>
      (add_le_add le_rfl (EReal.neg_le_neg_iff.2
        (EReal.coe_ennreal_le_coe_ennreal_iff.2
          (le_measurableCover μ (fun ω => edist (f (X n ω)) (f (X₀ ω))) ω)))).trans
        (coe_add_neg_coe_edist_le _ _))
  have hC : ∀ n, ∀ᵐ ω ∂μ, erealCover μ (F n) ω ≤ ((‖f‖ : ℝ) : EReal) := fun n =>
    erealCover_ae_le measurable_const (Eventually.of_forall fun ω => EReal.coe_le_coe_iff.2 (by
      have := f.norm_coe_le_norm (X n ω)
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self (f (X n ω))]))
  have hC' : ∀ n, ∀ᵐ ω ∂μ, ((-‖f‖ : ℝ) : EReal) ≤ erealMinorant μ (F n) ω := fun n =>
    ae_le_erealMinorant measurable_const (Eventually.of_forall fun ω => EReal.coe_le_coe_iff.2 (by
      have := f.norm_coe_le_norm (X n ω)
      rw [Real.norm_eq_abs] at this
      linarith [neg_abs_le (f (X n ω))]))
  filter_upwards [ae_all_iff.2 hup, ae_all_iff.2 hlo, ae_all_iff.2 hC, ae_all_iff.2 hC', hf]
    with ω h1 h2 h3 h4 h5
  have hu : Tendsto (fun n => ((2 * (c n ω).toReal : ℝ) : EReal)) atTop (𝓝 0) := by
    have h6 : Tendsto (fun n => 2 * (c n ω).toReal) atTop (𝓝 (2 * (0 : ℝ≥0∞).toReal)) :=
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h5).const_mul 2
    simp only [ENNReal.toReal_zero, mul_zero] at h6
    have h7 := (continuous_coe_real_ereal.tendsto 0).comp h6
    rw [EReal.coe_zero] at h7
    exact h7
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => ?_) ?_
  · refine (EReal.sub_nonneg (Or.inl (ne_top_of_le_ne_top (EReal.coe_ne_top _) (h3 n)))
      (Or.inr (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (h4 n)))).2 ?_
    exact erealMinorant_le_erealCover μ _ ω
  · filter_upwards [h5.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hne : c n ω ≠ ⊤ := ne_top_of_lt hn
    have e1 : ((c n ω : ℝ≥0∞) : EReal) = (((c n ω).toReal : ℝ) : EReal) :=
      (EReal.coe_ennreal_toReal hne).symm
    refine ereal_sub_le_two_mul (y := f (X₀ ω)) ?_ ?_
    · rw [EReal.coe_add, ← e1]
      exact h1 n
    · rw [EReal.coe_sub, sub_eq_add_neg, ← e1]
      exact h2 n

end StrongAsymptoticMeasurability

section Counterexample

/-- A measurable set of finite positive Lebesgue measure is never contained in a proper additive
subgroup of `ℝ` (Steinhaus theorem; the step "`K − K` contains an interval" of p. 54). -/
theorem volume_eq_zero_of_subset_addSubgroup {G : AddSubgroup ℝ} (hG : G ≠ ⊤) {S : Set ℝ}
    (hS : MeasurableSet S) (hSG : S ⊆ G) (hfin : volume S ≠ ⊤) : volume S = 0 := by
  by_contra h0
  have hnhds := Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top volume S hS
    (pos_iff_ne_zero.2 h0) hfin
  have hG0 : (G : Set ℝ) ∈ 𝓝 (0 : ℝ) := mem_of_superset hnhds (by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact G.sub_mem (hSG hx) (hSG hy))
  have hopen := AddSubgroup.isOpen_of_mem_nhds G hG0
  have hclopen : IsClopen (G : Set ℝ) := ⟨AddSubgroup.isClosed_of_isOpen G hopen, hopen⟩
  exact hG (SetLike.coe_injective
    ((hclopen.eq_univ ⟨0, G.zero_mem⟩).trans AddSubgroup.coe_top.symm))

/-- `ℝ` is the union of an increasing sequence of proper additive subgroups (p. 54: the
`ℚ`-spans `Cₙ` of the pieces of a Hamel basis). -/
theorem exists_addSubgroup_seq : ∃ C : ℕ → AddSubgroup ℝ, Monotone C ∧ (∀ n, C n ≠ ⊤) ∧
    ∀ x : ℝ, ∃ n, x ∈ C n := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex ℚ ℝ) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Countable (Module.Basis.ofVectorSpaceIndex ℚ ℝ) := Finite.to_countable
    have : Countable ℝ := b.repr.injective.countable
    exact Cardinal.not_countable_real countable_univ
  let e : ℕ ↪ Module.Basis.ofVectorSpaceIndex ℚ ℝ := Infinite.natEmbedding _
  let f : Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℕ := Function.invFun e
  have hf : ∀ n, f (e n) = n := Function.leftInverse_invFun e.injective
  let C : ℕ → AddSubgroup ℝ := fun n => (Submodule.span ℚ (b '' {i | f i ≤ n})).toAddSubgroup
  have hmono : Monotone C := fun n m hnm x hx =>
    Submodule.span_mono (image_mono (show {i | f i ≤ n} ⊆ {i | f i ≤ m} from fun _ hi => Nat.le_trans hi hnm)) hx
  refine ⟨C, hmono, fun n hn => ?_, fun x => ?_⟩
  · have hnot : b (e (n + 1)) ∉ Submodule.span ℚ (b '' {i | f i ≤ n}) :=
      b.linearIndependent.notMem_span_image fun h => by
        simp only [mem_ofPred_eq, hf] at h
        omega
    apply hnot
    have : b (e (n + 1)) ∈ C n := hn ▸ AddSubgroup.mem_top _
    exact this
  · have hx : x ∈ ⨆ n, Submodule.span ℚ (b '' {i | f i ≤ n}) := by
      rw [← Submodule.span_iUnion, ← image_iUnion]
      have : (⋃ n, {i | f i ≤ n}) = univ := eq_univ_of_forall fun i =>
        mem_iUnion.2 ⟨f i, show f i ≤ f i from le_rfl⟩
      rw [this, image_univ, b.span_eq]
      exact Submodule.mem_top
    exact (Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun n m hnm =>
      Submodule.span_mono (image_mono (show {i | f i ≤ n} ⊆ {i | f i ≤ m} from fun _ hi => Nat.le_trans hi hnm)))).1 hx

/-- If `G` is a proper additive subgroup of `ℝ`, then `[0, 1] − G` has outer Lebesgue measure
one (p. 54: `λ_*(Cₙ) = 0`, hence `λ*(Bₙ) = 1`). -/
theorem volume_Icc_diff_addSubgroup {G : AddSubgroup ℝ} (hG : G ≠ ⊤) :
    volume (Icc (0 : ℝ) 1 \ G) = 1 := by
  set M := toMeasurable volume (Icc (0 : ℝ) 1 \ G)
  have h1 : volume (Icc (0 : ℝ) 1 \ M) = 0 := by
    refine volume_eq_zero_of_subset_addSubgroup hG
      (measurableSet_Icc.diff (measurableSet_toMeasurable _ _)) (fun x hx => ?_)
      ((measure_mono sdiff_subset).trans_lt measure_Icc_lt_top).ne
    by_contra hxG
    exact hx.2 (subset_toMeasurable _ _ ⟨hx.1, hxG⟩)
  refine le_antisymm ((measure_mono sdiff_subset).trans (by simp)) ?_
  calc (1 : ℝ≥0∞) = volume (Icc (0 : ℝ) 1) := by simp
    _ ≤ volume (M ∪ (Icc (0 : ℝ) 1 \ M)) := measure_mono fun x hx => by
        by_cases hxM : x ∈ M
        · exact Or.inl hxM
        · exact Or.inr ⟨hx, hxM⟩
    _ ≤ volume M + volume (Icc (0 : ℝ) 1 \ M) := measure_union_le _ _
    _ = volume (Icc (0 : ℝ) 1 \ G) := by rw [h1, add_zero, measure_toMeasurable]

/-- The sets of Counterexample 1.9.4 (p. 54): a decreasing sequence `Bₙ ⊆ [0, 1]` with empty
intersection and `λ*(Bₙ) = 1` for every `n`. -/
theorem exists_antitone_outer_measure_one : ∃ B : ℕ → Set ℝ, Antitone B ∧ (⋂ n, B n) = ∅ ∧
    ∀ n, B n ⊆ Icc 0 1 ∧ volume (B n) = 1 := by
  obtain ⟨C, hCmono, hCne, hCcov⟩ := exists_addSubgroup_seq
  refine ⟨fun n => Icc (0 : ℝ) 1 \ C n, fun n m hnm => sdiff_subset_sdiff_right (hCmono hnm),
    eq_empty_of_forall_notMem fun x hx => ?_, fun n => ⟨sdiff_subset,
      volume_Icc_diff_addSubgroup (hCne n)⟩⟩
  obtain ⟨n, hn⟩ := hCcov x
  exact (mem_iInter.1 hx n).2 hn

/-- **Counterexample 1.9.4** (pp. 53–54): `Xₙ(ω) → 0` for every `ω` does not imply `Xₙ →as* 0`.
On `[0, 1]` with Lebesgue measure (here `ℝ` with Lebesgue measure restricted to `[0, 1]`),
`Xₙ = 1_{Bₙ}` converges to zero everywhere, but not outer almost surely, not almost uniformly
and not in outer probability. -/
theorem exists_tendsto_not_tendstoOuterAS : ∃ X : ℕ → ℝ → ℝ,
    (∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 0)) ∧
    ¬ TendstoOuterAS (volume.restrict (Icc (0 : ℝ) 1)) X atTop (fun _ => 0) ∧
    ¬ TendstoAlmostUniformly (volume.restrict (Icc (0 : ℝ) 1)) X atTop (fun _ => 0) ∧
    ¬ TendstoOuterProb (volume.restrict (Icc (0 : ℝ) 1)) X atTop (fun _ => 0) := by
  obtain ⟨B, hBanti, hBempty, hB⟩ := exists_antitone_outer_measure_one
  set μ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top
  set X : ℕ → ℝ → ℝ := fun n => (B n).indicator fun _ => 1
  have hP : ¬ TendstoOuterProb μ X atTop (fun _ => 0) := by
    intro h
    have hset : ∀ n, {ω | (1 / 2 : ℝ) < dist (X n ω) 0} = B n := fun n => by
      ext ω
      by_cases hω : ω ∈ B n
      · simp only [X, mem_ofPred_eq, indicator_of_mem hω, hω, iff_true, Real.dist_eq, sub_zero,
          abs_one]
        norm_num
      · simp [X, hω]
    have hone : ∀ n, μ {ω | (1 / 2 : ℝ) < dist (X n ω) 0} = 1 := fun n => by
      rw [hset, Measure.restrict_apply' measurableSet_Icc, inter_eq_left.2 (hB n).1, (hB n).2]
    have := h (1 / 2) (by norm_num)
    simp only [hone] at this
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)
  refine ⟨X, fun ω => ?_, fun h => hP h.tendstoOuterProb, fun h => hP h.tendstoOuterProb, hP⟩
  have : ∃ N, ω ∉ B N := by
    by_contra hc
    push Not at hc
    have : ω ∈ ⋂ n, B n := mem_iInter.2 hc
    rw [hBempty] at this
    exact this
  obtain ⟨N, hN⟩ := this
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
  exact (indicator_of_notMem (fun h => hN (hBanti hn h)) _).symm

end Counterexample

end EmpiricalProcess
