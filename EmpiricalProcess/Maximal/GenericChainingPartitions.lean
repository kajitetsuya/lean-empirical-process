/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.GenericChaining

/-!
# Generic chaining with partitions

van der Vaart and Wellner (2023), §2.2.5, pp. 159–161: the partition form of the generic
chaining bound (p. 159), Problems 2.2.18 and 2.2.19 (p. 169), Lemma 2.2.17 (pp. 159–160), and the
comparison, in both directions, of the functional `γ_p(T, d)` (p. 160) with admissible
sequences.

## Main declarations

* `IsNestedLabeling`, `partCell`: a nested sequence of partitions `T = ∪ₖ T_{j,k}`, encoded (as in
  `gammaFunctional`) by labelings `c j : T → ℕ`; `partCell c j t` is the set `Tⱼ(t)`.
* `IsAdmissiblePartition ψ c`, `partitionSum`, `partitionAvg`: `ψ`-admissible partitions and the
  two series of the partition form of the generic chaining bound (p. 159).
* `partPoints`: one point from every partitioning set; `IsAdmissiblePartition.isAdmissibleSeq`,
  `chainSum_partPoints_le`, `chainAvg_partPoints_le`: the resulting sets are `ψ`-admissible and
  the two series of Theorem 2.2.14 are dominated by the partition series (p. 159).
* `IsYoung.exists_genericChaining_partition`, `genericChaining_psiExp_partition`:
  Theorem 2.2.14 with the partition series.
* `exists_powSeq_of_admissible`: Problem 2.2.18; `exists_admissibleSeq_of_pow`: Problem 2.2.19.
* `exists_nestedPartition_psiExp`: **Lemma 2.2.17**; `exists_admissiblePartition_psiExp`: its
  case `r = 4`, the "reversal" of p. 159 (admissible sets give admissible partitions).
* `exists_gammaFunctional_le`: `γ_p(T, d) ≤ K sup_t ∑ⱼ d(t, Tⱼ) 4ʲ` for every
  `ψ_p`-admissible sequence (Lemma 2.2.17 with `r = 2^{1/p}`, p. 160, `p ≥ 1/2`).
* `iInf_chainSum_le_gammaFunctional`: conversely, the infimum over nonempty `ψ_p`-admissible
  sequences of `sup_t ∑ⱼ d(t, Tⱼ) 4ʲ` is at most `2^{1/p} γ_p(T, d)` (chosen points and
  Problem 2.2.19); so the two are equivalent up to constants depending on `p`.
* `genericChaining_psiExp_gammaFunctional`: `‖sup_{s,t} |X_s − X_t|‖_{ψ_p} ≤ 360 C γ_p(T, d)`
  for `p ≥ 1` (Theorem 2.2.14 with the converse comparison).

## Implementation notes

* A partition into at most `N` sets is encoded by a labeling `c j : T → ℕ` whose range has at
  most `N` elements; the sets of the partition are the nonempty fibers. Nestedness says that
  `c (j + 1) s = c (j + 1) t` implies `c j s = c j t`. The number `m_{j,k}` of sets of the
  `(j+1)`st partition contained in `T_{j,k}` is `subCount c j k`, the number of labels of level
  `j + 1` on the fiber `{c j = k}`. In the book `|T₀| = 1`; here the range of `c 0` has at most
  one element (the same for nonempty `T`).
* Lemma 2.2.17 is stated for a `ψ_p`-admissible sequence (`IsAdmissibleSeq (psiExp p)`), i.e.
  with `|T₀| = 1`. The book's hypothesis `|Tⱼ| ≤ ψ_p(4ʲ)` also allows `T₀ = ∅`, in which case
  the right side is infinite. The lemma is proved for `p > 0` and `1 < r ≤ 4`.
* Problems 2.2.18 and 2.2.19 are stated in the book for `1 < r < 4`; here `1 < r ≤ 4`. The
  proof of Problem 2.2.18 needs `|T₀| = 1 ≤ ψ(r)` for the sets `S_i = T₀`, `1 ≤ i ≤ k₁`, which
  the book uses tacitly; without it the problem fails (e.g. `ψ(x) = x²/4`, `r < 2` forces
  `S₁ = ∅`). It is the hypothesis `1 ≤ ψ r` here. The constant is `4 r / (r − 1)` (the book:
  `16 r / (r − 1) + 1`).
* In the proof of Lemma 2.2.17 the rings around the Voronoi centers `t_{j,k}` are formed at
  every level `j ≥ 0` (the book: `j ≥ 1`), with the ring index `2j + 1` for the inner ball
  `R̄_{j,k}`. The book's `diam R̄_{j,k} ≤ r^{−2j} diam T` holds only for `r ≥ 2` (it is applied
  with `r = √2` in Theorem 2.2.19); in general the triangle inequality gives
  `2 r^{−2j−1} diam T`, which is used here and changes only the constant. The `j`th partition
  consists of the intersections of the ring partitions of levels `0, …, j`, and the final
  sequence is shifted by `k`, with the trivial partition at levels `j < k`, as in the book. The
  number of sets is bounded through `∏_{i ≤ j} |Tᵢ| (2i + 2) ≤ e^{a^{j+k}} − 1`, `a = r^p`
  (`exists_prod_exp_le`).
* `γ_p` is the library's `gammaFunctional` (labelings into `ℕ`, at most `e^{2ʲ} − 1` labels at
  level `j`, weights `2^{j/p}`); Lemma 2.2.17 with `r = 2^{1/p}` is the bound
  `exists_gammaFunctional_le`, which needs `r ≤ 4`, i.e. `p ≥ 1/2`.
* Proposition 2.2.18 (cited from Talagrand (2014), not used in the proof of Theorem 2.2.19):
  the lower inequality is in `EmpiricalProcess.Maximal.MajorizingMeasureLower` and
  `EmpiricalProcess.Maximal.MajorizingMeasureGeneral`. Theorem 2.2.19 and Problem 2.2.25 are in
  `EmpiricalProcess.Maximal.GenericChainingTwoMetrics`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ψ φ : ℝ → ℝ}

/-! ### Nested partitions and the partition form of the generic chaining bound (p. 159) -/

section Partitions

variable {T : Type*} [PseudoEMetricSpace T]

/-- The set `Tⱼ(t)` of the `j`th partition that contains `t`, for partitions encoded by the
fibers of labelings `c j : T → ℕ`. -/
def partCell (c : ℕ → T → ℕ) (j : ℕ) (t : T) : Set T := {s | c j s = c j t}

omit [PseudoEMetricSpace T] in
theorem mem_partCell (c : ℕ → T → ℕ) (j : ℕ) (t : T) : t ∈ partCell c j t := rfl

/-- The partitions encoded by the labelings `c j` are nested: every set of the `(j+1)`st
partition is contained in a set of the `j`th partition. -/
def IsNestedLabeling (c : ℕ → T → ℕ) : Prop :=
  ∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t

/-- A nested sequence of partitions is `ψ`-admissible (p. 159) if the `0`th partition has (at
most) one set and the `j`th partition has at most `ψ(4ʲ)` sets, for `j ≥ 1`. -/
def IsAdmissiblePartition (ψ : ℝ → ℝ) (c : ℕ → T → ℕ) : Prop :=
  IsNestedLabeling c ∧ (range (c 0)).encard ≤ 1 ∧
    ∀ j, 1 ≤ j → ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (ψ (4 ^ j))

/-- The first series of the generic chaining bound (p. 159): `∑ⱼ diam(Tⱼ(t)) 4ʲ`. -/
noncomputable def partitionSum (c : ℕ → T → ℕ) (t : T) : ℝ≥0∞ :=
  ∑' j, ediam (partCell c j t) * 4 ^ j

/-- The number `m_{j,k}` of sets of the `(j+1)`st partition contained in `T_{j,k}` (p. 159): the
number of labels of level `j + 1` taken on the fiber `{c j = k}`. -/
noncomputable def subCount (c : ℕ → T → ℕ) (j k : ℕ) : ℕ∞ :=
  (c (j + 1) '' {s | c j s = k}).encard

/-- The second series of the generic chaining bound (p. 159):
`∑ⱼ ψ(4ʲ⁺¹)⁻¹ ∑ₖ m_{j,k} diam(T_{j,k}) 4ʲ` (labels `k` outside the range of `c j` contribute
zero). -/
noncomputable def partitionAvg (ψ : ℝ → ℝ) (c : ℕ → T → ℕ) : ℝ≥0∞ :=
  ∑' j, (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ *
    ∑' k : ℕ, (subCount c j k : ℝ≥0∞) * ediam {s | c j s = k} * 4 ^ j

/-- A chosen point of the partitioning set with label `k`. -/
noncomputable def partRep (c : ℕ → T → ℕ) (j : ℕ) (k : range (c j)) : T :=
  Classical.choose k.2

omit [PseudoEMetricSpace T] in
theorem partRep_spec (c : ℕ → T → ℕ) (j : ℕ) (k : range (c j)) : c j (partRep c j k) = k :=
  Classical.choose_spec k.2

omit [PseudoEMetricSpace T] in
theorem partRep_injective (c : ℕ → T → ℕ) (j : ℕ) : Function.Injective (partRep c j) :=
  fun k k' h => Subtype.ext (by rw [← partRep_spec c j k, ← partRep_spec c j k', h])

/-- The set `Tⱼ` obtained by choosing exactly one point from each set of the `j`th partition
(p. 159). -/
noncomputable def partPoints (c : ℕ → T → ℕ) (j : ℕ) : Set T := range (partRep c j)

omit [PseudoEMetricSpace T] in
theorem encard_partPoints (c : ℕ → T → ℕ) (j : ℕ) :
    (partPoints c j).encard = (range (c j)).encard :=
  (partRep_injective c j).encard_range

omit [PseudoEMetricSpace T] in
theorem partPoints_nonempty [Nonempty T] (c : ℕ → T → ℕ) (j : ℕ) : (partPoints c j).Nonempty :=
  ⟨_, mem_range_self (⟨c j (Classical.arbitrary T), mem_range_self _⟩ : range (c j))⟩

theorem infEDist_partPoints_le (c : ℕ → T → ℕ) (j : ℕ) (t : T) :
    infEDist t (partPoints c j) ≤ ediam (partCell c j t) := by
  set k : range (c j) := ⟨c j t, mem_range_self t⟩
  calc infEDist t (partPoints c j) ≤ edist t (partRep c j k) :=
        infEDist_le_edist_of_mem (mem_range_self k)
    _ ≤ ediam (partCell c j t) :=
        edist_le_ediam_of_mem (mem_partCell c j t) (partRep_spec c j k)

omit [PseudoEMetricSpace T] in
/-- The sets `Tⱼ` of points chosen from `ψ`-admissible partitions are `ψ`-admissible (p. 159). -/
theorem IsAdmissiblePartition.isAdmissibleSeq [Nonempty T] {c : ℕ → T → ℕ}
    (hc : IsAdmissiblePartition ψ c) : IsAdmissibleSeq ψ (partPoints c) := by
  refine ⟨le_antisymm ?_ ?_, fun j hj => ?_⟩
  · rw [encard_partPoints]; exact hc.2.1
  · exact Order.one_le_iff_pos.2 (Set.encard_pos.2 (partPoints_nonempty c 0))
  · rw [encard_partPoints]; exact hc.2.2 j hj

/-- The first series of Theorem 2.2.14 for the chosen points is dominated by the first series of
the partition bound (p. 159). -/
theorem chainSum_partPoints_le (c : ℕ → T → ℕ) (t : T) :
    chainSum (partPoints c) t ≤ partitionSum c t :=
  ENNReal.tsum_le_tsum fun j => mul_le_mul_left (infEDist_partPoints_le c j t) _

omit [PseudoEMetricSpace T] in
theorem card_fiber_partPoints_le (c : ℕ → T → ℕ) (j k : ℕ) :
    ENat.card ((fun u : partPoints c (j + 1) => c j u) ⁻¹' {k}) ≤ subCount c j k := by
  refine Set.encard_le_encard_of_injOn (f := fun u : partPoints c (j + 1) => c (j + 1) u) ?_ ?_
  · intro u hu
    exact ⟨u, hu, rfl⟩
  · rintro ⟨_, a, rfl⟩ - ⟨_, b, rfl⟩ - h
    have h' : (a : ℕ) = b := by
      have := h
      simp only [partRep_spec] at this
      exact this
    have hab : a = b := Subtype.ext h'
    subst hab
    rfl

theorem tsum_infEDist_partPoints_le (c : ℕ → T → ℕ) (j : ℕ) :
    ∑' u : partPoints c (j + 1), infEDist (u : T) (partPoints c j) * 4 ^ j ≤
      ∑' k : ℕ, (subCount c j k : ℝ≥0∞) * ediam {s | c j s = k} * 4 ^ j := by
  set A := partPoints c (j + 1)
  calc ∑' u : A, infEDist (u : T) (partPoints c j) * 4 ^ j
      ≤ ∑' u : A, ediam {s | c j s = c j u} * 4 ^ j :=
        ENNReal.tsum_le_tsum fun u => mul_le_mul_left (infEDist_partPoints_le c j u) _
    _ = ∑' k : ℕ, ∑' u : ((fun u : A => c j u) ⁻¹' {k}),
          ediam {s | c j s = c j (u : A)} * 4 ^ j :=
        (ENNReal.tsum_fiberwise (fun u : A => ediam {s | c j s = c j u} * 4 ^ j) _).symm
    _ = ∑' k : ℕ, ∑' _ : ((fun u : A => c j u) ⁻¹' {k}), ediam {s | c j s = k} * 4 ^ j := by
        refine tsum_congr fun k => tsum_congr fun u => ?_
        have hu : c j ((u : A) : T) = k := u.2
        rw [hu]
    _ = ∑' k : ℕ, (ENat.card ((fun u : A => c j u) ⁻¹' {k}) : ℝ≥0∞) *
          (ediam {s | c j s = k} * 4 ^ j) :=
        tsum_congr fun k => ENNReal.tsum_const _
    _ ≤ _ := ENNReal.tsum_le_tsum fun k => by
        rw [mul_assoc]
        gcongr
        exact card_fiber_partPoints_le c j k

/-- The second series of Theorem 2.2.14 for the chosen points is dominated by the second series
of the partition bound (p. 159). -/
theorem chainAvg_partPoints_le (c : ℕ → T → ℕ) : chainAvg ψ (partPoints c) ≤ partitionAvg ψ c :=
  ENNReal.tsum_le_tsum fun j => mul_le_mul_right (tsum_infEDist_partPoints_le c j) _

end Partitions

/-- **Theorem 2.2.14 with partitions** (p. 159). For `φ`, `ψ` as in Theorem 2.2.14 there is a
constant `K` such that for every separable process on a nonempty semimetric space with
`‖X_s − X_t‖_ψ ≤ C d(s, t)` and every `ψ`-admissible sequence of nested partitions,
`‖sup_{s,t} |X_s − X_t|‖_φ ≤ K C (sup_t ∑ⱼ diam(Tⱼ(t)) 4ʲ +
∑ⱼ ψ(4ʲ⁺¹)⁻¹ ∑ₖ m_{j,k} diam(T_{j,k}) 4ʲ)`. The book's generic chaining bound is the infimum of
the right side over admissible partitions. -/
theorem IsYoung.exists_genericChaining_partition (hφ : IsYoung φ) (hψ : IsYoung ψ) {c : ℝ≥0}
    (hc : ChainingCompatible φ ψ c) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] [Nonempty T] (X : T → Ω → ℝ),
      (∀ t, AEMeasurable (X t) μ) →
      ∀ C : ℝ≥0, (∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) μ ≤ C * edist s t) →
      ∀ (D : Set T), D.Countable →
      ((fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) →
      ∀ P : ℕ → T → ℕ, IsAdmissiblePartition ψ P →
      orliczNormENN φ (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) μ ≤
        K * C * ((⨆ t, partitionSum P t) + partitionAvg ψ P) := by
  obtain ⟨K, hK⟩ := hφ.exists_genericChaining hψ hc
  refine ⟨K, fun {Ω} _ μ _ {T} _ _ X hX C hinc D hD hsep P hP => ?_⟩
  refine (hK μ X hX C hinc D hD hsep _ hP.isAdmissibleSeq (partPoints_nonempty P)).trans ?_
  exact mul_le_mul_right (add_le_add (iSup_mono fun t => chainSum_partPoints_le P t)
    (chainAvg_partPoints_le P)) _

/-- **Theorem 2.2.14 with partitions, exponential case** (p. 159): for `ψ = ψ_p`, `p ≥ 1`, only
the first series is needed: `‖sup_{s,t} |X_s − X_t|‖_{ψ_p} ≤ 180 C sup_t ∑ⱼ diam(Tⱼ(t)) 4ʲ`
for every `ψ_p`-admissible sequence of nested partitions of a nonempty `T`. -/
theorem genericChaining_psiExp_partition {p : ℝ} (hp : 1 ≤ p) {T : Type*} [PseudoEMetricSpace T]
    [Nonempty T] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : T → Ω → ℝ)
    (hX : ∀ t, AEMeasurable (X t) μ) (C : ℝ≥0)
    (hinc : ∀ s t, orliczNorm (psiExp p) (fun ω => X s ω - X t ω) μ ≤ C * edist s t)
    (D : Set T) (hD : D.Countable)
    (hsep : (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
      fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ)
    (P : ℕ → T → ℕ) (hP : IsAdmissiblePartition (psiExp p) P) :
    orliczNormENN (psiExp p) (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) μ ≤
      180 * C * ⨆ t, partitionSum P t :=
  (genericChaining_psiExp hp μ X hX C hinc D hD hsep _ hP.isAdmissibleSeq
    (partPoints_nonempty P)).trans
    (mul_le_mul_right (iSup_mono fun t => chainSum_partPoints_le P t) _)

/-! ### Problems 2.2.18 and 2.2.19: changing the base of the weights -/

section Reindex

variable {r : ℝ}

theorem exists_pow_index (hr : 1 < r) (i : ℕ) : ∃ n, (4 : ℝ) ^ i < r ^ (n + 1) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((4 : ℝ) ^ i) hr
  exact ⟨n, hn.trans_le (pow_le_pow_right₀ hr.le (Nat.le_succ n))⟩

open Classical in
/-- The integer `kᵢ` of the hint to Problem 2.2.18 (p. 169), with `r^{kᵢ} ≤ 4ⁱ < r^{kᵢ+1}`
(for `r > 1`; the value for `r ≤ 1` is irrelevant). -/
noncomputable def powIndex (r : ℝ) (i : ℕ) : ℕ :=
  if h : ∃ n, (4 : ℝ) ^ i < r ^ (n + 1) then Nat.find h else 0

theorem lt_pow_powIndex (hr : 1 < r) (i : ℕ) : (4 : ℝ) ^ i < r ^ (powIndex r i + 1) := by
  classical
  rw [powIndex, dite_eq_left_of_eq_true (eq_true (exists_pow_index hr i))]
  exact Nat.find_spec (exists_pow_index hr i)

theorem pow_powIndex_le (hr : 1 < r) (i : ℕ) : r ^ powIndex r i ≤ (4 : ℝ) ^ i := by
  classical
  rw [powIndex, dite_eq_left_of_eq_true (eq_true (exists_pow_index hr i))]
  set h := exists_pow_index hr i
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · rw [h0, pow_zero]
    exact one_le_pow₀ (by norm_num)
  · have := Nat.find_min h (Nat.sub_lt h0 one_pos)
    rw [show Nat.find h - 1 + 1 = Nat.find h by omega] at this
    exact not_lt.1 this

theorem powIndex_lt_succ (hr : 1 < r) (hr4 : r ≤ 4) (i : ℕ) :
    powIndex r i < powIndex r (i + 1) := by
  by_contra h
  rw [not_lt] at h
  have h1 := lt_pow_powIndex hr (i + 1)
  have h2 : r ^ (powIndex r (i + 1) + 1) ≤ r ^ (powIndex r i + 1) :=
    pow_le_pow_right₀ hr.le (by omega)
  have h3 : r ^ (powIndex r i + 1) ≤ (4 : ℝ) ^ (i + 1) := by
    rw [pow_succ, pow_succ]
    exact mul_le_mul (pow_powIndex_le hr i) hr4 (by linarith) (by positivity)
  linarith

theorem powIndex_strictMono (hr : 1 < r) (hr4 : r ≤ 4) : StrictMono (powIndex r) :=
  strictMono_nat_of_lt_succ (powIndex_lt_succ hr hr4)

theorem powIndex_zero (hr : 1 < r) : powIndex r 0 = 0 := by
  have h1 := pow_powIndex_le hr 0
  rw [pow_zero] at h1
  by_contra h
  exact absurd h1 (not_le.2 (one_lt_pow₀ hr h))

theorem exists_powBlock (hr : 1 < r) (hr4 : r ≤ 4) (i : ℕ) : ∃ j, i ≤ powIndex r (j + 1) :=
  ⟨i, (Nat.le_succ i).trans ((powIndex_strictMono hr hr4).id_le (i + 1))⟩

open Classical in
/-- The index `j` with `k_j < i ≤ k_{j+1}` of the hint to Problem 2.2.18 (`0` for `i = 0`). -/
noncomputable def powBlock (r : ℝ) (i : ℕ) : ℕ :=
  if h : ∃ j, i ≤ powIndex r (j + 1) then Nat.find h else 0

theorem le_powIndex_powBlock (hr : 1 < r) (hr4 : r ≤ 4) (i : ℕ) :
    i ≤ powIndex r (powBlock r i + 1) := by
  classical
  rw [powBlock, dite_eq_left_of_eq_true (eq_true (exists_powBlock hr hr4 i))]
  exact Nat.find_spec (exists_powBlock hr hr4 i)

theorem powIndex_powBlock_lt (hr : 1 < r) (hr4 : r ≤ 4) {i : ℕ} (hb : 1 ≤ powBlock r i) :
    powIndex r (powBlock r i) < i := by
  classical
  rw [powBlock, dite_eq_left_of_eq_true (eq_true (exists_powBlock hr hr4 i))] at hb ⊢
  have := Nat.find_min (exists_powBlock hr hr4 i) (Nat.sub_lt hb one_pos)
  set m := Nat.find (exists_powBlock hr hr4 i)
  rw [show m - 1 + 1 = m by omega] at this
  exact not_le.1 this

theorem powBlock_zero (hr : 1 < r) (hr4 : r ≤ 4) : powBlock r 0 = 0 := by
  classical
  rw [powBlock, dite_eq_left_of_eq_true (eq_true (exists_powBlock hr hr4 0))]
  exact (Nat.find_eq_zero _).2 (Nat.zero_le _)

variable {T : Type*} [PseudoEMetricSpace T]

/-- **Problem 2.2.19** (p. 169). If `|S₀| = 1`, `|Sⱼ| ≤ ψ(rʲ)` for `j ≥ 1`, `1 < r ≤ 4` and `ψ`
is nondecreasing on `[0, ∞)`, then the sets `Tᵢ = S_{kᵢ}` form a `ψ`-admissible sequence with
`sup_t ∑ᵢ d(t, Tᵢ) 4ⁱ ≤ r sup_t ∑ⱼ d(t, Sⱼ) rʲ` (stated pointwise in `t`). -/
theorem exists_admissibleSeq_of_pow (hψ : MonotoneOn ψ (Ici 0)) (hr : 1 < r) (hr4 : r ≤ 4)
    {S : ℕ → Set T} (hS0 : (S 0).encard = 1)
    (hS : ∀ j, 1 ≤ j → ((S j).encard : ℝ≥0∞) ≤ ENNReal.ofReal (ψ (r ^ j))) :
    IsAdmissibleSeq ψ (fun i => S (powIndex r i)) ∧
      ∀ t, chainSum (fun i => S (powIndex r i)) t ≤
        ENNReal.ofReal r * ∑' j, infEDist t (S j) * ENNReal.ofReal r ^ j := by
  have hr0 : 0 ≤ r := by linarith
  refine ⟨⟨by simpa only [powIndex_zero hr] using hS0, fun i hi => ?_⟩, fun t => ?_⟩
  · have hk : i ≤ powIndex r i := (powIndex_strictMono hr hr4).id_le i
    refine (hS _ (hi.trans hk)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact hψ (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) (pow_powIndex_le hr i)
  · calc chainSum (fun i => S (powIndex r i)) t
        = ∑' i, infEDist t (S (powIndex r i)) * 4 ^ i := rfl
      _ ≤ ∑' i, ENNReal.ofReal r *
            (infEDist t (S (powIndex r i)) * ENNReal.ofReal r ^ powIndex r i) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          rw [mul_left_comm]
          refine mul_le_mul_right ?_ _
          rw [four_pow_eq_ofReal, ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul hr0,
            ← pow_succ']
          exact ENNReal.ofReal_le_ofReal (lt_pow_powIndex hr i).le
      _ = ENNReal.ofReal r *
            ∑' i, infEDist t (S (powIndex r i)) * ENNReal.ofReal r ^ powIndex r i :=
          ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
          (powIndex_strictMono hr hr4).injective
          (fun j => infEDist t (S j) * ENNReal.ofReal r ^ j)) _

theorem tsum_pow_powBlock_fiber_le (hr : 1 < r) (hr4 : r ≤ 4) (j : ℕ) :
    ∑' i : (powBlock r ⁻¹' {j}), ENNReal.ofReal r ^ (i : ℕ) ≤
      ENNReal.ofReal (4 * r / (r - 1)) * 4 ^ j := by
  have hr0 : 0 ≤ r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  set n := powIndex r (j + 1) + 1
  have hsub : powBlock r ⁻¹' {j} ⊆ ↑(Finset.range n) := by
    intro i hi
    have hi' : powBlock r i = j := hi
    have := le_powIndex_powBlock hr hr4 i
    rw [hi'] at this
    simp only [Finset.coe_range, mem_Iio]
    omega
  calc ∑' i : (powBlock r ⁻¹' {j}), ENNReal.ofReal r ^ (i : ℕ)
      ≤ ∑' i : (↑(Finset.range n) : Set ℕ), ENNReal.ofReal r ^ (i : ℕ) :=
        ENNReal.tsum_mono_subtype _ hsub
    _ = ∑ i ∈ Finset.range n, ENNReal.ofReal r ^ i := Finset.tsum_subtype _ _
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, r ^ i) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
        exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_pow hr0 i).symm
    _ ≤ ENNReal.ofReal (4 * r / (r - 1) * 4 ^ j) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [geom_sum_eq hr.ne' n]
        have h1 : r ^ n ≤ r * 4 ^ (j + 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_powIndex_le hr (j + 1)) hr0
        calc (r ^ n - 1) / (r - 1) ≤ r ^ n / (r - 1) :=
              div_le_div_of_nonneg_right (by linarith) hr1.le
          _ ≤ r * 4 ^ (j + 1) / (r - 1) := div_le_div_of_nonneg_right h1 hr1.le
          _ = 4 * r / (r - 1) * 4 ^ j := by rw [pow_succ]; ring
    _ = ENNReal.ofReal (4 * r / (r - 1)) * 4 ^ j := by
        rw [ENNReal.ofReal_mul (by positivity), four_pow_eq_ofReal]

/-- **Problem 2.2.18** (p. 169). If `T₀, T₁, …` is `ψ`-admissible, `1 < r ≤ 4`, `ψ` is
nondecreasing on `[0, ∞)` and `ψ(r) ≥ 1`, then the sets `Sᵢ = T_{j(i)}`, with `j(i)` the index
such that `k_j < i ≤ k_{j+1}`, satisfy `|S₀| = 1`, `|Sᵢ| ≤ ψ(rⁱ)` for `i ≥ 1`, and
`∑ᵢ d(t, Sᵢ) rⁱ ≤ (4 r / (r − 1)) ∑ⱼ d(t, Tⱼ) 4ʲ` for every `t`. -/
theorem exists_powSeq_of_admissible (hψ : MonotoneOn ψ (Ici 0)) (hr : 1 < r) (hr4 : r ≤ 4)
    (hψr : 1 ≤ ψ r) {S : ℕ → Set T} (hS : IsAdmissibleSeq ψ S) :
    (S (powBlock r 0)).encard = 1 ∧
      (∀ i, 1 ≤ i → ((S (powBlock r i)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (ψ (r ^ i))) ∧
      ∀ t, ∑' i, infEDist t (S (powBlock r i)) * ENNReal.ofReal r ^ i ≤
        ENNReal.ofReal (4 * r / (r - 1)) * chainSum S t := by
  have hr0 : 0 ≤ r := by linarith
  refine ⟨by rw [powBlock_zero hr hr4]; exact hS.1, fun i hi => ?_, fun t => ?_⟩
  · rcases Nat.eq_zero_or_pos (powBlock r i) with h0 | h0
    · rw [h0, hS.1]
      have : ψ r ≤ ψ (r ^ i) := hψ (mem_Ici.2 hr0) (mem_Ici.2 (by positivity))
        (le_self_pow₀ hr.le (by omega))
      simp only [ENat.toENNReal_one]
      exact ENNReal.one_le_ofReal.2 (hψr.trans this)
    · refine (hS.2 _ h0).trans (ENNReal.ofReal_le_ofReal ?_)
      have hlt := powIndex_powBlock_lt hr hr4 h0
      refine hψ (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) ?_
      exact (lt_pow_powIndex hr _).le.trans (pow_le_pow_right₀ hr.le (by omega))
  · set g : ℕ → ℝ≥0∞ := fun j => infEDist t (S j)
    calc ∑' i, infEDist t (S (powBlock r i)) * ENNReal.ofReal r ^ i
        = ∑' j, ∑' i : (powBlock r ⁻¹' {j}), g (powBlock r i) * ENNReal.ofReal r ^ (i : ℕ) :=
          (ENNReal.tsum_fiberwise (fun i => g (powBlock r i) * ENNReal.ofReal r ^ i) _).symm
      _ = ∑' j, g j * ∑' i : (powBlock r ⁻¹' {j}), ENNReal.ofReal r ^ (i : ℕ) := by
          refine tsum_congr fun j => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun i => ?_
          have hi : powBlock r (i : ℕ) = j := i.2
          rw [hi]
      _ ≤ ∑' j, g j * (ENNReal.ofReal (4 * r / (r - 1)) * 4 ^ j) :=
          ENNReal.tsum_le_tsum fun j => mul_le_mul_right (tsum_pow_powBlock_fiber_le hr hr4 j) _
      _ = ENNReal.ofReal (4 * r / (r - 1)) * chainSum S t := by
          rw [chainSum, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun j => by ring

end Reindex

/-! ### Lemma 2.2.17 -/

section Counting

/-- The counting step of the proof of Lemma 2.2.17 (p. 160): for `a > 1` there is `k` with
`∏_{i ≤ n} e^{aⁱ} (2i + 2) ≤ e^{a^{n+k}} − 1` for every `n`. (The book bounds the product by
`e^{c a^n} − 1` and then chooses `k` with `c a^{−k} ≤ 1`.) -/
theorem exists_prod_exp_le {a : ℝ} (ha : 1 < a) : ∃ k : ℕ, ∀ n : ℕ,
    ∏ i ∈ Finset.range (n + 1), (Real.exp (a ^ i) * (2 * (i : ℝ) + 2)) ≤
      Real.exp (a ^ (n + k)) - 1 := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  obtain ⟨C, hC⟩ := (tendsto_pow_const_div_const_pow_of_one_lt 2 ha).bddAbove_range
  have hC' : ∀ n : ℕ, (n : ℝ) ^ 2 ≤ C * a ^ n := fun n => by
    have h : (n : ℝ) ^ 2 / a ^ n ≤ C := hC (mem_range_self n)
    rwa [div_le_iff₀ (pow_pos ha0 n)] at h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (a / (a - 1) + 2 * C * a + 1) ha
  refine ⟨k, fun n => ?_⟩
  have hsum1 : ∑ i ∈ Finset.range (n + 1), a ^ i ≤ a ^ (n + 1) / (a - 1) := by
    rw [geom_sum_eq ha.ne' (n + 1)]
    exact div_le_div_of_nonneg_right (by linarith) ha1.le
  have hsum2 : ∑ i ∈ Finset.range (n + 1), (2 * (i : ℝ) + 1) ≤ 2 * C * a ^ (n + 1) := by
    calc ∑ i ∈ Finset.range (n + 1), (2 * (i : ℝ) + 1)
        ≤ (Finset.range (n + 1)).card • (2 * (n : ℝ) + 1) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
          have : (i : ℝ) ≤ n := by
            exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          linarith
      _ = ((n : ℝ) + 1) * (2 * n + 1) := by
          rw [Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ 2) := by
          push_cast
          nlinarith
      _ ≤ 2 * (C * a ^ (n + 1)) := by
          gcongr
          exact hC' (n + 1)
      _ = 2 * C * a ^ (n + 1) := by ring
  have hE : ∑ i ∈ Finset.range (n + 1), a ^ i + ∑ i ∈ Finset.range (n + 1), (2 * (i : ℝ) + 1) ≤
      a ^ (n + k) - 1 := by
    have h1 : (1 : ℝ) ≤ a ^ n := one_le_pow₀ ha.le
    have h2 : a ^ (n + 1) / (a - 1) + 2 * C * a ^ (n + 1) = a ^ n * (a / (a - 1) + 2 * C * a) := by
      rw [pow_succ]
      ring
    have h3 : a ^ n * (a / (a - 1) + 2 * C * a + 1) ≤ a ^ n * a ^ k :=
      mul_le_mul_of_nonneg_left hk.le (by positivity)
    rw [← pow_add] at h3
    nlinarith
  calc ∏ i ∈ Finset.range (n + 1), (Real.exp (a ^ i) * (2 * (i : ℝ) + 2))
      ≤ ∏ i ∈ Finset.range (n + 1), (Real.exp (a ^ i) * Real.exp (2 * (i : ℝ) + 1)) := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        gcongr
        have := Real.add_one_le_exp (2 * (i : ℝ) + 1)
        linarith
    _ = Real.exp (∑ i ∈ Finset.range (n + 1), a ^ i +
          ∑ i ∈ Finset.range (n + 1), (2 * (i : ℝ) + 1)) := by
        rw [Real.exp_add, Real.exp_sum, Real.exp_sum, Finset.prod_mul_distrib]
    _ ≤ Real.exp (a ^ (n + k) - 1) := Real.exp_le_exp.2 hE
    _ ≤ Real.exp (a ^ (n + k)) - 1 := by
        have hy : 1 ≤ a ^ (n + k) := one_le_pow₀ ha.le
        have he : 2 ≤ Real.exp 1 := by
          have := Real.add_one_le_exp 1
          linarith
        have h1 : 1 ≤ Real.exp (a ^ (n + k) - 1) := Real.one_le_exp (by linarith)
        have : Real.exp (a ^ (n + k)) = Real.exp (a ^ (n + k) - 1) * Real.exp 1 := by
          rw [← Real.exp_add, sub_add_cancel]
        nlinarith

theorem one_le_psiExp {p x : ℝ} (hp : 0 ≤ p) (hx : 1 ≤ x) : 1 ≤ psiExp p x := by
  unfold psiExp
  have h1 : 1 ≤ x ^ p := Real.one_le_rpow hx hp
  have := Real.add_one_le_exp (x ^ p)
  linarith

theorem psiExp_monotoneOn {p : ℝ} (hp : 0 ≤ p) : MonotoneOn (psiExp p) (Ici 0) := by
  intro x hx y _ hxy
  unfold psiExp
  have := Real.exp_le_exp.2 (Real.rpow_le_rpow (mem_Ici.1 hx) hxy hp)
  linarith

end Counting

section RingPartition

variable {T : Type*} [PseudoEMetricSpace T]

open Classical in
/-- The ring index of the proof of Lemma 2.2.17 (p. 160), for `ρ = r⁻¹` and `D = diam T`: the
`l ∈ {0, …, 2j}` with `ρ^{l+1} D < δ ≤ ρ^l D`, and `2j + 1` (the inner ball `R̄_{j,k}`) if
`δ ≤ ρ^{2j+1} D`. -/
noncomputable def ringIdx (ρ D : ℝ≥0∞) (j : ℕ) (δ : ℝ≥0∞) : ℕ :=
  if h : ∃ l, l ≤ 2 * j ∧ ρ ^ (l + 1) * D < δ then Nat.find h else 2 * j + 1

theorem le_ringIdx {ρ D δ : ℝ≥0∞} (j : ℕ) (hδ : δ ≤ D) : δ ≤ ρ ^ ringIdx ρ D j δ * D := by
  classical
  unfold ringIdx
  split_ifs with h
  · rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
    · rw [h0, pow_zero, one_mul]
      exact hδ
    · have hmin := Nat.find_min h (Nat.sub_lt h0 one_pos)
      have hle := (Nat.find_spec h).1
      rw [show Nat.find h - 1 + 1 = Nat.find h by omega] at hmin
      exact not_lt.1 (not_and.1 hmin (by omega))
  · exact not_lt.1 fun hlt => h ⟨2 * j, le_rfl, hlt⟩

theorem ringIdx_le {ρ D δ w : ℝ≥0∞} (j : ℕ) (hw : w * ρ = 1) :
    ρ ^ ringIdx ρ D j δ * D ≤ w * δ + ρ ^ (2 * j + 1) * D := by
  classical
  unfold ringIdx
  split_ifs with h
  · refine le_add_right ?_
    have hs := (Nat.find_spec h).2
    calc ρ ^ Nat.find h * D = (w * ρ) * (ρ ^ Nat.find h * D) := by rw [hw, one_mul]
      _ = w * (ρ ^ (Nat.find h + 1) * D) := by ring
      _ ≤ w * δ := mul_le_mul_right hs.le w
  · exact le_add_left le_rfl

theorem ringIdx_lt (ρ D δ : ℝ≥0∞) (j : ℕ) : ringIdx ρ D j δ < 2 * j + 2 := by
  classical
  unfold ringIdx
  split_ifs with h
  · have := (Nat.find_spec h).1
    omega
  · omega

omit [PseudoEMetricSpace T] in
theorem exists_injOn_nat {s : Set T} (hs : s.Countable) : ∃ f : T → ℕ, InjOn f s := by
  classical
  have := hs.to_subtype
  obtain ⟨f, hf⟩ := exists_injective_nat s
  refine ⟨fun x => if h : x ∈ s then f ⟨x, h⟩ else 0, fun x hx y hy h => ?_⟩
  simp only [hx, hy, ↓reduceDIte] at h
  exact congrArg Subtype.val (hf h)

/-- The labels of the intersections of the partitions with labels `lab 0, …, lab j`. -/
def cumLabel (lab : ℕ → T → ℕ) : ℕ → T → ℕ
  | 0, t => lab 0 t
  | j + 1, t => Nat.pair (cumLabel lab j t) (lab (j + 1) t)

omit [PseudoEMetricSpace T] in
theorem cumLabel_nested (lab : ℕ → T → ℕ) : IsNestedLabeling (cumLabel lab) := fun j s t h => by
  simp only [cumLabel, Nat.pair_eq_pair] at h
  exact h.1

omit [PseudoEMetricSpace T] in
theorem cumLabel_eq_imp (lab : ℕ → T → ℕ) :
    ∀ j s t, cumLabel lab j s = cumLabel lab j t → lab j s = lab j t
  | 0, _, _, h => h
  | j + 1, s, t, h => by
    simp only [cumLabel, Nat.pair_eq_pair] at h
    exact h.2

omit [PseudoEMetricSpace T] in
theorem encard_range_cumLabel_le (lab : ℕ → T → ℕ) : ∀ j,
    ((range (cumLabel lab j)).encard : ℝ≥0∞) ≤
      ∏ i ∈ Finset.range (j + 1), ((range (lab i)).encard : ℝ≥0∞)
  | 0 => by simp [cumLabel]
  | j + 1 => by
    rw [Finset.prod_range_succ]
    have hsub : range (cumLabel lab (j + 1)) ⊆ (fun q : ℕ × ℕ => Nat.pair q.1 q.2) ''
        (range (cumLabel lab j) ×ˢ range (lab (j + 1))) := by
      rintro _ ⟨t, rfl⟩
      exact ⟨(cumLabel lab j t, lab (j + 1) t), ⟨mem_range_self t, mem_range_self t⟩, rfl⟩
    have h : (range (cumLabel lab (j + 1))).encard ≤
        (range (cumLabel lab j)).encard * (range (lab (j + 1))).encard :=
      ((encard_le_encard hsub).trans (encard_image_le _ _)).trans_eq encard_prod
    refine (ENat.toENNReal_le.2 h).trans ?_
    rw [ENat.toENNReal_mul]
    exact mul_le_mul_left (encard_range_cumLabel_le lab j) _

/-- The partition shifted by `k`: trivial at levels `j < k`, and the `(j − k)`th partition of `c`
at levels `j ≥ k`. -/
def shiftLabel (c : ℕ → T → ℕ) (k j : ℕ) (t : T) : ℕ := if j < k then 0 else c (j - k) t

omit [PseudoEMetricSpace T] in
theorem IsNestedLabeling.shift {c : ℕ → T → ℕ} (hc : IsNestedLabeling c) (k : ℕ) :
    IsNestedLabeling (shiftLabel c k) := by
  intro j s t h
  unfold shiftLabel at h ⊢
  by_cases hj : j < k
  · simp [hj]
  · have hj1 : ¬ (j + 1 < k) := by omega
    simp only [hj1, hj, ↓reduceIte] at h ⊢
    rw [show j + 1 - k = (j - k) + 1 by omega] at h
    exact hc _ _ _ h

/-- `diam T ≤ 2 sup_t d(t, T₀)` if `|T₀| ≤ 1`. -/
theorem ediam_univ_le_two_mul_iSup {A : Set T} (hA : A.encard ≤ 1) :
    ediam (univ : Set T) ≤ 2 * ⨆ t, infEDist t A := by
  refine ediam_le fun x _ y _ => ?_
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · have : ⨆ t, infEDist t (∅ : Set T) = ⊤ := top_unique (le_iSup_of_le x (by simp))
    rw [this, ENNReal.mul_top two_ne_zero]
    exact le_top
  · have hxa : edist x a ≤ infEDist x A := le_infEDist.2 fun b hb => by
      rw [encard_le_one_iff.1 hA a b ha hb]
    have hya : edist a y ≤ infEDist y A := by
      rw [edist_comm]
      exact le_infEDist.2 fun b hb => by rw [encard_le_one_iff.1 hA a b ha hb]
    calc edist x y ≤ edist x a + edist a y := edist_triangle _ _ _
      _ ≤ (⨆ t, infEDist t A) + ⨆ t, infEDist t A :=
          add_le_add (hxa.trans (le_iSup (fun t => infEDist t A) x))
            (hya.trans (le_iSup (fun t => infEDist t A) y))
      _ = 2 * ⨆ t, infEDist t A := (two_mul _).symm

/-- The construction of the proof of Lemma 2.2.17 (p. 160) for finite nonempty sets `Uⱼ`:
Voronoi partitions around the points of `Uⱼ`, split into the rings `R_{j,k,l}` and the inner
balls `R̄_{j,k}`, intersected over the levels `0, …, j` and shifted by `k`. With `w = r` and
`D = diam T`, the `j`th partition has at most one set for `j < k` and at most
`∏_{i ≤ j − k} |Uᵢ| (2i + 2)` sets for `j ≥ k`, and
`∑ⱼ diam(Tⱼ(t)) rʲ ≤ D (∑_{j<k} rʲ + 2 rᵏ ∑ᵢ r^{−2i−1} rⁱ) + 2 r^{k+1} ∑ᵢ d(t, Uᵢ) rⁱ`. -/
theorem exists_ringPartition {r : ℝ} (hr : 1 < r) {U : ℕ → Set T} (hfin : ∀ j, (U j).Finite)
    (hne : ∀ j, (U j).Nonempty) (k : ℕ) :
    ∃ c : ℕ → T → ℕ, IsNestedLabeling c ∧ (∀ j, j < k → (range (c j)).encard ≤ 1) ∧
      (∀ n, ((range (c (n + k))).encard : ℝ≥0∞) ≤
        ∏ i ∈ Finset.range (n + 1), ((U i).encard : ℝ≥0∞) * ((2 * i + 2 : ℕ) : ℝ≥0∞)) ∧
      ∀ t, ∑' j, ediam (partCell c j t) * ENNReal.ofReal r ^ j ≤
        ediam (univ : Set T) * (∑ j ∈ Finset.range k, ENNReal.ofReal r ^ j +
            2 * ENNReal.ofReal r ^ k *
              ∑' i, (ENNReal.ofReal r)⁻¹ ^ (2 * i + 1) * ENNReal.ofReal r ^ i) +
          2 * ENNReal.ofReal r ^ (k + 1) * ∑' i, infEDist t (U i) * ENNReal.ofReal r ^ i := by
  classical
  set w := ENNReal.ofReal r
  set ρ := w⁻¹
  set D := ediam (univ : Set T)
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hw : w * ρ = 1 := ENNReal.mul_inv_cancel hw0 ENNReal.ofReal_ne_top
  choose π hπU hπ using fun j t => (hfin j).isCompact.exists_infEDist_eq_edist (hne j) t
  choose idx hidx using fun j => exists_injOn_nat (hfin j).countable
  set lab : ℕ → T → ℕ := fun j t => Nat.pair (idx j (π j t)) (ringIdx ρ D j (edist t (π j t)))
    with hlab
  refine ⟨shiftLabel (cumLabel lab) k, (cumLabel_nested lab).shift k, fun j hj => ?_,
    fun n => ?_, fun t => ?_⟩
  · refine (encard_le_encard ?_).trans (encard_singleton 0).le
    rintro _ ⟨t, rfl⟩
    simp [shiftLabel, hj]
  · have hrange : range (shiftLabel (cumLabel lab) k (n + k)) = range (cumLabel lab n) := by
      congr 1
      funext t
      simp [shiftLabel]
    rw [hrange]
    refine (encard_range_cumLabel_le lab n).trans (Finset.prod_le_prod fun i _ => ?_)
    have hsub : range (lab i) ⊆ (fun q : ℕ × ℕ => Nat.pair q.1 q.2) ''
        ((idx i '' U i) ×ˢ (↑(Finset.range (2 * i + 2)) : Set ℕ)) := by
      rintro _ ⟨t, rfl⟩
      refine ⟨(idx i (π i t), ringIdx ρ D i (edist t (π i t))),
        ⟨mem_image_of_mem _ (hπU i t), ?_⟩, rfl⟩
      simpa using ringIdx_lt ρ D (edist t (π i t)) i
    have h : (range (lab i)).encard ≤ (U i).encard * ((2 * i + 2 : ℕ) : ℕ∞) := by
      refine ((encard_le_encard hsub).trans (encard_image_le _ _)).trans ?_
      rw [encard_prod, encard_coe_eq_coe_finsetCard, Finset.card_range]
      exact mul_le_mul_left (encard_image_le _ _) _
    refine (ENat.toENNReal_le.2 h).trans_eq ?_
    rw [ENat.toENNReal_mul, ENat.toENNReal_coe]
  · have hcell : ∀ i, ediam (partCell (cumLabel lab) i t) ≤
        2 * (w * infEDist t (U i) + ρ ^ (2 * i + 1) * D) := by
      intro i
      set R := ρ ^ ringIdx ρ D i (edist t (π i t)) * D
      have hsub : ∀ s ∈ partCell (cumLabel lab) i t, edist s (π i t) ≤ R := by
        intro s hs
        have hl : lab i s = lab i t := cumLabel_eq_imp lab i s t hs
        simp only [hlab, Nat.pair_eq_pair] at hl
        have hπst : π i s = π i t := hidx i (hπU i s) (hπU i t) hl.1
        calc edist s (π i t) = edist s (π i s) := by rw [hπst]
          _ ≤ ρ ^ ringIdx ρ D i (edist s (π i s)) * D :=
              le_ringIdx i (edist_le_ediam_of_mem (mem_univ _) (mem_univ _))
          _ = R := by rw [hl.2]
      have hR : R ≤ w * infEDist t (U i) + ρ ^ (2 * i + 1) * D := by
        rw [hπ i t]
        exact ringIdx_le i hw
      refine (ediam_le fun x hx y hy => ?_).trans (mul_le_mul_right hR 2)
      calc edist x y ≤ edist x (π i t) + edist y (π i t) := edist_triangle_right _ _ _
        _ ≤ R + R := add_le_add (hsub x hx) (hsub y hy)
        _ = 2 * R := (two_mul R).symm
    set c := shiftLabel (cumLabel lab) k
    have hshift : ∀ i, partCell c (i + k) t = partCell (cumLabel lab) i t := fun i => by
      ext s
      simp [partCell, c, shiftLabel]
    have hsplit : ∑' j, ediam (partCell c j t) * w ^ j =
        ∑ j ∈ Finset.range k, ediam (partCell c j t) * w ^ j +
          ∑' i, ediam (partCell c (i + k) t) * w ^ (i + k) :=
      (ENNReal.summable.sum_add_tsum_nat_add' (f := fun j => ediam (partCell c j t) * w ^ j)).symm
    have h1 : ∑ j ∈ Finset.range k, ediam (partCell c j t) * w ^ j ≤
        D * ∑ j ∈ Finset.range k, w ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_left (ediam_mono (subset_univ _)) _
    have h2 : ∑' i, ediam (partCell c (i + k) t) * w ^ (i + k) ≤
        ∑' i, 2 * (w * infEDist t (U i) + ρ ^ (2 * i + 1) * D) * w ^ (i + k) :=
      ENNReal.tsum_le_tsum fun i => by
        rw [hshift]
        exact mul_le_mul_left (hcell i) _
    have h3 : ∑' i, 2 * (w * infEDist t (U i) + ρ ^ (2 * i + 1) * D) * w ^ (i + k) =
        D * (2 * w ^ k * ∑' i, ρ ^ (2 * i + 1) * w ^ i) +
          2 * w ^ (k + 1) * ∑' i, infEDist t (U i) * w ^ i := by
      have hpt : ∀ i, 2 * (w * infEDist t (U i) + ρ ^ (2 * i + 1) * D) * w ^ (i + k) =
          2 * w ^ (k + 1) * (infEDist t (U i) * w ^ i) +
            D * (2 * w ^ k) * (ρ ^ (2 * i + 1) * w ^ i) := fun i => by ring
      simp_rw [hpt]
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      ring
    rw [hsplit]
    calc _ ≤ D * ∑ j ∈ Finset.range k, w ^ j +
          (D * (2 * w ^ k * ∑' i, ρ ^ (2 * i + 1) * w ^ i) +
            2 * w ^ (k + 1) * ∑' i, infEDist t (U i) * w ^ i) :=
          add_le_add h1 (h2.trans h3.le)
      _ = _ := by ring

end RingPartition

/-- **Lemma 2.2.17** (pp. 159–160). Let `p > 0` and `1 < r ≤ 4`. There is a constant `K`,
depending only on `p` and `r`, such that for every `ψ_p`-admissible sequence of sets `Tⱼ` in a
semimetric space `T` (`|T₀| = 1`, `|Tⱼ| ≤ ψ_p(4ʲ)`) there is a nested sequence of partitions
`T = ∪ₖ T_{j,k}`, the `j`th consisting of at most `ψ_p(rʲ)` sets, with
`sup_t ∑ⱼ diam(Tⱼ(t)) rʲ ≤ K sup_t ∑ⱼ d(t, Tⱼ) 4ʲ`. -/
theorem exists_nestedPartition_psiExp {p r : ℝ} (hp : 0 < p) (hr : 1 < r) (hr4 : r ≤ 4) :
    ∃ K : ℝ≥0, ∀ {T : Type*} [PseudoEMetricSpace T] (S : ℕ → Set T),
      IsAdmissibleSeq (psiExp p) S →
      ∃ c : ℕ → T → ℕ, IsNestedLabeling c ∧
        (∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (psiExp p (r ^ j))) ∧
        ⨆ t, ∑' j, ediam (partCell c j t) * ENNReal.ofReal r ^ j ≤ K * ⨆ t, chainSum S t := by
  have hr0 : 0 ≤ r := by linarith
  have ha : 1 < r ^ p := Real.one_lt_rpow hr hp
  obtain ⟨k, hk⟩ := exists_prod_exp_le ha
  set w := ENNReal.ofReal r
  set ρ := w⁻¹
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hwρ : w * ρ = 1 := ENNReal.mul_inv_cancel hw0 ENNReal.ofReal_ne_top
  have hρ1 : ρ < 1 := ENNReal.inv_lt_one.2 (ENNReal.one_lt_ofReal.2 hr)
  set G := ∑' i, ρ ^ (2 * i + 1) * w ^ i
  have hG : G ≠ ⊤ := by
    have : G = ρ * (1 - ρ)⁻¹ := by
      rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun i => ?_
      calc ρ ^ (2 * i + 1) * w ^ i = ρ * ρ ^ i * (w * ρ) ^ i := by ring
        _ = ρ * ρ ^ i := by rw [hwρ, one_pow, mul_one]
    rw [this]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hw0)
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hρ1).ne')
  set B : ℝ≥0∞ := 2 * (∑ j ∈ Finset.range k, w ^ j + 2 * w ^ k * G) + 2 * w ^ (k + 1)
  have hB : B ≠ ⊤ := by
    have hw : w ≠ ⊤ := ENNReal.ofReal_ne_top
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun j _ => ENNReal.pow_ne_top hw,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top hw)) hG⟩),
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top hw)⟩
  set A : ℝ≥0∞ := B * ENNReal.ofReal (4 * r / (r - 1))
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top
  refine ⟨A.toNNReal + 1, fun {T} _ S hS => ?_⟩
  have hAK : A ≤ ((A.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hA]
    exact le_self_add
  have hK0 : ((A.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (by positivity)
  have hone : ∀ j : ℕ, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (psiExp p (r ^ j)) := fun j =>
    ENNReal.one_le_ofReal.2 (one_le_psiExp hp.le (one_le_pow₀ hr.le))
  by_cases hall : ∀ j, (S j).Nonempty
  swap
  · refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, fun j => ?_, ?_⟩
    · have h1 : (range fun _ : T => (0 : ℕ)).encard ≤ 1 :=
        (encard_le_encard (range_const_subset)).trans (encard_singleton 0).le
      exact (ENat.toENNReal_le.2 h1).trans (by rw [ENat.toENNReal_one]; exact hone j)
    · rcases isEmpty_or_nonempty T with hT | hT
      · simp
      · obtain ⟨j, hj⟩ := not_forall.1 hall
        rw [not_nonempty_iff_eq_empty] at hj
        have htop : ⨆ t, chainSum S t = ⊤ := by
          refine top_unique (le_iSup_of_le (Classical.arbitrary T) ?_)
          refine le_trans ?_ (ENNReal.le_tsum j)
          rw [hj, infEDist_empty, ENNReal.top_mul (pow_ne_zero _ four_ne_zero)]
        rw [htop, ENNReal.mul_top hK0]
        exact le_top
  · have hψm := psiExp_monotoneOn hp.le
    have hψr : 1 ≤ psiExp p r := one_le_psiExp hp.le hr.le
    obtain ⟨hU0, hUj, hUsum⟩ := exists_powSeq_of_admissible hψm hr hr4 hψr hS
    obtain ⟨c, hnest, hlow, hhigh, hser⟩ := exists_ringPartition hr
      (U := fun i => S (powBlock r i)) (fun i => hS.finite _) (fun i => hall _) k
    refine ⟨c, hnest, fun j => ?_, ?_⟩
    · rcases lt_or_ge j k with hj | hj
      · exact (ENat.toENNReal_le.2 (hlow j hj)).trans
          (by rw [ENat.toENNReal_one]; exact hone j)
      · obtain ⟨n, rfl⟩ : ∃ n, j = n + k := ⟨j - k, by omega⟩
        refine (hhigh n).trans ?_
        have hfac : ∀ i ∈ Finset.range (n + 1),
            ((S (powBlock r i)).encard : ℝ≥0∞) * ((2 * i + 2 : ℕ) : ℝ≥0∞) ≤
              ENNReal.ofReal (Real.exp ((r ^ p) ^ i) * (2 * (i : ℝ) + 2)) := by
          intro i _
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          have h2 : ((2 * i + 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (i : ℝ) + 2) := by
            rw [← ENNReal.ofReal_natCast]
            push_cast
            rfl
          rw [h2]
          refine mul_le_mul_left ?_ _
          rcases Nat.eq_zero_or_pos i with rfl | hi
          · rw [hU0, ENat.toENNReal_one]
            exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
          · refine (hUj i hi).trans (ENNReal.ofReal_le_ofReal ?_)
            rw [psiExp, ← Real.rpow_pow_comm hr0]
            linarith
        calc _ ≤ ∏ i ∈ Finset.range (n + 1),
              ENNReal.ofReal (Real.exp ((r ^ p) ^ i) * (2 * (i : ℝ) + 2)) :=
            Finset.prod_le_prod hfac
          _ = ENNReal.ofReal (∏ i ∈ Finset.range (n + 1),
                (Real.exp ((r ^ p) ^ i) * (2 * (i : ℝ) + 2))) :=
            (ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity).symm
          _ ≤ ENNReal.ofReal (Real.exp ((r ^ p) ^ (n + k)) - 1) :=
            ENNReal.ofReal_le_ofReal (hk n)
          _ = ENNReal.ofReal (psiExp p (r ^ (n + k))) := by
            rw [psiExp, ← Real.rpow_pow_comm hr0]
    · set M := ⨆ t, ∑' i, infEDist t (S (powBlock r i)) * w ^ i
      have hD : ediam (univ : Set T) ≤ 2 * M := by
        refine (ediam_univ_le_two_mul_iSup hU0.le).trans
          (mul_le_mul_right (iSup_mono fun t => ?_) 2)
        refine le_trans ?_ (ENNReal.le_tsum 0)
        rw [pow_zero, mul_one]
      have hM : M ≤ ENNReal.ofReal (4 * r / (r - 1)) * ⨆ t, chainSum S t := by
        refine iSup_le fun t => (hUsum t).trans ?_
        exact mul_le_mul_right (le_iSup (fun t => chainSum S t) t) _
      refine iSup_le fun t => (hser t).trans ?_
      calc ediam (univ : Set T) * (∑ j ∈ Finset.range k, w ^ j + 2 * w ^ k * G) +
            2 * w ^ (k + 1) * ∑' i, infEDist t (S (powBlock r i)) * w ^ i
          ≤ 2 * M * (∑ j ∈ Finset.range k, w ^ j + 2 * w ^ k * G) + 2 * w ^ (k + 1) * M := by
            gcongr
            exact le_iSup (fun t => ∑' i, infEDist t (S (powBlock r i)) * w ^ i) t
        _ = B * M := by ring
        _ ≤ B * (ENNReal.ofReal (4 * r / (r - 1)) * ⨆ t, chainSum S t) :=
            mul_le_mul_right hM B
        _ = A * ⨆ t, chainSum S t := by ring
        _ ≤ _ := mul_le_mul_left hAK _

/-! ### The functional `γ_p(T, d)` and admissible sequences (p. 160) -/

section Gamma

theorem two_rpow_inv_bounds {p : ℝ} (hp : 1 / 2 ≤ p) :
    1 < (2 : ℝ) ^ (1 / p) ∧ (2 : ℝ) ^ (1 / p) ≤ 4 := by
  have hp0 : 0 < p := by linarith
  refine ⟨Real.one_lt_rpow (by norm_num) (by positivity), ?_⟩
  calc (2 : ℝ) ^ (1 / p) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_iff₀ hp0]; linarith)
    _ = 4 := by rw [Real.rpow_two]; norm_num

theorem two_rpow_pow_rpow {p : ℝ} (hp : p ≠ 0) (j : ℕ) :
    (((2 : ℝ) ^ (1 / p)) ^ j) ^ p = 2 ^ j := by
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul (by norm_num),
    show 1 / p * (j : ℝ) * p = (j : ℝ) by field_simp]
  exact Real.rpow_natCast 2 j

theorem ofReal_two_rpow_pow (p : ℝ) (j : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) ^ j = ENNReal.ofReal (2 ^ ((j : ℝ) / p)) := by
  rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by norm_num)]
  congr 2
  ring

variable {T : Type*} [PseudoEMetricSpace T]

/-- **Lemma 2.2.17 for `γ_p`** (p. 160, with `r = 2^{1/p}`): for `p ≥ 1/2` there is a constant
`K` depending only on `p` such that `γ_p(T, d) ≤ K sup_t ∑ⱼ d(t, Tⱼ) 4ʲ` for every
`ψ_p`-admissible sequence `Tⱼ`. -/
theorem exists_gammaFunctional_le {p : ℝ} (hp : 1 / 2 ≤ p) :
    ∃ K : ℝ≥0, ∀ {T : Type*} [PseudoEMetricSpace T] (S : ℕ → Set T),
      IsAdmissibleSeq (psiExp p) S → gammaFunctional T p ≤ K * ⨆ t, chainSum S t := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hr1, hr4⟩ := two_rpow_inv_bounds hp
  obtain ⟨K, hK⟩ := exists_nestedPartition_psiExp hp0 hr1 hr4
  refine ⟨K, fun {T} _ S hS => ?_⟩
  obtain ⟨c, hnest, hcount, hsum⟩ := hK S hS
  have hcount' : ∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1) :=
    fun j => by
      have := hcount j
      rwa [psiExp, two_rpow_pow_rpow hp0.ne' j] at this
  unfold gammaFunctional
  refine le_trans ?_ hsum
  refine iInf_le_of_le c ?_
  refine iInf_le_of_le hnest ?_
  refine iInf_le_of_le hcount' ?_
  refine iSup_mono fun t => ENNReal.tsum_le_tsum fun j => le_of_eq ?_
  rw [ofReal_two_rpow_pow]
  rfl

omit [PseudoEMetricSpace T] in
/-- A set with at most `e − 1 = ψ_p(1)` elements has at most one element. -/
theorem encard_le_one_of_le_exp_one_sub_one {s : Set T}
    (hs : (s.encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1 - 1)) : s.encard ≤ 1 := by
  have hlt : ENNReal.ofReal (Real.exp 1 - 1) < 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
      (by have := Real.exp_one_lt_d9; linarith)
  refine ENat.lt_two_iff.1 (ENat.toENNReal_lt.1 (hs.trans_lt ?_))
  rwa [ENat.toENNReal_ofNat]

/-- The "reversal" of p. 159 (Lemma 2.2.17 with `r = 4`): for `p > 0` there is a constant `K`
such that every `ψ_p`-admissible sequence `Tⱼ` yields a `ψ_p`-admissible sequence of nested
partitions (`IsAdmissiblePartition`, using `ψ_p(1) = e − 1 < 2` at level `0`) with
`sup_t ∑ⱼ diam(Tⱼ(t)) 4ʲ ≤ K sup_t ∑ⱼ d(t, Tⱼ) 4ʲ`. -/
theorem exists_admissiblePartition_psiExp {p : ℝ} (hp : 0 < p) :
    ∃ K : ℝ≥0, ∀ {T : Type*} [PseudoEMetricSpace T] (S : ℕ → Set T),
      IsAdmissibleSeq (psiExp p) S →
      ∃ c : ℕ → T → ℕ, IsAdmissiblePartition (psiExp p) c ∧
        ⨆ t, partitionSum c t ≤ K * ⨆ t, chainSum S t := by
  obtain ⟨K, hK⟩ := exists_nestedPartition_psiExp hp (by norm_num : (1 : ℝ) < 4) le_rfl
  refine ⟨K, fun {T} _ S hS => ?_⟩
  obtain ⟨c, hnest, hcount, hsum⟩ := hK S hS
  have h4 : ENNReal.ofReal 4 = 4 := by norm_num
  refine ⟨c, ⟨hnest, encard_le_one_of_le_exp_one_sub_one ?_, fun j _ => hcount j⟩, ?_⟩
  · have := hcount 0
    rwa [pow_zero, psiExp, Real.one_rpow] at this
  · simpa only [partitionSum, h4] using hsum

/-- The points chosen from a partition of the functional `γ_p` (at most `e^{2ʲ} − 1` sets at
level `j`), relabeled by Problem 2.2.19 with `r = 2^{1/p}`, form a nonempty `ψ_p`-admissible
sequence `Sᵢ` with `sup_t ∑ᵢ d(t, Sᵢ) 4ⁱ ≤ 2^{1/p} sup_t ∑ⱼ diam(Tⱼ(t)) 2^{j/p}`. -/
theorem exists_admissibleSeq_of_gammaPartition {p : ℝ} (hp : 1 / 2 ≤ p) [Nonempty T]
    (c : ℕ → T → ℕ)
    (hcount : ∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1)) :
    ∃ S : ℕ → Set T, IsAdmissibleSeq (psiExp p) S ∧ (∀ j, (S j).Nonempty) ∧
      ⨆ t, chainSum S t ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) *
        ⨆ t, ∑' j : ℕ, ediam {s | c j s = c j t} * ENNReal.ofReal (2 ^ ((j : ℝ) / p)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hr1, hr4⟩ := two_rpow_inv_bounds hp
  set r := (2 : ℝ) ^ (1 / p)
  have hcount' : ∀ j, ((partPoints c j).encard : ℝ≥0∞) ≤ ENNReal.ofReal (psiExp p (r ^ j)) :=
    fun j => by
      rw [encard_partPoints, psiExp, two_rpow_pow_rpow hp0.ne' j]
      exact hcount j
  have hS0 : (partPoints c 0).encard = 1 := by
    refine le_antisymm ?_ (Order.one_le_iff_pos.2 (Set.encard_pos.2 (partPoints_nonempty c 0)))
    rw [encard_partPoints]
    refine encard_le_one_of_le_exp_one_sub_one ?_
    simpa using hcount 0
  obtain ⟨hadm, hsum⟩ := exists_admissibleSeq_of_pow (psiExp_monotoneOn hp0.le) hr1 hr4 hS0
    (fun j _ => hcount' j)
  refine ⟨_, hadm, fun i => partPoints_nonempty c _, ?_⟩
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun t => (hsum t).trans (mul_le_mul_right (ENNReal.tsum_le_tsum fun j => ?_) _)
  rw [ofReal_two_rpow_pow]
  exact mul_le_mul_left (infEDist_partPoints_le c j t) _

/-- **Converse comparison of `γ_p` with admissible sequences** (pp. 159–160): for `p ≥ 1/2` and
nonempty `T`, the infimum over nonempty `ψ_p`-admissible sequences of `sup_t ∑ⱼ d(t, Tⱼ) 4ʲ` is
at most `2^{1/p} γ_p(T, d)` (partitions → chosen points → Problem 2.2.19). Together with
`exists_gammaFunctional_le` the two quantities are equivalent up to constants. -/
theorem iInf_chainSum_le_gammaFunctional {p : ℝ} (hp : 1 / 2 ≤ p) [Nonempty T] :
    ⨅ (S : ℕ → Set T) (_ : IsAdmissibleSeq (psiExp p) S) (_ : ∀ j, (S j).Nonempty),
      ⨆ t, chainSum S t ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) * gammaFunctional T p := by
  obtain ⟨hr1, _⟩ := two_rpow_inv_bounds hp
  have h0 : ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  unfold gammaFunctional
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun c => ?_
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun _ => ?_
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun hcnt => ?_
  obtain ⟨S, hS, hne, hsum⟩ := exists_admissibleSeq_of_gammaPartition hp c hcnt
  refine le_trans ?_ hsum
  refine iInf_le_of_le S ?_
  refine iInf_le_of_le hS ?_
  exact iInf_le_of_le hne le_rfl

/-- **Theorem 2.2.14 with `γ_p`** (pp. 159–160): for `p ≥ 1`, every separable process on a
nonempty semimetric space with `‖X_s − X_t‖_{ψ_p} ≤ C d(s, t)` satisfies
`‖sup_{s,t} |X_s − X_t|‖_{ψ_p} ≤ 360 C γ_p(T, d)`, by `genericChaining_psiExp` and
`iInf_chainSum_le_gammaFunctional`; the constant is `180 · 2^{1/p} ≤ 360` (`180` from
`genericChaining_psiExp`, the library's own). -/
theorem genericChaining_psiExp_gammaFunctional {p : ℝ} (hp : 1 ≤ p) [Nonempty T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : T → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) μ)
    (C : ℝ≥0) (hinc : ∀ s t, orliczNorm (psiExp p) (fun ω => X s ω - X t ω) μ ≤ C * edist s t)
    (D : Set T) (hD : D.Countable)
    (hsep : (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
      fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) :
    orliczNormENN (psiExp p) (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) μ ≤
      360 * C * gammaFunctional T p := by
  have hp0 : 0 < p := by linarith
  have hp2 : 1 / 2 ≤ p := by linarith
  have hr2 : ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) ≤ 2 := by
    have : (2 : ℝ) ^ (1 / p) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_iff₀ hp0]; linarith)
        _ = 2 := Real.rpow_one 2
    calc ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal this
      _ = 2 := by norm_num
  set L := orliczNormENN (psiExp p) (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) μ
  have hS : ∀ S : ℕ → Set T, IsAdmissibleSeq (psiExp p) S → (∀ j, (S j).Nonempty) →
      L ≤ 180 * C * ⨆ t, chainSum S t := fun S hS hne =>
    genericChaining_psiExp hp μ X hX C hinc D hD hsep S hS hne
  have hinf : L ≤ 180 * C * ⨅ (S : ℕ → Set T) (_ : IsAdmissibleSeq (psiExp p) S)
      (_ : ∀ j, (S j).Nonempty), ⨆ t, chainSum S t := by
    rcases eq_or_ne C 0 with hC | hC
    · have htriv : ∀ j, ((range fun _ : T => (0 : ℕ)).encard : ℝ≥0∞) ≤
          ENNReal.ofReal (Real.exp (2 ^ j) - 1) := fun j => by
        have h1 : (range fun _ : T => (0 : ℕ)).encard ≤ 1 :=
          (encard_le_encard (range_const_subset)).trans (encard_singleton 0).le
        refine (ENat.toENNReal_le.2 h1).trans ?_
        rw [ENat.toENNReal_one]
        refine ENNReal.one_le_ofReal.2 ?_
        have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        have := Real.add_one_le_exp ((2 : ℝ) ^ j)
        linarith
      obtain ⟨S, hS', hne, -⟩ := exists_admissibleSeq_of_gammaPartition hp2 _ htriv
      have := hS S hS' hne
      rw [hC, ENNReal.coe_zero, mul_zero, zero_mul] at this
      rw [hC, ENNReal.coe_zero, mul_zero, zero_mul]
      exact this
    · have h0 : (180 * C : ℝ≥0∞) ≠ 0 := mul_ne_zero (by norm_num) (ENNReal.coe_ne_zero.2 hC)
      have ht : (180 * C : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top
      rw [ENNReal.mul_iInf_of_ne h0 ht]
      refine le_iInf fun S => ?_
      rw [ENNReal.mul_iInf_of_ne h0 ht]
      refine le_iInf fun hS' => ?_
      rw [ENNReal.mul_iInf_of_ne h0 ht]
      exact le_iInf fun hne => hS S hS' hne
  calc L ≤ 180 * C * ⨅ (S : ℕ → Set T) (_ : IsAdmissibleSeq (psiExp p) S)
        (_ : ∀ j, (S j).Nonempty), ⨆ t, chainSum S t := hinf
    _ ≤ 180 * C * (ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) * gammaFunctional T p) :=
        mul_le_mul_right (iInf_chainSum_le_gammaFunctional hp2) _
    _ ≤ 180 * C * (2 * gammaFunctional T p) := by gcongr
    _ = 360 * C * gammaFunctional T p := by ring

end Gamma

end EmpiricalProcess
