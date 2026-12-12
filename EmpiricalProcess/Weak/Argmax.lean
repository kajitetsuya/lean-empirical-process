/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Portmanteau
import EmpiricalProcess.Weak.LInfty

/-!
# The argmax continuous mapping theorem

van der Vaart and Wellner (2023), §3.2.1, pp. 393–395: Lemma 3.2.1 (p. 394), Theorem 3.2.2
(argmax continuous mapping, p. 394, proof p. 395) and Corollary 3.2.3 (consistency, p. 395).
The proofs end with "apply the portmanteau theorem"; the direction needed, Theorem 1.3.4
(iii) ⇒ (i) (p. 17) for arbitrary maps, is proved here first.

## Encodings (the library's own conventions)

* **Criterion processes and their restrictions.** A process `Mn` indexed by `H` is a map
  `M i : Ω i → H → ℝ`. "`Mn ⇝ M` in `ℓ^∞(S)`" is stated for given restrictions
  `MS i : Ω i → LInf S` together with the compatibility `MS i ω h = M i ω h` for `h ∈ S`; this
  avoids building elements of `ℓ^∞(S)` from boundedness proofs. In Theorem 3.2.2 the
  restrictions are given for all sets `K ⊆ H` (`MK K`) but are required to agree with `M`
  only on compact `K`, so sample paths need be bounded only on compacta. The limit process
  `M'` lives on a probability space `(Ω', P)` that also carries `ĥ`; the Borel law of its
  restriction is `P.map (MK' K)`, with `MK' K` almost everywhere measurable (the book's
  limits in Definition 1.3.3 are Borel measurable).
* **Near maximization.** `Mn(ĥn) ≥ sup_h Mn(h) − o_P(1)` is written as
  `P*(∃ h, Mn(ĥn) + ε < Mn(h)) → 0` for every `ε > 0`, that is `P*(sup_h Mn(h) − Mn(ĥn) > ε) → 0`
  with the supremum possibly `+∞`. If `Mn(ĥn) ≥ sup_h Mn(h) − Rn` with `Rn → 0` in outer
  probability, this holds, since the event is contained in `{Rn > ε}`.
* **Well-separated maximum** (Lemma 3.2.1). `M(ĥ) > sup_{h ∉ G, h ∈ A} M(h)` is written as
  "there is `δ > 0` with `M(h) ≤ M(ĥ) − δ` for `h ∈ A \ G`" (the two agree, with the supremum
  over the empty set equal to `−∞`).
* **Tightness.** Tightness of `ĥ` is `P(ĥ ∉ K) ≤ ε` for a compact `K`. Uniform tightness of `ĥn`
  (footnote on p. 20, for outer probabilities) is `P*(ĥn ∉ K) ≤ ε` for every `n`; the main
  theorem assumes only `limsup P*(ĥn ∉ K) ≤ ε`, which is all the proof on p. 395 uses.
* **Convergence in outer probability** (Corollary 3.2.3) is `P*(d(θ̂n, θ0) > ε) → 0` for
  every `ε > 0`, and `‖Mn − M‖_K → 0` in outer probability is `P*(∃ θ ∈ K, ε < |Mn(θ) − M(θ)|)
  → 0`.

## Deviations

* `H` is only a topological space (the book: a metric space) in Lemma 3.2.1 and Theorem 3.2.2,
  and the σ-algebra on `H` may be any one containing the open sets (Borel in the book);
  measurability of `ĥ` is with respect to it.
* Lemma 3.2.1 allows convergence in `ℓ^∞(S)` for any `S ⊇ A ∪ B`; the book's case is
  `S = A ∪ B`. This lets Theorem 3.2.2 use `S = A = B = K` without rewriting `K ∪ K`.
* The book proves Lemma 3.2.1 through the continuous mapping theorem for the suprema and
  Slutsky's lemma. Here the event `sup_{F ∩ A} Mn ≥ sup_B Mn − ε` is a closed set `C ε` of
  `ℓ^∞(S)` and the closed-set portmanteau inequality is applied directly, followed by continuity
  of `P` from above as `ε ↓ 0`; no suprema, Slutsky lemma or extended continuous mapping theorem
  is needed.
* Corollary 3.2.3 is proved directly from the deterministic inequalities, not through
  Theorem 3.2.2; in (ii) uniform tightness is again weakened to its `limsup` form.

## Main declarations

* `limsup_outerLIntegral_le_of_forall_isClosed`, `weakConv_of_forall_isClosed`:
  **Theorem 1.3.4 (iii) ⇒ (i)** (p. 17) for arbitrary maps.
* `exists_sep_of_upperSemicontinuous`: on a compact set a unique maximum of an upper
  semicontinuous function is well separated (p. 394, proof on p. 395).
* `limsup_measure_argmax_le`: **Lemma 3.2.1** (p. 394).
* `weakConv_argmax`, `weakConv_argmax_of_uniformlyTight`: **Theorem 3.2.2** (p. 394).
* `tendsto_measure_dist_argmax_of_uniform`, `tendsto_measure_dist_argmax_of_compact`:
  **Corollary 3.2.3** (i), (ii) (p. 395).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Theorem 1.3.4 (iii) ⇒ (i) for arbitrary maps -/

section Portmanteau

/-- Counting the levels `(j + 1) t ≤ y`, `j < k`: the sum of `t` over them is
`t · min(k, ⌊y / t⌋)`. -/
theorem sum_range_ite_le_eq (t y : ℝ≥0) (ht : 0 < t) (k : ℕ) :
    ∑ j ∈ Finset.range k, (if ((j : ℝ≥0) + 1) * t ≤ y then t else 0) =
      ((min k ⌊y / t⌋₊ : ℕ) : ℝ≥0) * t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have key : ((k : ℝ≥0) + 1) * t ≤ y ↔ k + 1 ≤ ⌊y / t⌋₊ := by
      rw [Nat.le_floor_iff (zero_le), le_div_iff₀ ht]
      push_cast
      rfl
    split_ifs with h
    · have := key.1 h
      rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast
      ring
    · have := mt key.2 h
      rw [min_eq_right (by omega), min_eq_right (by omega), add_zero]

/-- The level sum lies below `y`. -/
theorem sum_range_ite_le (t y : ℝ≥0) (ht : 0 < t) (k : ℕ) :
    ∑ j ∈ Finset.range k, (if ((j : ℝ≥0) + 1) * t ≤ y then t else 0) ≤ y := by
  rw [sum_range_ite_le_eq t y ht k]
  calc ((min k ⌊y / t⌋₊ : ℕ) : ℝ≥0) * t ≤ (⌊y / t⌋₊ : ℝ≥0) * t := by
        gcongr
        exact min_le_right _ _
    _ ≤ y := (le_div_iff₀ ht).1 (Nat.floor_le (zero_le))

/-- For `y ≤ k t`, the level sum is within `t` of `y`. -/
theorem le_add_sum_range_ite (t y : ℝ≥0) (ht : 0 < t) (k : ℕ) (hy : y ≤ k * t) :
    y ≤ t + ∑ j ∈ Finset.range k, (if ((j : ℝ≥0) + 1) * t ≤ y then t else 0) := by
  rw [sum_range_ite_le_eq t y ht k]
  have hN : ⌊y / t⌋₊ ≤ k := by
    have h1 : (⌊y / t⌋₊ : ℝ≥0) * t ≤ k * t :=
      ((le_div_iff₀ ht).1 (Nat.floor_le (zero_le))).trans hy
    exact_mod_cast le_of_mul_le_mul_right h1 ht
  rw [min_eq_right hN]
  have h2 := (div_lt_iff₀ ht).1 (Nat.lt_floor_add_one (y / t))
  calc y ≤ (⌊y / t⌋₊ + 1) * t := h2.le
    _ = t + (⌊y / t⌋₊ : ℝ≥0) * t := by ring

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {D : Type*}
  [TopologicalSpace D] [MeasurableSpace D]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω i → D}
  {l : Filter ι} {L : Measure D}

/-- **Theorem 1.3.4, (iii) ⇒ (i), upper half** (p. 17), in `[0, ∞]`-valued form: if
`limsup P*(Xα ∈ F) ≤ L(F)` for every closed `F`, then `limsup E* g(Xα) ≤ ∫ g dL` for every
bounded continuous `g ≥ 0`. The proof approximates `g` from above by `t + Σ_j t 1{g ≥ (j+1)t}`
and from below by `Σ_j t 1{g ≥ (j+1)t}`. -/
theorem limsup_outerLIntegral_le_of_forall_isClosed [OpensMeasurableSpace D]
    (hF : ∀ F : Set D, IsClosed F → limsup (fun i => μ i {ω | X i ω ∈ F}) l ≤ L F)
    (g : D →ᵇ ℝ≥0) :
    limsup (fun i => outerLIntegral (μ i) fun ω => (g (X i ω) : ℝ≥0∞)) l ≤ ∫⁻ x, g x ∂L := by
  rcases l.eq_or_neBot with rfl | hne
  · simp
  set C : ℝ≥0 := nndist g 0 + 1 with hCdef
  have hC : ∀ x, g x ≤ C := fun x =>
    (BoundedContinuousFunction.NNReal.upper_bound g x).trans le_self_add
  have hCpos : 0 < C := add_pos_of_nonneg_of_pos (zero_le) one_pos
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (C / ε)
  have hkpos : (0 : ℝ≥0) < k := (div_pos hCpos hε).trans hk
  set t : ℝ≥0 := C / k with htdef
  have ht : 0 < t := div_pos hCpos hkpos
  have htε : t ≤ ε := by
    rw [htdef, div_le_iff₀ hkpos, mul_comm]
    exact ((div_lt_iff₀ hε).1 hk).le
  have hCk : C = k * t := by
    rw [htdef, mul_div_cancel₀ _ hkpos.ne']
  set F : ℕ → Set D := fun j => {x | ((j : ℝ≥0) + 1) * t ≤ g x} with hFdef
  have hFc : ∀ j, IsClosed (F j) := fun j => isClosed_le continuous_const g.continuous
  have hind : ∀ x, ∑ j ∈ Finset.range k, (F j).indicator (fun _ => (t : ℝ≥0∞)) x =
      ((∑ j ∈ Finset.range k, (if ((j : ℝ≥0) + 1) * t ≤ g x then t else 0) : ℝ≥0) : ℝ≥0∞) := by
    intro x
    rw [ENNReal.ofNNReal_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hFdef]
    split_ifs <;> simp
  have hup : ∀ x, (g x : ℝ≥0∞) ≤
      t + ∑ j ∈ Finset.range k, (F j).indicator (fun _ => (t : ℝ≥0∞)) x := by
    intro x
    rw [hind, ← ENNReal.coe_add]
    exact ENNReal.coe_le_coe.2 (le_add_sum_range_ite t (g x) ht k ((hC x).trans hCk.le))
  have hlow : ∀ x, ∑ j ∈ Finset.range k, (F j).indicator (fun _ => (t : ℝ≥0∞)) x ≤ g x := by
    intro x
    rw [hind]
    exact ENNReal.coe_le_coe.2 (sum_range_ite_le t (g x) ht k)
  -- the bound for each `i`
  have hbound : ∀ i, (outerLIntegral (μ i) fun ω => (g (X i ω) : ℝ≥0∞)) ≤
      t + ∑ j ∈ Finset.range k, (t : ℝ≥0∞) * μ i {ω | X i ω ∈ F j} := by
    intro i
    set U : Ω i → ℝ≥0∞ := fun ω => t + ∑ j ∈ Finset.range k,
      (toMeasurable (μ i) {ω | X i ω ∈ F j}).indicator (fun _ => (t : ℝ≥0∞)) ω
    have hUm : ∀ j, Measurable ((toMeasurable (μ i) {ω | X i ω ∈ F j}).indicator
        (fun _ => (t : ℝ≥0∞))) :=
      fun j => measurable_const.indicator (measurableSet_toMeasurable _ _)
    have hU : Measurable U :=
      measurable_const.add (Finset.measurable_sum _ fun j _ => hUm j)
    calc (outerLIntegral (μ i) fun ω => (g (X i ω) : ℝ≥0∞)) ≤ ∫⁻ ω, U ω ∂μ i := by
          refine outerLIntegral_le_lintegral hU fun ω => (hup (X i ω)).trans ?_
          refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
          by_cases h : X i ω ∈ F j
          · rw [indicator_of_mem h, indicator_of_mem
              (subset_toMeasurable _ _ (show ω ∈ {ω | X i ω ∈ F j} from h))]
          · rw [indicator_of_notMem h]
            exact zero_le
      _ = t + ∑ j ∈ Finset.range k, (t : ℝ≥0∞) * μ i {ω | X i ω ∈ F j} := by
          simp only [U]
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_finsetSum _ fun j _ => hUm j]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]
  calc limsup (fun i => outerLIntegral (μ i) fun ω => (g (X i ω) : ℝ≥0∞)) l
      ≤ limsup (fun i => (t : ℝ≥0∞) +
          ∑ j ∈ Finset.range k, (t : ℝ≥0∞) * μ i {ω | X i ω ∈ F j}) l :=
        limsup_mono_ennreal hbound
    _ ≤ limsup (fun _ => (t : ℝ≥0∞)) l + limsup (fun i =>
          ∑ j ∈ Finset.range k, (t : ℝ≥0∞) * μ i {ω | X i ω ∈ F j}) l :=
        limsup_add_le_ennreal _ _
    _ ≤ t + ∑ j ∈ Finset.range k, limsup (fun i => (t : ℝ≥0∞) * μ i {ω | X i ω ∈ F j}) l := by
        rw [limsup_const]
        exact add_le_add le_rfl (limsup_sum_le_ennreal _ _)
    _ ≤ t + ∑ j ∈ Finset.range k, (t : ℝ≥0∞) * L (F j) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
        rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.coe_ne_top]
        exact mul_le_mul_of_nonneg_left (hF _ (hFc j)) zero_le
    _ = t + ∫⁻ x, ∑ j ∈ Finset.range k, (F j).indicator (fun _ => (t : ℝ≥0∞)) x ∂L := by
        rw [lintegral_finsetSum _ fun j _ =>
          measurable_const.indicator (hFc j).measurableSet]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_indicator_const (hFc j).measurableSet]
    _ ≤ t + ∫⁻ x, g x ∂L := add_le_add le_rfl (lintegral_mono hlow)
    _ ≤ ∫⁻ x, g x ∂L + ε := by
        rw [add_comm]
        exact add_le_add le_rfl (ENNReal.coe_le_coe.2 htε)

/-- **Theorem 1.3.4, (iii) ⇒ (i)** (p. 17) for arbitrary maps: if `L` is a Borel probability
measure and `limsup P*(Xα ∈ F) ≤ L(F)` for every closed `F`, then `Xα ⇝ L`. -/
theorem weakConv_of_forall_isClosed [OpensMeasurableSpace D] [IsProbabilityMeasure L]
    (hF : ∀ F : Set D, IsClosed F → limsup (fun i => μ i {ω | X i ω ∈ F}) l ≤ L F) :
    WeakConv μ X l L := by
  -- the upper half in real form
  have key : ∀ f : D →ᵇ ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, outerExp (μ i) (fun ω => f (X i ω)) < ∫ x, f x ∂L + ε := by
    intro f ε hε
    set c := ‖f‖
    have hfc : ∀ x, 0 ≤ f x + c := fun x => by
      have := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at this
      linarith [neg_abs_le (f x)]
    set g : D →ᵇ ℝ≥0 := (f + BoundedContinuousFunction.const D c).nnrealPart with hgdef
    have hg : ∀ x, (g x : ℝ) = f x + c := fun x => by
      simp [hgdef, BoundedContinuousFunction.nnrealPart_coeFn_eq, Real.coe_toNNReal _ (hfc x)]
    have hEq : ∫ x, (g x : ℝ) ∂L = ∫ x, f x ∂L + c := by
      rw [integral_congr_ae (Eventually.of_forall hg), integral_add (f.integrable L)
        (integrable_const c), integral_const, probReal_univ, one_smul]
    have hnn : 0 ≤ ∫ x, f x ∂L + c := hEq ▸ integral_nonneg fun x => (g x).2
    have hint : ∫⁻ x, g x ∂L = ENNReal.ofReal (∫ x, f x ∂L + c) := by
      rw [← ENNReal.ofReal_toReal (g.lintegral_lt_top_of_nnreal L).ne,
        BoundedContinuousFunction.toReal_lintegral_coe_eq_integral, hEq]
    have hlt : limsup (fun i => outerLIntegral (μ i) fun ω => (g (X i ω) : ℝ≥0∞)) l <
        ENNReal.ofReal (∫ x, f x ∂L + c + ε) := by
      refine (limsup_outerLIntegral_le_of_forall_isClosed hF g).trans_lt ?_
      rw [hint, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      linarith
    filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
    have e1 : outerExp (μ i) (fun ω => f (X i ω)) + c =
        (outerLIntegral (μ i) fun ω => (g (X i ω) : ℝ≥0∞)).toReal := by
      rw [← outerExp_add_const (isBoundedMap_comp f (X i)) c,
        outerExp_eq_toReal_outerLIntegral ((isBoundedMap_comp f (X i)).add_const c)
          (fun ω => hfc _)]
      rfl
    have e2 := ENNReal.toReal_lt_of_lt_ofReal hi
    linarith
  refine fun f => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- the lower half, from the upper half for `-f`
    filter_upwards [key (-f) (∫ x, f x ∂L - a) (by linarith)] with i hi
    have hb := isBoundedMap_comp f (X i)
    have h1 := innerExp_le_outerExp (μ := μ i) hb
    simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg] at hi
    rw [innerExp] at h1
    linarith
  · filter_upwards [key f (a - ∫ x, f x ∂L) (by linarith)] with i hi
    linarith

end Portmanteau

/-! ### Well-separated maxima -/

/-- **A unique maximum on a compact set is well separated** (p. 394, "On compacta, a unique
maximum of an upper semicontinuous function is automatically well separated"; argument in the
proof of Theorem 3.2.2, p. 395): if `f` is upper semicontinuous with `f h < f x` for `h ≠ x`,
`K` is compact and `G` is an open set containing `x`, then `f ≤ f x − δ` on `K \ G` for some
`δ > 0`. The book's sequence argument is replaced by attainment of the maximum of `f` on the
compact set `K \ G`. -/
theorem exists_sep_of_upperSemicontinuous {H : Type*} [TopologicalSpace H] {f : H → ℝ}
    (hf : UpperSemicontinuous f) {x : H} (hmax : ∀ h, h ≠ x → f h < f x) {K : Set H}
    (hK : IsCompact K) {G : Set H} (hG : IsOpen G) (hxG : x ∈ G) :
    ∃ δ > 0, ∀ h ∈ K, h ∉ G → f h ≤ f x - δ := by
  rcases (K \ G).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun h hK' hG' => ?_⟩
    have : h ∈ K \ G := ⟨hK', hG'⟩
    rw [he] at this
    exact absurd this (notMem_empty h)
  · obtain ⟨a, ⟨-, haG⟩, hamax⟩ :=
      (hf.upperSemicontinuousOn (K \ G)).exists_isMaxOn hne (hK.diff hG)
    have hax : a ≠ x := fun h => haG (h ▸ hxG)
    refine ⟨f x - f a, sub_pos.2 (hmax a hax), fun h hK' hG' => ?_⟩
    have := isMaxOn_iff.1 hamax h ⟨hK', hG'⟩
    linarith

/-! ### Lemma 3.2.1 -/

section Argmax

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

/-- **Lemma 3.2.1** (p. 394). Let `Mn`, `M` be processes indexed by a topological space `H`,
`A`, `B ⊆ H`, and suppose that almost surely `M(ĥ) > sup_{h ∈ A \ G} M(h)` for every open `G`
containing `ĥ`. If `Mn(ĥn) ≥ sup_h Mn(h) − o_P(1)` and `Mn ⇝ M` in `ℓ^∞(S)` for some
`S ⊇ A ∪ B` (the book: `S = A ∪ B`), then `limsup P*(ĥn ∈ F ∩ A) ≤ P(ĥ ∈ F ∪ Bᶜ)` for every
closed `F`. Here `P(·)` of a possibly non-measurable set is the outer probability. See the
module docstring for the encoding of the hypotheses. -/
theorem limsup_measure_argmax_le {H : Type*} [TopologicalSpace H] {A B S : Set H}
    (hABS : A ∪ B ⊆ S)
    {M : ∀ i, Ω i → H → ℝ} {MS : ∀ i, Ω i → LInf S}
    (hMS : ∀ i ω (h : S), MS i ω h = M i ω h)
    {M' : Ω' → H → ℝ} {MS' : Ω' → LInf S} (hMS' : ∀ ω (h : S), MS' ω h = M' ω h)
    (hMS'm : AEMeasurable MS' P) (hconv : WeakConv μ MS l (P.map MS'))
    {hn : ∀ i, Ω i → H} {hl : Ω' → H}
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ i {ω | ∃ h, M i ω (hn i ω) + ε < M i ω h}) l (𝓝 0))
    (hsep : ∀ᵐ ω ∂P, ∀ G : Set H, IsOpen G → hl ω ∈ G →
      ∃ δ > 0, ∀ h ∈ A, h ∉ G → M' ω h ≤ M' ω (hl ω) - δ)
    {F : Set H} (hF : IsClosed F) :
    limsup (fun i => μ i {ω | hn i ω ∈ F ∩ A}) l ≤ P {ω | hl ω ∈ F ∪ Bᶜ} := by
  rcases l.eq_or_neBot with rfl | hne
  · simp
  -- `C ε`: the event `sup_{F ∩ A} z ≥ sup_B z − ε`, written without suprema
  set C : ℝ → Set (LInf S) := fun ε => {z | ∀ b : S, (b : H) ∈ B → ∀ η : ℝ, 0 < η →
    ∃ a : S, (a : H) ∈ F ∧ (a : H) ∈ A ∧ z b ≤ z a + ε + η} with hCdef
  have hCc : ∀ ε, IsClosed (C ε) := by
    intro ε
    refine isClosed_of_closure_subset fun z hz => ?_
    intro b hb η hη
    obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 hz (η / 3) (by positivity)
    obtain ⟨a, haF, haA, hwa⟩ := hw b hb (η / 3) (by positivity)
    refine ⟨a, haF, haA, ?_⟩
    rw [dist_eq_norm] at hzw
    have h1 := abs_le.1 ((abs_apply_sub_le z w b).trans hzw.le)
    have h2 := abs_le.1 ((abs_apply_sub_le z w a).trans hzw.le)
    linarith [h1.1, h1.2, h2.1, h2.2]
  have hCmono : ∀ ε ε', ε ≤ ε' → C ε ⊆ C ε' := by
    intro ε ε' hεε' z hz b hb η hη
    obtain ⟨a, haF, haA, h⟩ := hz b hb η hη
    exact ⟨a, haF, haA, by linarith⟩
  -- the event `{ĥn ∈ F ∩ A}` lies in the union of the near-maximization failure and `C ε`
  have hincl : ∀ ε : ℝ, ∀ i, {ω | hn i ω ∈ F ∩ A} ⊆
      {ω | ∃ h, M i ω (hn i ω) + ε < M i ω h} ∪ {ω | MS i ω ∈ C ε} := by
    intro ε i ω hω
    obtain ⟨hωF, hωA⟩ := hω
    by_cases h : ∃ h, M i ω (hn i ω) + ε < M i ω h
    · exact Or.inl h
    · right
      push Not at h
      intro b _ η hη
      refine ⟨⟨hn i ω, hABS (Or.inl hωA)⟩, hωF, hωA, ?_⟩
      rw [hMS, hMS]
      have := h b
      simp only at this ⊢
      linarith
  have hstep : ∀ ε : ℝ, 0 < ε →
      limsup (fun i => μ i {ω | hn i ω ∈ F ∩ A}) l ≤ P (MS' ⁻¹' C ε) := by
    intro ε hε
    calc limsup (fun i => μ i {ω | hn i ω ∈ F ∩ A}) l
        ≤ limsup (fun i => μ i {ω | ∃ h, M i ω (hn i ω) + ε < M i ω h} +
            μ i {ω | MS i ω ∈ C ε}) l :=
          limsup_mono_ennreal fun i => (measure_mono (hincl ε i)).trans (measure_union_le _ _)
      _ ≤ limsup (fun i => μ i {ω | ∃ h, M i ω (hn i ω) + ε < M i ω h}) l +
            limsup (fun i => μ i {ω | MS i ω ∈ C ε}) l := limsup_add_le_ennreal _ _
      _ ≤ 0 + P.map MS' (C ε) :=
          add_le_add (hnear ε hε).limsup_eq.le (hconv.limsup_measure_le_of_isClosed (hCc ε))
      _ = P (MS' ⁻¹' C ε) := by
          rw [zero_add, Measure.map_apply_of_aemeasurable hMS'm (hCc ε).measurableSet]
  -- continuity from above along `ε = 1 / (n + 1)`
  set s : ℕ → Set Ω' := fun n => MS' ⁻¹' C (1 / ((n : ℝ) + 1)) with hsdef
  have hanti : Antitone s := by
    intro m n hmn
    refine preimage_mono (hCmono _ _ ?_)
    gcongr
  have hinter : P (⋂ n, s n) = ⨅ n, P (s n) :=
    hanti.measure_iInter (fun n => hMS'm.nullMeasurableSet_preimage (hCc _).measurableSet)
      ⟨0, measure_ne_top _ _⟩
  calc limsup (fun i => μ i {ω | hn i ω ∈ F ∩ A}) l ≤ ⨅ n, P (s n) :=
        le_iInf fun n => hstep _ Nat.one_div_pos_of_nat
    _ = P (⋂ n, s n) := hinter.symm
    _ ≤ P {ω | hl ω ∈ F ∪ Bᶜ} := by
        refine measure_mono_ae (hsep.mono fun ω hω hmem => ?_)
        change ω ∈ ⋂ n, s n at hmem
        simp only [mem_iInter, hsdef, mem_preimage] at hmem
        change hl ω ∈ F ∪ Bᶜ
        by_contra hcon
        simp only [mem_union, mem_compl_iff, not_or, not_not] at hcon
        obtain ⟨hnF, hB⟩ := hcon
        obtain ⟨δ, hδ, hδsep⟩ := hω Fᶜ hF.isOpen_compl hnF
        obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 4 by positivity)
        obtain ⟨a, haF, haA, hab⟩ :=
          hmem n ⟨hl ω, hABS (Or.inr hB)⟩ hB (δ / 4) (by positivity)
        rw [hMS', hMS'] at hab
        have := hδsep a haA (fun h => h haF)
        simp only at hab
        linarith

/-! ### Theorem 3.2.2 -/

/-- **Theorem 3.2.2 (argmax continuous mapping)** (p. 394), with the tightness of `ĥn` in its
`limsup` form. Let `Mn`, `M` be processes indexed by a topological space `H` (the book: a
metric space) with `Mn ⇝ M` in `ℓ^∞(K)` for every compact `K ⊆ H`. Suppose almost all sample
paths `h ↦ M(h)` are upper semicontinuous with a unique maximum at `ĥ`, a Borel measurable and
tight random point. If for every `ε > 0` there is a compact `K` with
`limsup P*(ĥn ∉ K) ≤ ε`, and `Mn(ĥn) ≥ sup_h Mn(h) − o_P(1)`, then `ĥn ⇝ ĥ` in `H`. The
restrictions `MK K`, `MK' K` to all sets `K` are given as data but are required to agree with
`M`, `M'` only for compact `K` (module docstring). -/
theorem weakConv_argmax {H : Type*} [TopologicalSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace H]
    {M : ∀ i, Ω i → H → ℝ} {MK : ∀ K : Set H, ∀ i, Ω i → LInf K}
    (hMK : ∀ K : Set H, IsCompact K → ∀ i ω (h : K), MK K i ω h = M i ω h)
    {M' : Ω' → H → ℝ} {MK' : ∀ K : Set H, Ω' → LInf K}
    (hMK' : ∀ K : Set H, IsCompact K → ∀ ω (h : K), MK' K ω h = M' ω h)
    (hMK'm : ∀ K, IsCompact K → AEMeasurable (MK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (MK K) l (P.map (MK' K)))
    {hn : ∀ i, Ω i → H} {hl : Ω' → H} (hlm : Measurable hl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (M' ω) ∧ ∀ h, h ≠ hl ω → M' ω h < M' ω (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε)
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | hn i ω ∉ K}) l ≤ ENNReal.ofReal ε)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ i {ω | ∃ h, M i ω (hn i ω) + ε < M i ω h}) l (𝓝 0)) :
    WeakConv μ hn l (P.map hl) := by
  have : IsProbabilityMeasure (P.map hl) :=
    (Measure.isProbabilityMeasure_map_iff hlm.aemeasurable).2 inferInstance
  refine weakConv_of_forall_isClosed fun F hF => ?_
  rw [Measure.map_apply hlm hF.measurableSet]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ) < ε / 2 := by positivity
  obtain ⟨K₁, hK₁, hP₁⟩ := hltight _ hε2
  obtain ⟨K₂, hK₂, hP₂⟩ := hntight _ hε2
  set K := K₁ ∪ K₂
  have hK : IsCompact K := hK₁.union hK₂
  have hsep : ∀ᵐ ω ∂P, ∀ G : Set H, IsOpen G → hl ω ∈ G →
      ∃ δ > 0, ∀ h ∈ K, h ∉ G → M' ω h ≤ M' ω (hl ω) - δ :=
    hpath.mono fun ω hω G hG hx => exists_sep_of_upperSemicontinuous hω.1 hω.2 hK hG hx
  have hlem := limsup_measure_argmax_le (A := K) (B := K) (S := K) (union_self K).subset
    (hMK K hK) (hMK' K hK) (hMK'm K hK) (hconv K hK) hnear hsep hF
  have hout : limsup (fun i => μ i {ω | hn i ω ∉ K}) l ≤ ENNReal.ofReal (ε / 2) :=
    (limsup_mono_ennreal fun i => measure_mono (s := {ω | hn i ω ∉ K})
      (t := {ω | hn i ω ∉ K₂}) fun ω hω h => hω (Or.inr h)).trans hP₂
  have hlK : P {ω | hl ω ∉ K} ≤ ENNReal.ofReal (ε / 2) :=
    (measure_mono (s := {ω | hl ω ∉ K}) (t := {ω | hl ω ∉ K₁})
      fun ω hω h => hω (Or.inl h)).trans hP₁
  calc limsup (fun i => μ i {ω | hn i ω ∈ F}) l
      ≤ limsup (fun i => μ i {ω | hn i ω ∈ F ∩ K} + μ i {ω | hn i ω ∉ K}) l := by
        refine limsup_mono_ennreal fun i => (measure_mono fun ω hω => ?_).trans
          (measure_union_le _ _)
        by_cases h : hn i ω ∈ K
        · exact Or.inl ⟨hω, h⟩
        · exact Or.inr h
    _ ≤ limsup (fun i => μ i {ω | hn i ω ∈ F ∩ K}) l +
          limsup (fun i => μ i {ω | hn i ω ∉ K}) l := limsup_add_le_ennreal _ _
    _ ≤ P {ω | hl ω ∈ F ∪ Kᶜ} + ENNReal.ofReal (ε / 2) := add_le_add hlem hout
    _ ≤ P (hl ⁻¹' F) + P {ω | hl ω ∉ K} + ENNReal.ofReal (ε / 2) := by
        gcongr
        exact (measure_mono fun ω hω => hω).trans (measure_union_le _ _)
    _ ≤ P (hl ⁻¹' F) + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by gcongr
    _ = P (hl ⁻¹' F) + ε := by
        rw [add_assoc, ← ENNReal.ofReal_add hε2.le hε2.le, add_halves, ENNReal.ofReal_coe_nnreal]

/-- **Theorem 3.2.2 (argmax continuous mapping)** (p. 394), with uniform tightness of `ĥn` as
in the book (footnote on p. 20, with outer probabilities): for every `ε > 0` there is a compact
`K` with `P*(ĥn ∉ K) ≤ ε` for every `n`. -/
theorem weakConv_argmax_of_uniformlyTight {H : Type*} [TopologicalSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace H]
    {M : ∀ i, Ω i → H → ℝ} {MK : ∀ K : Set H, ∀ i, Ω i → LInf K}
    (hMK : ∀ K : Set H, IsCompact K → ∀ i ω (h : K), MK K i ω h = M i ω h)
    {M' : Ω' → H → ℝ} {MK' : ∀ K : Set H, Ω' → LInf K}
    (hMK' : ∀ K : Set H, IsCompact K → ∀ ω (h : K), MK' K ω h = M' ω h)
    (hMK'm : ∀ K, IsCompact K → AEMeasurable (MK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (MK K) l (P.map (MK' K)))
    {hn : ∀ i, Ω i → H} {hl : Ω' → H} (hlm : Measurable hl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (M' ω) ∧ ∀ h, h ≠ hl ω → M' ω h < M' ω (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε)
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      ∀ i, μ i {ω | hn i ω ∉ K} ≤ ENNReal.ofReal ε)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ i {ω | ∃ h, M i ω (hn i ω) + ε < M i ω h}) l (𝓝 0)) :
    WeakConv μ hn l (P.map hl) := by
  refine weakConv_argmax hMK hMK' hMK'm hconv hlm hpath hltight (fun ε hε => ?_) hnear
  obtain ⟨K, hK, h⟩ := hntight ε hε
  exact ⟨K, hK, limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall h)⟩

/-! ### Corollary 3.2.3 -/

/-- The deterministic core of Corollary 3.2.3: if `f0 x ≤ f0 θ0 − δ`, `x` maximizes `f` up to
`δ / 4`, and `|f − f0| ≤ δ / 4` at `x` and `θ0`, then `δ ≤ 0`. -/
theorem not_sep_of_near {Θ : Type*} {f f0 : Θ → ℝ} {x θ0 : Θ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : f0 x ≤ f0 θ0 - δ) (hnear : f θ0 ≤ f x + δ / 4) (hx : |f x - f0 x| ≤ δ / 4)
    (h0 : |f θ0 - f0 θ0| ≤ δ / 4) : False := by
  have := abs_le.1 hx
  have := abs_le.1 h0
  linarith

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Corollary 3.2.3 (i)** (consistency, p. 395): if `‖Mn − M‖_Θ → 0` in outer probability for
a deterministic `M` with a well-separated maximum at `θ0` (`M(θ0) > sup_{θ ∉ G} M(θ)` for every
open `G ∋ θ0`), then every `θ̂n` with `Mn(θ̂n) ≥ sup_θ Mn(θ) − o_P(1)` converges to `θ0` in outer
probability. -/
theorem tendsto_measure_dist_argmax_of_uniform {Θ : Type*} [PseudoMetricSpace Θ]
    {M : ∀ i, Ω i → Θ → ℝ} {M0 : Θ → ℝ}
    (hunif : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ, ε < |M i ω θ - M0 θ|}) l (𝓝 0))
    {θ0 : Θ} (hsep : ∀ G : Set Θ, IsOpen G → θ0 ∈ G → ∃ δ > 0, ∀ θ, θ ∉ G → M0 θ ≤ M0 θ0 - δ)
    {θn : ∀ i, Ω i → Θ}
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ i {ω | ∃ θ, M i ω (θn i ω) + ε < M i ω θ}) l (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => μ i {ω | ε < dist (θn i ω) θ0}) l (𝓝 0) := by
  obtain ⟨δ, hδ, hδsep⟩ := hsep (ball θ0 ε) isOpen_ball (mem_ball_self hε)
  have hδ4 : (0 : ℝ) < δ / 4 := by positivity
  have hincl : ∀ i, {ω | ε < dist (θn i ω) θ0} ⊆
      {ω | ∃ θ, M i ω (θn i ω) + δ / 4 < M i ω θ} ∪ {ω | ∃ θ, δ / 4 < |M i ω θ - M0 θ|} := by
    intro i ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_lt] at hcon
    exact not_sep_of_near hδ (hδsep _ fun h => (not_lt.2 (mem_ball.1 h).le) hω)
      (hcon.1 θ0) (hcon.2 _) (hcon.2 θ0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hnear _ hδ4).add (hunif _ hδ4)) (fun i => zero_le)
    fun i => (measure_mono (hincl i)).trans (measure_union_le _ _)

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Corollary 3.2.3 (ii)** (consistency, p. 395): if `‖Mn − M‖_K → 0` in outer probability for
every compact `K`, the deterministic `M` is upper semicontinuous with a unique maximum at `θ0`,
and `θ̂n` is tight in the `limsup` form (implied by the book's uniform tightness) with
`Mn(θ̂n) ≥ sup_θ Mn(θ) − o_P(1)`, then `θ̂n → θ0` in outer probability. -/
theorem tendsto_measure_dist_argmax_of_compact {Θ : Type*} [PseudoMetricSpace Θ]
    {M : ∀ i, Ω i → Θ → ℝ} {M0 : Θ → ℝ}
    (hunif : ∀ K : Set Θ, IsCompact K → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ i {ω | ∃ θ ∈ K, ε < |M i ω θ - M0 θ|}) l (𝓝 0))
    {θ0 : Θ} (husc : UpperSemicontinuous M0) (hmax : ∀ θ, θ ≠ θ0 → M0 θ < M0 θ0)
    {θn : ∀ i, Ω i → Θ}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | θn i ω ∉ K}) l ≤ ENNReal.ofReal ε)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ i {ω | ∃ θ, M i ω (θn i ω) + ε < M i ω θ}) l (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => μ i {ω | ε < dist (θn i ω) θ0}) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hne
  · exact tendsto_bot
  -- `limsup ≤ η` for every `η > 0`
  have hlim : ∀ η : ℝ, 0 < η →
      limsup (fun i => μ i {ω | ε < dist (θn i ω) θ0}) l ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨K, hK, hKt⟩ := htight η hη
    set K' := K ∪ {θ0}
    have hK' : IsCompact K' := hK.union isCompact_singleton
    obtain ⟨δ, hδ, hδsep⟩ :=
      exists_sep_of_upperSemicontinuous husc hmax hK' isOpen_ball (mem_ball_self hε)
    have hδ4 : (0 : ℝ) < δ / 4 := by positivity
    have hincl : ∀ i, {ω | ε < dist (θn i ω) θ0} ⊆
        ({ω | θn i ω ∉ K} ∪ {ω | ∃ θ, M i ω (θn i ω) + δ / 4 < M i ω θ}) ∪
          {ω | ∃ θ ∈ K', δ / 4 < |M i ω θ - M0 θ|} := by
      intro i ω hω
      by_contra hcon
      simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_lt, not_not,
        not_and] at hcon
      obtain ⟨⟨hK, hn⟩, hu⟩ := hcon
      exact not_sep_of_near hδ
        (hδsep _ (Or.inl hK) fun h => (not_lt.2 (mem_ball.1 h).le) hω)
        (hn θ0) (hu _ (Or.inl hK)) (hu θ0 (Or.inr rfl))
    calc limsup (fun i => μ i {ω | ε < dist (θn i ω) θ0}) l
        ≤ limsup (fun i => μ i {ω | θn i ω ∉ K} +
            μ i {ω | ∃ θ, M i ω (θn i ω) + δ / 4 < M i ω θ} +
            μ i {ω | ∃ θ ∈ K', δ / 4 < |M i ω θ - M0 θ|}) l :=
          limsup_mono_ennreal fun i => (measure_mono (hincl i)).trans
            ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ limsup (fun i => μ i {ω | θn i ω ∉ K}) l +
            limsup (fun i => μ i {ω | ∃ θ, M i ω (θn i ω) + δ / 4 < M i ω θ}) l +
            limsup (fun i => μ i {ω | ∃ θ ∈ K', δ / 4 < |M i ω θ - M0 θ|}) l :=
          (limsup_add_le_ennreal _ _).trans (add_le_add (limsup_add_le_ennreal _ _) le_rfl)
      _ ≤ ENNReal.ofReal η + 0 + 0 := by
          gcongr
          · exact (hnear _ hδ4).limsup_eq.le
          · exact (hunif K' hK' _ hδ4).limsup_eq.le
      _ = ENNReal.ofReal η := by simp
  refine tendsto_order.2 ⟨fun a ha => absurd ha not_lt_zero, fun a ha => ?_⟩
  obtain ⟨r, hr0, hr, hra⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
  exact eventually_lt_of_limsup_lt ((hlim r (ENNReal.ofReal_pos.1 hr)).trans_lt hra)

end Argmax

end EmpiricalProcess
