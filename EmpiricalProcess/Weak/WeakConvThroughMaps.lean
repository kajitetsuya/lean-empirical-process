/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ProductSpaces

/-!
# Weak convergence through maps (Theorem 1.3.14) and countable products (Theorem 1.4.8)

van der Vaart and Wellner (2023), §1.3, p. 25, **Theorem 1.3.14** (characterization through
maps), and §1.4, p. 32, the "if" half of **Theorem 1.4.8** (weak convergence in a countable
product through the finite sets of coordinates).

## Main declarations

* `weakConv_pi_of_forall_finset`: **Theorem 1.4.8, "⇐"** (p. 32) for a countable product of
  separable metric spaces: if every finite set of coordinates of `Yα` converges weakly to the
  corresponding marginal of `L`, then `Yα ⇝ L`; `weakConv_pi_nat_of_forall_range`: the book's
  form, with the initial segments of coordinates of a product indexed by `ℕ`.
* `weakConv_of_forall_finset_comp_of_mem`: **Theorem 1.3.14 (i)** together with its last
  sentence, in a common generalization: the maps `g` need the sequence condition only for
  sequences in a set `A` containing the values of `Xα` and for limits in a set `D₀` whose
  complement contains no Borel set of positive `L`-measure.
* `weakConv_of_forall_finset_comp`: **Theorem 1.3.14 (i)** in the book's form;
  `weakConv_of_forall_finset_comp_of_ae_mem`: its last sentence.
* `asymptoticallyTight_of_forall_comp`: **Theorem 1.3.14 (ii)** in corrected form, with the
  additional hypothesis that every sequence `xₙ` whose images `g(xₙ)` converge for every `g` has
  a point `x` with `g(x)` the limits.
* `not_asymptoticallyTight_inv_succ_Ioc` and
  `asymptoticallyTight_id_and_not_asymptoticallyTight_inv_succ_Ioc`: the counterexample
  to Theorem 1.3.14 (ii) as printed.
* Non-vacuity: (ii) is applied to `1/(n + 1)` in `ℝ` below; (i) and the product theorem are
  applied in the proof of Theorem 1.14.25 (`EmpiricalProcess.Weak.SkorokhodCounting`), whose
  examples (moving jumps in `D[0, ∞)`) satisfy their hypotheses with a nontrivial conclusion.

## Conventions and deviations

* The maps `g` are indexed by a countable type `κ` (the book: a countable collection `G`); they
  take values in second countable (separable) metric spaces `E_g` (the book: metric spaces)
  and are Borel measurable. The book's hypothesis `(g₁(Xα), …, g_k(Xα)) ⇝ (g₁(X), …, g_k(X))`
  presupposes that the limits `(g₁, …, g_k)(X)` are Borel measurable in `∏ E_{gᵢ}`, and its proof
  applies Theorem 1.4.8, which needs a separable limit that the statement does not provide (a
  gap in the proof; nothing shows the statement false without it); separability of the `E_g`
  and measurability of the `g` give both. Finite sets of maps are finsets `s` of indices, with
  the vector `(g_j(x))_{j ∈ s}`.
* The limit `L` is a Borel probability measure on a topological space `D` (the book: the law of
  a Borel measurable map into a metric space). No separation of points is needed for the last
  sentence of (i), and the maps `Xα` may take their values in a smaller set `A` for which the
  sequence condition is required (the book: `A = D`). The proof does not change the metric of
  `D` as on p. 25: it checks the portmanteau condition for closed sets `F` through the closures
  of the images `(g(x))_g`, `x ∈ F ∩ A`, in the product `∏_g E_g`.
* Theorem 1.4.8 "⇐" is proved directly, without Prohorov's theorem: a bounded Lipschitz function
  `f` on the product (with the metric `∑ min(2^{-n}, dᵢ)`) differs by at most `K τ` from a
  function of finitely many coordinates, where `τ` is the weight of the remaining coordinates.
  The product of second countable spaces makes the product and Borel σ-fields agree; the book
  allows arbitrary metric spaces `Dᵢ` with a separable limit.
* **Book error (Theorem 1.3.14 (ii), p. 25).** Part (ii) is false as printed: on `D = (0, 1]`
  with the single map `g = id : D → ℝ`, `g(xₙ) → g(x)` implies `xₙ → x`, and the constants
  `Xₙ = 1/(n + 1)` have `g(Xₙ)` asymptotically tight in `ℝ`, but `Xₙ` is not asymptotically tight
  in `D` (`asymptoticallyTight_id_and_not_asymptoticallyTight_inv_succ_Ioc`). The proof on
  p. 25 uses that the image of `(D, e)` is closed in `∏ E_g`, which is not assumed. With the
  additional hypothesis that every limit of images `(g(xₙ))_g` is the image of a point, (ii) holds
  (`asymptoticallyTight_of_forall_comp`).

## Not formalized

The remark after the proof (p. 25), reducing real-valued `g` to their linear span by the
Cramér–Wold device.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal BoundedContinuousFunction

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι}

/-! ### Countable products -/

section CountableProduct

variable {κ : Type*} {E : κ → Type*} [∀ j, PseudoMetricSpace (E j)]

/-- The distance `∑ min(2^{-n(j)}, d(p_j, q_j))` of a countable product is at most the sum of the
coordinate distances over a finite set `s` plus the weight of the coordinates outside `s`. -/
private theorem tsum_min_le_sum_add_tsum_compl [Encodable κ] (p q : ∀ j, E j) (s : Finset κ) :
    ∑' j, min ((2⁻¹ : ℝ) ^ Encodable.encode j) (dist (p j) (q j)) ≤
      ∑ j ∈ s, dist (p j) (q j) + ∑' j : {x // x ∉ s}, (2⁻¹ : ℝ) ^ Encodable.encode (j : κ) := by
  have hf := PiCountable.dist_summable p q
  have hg : Summable fun j : κ => (2⁻¹ : ℝ) ^ Encodable.encode j := by
    simpa [one_div] using summable_geometric_two_encode (ι := κ)
  rw [← hf.sum_add_tsum_subtype_compl s]
  refine add_le_add (Finset.sum_le_sum fun j _ => min_le_right _ _) ?_
  exact Summable.tsum_le_tsum (fun j => min_le_left _ _) (hf.subtype _) (hg.subtype _)

private theorem innerExp_add_const {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {T : Ω' → ℝ} (hT : IsBoundedMap T) (c : ℝ) :
    innerExp ν (fun ω => T ω + c) = innerExp ν T + c := by
  unfold innerExp
  have e : (fun ω => -(T ω + c)) = fun ω => -T ω + -c := by funext ω; ring
  rw [e, outerExp_add_const hT.neg]
  ring

variable [∀ i, IsProbabilityMeasure (μ i)] [∀ j, SecondCountableTopology (E j)]
  [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]

/-- **Theorem 1.4.8, "⇐"** (p. 32): a net `Yα` of arbitrary maps into a countable product
`∏_j E_j` of second countable (separable) metric spaces converges weakly to a Borel probability
measure `L` if, for every finite set `s` of coordinates,
`(Yα,j)_{j ∈ s} ⇝ L ∘ (z ↦ (z_j)_{j ∈ s})⁻¹`. The book allows arbitrary metric spaces `Dᵢ` and
a separable limit, and proves the result by Prohorov's theorem. Here the proof is direct,
through part (vii) of the portmanteau theorem: for a bounded `K`-Lipschitz `f` (for the metric
`∑ min(2^{-n(j)}, d_j)`), `f` differs by at most `K τ` from the function `f(z_s, a)` of the
coordinates in a finite set `s`, where `a` is a fixed point and `τ` is the weight of the
coordinates outside `s`. The book assumes `(X_{α,1}, …, X_{α,m}) ⇝ (X₁, …, X_m)` for every `m`;
the hypothesis here is for every finite set of coordinates, an equivalent condition by the
continuous mapping theorem (`weakConv_pi_nat_of_forall_range` is the book's form). The converse is
`WeakConv.restrict_finset`. -/
theorem weakConv_pi_of_forall_finset [Countable κ] {Y : ∀ i, Ω i → ∀ j, E j}
    {L : Measure (∀ j, E j)} [IsProbabilityMeasure L]
    (h : ∀ s : Finset κ, WeakConv μ (fun i ω (j : s) => Y i ω j) l (L.map fun z (j : s) => z j)) :
    WeakConv μ Y l L := by
  classical
  let _ := Encodable.ofCountable κ
  let _ : PseudoMetricSpace (∀ j, E j) := PiCountable.pseudoMetricSpace
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure L
  refine weakConv_of_lipschitz fun F ⟨K, hK⟩ _ c hc => ?_
  set δ := (∫ z, F z ∂L - c) / 3 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set τ : Finset κ → ℝ := fun s => ∑' j : {x // x ∉ s}, (2⁻¹ : ℝ) ^ Encodable.encode (j : κ)
    with hτdef
  have hτ : Tendsto τ atTop (𝓝 0) :=
    tendsto_tsum_compl_atTop_zero fun j : κ => (2⁻¹ : ℝ) ^ Encodable.encode j
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  obtain ⟨s, hs⟩ := ((tendsto_order.1 hτ).2 (δ / (K + 1)) (div_pos hδpos hK1)).exists
  set π : (∀ j : s, E j) → ∀ j, E j := fun y j => if hj : j ∈ s then y ⟨j, hj⟩ else a j
    with hπdef
  have hπ : Continuous π := continuous_pi fun j => by
    by_cases hj : j ∈ s
    · simp only [hπdef, hj, dite_true]; exact continuous_apply _
    · simp only [hπdef, hj, dite_false]; exact continuous_const
  set R : (∀ j, E j) → ∀ j : s, E j := fun z j => z j with hRdef
  have hRc : Continuous R := continuous_pi fun j => continuous_apply _
  have hRm : Measurable R := measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hτ0 : 0 ≤ τ s := tsum_nonneg fun _ => by positivity
  have hdist : ∀ z, dist z (π (R z)) ≤ τ s := by
    intro z
    calc dist z (π (R z)) = ∑' j, min ((2⁻¹ : ℝ) ^ Encodable.encode j) (dist (z j) (π (R z) j)) :=
          rfl
      _ ≤ ∑ j ∈ s, dist (z j) (π (R z) j) + τ s := tsum_min_le_sum_add_tsum_compl _ _ s
      _ = τ s := by
          rw [Finset.sum_eq_zero fun j hj => by simp [hπdef, hRdef, hj], zero_add]
  have hKτ : (K : ℝ) * τ s < δ := by
    have h1 : (K : ℝ) * τ s ≤ (K + 1) * τ s := by nlinarith
    have h2 : (K + 1) * τ s < δ := by
      rw [lt_div_iff₀ hK1] at hs; linarith
    linarith
  have hF2 : ∀ z, |F z - F (π (R z))| ≤ K * τ s := fun z => by
    have := hK.dist_le_mul z (π (R z))
    rw [Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hdist z) K.2)
  have hF : ∀ z, F z - K * τ s ≤ F (π (R z)) := fun z => by
    linarith [(abs_le.1 (hF2 z)).2]
  have hF' : ∀ z, F (π (R z)) - K * τ s ≤ F z := fun z => by
    linarith [(abs_le.1 (hF2 z)).1]
  set H : (∀ j : s, E j) →ᵇ ℝ := F.compContinuous ⟨π, hπ⟩ with hH
  set H' : (∀ j, E j) →ᵇ ℝ := H.compContinuous ⟨R, hRc⟩ with hH'
  have hint : ∫ y, H y ∂(L.map R) = ∫ z, H' z ∂L :=
    integral_map hRm.aemeasurable H.continuous.aestronglyMeasurable
  have hint2 : ∫ z, F z ∂L - K * τ s ≤ ∫ z, H' z ∂L := by
    have := integral_mono ((F.integrable L).sub (integrable_const ((K : ℝ) * τ s)))
      (H'.integrable L) fun z => hF z
    simp only [Pi.sub_apply] at this
    rwa [integral_sub (F.integrable L) (integrable_const _), integral_const, probReal_univ,
      one_smul] at this
  have hlim := (h s).tendsto_innerExp H
  have hev := (tendsto_order.1 hlim).1 _ (sub_lt_self (∫ y, H y ∂(L.map R)) hδpos)
  filter_upwards [hev] with i hi
  have hb1 := isBoundedMap_comp H (fun ω (j : s) => Y i ω j)
  have hmono : innerExp (μ i) (fun ω => H (fun j : s => Y i ω j) + -((K : ℝ) * τ s)) ≤
      innerExp (μ i) (fun ω => F (Y i ω)) := by
    refine innerExp_mono (hb1.add_const _) (isBoundedMap_comp F (Y i)) fun ω => ?_
    have := hF' (Y i ω)
    simp only [hH, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    linarith
  rw [innerExp_add_const hb1] at hmono
  rw [hint] at hi
  have : c = ∫ z, F z ∂L - 3 * δ := by rw [hδ]; ring
  rw [this]
  linarith

/-- **Theorem 1.4.8, "⇐"** (p. 32) in the book's form: for a product `∏_{j ∈ ℕ} E_j` of separable
metric spaces, if `(Yα,0, …, Yα,m−1)` converges weakly to the corresponding marginal of `L` for
every `m`, then `Yα ⇝ L`. Every finite set of coordinates lies in an initial segment, so this
follows from `weakConv_pi_of_forall_finset` by the continuous mapping theorem. -/
theorem weakConv_pi_nat_of_forall_range {F : ℕ → Type*}
    [∀ j, PseudoMetricSpace (F j)] [∀ j, SecondCountableTopology (F j)]
    [∀ j, MeasurableSpace (F j)] [∀ j, BorelSpace (F j)] {Y : ∀ i, Ω i → ∀ j, F j}
    {L : Measure (∀ j, F j)} [IsProbabilityMeasure L]
    (h : ∀ m, WeakConv μ (fun i ω (j : Finset.range m) => Y i ω j) l
      (L.map fun z (j : Finset.range m) => z j)) :
    WeakConv μ Y l L := by
  refine weakConv_pi_of_forall_finset fun s => ?_
  obtain ⟨m, hm⟩ : ∃ m, s ⊆ Finset.range m := ⟨s.sup id + 1, fun j hj =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  set ρ : (∀ j : Finset.range m, F j) → ∀ j : s, F j := fun y j => y ⟨j, hm j.2⟩ with hρdef
  have hρ : Continuous ρ := continuous_pi fun j => continuous_apply _
  have hR : Measurable fun (z : ∀ j, F j) (j : Finset.range m) => z j :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have := (h m).map hρ
  rwa [Measure.map_map hρ.measurable hR] at this

end CountableProduct

/-! ### Theorem 1.3.14 (i) -/

section CharacterizationThroughMaps

variable [∀ i, IsProbabilityMeasure (μ i)] {κ : Type*} [Countable κ] {E : κ → Type*}
  [∀ j, PseudoMetricSpace (E j)] [∀ j, SecondCountableTopology (E j)]
  [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
  {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- **Theorem 1.3.14 (i) with its last sentence** (p. 25), in a common generalization. Let
`g_j : D → E_j`, `j ∈ κ` countable, be Borel maps into separable metric spaces, let the maps
`Xα` take their values in a set `A ⊆ D`, and let the Borel probability measure `L` be
concentrated on a set `D₀`: every Borel set disjoint from `D₀` is `L`-null (`D₀` need not be
measurable; this follows from `∀ᵐ x ∂L, x ∈ D₀`). Suppose that `g_j(xₙ) → g_j(x)` for every
`j` implies `xₙ → x`, for sequences `xₙ ∈ A` and `x ∈ D₀`. If
`(g_j(Xα))_{j ∈ s} ⇝ L ∘ (x ↦ (g_j(x))_{j ∈ s})⁻¹` for every finite set `s ⊆ κ`, then `Xα ⇝ L`.

The book's (i) is the case `A = D₀ = D`; its last sentence is the case `A = D` and asks in
addition that `G` separate the points of `D`, which is not needed here. The proof checks
`limsup P*(Xα ∈ F) ≤ L(F)` for closed `F`: `Xα ∈ F` implies that `Φ(Xα)` lies in the closure `C`
of `Φ(F ∩ A)`, `Φ(x) = (g_j(x))_j`, the product limit theorem
(`weakConv_pi_of_forall_finset`) bounds the limsup by `L(Φ⁻¹(C))`, and the sequence condition
gives `Φ⁻¹(C) ∩ D₀ ⊆ F`. -/
theorem weakConv_of_forall_finset_comp_of_mem {g : ∀ j, D → E j} (hg : ∀ j, Measurable (g j))
    {A D₀ : Set D}
    (hG : ∀ (x : ℕ → D) (y : D), (∀ n, x n ∈ A) → y ∈ D₀ →
      (∀ j, Tendsto (fun n => g j (x n)) atTop (𝓝 (g j y))) → Tendsto x atTop (𝓝 y))
    {X : ∀ i, Ω i → D} (hXA : ∀ i ω, X i ω ∈ A) {L : Measure D} [IsProbabilityMeasure L]
    (hL : ∀ B, MeasurableSet B → Disjoint B D₀ → L B = 0)
    (h : ∀ s : Finset κ,
      WeakConv μ (fun i ω (j : s) => g j (X i ω)) l (L.map fun x (j : s) => g j x)) :
    WeakConv μ X l L := by
  classical
  let _ := Encodable.ofCountable κ
  set Φ : D → ∀ j, E j := fun x j => g j x with hΦdef
  have hΦ : Measurable Φ := measurable_pi_iff.2 hg
  have hY : WeakConv μ (fun i ω => Φ (X i ω)) l (L.map Φ) := by
    refine weakConv_pi_of_forall_finset fun s => ?_
    have hR : Measurable fun (z : ∀ j, E j) (j : s) => z j :=
      measurable_pi_iff.2 fun j => measurable_pi_apply _
    rw [Measure.map_map hR hΦ]
    exact h s
  refine weakConv_of_forall_isClosed fun F hF => ?_
  set C := closure (Φ '' (F ∩ A)) with hC
  have h1 : ∀ i, μ i {ω | X i ω ∈ F} ≤ μ i {ω | Φ (X i ω) ∈ C} := fun i =>
    measure_mono fun ω hω => subset_closure ⟨X i ω, ⟨hω, hXA i ω⟩, rfl⟩
  let _ : PseudoMetricSpace (∀ j, E j) := PiCountable.pseudoMetricSpace
  have h2 := hY.limsup_measure_le_of_isClosed (F := C) isClosed_closure
  rw [Measure.map_apply hΦ isClosed_closure.measurableSet] at h2
  have h3 : ∀ x ∈ D₀, Φ x ∈ C → x ∈ F := by
    intro x hx hxC
    obtain ⟨y, hyC, hy⟩ := mem_closure_iff_seq_limit.1 hxC
    choose z hz hzy using hyC
    have hzx : Tendsto z atTop (𝓝 x) := by
      refine hG z x (fun n => (hz n).2) hx fun j => ?_
      have := (continuous_apply j).tendsto _ |>.comp hy
      simpa [Function.comp_def, ← hzy] using this
    exact hF.mem_of_tendsto hzx (Eventually.of_forall fun n => (hz n).1)
  have h4 : L (Φ ⁻¹' C) ≤ L F := by
    have hnull : L (Φ ⁻¹' C \ F) = 0 :=
      hL _ ((hΦ isClosed_closure.measurableSet).diff hF.measurableSet)
        (Set.disjoint_left.2 fun x hx hx0 => hx.2 (h3 x hx0 hx.1))
    calc L (Φ ⁻¹' C) ≤ L (F ∪ Φ ⁻¹' C \ F) := measure_mono fun x hx => by
          by_cases hxF : x ∈ F
          · exact Or.inl hxF
          · exact Or.inr ⟨hx, hxF⟩
      _ ≤ L F + L (Φ ⁻¹' C \ F) := measure_union_le _ _
      _ = L F := by rw [hnull, add_zero]
  exact (limsup_mono_ennreal h1).trans (h2.trans h4)

/-- **Theorem 1.3.14 (i)** (p. 25): for countably many Borel maps `g_j : D → E_j` into separable
metric spaces such that `g_j(xₙ) → g_j(x)` for every `j` implies `xₙ → x`, weak convergence
`(g_j(Xα))_{j ∈ s} ⇝ (g_j(X))_{j ∈ s}` for every finite set `s` implies `Xα ⇝ L`, for arbitrary
maps `Xα` and a Borel probability measure `L` (the law of `X`). See
`weakConv_of_forall_finset_comp_of_mem` for the conventions. -/
theorem weakConv_of_forall_finset_comp {g : ∀ j, D → E j} (hg : ∀ j, Measurable (g j))
    (hG : ∀ (x : ℕ → D) (y : D),
      (∀ j, Tendsto (fun n => g j (x n)) atTop (𝓝 (g j y))) → Tendsto x atTop (𝓝 y))
    {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L]
    (h : ∀ s : Finset κ,
      WeakConv μ (fun i ω (j : s) => g j (X i ω)) l (L.map fun x (j : s) => g j x)) :
    WeakConv μ X l L :=
  weakConv_of_forall_finset_comp_of_mem hg (A := univ) (D₀ := univ)
    (fun x y _ _ hxy => hG x y hxy) (fun _ _ => mem_univ _)
    (fun _ _ hB => by rw [disjoint_univ.1 hB, measure_empty]) h

/-- **The last sentence of Theorem 1.3.14 (i)** (p. 25): if the limit `L` is concentrated on
`D₀ ⊆ D` (the book: `X` takes its values in `D₀`), the sequence condition is needed only for
limits `x ∈ D₀`. The book also asks that `G` separate the points of `D`; this is not needed. -/
theorem weakConv_of_forall_finset_comp_of_ae_mem {g : ∀ j, D → E j}
    (hg : ∀ j, Measurable (g j)) {D₀ : Set D}
    (hG : ∀ (x : ℕ → D) (y : D), y ∈ D₀ →
      (∀ j, Tendsto (fun n => g j (x n)) atTop (𝓝 (g j y))) → Tendsto x atTop (𝓝 y))
    {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L] (hL : ∀ᵐ x ∂L, x ∈ D₀)
    (h : ∀ s : Finset κ,
      WeakConv μ (fun i ω (j : s) => g j (X i ω)) l (L.map fun x (j : s) => g j x)) :
    WeakConv μ X l L :=
  weakConv_of_forall_finset_comp_of_mem hg (A := univ) (fun x y _ hy hxy => hG x y hy hxy)
    (fun _ _ => mem_univ _) (fun _ _ hB => measure_mono_null
      (by intro x hxB hx0; exact Set.disjoint_left.1 hB hxB hx0) (ae_iff.1 hL)) h

end CharacterizationThroughMaps

/-! ### Theorem 1.3.14 (ii) -/

section Tightness

/-- The weights `2^{-n(j)}` of an encoding sum to at most `2` over every finite set. -/
private theorem sum_inv_two_pow_encode_le_two {κ : Type*} [Encodable κ] (s : Finset κ) :
    ∑ j ∈ s, (2⁻¹ : ℝ) ^ Encodable.encode j ≤ 2 := by
  classical
  rw [← Finset.sum_image (f := fun n : ℕ => (2⁻¹ : ℝ) ^ n)
    (fun a _ b _ h => Encodable.encode_injective h)]
  refine (Summable.sum_le_tsum _ (fun _ _ => by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans ?_
  rw [tsum_geometric_inv_two]

variable {κ : Type*} [Countable κ] {E : κ → Type*} [∀ j, PseudoMetricSpace (E j)]
  {D : Type*} [PseudoMetricSpace D]

/-- **Theorem 1.3.14 (ii)** (p. 25), corrected. Let `g_j : D → E_j`, `j ∈ κ` countable, be maps
into metric spaces such that `g_j(xₙ) → g_j(x)` for every `j` implies `xₙ → x`, and such that
every sequence `xₙ` for which every `g_j(xₙ)` converges, say to `y_j`, has a point `x` with
`g_j(x) = y_j` for every `j` (the image of `x ↦ (g_j(x))_j` is closed in `∏_j E_j`). If every net
`g_j(Xα)` is asymptotically tight, then `Xα` is asymptotically tight. The maps are arbitrary,
and no measurability is needed.

The book states (ii) without the closedness hypothesis, which is false
(`asymptoticallyTight_id_and_not_asymptoticallyTight_inv_succ_Ioc`). The compact sets are
`{x : g_j(x) ∈ K_j ∀ j}`; that they are compact and that their neighbourhoods are entered through
finitely many coordinates uses both hypotheses on the `g_j`. -/
theorem asymptoticallyTight_of_forall_comp {g : ∀ j, D → E j}
    (hG : ∀ (x : ℕ → D) (y : D),
      (∀ j, Tendsto (fun n => g j (x n)) atTop (𝓝 (g j y))) → Tendsto x atTop (𝓝 y))
    (hcl : ∀ (x : ℕ → D) (y : ∀ j, E j),
      (∀ j, Tendsto (fun n => g j (x n)) atTop (𝓝 (y j))) → ∃ z, ∀ j, g j z = y j)
    {X : ∀ i, Ω i → D} (h : ∀ j, AsymptoticallyTight μ (fun i ω => g j (X i ω)) l) :
    AsymptoticallyTight μ X l := by
  classical
  let _ := Encodable.ofCountable κ
  let _ : PseudoMetricSpace (∀ j, E j) := PiCountable.pseudoMetricSpace
  intro ε hε
  rcases isEmpty_or_nonempty D with hD | ⟨⟨x₀⟩⟩
  · refine ⟨∅, isCompact_empty, fun δ _ => ?_⟩
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun i => ?_)
    have he : {ω | X i ω ∉ thickening δ (∅ : Set D)} = ∅ :=
      eq_empty_of_forall_notMem fun ω => isEmptyElim (X i ω)
    rw [he, measure_empty]
    exact zero_le
  set w : κ → ℝ := fun j => (2⁻¹ : ℝ) ^ Encodable.encode j with hw
  have hw0 : ∀ j, 0 < w j := fun j => by positivity
  choose K hK hKl using fun j => h j (ε * w j / 4) (by have := hw0 j; positivity)
  set K' : ∀ j, Set (E j) := fun j => insert (g j x₀) (K j) with hK'def
  have hK' : ∀ j, IsCompact (K' j) := fun j => (hK j).insert _
  have hK'l : ∀ j, ∀ η : ℝ, 0 < η → limsup (fun i => μ i {ω | g j (X i ω) ∉
      thickening η (K' j)}) l ≤ ENNReal.ofReal (ε * w j / 4) := fun j η hη =>
    (limsup_mono_ennreal fun i => measure_mono
      (show {ω | g j (X i ω) ∉ thickening η (K' j)} ⊆
        {ω | g j (X i ω) ∉ thickening η (K j)} from
        fun _ hω => fun h' => hω (thickening_subset_of_subset η (subset_insert _ _) h'))).trans
      (hKl j η hη)
  set Φ : D → ∀ j, E j := fun x j => g j x with hΦdef
  set Q : Set (∀ j, E j) := Set.pi univ K' with hQdef
  have hQ : IsCompact Q := isCompact_univ_pi hK'
  have hQne : Q.Nonempty := ⟨Φ x₀, fun j _ => mem_insert _ _⟩
  -- the limit point given by the two hypotheses
  have hlimit : ∀ (x : ℕ → D) (y : ∀ j, E j), Tendsto (fun n => Φ (x n)) atTop (𝓝 y) →
      ∃ z, Φ z = y ∧ Tendsto x atTop (𝓝 z) := by
    intro x y hxy
    have hj : ∀ j, Tendsto (fun n => g j (x n)) atTop (𝓝 (y j)) := fun j =>
      ((continuous_apply j).tendsto y).comp hxy
    obtain ⟨z, hz⟩ := hcl x y hj
    refine ⟨z, funext hz, hG x z fun j => ?_⟩
    rw [hz j]
    exact hj j
  set C : Set D := Φ ⁻¹' Q with hCdef
  have hC : IsCompact C := by
    refine IsSeqCompact.isCompact fun x hx => ?_
    obtain ⟨y, hyQ, φ, hφ, hlim⟩ := hQ.tendsto_subseq (x := fun n => Φ (x n)) hx
    obtain ⟨z, hzy, hz⟩ := hlimit (x ∘ φ) y hlim
    exact ⟨z, show Φ z ∈ Q from hzy ▸ hyQ, φ, hφ, hz⟩
  refine ⟨C, hC, fun δ hδ => ?_⟩
  -- near `Q` in the product means near `C` in `D`
  obtain ⟨η', hη', hη'C⟩ : ∃ η' > 0, ∀ x, infDist (Φ x) Q < η' → x ∈ thickening δ C := by
    by_contra hcon
    push Not at hcon
    choose x hx1 hx2 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
    choose q hq hqd using fun n => (infDist_lt_iff hQne).1 (hx1 n)
    obtain ⟨y, hyQ, φ, hφ, hlim⟩ := hQ.tendsto_subseq hq
    have hxy : Tendsto (fun n => Φ ((x ∘ φ) n)) atTop (𝓝 y) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun n => dist_triangle _ (q (φ n)) y) ?_)
      rw [← add_zero (0 : ℝ)]
      refine Tendsto.add (squeeze_zero (fun _ => dist_nonneg) (fun n => (hqd (φ n)).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))
        (tendsto_iff_dist_tendsto_zero.1 hlim)
    obtain ⟨z, hzy, hz⟩ := hlimit (x ∘ φ) y hxy
    have hzC : z ∈ C := by
      show Φ z ∈ Q
      rw [hzy]
      exact hyQ
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hz δ hδ).exists
    exact hx2 (φ n) (mem_thickening_iff.2 ⟨z, hzC, hn⟩)
  -- near `Q` is decided by finitely many coordinates
  set τ : Finset κ → ℝ := fun s => ∑' j : {x // x ∉ s}, (2⁻¹ : ℝ) ^ Encodable.encode (j : κ)
  have hτ : Tendsto τ atTop (𝓝 0) :=
    tendsto_tsum_compl_atTop_zero fun j : κ => (2⁻¹ : ℝ) ^ Encodable.encode j
  obtain ⟨s, hs⟩ := ((tendsto_order.1 hτ).2 (η' / 2) (half_pos hη')).exists
  set η : ℝ := η' / (2 * ((s.card : ℝ) + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hnear : ∀ x, (∀ j ∈ s, g j x ∈ thickening η (K' j)) → x ∈ thickening δ C := by
    intro x hx
    have hp : ∀ j, ∃ p ∈ K' j, j ∈ s → dist (g j x) p < η := by
      intro j
      by_cases hj : j ∈ s
      · obtain ⟨p, hp, hd⟩ := mem_thickening_iff.1 (hx j hj)
        exact ⟨p, hp, fun _ => hd⟩
      · exact ⟨g j x₀, mem_insert _ _, fun h' => absurd h' hj⟩
    choose p hpK hpd using hp
    refine hη'C x ((infDist_le_dist_of_mem (show p ∈ Q from fun j _ => hpK j)).trans_lt ?_)
    calc dist (Φ x) p
        = ∑' j, min ((2⁻¹ : ℝ) ^ Encodable.encode j) (dist (g j x) (p j)) := rfl
      _ ≤ ∑ j ∈ s, dist (g j x) (p j) + τ s := tsum_min_le_sum_add_tsum_compl (Φ x) p s
      _ ≤ s.card * η + τ s := by
          gcongr
          simpa using Finset.sum_le_card_nsmul s _ η fun j hj => (hpd j hj).le
      _ < η' := by
          have : (s.card : ℝ) * η ≤ η' / 2 := by
            rw [hηdef, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
            nlinarith
          linarith
  -- the measure bound
  have hev : ∀ j ∈ s, ∀ᶠ i in l, μ i {ω | g j (X i ω) ∉ thickening η (K' j)} <
      ENNReal.ofReal (ε * w j / 2) := by
    intro j _
    refine eventually_lt_of_limsup_lt ((hK'l j η hη).trans_lt ?_)
    have := hw0 j
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith [mul_pos hε this])
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [(Finset.eventually_all s).2 hev] with i hi
  calc μ i {ω | X i ω ∉ thickening δ C}
      ≤ μ i (⋃ j ∈ s, {ω | g j (X i ω) ∉ thickening η (K' j)}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hcon
        simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hcon
        exact hω (hnear _ hcon)
    _ ≤ ∑ j ∈ s, μ i {ω | g j (X i ω) ∉ thickening η (K' j)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ s, ENNReal.ofReal (ε * w j / 2) := Finset.sum_le_sum fun j hj => (hi j hj).le
    _ = ENNReal.ofReal (∑ j ∈ s, ε * w j / 2) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => by have := hw0 j; positivity).symm
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 := sum_inv_two_pow_encode_le_two s
        calc ∑ j ∈ s, ε * w j / 2 = ε / 2 * ∑ j ∈ s, w j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ε / 2 * 2 := by gcongr
          _ = ε := by ring

end Tightness

/-! ### The counterexample to Theorem 1.3.14 (ii) as printed -/

section Counterexample

/-- The point `1/(n + 1)` of `(0, 1]`. -/
noncomputable def invSuccIoc (n : ℕ) : Ioc (0 : ℝ) 1 :=
  ⟨1 / ((n : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

/-- The constants `1/(n + 1)` are not asymptotically tight in `(0, 1]`: a compact subset of
`(0, 1]` has a positive least element `a`, and `1/(n + 1)` is eventually at distance more than
`a/2` from it. -/
theorem not_asymptoticallyTight_inv_succ_Ioc :
    ¬ AsymptoticallyTight (fun _ : ℕ => Measure.dirac ()) (fun n (_ : Unit) => invSuccIoc n)
      atTop := by
  intro h
  obtain ⟨K, hK, hKl⟩ := h (1 / 2) (by norm_num)
  suffices hδ : ∃ δ > 0, ∀ᶠ n : ℕ in atTop, invSuccIoc n ∉ thickening δ K by
    obtain ⟨δ, hδ, hev⟩ := hδ
    have hlim := hKl δ hδ
    have h1 : limsup (fun n : ℕ => (Measure.dirac () : Measure Unit)
        {ω : Unit | invSuccIoc n ∉ thickening δ K}) atTop = 1 := by
      rw [limsup_congr (v := fun _ => (1 : ℝ≥0∞)) ?_, limsup_const]
      filter_upwards [hev] with n hn
      have hu : {ω : Unit | invSuccIoc n ∉ thickening δ K} = univ := eq_univ_of_forall fun _ => hn
      rw [hu, measure_univ]
    rw [h1] at hlim
    have : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
    exact absurd hlim (not_le.2 this)
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, Eventually.of_forall fun n => by simp⟩
  obtain ⟨k, hkK, hkmin⟩ := hK.exists_isMinOn hne continuous_subtypeVal.continuousOn
  have hk : (0 : ℝ) < k := k.2.1
  refine ⟨k / 2, half_pos hk, ?_⟩
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [(tendsto_order.1 hlim).2 (k / 2) (half_pos hk)] with n hn hmem
  obtain ⟨p, hpK, hpd⟩ := mem_thickening_iff.1 hmem
  have hkp : (k : ℝ) ≤ p := hkmin hpK
  rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hpd
  have : ((invSuccIoc n : Ioc (0 : ℝ) 1) : ℝ) = 1 / ((n : ℝ) + 1) := rfl
  linarith [hpd.1]

/-- **Counterexample to Theorem 1.3.14 (ii)** (p. 25) as printed: on `D = (0, 1]` the single
map `g = id : D → ℝ` satisfies the hypothesis of Theorem 1.3.14 (`g(xₙ) → g(x)` implies
`xₙ → x`), and `g(Xₙ) = 1/(n + 1)` is asymptotically tight in `ℝ`, but `Xₙ = 1/(n + 1)` is not
asymptotically tight in `D`. The closedness hypothesis of `asymptoticallyTight_of_forall_comp`
fails: `g(Xₙ) → 0` is not the image of a point of `D`. -/
theorem asymptoticallyTight_id_and_not_asymptoticallyTight_inv_succ_Ioc :
    (∀ (x : ℕ → Ioc (0 : ℝ) 1) (y : Ioc (0 : ℝ) 1),
      (∀ _j : Unit, Tendsto (fun n => (x n : ℝ)) atTop (𝓝 (y : ℝ))) →
        Tendsto x atTop (𝓝 y)) ∧
    (∀ _j : Unit, AsymptoticallyTight (fun _ : ℕ => Measure.dirac ())
      (fun n (_ : Unit) => ((invSuccIoc n : Ioc (0 : ℝ) 1) : ℝ)) atTop) ∧
    ¬ AsymptoticallyTight (fun _ : ℕ => Measure.dirac ()) (fun n (_ : Unit) => invSuccIoc n)
      atTop := by
  refine ⟨fun x y hxy => tendsto_subtype_rng.2 (hxy ()), fun _ ε _ => ?_,
    not_asymptoticallyTight_inv_succ_Ioc⟩
  refine ⟨Icc 0 1, isCompact_Icc, fun δ hδ => ?_⟩
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
  have : {ω : Unit | ((invSuccIoc n : Ioc (0 : ℝ) 1) : ℝ) ∉ thickening δ (Icc 0 1)} = ∅ :=
    eq_empty_of_forall_notMem fun _ hω => hω (self_subset_thickening hδ _
      ⟨(invSuccIoc n).2.1.le, (invSuccIoc n).2.2⟩)
  rw [this, measure_empty]
  exact zero_le

/-- **Non-vacuity of Theorem 1.3.14 (ii)** (`asymptoticallyTight_of_forall_comp`): with the
single map `id : ℝ → ℝ` both hypotheses hold, and the constants `1/(n + 1)` are asymptotically
tight in `ℝ`. -/
example : AsymptoticallyTight (fun _ : ℕ => Measure.dirac ())
    (fun n (_ : Unit) => ((invSuccIoc n : Ioc (0 : ℝ) 1) : ℝ)) atTop :=
  asymptoticallyTight_of_forall_comp (g := fun (_ : Unit) (x : ℝ) => x)
    (fun _ _ hxy => hxy ()) (fun _ y _ => ⟨y (), fun _ => rfl⟩)
    (asymptoticallyTight_id_and_not_asymptoticallyTight_inv_succ_Ioc.2.1)

end Counterexample

end EmpiricalProcess
