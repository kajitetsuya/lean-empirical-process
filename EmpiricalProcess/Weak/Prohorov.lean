/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.LocallyBounded
import EmpiricalProcess.Weak.Portmanteau
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Prohorov's theorem for arbitrary maps

van der Vaart and Wellner (2023), Theorem 1.3.9 (p. 20 (statement), pp. 21–22 (proof)), for nets and
sequences of arbitrary (not necessarily measurable) maps into a metric space.

## Main declarations

* `AsymptoticallyTight.comp_tendsto`, `AsymptoticallyMeasurable.comp_tendsto`: both properties
  pass to subnets (in the filter form `Tendsto ψ l' l`, which covers finer filters and
  subsequences).
* The second half of the proof of Theorem 1.3.9 (if the net is asymptotically tight and
  asymptotically measurable and `E* f(Xα)` converges for every bounded continuous `f`, it
  converges weakly to a tight Borel probability measure) is the library's
  `exists_weakConv_of_tendsto_outerExp` (`EmpiricalProcess.Weak.LocallyBounded`).
* **Theorem 1.3.9 (i)** (nets):
  - `exists_weakConv_of_ultrafilter`: along every ultrafilter finer than `l`, the net converges
    weakly to a tight Borel probability measure;
  - `exists_le_weakConv`: some nontrivial filter `l' ≤ l` (a subnet) has a tight weak limit;
  - `exists_subnet_weakConv`: the same with an explicit subnet `Xφ(β)`, `φ : J → ι` defined on a
    directed set `J` with `φ → l`, in the book's form;
  - `isRelativelyCompact`: every subnet `l' ≤ l` has a further subnet `l'' ≤ l'` with a tight
    weak limit (relative compactness, p. 22).
* **Theorem 1.3.9 (ii)** (sequences): `exists_subseq_weakConv`.
* `weakConv_of_forall_ultrafilter_eq`: relative compactness plus a unique limit point gives weak
  convergence (the argument used for Corollary 1.4.5, Example 1.4.6 and Theorem 1.4.8).
* `exists_countable_dense_restrict`: for a compact `K`, a countable subset of the ball of radius
  `r` of `C_b(D)` whose restrictions to `K` are dense in the restrictions of the ball (the
  separability step of the proof of (ii)).

## Deviations from the book

* `D` is a metric space with its Borel σ-field and the `Ωα` carry probability measures; outer
  expectations are those of `EmpiricalProcess.Outer.Real`. The tightness of the limit is stated
  as `L(K) ≥ 1 − ε` for compact `K`, the library's form (`WeakConv.isTight_of_asymptoticallyTight`).
* Nets are indexed by filters. A subnet is represented by a finer nontrivial filter, by an
  ultrafilter, or by an explicit map `φ : J → ι` from a directed set with `Tendsto φ atTop l`.
* The representation step (the book's Daniell–Stone theorem) is
  `exists_probabilityMeasure_of_tight_functional` (Riesz–Markov–Kakutani on the Stone–Čech
  compactification). The book verifies the Daniell condition `L(fₘ) ↓ 0` via Dini's theorem; the
  representation used here needs the tightness of the functional instead, proved in the same way
  from asymptotic tightness (inside `exists_weakConv_of_tendsto_outerExp`).
* In (ii) the diagonal argument is replaced by the sequential compactness of the countable
  product `∏_j [−‖gⱼ‖, ‖gⱼ‖]`; the countable family is chosen in balls of every integer radius
  instead of the unit ball (which avoids a rescaling); and Tietze's extension theorem is not
  needed, since the restrictions of the ball of `C_b(D)` form a subset of the separable space
  `C(K)` and are therefore separable themselves.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

/-! ### Passing to subnets -/

section Transfer

variable {ι κ : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι}

/-- Asymptotic measurability (Definition 1.3.7, p. 20) passes to subnets: if `ψ : κ → ι` tends to
`l` along `l'`, then `X ∘ ψ` is asymptotically measurable along `l'`. -/
theorem AsymptoticallyMeasurable.comp_tendsto {D : Type*} [TopologicalSpace D]
    {X : ∀ i, Ω i → D} (h : AsymptoticallyMeasurable μ X l) {l' : Filter κ} {ψ : κ → ι}
    (hψ : Tendsto ψ l' l) :
    AsymptoticallyMeasurable (fun j => μ (ψ j)) (fun j => X (ψ j)) l' :=
  fun f => (h f).comp hψ

/-- Asymptotic tightness (Definition 1.3.7, p. 20) passes to subnets. -/
theorem AsymptoticallyTight.comp_tendsto {E : Type*} [PseudoMetricSpace E] {X : ∀ i, Ω i → E}
    (h : AsymptoticallyTight μ X l) {l' : Filter κ} {ψ : κ → ι} (hψ : Tendsto ψ l' l) :
    AsymptoticallyTight (fun j => μ (ψ j)) (fun j => X (ψ j)) l' := by
  intro ε hε
  obtain ⟨K, hK, hKl⟩ := h ε hε
  refine ⟨K, hK, fun δ hδ => le_trans ?_ (hKl δ hδ)⟩
  exact (limsup_comp (fun i => μ i {ω | X i ω ∉ thickening δ K}) ψ l').trans_le
    (limsup_le_limsup_of_le hψ)

end Transfer

/-! ### Weak convergence from convergence of outer expectations -/

section Limit

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D : Type*} [MetricSpace D]
  [MeasurableSpace D] [BorelSpace D] {X : ∀ i, Ω i → D}

omit [MeasurableSpace D] [BorelSpace D] in
/-- Outer expectations of `f(Xα)` lie in `[−‖f‖, ‖f‖]`. -/
theorem outerExp_comp_mem_Icc (f : D →ᵇ ℝ) (i : ι) :
    (outerExp (μ i) fun ω => f (X i ω)) ∈ Icc (-‖f‖) ‖f‖ :=
  ⟨const_le_outerExp (isBoundedMap_comp f (X i)) fun _ =>
      neg_le_of_abs_le ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm _)),
    outerExp_le_of_le_const (isBoundedMap_comp f (X i)) fun _ =>
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm _))⟩

/-- **Theorem 1.3.9 (i)**, ultrafilter form (p. 20): an asymptotically tight and asymptotically
measurable net converges weakly to a tight Borel probability measure along every ultrafilter
finer than its index filter. -/
theorem exists_weakConv_of_ultrafilter (htight : AsymptoticallyTight μ X l)
    (hmeas : AsymptoticallyMeasurable μ X l) (U : Ultrafilter ι) (hU : (U : Filter ι) ≤ l) :
    ∃ ν : Measure D, IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ X U ν := by
  refine exists_weakConv_of_tendsto_outerExp (htight.comp_tendsto (ψ := id) hU)
    (hmeas.comp_tendsto (ψ := id) hU) fun f => ?_
  obtain ⟨c, -, hc⟩ := (isCompact_Icc (a := -‖f‖) (b := ‖f‖)).ultrafilter_le_nhds
    (U.map fun i => outerExp (μ i) fun ω => f (X i ω))
    (by rw [Ultrafilter.coe_map, le_principal_iff]
        exact mem_map.2 (univ_mem' fun i => outerExp_comp_mem_Icc (μ := μ) (X := X) f i))
  exact ⟨c, by rwa [Ultrafilter.coe_map] at hc⟩

/-- **Theorem 1.3.9 (i)** (p. 20), filter form: an asymptotically tight and asymptotically
measurable net along a nontrivial filter `l` has a subnet, a nontrivial filter `l' ≤ l`, along
which it converges weakly to a tight Borel probability measure. -/
theorem exists_le_weakConv [l.NeBot] (htight : AsymptoticallyTight μ X l)
    (hmeas : AsymptoticallyMeasurable μ X l) :
    ∃ l' : Filter ι, l' ≤ l ∧ l'.NeBot ∧ ∃ ν : Measure D, IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ X l' ν :=
  ⟨Ultrafilter.of l, Ultrafilter.of_le l, inferInstance,
    exists_weakConv_of_ultrafilter htight hmeas _ (Ultrafilter.of_le l)⟩

/-- **Relative compactness** (p. 22): under the hypotheses of Theorem 1.3.9 every subnet (a
nontrivial filter `l' ≤ l`) has a further subnet `l'' ≤ l'` along which the net converges weakly
to a tight Borel probability measure. -/
theorem isRelativelyCompact (htight : AsymptoticallyTight μ X l)
    (hmeas : AsymptoticallyMeasurable μ X l) (l' : Filter ι) (hl' : l' ≤ l) [l'.NeBot] :
    ∃ l'' : Filter ι, l'' ≤ l' ∧ l''.NeBot ∧ ∃ ν : Measure D, IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ X l'' ν :=
  exists_le_weakConv (htight.comp_tendsto (ψ := id) hl') (hmeas.comp_tendsto (ψ := id) hl')

/-- **Relative compactness and a unique limit point give weak convergence** (the argument of
Corollary 1.4.5, Example 1.4.6 and Theorem 1.4.8, pp. 31–32): if `Xα` is asymptotically tight
and asymptotically measurable and every tight Borel probability measure that is a weak limit
along some ultrafilter finer than `l` equals `L`, then `Xα ⇝ L`. -/
theorem weakConv_of_forall_ultrafilter_eq (htight : AsymptoticallyTight μ X l)
    (hmeas : AsymptoticallyMeasurable μ X l) {L : Measure D}
    (huniq : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∀ ν : Measure D, IsProbabilityMeasure ν →
      (∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) →
      WeakConv μ X U ν → ν = L) :
    WeakConv μ X l L := by
  intro f
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨ν, hν, hνt, hc⟩ := exists_weakConv_of_ultrafilter htight hmeas U hU
  rw [← huniq U hU ν hν hνt hc]
  exact hc f

end Limit

/-! ### Subnets on directed sets -/

section Subnet

universe u

variable {ι : Type u} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D : Type*} [MetricSpace D]
  [MeasurableSpace D] [BorelSpace D] {X : ∀ i, Ω i → D}

/-- The directed set of an ultrafilter: pairs `(i, s)` with `s ∈ U` and `i ∈ s`, ordered by
reverse inclusion of the second component. -/
def UltrafilterNet (U : Ultrafilter ι) : Type u := {p : ι × Set ι // p.2 ∈ U ∧ p.1 ∈ p.2}

instance (U : Ultrafilter ι) : Preorder (UltrafilterNet U) where
  le p q := q.1.2 ⊆ p.1.2
  le_refl _ := subset_rfl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁

instance (U : Ultrafilter ι) : IsDirectedOrder (UltrafilterNet U) where
  directed p q := by
    obtain ⟨i, hi⟩ := (U.inter_mem p.2.1 q.2.1 |> U.nonempty_of_mem)
    exact ⟨⟨(i, p.1.2 ∩ q.1.2), U.inter_mem p.2.1 q.2.1, hi⟩, inter_subset_left,
      inter_subset_right⟩

instance (U : Ultrafilter ι) : Nonempty (UltrafilterNet U) := by
  obtain ⟨i⟩ := U.nonempty_of_mem univ_mem
  exact ⟨⟨(i, univ), univ_mem, mem_univ _⟩⟩

theorem tendsto_ultrafilterNet (U : Ultrafilter ι) :
    Tendsto (fun p : UltrafilterNet U => p.1.1) atTop U := by
  intro s hs
  obtain ⟨i, hi⟩ := U.nonempty_of_mem hs
  refine mem_map.2 (mem_atTop_sets.2 ⟨⟨(i, s), hs, hi⟩, fun q hq => ?_⟩)
  exact hq q.2.2

/-- **Theorem 1.3.9 (i)** (p. 20), the book's form: an asymptotically tight and asymptotically
measurable net has a subnet `Xφ(β)`, with `φ : J → ι` defined on a directed set and `φ(β) → l`,
which converges weakly to a tight Borel probability measure. -/
theorem exists_subnet_weakConv [l.NeBot] (htight : AsymptoticallyTight μ X l)
    (hmeas : AsymptoticallyMeasurable μ X l) :
    ∃ (J : Type u) (_ : Preorder J) (_ : IsDirectedOrder J) (_ : Nonempty J) (φ : J → ι),
      Tendsto φ atTop l ∧ ∃ ν : Measure D, IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        WeakConv (fun j => μ (φ j)) (fun j => X (φ j)) atTop ν := by
  set U := Ultrafilter.of l
  obtain ⟨ν, hν, hνt, hconv⟩ := exists_weakConv_of_ultrafilter htight hmeas U (Ultrafilter.of_le l)
  have hφ := tendsto_ultrafilterNet U
  exact ⟨UltrafilterNet U, inferInstance, inferInstance, inferInstance, fun p => p.1.1,
    hφ.mono_right (Ultrafilter.of_le l), ν, hν, hνt, fun f => (hconv f).comp hφ⟩

end Subnet

/-! ### Separability of restrictions to a compact -/

section Separable

variable {D : Type*} [PseudoMetricSpace D]

/-- **The separability step of the proof of Theorem 1.3.9 (ii)** (p. 21): for a compact `K` and
`r ≥ 0` there is a sequence in the closed ball of radius `r` of `C_b(D)` whose restrictions to `K`
approximate, uniformly on `K`, the restriction of every member of that ball. The book uses the
unit ball and Tietze's extension theorem; here the restrictions of the ball form a subset of the
separable space `C(K)`, hence are separable, and no extension is needed. -/
theorem exists_countable_dense_restrict {K : Set D} (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r) :
    ∃ c : ℕ → D →ᵇ ℝ, (∀ k, ‖c k‖ ≤ r) ∧ ∀ f : D →ᵇ ℝ, ‖f‖ ≤ r → ∀ ε : ℝ, 0 < ε →
      ∃ k, ∀ x ∈ K, |f x - c k x| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let R : (D →ᵇ ℝ) → C(K, ℝ) := fun f => f.toContinuousMap.restrict K
  set S : Set C(K, ℝ) := R '' closedBall 0 r
  have : TopologicalSpace.SeparableSpace S :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).separableSpace
  have : Nonempty S := ⟨⟨R 0, 0, mem_closedBall_self hr, rfl⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq S
  have hmem : ∀ k, ∃ g : D →ᵇ ℝ, ‖g‖ ≤ r ∧ R g = (u k : C(K, ℝ)) := fun k => by
    obtain ⟨g, hg, hgu⟩ := (u k).2
    exact ⟨g, mem_closedBall_zero_iff.1 hg, hgu⟩
  choose c hc hcu using hmem
  refine ⟨c, hc, fun f hf ε hε => ?_⟩
  obtain ⟨k, hk⟩ := hu.exists_dist_lt ⟨R f, f, mem_closedBall_zero_iff.2 hf, rfl⟩ hε
  rw [Subtype.dist_eq, ← hcu k] at hk
  refine ⟨k, fun x hx => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := R f) (g := R (c k)) ⟨x, hx⟩
  rw [← Real.dist_eq]
  exact h1.trans_lt hk

end Separable

/-! ### Theorem 1.3.9 (ii): sequences -/

section Sequence

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {D : Type*} [MetricSpace D] [MeasurableSpace D]
  [BorelSpace D] {X : ∀ n, Ω n → D}

/-- **Theorem 1.3.9 (ii)** (Prohorov's theorem for sequences, p. 20 (statement),
pp. 21–22 (proof)): an asymptotically tight and asymptotically measurable sequence of
arbitrary maps into a metric space has a subsequence that converges weakly to a tight Borel
probability measure. -/
theorem exists_subseq_weakConv (htight : AsymptoticallyTight μ X atTop)
    (hmeas : AsymptoticallyMeasurable μ X atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : Measure D, IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => μ (φ n)) (fun n => X (φ n)) atTop ν := by
  -- compacts of asymptotic tightness at the levels `1/(m+1)`
  have hK : ∀ m : ℕ, ∃ K : Set D, IsCompact K ∧ ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ n {ω | X n ω ∉ thickening δ K}) atTop ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
    fun m => htight _ (by positivity)
  choose K hKc hKl using hK
  -- countable families on each compact and each integer radius
  have hc : ∀ m r : ℕ, ∃ c : ℕ → D →ᵇ ℝ, (∀ k, ‖c k‖ ≤ r) ∧ ∀ f : D →ᵇ ℝ, ‖f‖ ≤ r →
      ∀ ε : ℝ, 0 < ε → ∃ k, ∀ x ∈ K m, |f x - c k x| < ε :=
    fun m r => exists_countable_dense_restrict (hKc m) (Nat.cast_nonneg r)
  choose c hcn hcd using hc
  -- a subsequence along which all outer expectations of the family converge
  set v : ℕ → (ℕ × ℕ × ℕ → ℝ) := fun n j => outerExp (μ n) fun ω => c j.1 j.2.1 j.2.2 (X n ω)
    with hv
  have hvc : IsCompact (Set.pi univ fun j : ℕ × ℕ × ℕ =>
      Icc (-‖c j.1 j.2.1 j.2.2‖) ‖c j.1 j.2.1 j.2.2‖) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨a, -, φ, hφ, hva⟩ := hvc.tendsto_subseq (x := v) fun n j _ =>
    outerExp_comp_mem_Icc (μ := μ) (X := X) _ n
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hcoord : ∀ j, Tendsto (fun n => v (φ n) j) atTop (𝓝 (a j)) := tendsto_pi_nhds.1 hva
  refine ⟨φ, hφ, exists_weakConv_of_tendsto_outerExp (htight.comp_tendsto hφt)
    (hmeas.comp_tendsto hφt) fun f => ?_⟩
  refine exists_tendsto_of_forall_eventually_near fun ε hε => ?_
  obtain ⟨r, hr⟩ := exists_nat_ge ‖f‖
  obtain ⟨m, hm⟩ := exists_nat_gt (12 * r / ε)
  obtain ⟨k, hk⟩ := hcd m r f hr (ε / 6) (by positivity)
  set g := c m r k with hg
  have hgr : ‖g‖ ≤ r := hcn m r k
  obtain ⟨θ, hθ0, hθ⟩ := exists_uniform_near_compact (f - g).continuous (hKc m)
    (show 0 < ε / 6 by positivity)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hev : ∀ᶠ n in atTop, μ (φ n) {ω | X (φ n) ω ∉ thickening θ (K m)} <
      ENNReal.ofReal (2 / ((m : ℝ) + 1)) := by
    have hlt : ENNReal.ofReal (1 / ((m : ℝ) + 1)) < ENNReal.ofReal (2 / ((m : ℝ) + 1)) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (div_lt_div_of_pos_right (by norm_num) hm1)
    exact hφt.eventually (eventually_lt_of_limsup_lt (lt_of_le_of_lt (hKl m θ hθ0) hlt))
  have hconv : ∀ᶠ n in atTop, dist (v (φ n) (m, r, k)) (a (m, r, k)) < ε / 3 :=
    Metric.tendsto_nhds.1 (hcoord (m, r, k)) (ε / 3) (by positivity)
  refine ⟨a (m, r, k), ?_⟩
  filter_upwards [hev, hconv] with n hn hn'
  set A := {ω | X (φ n) ω ∉ thickening θ (K m)}
  have hbd : ∀ ω, |f (X (φ n) ω) - g (X (φ n) ω)| ≤ 2 * (r : ℝ) := by
    intro ω
    have h1 : |f (X (φ n) ω)| ≤ r :=
      ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm _)).trans hr
    have h2 : |g (X (φ n) ω)| ≤ r :=
      ((Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm _)).trans hgr
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hnear : ∀ ω, ω ∉ A → |f (X (φ n) ω) - g (X (φ n) ω)| ≤ ε / 3 := by
    intro ω hω
    obtain ⟨z, hz, hd⟩ := mem_thickening_iff.1 (not_not.1 hω)
    have h1 := hθ z hz (X (φ n) ω) z hd (by rw [dist_self]; exact hθ0)
    have h2 := hk z hz
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply] at h1
    rw [abs_lt] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hcmp := abs_outerExp_sub_le_of_near (ν := μ (φ n)) (isBoundedMap_comp f (X (φ n)))
    (isBoundedMap_comp g (X (φ n))) A (by positivity) (by positivity) hnear hbd
  have hA : ((μ (φ n)) A).toReal ≤ 2 / ((m : ℝ) + 1) := (ENNReal.toReal_lt_of_lt_ofReal hn).le
  have hmr : 12 * (r : ℝ) < ε * ((m : ℝ) + 1) := by
    rw [div_lt_iff₀ hε] at hm
    nlinarith
  have hbound : 2 * (r : ℝ) * ((μ (φ n)) A).toReal ≤ ε / 3 := by
    calc 2 * (r : ℝ) * ((μ (φ n)) A).toReal ≤ 2 * r * (2 / ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = 4 * r / ((m : ℝ) + 1) := by ring
      _ ≤ ε / 3 := by rw [div_le_iff₀ hm1]; linarith
  rw [Real.dist_eq] at hn'
  have := abs_sub_le (outerExp (μ (φ n)) fun ω => f (X (φ n) ω))
    (outerExp (μ (φ n)) fun ω => g (X (φ n) ω)) (a (m, r, k))
  have e : v (φ n) (m, r, k) = outerExp (μ (φ n)) fun ω => g (X (φ n) ω) := rfl
  rw [e] at hn'
  linarith

end Sequence

end EmpiricalProcess
