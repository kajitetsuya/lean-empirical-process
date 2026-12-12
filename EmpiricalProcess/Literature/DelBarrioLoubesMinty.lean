/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesMaxMonotone
import Mathlib.Topology.Sion

/-!
# Minty's theorem in finite dimension and graphical limits of maximal monotone maps

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951, prove the second assertion of Theorem 2.6
(p. 934) by quoting that a graphical limit of maximal monotone maps on `ℝᵈ` is maximal monotone
(R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998, Theorem 12.32;
locator as quoted on p. 935, not checked against a copy of the book). In
`EmpiricalProcess.Literature.DelBarrioLoubesSubdifferential` this fact is the statement
`GraphLimitMaxMonotone E`, and `EmpiricalProcess.Literature.DelBarrioLoubesMaxMonotone` reduces it
to the range condition. This file proves the range condition for every maximal monotone map on
a finite-dimensional real inner product space (Minty's theorem), and hence
`GraphLimitMaxMonotone E` itself.

## Main declarations

* `exists_forall_inner_add_sub_nonpos` — **Minty's lemma, finite form** (any real inner product
  space): finitely many points `(aᵢ, bᵢ)` forming a monotone relation admit `x` with
  `⟪x + bᵢ, x − aᵢ⟫ ≤ 0` for all `i`.
* `IsMaxMonotoneOperator.mem_of_forall_inner_nonneg` — a point monotonically related to the
  whole graph of a maximal monotone map lies in the graph.
* `IsMaxMonotoneOperator.exists_sub_mem` — **Minty's theorem** (finite dimension): if `T` is
  maximal monotone, every `c` has some `x` with `c − x ∈ T x`.
* `isMaxMonotoneOperator_iff` — in finite dimension, maximal monotone ⟺ monotone with the
  range condition.
* `graphLimitMaxMonotone` — `GraphLimitMaxMonotone E` holds for every finite-dimensional `E`;
  `GraphConverges.isMaxMonotoneOperator_of_isMaxMonotoneOperator` is the same statement in
  dot-notation form.
* Non-vacuity: `isMaxMonotoneOperator_rotation_of_graphConverges_example` — in the plane `ℂ`,
  the maps `z ↦ {i z + v/(n+1)}` are maximal monotone but not cyclically monotone, and their
  graphical limit, the rotation `z ↦ {i z}`, is maximal monotone.

## Method

For the finite lemma, let `Δ` be the probability simplex in `ℝ^ι`, `x(λ) = ∑ⱼ λⱼ aⱼ`, and
`f(λ, μ) = ∑ᵢ μᵢ ⟪x(λ) + bᵢ, x(λ) − aᵢ⟫` (written with `∑ μᵢ = 1` as
`‖x(λ)‖² + ⟪∑ᵢ μᵢ (bᵢ − aᵢ), x(λ)⟫ − ∑ᵢ μᵢ ⟪bᵢ, aᵢ⟫`). It is convex and continuous in `λ` and
affine in `μ`, so Sion's minimax theorem (`Sion.exists_isSaddlePointOn`) gives a saddle point
`(λ*, μ*)`. On the diagonal,
`2 f(μ, μ) = −∑ᵢ ∑ⱼ μᵢ μⱼ ⟪bᵢ − bⱼ, aᵢ − aⱼ⟫ ≤ 0` by monotonicity, so
`f(λ*, eᵢ) ≤ f(μ*, μ*) ≤ 0` for every vertex `eᵢ`, which is the claim for `x = x(λ*)`.

For Minty's theorem, the sets `K(a, b) = {x | ⟪c − x − b, x − a⟫ ≥ 0}`, `(a, b)` in the graph,
are closed; each is contained in a closed ball, hence compact in finite dimension; the finite
lemma (applied to `(aᵢ, bᵢ − c)`) gives the finite intersection property. A point of the whole
intersection is monotonically related to the graph, so maximality puts `(x, c − x)` in it.

## Scope

* Minty's theorem holds in every real Hilbert space (G. J. Minty (1962), *Monotone (nonlinear)
  operators in Hilbert space*, Duke Math. J. 29, 341–346; locator not checked against a local
  copy); only the finite-dimensional case is proved here, which is the case of
  `GraphLimitMaxMonotone`. The finite form `exists_forall_inner_add_sub_nonpos` holds in every
  real inner product space. The Hilbert-space case is proved in
  `EmpiricalProcess.Literature.DelBarrioLoubesMintyHilbert`
  (`IsMaxMonotoneOperator.exists_sub_mem_of_completeSpace`).
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Finite

variable {ι : Type*} [Fintype ι]

/-- The probability simplex `{l | lᵢ ≥ 0, ∑ lᵢ = 1}` in `ι → ℝ`. -/
private def mintySimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}

private theorem convex_mintySimplex : Convex ℝ (mintySimplex ι) := by
  rintro l ⟨hl0, hl1⟩ m ⟨hm0, hm1⟩ s t hs ht hst
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hl0 i)) (mul_nonneg ht (hm0 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hl1, hm1, mul_one, hst]

private theorem isCompact_mintySimplex : IsCompact (mintySimplex ι) := by
  have hc : IsCompact (Set.pi univ fun _ : ι => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hc.of_isClosed_subset ?_ ?_
  · have e : mintySimplex ι = (⋂ i, {l : ι → ℝ | 0 ≤ l i}) ∩ {l | ∑ i, l i = 1} := by
      ext l; simp [mintySimplex]
    rw [e]
    exact IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const
      (continuous_apply i)) (isClosed_eq (by fun_prop) continuous_const)
  · rintro l ⟨hl0, hl1⟩ i -
    refine ⟨hl0 i, ?_⟩
    rw [← hl1]
    exact Finset.single_le_sum (fun j _ => hl0 j) (Finset.mem_univ i)

private theorem single_mem_mintySimplex [DecidableEq ι] (i : ι) :
    (Pi.single i 1 : ι → ℝ) ∈ mintySimplex ι := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simp
    · simp [h]
  · simp

private theorem inner_sum_smul_sum_smul (l : ι → ℝ) (u v : ι → E) :
    ⟪∑ i, l i • u i, ∑ j, l j • v j⟫ = ∑ i, ∑ j, l i * l j * ⟪u i, v j⟫ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right]
  ring

/-- The saddle function of the finite Minty lemma. -/
private noncomputable def mintyFun (a b : ι → E) (l m : ι → ℝ) : ℝ :=
  ‖∑ j, l j • a j‖ ^ 2 + ⟪∑ i, m i • (b i - a i), ∑ j, l j • a j⟫ - ∑ i, m i * ⟪b i, a i⟫

private theorem mintyFun_eq (a b : ι → E) (l m : ι → ℝ) :
    mintyFun a b l m = ‖Fintype.linearCombination ℝ a l‖ ^ 2 +
      ⟪Fintype.linearCombination ℝ (fun i => b i - a i) m, Fintype.linearCombination ℝ a l⟫ -
      Fintype.linearCombination ℝ (fun i => ⟪b i, a i⟫) m := by
  simp [mintyFun, Fintype.linearCombination_apply, smul_eq_mul]

private theorem convexOn_mintyFun (a b : ι → E) (m : ι → ℝ) :
    ConvexOn ℝ (mintySimplex ι) (fun l => mintyFun a b l m) := by
  set La := Fintype.linearCombination ℝ a
  have h1 : ConvexOn ℝ (mintySimplex ι) (fun l => ‖La l‖ ^ 2) := by
    have h := (((convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2).comp_linearMap La)
    exact (h.subset (subset_univ _) (convex_mintySimplex)).congr fun _ _ => rfl
  have h2 : ConvexOn ℝ (mintySimplex ι) (fun l =>
      ⟪Fintype.linearCombination ℝ (fun i => b i - a i) m, La l⟫) :=
    ((innerSL ℝ (Fintype.linearCombination ℝ (fun i => b i - a i) m)).toLinearMap.comp
      La).convexOn (convex_mintySimplex)
  refine ((h1.add h2).add_const
    (-Fintype.linearCombination ℝ (fun i => ⟪b i, a i⟫) m)).congr fun l _ => ?_
  simp only [Pi.add_apply, mintyFun_eq, La]
  ring

private theorem concaveOn_mintyFun (a b : ι → E) (l : ι → ℝ) :
    ConcaveOn ℝ (mintySimplex ι) (fun m => mintyFun a b l m) := by
  set La := Fintype.linearCombination ℝ a
  have h : ConcaveOn ℝ (mintySimplex ι) (fun m =>
      ((innerSL ℝ (La l)).toLinearMap.comp
        (Fintype.linearCombination ℝ (fun i => b i - a i)) -
        Fintype.linearCombination ℝ (fun i => ⟪b i, a i⟫)) m) :=
    LinearMap.concaveOn _ (convex_mintySimplex)
  refine (h.add_const (‖La l‖ ^ 2)).congr fun m _ => ?_
  simp only [mintyFun_eq, La, Pi.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply]
  rw [real_inner_comm]
  ring

private theorem continuous_mintyFun_left (a b : ι → E) (m : ι → ℝ) :
    Continuous fun l => mintyFun a b l m := by
  unfold mintyFun; fun_prop

private theorem continuous_mintyFun_right (a b : ι → E) (l : ι → ℝ) :
    Continuous fun m => mintyFun a b l m := by
  unfold mintyFun; fun_prop

private theorem mintyFun_self_nonpos (a b : ι → E)
    (hmono : ∀ i j, 0 ≤ ⟪b i - b j, a i - a j⟫) {l : ι → ℝ} (hl : l ∈ mintySimplex ι) :
    mintyFun a b l l ≤ 0 := by
  have hs : ∑ j, l j = 1 := hl.2
  have hsum : 0 ≤ ∑ i, ∑ j, l i * l j * ⟪b i - b j, a i - a j⟫ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hl.1 i) (hl.1 j)) (hmono i j)
  have e1 : ‖∑ j, l j • a j‖ ^ 2 = ∑ i, ∑ j, l i * l j * ⟪a i, a j⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sum_smul_sum_smul]
  have e2 : ⟪∑ i, l i • (b i - a i), ∑ j, l j • a j⟫ =
      ∑ i, ∑ j, l i * l j * ⟪b i - a i, a j⟫ := inner_sum_smul_sum_smul _ _ _
  have e3 : ∑ i, l i * ⟪b i, a i⟫ = ∑ i, ∑ j, l i * l j * ⟪b i, a i⟫ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hs, mul_one]
  have e4 : ∑ i, ∑ j, l i * l j * ⟪b j, a j⟫ = ∑ i, ∑ j, l i * l j * ⟪b i, a i⟫ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e5 : ∑ i, ∑ j, l i * l j * ⟪b j, a i⟫ = ∑ i, ∑ j, l i * l j * ⟪b i, a j⟫ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hexp : ∑ i, ∑ j, l i * l j * ⟪b i - b j, a i - a j⟫ =
      ∑ i, ∑ j, l i * l j * ⟪b i, a i⟫ - ∑ i, ∑ j, l i * l j * ⟪b i, a j⟫ -
        ∑ i, ∑ j, l i * l j * ⟪b j, a i⟫ + ∑ i, ∑ j, l i * l j * ⟪b j, a j⟫ := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hval : mintyFun a b l l = ∑ i, ∑ j, l i * l j * ⟪b i, a j⟫ -
      ∑ i, ∑ j, l i * l j * ⟪b i, a i⟫ := by
    rw [mintyFun, e1, e2, e3]
    simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hexp, e4, e5] at hsum
  rw [hval]
  linarith

/-- **Minty's lemma, finite form.** Let `(aᵢ, bᵢ)`, `i ∈ ι`, be finitely many points of a real
inner product space forming a monotone relation: `⟪bᵢ − bⱼ, aᵢ − aⱼ⟫ ≥ 0`. Then some `x` has
`⟪x + bᵢ, x − aᵢ⟫ ≤ 0` for every `i`, that is, `(x, −x)` is monotonically related to every
`(aᵢ, bᵢ)`. -/
theorem exists_forall_inner_add_sub_nonpos (a b : ι → E)
    (hmono : ∀ i j, 0 ≤ ⟪b i - b j, a i - a j⟫) :
    ∃ x : E, ∀ i, ⟪x + b i, x - a i⟫ ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun i => isEmptyElim i⟩
  have hne : (mintySimplex ι).Nonempty := ⟨_, single_mem_mintySimplex (Classical.arbitrary ι)⟩
  obtain ⟨l₀, hl₀, m₀, hm₀, hsad⟩ := Sion.exists_isSaddlePointOn (f := mintyFun a b) hne
    (convex_mintySimplex) isCompact_mintySimplex
    (fun m _ => (continuous_mintyFun_left a b m).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun m _ => (convexOn_mintyFun a b m).quasiconvexOn) (convex_mintySimplex) hne
    isCompact_mintySimplex
    (fun l _ => (continuous_mintyFun_right a b l).upperSemicontinuous.upperSemicontinuousOn _)
    (fun l _ => (concaveOn_mintyFun a b l).quasiconcaveOn)
  refine ⟨∑ j, l₀ j • a j, fun i => ?_⟩
  have h := (hsad m₀ hm₀ (Pi.single i 1) (single_mem_mintySimplex i)).trans
    (mintyFun_self_nonpos a b hmono hm₀)
  have e : mintyFun a b l₀ (Pi.single i 1) =
      ⟪∑ j, l₀ j • a j + b i, ∑ j, l₀ j • a j - a i⟫ := by
    simp only [mintyFun, Pi.single_apply, ite_smul, one_smul, zero_smul, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (a i) (∑ j, l₀ j • a j)]
    ring
  rw [e] at h
  exact h

end Finite

section Minty

/-- **Maximality, pointwise form**: if `T` is maximal monotone and `(x, y)` is monotonically
related to every point of the graph of `T`, then `y ∈ T x`. -/
theorem IsMaxMonotoneOperator.mem_of_forall_inner_nonneg {T : E → Set E}
    (hT : IsMaxMonotoneOperator T) {x y : E}
    (h : ∀ a b, b ∈ T a → 0 ≤ ⟪y - b, x - a⟫) : y ∈ T x := by
  set T' : E → Set E := fun z => T z ∪ {w | z = x ∧ w = y} with hT'
  have hmono : IsMonotoneOperator T' := by
    rintro x₀ x₁ t₀ t₁ (h₀ | ⟨e₀, f₀⟩) (h₁ | ⟨e₁, f₁⟩)
    · exact hT.1 _ _ _ _ h₀ h₁
    · subst e₁ f₁; exact h _ _ h₀
    · subst e₀ f₀
      have := h _ _ h₁
      rwa [← inner_neg_neg, neg_sub, neg_sub] at this
    · subst e₀ f₀ e₁ f₁; simp
  have heq := hT.2 T' hmono (fun z => subset_union_left)
  have hy : y ∈ T' x := Or.inr ⟨rfl, rfl⟩
  rwa [heq] at hy

/-- **Minty's theorem** in finite dimension: if `T` is maximal monotone on a finite-dimensional
real inner product space, then `I + T` is onto: every `c` has some `x` with `c − x ∈ T x`.
The finite form (`exists_forall_inner_add_sub_nonpos`) gives, for every finite part of the
graph, a point `x` with `(x, c − x)` monotonically related to it; the sets of such `x` are
closed, and bounded for a fixed graph point, so compactness gives a point related to the whole
graph, which lies in the graph by maximality. -/
theorem IsMaxMonotoneOperator.exists_sub_mem [FiniteDimensional ℝ E] {T : E → Set E}
    (hT : IsMaxMonotoneOperator T) (c : E) : ∃ x, c - x ∈ T x := by
  classical
  set K : setGraph T → Set E :=
    fun p => {x | 0 ≤ ⟪c - x - (p : E × E).2, x - (p : E × E).1⟫} with hK
  have hKc : ∀ p, IsClosed (K p) := fun p => isClosed_le continuous_const (by fun_prop)
  suffices hx : (⋂ p, K p).Nonempty by
    obtain ⟨x, hx⟩ := hx
    exact ⟨x, hT.mem_of_forall_inner_nonneg fun a b hab => mem_iInter.1 hx ⟨(a, b), hab⟩⟩
  rcases (setGraph T).eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · refine ⟨0, mem_iInter.2 fun p => ?_⟩
    exact ((Set.eq_empty_iff_forall_notMem.1 h0) p p.2).elim
  have hfin : ∀ s : Finset (E × E), (∀ p ∈ s, p ∈ setGraph T) →
      ∃ x, ∀ p ∈ s, 0 ≤ ⟪c - x - p.2, x - p.1⟫ := by
    intro s hs
    obtain ⟨x, hx⟩ := exists_forall_inner_add_sub_nonpos (ι := s) (fun p => (p : E × E).1)
      (fun p => (p : E × E).2 - c) (fun p q => by
        have := hT.1 _ _ _ _ (hs q q.2) (hs p p.2)
        simpa only [sub_sub_sub_cancel_right] using this)
    refine ⟨x, fun p hp => ?_⟩
    have h1 := hx ⟨p, hp⟩
    have e : c - x - p.2 = -(x + (p.2 - c)) := by abel
    rw [e, inner_neg_left]
    exact neg_nonneg.2 h1
  have hcpt : IsCompact (K ⟨p₀, hp₀⟩) := by
    refine (isCompact_closedBall p₀.1 ‖c - p₀.1 - p₀.2‖).of_isClosed_subset (hKc _) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hm : 0 ≤ ⟪(c - p₀.1 - p₀.2) - (x - p₀.1), x - p₀.1⟫ := by
      have e : (c - p₀.1 - p₀.2) - (x - p₀.1) = c - x - p₀.2 := by abel
      rw [e]; exact hx
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hm
    have hcs := real_inner_le_norm (c - p₀.1 - p₀.2) (x - p₀.1)
    nlinarith [norm_nonneg (x - p₀.1), norm_nonneg (c - p₀.1 - p₀.2)]
  obtain ⟨x, -, hx⟩ := hcpt.inter_iInter_nonempty K hKc fun u => by
    obtain ⟨x, hx⟩ := hfin (insert p₀ (u.image Subtype.val)) (by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hp₀
      · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
        exact q.2)
    refine ⟨x, hx p₀ (Finset.mem_insert_self _ _), mem_iInter₂.2 fun q hq => ?_⟩
    exact hx q (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq))
  exact ⟨x, hx⟩

/-- **Characterization of maximal monotone maps** (finite dimension): a map is maximal
monotone if and only if it is monotone and `I + T` is onto. -/
theorem isMaxMonotoneOperator_iff [FiniteDimensional ℝ E] {T : E → Set E} :
    IsMaxMonotoneOperator T ↔ IsMonotoneOperator T ∧ ∀ c, ∃ x, c - x ∈ T x :=
  ⟨fun h => ⟨h.1, h.exists_sub_mem⟩, fun h => h.1.isMaxMonotoneOperator h.2⟩

variable (E) in
/-- **Graphical limits of maximal monotone maps are maximal monotone** (finite dimension):
`GraphLimitMaxMonotone E` holds for every finite-dimensional real inner product space `E`.
This is the fact quoted from Rockafellar and Wets (1998), Theorem 12.32, in the proof of
del Barrio and Loubes (2019), Theorem 2.6 (p. 935), with the nonempty-limit proviso that the
statement needs (a graphical limit can be empty). -/
theorem graphLimitMaxMonotone [FiniteDimensional ℝ E] : GraphLimitMaxMonotone E :=
  graphLimitMaxMonotone_of_range E fun _ hT => hT.exists_sub_mem

/-- **Graphical limits of maximal monotone maps** (finite dimension), in the form used on p. 935
of del Barrio and Loubes (2019): if maximal monotone maps `Tₙ` converge graphically to `T'`
with nonempty graph, then `T'` is maximal monotone. -/
theorem GraphConverges.isMaxMonotoneOperator_of_isMaxMonotoneOperator [FiniteDimensional ℝ E]
    {T : ℕ → E → Set E} {T' : E → Set E} (h : GraphConverges T T')
    (hT : ∀ n, IsMaxMonotoneOperator (T n)) (hne : (setGraph T').Nonempty) :
    IsMaxMonotoneOperator T' :=
  graphLimitMaxMonotone E T T' hT h hne

end Minty

section Examples

omit [InnerProductSpace ℝ E] in
/-- Translates `Tₙ(x) = {f x + wₙ}` of a continuous `f` with `wₙ → 0` converge graphically to
`x ↦ {f x}`. -/
private theorem graphConverges_comp_add_of_tendsto_zero {f : E → E} (hf : Continuous f)
    {w : ℕ → E} (hw : Tendsto w atTop (𝓝 0)) :
    GraphConverges (fun n x => ({f x + w n} : Set E)) (fun x => {f x}) := by
  have hout : outerLimit (fun n => setGraph (fun x => ({f x + w n} : Set E))) ⊆
      setGraph (fun x : E => ({f x} : Set E)) := by
    rintro ⟨x, y⟩ ⟨φ, hφ, p, hp, hlim⟩
    have h1 : Tendsto (fun j => (p j).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hlim
    have h2 : Tendsto (fun j => (p j).2) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hlim
    have h3 : Tendsto (fun j => f (p j).1 + w (φ j)) atTop (𝓝 (f x + 0)) :=
      ((hf.tendsto x).comp h1).add (hw.comp hφ.tendsto_atTop)
    have e : (fun j => (p j).2) = fun j => f (p j).1 + w (φ j) := funext fun j => hp j
    rw [e] at h2
    rw [add_zero] at h3
    exact tendsto_nhds_unique h2 h3
  have hin : setGraph (fun x : E => ({f x} : Set E)) ⊆
      innerLimit (fun n => setGraph (fun x => ({f x + w n} : Set E))) := by
    rintro ⟨x, y⟩ hxy
    have hy : y = f x := hxy
    subst hy
    refine ⟨fun n => (x, f x + w n), Eventually.of_forall fun n => rfl, ?_⟩
    have := (tendsto_const_nhds (x := f x)).add hw
    rw [add_zero] at this
    exact tendsto_const_nhds.prodMk_nhds this
  exact ⟨hout.antisymm (hin.trans (innerLimit_subset_outerLimit _)),
    ((innerLimit_subset_outerLimit _).trans hout).antisymm hin⟩

private theorem inner_I_mul_self (z : ℂ) : ⟪Complex.I * z, z⟫ = 0 := by
  rw [Complex.inner]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- The rotated translate `z ↦ {i z + w}` of the plane `ℂ` is maximal monotone. -/
private theorem isMaxMonotoneOperator_I_mul_add (w : ℂ) :
    IsMaxMonotoneOperator (fun z : ℂ => ({Complex.I * z + w} : Set ℂ)) := by
  refine isMaxMonotoneOperator_iff.2 ⟨fun x₀ x₁ t₀ t₁ h₀ h₁ => ?_, fun c => ?_⟩
  · rw [mem_singleton_iff] at h₀ h₁
    subst h₀ h₁
    have e : Complex.I * x₁ + w - (Complex.I * x₀ + w) = Complex.I * (x₁ - x₀) := by ring
    rw [e, inner_I_mul_self]
  · refine ⟨(c - w) / (1 + Complex.I), ?_⟩
    rw [mem_singleton_iff]
    have h : (1 + Complex.I) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    field_simp
    ring

/-- The rotated translate `z ↦ {i z + w}` of the plane `ℂ` is not cyclically monotone: the
cycle `1, i, −1, −i` gives `∑ ⟪tₖ, x_{k+1} − xₖ⟫ = 4`. -/
private theorem not_isCyclicallyMonotone_I_mul_add (w : ℂ) :
    ¬ IsCyclicallyMonotone (fun z : ℂ => ({Complex.I * z + w} : Set ℂ)) := by
  intro h
  have h4 := h 3 ![1, Complex.I, -1, -Complex.I]
    (fun k => Complex.I * ![1, Complex.I, -1, -Complex.I] k + w) (fun k => rfl)
  simp [Fin.sum_univ_succ, Complex.inner, Complex.mul_re, Complex.mul_im] at h4
  linarith

/-- Non-vacuity of `graphLimitMaxMonotone` beyond the cyclically monotone case: in the plane
`ℂ` (a two-dimensional real inner product space), for `v ∈ ℂ` the maps
`Tₙ(z) = {i z + v/(n+1)}` are maximal monotone but not cyclically monotone (so they are not
subdifferentials), they converge graphically to the rotation `z ↦ {i z}`, whose graph is
nonempty, and the rotation is maximal monotone and not cyclically monotone. -/
theorem isMaxMonotoneOperator_rotation_of_graphConverges_example (v : ℂ) :
    (∀ n : ℕ, IsMaxMonotoneOperator
      (fun z : ℂ => ({Complex.I * z + (1 / ((n : ℝ) + 1)) • v} : Set ℂ))) ∧
    (∀ n : ℕ, ¬ IsCyclicallyMonotone
      (fun z : ℂ => ({Complex.I * z + (1 / ((n : ℝ) + 1)) • v} : Set ℂ))) ∧
    GraphConverges (fun (n : ℕ) (z : ℂ) => ({Complex.I * z + (1 / ((n : ℝ) + 1)) • v} : Set ℂ))
      (fun z => {Complex.I * z}) ∧
    (setGraph (fun z : ℂ => ({Complex.I * z} : Set ℂ))).Nonempty ∧
    IsMaxMonotoneOperator (fun z : ℂ => ({Complex.I * z} : Set ℂ)) ∧
    ¬ IsCyclicallyMonotone (fun z : ℂ => ({Complex.I * z} : Set ℂ)) := by
  have hw : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • v) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
    rwa [zero_smul] at this
  have hconv := graphConverges_comp_add_of_tendsto_zero (f := fun z : ℂ => Complex.I * z)
    (by fun_prop) hw
  have hT := fun n : ℕ => isMaxMonotoneOperator_I_mul_add ((1 / ((n : ℝ) + 1)) • v)
  have hne : (setGraph (fun z : ℂ => ({Complex.I * z} : Set ℂ))).Nonempty := ⟨(0, 0), by simp⟩
  have hrot : (fun z : ℂ => ({Complex.I * z} : Set ℂ)) =
      fun z => {Complex.I * z + 0} := funext fun z => by rw [add_zero]
  refine ⟨hT, fun n => not_isCyclicallyMonotone_I_mul_add _, hconv, hne,
    hconv.isMaxMonotoneOperator_of_isMaxMonotoneOperator hT hne, ?_⟩
  rw [hrot]
  exact not_isCyclicallyMonotone_I_mul_add 0

end Examples

end EmpiricalProcess.DelBarrioLoubes
