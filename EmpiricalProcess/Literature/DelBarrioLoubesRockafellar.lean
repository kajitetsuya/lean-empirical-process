/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesSubdifferential

/-!
# Rockafellar's theorem: cyclically monotone sets lie in subdifferentials

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951, use on p. 934 Rockafellar's theorem: a map
`T` is the subdifferential of a proper, lower semicontinuous, convex function if and only if it
is maximal cyclically monotone. This file proves the substantive direction, in every real inner
product space `E` (no completeness or finite dimension is needed), by the classical explicit
construction.

Let `Γ ⊆ E × E` be cyclically monotone (as a relation: `∑ᵢ ⟪yᵢ, x_{i+1} − xᵢ⟫ ≤ 0` along every
cycle of pairs `(xᵢ, yᵢ) ∈ Γ`), and fix `p = (x₀, y₀) ∈ Γ`. For a chain
`p = (x₀, y₀), (x₁, y₁), …, (x_k, y_k)` of points of `Γ`, put
`ℓ(x) = ∑_{i<k} ⟪yᵢ, x_{i+1} − xᵢ⟫ + ⟪y_k, x − x_k⟫` (`chainValue`), an affine function of
`x`. The function `f = sup ℓ` over all chains is convex and lower semicontinuous with values in
`(−∞, +∞]`, `f(x₀) ≤ 0` by cyclic monotonicity, and appending `(x, y) ∈ Γ` to a chain gives
`f(z) ≥ f(x) + ⟪y, z − x⟫`. Hence `f` is finite on the first projection of `Γ` and `Γ` lies in
the graph of `∂f`.

## Main declarations

* `chainValue`, `chainValues`, `rockafellarDomain`, `rockafellarPotential` — the affine chain
  functions, their values at a point, the effective domain `{f < ∞}` and `f` on it (real
  supremum).
* `isProperLSCConvex_rockafellarPotential`, `mem_subdiffOn_rockafellarPotential` — `f` is
  proper, convex and lower semicontinuous, and `y ∈ ∂f(x)` for every `(x, y) ∈ Γ`.
* `exists_isProperLSCConvex_subset_subdiffOn` — **Rockafellar's theorem** (inclusion form): a
  nonempty cyclically monotone relation lies in the graph of the subdifferential of a proper
  lower semicontinuous convex function.
* `rockafellarMaxCyclic` — the statement `RockafellarMaxCyclic E` holds: a maximal
  cyclically monotone map is the subdifferential of a proper lower semicontinuous convex
  function.
* `GraphConverges.isMaxCyclicallyMonotone'`, `exists_strictMono_graphConverges_subdiffOn'` —
  the second and third assertions of Theorem 2.6 (p. 934) without `RockafellarMaxCyclic`.
  Versions with no literature hypothesis (`GraphConverges.isMaxCyclicallyMonotone_of_nonempty`,
  `exists_strictMono_graphConverges_subdiffOn_of_isBounded`) are in
  `EmpiricalProcess.Literature.DelBarrioLoubesMaxMonotone`.
* Non-vacuity: `mem_subdiffOn_rockafellarPotential_example` (the cyclically monotone relation
  `{(t, 2t), (s, 2s)}` on `ℝ`, which lies in the subdifferential of the proper lower
  semicontinuous convex function built from it).

## Encoding

As in `EmpiricalProcess.Literature.DelBarrioLoubesSubdifferential`, the extended-valued `f` is
encoded by its effective domain `D` and a real function equal to `f` on `D`. The construction is
the classical one of R. T. Rockafellar, *Convex Analysis* (Princeton, 1970), reference [16] of
the paper. The inclusion form is likely Theorem 24.8 there and the maximal form (a maximal
cyclically monotone map is a subdifferential) likely Theorem 24.9; neither locator has been checked
against a local copy of the book. The construction is carried out here in full and uses no cited
result.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Set Filter
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Chain

/-- The affine function of a chain `z₀, …, z_k` of pairs `zᵢ = (xᵢ, yᵢ)`:
`ℓ(x) = ∑_{i<k} ⟪yᵢ, x_{i+1} − xᵢ⟫ + ⟪y_k, x − x_k⟫`. -/
noncomputable def chainValue {k : ℕ} (z : Fin (k + 1) → E × E) (x : E) : ℝ :=
  ∑ i : Fin k, ⟪(z i.castSucc).2, (z i.succ).1 - (z i.castSucc).1⟫ +
    ⟪(z (Fin.last k)).2, x - (z (Fin.last k)).1⟫

/-- The values at `x` of the chain functions of all chains in `Γ` starting at `p`. -/
def chainValues (Γ : Set (E × E)) (p : E × E) (x : E) : Set ℝ :=
  {r | ∃ (k : ℕ) (z : Fin (k + 1) → E × E), z 0 = p ∧ (∀ i, z i ∈ Γ) ∧ chainValue z x = r}

/-- The effective domain of Rockafellar's function: the points where the chain values are
bounded above. -/
def rockafellarDomain (Γ : Set (E × E)) (p : E × E) : Set E :=
  {x | BddAbove (chainValues Γ p x)}

/-- Rockafellar's function `f = sup ℓ` (real supremum; equal to `f` on `rockafellarDomain`). -/
noncomputable def rockafellarPotential (Γ : Set (E × E)) (p : E × E) (x : E) : ℝ :=
  sSup (chainValues Γ p x)

theorem chainValue_snoc {k : ℕ} (z : Fin (k + 1) → E × E) (q : E × E) (x : E) :
    chainValue (Fin.snoc (α := fun _ => E × E) z q) x = chainValue z q.1 + ⟪q.2, x - q.1⟫ := by
  simp only [chainValue, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc,
    Fin.succ_last, Fin.snoc_last]

theorem chainValue_eq_add_inner {k : ℕ} (z : Fin (k + 1) → E × E) (x : E) :
    chainValue z x = chainValue z 0 + ⟪(z (Fin.last k)).2, x⟫ := by
  simp only [chainValue, inner_sub_right, zero_sub, inner_neg_right]
  ring

theorem chainValue_const (p : E × E) (x : E) :
    chainValue (k := 0) (fun _ => p) x = ⟪p.2, x - p.1⟫ := by
  simp [chainValue]

/-- At the starting point, the chain function is the cyclic sum of the closed chain. -/
theorem chainValue_start {k : ℕ} (z : Fin (k + 1) → E × E) :
    chainValue z (z 0).1 = ∑ i : Fin (k + 1), ⟪(z i).2, (z (i + 1)).1 - (z i).1⟫ := by
  rw [Fin.sum_univ_castSucc, Fin.last_add_one]
  simp only [chainValue, Fin.coeSucc_eq_succ]

theorem continuous_chainValue {k : ℕ} (z : Fin (k + 1) → E × E) :
    Continuous (chainValue z) := by
  have : chainValue z = fun x => chainValue z 0 + ⟪(z (Fin.last k)).2, x⟫ :=
    funext (chainValue_eq_add_inner z)
  rw [this]
  fun_prop

theorem chainValue_combo {k : ℕ} (z : Fin (k + 1) → E × E) (x w : E) {a b : ℝ}
    (hab : a + b = 1) :
    chainValue z (a • x + b • w) = a * chainValue z x + b * chainValue z w := by
  rw [chainValue_eq_add_inner z (a • x + b • w), chainValue_eq_add_inner z x,
    chainValue_eq_add_inner z w, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  have : chainValue z 0 = (a + b) * chainValue z 0 := by rw [hab, one_mul]
  linarith

end Chain

section Rockafellar

variable {Γ : Set (E × E)} {p : E × E}

theorem chainValues_nonempty (hp : p ∈ Γ) (x : E) : (chainValues Γ p x).Nonempty :=
  ⟨_, 0, fun _ => p, rfl, fun _ => hp, rfl⟩

theorem add_inner_mem_chainValues {q : E × E} (hq : q ∈ Γ) {r : ℝ}
    (hr : r ∈ chainValues Γ p q.1) (w : E) : r + ⟪q.2, w - q.1⟫ ∈ chainValues Γ p w := by
  obtain ⟨k, z, hz0, hzΓ, rfl⟩ := hr
  refine ⟨k + 1, Fin.snoc (α := fun _ => E × E) z q, ?_, fun i => ?_, chainValue_snoc z q w⟩
  · have : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    rw [this, Fin.snoc_castSucc, hz0]
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; exact hq
    · rw [Fin.snoc_castSucc]; exact hzΓ j

/-- Cyclic monotonicity makes every chain value at the starting point nonpositive. -/
theorem le_zero_of_mem_chainValues
    (hΓ : IsCyclicallyMonotone (fun x => {y | (x, y) ∈ Γ})) {r : ℝ}
    (hr : r ∈ chainValues Γ p p.1) : r ≤ 0 := by
  obtain ⟨k, z, hz0, hzΓ, rfl⟩ := hr
  have h := hΓ k (fun i => (z i).1) (fun i => (z i).2) (fun i => hzΓ i)
  rw [← hz0, chainValue_start]
  exact h

theorem le_inner_of_mem_chainValues
    (hΓ : IsCyclicallyMonotone (fun x => {y | (x, y) ∈ Γ})) {q : E × E} (hq : q ∈ Γ) {r : ℝ}
    (hr : r ∈ chainValues Γ p q.1) : r ≤ ⟪q.2, q.1 - p.1⟫ := by
  have h := le_zero_of_mem_chainValues hΓ (add_inner_mem_chainValues hq hr p.1)
  have e : ⟪q.2, p.1 - q.1⟫ = -⟪q.2, q.1 - p.1⟫ := by
    rw [← inner_neg_right, neg_sub]
  linarith

theorem fst_mem_rockafellarDomain (hΓ : IsCyclicallyMonotone (fun x => {y | (x, y) ∈ Γ}))
    {q : E × E} (hq : q ∈ Γ) : q.1 ∈ rockafellarDomain Γ p :=
  ⟨_, fun _ hr => le_inner_of_mem_chainValues hΓ hq hr⟩

/-- The subgradient inequality: every `(x, y) ∈ Γ` has `f x + ⟪y, w − x⟫ ≤ f w` on the domain. -/
theorem rockafellarPotential_add_inner_le (hp : p ∈ Γ) {q : E × E} (hq : q ∈ Γ) {w : E}
    (hw : w ∈ rockafellarDomain Γ p) :
    rockafellarPotential Γ p q.1 + ⟪q.2, w - q.1⟫ ≤ rockafellarPotential Γ p w := by
  have hle : rockafellarPotential Γ p q.1 ≤ rockafellarPotential Γ p w - ⟪q.2, w - q.1⟫ :=
    csSup_le (chainValues_nonempty hp q.1) fun r hr => by
      have := le_csSup hw (add_inner_mem_chainValues hq hr w)
      rw [rockafellarPotential]
      linarith
  linarith

theorem convex_rockafellarDomain : Convex ℝ (rockafellarDomain Γ p) := by
  intro x hx w hw a b ha hb hab
  obtain ⟨Mx, hMx⟩ := hx
  obtain ⟨Mw, hMw⟩ := hw
  refine ⟨a * Mx + b * Mw, ?_⟩
  rintro _ ⟨k, z, hz0, hzΓ, rfl⟩
  rw [chainValue_combo z x w hab]
  have h1 := hMx ⟨k, z, hz0, hzΓ, rfl⟩
  have h2 := hMw ⟨k, z, hz0, hzΓ, rfl⟩
  have := mul_le_mul_of_nonneg_left h1 ha
  have := mul_le_mul_of_nonneg_left h2 hb
  linarith

theorem convexOn_rockafellarPotential (hp : p ∈ Γ) :
    ConvexOn ℝ (rockafellarDomain Γ p) (rockafellarPotential Γ p) := by
  refine ⟨convex_rockafellarDomain, fun x hx w hw a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine csSup_le (chainValues_nonempty hp _) ?_
  rintro _ ⟨k, z, hz0, hzΓ, rfl⟩
  rw [chainValue_combo z x w hab]
  have h1 := le_csSup hx ⟨k, z, hz0, hzΓ, rfl⟩
  have h2 := le_csSup hw ⟨k, z, hz0, hzΓ, rfl⟩
  have := mul_le_mul_of_nonneg_left h1 ha
  have := mul_le_mul_of_nonneg_left h2 hb
  rw [rockafellarPotential, rockafellarPotential]
  linarith

/-- The epigraph of Rockafellar's function is the intersection of the (closed) epigraphs of the
chain functions. -/
theorem isClosed_epigraph_rockafellarPotential (hp : p ∈ Γ) :
    IsClosed {q : E × ℝ | q.1 ∈ rockafellarDomain Γ p ∧ rockafellarPotential Γ p q.1 ≤ q.2} := by
  have e : {q : E × ℝ | q.1 ∈ rockafellarDomain Γ p ∧ rockafellarPotential Γ p q.1 ≤ q.2} =
      ⋂ (k : ℕ) (z : Fin (k + 1) → E × E) (_ : z 0 = p ∧ ∀ i, z i ∈ Γ),
        {q : E × ℝ | chainValue z q.1 ≤ q.2} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨hd, hle⟩ k z ⟨hz0, hzΓ⟩
      exact (le_csSup hd ⟨k, z, hz0, hzΓ, rfl⟩).trans hle
    · intro h
      have hb : ∀ r ∈ chainValues Γ p q.1, r ≤ q.2 := by
        rintro _ ⟨k, z, hz0, hzΓ, rfl⟩
        exact h k z ⟨hz0, hzΓ⟩
      exact ⟨⟨q.2, hb⟩, csSup_le (chainValues_nonempty hp q.1) hb⟩
  rw [e]
  refine isClosed_iInter fun k => isClosed_iInter fun z => isClosed_iInter fun _ => ?_
  exact isClosed_le ((continuous_chainValue z).comp continuous_fst) continuous_snd

theorem isProperLSCConvex_rockafellarPotential (hp : p ∈ Γ)
    (hΓ : IsCyclicallyMonotone (fun x => {y | (x, y) ∈ Γ})) :
    IsProperLSCConvex (rockafellarDomain Γ p) (rockafellarPotential Γ p) :=
  ⟨⟨_, fst_mem_rockafellarDomain hΓ hp⟩, convexOn_rockafellarPotential hp,
    isClosed_epigraph_rockafellarPotential hp⟩

theorem mem_subdiffOn_rockafellarPotential (hp : p ∈ Γ)
    (hΓ : IsCyclicallyMonotone (fun x => {y | (x, y) ∈ Γ})) {q : E × E} (hq : q ∈ Γ) :
    q.2 ∈ subdiffOn (rockafellarDomain Γ p) (rockafellarPotential Γ p) q.1 :=
  ⟨fst_mem_rockafellarDomain hΓ hq, fun _ hw => rockafellarPotential_add_inner_le hp hq hw⟩

/-- **Rockafellar's theorem**, inclusion form (Rockafellar (1970), *Convex Analysis*, likely
Theorem 24.8; locator not checked against a local copy): a nonempty cyclically monotone
relation `Γ ⊆ E × E` lies in the graph of the subdifferential of a proper lower semicontinuous
convex function. -/
theorem exists_isProperLSCConvex_subset_subdiffOn (hne : Γ.Nonempty)
    (hΓ : IsCyclicallyMonotone (fun x => {y | (x, y) ∈ Γ})) :
    ∃ (D : Set E) (ψ : E → ℝ), IsProperLSCConvex D ψ ∧ ∀ q ∈ Γ, q.2 ∈ subdiffOn D ψ q.1 := by
  obtain ⟨p, hp⟩ := hne
  exact ⟨_, _, isProperLSCConvex_rockafellarPotential hp hΓ,
    fun _ hq => mem_subdiffOn_rockafellarPotential hp hΓ hq⟩

variable (E) in
/-- **Rockafellar's theorem**, maximal form (Rockafellar (1970), *Convex Analysis*, likely
Theorem 24.9; locator not checked against a local copy): the statement `RockafellarMaxCyclic E`,
proved in every real inner product space: a maximal cyclically monotone map is the
subdifferential of a proper lower semicontinuous convex function.
A maximal cyclically monotone map has a nonempty graph (the map `0 ↦ {0}` is cyclically
monotone), its graph lies in a subdifferential, which is cyclically monotone, and maximality
gives equality. -/
theorem rockafellarMaxCyclic : RockafellarMaxCyclic E := by
  intro T hT
  have hne : ({q : E × E | q.2 ∈ T q.1}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hT0 : T = fun _ => ∅ := funext fun x => eq_empty_of_forall_notMem fun y hy => by
      have : (x, y) ∈ ({q : E × E | q.2 ∈ T q.1}) := hy
      rw [h] at this
      exact this
    set T' : E → Set E := fun x => {y | x = 0 ∧ y = 0}
    have hT' : IsCyclicallyMonotone T' := by
      intro m x t ht
      refine (Finset.sum_eq_zero fun i _ => ?_).le
      rw [(ht i).2, inner_zero_left]
    have := hT.2 T' hT' (fun x => by rw [hT0]; exact empty_subset _)
    have h0 : (0 : E) ∈ T' 0 := ⟨rfl, rfl⟩
    rw [this, hT0] at h0
    exact h0
  obtain ⟨D, ψ, hψ, hsub⟩ := exists_isProperLSCConvex_subset_subdiffOn hne hT.1
  refine ⟨D, ψ, hψ, hT.2 _ (isCyclicallyMonotone_subdiffOn D ψ) fun x y hy => ?_⟩
  exact hsub (x, y) hy

/-- **Theorem 2.6, second assertion** (p. 934), corrected, without `RockafellarMaxCyclic`
(proved as `rockafellarMaxCyclic`): a graphical limit with nonempty graph of maximal cyclically
monotone maps is maximal cyclically monotone, given `SubdiffMaxMonotone` and
`GraphLimitMaxMonotone`. Both hypotheses are removed in
`GraphConverges.isMaxCyclicallyMonotone_of_nonempty`
(`EmpiricalProcess.Literature.DelBarrioLoubesMaxMonotone`). -/
theorem GraphConverges.isMaxCyclicallyMonotone' [FiniteDimensional ℝ E]
    (h₁ : SubdiffMaxMonotone E) (h₃ : GraphLimitMaxMonotone E) {T : ℕ → E → Set E}
    {T' : E → Set E} (h : GraphConverges T T') (hT : ∀ n, IsMaxCyclicallyMonotone (T n))
    (hne : (setGraph T').Nonempty) : IsMaxCyclicallyMonotone T' :=
  h.isMaxCyclicallyMonotone h₁ (rockafellarMaxCyclic E) h₃ hT hne

/-- **Theorem 2.6, third assertion** (p. 934), without `RockafellarMaxCyclic` (proved as
`rockafellarMaxCyclic`), given `SubdiffMaxMonotone` and `GraphLimitMaxMonotone`. Both
hypotheses are removed in `exists_strictMono_graphConverges_subdiffOn_of_isBounded`
(`EmpiricalProcess.Literature.DelBarrioLoubesMaxMonotone`). -/
theorem exists_strictMono_graphConverges_subdiffOn' [FiniteDimensional ℝ E]
    (h₁ : SubdiffMaxMonotone E) (h₃ : GraphLimitMaxMonotone E)
    {D : ℕ → Set E} {ψ : ℕ → E → ℝ} (hψ : ∀ n, IsProperLSCConvex (D n) (ψ n)) {C K : Set E}
    (hC : Bornology.IsBounded C) (hK : Bornology.IsBounded K)
    (hfreq : ∃ᶠ n in atTop, ∃ x ∈ C, (subdiffOn (D n) (ψ n) x ∩ K).Nonempty) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (D' : Set E) (ψ' : E → ℝ), IsProperLSCConvex D' ψ' ∧
      (∃ x, (subdiffOn D' ψ' x).Nonempty) ∧
      GraphConverges (fun j => subdiffOn (D (φ j)) (ψ (φ j))) (subdiffOn D' ψ') :=
  exists_strictMono_graphConverges_subdiffOn h₁ (rockafellarMaxCyclic E) h₃ hψ hC hK hfreq

end Rockafellar

section Example

/-- Non-vacuity of Rockafellar's theorem: on `ℝ`, the two-point relation `{(t, 2t), (s, 2s)}`
(part of the graph of the derivative of `x ↦ x²`) is cyclically monotone, so both pairs lie in
the subdifferential of the proper lower semicontinuous convex function built from it. -/
theorem mem_subdiffOn_rockafellarPotential_example (t s : ℝ) :
    IsProperLSCConvex (rockafellarDomain ({(t, 2 * t), (s, 2 * s)} : Set (ℝ × ℝ)) (t, 2 * t))
      (rockafellarPotential {(t, 2 * t), (s, 2 * s)} (t, 2 * t)) ∧
    2 * s ∈ subdiffOn (rockafellarDomain ({(t, 2 * t), (s, 2 * s)} : Set (ℝ × ℝ)) (t, 2 * t))
      (rockafellarPotential {(t, 2 * t), (s, 2 * s)} (t, 2 * t)) s := by
  have hΓ : IsCyclicallyMonotone
      (fun x : ℝ => {y | (x, y) ∈ ({(t, 2 * t), (s, 2 * s)} : Set (ℝ × ℝ))}) := by
    intro m x y hy
    refine isCyclicallyMonotone_subdiffOn univ (fun x : ℝ => x ^ 2) m x y fun i => ?_
    refine ⟨trivial, fun z _ => ?_⟩
    have hyi : y i = 2 * x i := by
      have h := hy i
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    rw [hyi, Real.inner_apply]
    nlinarith [sq_nonneg (z - x i)]
  exact ⟨isProperLSCConvex_rockafellarPotential (Or.inl rfl) hΓ,
    mem_subdiffOn_rockafellarPotential (Or.inl rfl) hΓ (q := (s, 2 * s)) (Or.inr rfl)⟩

end Example

end EmpiricalProcess.DelBarrioLoubes
