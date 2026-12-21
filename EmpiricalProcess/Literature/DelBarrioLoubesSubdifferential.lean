/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesGraphical
import EmpiricalProcess.Literature.DelBarrioLoubesPotential

/-!
# del Barrio and Loubes (2019), Theorem 2.6: subdifferentials and maximal monotone limits

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

This file formalizes subdifferentials of proper convex functions with values in `ℝ ∪ {+∞}`, and
the second and third assertions of Theorem 2.6 (p. 934). The first assertion (a graphical limit
of cyclically monotone maps is cyclically monotone) is
`EmpiricalProcess.DelBarrioLoubes.GraphConverges.isCyclicallyMonotone`.

## Encoding of extended-valued convex functions

A function `f : E → ℝ ∪ {+∞}` that never takes the value `−∞` is encoded by its effective
domain `D = {f < ∞}` and a real function `ψ` that agrees with `f` on `D` (its values off `D` are
irrelevant). Then
* `subdiffOn D ψ x = {s | x ∈ D ∧ ∀ z ∈ D, ψ x + ⟪s, z − x⟫ ≤ ψ z}` is exactly the
  subdifferential `∂f(x)` (empty off `D`; for `z ∉ D` the subgradient inequality holds trivially
  since `f z = +∞`);
* `IsProperLSCConvex D ψ` (`D` nonempty, `ψ` convex on the convex set `D`, and the epigraph
  `{(x, t) | x ∈ D ∧ ψ x ≤ t}` closed) says that `f` is proper, convex and lower
  semicontinuous.

## Main declarations

* `isCyclicallyMonotone_subdiffOn` — subdifferentials are cyclically monotone (p. 934; this
  direction of Rockafellar's theorem needs no hypothesis on `ψ`).
* `IsMaxMonotoneOperator`, `IsMaxCyclicallyMonotone` — maximality (p. 934).
* `IsMaxMonotoneOperator.isMaxCyclicallyMonotone` — a cyclically monotone map that is maximal
  monotone is maximal cyclically monotone (the last step of the proof of Theorem 2.6, p. 935).
* `exists_graphConverges_not_isMaxCyclicallyMonotone` — **the second assertion of Theorem 2.6
  as printed is false**: `Tₙ(x) = {n}` on `ℝ` (the subdifferential of `x ↦ n x`) is maximal
  cyclically monotone and converges graphically to the empty map, which is not maximal.
* `GraphConverges.isMaxCyclicallyMonotone` — **Theorem 2.6, second assertion** (p. 934),
  corrected: a graphical limit of maximal cyclically monotone maps whose graph is nonempty is
  maximal cyclically monotone. Hypotheses: `SubdiffMaxMonotone`, `RockafellarMaxCyclic`,
  `GraphLimitMaxMonotone`; `RockafellarMaxCyclic` is proved as `rockafellarMaxCyclic` in
  `EmpiricalProcess.Literature.DelBarrioLoubesRockafellar`, which also states this result
  without it. The version with no literature hypothesis is
  `GraphConverges.isMaxCyclicallyMonotone_of_nonempty` in
  `EmpiricalProcess.Literature.DelBarrioLoubesMaxMonotone`.
* `exists_strictMono_graphConverges_subdiffOn` — **Theorem 2.6, third assertion** (p. 934):
  if `ψₙ` are proper lower semicontinuous convex functions and, for bounded `C`, `K` and
  infinitely many `n`, some `xₙ ∈ C` has `∂ψₙ(xₙ) ∩ K ≠ ∅`, then a subsequence of `∂ψₙ`
  converges graphically to `∂ψ` for a proper lower semicontinuous convex `ψ`. Same hypotheses
  (again stated without `RockafellarMaxCyclic` in
  `EmpiricalProcess.Literature.DelBarrioLoubesRockafellar`). The version with no literature
  hypothesis is `exists_strictMono_graphConverges_subdiffOn_of_isBounded` in
  `EmpiricalProcess.Literature.DelBarrioLoubesMaxMonotone`.
* `isProperLSCConvex_halfSqNorm`, `subdiffOn_univ_halfSqNorm` — non-vacuity: `‖x‖²/2` on `E`
  is proper, lower semicontinuous and convex, with `∂(‖·‖²/2)(x) = {x}`.

## Literature statements (all now proved)

The proofs of the second and third assertions in the paper rest on three results of
Rockafellar and Wets (1998), *Variational Analysis*, which are not in Mathlib and are stated here
as `Prop`s (all true in finite-dimensional real inner product spaces). The second,
`RockafellarMaxCyclic`, is proved as `rockafellarMaxCyclic` in
`EmpiricalProcess.Literature.DelBarrioLoubesRockafellar`. The first is proved for complete
spaces as `subdiffMaxMonotone` in `EmpiricalProcess.Literature.DelBarrioLoubesMaxMonotone`,
which also states both assertions without these hypotheses
(`GraphConverges.isMaxCyclicallyMonotone_of_nonempty`,
`exists_strictMono_graphConverges_subdiffOn_of_isBounded`). The third is proved in finite
dimension as `graphLimitMaxMonotone` in `EmpiricalProcess.Literature.DelBarrioLoubesMinty`:
* `SubdiffMaxMonotone E` — Rockafellar and Wets (1998), Theorem 12.17 (Rockafellar (1970),
  *Convex Analysis*, Corollary 31.5.2): the subdifferential of a proper lower semicontinuous
  convex function is maximal monotone;
* `RockafellarMaxCyclic E` — Rockafellar's theorem, Rockafellar and Wets (1998),
  Theorem 12.25 (Rockafellar (1970), likely Theorem 24.9; neither locator checked against a
  local copy): every maximal cyclically monotone map is the subdifferential of a proper lower
  semicontinuous convex function;
* `GraphLimitMaxMonotone E` — Rockafellar and Wets (1998), Theorem 12.32: a graphical limit of
  maximal monotone maps whose graph is nonempty is maximal monotone (proved in finite dimension
  as `graphLimitMaxMonotone`).

## Paper error

The second assertion of Theorem 2.6 (p. 934) omits the nonemptiness of the limit graph. Graphical
convergence (p. 933) allows the empty limit, and the empty map is cyclically monotone but not
maximal (`exists_graphConverges_not_isMaxCyclicallyMonotone`). The third assertion, where
nonemptiness follows from the boundedness condition through Theorem 2.5 (b), is correct as
printed. The paper's claim (p. 934) that maximal cyclically monotone maps are maximal monotone
is used here in the form `SubdiffMaxMonotone` combined with `RockafellarMaxCyclic`.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology
open scoped RealInnerProductSpace

section Subdifferential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The subdifferential of the convex function equal to `ψ` on `D` and `+∞` off `D`:
`s ∈ subdiffOn D ψ x` iff `x ∈ D` and `ψ x + ⟪s, z − x⟫ ≤ ψ z` for all `z ∈ D`. -/
def subdiffOn (D : Set E) (ψ : E → ℝ) (x : E) : Set E :=
  {s | x ∈ D ∧ ∀ z ∈ D, ψ x + ⟪s, z - x⟫ ≤ ψ z}

theorem mem_subdiffOn {D : Set E} {ψ : E → ℝ} {x s : E} :
    s ∈ subdiffOn D ψ x ↔ x ∈ D ∧ ∀ z ∈ D, ψ x + ⟪s, z - x⟫ ≤ ψ z :=
  Iff.rfl

/-- The function equal to `ψ` on `D` and `+∞` off `D` is proper, convex and lower
semicontinuous: `D` is nonempty, `ψ` is convex on the convex set `D`, and the epigraph
`{(x, t) | x ∈ D ∧ ψ x ≤ t}` is closed. -/
def IsProperLSCConvex (D : Set E) (ψ : E → ℝ) : Prop :=
  D.Nonempty ∧ ConvexOn ℝ D ψ ∧ IsClosed {p : E × ℝ | p.1 ∈ D ∧ ψ p.1 ≤ p.2}

/-- Subdifferentials are cyclically monotone (p. 934): along a cycle `x₀, …, x_m, x₀` with
`tᵢ ∈ ∂ψ(xᵢ)`, the sum `∑ ⟪tᵢ, x_{i+1} − xᵢ⟫` is at most the telescoping sum
`∑ (ψ x_{i+1} − ψ xᵢ) = 0`. No convexity is needed. -/
theorem isCyclicallyMonotone_subdiffOn (D : Set E) (ψ : E → ℝ) :
    IsCyclicallyMonotone (subdiffOn D ψ) := by
  intro m x t ht
  have hle : ∀ i, ⟪t i, x (i + 1) - x i⟫ ≤ ψ (x (i + 1)) - ψ (x i) := fun i => by
    have := (ht i).2 (x (i + 1)) (ht (i + 1)).1
    linarith
  have hshift : ∑ i : Fin (m + 1), ψ (x (i + 1)) = ∑ i, ψ (x i) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => rfl
  calc ∑ i, ⟪t i, x (i + 1) - x i⟫ ≤ ∑ i, (ψ (x (i + 1)) - ψ (x i)) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = 0 := by rw [Finset.sum_sub_distrib, hshift, sub_self]

/-- A monotone map is *maximal monotone* (p. 934) if no monotone map has a strictly larger
graph. -/
def IsMaxMonotoneOperator (T : E → Set E) : Prop :=
  IsMonotoneOperator T ∧
    ∀ T' : E → Set E, IsMonotoneOperator T' → (∀ x, T x ⊆ T' x) → T' = T

/-- A cyclically monotone map is *maximal cyclically monotone* (p. 934) if no cyclically
monotone map has a strictly larger graph. -/
def IsMaxCyclicallyMonotone (T : E → Set E) : Prop :=
  IsCyclicallyMonotone T ∧
    ∀ T' : E → Set E, IsCyclicallyMonotone T' → (∀ x, T x ⊆ T' x) → T' = T

/-- A cyclically monotone map that is maximal monotone is maximal cyclically monotone: a
cyclically monotone enlargement is monotone (p. 935, end of the proof of Theorem 2.6). -/
theorem IsMaxMonotoneOperator.isMaxCyclicallyMonotone {T : E → Set E}
    (hm : IsMaxMonotoneOperator T) (hc : IsCyclicallyMonotone T) :
    IsMaxCyclicallyMonotone T :=
  ⟨hc, fun T' hT' hsub => hm.2 T' hT'.isMonotoneOperator hsub⟩

variable (E)

/-- **Literature hypothesis** (Rockafellar and Wets (1998), *Variational Analysis*,
Theorem 12.17; Rockafellar (1970), *Convex Analysis*, Corollary 31.5.2): the subdifferential of a
proper lower semicontinuous convex function is maximal monotone. True in every real Hilbert
space (proved as `subdiffMaxMonotone` in `EmpiricalProcess.Literature.DelBarrioLoubesMaxMonotone`),
indeed in every real Banach space (Rockafellar (1970), *On the maximal
monotonicity of subdifferential mappings*, Pacific J. Math. 33, 209–216, Theorem A); false
in some incomplete inner product spaces (`exists_not_subdiffMaxMonotone`). -/
def SubdiffMaxMonotone : Prop :=
  ∀ (D : Set E) (ψ : E → ℝ), IsProperLSCConvex D ψ → IsMaxMonotoneOperator (subdiffOn D ψ)

/-- Rockafellar's theorem (Rockafellar and Wets (1998), *Variational Analysis*, Theorem 12.25;
Rockafellar (1970), *Convex Analysis*, likely Theorem 24.9; neither locator checked against a
local copy): every maximal cyclically monotone map is the subdifferential of a proper lower
semicontinuous convex function. It holds in every real inner product space and is proved as
`rockafellarMaxCyclic` in `EmpiricalProcess.Literature.DelBarrioLoubesRockafellar`; it also holds
in every real Banach space (Rockafellar (1966), *Characterization of the subdifferentials of
convex functions*, Pacific J. Math. 17, 497–510, Theorem 1). -/
def RockafellarMaxCyclic : Prop :=
  ∀ T : E → Set E, IsMaxCyclicallyMonotone T →
    ∃ (D : Set E) (ψ : E → ℝ), IsProperLSCConvex D ψ ∧ subdiffOn D ψ = T

/-- **Literature statement**, now proved in finite dimension as `graphLimitMaxMonotone` in
`EmpiricalProcess.Literature.DelBarrioLoubesMinty` (Rockafellar and Wets (1998), *Variational
Analysis*, Theorem 12.32): a graphical limit of maximal monotone maps whose graph is nonempty
is maximal monotone. Stated only for finite-dimensional spaces, where it is true (for instance
through the Minty parametrization: the resolvents `(I + Tₙ)⁻¹` are nonexpansive and converge
pointwise).
The case where every `Tₙ` satisfies the range condition, which covers maximal cyclically
monotone `Tₙ`, is proved as `GraphConverges.isMaxMonotoneOperator` in
`EmpiricalProcess.Literature.DelBarrioLoubesMaxMonotone`; the statement itself is proved as
`graphLimitMaxMonotone` in `EmpiricalProcess.Literature.DelBarrioLoubesMinty` (via Minty's
theorem in finite dimension). -/
def GraphLimitMaxMonotone [FiniteDimensional ℝ E] : Prop :=
  ∀ (T : ℕ → E → Set E) (T' : E → Set E), (∀ n, IsMaxMonotoneOperator (T n)) →
    GraphConverges T T' → (setGraph T').Nonempty → IsMaxMonotoneOperator T'

variable {E}

/-- Under `SubdiffMaxMonotone`, subdifferentials of proper lower semicontinuous convex functions
are maximal cyclically monotone (the other direction of Rockafellar's theorem). -/
theorem isMaxCyclicallyMonotone_subdiffOn (h₁ : SubdiffMaxMonotone E) {D : Set E}
    {ψ : E → ℝ} (hψ : IsProperLSCConvex D ψ) : IsMaxCyclicallyMonotone (subdiffOn D ψ) :=
  (h₁ D ψ hψ).isMaxCyclicallyMonotone (isCyclicallyMonotone_subdiffOn D ψ)

/-- **Theorem 2.6, second assertion** (p. 934), corrected: if maximal cyclically monotone maps
`Tₙ` converge graphically to `T'` and the graph of `T'` is nonempty, then `T'` is maximal
cyclically monotone. The paper omits the nonemptiness, without which the assertion is false
(`exists_graphConverges_not_isMaxCyclicallyMonotone`). The proof is the paper's: `Tₙ` is a
subdifferential (`RockafellarMaxCyclic`), hence maximal monotone (`SubdiffMaxMonotone`); the
limit is maximal monotone (`GraphLimitMaxMonotone`) and cyclically monotone (first assertion),
hence maximal cyclically monotone. -/
theorem GraphConverges.isMaxCyclicallyMonotone [FiniteDimensional ℝ E]
    (h₁ : SubdiffMaxMonotone E)
    (h₂ : RockafellarMaxCyclic E) (h₃ : GraphLimitMaxMonotone E) {T : ℕ → E → Set E}
    {T' : E → Set E} (h : GraphConverges T T') (hT : ∀ n, IsMaxCyclicallyMonotone (T n))
    (hne : (setGraph T').Nonempty) : IsMaxCyclicallyMonotone T' := by
  have hmax : ∀ n, IsMaxMonotoneOperator (T n) := fun n => by
    obtain ⟨D, ψ, hψ, hT'⟩ := h₂ (T n) (hT n)
    rw [← hT']
    exact h₁ D ψ hψ
  exact (h₃ T T' hmax h hne).isMaxCyclicallyMonotone
    (h.isCyclicallyMonotone fun n => (hT n).1)

/-- **Theorem 2.6, third assertion** (p. 934): let `ψₙ` be proper lower semicontinuous convex
functions and `C`, `K` bounded sets such that, for infinitely many `n` (in the paper, along a
subsequence `n_j`), some `xₙ ∈ C` has `∂ψₙ(xₙ) ∩ K ≠ ∅`. Then some subsequence `∂ψ_{φ j}`
converges graphically to `∂ψ` for a proper lower semicontinuous convex `ψ` whose
subdifferential has nonempty domain (as in the paper). Proof as in the
paper: Theorem 2.5 (b) (`exists_strictMono_graphConverges_nonempty_dom`) gives a graphically
convergent subsequence with a nonempty limit graph, the second assertion makes the limit
maximal cyclically monotone, and Rockafellar's theorem makes it a subdifferential. -/
theorem exists_strictMono_graphConverges_subdiffOn [FiniteDimensional ℝ E]
    (h₁ : SubdiffMaxMonotone E) (h₂ : RockafellarMaxCyclic E) (h₃ : GraphLimitMaxMonotone E)
    {D : ℕ → Set E} {ψ : ℕ → E → ℝ} (hψ : ∀ n, IsProperLSCConvex (D n) (ψ n)) {C K : Set E}
    (hC : Bornology.IsBounded C) (hK : Bornology.IsBounded K)
    (hfreq : ∃ᶠ n in atTop, ∃ x ∈ C, (subdiffOn (D n) (ψ n) x ∩ K).Nonempty) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (D' : Set E) (ψ' : E → ℝ), IsProperLSCConvex D' ψ' ∧
      (∃ x, (subdiffOn D' ψ' x).Nonempty) ∧
      GraphConverges (fun j => subdiffOn (D (φ j)) (ψ (φ j))) (subdiffOn D' ψ') := by
  obtain ⟨φ, hφ, T', ⟨x, y, hxy⟩, hconv⟩ :=
    exists_strictMono_graphConverges_nonempty_dom (T := fun n => subdiffOn (D n) (ψ n)) hC hK
      hfreq
  have hmax : IsMaxCyclicallyMonotone T' :=
    GraphConverges.isMaxCyclicallyMonotone h₁ h₂ h₃ hconv
      (fun j => isMaxCyclicallyMonotone_subdiffOn h₁ (hψ (φ j))) ⟨(x, y), hxy⟩
  obtain ⟨D', ψ', hψ', hT'⟩ := h₂ T' hmax
  exact ⟨φ, hφ, D', ψ', hψ', ⟨x, y, hT' ▸ hxy⟩, hT' ▸ hconv⟩

/-- Non-vacuity of the third assertion: `‖x‖²/2` on `E` is proper, lower semicontinuous and
convex. -/
theorem isProperLSCConvex_halfSqNorm :
    IsProperLSCConvex (univ : Set E) (fun x => ‖x‖ ^ 2 / 2) := by
  refine ⟨univ_nonempty, convexOn_halfSqNorm univ convex_univ, ?_⟩
  have : {p : E × ℝ | p.1 ∈ (univ : Set E) ∧ ‖p.1‖ ^ 2 / 2 ≤ p.2} =
      {p : E × ℝ | ‖p.1‖ ^ 2 / 2 ≤ p.2} := by ext p; simp
  rw [this]
  exact isClosed_le (by fun_prop) continuous_snd

/-- The subdifferential of `‖x‖²/2` on `E` is `x ↦ {x}`. -/
theorem subdiffOn_univ_halfSqNorm (x : E) :
    subdiffOn (univ : Set E) (fun x => ‖x‖ ^ 2 / 2) x = {x} := by
  ext s
  simp only [mem_subdiffOn, mem_univ, true_and, forall_const, mem_singleton_iff]
  constructor
  · intro h
    have h1 := h (x + (s - x))
    have e : ‖x + (s - x)‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, s - x⟫ + ‖s - x‖ ^ 2 := by
      rw [norm_add_sq_real]
    rw [add_sub_cancel_left, e] at h1
    have h2 : ⟪s, s - x⟫ - ⟪x, s - x⟫ = ‖s - x‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have h3 : ‖s - x‖ ^ 2 ≤ 0 := by nlinarith
    have : ‖s - x‖ = 0 := by nlinarith [norm_nonneg (s - x)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · rintro rfl z
    have e : ‖z‖ ^ 2 = ‖s‖ ^ 2 + 2 * ⟪s, z - s⟫ + ‖z - s‖ ^ 2 := by
      rw [← norm_add_sq_real, add_sub_cancel]
    nlinarith [sq_nonneg ‖z - s‖]

/-- Non-vacuity of the third assertion: for `ψₙ = ‖·‖²/2`, `C = K = {0}` satisfy the
boundedness condition for every `n`. -/
theorem frequently_subdiffOn_halfSqNorm :
    ∃ᶠ _n : ℕ in atTop, ∃ x ∈ ({0} : Set E),
      (subdiffOn (univ : Set E) (fun x => ‖x‖ ^ 2 / 2) x ∩ ({0} : Set E)).Nonempty := by
  refine Frequently.of_forall fun n => ⟨0, rfl, 0, ?_, rfl⟩
  rw [subdiffOn_univ_halfSqNorm]
  rfl

end Subdifferential

/-! ### The printed second assertion of Theorem 2.6 is false -/

section Counterexample

/-- The map `x ↦ {c}` on `ℝ` is the subdifferential of `x ↦ c x`. -/
theorem subdiffOn_univ_mul (c x : ℝ) :
    subdiffOn (univ : Set ℝ) (fun x => c * x) x = {c} := by
  ext s
  simp only [mem_subdiffOn, mem_univ, true_and, forall_const, mem_singleton_iff,
    RCLike.inner_apply, conj_trivial]
  constructor
  · intro h
    have h1 := h (x + 1)
    have h2 := h (x - 1)
    simp only [add_sub_cancel_left, sub_sub_cancel_left] at h1 h2
    nlinarith
  · rintro rfl z
    nlinarith

/-- The constant map `x ↦ {c}` on `ℝ` is maximal cyclically monotone. -/
theorem isMaxCyclicallyMonotone_const (c : ℝ) :
    IsMaxCyclicallyMonotone (fun _ : ℝ => ({c} : Set ℝ)) := by
  have hT : (fun _ : ℝ => ({c} : Set ℝ)) = subdiffOn univ (fun x => c * x) :=
    funext fun x => (subdiffOn_univ_mul c x).symm
  refine ⟨hT ▸ isCyclicallyMonotone_subdiffOn _ _, fun T' hT' hsub => ?_⟩
  funext a
  refine (Set.Subset.antisymm (fun t ht => ?_) (hsub a))
  have hmono := hT'.isMonotoneOperator (a + (t - c)) a c t (hsub _ rfl) ht
  simp only [RCLike.inner_apply, conj_trivial] at hmono
  have : (t - c) * (t - c) ≤ 0 := by nlinarith
  exact sub_eq_zero.1 (by nlinarith [mul_self_nonneg (t - c)])

/-- **The second assertion of Theorem 2.6 as printed is false** (p. 934): `Tₙ(x) = {n}` on `ℝ`
(the subdifferential of `x ↦ n x`) is maximal cyclically monotone for every `n`, and the graphs
escape to infinity, so `Tₙ` converges graphically to the empty map; the empty map is not
maximal cyclically monotone (its graph extends to `{(0, 0)}`). -/
theorem exists_graphConverges_not_isMaxCyclicallyMonotone :
    ∃ T : ℕ → ℝ → Set ℝ, (∀ n, IsMaxCyclicallyMonotone (T n)) ∧
      GraphConverges T (fun _ => ∅) ∧ ¬ IsMaxCyclicallyMonotone (fun _ : ℝ => (∅ : Set ℝ)) := by
  refine ⟨fun n _ => {(n : ℝ)}, fun n => isMaxCyclicallyMonotone_const n, ?_, ?_⟩
  · have hout : outerLimit (fun n => setGraph (fun _ : ℝ => ({(n : ℝ)} : Set ℝ))) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun p ⟨φ, hφ, y, hy, hlim⟩ => ?_
      have h2 : Tendsto (fun j => (y j).2) atTop (𝓝 p.2) :=
        (continuous_snd.tendsto _).comp hlim
      have h2' : (fun j => (y j).2) = fun j => ((φ j : ℕ) : ℝ) := funext fun j => hy j
      rw [h2'] at h2
      exact not_tendsto_nhds_of_tendsto_atTop
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop) _ h2
    have hgr : setGraph (fun _ : ℝ => (∅ : Set ℝ)) = ∅ := by ext p; simp
    refine ⟨hout.trans hgr.symm, ?_⟩
    rw [hgr]
    exact Set.eq_empty_of_subset (innerLimit_subset_outerLimit _) hout
  · rintro ⟨-, hmax⟩
    have hc : IsCyclicallyMonotone (fun x : ℝ => if x = 0 then ({0} : Set ℝ) else ∅) := by
      intro m x t ht
      have h0 : ∀ i, t i = 0 := fun i => by
        have := ht i
        simp only at this
        split_ifs at this with h
        · exact this
        · exact this.elim
      simp [h0]
    have := hmax _ hc (fun x => Set.empty_subset _)
    have h0 := congrFun this 0
    simp only [↓reduceIte] at h0
    exact (Set.singleton_nonempty (0 : ℝ)).ne_empty h0

/-- Non-vacuity of the corrected second assertion of Theorem 2.6
(`GraphConverges.isMaxCyclicallyMonotone`): the constant sequence `Tₙ = (x ↦ {c})` on `ℝ`
consists of maximal cyclically monotone maps, converges graphically to `x ↦ {c}`, whose graph
is nonempty, and the conclusion (`x ↦ {c}` is maximal cyclically monotone) holds; here it is
obtained directly (`isMaxCyclicallyMonotone_const`), without the literature hypotheses. -/
theorem graphConverges_const_isMaxCyclicallyMonotone (c : ℝ) :
    (∀ _n : ℕ, IsMaxCyclicallyMonotone (fun _ : ℝ => ({c} : Set ℝ))) ∧
      GraphConverges (fun _ : ℕ => fun _ : ℝ => ({c} : Set ℝ)) (fun _ => {c}) ∧
      (setGraph (fun _ : ℝ => ({c} : Set ℝ))).Nonempty ∧
      IsMaxCyclicallyMonotone (fun _ : ℝ => ({c} : Set ℝ)) :=
  ⟨fun _ => isMaxCyclicallyMonotone_const c,
    isPKLimit_const (isClosed_eq continuous_snd continuous_const),
    ⟨(0, c), rfl⟩, isMaxCyclicallyMonotone_const c⟩

end Counterexample

end EmpiricalProcess.DelBarrioLoubes
