/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesMinty
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Minty's theorem in real Hilbert spaces

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951, use maximal monotone maps in the proof of
Theorem 2.6 (pp. 934–935). The range condition for maximal monotone maps (Minty's theorem:
`I + T` is onto) is proved in `EmpiricalProcess.Literature.DelBarrioLoubesMinty` on
finite-dimensional spaces. This file proves it on every real Hilbert space, the setting of
G. J. Minty, *Monotone (nonlinear) operators in Hilbert space*, Duke Math. J. 29 (1962),
341–346 (cited for attribution; its locators were not checked against a copy).

## Main declarations

* `IsMaxMonotoneOperator.exists_sub_mem_of_completeSpace` — **Minty's theorem**: if `T` is
  maximal monotone on a real Hilbert space, every `c` has some `x` with `c − x ∈ T x`.
* `IsMonotoneOperator.existsUnique_sub_mem` — the point is unique for every monotone `T`, so the
  resolvent `(I + T)⁻¹` of a maximal monotone map is single-valued on the whole space.
* `isMaxMonotoneOperator_iff_of_completeSpace` — on a real Hilbert space, maximal monotone ⟺
  monotone with the range condition.
* `isMaxMonotoneOperator_singleton_of_continuous` — a continuous monotone map `F`, viewed as
  `x ↦ {F x}`, is maximal monotone (any real inner product space);
  `existsUnique_add_eq_of_continuous` — hence (Minty's theorem, the `I + F` case), on a real
  Hilbert space, `x + F x = c` has exactly
  one solution for every `c`.
* Non-vacuity: `not_finiteDimensional_l2` and `existsUnique_add_norm_smul_eq_l2` — on the
  infinite-dimensional space `ℓ²(ℕ)`, the nonlinear map `x ↦ ‖x‖ x` is continuous and monotone,
  and `x + ‖x‖ x = c` has exactly one solution for every `c`.

## Method

The finite-dimensional proof intersects the closed sets
`K(a, b) = {x | ⟪c − x − b, x − a⟫ ≥ 0}`, `(a, b)` in the graph of `T`, using the finite form
of Minty's lemma for the finite intersection property and norm compactness of one `K(a, b)`.
Here the sets are moved to the dual by the Riesz map `x ↦ ⟪x, ·⟫` and given the weak-* topology.
Since `‖x‖² = sup_z (2⟪x, z⟫ − ‖z‖²)`, the condition defining `K(a, b)` is the family of
conditions `2⟪x, z⟫ − ‖z‖² ≤ ⟪x, c − b + a⟫ − ⟪c − b, a⟫`, `z ∈ E`, each weak-* closed; one
`K(a, b)` lies in a closed ball, which is weak-* compact (Banach–Alaoglu). A point of the whole
intersection is monotonically related to the graph, so maximality puts `(x, c − x)` in it.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Minty

private theorem mintyH_inner_nonneg_iff (a b c x : E) :
    0 ≤ ⟪c - x - b, x - a⟫ ↔ ‖x‖ ^ 2 ≤ ⟪x, c - b + a⟫ - ⟪c - b, a⟫ := by
  have e : ⟪c - x - b, x - a⟫ = ⟪x, c - b + a⟫ - ⟪c - b, a⟫ - ‖x‖ ^ 2 := by
    have e1 : c - x - b = (c - b) - x := by abel
    rw [e1]
    simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq]
    simp only [real_inner_comm x c, real_inner_comm x b]
    ring
  rw [e]
  constructor <;> intro h <;> linarith

private theorem mintyH_forall_iff (x u : E) (k : ℝ) :
    (∀ z : E, 2 * ⟪x, z⟫ - ‖z‖ ^ 2 ≤ ⟪x, u⟫ - k) ↔ ‖x‖ ^ 2 ≤ ⟪x, u⟫ - k := by
  constructor
  · intro h
    have := h x
    rw [real_inner_self_eq_norm_sq] at this
    linarith
  · intro h z
    have h1 : 0 ≤ ‖x - z‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h1
    linarith

/-- The weak-* form of the set `K(a, b)` of Minty's argument. -/
private def mintyHSet (c : E) (p : E × E) : Set (WeakDual ℝ E) :=
  {φ | ∀ z : E, 2 * φ z - ‖z‖ ^ 2 ≤ φ (c - p.2 + p.1) - ⟪c - p.2, p.1⟫}

private theorem isClosed_mintyHSet (c : E) (p : E × E) : IsClosed (mintyHSet c p) := by
  simp only [mintyHSet, ofPred_forall]
  refine isClosed_iInter fun z => isClosed_le ?_ ?_
  · exact (continuous_const.mul (WeakDual.continuous_eval continuous_id z)).sub continuous_const
  · exact (WeakDual.continuous_eval continuous_id (c - p.2 + p.1)).sub continuous_const

variable [CompleteSpace E]

/-- The point of `E` represented by a weak-* functional (inverse Riesz map). -/
private noncomputable def mintyHPt (φ : WeakDual ℝ E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual φ)

private theorem mintyHPt_apply (φ : WeakDual ℝ E) (z : E) : φ z = ⟪mintyHPt φ, z⟫ := by
  rw [mintyHPt, InnerProductSpace.toDual_symm_apply]
  rfl

private theorem mem_mintyHSet_iff (c : E) (p : E × E) (φ : WeakDual ℝ E) :
    φ ∈ mintyHSet c p ↔ 0 ≤ ⟪c - mintyHPt φ - p.2, mintyHPt φ - p.1⟫ := by
  rw [mintyH_inner_nonneg_iff, ← mintyH_forall_iff]
  simp only [mintyHSet, mem_ofPred_eq, mintyHPt_apply]

/-- The weak-* functional `⟪x, ·⟫` (Riesz map). -/
private noncomputable def mintyHDual (x : E) : WeakDual ℝ E :=
  StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E x)

private theorem mintyHPt_mintyHDual (x : E) : mintyHPt (mintyHDual x) = x := by
  simp [mintyHPt, mintyHDual]

/-- **Minty's theorem** in a real Hilbert space: if `T` is maximal monotone, then `I + T` is
onto: every `c` has some `x` with `c − x ∈ T x`. -/
theorem IsMaxMonotoneOperator.exists_sub_mem_of_completeSpace {T : E → Set E}
    (hT : IsMaxMonotoneOperator T) (c : E) : ∃ x, c - x ∈ T x := by
  classical
  set K : setGraph T → Set (WeakDual ℝ E) := fun p => mintyHSet c (p : E × E) with hK
  have hKc : ∀ p, IsClosed (K p) := fun p => isClosed_mintyHSet c _
  suffices hx : (⋂ p, K p).Nonempty by
    obtain ⟨φ, hφ⟩ := hx
    refine ⟨mintyHPt φ, hT.mem_of_forall_inner_nonneg fun a b hab => ?_⟩
    exact (mem_mintyHSet_iff c (a, b) φ).1 (mem_iInter.1 hφ ⟨(a, b), hab⟩)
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
    refine (WeakDual.isCompact_closedBall (InnerProductSpace.toDual ℝ E p₀.1)
      ‖c - p₀.1 - p₀.2‖).of_isClosed_subset (hKc _) ?_
    intro φ hφ
    have hx := (mem_mintyHSet_iff c p₀ φ).1 hφ
    set x := mintyHPt φ with hxdef
    have hφx : WeakDual.toStrongDual φ = InnerProductSpace.toDual ℝ E x := by
      rw [hxdef, mintyHPt, LinearIsometryEquiv.apply_symm_apply]
    show WeakDual.toStrongDual φ ∈ closedBall _ _
    rw [hφx, mem_closedBall, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
    have hm : 0 ≤ ⟪(c - p₀.1 - p₀.2) - (x - p₀.1), x - p₀.1⟫ := by
      have e : (c - p₀.1 - p₀.2) - (x - p₀.1) = c - x - p₀.2 := by abel
      rw [e]; exact hx
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hm
    have hcs := real_inner_le_norm (c - p₀.1 - p₀.2) (x - p₀.1)
    nlinarith [norm_nonneg (x - p₀.1), norm_nonneg (c - p₀.1 - p₀.2)]
  obtain ⟨φ, -, hφ⟩ := hcpt.inter_iInter_nonempty K hKc fun u => by
    obtain ⟨x, hx⟩ := hfin (insert p₀ (u.image Subtype.val)) (by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hp₀
      · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
        exact q.2)
    have hmem : ∀ p : E × E, 0 ≤ ⟪c - x - p.2, x - p.1⟫ → mintyHDual x ∈ mintyHSet c p :=
      fun p hp => (mem_mintyHSet_iff c p _).2 (by rw [mintyHPt_mintyHDual]; exact hp)
    refine ⟨mintyHDual x, hmem _ (hx p₀ (Finset.mem_insert_self _ _)),
      mem_iInter₂.2 fun q hq => hmem _ ?_⟩
    exact hx q (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq))
  exact ⟨φ, hφ⟩

end Minty

/-- **Uniqueness of the resolvent** (any real inner product space): for a monotone `T`, at most
one `x` has `c − x ∈ T x`. -/
theorem IsMonotoneOperator.eq_of_sub_mem {T : E → Set E}
    (hT : IsMonotoneOperator T) {c x x' : E} (hx : c - x ∈ T x) (hx' : c - x' ∈ T x') :
    x = x' := by
  have h := hT _ _ _ _ hx hx'
  have e : c - x' - (c - x) = -(x' - x) := by abel
  rw [e, inner_neg_left, real_inner_self_eq_norm_sq] at h
  have : ‖x' - x‖ = 0 := by nlinarith [norm_nonneg (x' - x)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

/-- **The resolvent of a maximal monotone map is single-valued and everywhere defined** (real
Hilbert space): every `c` has exactly one `x` with `c − x ∈ T x`. -/
theorem IsMaxMonotoneOperator.existsUnique_sub_mem [CompleteSpace E] {T : E → Set E}
    (hT : IsMaxMonotoneOperator T) (c : E) : ∃! x, c - x ∈ T x := by
  obtain ⟨x, hx⟩ := hT.exists_sub_mem_of_completeSpace c
  exact ⟨x, hx, fun x' hx' => (hT.1.eq_of_sub_mem hx hx').symm⟩

/-- **Characterization of maximal monotone maps** on a real Hilbert space: a map is maximal
monotone if and only if it is monotone and `I + T` is onto. -/
theorem isMaxMonotoneOperator_iff_of_completeSpace [CompleteSpace E] {T : E → Set E} :
    IsMaxMonotoneOperator T ↔ IsMonotoneOperator T ∧ ∀ c, ∃ x, c - x ∈ T x :=
  ⟨fun h => ⟨h.1, h.exists_sub_mem_of_completeSpace⟩, fun h => h.1.isMaxMonotoneOperator h.2⟩

section Continuous

/-- **Continuous monotone maps are maximal monotone** (any real inner product space): if
`⟪F x₁ − F x₀, x₁ − x₀⟫ ≥ 0` for all `x₀, x₁` and `F` is continuous, then `x ↦ {F x}` is maximal
monotone. -/
theorem isMaxMonotoneOperator_singleton_of_continuous {F : E → E} (hF : Continuous F)
    (hmono : ∀ x₀ x₁, 0 ≤ ⟪F x₁ - F x₀, x₁ - x₀⟫) :
    IsMaxMonotoneOperator (fun x => ({F x} : Set E)) := by
  have hT : IsMonotoneOperator (fun x => ({F x} : Set E)) := by
    rintro x₀ x₁ t₀ t₁ rfl rfl
    exact hmono x₀ x₁
  refine ⟨hT, fun T' hT' hsub => funext fun x => Subset.antisymm (fun y hy => ?_) (hsub x)⟩
  -- `(x, y)` is monotonically related to every `(a, F a)`
  have hrel : ∀ a, 0 ≤ ⟪y - F a, x - a⟫ := fun a => hT' _ _ _ _ (hsub a rfl) hy
  have hw : ∀ w, 0 ≤ ⟪y - F x, w⟫ := by
    intro w
    have hpos : ∀ n : ℕ, 0 ≤ ⟪y - F (x - (1 / ((n : ℝ) + 1)) • w), w⟫ := by
      intro n
      have h := hrel (x - (1 / ((n : ℝ) + 1)) • w)
      rw [sub_sub_cancel, real_inner_smul_right] at h
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact nonneg_of_mul_nonneg_right (by linarith) hp
    have hlim : Tendsto (fun n : ℕ => ⟪y - F (x - (1 / ((n : ℝ) + 1)) • w), w⟫) atTop
        (𝓝 ⟪y - F x, w⟫) := by
      have h0 : Tendsto (fun n : ℕ => x - (1 / ((n : ℝ) + 1)) • w) atTop (𝓝 x) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const w
        rw [zero_smul] at this
        simpa using tendsto_const_nhds.sub this
      exact ((tendsto_const_nhds.sub ((hF.tendsto x).comp h0)).inner tendsto_const_nhds)
    exact ge_of_tendsto' hlim hpos
  have h := hw (-(y - F x))
  rw [inner_neg_right, real_inner_self_eq_norm_sq] at h
  have : ‖y - F x‖ = 0 := by nlinarith [norm_nonneg (y - F x)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- **Minty's theorem for continuous monotone maps** (the `I + F` case; real Hilbert space): if
`F` is continuous and monotone, then `x + F x = c` has exactly one solution for every `c`. -/
theorem existsUnique_add_eq_of_continuous [CompleteSpace E] {F : E → E} (hF : Continuous F)
    (hmono : ∀ x₀ x₁, 0 ≤ ⟪F x₁ - F x₀, x₁ - x₀⟫) (c : E) : ∃! x, x + F x = c := by
  obtain ⟨x, hx, huniq⟩ :=
    (isMaxMonotoneOperator_singleton_of_continuous hF hmono).existsUnique_sub_mem c
  refine ⟨x, ?_, fun x' hx' => huniq x' ?_⟩
  · have : c - x = F x := hx
    show x + F x = c
    rw [← this]; abel
  · show c - x' = F x'
    rw [← hx']; abel

end Continuous

section Examples

/-- The map `x ↦ ‖x‖ x` is monotone on every real inner product space:
`⟪‖y‖ y − ‖x‖ x, y − x⟫ ≥ (‖x‖ + ‖y‖)(‖x‖ − ‖y‖)² ≥ 0`. -/
theorem inner_norm_smul_sub_norm_smul_nonneg (x y : E) :
    0 ≤ ⟪‖y‖ • y - ‖x‖ • x, y - x⟫ := by
  have e : ⟪‖y‖ • y - ‖x‖ • x, y - x⟫ =
      ‖y‖ * ‖y‖ ^ 2 + ‖x‖ * ‖x‖ ^ 2 - (‖x‖ + ‖y‖) * ⟪x, y⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm x y]
    ring
  rw [e]
  have hcs := real_inner_le_norm x y
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (‖x‖ - ‖y‖)),
    mul_le_mul_of_nonneg_left hcs (add_nonneg hx hy)]

/-- `ℓ²(ℕ)` is not finite-dimensional, so the finite-dimensional form of Minty's theorem does
not apply to it. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2) := by
  intro h
  have := (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2)).orthonormal.linearIndependent
  have := this.finite
  exact not_finite ℕ

/-- Non-vacuity of Minty's theorem beyond finite dimension: on the infinite-dimensional Hilbert
space `ℓ²(ℕ)` (`not_finiteDimensional_l2`), the nonlinear map `x ↦ ‖x‖ x` is continuous and
monotone, so `x ↦ {‖x‖ x}` is maximal monotone and `x + ‖x‖ x = c` has exactly one solution for
every `c`. -/
theorem existsUnique_add_norm_smul_eq_l2 (c : lp (fun _ : ℕ => ℝ) 2) :
    IsMaxMonotoneOperator (fun x : lp (fun _ : ℕ => ℝ) 2 => ({‖x‖ • x} : Set _)) ∧
      ∃! x : lp (fun _ : ℕ => ℝ) 2, x + ‖x‖ • x = c := by
  have hF : Continuous fun x : lp (fun _ : ℕ => ℝ) 2 => ‖x‖ • x := by fun_prop
  exact ⟨isMaxMonotoneOperator_singleton_of_continuous hF inner_norm_smul_sub_norm_smul_nonneg,
    existsUnique_add_eq_of_continuous hF inner_norm_smul_sub_norm_smul_nonneg c⟩

end Examples

end EmpiricalProcess.DelBarrioLoubes
