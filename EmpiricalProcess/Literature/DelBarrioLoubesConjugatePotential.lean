/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesFiniteDuality
import EmpiricalProcess.Literature.DelBarrioLoubesGradientStability
import EmpiricalProcess.Donsker.Empirical
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# del Barrio and Loubes (2019): a compact space of conjugate potentials

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

For probabilities `P` and `Q` with bounded supports, the dual problem (1) (p. 930) for the
quadratic cost can be restricted to a compact space of potentials. Fix a compact nonempty set
`L` carrying `Q`, a point `y₀ ∈ L` and `R ≥ 0` with `P` concentrated on the closed ball of
radius `R`. A potential is a bounded continuous `ψ : L → ℝ` that is `R`-Lipschitz with
`ψ(y₀) = 0` (`potSet L R y₀`); its conjugate is `conjPot ψ x = sup_{y ∈ L} (⟪x, y⟫ − ψ y)`, a
convex function on the whole space, and the pair `(conjPot ψ, extPot ψ)` (with `extPot ψ` the
extension of `ψ` by `0` off `L`) is dual feasible. By the Arzelà–Ascoli theorem `potSet L R y₀`
is compact for the uniform norm.

## Main declarations

* `conjPot`, `extPot`, `potSet`; `isCompact_potSet` (Arzelà–Ascoli) and `midPot_mem`
  (midpoints of potentials are potentials).
* `exists_mem_potSet_quadDualValue_le` — **the double-conjugation step**: every dual-feasible
  pair `(φ, ψ)` for `(P, Q)` can be replaced by a pair `(conjPot θ, extPot θ)` with
  `θ ∈ potSet L R y₀` and no larger dual value, with `conjPot θ ≤ φ + c` `P`-a.s. and
  `extPot θ + c ≤ ψ` `Q`-a.s. for a constant `c`. This is the standard replacement of `ψ` by
  `φ*` and of `φ` by `ψ**`, restricted to the supports (Villani (2003), *Topics in Optimal
  Transportation*, proof of Theorem 2.9), done here directly.
* `quadKantorovichDuality_of_finite_support` — Kantorovich duality (2) (p. 930) for every
  probability concentrated on a finite set (from the semi-discrete duality, weights need not be
  positive and atoms are not listed).
* `exists_potDuality_of_finite_support` — duality within the compact space: for `P` concentrated
  on a finite subset of the ball of radius `R`, some `θ ∈ potSet L R y₀` and some coupling `π`
  have `J(conjPot θ, extPot θ) = ∫ ⟪x, y⟫ dπ`.
* `quadTransportCost_toReal_eq_potDualValue` —
  `W₂²(P, Q) = ∫ ‖x‖² dP + ∫ ‖y‖² dQ − 2 J(conjPot θ, extPot θ)` at such a `θ`, and (its second
  conjunct) every potential gives a lower bound (Kantorovich duality (2) in the form used in
  the proof of Theorem 3.2, p. 940).
* `exists_const_of_isMinOn_potSet` — **uniqueness of minimizing potentials up to a constant**
  (Corollary 2.2, p. 932, for the restricted problem): if `P` satisfies (3) relative to `S`, any
  two minimizers of `θ ↦ J(conjPot θ, extPot θ)` over `potSet L R y₀` have conjugates differing
  by a constant on the interior of `S`. The proof does not use Kantorovich duality for `(P, Q)`:
  the midpoint of two minimizers is again a minimizer, which forces a common subgradient of the
  two conjugates `P`-almost everywhere, and Lemma 2.1 (`exists_const_of_ae_isSubgradientOn`)
  concludes.
* `isQuadDualMinimizer_of_isMinOn_potSet` and `exists_const_of_isQuadDualMinimizer_of_potSet` —
  a minimizer over `potSet L R y₀` is a minimizer over all dual-feasible pairs, and every
  minimizer `(φ₀, ψ₀)` with `φ₀` convex on the interior of `S` has `φ₀ = conjPot θ₀ + C` there.

## Deviations

* Bounded supports (the paper assumes finite moments of order `4 + δ` in §3–4); `Q` need not
  satisfy (3), only `P` (the measure whose potential must be unique).
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Set E}

/-! ### Conjugate potentials -/

section Conj

variable [CompactSpace L] [Nonempty L]

/-- The conjugate `x ↦ sup_{y ∈ L} (⟪x, y⟫ − ψ y)` of a potential `ψ` on `L`. -/
noncomputable def conjPot (ψ : L →ᵇ ℝ) (x : E) : ℝ := ⨆ y : L, (⟪x, (y : E)⟫ - ψ y)

omit [CompactSpace L] [Nonempty L] in
theorem continuous_conjTerm (ψ : L →ᵇ ℝ) (x : E) :
    Continuous fun y : L => ⟪x, (y : E)⟫ - ψ y :=
  (continuous_const.inner continuous_subtype_val).sub ψ.continuous

omit [Nonempty L] in
theorem bddAbove_conjTerm (ψ : L →ᵇ ℝ) (x : E) :
    BddAbove (range fun y : L => ⟪x, (y : E)⟫ - ψ y) :=
  (isCompact_range (continuous_conjTerm ψ x)).bddAbove

omit [Nonempty L] in
theorem conjTerm_le_conjPot (ψ : L →ᵇ ℝ) (x : E) (y : L) :
    ⟪x, (y : E)⟫ - ψ y ≤ conjPot ψ x :=
  le_ciSup (bddAbove_conjTerm ψ x) y

omit [Nonempty L] in
theorem inner_le_conjPot_add (ψ : L →ᵇ ℝ) (x : E) (y : L) : ⟪x, (y : E)⟫ ≤ conjPot ψ x + ψ y := by
  have := conjTerm_le_conjPot ψ x y
  linarith

theorem exists_conjPot_eq (ψ : L →ᵇ ℝ) (x : E) : ∃ y : L, conjPot ψ x = ⟪x, (y : E)⟫ - ψ y := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_conjTerm ψ x).continuousOn
  exact ⟨y, le_antisymm (ciSup_le fun z => hy (mem_univ z)) (conjTerm_le_conjPot ψ x y)⟩

omit [CompactSpace L] in
theorem conjPot_le_of_forall_le {ψ : L →ᵇ ℝ} {x : E} {c : ℝ}
    (h : ∀ y : L, ⟪x, (y : E)⟫ - ψ y ≤ c) : conjPot ψ x ≤ c :=
  ciSup_le h

theorem abs_conjPot_sub_le (ψ ψ' : L →ᵇ ℝ) (x : E) :
    |conjPot ψ x - conjPot ψ' x| ≤ dist ψ ψ' := by
  have key : ∀ ψ₁ ψ₂ : L →ᵇ ℝ, conjPot ψ₁ x ≤ conjPot ψ₂ x + dist ψ₁ ψ₂ := by
    intro ψ₁ ψ₂
    obtain ⟨y, hy⟩ := exists_conjPot_eq ψ₁ x
    have h1 := conjTerm_le_conjPot ψ₂ x y
    have h2 : |ψ₁ y - ψ₂ y| ≤ dist ψ₁ ψ₂ := by
      rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist y
    rw [hy]
    linarith [(abs_le.1 h2).1]
  rw [abs_le]
  constructor
  · have := key ψ' ψ; rw [dist_comm] at this; linarith
  · linarith [key ψ ψ']

/-- A bound `‖y‖ ≤ ρ` on `L` makes every conjugate `ρ`-Lipschitz. -/
theorem conjPot_sub_le {ρ : ℝ} (hρ : ∀ y : L, ‖(y : E)‖ ≤ ρ) (ψ : L →ᵇ ℝ) (x x' : E) :
    conjPot ψ x - conjPot ψ x' ≤ ρ * ‖x - x'‖ := by
  obtain ⟨y, hy⟩ := exists_conjPot_eq ψ x
  have h1 := conjTerm_le_conjPot ψ x' y
  have h2 : ⟪x - x', (y : E)⟫ ≤ ρ * ‖x - x'‖ := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hρ y) (norm_nonneg _)
  rw [inner_sub_left] at h2
  rw [hy]
  linarith

theorem abs_conjPot_sub_le_mul {ρ : ℝ} (hρ : ∀ y : L, ‖(y : E)‖ ≤ ρ) (ψ : L →ᵇ ℝ) (x x' : E) :
    |conjPot ψ x - conjPot ψ x'| ≤ ρ * ‖x - x'‖ := by
  rw [abs_le]
  constructor
  · have := conjPot_sub_le hρ ψ x' x
    rw [norm_sub_rev] at this
    linarith
  · exact conjPot_sub_le hρ ψ x x'

omit [InnerProductSpace ℝ E] in
theorem exists_norm_le_of_compactSpace : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ y : L, ‖(y : E)‖ ≤ ρ := by
  obtain ⟨ρ, hρ⟩ := (isCompact_range (continuous_norm.comp continuous_subtype_val :
    Continuous fun y : L => ‖(y : E)‖)).bddAbove
  obtain ⟨y⟩ := (inferInstance : Nonempty L)
  exact ⟨ρ, (norm_nonneg _).trans (hρ ⟨y, rfl⟩), fun z => hρ ⟨z, rfl⟩⟩

theorem continuous_conjPot (ψ : L →ᵇ ℝ) : Continuous (conjPot ψ) := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_norm_le_of_compactSpace (L := L)
  refine LipschitzWith.continuous (K := ρ.toNNReal) (LipschitzWith.of_dist_le_mul fun x x' => ?_)
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hρ0]
  exact abs_conjPot_sub_le_mul hρ ψ x x'

/-- Joint continuity of `(ψ, x) ↦ conjPot ψ x`. -/
theorem continuous_conjPot_uncurry :
    Continuous fun p : (L →ᵇ ℝ) × E => conjPot p.1 p.2 := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_norm_le_of_compactSpace (L := L)
  refine Metric.continuous_iff.2 fun p ε hε => ⟨ε / (2 * (ρ + 1)), by positivity,
    fun q hq => ?_⟩
  have h1 := abs_conjPot_sub_le q.1 p.1 q.2
  have h2 := abs_conjPot_sub_le_mul hρ p.1 q.2 p.2
  have hd1 : dist q.1 p.1 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : ‖q.2 - p.2‖ ≤ dist q p := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have hρ1 : 0 < ρ + 1 := by linarith
  rw [Real.dist_eq]
  calc |conjPot q.1 q.2 - conjPot p.1 p.2|
      ≤ |conjPot q.1 q.2 - conjPot p.1 q.2| + |conjPot p.1 q.2 - conjPot p.1 p.2| :=
        abs_sub_le _ _ _
    _ ≤ dist q p + ρ * dist q p := add_le_add (h1.trans hd1)
        (h2.trans (mul_le_mul_of_nonneg_left hd2 hρ0))
    _ = (ρ + 1) * dist q p := by ring
    _ < (ρ + 1) * (ε / (2 * (ρ + 1))) := mul_lt_mul_of_pos_left hq hρ1
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

omit [Nonempty L] in
/-- A maximizing `y` at `x` is a subgradient of the conjugate at `x`. -/
theorem conjPot_add_inner_le {ψ : L →ᵇ ℝ} {x : E} {y : L}
    (hy : conjPot ψ x = ⟪x, (y : E)⟫ - ψ y) (z : E) :
    conjPot ψ x + ⟪(y : E), z - x⟫ ≤ conjPot ψ z := by
  have := conjTerm_le_conjPot ψ z y
  have h3 : ⟪(y : E), z⟫ = ⟪z, (y : E)⟫ := real_inner_comm _ _
  rw [hy, inner_sub_right, real_inner_comm x]
  linarith

theorem convexOn_conjPot (ψ : L →ᵇ ℝ) : ConvexOn ℝ univ (conjPot ψ) := by
  refine ⟨convex_univ, fun x _ x' _ a b ha hb hab => ?_⟩
  obtain ⟨y, hy⟩ := exists_conjPot_eq ψ (a • x + b • x')
  have h1 := conjTerm_le_conjPot ψ x y
  have h2 := conjTerm_le_conjPot ψ x' y
  rw [hy, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real, smul_eq_mul]
  have h3 : ψ y = a * ψ y + b * ψ y := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

theorem abs_conjPot_le {ρ : ℝ} (hρ : ∀ y : L, ‖(y : E)‖ ≤ ρ) (ψ : L →ᵇ ℝ) (x : E) :
    |conjPot ψ x| ≤ ρ * ‖x‖ + ‖ψ‖ := by
  have hterm : ∀ y : L, |⟪x, (y : E)⟫ - ψ y| ≤ ρ * ‖x‖ + ‖ψ‖ := fun y => by
    have h1 : |⟪x, (y : E)⟫| ≤ ρ * ‖x‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hρ y) (norm_nonneg _)
    have h2 : |ψ y| ≤ ‖ψ‖ := by rw [← Real.norm_eq_abs]; exact ψ.norm_coe_le_norm y
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  obtain ⟨y, hy⟩ := exists_conjPot_eq ψ x
  rw [hy]
  exact hterm y

/-- The extension of a potential on `L` by `0`. -/
noncomputable def extPot (ψ : L →ᵇ ℝ) (y : E) : ℝ := by
  classical
  exact if h : y ∈ L then ψ ⟨y, h⟩ else 0

omit [InnerProductSpace ℝ E] [CompactSpace L] [Nonempty L] in
theorem extPot_of_mem (ψ : L →ᵇ ℝ) (y : L) : extPot ψ y = ψ y := by
  simp [extPot, y.2]

omit [InnerProductSpace ℝ E] [CompactSpace L] [Nonempty L] in
theorem abs_extPot_le (ψ : L →ᵇ ℝ) (y : E) : |extPot ψ y| ≤ ‖ψ‖ := by
  by_cases h : y ∈ L
  · rw [show extPot ψ y = ψ ⟨y, h⟩ from extPot_of_mem ψ ⟨y, h⟩, ← Real.norm_eq_abs]
    exact ψ.norm_coe_le_norm _
  · simp [extPot, h]

omit [InnerProductSpace ℝ E] [CompactSpace L] [Nonempty L] in
theorem abs_extPot_sub_le (ψ ψ' : L →ᵇ ℝ) (y : E) :
    |extPot ψ y - extPot ψ' y| ≤ dist ψ ψ' := by
  by_cases h : y ∈ L
  · rw [show extPot ψ y = ψ ⟨y, h⟩ from extPot_of_mem ψ ⟨y, h⟩,
      show extPot ψ' y = ψ' ⟨y, h⟩ from extPot_of_mem ψ' ⟨y, h⟩, ← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  · simp [extPot, h, dist_nonneg]

omit [InnerProductSpace ℝ E] [CompactSpace L] [Nonempty L] in
theorem measurable_extPot [MeasurableSpace E] [OpensMeasurableSpace E] (hL : IsClosed L)
    (ψ : L →ᵇ ℝ) : Measurable (extPot ψ) := by
  classical
  have : extPot ψ = fun y => if h : y ∈ L then ψ ⟨y, h⟩ else 0 := rfl
  rw [this]
  refine Measurable.dite (ψ.continuous.measurable) measurable_const hL.measurableSet

end Conj

/-! ### The compact space of potentials -/

section PotSet

variable [CompactSpace L]

/-- The potentials: `R`-Lipschitz bounded continuous functions on `L` vanishing at `y₀`. -/
def potSet (L : Set E) (R : ℝ≥0) (y₀ : L) : Set (L →ᵇ ℝ) :=
  {ψ | LipschitzWith R ψ ∧ ψ y₀ = 0}

variable {R : ℝ≥0} {y₀ : L}

omit [InnerProductSpace ℝ E] in
theorem abs_le_of_mem_potSet {ψ : L →ᵇ ℝ} (hψ : ψ ∈ potSet L R y₀) (y : L) :
    |ψ y| ≤ R * Metric.diam L := by
  have h := hψ.1.dist_le_mul y y₀
  rw [hψ.2, Real.dist_eq, sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ R.2)
  rw [Subtype.dist_eq]
  exact Metric.dist_le_diam_of_mem (isCompact_iff_compactSpace.2 ‹_›).isBounded y.2 y₀.2

omit [InnerProductSpace ℝ E] in
theorem norm_le_of_mem_potSet {ψ : L →ᵇ ℝ} (hψ : ψ ∈ potSet L R y₀) :
    ‖ψ‖ ≤ R * Metric.diam L :=
  (BoundedContinuousFunction.norm_le (mul_nonneg R.2 Metric.diam_nonneg)).2 fun y => by
    rw [Real.norm_eq_abs]; exact abs_le_of_mem_potSet hψ y

omit [InnerProductSpace ℝ E] [CompactSpace L] in
theorem isClosed_potSet : IsClosed (potSet L R y₀) := by
  have h1 : {ψ : L →ᵇ ℝ | LipschitzWith R ψ} =
      ⋂ y : L, ⋂ y' : L, {ψ : L →ᵇ ℝ | dist (ψ y) (ψ y') ≤ R * dist y y'} := by
    ext ψ
    simp [lipschitzWith_iff_dist_le_mul]
  have : potSet L R y₀ = {ψ : L →ᵇ ℝ | LipschitzWith R ψ} ∩ {ψ | ψ y₀ = 0} := rfl
  rw [this, h1]
  refine (isClosed_iInter fun y => isClosed_iInter fun y' => ?_).inter ?_
  · exact isClosed_le ((continuous_eval_const y).dist
      (continuous_eval_const y')) continuous_const
  · exact isClosed_eq (continuous_eval_const y₀) continuous_const

omit [InnerProductSpace ℝ E] in
/-- **Arzelà–Ascoli**: the potentials form a compact set for the uniform norm. -/
theorem isCompact_potSet : IsCompact (potSet L R y₀) := by
  refine BoundedContinuousFunction.arzela_ascoli₂
    (Icc (-(R * Metric.diam L)) (R * Metric.diam L)) isCompact_Icc _ isClosed_potSet
    (fun ψ y hψ => abs_le.1 (abs_le_of_mem_potSet hψ y)) ?_
  exact (LipschitzWith.uniformEquicontinuous (fun ψ : potSet L R y₀ => ((ψ : L →ᵇ ℝ) : L → ℝ))
    R fun ψ => ψ.2.1).equicontinuous

instance : CompactSpace (potSet L R y₀) := isCompact_iff_compactSpace.1 isCompact_potSet

omit [InnerProductSpace ℝ E] [CompactSpace L] in
theorem zero_mem_potSet : (0 : L →ᵇ ℝ) ∈ potSet L R y₀ :=
  ⟨LipschitzWith.const' 0 (K := R) |>.weaken le_rfl, rfl⟩

instance : Nonempty (potSet L R y₀) := ⟨⟨0, zero_mem_potSet⟩⟩

/-- The midpoint of two potentials. -/
noncomputable def midPot (ψ₁ ψ₂ : L →ᵇ ℝ) : L →ᵇ ℝ := (1 / 2 : ℝ) • (ψ₁ + ψ₂)

omit [InnerProductSpace ℝ E] [CompactSpace L] in
theorem midPot_apply (ψ₁ ψ₂ : L →ᵇ ℝ) (y : L) : midPot ψ₁ ψ₂ y = (ψ₁ y + ψ₂ y) / 2 := by
  simp [midPot]
  ring

omit [InnerProductSpace ℝ E] [CompactSpace L] in
theorem midPot_mem {ψ₁ ψ₂ : L →ᵇ ℝ} (h₁ : ψ₁ ∈ potSet L R y₀) (h₂ : ψ₂ ∈ potSet L R y₀) :
    midPot ψ₁ ψ₂ ∈ potSet L R y₀ := by
  refine ⟨LipschitzWith.of_dist_le_mul fun y y' => ?_, by rw [midPot_apply, h₁.2, h₂.2]; norm_num⟩
  rw [midPot_apply, midPot_apply, Real.dist_eq]
  have a1 := h₁.1.dist_le_mul y y'
  have a2 := h₂.1.dist_le_mul y y'
  rw [Real.dist_eq] at a1 a2
  rw [show (ψ₁ y + ψ₂ y) / 2 - (ψ₁ y' + ψ₂ y') / 2 = ((ψ₁ y - ψ₁ y') + (ψ₂ y - ψ₂ y')) / 2 by ring,
    abs_div, abs_two]
  have := abs_add_le (ψ₁ y - ψ₁ y') (ψ₂ y - ψ₂ y')
  linarith

variable [Nonempty L]

theorem conjPot_midPot_le (ψ₁ ψ₂ : L →ᵇ ℝ) (x : E) :
    conjPot (midPot ψ₁ ψ₂) x ≤ (conjPot ψ₁ x + conjPot ψ₂ x) / 2 := by
  refine conjPot_le_of_forall_le fun y => ?_
  have h1 := conjTerm_le_conjPot ψ₁ x y
  have h2 := conjTerm_le_conjPot ψ₂ x y
  rw [midPot_apply]
  linarith

omit [InnerProductSpace ℝ E] [CompactSpace L] [Nonempty L] in
theorem extPot_midPot (ψ₁ ψ₂ : L →ᵇ ℝ) (y : E) :
    extPot (midPot ψ₁ ψ₂) y = (extPot ψ₁ y + extPot ψ₂ y) / 2 := by
  by_cases h : y ∈ L
  · rw [show extPot (midPot ψ₁ ψ₂) y = midPot ψ₁ ψ₂ ⟨y, h⟩ from extPot_of_mem _ ⟨y, h⟩,
      show extPot ψ₁ y = ψ₁ ⟨y, h⟩ from extPot_of_mem _ ⟨y, h⟩,
      show extPot ψ₂ y = ψ₂ ⟨y, h⟩ from extPot_of_mem _ ⟨y, h⟩, midPot_apply]
  · simp [extPot, h]

end PotSet

/-! ### Dual feasibility, double conjugation and the transport cost -/

section Duality

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace L] [Nonempty L]
  {P Q : Measure E} {R : ℝ≥0} {y₀ : L}

/-- The dual value `J(conjPot ψ, extPot ψ) = ∫ conjPot ψ dP + ∫ extPot ψ dQ`. -/
noncomputable def potDualValue (P Q : Measure E) (ψ : L →ᵇ ℝ) : ℝ :=
  quadDualValue P Q (conjPot ψ) (extPot ψ)

theorem integrable_conjPot [IsFiniteMeasure P] {R : ℝ} (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R)
    (ψ : L →ᵇ ℝ) : Integrable (conjPot ψ) P := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_norm_le_of_compactSpace (L := L)
  refine Integrable.of_bound (continuous_conjPot ψ).aestronglyMeasurable (ρ * R + ‖ψ‖) ?_
  filter_upwards [hPR] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_conjPot_le hρ ψ x).trans (by gcongr)

omit [InnerProductSpace ℝ E] [CompactSpace L] [Nonempty L] in
theorem integrable_extPot [IsFiniteMeasure Q] (hL : IsClosed L) (ψ : L →ᵇ ℝ) :
    Integrable (extPot ψ) Q :=
  Integrable.of_bound (measurable_extPot hL ψ).aestronglyMeasurable ‖ψ‖
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_extPot_le ψ y)

/-- Every potential gives a dual-feasible pair. -/
theorem isQuadDualFeasible_pot [IsFiniteMeasure P] [IsFiniteMeasure Q] {R : ℝ}
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQL : ∀ᵐ y ∂Q, y ∈ L) (hL : IsClosed L) (ψ : L →ᵇ ℝ) :
    IsQuadDualFeasible P Q (conjPot ψ) (extPot ψ) :=
  ⟨integrable_conjPot hPR ψ, integrable_extPot hL ψ, univ, L, by simp,
    ae_iff.1 hQL, fun x _ y hy => by
      rw [show extPot ψ y = ψ ⟨y, hy⟩ from extPot_of_mem ψ ⟨y, hy⟩]
      exact inner_le_conjPot_add ψ x ⟨y, hy⟩⟩

omit [MeasurableSpace E] [BorelSpace E] [CompactSpace L] [Nonempty L] in
theorem inner_sub_le_mul_norm {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) (y y' : E) :
    ⟪x, y⟫ - ⟪x, y'⟫ ≤ R * ‖y - y'‖ := by
  rw [← inner_sub_right]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- **Double conjugation**: a dual-feasible pair `(φ, ψ)` for `P` concentrated on the closed ball
of radius `R` and `Q` concentrated on `L` can be replaced by `(conjPot θ, extPot θ)` with
`θ ∈ potSet L R y₀`, up to a constant `c`, without increasing the dual value. -/
theorem exists_mem_potSet_quadDualValue_le [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQL : ∀ᵐ y ∂Q, y ∈ L) (hL : IsClosed L) (y₀ : L) {φ ψ : E → ℝ}
    (hf : IsQuadDualFeasible P Q φ ψ) :
    ∃ θ ∈ potSet L R y₀, ∃ c : ℝ, (∀ᵐ x ∂P, conjPot θ x ≤ φ x + c) ∧
      (∀ᵐ y ∂Q, extPot θ y + c ≤ ψ y) ∧ potDualValue P Q θ ≤ quadDualValue P Q φ ψ := by
  obtain ⟨SP, SQ, hSP, hSQ, hle⟩ := hf.le_add
  set A : Set E := SP ∩ {x | ‖x‖ ≤ R} with hAdef
  have hA : ∀ᵐ x ∂P, x ∈ A := by
    filter_upwards [(ae_iff.2 hSP : ∀ᵐ x ∂P, x ∈ SP), hPR] with x h1 h2 using ⟨h1, h2⟩
  have hSQae : ∀ᵐ y ∂Q, y ∈ SQ := ae_iff.2 hSQ
  obtain ⟨x₁, hx₁⟩ := hA.exists
  obtain ⟨y₁, hy₁⟩ := hSQae.exists
  have : Nonempty A := ⟨⟨x₁, hx₁⟩⟩
  let g : E → ℝ := fun y => ⨆ x : A, (⟪(x : E), y⟫ - φ x)
  have hterm : ∀ (x : A) (y : E), ⟪(x : E), y⟫ - φ x ≤ ψ y₁ + R * ‖y - y₁‖ := by
    intro x y
    have h1 := hle x x.2.1 y₁ hy₁
    have h2 := inner_sub_le_mul_norm (R := R) x.2.2 y y₁
    linarith
  have hbdd : ∀ y, BddAbove (range fun x : A => ⟪(x : E), y⟫ - φ x) := fun y =>
    ⟨_, forall_mem_range.2 fun x => hterm x y⟩
  have hlow : ∀ (x : A) y, ⟪(x : E), y⟫ - φ x ≤ g y := fun x y => le_ciSup (hbdd y) x
  have hlip : ∀ y y', g y ≤ g y' + R * ‖y - y'‖ := by
    intro y y'
    refine ciSup_le fun x => ?_
    have h1 := hlow x y'
    have h2 := inner_sub_le_mul_norm (R := R) x.2.2 y y'
    linarith
  have hgψ : ∀ y ∈ SQ, g y ≤ ψ y := fun y hy => ciSup_le fun x => by
    have := hle x x.2.1 y hy
    linarith
  have hglip : LipschitzWith R g := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [Real.dist_eq, dist_eq_norm, abs_le]
    have h1 := hlip y y'
    have h2 := hlip y' y
    rw [norm_sub_rev] at h2
    constructor <;> linarith
  let θ : L →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun y : L => g y - g y₀, (hglip.continuous.comp continuous_subtype_val).sub continuous_const⟩
  have hθ : ∀ y : L, θ y = g y - g y₀ := fun y => rfl
  have hθmem : θ ∈ potSet L R y₀ := by
    refine ⟨LipschitzWith.of_dist_le_mul fun y y' => ?_, by rw [hθ, sub_self]⟩
    rw [hθ, hθ, Real.dist_eq, show g y - g y₀ - (g y' - g y₀) = g y - g y' by ring,
      ← Real.dist_eq, Subtype.dist_eq]
    exact hglip.dist_le_mul _ _
  refine ⟨θ, hθmem, g y₀, ?_, ?_, ?_⟩
  · filter_upwards [hA] with x hx
    refine conjPot_le_of_forall_le fun y => ?_
    have := hlow ⟨x, hx⟩ y
    rw [hθ]
    simp only at this
    linarith
  · filter_upwards [hSQae, hQL] with y hy hyL
    rw [show extPot θ y = θ ⟨y, hyL⟩ from extPot_of_mem θ ⟨y, hyL⟩, hθ]
    have := hgψ y hy
    simp only
    linarith
  · have hPR' : ∀ᵐ x ∂P, ‖x‖ ≤ (R : ℝ) := hPR
    have i1 := integrable_conjPot hPR' θ
    have i2 := integrable_extPot (Q := Q) hL θ
    have h1 : ∫ x, conjPot θ x ∂P ≤ ∫ x, (φ x + g y₀) ∂P := by
      refine integral_mono_ae i1 (hf.integrable_left.add (integrable_const _)) ?_
      filter_upwards [hA] with x hx
      refine conjPot_le_of_forall_le fun y => ?_
      have := hlow ⟨x, hx⟩ y
      rw [hθ]
      simp only at this
      linarith
    have h2 : ∫ y, extPot θ y ∂Q ≤ ∫ y, (ψ y - g y₀) ∂Q := by
      refine integral_mono_ae i2 (hf.integrable_right.sub (integrable_const _)) ?_
      filter_upwards [hSQae, hQL] with y hy hyL
      rw [show extPot θ y = θ ⟨y, hyL⟩ from extPot_of_mem θ ⟨y, hyL⟩, hθ]
      have := hgψ y hy
      simp only
      linarith
    rw [integral_add hf.integrable_left (integrable_const _), integral_const] at h1
    rw [integral_sub hf.integrable_right (integrable_const _), integral_const] at h2
    simp only [probReal_univ, smul_eq_mul, one_mul] at h1 h2
    simp only [potDualValue, quadDualValue]
    linarith

end Duality

/-! ### The cost of a coupling and duality within the compact space -/

section Cost

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {P Q : Measure E}
  {π : Measure (E × E)}

omit [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem IsCoupling.isProbabilityMeasure [IsProbabilityMeasure P] (hπ : IsCoupling π P Q) :
    IsProbabilityMeasure π := by
  constructor
  have h := congrArg (fun ν : Measure E => ν univ) hπ.map_fst
  simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    measure_univ] at h
  exact h

/-- The second moments `∫ ‖x‖² dP + ∫ ‖y‖² dQ`. -/
noncomputable def secondMoments (P Q : Measure E) : ℝ :=
  ∫ x, ‖x‖ ^ 2 ∂P + ∫ y, ‖y‖ ^ 2 ∂Q

omit [SecondCountableTopology E] [InnerProductSpace ℝ E] in
theorem integrable_norm_sq_of_ae_le {ν : Measure E} [IsFiniteMeasure ν] {R : ℝ}
    (h : ∀ᵐ x ∂ν, ‖x‖ ≤ R) : Integrable (fun x : E => ‖x‖ ^ 2) ν := by
  refine Integrable.of_bound (continuous_norm.pow 2).aestronglyMeasurable (R ^ 2) ?_
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

/-- For a coupling of `P` (concentrated on the ball of radius `R`) and `Q` (concentrated on the
ball of radius `ρ`), the correlation is integrable,
`∫ ‖x − y‖² dπ = ∫ ‖x‖² dP + ∫ ‖y‖² dQ − 2 ∫ ⟪x, y⟫ dπ`, and the quadratic cost of `π` is this
integral. -/
theorem quadPlanCost_eq_ofReal [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {R ρ : ℝ}
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQρ : ∀ᵐ y ∂Q, ‖y‖ ≤ ρ) (hπ : IsCoupling π P Q) :
    Integrable (fun z : E × E => ⟪z.1, z.2⟫) π ∧
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = secondMoments P Q - 2 * ∫ z, ⟪z.1, z.2⟫ ∂π ∧
      quadPlanCost π = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have h1 : ∀ᵐ z ∂π, ‖z.1‖ ≤ R := hπ.ae_fst hPR
  have h2 : ∀ᵐ z ∂π, ‖z.2‖ ≤ ρ := hπ.ae_snd hQρ
  have hR0 : ∀ᵐ z ∂π, 0 ≤ R := h1.mono fun z hz => (norm_nonneg _).trans hz
  have hinn : Integrable (fun z : E × E => ⟪z.1, z.2⟫) π := by
    refine Integrable.of_bound (continuous_fst.inner continuous_snd).aestronglyMeasurable
      (R * ρ) ?_
    filter_upwards [h1, h2, hR0] with z hz1 hz2 hR
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hz1 hz2 (norm_nonneg _) hR)
  obtain ⟨hi1, he1⟩ := hπ.integral_fst (integrable_norm_sq_of_ae_le hPR)
  obtain ⟨hi2, he2⟩ := hπ.integral_snd (integrable_norm_sq_of_ae_le hQρ)
  have hfun : (fun z : E × E => ‖z.1 - z.2‖ ^ 2) =
      fun z => (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) - 2 * ⟪z.1, z.2⟫ := by
    funext z; rw [norm_sub_sq_real]; ring
  have hsq : Integrable (fun z : E × E => ‖z.1 - z.2‖ ^ 2) π := by
    rw [hfun]
    exact (hi1.add hi2).sub (hinn.const_mul 2)
  have e1 : ∫ z, ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) - 2 * ⟪z.1, z.2⟫) ∂π =
      ∫ z, (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂π - ∫ z, 2 * ⟪z.1, z.2⟫ ∂π :=
    integral_sub (hi1.add hi2) (hinn.const_mul 2)
  have e2 : ∫ z, (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂π = ∫ z, ‖z.1‖ ^ 2 ∂π + ∫ z, ‖z.2‖ ^ 2 ∂π :=
    integral_add hi1 hi2
  refine ⟨hinn, ?_, ?_⟩
  · rw [hfun, e1, e2, he1, he2, integral_const_mul, secondMoments]
  · rw [ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun z => sq_nonneg _)]
    simp only [quadPlanCost]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable [CompactSpace L] [Nonempty L]

/-- **Duality within the compact space of potentials, value form**: if some coupling `π` attains
`∫ ⟪x, y⟫ dπ = J(conjPot θ, extPot θ)`, then
`W₂²(P, Q) = ∫ ‖x‖² dP + ∫ ‖y‖² dQ − 2 J(conjPot θ, extPot θ)`, and every `θ'` gives the lower
bound `∫ ‖x‖² dP + ∫ ‖y‖² dQ − 2 J(conjPot θ', extPot θ') ≤ W₂²(P, Q)`. -/
theorem quadTransportCost_toReal_eq_potDualValue [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {R : ℝ} (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQL : ∀ᵐ y ∂Q, y ∈ L)
    (hL : IsClosed L) {θ : L →ᵇ ℝ} (hπ : IsCoupling π P Q)
    (hval : potDualValue P Q θ = ∫ z, ⟪z.1, z.2⟫ ∂π) :
    (quadTransportCost P Q).toReal = secondMoments P Q - 2 * potDualValue P Q θ ∧
      ∀ θ' : L →ᵇ ℝ, secondMoments P Q - 2 * potDualValue P Q θ' ≤
        (quadTransportCost P Q).toReal := by
  obtain ⟨ρ, -, hρ⟩ := exists_norm_le_of_compactSpace (L := L)
  have hQρ : ∀ᵐ y ∂Q, ‖y‖ ≤ ρ := hQL.mono fun y hy => hρ ⟨y, hy⟩
  have hle : ∀ θ', ∀ π', IsCoupling π' P Q →
      ∫ z, ⟪z.1, z.2⟫ ∂π' ≤ potDualValue P Q θ' := fun θ' π' hπ' =>
    integral_inner_le_quadDualValue hπ' (quadPlanCost_eq_ofReal hPR hQρ hπ').1
      (isQuadDualFeasible_pot hPR hQL hL θ')
  obtain ⟨-, he, hc⟩ := quadPlanCost_eq_ofReal hPR hQρ hπ
  have hnn : 0 ≤ secondMoments P Q - 2 * potDualValue P Q θ := by
    rw [hval, ← he]
    exact integral_nonneg fun z => sq_nonneg _
  have hT : quadTransportCost P Q =
      ENNReal.ofReal (secondMoments P Q - 2 * potDualValue P Q θ) := by
    refine le_antisymm ?_ ?_
    · refine (iInf₂_le π hπ).trans ?_
      rw [hc, he, hval]
    · refine le_iInf₂ fun π' hπ' => ?_
      obtain ⟨-, he', hc'⟩ := quadPlanCost_eq_ofReal hPR hQρ hπ'
      rw [hc', he']
      exact ENNReal.ofReal_le_ofReal (by linarith [hle θ π' hπ'])
  rw [hT, ENNReal.toReal_ofReal hnn]
  refine ⟨rfl, fun θ' => ?_⟩
  have := hle θ' π hπ
  linarith

end Cost

/-! ### Finitely supported laws -/

section Finite

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {P Q : Measure E}

/-- **Kantorovich duality (2) for a probability concentrated on a finite set** `F` (atoms of
mass zero allowed): obtained from `quadKantorovichDuality_finiteLaw` after discarding the null
atoms. -/
theorem quadKantorovichDuality_of_finite_support [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (F : Finset E) (hF : P (↑F)ᶜ = 0)
    (hQ : Integrable (fun y => ‖y‖) Q) : QuadKantorovichDuality P Q := by
  classical
  set G := F.filter (fun z => P {z} ≠ 0) with hGdef
  have hGc : P (↑G)ᶜ = 0 := by
    have hsub : (↑G : Set E)ᶜ ⊆ (↑F)ᶜ ∪ ⋃ z ∈ F.filter (fun z => P {z} = 0), {z} := by
      intro x hx
      by_cases hxF : x ∈ F
      · right
        simp only [mem_iUnion, mem_singleton_iff, Finset.mem_filter]
        refine ⟨x, ⟨hxF, ?_⟩, rfl⟩
        by_contra h
        exact hx (by simp [hGdef, hxF, h])
      · left
        exact hxF
    refine measure_mono_null hsub (measure_union_null hF ?_)
    exact (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun z hz =>
      (Finset.mem_filter.1 hz).2
  have hmeas : ∀ s, MeasurableSet s → P s = ∑ z ∈ G, P {z} * s.indicator 1 z := by
    intro s _
    rw [← measure_inter_conull (s := s) hGc]
    have : s ∩ ↑G = ↑(G.filter (· ∈ s)) := by
      ext x; simp [and_comm]
    rw [this, ← sum_measure_singleton, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ s <;> simp [hz]
  set p : G → ℝ := fun z => P.real {(z : E)} with hpdef
  have hfin : P = finiteLaw (fun z : G => (z : E)) p := by
    ext s hs
    rw [hmeas s hs, finiteLaw, Measure.coe_finsetSum, Finset.sum_apply,
      ← Finset.sum_coe_sort G]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul, hpdef, ofReal_measureReal]
  have hp : ∀ z, 0 < p z := fun z =>
    ENNReal.toReal_pos (Finset.mem_filter.1 z.2).2 (measure_ne_top _ _)
  have hsum : ∑ z ∈ G, P {z} = 1 := by
    have := hmeas univ MeasurableSet.univ
    simp only [measure_univ, indicator_univ, Pi.one_apply, mul_one] at this
    exact this.symm
  have hp1 : ∑ z, p z = 1 := by
    rw [Finset.sum_coe_sort G (fun z => P.real {z})]
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum fun z _ => measure_ne_top _ _, hsum, ENNReal.toReal_one]
  have hne : Nonempty G := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Finset.univ_eq_empty] at hp1
  rw [hfin]
  exact quadKantorovichDuality_finiteLaw Subtype.val_injective hp hp1 hQ

variable [CompactSpace L] [Nonempty L]

/-- **Duality within the compact space of potentials** for a probability `P` concentrated on a
finite subset of the closed ball of radius `R` and `Q` concentrated on the compact `L`: some
`θ ∈ potSet L R y₀` and some coupling `π` of `P` and `Q` satisfy
`J(conjPot θ, extPot θ) = ∫ ⟪x, y⟫ dπ`. -/
theorem exists_potDuality_of_finite_support [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : Finset E) (hF : P (↑F)ᶜ = 0) {R : ℝ≥0} (hFR : ∀ z ∈ F, ‖z‖ ≤ R)
    (hQL : ∀ᵐ y ∂Q, y ∈ L) (hL : IsClosed L) (y₀ : L) :
    ∃ θ ∈ potSet L R y₀, ∃ π : Measure (E × E), IsCoupling π P Q ∧
      potDualValue P Q θ = ∫ z, ⟪z.1, z.2⟫ ∂π := by
  have hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R := (ae_iff.2 hF : ∀ᵐ x ∂P, x ∈ (F : Set E)).mono
    fun x hx => hFR x hx
  obtain ⟨ρ, -, hρ⟩ := exists_norm_le_of_compactSpace (L := L)
  have hQ : Integrable (fun y => ‖y‖) Q :=
    Integrable.of_bound continuous_norm.aestronglyMeasurable ρ
      (hQL.mono fun y hy => by rw [norm_norm]; exact hρ ⟨y, hy⟩)
  obtain ⟨π, φ, ψ, hπ, hint, hf, hval⟩ := quadKantorovichDuality_of_finite_support F hF hQ
  obtain ⟨θ, hθ, -, -, -, hle⟩ := exists_mem_potSet_quadDualValue_le hPR hQL hL y₀ hf
  exact ⟨θ, hθ, π, hπ, le_antisymm (hle.trans hval.le)
    (integral_inner_le_quadDualValue hπ hint (isQuadDualFeasible_pot hPR hQL hL θ))⟩

end Finite

/-! ### Minimizing potentials -/

section Minimizer

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace L] [Nonempty L] {P Q : Measure E}
  {R : ℝ≥0} {y₀ : L}

/-- A minimizer of `θ ↦ J(conjPot θ, extPot θ)` over `potSet L R y₀` minimizes `J` over all
dual-feasible pairs. -/
theorem isQuadDualMinimizer_of_isMinOn_potSet [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQL : ∀ᵐ y ∂Q, y ∈ L) (hL : IsClosed L) {θ₀ : L →ᵇ ℝ}
    (hmin : ∀ θ ∈ potSet L R y₀, potDualValue P Q θ₀ ≤ potDualValue P Q θ) :
    IsQuadDualMinimizer P Q (conjPot θ₀) (extPot θ₀) :=
  ⟨isQuadDualFeasible_pot hPR hQL hL θ₀, fun _ _ hf => by
    obtain ⟨θ, hθ, -, -, -, hle⟩ := exists_mem_potSet_quadDualValue_le hPR hQL hL y₀ hf
    exact (hmin θ hθ).trans hle⟩

variable [FiniteDimensional ℝ E] {μH : Measure E} [μH.IsAddHaarMeasure] {S : Set E}

omit [FiniteDimensional ℝ E] in
/-- **Uniqueness of minimizing potentials up to a constant** (Corollary 2.2, p. 932, for the
problem restricted to `potSet L R y₀`): if `P` satisfies (3) relative to the convex set `S`
(`PosDensityOnConvex`) and is concentrated on the ball of radius `R`, then two minimizers of
`θ ↦ J(conjPot θ, extPot θ)` over `potSet L R y₀` have conjugates
that differ by a constant on the interior of `S`. Kantorovich duality for `(P, Q)` is not used:
the midpoint of the minimizers is a minimizer, which forces a common subgradient of the two
conjugates `P`-almost everywhere, and Lemma 2.1 (`exists_const_of_ae_isSubgradientOn`)
concludes. -/
theorem exists_const_of_isMinOn_potSet [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : PosDensityOnConvex μH P S) (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hL : IsClosed L)
    {θ₁ θ₂ : L →ᵇ ℝ} (h₁ : θ₁ ∈ potSet L R y₀) (h₂ : θ₂ ∈ potSet L R y₀)
    (hmin₁ : ∀ θ ∈ potSet L R y₀, potDualValue P Q θ₁ ≤ potDualValue P Q θ)
    (hmin₂ : ∀ θ ∈ potSet L R y₀, potDualValue P Q θ₂ ≤ potDualValue P Q θ) :
    ∃ C, ∀ x ∈ interior S, conjPot θ₁ x = conjPot θ₂ x + C := by
  set θm := midPot θ₁ θ₂ with hθm
  have hm := midPot_mem h₁ h₂
  set g : E → ℝ := fun x => (conjPot θ₁ x + conjPot θ₂ x) / 2 - conjPot θm x with hgdef
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    have := conjPot_midPot_le θ₁ θ₂ x
    simp only [hgdef]
    linarith
  have hPR' : ∀ᵐ x ∂P, ‖x‖ ≤ (R : ℝ) := hPR
  have i1 := integrable_conjPot hPR' θ₁
  have i2 := integrable_conjPot hPR' θ₂
  have im := integrable_conjPot hPR' θm
  have e1 := integrable_extPot (Q := Q) hL θ₁
  have e2 := integrable_extPot (Q := Q) hL θ₂
  have hgi : Integrable g P := ((i1.add i2).div_const 2).sub im
  have hint : ∫ x, g x ∂P = 0 := by
    have hext : ∫ y, extPot θm y ∂Q = (∫ y, extPot θ₁ y ∂Q + ∫ y, extPot θ₂ y ∂Q) / 2 := by
      simp_rw [hθm, extPot_midPot]
      rw [integral_div, integral_add e1 e2]
    have hval : ∫ x, g x ∂P =
        (potDualValue P Q θ₁ + potDualValue P Q θ₂) / 2 - potDualValue P Q θm := by
      have k1 : ∫ x, ((conjPot θ₁ x + conjPot θ₂ x) / 2 - conjPot θm x) ∂P =
          ∫ x, (conjPot θ₁ x + conjPot θ₂ x) / 2 ∂P - ∫ x, conjPot θm x ∂P :=
        integral_sub ((i1.add i2).div_const 2) im
      have k2 : ∫ x, (conjPot θ₁ x + conjPot θ₂ x) / 2 ∂P =
          (∫ x, conjPot θ₁ x ∂P + ∫ x, conjPot θ₂ x ∂P) / 2 := by
        rw [integral_div]
        congr 1
        exact integral_add i1 i2
      simp only [hgdef, potDualValue, quadDualValue]
      rw [k1, k2, hext]
      ring
    have a1 := hmin₁ θm hm
    have a2 := hmin₂ θm hm
    have hnn : 0 ≤ ∫ x, g x ∂P := integral_nonneg hg0
    linarith
  have hae : ∀ᵐ x ∂P, g x = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => hg0 x) hgi).1 hint
  have hsub : ∀ x, g x = 0 → ∃ p : E →ₗ[ℝ] ℝ,
      IsSubgradientOn (interior S) (conjPot θ₁) x p ∧
        IsSubgradientOn (interior S) (conjPot θ₂) x p := by
    intro x hx
    obtain ⟨y, hy⟩ := exists_conjPot_eq θm x
    have hy1 := conjTerm_le_conjPot θ₁ x y
    have hy2 := conjTerm_le_conjPot θ₂ x y
    rw [hθm, midPot_apply] at hy
    simp only [hgdef, hθm] at hx
    have e1' : conjPot θ₁ x = ⟪x, (y : E)⟫ - θ₁ y := by linarith
    have e2' : conjPot θ₂ x = ⟪x, (y : E)⟫ - θ₂ y := by linarith
    refine ⟨(innerSL ℝ (y : E) : E →L[ℝ] ℝ).toLinearMap, fun z _ => ?_, fun z _ => ?_⟩
    · have := conjPot_add_inner_le e1' z
      simpa using this
    · have := conjPot_add_inner_le e2' z
      simpa using this
  have hgc : Continuous g :=
    (((continuous_conjPot θ₁).add (continuous_conjPot θ₂)).div_const 2).sub
      (continuous_conjPot θm)
  have hD : MeasurableSet (interior S ∩ {x | g x ≠ 0}) :=
    isOpen_interior.measurableSet.inter
      ((measurableSet_singleton (0 : ℝ)).compl.preimage hgc.measurable)
  have hP0 : P (interior S ∩ {x | g x ≠ 0}) = 0 :=
    measure_mono_null inter_subset_right (ae_iff.1 hae)
  have hμ0 := hP.measure_eq_zero_of_subset hD inter_subset_left hP0
  have hae' : ∀ᵐ x ∂μH, x ∈ interior S → ∃ p : E →ₗ[ℝ] ℝ,
      IsSubgradientOn (interior S) (conjPot θ₁) x p ∧
        IsSubgradientOn (interior S) (conjPot θ₂) x p := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hμ0
    simp only [mem_ofPred_eq, Classical.not_imp] at hx
    exact ⟨hx.1, fun h0 => hx.2 (hsub x h0)⟩
  exact exists_const_of_ae_isSubgradientOn μH isOpen_interior hP.convex.interior
    (continuous_conjPot θ₁).continuousOn (continuous_conjPot θ₂).continuousOn hae'

/-- **Corollary 2.2** (p. 932) for bounded supports: if `P` satisfies (3) relative to `S` and
`θ₀` minimizes `θ ↦ J(conjPot θ, extPot θ)` over `potSet L R y₀`, then every minimizer
`(φ₀, ψ₀)` of the dual objective with `φ₀` convex on the interior of `S` satisfies
`φ₀ = conjPot θ₀ + C` there. No Kantorovich duality for `(P, Q)` and no density of `Q` are
assumed. -/
theorem exists_const_of_isQuadDualMinimizer_of_potSet [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : PosDensityOnConvex μH P S) (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R)
    (hQL : ∀ᵐ y ∂Q, y ∈ L) (hL : IsClosed L) {θ₀ : L →ᵇ ℝ} (h₀ : θ₀ ∈ potSet L R y₀)
    (hmin : ∀ θ ∈ potSet L R y₀, potDualValue P Q θ₀ ≤ potDualValue P Q θ)
    {φ₀ ψ₀ : E → ℝ} (hm : IsQuadDualMinimizer P Q φ₀ ψ₀)
    (hc : ConvexOn ℝ (interior S) φ₀) :
    ∃ C, ∀ x ∈ interior S, φ₀ x = conjPot θ₀ x + C := by
  obtain ⟨θ, hθ, c, hφ, hψ, hle⟩ := exists_mem_potSet_quadDualValue_le hPR hQL hL y₀ hm.1
  have hPR' : ∀ᵐ x ∂P, ‖x‖ ≤ (R : ℝ) := hPR
  have hfeas := isQuadDualFeasible_pot hPR' hQL hL
  have hge : quadDualValue P Q φ₀ ψ₀ ≤ potDualValue P Q θ := hm.2 _ _ (hfeas θ)
  have hminθ : ∀ θ₂ ∈ potSet L R y₀, potDualValue P Q θ ≤ potDualValue P Q θ₂ :=
    fun θ₂ _ => hle.trans (hm.2 _ _ (hfeas θ₂))
  obtain ⟨C₁, hC₁⟩ := exists_const_of_isMinOn_potSet hP hPR hL hθ h₀ hminθ hmin
  set u : E → ℝ := fun x => φ₀ x + c - conjPot θ x with hudef
  have hu0 : ∀ᵐ x ∂P, 0 ≤ u x := hφ.mono fun x hx => by simp only [hudef]; linarith
  have hv0 : ∀ᵐ y ∂Q, 0 ≤ ψ₀ y - c - extPot θ y := hψ.mono fun y hy => by linarith
  have iφ := hm.1.integrable_left
  have iψ := hm.1.integrable_right
  have i1 := integrable_conjPot hPR' θ
  have i2 := integrable_extPot (Q := Q) hL θ
  have hui : Integrable u P := (iφ.add (integrable_const c)).sub i1
  have hsum : ∫ x, u x ∂P + ∫ y, (ψ₀ y - c - extPot θ y) ∂Q =
      quadDualValue P Q φ₀ ψ₀ - potDualValue P Q θ := by
    have k1 : ∫ x, (φ₀ x + c - conjPot θ x) ∂P = ∫ x, (φ₀ x + c) ∂P - ∫ x, conjPot θ x ∂P :=
      integral_sub (iφ.add (integrable_const c)) i1
    have k2 : ∫ x, (φ₀ x + c) ∂P = ∫ x, φ₀ x ∂P + c := by
      rw [integral_add iφ (integrable_const c)]
      simp
    have k3 : ∫ y, (ψ₀ y - c - extPot θ y) ∂Q = ∫ y, (ψ₀ y - c) ∂Q - ∫ y, extPot θ y ∂Q :=
      integral_sub (iψ.sub (integrable_const c)) i2
    have k4 : ∫ y, (ψ₀ y - c) ∂Q = ∫ y, ψ₀ y ∂Q - c := by
      rw [integral_sub iψ (integrable_const c)]
      simp
    simp only [hudef, potDualValue, quadDualValue]
    rw [k1, k2, k3, k4]
    ring
  have hu1 : 0 ≤ ∫ x, u x ∂P := integral_nonneg_of_ae hu0
  have hv1 : 0 ≤ ∫ y, (ψ₀ y - c - extPot θ y) ∂Q := integral_nonneg_of_ae hv0
  have hu2 : ∫ x, u x ∂P = 0 := by linarith
  have hue : ∀ᵐ x ∂P, u x = 0 := (integral_eq_zero_iff_of_nonneg_ae hu0 hui).1 hu2
  have hcont : ContinuousOn u (interior S) :=
    ((hc.continuousOn isOpen_interior).add continuousOn_const).sub
      (continuous_conjPot θ).continuousOn
  have hu : ∀ x ∈ interior S, u x = 0 := by
    intro x hx
    by_contra hne
    have hU : IsOpen (interior S ∩ u ⁻¹' {0}ᶜ) :=
      hcont.isOpen_inter_preimage isOpen_interior isOpen_compl_singleton
    have hpos := hP.pos_of_isOpen hU inter_subset_left ⟨x, hx, hne⟩
    exact hpos.ne' (measure_mono_null (fun z hz => hz.2) (ae_iff.1 hue))
  refine ⟨C₁ - c, fun x hx => ?_⟩
  have h1 := hu x hx
  have h2 := hC₁ x hx
  simp only [hudef] at h1
  linarith

end Minimizer

end EmpiricalProcess.DelBarrioLoubes
