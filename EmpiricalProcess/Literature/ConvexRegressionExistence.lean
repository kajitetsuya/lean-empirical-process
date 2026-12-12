/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ConvexRegression
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.FunctionTopology

/-!
# Existence of least squares estimators over convex classes on a finite design

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815. The least squares estimator
over a class `𝓕` is any minimizer of `∑ᵢ (Yᵢ − f(Xᵢ))²` over `f ∈ 𝓕` (display (2), p. 2791). The
paper takes its existence for granted (it is the projection of `Y` onto the set of fitted
vectors, a closed convex set). The risk bounds of the library are stated for every least squares
selection; this file proves that such selections exist, so that those bounds are not vacuous.

## Main results

* `exists_isLSE_of_isClosed`: for any class `F` whose set of fitted vectors
  `{(f(x₁), …, f(xₙ)) : f ∈ F}` (`fittedSet`) is nonempty and closed in `ℝⁿ`, every response
  `Y` has a least squares estimator over `F`.
* `isClosed_nonnegCombinations` (finitely generated convex cones in a real normed space are
  closed, through a conic form of Carathéodory's theorem, `exists_nonnegComb_indep`) and
  `exists_dual_of_forall_nonnegComb_ne` (Farkas' lemma for finitely many vectors).
* `exists_subgradient_of_isEnvelopeConsistent`, `exists_convexOn_univ_of_isEnvelopeConsistent`:
  a vector `y` with `yᵢ ≤ ∑ⱼ λⱼ yⱼ` whenever `xᵢ = ∑ⱼ λⱼ xⱼ` is a convex combination
  (`IsEnvelopeConsistent`) is the vector of values at the design of a max-affine function
  `max_i (yᵢ + gᵢ(· − xᵢ))`, convex on the whole space.
* `fittedSet_convexClass`: for a convex `Ω` containing the design, the fitted vectors of `C(Ω)`
  are exactly the envelope-consistent vectors, a closed set.
* `exists_isLSE_convexClass`, `exists_isLSE_selection_convexClass`: **a least squares estimator
  over `C(Ω)` exists for every response, and may be chosen convex (indeed max-affine) on the
  whole space**; hence a least squares selection `Y ↦ f̂(Y)` exists.
* `exists_isLSE_boundedConvexClass`, `exists_isLSE_boundedLipschitzConvexClass` and the
  selections: the same over `C^B(Ω)` (`B ≥ 0`) and `C^B_L(Ω)` (`B, L ≥ 0`), by compactness of
  these classes for pointwise convergence (Tychonoff), with `isClosed_setOfPred_convexOn`.

## Deviations and scope

* The design points must lie in `Ω` and `Ω` must be convex (otherwise `C(Ω)` is empty, since
  `ConvexOn` includes the convexity of the domain). The space `E` is any real normed space (the
  paper has `ℝᵈ`). Repeated design points are allowed.
* Only existence of a selection is proved here, not its measurability in the responses. The
  fixed-design risk bounds of the library (`fixedDesignRisk`, a lower Lebesgue integral) need no
  measurability; the random-design statements (`IsLSESelection`) do. Jointly measurable
  selections over `C^B(Ω)` and `C^B_L(Ω)` for compact convex `Ω` are constructed in
  `Literature/ConvexRegressionMeasurableSelection.lean`, over `C_L(Ω)` in
  `Literature/ConvexRegressionLipschitzSelection.lean`, and over `C(Ω)` (for every design,
  with points off `Ω` allowed) in `Literature/ConvexRegressionConvexSelection.lean`.
* The class `C_L(Ω)` without a bound is not treated in this file.
-/

namespace EmpiricalProcess.ConvexRegression

open Set Filter Topology

/-! ### Existence from closedness of the fitted vectors -/

section General

variable {𝒳 : Type*} {n : ℕ}

/-- The fitted vectors `{(f(x₁), …, f(xₙ)) : f ∈ F}` of a class `F` on the design `x`. -/
def fittedSet (F : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) : Set (Fin n → ℝ) :=
  (fun f i => f (x i)) '' F

/-- **Existence of a least squares estimator** over any class whose set of fitted vectors is
nonempty and closed: the continuous coercive function `y ↦ ∑ᵢ (Yᵢ − yᵢ)²` attains its minimum
on a nonempty closed subset of `ℝⁿ`. -/
theorem exists_isLSE_of_isClosed {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} (hF : F.Nonempty)
    (hK : IsClosed (fittedSet F x)) (Y : Fin n → ℝ) : ∃ f, IsLSE F x Y f := by
  obtain ⟨f₀, hf₀⟩ := hF
  set q : (Fin n → ℝ) → ℝ := fun y => ∑ i, (Y i - y i) ^ 2 with hq_def
  have hq : Continuous q := continuous_finsetSum _ fun i _ =>
    (continuous_const.sub (continuous_apply i)).pow 2
  set y₀ : Fin n → ℝ := fun i => f₀ (x i)
  set r := √(q y₀)
  set S := fittedSet F x ∩ {y | q y ≤ q y₀}
  have hSc : IsClosed S := hK.inter (isClosed_le hq continuous_const)
  have hsub : S ⊆ Metric.closedBall Y r := by
    intro y hy
    rw [Metric.mem_closedBall, dist_pi_le_iff (Real.sqrt_nonneg _)]
    intro i
    rw [Real.dist_eq, abs_sub_comm]
    refine Real.abs_le_sqrt ((?_ : (Y i - y i) ^ 2 ≤ q y).trans hy.2)
    exact Finset.single_le_sum (f := fun j => (Y j - y j) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hS : IsCompact S := (isCompact_closedBall Y r).of_isClosed_subset hSc hsub
  have hy₀ : y₀ ∈ S := ⟨⟨f₀, hf₀, rfl⟩, show q y₀ ≤ q y₀ from le_rfl⟩
  obtain ⟨ŷ, ⟨⟨f, hf, rfl⟩, hŷ⟩, hmin⟩ := hS.exists_isMinOn ⟨y₀, hy₀⟩ hq.continuousOn
  refine ⟨f, hf, fun g hg => ?_⟩
  change q (fun i => f (x i)) ≤ q (fun i => g (x i))
  rcases le_total (q (fun i => g (x i))) (q y₀) with h | h
  · exact hmin ⟨⟨g, hg, rfl⟩, h⟩
  · exact hŷ.trans h

/-- A least squares selection exists as soon as a least squares estimator exists for every
response (by choice). -/
theorem exists_isLSE_selection {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳}
    (h : ∀ Y : Fin n → ℝ, ∃ f, IsLSE F x Y f) :
    ∃ est : (Fin n → ℝ) → 𝒳 → ℝ, ∀ Y, IsLSE F x Y (est Y) :=
  ⟨fun Y => (h Y).choose, fun Y => (h Y).choose_spec⟩

/-- Changing the class without changing its fitted vectors does not change the least squares
values: if every member of `F` has the fitted vector of a member of `F'`, an estimator over `F'`
that belongs to `F` is an estimator over `F`. -/
theorem IsLSE.of_fitted {F F' : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} {Y : Fin n → ℝ} {f : 𝒳 → ℝ}
    (hf : IsLSE F' x Y f) (hfF : f ∈ F) (hFF' : fittedSet F x ⊆ fittedSet F' x) :
    IsLSE F x Y f := by
  refine ⟨hfF, fun g hg => ?_⟩
  obtain ⟨g', hg', he⟩ := hFF' ⟨g, hg, rfl⟩
  have : sumSq x Y g' = sumSq x Y g := by
    unfold sumSq
    exact Finset.sum_congr rfl fun i _ => by rw [show g' (x i) = g (x i) from congrFun he i]
  exact this ▸ hf.2 g' hg'

end General

/-! ### Finitely generated cones and Farkas' lemma -/

section Cone

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [Fintype ι]

/-- **Carathéodory's theorem for cones**: every nonnegative combination of `v` is a nonnegative
combination `∑ νⱼ vⱼ` in which the vectors with `νⱼ ≠ 0` are linearly independent (stated
without subtypes: a combination `∑ gⱼ vⱼ = 0` supported where `ν ≠ 0` is trivial). -/
theorem exists_nonnegComb_indep (v : ι → V) (m : ℕ) :
    ∀ μ : ι → ℝ, (∀ j, 0 ≤ μ j) → (Finset.univ.filter fun j => μ j ≠ 0).card ≤ m →
      ∃ ν : ι → ℝ, (∀ j, 0 ≤ ν j) ∧ ∑ j, ν j • v j = ∑ j, μ j • v j ∧
        ∀ g : ι → ℝ, (∀ j, ν j = 0 → g j = 0) → ∑ j, g j • v j = 0 → g = 0 := by
  classical
  induction m with
  | zero =>
    intro μ hμ hcard
    refine ⟨μ, hμ, rfl, fun g hg _ => funext fun j => hg j ?_⟩
    by_contra hj
    have : j ∈ Finset.univ.filter fun j => μ j ≠ 0 := by simp [hj]
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)] at this
    simp at this
  | succ m ih =>
    intro μ hμ hcard
    by_cases hli : ∀ g : ι → ℝ, (∀ j, μ j = 0 → g j = 0) → ∑ j, g j • v j = 0 → g = 0
    · exact ⟨μ, hμ, rfl, hli⟩
    push Not at hli
    obtain ⟨g₀, hg₀μ, hg₀v, hg₀⟩ := hli
    -- a dependency with a positive coefficient
    obtain ⟨g, hgμ, hgv, hpos⟩ : ∃ g : ι → ℝ, (∀ j, μ j = 0 → g j = 0) ∧
        ∑ j, g j • v j = 0 ∧ ∃ j, 0 < g j := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hg₀
      rcases lt_or_gt_of_ne hj with h | h
      · refine ⟨-g₀, fun k hk => by simp [hg₀μ k hk], ?_, j, by simpa using h⟩
        simp [neg_smul, Finset.sum_neg_distrib, hg₀v]
      · exact ⟨g₀, hg₀μ, hg₀v, j, h⟩
    set A := Finset.univ.filter fun j => 0 < g j
    have hA : A.Nonempty := by
      obtain ⟨j, hj⟩ := hpos
      exact ⟨j, by simp [A, hj]⟩
    obtain ⟨j₀, hj₀A, hj₀⟩ := A.exists_min_image (fun j => μ j / g j) hA
    have hgj₀ : 0 < g j₀ := by simpa [A] using hj₀A
    set τ := μ j₀ / g j₀
    have hτ : 0 ≤ τ := div_nonneg (hμ j₀) hgj₀.le
    set μ' : ι → ℝ := fun j => μ j - τ * g j
    have hμ' : ∀ j, 0 ≤ μ' j := by
      intro j
      rcases le_or_gt (g j) 0 with h | h
      · have : τ * g j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ h
        simp only [μ']
        linarith [hμ j]
      · have h1 : τ ≤ μ j / g j := hj₀ j (by simp [A, h])
        have h2 : τ * g j ≤ μ j := by rwa [le_div_iff₀ h] at h1
        simp only [μ']
        linarith
    have hsum : ∑ j, μ' j • v j = ∑ j, μ j • v j := by
      simp only [μ', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hgv,
        smul_zero, sub_zero]
    have hsub : (Finset.univ.filter fun j => μ' j ≠ 0) ⊂
        (Finset.univ.filter fun j => μ j ≠ 0) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j₀, ?_, ?_⟩
        · have : μ j₀ ≠ 0 := fun h => by
            have := hgμ j₀ h
            linarith
          simp [this]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, μ', τ]
          field_simp
          ring
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        intro h0
        apply hj
        simp [μ', h0, hgμ j h0]
    have hcard' := Finset.card_lt_card hsub
    obtain ⟨ν, hν, hνsum, hνli⟩ := ih μ' hμ' (by omega)
    exact ⟨ν, hν, hνsum.trans hsum, hνli⟩

/-- **A finitely generated convex cone in a real normed space is closed**: by
`exists_nonnegComb_indep` it is a finite union of images of closed orthants under injective
linear maps from finite-dimensional spaces, which are closed embeddings. -/
theorem isClosed_nonnegCombinations (v : ι → V) :
    IsClosed {z | ∃ μ : ι → ℝ, (∀ j, 0 ≤ μ j) ∧ ∑ j, μ j • v j = z} := by
  classical
  -- the cone on a finset `s` of linearly independent vectors is closed
  let Ls : ∀ s : Finset ι, (s → ℝ) →ₗ[ℝ] V := fun s =>
    { toFun := fun g => ∑ j, g j • v j
      map_add' := fun g h => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c g => by simp [Finset.smul_sum, smul_smul] }
  have hLs : ∀ s : Finset ι, ∀ g : s → ℝ, Ls s g = ∑ j, g j • v j := fun _ _ => rfl
  -- extension by zero
  let ext : ∀ s : Finset ι, (s → ℝ) → ι → ℝ := fun s g j => if h : j ∈ s then g ⟨j, h⟩ else 0
  have hext : ∀ s : Finset ι, ∀ g : s → ℝ, ∑ j, ext s g j • v j = ∑ j, g j • v j := by
    intro s g
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by simp [ext, hj]),
      ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun j _ => by simp [ext, j.2]
  let Ind : Finset ι → Prop := fun s =>
    ∀ g : ι → ℝ, (∀ j, j ∉ s → g j = 0) → ∑ j, g j • v j = 0 → g = 0
  have hclosed : ∀ s : {s : Finset ι // Ind s},
      IsClosed (Ls s.1 '' {g | ∀ j, 0 ≤ g j}) := by
    rintro ⟨s, hs⟩
    have hker : LinearMap.ker (Ls s) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro g hg
      have h0 := hs (ext s g) (fun j hj => by simp [ext, hj]) (by rw [hext, ← hLs, hg])
      funext j
      have := congrFun h0 j
      simpa [ext, j.2] using this
    refine (LinearMap.isClosedEmbedding_of_injective hker).isClosedMap _ ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have heq : {z | ∃ μ : ι → ℝ, (∀ j, 0 ≤ μ j) ∧ ∑ j, μ j • v j = z} =
      ⋃ s : {s : Finset ι // Ind s}, Ls s.1 '' {g | ∀ j, 0 ≤ g j} := by
    ext z
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      obtain ⟨ν, hν, hνsum, hνli⟩ := exists_nonnegComb_indep v _ μ hμ le_rfl
      refine ⟨⟨Finset.univ.filter fun j => ν j ≠ 0, fun g hg hgv => hνli g (fun j hj => hg j
        (by simp [hj])) hgv⟩, fun j => ν j, fun j => hν j, ?_⟩
      rw [hLs, ← hνsum, ← hext]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : ν j = 0
      · simp [ext, hj]
      · simp [ext, hj]
    · rintro ⟨s, g, hg, rfl⟩
      refine ⟨ext s.1 g, fun j => ?_, by rw [hext, hLs]⟩
      by_cases hj : j ∈ s.1
      · simp only [ext, hj, ↓reduceDIte]
        exact hg _
      · simp [ext, hj]
  rw [heq]
  exact isClosed_iUnion_of_finite hclosed

/-- **Farkas' lemma for finitely many vectors**: if `b` is not a nonnegative combination of
`v₁, …, v_m` in a real normed space, some continuous linear functional is `≤ 0` on every
`vⱼ` and `> 0` at `b`. -/
theorem exists_dual_of_forall_nonnegComb_ne (v : ι → V) {b : V}
    (hb : ∀ μ : ι → ℝ, (∀ j, 0 ≤ μ j) → ∑ j, μ j • v j ≠ b) :
    ∃ φ : StrongDual ℝ V, (∀ j, φ (v j) ≤ 0) ∧ 0 < φ b := by
  classical
  set C := {z | ∃ μ : ι → ℝ, (∀ j, 0 ≤ μ j) ∧ ∑ j, μ j • v j = z}
  have hconv : Convex ℝ C := by
    rintro _ ⟨μ, hμ, rfl⟩ _ ⟨μ', hμ', rfl⟩ a c ha hc _
    refine ⟨fun j => a * μ j + c * μ' j, fun j => by
      have := hμ j; have := hμ' j; positivity, ?_⟩
    simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  have hbC : b ∉ C := fun ⟨μ, hμ, h⟩ => hb μ hμ h
  obtain ⟨φ, u, hφC, hφb⟩ :=
    geometric_hahn_banach_closed_point hconv (isClosed_nonnegCombinations v) hbC
  have h0 : (0 : V) ∈ C := ⟨0, fun _ => le_rfl, by simp⟩
  have hu : 0 < u := by simpa using hφC 0 h0
  have hC : ∀ z ∈ C, φ z ≤ 0 := by
    intro z hz
    by_contra hpos
    push Not at hpos
    obtain ⟨μ, hμ, rfl⟩ := hz
    have hmem : (u / φ (∑ j, μ j • v j)) • ∑ j, μ j • v j ∈ C := by
      refine ⟨fun j => u / φ (∑ j, μ j • v j) * μ j, fun j =>
        mul_nonneg (div_nonneg hu.le hpos.le) (hμ j), ?_⟩
      simp [mul_smul, Finset.smul_sum]
    have := hφC _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
    exact lt_irrefl _ this
  refine ⟨φ, fun j => hC _ ⟨Pi.single j 1, fun k => ?_, ?_⟩, hu.trans hφb⟩
  · by_cases h : k = j
    · subst h; simp
    · simp [h]
  · classical
    simp

end Cone

/-! ### Envelope-consistent vectors are values of max-affine functions -/

section Envelope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- `y` is consistent with a convex function at the design `x`: `yᵢ ≤ ∑ⱼ λⱼ yⱼ` whenever `xᵢ`
is the convex combination `∑ⱼ λⱼ xⱼ`. By Jensen's inequality the values of a convex function at
the design are consistent; conversely (`exists_convexOn_univ_of_isEnvelopeConsistent`) every
consistent vector is the vector of values of a convex function. -/
def IsEnvelopeConsistent (x : Fin n → E) (y : Fin n → ℝ) : Prop :=
  ∀ i, ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 → ∑ j, w j • x j = x i →
    y i ≤ ∑ j, w j * y j

theorem isClosed_setOf_isEnvelopeConsistent (x : Fin n → E) :
    IsClosed {y | IsEnvelopeConsistent x y} := by
  have : {y | IsEnvelopeConsistent x y} = ⋂ i, ⋂ w : Fin n → ℝ,
      ⋂ (_ : (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • x j = x i),
        {y : Fin n → ℝ | y i ≤ ∑ j, w j * y j} := by
    ext y
    simp only [mem_iInter, IsEnvelopeConsistent]
    exact ⟨fun h i w hw => h i w hw.1 hw.2.1 hw.2.2, fun h i w h1 h2 h3 => h i w ⟨h1, h2, h3⟩⟩
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun w => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply i)
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))

/-- The values of a function convex on a set containing the design are envelope-consistent
(Jensen's inequality). -/
theorem isEnvelopeConsistent_of_convexOn {Ω : Set E} {f : E → ℝ} (hf : ConvexOn ℝ Ω f)
    {x : Fin n → E} (hx : ∀ i, x i ∈ Ω) : IsEnvelopeConsistent x fun i => f (x i) := by
  intro i w hw h1 hxi
  have := hf.map_sum_le (t := Finset.univ) (w := w) (p := x) (fun j _ => hw j) (by simpa using h1)
    (fun j _ => hx j)
  rw [hxi] at this
  simpa [smul_eq_mul] using this

/-- **Subgradients at the design points** (Farkas' lemma): if `y` is envelope-consistent, then
for each `i` there is a continuous linear functional `g` with `yᵢ + g(xⱼ − xᵢ) ≤ yⱼ` for all
`j`. -/
theorem exists_subgradient_of_isEnvelopeConsistent {x : Fin n → E} {y : Fin n → ℝ}
    (hy : IsEnvelopeConsistent x y) (i : Fin n) :
    ∃ g : StrongDual ℝ E, ∀ j, y i + g (x j - x i) ≤ y j := by
  set v : Fin n → E × ℝ := fun j => (x j - x i, y j - y i)
  have hb : ∀ μ : Fin n → ℝ, (∀ j, 0 ≤ μ j) → ∑ j, μ j • v j ≠ ((0 : E), (-1 : ℝ)) := by
    intro μ hμ h
    have h1 : ∑ j, μ j • (x j - x i) = 0 := by
      have := congrArg Prod.fst h
      simpa [v, Prod.fst_sum] using this
    have h2 : ∑ j, μ j * (y j - y i) = -1 := by
      have := congrArg Prod.snd h
      simpa [v, Prod.snd_sum] using this
    set S := ∑ j, μ j
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hμ j
    have hS : 0 < S := by
      rcases hS0.lt_or_eq with h | h
      · exact h
      · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hμ j).1 h.symm
        have : ∑ j, μ j * (y j - y i) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hz j hj, zero_mul]
        linarith
    have hx' : ∑ j, (μ j / S) • x j = x i := by
      have : ∑ j, μ j • x j = S • x i := by
        have e2 : ∑ j, μ j • (x j - x i) = ∑ j, μ j • x j - S • x i := by
          rw [show S • x i = ∑ j, μ j • x i from Finset.sum_smul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => smul_sub _ _ _
        rw [e2] at h1
        exact sub_eq_zero.1 h1
      calc ∑ j, (μ j / S) • x j = S⁻¹ • ∑ j, μ j • x j := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, div_eq_inv_mul]
        _ = x i := by rw [this, smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
    have hw1 : ∑ j, μ j / S = 1 := by rw [← Finset.sum_div, div_self hS.ne']
    have := hy i (fun j => μ j / S) (fun j => div_nonneg (hμ j) hS.le) hw1 hx'
    have hy' : ∑ j, μ j / S * y j = y i - 1 / S := by
      have e : ∑ j, μ j * y j = S * y i - 1 := by
        have : ∑ j, μ j * (y j - y i) = ∑ j, μ j * y j - S * y i := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S]
        linarith
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, e]
      field_simp
    have : 0 < 1 / S := by positivity
    linarith
  obtain ⟨φ, hφv, hφb⟩ := exists_dual_of_forall_nonnegComb_ne v hb
  set c := φ ((0 : E), (1 : ℝ))
  have hc : c < 0 := by
    have : φ ((0 : E), (-1 : ℝ)) = -c := by
      rw [show ((0 : E), (-1 : ℝ)) = -((0 : E), (1 : ℝ)) by simp, map_neg]
    linarith
  set ℓ : StrongDual ℝ E := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hφ : ∀ (e : E) (s : ℝ), φ (e, s) = ℓ e + s * c := by
    intro e s
    have : (e, s) = ((e, (0 : ℝ)) + s • ((0 : E), (1 : ℝ))) := by simp
    rw [this, map_add, map_smul, smul_eq_mul]
    rfl
  refine ⟨(-c)⁻¹ • ℓ, fun j => ?_⟩
  have h := hφv j
  simp only [v, hφ] at h
  have hc' : 0 < -c := neg_pos.2 hc
  change y i + (-c)⁻¹ • ℓ (x j - x i) ≤ y j
  rw [smul_eq_mul]
  have : (-c)⁻¹ * ℓ (x j - x i) ≤ y j - y i := by
    rw [inv_mul_le_iff₀ hc']
    nlinarith
  linarith

/-- **Envelope-consistent vectors are values of convex functions**: if `y` is
envelope-consistent at the design `x`, there is a function `f`, convex on the whole space (a
maximum of `n` affine functions), with `f(xᵢ) = yᵢ` for every `i`. -/
theorem exists_convexOn_univ_of_isEnvelopeConsistent {x : Fin n → E} {y : Fin n → ℝ}
    (hy : IsEnvelopeConsistent x y) : ∃ f : E → ℝ, ConvexOn ℝ univ f ∧ ∀ i, f (x i) = y i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, convexOn_const 0 convex_univ, fun i => i.elim0⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  choose g hg using exists_subgradient_of_isEnvelopeConsistent hy
  refine ⟨fun z => Finset.univ.sup' hne fun i => y i + g i (z - x i), ⟨convex_univ, ?_⟩, ?_⟩
  · intro z _ w _ a b ha hb hab
    simp only [smul_eq_mul]
    refine Finset.sup'_le _ _ fun i _ => ?_
    have hz := Finset.le_sup' (fun i => y i + g i (z - x i)) (Finset.mem_univ i)
    have hw := Finset.le_sup' (fun i => y i + g i (w - x i)) (Finset.mem_univ i)
    have e : y i + g i (a • z + b • w - x i) =
        a * (y i + g i (z - x i)) + b * (y i + g i (w - x i)) := by
      have hx : x i = a • x i + b • x i := by rw [← add_smul, hab, one_smul]
      have : a • z + b • w - x i = a • (z - x i) + b • (w - x i) := by
        rw [smul_sub, smul_sub]
        conv_lhs => rw [hx]
        abel
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination (-(y i)) * hab
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left hz ha) (mul_le_mul_of_nonneg_left hw hb)
  · intro j
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => hg i j) ?_
    have := Finset.le_sup' (fun i => y i + g i (x j - x i)) (Finset.mem_univ j)
    rw [sub_self, map_zero, add_zero] at this
    exact this

/-- **The fitted vectors of `C(Ω)` are the envelope-consistent vectors** when `Ω` is convex and
contains the design; in particular they form a closed set. -/
theorem fittedSet_convexClass {Ω : Set E} (hΩ : Convex ℝ Ω) {x : Fin n → E}
    (hx : ∀ i, x i ∈ Ω) : fittedSet (convexClass Ω) x = {y | IsEnvelopeConsistent x y} := by
  ext y
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact isEnvelopeConsistent_of_convexOn hf hx
  · intro hy
    obtain ⟨f, hf, hfy⟩ := exists_convexOn_univ_of_isEnvelopeConsistent hy
    exact ⟨f, hf.subset (subset_univ _) hΩ, funext hfy⟩

/-- **Existence of the convex least squares estimator** (display (2), p. 2791, over `C(Ω)`): for
a convex `Ω` containing the design points and any responses `Y`, there is a least squares
estimator over `C(Ω)`, and it may be chosen convex on the whole space (a maximum of `n` affine
functions). -/
theorem exists_isLSE_convexClass {Ω : Set E} (hΩ : Convex ℝ Ω) {x : Fin n → E}
    (hx : ∀ i, x i ∈ Ω) (Y : Fin n → ℝ) :
    ∃ f, IsLSE (convexClass Ω) x Y f ∧ ConvexOn ℝ univ f := by
  have hK := fittedSet_convexClass hΩ hx
  obtain ⟨f, hf⟩ := exists_isLSE_of_isClosed ⟨0, convexOn_const 0 hΩ⟩
    (hK ▸ isClosed_setOf_isEnvelopeConsistent x) Y
  obtain ⟨g, hg, hgy⟩ := exists_convexOn_univ_of_isEnvelopeConsistent
    (isEnvelopeConsistent_of_convexOn hf.1 hx)
  refine ⟨g, ⟨hg.subset (subset_univ _) hΩ, fun h hh => ?_⟩, hg⟩
  have : sumSq x Y g = sumSq x Y f := by
    unfold sumSq
    exact Finset.sum_congr rfl fun i _ => by rw [hgy i]
  rw [this]
  exact hf.2 h hh

/-- **A least squares selection over `C(Ω)` exists** for a convex `Ω` containing the design:
some `est` has `est Y` a least squares estimator over `C(Ω)` for every `Y` (the hypothesis
`hlse` of the risk bounds of the library). -/
theorem exists_isLSE_selection_convexClass {Ω : Set E} (hΩ : Convex ℝ Ω) {x : Fin n → E}
    (hx : ∀ i, x i ∈ Ω) :
    ∃ est : (Fin n → ℝ) → E → ℝ, ∀ Y, IsLSE (convexClass Ω) x Y (est Y) :=
  exists_isLSE_selection fun Y => (exists_isLSE_convexClass hΩ hx Y).imp fun _ h => h.1

end Envelope

/-! ### Bounded classes: compactness for pointwise convergence -/

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- If some subclass `F' ⊆ F`, compact for pointwise convergence, has every fitted vector of `F`,
then the fitted vectors of `F` form a closed set (the image of a compact set under the
continuous evaluation at the design). -/
theorem isClosed_fittedSet_of_isCompact {F F' : Set (E → ℝ)} {x : Fin n → E}
    (hF' : IsCompact F') (hsub : F' ⊆ F) (hfit : fittedSet F x ⊆ fittedSet F' x) :
    IsClosed (fittedSet F x) := by
  have heq : fittedSet F x = fittedSet F' x :=
    hfit.antisymm (image_mono hsub)
  rw [heq]
  exact (hF'.image (continuous_pi fun i => continuous_apply (x i))).isClosed

/-- The functions convex on `Ω`, bounded by `B` on `Ω`, `L`-Lipschitz on `Ω` (if `withLip`
holds) and `0` off `Ω`: a compact set for pointwise convergence. -/
theorem isCompact_boundedConvex_zeroOff (Ω : Set E) (B L : ℝ) (withLip : Prop) :
    IsCompact {f : E → ℝ | f ∈ boundedConvexClass Ω B ∧
      (withLip → ∀ y ∈ Ω, ∀ z ∈ Ω, |f y - f z| ≤ L * dist y z) ∧ ∀ z ∉ Ω, f z = 0} := by
  have hset : {f : E → ℝ | f ∈ boundedConvexClass Ω B ∧
      (withLip → ∀ y ∈ Ω, ∀ z ∈ Ω, |f y - f z| ≤ L * dist y z) ∧ ∀ z ∉ Ω, f z = 0} =
      {f | ConvexOn ℝ Ω f} ∩ (⋂ z ∈ Ω, {f : E → ℝ | |f z| ≤ B}) ∩
        ((⋂ (_ : withLip), ⋂ y ∈ Ω, ⋂ z ∈ Ω, {f : E → ℝ | |f y - f z| ≤ L * dist y z}) ∩
          ⋂ z ∈ Ωᶜ, {f : E → ℝ | f z = 0}) := by
    ext f
    simp [boundedConvexClass, and_assoc]
  refine (isCompact_univ_pi fun _ : E => isCompact_Icc (a := -|B|) (b := |B|)).of_isClosed_subset
    ?_ ?_
  · rw [hset]
    refine ((isClosed_setOfPred_convexOn (𝕜 := ℝ) (s := Ω)).inter ?_).inter (IsClosed.inter ?_ ?_)
    · exact isClosed_biInter fun z _ => isClosed_le (by fun_prop) continuous_const
    · exact isClosed_iInter fun _ => isClosed_biInter fun y _ => isClosed_biInter fun z _ =>
        isClosed_le (by fun_prop) continuous_const
    · exact isClosed_biInter fun z _ => isClosed_eq (continuous_apply z) continuous_const
  · rintro f ⟨⟨-, hB⟩, -, h0⟩ z -
    by_cases hz : z ∈ Ω
    · exact abs_le.1 ((hB z hz).trans (le_abs_self B))
    · rw [h0 z hz]
      exact abs_le.1 (by simp)

/-- **Existence of the least squares estimator over `C^B(Ω)`** (display (2), p. 2791, over the
class `C^B(Ω)` of p. 2792), for a convex `Ω` containing the design and `B ≥ 0`. -/
theorem exists_isLSE_boundedConvexClass {Ω : Set E} (hΩ : Convex ℝ Ω) {x : Fin n → E}
    (hx : ∀ i, x i ∈ Ω) {B : ℝ} (hB : 0 ≤ B) (Y : Fin n → ℝ) :
    ∃ f, IsLSE (boundedConvexClass Ω B) x Y f := by
  classical
  refine exists_isLSE_of_isClosed (F := boundedConvexClass Ω B)
    ⟨0, convexOn_const 0 hΩ, fun z _ => by simpa using hB⟩
    (isClosed_fittedSet_of_isCompact (isCompact_boundedConvex_zeroOff Ω B 0 False)
      (fun f hf => hf.1) ?_) Y
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨fun z => if z ∈ Ω then f z else 0, ⟨⟨hf.1.congr fun z hz => by simp [hz],
    fun z hz => by simpa [hz] using hf.2 z hz⟩, fun h => h.elim, fun z hz => by simp [hz]⟩,
    funext fun i => by simp [hx i]⟩

/-- **Existence of the least squares estimator over `C^B_L(Ω)`** (display (2), p. 2791, over the
class `C^B_L(Ω)` of p. 2792), for a convex `Ω` containing the design, `B ≥ 0` and `L ≥ 0`. -/
theorem exists_isLSE_boundedLipschitzConvexClass {Ω : Set E} (hΩ : Convex ℝ Ω)
    {x : Fin n → E} (hx : ∀ i, x i ∈ Ω) {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (Y : Fin n → ℝ) :
    ∃ f, IsLSE (boundedLipschitzConvexClass Ω B L) x Y f := by
  classical
  refine exists_isLSE_of_isClosed (F := boundedLipschitzConvexClass Ω B L)
    ⟨0, ⟨convexOn_const 0 hΩ, fun z _ => by simpa using hB⟩,
      convexOn_const 0 hΩ, fun y _ z _ => by simpa using mul_nonneg hL dist_nonneg⟩
    (isClosed_fittedSet_of_isCompact (isCompact_boundedConvex_zeroOff Ω B L True)
      (fun f hf => ⟨hf.1, hf.1.1, hf.2.1 trivial⟩) ?_) Y
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨fun z => if z ∈ Ω then f z else 0, ⟨⟨hf.1.1.congr fun z hz => by simp [hz],
    fun z hz => by simpa [hz] using hf.1.2 z hz⟩, fun _ y hy z hz => by
      simpa [hy, hz] using hf.2.2 y hy z hz, fun z hz => by simp [hz]⟩,
    funext fun i => by simp [hx i]⟩

/-- A least squares selection over `C^B(Ω)` exists (`B ≥ 0`, `Ω` convex containing the
design). -/
theorem exists_isLSE_selection_boundedConvexClass {Ω : Set E} (hΩ : Convex ℝ Ω)
    {x : Fin n → E} (hx : ∀ i, x i ∈ Ω) {B : ℝ} (hB : 0 ≤ B) :
    ∃ est : (Fin n → ℝ) → E → ℝ, ∀ Y, IsLSE (boundedConvexClass Ω B) x Y (est Y) :=
  exists_isLSE_selection (exists_isLSE_boundedConvexClass hΩ hx hB)

/-- A least squares selection over `C^B_L(Ω)` exists (`B, L ≥ 0`, `Ω` convex containing the
design). -/
theorem exists_isLSE_selection_boundedLipschitzConvexClass {Ω : Set E} (hΩ : Convex ℝ Ω)
    {x : Fin n → E} (hx : ∀ i, x i ∈ Ω) {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ est : (Fin n → ℝ) → E → ℝ, ∀ Y, IsLSE (boundedLipschitzConvexClass Ω B L) x Y (est Y) :=
  exists_isLSE_selection (exists_isLSE_boundedLipschitzConvexClass hΩ hx hB hL)

end Compact

/-! ### Non-vacuity -/

/-- For the design points `0, 1, 2` in `ℝ` and the responses `(0, 1, 0)` (not the values of a
convex function), a convex least squares estimator exists. -/
example : ∃ f, IsLSE (convexClass (univ : Set ℝ)) (fun i : Fin 3 => (i : ℝ)) ![0, 1, 0] f ∧
    ConvexOn ℝ univ f :=
  exists_isLSE_convexClass convex_univ (fun _ => mem_univ _) _

/-- The same design and responses over `C^1([0, 2])`. -/
example : ∃ f, IsLSE (boundedConvexClass (Icc (0 : ℝ) 2) 1) (fun i : Fin 3 => (i : ℝ))
    ![0, 1, 0] f :=
  exists_isLSE_boundedConvexClass (convex_Icc 0 2)
    (fun i => ⟨Nat.cast_nonneg _, by have := i.2; exact_mod_cast (by omega : (i : ℕ) ≤ 2)⟩)
    zero_le_one _

/-- The same design and responses over `C^1_1([0, 2])`. -/
example : ∃ f, IsLSE (boundedLipschitzConvexClass (Icc (0 : ℝ) 2) 1 1)
    (fun i : Fin 3 => (i : ℝ)) ![0, 1, 0] f :=
  exists_isLSE_boundedLipschitzConvexClass (convex_Icc 0 2)
    (fun i => ⟨Nat.cast_nonneg _, by have := i.2; exact_mod_cast (by omega : (i : ℕ) ≤ 2)⟩)
    zero_le_one zero_le_one _

end EmpiricalProcess.ConvexRegression
