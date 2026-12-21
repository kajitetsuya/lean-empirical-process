/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.BronsteinEntropy
import EmpiricalProcess.Literature.ConvexRegression

/-!
# Kur, Gao, Guntuboyina and Sen (2024): entropy of bounded Lipschitz convex functions

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815. Every rate result of the paper
rests on entropy bounds for classes of convex functions (Section 4.3.1, pp. 2806–2807, and
Section 4.4, pp. 2807–2809). The basic one, which the paper attributes to Bronštein (1976) in
Table 3, first row (p. 2793), and which van der Vaart and Wellner (2023), *Weak Convergence and
Empirical Processes*, 2nd ed., state as Corollary 2.7.15 (p. 244), is the uniform entropy of
convex functions that are bounded and Lipschitz on a convex body:
`log N(ε, C^B_L(Ω), ‖·‖_∞) ≲ ε^{−d/2}`. (On p. 2806 the paper instead quotes the Gao–Wellner
bound `(Γ/ε)^{d/2}` for the bracketing entropy of bounded convex functions *without* a Lipschitz
constraint, which its Theorem 4.5 localizes; neither of these is proved here.)

## Main results

* `exists_supNet_boundedLipschitzConvexClass`: **Bronštein's entropy bound, up to a
  logarithm.** For a compact `Ω ⊆ B(0, R) ⊆ ℝ^d`, `L ≥ 0` (any `B`) and
  `0 < ε ≤ D := 2(1 + L)(R + B)`, there is a finite `S ⊆ C^B_L(Ω)` with every `f ∈ C^B_L(Ω)`
  within `ε` of some `g ∈ S` uniformly on `Ω`, and
  `log #S ≤ 3(d + 1)² (6√(d + 1))^d (D/ε)^{d/2} log(10√(d + 1) D/ε)`.
* `lpBracketingNumber_boundedLipschitzConvexClass_le`: the `L_p(Q)` bracketing form, for every
  finite measure `Q` on `Ω` and every `p`: `N_[](η, C^B_L(Ω), L_p(Q)) ≤ #S` for
  `η > 2ε Q(Ω)^{1/p}`; so `log N_[](η) ≲ η^{−d/2} log(1/η)`.
* `abs_sub_le_mul_hausdorffDist_truncEpi`, `hausdorffEDist_le_image_of_le_edist`: the reduction
  to convex bodies in `ℝ^{d+1}` (the proof of Corollary 2.7.15 of van der Vaart and Wellner).

## Method

The truncated epigraph `{(x, t) : x ∈ Ω, f(x) ≤ t ≤ B}` of `f ∈ C^B_L(Ω)` is a compact convex
subset of `B(0, R + B) ⊆ ℝ^{d+1}`. Bronštein's Hausdorff net of convex bodies in `ℝ^{d+1}`
(`exists_hausdorffNet_convex`, exponent `((d + 1) − 1)/2 = d/2`, with an extra factor
`log(1/ε)`) is pulled back to the class: for each net element close to some epigraph a member of
the class is chosen, and the Hausdorff distance between truncated epigraphs controls the uniform
distance of `L`-Lipschitz functions with the factor `1 + L`.

## Deviations

* **Logarithm.** The bound carries an extra factor `log(1/ε)`, inherited from the library's form
  of Bronštein's bound for convex sets (Lemma 2.7.12 of van der Vaart and Wellner, upper bound
  up to a logarithm). The sharp `ε^{−d/2}` (Bronštein (1976); Dudley (2014), Theorem 8.25) is
  not formalized.
* **Generality.** `Ω` need only be compact (convexity of `Ω` is part of `ConvexOn`), in any
  dimension `d ≥ 0`; the constants are explicit and the library's.

## What is not covered

The paper's own entropy theorems are not proved: Theorem 4.5 (bracketing entropy of bounded
convex functions *without* a Lipschitz bound, in an `L_p` ball around a piecewise affine
function, with only a logarithmic dependence on the uniform bound; conditional form in
`ConvexRegressionLocalized.lean`), Theorem 4.11 (the discrete metric entropy of unrestricted
convex functions on the grid of a polytope; only on a user-chosen interior core `⋃ S_i`,
strictly inside the paper's `Ω₀` in general, under counting hypotheses, in
`ConvexRegressionDiscrete.lean`), the bounds (46) and
(48) derived from it, and the lower bound Lemma 4.6 (Lemma 4.10 is in
`ConvexRegressionLowerBound.lean`). The Lipschitz bound here
is the classical input that those results refine; it gives the rate theorems of
`Literature/ConvexRegressionChaining.lean` for the least squares estimator over `C^B_L(Ω)`.
The `L_1` case of the Gao–Wellner bound for bounded convex functions without a Lipschitz
constraint, up to logarithmic factors, is proved in `Literature/ConvexRegressionBracketing.lean`
by layering this bound over inner parallel sets.
-/

namespace EmpiricalProcess.ConvexRegression

open Set Metric MeasureTheory
open scoped ENNReal NNReal

/-! ### Hausdorff distance under a distance-nondecreasing map -/

section Hausdorff

/-- If `φ` does not decrease distances, it does not decrease Hausdorff distances. -/
theorem hausdorffEDist_le_image_of_le_edist {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] {φ : α → β} (hφ : ∀ a b, edist a b ≤ edist (φ a) (φ b))
    (s t : Set α) : hausdorffEDist s t ≤ hausdorffEDist (φ '' s) (φ '' t) := by
  have key : ∀ s t : Set α, ∀ x ∈ s, infEDist x t ≤ hausdorffEDist (φ '' s) (φ '' t) := by
    intro s t x hx
    refine le_trans ?_ (infEDist_le_hausdorffEDist_of_mem (mem_image_of_mem φ hx))
    refine le_infEDist.2 fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := hy
    exact (infEDist_le_edist_of_mem hz).trans (hφ x z)
  refine hausdorffEDist_le_of_infEDist (key s t) fun x hx => ?_
  rw [hausdorffEDist_comm]
  exact key t s x hx

end Hausdorff

/-! ### The embedding `ℝ^d × ℝ → ℝ^{d+1}` -/

section Lift

variable {d : ℕ}

/-- The linear embedding `(x, t) ↦ (x₁, …, x_d, t)` of `ℝ^d × ℝ` into `ℝ^{d+1}`. -/
noncomputable def snocLift :
    (EuclideanSpace ℝ (Fin d) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun z := WithLp.toLp 2 (Fin.snoc (fun i => z.1 i) z.2)
  map_add' z w := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' c z := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem norm_sq_snocLift (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    ‖snocLift z‖ ^ 2 = ‖z.1‖ ^ 2 + z.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [snocLift]

theorem max_norm_le_norm_snocLift (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    max ‖z.1‖ |z.2| ≤ ‖snocLift z‖ := by
  have h := norm_sq_snocLift z
  refine max_le ?_ ?_
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by nlinarith [sq_nonneg z.2])
  · exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by rw [sq_abs]; nlinarith [sq_nonneg ‖z.1‖])

theorem norm_snocLift_le (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    ‖snocLift z‖ ≤ ‖z.1‖ + |z.2| := by
  have h := norm_sq_snocLift z
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [h, add_sq, sq_abs]
  nlinarith [norm_nonneg z.1, abs_nonneg z.2]

theorem continuous_snocLift : Continuous (snocLift (d := d)) :=
  LinearMap.continuous_of_finiteDimensional _

/-- The embedding of `Ω × ℝ` (`Ω` with the subspace metric, the product with the max metric)
into `ℝ^{d+1}`. -/
noncomputable def epiEmb (Ω : Set (EuclideanSpace ℝ (Fin d))) (z : Ω × ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  snocLift ((z.1 : EuclideanSpace ℝ (Fin d)), z.2)

theorem continuous_epiEmb (Ω : Set (EuclideanSpace ℝ (Fin d))) : Continuous (epiEmb Ω) :=
  continuous_snocLift.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)

theorem edist_le_edist_epiEmb (Ω : Set (EuclideanSpace ℝ (Fin d))) (z w : Ω × ℝ) :
    edist z w ≤ edist (epiEmb Ω z) (epiEmb Ω w) := by
  set u : EuclideanSpace ℝ (Fin d) := (z.1 : EuclideanSpace ℝ (Fin d)) - w.1
  have h := max_norm_le_norm_snocLift (u, z.2 - w.2)
  have e : snocLift (u, z.2 - w.2) = epiEmb Ω z - epiEmb Ω w := by
    rw [epiEmb, epiEmb, ← map_sub]
    rfl
  rw [e, ← dist_eq_norm, ← dist_eq_norm, ← Real.dist_eq, ← Subtype.dist_eq, ← Prod.dist_eq] at h
  rw [edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal h

end Lift

/-! ### Truncated epigraphs of bounded Lipschitz convex functions -/

section Epigraph

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {B L : ℝ}

/-- The truncated epigraph `{(x, t) : x ∈ Ω, f(x) ≤ t ≤ B}`, as a subset of `Ω × ℝ`. -/
def truncEpi (Ω : Set (EuclideanSpace ℝ (Fin d))) (B : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (Ω × ℝ) :=
  {z | f z.1 ≤ z.2 ∧ z.2 ≤ B}

/-- The truncated epigraph as a subset of `ℝ^{d+1}`. -/
noncomputable def epiBody (Ω : Set (EuclideanSpace ℝ (Fin d))) (B : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  snocLift '' {z | z.1 ∈ Ω ∧ f z.1 ≤ z.2 ∧ z.2 ≤ B}

theorem image_epiEmb_truncEpi (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    epiEmb Ω '' truncEpi Ω B f = epiBody Ω B f := by
  ext w
  constructor
  · rintro ⟨⟨⟨y, hy⟩, t⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨(y, t), ⟨hy, h1, h2⟩, rfl⟩
  · rintro ⟨⟨y, t⟩, ⟨hy, h1, h2⟩, rfl⟩
    exact ⟨(⟨y, hy⟩, t), ⟨h1, h2⟩, rfl⟩

theorem continuous_restrict_of_mem_boundedLipschitzConvexClass
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hL : 0 ≤ L)
    (hf : f ∈ boundedLipschitzConvexClass Ω B L) : Continuous fun y : Ω => f y := by
  refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun y z => ?_).continuous
  rw [Real.coe_toNNReal L hL, Real.dist_eq, Subtype.dist_eq]
  exact hf.2.2 y y.2 z z.2

theorem isCompact_truncEpi (hΩ : IsCompact Ω) (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ boundedLipschitzConvexClass Ω B L) : IsCompact (truncEpi Ω B f) := by
  have : CompactSpace Ω := isCompact_iff_compactSpace.1 hΩ
  have hc := continuous_restrict_of_mem_boundedLipschitzConvexClass hL hf
  refine (isCompact_univ.prod (isCompact_Icc (a := -B) (b := B))).of_isClosed_subset
    ((isClosed_le (hc.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)) fun z hz => ?_
  refine ⟨mem_univ _, ?_, hz.2⟩
  have := (abs_le.1 (hf.1.2 z.1 z.1.2)).1
  exact le_trans this hz.1

theorem isCompact_epiBody (hΩ : IsCompact Ω) (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ boundedLipschitzConvexClass Ω B L) : IsCompact (epiBody Ω B f) := by
  rw [← image_epiEmb_truncEpi]
  exact (isCompact_truncEpi hΩ hL hf).image (continuous_epiEmb Ω)

theorem convex_epiBody {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ boundedLipschitzConvexClass Ω B L) : Convex ℝ (epiBody Ω B f) := by
  refine Convex.linear_image ?_ snocLift
  intro z hz w hw a b ha hb hab
  refine ⟨hf.1.1.1 hz.1 hw.1 ha hb hab, ?_, ?_⟩
  · calc f (a • z + b • w).1 = f (a • z.1 + b • w.1) := rfl
      _ ≤ a • f z.1 + b • f w.1 := hf.1.1.2 hz.1 hw.1 ha hb hab
      _ ≤ a * z.2 + b * w.2 := by
          simp only [smul_eq_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hz.2.1 ha)
            (mul_le_mul_of_nonneg_left hw.2.1 hb)
      _ = (a • z + b • w).2 := by simp
  · calc (a • z + b • w).2 = a * z.2 + b * w.2 := by simp
      _ ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left hz.2.2 ha)
          (mul_le_mul_of_nonneg_left hw.2.2 hb)
      _ = B := by rw [← add_mul, hab, one_mul]

theorem epiBody_subset_closedBall {R : ℝ} (hΩR : Ω ⊆ closedBall 0 R)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ boundedLipschitzConvexClass Ω B L) :
    epiBody Ω B f ⊆ closedBall 0 (R + B) := by
  rintro _ ⟨z, ⟨hz, h1, h2⟩, rfl⟩
  rw [mem_closedBall_zero_iff]
  refine (norm_snocLift_le z).trans (add_le_add (mem_closedBall_zero_iff.1 (hΩR hz)) ?_)
  have := (abs_le.1 (hf.1.2 z.1 hz)).1
  exact abs_le.2 ⟨by linarith, h2⟩

/-- **The key inequality of Corollary 2.7.15** (van der Vaart and Wellner (2023), p. 245), for
truncated epigraphs over `Ω`: for `f, g ∈ C^B_L(Ω)` and `x ∈ Ω`,
`|f(x) − g(x)| ≤ (1 + L) h(epi f, epi g)` (`h` the Hausdorff distance in `Ω × ℝ`, assumed
finite). -/
theorem abs_sub_le_mul_hausdorffDist_truncEpi (hL : 0 ≤ L)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ boundedLipschitzConvexClass Ω B L)
    (hg : g ∈ boundedLipschitzConvexClass Ω B L)
    (hfin : hausdorffEDist (truncEpi Ω B f) (truncEpi Ω B g) ≠ ⊤) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ Ω) :
    |f y - g y| ≤ (1 + L) * hausdorffDist (truncEpi Ω B f) (truncEpi Ω B g) := by
  have h := abs_sub_le_mul_hausdorffDist (X := Ω) (f := fun z => f z) (g := fun z => g z) hL
    (fun z w => by rw [Subtype.dist_eq]; exact hf.2.2 z z.2 w w.2)
    (fun z w => by rw [Subtype.dist_eq]; exact hg.2.2 z z.2 w w.2)
    (A := truncEpi Ω B f) (B := truncEpi Ω B g)
    (fun z => ⟨le_rfl, (abs_le.1 (hf.1.2 z z.2)).2⟩) (fun z hz => hz.1)
    (fun z => ⟨le_rfl, (abs_le.1 (hg.1.2 z z.2)).2⟩) (fun z hz => hz.1) hfin ⟨y, hy⟩
  exact h

end Epigraph

/-! ### Bronštein's entropy bound for bounded Lipschitz convex functions -/

section Entropy

variable {d : ℕ}

theorem zero_mem_boundedLipschitzConvexClass {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩc : Convex ℝ Ω) {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ boundedLipschitzConvexClass Ω B L :=
  ⟨⟨convexOn_const 0 hΩc, fun _ _ => by simpa using hB⟩,
    convexOn_const 0 hΩc, fun _ _ _ _ => by simp; positivity⟩

/-- **Bronštein's entropy bound for bounded Lipschitz convex functions, up to a logarithm**
(van der Vaart and Wellner (2023), Corollary 2.7.15, p. 244, citing Bronštein (1976); the bound
`log N(ε, C^B_L(Ω), ‖·‖_∞) ≲ ε^{−d/2}` that Kur, Gao, Guntuboyina and Sen (2024) attribute to
Bronštein in Table 3, first row, p. 2793). Let `Ω ⊆ ℝ^d` be compact with `Ω ⊆ B(0, R)`, `L ≥ 0`,
`D = 2(1 + L)(R + B)` and `0 < ε ≤ D`. There is a finite `S ⊆ C^B_L(Ω)` such that every
`f ∈ C^B_L(Ω)` is within `ε` of some `g ∈ S` uniformly on `Ω`, and
`log #S ≤ 3(d + 1)² (6√(d + 1))^d (D/ε)^{d/2} log(10√(d + 1) D/ε)`.

Deviation: the factor `log(10√(d + 1) D/ε)` is not in Bronštein's bound; it comes from the
library's Hausdorff entropy of convex sets (`exists_hausdorffNet_convex`). The book's
normalization (`f` bounded by `1` and `1`-Lipschitz on a convex compact `C`) is replaced by
general `B`, `L` and any compact `Ω`, with explicit constants. -/
theorem exists_supNet_boundedLipschitzConvexClass {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {R B L : ℝ} (hΩR : Ω ⊆ closedBall 0 R) (hL : 0 ≤ L)
    {ε : ℝ} (hε : 0 < ε) (hεD : ε ≤ 2 * (1 + L) * (R + B)) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d) → ℝ),
      (↑S : Set (EuclideanSpace ℝ (Fin d) → ℝ)) ⊆ boundedLipschitzConvexClass Ω B L ∧
      (∀ f ∈ boundedLipschitzConvexClass Ω B L, ∃ g ∈ S, ∀ y ∈ Ω, |f y - g y| ≤ ε) ∧
      Real.log S.card ≤ 3 * (d + 1) ^ 2 * (6 * Real.sqrt (d + 1)) ^ d *
        Real.sqrt (2 * (1 + L) * (R + B) / ε) ^ d *
        Real.log (10 * Real.sqrt (d + 1) * (2 * (1 + L) * (R + B)) / ε) := by
  classical
  set F := boundedLipschitzConvexClass Ω B L
  have h1L : 0 < 1 + L := by linarith
  set ε' := ε / (2 * (1 + L)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'R : ε' ≤ R + B := by
    rw [hε', div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨N, -, hcov, hcard⟩ := exists_hausdorffNet_convex (d := d + 1) (Nat.succ_pos d) hε'0
    hε'R
  -- the net elements close to some truncated epigraph, and a member of the class near each
  set N' := N.filter fun C => ∃ f ∈ F, hausdorffEDist (epiBody Ω B f) C < ENNReal.ofReal ε'
  let φ : N' → EuclideanSpace ℝ (Fin d) → ℝ := fun C => (Finset.mem_filter.1 C.2).2.choose
  have hφ : ∀ C : N', φ C ∈ F ∧
      hausdorffEDist (epiBody Ω B (φ C)) C < ENNReal.ofReal ε' := fun C =>
    (Finset.mem_filter.1 C.2).2.choose_spec
  refine ⟨N'.attach.image φ, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 hg
    exact (hφ C).1
  · intro f hf
    obtain ⟨C, hCN, hfC⟩ := hcov (epiBody Ω B f) (isCompact_epiBody hΩ hL hf)
      (convex_epiBody hf) (epiBody_subset_closedBall hΩR hf)
    have hCN' : C ∈ N' := Finset.mem_filter.2 ⟨hCN, f, hf, hfC⟩
    refine ⟨φ ⟨C, hCN'⟩, Finset.mem_image.2 ⟨_, Finset.mem_attach _ _, rfl⟩, fun y hy => ?_⟩
    obtain ⟨hgF, hgC⟩ := hφ ⟨C, hCN'⟩
    set g := φ ⟨C, hCN'⟩
    have hfg : hausdorffEDist (truncEpi Ω B f) (truncEpi Ω B g) ≤ ENNReal.ofReal (2 * ε') := by
      refine (hausdorffEDist_le_image_of_le_edist (edist_le_edist_epiEmb Ω) _ _).trans ?_
      rw [image_epiEmb_truncEpi, image_epiEmb_truncEpi, two_mul,
        ENNReal.ofReal_add hε'0.le hε'0.le]
      calc hausdorffEDist (epiBody Ω B f) (epiBody Ω B g)
          ≤ hausdorffEDist (epiBody Ω B f) C + hausdorffEDist C (epiBody Ω B g) :=
            hausdorffEDist_triangle
        _ = hausdorffEDist (epiBody Ω B f) C + hausdorffEDist (epiBody Ω B g) C := by
            rw [hausdorffEDist_comm (s := C)]
        _ ≤ _ := add_le_add hfC.le hgC.le
    have hfin : hausdorffEDist (truncEpi Ω B f) (truncEpi Ω B g) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfg
    have hd : hausdorffDist (truncEpi Ω B f) (truncEpi Ω B g) ≤ 2 * ε' :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hfg
    calc |f y - g y| ≤ (1 + L) * hausdorffDist (truncEpi Ω B f) (truncEpi Ω B g) :=
          abs_sub_le_mul_hausdorffDist_truncEpi hL hf hgF hfin hy
      _ ≤ (1 + L) * (2 * ε') := by gcongr
      _ = ε := by rw [hε']; field_simp
  · have hc1 : (N'.attach.image φ).card ≤ N.card :=
      Finset.card_image_le.trans ((Finset.card_attach).le.trans (Finset.card_filter_le _ _))
    have hlog : Real.log (N'.attach.image φ).card ≤ Real.log N.card := by
      rcases Nat.eq_zero_or_pos (N'.attach.image φ).card with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg _
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hc1)
    refine hlog.trans (hcard.trans_eq ?_)
    have e1 : (R + B) / ε' = 2 * (1 + L) * (R + B) / ε := by
      rw [hε']; field_simp
    have e2 : 10 * √((d + 1 : ℕ) : ℝ) * (R + B) / ε' =
        10 * √((d : ℝ) + 1) * (2 * (1 + L) * (R + B)) / ε := by
      rw [hε']; push_cast; field_simp
    rw [Nat.add_sub_cancel, e1, e2]
    push_cast
    ring

/-- **Bracketing form** (van der Vaart and Wellner (2023), Corollary 2.7.2 device, p. 225, applied
to Bronštein's bound; for the Lipschitz class `C^B_L(Ω)` only, not the Gao–Wellner bound for
bounded convex functions without a Lipschitz constraint that Theorem 4.5 of Kur, Gao,
Guntuboyina and Sen (2024), p. 2806, localizes). Under the hypotheses of
`exists_supNet_boundedLipschitzConvexClass`, for every finite measure `Q` on `Ω`, every
`p ∈ (0, ∞]` and every `η > 2ε Q(Ω)^{1/p}`, the class of restrictions to `Ω` of `C^B_L(Ω)` has
`N_[](η, C^B_L(Ω), L_p(Q)) ≤ N` for some `N` with
`log N ≤ 3(d + 1)² (6√(d + 1))^d (D/ε)^{d/2} log(10√(d + 1) D/ε)`, `D = 2(1 + L)(R + B)`.
With `ε ≍ η`, `log N_[](η) ≲ η^{−d/2} log(1/η)` (the extra logarithm as in
`exists_supNet_boundedLipschitzConvexClass`). The brackets are the uniform `ε`-tubes about
members of the class. -/
theorem lpBracketingNumber_boundedLipschitzConvexClass_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {R B L : ℝ} (hΩR : Ω ⊆ closedBall 0 R) (hL : 0 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hεD : ε ≤ 2 * (1 + L) * (R + B)) {Q : Measure Ω} [IsFiniteMeasure Q]
    {p : ℝ≥0∞} {η : ℝ≥0∞} (hη : 2 * (ENNReal.ofReal ε * Q univ ^ (1 / p.toReal)) < η) :
    ∃ N : ℕ, Real.log N ≤ 3 * (d + 1) ^ 2 * (6 * Real.sqrt (d + 1)) ^ d *
        Real.sqrt (2 * (1 + L) * (R + B) / ε) ^ d *
        Real.log (10 * Real.sqrt (d + 1) * (2 * (1 + L) * (R + B)) / ε) ∧
      lpBracketingNumber Q p η
        ((fun f (y : Ω) => f y) '' boundedLipschitzConvexClass Ω B L) ≤ N := by
  classical
  obtain ⟨S, hSF, hnet, hcard⟩ := exists_supNet_boundedLipschitzConvexClass hΩ hΩR hL hε hεD
  refine ⟨S.card, hcard, ?_⟩
  set T := S.image fun f (y : Ω) => f y
  have hTm : ∀ g ∈ T, Measurable g := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
    exact (continuous_restrict_of_mem_boundedLipschitzConvexClass hL (hSF hf)).measurable
  have hTL : ∀ g ∈ T, MemLp g p Q := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
    exact MemLp.of_bound
      (continuous_restrict_of_mem_boundedLipschitzConvexClass hL (hSF hf)).aestronglyMeasurable B
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact (hSF hf).1.2 y y.2)
  have h := lpBracketingNumber_le_of_supNet (F := (fun f (y : Ω) => f y) ''
      boundedLipschitzConvexClass Ω B L) T hTm hTL hε.le (fun f hf => by
    obtain ⟨f', hf', rfl⟩ := hf
    obtain ⟨g, hg, hfg⟩ := hnet f' hf'
    exact ⟨fun y : Ω => g y, Finset.mem_image.2 ⟨g, hg, rfl⟩, fun y => hfg y y.2⟩) hη
  exact h.trans (by exact_mod_cast Finset.card_image_le)

end Entropy

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of `exists_supNet_boundedLipschitzConvexClass`**: on the closed unit disc
(`R = B = L = 1`, `ε = 1`) the net is nonempty, since `0` lies in the class. -/
example : ∃ S : Finset (EuclideanSpace ℝ (Fin 2) → ℝ), S.Nonempty ∧
    ∀ f ∈ boundedLipschitzConvexClass (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 1,
      ∃ g ∈ S, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, |f y - g y| ≤ 1 := by
  obtain ⟨S, -, hnet, -⟩ := exists_supNet_boundedLipschitzConvexClass (R := 1) (B := 1)
    (L := 1) (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) subset_rfl zero_le_one
    one_pos (by norm_num)
  obtain ⟨g, hg, -⟩ := hnet 0
    (zero_mem_boundedLipschitzConvexClass (convex_closedBall _ _) zero_le_one zero_le_one)
  exact ⟨S, ⟨g, hg⟩, hnet⟩

/-- **Non-vacuity of `lpBracketingNumber_boundedLipschitzConvexClass_le`**: for the point mass
at the centre of the unit disc, the class has a finite `L₂` bracketing number at `η = 3`. -/
example : lpBracketingNumber
    (Measure.dirac (⟨0, mem_closedBall_self zero_le_one⟩ :
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) 2 3
    ((fun f (y : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) => f y) ''
      boundedLipschitzConvexClass (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 1) < ⊤ := by
  obtain ⟨N, -, hN⟩ := lpBracketingNumber_boundedLipschitzConvexClass_le (R := 1) (B := 1)
    (L := 1) (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) subset_rfl zero_le_one
    one_pos (by norm_num) (p := 2) (η := 3)
    (Q := Measure.dirac (⟨0, mem_closedBall_self zero_le_one⟩ :
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) (by simp; norm_num)
  exact hN.trans_lt (ENat.natCast_lt_top N)

end Examples

end EmpiricalProcess.ConvexRegression
