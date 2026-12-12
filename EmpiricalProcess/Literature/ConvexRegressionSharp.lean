/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.BronsteinSharp
import EmpiricalProcess.Literature.ConvexRegressionBracketing

/-!
# Bronštein's entropy bound for convex functions without the extra logarithm

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
Corollary 2.7.15 (pp. 244–245): for convex functions on a compact convex `C ⊆ ℝ^d` with values in
`[0, 1]` and Lipschitz constant `L`, `log N(ε, 𝓕, ‖·‖_∞) ≤ K_{d,C} (1 + L)^{d/2} (1/ε)^{d/2}`.
The book derives it from Lemma 2.7.12 (Bronštein's bound for convex sets, applied in `ℝ^{d+1}` to
truncated supergraphs). The library's unconditional form
(`exists_supNet_boundedLipschitzConvexClass`) carries an extra factor `log(1/ε)`, inherited from
its form of Lemma 2.7.12. Here the sharp form of Lemma 2.7.12 enters as the explicit hypothesis
`SharpHausdorffEntropyConvex (d + 1) A` (Bronštein (1976); see `Bracketing/BronsteinSharp.lean`),
and the logarithm disappears from every bound built on it.

## Main results

* `exists_supNet_boundedLipschitzConvexClass_of_sharp`: **Corollary 2.7.15 without the
  logarithm.** For compact `Ω ⊆ B(0, R) ⊆ ℝ^d`, `L ≥ 0`, any `B` and
  `0 < ε ≤ D := 2(1 + L)(R + B)`, a finite `ε`-net `S ⊆ C^B_L(Ω)` for the uniform distance on `Ω`
  with `log #S ≤ A (D/ε)^{d/2}`.
* `lpBracketingNumber_boundedLipschitzConvexClass_le_of_sharp`: the `L_p(Q)` bracketing form.
* `sharpBronsteinBound A d r = A r^{d/2}`, the replacement for the library's
  `bronsteinBound d r = 3(d + 1)² (6√(d + 1))^d r^{d/2} log(10√(d + 1) r)`.
* `exists_innerLayerNet_of_sharp`: the one-layer net of `exists_innerLayerNet` (convex functions
  bounded by `Γ`, approximated at depth `> δ` inside `Ω`) with
  `log #S ≤ sharpBronsteinBound A d (max(D, ε)/ε)`, `D = 2(1 + 2Γ/δ)(R + Γ)`. This is the improved
  input for the layering arguments built on `exists_innerLayerNet`.
* `lpBracketingNumber_boundedConvexClass_le_dyadic_of_sharp`,
  `l1BracketingNumber_boundedConvexClass_le_of_sharp`,
  `l1BracketingNumber_boundedConvexClass_volume_le_of_sharp`: the dyadic layering bounds for convex
  functions bounded by `Γ` without a Lipschitz constraint, with `sharpBronsteinBound` in place of
  `bronsteinBound`. With the parameter choice `K ≍ log(1/η)`, `θ ≍ η/K` of
  `l1BracketingNumber_boundedConvexClass_le`, the `L_1` bound becomes
  `log N_[](η) ≲ η^{−d/2} (log(1/η))^{1 + d/2}`, one logarithm better than the unconditional
  `(log(1/η))^{2 + d/2}` (this asymptotic form is not a separate theorem).

## The hypothesis

`SharpHausdorffEntropyConvex (d + 1) A` is Bronštein's sharp Hausdorff entropy bound for the
compact convex subsets of the unit ball of `ℝ^{d+1}`: true for some `A` when `d ≥ 1`
(Bronštein (1976), E. M. Bronštein, *ε-entropy of convex sets and functions*, Siberian Math.
J. 17, 393–398; Dudley (2014), *Uniform Central Limit Theorems*, 2nd ed., Theorem 8.25; stated in
the book as Lemma 2.7.12, p. 243), false for `d = 0`. It is proved for `d ≥ 1` by
`sharpHausdorffEntropyConvex_bronsteinConst`, and the unconditional forms of the theorems here
are in `Literature/ConvexRegressionBronstein.lean`. The
theorems here hold for every `d`, but are vacuous for `d = 0`.

## Book findings

None. The book's dependence `(1 + L)^{d/2} (1/ε)^{d/2}` for a fixed domain and fixed bound is
recovered exactly, as `A (2(1 + L)(R + B)/ε)^{d/2}`.
-/

namespace EmpiricalProcess.ConvexRegression

open Set Metric MeasureTheory
open scoped ENNReal NNReal

/-! ### Corollary 2.7.15 without the logarithm -/

section Entropy

variable {d : ℕ}

/-- **Bronštein's entropy bound for bounded Lipschitz convex functions** (van der Vaart and
Wellner (2023), Corollary 2.7.15, pp. 244–245; Kur, Gao, Guntuboyina and Sen (2024), Table 3,
first row, p. 2793), conditional on the sharp Hausdorff bound for convex sets in `ℝ^{d+1}`. Let
`SharpHausdorffEntropyConvex (d + 1) A` hold, let `Ω ⊆ ℝ^d` be compact with `Ω ⊆ B(0, R)`,
`L ≥ 0`, `D = 2(1 + L)(R + B)` and `0 < ε ≤ D`. There is a finite `S ⊆ C^B_L(Ω)` such that every
`f ∈ C^B_L(Ω)` is within `ε` of some `g ∈ S` uniformly on `Ω`, and `log #S ≤ A (D/ε)^{d/2}`
(written `√(D/ε)^d`).

Deviations from the book: Lemma 2.7.12 enters as the hypothesis (true for some `A` when
`d ≥ 1`); the book's normalization (`f` with values in `[0, 1]`, `L`-Lipschitz, on a compact
convex `C`) is replaced by general `B`, `L` and any compact `Ω` (convexity of `Ω` is part of
`ConvexOn`); the constant is explicit in `A`, `R`, `B` and `L`. The proof is the book's, through
truncated supergraphs (`abs_sub_le_mul_hausdorffDist_truncEpi`); the unconditional form with an
extra factor `log(1/ε)` is `exists_supNet_boundedLipschitzConvexClass`. -/
theorem exists_supNet_boundedLipschitzConvexClass_of_sharp {A : ℝ}
    (hB : SharpHausdorffEntropyConvex (d + 1) A) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {R B L : ℝ} (hΩR : Ω ⊆ closedBall 0 R) (hL : 0 ≤ L)
    {ε : ℝ} (hε : 0 < ε) (hεD : ε ≤ 2 * (1 + L) * (R + B)) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d) → ℝ),
      (↑S : Set (EuclideanSpace ℝ (Fin d) → ℝ)) ⊆ boundedLipschitzConvexClass Ω B L ∧
      (∀ f ∈ boundedLipschitzConvexClass Ω B L, ∃ g ∈ S, ∀ y ∈ Ω, |f y - g y| ≤ ε) ∧
      Real.log S.card ≤ A * Real.sqrt (2 * (1 + L) * (R + B) / ε) ^ d := by
  classical
  set F := boundedLipschitzConvexClass Ω B L
  have h1L : 0 < 1 + L := by linarith
  set ε' := ε / (2 * (1 + L)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'R : ε' ≤ R + B := by
    rw [hε', div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨N, hcov, hcard⟩ := hB.exists_net hε'0 hε'R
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
    refine (log_card_le_log_card_of_card_le hc1).trans (hcard.trans_eq ?_)
    have e1 : (R + B) / ε' = 2 * (1 + L) * (R + B) / ε := by
      rw [hε']; field_simp
    rw [Nat.add_sub_cancel, e1]

/-- **Bracketing form** (van der Vaart and Wellner (2023), Corollary 2.7.2 device, p. 225,
applied to Corollary 2.7.15, pp. 244–245), conditional on
`SharpHausdorffEntropyConvex (d + 1) A`. Under the hypotheses of
`exists_supNet_boundedLipschitzConvexClass_of_sharp`, for every finite measure `Q` on `Ω`, every
`p` and every `η > 2ε Q(Ω)^{1/p}`, the class of restrictions to `Ω` of `C^B_L(Ω)` has
`N_[](η, C^B_L(Ω), L_p(Q)) ≤ N` for some `N` with `log N ≤ A (D/ε)^{d/2}`,
`D = 2(1 + L)(R + B)`. With `ε ≍ η`, `log N_[](η) ≲ η^{−d/2}`. The brackets are the uniform
`ε`-tubes about members of the class. -/
theorem lpBracketingNumber_boundedLipschitzConvexClass_le_of_sharp {A : ℝ}
    (hB : SharpHausdorffEntropyConvex (d + 1) A) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {R B L : ℝ} (hΩR : Ω ⊆ closedBall 0 R) (hL : 0 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hεD : ε ≤ 2 * (1 + L) * (R + B)) {Q : Measure Ω} [IsFiniteMeasure Q]
    {p : ℝ≥0∞} {η : ℝ≥0∞} (hη : 2 * (ENNReal.ofReal ε * Q univ ^ (1 / p.toReal)) < η) :
    ∃ N : ℕ, Real.log N ≤ A * Real.sqrt (2 * (1 + L) * (R + B) / ε) ^ d ∧
      lpBracketingNumber Q p η
        ((fun f (y : Ω) => f y) '' boundedLipschitzConvexClass Ω B L) ≤ N := by
  classical
  obtain ⟨S, hSF, hnet, hcard⟩ :=
    exists_supNet_boundedLipschitzConvexClass_of_sharp hB hΩ hΩR hL hε hεD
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

/-! ### The per-layer net without the logarithm -/

section LayerNet

/-- The right-hand side of Bronštein's sharp bound at ratio `r = D/ε` with constant `A`:
`A r^{d/2}` (written `A √r^d`). It replaces the library's `bronsteinBound d r`, which carries
the extra factor `log(10√(d + 1) r)`. -/
noncomputable def sharpBronsteinBound (A : ℝ) (d : ℕ) (r : ℝ) : ℝ :=
  A * Real.sqrt r ^ d

theorem sharpBronsteinBound_nonneg {A : ℝ} (hA : 0 ≤ A) (d : ℕ) (r : ℝ) :
    0 ≤ sharpBronsteinBound A d r := by
  unfold sharpBronsteinBound; positivity

theorem sharpBronsteinBound_mono {A : ℝ} (hA : 0 ≤ A) (d : ℕ) {r s : ℝ} (hrs : r ≤ s) :
    sharpBronsteinBound A d r ≤ sharpBronsteinBound A d s := by
  unfold sharpBronsteinBound
  gcongr

variable {d : ℕ}

/-- **One layer, without the logarithm**, conditional on
`SharpHausdorffEntropyConvex (d + 1) A`. Let `Ω ⊆ B(0, R) ⊆ ℝ^d` be compact, `Γ ≥ 0`, `δ > 0`,
`ε > 0` and `D = 2(1 + 2Γ/δ)(R + Γ)`. There is a finite set `S` of measurable functions on `Ω`,
bounded by `Γ`, such that every convex `f` with `|f| ≤ Γ` on `Ω` is within `ε` of some `g ∈ S`
at every point of `Ω` at distance more than `δ` from `Ωᶜ`, and
`log #S ≤ sharpBronsteinBound A d (max D ε / ε) = A (max(D, ε)/ε)^{d/2}`. This is
`exists_innerLayerNet` with `bronsteinBound` replaced by `sharpBronsteinBound`: for `ε ≤ D`
it is Corollary 2.7.15 of van der Vaart and Wellner (2023) (pp. 244–245) for the
`(2Γ/δ)`-Lipschitz class on the inner parallel set `Ω_δ`
(`mem_boundedLipschitzConvexClass_closedInnerParallel`,
`exists_supNet_boundedLipschitzConvexClass_of_sharp`); for `ε > D ≥ Γ` the single function `0`
suffices (and `A ≥ 0` by `SharpHausdorffEntropyConvex.pos`). -/
theorem exists_innerLayerNet_of_sharp {A : ℝ} (hB : SharpHausdorffEntropyConvex (d + 1) A)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {R Γ δ ε : ℝ} (hΩR : Ω ⊆ closedBall 0 R) (hR : 0 ≤ R) (hΓ : 0 ≤ Γ)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ S : Finset (Ω → ℝ), (∀ g ∈ S, Measurable g ∧ ∀ y, |g y| ≤ Γ) ∧
      (∀ f ∈ boundedConvexClass Ω Γ, ∃ g ∈ S, ∀ y : Ω,
        δ < infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ → |f y - g y| ≤ ε) ∧
      Real.log S.card ≤
        sharpBronsteinBound A d (max (2 * (1 + 2 * Γ / δ) * (R + Γ)) ε / ε) := by
  classical
  have hA : 0 ≤ A := (hB.pos (Nat.succ_pos d)).le
  set D := 2 * (1 + 2 * Γ / δ) * (R + Γ) with hD
  have hL : 0 ≤ 2 * Γ / δ := by positivity
  by_cases hεD : ε ≤ D
  · set Ω' := closedInnerParallel δ Ω
    have hΩ'c : IsClosed Ω' := isClosed_closedInnerParallel hΩ.isClosed δ
    have hΩ'Ω : Ω' ⊆ Ω := closedInnerParallel_subset hδ.le
    obtain ⟨S0, hS0F, hnet0, hcard0⟩ := exists_supNet_boundedLipschitzConvexClass_of_sharp hB
      (hΩ.of_isClosed_subset hΩ'c hΩ'Ω) (hΩ'Ω.trans hΩR) hL hε hεD (B := Γ)
    set A' : Set Ω := {y | (y : EuclideanSpace ℝ (Fin d)) ∈ Ω'}
    have hA' : MeasurableSet A' := (hΩ'c.preimage continuous_subtype_val).measurableSet
    let cut : (EuclideanSpace ℝ (Fin d) → ℝ) → Ω → ℝ := fun g => A'.piecewise (fun y => g y) 0
    refine ⟨S0.image cut, ?_, ?_, ?_⟩
    · intro g' hg'
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
      have hgF := hS0F hg
      refine ⟨ContinuousOn.measurable_piecewise ?_ continuousOn_const hA', fun y => ?_⟩
      · refine (LipschitzOnWith.of_dist_le_mul (K := (2 * Γ / δ).toNNReal)
          fun y hy z hz => ?_).continuousOn
        rw [Real.coe_toNNReal _ hL, Real.dist_eq, Subtype.dist_eq]
        exact hgF.2.2 y hy z hz
      · by_cases hy : y ∈ A'
        · simp only [cut, piecewise_eq_of_mem _ _ _ hy]
          exact hgF.1.2 y hy
        · simp only [cut, piecewise_eq_of_notMem _ _ _ hy, Pi.zero_apply, abs_zero]
          exact hΓ
    · intro f hf
      obtain ⟨g, hg, hfg⟩ := hnet0 f (mem_boundedLipschitzConvexClass_closedInnerParallel hδ hf)
      refine ⟨cut g, Finset.mem_image_of_mem _ hg, fun y hy => ?_⟩
      have hyA : y ∈ A' := mem_closedInnerParallel_of_lt_infDist hy
      simp only [cut, piecewise_eq_of_mem _ _ _ hyA]
      exact hfg y hyA
    · rw [max_eq_left hεD]
      exact (log_card_le_log_card_of_card_le Finset.card_image_le).trans hcard0
  · push Not at hεD
    refine ⟨{0}, fun g hg => ?_, fun f hf => ⟨0, Finset.mem_singleton_self _, fun y _ => ?_⟩, ?_⟩
    · rw [Finset.mem_singleton.1 hg]
      exact ⟨measurable_const, fun _ => by simpa using hΓ⟩
    · have hΓD : Γ ≤ D := by
        have : 1 ≤ 1 + 2 * Γ / δ := by linarith
        nlinarith
      simp only [Pi.zero_apply, sub_zero]
      linarith [hf.2 y y.2]
    · rw [Finset.card_singleton, Nat.cast_one, Real.log_one]
      exact sharpBronsteinBound_nonneg hA d _

end LayerNet

/-! ### Dyadic layering without the per-layer logarithm -/

-- The proofs in this section copy `lpBracketingNumber_boundedConvexClass_le_dyadic`, its `L_1`
-- corollary `l1BracketingNumber_boundedConvexClass_le` and the Lebesgue form, with the sharp
-- one-layer net. A future refactor should generalize the dyadic theorem over an abstract
-- per-layer bound and derive both versions from it.

section Main

variable {d : ℕ}

private theorem log_natCast_prod_le_sum_log {ι : Type*} (s : Finset ι) (c : ι → ℕ) :
    Real.log ((∏ k ∈ s, c k : ℕ) : ℝ) ≤ ∑ k ∈ s, Real.log (c k) := by
  by_cases h : ∃ k ∈ s, c k = 0
  · obtain ⟨k, hk, h0⟩ := h
    rw [Finset.prod_eq_zero hk h0, Nat.cast_zero, Real.log_zero]
    exact Finset.sum_nonneg fun k _ => Real.log_natCast_nonneg _
  · push Not at h
    rw [Nat.cast_prod, Real.log_prod fun k hk => by exact_mod_cast h k hk]

/-- **`L_p` bracketing of bounded convex functions without a Lipschitz bound, dyadic form,
without the per-layer logarithm**, conditional on `SharpHausdorffEntropyConvex (d + 1) A`. The
statement and proof are those of `lpBracketingNumber_boundedConvexClass_le_dyadic` (layering of
the kind used by Gao and Wellner (2017) for the bracketing entropy quoted by Kur, Gao,
Guntuboyina and Sen (2024), p. 2806, before Theorem 4.5), with the one-layer net
`exists_innerLayerNet_of_sharp`: for compact `Ω ⊆ B(0, R) ⊆ ℝ^d`, `Γ ≥ 0`, `Δ > 0`, `K ≥ 1`,
accuracies `ε_k > 0`, every finite measure `Q` on `Ω`, every `p ≥ 1` and every
`η > 2 (∑_{k<K} ε_k Q(A_k)^{1/p} + Γ Q(ρ ≤ Δ/2^K)^{1/p})` (`ρ = dist(·, Ωᶜ)`, `A_0 = Ω`,
`A_k = {ρ ≤ Δ/2^k}`), `N_[](η, C^Γ(Ω), L_p(Q)) ≤ N` with
`log N ≤ ∑_{k<K} sharpBronsteinBound A d (max(D_k, ε_k)/ε_k)`,
`D_k = 2(1 + 4Γ 2^k/Δ)(R + Γ)`. -/
theorem lpBracketingNumber_boundedConvexClass_le_dyadic_of_sharp {A : ℝ}
    (hB : SharpHausdorffEntropyConvex (d + 1) A)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {R Γ Δ : ℝ} (hΩR : Ω ⊆ closedBall 0 R) (hR : 0 ≤ R) (hΓ : 0 ≤ Γ) (hΔ : 0 < Δ)
    {K : ℕ} (hK : 0 < K) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    {Q : Measure Ω} [IsFiniteMeasure Q] {p : ℝ≥0∞} (hp : 1 ≤ p) {η : ℝ≥0∞}
    (hη : 2 * (∑ k ∈ Finset.range K, ENNReal.ofReal (ε k) *
        Q (if k = 0 then univ
          else {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ Δ / 2 ^ k})
          ^ (1 / p.toReal) +
      ENNReal.ofReal Γ * Q {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ Δ / 2 ^ K}
          ^ (1 / p.toReal)) < η) :
    ∃ N : ℕ, Real.log N ≤ ∑ k ∈ Finset.range K,
        sharpBronsteinBound A d (max (2 * (1 + 4 * Γ * 2 ^ k / Δ) * (R + Γ)) (ε k) / ε k) ∧
      lpBracketingNumber Q p η ((fun f (y : Ω) => f y) '' boundedConvexClass Ω Γ) ≤ N := by
  classical
  set ρ : Ω → ℝ := fun y => infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ with hρdef
  have hρ : Measurable ρ :=
    ((continuous_infDist_pt _).comp continuous_subtype_val).measurable
  set ℓ := dyadicLayer ρ Δ K
  have hℓ : ∀ k, MeasurableSet (ℓ ⁻¹' {k}) := fun k =>
    measurable_dyadicLayer hρ Δ K (measurableSet_singleton k)
  have hnetN : ∀ n : ℕ, ∃ S : Finset (Ω → ℝ), (∀ g ∈ S, Measurable g ∧ ∀ y, |g y| ≤ Γ) ∧
      (∀ f ∈ boundedConvexClass Ω Γ, ∃ g ∈ S, ∀ y : Ω,
        Δ / 2 ^ (n + 1) < ρ y → |f y - g y| ≤ ε n) ∧
      Real.log S.card ≤
        sharpBronsteinBound A d (max (2 * (1 + 4 * Γ * 2 ^ n / Δ) * (R + Γ)) (ε n) / ε n) := by
    intro n
    have e : 2 * Γ / (Δ / 2 ^ (n + 1)) = 4 * Γ * 2 ^ n / Δ := by
      field_simp; ring
    have := exists_innerLayerNet_of_sharp hB hΩ hΩR hR hΓ (δ := Δ / 2 ^ (n + 1))
      (by positivity) (hε n)
    rwa [e] at this
  choose S hSb hSnet hScard using hnetN
  let S' : Fin (K + 1) → Finset (Ω → ℝ) := fun k => if (k : ℕ) < K then S k else {0}
  let ε' : Fin (K + 1) → ℝ := fun k => if (k : ℕ) < K then ε k else Γ
  have hS'b : ∀ k, ∀ g ∈ S' k, Measurable g ∧ ∀ y, |g y| ≤ Γ := by
    intro k g hg
    by_cases hk : (k : ℕ) < K
    · simp only [S', hk, ↓reduceIte] at hg
      exact hSb k g hg
    · simp only [S', hk, ↓reduceIte, Finset.mem_singleton] at hg
      rw [hg]
      exact ⟨measurable_const, fun _ => by simpa using hΓ⟩
  have hnet : ∀ k, ∀ f ∈ (fun f (y : Ω) => f y) '' boundedConvexClass Ω Γ,
      ∃ g ∈ S' k, ∀ y, ℓ y = k → |f y - g y| ≤ ε' k := by
    rintro k _ ⟨f, hf, rfl⟩
    by_cases hk : (k : ℕ) < K
    · obtain ⟨g, hg, hfg⟩ := hSnet k f hf
      refine ⟨g, by simpa [S', hk] using hg, fun y hy => ?_⟩
      simp only [ε', hk, ↓reduceIte]
      exact hfg y (lt_of_dyadicLayer_eq hK hΔ hk (congrArg Fin.val hy))
    · refine ⟨0, by simp [S', hk], fun y _ => ?_⟩
      simp only [ε', hk, ↓reduceIte, Pi.zero_apply, sub_zero]
      exact hf.2 y y.2
  have hsize : ∑ k, ENNReal.ofReal (ε' k) * Q (ℓ ⁻¹' {k}) ^ (1 / p.toReal) ≤
      ∑ k ∈ Finset.range K, ENNReal.ofReal (ε k) *
        Q (if k = 0 then univ
          else {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ Δ / 2 ^ k})
          ^ (1 / p.toReal) +
      ENNReal.ofReal Γ * Q {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ Δ / 2 ^ K}
          ^ (1 / p.toReal) := by
    have hexp : 0 ≤ 1 / p.toReal := by positivity
    rw [Fin.sum_univ_castSucc, Finset.sum_range]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
    · simp only [ε', Fin.val_castSucc, i.is_lt, ↓reduceIte]
      refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (measure_mono fun y hy => ?_) hexp)
      by_cases hi : (i : ℕ) = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte, mem_ofPred_eq]
        exact le_of_dyadicLayer_eq (ρ := ρ) (y := y) hK hΔ (Nat.one_le_iff_ne_zero.2 hi) i.is_lt
          ((congrArg Fin.val hy).trans (Fin.val_castSucc i))
    · simp only [ε', Fin.val_last, lt_irrefl, ↓reduceIte]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (measure_mono fun y hy =>
        le_of_dyadicLayer_eq_last hK hΔ hy) hexp)
  have h := lpBracketingNumber_le_prod_of_layerNets (Q := Q) hp ℓ hℓ S'
    (fun k g hg => (hS'b k g hg).1)
    (fun k g hg => MemLp.of_bound (hS'b k g hg).1.aestronglyMeasurable Γ
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact (hS'b k g hg).2 y))
    ε' (fun k => by by_cases hk : (k : ℕ) < K <;> simp [ε', hk, (hε k).le, hΓ])
    hnet (lt_of_le_of_lt (by gcongr) hη)
  refine ⟨∏ k, (S' k).card, ?_, h⟩
  refine (log_natCast_prod_le_sum_log _ _).trans ?_
  rw [Fin.sum_univ_castSucc, Finset.sum_range]
  simp only [S', Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_irrefl,
    Finset.card_singleton, Nat.cast_one, Real.log_one, add_zero]
  exact Finset.sum_le_sum fun k _ => hScard k

private theorem dyadicRatio_le_base {Γ Δ R θ : ℝ} (hΓ : 0 ≤ Γ) (hΔ : 0 < Δ) (hR : 0 ≤ R)
    (hθ : 0 < θ) (k : ℕ) : 2 * (1 + 4 * Γ * 2 ^ k / Δ) * (R + Γ) / (2 ^ k * θ) ≤
      2 * (1 + 4 * Γ / Δ) * (R + Γ) / θ := by
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have key : 2 * (1 + 4 * Γ * 2 ^ k / Δ) * (R + Γ) ≤ 2 * (1 + 4 * Γ / Δ) * (R + Γ) * 2 ^ k := by
    have e : 2 * (1 + 4 * Γ / Δ) * (R + Γ) * 2 ^ k =
        2 * (2 ^ k + 4 * Γ * 2 ^ k / Δ) * (R + Γ) := by ring
    rw [e]
    gcongr
  calc 2 * (1 + 4 * Γ * 2 ^ k / Δ) * (R + Γ) / (2 ^ k * θ)
      ≤ 2 * (1 + 4 * Γ / Δ) * (R + Γ) * 2 ^ k / (2 ^ k * θ) := by gcongr
    _ = 2 * (1 + 4 * Γ / Δ) * (R + Γ) / θ := by field_simp

/-- **`L_1` bracketing entropy of bounded convex functions without a Lipschitz bound, without
the per-layer logarithm**, conditional on `SharpHausdorffEntropyConvex (d + 1) A`. Under the
hypotheses of `l1BracketingNumber_boundedConvexClass_le` (compact `Ω ⊆ B(0, R) ⊆ ℝ^d`, `Γ ≥ 0`,
a finite measure `Q` on `Ω` with `Q(Ω) ≤ V` and thin boundary strips
`Q(dist(·, Ωᶜ) ≤ t) ≤ M t`, `Δ > 0`, `K ≥ 1`, `θ > 0`), for every
`η > 2(θ(V + K M Δ) + Γ M Δ/2^K)`,
`log N_[](η, C^Γ(Ω), L_1(Q)) ≤ K · sharpBronsteinBound A d (max(D/θ, 1))`,
`D = 2(1 + 4Γ/Δ)(R + Γ)`.

**Rate.** Fix `Δ`. Taking `K ≍ log₂(Γ M Δ/η)` and `θ ≍ η/(V + K M Δ)` gives
`log N_[](η, C^Γ(Ω), L_1(Q)) ≲ η^{−d/2} (log(1/η))^{1 + d/2}`: the exponent `d/2` quoted by
Kur, Gao, Guntuboyina and Sen (2024), p. 2806 (citing Gao and Wellner (2017)), with the
logarithmic factors `K` (number of layers) and `K^{d/2}` (accuracy `θ ≍ η/K`) only. This
asymptotic form is not a separate theorem. -/
theorem l1BracketingNumber_boundedConvexClass_le_of_sharp {A : ℝ}
    (hB : SharpHausdorffEntropyConvex (d + 1) A)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {R Γ Δ : ℝ} (hΩR : Ω ⊆ closedBall 0 R) (hR : 0 ≤ R) (hΓ : 0 ≤ Γ) (hΔ : 0 < Δ)
    {K : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ) {Q : Measure Ω} [IsFiniteMeasure Q] {V M : ℝ}
    (hV : 0 ≤ V) (hM : 0 ≤ M) (hQV : Q univ ≤ ENNReal.ofReal V)
    (hQM : ∀ t, 0 < t →
      Q {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ t} ≤ ENNReal.ofReal (M * t))
    {η : ℝ} (hη : 2 * (θ * (V + K * M * Δ) + Γ * M * Δ / 2 ^ K) < η) :
    ∃ N : ℕ, Real.log N ≤
        K * sharpBronsteinBound A d (max (2 * (1 + 4 * Γ / Δ) * (R + Γ) / θ) 1) ∧
      lpBracketingNumber Q 1 (ENNReal.ofReal η)
        ((fun f (y : Ω) => f y) '' boundedConvexClass Ω Γ) ≤ N := by
  have hA : 0 ≤ A := (hB.pos (Nat.succ_pos d)).le
  set b : ℕ → ℝ := fun k => (if k = 0 then θ * V else 0) + θ * M * Δ
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    by_cases hk : k = 0 <;> simp only [b, hk, ↓reduceIte] <;> positivity
  have hterm : ∀ k ∈ Finset.range K, ENNReal.ofReal (2 ^ k * θ) *
      Q (if k = 0 then univ
        else {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ Δ / 2 ^ k}) ^
        (1 / (1 : ℝ≥0∞).toReal) ≤ ENNReal.ofReal (b k) := by
    intro k _
    rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, pow_zero, one_mul]
      calc ENNReal.ofReal θ * Q univ ≤ ENNReal.ofReal θ * ENNReal.ofReal V :=
            mul_le_mul' le_rfl hQV
        _ = ENNReal.ofReal (θ * V) := (ENNReal.ofReal_mul hθ.le).symm
        _ ≤ ENNReal.ofReal (b 0) := ENNReal.ofReal_le_ofReal (by simp [b]; positivity)
    · simp only [hk, ↓reduceIte]
      calc ENNReal.ofReal (2 ^ k * θ) * Q {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤
            Δ / 2 ^ k} ≤ ENNReal.ofReal (2 ^ k * θ) * ENNReal.ofReal (M * (Δ / 2 ^ k)) :=
            mul_le_mul' le_rfl (hQM _ (by positivity))
        _ = ENNReal.ofReal (2 ^ k * θ * (M * (Δ / 2 ^ k))) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal (b k) := by
            congr 1
            simp only [b, hk, ↓reduceIte, zero_add]
            field_simp
  have hsum : ∑ k ∈ Finset.range K, b k = θ * V + K * (θ * M * Δ) := by
    simp only [b, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hK,
      ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hres : ENNReal.ofReal Γ *
      Q {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ Δ / 2 ^ K} ^
        (1 / (1 : ℝ≥0∞).toReal) ≤ ENNReal.ofReal (Γ * M * Δ / 2 ^ K) := by
    rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
    calc ENNReal.ofReal Γ * Q {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ Δ / 2 ^ K}
        ≤ ENNReal.ofReal Γ * ENNReal.ofReal (M * (Δ / 2 ^ K)) :=
          mul_le_mul' le_rfl (hQM _ (by positivity))
      _ = ENNReal.ofReal (Γ * M * Δ / 2 ^ K) := by
          rw [← ENNReal.ofReal_mul hΓ]
          congr 1
          ring
  have hη0 : 0 ≤ θ * (V + K * M * Δ) + Γ * M * Δ / 2 ^ K := by positivity
  obtain ⟨N, hN, hbr⟩ := lpBracketingNumber_boundedConvexClass_le_dyadic_of_sharp hB hΩ hΩR hR
    hΓ hΔ hK (fun k => 2 ^ k * θ) (fun k => by positivity) (Q := Q) (p := 1) le_rfl
    (η := ENNReal.ofReal η) (by
      refine lt_of_le_of_lt (b := ENNReal.ofReal (2 * (θ * (V + K * M * Δ) +
        Γ * M * Δ / 2 ^ K))) ?_ ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hη)
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      refine mul_le_mul' le_rfl ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add ?_ hres
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hb0 k, hsum]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  refine ⟨N, hN.trans ?_, hbr⟩
  have hc : ∀ k ∈ Finset.range K,
      sharpBronsteinBound A d
          (max (2 * (1 + 4 * Γ * 2 ^ k / Δ) * (R + Γ)) (2 ^ k * θ) / (2 ^ k * θ)) ≤
        sharpBronsteinBound A d (max (2 * (1 + 4 * Γ / Δ) * (R + Γ) / θ) 1) := by
    intro k _
    have hpos : 0 < (2 : ℝ) ^ k * θ := by positivity
    rw [← max_div_div_right hpos.le, div_self hpos.ne']
    exact sharpBronsteinBound_mono hA d (max_le_max (dyadicRatio_le_base hΓ hΔ hR hθ k) le_rfl)
  refine (Finset.sum_le_sum hc).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **`L_1(λ)` bracketing entropy of bounded convex functions on a convex body, without the
per-layer logarithm**, conditional on `SharpHausdorffEntropyConvex (d + 1) A`. Let
`Ω ⊆ B(0, R) ⊆ ℝ^d` (`d ≥ 1`) be compact and convex with `B̄(x₀, r) ⊆ Ω` (`r > 0`), `λ` Lebesgue
measure on `Ω`, `V = λ(Ω)` and `M = 2dV/r`. For every `Γ ≥ 0`, `Δ > 0`, `K ≥ 1`, `θ > 0` and
`η > 2(θ(V + KMΔ) + ΓMΔ/2^K)`,
`log N_[](η, C^Γ(Ω), L_1(λ)) ≤ K · sharpBronsteinBound A d (max(2(1 + 4Γ/Δ)(R + Γ)/θ, 1))`.
With `K ≍ log(1/η)` and `θ ≍ η/log(1/η)` this is
`log N_[](η, C^Γ(Ω), L_1(λ)) ≲ η^{−d/2} (log(1/η))^{1 + d/2}` (by that parameter choice; not a
separate theorem). The unconditional form is `l1BracketingNumber_boundedConvexClass_volume_le`. -/
theorem l1BracketingNumber_boundedConvexClass_volume_le_of_sharp {A : ℝ}
    (hB : SharpHausdorffEntropyConvex (d + 1) A) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) (hΩc : Convex ℝ Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r R Γ Δ : ℝ} (hr : 0 < r) (hball : closedBall x₀ r ⊆ Ω)
    (hΩR : Ω ⊆ closedBall 0 R) (hR : 0 ≤ R) (hΓ : 0 ≤ Γ) (hΔ : 0 < Δ) {K : ℕ} (hK : 0 < K)
    {θ : ℝ} (hθ : 0 < θ) {η : ℝ}
    (hη : 2 * (θ * ((volume Ω).toReal + K * (2 * d * (volume Ω).toReal / r) * Δ) +
      Γ * (2 * d * (volume Ω).toReal / r) * Δ / 2 ^ K) < η) :
    ∃ N : ℕ, Real.log N ≤
        K * sharpBronsteinBound A d (max (2 * (1 + 4 * Γ / Δ) * (R + Γ) / θ) 1) ∧
      @lpBracketingNumber Ω _ (volume.comap (Subtype.val : Ω → EuclideanSpace ℝ (Fin d))) 1
        (ENNReal.ofReal η) ((fun f (y : Ω) => f y) '' boundedConvexClass Ω Γ) ≤ N := by
  have := isFiniteMeasure_volume_comap_subtype hΩ
  have hemb := MeasurableEmbedding.subtype_coe hΩ.isClosed.measurableSet
  have hfin : volume Ω ≠ ⊤ := hΩ.measure_lt_top.ne
  set V := (volume Ω).toReal
  refine l1BracketingNumber_boundedConvexClass_le_of_sharp hB hΩ hΩR hR hΓ hΔ hK hθ
    (V := V) (M := 2 * d * V / r) ENNReal.toReal_nonneg (by positivity) ?_ ?_ hη
  · rw [hemb.comap_apply, image_univ, Subtype.range_coe, ENNReal.ofReal_toReal hfin]
  · intro t ht
    rw [hemb.comap_apply]
    have e : Subtype.val '' {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ t} =
        {x | x ∈ Ω ∧ infDist x Ωᶜ ≤ t} := by
      ext x
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨hx, h⟩; exact ⟨hx, h⟩
      · rintro ⟨hx, h⟩; exact ⟨hx, h⟩
    rw [e]
    refine (volume_boundaryStrip_le hd hΩ hΩc hr hball ht).trans_eq ?_
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

end Main

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of `exists_supNet_boundedLipschitzConvexClass_of_sharp`**: on the closed unit
disc (`R = B = L = 1`, `ε = 1`) every hypothesis other than Bronštein's bound holds, the net is
nonempty (since `0` lies in the class), and `log #S ≤ A · 8`.
The hypothesis holds with `A = bronsteinConst 2` by
`sharpHausdorffEntropyConvex_bronsteinConst`. -/
example {A : ℝ} (hB : SharpHausdorffEntropyConvex (2 + 1) A) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2) → ℝ), S.Nonempty ∧
      (∀ f ∈ boundedLipschitzConvexClass (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 1,
        ∃ g ∈ S, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, |f y - g y| ≤ 1) ∧
      Real.log S.card ≤ A * 8 := by
  obtain ⟨S, -, hnet, hcard⟩ := exists_supNet_boundedLipschitzConvexClass_of_sharp hB
    (R := 1) (B := 1) (L := 1) (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    subset_rfl zero_le_one one_pos (by norm_num)
  obtain ⟨g, hg, -⟩ := hnet 0
    (zero_mem_boundedLipschitzConvexClass (convex_closedBall _ _) zero_le_one zero_le_one)
  refine ⟨S, ⟨g, hg⟩, hnet, hcard.trans_eq ?_⟩
  norm_num [Real.sq_sqrt]

/-- **Non-vacuity of `l1BracketingNumber_boundedConvexClass_volume_le_of_sharp`** (and hence of
`l1BracketingNumber_boundedConvexClass_le_of_sharp` and
`lpBracketingNumber_boundedConvexClass_le_dyadic_of_sharp`, which it applies): on the closed
unit disc with Lebesgue measure, with `Γ = Δ = θ = 1` and `K = 1`, every hypothesis other than
Bronštein's bound holds at any `η` above the threshold, and the conclusion bounds the
bracketing entropy of the convex functions bounded by `1` (with no Lipschitz bound) by
`sharpBronsteinBound A 2 20 = 20 A`. -/
example {A : ℝ} (hB : SharpHausdorffEntropyConvex (2 + 1) A) :
    ∃ N : ℕ, Real.log N ≤ (1 : ℕ) * sharpBronsteinBound A 2
        (max (2 * (1 + 4 * 1 / 1) * (1 + 1) / 1) 1) ∧
      @lpBracketingNumber (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) _
        (volume.comap (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          EuclideanSpace ℝ (Fin 2))) 1
        (ENNReal.ofReal (2 * (1 * ((volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal +
          (1 : ℕ) * (2 * (2 : ℕ) *
            (volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal / 1) * 1) +
          1 * (2 * (2 : ℕ) * (volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal / 1) *
            1 / 2 ^ 1) + 1))
        ((fun f (y : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) => f y) ''
          boundedConvexClass (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1) ≤ N :=
  l1BracketingNumber_boundedConvexClass_volume_le_of_sharp hB two_pos
    (isCompact_closedBall _ _) (convex_closedBall _ _) one_pos subset_rfl subset_rfl
    zero_le_one zero_le_one one_pos one_pos one_pos (lt_add_one _)

end Examples

end EmpiricalProcess.ConvexRegression
