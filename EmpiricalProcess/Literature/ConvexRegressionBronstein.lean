/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.BronsteinDistance
import EmpiricalProcess.Literature.ConvexRegressionSharp

/-!
# Bronštein's entropy bound for convex functions (Corollary 2.7.15), unconditionally

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
Corollary 2.7.15 (pp. 244–245): for convex functions on a compact convex `C ⊆ ℝ^d` with values in
`[0, 1]` and Lipschitz constant `L`, `log N(ε, 𝓕, ‖·‖_∞) ≤ K_{d,C} (1 + L)^{d/2} (1/ε)^{d/2}`.
The book derives it from Lemma 2.7.12 in `ℝ^{d+1}`. The conditional forms in
`Literature/ConvexRegressionSharp.lean` take Lemma 2.7.12 as the hypothesis
`SharpHausdorffEntropyConvex (d + 1) A`; here the hypothesis is discharged by
`sharpHausdorffEntropyConvex_bronsteinConst` (`Bracketing/BronsteinDistance.lean`), with the
explicit constant `A = bronsteinConst d`, for every `d ≥ 1`.

## Main results

* `exists_supNet_boundedLipschitzConvexClass_sharp`: **Corollary 2.7.15.** For compact
  `Ω ⊆ B(0, R) ⊆ ℝ^d`, `d ≥ 1`, `L ≥ 0`, any `B` and `0 < ε ≤ D := 2(1 + L)(R + B)`, a finite
  `ε`-net `S ⊆ C^B_L(Ω)` for the uniform distance on `Ω` with
  `log #S ≤ bronsteinConst d · (D/ε)^{d/2}`.
* `lpBracketingNumber_boundedLipschitzConvexClass_le_sharp`: the `L_p(Q)` bracketing form.
* `exists_innerLayerNet_sharp`, `lpBracketingNumber_boundedConvexClass_le_dyadic_sharp`,
  `l1BracketingNumber_boundedConvexClass_le_sharp`,
  `l1BracketingNumber_boundedConvexClass_volume_le_sharp`: the layering bounds for convex
  functions bounded by `Γ` without a Lipschitz constraint, with
  `sharpBronsteinBound (bronsteinConst d) d` per layer.

## Deviations from the book

Those of the conditional forms (general `B`, `L` and compact `Ω`, explicit constants), with
`d ≥ 1` as in the book (for `d = 0` the class lives on a point and the bound is not claimed).

## Book findings

None.
-/

namespace EmpiricalProcess.ConvexRegression

open Set Metric MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Corollary 2.7.15** (van der Vaart and Wellner (2023), pp. 244–245; Kur, Gao, Guntuboyina
and Sen (2024), Table 3, first row, p. 2793), unconditionally. Let `d ≥ 1`, let `Ω ⊆ ℝ^d` be
compact with `Ω ⊆ B(0, R)`, `L ≥ 0`, `D = 2(1 + L)(R + B)` and `0 < ε ≤ D`. There is a finite
`S ⊆ C^B_L(Ω)` such that every `f ∈ C^B_L(Ω)` is within `ε` of some `g ∈ S` uniformly on `Ω`,
and `log #S ≤ bronsteinConst d · (D/ε)^{d/2}` (written `√(D/ε)^d`).

Deviations from the book: those of `exists_supNet_boundedLipschitzConvexClass_of_sharp`
(general `B`, `L`, any compact `Ω`, explicit constant); Lemma 2.7.12 is proved
(`sharpHausdorffEntropyConvex_bronsteinConst`). -/
theorem exists_supNet_boundedLipschitzConvexClass_sharp (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) {R B L : ℝ}
    (hΩR : Ω ⊆ closedBall 0 R) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hεD : ε ≤ 2 * (1 + L) * (R + B)) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d) → ℝ),
      (↑S : Set (EuclideanSpace ℝ (Fin d) → ℝ)) ⊆ boundedLipschitzConvexClass Ω B L ∧
      (∀ f ∈ boundedLipschitzConvexClass Ω B L, ∃ g ∈ S, ∀ y ∈ Ω, |f y - g y| ≤ ε) ∧
      Real.log S.card ≤ bronsteinConst d * Real.sqrt (2 * (1 + L) * (R + B) / ε) ^ d :=
  exists_supNet_boundedLipschitzConvexClass_of_sharp
    (sharpHausdorffEntropyConvex_bronsteinConst hd) hΩ hΩR hL hε hεD

/-- **Bracketing form of Corollary 2.7.15** (van der Vaart and Wellner (2023), pp. 225 and
244–245), unconditionally. Under the hypotheses of
`exists_supNet_boundedLipschitzConvexClass_sharp`, for every finite measure `Q` on `Ω`, every
`p` and every `η > 2ε Q(Ω)^{1/p}`, `N_[](η, C^B_L(Ω), L_p(Q)) ≤ N` for some `N` with
`log N ≤ bronsteinConst d · (D/ε)^{d/2}`, `D = 2(1 + L)(R + B)`. With `ε ≍ η`,
`log N_[](η) ≲ η^{−d/2}`. -/
theorem lpBracketingNumber_boundedLipschitzConvexClass_le_sharp (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) {R B L : ℝ}
    (hΩR : Ω ⊆ closedBall 0 R) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hεD : ε ≤ 2 * (1 + L) * (R + B)) {Q : Measure Ω} [IsFiniteMeasure Q] {p : ℝ≥0∞}
    {η : ℝ≥0∞} (hη : 2 * (ENNReal.ofReal ε * Q univ ^ (1 / p.toReal)) < η) :
    ∃ N : ℕ, Real.log N ≤ bronsteinConst d * Real.sqrt (2 * (1 + L) * (R + B) / ε) ^ d ∧
      lpBracketingNumber Q p η
        ((fun f (y : Ω) => f y) '' boundedLipschitzConvexClass Ω B L) ≤ N :=
  lpBracketingNumber_boundedLipschitzConvexClass_le_of_sharp
    (sharpHausdorffEntropyConvex_bronsteinConst hd) hΩ hΩR hL hε hεD hη

/-- **One layer** (`exists_innerLayerNet_of_sharp`), unconditionally, `d ≥ 1`: for compact
`Ω ⊆ B(0, R) ⊆ ℝ^d`, `Γ ≥ 0`, `δ > 0`, `ε > 0` and `D = 2(1 + 2Γ/δ)(R + Γ)`, a finite set `S`
of measurable functions on `Ω` bounded by `Γ` approximating every convex `f` with `|f| ≤ Γ`
within `ε` at depth `> δ` inside `Ω`, with
`log #S ≤ sharpBronsteinBound (bronsteinConst d) d (max(D, ε)/ε)`. This is Corollary 2.7.15 of
van der Vaart and Wellner (2023) (pp. 244–245) on the inner parallel set. -/
theorem exists_innerLayerNet_sharp (hd : 1 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {R Γ δ ε : ℝ} (hΩR : Ω ⊆ closedBall 0 R) (hR : 0 ≤ R) (hΓ : 0 ≤ Γ)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ S : Finset (Ω → ℝ), (∀ g ∈ S, Measurable g ∧ ∀ y, |g y| ≤ Γ) ∧
      (∀ f ∈ boundedConvexClass Ω Γ, ∃ g ∈ S, ∀ y : Ω,
        δ < infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ → |f y - g y| ≤ ε) ∧
      Real.log S.card ≤ sharpBronsteinBound (bronsteinConst d) d
        (max (2 * (1 + 2 * Γ / δ) * (R + Γ)) ε / ε) :=
  exists_innerLayerNet_of_sharp (sharpHausdorffEntropyConvex_bronsteinConst hd) hΩ hΩR hR hΓ
    hδ hε

/-- **`L_p` bracketing of bounded convex functions, dyadic form**
(`lpBracketingNumber_boundedConvexClass_le_dyadic_of_sharp`), unconditionally, `d ≥ 1`: for
compact `Ω ⊆ B(0, R) ⊆ ℝ^d`, `Γ ≥ 0`, `Δ > 0`, `K ≥ 1`, accuracies `ε_k > 0`, every finite
measure `Q` on `Ω`, every `p ≥ 1` and every `η` above the layered threshold,
`N_[](η, C^Γ(Ω), L_p(Q)) ≤ N` with
`log N ≤ ∑_{k<K} sharpBronsteinBound (bronsteinConst d) d (max(D_k, ε_k)/ε_k)`,
`D_k = 2(1 + 4Γ 2^k/Δ)(R + Γ)`. -/
theorem lpBracketingNumber_boundedConvexClass_le_dyadic_sharp (hd : 1 ≤ d)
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
    ∃ N : ℕ, Real.log N ≤ ∑ k ∈ Finset.range K, sharpBronsteinBound (bronsteinConst d) d
        (max (2 * (1 + 4 * Γ * 2 ^ k / Δ) * (R + Γ)) (ε k) / ε k) ∧
      lpBracketingNumber Q p η ((fun f (y : Ω) => f y) '' boundedConvexClass Ω Γ) ≤ N :=
  lpBracketingNumber_boundedConvexClass_le_dyadic_of_sharp
    (sharpHausdorffEntropyConvex_bronsteinConst hd) hΩ hΩR hR hΓ hΔ hK ε hε hp hη

/-- **`L_1` bracketing entropy of bounded convex functions without a Lipschitz bound**
(`l1BracketingNumber_boundedConvexClass_le_of_sharp`), unconditionally, `d ≥ 1`: for compact
`Ω ⊆ B(0, R) ⊆ ℝ^d`, `Γ ≥ 0`, a finite measure `Q` on `Ω` with `Q(Ω) ≤ V` and
`Q(dist(·, Ωᶜ) ≤ t) ≤ M t`, `Δ > 0`, `K ≥ 1`, `θ > 0` and
`η > 2(θ(V + K M Δ) + Γ M Δ/2^K)`,
`log N_[](η, C^Γ(Ω), L_1(Q)) ≤ K · sharpBronsteinBound (bronsteinConst d) d (max(D/θ, 1))`,
`D = 2(1 + 4Γ/Δ)(R + Γ)`. With `K ≍ log(1/η)` and `θ ≍ η/K` this gives
`log N_[](η) ≲ η^{−d/2} (log(1/η))^{1 + d/2}` (the asymptotic form is not a separate
theorem). -/
theorem l1BracketingNumber_boundedConvexClass_le_sharp (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {R Γ Δ : ℝ} (hΩR : Ω ⊆ closedBall 0 R) (hR : 0 ≤ R) (hΓ : 0 ≤ Γ) (hΔ : 0 < Δ)
    {K : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ) {Q : Measure Ω} [IsFiniteMeasure Q] {V M : ℝ}
    (hV : 0 ≤ V) (hM : 0 ≤ M) (hQV : Q univ ≤ ENNReal.ofReal V)
    (hQM : ∀ t, 0 < t →
      Q {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ t} ≤ ENNReal.ofReal (M * t))
    {η : ℝ} (hη : 2 * (θ * (V + K * M * Δ) + Γ * M * Δ / 2 ^ K) < η) :
    ∃ N : ℕ, Real.log N ≤
        K * sharpBronsteinBound (bronsteinConst d) d
          (max (2 * (1 + 4 * Γ / Δ) * (R + Γ) / θ) 1) ∧
      lpBracketingNumber Q 1 (ENNReal.ofReal η)
        ((fun f (y : Ω) => f y) '' boundedConvexClass Ω Γ) ≤ N :=
  l1BracketingNumber_boundedConvexClass_le_of_sharp
    (sharpHausdorffEntropyConvex_bronsteinConst hd) hΩ hΩR hR hΓ hΔ hK hθ hV hM hQV hQM hη

/-- **`L_1(λ)` bracketing entropy of bounded convex functions on a convex body**
(`l1BracketingNumber_boundedConvexClass_volume_le_of_sharp`), unconditionally, `d ≥ 1`: for a
compact convex `Ω ⊆ B(0, R) ⊆ ℝ^d` with `B̄(x₀, r) ⊆ Ω`, Lebesgue measure on `Ω`,
`V = λ(Ω)`, `M = 2dV/r`, `Γ ≥ 0`, `Δ > 0`, `K ≥ 1`, `θ > 0` and
`η > 2(θ(V + KMΔ) + ΓMΔ/2^K)`,
`log N_[](η, C^Γ(Ω), L_1(λ)) ≤ K · sharpBronsteinBound (bronsteinConst d) d
(max(2(1 + 4Γ/Δ)(R + Γ)/θ, 1))`. -/
theorem l1BracketingNumber_boundedConvexClass_volume_le_sharp (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) (hΩc : Convex ℝ Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r R Γ Δ : ℝ} (hr : 0 < r) (hball : closedBall x₀ r ⊆ Ω)
    (hΩR : Ω ⊆ closedBall 0 R) (hR : 0 ≤ R) (hΓ : 0 ≤ Γ) (hΔ : 0 < Δ) {K : ℕ} (hK : 0 < K)
    {θ : ℝ} (hθ : 0 < θ) {η : ℝ}
    (hη : 2 * (θ * ((volume Ω).toReal + K * (2 * d * (volume Ω).toReal / r) * Δ) +
      Γ * (2 * d * (volume Ω).toReal / r) * Δ / 2 ^ K) < η) :
    ∃ N : ℕ, Real.log N ≤
        K * sharpBronsteinBound (bronsteinConst d) d
          (max (2 * (1 + 4 * Γ / Δ) * (R + Γ) / θ) 1) ∧
      @lpBracketingNumber Ω _ (volume.comap (Subtype.val : Ω → EuclideanSpace ℝ (Fin d))) 1
        (ENNReal.ofReal η) ((fun f (y : Ω) => f y) '' boundedConvexClass Ω Γ) ≤ N :=
  l1BracketingNumber_boundedConvexClass_volume_le_of_sharp
    (sharpHausdorffEntropyConvex_bronsteinConst hd) (by omega) hΩ hΩc hr hball hΩR hR hΓ hΔ
    hK hθ hη

/-! ### Non-vacuity -/

/-- **Non-vacuity of `exists_supNet_boundedLipschitzConvexClass_sharp`**: on the closed unit
disc (`R = B = L = 1`, `ε = 1`) every hypothesis holds, the net is nonempty (since `0` lies in
the class), and `log #S ≤ 8 · bronsteinConst 2`. -/
example : ∃ S : Finset (EuclideanSpace ℝ (Fin 2) → ℝ), S.Nonempty ∧
      (∀ f ∈ boundedLipschitzConvexClass (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 1,
        ∃ g ∈ S, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, |f y - g y| ≤ 1) ∧
      Real.log S.card ≤ bronsteinConst 2 * 8 := by
  obtain ⟨S, -, hnet, hcard⟩ := exists_supNet_boundedLipschitzConvexClass_sharp (d := 2)
    (by norm_num) (R := 1) (B := 1) (L := 1)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) subset_rfl zero_le_one one_pos
    (by norm_num)
  obtain ⟨g, hg, -⟩ := hnet 0
    (zero_mem_boundedLipschitzConvexClass (convex_closedBall _ _) zero_le_one zero_le_one)
  refine ⟨S, ⟨g, hg⟩, hnet, hcard.trans_eq ?_⟩
  norm_num [Real.sq_sqrt]

/-- **Non-vacuity of `l1BracketingNumber_boundedConvexClass_volume_le_sharp`** (and hence of
the theorems it applies): on the closed unit disc with Lebesgue measure, with `Γ = Δ = θ = 1`
and `K = 1`, every hypothesis holds at any `η` above the threshold, and the bracketing entropy
of the convex functions bounded by `1` is at most `sharpBronsteinBound (bronsteinConst 2) 2 20`.
-/
example :
    ∃ N : ℕ, Real.log N ≤ (1 : ℕ) * sharpBronsteinBound (bronsteinConst 2) 2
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
  l1BracketingNumber_boundedConvexClass_volume_le_sharp (by norm_num)
    (isCompact_closedBall _ _) (convex_closedBall _ _) one_pos subset_rfl subset_rfl
    zero_le_one zero_le_one one_pos one_pos one_pos (lt_add_one _)

end EmpiricalProcess.ConvexRegression
