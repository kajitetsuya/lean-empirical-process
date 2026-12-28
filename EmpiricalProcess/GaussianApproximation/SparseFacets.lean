/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.SparseBootstrap
import EmpiricalProcess.GaussianApproximation.PolytopeFacets

/-!
# Propositions 3.2 and 4.2 of [CCK17] with the facet count proved

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.
* [Bar] A. Barvinok (2014), Thrifty approximations of convex bodies by polytopes, *Int. Math.
  Res. Not. IMRN* 2014(16), 4341–4356; Corollary 1.5(2), checked against the preprint
  arXiv:1206.3993v2, p. 4.

The proofs of Lemma D.1 and of Propositions 3.2 and 4.2 over the class `A^{sp}(s)` of sparsely
convex sets (in `EmpiricalProcess.GaussianApproximation.SparseThin`,
`EmpiricalProcess.GaussianApproximation.SparseAssembly` and
`EmpiricalProcess.GaussianApproximation.SparseBootstrap`) used two literature inputs:
Barvinok's polytope approximation and the facet count (37) of [CCK17], p. 2338,
`HighDimSparseThin.PolytopeFacetCount`. The latter is proved here (`polytopeFacetCount`, from
`PolytopeFacets.exists_halfSpaces_eq_convexHull`: a full-dimensional `conv V ⊆ ℝ^d` is the
intersection of at most `card(V)^d` half-spaces with unit normals). The results below are those
theorems with that hypothesis discharged; the only literature input left is `BarvinokAt 1 ε₀`
(the conclusion of [Bar], Corollary 1.5(2), for `γ = 1` at a threshold `ε₀ > 0`;
`HighDimSparseAssembly.exists_barvinokAt` derives it from `HighDimSparseThin.BarvinokApprox`).

## Main results

* `polytopeFacetCount`: `HighDimSparseThin.PolytopeFacetCount` holds.
* `exists_component_approx`: [CCK17], Lemma D.1, existence of the component approximations,
  from `BarvinokApprox` alone.
* Proposition 3.2: (12) `sparseConvex_sub_le_of_expMoment`; (13)
  `sparseConvex_sub_le_of_polyMoment_of_two_le` and `sparseConvex_sub_le_of_polyMoment`.
* Proposition 4.2: (14) `multiplierBootstrap_sparseConvex_of_expMoment` and its Remark 4.2 form
  `multiplierBootstrap_sparseConvex_ae_of_expMoment`; (15)
  `multiplierBootstrap_sparseConvex_of_polyMoment_of_two_le`,
  `multiplierBootstrap_sparseConvex_of_polyMoment` and
  `multiplierBootstrap_sparseConvex_ae_of_polyMoment`.
* Non-vacuity (all hypotheses except `BarvinokAt 1 ε₀` discharged; Rademacher data):
  `radGaussCopy_sparseConvex_of_expMoment`, `radGaussCopy_sparseConvex_disc_of_expMoment`,
  `radGaussCopy_multiplierBootstrap_sparseConvex_of_polyMoment`.

Hypotheses, constants and deviations from [CCK17] are those of the cited theorems.

## Not formalized

* `BarvinokApprox` ([Bar], Corollary 1.5(2)) remains a hypothesis here and is not proved. The
  results below are restated with no literature hypothesis at all in
  `EmpiricalProcess.GaussianApproximation.SparseGrid`, which replaces Barvinok's approximation by an
  elementary grid approximation with a facet number of the same polynomial order in `pn`.
-/

namespace EmpiricalProcess
namespace HighDimSparseFacets

open Set MeasureTheory ProbabilityTheory Real Filter HighDimSparseThin HighDimCLTConvex
  HighDimFacetBootstrap HighDimCLTRate HighDimCLTRateApplications HighDimCLT HighDimBootstrap
  HighDimBootstrapMaximal HighDimBootstrapConvex GaussianComparison GaussianComparisonMax
  HighDimSparseAssembly HighDimSparseBootstrap
open scoped Pointwise Matrix ENNReal

/-- **The facet count (37) of [CCK17], p. 2338.** If the convex hull of a finite `V ⊆ ℝ^d` has
nonempty interior, it is the intersection of at most `card(V)^d` closed half-spaces with unit
normals (`PolytopeFacets.exists_halfSpaces_eq_convexHull`). -/
theorem polytopeFacetCount : PolytopeFacetCount :=
  fun _ _ V hV => PolytopeFacets.exists_halfSpaces_eq_convexHull V hV

section LemmaD1

variable {p : ℕ}

/-- **[CCK17], Lemma D.1, existence of the component approximations**, from Barvinok's
corollary alone: `HighDimSparseThin.exists_component_approx` with the facet count proved. -/
theorem exists_component_approx (hBar : BarvinokApprox) {γ : ℝ} (hγ : Real.exp 1 / 8 < γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ε < 1 →
      ∀ (J : Finset (Fin p)) (Aq : Set (Fin p → ℝ)) (μ : ℝ), 1 ≤ μ → Convex ℝ Aq →
      IsCylinder J Aq →
      IsCompact ((fun z (j : J) => z j) '' Aq) →
      (0 : J → ℝ) ∈ interior ((fun z (j : J) => z j) '' Aq) →
      -((fun z (j : J) => z j) '' Aq) ⊆ μ • ((fun z (j : J) => z j) '' Aq) →
      ∃ (m : ℕ) (v : Matrix (Fin m) (Fin p) ℝ) (c : Fin m → ℝ),
        (m : ℝ) ≤ (γ * √((μ + 1) / ε) * Real.log (1 / ε)) ^ (J.card * J.card) ∧
        (∀ k, ∑ j, v k j ^ 2 = 1) ∧ (∀ k j, j ∉ J → v k j = 0) ∧
        HighDimCLTConvex.polySet v c ⊆ Aq ∧ Aq ⊆ (1 + ε) • HighDimCLTConvex.polySet v c :=
  HighDimSparseThin.exists_component_approx hBar polytopeFacetCount hγ

end LemmaD1

section Prop32

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ}
  {X Y W : Fin n → Ω → Fin p → ℝ}

/-- **[CCK17], Proposition 3.2, (12), for every `A ∈ A^{sp}(s)`**, with the facet count proved:
`HighDimSparseAssembly.sparseConvex_sub_le_of_expMoment` under `BarvinokAt 1 ε₀` alone. -/
theorem sparseConvex_sub_le_of_expMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀)
    (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / B)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} (hA : IsSparselyConvex s A) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ sparseCLTConstExp b s ε₀ * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) :=
  HighDimSparseAssembly.sparseConvex_sub_le_of_expMoment hε₀ hBar polytopeFacetCount hp hX hY hW
      hind hG
    hlawW hX1 hY1 hYY hb hs hM1 hB hM2 hE1i hE1 hA

/-- **[CCK17], Proposition 3.2, (13), for `q ≥ 2` and every `A ∈ A^{sp}(s)`**, with the facet
count proved: `HighDimSparseAssembly.sparseConvex_sub_le_of_polyMoment_of_two_le` under
`BarvinokAt 1 ε₀` alone. -/
theorem sparseConvex_sub_le_of_polyMoment_of_two_le {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀)
    (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 2 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} (hA : IsSparselyConvex s A) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ sparseCLTConstPoly b s ε₀ * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) :=
  HighDimSparseAssembly.sparseConvex_sub_le_of_polyMoment_of_two_le hε₀ hBar polytopeFacetCount hp
      hX hY
    hindX hindY hG hX1 hY1 hYY hb hs hM1 hB hX3 hM2 hq hE2i hE2 hA

/-- **[CCK17], Proposition 3.2, (13), for `q > 0` and every `A ∈ A^{sp}(s)`**, with the facet
count proved: `HighDimSparseAssembly.sparseConvex_sub_le_of_polyMoment` under `BarvinokAt 1 ε₀`
alone. -/
theorem sparseConvex_sub_le_of_polyMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀)
    (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P) (hG : ∀ i, HasGaussianLaw (Y i) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {B : ℝ} (hB : 1 ≤ B) (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 0 < q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    {A : Set (Fin p → ℝ)} (hA : IsSparselyConvex s A) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ sparseCLTConstPoly b s ε₀ * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) :=
  HighDimSparseAssembly.sparseConvex_sub_le_of_polyMoment hε₀ hBar polytopeFacetCount hp hX hY hindX
      hindY
    hG hX1 hY1 hYY hb hs hM1 hB hX3 hM2 hq hE2i hE2 hA

end Prop32

section Prop42

variable {p : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

/-- **[CCK17], Proposition 4.2, (14), for every `A ∈ A^{sp}(s)`**, with the facet count proved:
`HighDimSparseAssembly.multiplierBootstrap_sparseConvex_of_expMoment` under `BarvinokAt 1 ε₀` alone.
-/
theorem multiplierBootstrap_sparseConvex_of_expMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hBar : BarvinokAt 1 ε₀)
    (hp : 1 ≤ Real.log p)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {Bn : ℝ} (hBn : 1 ≤ Bn)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bn)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / Bn) ∂P ≤ 2)
    (hM22 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ Bn ^ 2)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ A : Set (Fin p → ℝ),
      IsSparselyConvex s A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ sparseBootConstExp b s ε₀ * bootRateExp n p Bn α :=
  HighDimSparseAssembly.multiplierBootstrap_sparseConvex_of_expMoment hε₀ hBar polytopeFacetCount hp
      hX
    hind h0 B hB hBn hE1i hE1 hM22 hb hs hM1 hα hαe

/-- **[CCK17], Proposition 4.2, (15), for `q ≥ 2` and every `A ∈ A^{sp}(s)`**, with the facet
count proved: `HighDimSparseBootstrap.multiplierBootstrap_sparseConvex_of_polyMoment_of_two_le`
under `BarvinokAt 1 ε₀` alone. -/
theorem multiplierBootstrap_sparseConvex_of_polyMoment_of_two_le {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hBar : BarvinokAt 1 ε₀) (hp : 1 ≤ Real.log p)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {Bn q : ℝ} (hBn : 1 ≤ Bn) (hq : 2 ≤ q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / Bn) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / Bn) ^ q ∂P ≤ 2)
    (hM22 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn ^ 2))
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ A : Set (Fin p → ℝ),
      IsSparselyConvex s A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ sparseBootConstPoly b s q ε₀ * (bootRateExp n p Bn α + bootRatePoly n p Bn q α) :=
  HighDimSparseBootstrap.multiplierBootstrap_sparseConvex_of_polyMoment_of_two_le hε₀ hBar
    polytopeFacetCount hp hX hind h0 B hB hBn hq hE2i hE2 hM22 hb hs hM1 hα hαe

/-- **[CCK17], Proposition 4.2, (15), for `q > 0` and every `A ∈ A^{sp}(s)`**, with the facet
count proved: `HighDimSparseBootstrap.multiplierBootstrap_sparseConvex_of_polyMoment` under
`BarvinokAt 1 ε₀` alone. -/
theorem multiplierBootstrap_sparseConvex_of_polyMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hBar : BarvinokAt 1 ε₀) (hp : 1 ≤ Real.log p)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {Bn q : ℝ} (hBn : 1 ≤ Bn) (hq : 0 < q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / Bn) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / Bn) ^ q ∂P ≤ 2)
    (hM22 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn ^ 2))
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    (hM1 : ∀ u : Fin p → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
      ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ A : Set (Fin p → ℝ),
      IsSparselyConvex s A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ sparseBootConstPoly b s q ε₀ * (bootRateExp n p Bn α + bootRatePoly n p Bn q α) :=
  HighDimSparseBootstrap.multiplierBootstrap_sparseConvex_of_polyMoment hε₀ hBar polytopeFacetCount
      hp hX
    hind h0 B hB hBn hq hE2i hE2 hM22 hb hs hM1 hα hαe

end Prop42

section Remark42

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

/-- **[CCK17], Remark 4.2, for Proposition 4.2, (14)**, with the facet count proved:
`HighDimSparseAssembly.multiplierBootstrap_sparseConvex_ae_of_expMoment` under `BarvinokAt 1 ε₀`
alone. -/
theorem multiplierBootstrap_sparseConvex_ae_of_expMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hBar : BarvinokAt 1 ε₀)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s) {p : ℕ → ℕ}
    (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ) (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ)
    (Bn α : ℕ → ℝ) (hsum : Summable α)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧ 1 ≤ Bn n ∧
      (∀ i j, Integrable (fun ω => rexp (|X n i ω j| / Bn n)) P) ∧
      (∀ i j, ∫ ω, rexp (|X n i ω j| / Bn n) ∂P ≤ 2) ∧
      (∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X n i ω j ^ 4 ∂P ≤ Bn n ^ 2) ∧
      (∀ u : Fin (p n) → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
        ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X n i ω) ^ 2 ∂P) ∧
      0 < α n ∧ α n < rexp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ A : Set (Fin (p n) → ℝ), IsSparselyConvex s A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X n i ω) e ∈ A}
          - (gaussPi (κ n)).real {y | B n *ᵥ y ∈ A}|
        ≤ sparseBootConstExp b s ε₀ * bootRateExp n (p n) (Bn n) (α n) :=
  HighDimSparseAssembly.multiplierBootstrap_sparseConvex_ae_of_expMoment hε₀ hBar polytopeFacetCount
      hb hs
    X B Bn α hsum h

/-- **[CCK17], Remark 4.2, for Proposition 4.2, (15)**, with the facet count proved:
`HighDimSparseBootstrap.multiplierBootstrap_sparseConvex_ae_of_polyMoment` under `BarvinokAt 1 ε₀`
alone. -/
theorem multiplierBootstrap_sparseConvex_ae_of_polyMoment {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hBar : BarvinokAt 1 ε₀)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s) {q : ℝ} (hq : 0 < q)
    {p : ℕ → ℕ} (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ) (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ)
    (Bn α : ℕ → ℝ) (hsum : Summable α)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧ 1 ≤ Bn n ∧
      (∀ i, Integrable (fun ω => (‖X n i ω‖ / Bn n) ^ q) P) ∧
      (∀ i, ∫ ω, (‖X n i ω‖ / Bn n) ^ q ∂P ≤ 2) ∧
      (∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X n i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn n ^ 2)) ∧
      (∀ u : Fin (p n) → ℝ, (Finset.univ.filter fun j => u j ≠ 0).card ≤ s →
        ∑ j, u j ^ 2 = 1 → b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, (u ⬝ᵥ X n i ω) ^ 2 ∂P) ∧
      0 < α n ∧ α n < rexp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ A : Set (Fin (p n) → ℝ), IsSparselyConvex s A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X n i ω) e ∈ A}
          - (gaussPi (κ n)).real {y | B n *ᵥ y ∈ A}|
        ≤ sparseBootConstPoly b s q ε₀ *
          (bootRateExp n (p n) (Bn n) (α n) + bootRatePoly n (p n) (Bn n) q (α n)) :=
  HighDimSparseBootstrap.multiplierBootstrap_sparseConvex_ae_of_polyMoment hε₀ hBar
      polytopeFacetCount hb
    hs hq X B Bn α hsum h

end Remark42

section Examples

variable (n p : ℕ) [NeZero p]

/-- **Non-vacuity of `sparseConvex_sub_le_of_expMoment`.** Rademacher `Xᵢ` against standard Gaussian
`Yᵢ`, `Wᵢ` (`b = 1`, `Bₙ = 2`, `s = 1`) and the rectangle `A = {z : |zⱼ| ≤ cⱼ}`; every hypothesis
except `BarvinokAt 1 ε₀` is discharged. -/
theorem radGaussCopy_sparseConvex_of_expMoment (hn : 0 < n) (hp : 1 ≤ Real.log p) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀) (c : Fin p → ℝ) :
    |(radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 0) ω ∈ {z | ∀ j, |z j| ≤ c j}}
      - (radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 1) ω ∈ {z | ∀ j, |z j| ≤ c j}}|
      ≤ sparseCLTConstExp 1 1 ε₀ * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) :=
  HighDimSparseAssembly.radGaussCopy_sparseConvex_of_expMoment n p hn hp hε₀ hBar polytopeFacetCount
      c

omit [NeZero p] in
/-- **Non-vacuity with a set that is not a polytope.** The design of
`radGaussCopy_sparseConvex_of_expMoment` and the `2`-sparsely convex disc cylinder
`A = {z : z_{j₀}² + z_{j₁}² ≤ r²}`; every hypothesis except `BarvinokAt 1 ε₀` is discharged. -/
theorem radGaussCopy_sparseConvex_disc_of_expMoment (hn : 0 < n) (hp : 1 ≤ Real.log p) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀) (j₀ j₁ : Fin p) (r : ℝ) :
    |(radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 0) ω ∈ {z | z j₀ ^ 2 + z j₁ ^ 2 ≤ r ^ 2}}
      - (radGaussCopyMeasure n p).real
        {ω | normSum (radGaussCopyVec n p 1) ω ∈ {z | z j₀ ^ 2 + z j₁ ^ 2 ≤ r ^ 2}}|
      ≤ sparseCLTConstExp 1 2 ε₀ * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) :=
  HighDimSparseAssembly.radGaussCopy_sparseConvex_disc_of_expMoment n p hn hp hε₀ hBar
      polytopeFacetCount
    j₀ j₁ r

omit [NeZero p] in
/-- **Non-vacuity of `multiplierBootstrap_sparseConvex_of_polyMoment`** (`q = 4`, `s = 1`,
Rademacher data, `B = I`); every hypothesis except `BarvinokAt 1 ε₀` is discharged. -/
theorem radGaussCopy_multiplierBootstrap_sparseConvex_of_polyMoment (hn : 0 < n)
    (hp : 1 ≤ Real.log p)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hBar : BarvinokAt 1 ε₀) {α : ℝ}
    (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ A : Set (Fin p → ℝ), IsSparselyConvex 1 A →
      |(gaussPi (Fin n)).real {e | multStat (fun i => radGaussCopyVec n p 0 i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y ∈ A}|
        ≤ sparseBootConstPoly 1 1 4 ε₀ * (bootRateExp n p 2 α + bootRatePoly n p 2 4 α) :=
  HighDimSparseBootstrap.radGaussCopy_multiplierBootstrap_sparseConvex_of_polyMoment n p hn hp hε₀
      hBar
    polytopeFacetCount hα hαe

end Examples

end HighDimSparseFacets
end EmpiricalProcess
